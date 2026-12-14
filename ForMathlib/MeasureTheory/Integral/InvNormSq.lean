/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Inverse squares in four dimensions

The function `‖x - a‖⁻²` is locally integrable over `ℝ⁴`, and so is the product of two such
functions with different poles.

## Main statements

* `EuclideanSpace.integrable_inv_norm_sub_sq_mul`: `‖x - a‖⁻² ‖x - b‖⁻² (1 + ‖x‖²)⁻¹` is integrable
  over `ℝ⁴` for `a ≠ b`.
-/

public section

open MeasureTheory Set

namespace EuclideanSpace

/-- `1 + ‖x‖²` grows at most like `‖x - a‖² + ‖x - b‖²` for `a ≠ b`. -/
lemma exists_one_add_norm_sq_le {V : Type*} [NormedAddCommGroup V] {a b : V} (hab : a ≠ b) :
    ∃ K, 0 < K ∧ ∀ x, 1 + ‖x‖ ^ 2 ≤ K * (‖x - a‖ ^ 2 + ‖x - b‖ ^ 2) := by
  have hd : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  refine ⟨(1 + 2 * ‖a‖ ^ 2) * (2 / ‖a - b‖ ^ 2) + 2, by positivity, fun x => ?_⟩
  have h1 : ‖a - b‖ ≤ ‖x - a‖ + ‖x - b‖ := by
    rw [← norm_neg (x - a)]; refine (le_of_eq ?_).trans (norm_add_le _ _); congr 1; abel
  have h2 : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by simpa using norm_add_le (x - a) a
  have h3 : ‖a - b‖ ^ 2 ≤ 2 * (‖x - a‖ ^ 2 + ‖x - b‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x - a‖ - ‖x - b‖), norm_nonneg (x - a), norm_nonneg (x - b)]
  have h4 : 1 ≤ 2 / ‖a - b‖ ^ 2 * (‖x - a‖ ^ 2 + ‖x - b‖ ^ 2) := by
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]; exact h3
  have h5 : ‖x‖ ^ 2 ≤ 2 * ‖x - a‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x - a‖ - ‖a‖), norm_nonneg x, norm_nonneg (x - a), norm_nonneg a]
  nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 + 2 * ‖a‖ ^ 2),
    sq_nonneg ‖x - b‖]

private lemma integrable_inv_norm_sq_mul :
    Integrable fun x : EuclideanSpace ℝ (Fin 4) => (‖x‖ ^ 2)⁻¹ * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
  refine (integrable_fun_norm_addHaar volume
    (f := fun r : ℝ => (r ^ 2)⁻¹ * ((1 + r ^ 2) ^ 2)⁻¹)).2 ?_
  refine Integrable.mono' (integrable_inv_one_add_sq.integrableOn)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
  have hr' : (0:ℝ) < r := hr
  rw [finrank_euclideanSpace_fin, Real.norm_of_nonneg (by simp only [smul_eq_mul]; positivity),
    smul_eq_mul]
  have e : r ^ (4 - 1) * ((r ^ 2)⁻¹ * ((1 + r ^ 2) ^ 2)⁻¹) = r / (1 + r ^ 2) * (1 + r ^ 2)⁻¹ := by
    norm_num; field_simp
  rw [e]
  refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 ?_)
  nlinarith [sq_nonneg (r - 1)]

private lemma integrable_inv_norm_sub_sq (a : EuclideanSpace ℝ (Fin 4)) :
    Integrable fun x : EuclideanSpace ℝ (Fin 4) => (‖x - a‖ ^ 2)⁻¹ * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
  set K := 2 + 2 * ‖a‖ ^ 2
  refine ((integrable_inv_norm_sq_mul.comp_sub_right a).const_mul (K ^ 2)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  have h : 1 + ‖x - a‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2) := by
    have := norm_sub_le x a
    nlinarith [sq_nonneg (‖x‖ - ‖a‖), norm_nonneg x, norm_nonneg (x - a), norm_nonneg a,
      mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖x‖)]
  have h' : ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ ≤ K ^ 2 * ((1 + ‖x - a‖ ^ 2) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow,
      mul_comm (1 + ‖x‖ ^ 2)]
    gcongr
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (‖x - a‖ ^ 2)⁻¹ * (K ^ 2 * ((1 + ‖x - a‖ ^ 2) ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

/-- The product of two inverse squares with different poles is integrable over `ℝ⁴` as soon as it
is damped by one more inverse square at infinity. -/
theorem integrable_inv_norm_sub_sq_mul {a b : EuclideanSpace ℝ (Fin 4)} (hab : a ≠ b) :
    Integrable fun x : EuclideanSpace ℝ (Fin 4) =>
      (‖x - a‖ ^ 2 * ‖x - b‖ ^ 2)⁻¹ * (1 + ‖x‖ ^ 2)⁻¹ := by
  obtain ⟨K, hK, h⟩ := exists_one_add_norm_sq_le hab
  refine (((integrable_inv_norm_sub_sq a).add (integrable_inv_norm_sub_sq b)).const_mul K).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  rcases eq_or_ne x a with rfl | ha
  · simp; positivity
  rcases eq_or_ne x b with rfl | hb
  · simp; positivity
  have ha' : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have hb' : 0 < ‖x - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have hx : 0 < 1 + ‖x‖ ^ 2 := by positivity
  calc (‖x - a‖ ^ 2 * ‖x - b‖ ^ 2)⁻¹ * (1 + ‖x‖ ^ 2)⁻¹
      = (‖x - a‖ ^ 2 * ‖x - b‖ ^ 2)⁻¹ * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ * (1 + ‖x‖ ^ 2) := by field_simp
    _ ≤ (‖x - a‖ ^ 2 * ‖x - b‖ ^ 2)⁻¹ * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹
          * (K * (‖x - a‖ ^ 2 + ‖x - b‖ ^ 2)) := by gcongr; exact h x
    _ = _ := by field_simp; ring

end EuclideanSpace
