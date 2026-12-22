/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KarplusKroll.ForMathlib.MeasureTheory.Integral.EuclideanLine
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Inverse squares in four dimensions

The function `‖x - a‖⁻²` is locally integrable over `ℝ⁴`, and so is the product of two such
functions with different poles.

## Main statements

* `EuclideanSpace.integrable_inv_norm_sub_sq_mul`: `‖x - a‖⁻² ‖x - b‖⁻² (1 + ‖x‖²)⁻¹` is integrable
  over `ℝ⁴` for `a ≠ b`.
* `EuclideanSpace.integrable_inv_norm_sub_sq_mul_one_add_norm`: one pole, with the damping
  `(1 + ‖x‖) (1 + ‖x‖²)⁻²`.
* `EuclideanSpace.integrable_inv_norm_sub_pow_four_add_sq`: for `a = b` the product `‖x - a‖⁻⁴` is
  not locally integrable, but `(‖x - a‖⁴ + c² (x_i - a_i)²)⁻¹ (1 + ‖x‖²)⁻¹` is integrable.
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

private lemma one_add_norm_sub_sq_le {V : Type*} [NormedAddCommGroup V] (x a : V) :
    1 + ‖x - a‖ ^ 2 ≤ (2 + 2 * ‖a‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
  have := norm_sub_le x a
  nlinarith [sq_nonneg (‖x‖ - ‖a‖), norm_nonneg x, norm_nonneg (x - a), norm_nonneg a,
    mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖x‖)]

private lemma integrable_inv_norm_sub_sq (a : EuclideanSpace ℝ (Fin 4)) :
    Integrable fun x : EuclideanSpace ℝ (Fin 4) => (‖x - a‖ ^ 2)⁻¹ * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
  set K := 2 + 2 * ‖a‖ ^ 2
  refine ((integrable_inv_norm_sq_mul.comp_sub_right a).const_mul (K ^ 2)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  have h := one_add_norm_sub_sq_le x a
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

/-- The inverse square is integrable over `ℝ⁴` if it is damped like `‖x‖⁻³` at infinity. -/
theorem integrable_inv_norm_sub_sq_mul_one_add_norm (a : EuclideanSpace ℝ (Fin 4)) :
    Integrable fun x : EuclideanSpace ℝ (Fin 4) =>
      (‖x - a‖ ^ 2)⁻¹ * ((1 + ‖x‖) * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹) := by
  have h0 : Integrable fun x : EuclideanSpace ℝ (Fin 4) =>
      (‖x‖ ^ 2)⁻¹ * ((1 + ‖x‖) * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹) := by
    refine (integrable_fun_norm_addHaar volume
      (f := fun r : ℝ => (r ^ 2)⁻¹ * ((1 + r) * ((1 + r ^ 2) ^ 2)⁻¹))).2 ?_
    refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul 2).integrableOn)
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => ?_)
    have hr' : (0:ℝ) < r := hr
    rw [finrank_euclideanSpace_fin, Real.norm_of_nonneg (by simp only [smul_eq_mul]; positivity),
      smul_eq_mul]
    have e : r ^ (4 - 1) * ((r ^ 2)⁻¹ * ((1 + r) * ((1 + r ^ 2) ^ 2)⁻¹))
        = r * (1 + r) / (1 + r ^ 2) * (1 + r ^ 2)⁻¹ := by norm_num; field_simp
    rw [e]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (r - 1)]
  set K := 2 + 2 * ‖a‖ ^ 2
  refine ((h0.comp_sub_right a).const_mul ((1 + ‖a‖) * K ^ 2)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  have h := one_add_norm_sub_sq_le x a
  have h' : ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ ≤ K ^ 2 * ((1 + ‖x - a‖ ^ 2) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow,
      mul_comm (1 + ‖x‖ ^ 2)]
    gcongr
  have h2 : 1 + ‖x‖ ≤ (1 + ‖a‖) * (1 + ‖x - a‖) := by
    have : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by simpa using norm_add_le (x - a) a
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg (x - a))]
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (‖x - a‖ ^ 2)⁻¹ * ((1 + ‖a‖) * (1 + ‖x - a‖)
        * (K ^ 2 * ((1 + ‖x - a‖ ^ 2) ^ 2)⁻¹)) := by gcongr
    _ = _ := by ring

/-! ## Coinciding poles -/

/-- The integral along a line parallel to the distinguished axis. -/
private lemma integral_line {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Integrable (fun t : ℝ => (r ^ 4 + (c * t) ^ 2)⁻¹) ∧
      ∫ t : ℝ, (r ^ 4 + (c * t) ^ 2)⁻¹ = Real.pi / c * (r ^ 2)⁻¹ := by
  have e : (fun t : ℝ => (r ^ 4 + (c * t) ^ 2)⁻¹)
      = fun t => (r ^ 4)⁻¹ * (1 + (c / r ^ 2 * t) ^ 2)⁻¹ := by
    funext t; field_simp
  have hq : c / r ^ 2 ≠ 0 := by positivity
  rw [e]
  refine ⟨(integrable_inv_one_add_sq.comp_mul_left' hq).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t : ℝ => (1 + t ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, abs_of_pos (by positivity), smul_eq_mul]
  field_simp

/-- `r⁻² (1 + r²)⁻¹` is integrable over the three remaining dimensions. -/
private lemma integrable_three :
    Integrable fun y : Fin 3 → ℝ => (‖y‖ ^ 2)⁻¹ * (1 + ‖y‖ ^ 2)⁻¹ := by
  refine (integrable_fun_norm_addHaar volume
    (f := fun r : ℝ => (r ^ 2)⁻¹ * (1 + r ^ 2)⁻¹)).2 ?_
  refine (integrable_inv_one_add_sq.integrableOn (s := Ioi 0)).congr_fun (fun r hr => ?_)
    measurableSet_Ioi
  have hr' : (0:ℝ) < r := hr
  simp only [Module.finrank_fin_fun, smul_eq_mul]
  norm_num; field_simp

/-- `(‖x‖⁴ + c² x_i²)⁻¹` is locally integrable over `ℝ⁴`. -/
private lemma integrable_inv_norm_pow_four_add_sq {c : ℝ} (hc : 0 < c) (i : Fin 4) :
    Integrable fun x : EuclideanSpace ℝ (Fin 4) =>
      (‖x‖ ^ 4 + (c * x i) ^ 2)⁻¹ * (1 + ‖x‖ ^ 2)⁻¹ := by
  refine ((measurePreserving_insertNth i).integrable_comp_emb
    (measurableEmbedding_insertNth i)).1 ?_
  have hg : Integrable (fun z : ℝ × (Fin 3 → ℝ) =>
      (‖z.2‖ ^ 4 + (c * z.1) ^ 2)⁻¹ * (1 + ‖z.2‖ ^ 2)⁻¹) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun z : ℝ × (Fin 3 → ℝ) =>
        (‖z.2‖ ^ 4 + (c * z.1) ^ 2)⁻¹ * (1 + ‖z.2‖ ^ 2)⁻¹) (volume.prod volume) :=
      Measurable.aestronglyMeasurable (by fun_prop)
    have hae : ∀ᵐ y : Fin 3 → ℝ, y ≠ 0 := Measure.ae_ne volume 0
    refine (integrable_prod_iff' hm).2 ⟨hae.mono fun y hy => ?_, ?_⟩
    · simpa only using (integral_line hc (norm_pos_iff.2 hy)).1.mul_const ((1 + ‖y‖ ^ 2)⁻¹)
    · refine (integrable_three.const_mul (Real.pi / c)).congr (hae.mono fun y hy => ?_)
      have hn : ∀ t : ℝ, ‖(‖y‖ ^ 4 + (c * t) ^ 2)⁻¹ * (1 + ‖y‖ ^ 2)⁻¹‖
          = (‖y‖ ^ 4 + (c * t) ^ 2)⁻¹ * (1 + ‖y‖ ^ 2)⁻¹ :=
        fun t => Real.norm_of_nonneg (by positivity)
      simp only [hn]
      rw [integral_mul_const, (integral_line hc (norm_pos_iff.2 hy)).2]; ring
  rw [Measure.volume_eq_prod]
  refine hg.mono' (Measurable.aestronglyMeasurable ?_) ?_
  · exact (Measurable.comp (g := fun x : EuclideanSpace ℝ (Fin 4) =>
      (‖x‖ ^ 4 + (c * x i) ^ 2)⁻¹ * (1 + ‖x‖ ^ 2)⁻¹) (by fun_prop)
      (measurableEmbedding_insertNth i).measurable)
  · have hae : ∀ᵐ z : ℝ × (Fin 3 → ℝ) ∂(volume.prod volume), z.2 ≠ 0 :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)
    refine hae.mono fun z hz => ?_
    have hz' := norm_pos_iff.2 hz
    have hle : ‖z.2‖ ≤ ‖(WithLp.toLp 2 (i.insertNth z.1 z.2) : EuclideanSpace ℝ (Fin 4))‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      simpa using PiLp.norm_apply_le
        (WithLp.toLp 2 (i.insertNth z.1 z.2) : EuclideanSpace ℝ (Fin 4)) (i.succAbove j)
    simp only [Function.comp_apply, Fin.insertNth_apply_same]
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr

/-- A double pole in four dimensions becomes integrable if its square root has an imaginary part
that is linear in one coordinate. -/
theorem integrable_inv_norm_sub_pow_four_add_sq {c : ℝ} (hc : 0 < c) (i : Fin 4)
    (a : EuclideanSpace ℝ (Fin 4)) :
    Integrable fun x : EuclideanSpace ℝ (Fin 4) =>
      (‖x - a‖ ^ 4 + (c * (x i - a i)) ^ 2)⁻¹ * (1 + ‖x‖ ^ 2)⁻¹ := by
  refine (((integrable_inv_norm_pow_four_add_sq hc i).comp_sub_right a).const_mul
    (2 + 2 * ‖a‖ ^ 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x => ?_)
  have h' : (1 + ‖x‖ ^ 2)⁻¹ ≤ (2 + 2 * ‖a‖ ^ 2) * (1 + ‖x - a‖ ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
      mul_comm (1 + ‖x‖ ^ 2)]
    exact one_add_norm_sub_sq_le x a
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [PiLp.sub_apply]
  calc _ ≤ (‖x - a‖ ^ 4 + (c * (x i - a i)) ^ 2)⁻¹
        * ((2 + 2 * ‖a‖ ^ 2) * (1 + ‖x - a‖ ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

end EuclideanSpace
