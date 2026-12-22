/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.ParamBounds
import KarplusKroll.ForMathlib.MeasureTheory.Integral.InvNormSq
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Two electron denominators on the mass shell

Diagram IIc contains the denominators `k² - 2i n·k` and `k² - 2i e·k` of two electrons on the mass
shell. The product of the inverses is integrable at `k = 0` because of the imaginary parts.

## Main statements

* `KarplusKroll.integrable_inv_shiftDen_sq`: the square of one inverse denominator.
* `KarplusKroll.loopWeight`, `KarplusKroll.integrable_loopWeight`: a bound for the product.
-/

public section

open Complex MeasureTheory Set
open scoped RealInnerProductSpace

namespace KarplusKroll

lemma norm_sq_shiftDen_zero (n k : E4) :
    ‖shiftDen n 0 k‖ ^ 2 = ‖k‖ ^ 4 + (2 * ⟪n, k⟫) ^ 2 := by
  rw [Complex.sq_norm, normSq_apply, shiftDen_re]
  have : (shiftDen n 0 k).im = -(2 * ⟪n, k⟫) := by simp [shiftDen]; norm_cast
  rw [this]; ring

lemma norm_sq_le_norm_shiftDen (n k : E4) : ‖k‖ ^ 2 ≤ ‖shiftDen n 0 k‖ := by
  refine le_trans (le_of_eq ?_) (re_le_norm _); rw [shiftDen_re, add_zero]

private lemma integrable_inv_shiftDen_sq_rest :
    Integrable fun k : E4 => (‖shiftDen restVec 0 k‖ ^ 2)⁻¹ * (1 + ‖k‖)⁻¹ := by
  have h1 := EuclideanSpace.integrable_inv_norm_sub_pow_four_add_sq (c := 2) two_pos 3 (0 : E4)
  have h2 : Integrable fun k : E4 => (1 + ‖k‖) ^ (-(5:ℝ)) :=
    integrable_one_add_norm (by simp; norm_num)
  refine ((h1.const_mul 2).add (h2.const_mul 16)).mono'
    (Measurable.aestronglyMeasurable (by unfold shiftDen; fun_prop)) (ae_of_all _ fun k => ?_)
  have e : ⟪restVec, k⟫ = k 3 := by simp [restVec, EuclideanSpace.inner_single_left]
  rw [norm_sq_shiftDen_zero, e, Real.norm_of_nonneg (by positivity)]
  simp only [sub_zero, PiLp.zero_apply, Pi.add_apply]
  have hk := norm_nonneg k
  have e5 : (1 + ‖k‖) ^ (-(5:ℝ)) = ((1 + ‖k‖) ^ 5)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  rw [e5]
  rcases le_total ‖k‖ 1 with h | h
  · have h3 : (1 + ‖k‖)⁻¹ ≤ 2 * (1 + ‖k‖ ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : 0 ≤ 16 * ((1 + ‖k‖) ^ 5)⁻¹ := by positivity
    have h5 : (‖k‖ ^ 4 + (2 * k 3) ^ 2)⁻¹ * (1 + ‖k‖)⁻¹
        ≤ (‖k‖ ^ 4 + (2 * k 3) ^ 2)⁻¹ * (2 * (1 + ‖k‖ ^ 2)⁻¹) := by gcongr
    linarith
  · have h3 : (‖k‖ ^ 4 + (2 * k 3) ^ 2)⁻¹ ≤ 16 * ((1 + ‖k‖) ^ 4)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : (1 + ‖k‖) ^ 4 ≤ (2 * ‖k‖) ^ 4 := by gcongr; linarith
      have h7 : 0 ≤ (2 * k 3) ^ 2 := sq_nonneg _
      nlinarith
    have h4 : 0 ≤ 2 * ((‖k‖ ^ 4 + (2 * k 3) ^ 2)⁻¹ * (1 + ‖k‖ ^ 2)⁻¹) := by positivity
    calc _ ≤ 16 * ((1 + ‖k‖) ^ 4)⁻¹ * (1 + ‖k‖)⁻¹ := by gcongr
      _ = 16 * ((1 + ‖k‖) ^ 5)⁻¹ := by field_simp
      _ ≤ _ := by linarith

/-- The square of an inverse electron denominator on the mass shell is locally integrable. -/
lemma integrable_inv_shiftDen_sq {n : E4} (hn : ‖n‖ = 1) :
    Integrable fun k : E4 => (‖shiftDen n 0 k‖ ^ 2)⁻¹ * (1 + ‖k‖)⁻¹ := by
  set f : E4 ≃ₗᵢ[ℝ] E4 := (Submodule.span ℝ {n - restVec})ᗮ.reflection
  have hf : f n = restVec := Submodule.reflection_sub (by rw [hn, norm_restVec])
  have h := (f.measurePreserving.integrable_comp_of_integrable integrable_inv_shiftDen_sq_rest)
  refine h.congr (ae_of_all _ fun k => ?_)
  simp only [Function.comp_apply, norm_sq_shiftDen_zero, LinearIsometryEquiv.norm_map]
  rw [← hf, LinearIsometryEquiv.inner_map_map]

/-- A bound for the product of the two inverse electron denominators. -/
@[expose] noncomputable def loopWeight (n k : E4) : ℝ :=
  ((‖shiftDen n 0 k‖ ^ 2)⁻¹ + (‖shiftDen restVec 0 k‖ ^ 2)⁻¹) * (1 + ‖k‖)⁻¹

lemma integrable_loopWeight {n : E4} (hn : ‖n‖ = 1) : Integrable (loopWeight n) := by
  refine ((integrable_inv_shiftDen_sq hn).add
    (integrable_inv_shiftDen_sq norm_restVec)).congr (ae_of_all _ fun k => ?_)
  simp only [loopWeight, Pi.add_apply]; ring

lemma loopWeight_nonneg (n k : E4) : 0 ≤ loopWeight n k := by unfold loopWeight; positivity

lemma inv_mul_inv_le_loopWeight (n k : E4) :
    ‖shiftDen n 0 k‖⁻¹ * ‖shiftDen restVec 0 k‖⁻¹ * (1 + ‖k‖)⁻¹ ≤ loopWeight n k := by
  unfold loopWeight
  gcongr
  rw [← inv_pow, ← inv_pow]
  nlinarith [sq_nonneg (‖shiftDen n 0 k‖⁻¹ - ‖shiftDen restVec 0 k‖⁻¹),
    sq_nonneg (‖shiftDen n 0 k‖⁻¹ + ‖shiftDen restVec 0 k‖⁻¹)]

end KarplusKroll
