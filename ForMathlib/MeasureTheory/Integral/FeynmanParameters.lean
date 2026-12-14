/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Feynman parameters

Feynman's trick writes the reciprocal of a product as an integral of a power of a convex combination
of the factors. The factors are complex numbers with positive real part, so that no convex
combination of them vanishes.

## Main statements

* `Complex.integral_inv_sq_segment`: `∫ v in 0..1, (v a + (1-v) b)⁻² = (a b)⁻¹`.
* `Complex.integral_inv_pow_three_segment`:
  `∫ u in 0..1, 2 (1-u) (u a + (1-u) c)⁻³ = (a c²)⁻¹`.
* `Complex.integral_inv_pow_four_segment`:
  `∫ u in 0..1, 6 u (1-u) (u a + (1-u) c)⁻⁴ = (a² c²)⁻¹`.
* `Complex.setIntegral_feynman`: the integral of `6 u (1-u) (u v a + u (1-v) b + (1-u) c)⁻⁴` over
  the unit square is `(a b c²)⁻¹`.
* `Real.setIntegral_feynman`: the same for positive real numbers, used for domination.
-/

public section

open MeasureTheory Set

namespace Complex

variable {a b c : ℂ}

/-- The combination `u v a + u (1-v) b + (1-u) c` of three denominators. -/
@[expose] def feynmanDenom (a b c : ℂ) (u v : ℝ) : ℂ := u * v * a + u * (1 - v) * b + (1 - u) * c

private lemma segment_re_pos (ha : 0 < a.re) (hb : 0 < b.re) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    0 < (v * a + (1 - v) * b : ℂ).re := by
  obtain ⟨h0, h1⟩ := hv
  have e : (v * a + (1 - v) * b : ℂ).re = v * a.re + (1 - v) * b.re := by simp
  rw [e]
  rcases h0.eq_or_lt with rfl | h
  · simpa using hb
  · have : 0 ≤ 1 - v := by linarith
    positivity

lemma feynmanDenom_eq (a b c : ℂ) (u v : ℝ) :
    feynmanDenom a b c u v = u * (v * a + (1 - v) * b) + (1 - u) * c := by
  rw [feynmanDenom]; ring

lemma re_feynmanDenom (a b c : ℂ) (u v : ℝ) :
    (feynmanDenom a b c u v).re = u * v * a.re + u * (1 - v) * b.re + (1 - u) * c.re := by
  simp [feynmanDenom]

lemma feynmanDenom_re_pos (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) {u v : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) : 0 < (feynmanDenom a b c u v).re := by
  rw [feynmanDenom_eq]; exact segment_re_pos (segment_re_pos ha hb hv) hc hu

private lemma hasDerivAt_segment (a b : ℂ) (v : ℝ) :
    HasDerivAt (fun v : ℝ => (v * a + (1 - v) * b : ℂ)) (a - b) v := by
  have h : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v := (hasDerivAt_id v).ofReal_comp
  exact ((h.mul_const a).add ((h.const_sub 1).mul_const b)).congr_deriv (by ring)

private lemma hasDerivAt_ratio {v : ℝ} (h : (v * a + (1 - v) * b : ℂ) ≠ 0) :
    HasDerivAt (fun v : ℝ => (v / (v * a + (1 - v) * b) : ℂ))
      (b / (v * a + (1 - v) * b) ^ 2) v := by
  have h' : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v := (hasDerivAt_id v).ofReal_comp
  exact (h'.div (hasDerivAt_segment a b v) h).congr_deriv (by ring)

private lemma continuousOn_segment_inv (ha : 0 < a.re) (hb : 0 < b.re) (n : ℕ) :
    ContinuousOn (fun v : ℝ => ((v * a + (1 - v) * b : ℂ) ^ n)⁻¹) (Icc 0 1) :=
  ContinuousOn.inv₀ (by fun_prop) fun _ hv =>
    pow_ne_zero _ (ne_zero_of_re_pos (segment_re_pos ha hb hv))

/-- Feynman's trick for two factors. -/
theorem integral_inv_sq_segment (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ v in (0:ℝ)..1, ((v * a + (1 - v) * b : ℂ) ^ 2)⁻¹ = (a * b)⁻¹ := by
  have ha' := ne_zero_of_re_pos ha
  have hb' := ne_zero_of_re_pos hb
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v : ℝ => (v / (v * a + (1 - v) * b) : ℂ) / b)]
  · simp; field_simp
  · intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    have h := ne_zero_of_re_pos (segment_re_pos ha hb hv)
    exact ((hasDerivAt_ratio h).div_const b).congr_deriv (by field_simp)
  · exact (by simpa [uIcc_of_le] using continuousOn_segment_inv ha hb 2 :
      ContinuousOn _ (uIcc (0:ℝ) 1)).intervalIntegrable

/-- Feynman's trick for two squared factors. -/
theorem integral_inv_pow_four_segment (ha : 0 < a.re) (hc : 0 < c.re) :
    ∫ u in (0:ℝ)..1, 6 * u * (1 - u) * ((u * a + (1 - u) * c : ℂ) ^ 4)⁻¹ = (a ^ 2 * c ^ 2)⁻¹ := by
  have ha' := ne_zero_of_re_pos ha
  have hc' := ne_zero_of_re_pos hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => (3 * (u / (u * a + (1 - u) * c) : ℂ) ^ 2
      - 2 * a * (u / (u * a + (1 - u) * c) : ℂ) ^ 3) / c ^ 2)]
  · simp; field_simp; ring
  · intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have h := ne_zero_of_re_pos (segment_re_pos ha hc hu)
    have hd := hasDerivAt_ratio (a := a) h
    refine ((((hd.pow 2).const_mul 3).sub ((hd.pow 3).const_mul (2 * a))).div_const
      (c ^ 2)).congr_deriv ?_
    have h1 : (1 - u : ℂ) = (u * a + (1 - u) * c - u * a) / c := by field_simp; ring
    generalize (u * a + (1 - u) * c : ℂ) = e at h h1 ⊢
    rw [h1]
    push_cast
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.mul (by fun_prop) (continuousOn_segment_inv ha hc 4)

/-- Feynman's trick for the product `a c²`. -/
theorem integral_inv_pow_three_segment (ha : 0 < a.re) (hc : 0 < c.re) :
    ∫ u in (0:ℝ)..1, 2 * (1 - u) * ((u * a + (1 - u) * c : ℂ) ^ 3)⁻¹ = (a * c ^ 2)⁻¹ := by
  have ha' := ne_zero_of_re_pos ha
  have hc' := ne_zero_of_re_pos hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => (2 * (u / (u * a + (1 - u) * c) : ℂ)
      - a * (u / (u * a + (1 - u) * c) : ℂ) ^ 2) / c ^ 2)]
  · simp; field_simp; ring
  · intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have h := ne_zero_of_re_pos (segment_re_pos ha hc hu)
    have hd := hasDerivAt_ratio (a := a) h
    refine (((hd.const_mul 2).sub ((hd.pow 2).const_mul a)).div_const (c ^ 2)).congr_deriv ?_
    have h1 : (1 - u : ℂ) = (u * a + (1 - u) * c - u * a) / c := by field_simp; ring
    generalize (u * a + (1 - u) * c : ℂ) = e at h h1 ⊢
    rw [h1]
    push_cast
    field_simp
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.mul (by fun_prop) (continuousOn_segment_inv ha hc 3)

/-- The integrand of Feynman's trick is continuous on the unit square. -/
lemma continuousOn_feynman (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) :
    ContinuousOn (fun w : ℝ × ℝ => 6 * w.1 * (1 - w.1) * (feynmanDenom a b c w.1 w.2 ^ 4)⁻¹)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by unfold feynmanDenom; fun_prop) ?_)
  exact fun w hw => pow_ne_zero _ (ne_zero_of_re_pos (feynmanDenom_re_pos ha hb hc hw.1 hw.2))

lemma integrableOn_feynman (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) :
    IntegrableOn (fun w : ℝ × ℝ => 6 * w.1 * (1 - w.1) * (feynmanDenom a b c w.1 w.2 ^ 4)⁻¹)
      (Icc 0 1 ×ˢ Icc 0 1) :=
  (continuousOn_feynman ha hb hc).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Feynman's trick for the product `a b c²`. -/
theorem setIntegral_feynman (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) :
    ∫ w in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,
      6 * w.1 * (1 - w.1) * (feynmanDenom a b c w.1 w.2 ^ 4)⁻¹ = (a * b * c ^ 2)⁻¹ := by
  have hi := integrableOn_feynman ha hb hc
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  rw [← Measure.prod_restrict, integral_prod_symm _ hi]
  simp only [feynmanDenom_eq]
  have h1 : ∀ v ∈ Icc (0:ℝ) 1, ∫ u in Icc (0:ℝ) 1,
      6 * u * (1 - u) * ((u * (v * a + (1 - v) * b) + (1 - u) * c : ℂ) ^ 4)⁻¹
        = ((v * a + (1 - v) * b : ℂ) ^ 2)⁻¹ * (c ^ 2)⁻¹ := fun v hv => by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_inv_pow_four_segment (segment_re_pos ha hb hv) hc, mul_inv]
  rw [setIntegral_congr_fun measurableSet_Icc h1, integral_mul_const,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_inv_sq_segment ha hb, ← mul_inv]

/-- If `Re z ≥ 0` and `r ≥ 0` then `z` and `r` cannot cancel: `‖z‖ + r ≤ √2 ‖z + r‖`. -/
lemma norm_add_le_sqrt_two_mul_norm_add_ofReal {z : ℂ} (hz : 0 ≤ z.re) {r : ℝ} (hr : 0 ≤ r) :
    ‖z‖ + r ≤ √2 * ‖z + r‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two, Complex.sq_norm, normSq_apply]
  have h := Complex.sq_norm z
  rw [normSq_apply] at h
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  nlinarith [sq_nonneg (‖z‖ - r), mul_nonneg hz hr]

end Complex

namespace Real

variable {a b c : ℝ}

lemma integrableOn_feynman (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun w : ℝ × ℝ => 6 * w.1 * (1 - w.1)
      * ((w.1 * w.2 * a + w.1 * (1 - w.2) * b + (1 - w.1) * c) ^ 4)⁻¹) (Icc 0 1 ×ˢ Icc 0 1) := by
  have h := (Complex.integrableOn_feynman (a := a) (b := b) (c := c) ha hb hc).re
  refine h.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [Complex.feynmanDenom, RCLike.re_eq_complex_re]
  exact_mod_cast Complex.ofReal_re _

/-- Feynman's trick for the product `a b c²` of positive real numbers. -/
theorem setIntegral_feynman (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ w in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, 6 * w.1 * (1 - w.1)
      * ((w.1 * w.2 * a + w.1 * (1 - w.2) * b + (1 - w.1) * c) ^ 4)⁻¹ = (a * b * c ^ 2)⁻¹ := by
  have h := Complex.setIntegral_feynman (a := a) (b := b) (c := c) ha hb hc
  simp only [Complex.feynmanDenom] at h
  rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
  push_cast
  exact h

end Real
