/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcPairTerms
import ForMathlib.MeasureTheory.Integral.FeynmanParameters
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Diagram IIc: the term in which `k²` cancels the photon propagator

The inner loop gives a term with `k²`. It cancels the photon propagator and leaves the factor
`L²/(k²+L²)` of the regulator. The loop integral over the matrices diverges logarithmically without
this factor, but the magnetic part has a limit for `L → ∞`.

## Main statements

* `KarplusKroll.isMagneticMoment_regulated`: the moment of this term.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

/-! ## The integral over one parameter -/

section OneParameter

variable {α β c L U : ℝ}

/-- The denominator as a function of the weight `U` of the electrons. -/
private def regDen (α β L U : ℝ) : ℝ := U ^ 2 * α + U * β + (1 - U) * L ^ 2

private lemma regDen_pos (hα : 0 ≤ α) (hβ : 0 < β) (hL : 0 < L) (hU : U ∈ Icc (0:ℝ) 1) :
    0 < regDen α β L U := by
  rcases hU.1.eq_or_lt with h | h
  · rw [regDen, ← h]; simp; positivity
  · have : 0 ≤ 1 - U := by linarith [hU.2]
    rw [regDen]; positivity

/-- The integrand of the regulated term. -/
private noncomputable def regInt (α β c L U : ℝ) : ℝ :=
  L ^ 2 * (2 * c * U ^ 3 * (1 - U * c)) * (regDen α β L U ^ 2)⁻¹

private lemma continuousOn_regDen_inv (hα : 0 ≤ α) (hβ : 0 < β) (hL : 0 < L) :
    ContinuousOn (fun U => (regDen α β L U)⁻¹) (Icc 0 1) := by
  refine ContinuousOn.inv₀ (by unfold regDen; fun_prop) fun U hU => (regDen_pos hα hβ hL hU).ne'

private lemma continuousOn_regInt (hα : 0 ≤ α) (hβ : 0 < β) (hL : 0 < L) :
    ContinuousOn (regInt α β c L) (Icc 0 1) := by
  have := (continuousOn_regDen_inv hα hβ hL).pow 2
  unfold regInt
  simp only [← inv_pow]
  exact ContinuousOn.mul (by fun_prop) this

private lemma integral_segment_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ t in (0:ℝ)..1, ((t * x + (1 - t) * y) ^ 2)⁻¹ = (x * y)⁻¹ := by
  have h := integral_inv_sq_segment (a := (x : ℂ)) (b := (y : ℂ)) (by simpa using hx)
    (by simpa using hy)
  have e2 : ∀ t : ℝ, ((t * x + (1 - t) * y : ℂ) ^ 2)⁻¹
      = (((t * x + (1 - t) * y) ^ 2)⁻¹ : ℝ) := fun t => by push_cast; rfl
  simp only [e2, intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

private lemma abs_integral_regInt_le (hα : 0 ≤ α) (hβ : 0 < β) (hL : 0 < L)
    (hc : c ∈ Icc (0:ℝ) 1) : |∫ U in (0:ℝ)..1, regInt α β c L U| ≤ 2 * c / (α + β) := by
  have hs := integral_segment_sq (x := α + β) (y := L ^ 2) (by positivity) (by positivity)
  have hcs : ContinuousOn (fun t : ℝ => ((t * (α + β) + (1 - t) * L ^ 2) ^ 2)⁻¹) (Icc 0 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => pow_ne_zero 2 ?_
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; simp; exact hL.ne'
    · have : 0 ≤ 1 - t := by linarith [ht.2]
      positivity
  have e : 2 * c / (α + β) = ∫ t in (0:ℝ)..1, 2 * c * L ^ 2
      * ((t * (α + β) + (1 - t) * L ^ 2) ^ 2)⁻¹ := by
    rw [intervalIntegral.integral_const_mul, hs]; field_simp
  rw [e, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ fun U hU => ?_) (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]; exact continuousOn_const.mul hcs))
  have hU0 := hU.1
  have hU1 : 0 ≤ 1 - U := by linarith [hU.2]
  have hD := regDen_pos hα hβ hL ⟨hU.1.le, hU.2⟩
  have hUc : 0 ≤ 1 - U * c := by nlinarith [hc.1, hc.2, hU.2]
  have hc0 := hc.1
  rw [regInt, Real.norm_of_nonneg (by positivity)]
  have h1 : U * (U * (α + β) + (1 - U) * L ^ 2) ≤ regDen α β L U := by
    rw [regDen]
    have : U * ((1 - U) * L ^ 2) ≤ 1 * ((1 - U) * L ^ 2) := by gcongr; exact hU.2
    have : U * U * β ≤ U * 1 * β := by gcongr; exact hU.2
    nlinarith
  have h2 : 0 < U * (α + β) + (1 - U) * L ^ 2 := by positivity
  have h3 : U ^ 2 * (regDen α β L U ^ 2)⁻¹ ≤ ((U * (α + β) + (1 - U) * L ^ 2) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← mul_pow]
    gcongr
  calc _ = 2 * c * L ^ 2 * (U * (1 - U * c)) * (U ^ 2 * (regDen α β L U ^ 2)⁻¹) := by ring
    _ ≤ 2 * c * L ^ 2 * (1 * 1) * ((U * (α + β) + (1 - U) * L ^ 2) ^ 2)⁻¹ := by
        gcongr
        · exact hU.2
        · have : 0 ≤ U * c := by positivity
          linarith
    _ = _ := by ring

/-- What remains after the integration by parts. -/
private noncomputable def regRem (α β c L U : ℝ) : ℝ :=
  2 * c * U ^ 3 * (1 - U * c) * (2 * U * α + β) * (regDen α β L U ^ 2)⁻¹
    - (2 * c * (3 * U ^ 2 - 4 * U ^ 3 * c)) * (regDen α β L U)⁻¹

private lemma integral_regInt (hα : 0 ≤ α) (hβ : 0 < β) (hL : 0 < L) :
    ∫ U in (0:ℝ)..1, regInt α β c L U
      = 2 * c * (1 - c) / (α + β) + ∫ U in (0:ℝ)..1, regRem α β c L U := by
  have hI : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hinv := continuousOn_regDen_inv hα hβ hL
  have hrem : ContinuousOn (regRem α β c L) (Icc 0 1) := by
    have := hinv.pow 2
    unfold regRem; simp only [← inv_pow]
    exact (ContinuousOn.mul (by fun_prop) this).sub (ContinuousOn.mul (by fun_prop) hinv)
  have hd : ∀ U ∈ uIcc (0:ℝ) 1, HasDerivAt (fun U => 2 * c * (U ^ 3 - U ^ 4 * c)
      * (regDen α β L U)⁻¹) (regInt α β c L U - regRem α β c L U) U := fun U hU => by
    rw [hI] at hU
    have h0 := hasDerivAt_id U
    have h1 : HasDerivAt (regDen α β L) (2 * U * α + β - L ^ 2) U := by
      have := (((hasDerivAt_pow 2 U).mul_const α).add (h0.mul_const β)).add
        ((h0.const_sub 1).mul_const (L ^ 2))
      exact this.congr_deriv (by push_cast; ring)
    have hD := (regDen_pos hα hβ hL hU).ne'
    have h2 := (((hasDerivAt_pow 3 U).sub ((hasDerivAt_pow 4 U).mul_const c)).const_mul
      (2 * c)).mul (h1.inv hD)
    refine h2.congr_deriv ?_
    rw [regInt, regRem]
    simp only [Pi.sub_apply, Pi.inv_apply]
    push_cast
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ContinuousOn.intervalIntegrable
    (by rw [hI]; exact (continuousOn_regInt hα hβ hL).sub hrem))
  rw [intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by
    rw [hI]; exact continuousOn_regInt hα hβ hL)) (ContinuousOn.intervalIntegrable (by rwa [hI]))] at h
  have e : 2 * c * ((1:ℝ) ^ 3 - 1 ^ 4 * c) * (regDen α β L 1)⁻¹
      - 2 * c * ((0:ℝ) ^ 3 - 0 ^ 4 * c) * (regDen α β L 0)⁻¹ = 2 * c * (1 - c) / (α + β) := by
    rw [regDen, div_eq_mul_inv]; norm_num
  rw [e] at h
  linarith

/-- The limit in which the regulator is removed. -/
private lemma tendsto_integral_regInt (hα : 0 ≤ α) (hβ : 0 < β) (hc : c ∈ Icc (0:ℝ) 1) :
    Tendsto (fun L => ∫ U in (0:ℝ)..1, regInt α β c L U) atTop
      (𝓝 (2 * c * (1 - c) / (α + β))) := by
  set m := min 1 β
  have hm : 0 < m := lt_min one_pos hβ
  have h : Tendsto (fun L => ∫ U in (0:ℝ)..1, regRem α β c L U) atTop
      (𝓝 (∫ _ in (0:ℝ)..1, (0:ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * (2 * α + β) * (m ^ 2)⁻¹ + 14 * m⁻¹) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun L => Measurable.aestronglyMeasurable (by
        unfold regRem regDen; fun_prop)
    · filter_upwards [eventually_ge_atTop 1] with L hL
      refine ae_of_all _ fun U hU => ?_
      rw [uIoc_of_le zero_le_one] at hU
      have hU0 := hU.1
      have hU1 : 0 ≤ 1 - U := by linarith [hU.2]
      have hD : m ≤ regDen α β L U := by
        have h1 : (1:ℝ) ≤ L ^ 2 := one_le_pow₀ hL
        have h2 : m ≤ 1 := min_le_left _ _
        have h3 : m ≤ β := min_le_right _ _
        have h4 : 0 ≤ U ^ 2 * α := by positivity
        have h5 : U * m ≤ U * β := by gcongr
        have h6 : (1 - U) * m ≤ (1 - U) * L ^ 2 := by gcongr; linarith
        rw [regDen]; linarith
      have hc0 := hc.1; have hc1 := hc.2
      have hUc : 0 ≤ 1 - U * c := by nlinarith [hU.2]
      have hUc' : 1 - U * c ≤ 1 := by have := mul_nonneg hU0.le hc0; linarith
      have hi1 : (regDen α β L U)⁻¹ ≤ m⁻¹ := inv_anti₀ hm hD
      have hi0 : 0 ≤ (regDen α β L U)⁻¹ := inv_nonneg.2 (hm.le.trans hD)
      have hi2 : (regDen α β L U ^ 2)⁻¹ ≤ (m ^ 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
      have hU3 : U ^ 3 ≤ 1 := pow_le_one₀ hU0.le hU.2
      have hU2 : U ^ 2 ≤ 1 := pow_le_one₀ hU0.le hU.2
      rw [regRem, Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (by positivity)]
        calc _ ≤ 2 * 1 * 1 * 1 * (2 * 1 * α + β) * (m ^ 2)⁻¹ := by gcongr; exact hU.2
          _ = _ := by ring
      · rw [abs_mul, abs_of_nonneg hi0]
        have h7 : |2 * c * (3 * U ^ 2 - 4 * U ^ 3 * c)| ≤ 14 := by
          have h8 : 0 ≤ U ^ 3 * c := by positivity
          have h9 : U ^ 3 * c ≤ 1 * 1 := by gcongr
          have h10 : |3 * U ^ 2 - 4 * U ^ 3 * c| ≤ 7 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg U]
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c)]
          calc 2 * c * |3 * U ^ 2 - 4 * U ^ 3 * c| ≤ 2 * 1 * 7 := by gcongr
            _ = 14 := by norm_num
        gcongr
    · have hne : ∀ᵐ U : ℝ, U ≠ 1 := Measure.ae_ne volume 1
      filter_upwards [hne] with U hU1 hU
      rw [uIoc_of_le zero_le_one] at hU
      have hlt : 0 < 1 - U := by have := lt_of_le_of_ne hU.2 hU1; linarith
      have h1 : Tendsto (fun L => regDen α β L U) atTop atTop := by
        unfold regDen
        exact tendsto_atTop_add_const_left _ _
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hlt)
      have h2 := tendsto_inv_atTop_zero.comp h1
      have h3 := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp h1)
      have h4 := (h3.const_mul (2 * c * U ^ 3 * (1 - U * c) * (2 * U * α + β))).sub
        (h2.const_mul (2 * c * (3 * U ^ 2 - 4 * U ^ 3 * c)))
      simp only [mul_zero, sub_zero] at h4
      exact h4
  rw [intervalIntegral.integral_zero] at h
  have h5 := h.const_add (2 * c * (1 - c) / (α + β))
  rw [add_zero] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL using (integral_regInt hα hβ hL).symm

end OneParameter

end KarplusKroll
