/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcPairTerms
import KarplusKroll.ForMathlib.MeasureTheory.Integral.FeynmanParameters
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

/-! ## The weight of the electrons as the inner integral -/

private noncomputable abbrev J01 : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure J01 := ⟨by simp⟩

/-- The variable `U` may be renamed and integrated first. -/
private lemma mp_dummy : MeasurePreserving
    (fun z : (((ℝ × ℝ) × ℝ) × ℝ × ℝ) × ℝ => (z.1.1, z.2, z.1.2.2)) (pairMeasure.prod J01)
    pairMeasure := by
  have h1 : MeasurePreserving (fun z : (ℝ × ℝ) × ℝ => (z.2, z.1.2)) ((J01.prod J01).prod J01)
      (J01.prod J01) :=
    Measure.measurePreserving_swap.comp
      ((measurePreserving_snd (μ := J01) (ν := J01)).prod (MeasurePreserving.id J01))
  have h2 := ((MeasurePreserving.id ((volume.restrict unitSq).prod J01)).prod h1).comp
    (measurePreserving_prodAssoc ((volume.restrict unitSq).prod J01) (J01.prod J01) J01)
  rw [pairMeasure, volume_restrict_unitSq] at *
  exact h2

private lemma integral_dummy {F : ((ℝ × ℝ) × ℝ) × ℝ × ℝ → ℝ} (hF : Integrable F pairMeasure) :
    ∫ x, F x ∂pairMeasure = ∫ x, (∫ U in (0:ℝ)..1, F (x.1, U, x.2.2)) ∂pairMeasure := by
  have h1 : Integrable (fun z : (((ℝ × ℝ) × ℝ) × ℝ × ℝ) × ℝ => F (z.1.1, z.2, z.1.2.2))
    (pairMeasure.prod J01) := mp_dummy.integrable_comp_of_integrable hF
  have h2 : ∫ z, F (z.1.1, z.2, z.1.2.2) ∂(pairMeasure.prod J01) = ∫ x, F x ∂pairMeasure := by
    have h3 : AEStronglyMeasurable F (Measure.map (fun z : (((ℝ × ℝ) × ℝ) × ℝ × ℝ) × ℝ =>
        (z.1.1, z.2, z.1.2.2)) (pairMeasure.prod J01)) := by
      rw [mp_dummy.map_eq]; exact hF.aestronglyMeasurable
    rw [← integral_map mp_dummy.measurable.aemeasurable h3, mp_dummy.map_eq]
  rw [← h2, integral_prod _ h1]
  simp only [intervalIntegral.integral_of_le zero_le_one, J01, integral_Icc_eq_integral_Ioc]

/-! ## The regulated term -/

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {n : E4} {lam L : ℝ}

lemma measurable_coefD : Measurable coefD := by unfold coefD; fun_prop

lemma coefD_bounds {p : ℝ × ℝ} (hp : p ∈ openSq) : 0 ≤ coefD p ∧ coefD p ≤ 1 :=
  kD_bounds ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hp.2.1.le, hp.2.2.le⟩

/-- The parameters of the regulator integral. -/
private noncomputable def regA (n : E4) (x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ) : ℝ :=
  ‖outerN n ((x.1.2 + (1 - x.1.2) * rhoC x.1.1) • restVec) 1 x.2.2‖ ^ 2

private noncomputable def regB (lam : ℝ) (x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ) : ℝ :=
  (1 - x.2.2) * ((1 - x.1.2) * massC lam x.1.1)

private noncomputable def regC (x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ) : ℝ := pairC (x.1, 1, x.2.2)

private lemma pairDelta_eq_regDen (x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ) (U : ℝ) :
    pairDelta lam L n (x.1, U, x.2.2) = regDen (regA n x) (regB lam x) L U := by
  have e : outerN n ((x.1.2 + (1 - x.1.2) * rhoC x.1.1) • restVec) U x.2.2
      = U • outerN n ((x.1.2 + (1 - x.1.2) * rhoC x.1.1) • restVec) 1 x.2.2 := by
    simp only [outerN, smul_add, smul_smul]
    congr 2 <;> ring
  simp only [pairDelta, outerDelta]
  rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, regDen, regA, regB]
  ring

private lemma pairMag_eq_regInt (x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ) (U : ℝ) :
    pairMag lam L n (fun p => L ^ 2 * coefD p) (fun _ => 0) (x.1, U, x.2.2)
      = coefC x.1.1 * (1 - x.2.2) * coefD x.1.1 * regInt (regA n x) (regB lam x) (regC x) L U := by
  have e : pairC (x.1, U, x.2.2) = U * regC x := by simp only [pairC, regC]; ring
  rw [pairMag, pairNum, e, pairDelta_eq_regDen, regInt]
  ring

private lemma regB_pos (hl : 0 < lam) {x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ}
    (h1 : x.1.1 ∈ openSq) (h2 : x.1.2 ∈ Ioo (0:ℝ) 1) (h3 : x.2 ∈ openSq) : 0 < regB lam x :=
  mul_pos (by linarith [h3.2.2]) (mul_pos (by linarith [h2.2]) (massC_pos hl h1))

private lemma regC_mem {x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ}
    (h1 : x.1.1 ∈ openSq) (h2 : x.1.2 ∈ Ioo (0:ℝ) 1) (h3 : x.2 ∈ openSq) :
    regC x = inC x.1.1.1 x.1.1.2 ((1 - x.2.2) * (1 - x.1.2)) ∧ regC x ∈ Icc (0:ℝ) 1 := by
  have e : regC x = inC x.1.1.1 x.1.1.2 ((1 - x.2.2) * (1 - x.1.2)) := by
    rw [regC, pairC_eq (x := (x.1, 1, x.2.2)) h1]; simp only [one_mul]
  obtain ⟨-, -, c3, c4⟩ := inC_bounds h1.1 h1.2 (merged_mem h2 h3.2)
  exact ⟨e, by rw [e]; exact ⟨c3.le, c4⟩⟩

/-- The magnetic part after the regulator is removed. -/
private noncomputable def regLim (lam : ℝ) (n : E4) (x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ) : ℝ :=
  coefC x.1.1 * (1 - x.2.2) * coefD x.1.1
    * (2 * regC x * (1 - regC x) / (regA n x + regB lam x))

private lemma regLim_restVec {x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ}
    (h1 : x.1.1 ∈ openSq) (h2 : x.1.2 ∈ Ioo (0:ℝ) 1) (h3 : x.2 ∈ openSq) :
    regLim lam restVec x = -2 * ((1 - x.2.2) • ((1 - (1 - x.2.2) * (1 - x.1.2))⁻¹
      * kerD lam (x.1.1, x.2.1, (1 - x.2.2) * (1 - x.1.2)))) := by
  have hy := merged_mem h2 h3.2
  have e1 := outerDelta_restVec (lam := lam) h1 x.1.2 1 x.2.2
  have hs := (one_sub_mul_bounds h1.1 h1.2).1.ne'
  have hv := h1.2.1.ne'
  have e2 : regA restVec x + regB lam x = inDel lam x.1.1.1 x.1.1.2 1 ((1 - x.2.2) * (1 - x.1.2))
      / (x.1.1.2 * (1 - x.1.1.1 * x.1.1.2)) := by
    rw [← e1, mul_div_cancel_left₀ _ (mul_ne_zero hv hs), outerDelta, regA, regB]; ring
  have hD := (inDel_one_pos h1.1 h1.2 hy lam).ne'
  have hy1 : 1 - (1 - x.2.2) * (1 - x.1.2) ≠ 0 := by
    have := hy.2; exact (by linarith : 0 < 1 - (1 - x.2.2) * (1 - x.1.2)).ne'
  rw [regLim, e2, (regC_mem h1 h2 h3).1, kerD, coefC, coefD, smul_eq_mul]
  simp only
  generalize inDel lam x.1.1.1 x.1.1.2 1 ((1 - x.2.2) * (1 - x.1.2)) = D at hD ⊢
  generalize 1 - x.1.1.1 * x.1.1.2 = S at hs ⊢
  generalize inC x.1.1.1 x.1.1.2 ((1 - x.2.2) * (1 - x.1.2)) = c
  generalize (1 - x.2.2) * (1 - x.1.2) = y at hy1 ⊢
  field_simp

private lemma abs_regFactor_le (hl : 0 < lam) (hn : n ∈ nearRest) {x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ}
    (h1 : x.1.1 ∈ openSq) (h2 : x.1.2 ∈ Ioo (0:ℝ) 1) (h3 : x.2 ∈ openSq) :
    coefC x.1.1 * (1 - x.2.2) * coefD x.1.1 * (2 * regC x / (regA n x + regB lam x))
      ≤ 2 * pairBound x := by
  have hy := merged_mem h2 h3.2
  have hle := le_outerDelta (lam := lam) hn h1 ⟨h2.1.le, h2.2.le⟩ ⟨zero_le_one, le_rfl⟩
    ⟨h3.2.1.le, h3.2.2.le⟩ 0
  obtain ⟨s1, -, -, -⟩ := one_sub_mul_bounds h1.1 h1.2
  obtain ⟨-, -, c3, c4⟩ := inC_bounds h1.1 h1.2 hy
  have hv := h1.2.1
  have hB := regB_pos hl h1 h2 h3
  have hA : 0 ≤ regA n x := by rw [regA]; positivity
  have e2 : outerDelta n ((x.1.2 + (1 - x.1.2) * rhoC x.1.1) • restVec) ((1 - x.1.2) * massC lam x.1.1)
      (0 ^ 2) 1 x.2.2 = regA n x + regB lam x := by rw [outerDelta, regA, regB]; ring
  rw [e2, one_pow, one_mul, one_mul] at hle
  have b := bound_three h1.1 h1.2 hy hle h3.1
  have hy1 : 0 < 1 - (1 - x.2.2) * (1 - x.1.2) := by linarith [hy.2]
  have hw1 : 0 < 1 - x.2.2 := by linarith [h3.2.2]
  obtain ⟨d0, d1⟩ := coefD_bounds h1
  rw [(regC_mem h1 h2 h3).1, pairBound, smul_eq_mul, coefC]
  change _ ≤ cubeBound (x.1.1, x.2.1, _) at b
  set B := cubeBound (x.1.1, x.2.1, (1 - x.2.2) * (1 - x.1.2))
  set c := inC x.1.1.1 x.1.1.2 ((1 - x.2.2) * (1 - x.1.2))
  set y := (1 - x.2.2) * (1 - x.1.2)
  set R := regA n x + regB lam x
  have hR : 0 < R := by positivity
  calc _ = 2 * (1 - x.2.2) * coefD x.1.1 * ((1 - y)⁻¹ * ((1 - y) * c
        / (x.1.1.2 * (1 - x.1.1.1 * x.1.1.2) * R))) := by field_simp
    _ ≤ 2 * (1 - x.2.2) * 1 * ((1 - y)⁻¹ * B) := by gcongr
    _ = _ := by ring

/-- **The term in which `k²` cancels the photon propagator.** -/
theorem isMagneticMoment_regulated [CompleteSpace A] (h : EuclideanGamma γ) (hl : 0 < lam) :
    IsMagneticMoment γ (fun L n μ => ∫ k : E4, ∫ p,
      termPair γ (photon L) lam n (fun p => L ^ 2 * coefD p) (fun _ => 0) (k, p) μ
        ∂(volume.restrict unitSq)) ((4 * Real.pi ^ 2 * ∫ x in openCube, kerD lam x : ℝ) : ℂ) := by
  have ham : ∀ L : ℝ, Measurable fun p => L ^ 2 * coefD p := fun L => measurable_coefD.const_mul _
  have hbd : ∀ L : ℝ, ∀ p ∈ openSq, |L ^ 2 * coefD p| ≤ L ^ 2 := fun L p hp => by
    obtain ⟨d0, d1⟩ := coefD_bounds hp
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) d1
  have hb0 : ∀ p ∈ openSq, |(fun _ : ℝ × ℝ => (0:ℝ)) p| ≤ 0 * (1 - p.1) := fun p _ => by simp
  -- the integral over `U`
  have hinner : ∀ L n x, ∫ U in (0:ℝ)..1, pairMag lam L n (fun p => L ^ 2 * coefD p) (fun _ => 0)
      (x.1, U, x.2.2) = coefC x.1.1 * (1 - x.2.2) * coefD x.1.1
        * ∫ U in (0:ℝ)..1, regInt (regA n x) (regB lam x) (regC x) L U := fun L n x => by
    simp only [pairMag_eq_regInt]
    rw [intervalIntegral.integral_const_mul]
  have hAnn : ∀ (n : E4) x, 0 ≤ regA n x := fun n x => by rw [regA]; positivity
  have hfac : ∀ x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ, x.1.1 ∈ openSq → x.2 ∈ openSq →
      0 ≤ coefC x.1.1 * (1 - x.2.2) * coefD x.1.1 := fun x h1 h3 =>
    mul_nonneg (mul_nonneg (coefC_pos h1).le (by linarith [h3.2.2])) (coefD_bounds h1).1
  have hmain := IsMagneticMoment.of_integral (γ := γ) h (κ := pairMeasure)
    (V := fun L n μ => ∫ k : E4, ∫ p, termPair γ (photon L) lam n (fun p => L ^ 2 * coefD p)
      (fun _ => 0) (k, p) μ ∂(volume.restrict unitSq)) (L₀ := 1)
    (Ψ := fun L n x => ((Real.pi ^ 2 * ∫ U in (0:ℝ)..1, pairMag lam L n (fun p => L ^ 2 * coefD p)
      (fun _ => 0) (x.1, U, x.2.2) : ℝ) : ℂ))
    (Ψ₀ := fun n x => ((Real.pi ^ 2 * regLim lam n x : ℝ) : ℂ))
    (b := fun x => Real.pi ^ 2 * (2 * pairBound x)) ?_ ?_
    ((integrable_pairBound.const_mul _).const_mul _) ?_ ?_ ?_
  · refine hmain.congr_value ?_
    have e : ∀ᵐ x ∂pairMeasure, regLim lam restVec x = -2 * ((1 - x.2.2)
        • ((1 - (1 - x.2.2) * (1 - x.1.2))⁻¹
          * kerD lam (x.1.1, x.2.1, (1 - x.2.2) * (1 - x.1.2)))) :=
      ae_pair.mono fun x hx => regLim_restVec hx.1 hx.2.1 hx.2.2
    have hc : ∀ᵐ x ∂((volume.restrict unitSq).prod (volume.restrict unitSq)),
        (1 - x.2.2) • ((1 - x.2.2)⁻¹ * kerD lam x) = kerD lam x := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_mem_unitSq] with x hx
      have : 1 - x.2.2 ≠ 0 := by have := hx.2.2; exact (by linarith : 0 < 1 - x.2.2).ne'
      rw [smul_eq_mul, mul_inv_cancel_left₀ this]
    have hi := integrableOn_kerD lam
    rw [IntegrableOn, volume_restrict_openCube] at hi
    rw [integral_complex_ofReal, integral_const_mul, integral_congr_ae e, integral_const_mul,
      integral_merge (F := fun x => (1 - x.2.2)⁻¹ * kerD lam x) (ν := volume.restrict unitSq)
        (hi.congr (hc.mono fun x hx => hx.symm)), integral_congr_ae hc, ← volume_restrict_openCube]
    push_cast; ring
  · intro n hn L hL
    have hL0 : 0 < L := by linarith
    have hint := integrable_pairMag hl hL0 hn (ham L) measurable_const (by positivity) le_rfl
      (hbd L) hb0
    refine (hasMagneticPart_termPair h hl hL0 hn (ham L) measurable_const (by positivity) le_rfl
      (hbd L) hb0).2.congr ?_
    rw [integral_complex_ofReal, integral_const_mul, integral_dummy hint]
  · intro L n
    have h1 : Measurable fun z : (((ℝ × ℝ) × ℝ) × ℝ × ℝ) × ℝ =>
        pairMag lam L n (fun p => L ^ 2 * coefD p) (fun _ => 0) (z.1.1, z.2, z.1.2.2) :=
      (measurable_pairMag lam L n (ham L) measurable_const).comp (by fun_prop)
    have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 1)))
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact (Complex.measurable_ofReal.comp (h2.measurable.const_mul _)).aestronglyMeasurable
  · intro n hn L hL
    have hL0 : 0 < L := by linarith
    filter_upwards [ae_pair] with x ⟨h1, h2, h3⟩
    have hB := regB_pos hl h1 h2 h3
    have b1 := abs_integral_regInt_le (hAnn n x) hB hL0 (regC_mem h1 h2 h3).2
    have b2 := abs_regFactor_le hl hn h1 h2 h3
    have hf := hfac x h1 h3
    rw [hinner, Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity), norm_mul,
      Real.norm_of_nonneg hf, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left b1 hf).trans b2) (by positivity)
  · intro n hn
    filter_upwards [ae_pair] with x ⟨h1, h2, h3⟩
    have ht := tendsto_integral_regInt (hAnn n x) (regB_pos hl h1 h2 h3) (regC_mem h1 h2 h3).2
    simp only [hinner]
    exact (continuous_ofReal.tendsto _).comp ((ht.const_mul _).const_mul _)
  · filter_upwards [ae_pair] with x ⟨h1, h2, h3⟩
    have hc : Continuous fun n : E4 => regA n x := by simp only [regA, outerN]; fun_prop
    have hB := regB_pos hl h1 h2 h3
    have h4 := ((hc.tendsto restVec).mono_left (nhdsWithin_le_nhds
      (s := {n : E4 | ‖n‖ = 1 ∧ n ≠ restVec}))).add_const (regB lam x)
    have h5 : regA restVec x + regB lam x ≠ 0 := by have := hAnn restVec x; positivity
    refine (continuous_ofReal.tendsto _).comp (Tendsto.const_mul _ (Tendsto.const_mul _ ?_))
    exact tendsto_const_nhds.div h4 h5

end KarplusKroll
