/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.OuterSquare
import KarplusKroll.ForMathlib.MeasureTheory.Integral.FeynmanParameters
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The outer loop with two electron denominators and the inner loop

In diagram IIc the outer loop contains the denominators of two electrons and the one of the inner
loop, which depends on parameters `p`. The second electron and the inner loop are combined with
Feynman's trick, `1/(ab) = ∫ dt (ta + (1-t)b)⁻²`.

## Main statements

* `KarplusKroll.HasMagneticPart.family`: the magnetic part of an integral over parameters.
* `KarplusKroll.hasMagneticPart_pair`: the outer loop with three electron-like denominators.
* `KarplusKroll.IsMagneticMoment.of_integral`: the limits of the regulator and of the momentum
  transfer under an integral over parameters.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {γ : Fin 4 → A} {n : E4}

/-- The magnetic part of a loop integral of an integral over parameters. -/
lemma HasMagneticPart.family {P : Type*} [MeasurableSpace P] {ν : Measure P} [SFinite ν]
    {Φ : E4 × P → Fin 4 → A} {g : P → ℂ}
    (hj : ∀ μ, Integrable (fun x => Φ x μ) (volume.prod ν))
    (hp : ∀ᵐ p ∂ν, HasMagneticPart γ n (fun μ => ∫ k : E4, Φ (k, p) μ) (g p))
    (hg : Integrable g ν) :
    HasMagneticPart γ n (fun μ => ∫ k : E4, ∫ p, Φ (k, p) μ ∂ν) (∫ p, g p ∂ν) := by
  have e : ∀ μ, ∫ k : E4, ∫ p, Φ (k, p) μ ∂ν = ∫ p, (∫ k : E4, Φ (k, p) μ) ∂ν := fun μ =>
    integral_integral_swap (hj μ)
  simp only [e]
  exact HasMagneticPart.integral hp (fun μ => (hj μ).integral_prod_right) hg

omit [CompleteSpace A] in
/-- **The limits under the integral.** If the magnetic part is an integral over parameters with an
integrable bound, the limits of the regulator and of the momentum transfer may be taken under the
integral. -/
theorem IsMagneticMoment.of_integral (h : EuclideanGamma γ) {X : Type*} [MeasurableSpace X]
    {κ : Measure X} {V : ℝ → E4 → Fin 4 → A} {Ψ : ℝ → E4 → X → ℂ} {Ψ₀ : E4 → X → ℂ} {b : X → ℝ}
    {L₀ : ℝ} (hV : ∀ n ∈ nearRest, ∀ L, L₀ ≤ L → HasMagneticPart γ n (V L n) (∫ x, Ψ L n x ∂κ))
    (hm : ∀ L n, AEStronglyMeasurable (Ψ L n) κ) (hb : Integrable b κ)
    (hle : ∀ n ∈ nearRest, ∀ L, L₀ ≤ L → ∀ᵐ x ∂κ, ‖Ψ L n x‖ ≤ b x)
    (hL : ∀ n ∈ nearRest, ∀ᵐ x ∂κ, Tendsto (Ψ · n x) atTop (𝓝 (Ψ₀ n x)))
    (hn : ∀ᵐ x ∂κ, Tendsto (Ψ₀ · x) softLimit (𝓝 (Ψ₀ restVec x))) :
    IsMagneticMoment γ V (-2 * ∫ x, Ψ₀ restVec x ∂κ) := by
  have hm₀ : ∀ n ∈ nearRest, AEStronglyMeasurable (Ψ₀ n) κ := fun n hn =>
    aestronglyMeasurable_of_tendsto_ae atTop (fun L => hm L n) (hL n hn)
  have hle₀ : ∀ n ∈ nearRest, ∀ᵐ x ∂κ, ‖Ψ₀ n x‖ ≤ b x := fun n hn => by
    have h1 : ∀ᵐ x ∂κ, ∀ j : ℕ, ‖Ψ (max L₀ j) n x‖ ≤ b x :=
      ae_all_iff.2 fun j => hle n hn _ (le_max_left _ _)
    filter_upwards [h1, hL n hn] with x hx hx'
    have ht : Tendsto (fun j : ℕ => max L₀ (j : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun j => le_max_right _ _) tendsto_natCast_atTop_atTop
    exact le_of_tendsto (hx'.comp ht).norm (Eventually.of_forall hx)
  refine IsMagneticMoment.of_magneticPart h (g := fun L n => ∫ x, Ψ L n x ∂κ)
    (G := fun n => ∫ x, Ψ₀ n x ∂κ) ?_ ?_
  · filter_upwards [eventually_nearRest] with n hn
    refine ⟨(eventually_ge_atTop L₀).mono fun L hL => hV n hn L hL, ?_⟩
    exact tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall fun L => hm L n)
      ((eventually_ge_atTop L₀).mono fun L hL => hle n hn L hL) hb (hL n hn)
  · exact tendsto_integral_filter_of_dominated_convergence b
      (eventually_nearRest.mono hm₀) (eventually_nearRest.mono hle₀) hb hn

/-! ## Feynman's trick for the second electron and the inner loop -/

/-- The combined denominator. -/
lemma segment_shiftDen (ρ M t : ℝ) (k : E4) :
    (t * shiftDen restVec 0 k + (1 - t) * shiftDen (ρ • restVec) M k : ℂ)
      = shiftDen ((t + (1 - t) * ρ) • restVec) ((1 - t) * M) k := by
  simp only [shiftDen, real_inner_smul_left]; push_cast; ring

private lemma norm_segment_ge {a b : ℂ} (hab : 0 ≤ a.re * b.re + a.im * b.im) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    (t * ‖a‖ + (1 - t) * ‖b‖) ^ 2 ≤ 2 * ‖(t * a + (1 - t) * b : ℂ)‖ ^ 2 := by
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have e1 : (t * a + (1 - t) * b : ℂ).re = t * a.re + (1 - t) * b.re := by simp
  have e2 : (t * a + (1 - t) * b : ℂ).im = t * a.im + (1 - t) * b.im := by simp
  have e : ‖(t * a + (1 - t) * b : ℂ)‖ ^ 2 = t ^ 2 * ‖a‖ ^ 2 + (1 - t) ^ 2 * ‖b‖ ^ 2
      + 2 * (t * (1 - t)) * (a.re * b.re + a.im * b.im) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply,
      normSq_apply, e1, e2]
    ring
  have h2 : 0 ≤ 2 * (t * (1 - t)) * (a.re * b.re + a.im * b.im) :=
    mul_nonneg (mul_nonneg zero_le_two (mul_nonneg ht.1 h1)) hab
  rw [e]
  nlinarith [sq_nonneg (t * ‖a‖ - (1 - t) * ‖b‖)]

private lemma continuousOn_segment {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ContinuousOn (fun t : ℝ => ((t * a + (1 - t) * b : ℂ) ^ 2)⁻¹) (Icc 0 1) := by
  refine ContinuousOn.inv₀ (by fun_prop) fun t ht => pow_ne_zero 2 fun h0 => ?_
  have e1 : (t * a + (1 - t) * b : ℂ).re = t * a.re + (1 - t) * b.re := by simp
  have h1 : 0 < t * a.re + (1 - t) * b.re := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; simpa using hb
    · have := mul_pos h ha
      have := mul_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) hb.le
      linarith
  rw [← e1, h0, zero_re] at h1
  exact lt_irrefl _ h1

/-- The integral over the norm of the combined denominator. -/
private lemma integral_norm_segment_le {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hab : 0 ≤ a.re * b.re + a.im * b.im) :
    ∫ t in Icc (0:ℝ) 1, ‖((t * a + (1 - t) * b : ℂ) ^ 2)⁻¹‖ ≤ 2 * (‖a‖⁻¹ * ‖b‖⁻¹) := by
  have ha' : 0 < ‖a‖ := ha.trans_le (re_le_norm a)
  have hb' : 0 < ‖b‖ := hb.trans_le (re_le_norm b)
  have e : ∫ t in Icc (0:ℝ) 1, ((t * ‖a‖ + (1 - t) * ‖b‖) ^ 2)⁻¹ = ‖a‖⁻¹ * ‖b‖⁻¹ := by
    have h := integral_inv_sq_segment (a := (‖a‖ : ℂ)) (b := (‖b‖ : ℂ)) (by simpa using ha') (by simpa using hb')
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, ← mul_inv]
    have e2 : ∀ t : ℝ, ((t * ‖a‖ + (1 - t) * ‖b‖ : ℂ) ^ 2)⁻¹
        = (((t * ‖a‖ + (1 - t) * ‖b‖) ^ 2)⁻¹ : ℝ) := fun t => by push_cast; rfl
    simp only [e2, intervalIntegral.integral_ofReal] at h
    exact_mod_cast h
  have hc : ContinuousOn (fun t : ℝ => ((t * ‖a‖ + (1 - t) * ‖b‖) ^ 2)⁻¹) (Icc 0 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
    have : 0 < t * ‖a‖ + (1 - t) * ‖b‖ := by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]; simpa using hb'
      · have := mul_pos h ha'
        have := mul_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) hb'.le
        linarith
    positivity
  rw [← e, ← integral_const_mul]
  refine setIntegral_mono_on ((continuousOn_segment ha hb).norm.integrableOn_compact isCompact_Icc)
    ((continuousOn_const.mul hc).integrableOn_compact isCompact_Icc) measurableSet_Icc fun t ht => ?_
  have h1 := norm_segment_ge hab ht
  have h2 : 0 < t * ‖a‖ + (1 - t) * ‖b‖ := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; simpa using hb'
    · have := mul_pos h ha'
      have := mul_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) hb'.le
      linarith
  have h3 : 0 < ‖(t * a + (1 - t) * b : ℂ)‖ ^ 2 := by
    have := pow_pos h2 2; linarith
  rw [norm_inv, norm_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h3 (by positivity)]
  linarith

/-- **The outer loop with two electron denominators and the one of the inner loop.** The photon
propagator `W` and the weight `c` satisfy bounds that make the integrals converge absolutely. The
hypothesis `hfix` is the result for fixed parameters, with the squared denominator. -/
theorem hasMagneticPart_pair {P : Type*} [MeasurableSpace P] {ν : Measure P} [SFinite ν]
    (hn : ‖n‖ = 1) {W : E4 → ℂ} (hW : Measurable W) {M ρ : P → ℝ} (hMm : Measurable M)
    (hρm : Measurable ρ) (hM : ∀ᵐ p ∂ν, 0 < M p) (hρ : ∀ᵐ p ∂ν, 0 ≤ ρ p) {c : P → ℂ}
    {Num : P → Fin 4 → QuadPoly A}
    (hm : ∀ μ, AEStronglyMeasurable (fun x : E4 × P =>
      c x.2 • (Num x.2 μ).eval fun i => (x.1 i : ℂ)) (volume.prod ν))
    {b : P → ℝ} (hb : Integrable b ν) {C : Fin 4 → ℝ}
    (hle : ∀ μ, ∀ᵐ p ∂ν, ∀ k : E4, k ≠ 0 → ‖W k‖ * ‖c p • (Num p μ).eval fun i => (k i : ℂ)‖
      * ‖shiftDen (ρ p • restVec) (M p) k‖⁻¹ ≤ C μ * b p * (1 + ‖k‖)⁻¹)
    {g : P × ℝ → ℂ}
    (hfix : ∀ᵐ x ∂(ν.prod (volume.restrict (Icc (0:ℝ) 1))), HasMagneticPart γ n
      (fun μ => ∫ k : E4, (W k * (shiftDen n 0 k
        * shiftDen ((x.2 + (1 - x.2) * ρ x.1) • restVec) ((1 - x.2) * M x.1) k ^ 2)⁻¹)
          • (Num x.1 μ).eval fun i => (k i : ℂ)) (g x))
    (hg : Integrable (fun x => c x.1 * g x) (ν.prod (volume.restrict (Icc (0:ℝ) 1)))) :
    (∀ μ, Integrable (fun x : E4 × P => (W x.1 * (shiftDen n 0 x.1 * shiftDen restVec 0 x.1
        * shiftDen (ρ x.2 • restVec) (M x.2) x.1)⁻¹) • c x.2 • (Num x.2 μ).eval fun i => (x.1 i : ℂ))
      (volume.prod ν)) ∧
    HasMagneticPart γ n (fun μ => ∫ k : E4, ∫ p, (W k * (shiftDen n 0 k * shiftDen restVec 0 k
        * shiftDen (ρ p • restVec) (M p) k)⁻¹) • c p • (Num p μ).eval (fun i => (k i : ℂ)) ∂ν)
      (∫ x, c x.1 * g x ∂(ν.prod (volume.restrict (Icc (0:ℝ) 1)))) := by
  set τ : Measure ℝ := volume.restrict (Icc 0 1)
  set Q : P → E4 → ℂ := fun p => shiftDen (ρ p • restVec) (M p)
  set F : Fin 4 → E4 × P → A := fun μ x => (W x.1 * (shiftDen n 0 x.1)⁻¹)
    • c x.2 • (Num x.2 μ).eval fun i => (x.1 i : ℂ)
  set Φ : E4 × P × ℝ → Fin 4 → A := fun x μ =>
    ((x.2.2 * shiftDen restVec 0 x.1 + (1 - x.2.2) * Q x.2.1 x.1 : ℂ) ^ 2)⁻¹ • F μ (x.1, x.2.1)
  have hQm : Measurable fun x : E4 × P => Q x.2 x.1 := by
    simp only [Q, shiftDen]; fun_prop
  have hDm : ∀ N : E4, Measurable fun k : E4 => shiftDen N 0 k := fun N => by
    unfold shiftDen; fun_prop
  have hFm : ∀ μ, AEStronglyMeasurable (F μ) (volume.prod ν) := fun μ =>
    AEStronglyMeasurable.smul (Measurable.aestronglyMeasurable
      ((hW.comp measurable_fst).mul ((hDm n).comp measurable_fst).inv)) (hm μ)
  -- facts for almost all momenta and parameters
  have hk : ∀ᵐ x : E4 × P ∂(volume.prod ν), x.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)
  have hM' : ∀ᵐ x : E4 × P ∂(volume.prod ν), 0 < M x.2 := Measure.quasiMeasurePreserving_snd.ae hM
  have hρ' : ∀ᵐ x : E4 × P ∂(volume.prod ν), 0 ≤ ρ x.2 := Measure.quasiMeasurePreserving_snd.ae hρ
  have hD2 : ∀ k : E4, k ≠ 0 → 0 < (shiftDen restVec 0 k).re := fun k hk => by
    rw [shiftDen_re, add_zero]; have := norm_pos_iff.2 hk; positivity
  have hQre : ∀ k p, 0 < M p → 0 < (Q p k).re := fun k p hp => by
    simp only [Q]; rw [shiftDen_re]; positivity
  have him : ∀ k p, 0 < M p → 0 ≤ ρ p →
      0 ≤ (shiftDen restVec 0 k).re * (Q p k).re + (shiftDen restVec 0 k).im * (Q p k).im :=
    fun k p hp hr => by
      have e1 : (shiftDen restVec 0 k).im = -(2 * ⟪restVec, k⟫) := by simp [shiftDen]; norm_cast
      have e2 : (Q p k).im = -(2 * (ρ p * ⟪restVec, k⟫)) := by
        simp [Q, shiftDen, real_inner_smul_left]; norm_cast
      have h1 := (hQre k p hp).le
      rw [e1, e2]
      have h2 : 0 ≤ (shiftDen restVec 0 k).re := by rw [shiftDen_re, add_zero]; positivity
      have h3 : 0 ≤ ρ p * ⟪restVec, k⟫ ^ 2 := by positivity
      nlinarith [mul_nonneg h2 h1]
  -- the integral over `t` of the norm
  have hJ : ∀ μ, Integrable (fun x : (E4 × P) × ℝ =>
      ((x.2 * shiftDen restVec 0 x.1.1 + (1 - x.2) * Q x.1.2 x.1.1 : ℂ) ^ 2)⁻¹ • F μ x.1)
      ((volume.prod ν).prod τ) := fun μ => by
    have hΦm : AEStronglyMeasurable (fun x : (E4 × P) × ℝ =>
        ((x.2 * shiftDen restVec 0 x.1.1 + (1 - x.2) * Q x.1.2 x.1.1 : ℂ) ^ 2)⁻¹ • F μ x.1)
        ((volume.prod ν).prod τ) := by
      refine AEStronglyMeasurable.smul (Measurable.aestronglyMeasurable ?_) (hFm μ).comp_fst
      have h1 : Measurable fun x : (E4 × P) × ℝ => shiftDen restVec 0 x.1.1 :=
        (hDm restVec).comp (measurable_fst.comp measurable_fst)
      have h2 : Measurable fun x : (E4 × P) × ℝ => Q x.1.2 x.1.1 := hQm.comp measurable_fst
      have h3 : Measurable fun x : (E4 × P) × ℝ => (x.2 : ℂ) :=
        Complex.measurable_ofReal.comp measurable_snd
      exact (((h3.mul h1).add ((measurable_const.sub h3).mul h2)).pow_const 2).inv
    refine (integrable_prod_iff hΦm).2 ⟨?_, ?_⟩
    · filter_upwards [hk, hM'] with x hx hM
      exact (((continuousOn_segment (hD2 _ hx) (hQre _ _ hM)).integrableOn_compact
        isCompact_Icc).smul_const (F μ x))
    · refine (((integrable_loopWeight hn).mul_prod hb).const_mul (2 * C μ)).mono'
        hΦm.norm.integral_prod_right' ?_
      filter_upwards [hk, hM', hρ', Measure.quasiMeasurePreserving_snd.ae (hle μ)]
        with x hx hM hρ hle
      have h1 := integral_norm_segment_le (hD2 _ hx) (hQre _ _ hM) (him x.1 x.2 hM hρ)
      have h2 := hle x.1 hx
      simp only [norm_smul, integral_mul_const]
      rw [Real.norm_of_nonneg (by positivity)]
      have h3 : ‖F μ x‖ = ‖shiftDen n 0 x.1‖⁻¹
          * (‖W x.1‖ * ‖c x.2 • (Num x.2 μ).eval fun i => (x.1 i : ℂ)‖) := by
        simp only [F]; rw [norm_smul, norm_mul, norm_inv]; ring
      calc _ ≤ 2 * (‖shiftDen restVec 0 x.1‖⁻¹ * ‖Q x.2 x.1‖⁻¹) * ‖F μ x‖ := by gcongr
        _ = 2 * (‖shiftDen n 0 x.1‖⁻¹ * ‖shiftDen restVec 0 x.1‖⁻¹)
            * (‖W x.1‖ * ‖c x.2 • (Num x.2 μ).eval fun i => (x.1 i : ℂ)‖ * ‖Q x.2 x.1‖⁻¹) := by
          rw [h3]; ring
        _ ≤ 2 * (‖shiftDen n 0 x.1‖⁻¹ * ‖shiftDen restVec 0 x.1‖⁻¹)
            * (C μ * b x.2 * (1 + ‖x.1‖)⁻¹) := by gcongr
        _ = 2 * (‖shiftDen n 0 x.1‖⁻¹ * ‖shiftDen restVec 0 x.1‖⁻¹ * (1 + ‖x.1‖)⁻¹)
            * (C μ * b x.2) := by ring
        _ ≤ 2 * loopWeight n x.1 * (C μ * b x.2) := by
          have h4 : 0 ≤ C μ * b x.2 := by
            by_contra h
            have h5 : C μ * b x.2 * (1 + ‖x.1‖)⁻¹ < 0 :=
              mul_neg_of_neg_of_pos (not_le.1 h) (by positivity)
            have h6 : 0 ≤ ‖W x.1‖ * ‖c x.2 • (Num x.2 μ).eval fun i => (x.1 i : ℂ)‖
              * ‖shiftDen (ρ x.2 • restVec) (M x.2) x.1‖⁻¹ := by positivity
            linarith
          gcongr
          exact inv_mul_inv_le_loopWeight n x.1
        _ = _ := by ring
  have hseg : ∀ k p, k ≠ 0 → 0 < M p → ∫ t, ((t * shiftDen restVec 0 k + (1 - t) * Q p k : ℂ) ^ 2)⁻¹
      ∂τ = (shiftDen restVec 0 k * Q p k)⁻¹ := fun k p hk hp => by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact integral_inv_sq_segment (hD2 k hk) (hQre k p hp)
  have eF : ∀ μ k p, (shiftDen restVec 0 k * Q p k)⁻¹ • F μ (k, p) = (W k * (shiftDen n 0 k
      * shiftDen restVec 0 k * Q p k)⁻¹) • c p • (Num p μ).eval fun i => (k i : ℂ) :=
    fun μ k p => by
      simp only [F]; rw [smul_smul]; congr 1; simp only [mul_inv]; ring
  constructor
  · intro μ
    refine (hJ μ).integral_prod_left.congr ?_
    filter_upwards [hk, hM'] with x hx hM
    rw [integral_smul_const, hseg _ _ hx hM]
    exact eF μ x.1 x.2
  -- the order of the integrals
  have hJ' : ∀ μ, Integrable (fun x => Φ x μ) (volume.prod (ν.prod τ)) := fun μ => by
    have := (measurePreserving_prodAssoc (volume : Measure E4) ν τ).symm.integrable_comp_of_integrable
      (hJ μ)
    exact this
  have hfam := HasMagneticPart.family (γ := γ) (n := n) (ν := ν.prod τ) (Φ := Φ)
    (g := fun x => c x.1 * g x) hJ' (hfix.mono fun x hx => ?_) hg
  · convert hfam using 1
    funext μ
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : E4), (hJ' μ).prod_right_ae] with k hk hi
    rw [integral_prod _ hi]
    refine integral_congr_ae (hM.mono fun p hp => ?_)
    simp only [Φ]
    rw [integral_smul_const, hseg k p hk hp, eF]
  · convert hx.smul (c x.1) using 1
    funext μ
    rw [Pi.smul_apply, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [Φ, F, Q]
    rw [← segment_shiftDen, smul_smul, smul_smul, smul_smul]
    congr 1
    simp only [mul_inv]; ring

end KarplusKroll
