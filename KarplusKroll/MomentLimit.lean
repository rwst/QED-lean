/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.OuterNumerator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The magnetic moment as an integral over parameters

The regulator of the outer photon is removed, and then the momentum transfer tends to zero. Both
limits are taken under the integral over the parameters, with one integrable bound.

## Main statements

* `KarplusKroll.isMagneticMoment_of_family`: the magnetic moment of an outer loop whose inner loop
  is an integral over parameters.
* `KarplusKroll.IsMagneticMoment.add`, `KarplusKroll.IsMagneticMoment.smul`.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

section Linear

variable {A : Type*} [Ring A] [Algebra ℂ A] {γ : Fin 4 → A} {V W : ℝ → E4 → Fin 4 → A} {m m' : ℂ}

/-- The magnetic moment in terms of the magnetic part. -/
lemma IsMagneticMoment.of_magneticPart (h : EuclideanGamma γ) {g : ℝ → E4 → ℂ} {G : E4 → ℂ}
    (h1 : ∀ᶠ n in softLimit, (∀ᶠ L in atTop, HasMagneticPart γ n (V L n) (g L n)) ∧
      Tendsto (g · n) atTop (𝓝 (G n))) (h2 : Tendsto G softLimit (𝓝 m)) :
    IsMagneticMoment γ V (-2 * m) := by
  refine ⟨fun L n => -2 * g L n, fun n => -2 * G n, ?_, h2.const_mul _⟩
  filter_upwards [h1, self_mem_nhdsWithin] with n ⟨hn, ht⟩ ⟨hn1, _⟩
  exact ⟨hn.mono fun L hL => hL.hasFormFactors h hn1, ht.const_mul _⟩

lemma HasFormFactors.add {n : E4} {V W : Fin 4 → A} {F₁ F₂ H F₁' F₂' H' : ℂ}
    (hV : HasFormFactors γ n V F₁ F₂ H) (hW : HasFormFactors γ n W F₁' F₂' H') :
    HasFormFactors γ n (V + W) (F₁ + F₁') (F₂ + F₂') (H + H') := fun μ => by
  rw [Pi.add_apply, mul_add, add_mul, hV, hW, ← add_mul, ← mul_add]
  congr 2; module

lemma HasFormFactors.smul {n : E4} {V : Fin 4 → A} {F₁ F₂ H : ℂ} (c : ℂ)
    (hV : HasFormFactors γ n V F₁ F₂ H) :
    HasFormFactors γ n (c • V) (c * F₁) (c * F₂) (c * H) := fun μ => by
  rw [Pi.smul_apply, mul_smul_comm, smul_mul_assoc, hV, ← smul_mul_assoc, ← mul_smul_comm]
  congr 2; module

lemma IsMagneticMoment.add (hV : IsMagneticMoment γ V m) (hW : IsMagneticMoment γ W m') :
    IsMagneticMoment γ (V + W) (m + m') := by
  obtain ⟨F, G, h1, h2⟩ := hV
  obtain ⟨F', G', h1', h2'⟩ := hW
  refine ⟨F + F', G + G', ?_, h2.add h2'⟩
  filter_upwards [h1, h1'] with n ⟨hn, ht⟩ ⟨hn', ht'⟩
  refine ⟨?_, ht.add ht'⟩
  filter_upwards [hn, hn'] with L ⟨_, _, e⟩ ⟨_, _, e'⟩
  exact ⟨_, _, e.add e'⟩

lemma IsMagneticMoment.smul (c : ℂ) (hV : IsMagneticMoment γ V m) :
    IsMagneticMoment γ (c • V) (c * m) := by
  obtain ⟨F, G, h1, h2⟩ := hV
  refine ⟨c • F, c • G, ?_, h2.const_mul c⟩
  filter_upwards [h1] with n ⟨hn, ht⟩
  refine ⟨?_, ht.const_mul c⟩
  filter_upwards [hn] with L ⟨_, _, e⟩
  exact ⟨_, _, e.smul c⟩

lemma IsMagneticMoment.congr_value (hV : IsMagneticMoment γ V m) (h : m = m') :
    IsMagneticMoment γ V m' := h ▸ hV

/-- Only the values for large regulators and on-shell momenta matter. -/
lemma IsMagneticMoment.congr (hV : IsMagneticMoment γ V m)
    (h : ∀ᶠ n in softLimit, ∀ᶠ L in atTop, W L n = V L n) : IsMagneticMoment γ W m := by
  obtain ⟨F, G, h1, h2⟩ := hV
  refine ⟨F, G, ?_, h2⟩
  filter_upwards [h1, h] with n ⟨hn, ht⟩ he
  refine ⟨?_, ht⟩
  filter_upwards [hn, he] with L hL e
  rwa [e]

end Linear

/-- Unit vectors that form an acute angle with the time axis. -/
@[expose] def nearRest : Set E4 := {n | ‖n‖ = 1 ∧ 0 ≤ ⟪n, restVec⟫}

lemma eventually_nearRest : ∀ᶠ n in softLimit, n ∈ nearRest := by
  have h1 : ∀ᶠ n : E4 in 𝓝 restVec, 0 < ⟪n, restVec⟫ := by
    have hc : Continuous fun n : E4 => ⟪n, restVec⟫ := by fun_prop
    refine hc.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds ?_)
    rw [mem_Ioi, real_inner_self_eq_norm_sq, norm_restVec]; norm_num
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1, self_mem_nhdsWithin] with n hn ⟨h, _⟩
  exact ⟨h, hn.le⟩

lemma restVec_mem_nearRest : restVec ∈ nearRest := by
  refine ⟨norm_restVec, ?_⟩
  rw [real_inner_self_eq_norm_sq]; positivity

lemma ne_zero_of_mem_nearRest {n : E4} (hn : n ∈ nearRest) : n ≠ 0 := by
  rintro rfl; simpa using hn.1

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {γ : Fin 4 → A}

private lemma tendsto_invDelta {N₁ N₂ : E4} {M lam u v : ℝ} (hu : u < 1) :
    Tendsto (fun L => invDelta N₁ N₂ M lam L u v) atTop
      (𝓝 (outerDelta N₁ N₂ M (lam ^ 2) u v)⁻¹) := by
  have h1 : Tendsto (fun L : ℝ => outerDelta N₁ N₂ M (L ^ 2) u v) atTop atTop := by
    simp only [outerDelta, ← add_assoc]
    exact tendsto_atTop_add_const_left _ _
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by linarith))
  simpa [invDelta] using tendsto_const_nhds.sub h1.inv_tendsto_atTop

/-- **The magnetic moment of an outer loop.** The inner loop is an integral over parameters `p` with
weight `c p`, denominator `k² - 2iρ(p) e·k + M(p)` and a numerator with magnetic part `g p`. With an
integrable bound `b` the limits of the regulator and of the momentum transfer are the values under
the integral. -/
theorem isMagneticMoment_of_family (h : EuclideanGamma γ) {P : Type*} [MeasurableSpace P]
    {ν : Measure P} [SFinite ν] {lam : ℝ} (hl : 0 < lam) {M ρ : P → ℝ} (hMm : Measurable M)
    (hρm : Measurable ρ) (hM : ∀ᵐ p ∂ν, 0 < M p) {c : P → ℂ} {Num : E4 → P → Fin 4 → QuadPoly A}
    {g : P → ℝ × ℝ → ℂ}
    (hj : ∀ n ∈ nearRest, ∀ L, lam ≤ L → ∀ μ, Integrable (fun x : E4 × P => c x.2 •
      (photonReg lam L x.1 * (shiftDen n 0 x.1 * shiftDen (ρ x.2 • restVec) (M x.2) x.1)⁻¹)
        • (Num n x.2 μ).eval fun i => (x.1 i : ℂ)) (volume.prod ν))
    (hg : ∀ p, Continuous (g p))
    (hgm : AEStronglyMeasurable (fun x : P × ℝ × ℝ => c x.1 * ((x.2.1 : ℂ) * g x.1 x.2))
      (ν.prod (volume.restrict unitSq)))
    (hv : ∀ n ∈ nearRest, ∀ᵐ p ∂ν, ∀ q ∈ unitSq, HasMagneticPart γ n
      (fun μ => (Num n p μ).eval fun i => I * outerN n (ρ p • restVec) q.1 q.2 i) (g p q))
    (ht : ∀ n ∈ nearRest, ∀ᵐ p ∂ν, HasMagneticPart γ n (fun μ => (Num n p μ).trace) 0)
    {b : P × ℝ × ℝ → ℝ} (hb : Integrable b (ν.prod (volume.restrict unitSq)))
    (hle : ∀ᵐ x ∂(ν.prod (volume.restrict unitSq)), ∀ n ∈ nearRest,
      ‖c x.1 * ((x.2.1 : ℂ) * g x.1 x.2)‖
        * (outerDelta n (ρ x.1 • restVec) (M x.1) (lam ^ 2) x.2.1 x.2.2)⁻¹ ≤ b x) :
    IsMagneticMoment γ (fun L n μ => ∫ k : E4, ∫ p, c p •
        (photonReg lam L k * (shiftDen n 0 k * shiftDen (ρ p • restVec) (M p) k)⁻¹)
          • ((Num n p μ).eval fun i => (k i : ℂ)) ∂ν)
      (-2 * (Real.pi ^ 2 * ∫ x, c x.1 * ((x.2.1 : ℂ) * g x.1 x.2)
        * ((outerDelta restVec (ρ x.1 • restVec) (M x.1) (lam ^ 2) x.2.1 x.2.2)⁻¹ : ℝ)
          ∂(ν.prod (volume.restrict unitSq)))) := by
  set κ := ν.prod (volume.restrict unitSq)
  -- facts that hold almost everywhere
  have hM' : ∀ᵐ x ∂κ, 0 < M x.1 := Measure.quasiMeasurePreserving_fst.ae hM
  have hq' : ∀ᵐ x ∂κ, x.2 ∈ unitSq :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc))
  have hq1 : ∀ᵐ x ∂κ, x.2.1 ≠ 1 := by
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun q : ℝ × ℝ => q.1 ≠ 1)
      (ae_restrict_of_ae ?_)
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 1)
  have hΔm : ∀ (n : E4) (s : ℝ), Measurable fun x : P × ℝ × ℝ =>
      outerDelta n (ρ x.1 • restVec) (M x.1) s x.2.1 x.2.2 := fun n s => by
    simp only [outerDelta, outerN]; fun_prop
  have hbound : ∀ n ∈ nearRest, ∀ L, lam ≤ L → ∀ᵐ x ∂κ, ‖c x.1 * ((x.2.1 : ℂ) * g x.1 x.2)
      * (invDelta n (ρ x.1 • restVec) (M x.1) lam L x.2.1 x.2.2 : ℝ)‖ ≤ b x := fun n hn L hL => by
    filter_upwards [hM', hq', hle] with x hx hq hle
    obtain ⟨h1, h2⟩ := invDelta_nonneg_le (N₂ := ρ x.1 • restVec) (ne_zero_of_mem_nearRest hn) hl hL
      hx hq.1 hq.2
    rw [norm_mul _ ((_ : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg h1]
    exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans (hle n hn)
  have hint : ∀ n ∈ nearRest, ∀ L, lam ≤ L → Integrable (fun x : P × ℝ × ℝ =>
      c x.1 * ((x.2.1 : ℂ) * g x.1 x.2)
        * (invDelta n (ρ x.1 • restVec) (M x.1) lam L x.2.1 x.2.2 : ℝ)) κ := fun n hn L hL =>
    hb.mono' (hgm.mul (continuous_ofReal.measurable.comp
      (((hΔm n _).inv).sub (hΔm n _).inv)).aestronglyMeasurable) (hbound n hn L hL)
  refine (IsMagneticMoment.of_magneticPart h
    (g := fun L n => Real.pi ^ 2 * ∫ x, c x.1 * ((x.2.1 : ℂ) * g x.1 x.2)
        * (invDelta n (ρ x.1 • restVec) (M x.1) lam L x.2.1 x.2.2 : ℝ) ∂κ)
    (G := fun n => Real.pi ^ 2 * ∫ x, c x.1 * ((x.2.1 : ℂ) * g x.1 x.2)
        * ((outerDelta n (ρ x.1 • restVec) (M x.1) (lam ^ 2) x.2.1 x.2.2)⁻¹ : ℝ) ∂κ) ?_ ?_)
  · filter_upwards [eventually_nearRest] with n hn
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_ge_atTop lam] with L hL
      have hi := hint n hn L hL
      have e : ∀ p, ∫ q in unitSq, c p * ((q.1 : ℂ) * g p q)
          * (invDelta n (ρ p • restVec) (M p) lam L q.1 q.2 : ℝ)
          = c p * ∫ q in unitSq, (q.1 : ℂ) * g p q
            * invDelta n (ρ p • restVec) (M p) lam L q.1 q.2 := fun p => by
        rw [← integral_const_mul]; simp only [mul_assoc]
      have hi' := hi.integral_prod_left
      simp only [e] at hi'
      have hmain := hasMagneticPart_outer (γ := γ) (n := n) (N₂ := fun p => ρ p • restVec)
        (ne_zero_of_mem_nearRest hn) hl hL hM (hj n hn L hL) hg (hv n hn) (ht n hn) hi'
      refine hmain.congr ?_
      rw [integral_prod _ hi]
      simp only [e]
    · refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb ?_)
      · filter_upwards [eventually_ge_atTop lam] with L hL using (hint n hn L hL).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop lam] with L hL using hbound n hn L hL
      · filter_upwards [hq', hq1] with x hx hx1
        exact ((continuous_ofReal.tendsto _).comp
          (tendsto_invDelta (lt_of_le_of_ne hx.1.2 hx1))).const_mul _
  · refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb ?_)
    · exact Eventually.of_forall fun n => hgm.mul
        (continuous_ofReal.measurable.comp (hΔm n _).inv).aestronglyMeasurable
    · filter_upwards [eventually_nearRest] with n hn
      filter_upwards [hM', hq', hle] with x hx hq hle
      have h1 := outerDelta_pos (N₂ := ρ x.1 • restVec) (ne_zero_of_mem_nearRest hn) hx
        (by positivity : 0 < lam ^ 2) hq.1 hq.2
      rw [norm_mul _ ((_ : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h1.le)]
      exact hle n hn
    · filter_upwards [hM', hq'] with x hx hq
      have h1 := outerDelta_pos (N₂ := ρ x.1 • restVec)
        (ne_zero_of_mem_nearRest restVec_mem_nearRest) hx (by positivity : 0 < lam ^ 2) hq.1 hq.2
      have hc : Continuous fun n : E4 =>
          outerDelta n (ρ x.1 • restVec) (M x.1) (lam ^ 2) x.2.1 x.2.2 := by
        simp only [outerDelta, outerN]; fun_prop
      exact ((continuous_ofReal.tendsto _).comp ((hc.tendsto restVec).inv₀ h1.ne')).const_mul _
        |>.mono_left nhdsWithin_le_nhds

end KarplusKroll
