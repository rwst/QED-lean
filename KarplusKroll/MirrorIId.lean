/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.MirrorMoment

/-!
# The mirror image of IId has the same magnetic moment

The same argument as in `KarplusKroll.MirrorMoment`, for diagram IId: the mirror image has the
self-energy on the outgoing electron. `KarplusKroll.amplitudeIIdMirrorReg` is this graph in the
frame where the outgoing electron is at rest. Here it is defined for arbitrary momenta,
`KarplusKroll.amplitudeIIdMirror`, and evaluated with the incoming electron at rest. The self-energy
has no free index, so it is simply covariant: `φ(Σ(p)) = Σ(R p)`.

At the end the four graphs of IIc and IId, each with its mirror image and each from the Feynman
rules, give the sum of Petermann and of Karplus and Kroll, in which the infrared terms cancel.

## Main statements

* `KarplusKroll.amplitudeIIdMirror`: the mirror image of IId for arbitrary electron momenta.
* `KarplusKroll.isMagneticMoment_IId_add_mirror`: the two graphs of IId between `i n` and the
  electron at rest have the magnetic moment of `KarplusKroll.vertexIId`.
* `KarplusKroll.magneticMoment_IId_add_mirror_dirac`: the same for Dirac matrices, in closed form.
* `KarplusKroll.magneticMoment_IIc_add_IId_mirrors_dirac`: the four graphs together.
-/

public section

open Complex MeasureTheory Filter Topology

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {κ lam M e hc : ℝ}

/-! ## The mirror image for arbitrary momenta -/

/-- The integrand of the self-energy (15) for an arbitrary electron momentum `p - l`. -/
@[expose] noncomputable def selfIntegrandP (γ : Fin 4 → A) (κ lam M : ℝ) (p : Fin 4 → ℂ)
    (l : E4) : A :=
  photonReg lam M l • ∑ ν, γ ν * electronProp γ κ (p - fun i => (l i : ℂ)) * γ ν

/-- The renormalized self-energy for an arbitrary momentum, as in `KarplusKroll.selfLoop`. -/
@[expose] noncomputable def selfLoopP (γ : Fin 4 → A) (κ lam M : ℝ) (p : Fin 4 → ℂ) : A :=
  I • ((∫ l, selfIntegrandP γ κ lam M p l) - (-(2 * Real.pi ^ 2 * selfMass κ lam M) : ℂ) • 1
    - (-(2 * Real.pi ^ 2 * renormB κ lam M) : ℂ) • diracOp γ κ p)

/-- **The mirror image of diagram IId** at fixed momentum `k` of the outer photon, between an
outgoing electron of momentum `p₁` and an incoming electron of momentum `p₂`: the self-energy is on
the outgoing electron. The constant is the one of `KarplusKroll.positionIIdMirror_eq`. -/
@[expose] noncomputable def amplitudeIIdMirror (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ)
    (p₁ p₂ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) : A :=
  (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ) • ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
    ∑ ν, γ ν
      * (electronProp γ κ (p₁ - fun i => (k i : ℂ)) * selfLoopP γ κ lam M (p₁ - fun i => (k i : ℂ))
        * electronProp γ κ (p₁ - fun i => (k i : ℂ)))
      * γ μ * electronProp γ κ (p₂ - fun i => (k i : ℂ)) * γ ν

lemma selfIntegrandP_mom (γ : Fin 4 → A) (κ lam M : ℝ) (a l : E4) :
    selfIntegrandP γ κ lam M (mom κ a) l = selfIntegrand γ κ lam M a l := by
  simp only [selfIntegrandP, selfIntegrand, mom_sub_ofReal]

lemma selfLoopP_mom (γ : Fin 4 → A) (κ lam M : ℝ) (a : E4) :
    selfLoopP γ κ lam M (mom κ a) = selfLoop γ κ lam M a := by
  simp only [selfLoopP, selfLoop, selfIntegrandP_mom]

/-- With the outgoing electron at rest, the mirror image is `KarplusKroll.amplitudeIIdMirrorReg`. -/
lemma amplitudeIIdMirror_mom (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ) (p₂ : Fin 4 → ℂ) (k : E4)
    (μ : Fin 4) :
    amplitudeIIdMirror e hc γ κ lam M (mom κ 0) p₂ k μ
      = amplitudeIIdMirrorReg e hc γ κ lam M p₂ k μ := by
  simp only [amplitudeIIdMirror, amplitudeIIdMirrorReg, mom_sub_ofReal, zero_sub, selfLoopP_mom]

/-! ## Covariance -/

section Covariance

variable {w : E4} (h : EuclideanGamma γ) (hw : w ≠ 0)
include h hw

lemma reflConj_diracOp (κ : ℂ) (p : Fin 4 → ℂ) :
    reflConj γ w (diracOp γ κ p) = diracOp γ κ (reflIdx w p) := by
  simp only [diracOp, map_add, map_smul, reflConj_slash h hw, reflConj_one h hw]

lemma reflConj_selfIntegrandP (p : Fin 4 → ℂ) (l : E4) :
    reflConj γ w (selfIntegrandP γ κ lam M p l)
      = selfIntegrandP γ κ lam M (reflIdx w p) (reflE w l) := by
  simp only [selfIntegrandP, map_smul, map_sum, reflConj_mul h hw, reflConj_electronProp h hw,
    reflIdx_sub_ofReal, photonReg_reflE, reflConj_gamma h hw]
  congr 1
  exact sum_reflIdx_mul_mul hw γ γ _

/-- **Covariance of the self-energy.** -/
lemma reflConj_selfLoopP [CompleteSpace A] (p : Fin 4 → ℂ) :
    reflConj γ w (selfLoopP γ κ lam M p) = selfLoopP γ κ lam M (reflIdx w p) := by
  have hmp := (reflE w).measurePreserving
  have hme := (reflE w).toHomeomorph.measurableEmbedding
  have e1 : reflConj γ w (∫ l, selfIntegrandP γ κ lam M p l)
      = ∫ l, selfIntegrandP γ κ lam M (reflIdx w p) l := by
    have : ∫ l, reflConj γ w (selfIntegrandP γ κ lam M p l)
        = reflConj γ w (∫ l, selfIntegrandP γ κ lam M p l) :=
      (reflConjEquiv h hw).integral_comp_comm (μ := volume) _
    rw [← this]
    simp only [reflConj_selfIntegrandP h hw]
    exact hmp.integral_comp hme _
  simp only [selfLoopP, map_smul, map_sub, e1, reflConj_one h hw, reflConj_diracOp h hw]

/-- **Covariance of the mirror image of IId.** -/
theorem reflConj_amplitudeIIdMirror [CompleteSpace A] (p₁ p₂ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) :
    reflConj γ w (amplitudeIIdMirror e hc γ κ lam M p₁ p₂ k μ)
      = reflIdx w (amplitudeIIdMirror e hc γ κ lam M (reflIdx w p₁) (reflIdx w p₂) (reflE w k))
          μ := by
  set S₁ := electronProp γ κ (reflIdx w p₁ - fun i => ((reflE w k) i : ℂ))
  set S₂ := electronProp γ κ (reflIdx w p₂ - fun i => ((reflE w k) i : ℂ))
  set Sg := selfLoopP γ κ lam M (reflIdx w p₁ - fun i => ((reflE w k) i : ℂ))
  have e0 : amplitudeIIdMirror e hc γ κ lam M (reflIdx w p₁) (reflIdx w p₂) (reflE w k)
      = fun a => ((e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ)
          * ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹) • ∑ ν, γ ν * (S₁ * Sg * S₁) * γ a * S₂ * γ ν := by
    funext a
    simp only [amplitudeIIdMirror, LinearIsometryEquiv.norm_map, smul_smul, S₁, S₂, Sg]
  have e' := reflIdx_sum_mul_mul (w := w) ((e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ)
      * ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹) (fun ν => γ ν * (S₁ * Sg * S₁)) (fun ν => S₂ * γ ν) γ μ
  simp only [mul_assoc] at e0 e' ⊢
  rw [e0, e']
  simp only [amplitudeIIdMirror, map_smul, map_sum, reflConj_mul h hw, reflConj_selfLoopP h hw,
    reflConj_electronProp h hw, reflIdx_sub_ofReal, reflConj_gamma h hw, smul_smul]
  congr 1
  have c := sum_reflIdx_mul_mul hw γ γ (S₁ * Sg * S₁ * reflIdx w γ μ * S₂)
  simp only [mul_assoc] at c ⊢
  exact c

end Covariance

/-! ## The frame of the magnetic moment -/

section Frame

variable [CompleteSpace A] {ρ : A →L[ℂ] A} {n : E4}

/-- **The mirror image of IId between `i n` and the electron at rest** is diagram IId with the
electrons exchanged, read backwards and reflected. -/
theorem amplitudeIIdMirror_extMom (h : EuclideanGamma γ) (hρ : Reversal γ ρ)
    (hρρ : ∀ x, ρ (ρ x) = x) (hl : 0 < lam) (hM : lam ≤ M) (hn : ‖n‖ = 1) (hne : n ≠ restVec)
    (e hc : ℝ) (k : E4) (μ : Fin 4) :
    amplitudeIIdMirror e hc γ 1 lam M (extMom n) (extMom restVec) k μ
      = reflConj γ (n - restVec) (reflIdx (n - restVec)
          (fun a => ρ (amplitudeIIdReg e hc γ 1 lam M (extMom n) (reflE (n - restVec) k) a)) μ) := by
  set w := n - restVec
  have hw : w ≠ 0 := sub_ne_zero.2 hne
  have hnn : ‖n‖ = ‖restVec‖ := by rw [hn, norm_restVec]
  have r1 : reflIdx w (extMom n) = mom 1 0 := by
    rw [reflIdx_extMom, reflE_sub_left hnn, extMom_restVec]
  have r2 : reflIdx w (extMom restVec) = extMom n := by
    rw [reflIdx_extMom, reflE_sub_right hnn]
  have cov := reflConj_amplitudeIIdMirror (e := e) (hc := hc) (κ := 1) (lam := lam) (M := M) h hw
    (extMom n) (extMom restVec) k μ
  rw [r1, r2] at cov
  have hm : amplitudeIIdMirror e hc γ 1 lam M (mom 1 0) (extMom n) (reflE w k)
      = fun a => ρ (amplitudeIIdReg e hc γ 1 lam M (extMom n) (reflE w k) a) := by
    funext a
    rw [amplitudeIIdMirror_mom, ← hρ.map_amplitudeIIdMirrorReg hl hM, hρρ]
  rw [hm] at cov
  rw [← cov, reflConj_reflConj h hw]

/-- **Diagram IId with its mirror image**, between `i n` and the electron at rest, when the regulator
of the self-energy is removed. -/
theorem tendsto_amplitudeIIdReg_add_amplitudeIIdMirror (h : EuclideanGamma γ) (hρ : Reversal γ ρ)
    (hρρ : ∀ x, ρ (ρ x) = x) (hl : 0 < lam) (hn : ‖n‖ = 1) (hne : n ≠ restVec) (e hc : ℝ)
    {k : E4} (hk : k ≠ 0) (μ : Fin 4) :
    Tendsto (fun M => amplitudeIIdReg e hc γ 1 lam M (extMom n) k μ
        + amplitudeIIdMirror e hc γ 1 lam M (extMom n) (extMom restVec) k μ) atTop
      (𝓝 ((prefactor43 e hc / 2) • integrand43 γ 1 lam (extMom n) k μ
        + reflConj γ (n - restVec) (reflIdx (n - restVec) (fun a => ρ ((prefactor43 e hc / 2)
            • integrand43 γ 1 lam (extMom n) (reflE (n - restVec) k) a)) μ))) := by
  have hp : (-(I * e * fineStructure e hc ^ 2 / (8 * Real.pi ^ 4 * hc)) * (2 * Real.pi) ^ 4 : ℂ)
      = prefactor43 e hc / 2 := by rw [prefactor43]; ring
  have ht : ∀ k', k' ≠ 0 → ∀ a, Tendsto (fun M => amplitudeIIdReg e hc γ 1 lam M (extMom n) k' a)
      atTop (𝓝 ((prefactor43 e hc / 2) • integrand43 γ 1 lam (extMom n) k' a)) :=
    fun k' hk' a => by rw [← hp]; exact tendsto_amplitudeIIdReg h one_pos hl e hc _ hk' a
  have hRk : reflE (n - restVec) k ≠ 0 := fun h0 =>
    hk ((reflE (n - restVec)).map_eq_zero_iff.1 h0)
  refine (ht k hk μ).add (Tendsto.congr' ((eventually_ge_atTop lam).mono fun M hM =>
    (amplitudeIIdMirror_extMom h hρ hρρ hl hM hn hne e hc k μ).symm) ?_)
  exact ((reflConj γ (n - restVec)).continuous.tendsto _).comp
    (tendsto_reflIdx _ (fun a => (ρ.continuous.tendsto _).comp (ht _ hRk a)) μ)

end Frame

/-! ## The magnetic moment -/

section Moment

variable [CompleteSpace A] {ρ : A →L[ℂ] A} {n : E4} {L : ℝ}

omit [CompleteSpace A] in
private lemma regFactor_smul_integrand43 (hl : 0 < lam) (hL : lam ≤ L) (n k : E4) (μ : Fin 4) :
    (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • integrand43 γ 1 lam (extMom n) k μ
      = photonReg lam L k • lineIId γ 1 lam (extMom n) k μ := by
  have hL0 : 0 < L := hl.trans_le hL
  have h1 : ‖k‖ ^ 2 + lam ^ 2 ≠ 0 := by positivity
  have h2 : ‖k‖ ^ 2 + L ^ 2 ≠ 0 := by positivity
  rw [integrand43, smul_smul, ← ofReal_inv, ← ofReal_mul]
  congr 1
  rw [photonReg]
  congr 1
  field_simp
  ring

/-- **IId with its mirror image after the integral over `k`**: half the vertex of IId plus the
mirror image of that half, in units of `(α/π)²` times the vertex of lowest order. -/
theorem integral_add_mirror_IId (h : EuclideanGamma γ) (ρ : A →L[ℂ] A) (hl : 0 < lam)
    (hL : lam ≤ L) (hn : ‖n‖ = 1) (hne : n ≠ restVec) (e hc : ℝ) (μ : Fin 4) :
    I • ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) •
        ((prefactor43 e hc / 2) • integrand43 γ 1 lam (extMom n) k μ
        + reflConj γ (n - restVec) (reflIdx (n - restVec) (fun a => ρ ((prefactor43 e hc / 2)
            • integrand43 γ 1 lam (extMom n) (reflE (n - restVec) k) a)) μ))
      = (prefactorDirac e hc * ((fineStructure e hc / Real.pi) ^ 2 : ℝ))
        • ((1 / 2 : ℂ) • vertexIId γ lam L n μ + reflConj γ (n - restVec) (reflIdx (n - restVec)
            (fun a => ρ ((1 / 2 : ℂ) • vertexIId γ lam L n a)) μ)) := by
  simp only [regFactor_smul_mirror]
  have hi : ∀ a, Integrable fun k : E4 => (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ)
      • integrand43 γ 1 lam (extMom n) k a := fun a => by
    simp only [regFactor_smul_integrand43 hl hL]
    exact integrable_vertexIId hl hL hn a
  refine integral_add_mirror_of h ρ hne (F := fun k a => (prefactor43 e hc / 2)
    • ((((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • integrand43 γ 1 lam (extMom n) k a))
    (fun a => (hi a).fun_smul _) (fun a => ?_) μ
  rw [integral_smul]
  calc I • ((prefactor43 e hc / 2) • ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ)
        • integrand43 γ 1 lam (extMom n) k a)
      = (1 / 2 : ℂ) • (prefactor43 e hc • I • ∫ k : E4,
        (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ)
          • integrand43 γ 1 lam (extMom n) k a) := by
        simp only [smul_smul]; congr 1; ring
    _ = _ := by rw [prefactor43_smul_integral γ hl e hc L n a, smul_comm]

/-- **The magnetic moment of diagram IId with its mirror image.** Let `g n k` be the limit, for
`M → ∞`, of the two graphs of IId between the outgoing electron `i n` and the incoming electron at
rest, for `k ≠ 0`. Then the vertex `∫ d⁴k g` with the outer regulator, in units of `(α/π)²` times the
vertex of lowest order, has the magnetic moment of `KarplusKroll.vertexIId`. -/
theorem isMagneticMoment_IId_add_mirror (h : EuclideanGamma γ) (hρ : Reversal γ ρ)
    (hρρ : ∀ x, ρ (ρ x) = x) (hl : 0 < lam) {e hc : ℝ} (he : e ≠ 0) (hhc : hc ≠ 0)
    {g : E4 → E4 → Fin 4 → A}
    (hg : ∀ n, ‖n‖ = 1 → n ≠ restVec → ∀ k, k ≠ 0 → ∀ μ, Tendsto (fun M => amplitudeIIdReg e hc γ 1
      lam M (extMom n) k μ + amplitudeIIdMirror e hc γ 1 lam M (extMom n) (extMom restVec) k μ)
        atTop (𝓝 (g n k μ))) :
    IsMagneticMoment γ (fun L n μ => (prefactorDirac e hc * ((fineStructure e hc / Real.pi) ^ 2 : ℝ))⁻¹
      • I • ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • g n k μ)
      (momentIId lam : ℂ) := by
  have hQ := prefactorDirac_mul_ne_zero he hhc
  refine (isMagneticMoment_IId h hl).add_mirror h hρ ?_
  filter_upwards [self_mem_nhdsWithin] with n ⟨hn, hne⟩
  filter_upwards [eventually_ge_atTop lam] with L hL μ
  have hg' : ∀ k, k ≠ 0 → g n k μ = (prefactor43 e hc / 2) • integrand43 γ 1 lam (extMom n) k μ
      + reflConj γ (n - restVec) (reflIdx (n - restVec) (fun a => ρ ((prefactor43 e hc / 2)
          • integrand43 γ 1 lam (extMom n) (reflE (n - restVec) k) a)) μ) := fun k hk =>
    tendsto_nhds_unique (hg n hn hne k hk μ)
      (tendsto_amplitudeIIdReg_add_amplitudeIIdMirror h hρ hρρ hl hn hne e hc hk μ)
  have hint : ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • g n k μ
      = ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ)
        • ((prefactor43 e hc / 2) • integrand43 γ 1 lam (extMom n) k μ
        + reflConj γ (n - restVec) (reflIdx (n - restVec) (fun a => ρ ((prefactor43 e hc / 2)
            • integrand43 γ 1 lam (extMom n) (reflE (n - restVec) k) a)) μ)) := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : E4)] with k hk
    rw [hg' k hk]
  rw [hint, integral_add_mirror_IId h ρ hl hL hn hne e hc μ, smul_smul, inv_mul_cancel₀ hQ,
    one_smul]

end Moment

/-! ## Dirac matrices -/

section Dirac

open scoped Matrix.Norms.Operator

private instance : CompleteSpace (Matrix (Fin 4) (Fin 4) ℂ) := FiniteDimensional.completeSpace ℂ _

/-- **The magnetic moment of diagram IId with its mirror image** in units of `(α/π)²`, for Dirac
matrices: the value of Karplus and Kroll. -/
theorem magneticMoment_IId_add_mirror_dirac :
    ∃ m : ℝ → ℝ, (∀ lam, 0 < lam → ∀ e hc : ℝ, e ≠ 0 → hc ≠ 0 →
      ∀ g : E4 → E4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ n, ‖n‖ = 1 → n ≠ restVec → ∀ k, k ≠ 0 → ∀ μ, Tendsto (fun M =>
        amplitudeIIdReg e hc diracGamma 1 lam M (extMom n) k μ
          + amplitudeIIdMirror e hc diracGamma 1 lam M (extMom n) (extMom restVec) k μ) atTop
        (𝓝 (g n k μ))) →
      IsMagneticMoment diracGamma (fun L n μ =>
        (prefactorDirac e hc * ((fineStructure e hc / Real.pi) ^ 2 : ℝ))⁻¹
          • I • ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • g n k μ)
        (m lam : ℂ)) ∧
      Tendsto (fun lam => m lam - 1 / 2 * Real.log (lam ^ 2)) (𝓝[>] 0)
        (𝓝 (11 / 24 - Real.pi ^ 2 / 18)) := by
  refine ⟨momentIId, fun _ hl _ _ he hhc _ hg => isMagneticMoment_IId_add_mirror
    euclideanGamma_diracGamma reversal_diracGamma diracReversal_diracReversal hl he hhc hg, ?_⟩
  have := tendsto_momentIId
  rwa [integral_regularIId, show (1 / 2 + (-1 / 24 - Real.pi ^ 2 / 18) : ℝ)
    = 11 / 24 - Real.pi ^ 2 / 18 by ring] at this

/-- **The four graphs of IIc and IId**, each with its mirror image and each evaluated from the
Feynman rules between `i n` and the electron at rest, in units of `(α/π)²`, for Dirac matrices. The
infrared terms cancel. -/
theorem magneticMoment_IIc_add_IId_mirrors_dirac :
    ∃ m : ℝ → ℝ, (∀ lam, 0 < lam → ∀ e hc : ℝ, e ≠ 0 → hc ≠ 0 →
      ∀ g₁ g₂ : E4 → E4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ n, ‖n‖ = 1 → n ≠ restVec → ∀ k μ, Tendsto (fun M =>
        amplitudeReg e hc diracGamma 1 lam M (extMom n) k μ
          + amplitudeMirror e hc diracGamma 1 lam M (extMom n) (extMom restVec) k μ) atTop
        (𝓝 (g₁ n k μ))) →
      (∀ n, ‖n‖ = 1 → n ≠ restVec → ∀ k, k ≠ 0 → ∀ μ, Tendsto (fun M =>
        amplitudeIIdReg e hc diracGamma 1 lam M (extMom n) k μ
          + amplitudeIIdMirror e hc diracGamma 1 lam M (extMom n) (extMom restVec) k μ) atTop
        (𝓝 (g₂ n k μ))) →
      IsMagneticMoment diracGamma (fun L n μ =>
        ((prefactorDirac e hc * ((fineStructure e hc / Real.pi) ^ 2 : ℝ))⁻¹
          • I • ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • g₁ n k μ)
        + (prefactorDirac e hc * ((fineStructure e hc / Real.pi) ^ 2 : ℝ))⁻¹
          • I • ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • g₂ n k μ)
        (m lam : ℂ)) ∧
      Tendsto m (𝓝[>] 0)
        (𝓝 (-7 / 3 + Real.pi ^ 2 / 3 * Real.log 2 - 1 / 2 * (riemannZeta 3).re)) := by
  obtain ⟨m₁, h1, t1⟩ := magneticMoment_IIc_add_mirror_dirac
  obtain ⟨m₂, h2, t2⟩ := magneticMoment_IId_add_mirror_dirac
  refine ⟨fun lam => m₁ lam + m₂ lam, fun lam hl e hc he hhc g₁ g₂ hg₁ hg₂ => ?_, ?_⟩
  · rw [ofReal_add]
    refine ((h1 lam hl e hc he hhc g₁ hg₁).add (h2 lam hl e hc he hhc g₂ hg₂)).congr
      (Eventually.of_forall fun n => Eventually.of_forall fun L => ?_)
    funext μ
    simp only [Pi.add_apply]
  · refine ((t1.add t2).congr fun lam => by ring).trans (le_of_eq ?_)
    congr 1; ring

end Dirac

end KarplusKroll
