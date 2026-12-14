/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.DiracMoment
public import KarplusKroll.PositionIId
public import KarplusKroll.Prefactor
public import KarplusKroll.SelfEnergyRenormalized

/-!
# Diagram IId from the Feynman rules: Karplus–Kroll (43)

By `KarplusKroll.positionIId_eq` the constant in front of diagram IId in momentum space is
`eα²/(π²ħc)`, as for IIc. The inner loop is the self-energy, with `d⁴l = i d⁴l_E`. After the shift of
the mass and the constant `B` are subtracted and the regulator is removed, the two propagators next
to the loop and the loop together become the correction of (23). The result for one graph is
`-(ieα²/8π⁴ħc)(2π)⁴` times the integrand of (43). The mirror image has the self-energy on the other
electron line. It is the same graph read backwards, see `KarplusKroll.Prefactor`, and gives the
factor `2` that is explicit in (36d).

At the end we compare the prefactors of (42) and (43) with the one of the vertex of lowest order.
This gives the factors `±1/4π²` in the definitions of `KarplusKroll.vertexIIc` and
`KarplusKroll.vertexIId`, from which the magnetic moments are computed.

## Main statements

* `KarplusKroll.tendsto_amplitudeIIdReg`: one graph, with the prefactor `-(ieα²/8π⁴ħc)(2π)⁴`.
* `KarplusKroll.Reversal.map_amplitudeIIdMirrorReg`: the mirror image is the same amplitude,
  reversed.
* `KarplusKroll.tendsto_amplitudeIId_add_mirror`: both graphs give (43) with its prefactor, and
  with `p₂ - k` in the second numerator.
* `KarplusKroll.prefactor43_smul_integral`, `KarplusKroll.prefactor42_smul_integral`: the vertices of
  IId and IIc in units of `(α/π)²` times the vertex of lowest order.
-/

public section

open Complex MeasureTheory Filter Topology

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {κ lam M e hc : ℝ}

/-! ## The inner loop -/

/-- The inner loop of IId with its renormalization terms removed: the shift of the mass and the
constant `B`. Here `d⁴l = i d⁴l_E`. The shift of the mass is the value of the same integral on the
mass shell, see `KarplusKroll.selfLoop_mul_spinor`. The constant `B` is the one removed from the
vertex in IIc, see `KarplusKroll.selfB_eq_renormB`. -/
@[expose] noncomputable def selfLoop (γ : Fin 4 → A) (κ lam M : ℝ) (a : E4) : A :=
  I • ((∫ l, selfIntegrand γ κ lam M a l) - (-(2 * Real.pi ^ 2 * selfMass κ lam M) : ℂ) • 1
    - (-(2 * Real.pi ^ 2 * renormB κ lam M) : ℂ) • diracOp γ κ (mom κ a))

private lemma selfLoop_eq (γ : Fin 4 → A) (κ lam M : ℝ) (a : E4) :
    selfLoop γ κ lam M a = (-(4 * Real.pi ^ 3 * I) : ℂ) • (selfReg γ κ lam M a
      - ((1 / (2 * Real.pi) * selfMass κ lam M : ℝ) : ℂ) • 1
      - ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • diracOp γ κ (mom κ a)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [selfLoop, selfReg]
  match_scalars <;> field_simp <;> ring

/-- On solutions of the Dirac equation for the electron at rest the inner loop vanishes. So an
external electron gets no correction, and its mass is `κ`. -/
theorem selfLoop_mul_spinor [CompleteSpace A] (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam)
    (hM : lam ≤ M) {ψ : A} (hψ : diracOp γ κ (mom κ 0) * ψ = 0) :
    selfLoop γ κ lam M 0 * ψ = 0 := by
  rw [selfLoop_eq, smul_mul_assoc, sub_mul, sub_mul, selfReg_mul_spinor h hκ hl hM hψ,
    smul_mul_assoc, smul_mul_assoc, hψ, one_mul, sub_self, smul_zero, sub_zero, smul_zero]

/-! ## One graph -/

/-- Diagram IId, one graph, at fixed momentum `k` of the outer photon: the integrand of `d⁴k`
between the wave functions of momentum `p₁` and `p₂`, with the incoming electron at rest. The
constant is the one of `KarplusKroll.positionIId_eq`. -/
@[expose] noncomputable def amplitudeIIdReg (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ)
    (p₁ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) : A :=
  (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ) • ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
    ∑ ν, γ ν * electronProp γ κ (p₁ - fun i => (k i : ℂ)) * γ μ
      * (electronProp γ κ (mom κ (-k)) * selfLoop γ κ lam M (-k) * electronProp γ κ (mom κ (-k)))
      * γ ν

/-- The mirror image of IId at fixed momentum `k` of the outer photon, with the outgoing electron at
rest and the momentum `p₂` of the incoming electron arbitrary. The constant is the one of
`KarplusKroll.positionIIdMirror_eq`. -/
@[expose] noncomputable def amplitudeIIdMirrorReg (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ)
    (p₂ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) : A :=
  (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ) • ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
    ∑ ν, γ ν
      * (electronProp γ κ (mom κ (-k)) * selfLoop γ κ lam M (-k) * electronProp γ κ (mom κ (-k)))
      * γ μ * electronProp γ κ (p₂ - fun i => (k i : ℂ)) * γ ν

/-- The prefactor of (43). -/
@[expose] noncomputable def prefactor43 (e hc : ℝ) : ℂ :=
  -(I * e * fineStructure e hc ^ 2 / (4 * Real.pi ^ 4 * hc)) * (2 * Real.pi) ^ 4

/-- The product of the propagators and vertices is the one in `KarplusKroll.positionIId_eq`, for
`s = electronProp γ κ`, `p₂ = mom κ 0` and the photon propagators `1/(k²+λ²)` and `photonReg`. -/
lemma electronLine_mul_selfIntegrand (γ : Fin 4 → A) (κ lam M : ℝ) (p₁ : Fin 4 → ℂ) (k l : E4)
    (μ ν : Fin 4) :
    γ ν * electronProp γ κ (p₁ - fun i => (k i : ℂ)) * γ μ
        * (electronProp γ κ (mom κ (-k)) * selfIntegrand γ κ lam M (-k) l
          * electronProp γ κ (mom κ (-k))) * γ ν
      = ∑ ρ, photonReg lam M l • (γ ν * electronProp γ κ (p₁ - fun i => (k i : ℂ)) * γ μ
        * electronProp γ κ (mom κ 0 - fun i => (k i : ℂ))
        * (γ ρ * electronProp γ κ ((mom κ 0 - fun i => (k i : ℂ)) - fun i => (l i : ℂ)) * γ ρ)
        * electronProp γ κ (mom κ 0 - fun i => (k i : ℂ)) * γ ν) := by
  have h : (mom κ 0 - fun i => (k i : ℂ)) = mom κ (-k) := by
    funext i; simp only [mom, Pi.sub_apply, PiLp.neg_apply, PiLp.zero_apply]; push_cast; ring
  have h' : (mom κ (-k) - fun i => (l i : ℂ)) = mom κ (-k - l) := by
    funext i; simp only [mom, Pi.sub_apply, PiLp.sub_apply, PiLp.neg_apply]; push_cast; ring
  rw [h, h', selfIntegrand]
  simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    mul_assoc]

variable [CompleteSpace A]

/-- **One graph of diagram IId with its prefactor**: `-(ieα²/8π⁴ħc)(2π)⁴` times the integrand of (43).
The momentum `k` of the outer photon is not `0`; for `k = 0` the propagators next to the self-energy
are on the mass shell. -/
theorem tendsto_amplitudeIIdReg (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (e hc : ℝ)
    (p₁ : Fin 4 → ℂ) {k : E4} (hk : k ≠ 0) (μ : Fin 4) :
    Tendsto (fun M => amplitudeIIdReg e hc γ κ lam M p₁ k μ) atTop
      (𝓝 ((-(I * e * fineStructure e hc ^ 2 / (8 * Real.pi ^ 4 * hc)) * (2 * Real.pi) ^ 4 : ℂ)
        • integrand43 γ κ lam p₁ k μ)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 := (tendsto_electronProp_selfReg h hκ hl (neg_ne_zero.2 hk)).const_smul
    (-(4 * Real.pi ^ 3 * I) : ℂ)
  have h2 : ∀ M, (-(4 * Real.pi ^ 3 * I) : ℂ) • (electronProp γ κ (mom κ (-k))
      * (selfReg γ κ lam M (-k) - ((1 / (2 * Real.pi) * selfMass κ lam M : ℝ) : ℂ) • 1
        - ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • diracOp γ κ (mom κ (-k)))
      * electronProp γ κ (mom κ (-k)))
      = electronProp γ κ (mom κ (-k)) * selfLoop γ κ lam M (-k)
        * electronProp γ κ (mom κ (-k)) := fun M => by
    rw [selfLoop_eq, mul_smul_comm, smul_mul_assoc]
  simp only [h2] at h1
  have h3 := ((tendsto_finsetSum Finset.univ fun ν _ => (h1.const_mul
    (γ ν * electronProp γ κ (p₁ - fun i => (k i : ℂ)) * γ μ)).mul_const (γ ν)).const_smul
      ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹).const_smul
        (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ)
  have h4 : (-(I * e * fineStructure e hc ^ 2 / (8 * Real.pi ^ 4 * hc)) * (2 * Real.pi) ^ 4 : ℂ)
      • integrand43 γ κ lam p₁ k μ
      = (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ) • ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹
        • ∑ ν, γ ν * electronProp γ κ (p₁ - fun i => (k i : ℂ)) * γ μ
          * ((-(4 * Real.pi ^ 3 * I) : ℂ) • (1 / (2 * Real.pi) : ℂ) • selfBar γ κ lam (mom κ (-k)))
          * γ ν := by
    simp only [integrand43, lineIId, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
    simp only [smul_smul]
    congr 1
    rcases eq_or_ne (hc : ℂ) 0 with h0 | h0
    · simp [h0]
    · field_simp; ring
  rw [h4]
  exact h3

/-! ## The mirror image -/

namespace Reversal

variable {ρ : A →L[ℂ] A} (hρ : Reversal γ ρ)
include hρ

/-- The self-energy read backwards is the same self-energy. -/
theorem map_selfLoop (hl : 0 < lam) (hM : lam ≤ M) (a : E4) :
    ρ (selfLoop γ κ lam M a) = selfLoop γ κ lam M a := by
  have hi := integrable_selfIntegrand γ κ hl hM a
  have hv : ∀ l, ρ (selfIntegrand γ κ lam M a l) = selfIntegrand γ κ lam M a l := fun l => by
    simp only [selfIntegrand, map_smul, map_sum, hρ.map_mul, hρ.map_gamma, hρ.map_electronProp,
      mul_assoc]
  simp only [selfLoop, diracOp, map_smul, map_sub, map_add, hρ.map_slash, hρ.map_one,
    ← ρ.integral_comp_comm hi, hv]

/-- **The mirror image of diagram IId** is diagram IId read backwards, with the momenta of the
incoming and the outgoing electron exchanged. -/
theorem map_amplitudeIIdMirrorReg (hl : 0 < lam) (hM : lam ≤ M) (e hc : ℝ) (p : Fin 4 → ℂ) (k : E4)
    (μ : Fin 4) :
    ρ (amplitudeIIdMirrorReg e hc γ κ lam M p k μ) = amplitudeIIdReg e hc γ κ lam M p k μ := by
  simp only [amplitudeIIdMirrorReg, amplitudeIIdReg, map_smul, map_sum, hρ.map_mul, hρ.map_gamma,
    hρ.map_electronProp, hρ.map_selfLoop hl hM, mul_assoc]

end Reversal

/-- **Karplus–Kroll (43) from the Feynman rules.** Diagram IId and its mirror image, the latter read
backwards with `p₁` and `p₂` exchanged, add up to `-(ieα²/4π⁴ħc)(2π)⁴` times the integrand of (43),
with `p₂ - k` in the second numerator. -/
theorem tendsto_amplitudeIId_add_mirror (h : EuclideanGamma γ) {ρ : A →L[ℂ] A} (hρ : Reversal γ ρ)
    (hκ : 0 < κ) (hl : 0 < lam) (e hc : ℝ) (p₁ : Fin 4 → ℂ) {k : E4} (hk : k ≠ 0) (μ : Fin 4) :
    Tendsto (fun M => amplitudeIIdReg e hc γ κ lam M p₁ k μ
        + ρ (amplitudeIIdMirrorReg e hc γ κ lam M p₁ k μ)) atTop
      (𝓝 (prefactor43 e hc • integrand43 γ κ lam p₁ k μ)) := by
  have ht := tendsto_amplitudeIIdReg h hκ hl e hc p₁ hk μ
  have hp : (-(I * e * fineStructure e hc ^ 2 / (8 * Real.pi ^ 4 * hc)) * (2 * Real.pi) ^ 4 : ℂ)
      + -(I * e * fineStructure e hc ^ 2 / (8 * Real.pi ^ 4 * hc)) * (2 * Real.pi) ^ 4
      = prefactor43 e hc := by rw [prefactor43]; ring
  rw [← hp, add_smul]
  refine ht.add (ht.congr' ((eventually_ge_atTop lam).mono fun M hM => ?_))
  exact (hρ.map_amplitudeIIdMirrorReg hl hM e hc p₁ k μ).symm

open scoped Matrix.Norms.Operator in
/-- **Karplus–Kroll (43) from the Feynman rules, for Dirac matrices.** -/
theorem tendsto_amplitudeIId_add_mirror_dirac (hκ : 0 < κ) (hl : 0 < lam) (e hc : ℝ)
    (p₁ : Fin 4 → ℂ) {k : E4} (hk : k ≠ 0) (μ : Fin 4) :
    Tendsto (fun M => amplitudeIIdReg e hc diracGamma κ lam M p₁ k μ
        + diracReversal (amplitudeIIdMirrorReg e hc diracGamma κ lam M p₁ k μ)) atTop
      (𝓝 (prefactor43 e hc • integrand43 diracGamma κ lam p₁ k μ)) :=
  have : CompleteSpace (Matrix (Fin 4) (Fin 4) ℂ) := FiniteDimensional.completeSpace ℂ _
  tendsto_amplitudeIId_add_mirror euclideanGamma_diracGamma reversal_diracGamma hκ hl e hc p₁ hk μ

/-! ## The units -/

omit [CompleteSpace A]

/-- The vertex of diagram IId and the integrand of (43). The factor of the regulator tends to `1` for
`L → ∞`. -/
lemma vertexIId_eq (γ : Fin 4 → A) (hl : 0 < lam) (L : ℝ) (n : E4) (μ : Fin 4) :
    vertexIId γ lam L n μ = (-(1 / (4 * Real.pi ^ 2)) : ℂ) • ∫ k : E4,
      (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • integrand43 γ 1 lam (extMom n) k μ := by
  rw [vertexIId]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : E4)] with k hk
  have hk' := norm_pos_iff.2 hk
  have h1 : ‖k‖ ^ 2 + lam ^ 2 ≠ 0 := by positivity
  have h2 : ‖k‖ ^ 2 + L ^ 2 ≠ 0 := by positivity
  rw [integrand43, smul_smul, ← ofReal_inv, ← ofReal_mul]
  congr 1
  rw [photonReg]
  congr 1
  field_simp
  ring

/-- The amplitude of IId, with `d⁴k = i d⁴k_E` and the prefactor of (43), is `(α/π)²` times
`KarplusKroll.vertexIId`, in units of the vertex of lowest order. -/
theorem prefactor43_smul_integral (γ : Fin 4 → A) (hl : 0 < lam) (e hc L : ℝ) (n : E4)
    (μ : Fin 4) :
    prefactor43 e hc • I • ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ)
        • integrand43 γ 1 lam (extMom n) k μ
      = (prefactorDirac e hc * ((fineStructure e hc / Real.pi) ^ 2 : ℝ)) • vertexIId γ lam L n μ := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [vertexIId_eq γ hl, smul_smul, smul_smul]
  congr 1
  rw [prefactor43, prefactorDirac]
  push_cast
  rcases eq_or_ne (hc : ℂ) 0 with h0 | h0
  · simp [h0]
  · field_simp; linear_combination (-(e * fineStructure e hc ^ 2) : ℂ) * I_sq

/-- The amplitude of IIc, with `d⁴k = i d⁴k_E` and the prefactor of (42), is `(α/π)²` times
`KarplusKroll.vertexIIc`, in units of the vertex of lowest order. -/
theorem prefactor42_smul_integral (γ : Fin 4 → A) (hl : 0 < lam) (e hc L : ℝ) (n : E4)
    (μ : Fin 4) :
    prefactor42 e hc • I • ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ)
        • integrand42 γ (-1) 1 lam (extMom n) k μ
      = (prefactorDirac e hc * ((fineStructure e hc / Real.pi) ^ 2 : ℝ)) • vertexIIc γ lam L n μ := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [vertexIIc_eq γ hl, smul_smul, smul_smul]
  congr 1
  rw [prefactor42, prefactorDirac]
  push_cast
  rcases eq_or_ne (hc : ℂ) 0 with h0 | h0
  · simp [h0]
  · field_simp; linear_combination (e * fineStructure e hc ^ 2 : ℂ) * I_sq

end KarplusKroll
