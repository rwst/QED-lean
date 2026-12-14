/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.PositionSpace

/-!
# Diagram IId in position space

Diagram IId has the same vertices and lines as IIc, connected in another way: the inner photon
starts and ends on the same electron line, so it makes a self-energy. The rules (1)–(6) and the
position integrals are treated as in `KarplusKroll.PositionSpace`. We also treat the vertex of
lowest order, the one of the Dirac equation, because the magnetic moment is measured in its units.

## Main statements

* `KarplusKroll.positionIId_eq`: diagram IId is `eα²/(π²ħc)` times an integral over momenta. This is
  the same constant as for IIc.
* `KarplusKroll.positionIIdMirror_eq`: the same for the mirror image of IId, in which the outgoing
  electron line has the self-energy.
* `KarplusKroll.positionDirac_eq`: the vertex of lowest order is `-(e/ħc)(2π)⁴` times an integral over
  momenta.
-/

public section

open Complex MeasureTheory

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-! ## Diagram IId -/

/-- Diagram IId in position space: (36d) for one of the two graphs, with the second-order correction
(15) to the propagator between `x₀` and `x₂`. The outer photon `d₁` connects `x₁` and `x₂`, the inner
photon `d₂` connects `x₃` and `x₄`, and the potential acts at `x₀`. The other notation is the one of
`KarplusKroll.positionIIc`. -/
@[expose] noncomputable def positionIId (e hc : ℝ) (γ : Fin 4 → A) (s : E4 → A) (d₁ d₂ a : E4 → ℂ)
    (ψ' ψ : E4 → A) (μ : Fin 4) : A :=
  ruleFactor e hc • ∑ ν, ∑ ρ, ∫ x₀, ∫ x₁, ∫ x₃, ∫ x₄, ∫ x₂,
    (waveIn a x₀ * positionProp d₁ (x₂ - x₁) * positionProp d₂ (x₄ - x₃))
      • (fourierM ψ' x₁ * γ ν * positionProp s (x₀ - x₁) * γ μ * positionProp s (x₃ - x₀)
        * (γ ρ * positionProp s (x₄ - x₃) * γ ρ) * positionProp s (x₂ - x₄) * γ ν * waveIn ψ x₂)

/-- The mirror image of diagram IId in position space: the self-energy is on the electron line
between the potential and the outgoing electron. -/
@[expose] noncomputable def positionIIdMirror (e hc : ℝ) (γ : Fin 4 → A) (s : E4 → A)
    (d₁ d₂ a : E4 → ℂ) (ψ' ψ : E4 → A) (μ : Fin 4) : A :=
  ruleFactor e hc • ∑ ν, ∑ ρ, ∫ x₀, ∫ x₁, ∫ x₃, ∫ x₄, ∫ x₂,
    (waveIn a x₀ * positionProp d₁ (x₁ - x₂) * positionProp d₂ (x₃ - x₄))
      • (fourierM ψ' x₂ * γ ν * positionProp s (x₄ - x₂) * (γ ρ * positionProp s (x₃ - x₄) * γ ρ)
        * positionProp s (x₀ - x₃) * γ μ * positionProp s (x₁ - x₀) * γ ν * waveIn ψ x₁)

/-- **The constant in front of diagram IId.** The position integrals turn diagram IId into
`eα²/(π²ħc)` times an integral over the momenta `p₁, p₂` of the electron, `k` of the outer photon
and `l` of the inner photon. -/
theorem positionIId_eq [CompleteSpace A] {e hc : ℝ} (hhc : hc ≠ 0) (γ : Fin 4 → A) {s : E4 → A}
    {d₁ d₂ a : E4 → ℂ} {ψ' ψ : E4 → A} (hs : FourierPair s) (hd₁ : Integrable d₁)
    (hd₂ : Integrable d₂) (ha : FourierPair a) (hψ' : Integrable ψ') (hψ : Integrable ψ)
    (μ : Fin 4) :
    positionIId e hc γ s d₁ d₂ a ψ' ψ μ
      = (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ) • ∑ ν, ∑ ρ,
        ∫ p : E4 × E4 × E4 × E4, (a (p.1 - p.2.1) * d₁ p.2.2.1 * d₂ p.2.2.2)
          • (ψ' p.1 * γ ν * s (p.1 - p.2.2.1) * γ μ * s (p.2.1 - p.2.2.1)
            * (γ ρ * s (p.2.1 - p.2.2.1 - p.2.2.2) * γ ρ) * s (p.2.1 - p.2.2.1) * γ ν
            * ψ p.2.1) := by
  have hwa : Integrable (waveIn a) :=
    ha.integrable_fourierM.comp_neg.congr (ae_of_all _ fun x => (waveIn_eq a x).symm)
  have key : ∀ ν ρ, ∫ x₀, ∫ x₁, ∫ x₃, ∫ x₄, ∫ x₂,
      (waveIn a x₀ * positionProp d₁ (x₂ - x₁) * positionProp d₂ (x₄ - x₃))
        • (fourierM ψ' x₁ * γ ν * positionProp s (x₀ - x₁) * γ μ * positionProp s (x₃ - x₀)
          * (γ ρ * positionProp s (x₄ - x₃) * γ ρ) * positionProp s (x₂ - x₄) * γ ν * waveIn ψ x₂)
      = ((-(2 * I) / (2 * Real.pi) ^ 4 : ℂ) ^ 6 * ((2 * Real.pi) ^ 4) ^ 5)
        • ∫ p : E4 × E4 × E4 × E4, (a (p.1 - p.2.1) * d₁ p.2.2.1 * d₂ p.2.2.2)
          • (ψ' p.1 * γ ν * s (p.1 - p.2.2.1) * γ μ * s (p.2.1 - p.2.2.1)
            * (γ ρ * s (p.2.1 - p.2.2.1 - p.2.2.2) * γ ρ) * s (p.2.1 - p.2.2.1) * γ ν
            * ψ p.2.1) := fun ν ρ => by
    have h := integral_chain (c₁ := ![1, 1, 1, 1]) (c₂ := ![0, 0, 1, 0]) (φ' := ψ') (φ := ψ) ha hd₁
      hd₂ hψ' hψ (hs.mul_mul (γ ν) (γ μ)) (hs.mul_mul 1 (γ ρ)) (hs.mul_mul 1 (γ ρ))
      (hs.mul_mul 1 (γ ν)) hwa (X₁ := fun x₁ _ _ x₂ => x₂ - x₁) (X₂ := fun _ x₃ x₄ _ => x₄ - x₃)
      (fun _ _ _ _ _ => by simp [photonSpan]; abel) (fun _ _ _ _ _ => by simp [photonSpan])
    simp only [fourierM_mul_mul hs.integrable, one_mul, fourierM_mul hs.integrable, lineMomentum,
      Matrix.cons_val, Fin.isValue, Fin.reduceEq, ite_true, ite_false, one_smul, zero_smul,
      sub_zero] at h
    simp only [mul_assoc] at h ⊢
    rw [mul_smul, ← h]
    simp only [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x₀ => integral_congr_ae (ae_of_all _ fun x₁ =>
      integral_congr_ae (ae_of_all _ fun x₃ => integral_congr_ae (ae_of_all _ fun x₄ =>
      integral_congr_ae (ae_of_all _ fun x₂ => ?_)))))
    simp only [positionProp, smul_mul_assoc, mul_smul_comm, smul_smul, smul_eq_mul]
    congr 1; ring
  simp only [positionIId, key, ← Finset.smul_sum, smul_smul]
  rw [ruleFactor_mul hhc]

section Mirror

open MulOpposite

/-- Read backwards, with all positions reflected, the mirror image is diagram IId. -/
private lemma op_positionIIdMirror (e hc : ℝ) (γ : Fin 4 → A) (s : E4 → A) (d₁ d₂ a : E4 → ℂ)
    (ψ' ψ : E4 → A) (μ : Fin 4) :
    op (positionIIdMirror e hc γ s d₁ d₂ a ψ' ψ μ)
      = positionIId e hc (fun ν => op (γ ν)) (fun p => op (s p)) d₁ d₂ (fun p => a (-p))
        (fun p => op (ψ p)) (fun p => op (ψ' p)) μ := by
  simp only [positionIIdMirror, positionIId, op_smul, Finset.op_sum, ← integral_op]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
  beta_reduce
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
  beta_reduce
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x₃ => ?_)
  beta_reduce
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x₄ => ?_)
  beta_reduce
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x₂ => ?_)
  simp only [waveIn_eq, fourierM_op, positionProp_op, fourierM_comp_neg, neg_neg,
    show ∀ x y : E4, -x - -y = y - x from fun x y => by abel, op_mul, mul_assoc]

/-- The constant in front of the mirror image of diagram IId is the same. -/
theorem positionIIdMirror_eq [CompleteSpace A] {e hc : ℝ} (hhc : hc ≠ 0) (γ : Fin 4 → A)
    {s : E4 → A} {d₁ d₂ a : E4 → ℂ} {ψ' ψ : E4 → A} (hs : FourierPair s) (hd₁ : Integrable d₁)
    (hd₂ : Integrable d₂) (ha : FourierPair a) (hψ' : Integrable ψ') (hψ : Integrable ψ)
    (μ : Fin 4) :
    positionIIdMirror e hc γ s d₁ d₂ a ψ' ψ μ
      = (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ) • ∑ ν, ∑ ρ,
        ∫ p : E4 × E4 × E4 × E4, (a (p.1 - p.2.1) * d₁ p.2.2.1 * d₂ p.2.2.2)
          • (ψ' p.1 * γ ν * s (p.1 - p.2.2.1) * (γ ρ * s (p.1 - p.2.2.1 - p.2.2.2) * γ ρ)
            * s (p.1 - p.2.2.1) * γ μ * s (p.2.1 - p.2.2.1) * γ ν * ψ p.2.1) := by
  have opi : ∀ {f : E4 → A}, Integrable f → Integrable fun p => op (f p) := fun h =>
    (opContinuousLinearEquiv ℂ : A ≃L[ℂ] Aᵐᵒᵖ).integrable_comp_iff.2 h
  apply op_injective
  rw [op_positionIIdMirror, positionIId_eq hhc _ hs.op hd₁ hd₂ ha.comp_neg (opi hψ) (opi hψ')]
  simp only [op_smul, Finset.op_sum, ← integral_op]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [← integral_swapElectrons]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  obtain ⟨p₁, p₂, k, l⟩ := p
  change (a (-(p₂ - p₁)) * d₁ k * d₂ l) • _ = _
  rw [neg_sub]
  congr 1
  simp only [op_mul, mul_assoc]

end Mirror

/-! ## The vertex of lowest order -/

/-- The vertex of lowest order in position space: one vertex, with the factor `-i/ħc` from (1) and
`-ie` from (3). -/
@[expose] noncomputable def positionDirac (e hc : ℝ) (γ : Fin 4 → A) (a : E4 → ℂ) (ψ' ψ : E4 → A)
    (μ : Fin 4) : A :=
  (-I / hc * (-I * e) : ℂ) • ∫ x, waveIn a x • (fourierM ψ' x * γ μ * waveIn ψ x)

/-- The constant in front of the vertex of lowest order. -/
@[expose] noncomputable def prefactorDirac (e hc : ℝ) : ℂ := -(e / hc) * (2 * Real.pi) ^ 4

/-- The vertex of lowest order is `-(e/ħc)(2π)⁴` times an integral over the electron momenta. -/
theorem positionDirac_eq [CompleteSpace A] (e hc : ℝ) (γ : Fin 4 → A) {a : E4 → ℂ} {ψ' ψ : E4 → A}
    (ha : FourierPair a) (hψ' : Integrable ψ') (hψ : Integrable ψ) (μ : Fin 4) :
    positionDirac e hc γ a ψ' ψ μ = prefactorDirac e hc
      • ∫ p : E4 × E4, a (p.1 - p.2) • (ψ' p.1 * γ μ * ψ p.2) := by
  have := sFinite_two
  have hwa : Integrable (waveIn a) :=
    ha.integrable_fourierM.comp_neg.congr (ae_of_all _ fun x => (waveIn_eq a x).symm)
  set J : E4 → E4 × E4 → A := fun x p =>
    (exp (I * (mink p.2 x - mink p.1 x : ℝ)) * waveIn a x) • (ψ' p.1 * γ μ * ψ p.2) with hJ
  have hi : Integrable (Function.uncurry J) (volume.prod volume) := by
    refine (hwa.norm.mul_prod ((hψ'.norm.mul_prod hψ.norm).const_mul ‖γ μ‖)).mono' ?_
      (ae_of_all _ fun z => ?_)
    · have c : Measurable fun z : E4 × E4 × E4 =>
          exp (I * (mink z.2.2 z.1 - mink z.2.1 z.1 : ℝ)) := by unfold mink; fun_prop
      exact (c.aestronglyMeasurable.mul hwa.1.comp_fst).smul
        ((hψ'.1.comp_fst.comp_snd.mul aestronglyMeasurable_const).mul hψ.1.comp_snd.comp_snd)
    · simp only [Function.uncurry, hJ]
      rw [norm_smul, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul]
      calc _ ≤ ‖waveIn a z.1‖ * (‖ψ' z.2.1‖ * ‖γ μ‖ * ‖ψ z.2.2‖) := by
            gcongr; exact norm_mul₃_le
        _ = _ := by ring
  have h1 : ∀ x, ∫ p, J x p = waveIn a x • (fourierM ψ' x * γ μ * waveIn ψ x) := fun x => by
    have i₁ : Integrable fun p => exp (-(I * mink p x)) • ψ' p := by
      simpa using integrable_phase hψ' (fun p => -mink p x) (continuous_mink_left _).neg
    have i₂ : Integrable fun p => exp (I * mink p x) • ψ p :=
      integrable_phase hψ _ (continuous_mink_left _)
    have e1 : ∀ p, J x p = waveIn a x • (((exp (-(I * mink p.1 x)) • ψ' p.1) * γ μ)
        * (exp (I * mink p.2 x) • ψ p.2)) := fun p => by
      have : exp (I * (mink p.2 x - mink p.1 x : ℝ))
          = exp (-(I * mink p.1 x)) * exp (I * mink p.2 x) := by
        rw [← exp_add]; congr 1; push_cast; ring
      simp only [hJ, this, smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1; ring
    simp only [e1]
    rw [integral_smul, Measure.volume_eq_prod, integral_prod _ ((i₁.mul_const _).mul_prod i₂)]
    simp only [integral_const_mul_of_integrable i₂]
    rw [integral_mul_const_of_integrable (i₁.mul_const _), integral_mul_const_of_integrable i₁]
    rfl
  have h2 : ∀ p, ∫ x, J x p = ((2 * Real.pi) ^ 4 : ℂ) • a (p.1 - p.2) • (ψ' p.1 * γ μ * ψ p.2) :=
    fun p => by
    have e2 : ∀ x, J x p = (exp (-(I * mink (p.1 - p.2) x)) • waveIn a x)
        • (ψ' p.1 * γ μ * ψ p.2) := fun x => by
      simp only [hJ, sub_mink, smul_eq_mul]
      congr 3; push_cast; ring
    simp only [e2]
    rw [integral_smul_const, integral_waveIn ha, smul_assoc]
  rw [positionDirac, ← integral_congr_ae (ae_of_all _ h1), integral_integral_swap hi,
    integral_congr_ae (ae_of_all _ h2), integral_smul, smul_smul, prefactorDirac]
  congr 1
  linear_combination (e / hc * (2 * Real.pi) ^ 4 : ℂ) * I_sq

end KarplusKroll
