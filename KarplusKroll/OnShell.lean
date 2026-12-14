/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.Renormalized

/-!
# The renormalization constant is the vertex on the mass shell

The constant (24), defined in `KarplusKroll.renormB` by its integral over a Feynman parameter, is
not a choice: at every value of the regulator it is the value of the vertex (27) for an electron at
rest and zero momentum transfer. So the subtraction in (32) is charge renormalization.

## Main statements

* `KarplusKroll.spinor_vertexReg_onShell`: between solutions of the Dirac equation the regularized
  vertex with `p' = p'' = p₂` is `renormB / 2π` times `γ_μ`.
* `KarplusKroll.eq_renormB_of_onShell`: no other multiple of `γ_μ` has this property.
-/

public section

open Complex MeasureTheory Set

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {κ lam M : ℝ}

private lemma LamSq_onShell (κ lam u v : ℝ) :
    LamSq κ lam u v (mom κ 0) (mom κ 0) = Lam0Sq κ lam u := by
  have hz : dot (0 : Fin 4 → ℂ) 0 = 0 := by simp [dot]
  rw [LamSq, dot_mom_zero, sub_self, hz, Lam0Sq]; push_cast; ring

/-- Between solutions of the Dirac equation `K_μ` vanishes at zero momentum transfer. -/
private lemma spinor_K31 (s u v : ℂ) (μ : Fin 4) {ψ' ψ : A}
    (hψ' : ψ' * (I • slash γ (mom κ 0) + (κ : ℂ) • 1) = 0)
    (hψ : (I • slash γ (mom κ 0) + (κ : ℂ) • 1) * ψ = 0) :
    ψ' * K31 γ s κ u v (mom κ 0) (mom κ 0) μ * ψ = 0 := by
  have hz : dot (0 : Fin 4 → ℂ) 0 = 0 := by simp [dot]
  have hz' : slash γ 0 = 0 := by simp [slash]
  simp only [K31, offShell, dot_mom_zero, sub_self, hz, hz', zero_mul, mul_zero, zero_smul,
    add_zero, sub_zero, smul_zero]
  generalize I • slash γ (mom κ 0) + (κ : ℂ) • (1 : A) = a at hψ' hψ ⊢
  have h1 : ∀ x, ψ' * (a * x) = 0 := fun x => by rw [← mul_assoc, hψ', zero_mul]
  simp only [mul_sub, sub_mul, mul_smul_comm, mul_assoc, hψ, h1, mul_zero, smul_zero, sub_zero,
    zero_mul]

private lemma spinor_regBracket (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M) (μ : Fin 4) {ψ' ψ : A}
    (hψ' : ψ' * (I • slash γ (mom κ 0) + (κ : ℂ) • 1) = 0)
    (hψ : (I • slash γ (mom κ 0) + (κ : ℂ) • 1) * ψ = 0) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (v : ℝ) :
    ψ' * regBracket γ κ lam M 0 0 μ u v * ψ
      = -((renormIntegrand κ lam M u : ℂ) • (ψ' * γ μ * ψ)) := by
  have p0 := Lam0Sq_pos hκ hl hu
  have pM := Lam0Sq_pos hκ (hl.trans_le hM) hu
  rw [regBracket, LamSq_onShell, LamSq_onShell, renormIntegrand, Real.log_div pM.ne' p0.ne']
  push_cast
  rw [ofReal_log pM.le, ofReal_log p0.le]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    spinor_K31 (-1) u v μ hψ' hψ, smul_add, smul_zero, zero_add, smul_smul]
  module

variable [CompleteSpace A]

/-- **The on-shell condition.** Between solutions of the Dirac equation for the electron at rest,
the regularized vertex at zero momentum transfer is `γ_μ` times the renormalization constant. -/
theorem spinor_vertexReg_onShell (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M)
    (μ : Fin 4) {ψ' ψ : A} (hψ' : ψ' * (I • slash γ (mom κ 0) + (κ : ℂ) • 1) = 0)
    (hψ : (I • slash γ (mom κ 0) + (κ : ℂ) • 1) * ψ = 0) :
    ψ' * vertexReg γ κ lam M 0 0 μ * ψ
      = ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • (ψ' * γ μ * ψ) := by
  have hi := integrableOn_regBracket (γ := γ) hκ hl hM 0 0 μ
  have hi' : Integrable (fun w : ℝ × ℝ => ψ' * ((w.1 : ℂ) • regBracket γ κ lam M 0 0 μ w.1 w.2))
      (volume.restrict (Icc 0 1 ×ˢ Icc 0 1)) := Integrable.const_mul hi ψ'
  have e : ∫ w in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,
        ψ' * ((w.1 : ℂ) • regBracket γ κ lam M 0 0 μ w.1 w.2) * ψ
      = -((renormB κ lam M : ℂ) • (ψ' * γ μ * ψ)) := by
    rw [renormB_smul hκ hl (hl.trans_le hM), ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun w hw => ?_
    rw [mul_smul_comm, smul_mul_assoc, spinor_regBracket hκ hl hM μ hψ' hψ hw.1, smul_neg]
  rw [vertexReg_eq_setIntegral h hκ hl hM, mul_smul_comm, smul_mul_assoc,
    ← integral_const_mul_of_integrable hi, ← integral_mul_const_of_integrable hi', e]
  push_cast
  module

/-- The renormalization constant is determined by the on-shell condition. -/
theorem eq_renormB_of_onShell (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M)
    {ψ' ψ : A} (hψ' : ψ' * (I • slash γ (mom κ 0) + (κ : ℂ) • 1) = 0)
    (hψ : (I • slash γ (mom κ 0) + (κ : ℂ) • 1) * ψ = 0) (hne : ψ' * ψ ≠ 0) {c : ℂ}
    (hc : ψ' * (vertexReg γ κ lam M 0 0 3 - c • γ 3) * ψ = 0) :
    c = ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) := by
  rw [mul_sub, sub_mul, spinor_vertexReg_onShell h hκ hl hM 3 hψ' hψ, mul_smul_comm,
    smul_mul_assoc, mul_gamma_three_of_dirac hκ hψ', ← sub_smul] at hc
  exact (sub_eq_zero.1 ((smul_eq_zero.1 hc).resolve_right hne)).symm

end KarplusKroll
