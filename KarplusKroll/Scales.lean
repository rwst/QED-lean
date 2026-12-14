/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.Numerator
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The scales `Λ₀²` and `Λ'²`: Karplus–Kroll (18b') and (29)

The external electron is at rest, `p₂ = (𝟎, iκ)`, and the other momenta differ from it by a real
vector of `ℝ⁴`. On this domain `Re Λ'² ≥ Λ₀² > 0`, so all denominators of (42) are nonzero.
-/

@[expose] public section

open Complex

namespace KarplusKroll

/-- Euclidean momentum space. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Karplus–Kroll (29), the square `Λ'²` with photon mass `lam`. -/
noncomputable def LamSq (κ lam u v : ℝ) (p q : Fin 4 → ℂ) : ℂ :=
  u ^ 2 * (κ ^ 2 + dot (p - q) (p - q) * v * (1 - v)) + lam ^ 2 * (1 - u)
    + u * (1 - u) * ((dot p p + κ ^ 2) * v + (dot q q + κ ^ 2) * (1 - v))

/-- Karplus–Kroll (18b'), the square `Λ₀²`. -/
def Lam0Sq (κ lam u : ℝ) : ℝ := κ ^ 2 * u ^ 2 + lam ^ 2 * (1 - u)

/-- The momentum `a + (𝟎, iκ)` for real `a`; `mom κ 0` is the electron at rest. -/
noncomputable def mom (κ : ℝ) (a : E4) : Fin 4 → ℂ := fun i => a i + if i = 3 then I * κ else 0

/-- The electron at rest is on shell. -/
lemma dot_mom_zero (κ : ℝ) : dot (mom κ 0) (mom κ 0) + κ ^ 2 = 0 := by
  simp [dot, mom, mul_pow, ← pow_two]

lemma dot_mom (κ : ℝ) (a : E4) :
    dot (mom κ a) (mom κ a) + κ ^ 2 = (‖a‖ ^ 2 : ℝ) + 2 * I * κ * a 3 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dot, mom, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true, add_zero]
  push_cast
  linear_combination (κ : ℂ) ^ 2 * I_sq

lemma Lam0Sq_pos {κ lam u : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    0 < Lam0Sq κ lam u := by
  obtain ⟨h0, h1⟩ := hu
  rcases h0.eq_or_lt with rfl | h
  · simp only [Lam0Sq]; positivity
  · have : 0 ≤ 1 - u := by linarith
    simp only [Lam0Sq]; positivity

/-- `Λ₀² ≤ Re Λ'²`. -/
lemma Lam0Sq_le_re_LamSq {κ lam u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (a b : E4) : Lam0Sq κ lam u ≤ (LamSq κ lam u v (mom κ a) (mom κ b)).re := by
  obtain ⟨hu0, hu1⟩ := hu; obtain ⟨hv0, hv1⟩ := hv
  have e : (LamSq κ lam u v (mom κ a) (mom κ b)).re = Lam0Sq κ lam u
      + u ^ 2 * v * (1 - v) * ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2
        + (a 3 - b 3) ^ 2)
      + u * (1 - u) * (v * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2)
        + (1 - v) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2)) := by
    simp [LamSq, Lam0Sq, mom, dot, Fin.sum_univ_four, pow_two]; ring
  have h1 : 0 ≤ 1 - u := by linarith
  have h2 : 0 ≤ 1 - v := by linarith
  rw [e]; have := mul_nonneg (mul_nonneg (sq_nonneg u) hv0) h2
  nlinarith [mul_nonneg this (by positivity :
      (0:ℝ) ≤ (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 + (a 3 - b 3) ^ 2),
    mul_nonneg (mul_nonneg hu0 h1) (add_nonneg
      (mul_nonneg hv0 (by positivity : (0:ℝ) ≤ a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2))
      (mul_nonneg h2 (by positivity : (0:ℝ) ≤ b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2)))]

/-! ## Spinors of the electron at rest -/

variable {A : Type*} [Ring A] [Algebra ℂ A] {γ : Fin 4 → A} {κ : ℝ}

lemma slash_mom_zero (γ : Fin 4 → A) (κ : ℝ) : slash γ (mom κ 0) = (I * κ) • γ 3 := by
  simp [slash, mom]

/-- For the electron at rest the Dirac equation `(iγ·p₂ + κ) ψ = 0` says `γ₄ ψ = ψ`. -/
lemma gamma_three_mul_of_dirac (hκ : 0 < κ) {ψ : A}
    (hψ : (I • slash γ (mom κ 0) + (κ : ℂ) • 1) * ψ = 0) : γ 3 * ψ = ψ := by
  have e : (κ : ℂ) • (ψ - γ 3 * ψ) = 0 := by
    rw [← hψ, slash_mom_zero, smul_smul, ← mul_assoc, I_mul_I, add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul]
    module
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  exact (sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left hκ')).symm

/-- For the electron at rest the adjoint Dirac equation `ψ' (iγ·p₂ + κ) = 0` says `ψ' γ₄ = ψ'`. -/
lemma mul_gamma_three_of_dirac (hκ : 0 < κ) {ψ' : A}
    (hψ' : ψ' * (I • slash γ (mom κ 0) + (κ : ℂ) • 1) = 0) : ψ' * γ 3 = ψ' := by
  have e : (κ : ℂ) • (ψ' - ψ' * γ 3) = 0 := by
    rw [← hψ', slash_mom_zero, smul_smul, ← mul_assoc, I_mul_I, mul_add, mul_smul_comm,
      mul_smul_comm, mul_one]
    module
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  exact (sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left hκ')).symm

end KarplusKroll
