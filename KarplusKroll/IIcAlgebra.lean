/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcNumerator
public import KarplusKroll.Numerator

/-!
# The numerator of diagram IIc between on-shell spinors

The bracket of (42) is multiplied by the electron line. The Dirac equation, and the cancellation of
propagators, leave the matrices `vertexForm` and `slashForm`, and terms in which the denominator of
the outgoing electron is cancelled.

## Main statements

* `KarplusKroll.line_mul_reduced`: the numerator of diagram IIc.
-/

public section

open Complex
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {n : E4}

/-- The bracket of (42) on the mass shell, after the logarithm is integrated by parts in `v`. Here
`Λ` and `Λ₀` stand for the squares `Λ'²` and `Λ₀²`. -/
@[expose] noncomputable def reducedBracket (γ : Fin 4 → A) (Λ Λ₀ u v : ℂ) (z : Fin 4 → ℂ)
    (ν : Fin 4) : A :=
  Λ⁻¹ • petermannTerms γ 1 u v (extMom restVec) z ν
    + (((1 - v) * (u ^ 2 * (1 - 2 * v) * dot z z
          + u * (1 - u) * (dot (extMom restVec - z) (extMom restVec - z) + 1))
        + 2 * (1 - u - u ^ 2 / 2)) * Λ⁻¹ - 2 * (1 - u - u ^ 2 / 2) * Λ₀⁻¹) • γ ν

/-- The coefficient of the term in which the denominator of the outgoing electron is cancelled. -/
@[expose] def coefN (u v : ℂ) : ℂ := u * ((1 + u) * (1 - 2 * v) + (1 - u))

variable (h : EuclideanGamma γ)
include h

/-- `S (iγ·p + 1) = -(p² + 1)`. -/
private lemma electronNum_mul (p : Fin 4 → ℂ) :
    electronNum γ 1 p * (I • slash γ p + (1:ℂ) • 1) = (-(dot p p + 1)) • (1 : A) := by
  have e := h.slash_sq p
  rw [electronNum]
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, e, one_mul, mul_one, smul_smul]
  match_scalars <;> first | ring1 | linear_combination dot p p * I_mul_I

private lemma mul_electronNum (p : Fin 4 → ℂ) :
    (I • slash γ p + (1:ℂ) • 1) * electronNum γ 1 p = (-(dot p p + 1)) • (1 : A) := by
  have e := h.slash_sq p
  rw [electronNum]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, e, one_mul, mul_one, smul_smul]
  match_scalars <;> first | ring1 | linear_combination dot p p * I_mul_I

/-- The commutator term of the inner vertex. -/
private lemma line_commutator (z : Fin 4 → ℂ) (ν : Fin 4) :
    electronNum γ 1 (extMom restVec - z) * (γ ν * slash γ z - slash γ z * γ ν)
        * shellProj γ restVec
      = ((2 * I * (dot (extMom restVec - z) (extMom restVec - z) + 1)) • γ ν
          + (4 * I) • (electronNum γ 1 (extMom restVec - z) * γ ν)
          + (2 * z ν - 4 * I * restVec ν) • electronNum γ 1 (extMom restVec - z))
        * shellProj γ restVec := by
  set S := electronNum γ 1 (extMom restVec - z)
  set d := dot (extMom restVec - z) (extMom restVec - z) + 1
  set E := slashR γ restVec
  have hQ : E * shellProj γ restVec = shellProj γ restVec := slashR_mul_shellProj h norm_restVec
  have h1 := electronNum_mul h (extMom restVec - z)
  set a := I • slash γ (extMom restVec - z) + (1:ℂ) • (1:A) with ha
  have hK : slash γ z = I • (E - 1 + a) := by
    rw [ha, slash_sub, slash_extMom]
    simp only [smul_sub, smul_add, smul_smul, I_mul_I, mul_one]
    module
  have hc : γ ν * slash γ z = (2 * z ν) • 1 - slash γ z * γ ν := by
    rw [h.slash_mul_gamma]; abel
  have hE : E * γ ν = (2 * (restVec ν : ℂ)) • 1 - γ ν * E := slashR_mul_gamma h _ ν
  have e1 : S * (slash γ z * γ ν)
      = I • ((2 * (restVec ν : ℂ)) • S - S * γ ν * E - S * γ ν - d • γ ν) := by
    rw [hK, smul_mul_assoc, mul_smul_comm, add_mul, sub_mul, hE, one_mul, mul_add, ← mul_assoc S a,
      h1, mul_sub, mul_sub, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, ← mul_assoc]
    module
  rw [hc, mul_sub, mul_sub, mul_smul_comm, mul_one, e1]
  simp only [sub_mul, add_mul, smul_mul_assoc, mul_assoc, hQ, smul_sub]
  module

/-- The propagator of the electron in front of the bracket. -/
lemma line_mul_reducedBracket (Λ Λ₀ u v : ℂ) (z : Fin 4 → ℂ) (ν : Fin 4) :
    electronNum γ 1 (extMom restVec - z) * reducedBracket γ Λ Λ₀ u v z ν * shellProj γ restVec
      = (Λ⁻¹ • (((dot (extMom restVec - z) (extMom restVec - z) + 1) * (1 - u)) • γ ν
          + ((dot (extMom restVec - z) (extMom restVec - z) + 1)
            * (-2 * (1 - u) * (1 - u * v) * restVec ν + 2 * u * v * (1 - u * v) * (I * z ν))) • 1
          + (-((1 - u) ^ 2 * (dot (extMom restVec - z) (extMom restVec - z) + 1))
              + (1 - u + u ^ 2 * (1 - v) ^ 2) * dot z z + (2 - 4 * u + u ^ 2))
            • (electronNum γ 1 (extMom restVec - z) * γ ν)
          + (2 * u * (1 - u) * restVec ν + coefN u v * (I * z ν))
            • electronNum γ 1 (extMom restVec - z))
        - (2 * (1 - u - u ^ 2 / 2) * Λ₀⁻¹) • (electronNum γ 1 (extMom restVec - z) * γ ν))
        * shellProj γ restVec := by
  have hc := line_commutator h z ν
  have h1 := electronNum_mul h (extMom restVec - z)
  have ha : I • slash γ (extMom restVec) - I • slash γ z + (1:ℂ) • (1:A)
      = I • slash γ (extMom restVec - z) + (1:ℂ) • 1 := by rw [slash_sub, smul_sub]
  have hp : extMom restVec ν = I * restVec ν := rfl
  simp only [reducedBracket, petermannTerms, ha, hp, one_pow]
  set S := electronNum γ 1 (extMom restVec - z)
  set d := dot (extMom restVec - z) (extMom restVec - z) + 1
  set a := I • slash γ (extMom restVec - z) + (1:ℂ) • (1:A)
  set C := γ ν * slash γ z - slash γ z * γ ν
  have h2 : S * (a * γ ν) = (-d) • γ ν := by rw [← mul_assoc, h1, smul_mul_assoc, one_mul]
  simp only [mul_add, mul_sub, mul_smul_comm, smul_mul_assoc, add_mul, sub_mul, h1, h2, mul_one,
    smul_sub, smul_add, one_mul] at hc ⊢
  rw [hc]
  simp only [smul_add, smul_smul, coefN]
  match_scalars <;> (ring_nf; simp only [I_sq]; ring_nf)

variable (hn : ‖n‖ = 1)
include hn

/-- **The numerator of diagram IIc.** -/
theorem line_mul_reduced (Λ Λ₀ u v : ℂ) (z : Fin 4 → ℂ) (μ : Fin 4) :
    shellProj γ n * (∑ ν, γ ν * electronNum γ 1 (extMom n - z) * γ μ
        * (electronNum γ 1 (extMom restVec - z) * reducedBracket γ Λ Λ₀ u v z ν))
        * shellProj γ restVec
      = shellProj γ n * (Λ⁻¹ • (((dot (extMom restVec - z) (extMom restVec - z) + 1)) •
            (vertexForm γ μ (electronNum γ 1 (extMom n - z))
                ((1 - u) • 1 - (1 - u) ^ 2 • electronNum γ 1 (extMom restVec - z))
              + slashForm γ μ (electronNum γ 1 (extMom n - z)) ((-2 * (1 - u) * (1 - u * v)) • 1))
          + (dot (extMom n - z) (extMom n - z) + 1) •
            (coefN u v • (γ μ * electronNum γ 1 (extMom restVec - z))
              + (2 * u * v * (1 - u * v)
                * (dot (extMom restVec - z) (extMom restVec - z) + 1)) • γ μ)
          + (((1 - u + u ^ 2 * (1 - v) ^ 2) * dot z z + (2 - 4 * u + u ^ 2))
              • vertexForm γ μ (electronNum γ 1 (extMom n - z)) (electronNum γ 1 (extMom restVec - z))
            + (2 * u * (1 - u)) • slashForm γ μ (electronNum γ 1 (extMom n - z))
              (electronNum γ 1 (extMom restVec - z))))
        - (2 * (1 - u - u ^ 2 / 2) * Λ₀⁻¹) • vertexForm γ μ (electronNum γ 1 (extMom n - z))
          (electronNum γ 1 (extMom restVec - z))) * shellProj γ restVec := by
  set S₁ := electronNum γ 1 (extMom n - z) with hS₁
  set S₂ := electronNum γ 1 (extMom restVec - z)
  set d₂ := dot (extMom restVec - z) (extMom restVec - z) + 1
  set d₁ := dot (extMom n - z) (extMom n - z) + 1
  set P := shellProj γ n
  set Q := shellProj γ restVec
  -- the factor `k_ν` cancels the denominator of the outgoing electron
  have hz : P * (∑ ν, (I * z ν) • γ ν) * S₁ = d₁ • P := by
    have e0 : ∑ ν, (I * z ν) • γ ν = I • slash γ z := by
      rw [slash, Finset.smul_sum]; simp only [smul_smul]
    have e1 : I • slash γ z = (I • slash γ (extMom n) + (1:ℂ) • 1)
        - (I • slash γ (extMom n - z) + (1:ℂ) • 1) := by rw [slash_sub, smul_sub]; abel
    rw [e0, e1, mul_sub, shellProj_mul_dirac h hn, zero_sub, neg_mul, mul_assoc,
      mul_electronNum h, mul_smul_comm, mul_one]
    module
  have hE : ∑ ν, (restVec ν : ℂ) • γ ν = slashR γ restVec := rfl
  have e : ∀ ν, P * (γ ν * S₁ * γ μ * (S₂ * reducedBracket γ Λ Λ₀ u v z ν)) * Q
      = P * (Λ⁻¹ • ((d₂ * (1 - u)) • (γ ν * S₁ * γ μ * 1 * γ ν)
          + (d₂ * (-2 * (1 - u) * (1 - u * v))) • ((restVec ν : ℂ) • γ ν * S₁ * γ μ)
          + (d₂ * (2 * u * v * (1 - u * v))) • ((I * z ν) • γ ν * S₁ * γ μ)
          + (-((1 - u) ^ 2 * d₂) + (1 - u + u ^ 2 * (1 - v) ^ 2) * dot z z + (2 - 4 * u + u ^ 2))
            • (γ ν * S₁ * γ μ * S₂ * γ ν)
          + (2 * u * (1 - u)) • ((restVec ν : ℂ) • γ ν * S₁ * γ μ * S₂)
          + coefN u v • ((I * z ν) • γ ν * S₁ * γ μ * S₂))
        - (2 * (1 - u - u ^ 2 / 2) * Λ₀⁻¹) • (γ ν * S₁ * γ μ * S₂ * γ ν)) * Q := fun ν => by
    rw [mul_assoc P, mul_assoc (γ ν * S₁ * γ μ), line_mul_reducedBracket h, mul_assoc P]
    congr 1
    rw [← mul_assoc]
    congr 1
    simp only [mul_add, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, smul_add, smul_smul,
      mul_assoc]
    module
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun ν _ => e ν, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_mul, hE]
  have hz1 : P * ((∑ ν, (I * z ν) • γ ν) * S₁ * γ μ) = P * (d₁ • γ μ) := by
    rw [← mul_assoc, ← mul_assoc, hz, smul_mul_assoc, mul_smul_comm]
  have hz2 : P * ((∑ ν, (I * z ν) • γ ν) * S₁ * γ μ * S₂) = P * (d₁ • (γ μ * S₂)) := by
    rw [← mul_assoc, hz1, mul_assoc, smul_mul_assoc]
  congr 1
  simp only [map_sub, map_smul, vertexForm_apply, slashForm_apply, mul_add, mul_sub,
    mul_smul_comm, hz1, hz2, mul_one, smul_add, smul_sub, smul_smul]
  module

end KarplusKroll
