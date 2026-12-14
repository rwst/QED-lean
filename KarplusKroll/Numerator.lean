/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.Gamma
import Mathlib.Tactic.Module

/-!
# The numerator of the one-loop vertex: Karplus–Kroll (30) and (31)

After Feynman parametrization and the shift of the loop momentum, the numerator of the second-order
vertex is `∑ ν, γ_ν (iγ·P - κ) γ_μ (iγ·Q - κ) γ_ν` plus terms with the loop momentum, where
`P = p'(1-uv) - p''u(1-v)` and `Q = p''(1-u+uv) - p'uv`. Equation (30) says that this is
`4κ²(1-u-u²/2) γ_μ + 2 K_μ`, with `K_μ` given by (31).

## Main statements

* `KarplusKroll.numerator_corrected`: (30) holds if one sign in (31) is changed.
* `KarplusKroll.numerator_printed`: with the printed sign, (30) is off by
  `4(1-u) [(p'²+κ²)(1-uv) + (p''²+κ²)(1-u+uv)] γ_μ`.
* `KarplusKroll.K31_mul_spinor`: for `p'' = p₂` on shell and acting on a solution of the Dirac
  equation, the corrected `K_ν(p₂-k, p₂)` is the sum `A₁+A₂+A₃+B+C+D+E` of Petermann,
  Nucl. Phys. 5, 677 (1958), Eq. (2.2), without the factor `Λ'⁻²`.
-/

@[expose] public section

open Complex

namespace KarplusKroll

variable {A : Type*} [Ring A] [Algebra ℂ A] {γ : Fin 4 → A}

/-- The scalar `(p'²+κ²)(1-uv) + (p''²+κ²)(1-u+uv)`, zero if both momenta are on shell. -/
def offShell (κ u v : ℂ) (p q : Fin 4 → ℂ) : ℂ :=
  (dot p p + κ ^ 2) * (1 - u * v) + (dot q q + κ ^ 2) * (1 - u + u * v)

/-- Karplus–Kroll (31), term by term. The parameter `s` is the sign of the off-shell term
`(1-u) γ_μ [(p'²+κ²)(1-uv) + (p''²+κ²)(1-u+uv)]`: printed is `s = 1`, correct is `s = -1`.
The last term is `κ u (1-u) σ_{μν} (p'-p'')_ν` with `σ_{μν} = (1/2i) [γ_μ, γ_ν]`, the convention
fixed by (55). -/
noncomputable def K31 (γ : Fin 4 → A) (s κ u v : ℂ) (p q : Fin 4 → ℂ) (μ : Fin 4) : A :=
  let a := I • slash γ p + κ • 1
  let b := I • slash γ q + κ • 1
  (1 - u) • (a * γ μ * b)
  - a * ((κ * (1 - u ^ 2)) • γ μ + (I * (1 - u) * (1 - u * v) * (p μ + q μ)) • 1
      - (I * (1 - u + 2 * u * v) * (1 - u * v) * (p μ - q μ)) • 1)
  - ((κ * (1 - u ^ 2)) • γ μ + (I * (1 - u + u * v) * (1 - u) * (p μ + q μ)) • 1
      + (I * (1 - u + u * v) * (1 + u - 2 * u * v) * (p μ - q μ)) • 1) * b
  + (s * (1 - u) * offShell κ u v p q) • γ μ
  - (I * κ * (p μ - q μ) * u * (1 + u) * (1 - 2 * v)) • 1
  + (dot (p - q) (p - q) * (1 - u + u ^ 2 * v * (1 - v))) • γ μ
  + (κ * u * (1 - u) * (-I / 2)) • (γ μ * slash γ (p - q) - slash γ (p - q) * γ μ)

/-- The dependence of `K31` on the sign. -/
lemma K31_sub (s t κ u v : ℂ) (p q : Fin 4 → ℂ) (μ : Fin 4) :
    K31 γ s κ u v p q μ - K31 γ t κ u v p q μ = ((s - t) * (1 - u) * offShell κ u v p q) • γ μ := by
  simp only [K31]; module

/-- (30): the `k`-independent part of the numerator. -/
theorem numerator (h : EuclideanGamma γ) (s κ u v : ℂ) (p q : Fin 4 → ℂ) (μ : Fin 4) :
    ∑ ν, γ ν * ((I • slash γ ((1 - u * v) • p + (-(u * (1 - v))) • q) - κ • 1) * γ μ
        * (I • slash γ ((-(u * v)) • p + (1 - u + u * v) • q) - κ • 1)) * γ ν
      = (4 * κ ^ 2 * (1 - u - u ^ 2 / 2)) • γ μ + (2:ℂ) • K31 γ s κ u v p q μ
        - (2 * (s + 1) * (1 - u) * offShell κ u v p q) • γ μ := by
  set P := (1 - u * v) • p + (-(u * (1 - v))) • q with hP
  set Q := (-(u * v)) • p + (1 - u + u * v) • q with hQ
  have key : ∑ ν, γ ν * ((I • slash γ P - κ • 1) * γ μ * (I • slash γ Q - κ • 1)) * γ ν
      = (2:ℂ) • (slash γ Q * γ μ * slash γ P) - (4 * I * κ * (P μ + Q μ)) • 1
        - (2 * κ ^ 2) • γ μ := by
    have c3 := h.contract3 P (Pi.single μ 1) Q
    have c2 := h.contract2 P (Pi.single μ 1)
    have c2' := h.contract2 (Pi.single μ 1) Q
    have c1 := h.contract1 (Pi.single μ 1)
    rw [← gamma_eq_slash] at c3 c2 c2' c1
    have d1 : dot P (Pi.single μ 1) = P μ := by simp [dot, Pi.single_apply]
    have d2 : dot (Pi.single μ 1) Q = Q μ := by simp [dot, Pi.single_apply]
    rw [d1] at c2; rw [d2] at c2'
    have e : ∀ ν, γ ν * ((I • slash γ P - κ • 1) * γ μ * (I • slash γ Q - κ • 1)) * γ ν
        = (-1:ℂ) • (γ ν * (slash γ P * γ μ * slash γ Q) * γ ν)
          - (I * κ) • (γ ν * (slash γ P * γ μ) * γ ν) - (I * κ) • (γ ν * (γ μ * slash γ Q) * γ ν)
          + (κ ^ 2) • (γ ν * γ μ * γ ν) := by
      intro ν
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
        smul_smul, mul_assoc, I_mul_I]
      module
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
      c3, c2, c2', c1]
    module
  rw [key]
  have r1 := h.slash_mul_gamma p μ
  have r2 := h.slash_mul_gamma q μ
  have r3 := h.slash_mul_slash q p
  have r4 := h.slash_sq p
  have r5 := h.slash_sq q
  rw [dot_comm q p] at r3
  simp only [K31, hP, hQ, slash_lin, slash_sub, dot_sub_self, offShell, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, smul_smul, one_mul, mul_one, mul_assoc, smul_add, smul_sub, r1, r2, r3, r4, r5]
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring_nf

/-- (30) with the corrected sign in (31). -/
theorem numerator_corrected (h : EuclideanGamma γ) (κ u v : ℂ) (p q : Fin 4 → ℂ) (μ : Fin 4) :
    ∑ ν, γ ν * ((I • slash γ ((1 - u * v) • p + (-(u * (1 - v))) • q) - κ • 1) * γ μ
        * (I • slash γ ((-(u * v)) • p + (1 - u + u * v) • q) - κ • 1)) * γ ν
      = (4 * κ ^ 2 * (1 - u - u ^ 2 / 2)) • γ μ + (2:ℂ) • K31 γ (-1) κ u v p q μ := by
  rw [numerator h (-1)]; simp

/-- (30) fails with (31) as printed, by a multiple of `offShell`. -/
theorem numerator_printed (h : EuclideanGamma γ) (κ u v : ℂ) (p q : Fin 4 → ℂ) (μ : Fin 4) :
    ∑ ν, γ ν * ((I • slash γ ((1 - u * v) • p + (-(u * (1 - v))) • q) - κ • 1) * γ μ
        * (I • slash γ ((-(u * v)) • p + (1 - u + u * v) • q) - κ • 1)) * γ ν
      = (4 * κ ^ 2 * (1 - u - u ^ 2 / 2)) • γ μ + (2:ℂ) • K31 γ 1 κ u v p q μ
        - (4 * (1 - u) * offShell κ u v p q) • γ μ := by
  rw [numerator h 1]; module

/-- Petermann (2.2), terms `A₁, A₂, A₃, B, C, D, E` without the common factor `Λ'⁻²`, written with
`κ` for his `m`. The term `B` carries the sign that is wrong in Karplus–Kroll (31). -/
noncomputable def petermannTerms (γ : Fin 4 → A) (κ u v : ℂ) (p₂ k : Fin 4 → ℂ) (ν : Fin 4) : A :=
  let a := I • slash γ p₂ - I • slash γ k + κ • 1
  (-(κ * (1 - u ^ 2))) • (a * γ ν)
  - (I * (2 * p₂ ν - k ν) * (1 - u) * (1 - u * v)) • a
  - (I * k ν * (1 - u + 2 * u * v) * (1 - u * v)) • a
  - ((1 - u) * (1 - u * v) * (dot (p₂ - k) (p₂ - k) + κ ^ 2)) • γ ν
  + (I * k ν * κ * u * (1 + u) * (1 - 2 * v)) • 1
  + (dot k k * (1 - u + u ^ 2 * v * (1 - v))) • γ ν
  - (κ * u * (1 - u) * (-I / 2)) • (γ ν * slash γ k - slash γ k * γ ν)

/-- On solutions `ψ` of the Dirac equation the corrected `K_ν(p₂-k, p₂)` is Petermann's sum. -/
theorem K31_mul_spinor {κ u v : ℂ} {p₂ k : Fin 4 → ℂ} (hp : dot p₂ p₂ + κ ^ 2 = 0) {ψ : A}
    (hψ : (I • slash γ p₂ + κ • 1) * ψ = 0) (ν : Fin 4) :
    K31 γ (-1) κ u v (p₂ - k) p₂ ν * ψ = petermannTerms γ κ u v p₂ k ν * ψ := by
  have e : K31 γ (-1) κ u v (p₂ - k) p₂ ν = petermannTerms γ κ u v p₂ k ν
      + ((1 - u) • ((I • slash γ (p₂ - k) + κ • 1) * γ ν)
        - ((κ * (1 - u ^ 2)) • γ ν
          + (I * (1 - u + u * v) * (1 - u) * ((p₂ - k) ν + p₂ ν)) • 1
          + (I * (1 - u + u * v) * (1 + u - 2 * u * v) * ((p₂ - k) ν - p₂ ν)) • 1))
        * (I • slash γ p₂ + κ • 1) := by
    have hd : dot (p₂ - k - p₂) (p₂ - k - p₂) = dot k k := by
      simp only [dot, Fin.sum_univ_four, Pi.sub_apply]; ring
    simp only [K31, petermannTerms, offShell, hp, hd, zero_mul, add_zero, slash_sub, Pi.sub_apply,
      sub_mul, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      mul_assoc]
    module
  rw [e, add_mul, mul_assoc _ _ ψ, hψ, mul_zero, add_zero]

end KarplusKroll
