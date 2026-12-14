/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Module

/-!
# Euclidean gamma matrices in an abstract algebra

Karplus and Kroll use four gamma matrices with `γ_μ γ_ν + γ_ν γ_μ = 2 δ_μν` and momenta with
`p² = 𝐩² - p₀²`, so an on-shell momentum has an imaginary fourth component. We work in any
`ℂ`-algebra with four such generators and with momenta in `Fin 4 → ℂ`.

## Main statements

* `KarplusKroll.EuclideanGamma.contract1`, `contract2`, `contract3`: the contractions
  `∑ ν, γ_ν x γ_ν` for `x` a product of one, two or three slashed momenta.
-/

@[expose] public section

open Complex

namespace KarplusKroll

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Four generators with `γ_μ γ_ν + γ_ν γ_μ = 2 δ_μν`. -/
structure EuclideanGamma (γ : Fin 4 → A) : Prop where
  sq : ∀ μ, γ μ * γ μ = 1
  anti : ∀ μ ν, μ ≠ ν → γ μ * γ ν = -(γ ν * γ μ)

/-- The slashed momentum `γ·p`. -/
noncomputable def slash (γ : Fin 4 → A) (p : Fin 4 → ℂ) : A := ∑ μ, p μ • γ μ

/-- The bilinear (not sesquilinear) product `p·q`. -/
def dot (p q : Fin 4 → ℂ) : ℂ := ∑ μ, p μ * q μ

lemma dot_comm (p q : Fin 4 → ℂ) : dot p q = dot q p := by simp only [dot, mul_comm]

lemma dot_sub_self (p q : Fin 4 → ℂ) :
    dot (p - q) (p - q) = dot p p - 2 * dot p q + dot q q := by
  simp only [dot, Fin.sum_univ_four, Pi.sub_apply]; ring

variable {γ : Fin 4 → A}

lemma slash_lin (x y : ℂ) (p q : Fin 4 → ℂ) :
    slash γ (x • p + y • q) = x • slash γ p + y • slash γ q := by
  simp only [slash, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

lemma slash_sub (p q : Fin 4 → ℂ) : slash γ (p - q) = slash γ p - slash γ q := by
  simp only [slash, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma gamma_eq_slash (μ : Fin 4) : γ μ = slash γ (Pi.single μ 1) := by
  simp [slash, Pi.single_apply]

namespace EuclideanGamma

variable (h : EuclideanGamma γ)
include h

/-- Moving a slashed momentum past a gamma matrix. -/
lemma slash_mul_gamma (p : Fin 4 → ℂ) (μ : Fin 4) :
    slash γ p * γ μ = (2 * p μ) • 1 - γ μ * slash γ p := by
  have e : ∀ ν, γ ν * γ μ = (if ν = μ then (2:ℂ) • (1:A) else 0) - γ μ * γ ν := by
    intro ν
    split_ifs with H
    · subst H; rw [h.sq]; module
    · rw [h.anti ν μ H]; simp
  simp only [slash, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, e, smul_sub,
    Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  module

/-- The anticommutator of two slashed momenta. -/
lemma slash_mul_slash (p q : Fin 4 → ℂ) :
    slash γ p * slash γ q = (2 * dot p q) • 1 - slash γ q * slash γ p := by
  conv_lhs => rw [slash.eq_def γ q]
  conv_rhs => rw [slash.eq_def γ q]
  simp only [dot, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    slash_mul_gamma h, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by congr 1; ring

/-- A slashed momentum squares to `p²`. -/
lemma slash_sq (p : Fin 4 → ℂ) : slash γ p * slash γ p = dot p p • 1 := by
  have := slash_mul_slash h p p
  have h2 : (2:ℂ) • (slash γ p * slash γ p) = (2:ℂ) • (dot p p • (1:A)) := by
    rw [two_smul]; nth_rw 1 [this]; module
  exact smul_right_injective A (two_ne_zero (α := ℂ)) h2

/-- The Clifford relation, solved for `γ_μ γ_ν`. -/
lemma gamma_mul_gamma (μ ν : Fin 4) :
    γ μ * γ ν = (if μ = ν then (2:ℂ) • (1:A) else 0) - γ ν * γ μ := by
  split_ifs with H
  · subst H; rw [h.sq]; module
  · rw [h.anti μ ν H]; simp

/-- `∑ ν, γ_ν γ_ν = 4`. -/
lemma contract0 : ∑ ν, γ ν * γ ν = (4:ℂ) • (1:A) := by
  simp only [h.sq, Fin.sum_univ_four]; module

/-- Moving one slash through the contraction. -/
lemma contract_step (x : A) (p : Fin 4 → ℂ) :
    ∑ ν, γ ν * (x * slash γ p) * γ ν
      = (2:ℂ) • (slash γ p * x) - (∑ ν, γ ν * x * γ ν) * slash γ p := by
  have : ∀ ν, γ ν * (x * slash γ p) * γ ν
      = (2:ℂ) • ((p ν • γ ν) * x) - γ ν * x * γ ν * slash γ p := by
    intro ν
    rw [mul_assoc, mul_assoc, slash_mul_gamma h]
    simp only [mul_sub, mul_smul_comm, mul_one, smul_mul_assoc, mul_assoc]; module
  simp only [this, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_mul]
  rfl

/-- `∑ ν, γ_ν p̸ γ_ν = -2 p̸`. -/
lemma contract1 (p : Fin 4 → ℂ) : ∑ ν, γ ν * slash γ p * γ ν = (-2:ℂ) • slash γ p := by
  have := contract_step h 1 p
  simp only [one_mul, mul_one, contract0 h, smul_mul_assoc] at this
  rw [this]; module

/-- `∑ ν, γ_ν p̸ q̸ γ_ν = 4 p·q`. -/
lemma contract2 (p q : Fin 4 → ℂ) :
    ∑ ν, γ ν * (slash γ p * slash γ q) * γ ν = (4 * dot p q) • (1:A) := by
  rw [contract_step h, contract1 h, smul_mul_assoc, slash_mul_slash h p q]; module

/-- `∑ ν, γ_ν p̸ q̸ r̸ γ_ν = -2 r̸ q̸ p̸`. -/
lemma contract3 (p q r : Fin 4 → ℂ) :
    ∑ ν, γ ν * (slash γ p * slash γ q * slash γ r) * γ ν
      = (-2:ℂ) • (slash γ r * slash γ q * slash γ p) := by
  rw [contract_step h, contract2 h, smul_mul_assoc, one_mul, ← mul_assoc]
  have e := slash_mul_slash h p q
  rw [mul_assoc, e]
  simp only [mul_sub, mul_smul_comm, mul_one, mul_assoc]; module

end EuclideanGamma

end KarplusKroll
