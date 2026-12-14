/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.DiagramIIc
import KarplusKroll.OnShell
public import Mathlib.Analysis.Matrix.Normed

/-!
# The results for Dirac matrices

The other files work in an abstract algebra with Euclidean gamma matrices. Here the algebra is that
of the complex `4 × 4` matrices, and the gamma matrices come from the Dirac representation
`γ⁰, γ¹, γ², γ³` with signature `(+,-,-,-)`: `γ_j = -i γʲ` and `γ₄ = γ⁰`. The entries of `γ⁰, …, γ³`
are those of the matrices with the same names in physlib (`Physlib.Relativity.CliffordAlgebra`).

## Main statements

* `KarplusKroll.euclideanGamma_diracGamma`: these matrices satisfy `γ_μ γ_ν + γ_ν γ_μ = 2 δ_μν`.
* `KarplusKroll.I_smul_slash_diracGamma`: `iγ·p + κ = -(γ⁰ E - 𝛄·𝐩 - κ)` for `p = (𝐩, iE)`, so the
  Dirac equation of Karplus and Kroll is the usual one.
* `KarplusKroll.tendsto_diagramReg_dirac`: diagram IIc gives the integrand of (42) with the
  corrected sign in (31).
* `KarplusKroll.not_tendsto_diagramReg_printed_dirac`: it does not give (42) as printed.
* `KarplusKroll.tendsto_vertexReg_sub_dirac`, `KarplusKroll.spinor_vertexReg_onShell_dirac`: the
  renormalized vertex (32) and the on-shell condition.
-/

public section

open Complex Filter Topology
open scoped Matrix.Norms.Operator

namespace KarplusKroll

/-- The matrix `γ⁰` in the Dirac representation. -/
@[expose] def dirac0 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- The matrix `γ¹` in the Dirac representation. -/
@[expose] def dirac1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]

/-- The matrix `γ²` in the Dirac representation. -/
@[expose] noncomputable def dirac2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -I; 0, 0, I, 0; 0, I, 0, 0; -I, 0, 0, 0]

/-- The matrix `γ³` in the Dirac representation. -/
@[expose] def dirac3 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

/-- The Euclidean gamma matrices of Karplus and Kroll. -/
@[expose] noncomputable def diracGamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![-I • dirac1, -I • dirac2, -I • dirac3, dirac0]

private lemma sq0 : dirac0 * dirac0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dirac0, Matrix.mul_apply, Fin.sum_univ_four]

private lemma sq1 : dirac1 * dirac1 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dirac1, Matrix.mul_apply, Fin.sum_univ_four]

private lemma sq2 : dirac2 * dirac2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dirac2, Matrix.mul_apply, Fin.sum_univ_four]

private lemma sq3 : dirac3 * dirac3 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dirac3, Matrix.mul_apply, Fin.sum_univ_four]

private lemma anti10 : dirac1 * dirac0 = -(dirac0 * dirac1) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dirac0, dirac1, Matrix.mul_apply, Fin.sum_univ_four]

private lemma anti20 : dirac2 * dirac0 = -(dirac0 * dirac2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dirac0, dirac2, Matrix.mul_apply, Fin.sum_univ_four]

private lemma anti21 : dirac2 * dirac1 = -(dirac1 * dirac2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dirac1, dirac2, Matrix.mul_apply, Fin.sum_univ_four]

private lemma anti30 : dirac3 * dirac0 = -(dirac0 * dirac3) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dirac0, dirac3, Matrix.mul_apply, Fin.sum_univ_four]

private lemma anti31 : dirac3 * dirac1 = -(dirac1 * dirac3) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dirac1, dirac3, Matrix.mul_apply, Fin.sum_univ_four]

private lemma anti32 : dirac3 * dirac2 = -(dirac2 * dirac3) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dirac2, dirac3, Matrix.mul_apply, Fin.sum_univ_four]

/-- The matrices satisfy the Euclidean Clifford relations. -/
theorem euclideanGamma_diracGamma : EuclideanGamma diracGamma := by
  constructor
  · intro μ
    fin_cases μ <;> simp [diracGamma, sq0, sq1, sq2, sq3, smul_smul]
  · intro μ ν h
    fin_cases μ <;> fin_cases ν <;> first
      | exact absurd rfl h
      | simp [diracGamma, anti10, anti20, anti21, anti30, anti31, anti32, smul_smul]

/-- For `p = (𝐩, iE)` the Dirac operator `iγ·p + κ` of Karplus and Kroll is the usual one,
`-(γ⁰ E - 𝛄·𝐩 - κ)`. -/
theorem I_smul_slash_diracGamma (p₁ p₂ p₃ E κ : ℂ) :
    I • slash diracGamma ![p₁, p₂, p₃, I * E] + κ • 1
      = -(E • dirac0 - (p₁ • dirac1 + p₂ • dirac2 + p₃ • dirac3)
        - κ • 1) := by
  simp only [slash, diracGamma, Fin.sum_univ_four, Matrix.cons_val]
  match_scalars <;> ring_nf <;> simp

variable {κ lam M : ℝ}

/-- The projector `(1 + γ⁰)/2` solves the Dirac equation at rest from both sides. -/
private lemma exists_spinor (κ : ℝ) : ∃ P : Matrix (Fin 4) (Fin 4) ℂ,
    P * (I • slash diracGamma (mom κ 0) + (κ : ℂ) • 1) = 0 ∧
      (I • slash diracGamma (mom κ 0) + (κ : ℂ) • 1) * P = 0 ∧ P * P ≠ 0 := by
  have h3 : diracGamma 3 = dirac0 := rfl
  have e : I • slash diracGamma (mom κ 0) + (κ : ℂ) • 1
      = (κ : ℂ) • (1 - dirac0) := by
    rw [slash_mom_zero, h3, smul_smul, ← mul_assoc, I_mul_I]; module
  refine ⟨1 + dirac0, ?_, ?_, fun h => ?_⟩
  · rw [e, mul_smul_comm, add_mul, mul_sub, mul_sub, sq0]; simp
  · rw [e, smul_mul_assoc, sub_mul, mul_add, mul_add, sq0]; simp [add_comm]
  · have h00 := congrFun (congrFun h 0) 0
    simp [dirac0, Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Karplus–Kroll (32) with the corrected sign in (31), for Dirac matrices. -/
theorem tendsto_vertexReg_sub_dirac (hκ : 0 < κ) (hl : 0 < lam) (a b : E4) (μ : Fin 4) :
    Tendsto (fun M => vertexReg diracGamma κ lam M a b μ
        - ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • diracGamma μ) atTop
      (𝓝 ((-(1 / (2 * Real.pi)) : ℂ) • ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
        (u : ℂ) • bracket diracGamma (-1) κ lam a b μ u v)) :=
  tendsto_vertexReg_sub euclideanGamma_diracGamma hκ hl a b μ

/-- The on-shell condition for Dirac matrices and spinors. -/
theorem spinor_vertexReg_onShell_dirac (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M) (μ : Fin 4)
    {ψ' ψ : Fin 4 → ℂ}
    (hψ' : Matrix.vecMul ψ' (I • slash diracGamma (mom κ 0) + (κ : ℂ) • 1) = 0)
    (hψ : Matrix.mulVec (I • slash diracGamma (mom κ 0) + (κ : ℂ) • 1) ψ = 0) :
    dotProduct ψ' (Matrix.mulVec (vertexReg diracGamma κ lam M 0 0 μ) ψ)
      = ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ)
        * dotProduct ψ' (Matrix.mulVec (diracGamma μ) ψ) := by
  -- write the spinors as matrices with equal rows or equal columns
  have key : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, (Matrix.replicateRow (Fin 4) ψ' * X
      * Matrix.replicateCol (Fin 4) ψ) 0 0 = dotProduct ψ' (Matrix.mulVec X ψ) := fun X => by
    rw [mul_assoc]
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec]
  have h1 : Matrix.replicateRow (Fin 4) ψ'
      * (I • slash diracGamma (mom κ 0) + (κ : ℂ) • 1) = 0 := by
    rw [← Matrix.replicateRow_vecMul, hψ']; rfl
  have h2 : (I • slash diracGamma (mom κ 0) + (κ : ℂ) • 1) * Matrix.replicateCol (Fin 4) ψ = 0 := by
    rw [← Matrix.replicateCol_mulVec, hψ]; rfl
  have h := congrFun (congrFun
    (spinor_vertexReg_onShell euclideanGamma_diracGamma hκ hl hM μ h1 h2) 0) 0
  rwa [Matrix.smul_apply, key, key, smul_eq_mul] at h

/-- **Diagram IIc for Dirac matrices**: the Feynman rules give the integrand of Karplus–Kroll (42)
with the corrected sign in (31). -/
theorem tendsto_diagramReg_dirac (hκ : 0 < κ) (hl : 0 < lam) (p₁ : Fin 4 → ℂ) (k : E4)
    (μ : Fin 4) :
    Tendsto (fun M => diagramReg diracGamma κ lam M p₁ k μ) atTop
      (𝓝 ((-(1 / (2 * Real.pi)) : ℂ) • integrand42 diracGamma (-1) κ lam p₁ k μ)) :=
  tendsto_diagramReg euclideanGamma_diracGamma hκ hl p₁ k μ

/-- **The Feynman rules do not give (42) as printed**, for Dirac matrices, `p₁ = p₂` at rest, `μ`
the time direction, and real `k ≠ 0` orthogonal to the time axis with `k² ≠ 2κ²`. -/
theorem not_tendsto_diagramReg_printed_dirac (hκ : 0 < κ) (hl : 0 < lam) {k : E4} (hk : k ≠ 0)
    (hk3 : k 3 = 0) (hk2 : ‖k‖ ^ 2 ≠ 2 * κ ^ 2) :
    ¬ Tendsto (fun M => diagramReg diracGamma κ lam M (mom κ 0) k 3) atTop
      (𝓝 ((-(1 / (2 * Real.pi)) : ℂ) • integrand42 diracGamma 1 κ lam (mom κ 0) k 3)) := by
  obtain ⟨P, h1, h2, h3⟩ := exists_spinor κ
  intro ht
  refine not_tendsto_diagramReg_printed euclideanGamma_diracGamma hκ hl hk hk3 hk2 h1 h2 h3 ?_
  have h := (ht.const_mul P).mul_const P
  rw [mul_smul_comm, smul_mul_assoc] at h
  exact h

end KarplusKroll
