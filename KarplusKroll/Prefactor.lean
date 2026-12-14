/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.DiracMatrices
import KarplusKroll.OnShell
public import KarplusKroll.PositionSpace

/-!
# The prefactor of Karplus–Kroll (42)

By `KarplusKroll.positionIIc_eq` the constant in front of diagram IIc in momentum space is
`eα²/(π²ħc)`. The integral over the inner photon momentum contributes `d⁴l = i d⁴l_E`, and the
renormalized inner vertex contributes the constant of `KarplusKroll.tendsto_diagramReg`. The result
for one graph is `(ieα²/8π⁴ħc)(2π)⁴`, the prefactor of (41).

In (42) the prefactor is `(ieα²/4π⁴ħc)(2π)⁴`, twice as large. The factor `2` is explicit in (36c),
compared with (36b): in (34) either of the two vertices `Γ_ν` can be the corrected one, so there is
also the mirror image of IIc. We prove that the mirror image has the same constant and that its
matrix element is that of IIc read backwards, with `p₁` and `p₂` exchanged. Reading backwards and
exchanging the momenta does not change the coefficients of `γ_μ` and of the magnetic moment term
`σ_μν (p₁-p₂)_ν`. In this sense the mirror image doubles the result, as Karplus and Kroll assume.

## Main statements

* `KarplusKroll.tendsto_amplitudeReg`: one graph, with the prefactor `(ieα²/8π⁴ħc)(2π)⁴`.
* `KarplusKroll.Reversal.map_amplitudeMirrorReg`: the mirror image is the same amplitude, reversed.
* `KarplusKroll.tendsto_amplitude_add_mirror`: both graphs give (42) with its prefactor.
* `KarplusKroll.tendsto_amplitude_add_mirror_dirac`: the same for Dirac matrices.
-/

public section

open Complex MeasureTheory Filter Topology

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {κ lam M e hc : ℝ}

/-! ## One graph -/

/-- The inner loop of IIc with its renormalization term removed. Here `d⁴l = i d⁴l_E`, and the
subtracted constant is the value of the same integral on the mass shell, see
`KarplusKroll.spinor_integral_onShell`. -/
@[expose] noncomputable def innerLoop (γ : Fin 4 → A) (κ lam M : ℝ) (a b : E4) (ν : Fin 4) : A :=
  I • ((∫ l, vertexIntegrand γ κ lam M a b ν l) - (-(2 * Real.pi ^ 2 * renormB κ lam M) : ℂ) • γ ν)

/-- Diagram IIc, one graph, at fixed momentum `k` of the outer photon: the integrand of `d⁴k`
between the wave functions of momentum `p₁` and `p₂`. The constant is the one of
`KarplusKroll.positionIIc_eq`. -/
@[expose] noncomputable def amplitudeReg (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ) (p₁ : Fin 4 → ℂ)
    (k : E4) (μ : Fin 4) : A :=
  (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ) • ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
    ∑ ν, electronLine γ κ p₁ k μ ν * innerLoop γ κ lam M (-k) 0 ν

/-- The mirror image of IIc at fixed momentum `k` of the outer photon, with the outgoing electron at
rest and the momentum `p₂` of the incoming electron arbitrary. The constant is the one of
`KarplusKroll.positionIIcMirror_eq`. -/
@[expose] noncomputable def amplitudeMirrorReg (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ)
    (p₂ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) : A :=
  (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ) • ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
    ∑ ν, innerLoop γ κ lam M 0 (-k) ν * electronProp γ κ (mom κ (-k)) * γ μ
      * electronProp γ κ (p₂ - fun i => (k i : ℂ)) * γ ν

/-- The prefactor of (42). -/
@[expose] noncomputable def prefactor42 (e hc : ℝ) : ℂ :=
  I * e * fineStructure e hc ^ 2 / (4 * Real.pi ^ 4 * hc) * (2 * Real.pi) ^ 4

private lemma integral_eq_vertexReg (γ : Fin 4 → A) (κ lam M : ℝ) (a b : E4) (ν : Fin 4) :
    ∫ l, vertexIntegrand γ κ lam M a b ν l
      = (-(4 * Real.pi ^ 3) : ℂ) • vertexReg γ κ lam M a b ν := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [vertexReg, smul_smul]
  have : (-(4 * Real.pi ^ 3) : ℂ) * -(1 / (4 * Real.pi ^ 3)) = 1 := by field_simp
  rw [this, one_smul]

private lemma innerLoop_eq (γ : Fin 4 → A) (κ lam M : ℝ) (a b : E4) (ν : Fin 4) :
    innerLoop γ κ lam M a b ν = (-(4 * Real.pi ^ 3 * I) : ℂ) • (vertexReg γ κ lam M a b ν
      - ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • γ ν) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [innerLoop, integral_eq_vertexReg]
  match_scalars <;> field_simp
  ring

/-- The product of the propagators and vertices is the one in `KarplusKroll.positionIIc_eq`, for
`s = electronProp γ κ`, `p₂ = mom κ 0` and the photon propagators `1/(k²+λ²)` and `photonReg`. -/
lemma electronLine_mul_vertexIntegrand (γ : Fin 4 → A) (κ lam M : ℝ) (p₁ : Fin 4 → ℂ) (k l : E4)
    (μ ν : Fin 4) :
    electronLine γ κ p₁ k μ ν * vertexIntegrand γ κ lam M (-k) 0 ν l
      = ∑ ρ, photonReg lam M l • (γ ν * electronProp γ κ (p₁ - fun i => (k i : ℂ)) * γ μ
        * electronProp γ κ (mom κ 0 - fun i => (k i : ℂ))
        * (γ ρ * electronProp γ κ ((mom κ 0 - fun i => (k i : ℂ)) - fun i => (l i : ℂ)) * γ ν
          * electronProp γ κ (mom κ 0 - fun i => (l i : ℂ)) * γ ρ)) := by
  have h : ∀ q : E4, (mom κ 0 - fun i => (q i : ℂ)) = mom κ (-q) := fun q => by
    funext i; simp only [mom, Pi.sub_apply, PiLp.neg_apply, PiLp.zero_apply]; push_cast; ring
  have h' : (mom κ (-k) - fun i => (l i : ℂ)) = mom κ (-k - l) := by
    funext i; simp only [mom, Pi.sub_apply, PiLp.sub_apply, PiLp.neg_apply]; push_cast; ring
  rw [h, h, h', electronLine, vertexIntegrand, mul_smul_comm, Finset.mul_sum, Finset.smul_sum,
    zero_sub]

variable [CompleteSpace A]

/-- The constant removed from the inner loop is the value of the loop on the mass shell. -/
theorem spinor_integral_onShell (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M)
    (μ : Fin 4) {ψ' ψ : A} (hψ' : ψ' * (I • slash γ (mom κ 0) + (κ : ℂ) • 1) = 0)
    (hψ : (I • slash γ (mom κ 0) + (κ : ℂ) • 1) * ψ = 0) :
    ψ' * innerLoop γ κ lam M 0 0 μ * ψ = 0 := by
  rw [innerLoop_eq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    spinor_vertexReg_onShell h hκ hl hM μ hψ' hψ, mul_smul_comm, smul_mul_assoc, sub_self,
    smul_zero]

omit [CompleteSpace A] in
private lemma amplitudeReg_eq (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ) (p₁ : Fin 4 → ℂ) (k : E4)
    (μ : Fin 4) : amplitudeReg e hc γ κ lam M p₁ k μ
      = (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) * -(4 * Real.pi ^ 3 * I) : ℂ)
        • diagramReg γ κ lam M p₁ k μ := by
  simp only [amplitudeReg, diagramReg, innerLoop_eq, mul_smul_comm, ← Finset.smul_sum]
  rw [mul_smul, smul_comm (-(4 * Real.pi ^ 3 * I) : ℂ)]

/-- **One graph of diagram IIc with its prefactor**: `(ieα²/8π⁴ħc)(2π)⁴` times the integrand of (42)
with the corrected sign in (31). -/
theorem tendsto_amplitudeReg (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (e hc : ℝ)
    (p₁ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) :
    Tendsto (fun M => amplitudeReg e hc γ κ lam M p₁ k μ) atTop
      (𝓝 ((I * e * fineStructure e hc ^ 2 / (8 * Real.pi ^ 4 * hc) * (2 * Real.pi) ^ 4 : ℂ)
        • integrand42 γ (-1) κ lam p₁ k μ)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have ht := (tendsto_diagramReg h hκ hl p₁ k μ).const_smul
    (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) * -(4 * Real.pi ^ 3 * I) : ℂ)
  simp only [← amplitudeReg_eq, smul_smul] at ht
  convert ht using 3
  rcases eq_or_ne (hc : ℂ) 0 with h0 | h0
  · simp [h0]
  · field_simp; ring

/-! ## The mirror image -/

omit [CompleteSpace A] in
/-- A linear map that reverses products and fixes the gamma matrices. -/
structure Reversal (γ : Fin 4 → A) (ρ : A →L[ℂ] A) : Prop where
  map_one : ρ 1 = 1
  map_mul : ∀ x y, ρ (x * y) = ρ y * ρ x
  map_gamma : ∀ μ, ρ (γ μ) = γ μ

namespace Reversal

variable {ρ : A →L[ℂ] A} (hρ : Reversal γ ρ)
include hρ

omit [CompleteSpace A] in
lemma map_slash (p : Fin 4 → ℂ) : ρ (slash γ p) = slash γ p := by
  simp only [slash, map_sum, map_smul, hρ.map_gamma]

omit [CompleteSpace A] in
lemma map_electronProp (κ : ℂ) (p : Fin 4 → ℂ) :
    ρ (electronProp γ κ p) = electronProp γ κ p := by
  simp only [electronProp, electronNum, map_smul, map_sub, hρ.map_slash, hρ.map_one]

omit [CompleteSpace A] in
/-- Reading backwards and exchanging `p₁` and `p₂`, which changes the sign of `q = p₁ - p₂`, leaves
the coefficients of `γ_μ` and of the magnetic moment term unchanged. -/
lemma map_moment (c₀ c₁ : ℂ) (q : Fin 4 → ℂ) (μ : Fin 4) :
    ρ (c₀ • γ μ + c₁ • (γ μ * slash γ (-q) - slash γ (-q) * γ μ))
      = c₀ • γ μ + c₁ • (γ μ * slash γ q - slash γ q * γ μ) := by
  have hn : slash γ (-q) = -slash γ q := by
    simp only [slash, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  simp only [map_add, map_sub, map_smul, hρ.map_mul, hρ.map_gamma, hρ.map_slash, hn, map_neg]
  congr 2; noncomm_ring

/-- The regularized vertex read backwards is the vertex with exchanged momenta. -/
theorem map_innerLoop (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M) (a b : E4) (ν : Fin 4) :
    ρ (innerLoop γ κ lam M a b ν) = innerLoop γ κ lam M b a ν := by
  have hi := integrable_vertexIntegrand γ hκ hl hM a b ν
  have hv : ∀ l, ρ (vertexIntegrand γ κ lam M a b ν l) = vertexIntegrand γ κ lam M b a ν l :=
    fun l => by
      simp only [vertexIntegrand, map_smul, map_sum, hρ.map_mul, hρ.map_gamma,
        hρ.map_electronProp, mul_assoc]
  simp only [innerLoop, map_smul, map_sub, hρ.map_gamma, ← ρ.integral_comp_comm hi, hv]

/-- **The mirror image of diagram IIc** is diagram IIc read backwards, with the momenta of the
incoming and the outgoing electron exchanged. -/
theorem map_amplitudeMirrorReg (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M) (e hc : ℝ)
    (p : Fin 4 → ℂ) (k : E4) (μ : Fin 4) :
    ρ (amplitudeMirrorReg e hc γ κ lam M p k μ) = amplitudeReg e hc γ κ lam M p k μ := by
  simp only [amplitudeMirrorReg, amplitudeReg, electronLine, map_smul, map_sum, hρ.map_mul,
    hρ.map_gamma, hρ.map_electronProp, hρ.map_innerLoop hκ hl hM, mul_assoc]

end Reversal

/-- **The prefactor of Karplus–Kroll (42).** Diagram IIc and its mirror image, the latter read
backwards with `p₁` and `p₂` exchanged, add up to `(ieα²/4π⁴ħc)(2π)⁴` times the integrand of (42)
with the corrected sign in (31). -/
theorem tendsto_amplitude_add_mirror (h : EuclideanGamma γ) {ρ : A →L[ℂ] A} (hρ : Reversal γ ρ)
    (hκ : 0 < κ) (hl : 0 < lam) (e hc : ℝ) (p₁ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) :
    Tendsto (fun M => amplitudeReg e hc γ κ lam M p₁ k μ
        + ρ (amplitudeMirrorReg e hc γ κ lam M p₁ k μ)) atTop
      (𝓝 (prefactor42 e hc • integrand42 γ (-1) κ lam p₁ k μ)) := by
  have ht := tendsto_amplitudeReg h hκ hl e hc p₁ k μ
  have hp : (I * e * fineStructure e hc ^ 2 / (8 * Real.pi ^ 4 * hc) * (2 * Real.pi) ^ 4 : ℂ)
      + I * e * fineStructure e hc ^ 2 / (8 * Real.pi ^ 4 * hc) * (2 * Real.pi) ^ 4
      = prefactor42 e hc := by rw [prefactor42]; ring
  rw [← hp, add_smul]
  refine ht.add (ht.congr' ((eventually_ge_atTop lam).mono fun M hM => ?_))
  exact (hρ.map_amplitudeMirrorReg hκ hl hM e hc p₁ k μ).symm

/-! ## Dirac matrices -/

open scoped Matrix.Norms.Operator

/-- The matrix `C = γ¹γ³` in the Dirac representation. It satisfies `C⁻¹ = -C` and
`C γ_μᵀ C⁻¹ = γ_μ`. -/
@[expose] def reversalMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

private lemma reversalMatrix_mul_self : reversalMatrix * reversalMatrix = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [reversalMatrix, Matrix.mul_apply, Fin.sum_univ_four]

private lemma rev0 :
    -(reversalMatrix * dirac0.transpose * reversalMatrix) = dirac0 := by
  have h : dirac0.transpose = dirac0 := by
    ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [dirac0]
  rw [h]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [reversalMatrix, dirac0]

private lemma rev1 :
    -(reversalMatrix * dirac1.transpose * reversalMatrix) = dirac1 := by
  have h : dirac1.transpose = -dirac1 := by
    ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [dirac1]
  rw [h]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [reversalMatrix, dirac1]

private lemma rev2 :
    -(reversalMatrix * dirac2.transpose * reversalMatrix) = dirac2 := by
  have h : dirac2.transpose = dirac2 := by
    ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [dirac2]
  rw [h]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [reversalMatrix, dirac2]

private lemma rev3 :
    -(reversalMatrix * dirac3.transpose * reversalMatrix) = dirac3 := by
  have h : dirac3.transpose = -dirac3 := by
    ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [dirac3]
  rw [h]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [reversalMatrix, dirac3]

/-- The map `X ↦ C Xᵀ C⁻¹` on `4 × 4` matrices. -/
@[expose] noncomputable def diracReversal :
    Matrix (Fin 4) (Fin 4) ℂ →L[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => -(reversalMatrix * X.transpose * reversalMatrix)
      map_add' := fun X Y => by simp only [Matrix.transpose_add, mul_add, add_mul, neg_add]
      map_smul' := fun c X => by
        simp only [Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc, smul_neg,
          RingHom.id_apply] }

lemma diracReversal_apply (X : Matrix (Fin 4) (Fin 4) ℂ) :
    diracReversal X = -(reversalMatrix * X.transpose * reversalMatrix) := rfl

/-- `X ↦ C Xᵀ C⁻¹` reverses products and fixes the gamma matrices. -/
theorem reversal_diracGamma : Reversal diracGamma diracReversal where
  map_one := by
    change -(reversalMatrix * Matrix.transpose 1 * reversalMatrix) = 1
    rw [Matrix.transpose_one, mul_one, reversalMatrix_mul_self, neg_neg]
  map_mul X Y := by
    change -(reversalMatrix * (X * Y).transpose * reversalMatrix)
      = -(reversalMatrix * Y.transpose * reversalMatrix)
        * -(reversalMatrix * X.transpose * reversalMatrix)
    rw [Matrix.transpose_mul, neg_mul_neg]
    rw [show reversalMatrix * Y.transpose * reversalMatrix
        * (reversalMatrix * X.transpose * reversalMatrix)
      = reversalMatrix * Y.transpose * (reversalMatrix * reversalMatrix) * X.transpose
        * reversalMatrix by simp only [mul_assoc], reversalMatrix_mul_self]
    simp only [mul_neg, mul_one, neg_mul, mul_assoc]
  map_gamma μ := by
    change -(reversalMatrix * (diracGamma μ).transpose * reversalMatrix) = diracGamma μ
    fin_cases μ
    · change -(reversalMatrix * (-I • dirac1).transpose * reversalMatrix) = -I • dirac1
      rw [Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc, ← smul_neg, rev1]
    · change -(reversalMatrix * (-I • dirac2).transpose * reversalMatrix) = -I • dirac2
      rw [Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc, ← smul_neg, rev2]
    · change -(reversalMatrix * (-I • dirac3).transpose * reversalMatrix) = -I • dirac3
      rw [Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc, ← smul_neg, rev3]
    · exact rev0

/-- **The prefactor of Karplus–Kroll (42) for Dirac matrices.** -/
theorem tendsto_amplitude_add_mirror_dirac (hκ : 0 < κ) (hl : 0 < lam) (e hc : ℝ)
    (p₁ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) :
    Tendsto (fun M => amplitudeReg e hc diracGamma κ lam M p₁ k μ
        + diracReversal (amplitudeMirrorReg e hc diracGamma κ lam M p₁ k μ)) atTop
      (𝓝 (prefactor42 e hc • integrand42 diracGamma (-1) κ lam p₁ k μ)) :=
  tendsto_amplitude_add_mirror euclideanGamma_diracGamma reversal_diracGamma hκ hl e hc p₁ k μ

end KarplusKroll
