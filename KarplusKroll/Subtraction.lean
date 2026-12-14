/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.PrefactorIId
import KarplusKroll.OnShell

/-!
# The renormalization conditions, and what depends on them

In `KarplusKroll.Prefactor` and `KarplusKroll.PrefactorIId` the constants subtracted from the inner
loops are given by formulas. Here they are arbitrary numbers: `Z` is subtracted from the vertex part
in IIc and, times `iγ·p + κ`, from the self-energy in IId; `δ` is the shift of the mass in IId. The
conditions that fix them are hypotheses of the theorems:

* charge: an electron at rest gets no correction of its charge from the vertex part at zero momentum
  transfer;
* mass: an electron at rest gets no correction from the self-energy.

These conditions are conventions. They define `e` and `κ` as the measured charge and mass. The values
of `Z` and `δ` follow from them.

The sum of IIc and IId does not depend on `Z`. This holds for each of the two graphs, at fixed
momentum `k ≠ 0` of the outer photon and for every value of the regulator `M`. The reason is
`S (iγ·p + κ) S = -S` for the propagator `S`. So the charge condition only divides the result between
IIc and IId; the sum needs the mass condition alone.

## Main statements

* `KarplusKroll.charge_condition_iff`, `KarplusKroll.mass_condition_iff`: each condition holds for
  exactly one number.
* `KarplusKroll.tendsto_subtractedIIc`: (42) with its prefactor, from the charge condition.
* `KarplusKroll.tendsto_subtractedIId`: (43) with its prefactor, from both conditions.
* `KarplusKroll.subtractedIIc_eq_sub`: how IIc depends on `Z`.
* `KarplusKroll.subtractedIIc_add_subtractedIId`: IIc + IId does not depend on `Z`.
* `KarplusKroll.tendsto_subtracted_sum`: the limit of IIc + IId, from the mass condition alone.
-/

public section

open Complex MeasureTheory Filter Topology

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {κ lam M e hc : ℝ}

/-! ## The diagrams with arbitrary subtractions -/

/-- The constant in front of a diagram with five vertices and six propagators in momentum space. The
factors of the Feynman rules are in `ruleFactor`, every propagator has the factor `-2i/(2π)⁴` of
(11), and the position integral at every vertex gives `(2π)⁴`. -/
@[expose] noncomputable def momentumFactor (e hc : ℝ) : ℂ :=
  ruleFactor e hc * ((-(2 * I) / (2 * Real.pi) ^ 4) ^ 6 * ((2 * Real.pi) ^ 4) ^ 5)

/-- The vertex part: the inner loop of IIc for the electron momenta `mom κ a`, `mom κ b`, without
subtraction. The momentum `l` is Euclidean, and the factor `i` is the one of `d⁴l = i d⁴l_E`. The
inner photon is in Feynman gauge and has the Pauli–Villars regulator `M`. -/
@[expose] noncomputable def vertexLoop (γ : Fin 4 → A) (κ lam M : ℝ) (a b : E4) (ν : Fin 4) : A :=
  I • ∫ l, vertexIntegrand γ κ lam M a b ν l

/-- The self-energy: the inner loop of IId for the electron momentum `mom κ a`, without subtraction.
The conventions are the ones of `vertexLoop`. -/
@[expose] noncomputable def selfEnergyLoop (γ : Fin 4 → A) (κ lam M : ℝ) (a : E4) : A :=
  I • ∫ l, selfIntegrand γ κ lam M a l

/-- The integrand of `d⁴k` of diagram IIc, one graph. The incoming electron is at rest and the
outgoing electron has the momentum `p₁`. The number `Z` is subtracted from the vertex part. -/
@[expose] noncomputable def subtractedIIc (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ) (Z : ℂ)
    (p₁ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) : A :=
  momentumFactor e hc • ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
    ∑ ν, γ ν * electronProp γ κ (p₁ - fun i => (k i : ℂ)) * γ μ * electronProp γ κ (mom κ (-k))
      * (vertexLoop γ κ lam M (-k) 0 ν - Z • γ ν)

/-- The mirror image of `subtractedIIc`: the outgoing electron is at rest, the incoming electron has
the momentum `p₂`. -/
@[expose] noncomputable def subtractedIIcMirror (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ) (Z : ℂ)
    (p₂ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) : A :=
  momentumFactor e hc • ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
    ∑ ν, (vertexLoop γ κ lam M 0 (-k) ν - Z • γ ν) * electronProp γ κ (mom κ (-k)) * γ μ
      * electronProp γ κ (p₂ - fun i => (k i : ℂ)) * γ ν

/-- The integrand of `d⁴k` of diagram IId, one graph, for the same momenta as in `subtractedIIc`. The
mass shift `δ` and `Z` times `iγ·p + κ` are subtracted from the self-energy. -/
@[expose] noncomputable def subtractedIId (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ) (δ Z : ℂ)
    (p₁ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) : A :=
  momentumFactor e hc • ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
    ∑ ν, γ ν * electronProp γ κ (p₁ - fun i => (k i : ℂ)) * γ μ
      * (electronProp γ κ (mom κ (-k))
        * (selfEnergyLoop γ κ lam M (-k) - δ • 1 - Z • diracOp γ κ (mom κ (-k)))
        * electronProp γ κ (mom κ (-k))) * γ ν

/-- The mirror image of `subtractedIId`, for the same momenta as in `subtractedIIcMirror`. -/
@[expose] noncomputable def subtractedIIdMirror (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ) (δ Z : ℂ)
    (p₂ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) : A :=
  momentumFactor e hc • ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
    ∑ ν, γ ν * (electronProp γ κ (mom κ (-k))
        * (selfEnergyLoop γ κ lam M (-k) - δ • 1 - Z • diracOp γ κ (mom κ (-k)))
        * electronProp γ κ (mom κ (-k))) * γ μ
      * electronProp γ κ (p₂ - fun i => (k i : ℂ)) * γ ν

/-- The constant is the one of `KarplusKroll.positionIIc_eq` and `KarplusKroll.positionIId_eq`. -/
theorem momentumFactor_eq (e hc : ℝ) :
    momentumFactor e hc = e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) := by
  rcases eq_or_ne hc 0 with rfl | h
  · simp [momentumFactor, ruleFactor]
  · rw [momentumFactor, ruleFactor_mul h]

/-! ## The sum does not depend on the subtraction of the vertex -/

/-- A change of the number `Z` changes diagram IIc by a multiple of the diagram with one photon. -/
theorem subtractedIIc_eq_sub (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ) (Z : ℂ) (p₁ : Fin 4 → ℂ)
    (k : E4) (μ : Fin 4) :
    subtractedIIc e hc γ κ lam M Z p₁ k μ = subtractedIIc e hc γ κ lam M 0 p₁ k μ
      - (Z * momentumFactor e hc) • ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
        ∑ ν, γ ν * electronProp γ κ (p₁ - fun i => (k i : ℂ)) * γ μ
          * electronProp γ κ (mom κ (-k)) * γ ν := by
  simp only [subtractedIIc, mul_sub, mul_smul_comm, Finset.sum_sub_distrib, ← Finset.smul_sum]
  module

/-- The same change of `Z` changes diagram IId by the same amount with the opposite sign. -/
theorem subtractedIId_eq_add (h : EuclideanGamma γ) (e hc κ lam M : ℝ) (δ Z : ℂ) (p₁ : Fin 4 → ℂ)
    {k : E4} (hk : k ≠ 0) (μ : Fin 4) :
    subtractedIId e hc γ κ lam M δ Z p₁ k μ = subtractedIId e hc γ κ lam M δ 0 p₁ k μ
      + (Z * momentumFactor e hc) • ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
        ∑ ν, γ ν * electronProp γ κ (p₁ - fun i => (k i : ℂ)) * γ μ
          * electronProp γ κ (mom κ (-k)) * γ ν := by
  have hS := electronProp_mul_diracOp_mul h (dot_mom_ne_zero (κ := κ) (neg_ne_zero.2 hk))
  have e1 : ∀ W : A, electronProp γ κ (mom κ (-k)) * (W - Z • diracOp γ κ (mom κ (-k)))
      * electronProp γ κ (mom κ (-k))
      = electronProp γ κ (mom κ (-k)) * (W - (0 : ℂ) • diracOp γ κ (mom κ (-k)))
        * electronProp γ κ (mom κ (-k)) + Z • electronProp γ κ (mom κ (-k)) := fun W => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hS, zero_smul, sub_zero]; module
  simp only [subtractedIId, e1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  module

/-- **The sum of IIc and IId does not depend on the number `Z`** subtracted from the vertex part and
from the self-energy, for every value of the regulator. -/
theorem subtractedIIc_add_subtractedIId (h : EuclideanGamma γ) (e hc κ lam M : ℝ) (δ Z : ℂ)
    (p₁ : Fin 4 → ℂ) {k : E4} (hk : k ≠ 0) (μ : Fin 4) :
    subtractedIIc e hc γ κ lam M Z p₁ k μ + subtractedIId e hc γ κ lam M δ Z p₁ k μ
      = subtractedIIc e hc γ κ lam M 0 p₁ k μ + subtractedIId e hc γ κ lam M δ 0 p₁ k μ := by
  rw [subtractedIIc_eq_sub, subtractedIId_eq_add h e hc κ lam M δ Z p₁ hk]
  abel

/-- The same for the mirror images. -/
theorem subtractedIIcMirror_add_subtractedIIdMirror (h : EuclideanGamma γ) (e hc κ lam M : ℝ)
    (δ Z : ℂ) (p₂ : Fin 4 → ℂ) {k : E4} (hk : k ≠ 0) (μ : Fin 4) :
    subtractedIIcMirror e hc γ κ lam M Z p₂ k μ + subtractedIIdMirror e hc γ κ lam M δ Z p₂ k μ
      = subtractedIIcMirror e hc γ κ lam M 0 p₂ k μ
        + subtractedIIdMirror e hc γ κ lam M δ 0 p₂ k μ := by
  have hS := electronProp_mul_diracOp_mul h (dot_mom_ne_zero (κ := κ) (neg_ne_zero.2 hk))
  rw [subtractedIIcMirror, subtractedIIcMirror, subtractedIIdMirror, subtractedIIdMirror,
    ← smul_add, ← smul_add, ← smul_add, ← smul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun ν _ => ?_
  have e1 : ∀ W : A, electronProp γ κ (mom κ (-k)) * (W - Z • diracOp γ κ (mom κ (-k)))
      * electronProp γ κ (mom κ (-k))
      = electronProp γ κ (mom κ (-k)) * (W - (0 : ℂ) • diracOp γ κ (mom κ (-k)))
        * electronProp γ κ (mom κ (-k)) + Z • electronProp γ κ (mom κ (-k)) := fun W => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hS, zero_smul, sub_zero]; module
  rw [e1]
  simp only [sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, zero_smul, sub_zero]
  abel

/-! ## The conditions fix the numbers -/

open scoped Matrix.Norms.Operator

/-- A spinor of the electron at rest, with spin up. -/
private lemma exists_atRest (κ : ℝ) : ∃ ψ : Fin 4 → ℂ,
    Matrix.vecMul ψ (diracOp diracGamma κ (mom κ 0)) = 0 ∧
      Matrix.mulVec (diracOp diracGamma κ (mom κ 0)) ψ = 0 ∧ ψ 0 = 1 ∧
      dotProduct ψ (Matrix.mulVec (diracGamma 3) ψ) = 1 := by
  have h3 : diracGamma 3 = dirac0 := rfl
  have e : diracOp diracGamma κ (mom κ 0) = (κ : ℂ) • (1 - dirac0) := by
    simp only [diracOp, slash, mom, Fin.sum_univ_four, h3]
    simp [smul_smul, ← mul_assoc]
    module
  refine ⟨Pi.single 0 1, ?_, ?_, by simp, ?_⟩
  · rw [e, Matrix.single_one_vecMul]; ext j; fin_cases j <;> simp [dirac0]
  · rw [e, Matrix.mulVec_single_one]; ext j; fin_cases j <;> simp [dirac0]
  · rw [Matrix.mulVec_single_one, single_one_dotProduct, h3]; simp [dirac0]

private lemma neg_ne : (-(4 * Real.pi ^ 3 * I) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

private lemma vertexLoop_eq (γ : Fin 4 → A) (κ lam M : ℝ) (a b : E4) (ν : Fin 4) :
    vertexLoop γ κ lam M a b ν = (-(4 * Real.pi ^ 3 * I) : ℂ) • vertexReg γ κ lam M a b ν := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [vertexLoop, vertexReg, smul_smul]
  congr 1; field_simp

private lemma selfEnergyLoop_eq (γ : Fin 4 → A) (κ lam M : ℝ) (a : E4) :
    selfEnergyLoop γ κ lam M a = (-(4 * Real.pi ^ 3 * I) : ℂ) • selfReg γ κ lam M a := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [selfEnergyLoop, selfReg, smul_smul]
  congr 1; field_simp

/-- **The charge condition holds for exactly one number**, the constant (24) in the units of the
loop: the electron at rest gets no correction of its charge at zero momentum transfer. The component
`3` of the current is the density of the charge. -/
theorem charge_condition_iff (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M) (Z : ℂ) :
    (∀ ψ' ψ : Fin 4 → ℂ, Matrix.vecMul ψ' (diracOp diracGamma κ (mom κ 0)) = 0 →
        Matrix.mulVec (diracOp diracGamma κ (mom κ 0)) ψ = 0 →
        dotProduct ψ' (Matrix.mulVec (vertexLoop diracGamma κ lam M 0 0 3 - Z • diracGamma 3) ψ)
          = 0)
      ↔ Z = -(2 * Real.pi ^ 2 * I * renormB κ lam M) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have key : ∀ ψ' ψ : Fin 4 → ℂ, Matrix.vecMul ψ' (diracOp diracGamma κ (mom κ 0)) = 0 →
      Matrix.mulVec (diracOp diracGamma κ (mom κ 0)) ψ = 0 →
      dotProduct ψ' (Matrix.mulVec (vertexLoop diracGamma κ lam M 0 0 3 - Z • diracGamma 3) ψ)
        = (-(2 * Real.pi ^ 2 * I * renormB κ lam M) - Z)
          * dotProduct ψ' (Matrix.mulVec (diracGamma 3) ψ) := fun ψ' ψ h1 h2 => by
    rw [vertexLoop_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, spinor_vertexReg_onShell_dirac hκ hl hM 3 h1 h2]
    simp only [smul_eq_mul]; push_cast; field_simp; ring
  constructor
  · intro h
    obtain ⟨ψ, h1, h2, -, h3⟩ := exists_atRest κ
    have := h ψ ψ h1 h2
    rw [key ψ ψ h1 h2, h3, mul_one, sub_eq_zero] at this
    exact this.symm
  · rintro rfl ψ' ψ h1 h2
    rw [key ψ' ψ h1 h2, sub_self, zero_mul]

/-- **The mass condition holds for exactly one number**, the mass shift in the units of the loop: the
electron at rest gets no correction from the self-energy. -/
theorem mass_condition_iff (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M) (δ : ℂ) :
    (∀ ψ : Fin 4 → ℂ, Matrix.mulVec (diracOp diracGamma κ (mom κ 0)) ψ = 0 →
        Matrix.mulVec (selfEnergyLoop diracGamma κ lam M 0 - δ • 1) ψ = 0)
      ↔ δ = -(2 * Real.pi ^ 2 * I * selfMass κ lam M) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have : CompleteSpace (Matrix (Fin 4) (Fin 4) ℂ) := FiniteDimensional.completeSpace ℂ _
  have key : ∀ ψ : Fin 4 → ℂ, Matrix.mulVec (diracOp diracGamma κ (mom κ 0)) ψ = 0 →
      Matrix.mulVec (selfEnergyLoop diracGamma κ lam M 0 - δ • 1) ψ
        = (-(2 * Real.pi ^ 2 * I * selfMass κ lam M) - δ) • ψ := fun ψ h1 => by
    have h2 : diracOp diracGamma κ (mom κ 0) * Matrix.replicateCol (Fin 4) ψ = 0 := by
      rw [← Matrix.replicateCol_mulVec, h1]; rfl
    have h3 := selfReg_mul_spinor euclideanGamma_diracGamma hκ hl hM h2
    have h4 : Matrix.mulVec (selfReg diracGamma κ lam M 0) ψ
        = ((1 / (2 * Real.pi) * selfMass κ lam M : ℝ) : ℂ) • ψ := by
      rw [← Matrix.replicateCol_mulVec] at h3
      funext i
      exact congrFun (congrFun h3 i) 0
    rw [selfEnergyLoop_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, h4,
      Matrix.one_mulVec, smul_smul, ← sub_smul]
    congr 2; push_cast; field_simp; ring
  constructor
  · intro h
    obtain ⟨ψ, -, h1, h0, -⟩ := exists_atRest κ
    have := congrFun (h ψ h1) 0
    rw [key ψ h1, Pi.smul_apply, h0, smul_eq_mul, mul_one, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  · rintro rfl ψ h1
    rw [key ψ h1, sub_self, zero_smul]

/-! ## (42) and (43) from the conditions -/

private lemma subtractedIIc_eq (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ) (p : Fin 4 → ℂ) (k : E4)
    (μ : Fin 4) : subtractedIIc e hc γ κ lam M (-(2 * Real.pi ^ 2 * I * renormB κ lam M)) p k μ
      = amplitudeReg e hc γ κ lam M p k μ := by
  simp only [subtractedIIc, amplitudeReg, momentumFactor_eq, electronLine, innerLoop, vertexLoop,
    smul_sub, smul_smul]
  congr 3; funext ν; congr 3; ring

private lemma subtractedIIcMirror_eq (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ) (p : Fin 4 → ℂ)
    (k : E4) (μ : Fin 4) :
    subtractedIIcMirror e hc γ κ lam M (-(2 * Real.pi ^ 2 * I * renormB κ lam M)) p k μ
      = amplitudeMirrorReg e hc γ κ lam M p k μ := by
  have : ∀ ν, vertexLoop γ κ lam M 0 (-k) ν - (-(2 * Real.pi ^ 2 * I * renormB κ lam M) : ℂ) • γ ν
      = innerLoop γ κ lam M 0 (-k) ν := fun ν => by
    rw [innerLoop, vertexLoop, smul_sub, smul_smul]; congr 2; ring
  simp only [subtractedIIcMirror, amplitudeMirrorReg, momentumFactor_eq, this]

private lemma selfLoop_eq' (γ : Fin 4 → A) (κ lam M : ℝ) (a : E4) :
    selfEnergyLoop γ κ lam M a - (-(2 * Real.pi ^ 2 * I * selfMass κ lam M) : ℂ) • 1
      - (-(2 * Real.pi ^ 2 * I * renormB κ lam M) : ℂ) • diracOp γ κ (mom κ a)
      = selfLoop γ κ lam M a := by
  rw [selfLoop, selfEnergyLoop]; module

private lemma subtractedIId_eq (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ) (p : Fin 4 → ℂ) (k : E4)
    (μ : Fin 4) : subtractedIId e hc γ κ lam M (-(2 * Real.pi ^ 2 * I * selfMass κ lam M))
        (-(2 * Real.pi ^ 2 * I * renormB κ lam M)) p k μ
      = amplitudeIIdReg e hc γ κ lam M p k μ := by
  simp only [subtractedIId, amplitudeIIdReg, momentumFactor_eq, selfLoop_eq']

private lemma subtractedIIdMirror_eq (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ) (p : Fin 4 → ℂ)
    (k : E4) (μ : Fin 4) :
    subtractedIIdMirror e hc γ κ lam M (-(2 * Real.pi ^ 2 * I * selfMass κ lam M))
        (-(2 * Real.pi ^ 2 * I * renormB κ lam M)) p k μ
      = amplitudeIIdMirrorReg e hc γ κ lam M p k μ := by
  simp only [subtractedIIdMirror, amplitudeIIdMirrorReg, momentumFactor_eq, selfLoop_eq']

/-- **Karplus–Kroll (42) from the Feynman rules and the charge condition.** The number `Z M` is
subtracted from the vertex part. It is not given by a formula; the hypothesis is that the electron at
rest gets no correction of its charge. Diagram IIc and its mirror image, the latter read backwards,
then give (42) with its prefactor and with the corrected sign in (31). -/
theorem tendsto_subtractedIIc (hκ : 0 < κ) (hl : 0 < lam) (e hc : ℝ) {Z : ℝ → ℂ}
    (hZ : ∀ M, lam ≤ M → ∀ ψ' ψ : Fin 4 → ℂ,
      Matrix.vecMul ψ' (diracOp diracGamma κ (mom κ 0)) = 0 →
      Matrix.mulVec (diracOp diracGamma κ (mom κ 0)) ψ = 0 →
      dotProduct ψ' (Matrix.mulVec (vertexLoop diracGamma κ lam M 0 0 3 - Z M • diracGamma 3) ψ)
        = 0)
    (p₁ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) :
    Tendsto (fun M => subtractedIIc e hc diracGamma κ lam M (Z M) p₁ k μ
        + diracReversal (subtractedIIcMirror e hc diracGamma κ lam M (Z M) p₁ k μ)) atTop
      (𝓝 (prefactor42 e hc • integrand42 diracGamma (-1) κ lam p₁ k μ)) := by
  refine (tendsto_amplitude_add_mirror_dirac hκ hl e hc p₁ k μ).congr'
    ((eventually_ge_atTop lam).mono fun M hM => ?_)
  beta_reduce
  rw [(charge_condition_iff hκ hl hM (Z M)).1 (hZ M hM), subtractedIIc_eq, subtractedIIcMirror_eq]

/-- **Karplus–Kroll (43) from the Feynman rules and the two conditions.** The mass shift `δ M` is
fixed by the hypothesis that the electron at rest gets no correction from the self-energy. The number
`Z M` is the one of `KarplusKroll.tendsto_subtractedIIc`. -/
theorem tendsto_subtractedIId (hκ : 0 < κ) (hl : 0 < lam) (e hc : ℝ) {δ Z : ℝ → ℂ}
    (hδ : ∀ M, lam ≤ M → ∀ ψ : Fin 4 → ℂ,
      Matrix.mulVec (diracOp diracGamma κ (mom κ 0)) ψ = 0 →
      Matrix.mulVec (selfEnergyLoop diracGamma κ lam M 0 - δ M • 1) ψ = 0)
    (hZ : ∀ M, lam ≤ M → ∀ ψ' ψ : Fin 4 → ℂ,
      Matrix.vecMul ψ' (diracOp diracGamma κ (mom κ 0)) = 0 →
      Matrix.mulVec (diracOp diracGamma κ (mom κ 0)) ψ = 0 →
      dotProduct ψ' (Matrix.mulVec (vertexLoop diracGamma κ lam M 0 0 3 - Z M • diracGamma 3) ψ)
        = 0)
    (p₁ : Fin 4 → ℂ) {k : E4} (hk : k ≠ 0) (μ : Fin 4) :
    Tendsto (fun M => subtractedIId e hc diracGamma κ lam M (δ M) (Z M) p₁ k μ
        + diracReversal (subtractedIIdMirror e hc diracGamma κ lam M (δ M) (Z M) p₁ k μ)) atTop
      (𝓝 (prefactor43 e hc • integrand43 diracGamma κ lam p₁ k μ)) := by
  refine (tendsto_amplitudeIId_add_mirror_dirac hκ hl e hc p₁ hk μ).congr'
    ((eventually_ge_atTop lam).mono fun M hM => ?_)
  beta_reduce
  rw [(charge_condition_iff hκ hl hM (Z M)).1 (hZ M hM),
    (mass_condition_iff hκ hl hM (δ M)).1 (hδ M hM), subtractedIId_eq, subtractedIIdMirror_eq]

/-- **IIc + IId needs the mass condition alone.** The number `Z M`, subtracted from the vertex part
and from the self-energy, is arbitrary here. The sum of the four graphs tends to (42) plus (43),
with the corrected sign in (31) and with `p₂ - k` in the second numerator of (43). -/
theorem tendsto_subtracted_sum (hκ : 0 < κ) (hl : 0 < lam) (e hc : ℝ) {δ : ℝ → ℂ} (Z : ℝ → ℂ)
    (hδ : ∀ M, lam ≤ M → ∀ ψ : Fin 4 → ℂ,
      Matrix.mulVec (diracOp diracGamma κ (mom κ 0)) ψ = 0 →
      Matrix.mulVec (selfEnergyLoop diracGamma κ lam M 0 - δ M • 1) ψ = 0)
    (p₁ : Fin 4 → ℂ) {k : E4} (hk : k ≠ 0) (μ : Fin 4) :
    Tendsto (fun M => subtractedIIc e hc diracGamma κ lam M (Z M) p₁ k μ
        + subtractedIId e hc diracGamma κ lam M (δ M) (Z M) p₁ k μ
        + diracReversal (subtractedIIcMirror e hc diracGamma κ lam M (Z M) p₁ k μ
          + subtractedIIdMirror e hc diracGamma κ lam M (δ M) (Z M) p₁ k μ)) atTop
      (𝓝 (prefactor42 e hc • integrand42 diracGamma (-1) κ lam p₁ k μ
        + prefactor43 e hc • integrand43 diracGamma κ lam p₁ k μ)) := by
  refine ((tendsto_amplitude_add_mirror_dirac hκ hl e hc p₁ k μ).add
    (tendsto_amplitudeIId_add_mirror_dirac hκ hl e hc p₁ hk μ)).congr'
    ((eventually_ge_atTop lam).mono fun M hM => ?_)
  have hγ := euclideanGamma_diracGamma
  beta_reduce
  rw [subtractedIIc_add_subtractedIId hγ e hc κ lam M (δ M) (Z M) p₁ hk,
    subtractedIIcMirror_add_subtractedIIdMirror hγ e hc κ lam M (δ M) (Z M) p₁ hk,
    ← subtractedIIc_add_subtractedIId hγ e hc κ lam M (δ M)
      (-(2 * Real.pi ^ 2 * I * renormB κ lam M)) p₁ hk,
    ← subtractedIIcMirror_add_subtractedIIdMirror hγ e hc κ lam M (δ M)
      (-(2 * Real.pi ^ 2 * I * renormB κ lam M)) p₁ hk,
    (mass_condition_iff hκ hl hM (δ M)).1 (hδ M hM), subtractedIIc_eq, subtractedIIcMirror_eq,
    subtractedIId_eq, subtractedIIdMirror_eq, map_add]
  abel

end KarplusKroll
