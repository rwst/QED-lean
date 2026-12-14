/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.OuterMoment

/-!
# Magnetic parts of the numerators of the outer loop

After the Feynman parameters are introduced, the loop momentum is `k = i(α n + β e) + l`. Between
on-shell spinors the numerators become combinations of `γ_μ`, `n_μ` and `e_μ`. The magnetic part is
the coefficient of `(n + e)_μ`. It depends on `c = α + β` only.

## Main statements

* `KarplusKroll.magnetic_two`: for `γ_ν S₁ γ_μ S₂ γ_ν` the magnetic part is `2c(1-c)`.
* `KarplusKroll.magnetic_one`: for `γ_ν S₁ γ_μ γ_ν` it is `-2(1-c)`.
-/

public section

open Complex MeasureTheory Set
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {n : E4}

/-- The product of two linear forms as a quadratic polynomial, for a bilinear map `B`. -/
@[expose] noncomputable def QuadPoly.bil {F : Type*} [AddCommGroup F] [Module ℂ F]
    (B : A →ₗ[ℂ] A →ₗ[ℂ] F) (a₁ : A) (b₁ : Fin 4 → A) (a₂ : A) (b₂ : Fin 4 → A) : QuadPoly F where
  c0 := B a₁ a₂
  c1 i := B (b₁ i) a₂ + B a₁ (b₂ i)
  c2 i j := B (b₁ i) (b₂ j)

lemma QuadPoly.eval_bil {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : A →ₗ[ℂ] A →ₗ[ℂ] F) (a₁ : A) (b₁ : Fin 4 → A) (a₂ : A) (b₂ : Fin 4 → A) (z : Fin 4 → ℂ) :
    (QuadPoly.bil B a₁ b₁ a₂ b₂).eval z
      = B (a₁ + ∑ i, z i • b₁ i) (a₂ + ∑ i, z i • b₂ i) := by
  simp only [eval, bil, map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  have e : ∑ i, ∑ j, (z i * z j) • B (b₁ i) (b₂ j)
      = ∑ j, ∑ i, (z j * z i) • B (b₁ i) (b₂ j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e]; abel

/-- The bilinear map `(x, y) ↦ ∑ ν, γ_ν x γ_μ y γ_ν`. -/
@[expose] noncomputable def vertexForm (γ : Fin 4 → A) (μ : Fin 4) : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  LinearMap.mk₂ ℂ (fun x y => ∑ ν, γ ν * x * γ μ * y * γ ν)
    (fun x x' y => by simp only [mul_add, add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp only [mul_smul_comm, smul_mul_assoc, Finset.smul_sum])
    (fun x y y' => by simp only [mul_add, add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp only [mul_smul_comm, smul_mul_assoc, Finset.smul_sum])

@[simp] lemma vertexForm_apply (γ : Fin 4 → A) (μ : Fin 4) (x y : A) :
    vertexForm γ μ x y = ∑ ν, γ ν * x * γ μ * y * γ ν := rfl

/-- The numerator of the propagator of an electron with momentum `i n - z`. -/
lemma electronNum_extMom_sub (n : E4) (z : Fin 4 → ℂ) : electronNum γ 1 (extMom n - z)
    = (-slashR γ n - 1) + ∑ i, z i • (-I) • γ i := by
  rw [electronNum, slash_sub, slash_extMom, smul_sub, smul_smul, I_mul_I, slash, Finset.smul_sum]
  simp only [neg_smul, smul_neg, Finset.sum_neg_distrib, smul_smul, mul_comm I]
  module

/-- The same numerator after the shift of the loop momentum. -/
lemma electronNum_shifted (n a b : E4) (α β : ℝ) :
    electronNum γ 1 (extMom n - fun i => I * (α • a + β • b) i)
      = -slashR γ n + (α : ℂ) • slashR γ a + (β : ℂ) • slashR γ b - 1 := by
  have e : (fun i => I * (((α • a + β • b) i : ℝ) : ℂ)) = extMom (α • a + β • b) := rfl
  have e2 : slashR γ (α • a + β • b) = (α : ℂ) • slashR γ a + (β : ℂ) • slashR γ b := by
    simp only [slashR, slash, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; module
  rw [electronNum, e, slash_sub, slash_extMom, slash_extMom, e2]
  simp only [smul_sub, smul_add, smul_smul, I_mul_I]
  rw [← mul_assoc, ← mul_assoc, I_mul_I]
  module

section

variable (h : EuclideanGamma γ) (hn : ‖n‖ = 1)
include h hn

omit h hn in
/-- A matrix between on-shell spinors that is a combination of `γ_μ`, `n_μ` and `e_μ`. -/
private lemma hasMagneticPart_of {V : Fin 4 → A} {f a b : ℂ}
    (hV : ∀ μ, shellProj γ n * V μ * shellProj γ restVec
      = shellProj γ n * (f • γ μ + (a * n μ + b * restVec μ) • 1) * shellProj γ restVec) :
    HasMagneticPart γ n V ((a + b) / 2) :=
  ⟨f, (a - b) / 2, fun μ => by rw [hV μ]; congr 4; ring⟩

omit hn in
/-- The magnetic part of `γ_ν S₁ γ_μ γ_ν` is `-2(1-c)`. -/
lemma magnetic_one (α β : ℂ) : HasMagneticPart γ n (fun μ => vertexForm γ μ
    (-slashR γ n + α • slashR γ n + β • slashR γ restVec - 1) 1) (-2 * (1 - (α + β))) := by
  refine (hasMagneticPart_of (f := 2) (a := 4 * (α - 1)) (b := 4 * β) fun μ => ?_).congr
    (by ring)
  congr 2
  have e0 : -slashR γ n + α • slashR γ n + β • slashR γ restVec
      = slash γ fun i => (α - 1) * n i + β * restVec i := by
    simp only [slashR, slash, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by module
  set p : Fin 4 → ℂ := fun i => (α - 1) * n i + β * restVec i
  have h2 := h.contract2 p (Pi.single μ 1)
  have h1 := h.contract1 (Pi.single μ 1)
  rw [← gamma_eq_slash] at h1 h2
  have hd : dot p (Pi.single μ 1) = p μ := by simp [dot, Pi.single_apply]
  rw [hd] at h2
  rw [vertexForm_apply, e0]
  have e : ∀ ν, γ ν * (slash γ p - 1) * γ μ * 1 * γ ν
      = γ ν * (slash γ p * γ μ) * γ ν - γ ν * γ μ * γ ν := fun ν => by noncomm_ring
  rw [Finset.sum_congr rfl fun ν _ => e ν, Finset.sum_sub_distrib, h1, h2]
  simp only [p]; module

/-- The magnetic part of `γ_ν S₁ γ_μ S₂ γ_ν` is `2c(1-c)`. -/
lemma magnetic_two (α β : ℂ) : HasMagneticPart γ n (fun μ => vertexForm γ μ
    (-slashR γ n + α • slashR γ n + β • slashR γ restVec - 1)
    (-slashR γ restVec + α • slashR γ n + β • slashR γ restVec - 1))
    (2 * (α + β) * (1 - (α + β))) := by
  set ζ : ℂ := ((⟪n, restVec⟫ : ℝ) : ℂ)
  refine (hasMagneticPart_of
    (f := -2 * (-((α - 1) * α) + α * β - (1 + 2 * ζ) * ((α - 1) * (β - 1)) - β * (β - 1)) - 2)
    (a := -2 * (2 * ((α - 1) * α) + 2 * ((α - 1) * (β - 1))) - 4 * (2 * α - 1))
    (b := -2 * (2 * ((α - 1) * (β - 1)) + 2 * (β * (β - 1))) - 4 * (2 * β - 1))
    fun μ => ?_).congr (by ring)
  set N := slashR γ n with hNdef
  set E := slashR γ restVec with hEdef
  set p : Fin 4 → ℂ := fun i => (α - 1) * n i + β * restVec i
  set q : Fin 4 → ℂ := fun i => α * n i + (β - 1) * restVec i
  have ep : slash γ p = (α - 1) • N + β • E := by
    simp only [p, N, E, slashR, slash, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by module
  have eq : slash γ q = α • N + (β - 1) • E := by
    simp only [q, N, E, slashR, slash, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by module
  have e1 : -N + α • N + β • E - 1 = slash γ p - 1 := by rw [ep]; module
  have e2 : -E + α • N + β • E - 1 = slash γ q - 1 := by rw [eq]; module
  have h3 := h.contract3 p (Pi.single μ 1) q
  have h2 := h.contract2 p (Pi.single μ 1)
  have h2' := h.contract2 (Pi.single μ 1) q
  have h1 := h.contract1 (Pi.single μ 1)
  rw [← gamma_eq_slash] at h1 h2 h2' h3
  have hd : dot p (Pi.single μ 1) = p μ := by simp [dot, Pi.single_apply]
  have hd' : dot (Pi.single μ 1) q = q μ := by simp [dot, Pi.single_apply]
  rw [hd] at h2; rw [hd'] at h2'
  have e : ∀ ν, γ ν * (slash γ p - 1) * γ μ * (slash γ q - 1) * γ ν
      = γ ν * (slash γ p * γ μ * slash γ q) * γ ν - γ ν * (slash γ p * γ μ) * γ ν
        - γ ν * (γ μ * slash γ q) * γ ν + γ ν * γ μ * γ ν := fun ν => by noncomm_ring
  have hP : ∀ x, shellProj γ n * (N * x) = shellProj γ n * x := fun x => by
    rw [← mul_assoc, shellProj_mul_slashR h hn]
  have hQ : E * shellProj γ restVec = shellProj γ restVec := slashR_mul_shellProj h norm_restVec
  have c1 : γ μ * N = (2 * (n μ : ℂ)) • 1 - N * γ μ := by rw [slashR_mul_gamma h]; abel
  have c2 : E * γ μ = (2 * (restVec μ : ℂ)) • 1 - γ μ * E := slashR_mul_gamma h _ μ
  have c3 : E * N = (2 * ζ) • 1 - N * E := by
    rw [hEdef, hNdef, slashR_mul_slashR h, real_inner_comm]; push_cast; rfl
  have key : slash γ q * γ μ * slash γ p = (α * (α - 1)) • (N * ((2 * (n μ : ℂ)) • 1 - N * γ μ))
      + (α * β) • (N * (γ μ * E))
      + ((β - 1) * (α - 1)) • ((2 * (n μ : ℂ)) • E - ((2 * ζ) • γ μ
          - N * ((2 * (restVec μ : ℂ)) • 1 - γ μ * E)))
      + ((β - 1) * β) • (((2 * (restVec μ : ℂ)) • 1 - γ μ * E) * E) := by
    have t : E * (γ μ * N) = (2 * (n μ : ℂ)) • E - ((2 * ζ) • γ μ - N * (E * γ μ)) := by
      rw [c1, mul_sub, ← mul_assoc, c3, sub_mul, smul_mul_assoc, one_mul, mul_assoc N,
        mul_smul_comm, mul_one]
    rw [ep, eq, ← c1, ← c2, ← t]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, smul_smul, smul_add]
    module
  rw [e1, e2, vertexForm_apply, Finset.sum_congr rfl fun ν _ => e ν, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, h2', h3, key]
  simp only [p, q, mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add,
    smul_sub, smul_smul, mul_assoc, hP, hQ, mul_one, one_mul]
  module

omit hn in
/-- The trace part of `γ_ν S₁ γ_μ S₂ γ_ν` has no magnetic part. -/
lemma magnetic_trace (n : E4) (c : ℂ) : HasMagneticPart γ n (fun μ => ∑ i, vertexForm γ μ
    ((-I) • γ i) (c • (-I) • γ i)) 0 := by
  have e : (fun μ => ∑ i, vertexForm γ μ ((-I) • γ i) (c • (-I) • γ i)) = (-(4 * c)) • γ := by
    funext μ
    have h1 := h.contract1 (Pi.single μ 1)
    rw [← gamma_eq_slash] at h1
    simp only [vertexForm_apply, Pi.smul_apply]
    rw [Finset.sum_comm]
    have e2 : ∀ ν, ∑ i, γ ν * -I • γ i * γ μ * c • -I • γ i * γ ν
        = (-c) • (γ ν * (∑ i, γ i * γ μ * γ i) * γ ν) := fun ν => by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      congr 1
      linear_combination c * I_mul_I
    rw [Finset.sum_congr rfl fun ν _ => e2 ν, h1, ← Finset.smul_sum]
    simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, h1, smul_smul]
    congr 1; ring
  rw [e]
  simpa using (HasMagneticPart.gamma γ n).smul (-(4 * c))

end

end KarplusKroll
