/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.OuterNumerator
public import KarplusKroll.OuterSquare
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The numerators of diagram IIc

The inner vertex contributes the matrices `γ_ν`, `p₂ν` and `k_ν` to the outer loop. The first one
leads to `vertexForm`, the second one to `slashForm`. The third one cancels the denominator of the
outgoing electron, and then there is no magnetic part.

## Main statements

* `KarplusKroll.magnetic_slash_one`, `KarplusKroll.magnetic_slash_two`,
  `KarplusKroll.magnetic_slash_trace`: the magnetic parts of `slashForm`.
* `KarplusKroll.hasMagneticPart_flip`: a loop that depends on one momentum only.
-/

public section

open Complex MeasureTheory Set
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {n : E4}

/-- The sum of two quadratic polynomials. -/
@[expose] noncomputable def QuadPoly.plus {F : Type*} [AddCommGroup F] (p q : QuadPoly F) :
    QuadPoly F where
  c0 := p.c0 + q.c0
  c1 i := p.c1 i + q.c1 i
  c2 i j := p.c2 i j + q.c2 i j

lemma QuadPoly.eval_plus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p q : QuadPoly F)
    (z : Fin 4 → ℂ) : (p.plus q).eval z = p.eval z + q.eval z := by
  simp only [eval, plus, smul_add, Finset.sum_add_distrib]; abel

lemma QuadPoly.trace_plus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p q : QuadPoly F) :
    (p.plus q).trace = p.trace + q.trace := by
  simp only [trace, plus, Finset.sum_add_distrib]

/-- The matrix `(e·γ) x γ_μ y` as a bilinear form. -/
@[expose] noncomputable def slashForm (γ : Fin 4 → A) (μ : Fin 4) : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  LinearMap.mk₂ ℂ (fun x y => slashR γ restVec * x * γ μ * y)
    (fun x x' y => by simp only [mul_add, add_mul])
    (fun c x y => by simp only [mul_smul_comm, smul_mul_assoc])
    (fun x y y' => by simp only [mul_add])
    (fun c x y => by simp only [mul_smul_comm])

lemma slashForm_apply (μ : Fin 4) (x y : A) :
    slashForm γ μ x y = slashR γ restVec * x * γ μ * y := rfl

section

variable (h : EuclideanGamma γ) (hn : ‖n‖ = 1)
include h hn

/-- The relations between on-shell spinors. -/
private lemma shell_slash_mul (α β : ℂ) (x : A) : shellProj γ n * (slashR γ restVec
      * (-slashR γ n + α • slashR γ n + β • slashR γ restVec - 1) * x)
    = shellProj γ n * ((((2 * (⟪n, restVec⟫ : ℝ) * (α - 1) + β : ℂ)) • 1
      - α • slashR γ restVec) * x) := by
  set N := slashR γ n
  set E := slashR γ restVec
  have c3 : E * N = ((2 * (⟪n, restVec⟫ : ℝ) : ℝ) : ℂ) • 1 - N * E := by
    rw [slashR_mul_slashR h, real_inner_comm]
  have hP : ∀ x, shellProj γ n * (N * x) = shellProj γ n * x := fun x => by
    rw [← mul_assoc, shellProj_mul_slashR h hn]
  have e : E * (-N + α • N + β • E - 1)
      = (α - 1) • (((2 * (⟪n, restVec⟫ : ℝ) : ℝ) : ℂ) • 1 - N * E) + β • (1 : A) - E := by
    have hE : E * E = 1 := slashR_mul_self h norm_restVec
    rw [← c3]
    simp only [mul_sub, mul_add, mul_neg, mul_smul_comm, mul_one, hE]
    module
  rw [e, ← mul_assoc, ← mul_assoc]
  congr 1
  simp only [mul_sub, mul_add, mul_smul_comm, mul_one, hP, smul_sub]
  push_cast
  module

/-- The magnetic part of `(e·γ) S₁ γ_μ` is `-α`. -/
lemma magnetic_slash_one (α β : ℂ) : HasMagneticPart γ n (fun μ => slashForm γ μ
    (-slashR γ n + α • slashR γ n + β • slashR γ restVec - 1) 1) (-α) := by
  refine (hasMagneticPart_of (f := 2 * (⟪n, restVec⟫ : ℝ) * (α - 1) + β + α) (a := 0)
    (b := -2 * α) fun μ => ?_).congr (by ring)
  have hQ : slashR γ restVec * shellProj γ restVec = shellProj γ restVec :=
    slashR_mul_shellProj h norm_restVec
  have c2 := slashR_mul_gamma h restVec μ
  rw [slashForm_apply, mul_one, shell_slash_mul h hn, sub_mul, smul_mul_assoc, smul_mul_assoc,
    one_mul, c2]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
    smul_smul, mul_assoc, hQ, mul_one]
  module

/-- The magnetic part of `(e·γ) S₁ γ_μ S₂`. It vanishes for zero momentum transfer. -/
lemma magnetic_slash_two (α β : ℂ) : HasMagneticPart γ n (fun μ => slashForm γ μ
    (-slashR γ n + α • slashR γ n + β • slashR γ restVec - 1)
    (-slashR γ restVec + α • slashR γ n + β • slashR γ restVec - 1))
    (2 * α * (1 - α) * (1 - (⟪n, restVec⟫ : ℝ))) := by
  set ζ : ℂ := ((⟪n, restVec⟫ : ℝ) : ℂ) with hζ
  set K : ℂ := 2 * ζ * (α - 1) + β
  refine (hasMagneticPart_of
    (f := K * (β - 2) - K * α + α * (β - 2) + 2 * ζ * α ^ 2 + α ^ 2)
    (a := 2 * K * α - 2 * α ^ 2) (b := -2 * α * (β - 2) - 2 * α ^ 2)
    fun μ => ?_).congr (by simp only [K]; ring)
  set N := slashR γ n with hNdef
  set E := slashR γ restVec with hEdef
  have hP : ∀ x, shellProj γ n * (N * x) = shellProj γ n * x := fun x => by
    rw [← mul_assoc, shellProj_mul_slashR h hn]
  have hPN : shellProj γ n * N = shellProj γ n := shellProj_mul_slashR h hn
  have hQ : E * shellProj γ restVec = shellProj γ restVec := slashR_mul_shellProj h norm_restVec
  have c1 : γ μ * N = (2 * (n μ : ℂ)) • 1 - N * γ μ := by rw [slashR_mul_gamma h]; abel
  have c2 : E * γ μ = (2 * (restVec μ : ℂ)) • 1 - γ μ * E := slashR_mul_gamma h _ μ
  have c3 : E * N = (2 * ζ) • 1 - N * E := by
    rw [hEdef, hNdef, slashR_mul_slashR h, real_inner_comm]; push_cast; rfl
  have c4 : E * γ μ * N = (2 * (restVec μ : ℂ)) • N - (2 * ζ) • γ μ
      + ((2 * (n μ : ℂ)) • E - N * γ μ * E) := by
    rw [c2, sub_mul, smul_mul_assoc, one_mul, mul_assoc, c3, mul_sub, ← mul_assoc, c1, sub_mul,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    abel
  have e : shellProj γ n * (slashForm γ μ (-N + α • N + β • E - 1) (-E + α • N + β • E - 1))
      = shellProj γ n * ((K • 1 - α • E) * (γ μ * (-E + α • N + β • E - 1))) := by
    rw [slashForm_apply, mul_assoc _ (γ μ), shell_slash_mul h hn]
  have e2 : (K • 1 - α • E) * (γ μ * (-E + α • N + β • E - 1))
      = (K * (β - 1)) • (γ μ * E) + (K * α) • ((2 * (n μ : ℂ)) • 1 - N * γ μ) - K • γ μ
        - (α * (β - 1)) • (((2 * (restVec μ : ℂ)) • 1 - γ μ * E) * E)
        - (α * α) • ((2 * (restVec μ : ℂ)) • N - (2 * ζ) • γ μ
      + ((2 * (n μ : ℂ)) • E - N * γ μ * E)) + α • ((2 * (restVec μ : ℂ)) • 1 - γ μ * E) := by
    rw [← c1, ← c2, ← c4]
    simp only [sub_mul, mul_add, mul_sub, mul_neg, mul_smul_comm, smul_mul_assoc, one_mul,
      mul_one, ← mul_assoc, smul_sub, smul_smul]
    module
  rw [e, e2]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add,
    smul_sub, smul_smul, mul_assoc, hP, hPN, hQ, mul_one, one_mul]
  module

omit hn in
/-- The trace part of `(e·γ) S₁ γ_μ S₂`. -/
lemma magnetic_slash_trace : HasMagneticPart γ n (fun μ => ∑ i, slashForm γ μ
    ((-I) • γ i) ((-I) • γ i)) 2 := by
  refine (hasMagneticPart_of (f := -2) (a := 0) (b := 4) fun μ => ?_).congr (by norm_num)
  have hQ : slashR γ restVec * shellProj γ restVec = shellProj γ restVec :=
    slashR_mul_shellProj h norm_restVec
  have h1 := h.contract1 (Pi.single μ 1)
  rw [← gamma_eq_slash] at h1
  have e : ∑ i, slashForm γ μ ((-I) • γ i) ((-I) • γ i) = (2:ℂ) • (slashR γ restVec * γ μ) := by
    have e1 : ∀ i, slashForm γ μ ((-I) • γ i) ((-I) • γ i)
        = (-1 : ℂ) • (slashR γ restVec * (γ i * γ μ * γ i)) := fun i => by
      rw [slashForm_apply]
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      congr 1; simp
    rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.smul_sum, ← Finset.mul_sum, h1,
      mul_smul_comm, smul_smul]
    congr 1; norm_num
  simp only
  rw [e, slashR_mul_gamma h]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
    smul_smul, mul_assoc, hQ, mul_one]
  module

end

/-! ## A loop with one external momentum -/

lemma slashR_restVec : slashR γ restVec = γ 3 := by
  simp [slashR, slash, restVec]

/-- A function of `‖k‖` and `e·k` has no first moment in the other directions. -/
private lemma integral_mul_coord_eq_zero {f : E4 → ℂ}
    (hf : ∀ k k' : E4, ‖k‖ = ‖k'‖ → ⟪restVec, k⟫ = ⟪restVec, k'⟫ → f k = f k') {i : Fin 4}
    (hi : i ≠ 3) : ∫ k : E4, f k * (k i : ℂ) = 0 := by
  set a : E4 := EuclideanSpace.single i 1
  set R := (Submodule.span ℝ {a})ᗮ.reflection
  have ha : ‖a‖ = 1 := by simp [a]
  have hRa : R a = -a := Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg
    (Submodule.mem_span_singleton_self a)
  have hRe : R restVec = restVec := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [a, restVec, EuclideanSpace.inner_single_left, hi]
  have hRi : ∀ k : E4, (R k) i = -(k i) := fun k => by
    have e1 : ∀ x : E4, x i = ⟪a, x⟫ := fun x => by simp [a, EuclideanSpace.inner_single_left]
    rw [e1, e1 k, ← inner_neg_left, ← hRa, ← R.inner_map_map a (R k),
      Submodule.reflection_reflection]
  have h1 : ∫ k : E4, f (R k) * ((R k) i : ℂ) = ∫ k : E4, f k * (k i : ℂ) :=
    R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      fun k => f k * (k i : ℂ)
  have h2 : ∀ k, f (R k) * ((R k) i : ℂ) = -(f k * (k i : ℂ)) := fun k => by
    rw [hf (R k) k (R.norm_map k) (by nth_rw 1 [← hRe]; exact R.inner_map_map _ _), hRi]
    push_cast; ring
  rw [integral_congr_ae (ae_of_all _ h2), integral_neg] at h1
  exact self_eq_neg.1 h1.symm

/-- **A loop that depends on the momentum of one electron only** has no magnetic part. -/
lemma hasMagneticPart_flip [CompleteSpace A] (h : EuclideanGamma γ) {f : E4 → ℂ}
    (hf : ∀ k k' : E4, ‖k‖ = ‖k'‖ → ⟪restVec, k⟫ = ⟪restVec, k'⟫ → f k = f k')
    (hi : Integrable f) (hi' : ∀ i, Integrable fun k : E4 => f k * (k i : ℂ)) :
    HasMagneticPart γ n (fun μ => ∫ k : E4, f k • (γ μ
      * electronNum γ 1 (extMom restVec - fun i => (k i : ℂ)))) 0 := by
  set x := ∫ k : E4, f k
  set y := ∫ k : E4, f k * (k 3 : ℂ)
  obtain ⟨a, b, hab⟩ : HasMagneticPart γ n ((-2 * x + y * (-I)) • γ) 0 :=
    ((HasMagneticPart.gamma γ n).smul (-2 * x + y * (-I))).congr (mul_zero _)
  refine ⟨a, b, fun μ => ?_⟩
  rw [← hab μ]
  have e : ∀ k : E4, f k • (γ μ * electronNum γ 1 (extMom restVec - fun i => (k i : ℂ)))
      = f k • (γ μ * (-slashR γ restVec - 1))
        + ∑ i, (f k * (k i : ℂ)) • (γ μ * (-I) • γ i) := fun k => by
    rw [electronNum_extMom_sub, mul_add, smul_add, Finset.mul_sum, Finset.smul_sum]
    simp only [mul_smul_comm, smul_smul, mul_assoc]
  have e2 : ∫ k : E4, f k • (γ μ * electronNum γ 1 (extMom restVec - fun i => (k i : ℂ)))
      = x • (γ μ * (-slashR γ restVec - 1)) + y • (γ μ * (-I) • γ 3) := by
    rw [integral_congr_ae (ae_of_all _ e), integral_add (hi.smul_const _)
      (integrable_finsetSum _ fun i _ => (hi' i).smul_const _), integral_smul_const,
      integral_finsetSum _ fun i _ => (hi' i).smul_const _]
    simp only [integral_smul_const]
    rw [Finset.sum_eq_single_of_mem 3 (Finset.mem_univ _) fun i _ hi => by
      rw [integral_mul_coord_eq_zero hf hi, zero_smul]]
  have hQ : γ 3 * shellProj γ restVec = shellProj γ restVec := by
    have := slashR_mul_shellProj h norm_restVec
    rwa [slashR_restVec] at this
  beta_reduce
  rw [e2, slashR_restVec, Pi.smul_apply]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
    smul_sub, smul_neg, smul_smul, mul_assoc, hQ, mul_one]
  module

end KarplusKroll
