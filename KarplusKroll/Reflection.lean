/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.FormFactors

/-!
# Reflections of momenta and of gamma matrices

A diagram is covariant under rotations and reflections of the Euclidean momenta: its propagators
and the measures `d⁴k`, `d⁴l` are invariant. On the gamma matrices a reflection acts by an inner
automorphism. This is the algebra we need to evaluate the mirror image of IIc with the incoming
electron at rest.

Let `w ≠ 0` be a real vector and `R` the reflection in the hyperplane orthogonal to `w`,
`R p = p - (2 w·p/‖w‖²) w`. With `γ₅ = γ₁γ₂γ₃γ₄` and `U = γ₅ (γ·w)`, the map `X ↦ U X U⁻¹` sends
`γ_μ` to `∑_ν R_μν γ_ν`. Hence it sends `γ·p` to `γ·(R p)` and a propagator `S(p)` to `S(R p)`, and
it leaves the contraction `∑_ν γ_ν X γ_ν` of an index unchanged. For two unit vectors `n ≠ e` the
reflection with `w = n - e` exchanges `n` and `e`.

## Main definitions and statements

* `KarplusKroll.reflIdx`: the components `∑_ν R_μν X_ν` of a reflected vector or family.
* `KarplusKroll.reflE`: the reflection as a linear isometry of `ℝ⁴`.
* `KarplusKroll.reflConj`: the automorphism `X ↦ U X U⁻¹` of the algebra.
* `KarplusKroll.reflConj_gamma`, `KarplusKroll.reflConj_slash`: its action on gamma matrices and on
  slashed momenta.
* `KarplusKroll.sum_reflIdx_mul_mul`: a contracted index is unchanged.
-/

public section

open Complex
open scoped RealInnerProductSpace

namespace KarplusKroll

/-! ## The reflected index -/

section Index

variable {B : Type*} [AddCommGroup B] [Module ℂ B] (w : E4)

/-- The components `∑_ν R_μν X_ν = X_μ - (2 w_μ/‖w‖²) ∑_ν w_ν X_ν` of the family `X` reflected in
the hyperplane orthogonal to `w`. -/
@[expose] noncomputable def reflIdx (X : Fin 4 → B) (μ : Fin 4) : B :=
  X μ - ((2 * w μ / ‖w‖ ^ 2 : ℝ) : ℂ) • ∑ a, (w a : ℂ) • X a

lemma sum_sq_eq_norm_sq : ∑ a, (w a : ℂ) * (w a : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  have : ‖w‖ ^ 2 = ∑ a, w a * w a := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [this]; push_cast; rfl

private lemma ofReal_norm_sq_ne {w : E4} (hw : w ≠ 0) : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hw)

variable {w}

private lemma coef_mul (hw : w ≠ 0) :
    ∑ a, (w a : ℂ) * ((2 * w a / ‖w‖ ^ 2 : ℝ) : ℂ) = 2 := by
  have h0 : (‖w‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have e := sum_sq_eq_norm_sq w
  push_cast at e ⊢
  simp only [mul_div_assoc', ← Finset.sum_div, mul_left_comm _ (2:ℂ), ← Finset.mul_sum, e]
  field_simp

/-- The sum `∑_a w_a (R X)_a = -∑_a w_a X_a`. -/
lemma sum_reflIdx (hw : w ≠ 0) (X : Fin 4 → B) :
    ∑ a, (w a : ℂ) • reflIdx w X a = -∑ a, (w a : ℂ) • X a := by
  simp only [reflIdx, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, coef_mul hw]
  module

/-- A reflection is an involution. -/
lemma reflIdx_reflIdx (hw : w ≠ 0) (X : Fin 4 → B) : reflIdx w (reflIdx w X) = X := by
  funext μ
  rw [reflIdx, sum_reflIdx hw, reflIdx]
  module

/-- Reflecting commutes with linear maps. -/
lemma reflIdx_map {C : Type*} [AddCommGroup C] [Module ℂ C] (f : B →ₗ[ℂ] C) (X : Fin 4 → B) :
    reflIdx w (fun a => f (X a)) = fun μ => f (reflIdx w X μ) := by
  funext μ; simp [reflIdx, map_sum]

lemma reflIdx_add (X Y : Fin 4 → B) : reflIdx w (X + Y) = reflIdx w X + reflIdx w Y := by
  funext μ; simp only [reflIdx, Pi.add_apply, smul_add, Finset.sum_add_distrib]; module

lemma reflIdx_sub (X Y : Fin 4 → B) : reflIdx w (X - Y) = reflIdx w X - reflIdx w Y := by
  funext μ; simp only [reflIdx, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]; module

lemma reflIdx_smul (c : ℂ) (X : Fin 4 → B) : reflIdx w (c • X) = c • reflIdx w X := by
  funext μ; simp only [reflIdx, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]; module

lemma reflIdx_sum {ι : Type*} (s : Finset ι) (X : ι → Fin 4 → B) :
    reflIdx w (∑ i ∈ s, X i) = ∑ i ∈ s, reflIdx w (X i) := by
  funext μ
  simp only [reflIdx, Finset.sum_apply, Finset.smul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ)]

/-- A family of multiples of one vector. -/
lemma reflIdx_smul_const (c : Fin 4 → ℂ) (y : B) :
    reflIdx w (fun a => c a • y) = fun μ => reflIdx w c μ • y := by
  funext μ; simp only [reflIdx, smul_smul, ← Finset.sum_smul, sub_smul, smul_eq_mul]

end Index

/-! ## Contracted indices -/

section Contract

variable {A : Type*} [Ring A] [Algebra ℂ A] {w : E4}

/-- **A contracted index is unchanged by a reflection**, `∑_ν (R F)_ν Y (R G)_ν = ∑_ν F_ν Y G_ν`. -/
lemma sum_reflIdx_mul_mul (hw : w ≠ 0) (F G : Fin 4 → A) (Y : A) :
    ∑ ν, reflIdx w F ν * Y * reflIdx w G ν = ∑ ν, F ν * Y * G ν := by
  set SF := ∑ a, (w a : ℂ) • F a
  set SG := ∑ a, (w a : ℂ) • G a
  set c : Fin 4 → ℂ := fun a => ((2 * w a / ‖w‖ ^ 2 : ℝ) : ℂ)
  have h1 : ∑ ν, F ν * Y * (c ν • SG) = ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) • (SF * Y * SG) := by
    simp only [SF, c, mul_smul_comm, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1; push_cast; ring
  have h2 : ∑ ν, c ν • SF * Y * G ν = ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) • (SF * Y * SG) := by
    simp only [SG, c, smul_mul_assoc, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1; push_cast; ring
  have h3 : ∑ ν, c ν • SF * Y * (c ν • SG) = ((4 / ‖w‖ ^ 2 : ℝ) : ℂ) • (SF * Y * SG) := by
    have h0 : (‖w‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
    have e := sum_sq_eq_norm_sq w
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Finset.sum_smul]
    congr 1
    simp only [c]; push_cast at e ⊢
    have : ∀ a, (2 * (w a : ℂ) / ‖w‖ ^ 2) * (2 * (w a : ℂ) / ‖w‖ ^ 2)
        = 4 / (‖w‖ ^ 2) ^ 2 * ((w a : ℂ) * (w a : ℂ)) := fun a => by ring
    simp only [this, ← Finset.mul_sum, e]
    field_simp
  have e : ∀ ν, reflIdx w F ν * Y * reflIdx w G ν = F ν * Y * G ν - F ν * Y * (c ν • SG)
      - c ν • SF * Y * G ν + c ν • SF * Y * (c ν • SG) := fun ν => by
    simp only [reflIdx, c, SF, SG, sub_mul, mul_sub]; abel
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]
  have : ((4 / ‖w‖ ^ 2 : ℝ) : ℂ) = ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) + ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, add_smul]; abel

/-- The reflected index in a product. -/
lemma reflIdx_mul_mul (P Q : A) (X : Fin 4 → A) :
    reflIdx w (fun a => P * X a * Q) = fun μ => P * reflIdx w X μ * Q := by
  funext μ; simp [reflIdx, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]

end Contract

/-! ## Real vectors -/

/-- The reflection of `ℝ⁴` in the hyperplane orthogonal to `w`. -/
@[expose] noncomputable def reflE (w : E4) : E4 ≃ₗᵢ[ℝ] E4 := (ℝ ∙ w)ᗮ.reflection

lemma reflE_apply (w k : E4) : reflE w k = k - (2 * ⟪w, k⟫ / ‖w‖ ^ 2) • w := by
  rw [reflE, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [neg_sub, RCLike.ofReal_real_eq_id, id]
  module

lemma reflE_reflE (w k : E4) : reflE w (reflE w k) = k := Submodule.reflection_reflection _ _

/-- The reflection with `w = n - e` maps `n` to `e`. -/
lemma reflE_sub_left {n e : E4} (h : ‖n‖ = ‖e‖) : reflE (n - e) n = e :=
  Submodule.reflection_sub h

/-- The reflection with `w = n - e` maps `e` to `n`. -/
lemma reflE_sub_right {n e : E4} (h : ‖n‖ = ‖e‖) : reflE (n - e) e = n := by
  have e := reflE_reflE (n - e) n
  rwa [reflE_sub_left h] at e

lemma reflE_self (w : E4) : reflE w w = -w :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg w

/-- On real vectors `reflIdx` is the reflection. -/
lemma reflIdx_ofReal (w k : E4) :
    reflIdx w (fun i => (k i : ℂ)) = fun i => ((reflE w k) i : ℂ) := by
  funext μ
  have e := dot_ofReal w k
  simp only [dot] at e
  simp only [reflIdx, reflE_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, e]
  push_cast; ring

lemma reflIdx_extMom (w n : E4) : reflIdx w (extMom n) = extMom (reflE w n) := by
  have e : extMom n = I • fun i => (n i : ℂ) := by funext i; simp [extMom]
  rw [e, reflIdx_smul, reflIdx_ofReal]
  funext i; simp [extMom]

/-- The bilinear product is invariant. -/
lemma dot_reflIdx {w : E4} (hw : w ≠ 0) (p q : Fin 4 → ℂ) :
    dot (reflIdx w p) (reflIdx w q) = dot p q := by
  have e : (‖w‖ : ℂ) ^ 2 = (w 0 : ℂ) ^ 2 + (w 1 : ℂ) ^ 2 + (w 2 : ℂ) ^ 2 + (w 3 : ℂ) ^ 2 := by
    have := sum_sq_eq_norm_sq w
    push_cast at this
    rw [← this, Fin.sum_univ_four]; ring
  have h0 : (w 0 : ℂ) ^ 2 + (w 1 : ℂ) ^ 2 + (w 2 : ℂ) ^ 2 + (w 3 : ℂ) ^ 2 ≠ 0 := by
    rw [← e]; exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  simp only [dot, Fin.sum_univ_four, reflIdx, smul_eq_mul]
  push_cast
  rw [e]
  field_simp
  ring

/-! ## The automorphism of the algebra -/

section Conj

variable {A : Type*} [Ring A] [Algebra ℂ A] {γ : Fin 4 → A}

/-- `γ₅ = γ₁γ₂γ₃γ₄`. -/
@[expose] def gamma5 (γ : Fin 4 → A) : A := γ 0 * γ 1 * γ 2 * γ 3

namespace EuclideanGamma

variable (h : EuclideanGamma γ)
include h

omit [Algebra ℂ A] in
private lemma swap {μ ν : Fin 4} (hlt : ν < μ) : γ μ * γ ν = -(γ ν * γ μ) :=
  h.anti μ ν (ne_of_gt hlt)

omit [Algebra ℂ A] in
private lemma swap' {μ ν : Fin 4} (hlt : ν < μ) (x : A) : γ μ * (γ ν * x) = -(γ ν * (γ μ * x)) := by
  rw [← mul_assoc, swap h hlt, neg_mul, mul_assoc]

omit [Algebra ℂ A] in
private lemma sq' (μ : Fin 4) (x : A) : γ μ * (γ μ * x) = x := by rw [← mul_assoc, h.sq, one_mul]

omit [Algebra ℂ A] in
lemma gamma5_mul_gamma (μ : Fin 4) : gamma5 γ * γ μ = -(γ μ * gamma5 γ) := by
  fin_cases μ <;>
    simp [gamma5, mul_assoc, swap h, swap' h, sq' h, h.sq, Fin.lt_def]

omit [Algebra ℂ A] in
lemma gamma5_mul_self : gamma5 γ * gamma5 γ = 1 := by
  simp [gamma5, mul_assoc, swap' h, h.sq, Fin.lt_def]

lemma gamma5_mul_slash (p : Fin 4 → ℂ) : gamma5 γ * slash γ p = -(slash γ p * gamma5 γ) := by
  simp only [slash, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    gamma5_mul_gamma h, smul_neg, Finset.sum_neg_distrib]

end EuclideanGamma

end Conj

section NormedConj

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {w : E4}

/-- `U = γ₅ (γ·w)`, which implements the reflection in the hyperplane orthogonal to `w`. -/
@[expose] noncomputable def reflUnit (γ : Fin 4 → A) (w : E4) : A := gamma5 γ * slashR γ w

/-- The automorphism `X ↦ U X U⁻¹` with `U⁻¹ = -U/‖w‖²`. -/
@[expose] noncomputable def reflConj (γ : Fin 4 → A) (w : E4) : A →L[ℂ] A :=
  ContinuousLinearMap.mulLeftRight ℂ A (reflUnit γ w)
    ((-((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) • reflUnit γ w)

lemma reflConj_apply (x : A) :
    reflConj γ w x = reflUnit γ w * x * ((-((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) • reflUnit γ w) := rfl

variable (h : EuclideanGamma γ)
include h

lemma reflUnit_mul_self : reflUnit γ w * reflUnit γ w = (-((‖w‖ ^ 2 : ℝ) : ℂ)) • 1 := by
  have e := slashR_mul_slashR h w w
  rw [real_inner_self_eq_norm_sq] at e
  have e' : slashR γ w * slashR γ w = ((‖w‖ ^ 2 : ℝ) : ℂ) • 1 := by
    have : (2:ℂ) • (slashR γ w * slashR γ w) = (2:ℂ) • (((‖w‖ ^ 2 : ℝ) : ℂ) • 1) := by
      rw [two_smul]; nth_rw 1 [e]; push_cast; module
    exact smul_right_injective A (two_ne_zero (α := ℂ)) this
  have g : slashR γ w * gamma5 γ = -(gamma5 γ * slashR γ w) := by
    rw [slashR, h.gamma5_mul_slash, neg_neg]
  rw [reflUnit, mul_assoc, ← mul_assoc (slashR γ w), g, neg_mul, mul_neg, mul_assoc,
    ← mul_assoc (gamma5 γ), h.gamma5_mul_self, one_mul, e', neg_smul]

variable (hw : w ≠ 0)
include hw

lemma reflUnit_mul_inv :
    reflUnit γ w * ((-((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) • reflUnit γ w) = 1 := by
  rw [mul_smul_comm, reflUnit_mul_self h, smul_smul]
  rw [neg_mul_neg, inv_mul_cancel₀ (ofReal_norm_sq_ne hw), one_smul]

lemma inv_mul_reflUnit :
    ((-((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) • reflUnit γ w) * reflUnit γ w = 1 := by
  rw [smul_mul_assoc, reflUnit_mul_self h, smul_smul]
  rw [neg_mul_neg, inv_mul_cancel₀ (ofReal_norm_sq_ne hw), one_smul]

lemma reflConj_one : reflConj γ w 1 = 1 := by
  rw [reflConj_apply, mul_one, reflUnit_mul_inv h hw]

lemma reflConj_mul (x y : A) : reflConj γ w (x * y) = reflConj γ w x * reflConj γ w y := by
  simp only [reflConj_apply]
  rw [show reflUnit γ w * x * ((-((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) • reflUnit γ w)
      * (reflUnit γ w * y * ((-((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) • reflUnit γ w))
      = reflUnit γ w * x * (((-((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) • reflUnit γ w) * reflUnit γ w) * y
        * ((-((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) • reflUnit γ w) by simp only [mul_assoc],
    inv_mul_reflUnit h hw, mul_one]
  simp only [mul_assoc]

/-- The map is an involution. -/
lemma reflConj_reflConj (x : A) : reflConj γ w (reflConj γ w x) = x := by
  simp only [reflConj_apply, mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [show reflUnit γ w * (reflUnit γ w * x * reflUnit γ w) * reflUnit γ w
      = (reflUnit γ w * reflUnit γ w) * x * (reflUnit γ w * reflUnit γ w) by simp only [mul_assoc],
    reflUnit_mul_self h]
  have := ofReal_norm_sq_ne hw
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
  convert one_smul ℂ x using 2
  field_simp

/-- **The action on the gamma matrices**, `U γ_μ U⁻¹ = ∑_ν R_μν γ_ν`. -/
lemma reflConj_gamma (μ : Fin 4) : reflConj γ w (γ μ) = reflIdx w γ μ := by
  have e1 : γ μ * gamma5 γ = -(gamma5 γ * γ μ) := by rw [h.gamma5_mul_gamma, neg_neg]
  have e2 : slashR γ w * gamma5 γ = -(gamma5 γ * slashR γ w) := by
    rw [slashR, h.gamma5_mul_slash, neg_neg]
  have e3 : slashR γ w * γ μ * slashR γ w
      = (2 * (w μ : ℂ)) • slashR γ w - ((‖w‖ ^ 2 : ℝ) : ℂ) • γ μ := by
    rw [slashR_mul_gamma h, sub_mul, mul_assoc, smul_mul_assoc, one_mul]
    have e := slashR_mul_slashR h w w
    rw [real_inner_self_eq_norm_sq] at e
    have e' : slashR γ w * slashR γ w = ((‖w‖ ^ 2 : ℝ) : ℂ) • 1 := by
      have : (2:ℂ) • (slashR γ w * slashR γ w) = (2:ℂ) • (((‖w‖ ^ 2 : ℝ) : ℂ) • 1) := by
        rw [two_smul]; nth_rw 1 [e]; push_cast; module
      exact smul_right_injective A (two_ne_zero (α := ℂ)) this
    rw [e', mul_smul_comm, mul_one]
  have key : reflUnit γ w * γ μ * reflUnit γ w = slashR γ w * γ μ * slashR γ w := by
    calc reflUnit γ w * γ μ * reflUnit γ w
        = gamma5 γ * (slashR γ w * (γ μ * gamma5 γ)) * slashR γ w := by
          simp only [reflUnit, mul_assoc]
      _ = -(gamma5 γ * ((slashR γ w * gamma5 γ) * γ μ) * slashR γ w) := by
          rw [e1]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = (gamma5 γ * gamma5 γ) * (slashR γ w * γ μ * slashR γ w) := by
          rw [e2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = slashR γ w * γ μ * slashR γ w := by rw [h.gamma5_mul_self, one_mul]
  rw [reflConj_apply, mul_smul_comm, key, e3, reflIdx]
  have := ofReal_norm_sq_ne hw
  simp only [slashR, slash]
  rw [smul_sub, smul_smul, smul_smul]
  have c1 : (-((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) * ((‖w‖ ^ 2 : ℝ) : ℂ) = -1 := by field_simp
  rw [c1]
  push_cast
  rw [show -(‖w‖ ^ 2 : ℂ)⁻¹ * (2 * (w μ : ℂ)) = -(2 * (w μ : ℂ) / ‖w‖ ^ 2) by ring]
  simp only [neg_smul, one_smul]
  abel

/-- **The action on slashed momenta**, `U (γ·p) U⁻¹ = γ·(R p)`. -/
lemma reflConj_slash (p : Fin 4 → ℂ) : reflConj γ w (slash γ p) = slash γ (reflIdx w p) := by
  have e : slash γ (reflIdx w p) = ∑ μ, p μ • reflIdx w γ μ := by
    simp only [slash, reflIdx, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib, sub_smul,
      Finset.sum_smul, smul_smul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast; ring_nf
  rw [e, slash, map_sum]
  simp only [map_smul, reflConj_gamma h hw]

lemma reflConj_slashR (n : E4) : reflConj γ w (slashR γ n) = slashR γ (reflE w n) := by
  rw [slashR, reflConj_slash h hw, reflIdx_ofReal, slashR]

lemma reflConj_shellProj (n : E4) : reflConj γ w (shellProj γ n) = shellProj γ (reflE w n) := by
  rw [shellProj, map_add, reflConj_one h hw, reflConj_slashR h hw, shellProj]

/-- The propagator `S(p)` goes to `S(R p)`. -/
lemma reflConj_electronProp (κ : ℂ) (p : Fin 4 → ℂ) :
    reflConj γ w (electronProp γ κ p) = electronProp γ κ (reflIdx w p) := by
  simp only [electronProp, electronNum, map_smul, map_sub, reflConj_slash h hw,
    reflConj_one h hw, dot_reflIdx hw]

/-- The reflected gamma matrices: `U γ_μ U⁻¹` in a contraction. -/
lemma sum_reflConj_gamma (Y : A) :
    ∑ ν, reflConj γ w (γ ν) * Y * reflConj γ w (γ ν) = ∑ ν, γ ν * Y * γ ν := by
  simp only [reflConj_gamma h hw]
  exact sum_reflIdx_mul_mul hw γ γ Y

end NormedConj

end KarplusKroll
