/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.Vertex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Form factors and the magnetic moment

Units: `κ = 1`. The electron momenta are `p₁ = i n` and `p₂ = i e` with real unit vectors `n` and
`e = (𝟎, 1)` of `ℝ⁴`. They are exactly on the mass shell, `p² = -1`, and `p₂` is at rest. With real
loop momenta the propagators `(p - k)² + 1 = k² - 2i n·k` have no pole for `k ≠ 0`, so no pole
crosses the contour of the Wick rotation. The momentum transfer `q = p₁ - p₂` has
`q² = -‖n - e‖²`, and it tends to zero for `n → e`.

Between on-shell spinors a vertex has three form factors,
`F₁ γ_μ - ½ F₂ σ_{μν} q_ν + H (n - e)_μ`. With the sign of the Dirac moment in the Gordon identity,
`γ_μ = (p₁+p₂)_μ/2i - ½ σ_{μν} q_ν`, the value of `F₂` at `q = 0` is the anomalous magnetic moment
in units of the Dirac moment.

## Main definitions and statements

* `KarplusKroll.HasFormFactors`: the decomposition of a vertex into its form factors.
* `KarplusKroll.HasFormFactors.unique`: the form factors are unique for `n ≠ ±e`.
* `KarplusKroll.IsMagneticMoment`: the value of `F₂` at zero momentum transfer, after the regulator
  of the outer photon is removed.
-/

public section

open Complex MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

section Defs

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The direction of the time axis, `e = (𝟎, 1)`. -/
@[expose] noncomputable def restVec : E4 := EuclideanSpace.single 3 1

/-- The momentum `i n` of an electron on the mass shell. -/
@[expose] noncomputable def extMom (n : E4) : Fin 4 → ℂ := fun i => I * n i

/-- The slashed real vector `γ·n`. -/
@[expose] noncomputable def slashR (γ : Fin 4 → A) (n : E4) : A := slash γ fun i => (n i : ℂ)

/-- The numerator `1 - iγ·p` of the projector on solutions of the Dirac equation, for `p = i n`. -/
@[expose] noncomputable def shellProj (γ : Fin 4 → A) (n : E4) : A := 1 + slashR γ n

/-- The matrix `σ_{μν} q_ν` with `σ_{μν} = (1/2i) [γ_μ, γ_ν]`. -/
@[expose] noncomputable def sigmaQ (γ : Fin 4 → A) (q : Fin 4 → ℂ) (μ : Fin 4) : A :=
  (1 / (2 * I)) • (γ μ * slash γ q - slash γ q * γ μ)

/-- The vertex `V` has the form factors `F₁`, `F₂` and `H` between an outgoing electron of momentum
`i n` and an incoming electron at rest. -/
@[expose] def HasFormFactors (γ : Fin 4 → A) (n : E4) (V : Fin 4 → A) (F₁ F₂ H : ℂ) : Prop :=
  ∀ μ, shellProj γ n * V μ * shellProj γ restVec
    = shellProj γ n * (F₁ • γ μ - (F₂ / 2) • sigmaQ γ (extMom n - extMom restVec) μ
        + (H * (n μ - restVec μ)) • 1) * shellProj γ restVec

/-- Unit vectors `n ≠ e` close to `e`: the limit of zero momentum transfer, on the mass shell. -/
@[expose] noncomputable def softLimit : Filter E4 := 𝓝[{n | ‖n‖ = 1 ∧ n ≠ restVec}] restVec

/-- `m` is the anomalous magnetic moment of the vertex `V L n`, where `L` is the regulator of the
outer photon: the form factor `F₂` has a limit for `L → ∞`, and the limit tends to `m` for `n → e`,
that is for zero momentum transfer. -/
@[expose] def IsMagneticMoment (γ : Fin 4 → A) (V : ℝ → E4 → Fin 4 → A) (m : ℂ) : Prop :=
  ∃ (F₂ : ℝ → E4 → ℂ) (G : E4 → ℂ),
    (∀ᶠ n in softLimit, (∀ᶠ L in atTop, ∃ F₁ H, HasFormFactors γ n (V L n) F₁ (F₂ L n) H) ∧
      Tendsto (F₂ · n) atTop (𝓝 (G n))) ∧
    Tendsto G softLimit (𝓝 m)

end Defs

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A] {γ : Fin 4 → A}

@[simp] lemma norm_restVec : ‖restVec‖ = 1 := by simp [restVec]

lemma extMom_restVec : extMom restVec = mom 1 0 := by
  funext i; by_cases hi : i = 3 <;> simp [extMom, restVec, mom, PiLp.single_apply, hi]

lemma slash_extMom (n : E4) : slash γ (extMom n) = I • slashR γ n := by
  simp [slash, slashR, extMom, Finset.smul_sum, mul_smul]

lemma dot_ofReal (a b : E4) : dot (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) = (⟪a, b⟫ : ℝ) := by
  simp [dot, PiLp.inner_apply, mul_comm]

/-- The momentum `i n` is on the mass shell. -/
lemma dot_extMom {n : E4} (hn : ‖n‖ = 1) : dot (extMom n) (extMom n) + 1 = 0 := by
  have h := dot_ofReal n n
  rw [real_inner_self_eq_norm_sq, hn] at h
  have e : dot (extMom n) (extMom n) = I ^ 2 * dot (fun i => (n i : ℂ)) (fun i => (n i : ℂ)) := by
    simp only [dot, extMom, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, h]; simp

/-- The columns of the projector solve the Dirac equation. -/
lemma dirac_mul_shellProj (h : EuclideanGamma γ) {n : E4} (hn : ‖n‖ = 1) :
    (I • slash γ (extMom n) + (1:ℂ) • 1) * shellProj γ n = 0 := by
  have e := h.slash_sq fun i => (n i : ℂ)
  rw [dot_ofReal, real_inner_self_eq_norm_sq, hn] at e
  have e' : slashR γ n * slashR γ n = 1 := by rw [slashR, e]; simp
  rw [slash_extMom, smul_smul, I_mul_I, shellProj]
  simp only [mul_add, add_mul, smul_mul_assoc, e', mul_one, one_mul]
  module

/-- The rows of the projector solve the adjoint Dirac equation. -/
lemma shellProj_mul_dirac (h : EuclideanGamma γ) {n : E4} (hn : ‖n‖ = 1) :
    shellProj γ n * (I • slash γ (extMom n) + (1:ℂ) • 1) = 0 := by
  have e := h.slash_sq fun i => (n i : ℂ)
  rw [dot_ofReal, real_inner_self_eq_norm_sq, hn] at e
  have e' : slashR γ n * slashR γ n = 1 := by rw [slashR, e]; simp
  rw [slash_extMom, smul_smul, I_mul_I, shellProj]
  simp only [mul_add, add_mul, mul_smul_comm, e', mul_one, one_mul]
  module

lemma slashR_mul_self (h : EuclideanGamma γ) {n : E4} (hn : ‖n‖ = 1) :
    slashR γ n * slashR γ n = 1 := by
  have e := h.slash_sq fun i => (n i : ℂ)
  rw [dot_ofReal, real_inner_self_eq_norm_sq, hn] at e
  rw [slashR, e]; simp

lemma slashR_mul_slashR (h : EuclideanGamma γ) (a b : E4) :
    slashR γ a * slashR γ b = ((2 * ⟪a, b⟫ : ℝ) : ℂ) • 1 - slashR γ b * slashR γ a := by
  have e := h.slash_mul_slash (fun i => (a i : ℂ)) fun i => (b i : ℂ)
  rw [dot_ofReal] at e
  rw [slashR, slashR, e]; push_cast; rfl

lemma slashR_mul_gamma (h : EuclideanGamma γ) (a : E4) (μ : Fin 4) :
    slashR γ a * γ μ = (2 * (a μ : ℂ)) • 1 - γ μ * slashR γ a :=
  h.slash_mul_gamma _ μ

lemma shellProj_mul_slashR (h : EuclideanGamma γ) {n : E4} (hn : ‖n‖ = 1) :
    shellProj γ n * slashR γ n = shellProj γ n := by
  rw [shellProj, add_mul, one_mul, slashR_mul_self h hn, add_comm]

lemma slashR_mul_shellProj (h : EuclideanGamma γ) {n : E4} (hn : ‖n‖ = 1) :
    slashR γ n * shellProj γ n = shellProj γ n := by
  rw [shellProj, mul_add, mul_one, slashR_mul_self h hn, add_comm]

lemma sigmaQ_eq (n : E4) (μ : Fin 4) : sigmaQ γ (extMom n - extMom restVec) μ
    = (1 / 2 : ℂ) • (γ μ * slashR γ n - γ μ * slashR γ restVec
      - slashR γ n * γ μ + slashR γ restVec * γ μ) := by
  rw [sigmaQ, slash_sub, slash_extMom, slash_extMom]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, smul_add]
  have e : 1 / (2 * I) * I = 1 / 2 := by field_simp
  simp only [e]; abel

/-- **The Gordon identity** between on-shell spinors, `(n + e)_μ = 2 γ_μ + σ_{μν} q_ν`. -/
lemma gordon (h : EuclideanGamma γ) {n : E4} (hn : ‖n‖ = 1) (μ : Fin 4) :
    shellProj γ n * (((n μ : ℂ) + restVec μ) • 1) * shellProj γ restVec
      = shellProj γ n * ((2:ℂ) • γ μ + sigmaQ γ (extMom n - extMom restVec) μ)
        * shellProj γ restVec := by
  have h1 : ∀ x, shellProj γ n * (slashR γ n * x) = shellProj γ n * x := fun x => by
    rw [← mul_assoc, shellProj_mul_slashR h hn]
  have h2 := slashR_mul_shellProj h norm_restVec
  have e1 : γ μ * slashR γ n = (2 * (n μ : ℂ)) • 1 - slashR γ n * γ μ := by
    rw [slashR_mul_gamma h]; abel
  have e2 := slashR_mul_gamma h restVec μ
  rw [sigmaQ_eq, e1, e2]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub,
    smul_smul, mul_assoc, h1, h2, mul_one]
  module

/-- The form factors of a vertex written with `n_μ` and `e_μ`. -/
lemma HasFormFactors.of_eq (h : EuclideanGamma γ) {n : E4} (hn : ‖n‖ = 1) {V : Fin 4 → A}
    {f g h' : ℂ} (hV : ∀ μ, shellProj γ n * V μ * shellProj γ restVec
      = shellProj γ n * (f • γ μ + (g * ((n μ : ℂ) + restVec μ) + h' * (n μ - restVec μ)) • 1)
        * shellProj γ restVec) :
    HasFormFactors γ n V (f + 2 * g) (-2 * g) h' := fun μ => by
  have e := gordon h hn μ
  rw [hV μ]
  calc _ = shellProj γ n * (f • γ μ + (h' * (n μ - restVec μ)) • 1) * shellProj γ restVec
        + g • (shellProj γ n * (((n μ : ℂ) + restVec μ) • 1) * shellProj γ restVec) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, add_smul, mul_smul, mul_one]
        module
    _ = _ := by
        rw [e]
        simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
        module

end Algebra

/-! ## The magnetic part -/

section Magnetic

variable {A : Type*} [Ring A] [Algebra ℂ A] {γ : Fin 4 → A} {n : E4}

/-- Between on-shell spinors `V` has the term `g (n + e)_μ`, besides terms proportional to `γ_μ` and
`(n - e)_μ`. The magnetic form factor is then `F₂ = -2g`. -/
@[expose] def HasMagneticPart (γ : Fin 4 → A) (n : E4) (V : Fin 4 → A) (g : ℂ) : Prop :=
  ∃ f h' : ℂ, ∀ μ, shellProj γ n * V μ * shellProj γ restVec
    = shellProj γ n * (f • γ μ + (g * ((n μ : ℂ) + restVec μ) + h' * (n μ - restVec μ)) • 1)
      * shellProj γ restVec

lemma HasMagneticPart.hasFormFactors (h : EuclideanGamma γ) (hn : ‖n‖ = 1) {V : Fin 4 → A} {g : ℂ}
    (hV : HasMagneticPart γ n V g) : ∃ F₁ H, HasFormFactors γ n V F₁ (-2 * g) H := by
  obtain ⟨f, h', e⟩ := hV
  exact ⟨_, _, HasFormFactors.of_eq h hn e⟩

lemma HasMagneticPart.add {V W : Fin 4 → A} {g g' : ℂ} (hV : HasMagneticPart γ n V g)
    (hW : HasMagneticPart γ n W g') : HasMagneticPart γ n (V + W) (g + g') := by
  obtain ⟨f, h, e⟩ := hV; obtain ⟨f', h', e'⟩ := hW
  refine ⟨f + f', h + h', fun μ => ?_⟩
  rw [Pi.add_apply, mul_add, add_mul, e, e', ← add_mul, ← mul_add]
  congr 2; module

lemma HasMagneticPart.smul {V : Fin 4 → A} {g : ℂ} (c : ℂ) (hV : HasMagneticPart γ n V g) :
    HasMagneticPart γ n (c • V) (c * g) := by
  obtain ⟨f, h, e⟩ := hV
  refine ⟨c * f, c * h, fun μ => ?_⟩
  rw [Pi.smul_apply, mul_smul_comm, smul_mul_assoc, e, ← smul_mul_assoc, ← mul_smul_comm]
  congr 2; module

lemma HasMagneticPart.gamma (γ : Fin 4 → A) (n : E4) : HasMagneticPart γ n γ 0 :=
  ⟨1, 0, fun μ => by simp⟩

lemma HasMagneticPart.congr {V : Fin 4 → A} {g g' : ℂ} (hV : HasMagneticPart γ n V g)
    (h : g = g') : HasMagneticPart γ n V g' := h ▸ hV

end Magnetic

section MagneticIntegral

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {γ : Fin 4 → A} {n : E4}

/-- The magnetic part may be taken under the integral. -/
lemma HasMagneticPart.integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {V : α → Fin 4 → A} {g : α → ℂ} (hV : ∀ᵐ a ∂ν, HasMagneticPart γ n (V a) (g a))
    (hi : ∀ μ, Integrable (fun a => V a μ) ν) (hg : Integrable g ν) :
    HasMagneticPart γ n (fun μ => ∫ a, V a μ ∂ν) (∫ a, g a ∂ν) := by
  set P := shellProj γ n
  set Q := shellProj γ restVec
  -- the vertices without magnetic part are a closed subspace
  set x : Fin 4 → A := fun μ => P * γ μ * Q
  set y : Fin 4 → A := fun μ => ((n μ : ℂ) - restVec μ) • (P * Q)
  set z : Fin 4 → A := fun μ => ((n μ : ℂ) + restVec μ) • (P * Q)
  set S : Submodule ℂ (Fin 4 → A) := Submodule.span ℂ {x, y}
  have hfin : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (by simp)
  have hcl : IsClosed (S : Set (Fin 4 → A)) := S.isClosed_of_finiteDimensional
  set W : α → Fin 4 → A := fun a => (fun μ => P * V a μ * Q) - g a • z
  have hW : ∀ᵐ a ∂ν, W a ∈ S := hV.mono fun a ⟨f, h', e⟩ => by
    refine Submodule.mem_span_pair.2 ⟨f, h', ?_⟩
    funext μ
    have e' : P * V a μ * Q = _ := e μ
    change f • (P * γ μ * Q) + h' • ((n μ : ℂ) - restVec μ) • (P * Q)
      = P * V a μ * Q - g a • ((n μ : ℂ) + restVec μ) • (P * Q)
    rw [e']
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    module
  have hiW1 : Integrable (fun a μ => P * V a μ * Q) ν :=
    integrable_pi_iff.2 fun μ => ((hi μ).const_mul P).mul_const Q
  have hiW : Integrable W ν := hiW1.sub (hg.smul_const z)
  have hmem : ∫ a, W a ∂ν ∈ S := by
    have : IsClosed (S : Set (Fin 4 → A)) := hcl
    let π : (Fin 4 → A) →L[ℂ] (Fin 4 → A) ⧸ S := S.mkQL
    have e : π (∫ a, W a ∂ν) = 0 := by
      rw [← ContinuousLinearMap.integral_comp_comm π hiW]
      exact integral_eq_zero_of_ae (hW.mono fun a ha => (Submodule.Quotient.mk_eq_zero S).2 ha)
    exact (Submodule.Quotient.mk_eq_zero S).1 e
  obtain ⟨f, h', e⟩ := Submodule.mem_span_pair.1 hmem
  refine ⟨f, h', fun μ => ?_⟩
  have e1 : (∫ a, W a ∂ν) = (fun μ => P * (∫ a, V a μ ∂ν) * Q) - (∫ a, g a ∂ν) • z := by
    rw [integral_sub hiW1 (hg.smul_const z), integral_smul_const]
    congr 1
    funext μ
    rw [eval_integral fun μ => ((hi μ).const_mul P).mul_const Q, integral_mul_const_of_integrable
      ((hi μ).const_mul P), integral_const_mul_of_integrable (hi μ)]
  have e2 := congrFun (e.trans e1) μ
  simp only [x, y, z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at e2
  rw [eq_sub_iff_add_eq] at e2
  rw [← e2]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
  module

end MagneticIntegral

/-! ## Uniqueness -/

section Unique

variable {A : Type*} [Ring A] [Algebra ℂ A] {γ : Fin 4 → A}

/-- A unit vector orthogonal to two given vectors. -/
private lemma exists_orthogonal (a b : E4) : ∃ w : E4, ‖w‖ = 1 ∧ ⟪w, a⟫ = 0 ∧ ⟪w, b⟫ = 0 := by
  have hd : Module.finrank ℝ (Submodule.span ℝ {a, b}) ≤ 2 := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_card]
    exact (Fintype.card_le_of_injective _ (Set.inclusion_injective (Set.Subset.refl _))).trans
      (by simpa using Finset.card_le_two (a := a) (b := b))
  have hne : (Submodule.span ℝ {a, b})ᗮ ≠ ⊥ := fun h => by
    have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {a, b})
    rw [h, finrank_bot, finrank_euclideanSpace_fin] at this; omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  have ha := (Submodule.mem_orthogonal' _ _).1 hw a (Submodule.subset_span (by simp))
  have hb := (Submodule.mem_orthogonal' _ _).1 hw b (Submodule.subset_span (by simp))
  exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ hn], by simp [inner_smul_left, ha],
    by simp [inner_smul_left, hb]⟩

private lemma shellProj_ne_zero [Nontrivial A] (h : EuclideanGamma γ) (n : E4) :
    shellProj γ n ≠ 0 := fun h0 => by
  obtain ⟨w, hw, hwn, -⟩ := exists_orthogonal n n
  have e : slashR γ n = -1 := by rw [shellProj] at h0; exact (neg_eq_of_add_eq_zero_right h0).symm
  have h1 := slashR_mul_slashR h w n
  rw [hwn, e] at h1
  have h2 : (2:ℂ) • slashR γ w = 0 := by
    have : -slashR γ w = slashR γ w := by simpa using h1
    rw [two_smul]; nth_rw 1 [← this]; simp
  have h3 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have h4 := slashR_mul_self h hw
  rw [h3] at h4; simp at h4

/-- The form factors are unique if the momentum transfer is not zero. -/
theorem HasFormFactors.unique [Nontrivial A] (h : EuclideanGamma γ) {n : E4} (hn : ‖n‖ = 1)
    (h1 : n ≠ restVec) (h2 : n ≠ -restVec) {V : Fin 4 → A} {F₁ F₂ H F₁' F₂' H' : ℂ}
    (hV : HasFormFactors γ n V F₁ F₂ H) (hV' : HasFormFactors γ n V F₁' F₂' H') :
    F₁ = F₁' ∧ F₂ = F₂' ∧ H = H' := by
  set P := shellProj γ n
  set Q := shellProj γ restVec
  set ζ : ℝ := ⟪n, restVec⟫ with hζ
  have hr := norm_restVec
  have hζ1 : (ζ : ℂ) ≠ 1 := fun e => h1 ((inner_eq_one_iff_of_norm_eq_one hn hr).1 (by exact_mod_cast e))
  have hζ2 : (ζ : ℂ) ≠ -1 := fun e => h2 (by
    have : ⟪n, -restVec⟫ = 1 := by
      rw [inner_neg_right, ← hζ]; have : ζ = -1 := by exact_mod_cast e
      rw [this]; norm_num
    exact (inner_eq_one_iff_of_norm_eq_one hn (by simp)).1 this)
  have hP0 : P ≠ 0 := shellProj_ne_zero h n
  have hPn : P * slashR γ n = P := shellProj_mul_slashR h hn
  have hnP : slashR γ n * P = P := slashR_mul_shellProj h hn
  have hQe : slashR γ restVec * Q = Q := slashR_mul_shellProj h hr
  have hPP : P * P = (2:ℂ) • P := by
    conv_lhs => rw [show P = 1 + slashR γ n from rfl]
    rw [mul_add, mul_one, show (1 + slashR γ n) = P from rfl, hPn, two_smul]
  -- sandwiches
  have hPeP : P * slashR γ restVec * P = ((2 * ζ : ℝ) : ℂ) • P := by
    have e := slashR_mul_slashR h restVec n
    rw [real_inner_comm, ← hζ] at e
    have e1 : P * slashR γ restVec * P = P * (slashR γ restVec * slashR γ n) * P := by
      simp only [mul_assoc, hnP]
    have e2 : P * (slashR γ n * slashR γ restVec) * P = P * slashR γ restVec * P := by
      rw [← mul_assoc, hPn]
    rw [e, mul_sub, sub_mul, e2, mul_smul_comm, smul_mul_assoc, mul_one, hPP] at e1
    have e3 : (2:ℂ) • (P * slashR γ restVec * P) = (2:ℂ) • (((2 * ζ : ℝ) : ℂ) • P) := by
      rw [two_smul]; nth_rw 1 [e1]; module
    exact (smul_right_injective A (two_ne_zero (α := ℂ))) e3
  have hPQP : P * Q * P = ((2 + 2 * ζ : ℝ) : ℂ) • P := by
    rw [show Q = 1 + slashR γ restVec from rfl, mul_add, add_mul, mul_one, hPP, hPeP]
    push_cast; module
  have hPQ : P * Q ≠ 0 := fun e => by
    rw [e, zero_mul] at hPQP
    rcases smul_eq_zero.1 hPQP.symm with e | e
    · apply hζ2; push_cast at e; linear_combination e / 2
    · exact hP0 e
  -- the difference of the two decompositions
  have hd : ∀ μ, P * ((F₁ - F₁') • γ μ
      + (-((F₂ - F₂') / 2) • (((n μ : ℂ) + restVec μ) • (1:A) - (2:ℂ) • γ μ))
      + ((H - H') * (n μ - restVec μ)) • 1) * Q = 0 := fun μ => by
    have e := (hV μ).symm.trans (hV' μ)
    have g := gordon h hn μ
    have g' : P * sigmaQ γ (extMom n - extMom restVec) μ * Q
        = P * (((n μ : ℂ) + restVec μ) • (1:A) - (2:ℂ) • γ μ) * Q := by
      rw [mul_sub, sub_mul, g]; simp only [mul_add, add_mul]; abel
    rw [← sub_eq_zero] at e
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at e g' ⊢
    rw [g'] at e
    rw [← e]; module
  -- contraction with a real vector
  have hc : ∀ w : E4, P * (((F₁ - F₁') + (F₂ - F₂')) • slashR γ w
      + (-((F₂ - F₂') / 2) * (⟪w, n⟫ + ⟪w, restVec⟫ : ℝ)
        + (H - H') * (⟪w, n⟫ - ⟪w, restVec⟫ : ℝ)) • 1) * Q = 0 := fun w => by
    have e : ∑ μ, (w μ : ℂ) • (P * ((F₁ - F₁') • γ μ
      + (-((F₂ - F₂') / 2) • (((n μ : ℂ) + restVec μ) • (1:A) - (2:ℂ) • γ μ))
      + ((H - H') * (n μ - restVec μ)) • 1) * Q) = 0 := by simp only [hd, smul_zero,
        Finset.sum_const_zero]
    rw [← e]
    simp only [slashR, slash, PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, smul_add,
      smul_sub, smul_smul]
    push_cast
    module
  obtain ⟨w, hw, hwn, hwe⟩ := exists_orthogonal n restVec
  have hf : (F₁ - F₁') + (F₂ - F₂') = 0 := by
    have e := hc w
    rw [hwn, hwe] at e
    simp only [add_zero, sub_zero, ofReal_zero, mul_zero, zero_smul, mul_smul_comm, smul_mul_assoc]
      at e
    refine (smul_eq_zero.1 e).resolve_right fun e0 => ?_
    have h3 := slashR_mul_slashR h w restVec
    rw [hwe] at h3
    have h4 := slashR_mul_slashR h w n
    rw [hwn] at h4
    simp only [mul_zero, ofReal_zero, zero_smul, zero_sub] at h3 h4
    have h5 : P * slashR γ w * Q * slashR γ w = P * (1 - slashR γ restVec) := by
      rw [show Q = 1 + slashR γ restVec from rfl, mul_assoc P, mul_add, mul_one, h3, mul_assoc P,
        add_mul, slashR_mul_self h hw, neg_mul, mul_assoc, slashR_mul_self h hw, mul_one,
        ← sub_eq_add_neg]
    rw [e0, zero_mul] at h5
    have h6 : (0:A) = ((2 - 2 * ζ : ℝ) : ℂ) • P := by
      have := congrArg (· * P) h5
      simp only [zero_mul] at this
      rw [this, mul_sub, mul_one, sub_mul, hPP, hPeP]; push_cast; module
    rcases smul_eq_zero.1 h6.symm with e | e
    · apply hζ1; push_cast at e; linear_combination -e / 2
    · exact hP0 e
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hee : ⟪restVec, restVec⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hr]; norm_num
  have hen : ⟪restVec, n⟫ = ζ := by rw [real_inner_comm]
  have h7 := hc n
  have h8 := hc restVec
  rw [hf, hnn, ← hζ, zero_smul, zero_add, mul_smul_comm, smul_mul_assoc, mul_one] at h7
  rw [hf, hee, hen, zero_smul, zero_add, mul_smul_comm, smul_mul_assoc, mul_one] at h8
  have h7' := (smul_eq_zero.1 h7).resolve_right hPQ
  have h8' := (smul_eq_zero.1 h8).resolve_right hPQ
  push_cast at h7' h8'
  have hF2 : F₂ = F₂' := by
    have : (F₂ - F₂') * (1 + ζ) = 0 := by linear_combination -h7' - h8'
    rcases mul_eq_zero.1 this with e | e
    · exact sub_eq_zero.1 e
    · exact absurd (by linear_combination e) hζ2
  have hH : H = H' := by
    have : (H - H') * (1 - ζ) = 0 := by linear_combination (h7' - h8') / 2
    rcases mul_eq_zero.1 this with e | e
    · exact sub_eq_zero.1 e
    · exact absurd (by linear_combination -e) hζ1
  refine ⟨?_, hF2, hH⟩
  rw [hF2] at hf; linear_combination hf

/-- There are unit vectors `n ≠ e` arbitrarily close to `e`. -/
instance : softLimit.NeBot := by
  set c : ℝ → E4 := fun t => Real.cos t • restVec + Real.sin t • EuclideanSpace.single 0 1
  have hc : Continuous c := by fun_prop
  have h0 : c 0 = restVec := by simp [c]
  have ht : Tendsto c (𝓝[>] 0) (𝓝[{n | ‖n‖ = 1 ∧ n ≠ restVec}] restVec) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    have h1 : c t 0 = Real.sin t := by simp [c, restVec]
    have h2 : c t 1 = 0 := by simp [c, restVec]
    have h3 : c t 2 = 0 := by simp [c, restVec]
    have h4 : c t 3 = Real.cos t := by simp [c, restVec]
    refine ⟨?_, fun e => ?_⟩
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, h1, h2, h3, h4]
      simp
    · have : c t 0 = 0 := by rw [e]; simp [restVec]
      rw [h1] at this
      exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne' this
  exact ht.neBot

instance : softLimit.IsCountablyGenerated := by unfold softLimit; infer_instance

/-- The magnetic moment is unique. -/
theorem IsMagneticMoment.unique [Nontrivial A] (h : EuclideanGamma γ)
    {V : ℝ → E4 → Fin 4 → A} {m m' : ℂ} (hm : IsMagneticMoment γ V m)
    (hm' : IsMagneticMoment γ V m') : m = m' := by
  obtain ⟨F, G, h1, h2⟩ := hm
  obtain ⟨F', G', h1', h2'⟩ := hm'
  refine tendsto_nhds_unique_of_eventuallyEq h2 h2' ?_
  have hne : ∀ᶠ n in softLimit, n ≠ -restVec := by
    refine eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds fun e => ?_)
    have := congrArg (fun x : E4 => x 3) e
    simp [restVec] at this; norm_num at this
  filter_upwards [h1, h1', hne, self_mem_nhdsWithin] with n ⟨hn, ht⟩ ⟨hn', ht'⟩ hne ⟨hn1, hne'⟩
  refine tendsto_nhds_unique_of_eventuallyEq ht ht' ?_
  filter_upwards [hn, hn'] with L ⟨_, _, e⟩ ⟨_, _, e'⟩
  exact (e.unique h hn1 hne' hne e').2.1

end Unique

end KarplusKroll
