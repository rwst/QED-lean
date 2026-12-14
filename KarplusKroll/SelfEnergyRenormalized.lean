/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.DiagramIId
public import KarplusKroll.Renormalized
public import KarplusKroll.SelfEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The renormalized electron propagator: Karplus–Kroll (23)

Two terms are subtracted from the regularized self-energy `Σ`, both with the same regulator `M`: the
shift of the mass, and a multiple `B` of the Dirac operator `iγ·p + κ`. The second term changes the
propagator `S` only by the factor `1 - αB/2π`. The rest has a limit for `M → ∞`, the correction
`S̄` of (23), which is the starting point of diagram IId.

Karplus and Kroll use the same letter `B` for the constant of the self-energy and for the one of the
vertex, and give two formulas for it in (24). We prove that the two are equal at every value of the
regulator.

## Main statements

* `KarplusKroll.selfB_eq_renormB`: the two constants (24) are equal.
* `KarplusKroll.selfReg_sub_eq_vertexReg`: the Ward identity between the two regularized loops.
* `KarplusKroll.tendsto_selfReg_sub`: (22), the limit of the subtracted self-energy.
* `KarplusKroll.tendsto_electronProp_selfReg`: the same between two propagators.
* `KarplusKroll.tendsto_correctedProp`: (23), the corrected propagator.
-/

public section

open Complex MeasureTheory Set Filter Topology

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {κ lam M : ℝ}

/-! ## The renormalization constant -/

/-- The integrand of the constant `B` of the self-energy. -/
@[expose] noncomputable def selfBIntegrand (κ lam M u : ℝ) : ℝ :=
  (1 - u) * Real.log (Lam0Sq κ M u / Lam0Sq κ lam u)
    - 2 * κ ^ 2 * u * (1 - u ^ 2) * ((Lam0Sq κ lam u)⁻¹ - (Lam0Sq κ M u)⁻¹)

/-- The constant `B` of the self-energy, the first formula in (24) after the loop integration, as
the difference of its values for the photon masses `lam` and `M`. -/
@[expose] noncomputable def selfB (κ lam M : ℝ) : ℝ := ∫ u in (0:ℝ)..1, selfBIntegrand κ lam M u

private lemma continuousOn_log_Lam0Sq (hκ : 0 < κ) {m : ℝ} (hm : 0 < m) :
    ContinuousOn (fun u => Real.log (Lam0Sq κ m u)) (Icc 0 1) :=
  (continuous_Lam0Sq κ m).continuousOn.log fun _ hu => (Lam0Sq_pos hκ hm hu).ne'

private lemma continuousOn_inv_Lam0Sq (hκ : 0 < κ) {m : ℝ} (hm : 0 < m) :
    ContinuousOn (fun u => (Lam0Sq κ m u)⁻¹) (Icc 0 1) :=
  (continuous_Lam0Sq κ m).continuousOn.inv₀ fun _ hu => (Lam0Sq_pos hκ hm hu).ne'

private lemma continuousOn_log_div (hκ : 0 < κ) (hl : 0 < lam) (hM : 0 < M) :
    ContinuousOn (fun u => Real.log (Lam0Sq κ M u / Lam0Sq κ lam u)) (Icc 0 1) :=
  ((continuousOn_log_Lam0Sq hκ hM).sub (continuousOn_log_Lam0Sq hκ hl)).congr fun _ hu =>
    Real.log_div (Lam0Sq_pos hκ hM hu).ne' (Lam0Sq_pos hκ hl hu).ne'

private lemma continuousOn_selfBIntegrand (hκ : 0 < κ) (hl : 0 < lam) (hM : 0 < M) :
    ContinuousOn (selfBIntegrand κ lam M) (Icc 0 1) := by
  have h1 := continuousOn_log_div hκ hl hM
  have h2 := continuousOn_inv_Lam0Sq hκ hl
  have h3 := continuousOn_inv_Lam0Sq hκ hM
  unfold selfBIntegrand
  exact (ContinuousOn.mul (by fun_prop) h1).sub (ContinuousOn.mul (by fun_prop) (h2.sub h3))

private lemma intervalIntegrable_of_continuousOn {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (h : ContinuousOn f (Icc 0 1)) : IntervalIntegrable f volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])

/-- **The two constants of (24) are equal**, at every value of the regulator. The difference of the
integrands is a derivative, as in footnote 15 of Karplus and Kroll. So the constant removed from the
self-energy in diagram IId is the constant removed from the vertex in diagram IIc. -/
theorem selfB_eq_renormB (hκ : 0 < κ) (hl : 0 < lam) (hM : 0 < M) :
    selfB κ lam M = renormB κ lam M := by
  have h1 := intervalIntegrable_of_continuousOn (continuousOn_selfBIntegrand hκ hl hM)
  have h2 : IntervalIntegrable (fun u => u * renormIntegrand κ lam M u) volume 0 1 :=
    intervalIntegrable_of_continuousOn
    (continuous_id'.continuousOn.mul (continuousOn_renormIntegrand hκ hl hM))
  have hd : ∀ m, 0 < m → ∀ u ∈ uIcc (0:ℝ) 1, HasDerivAt (fun u => Real.log (Lam0Sq κ m u))
      ((2 * κ ^ 2 * u - m ^ 2) / Lam0Sq κ m u) u := fun m hm u hu => by
    rw [uIcc_of_le zero_le_one] at hu
    refine HasDerivAt.log ?_ (Lam0Sq_pos hκ hm hu).ne'
    unfold Lam0Sq
    refine ((((hasDerivAt_id u).pow 2).const_mul (κ ^ 2)).add
      (((hasDerivAt_id u).const_sub 1).const_mul (m ^ 2))).congr_deriv ?_
    simp; ring
  have key : ∫ u in (0:ℝ)..1, (selfBIntegrand κ lam M u - u * renormIntegrand κ lam M u) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => u * (1 - u) * (Real.log (Lam0Sq κ M u) - Real.log (Lam0Sq κ lam u)))
      (fun u hu => ?_) (h1.sub h2)]
    · ring
    have hq : HasDerivAt (fun u : ℝ => u * (1 - u)) (1 - 2 * u) u :=
      ((hasDerivAt_id u).mul ((hasDerivAt_id u).const_sub 1)).congr_deriv (by simp; ring)
    refine (hq.mul ((hd M hM u hu).sub (hd lam hl u hu))).congr_deriv ?_
    rw [uIcc_of_le zero_le_one] at hu
    have pM := (Lam0Sq_pos hκ hM hu).ne'
    have pl := (Lam0Sq_pos hκ hl hu).ne'
    have e : ∀ m, Lam0Sq κ m u ≠ 0 → u * (1 - u) * ((2 * κ ^ 2 * u - m ^ 2) / Lam0Sq κ m u)
        = -u + κ ^ 2 * u ^ 2 * (2 - u) * (Lam0Sq κ m u)⁻¹ := fun m hm => by
      field_simp
      rw [Lam0Sq]; ring
    rw [mul_sub (u * (1 - u)), e M pM, e lam pl, selfBIntegrand, renormIntegrand,
      Real.log_div pM pl, Pi.sub_apply]
    ring
  rw [intervalIntegral.integral_sub h1 h2, sub_eq_zero] at key
  exact key

/-! ## The finite part -/

/-- The part of the self-energy that remains after the two subtractions, as a function of the photon
mass. -/
private noncomputable def selfRem (γ : Fin 4 → A) (κ m : ℝ) (p : Fin 4 → ℂ) (u : ℝ) : A :=
  (log (selfLamSq κ m u p) - log (Lam0Sq κ m u)) • selfNum γ κ p u
    - (2 * κ ^ 2 * u * (1 - u ^ 2) * (Lam0Sq κ m u : ℂ)⁻¹) • diracOp γ κ p

/-- The subtractions at finite regulator. -/
private lemma selfRegBracket_sub (hκ : 0 < κ) (hl : 0 < lam) (hM : 0 < M) (p : Fin 4 → ℂ) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) :
    selfRegBracket γ κ lam M p u
        - ((κ * (1 + u) * Real.log (Lam0Sq κ M u / Lam0Sq κ lam u) : ℝ) : ℂ) • 1
        - (selfBIntegrand κ lam M u : ℂ) • diracOp γ κ p
      = selfRem γ κ M p u - selfRem γ κ lam p u := by
  have p0 := Lam0Sq_pos hκ hl hu
  have pM := Lam0Sq_pos hκ hM hu
  rw [selfRegBracket, selfBIntegrand, selfRem, selfRem, selfNum, Real.log_div pM.ne' p0.ne']
  push_cast
  rw [ofReal_log pM.le, ofReal_log p0.le]
  module

private lemma continuousOn_selfRem (hκ : 0 < κ) {m : ℝ} (hm : 0 < m) (a : E4) :
    ContinuousOn (selfRem γ κ m (mom κ a)) (Icc 0 1) := by
  have h0 : ContinuousOn (fun u => (Lam0Sq κ m u : ℂ)) (Icc 0 1) :=
    (continuous_ofReal.comp (continuous_Lam0Sq κ m)).continuousOn
  have h1 : ContinuousOn (fun u => log (selfLamSq κ m u (mom κ a))) (Icc 0 1) :=
    ContinuousOn.clog (by unfold selfLamSq Lam0Sq; fun_prop)
      fun u hu => Or.inl (re_selfLamSq_pos hκ hm hu a)
  have h2 : ContinuousOn (fun u => log (Lam0Sq κ m u : ℂ)) (Icc 0 1) :=
    h0.clog fun u hu => Or.inl (by simpa using Lam0Sq_pos hκ hm hu)
  have h3 : ContinuousOn (fun u => (Lam0Sq κ m u : ℂ)⁻¹) (Icc 0 1) :=
    h0.inv₀ fun u hu => ofReal_ne_zero.2 (Lam0Sq_pos hκ hm hu).ne'
  unfold selfRem
  exact ((h1.sub h2).smul (by unfold selfNum; fun_prop)).sub
    (ContinuousOn.smul (ContinuousOn.mul (by fun_prop) h3) continuousOn_const)

/-- The finite part is of order `1/Λ₀²(M)`. -/
private lemma exists_norm_selfRem_le (hκ : 0 < κ) (γ : Fin 4 → A) (a : E4) :
    ∃ G, 0 ≤ G ∧ ∀ m, 0 < m → ∀ u ∈ Icc (0:ℝ) 1,
      ‖selfRem γ κ m (mom κ a) u‖ ≤ G * (Lam0Sq κ m u)⁻¹ := by
  have cX : Continuous (selfNum γ κ (mom κ a)) := by unfold selfNum; fun_prop
  have cY : Continuous fun u : ℝ => (2 * κ ^ 2 * u * (1 - u ^ 2) : ℂ) • diracOp γ κ (mom κ a) := by
    fun_prop
  have cZ : Continuous fun u : ℝ =>
      (dot (mom κ a) (mom κ a) + κ ^ 2) * ((u : ℂ) * (1 - u)) := by fun_prop
  obtain ⟨x, hx⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) cX.continuousOn
  obtain ⟨y, hy⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) cY.continuousOn
  obtain ⟨z, hz⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) cZ.continuousOn
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hx0 := (norm_nonneg _).trans (hx 0 h0)
  have hy0 := (norm_nonneg _).trans (hy 0 h0)
  have hz0 := (norm_nonneg _).trans (hz 0 h0)
  refine ⟨z * x + y, by positivity, fun m hm u hu => ?_⟩
  have p0 := Lam0Sq_pos hκ hm hu
  have n1 : ‖log (selfLamSq κ m u (mom κ a)) - log (Lam0Sq κ m u)‖ ≤ z * (Lam0Sq κ m u)⁻¹ := by
    refine (norm_log_sub_log_le p0 (Lam0Sq_le_re_selfLamSq hu a)).trans ?_
    gcongr
    rw [selfLamSq, add_sub_cancel_left]
    exact hz u hu
  have n2 : ‖(Lam0Sq κ m u : ℂ)⁻¹‖ = (Lam0Sq κ m u)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg p0.le]
  rw [selfRem]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, mul_comm (2 * (κ:ℂ) ^ 2 * u * (1 - u ^ 2)), mul_smul, norm_smul, n2]
  calc _ ≤ z * (Lam0Sq κ m u)⁻¹ * x + (Lam0Sq κ m u)⁻¹ * y := by
        gcongr
        · exact hx u hu
        · exact hy u hu
    _ = _ := by ring

private lemma tendsto_integral_selfRem (hκ : 0 < κ) (γ : Fin 4 → A) (a : E4) :
    Tendsto (fun M => ∫ u in (0:ℝ)..1, selfRem γ κ M (mom κ a) u) atTop (𝓝 0) := by
  obtain ⟨G, hG0, hG⟩ := exists_norm_selfRem_le hκ γ a
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := atTop) (a := 0) (b := 1)
    (F := fun M u => selfRem γ κ M (mom κ a) u) (f := fun _ => 0)
    (fun u => G * (Lam0Sq κ 1 u)⁻¹) ?_ ?_ ?_ ?_
  · simpa using h
  · refine (eventually_gt_atTop 0).mono fun M hM => ?_
    rw [uIoc_of_le zero_le_one]
    exact ((continuousOn_selfRem hκ hM a).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · refine (eventually_ge_atTop 1).mono fun M hM => ae_of_all _ fun u hu => ?_
    rw [uIoc_of_le zero_le_one] at hu
    have hu' := Ioc_subset_Icc_self hu
    have h0 := Lam0Sq_pos hκ zero_lt_one hu'
    refine (hG M (by linarith) u hu').trans ?_
    gcongr
    have : 0 ≤ 1 - u := by linarith [hu.2]
    unfold Lam0Sq; gcongr
  · exact (intervalIntegrable_of_continuousOn (continuousOn_inv_Lam0Sq hκ one_pos)).const_mul G
  · filter_upwards [Measure.ae_ne volume (1:ℝ)] with u hu1 hu
    rw [uIoc_of_le zero_le_one] at hu
    refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun M hM =>
      hG M hM u (Ioc_subset_Icc_self hu)) ?_
    simpa using (tendsto_Lam0Sq_inv κ (lt_of_le_of_ne hu.2 hu1)).const_mul G

variable [CompleteSpace A]

/-- The self-energy with both subtractions, at finite regulator. -/
private lemma selfReg_sub (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M)
    (a : E4) :
    selfReg γ κ lam M a - ((1 / (2 * Real.pi) * selfMass κ lam M : ℝ) : ℂ) • 1
        - ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • diracOp γ κ (mom κ a)
      = (1 / (2 * Real.pi) : ℂ) • ((∫ u in (0:ℝ)..1, selfRem γ κ M (mom κ a) u)
        - ∫ u in (0:ℝ)..1, selfRem γ κ lam (mom κ a) u) := by
  have hM0 : 0 < M := hl.trans_le hM
  have i1 := intervalIntegrable_of_continuousOn
    (continuousOn_selfRegBracket (γ := γ) hκ hl hM0 a)
  have c2 : ContinuousOn (fun u => κ * (1 + u) * Real.log (Lam0Sq κ M u / Lam0Sq κ lam u))
      (Icc 0 1) := ContinuousOn.mul (by fun_prop) (continuousOn_log_div hκ hl hM0)
  have i2 : IntervalIntegrable (fun u => ((κ * (1 + u)
      * Real.log (Lam0Sq κ M u / Lam0Sq κ lam u) : ℝ) : ℂ) • (1:A)) volume 0 1 :=
    intervalIntegrable_of_continuousOn
    ((continuous_ofReal.comp_continuousOn c2).smul (continuousOn_const (c := (1:A))))
  have i3 : IntervalIntegrable (fun u => (selfBIntegrand κ lam M u : ℂ)
      • diracOp γ κ (mom κ a)) volume 0 1 := intervalIntegrable_of_continuousOn
    ((continuous_ofReal.comp_continuousOn (continuousOn_selfBIntegrand hκ hl hM0)).smul
      (continuousOn_const (c := diracOp γ κ (mom κ a))))
  have e : ∫ u in (0:ℝ)..1, (selfRem γ κ M (mom κ a) u - selfRem γ κ lam (mom κ a) u)
      = (∫ u in (0:ℝ)..1, selfRegBracket γ κ lam M (mom κ a) u) - (selfMass κ lam M : ℂ) • 1
        - (renormB κ lam M : ℂ) • diracOp γ κ (mom κ a) := by
    rw [← selfB_eq_renormB hκ hl hM0, selfMass, selfB, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_smul_const,
      ← intervalIntegral.integral_smul_const]
    rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_sub (i1.sub i2) i3]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    exact (selfRegBracket_sub hκ hl hM0 (mom κ a) hu).symm
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_of_continuousOn (continuousOn_selfRem hκ hM0 a))
    (intervalIntegrable_of_continuousOn (continuousOn_selfRem hκ hl a)), e, selfReg_eq h hκ hl hM]
  push_cast
  module

private lemma tendsto_selfReg_sub' (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (a : E4) :
    Tendsto (fun M => selfReg γ κ lam M a
        - ((1 / (2 * Real.pi) * selfMass κ lam M : ℝ) : ℂ) • 1
        - ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • diracOp γ κ (mom κ a)) atTop
      (𝓝 ((1 / (2 * Real.pi) : ℂ) • -∫ u in (0:ℝ)..1, selfRem γ κ lam (mom κ a) u)) := by
  have ht := ((tendsto_integral_selfRem hκ γ a).sub_const
    (∫ u in (0:ℝ)..1, selfRem γ κ lam (mom κ a) u)).const_smul (1 / (2 * Real.pi) : ℂ)
  rw [zero_sub] at ht
  exact ht.congr' ((eventually_ge_atTop lam).mono fun M hM => (selfReg_sub h hκ hl hM a).symm)

/-! ## Between two propagators -/

section algebra

omit [CompleteSpace A]

variable {p : Fin 4 → ℂ}

private lemma electronNum_mul_diracOp (h : EuclideanGamma γ) (κ : ℂ) (p : Fin 4 → ℂ) :
    electronNum γ κ p * diracOp γ κ p = -((dot p p + κ ^ 2) • 1) := by
  simp only [electronNum, diracOp, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, h.slash_sq,
    one_mul, mul_one]
  match_scalars
  · linear_combination dot p p * I_sq
  · ring

private lemma diracOp_mul_electronNum (h : EuclideanGamma γ) (κ : ℂ) (p : Fin 4 → ℂ) :
    diracOp γ κ p * electronNum γ κ p = -((dot p p + κ ^ 2) • 1) := by
  rw [← electronNum_mul_diracOp h]
  simp only [electronNum, diracOp, mul_sub, mul_add, sub_mul, add_mul, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one]
  module

/-- The Dirac operator between two propagators: `S (iγ·p + κ) S = -S`. -/
lemma electronProp_mul_diracOp_mul (h : EuclideanGamma γ) {κ : ℂ} (hp : dot p p + κ ^ 2 ≠ 0) :
    electronProp γ κ p * diracOp γ κ p * electronProp γ κ p = -electronProp γ κ p := by
  rw [electronProp, smul_mul_assoc, electronNum_mul_diracOp h]
  simp only [smul_neg, smul_smul, inv_mul_cancel₀ hp, one_smul, neg_mul, one_mul]

private lemma electronProp_mul_self (h : EuclideanGamma γ) {κ : ℂ} (hp : dot p p + κ ^ 2 ≠ 0) :
    electronProp γ κ p * electronProp γ κ p
      = -((dot p p + κ ^ 2)⁻¹ • 1) - (2 * κ * ((dot p p + κ ^ 2)⁻¹) ^ 2) • electronNum γ κ p := by
  have e : electronNum γ κ p * electronNum γ κ p
      = -((dot p p + κ ^ 2) • 1) - (2 * κ) • electronNum γ κ p := by
    rw [← electronNum_mul_diracOp h]
    simp only [electronNum, diracOp, mul_sub, mul_add, sub_mul, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one]
    module
  rw [electronProp, smul_mul_assoc, mul_smul_comm, e]
  match_scalars <;> field_simp

/-- The integrand of (23) is the finite part of the self-energy between two propagators. -/
private lemma selfBracket_eq (h : EuclideanGamma γ) {u z : ℝ} (hp : dot p p + (κ : ℂ) ^ 2 ≠ 0)
    (h0 : Lam0Sq κ lam u ≠ 0) (hz : selfDen κ lam u z p ≠ 0) :
    selfBracket γ κ lam p u z
      = (2 * κ ^ 2 * u * (1 - u ^ 2) * (Lam0Sq κ lam u : ℂ)⁻¹)
          • (electronProp γ κ p * diracOp γ κ p * electronProp γ κ p)
        - (selfDen κ lam u z p)⁻¹ • ((dot p p + κ ^ 2) * (u * (1 - u)) : ℂ)
          • (electronProp γ κ p * selfNum γ κ p u * electronProp γ κ p) := by
  have e : electronProp γ κ p * selfNum γ κ p u * electronProp γ κ p
      = (1 - u : ℂ) • (electronProp γ κ p * diracOp γ κ p * electronProp γ κ p)
        + (κ * (1 + u) : ℂ) • (electronProp γ κ p * electronProp γ κ p) := by
    simp only [selfNum, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
  have h0' : (Lam0Sq κ lam u : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
  rw [e, electronProp_mul_diracOp_mul h hp, electronProp_mul_self h hp, selfBracket, selfRatio,
    electronProp]
  push_cast
  have hd : selfDen κ lam u z p = Lam0Sq κ lam u + (dot p p + κ ^ 2) * (u * (1 - u) * z) := rfl
  generalize selfDen κ lam u z p = D at hz hd ⊢
  generalize (Lam0Sq κ lam u : ℂ) = L at h0' hd ⊢
  generalize dot p p + (κ : ℂ) ^ 2 = Y at hp hd ⊢
  match_scalars
  · field_simp
    rw [hd]; ring
  · field_simp

end algebra

/-- A momentum `mom κ a` with `a ≠ 0` is off the mass shell. -/
lemma dot_mom_ne_zero {a : E4} (ha : a ≠ 0) :
    dot (mom κ a) (mom κ a) + (κ : ℂ) ^ 2 ≠ 0 := by
  refine ne_zero_of_re_pos ?_
  have := norm_pos_iff.2 ha
  rw [dot_mom]
  have e : (((‖a‖ ^ 2 : ℝ) : ℂ) + 2 * I * κ * a 3).re = ‖a‖ ^ 2 := by simp [-ofReal_pow]
  rw [e]; positivity

/-- **The Ward identity** at finite momentum transfer and finite regulator: the difference of the
self-energies at `p' = mom κ a` and `p'' = mom κ b` is `i (p' - p'')_μ` times the vertex. It shows
that the signs and the factors in front of the two loops fit together. -/
theorem selfReg_sub_eq_vertexReg (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M)
    (a b : E4) :
    selfReg γ κ lam M a - selfReg γ κ lam M b
      = I • ∑ μ, ((a μ - b μ : ℝ) : ℂ) • vertexReg γ κ lam M a b μ := by
  have hv : ∀ μ, Integrable fun l : E4 =>
      ((a μ - b μ : ℝ) : ℂ) • vertexIntegrand γ κ lam M a b μ l :=
    fun μ => (integrable_vertexIntegrand γ hκ hl hM a b μ).smul ((a μ - b μ : ℝ) : ℂ)
  have key : ∀ᵐ l : E4, selfIntegrand γ κ lam M a l - selfIntegrand γ κ lam M b l
      = I • ∑ μ, ((a μ - b μ : ℝ) : ℂ) • vertexIntegrand γ κ lam M a b μ l := by
    filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume b] with l ha hb
    have hp := dot_mom_ne_zero (κ := κ) (sub_ne_zero.2 ha.symm)
    have hq := dot_mom_ne_zero (κ := κ) (sub_ne_zero.2 hb.symm)
    set p := mom κ (a - l)
    set q := mom κ (b - l)
    have e1 : diracOp γ κ p - diracOp γ κ q = I • ∑ μ, ((a μ - b μ : ℝ) : ℂ) • γ μ := by
      have : p - q = fun μ => ((a μ - b μ : ℝ) : ℂ) := by
        funext i; simp only [p, q, mom, Pi.sub_apply, PiLp.sub_apply]; push_cast; ring
      rw [diracOp, diracOp, add_sub_add_right_eq_sub, ← smul_sub, ← slash_sub, this, slash]
    have e2 : electronProp γ κ p - electronProp γ κ q
        = electronProp γ κ p * (diracOp γ κ p - diracOp γ κ q) * electronProp γ κ q := by
      have h1 : electronProp γ κ p * diracOp γ κ p = -1 := by
        rw [electronProp, smul_mul_assoc, electronNum_mul_diracOp h, smul_neg, smul_smul,
          inv_mul_cancel₀ hp, one_smul]
      have h2 : diracOp γ κ q * electronProp γ κ q = -1 := by
        rw [electronProp, mul_smul_comm, diracOp_mul_electronNum h, smul_neg, smul_smul,
          inv_mul_cancel₀ hq, one_smul]
      rw [mul_sub, sub_mul, h1, mul_assoc _ (diracOp γ κ q), h2]
      noncomm_ring
    have e3 : ∀ ν, γ ν * electronProp γ κ p * γ ν - γ ν * electronProp γ κ q * γ ν
        = I • ∑ μ, ((a μ - b μ : ℝ) : ℂ)
          • (γ ν * electronProp γ κ p * γ μ * electronProp γ κ q * γ ν) := fun ν => by
      rw [← sub_mul, ← mul_sub, e2, e1]
      simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    simp only [selfIntegrand, vertexIntegrand]
    rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun ν _ => e3 ν,
      ← Finset.smul_sum, Finset.sum_comm, smul_comm]
    congr 1
    simp only [Finset.smul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => smul_comm _ _ _
  rw [selfReg, selfReg, ← smul_sub, ← integral_sub (integrable_selfIntegrand γ κ hl hM a)
    (integrable_selfIntegrand γ κ hl hM b), integral_congr_ae key, integral_smul,
    integral_finsetSum _ fun μ _ => hv μ, smul_comm]
  simp only [integral_smul, vertexReg, Finset.smul_sum]
  exact Finset.sum_congr rfl fun μ _ => by module

private lemma integral_selfBracket (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) {a : E4}
    (ha : a ≠ 0) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ∫ z in (0:ℝ)..1, selfBracket γ κ lam (mom κ a) u z
      = -(electronProp γ κ (mom κ a) * selfRem γ κ lam (mom κ a) u * electronProp γ κ (mom κ a)) := by
  set p := mom κ a
  have hp : dot p p + (κ : ℂ) ^ 2 ≠ 0 := dot_mom_ne_zero ha
  have p0 := Lam0Sq_pos hκ hl hu
  have h1 : 0 < (selfLamSq κ lam u p).re := re_selfLamSq_pos hκ hl hu a
  have hd : ∀ z : ℝ, selfDen κ lam u z p
      = Lam0Sq κ lam u + (selfLamSq κ lam u p - Lam0Sq κ lam u) * z := fun z => by
    rw [selfDen, selfLamSq]; ring
  have hpos : ∀ z ∈ uIcc (0:ℝ) 1, selfDen κ lam u z p ≠ 0 := fun z hz => by
    rw [uIcc_of_le zero_le_one] at hz
    refine ne_zero_of_re_pos ?_
    have e : (selfDen κ lam u z p).re
        = (1 - z) * Lam0Sq κ lam u + z * (selfLamSq κ lam u p).re := by
      rw [hd]; simp; ring
    rw [e]
    have := Lam0Sq_le_re_selfLamSq (κ := κ) (lam := lam) hu a
    nlinarith [mul_nonneg hz.1 (sub_nonneg.2 this)]
  have hc : ContinuousOn (fun z : ℝ => (selfDen κ lam u z p)⁻¹) (uIcc 0 1) :=
    ContinuousOn.inv₀ (by unfold selfDen; fun_prop) hpos
  have hlog := integral_segment_inv (x := (Lam0Sq κ lam u : ℂ)) (by simpa using p0) h1
  simp only [← hd] at hlog
  have hi : IntervalIntegrable (fun z : ℝ => (selfDen κ lam u z p)⁻¹
      • ((dot p p + κ ^ 2) * (u * (1 - u)) : ℂ)
        • (electronProp γ κ p * selfNum γ κ p u * electronProp γ κ p)) volume 0 1 :=
    (hc.smul continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_congr fun z hz => selfBracket_eq h hp p0.ne' (hpos z hz),
    intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_smul_const, selfRem, ← hlog,
    selfLamSq, add_sub_cancel_left]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sub_zero, one_smul]
  module

/-- The correction (23) is the finite part of the self-energy between two propagators. -/
private lemma selfBar_eq (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) {a : E4} (ha : a ≠ 0) :
    selfBar γ κ lam (mom κ a) = electronProp γ κ (mom κ a)
      * (-∫ u in (0:ℝ)..1, selfRem γ κ lam (mom κ a) u) * electronProp γ κ (mom κ a) := by
  have hi := (intervalIntegrable_of_continuousOn (continuousOn_selfRem (γ := γ) hκ hl a)).1
  rw [selfBar, intervalIntegral.integral_congr (g := fun u => -(electronProp γ κ (mom κ a)
    * selfRem γ κ lam (mom κ a) u * electronProp γ κ (mom κ a))) fun u hu => ?_]
  · rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_mul_const_of_integrable (hi.const_mul _),
      integral_const_mul_of_integrable hi, mul_neg, neg_mul]
  · rw [uIcc_of_le zero_le_one] at hu
    exact integral_selfBracket h hκ hl ha hu

/-- **Karplus–Kroll (22) between two propagators.** The self-energy with the mass shift and the term
`B (iγ·p + κ)` subtracted gives the correction `S̄` of (23), times `1/2π`. The momentum
`p = mom κ a` is off shell for `a ≠ 0`. -/
theorem tendsto_electronProp_selfReg (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) {a : E4}
    (ha : a ≠ 0) :
    Tendsto (fun M => electronProp γ κ (mom κ a) * (selfReg γ κ lam M a
        - ((1 / (2 * Real.pi) * selfMass κ lam M : ℝ) : ℂ) • 1
        - ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • diracOp γ κ (mom κ a))
        * electronProp γ κ (mom κ a)) atTop
      (𝓝 ((1 / (2 * Real.pi) : ℂ) • selfBar γ κ lam (mom κ a))) := by
  rw [selfBar_eq h hκ hl ha, ← smul_mul_assoc, ← mul_smul_comm]
  exact ((tendsto_selfReg_sub' h hκ hl a).const_mul _).mul_const _

/-- **Karplus–Kroll (22).** The self-energy minus the shift of the mass and `B (iγ·p + κ)`, all with
the regulator `M`, converges for `M → ∞`. The limit has the factor `(iγ·p + κ)²`. -/
theorem tendsto_selfReg_sub (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) {a : E4}
    (ha : a ≠ 0) :
    Tendsto (fun M => selfReg γ κ lam M a
        - ((1 / (2 * Real.pi) * selfMass κ lam M : ℝ) : ℂ) • 1
        - ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • diracOp γ κ (mom κ a)) atTop
      (𝓝 ((1 / (2 * Real.pi) : ℂ)
        • (diracOp γ κ (mom κ a) * selfBar γ κ lam (mom κ a) * diracOp γ κ (mom κ a)))) := by
  have hp := dot_mom_ne_zero (κ := κ) ha
  have e1 : diracOp γ κ (mom κ a) * electronProp γ κ (mom κ a) = -1 := by
    rw [electronProp, mul_smul_comm, diracOp_mul_electronNum h, smul_neg, smul_smul,
      inv_mul_cancel₀ hp, one_smul]
  have e2 : electronProp γ κ (mom κ a) * diracOp γ κ (mom κ a) = -1 := by
    rw [electronProp, smul_mul_assoc, electronNum_mul_diracOp h, smul_neg, smul_smul,
      inv_mul_cancel₀ hp, one_smul]
  have e3 : ∀ X : A, diracOp γ κ (mom κ a) * (electronProp γ κ (mom κ a) * X
      * electronProp γ κ (mom κ a)) * diracOp γ κ (mom κ a) = X := fun X => by
    rw [← mul_assoc, ← mul_assoc, e1, mul_assoc, e2]; simp
  rw [selfBar_eq h hκ hl ha, e3]
  exact tendsto_selfReg_sub' h hκ hl a

/-- **Karplus–Kroll (23).** The second-order correction to the electron propagator is `S Σ S` with
the shift of the mass subtracted. For `M → ∞` it differs from `-(B/2π) S` by the finite correction
`S̄/2π`. A factor `α` is taken out. -/
theorem tendsto_correctedProp (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) {a : E4}
    (ha : a ≠ 0) :
    Tendsto (fun M => electronProp γ κ (mom κ a) * (selfReg γ κ lam M a
        - ((1 / (2 * Real.pi) * selfMass κ lam M : ℝ) : ℂ) • 1) * electronProp γ κ (mom κ a)
        - -((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • electronProp γ κ (mom κ a)) atTop
      (𝓝 ((1 / (2 * Real.pi) : ℂ) • selfBar γ κ lam (mom κ a))) := by
  refine (tendsto_electronProp_selfReg h hκ hl ha).congr fun M => ?_
  rw [mul_sub _ _ (((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • diracOp γ κ (mom κ a)), sub_mul,
    mul_smul_comm, smul_mul_assoc, electronProp_mul_diracOp_mul h (dot_mom_ne_zero ha)]
  module

end KarplusKroll
