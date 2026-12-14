/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.SelfEnergyLoop
public import KarplusKroll.Vertex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The electron self-energy from the Feynman rules

The second-order correction to the electron propagator, Karplus–Kroll (15), is `S Σ S` with the
electron propagator `S` and a self-energy `Σ`. We write `Σ` with the same rules, the same
Pauli–Villars regulator `M` and the same prefactor `-1/4π³` as the vertex in `KarplusKroll.Vertex`.

## Main statements

* `KarplusKroll.integrable_selfIntegrand`: the regularized loop integral converges absolutely.
* `KarplusKroll.selfReg_eq`: it equals an integral over one Feynman parameter. This is (16), (17)
  with a regulator, so that no surface term appears when the loop momentum is shifted.
* `KarplusKroll.selfReg_mul_spinor`: for an electron at rest the self-energy is the shift of the
  mass, the first term of (22).
-/

public section

open Complex MeasureTheory Set

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A}

/-! ## Definitions -/

/-- The regularized integrand of (15), with loop momentum `l` and electron momentum `p - l`, where
`p = mom κ a`. -/
@[expose] noncomputable def selfIntegrand (γ : Fin 4 → A) (κ lam M : ℝ) (a l : E4) : A :=
  photonReg lam M l • ∑ ν, γ ν * electronProp γ κ (mom κ (a - l)) * γ ν

/-- The regularized self-energy `Σ` for the momentum `p = mom κ a`, without the factor `α`. The
prefactor is the one of the vertex, `KarplusKroll.vertexReg`. -/
@[expose] noncomputable def selfReg (γ : Fin 4 → A) (κ lam M : ℝ) (a : E4) : A :=
  (-(1 / (4 * Real.pi ^ 3)) : ℂ) • ∫ l, selfIntegrand γ κ lam M a l

/-- The matrix `iγ·p + κ` of the Dirac equation. -/
@[expose] noncomputable def diracOp (γ : Fin 4 → A) (κ : ℂ) (p : Fin 4 → ℂ) : A :=
  I • slash γ p + κ • 1

/-- The numerator `(iγ·p + κ)(1-u) + κ(1+u)` in (17). -/
@[expose] noncomputable def selfNum (γ : Fin 4 → A) (κ : ℝ) (p : Fin 4 → ℂ) (u : ℝ) : A :=
  (1 - u : ℂ) • diracOp γ κ p + (κ * (1 + u) : ℂ) • 1

/-- Karplus–Kroll (18a), the square `Λ²`. -/
@[expose] noncomputable def selfLamSq (κ lam u : ℝ) (p : Fin 4 → ℂ) : ℂ :=
  Lam0Sq κ lam u + (dot p p + κ ^ 2) * (u * (1 - u))

/-- The integrand over the Feynman parameter. -/
@[expose] noncomputable def selfRegBracket (γ : Fin 4 → A) (κ lam M : ℝ) (p : Fin 4 → ℂ) (u : ℝ) :
    A :=
  (log (selfLamSq κ M u p) - log (selfLamSq κ lam u p)) • selfNum γ κ p u

variable {κ lam M : ℝ}

/-! ## The denominators -/

/-- `Λ²` as a function of the square `s` of the photon mass. -/
private noncomputable def lamT (κ : ℝ) (a : E4) (s u : ℝ) : ℂ :=
  κ ^ 2 * u ^ 2 + s * (1 - u) + (dot (mom κ a) (mom κ a) + κ ^ 2) * (u * (1 - u))

private lemma lamT_sq (κ lam : ℝ) (a : E4) (u : ℝ) :
    lamT κ a (lam ^ 2) u = selfLamSq κ lam u (mom κ a) := by
  simp [lamT, selfLamSq, Lam0Sq]

private lemma re_lamT (κ : ℝ) (a : E4) (s u : ℝ) :
    (lamT κ a s u).re = κ ^ 2 * u ^ 2 + s * (1 - u) + ‖a‖ ^ 2 * (u * (1 - u)) := by
  have e : lamT κ a s u = ((κ ^ 2 * u ^ 2 + s * (1 - u) + ‖a‖ ^ 2 * (u * (1 - u)) : ℝ) : ℂ)
      + ((2 * κ * a 3 * (u * (1 - u)) : ℝ) : ℂ) * I := by
    rw [lamT, dot_mom]; push_cast; ring
  rw [e, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

private lemma re_lamT_pos (hκ : 0 < κ) {s u : ℝ} (hs : 0 < s) (hu : u ∈ Icc (0:ℝ) 1) (a : E4) :
    0 < (lamT κ a s u).re := by
  have h1 : 0 ≤ 1 - u := by linarith [hu.2]
  have h2 := Lam0Sq_pos hκ (Real.sqrt_pos.2 hs) hu
  rw [Lam0Sq, Real.sq_sqrt hs.le] at h2
  have h3 : 0 ≤ ‖a‖ ^ 2 * (u * (1 - u)) := mul_nonneg (sq_nonneg _) (mul_nonneg hu.1 h1)
  rw [re_lamT]; linarith

/-- The real part of `Λ²` is at least `Λ₀²`. -/
lemma Lam0Sq_le_re_selfLamSq {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (a : E4) :
    Lam0Sq κ lam u ≤ (selfLamSq κ lam u (mom κ a)).re := by
  have h1 : 0 ≤ 1 - u := by linarith [hu.2]
  rw [← lamT_sq, re_lamT, Lam0Sq]
  linarith [mul_nonneg (sq_nonneg ‖a‖) (mul_nonneg hu.1 h1)]

lemma re_selfLamSq_pos (hκ : 0 < κ) (hl : 0 < lam) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (a : E4) :
    0 < (selfLamSq κ lam u (mom κ a)).re :=
  (Lam0Sq_pos hκ hl hu).trans_le (Lam0Sq_le_re_selfLamSq hu a)

/-- The denominator of the electron. -/
private noncomputable def den₁ (κ : ℝ) (a l : E4) : ℂ :=
  dot (mom κ (a - l)) (mom κ (a - l)) + κ ^ 2

private lemma continuous_den₁ (κ : ℝ) (a : E4) : Continuous (den₁ κ a) :=
  ((continuous_dot_mom κ).comp (continuous_const.sub continuous_id)).add continuous_const

private lemma re_den₁ (κ : ℝ) (a l : E4) : (den₁ κ a l).re = ‖l - a‖ ^ 2 := by
  rw [den₁, dot_mom, norm_sub_rev]; simp [-ofReal_pow]

private lemma combined_shift (κ : ℝ) (a x : E4) (s u : ℝ) :
    u * den₁ κ a (x + u • a) + (1 - u) * (‖x + u • a‖ ^ 2 + s : ℝ)
      = dot (mom (-(u * κ)) x) (mom (-(u * κ)) x) + lamT κ a s u := by
  rw [den₁, lamT, EuclideanSpace.norm_sq_eq]
  simp only [dot, mom, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ite_false, ite_true, add_zero]
  push_cast
  ring

private lemma mom_sub_shift (κ : ℝ) (a x : E4) (u : ℝ) :
    mom κ (a - (x + u • a)) = (1 - u : ℂ) • mom κ a - mom (-(u * κ)) x := by
  funext i
  simp only [mom, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-! ## The numerator -/

/-- The numerator of the self-energy for the electron momentum `q`. -/
private noncomputable def num₁ (γ : Fin 4 → A) (κ : ℂ) (q : Fin 4 → ℂ) : A :=
  ∑ ν, γ ν * electronNum γ κ q * γ ν

private lemma num₁_eq (h : EuclideanGamma γ) (κ : ℂ) (q : Fin 4 → ℂ) :
    num₁ γ κ q = (-2 * I) • slash γ q - (4 * κ) • 1 := by
  have e : ∀ ν, γ ν * electronNum γ κ q * γ ν
      = I • (γ ν * slash γ q * γ ν) - κ • (γ ν * γ ν) := fun ν => by
    simp only [electronNum, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
  rw [num₁, Finset.sum_congr rfl fun ν _ => e ν, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.smul_sum, h.contract1, h.contract0]
  module

private lemma num₁_shift (h : EuclideanGamma γ) (a x : E4) (u : ℝ) :
    num₁ γ κ (mom κ (a - (x + u • a)))
      = (-2:ℂ) • selfNum γ κ (mom κ a) u + ∑ i, mom (-(u * κ)) x i • ((2 * I) • γ i) := by
  have e : slash γ ((1 - u : ℂ) • mom κ a - mom (-(u * κ)) x)
      = (1 - u : ℂ) • slash γ (mom κ a) - slash γ (mom (-(u * κ)) x) := by
    have := slash_lin (γ := γ) (1 - u : ℂ) (-1) (mom κ a) (mom (-(u * κ)) x)
    rw [neg_one_smul, ← sub_eq_add_neg] at this
    rw [this]; module
  have e2 : ∑ i, mom (-(u * κ)) x i • ((2 * I) • γ i) = (2 * I) • slash γ (mom (-(u * κ)) x) := by
    rw [slash, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [mom_sub_shift, num₁_eq h, e, e2, selfNum, diracOp]
  module

private lemma norm_num₁_le (γ : Fin 4 → A) (κ : ℝ) (a : E4) :
    ∃ C, ∀ l : E4, ‖num₁ γ κ (mom κ (a - l))‖ ≤ C * (1 + ‖l‖) := by
  obtain ⟨C, hC, h⟩ := norm_electronNum_le γ κ a
  refine ⟨∑ ν, ‖γ ν‖ * C * ‖γ ν‖, fun l => ?_⟩
  rw [num₁, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun ν _ => ?_
  calc _ ≤ ‖γ ν‖ * ‖electronNum γ κ (mom κ (a - l))‖ * ‖γ ν‖ := norm_mul₃_le
    _ ≤ ‖γ ν‖ * (C * (1 + ‖l‖)) * ‖γ ν‖ := by gcongr; exact h l
    _ = _ := by ring

private lemma continuous_num₁ (γ : Fin 4 → A) (κ : ℝ) (a : E4) :
    Continuous fun l : E4 => num₁ γ κ (mom κ (a - l)) := by
  have h := continuous_mom κ
  simp only [num₁, electronNum, slash]
  fun_prop

private lemma selfIntegrand_eq (γ : Fin 4 → A) (κ lam M : ℝ) (a l : E4) :
    selfIntegrand γ κ lam M a l
      = ((den₁ κ a l)⁻¹ * ((‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹ : ℝ))
        • num₁ γ κ (mom κ (a - l)) := by
  simp only [selfIntegrand, electronProp, photonReg, num₁, den₁, smul_mul_assoc, mul_smul_comm,
    ← Finset.smul_sum, smul_smul]
  rw [mul_comm]

variable [CompleteSpace A]

/-! ## The loop integral -/

/-- The regularized loop integral of the self-energy converges absolutely. -/
theorem integrable_selfIntegrand (γ : Fin 4 → A) (κ : ℝ) (hl : 0 < lam) (hM : lam ≤ M) (a : E4) :
    Integrable (selfIntegrand γ κ lam M a) := by
  obtain ⟨C, hC⟩ := norm_num₁_le γ κ a
  exact (integrable_selfLoop hl hM (continuous_den₁ κ a) (re_den₁ κ a) (continuous_num₁ γ κ a)
    hC).congr (ae_of_all _ fun l => (selfIntegrand_eq γ κ lam M a l).symm)

/-- The loop integral at fixed parameters `w = (s, u)`. -/
private lemma integral_self_fixed (h : EuclideanGamma γ) (hl : 0 < lam) (a : E4)
    {w : ℝ × ℝ} (hw : w ∈ selfBox lam M) :
    ∫ l : E4, selfKernel (den₁ κ a l) (‖l‖ ^ 2) w • num₁ γ κ (mom κ (a - l))
      = (-(2 * Real.pi ^ 2) : ℂ) • ((1 - w.2 : ℂ) * (lamT κ a w.1 w.2)⁻¹)
        • selfNum γ κ (mom κ a) w.2 := by
  obtain ⟨s, u⟩ := w
  obtain ⟨hs, hu⟩ := hw
  simp only at hs hu
  rcases hu.2.eq_or_lt with rfl | hu1
  · simp [selfKernel]
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  have hu1' : 0 < 1 - u := by linarith
  have hre : (-(u * κ)) ^ 2 < (lamT κ a s u).re := by
    rw [re_lamT]
    have := mul_nonneg (sq_nonneg ‖a‖) (mul_nonneg hu.1 hu1'.le)
    nlinarith [mul_pos hs0 hu1']
  have hD : lamT κ a s u ≠ 0 := ne_zero_of_re_pos (by nlinarith [sq_nonneg (-(u * κ))])
  rw [← integral_add_right_eq_self _ (u • a)]
  simp only [selfKernel, combined_shift, num₁_shift h, mul_smul (2 * (1 - u : ℂ))]
  rw [integral_smul, integral_inv_dot_mom_pow_three_smul_linear hre]
  simp only [smul_smul]
  congr 1
  field_simp

private lemma hasDerivAt_lamT (a : E4) (s u : ℝ) :
    HasDerivAt (fun s : ℝ => lamT κ a s u) (1 - u) s := by
  have h : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
  unfold lamT
  exact (((h.mul_const _).const_add _).add_const _).congr_deriv (by ring)

omit [CompleteSpace A] in
private lemma continuousOn_res (hκ : 0 < κ) (hl : 0 < lam) (a : E4) :
    ContinuousOn (fun w : ℝ × ℝ => ((1 - w.2 : ℂ) * (lamT κ a w.1 w.2)⁻¹)
      • selfNum γ κ (mom κ a) w.2) (selfBox lam M) := by
  refine ContinuousOn.smul (ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀
    (by unfold lamT; fun_prop) fun w hw => ?_)) (by unfold selfNum; fun_prop)
  exact ne_zero_of_re_pos (re_lamT_pos hκ (lt_of_lt_of_le (by positivity) hw.1.1) hw.2 a)

/-- The integral over the photon mass gives the logarithm. -/
private lemma integral_res (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M) (a : E4) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) :
    ∫ s in Icc (lam ^ 2) (M ^ 2), ((1 - u : ℂ) * (lamT κ a s u)⁻¹) • selfNum γ κ (mom κ a) u
      = selfRegBracket γ κ lam M (mom κ a) u := by
  have hle : lam ^ 2 ≤ M ^ 2 := by gcongr
  have hpos : ∀ s ∈ uIcc (lam ^ 2) (M ^ 2), 0 < (lamT κ a s u).re := fun s hs => by
    rw [uIcc_of_le hle] at hs
    exact re_lamT_pos hκ (lt_of_lt_of_le (by positivity) hs.1) hu a
  rw [integral_smul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => log (lamT κ a s u))]
  · simp only [lamT_sq, selfRegBracket]
  · intro s hs
    exact ((hasDerivAt_lamT (κ := κ) a s u).clog_real (Or.inl (hpos s hs))).congr_deriv
      (div_eq_mul_inv _ _)
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
      (ContinuousOn.inv₀ (by unfold lamT; fun_prop) fun s hs => ne_zero_of_re_pos (hpos s hs)))

/-- **The self-energy after the loop integration**, regularized. The external momentum
`p = mom κ a` need not be on shell. -/
theorem selfReg_eq (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M) (a : E4) :
    selfReg γ κ lam M a
      = (1 / (2 * Real.pi) : ℂ) • ∫ u in (0:ℝ)..1, selfRegBracket γ κ lam M (mom κ a) u := by
  obtain ⟨C, hC⟩ := norm_num₁_le γ κ a
  have hi : IntegrableOn (fun w : ℝ × ℝ => ((1 - w.2 : ℂ) * (lamT κ a w.1 w.2)⁻¹)
      • selfNum γ κ (mom κ a) w.2) (selfBox lam M) :=
    (continuousOn_res hκ hl a).integrableOn_compact (isCompact_selfBox lam M)
  have e : ∫ w in selfBox lam M, ((1 - w.2 : ℂ) * (lamT κ a w.1 w.2)⁻¹) • selfNum γ κ (mom κ a) w.2
      = ∫ u in (0:ℝ)..1, selfRegBracket γ κ lam M (mom κ a) u := by
    rw [IntegrableOn, selfBox, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
    rw [selfBox, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun u hu => integral_res hκ hl hM a hu
  rw [selfReg]
  simp only [selfIntegrand_eq]
  rw [integral_selfLoop_eq hl hM (continuous_den₁ κ a) (re_den₁ κ a) (continuous_num₁ γ κ a) hC,
    setIntegral_congr_fun (measurableSet_selfBox lam M)
      fun w hw => integral_self_fixed h hl a hw, integral_smul, e, smul_smul]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp; norm_num

omit [CompleteSpace A] in
/-- The integrand over the Feynman parameter is continuous. -/
lemma continuousOn_selfRegBracket (hκ : 0 < κ) (hl : 0 < lam) (hM : 0 < M) (a : E4) :
    ContinuousOn (selfRegBracket γ κ lam M (mom κ a)) (Icc 0 1) := by
  have h : ∀ m, 0 < m → ContinuousOn (fun u => log (selfLamSq κ m u (mom κ a))) (Icc 0 1) :=
    fun m hm => ContinuousOn.clog (by unfold selfLamSq Lam0Sq; fun_prop)
      fun u hu => Or.inl (re_selfLamSq_pos hκ hm hu a)
  unfold selfRegBracket
  exact ((h M hM).sub (h lam hl)).smul (by unfold selfNum; fun_prop)

/-! ## The shift of the mass -/

/-- The shift `δm` of the mass, the first term of (22), without the factor `α/2π`. -/
@[expose] noncomputable def selfMass (κ lam M : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, κ * (1 + u) * Real.log (Lam0Sq κ M u / Lam0Sq κ lam u)

/-- On solutions of the Dirac equation for the electron at rest the self-energy is the number
`δm`. So the mass is not shifted if `δm` is subtracted. -/
theorem selfReg_mul_spinor (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M)
    {ψ : A} (hψ : diracOp γ κ (mom κ 0) * ψ = 0) :
    selfReg γ κ lam M 0 * ψ = ((1 / (2 * Real.pi) * selfMass κ lam M : ℝ) : ℂ) • ψ := by
  have hi : IntervalIntegrable (selfRegBracket γ κ lam M (mom κ 0)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]; exact continuousOn_selfRegBracket hκ hl (hl.trans_le hM) 0)
  have e : ∀ u ∈ uIcc (0:ℝ) 1, selfRegBracket γ κ lam M (mom κ 0) u * ψ
      = ((κ * (1 + u) * Real.log (Lam0Sq κ M u / Lam0Sq κ lam u) : ℝ) : ℂ) • ψ := fun u hu => by
    rw [uIcc_of_le zero_le_one] at hu
    have p0 := Lam0Sq_pos hκ hl hu
    have pM := Lam0Sq_pos hκ (hl.trans_le hM) hu
    rw [selfRegBracket, selfLamSq, selfLamSq, dot_mom_zero, zero_mul, add_zero, add_zero, selfNum,
      smul_mul_assoc, add_mul, smul_mul_assoc, hψ, smul_zero, zero_add, smul_mul_assoc, one_mul,
      smul_smul, Real.log_div pM.ne' p0.ne']
    push_cast
    rw [ofReal_log pM.le, ofReal_log p0.le]
    congr 1; ring
  have e2 : (∫ u in (0:ℝ)..1, selfRegBracket γ κ lam M (mom κ 0) u) * ψ
      = ∫ u in (0:ℝ)..1, selfRegBracket γ κ lam M (mom κ 0) u * ψ := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact (integral_mul_const_of_integrable hi.1).symm
  rw [selfReg_eq h hκ hl hM, smul_mul_assoc, e2, intervalIntegral.integral_congr e,
    intervalIntegral.integral_smul_const,
    intervalIntegral.integral_ofReal, smul_smul, selfMass]
  push_cast; rfl

end KarplusKroll
