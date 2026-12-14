/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.FeynmanFubini
import KarplusKroll.LoopShift
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral

/-!
# The one-loop vertex from the Feynman rules

The second-order vertex Karplus–Kroll (27) is written with the electron propagator
`(iγ·p - κ)/(p² + κ²)`, the vertices `γ_ν`, and a photon propagator with a Pauli–Villars regulator
`M`. The loop momentum is Euclidean, `d⁴k = i d⁴l`. The external momenta are `mom κ a` and
`mom κ b` with `a, b` in `ℝ⁴`; they are in general off shell, and they may be equal.

## Main statements

* `KarplusKroll.integrable_vertexIntegrand`: the regularized loop integral converges absolutely.
* `KarplusKroll.vertexReg_eq`: it equals a two-dimensional integral over Feynman parameters, with
  the numerator (31) in which the sign of the off-shell term is the corrected one.
-/

public section

open Complex MeasureTheory Set

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-! ## Feynman rules -/

/-- The numerator `iγ·p - κ` of the electron propagator. -/
@[expose] noncomputable def electronNum (γ : Fin 4 → A) (κ : ℂ) (p : Fin 4 → ℂ) : A :=
  I • slash γ p - κ • 1

/-- The electron propagator `(iγ·p - κ)/(p² + κ²)`. -/
@[expose] noncomputable def electronProp (γ : Fin 4 → A) (κ : ℂ) (p : Fin 4 → ℂ) : A :=
  (dot p p + κ ^ 2)⁻¹ • electronNum γ κ p

/-- The photon propagator with Pauli–Villars regulator, `1/(l² + λ²) - 1/(l² + M²)`. -/
@[expose] noncomputable def photonReg (lam M : ℝ) (l : E4) : ℂ :=
  ((‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹ : ℝ)

/-- The regularized integrand of (27), with loop momentum `l` and electron momenta `p' - l`,
`p'' - l`, where `p' = mom κ a` and `p'' = mom κ b`. -/
@[expose] noncomputable def vertexIntegrand (γ : Fin 4 → A) (κ lam M : ℝ) (a b : E4) (μ : Fin 4)
    (l : E4) : A :=
  photonReg lam M l • ∑ ν, γ ν * electronProp γ κ (mom κ (a - l)) * γ μ
    * electronProp γ κ (mom κ (b - l)) * γ ν

/-- The regularized vertex (27), without the factor `α`. The prefactor `i/4π³` of (27) and
`d⁴k = i d⁴l` give `-1/4π³`. -/
@[expose] noncomputable def vertexReg (γ : Fin 4 → A) (κ lam M : ℝ) (a b : E4) (μ : Fin 4) : A :=
  (-(1 / (4 * Real.pi ^ 3)) : ℂ) • ∫ l, vertexIntegrand γ κ lam M a b μ l

/-- The integrand over the Feynman parameters: (28) after the loop integration, regularized. -/
@[expose] noncomputable def regBracket (γ : Fin 4 → A) (κ lam M : ℝ) (a b : E4) (μ : Fin 4)
    (u v : ℝ) : A :=
  ((LamSq κ lam u v (mom κ a) (mom κ b))⁻¹ - (LamSq κ M u v (mom κ a) (mom κ b))⁻¹)
      • (K31 γ (-1) κ u v (mom κ a) (mom κ b) μ + (2 * κ ^ 2 * (1 - u - u ^ 2 / 2) : ℂ) • γ μ)
    - (log (LamSq κ M u v (mom κ a) (mom κ b)) - log (LamSq κ lam u v (mom κ a) (mom κ b))) • γ μ

/-! ## The numerator -/

variable {γ : Fin 4 → A}

/-- The contraction `y ↦ ∑ ν, γ_ν y γ_ν`. -/
private noncomputable def sandwich (γ : Fin 4 → A) : A →ₗ[ℂ] A :=
  ∑ ν, LinearMap.mulLeftRight ℂ (γ ν, γ ν)

private lemma sandwich_apply (y : A) : sandwich γ y = ∑ ν, γ ν * y * γ ν := by
  simp [sandwich, LinearMap.sum_apply]

/-- The numerator of the vertex for electron momenta `p` and `q`. -/
private noncomputable def vertexNum (γ : Fin 4 → A) (κ : ℂ) (p q : Fin 4 → ℂ) (μ : Fin 4) : A :=
  sandwich γ (electronNum γ κ p * γ μ * electronNum γ κ q)

/-- The coefficient of the component `z_i` of the shifted loop momentum. -/
private noncomputable def linCoeff (γ : Fin 4 → A) (κ : ℂ) (p q : Fin 4 → ℂ) (μ i : Fin 4) : A :=
  -(I • sandwich γ (γ i * γ μ * electronNum γ κ q + electronNum γ κ p * γ μ * γ i))

private lemma vertexNum_sub (κ : ℂ) (p q z : Fin 4 → ℂ) (μ : Fin 4) :
    vertexNum γ κ (p - z) (q - z) μ = vertexNum γ κ p q μ + ∑ i, z i • linCoeff γ κ p q μ i
      + ∑ i, ∑ j, (z i * z j) • -sandwich γ (γ i * γ μ * γ j) := by
  have e : ∀ p, electronNum γ κ (p - z) = electronNum γ κ p - I • slash γ z := fun p => by
    simp only [electronNum, slash_sub]; module
  have h1 : ∑ i, z i • linCoeff γ κ p q μ i = -(I • sandwich γ
      (slash γ z * γ μ * electronNum γ κ q + electronNum γ κ p * γ μ * slash γ z)) := by
    simp only [linCoeff, slash, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, map_sum,
      Finset.smul_sum, ← Finset.sum_neg_distrib, smul_mul_assoc, mul_smul_comm, ← smul_add,
      map_smul, smul_neg]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_comm]
  have h2 : ∑ i, ∑ j, (z i * z j) • -sandwich γ (γ i * γ μ * γ j)
      = -sandwich γ (slash γ z * γ μ * slash γ z) := by
    simp only [slash, Finset.sum_mul, Finset.mul_sum, map_sum, ← Finset.sum_neg_distrib,
      smul_mul_assoc, mul_smul_comm, map_smul, smul_neg, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [mul_smul, smul_comm]
  have h3 : electronNum γ κ (p - z) * γ μ * electronNum γ κ (q - z)
      = electronNum γ κ p * γ μ * electronNum γ κ q
        - I • (slash γ z * γ μ * electronNum γ κ q + electronNum γ κ p * γ μ * slash γ z)
        - slash γ z * γ μ * slash γ z := by
    rw [e, e]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    match_scalars <;> simp [← sq]
  rw [vertexNum, h3, map_sub, map_sub, map_smul, h1, h2, vertexNum]
  module

private lemma sum_quadCoeff (h : EuclideanGamma γ) (μ : Fin 4) :
    ∑ i, -sandwich γ (γ i * γ μ * γ i) = (-4:ℂ) • γ μ := by
  have c : ∑ i, γ i * γ μ * γ i = (-2:ℂ) • γ μ := by
    have := h.contract1 (Pi.single μ 1)
    rwa [← gamma_eq_slash] at this
  rw [Finset.sum_neg_distrib, ← map_sum, c, map_smul, sandwich_apply, c]
  module

/-! ## Completing the square -/

variable {κ lam M : ℝ}

/-- `Λ'²` as a function of the square `s` of the photon mass. -/
private noncomputable def lamS (κ : ℝ) (a b : E4) (s u v : ℝ) : ℂ :=
  u ^ 2 * (κ ^ 2 + dot (mom κ a - mom κ b) (mom κ a - mom κ b) * v * (1 - v)) + s * (1 - u)
    + u * (1 - u) * ((dot (mom κ a) (mom κ a) + κ ^ 2) * v
      + (dot (mom κ b) (mom κ b) + κ ^ 2) * (1 - v))

private lemma lamS_sq (κ lam : ℝ) (a b : E4) (u v : ℝ) :
    lamS κ a b (lam ^ 2) u v = LamSq κ lam u v (mom κ a) (mom κ b) := by
  simp [lamS, LamSq]

private lemma le_re_lamS {s u v : ℝ} (hs : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (a b : E4) : κ ^ 2 * u ^ 2 + s * (1 - u) ≤ (lamS κ a b s u v).re := by
  have h := Lam0Sq_le_re_LamSq (κ := κ) (lam := √s) hu hv a b
  rwa [← lamS_sq, Lam0Sq, Real.sq_sqrt hs] at h

private lemma re_lamS_pos {s u v : ℝ} (hκ : 0 < κ) (hs : 0 < s) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (a b : E4) : 0 < (lamS κ a b s u v).re := by
  refine lt_of_lt_of_le ?_ (le_re_lamS hs.le hu hv a b)
  have := Lam0Sq_pos (lam := √s) hκ (Real.sqrt_pos.2 hs) hu
  rwa [Lam0Sq, Real.sq_sqrt hs.le] at this

/-- The real part of the shift of the loop momentum. -/
private noncomputable def shiftRe (a b : E4) (u v : ℝ) : E4 := u • (v • a + (1 - v) • b)

private lemma feynmanDenom_shift (κ : ℝ) (a b x : E4) (s u v : ℝ) :
    feynmanDenom (dot (mom κ (a - (x + shiftRe a b u v))) (mom κ (a - (x + shiftRe a b u v)))
        + κ ^ 2) (dot (mom κ (b - (x + shiftRe a b u v))) (mom κ (b - (x + shiftRe a b u v)))
        + κ ^ 2) (‖x + shiftRe a b u v‖ ^ 2 + s : ℝ) u v
      = dot (mom (-(u * κ)) x) (mom (-(u * κ)) x) + lamS κ a b s u v := by
  rw [feynmanDenom, lamS, EuclideanSpace.norm_sq_eq]
  simp only [dot, mom, shiftRe, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, Pi.sub_apply,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq,
    ite_false, ite_true, add_zero]
  push_cast
  ring

private lemma mom_sub_shift_left (κ : ℝ) (a b x : E4) (u v : ℝ) :
    mom κ (a - (x + shiftRe a b u v))
      = ((1 - u * v : ℂ) • mom κ a + (-(u * (1 - v)) : ℂ) • mom κ b) - mom (-(u * κ)) x := by
  funext i
  simp only [mom, shiftRe, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

private lemma mom_sub_shift_right (κ : ℝ) (a b x : E4) (u v : ℝ) :
    mom κ (b - (x + shiftRe a b u v))
      = ((-(u * v) : ℂ) • mom κ a + (1 - u + u * v : ℂ) • mom κ b) - mom (-(u * κ)) x := by
  funext i
  simp only [mom, shiftRe, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-! ## The loop integral at fixed parameters -/

/-- The denominator of the electron with external momentum `mom κ a`. -/
private noncomputable def den (κ : ℝ) (a l : E4) : ℂ :=
  dot (mom κ (a - l)) (mom κ (a - l)) + κ ^ 2

private lemma continuous_den (κ : ℝ) (a : E4) : Continuous (den κ a) :=
  ((continuous_dot_mom κ).comp (continuous_const.sub continuous_id)).add continuous_const

private lemma re_den (κ : ℝ) (a l : E4) : (den κ a l).re = ‖l - a‖ ^ 2 := by
  rw [den, dot_mom, norm_sub_rev]; simp [-ofReal_pow]

private lemma im_den (κ : ℝ) (a l : E4) : (den κ a l).im = -(2 * κ * (l 3 - a 3)) := by
  rw [den, dot_mom]; simp [-ofReal_pow]; ring

/-- The bounds that make the loop integral converge absolutely. -/
private lemma exists_loopBound {κ : ℝ} (hκ : 0 < κ) (a b : E4) :
    ∃ X Y c, LoopBound (den κ a) (den κ b) X Y c := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨_, _, _, LoopBound.of_self (by positivity : 0 < 2 * κ) 3 (continuous_den κ a)
      (re_den κ a) (im_den κ a)⟩
  · exact ⟨_, _, _, LoopBound.of_ne hab (continuous_den κ a) (continuous_den κ b) (re_den κ a)
      (re_den κ b)⟩

/-- The result of the loop integration, as a function of `w = (s, u, v)`. -/
private noncomputable def loopRes (γ : Fin 4 → A) (κ : ℝ) (a b : E4) (μ : Fin 4) (w : ℝ × ℝ × ℝ) :
    A :=
  (w.2.1 * (1 - w.2.1) : ℂ) • ((lamS κ a b w.1 w.2.1 w.2.2 ^ 2)⁻¹
      • (K31 γ (-1) κ w.2.1 w.2.2 (mom κ a) (mom κ b) μ
        + (2 * κ ^ 2 * (1 - w.2.1 - w.2.1 ^ 2 / 2) : ℂ) • γ μ)
    - (lamS κ a b w.1 w.2.1 w.2.2)⁻¹ • γ μ)

private lemma integral_loop_fixed [CompleteSpace A] (h : EuclideanGamma γ) (hl : 0 < lam)
    (a b : E4) (μ : Fin 4) {w : ℝ × ℝ × ℝ} (hw : w ∈ paramBox lam M) :
    ∫ l : E4, paramKernel (den κ a l) (den κ b l) (‖l‖ ^ 2) w
        • vertexNum γ κ (mom κ (a - l)) (mom κ (b - l)) μ
      = (2 * Real.pi ^ 2 : ℂ) • loopRes γ κ a b μ w := by
  obtain ⟨s, u, v⟩ := w
  obtain ⟨hs, hu, hv⟩ := hw
  simp only at hs hu hv
  rcases hu.2.eq_or_lt with rfl | hu1
  · simp [paramKernel, loopRes]
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  have hre : (-(u * κ)) ^ 2 < (lamS κ a b s u v).re := by
    refine lt_of_lt_of_le ?_ (le_re_lamS hs0.le hu hv a b)
    nlinarith [mul_pos hs0 (sub_pos.2 hu1)]
  have hD : lamS κ a b s u v ≠ 0 := ne_zero_of_re_pos (by nlinarith [sq_nonneg (-(u * κ))])
  rw [← integral_add_right_eq_self _ (shiftRe a b u v)]
  simp only [paramKernel, den, feynmanDenom_shift]
  simp only [mom_sub_shift_left, mom_sub_shift_right, vertexNum_sub,
    mul_smul (6 * (u:ℂ) * (1 - u))]
  rw [integral_smul, integral_inv_dot_mom_smul_quadratic hre, sum_quadCoeff h, vertexNum,
    sandwich_apply]
  simp only [electronNum]
  rw [numerator_corrected h, loopRes]
  module

/-! ## The integral over the photon mass -/

private lemma continuousOn_loopRes (hκ : 0 < κ) (hl : 0 < lam) (a b : E4) (μ : Fin 4) :
    ContinuousOn (loopRes γ κ a b μ) (paramBox lam M) := by
  have hne : ∀ w ∈ paramBox lam M, lamS κ a b w.1 w.2.1 w.2.2 ≠ 0 := fun w hw =>
    ne_zero_of_re_pos (re_lamS_pos hκ (lt_of_lt_of_le (by positivity) hw.1.1) hw.2.1 hw.2.2 a b)
  have hc : Continuous fun w : ℝ × ℝ × ℝ => lamS κ a b w.1 w.2.1 w.2.2 := by
    unfold lamS; fun_prop
  have hK : Continuous fun w : ℝ × ℝ × ℝ =>
      K31 γ (-1) κ w.2.1 w.2.2 (mom κ a) (mom κ b) μ := by
    unfold K31 offShell; fun_prop
  unfold loopRes
  refine ContinuousOn.smul (by fun_prop) (ContinuousOn.sub (ContinuousOn.smul
    (ContinuousOn.inv₀ (by fun_prop) fun w hw => pow_ne_zero _ (hne w hw)) (by fun_prop))
    (ContinuousOn.smul (hc.continuousOn.inv₀ hne) continuousOn_const))

private lemma hasDerivAt_lamS (a b : E4) (s u v : ℝ) :
    HasDerivAt (fun s : ℝ => lamS κ a b s u v) (1 - u) s := by
  have h : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
  unfold lamS
  exact (((h.mul_const _).const_add _).add_const _).congr_deriv (by ring)

private lemma integral_loopRes [CompleteSpace A] (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M)
    (a b : E4) (μ : Fin 4) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    ∫ s in Icc (lam ^ 2) (M ^ 2), loopRes γ κ a b μ (s, u, v)
      = (u:ℂ) • regBracket γ κ lam M a b μ u v := by
  have hle : lam ^ 2 ≤ M ^ 2 := by gcongr
  have hpos : ∀ s ∈ uIcc (lam ^ 2) (M ^ 2), 0 < (lamS κ a b s u v).re := fun s hs => by
    rw [uIcc_of_le hle] at hs
    exact re_lamS_pos hκ (lt_of_lt_of_le (by positivity) hs.1) hu hv a b
  set X : A := K31 γ (-1) κ u v (mom κ a) (mom κ b) μ
    + (2 * κ ^ 2 * (1 - u - u ^ 2 / 2) : ℂ) • γ μ with hX
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => (u:ℂ) • (-(lamS κ a b s u v)⁻¹ • X - log (lamS κ a b s u v) • γ μ))]
  · rw [lamS_sq, lamS_sq, regBracket, ← hX]; module
  · intro s hs
    have hd := hasDerivAt_lamS (κ := κ) a b s u v
    have hn := ne_zero_of_re_pos (hpos s hs)
    have h1 := (hd.inv hn).neg.smul_const X
    have h2 := (hd.clog_real (Or.inl (hpos s hs))).smul_const (γ μ)
    refine ((h1.sub h2).const_smul (u:ℂ)).congr_deriv ?_
    simp only [loopRes, div_eq_mul_inv]
    module
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    exact (continuousOn_loopRes hκ hl a b μ).comp (by fun_prop) fun s hs => ⟨hs, hu, hv⟩

/-! ## The closed formula -/

private lemma vertexIntegrand_eq (γ : Fin 4 → A) (κ lam M : ℝ) (a b : E4) (μ : Fin 4) (l : E4) :
    vertexIntegrand γ κ lam M a b μ l
      = ((den κ a l * den κ b l)⁻¹ * ((‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹ : ℝ))
        • vertexNum γ κ (mom κ (a - l)) (mom κ (b - l)) μ := by
  simp only [vertexIntegrand, electronProp, photonReg, vertexNum, sandwich_apply, den,
    smul_mul_assoc, mul_smul_comm, ← Finset.smul_sum, smul_smul, mul_assoc]
  congr 1
  rw [mul_inv]; ring

private lemma continuous_vertexNum (γ : Fin 4 → A) (κ : ℝ) (a b : E4) (μ : Fin 4) :
    Continuous fun l : E4 => vertexNum γ κ (mom κ (a - l)) (mom κ (b - l)) μ := by
  have h := continuous_mom κ
  simp only [vertexNum, sandwich_apply, electronNum, slash]
  fun_prop

private lemma norm_electronNum_le (γ : Fin 4 → A) (κ : ℝ) (a : E4) :
    ∃ C, 0 ≤ C ∧ ∀ l : E4, ‖electronNum γ κ (mom κ (a - l))‖ ≤ C * (1 + ‖l‖) := by
  set G := ∑ i, ‖γ i‖
  have hG : 0 ≤ G := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨(1 + |κ|) * (1 + ‖a‖) * G + |κ| * ‖(1:A)‖, by positivity, fun l => ?_⟩
  have h1 : ‖slash γ (mom κ (a - l))‖ ≤ (1 + |κ|) * (1 + ‖a‖) * G * (1 + ‖l‖) := by
    calc ‖slash γ (mom κ (a - l))‖ ≤ ∑ i, ‖mom κ (a - l) i • γ i‖ := norm_sum_le _ _
      _ ≤ ∑ i, (1 + |κ|) * ((1 + ‖a‖) * (1 + ‖l‖)) * ‖γ i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          gcongr
          refine (norm_mom_le κ _ i).trans ?_
          gcongr
          nlinarith [norm_sub_le a l, norm_nonneg a, norm_nonneg l]
      _ = _ := by rw [← Finset.mul_sum]; ring
  calc ‖electronNum γ κ (mom κ (a - l))‖ ≤ ‖I • slash γ (mom κ (a - l))‖ + ‖(κ:ℂ) • (1:A)‖ :=
        norm_sub_le _ _
    _ ≤ (1 + |κ|) * (1 + ‖a‖) * G * (1 + ‖l‖) + |κ| * ‖(1:A)‖ * (1 + ‖l‖) := by
        rw [norm_smul, norm_smul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        refine add_le_add h1 (le_mul_of_one_le_right (by positivity) ?_)
        linarith [norm_nonneg l]
    _ = _ := by ring

private lemma norm_vertexNum_le (γ : Fin 4 → A) (κ : ℝ) (a b : E4) (μ : Fin 4) :
    ∃ C, ∀ l : E4, ‖vertexNum γ κ (mom κ (a - l)) (mom κ (b - l)) μ‖ ≤ C * (1 + ‖l‖ ^ 2) := by
  obtain ⟨C₁, h₁, hC₁⟩ := norm_electronNum_le γ κ a
  obtain ⟨C₂, h₂, hC₂⟩ := norm_electronNum_le γ κ b
  refine ⟨∑ ν, ‖γ ν‖ * (C₁ * ‖γ μ‖ * C₂ * 2) * ‖γ ν‖, fun l => ?_⟩
  rw [vertexNum, sandwich_apply, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun ν _ => ?_
  have h : ‖electronNum γ κ (mom κ (a - l)) * γ μ * electronNum γ κ (mom κ (b - l))‖
      ≤ C₁ * ‖γ μ‖ * C₂ * 2 * (1 + ‖l‖ ^ 2) := by
    calc _ ≤ ‖electronNum γ κ (mom κ (a - l))‖ * ‖γ μ‖ * ‖electronNum γ κ (mom κ (b - l))‖ :=
          norm_mul₃_le
      _ ≤ (C₁ * (1 + ‖l‖)) * ‖γ μ‖ * (C₂ * (1 + ‖l‖)) := by
          gcongr
          · exact hC₁ l
          · exact hC₂ l
      _ = C₁ * ‖γ μ‖ * C₂ * (1 + ‖l‖) ^ 2 := by ring
      _ ≤ C₁ * ‖γ μ‖ * C₂ * (2 * (1 + ‖l‖ ^ 2)) := by
          gcongr; nlinarith [sq_nonneg (‖l‖ - 1)]
      _ = _ := by ring
  calc _ ≤ ‖γ ν‖ * ‖electronNum γ κ (mom κ (a - l)) * γ μ * electronNum γ κ (mom κ (b - l))‖
          * ‖γ ν‖ := norm_mul₃_le
    _ ≤ ‖γ ν‖ * (C₁ * ‖γ μ‖ * C₂ * 2 * (1 + ‖l‖ ^ 2)) * ‖γ ν‖ := by gcongr
    _ = _ := by ring

variable [CompleteSpace A]

/-- The regularized loop integral converges absolutely, for momenta on and off shell. -/
theorem integrable_vertexIntegrand (γ : Fin 4 → A) (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M)
    (a b : E4) (μ : Fin 4) : Integrable (vertexIntegrand γ κ lam M a b μ) := by
  obtain ⟨C, hC⟩ := norm_vertexNum_le γ κ a b μ
  obtain ⟨X, Y, c, hd⟩ := exists_loopBound hκ a b
  refine (integrable_loop hl hM hd (continuous_vertexNum γ κ a b μ) hC).congr
    (ae_of_all _ fun l => ?_)
  exact (vertexIntegrand_eq γ κ lam M a b μ l).symm

/-- The integrand over the Feynman parameters is integrable. -/
lemma integrableOn_regBracket (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M) (a b : E4) (μ : Fin 4) :
    IntegrableOn (fun w : ℝ × ℝ => (w.1 : ℂ) • regBracket γ κ lam M a b μ w.1 w.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  have hi : IntegrableOn (loopRes γ κ a b μ) (paramBox lam M) :=
    (continuousOn_loopRes hκ hl a b μ).integrableOn_compact (isCompact_paramBox lam M)
  rw [IntegrableOn, paramBox, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  refine hi.integral_prod_right.congr ?_
  refine (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2
    (ae_of_all _ fun w hw => ?_)
  exact integral_loopRes hκ hl hM a b μ hw.1 hw.2

/-- The regularized vertex as an integral over the unit square. -/
theorem vertexReg_eq_setIntegral (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M)
    (a b : E4) (μ : Fin 4) :
    vertexReg γ κ lam M a b μ = (-(1 / (2 * Real.pi)) : ℂ) •
      ∫ w in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, (w.1 : ℂ) • regBracket γ κ lam M a b μ w.1 w.2 := by
  obtain ⟨C, hC⟩ := norm_vertexNum_le γ κ a b μ
  obtain ⟨X, Y, c, hd⟩ := exists_loopBound hκ a b
  have hi : IntegrableOn (loopRes γ κ a b μ) (paramBox lam M) :=
    (continuousOn_loopRes hκ hl a b μ).integrableOn_compact (isCompact_paramBox lam M)
  have e : ∫ w in paramBox lam M, loopRes γ κ a b μ w
      = ∫ w in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, (w.1 : ℂ) • regBracket γ κ lam M a b μ w.1 w.2 := by
    rw [IntegrableOn, paramBox, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
    rw [paramBox, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
    exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun w hw =>
      integral_loopRes hκ hl hM a b μ hw.1 hw.2
  rw [vertexReg]
  simp only [vertexIntegrand_eq]
  rw [integral_loop_eq hl hM hd (continuous_vertexNum γ κ a b μ) hC,
    setIntegral_congr_fun (measurableSet_paramBox lam M)
      fun w hw => integral_loop_fixed h hl a b μ hw, integral_smul, e, smul_smul]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp; norm_num

/-- **Karplus–Kroll (27) after the loop integration**, regularized and with the corrected sign in
(31). The external momenta `mom κ a` and `mom κ b` need not be on shell. -/
theorem vertexReg_eq (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M)
    (a b : E4) (μ : Fin 4) :
    vertexReg γ κ lam M a b μ = (-(1 / (2 * Real.pi)) : ℂ) •
      ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (u : ℂ) • regBracket γ κ lam M a b μ u v := by
  have hi := integrableOn_regBracket (γ := γ) hκ hl hM a b μ
  rw [vertexReg_eq_setIntegral h hκ hl hM, Measure.volume_eq_prod, setIntegral_prod _ hi]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

end KarplusKroll
