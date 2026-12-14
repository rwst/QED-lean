/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.PrintedSign
public import KarplusKroll.Vertex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The renormalized vertex: Karplus–Kroll (32)

The regularized vertex minus the renormalization constant (24), taken with the same regulator `M`,
has a limit for `M → ∞`. The limit is the bracket of (42), with the corrected sign in (31).

## Main statements

* `KarplusKroll.tendsto_vertexReg_sub`: the limit for external momenta `mom κ a` and `mom κ b`.
* `KarplusKroll.not_tendsto_vertexReg_sub_printed`: the limit is not the bracket with (31) as
  printed, for `a = -k`, `b = 0` and every real `k ≠ 0` orthogonal to the time axis.
-/

public section

open Complex MeasureTheory Set Filter Topology

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {κ lam M : ℝ}

/-- The integrand of the renormalization constant. -/
@[expose] noncomputable def renormIntegrand (κ lam M u : ℝ) : ℝ :=
  Real.log (Lam0Sq κ M u / Lam0Sq κ lam u)
    - 2 * κ ^ 2 * (1 - u - u ^ 2 / 2) * ((Lam0Sq κ lam u)⁻¹ - (Lam0Sq κ M u)⁻¹)

/-- The renormalization constant (24) after the loop integration, as the difference of its values
for the photon masses `lam` and `M`. -/
@[expose] noncomputable def renormB (κ lam M : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, u * renormIntegrand κ lam M u

/-! ## The logarithm in (32) -/

/-- The integral over `z` in (32) is a logarithm. -/
lemma integral_segment_inv {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    (y - x) * ∫ z in (0:ℝ)..1, (x + (y - x) * z)⁻¹ = log y - log x := by
  have hpos : ∀ z ∈ uIcc (0:ℝ) 1, 0 < (x + (y - x) * z).re := fun z hz => by
    rw [uIcc_of_le zero_le_one] at hz
    have e : (x + (y - x) * z).re = (1 - z) * x.re + z * y.re := by simp; ring
    rw [e]
    rcases hz.1.eq_or_lt with rfl | h
    · simpa using hx
    · have : 0 ≤ 1 - z := by linarith [hz.2]
      positivity
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z : ℝ => log (x + (y - x) * z))]
  · simp
  · intro z hz
    have h : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 z := (hasDerivAt_id z).ofReal_comp
    exact (((h.const_mul (y - x)).const_add x).clog_real (Or.inl (hpos z hz))).congr_deriv
      (by rw [mul_one, div_eq_mul_inv])
  · exact ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.inv₀ (by fun_prop) fun z hz => ne_zero_of_re_pos (hpos z hz)))

/-- The logarithms of two numbers are close if the real parts are large. -/
lemma norm_log_sub_log_le {r : ℝ} {y : ℂ} (hr : 0 < r) (hy : r ≤ y.re) :
    ‖log y - log r‖ ≤ ‖y - r‖ * r⁻¹ := by
  rw [← integral_segment_inv (by simpa using hr) (hr.trans_le hy), norm_mul]
  gcongr
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := r⁻¹) fun z hz => ?_).trans
    (by simp)
  rw [uIoc_of_le zero_le_one] at hz
  rw [norm_inv]
  gcongr
  refine le_trans ?_ (re_le_norm _)
  simp only [add_re, mul_re, sub_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  nlinarith [mul_nonneg (sub_nonneg.2 hy) hz.1.le]

/-! ## The remainder at finite regulator -/

/-- The unit square of the Feynman parameters. -/
private abbrev Sq : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

private lemma measurableSet_Sq : MeasurableSet Sq := measurableSet_Icc.prod measurableSet_Icc

private lemma isCompact_Sq : IsCompact Sq := isCompact_Icc.prod isCompact_Icc

/-- The part of the subtracted integrand that depends on the regulator. -/
private noncomputable def rem (γ : Fin 4 → A) (κ M : ℝ) (a b : E4) (μ : Fin 4) (w : ℝ × ℝ) : A :=
  (LamSq κ M w.1 w.2 (mom κ a) (mom κ b))⁻¹ • (K31 γ (-1) κ w.1 w.2 (mom κ a) (mom κ b) μ
      + (2 * κ ^ 2 * (1 - w.1 - w.1 ^ 2 / 2) : ℂ) • γ μ)
    - (Lam0Sq κ M w.1 : ℂ)⁻¹ • ((2 * κ ^ 2 * (1 - w.1 - w.1 ^ 2 / 2) : ℂ) • γ μ)
    + (log (LamSq κ M w.1 w.2 (mom κ a) (mom κ b)) - log (Lam0Sq κ M w.1)) • γ μ

private lemma re_LamSq_pos (hκ : 0 < κ) (hl : 0 < lam) (a b : E4) {w : ℝ × ℝ} (hw : w ∈ Sq) :
    0 < (LamSq κ lam w.1 w.2 (mom κ a) (mom κ b)).re :=
  (Lam0Sq_pos hκ hl hw.1).trans_le (Lam0Sq_le_re_LamSq hw.1 hw.2 a b)

/-- Subtraction of the renormalization constant, at finite regulator. -/
private lemma regBracket_add (hκ : 0 < κ) (hl : 0 < lam) (hM : 0 < M) (a b : E4) (μ : Fin 4)
    {w : ℝ × ℝ} (hw : w ∈ Sq) :
    regBracket γ κ lam M a b μ w.1 w.2 + (renormIntegrand κ lam M w.1 : ℂ) • γ μ
      = bracket γ (-1) κ lam a b μ w.1 w.2 - rem γ κ M a b μ w := by
  have p0 := Lam0Sq_pos hκ hl hw.1
  have pM := Lam0Sq_pos hκ hM hw.1
  have h1 := re_LamSq_pos hκ hl a b hw
  have e := integral_segment_inv (x := (Lam0Sq κ lam w.1 : ℂ)) (by simpa using p0) h1
  have hn1 := ne_zero_of_re_pos h1
  have hn0 : (Lam0Sq κ lam w.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 p0.ne'
  rw [bracket, mul_sub, e, renormIntegrand, Real.log_div pM.ne' p0.ne', regBracket, rem]
  push_cast
  rw [ofReal_log pM.le, ofReal_log p0.le]
  match_scalars
  all_goals field_simp
  ring

private lemma LamSq_sub_Lam0Sq (κ lam M : ℝ) (u v : ℝ) (p q : Fin 4 → ℂ) :
    LamSq κ M u v p q - Lam0Sq κ M u = LamSq κ lam u v p q - Lam0Sq κ lam u := by
  simp only [LamSq, Lam0Sq]; push_cast; ring

private lemma continuous_LamSq (κ lam : ℝ) (p q : Fin 4 → ℂ) :
    Continuous fun w : ℝ × ℝ => LamSq κ lam w.1 w.2 p q := by
  unfold LamSq; fun_prop

private lemma continuous_K31 (γ : Fin 4 → A) (s κ : ℂ) (p q : Fin 4 → ℂ) (μ : Fin 4) :
    Continuous fun w : ℝ × ℝ => K31 γ s κ w.1 w.2 p q μ := by
  unfold K31 offShell; fun_prop

lemma continuous_Lam0Sq (κ lam : ℝ) : Continuous (Lam0Sq κ lam) := by
  unfold Lam0Sq; fun_prop

private lemma continuousOn_rem (hκ : 0 < κ) (hM : 0 < M) (a b : E4) (μ : Fin 4) :
    ContinuousOn (rem γ κ M a b μ) Sq := by
  have c1 := (continuous_LamSq κ M (mom κ a) (mom κ b)).continuousOn (s := Sq)
  have c0 : ContinuousOn (fun w : ℝ × ℝ => (Lam0Sq κ M w.1 : ℂ)) Sq :=
    (continuous_ofReal.comp ((continuous_Lam0Sq κ M).comp continuous_fst)).continuousOn
  have cK := continuous_K31 γ (-1) κ (mom κ a) (mom κ b) μ
  have h1 : ∀ w ∈ Sq, 0 < (LamSq κ M w.1 w.2 (mom κ a) (mom κ b)).re :=
    fun w hw => re_LamSq_pos hκ hM a b hw
  have h0 : ∀ w ∈ Sq, 0 < (Lam0Sq κ M w.1 : ℂ).re :=
    fun w hw => by simpa using Lam0Sq_pos hκ hM hw.1
  unfold rem
  refine ((ContinuousOn.smul (c1.inv₀ fun w hw => ne_zero_of_re_pos (h1 w hw)) (by fun_prop)).sub
    (ContinuousOn.smul (c0.inv₀ fun w hw => ne_zero_of_re_pos (h0 w hw)) (by fun_prop))).add ?_
  exact ((c1.clog fun w hw => Or.inl (h1 w hw)).sub (c0.clog fun w hw => Or.inl (h0 w hw))).smul
    continuousOn_const

/-- The remainder is of order `1/Λ₀²(M)`. -/
private lemma exists_norm_rem_le (hκ : 0 < κ) (γ : Fin 4 → A) (a b : E4) (μ : Fin 4) :
    ∃ G, ∀ M, 0 < M → ∀ w ∈ Sq, ‖(w.1 : ℂ) • rem γ κ M a b μ w‖ ≤ G * (Lam0Sq κ M w.1)⁻¹ := by
  set X : ℝ × ℝ → A := fun w => K31 γ (-1) κ w.1 w.2 (mom κ a) (mom κ b) μ
      + (2 * κ ^ 2 * (1 - w.1 - w.1 ^ 2 / 2) : ℂ) • γ μ with hX
  set Y : ℝ × ℝ → A := fun w => (2 * κ ^ 2 * (1 - w.1 - w.1 ^ 2 / 2) : ℂ) • γ μ with hY
  set Z : ℝ × ℝ → ℂ := fun w => LamSq κ 1 w.1 w.2 (mom κ a) (mom κ b) - Lam0Sq κ 1 w.1 with hZ
  have cX : Continuous X := by
    have := continuous_K31 γ (-1) κ (mom κ a) (mom κ b) μ
    fun_prop
  have cY : Continuous Y := by fun_prop
  have cZ : Continuous Z := (continuous_LamSq κ 1 _ _).sub
    (continuous_ofReal.comp ((continuous_Lam0Sq κ 1).comp continuous_fst))
  obtain ⟨x, hx⟩ := isCompact_Sq.exists_bound_of_continuousOn cX.continuousOn
  obtain ⟨y, hy⟩ := isCompact_Sq.exists_bound_of_continuousOn cY.continuousOn
  obtain ⟨z, hz⟩ := isCompact_Sq.exists_bound_of_continuousOn cZ.continuousOn
  refine ⟨x + y + z * ‖γ μ‖, fun M hM w hw => ?_⟩
  have p0 := Lam0Sq_pos hκ hM hw.1
  have hle := Lam0Sq_le_re_LamSq (κ := κ) (lam := M) hw.1 hw.2 a b
  have n1 : ‖(LamSq κ M w.1 w.2 (mom κ a) (mom κ b))⁻¹‖ ≤ (Lam0Sq κ M w.1)⁻¹ := by
    rw [norm_inv]; gcongr; exact hle.trans (re_le_norm _)
  have n2 : ‖(Lam0Sq κ M w.1 : ℂ)⁻¹‖ = (Lam0Sq κ M w.1)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg p0.le]
  have n3 : ‖log (LamSq κ M w.1 w.2 (mom κ a) (mom κ b)) - log (Lam0Sq κ M w.1)‖
      ≤ z * (Lam0Sq κ M w.1)⁻¹ := by
    refine (norm_log_sub_log_le p0 hle).trans ?_
    rw [LamSq_sub_Lam0Sq κ 1 M]
    gcongr
    exact hz w hw
  have nu : ‖(w.1 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hw.1.1]; exact hw.1.2
  have nr : ‖rem γ κ M a b μ w‖ ≤ (x + y + z * ‖γ μ‖) * (Lam0Sq κ M w.1)⁻¹ := by
    calc ‖rem γ κ M a b μ w‖
        ≤ ‖(LamSq κ M w.1 w.2 (mom κ a) (mom κ b))⁻¹‖ * ‖X w‖
          + ‖(Lam0Sq κ M w.1 : ℂ)⁻¹‖ * ‖Y w‖
          + ‖log (LamSq κ M w.1 w.2 (mom κ a) (mom κ b)) - log (Lam0Sq κ M w.1)‖ * ‖γ μ‖ := by
          rw [← norm_smul, ← norm_smul, ← norm_smul]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ (Lam0Sq κ M w.1)⁻¹ * x + (Lam0Sq κ M w.1)⁻¹ * y
          + z * (Lam0Sq κ M w.1)⁻¹ * ‖γ μ‖ := by
          rw [n2]
          gcongr
          · exact hx w hw
          · exact hy w hw
      _ = _ := by ring
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) nu).trans nr

/-- `1/Λ₀²` vanishes for a large photon mass. -/
lemma tendsto_Lam0Sq_inv (κ : ℝ) {u : ℝ} (hu : u < 1) :
    Tendsto (fun M => (Lam0Sq κ M u)⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp ?_
  unfold Lam0Sq
  exact tendsto_atTop_add_const_left _ _
    ((tendsto_pow_atTop two_ne_zero).atTop_mul_const (by linarith))

private lemma tendsto_integral_rem (hκ : 0 < κ) (γ : Fin 4 → A) (a b : E4) (μ : Fin 4) :
    Tendsto (fun M => ∫ w in Sq, (w.1 : ℂ) • rem γ κ M a b μ w) atTop (𝓝 0) := by
  obtain ⟨G, hG⟩ := exists_norm_rem_le hκ γ a b μ
  have hne : ∀ᵐ w ∂(volume.restrict Sq), w.1 < 1 := by
    rw [ae_restrict_iff' measurableSet_Sq]
    have h : ∀ᵐ w : ℝ × ℝ, w.1 ≠ 1 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (1:ℝ))
    exact h.mono fun w h hw => lt_of_le_of_ne hw.1.2 h
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict Sq) (l := atTop)
    (F := fun M w => (w.1 : ℂ) • rem γ κ M a b μ w) (f := fun _ => 0)
    (fun w => |G| * (Lam0Sq κ 1 w.1)⁻¹) ?_ ?_ ?_ ?_
  · simpa using h
  · refine (eventually_gt_atTop 0).mono fun M hM => ?_
    exact ((by fun_prop : ContinuousOn (fun w : ℝ × ℝ => (w.1 : ℂ)) Sq).smul
      (continuousOn_rem hκ hM a b μ)).aestronglyMeasurable measurableSet_Sq
  · refine (eventually_ge_atTop 1).mono fun M hM => ?_
    refine (ae_restrict_iff' measurableSet_Sq).2 (ae_of_all _ fun w hw => ?_)
    have h0 := Lam0Sq_pos hκ zero_lt_one hw.1
    have h1 : Lam0Sq κ 1 w.1 ≤ Lam0Sq κ M w.1 := by
      have : 0 ≤ 1 - w.1 := by linarith [hw.1.2]
      unfold Lam0Sq; gcongr
    refine (hG M (by linarith) w hw).trans ?_
    have h2 : 0 ≤ (Lam0Sq κ M w.1)⁻¹ := inv_nonneg.2 (h0.le.trans h1)
    calc G * (Lam0Sq κ M w.1)⁻¹ ≤ |G| * (Lam0Sq κ M w.1)⁻¹ := by gcongr; exact le_abs_self G
      _ ≤ _ := by gcongr
  · refine ContinuousOn.integrableOn_compact isCompact_Sq (continuousOn_const.mul
      (ContinuousOn.inv₀ ((continuous_Lam0Sq κ 1).comp continuous_fst).continuousOn fun w hw => ?_))
    exact (Lam0Sq_pos hκ zero_lt_one hw.1).ne'
  · filter_upwards [hne, ae_restrict_mem measurableSet_Sq] with w hw hS
    refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun M hM => hG M hM w hS) ?_
    simpa using (tendsto_Lam0Sq_inv κ hw).const_mul G

/-! ## The limit -/

lemma continuousOn_renormIntegrand (hκ : 0 < κ) (hl : 0 < lam) (hM : 0 < M) :
    ContinuousOn (renormIntegrand κ lam M) (Icc 0 1) := by
  have c := fun m => (continuous_Lam0Sq κ m).continuousOn (s := Icc (0:ℝ) 1)
  have h := fun (m : ℝ) (hm : 0 < m) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) => (Lam0Sq_pos hκ hm hu).ne'
  unfold renormIntegrand
  exact (((c M).div (c lam) (h lam hl)).log
    fun u hu => div_ne_zero (h M hM u hu) (h lam hl u hu)).sub
    (ContinuousOn.mul (by fun_prop) (((c lam).inv₀ (h lam hl)).sub ((c M).inv₀ (h M hM))))

private lemma integrableOn_renorm (hκ : 0 < κ) (hl : 0 < lam) (hM : 0 < M) (x : A) :
    IntegrableOn (fun w : ℝ × ℝ => (w.1 : ℂ) • (renormIntegrand κ lam M w.1 : ℂ) • x) Sq := by
  refine ContinuousOn.integrableOn_compact isCompact_Sq (ContinuousOn.smul (by fun_prop)
    (ContinuousOn.smul (continuous_ofReal.comp_continuousOn ?_) continuousOn_const))
  exact (continuousOn_renormIntegrand hκ hl hM).comp continuousOn_fst fun w hw => hw.1

variable [CompleteSpace A]

/-- The renormalization constant as an integral over the unit square. -/
lemma renormB_smul (hκ : 0 < κ) (hl : 0 < lam) (hM : 0 < M) (x : A) :
    (renormB κ lam M : ℂ) • x = ∫ w in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,
      (w.1 : ℂ) • (renormIntegrand κ lam M w.1 : ℂ) • x := by
  have hi := integrableOn_renorm hκ hl hM x
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi]
  simp only [setIntegral_const, Real.volume_real_Icc, sub_zero, smul_smul]
  simp only [zero_le_one, max_eq_left, one_smul]
  rw [integral_smul_const, renormB, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_complex_ofReal]
  push_cast; rfl

private lemma integrableOn_bracket_neg_one (hκ : 0 < κ) (hl : 0 < lam) (a b : E4) (μ : Fin 4) :
    IntegrableOn (fun w : ℝ × ℝ => (w.1 : ℂ) • bracket γ (-1) κ lam a b μ w.1 w.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  have h1 := integrableOn_regBracket (γ := γ) hκ hl le_rfl a b μ
  have h2 := integrableOn_renorm hκ hl hl (γ μ)
  have h3 : IntegrableOn (fun w : ℝ × ℝ => (w.1 : ℂ) • rem γ κ lam a b μ w) Sq :=
    ContinuousOn.integrableOn_compact isCompact_Sq
      (ContinuousOn.smul (by fun_prop) (continuousOn_rem hκ hl a b μ))
  refine ((h1.add h2).add h3).congr_fun (fun w hw => ?_) measurableSet_Sq
  simp only [Pi.add_apply]
  rw [← smul_add, ← smul_add, regBracket_add hκ hl hl a b μ hw, sub_add_cancel]

/-- The bracket of (42) is integrable over the Feynman parameters, for any sign in (31). -/
lemma integrableOn_bracket (hκ : 0 < κ) (hl : 0 < lam) (s : ℂ) (a b : E4) (μ : Fin 4) :
    IntegrableOn (fun w : ℝ × ℝ => (w.1 : ℂ) • bracket γ s κ lam a b μ w.1 w.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  have h1 := integrableOn_bracket_neg_one (γ := γ) hκ hl a b μ
  have h2 : IntegrableOn (fun w : ℝ × ℝ => (w.1 : ℂ) • (LamSq κ lam w.1 w.2 (mom κ a) (mom κ b))⁻¹
      • ((s - -1) * (1 - w.1) * offShell κ w.1 w.2 (mom κ a) (mom κ b)) • γ μ) Sq := by
    refine ContinuousOn.integrableOn_compact isCompact_Sq (ContinuousOn.smul (by fun_prop)
      (ContinuousOn.smul ((continuous_LamSq κ lam _ _).continuousOn.inv₀ fun w hw =>
        ne_zero_of_re_pos (re_LamSq_pos hκ hl a b hw)) ?_))
    unfold offShell; fun_prop
  refine (h1.add h2).congr_fun (fun w _ => ?_) measurableSet_Sq
  simp only [Pi.add_apply]
  rw [← K31_sub, bracket, bracket]
  module

/-- The integral of the bracket as an integral over the unit square. -/
lemma integral_bracket_eq (hκ : 0 < κ) (hl : 0 < lam) (s : ℂ) (a b : E4) (μ : Fin 4) :
    ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (u : ℂ) • bracket γ s κ lam a b μ u v
      = ∫ w in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, (w.1 : ℂ) • bracket γ s κ lam a b μ w.1 w.2 := by
  have hi := integrableOn_bracket (γ := γ) hκ hl s a b μ
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- The subtracted vertex at finite regulator. -/
private lemma vertexReg_sub (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (hM : lam ≤ M)
    (a b : E4) (μ : Fin 4) :
    vertexReg γ κ lam M a b μ - ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • γ μ
      = (-(1 / (2 * Real.pi)) : ℂ) • ((∫ w in Sq, (w.1 : ℂ) • bracket γ (-1) κ lam a b μ w.1 w.2)
        - ∫ w in Sq, (w.1 : ℂ) • rem γ κ M a b μ w) := by
  have hM0 : 0 < M := hl.trans_le hM
  have h3 : IntegrableOn (fun w : ℝ × ℝ => (w.1 : ℂ) • rem γ κ M a b μ w) Sq :=
    ContinuousOn.integrableOn_compact isCompact_Sq
      (ContinuousOn.smul (by fun_prop) (continuousOn_rem hκ hM0 a b μ))
  have h4 : IntegrableOn (fun w : ℝ × ℝ => (w.1 : ℂ) • bracket γ (-1) κ lam a b μ w.1 w.2) Sq :=
    integrableOn_bracket hκ hl (-1) a b μ
  rw [← integral_sub h4 h3]
  have e : ∫ w in Sq, ((w.1 : ℂ) • bracket γ (-1) κ lam a b μ w.1 w.2
      - (w.1 : ℂ) • rem γ κ M a b μ w) = ∫ w in Sq,
      ((w.1 : ℂ) • regBracket γ κ lam M a b μ w.1 w.2
        + (w.1 : ℂ) • (renormIntegrand κ lam M w.1 : ℂ) • γ μ) :=
    setIntegral_congr_fun measurableSet_Sq fun w hw => by
      rw [← smul_sub, ← regBracket_add hκ hl hM0 a b μ hw, smul_add]
  have h5 : IntegrableOn (fun w : ℝ × ℝ => (w.1 : ℂ) • regBracket γ κ lam M a b μ w.1 w.2) Sq :=
    integrableOn_regBracket hκ hl hM a b μ
  have h6 := integrableOn_renorm hκ hl hM0 (γ μ)
  rw [e, integral_add h5 h6,
    ← renormB_smul hκ hl hM0, vertexReg_eq_setIntegral h hκ hl hM]
  push_cast
  module

/-- **Karplus–Kroll (32)** with the corrected sign in (31): the vertex minus its renormalization
constant, both with the regulator `M`, converges for `M → ∞`. -/
theorem tendsto_vertexReg_sub (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam)
    (a b : E4) (μ : Fin 4) :
    Tendsto (fun M => vertexReg γ κ lam M a b μ
        - ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • γ μ) atTop
      (𝓝 ((-(1 / (2 * Real.pi)) : ℂ) •
        ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (u : ℂ) • bracket γ (-1) κ lam a b μ u v)) := by
  have ht := ((tendsto_integral_rem hκ γ a b μ).const_sub
    (∫ w in Sq, (w.1 : ℂ) • bracket γ (-1) κ lam a b μ w.1 w.2)).const_smul
      (-(1 / (2 * Real.pi)) : ℂ)
  rw [sub_zero] at ht
  rw [integral_bracket_eq hκ hl]
  exact ht.congr' ((eventually_ge_atTop lam).mono fun M hM => (vertexReg_sub h hκ hl hM a b μ).symm)

/-- The limit is not the one with (31) as printed. -/
theorem not_tendsto_vertexReg_sub_printed [Nontrivial A] (h : EuclideanGamma γ) (hκ : 0 < κ)
    (hl : 0 < lam) {k : E4} (hk : k ≠ 0) (hk3 : k 3 = 0) (μ : Fin 4) :
    ¬ Tendsto (fun M => vertexReg γ κ lam M (-k) 0 μ
        - ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • γ μ) atTop
      (𝓝 ((-(1 / (2 * Real.pi)) : ℂ) •
        ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (u : ℂ) • bracket γ 1 κ lam (-k) 0 μ u v)) := fun ht => by
  have hu := tendsto_nhds_unique ht (tendsto_vertexReg_sub h hκ hl (-k) 0 μ)
  have hc : (-(1 / (2 * Real.pi)) : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this]
  exact integral_bracket_printed_ne h hκ hl hk hk3 μ (smul_right_injective A hc hu)

end KarplusKroll
