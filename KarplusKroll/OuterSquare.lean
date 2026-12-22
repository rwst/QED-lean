/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.LoopWeight
public import Mathlib.Analysis.Calculus.Deriv.Basic
import KarplusKroll.ForMathlib.MeasureTheory.Integral.RadialMoments
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The outer loop with a squared denominator

Diagram IIc contains the product of two electron denominators and the one of the inner loop. Two of
them are combined into the square of one denominator `k² - 2i N₂·k + M`. Here the loop integral is
obtained from the one without the square by differentiation with respect to `M`.

## Main statements

* `KarplusKroll.hasMagneticPart_outer_sq`: the magnetic part for a regularized photon.
* `KarplusKroll.hasMagneticPart_outer_sq_photon`: the same for a photon without regulator.
* `KarplusKroll.hasMagneticPart_outer_zero`: the loop with two electron denominators only.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {n : E4}

/-- The magnetic part of a limit. -/
lemma HasMagneticPart.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {V : ι → Fin 4 → A}
    {g : ι → ℂ} {W : Fin 4 → A} {G : ℂ} (hV : ∀ᶠ i in l, HasMagneticPart γ n (V i) (g i))
    (hW : ∀ μ, Tendsto (V · μ) l (𝓝 (W μ))) (hG : Tendsto g l (𝓝 G)) : HasMagneticPart γ n W G := by
  set P := shellProj γ n
  set Q := shellProj γ restVec
  set x : Fin 4 → A := fun μ => P * γ μ * Q
  set y : Fin 4 → A := fun μ => ((n μ : ℂ) - restVec μ) • (P * Q)
  set z : Fin 4 → A := fun μ => ((n μ : ℂ) + restVec μ) • (P * Q)
  set S : Submodule ℂ (Fin 4 → A) := Submodule.span ℂ {x, y}
  have hfin : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (by simp)
  have hcl : IsClosed (S : Set (Fin 4 → A)) := S.isClosed_of_finiteDimensional
  have hmem : (fun μ => P * W μ * Q) - G • z ∈ S := by
    refine hcl.mem_of_tendsto (b := l) (f := fun i => (fun μ => P * V i μ * Q) - g i • z) ?_ ?_
    · refine Tendsto.sub (tendsto_pi_nhds.2 fun μ => ?_) (hG.smul_const z)
      exact ((hW μ).const_mul P).mul_const Q
    · refine hV.mono fun i ⟨f, h', e⟩ => Submodule.mem_span_pair.2 ⟨f, h', ?_⟩
      funext μ
      have e' : P * V i μ * Q = _ := e μ
      change f • (P * γ μ * Q) + h' • ((n μ : ℂ) - restVec μ) • (P * Q)
        = P * V i μ * Q - g i • ((n μ : ℂ) + restVec μ) • (P * Q)
      rw [e']
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
      module
  obtain ⟨f, h', e⟩ := Submodule.mem_span_pair.1 hmem
  refine ⟨f, h', fun μ => ?_⟩
  have e2 := congrFun e μ
  simp only [x, y, z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at e2
  rw [eq_sub_iff_add_eq] at e2
  rw [← e2]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
  module

/-- The magnetic part of a derivative. -/
lemma HasMagneticPart.of_hasDerivAt {V : ℝ → Fin 4 → A} {g : ℝ → ℂ} {W : Fin 4 → A} {G : ℂ}
    {M : ℝ} (hV : ∀ᶠ m in 𝓝 M, HasMagneticPart γ n (V m) (g m))
    (hW : ∀ μ, HasDerivAt (V · μ) (W μ) M) (hG : HasDerivAt g G M) : HasMagneticPart γ n W G := by
  have hM := hV.self_of_nhds
  refine HasMagneticPart.of_tendsto (l := 𝓝[≠] M)
    (V := fun m μ => slope (V · μ) M m) (g := slope g M) ?_
    (fun μ => hasDerivAt_iff_tendsto_slope.1 (hW μ)) (hasDerivAt_iff_tendsto_slope.1 hG)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hV] with m hm
  have h := (hm.add (hM.smul (-1))).smul (((m - M)⁻¹ : ℝ) : ℂ)
  convert h using 1
  · funext μ
    simp only [slope, vsub_eq_sub, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, neg_smul, one_smul, coe_smul,
      sub_eq_add_neg]
  · simp only [slope, vsub_eq_sub, real_smul]; ring

/-- The derivative of an integral over a compact set. -/
private lemma hasDerivAt_integral_compact {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K)
    {f f' : ℝ → X → E} {M δ : ℝ} (hδ : 0 < δ) (hf : ∀ m ∈ Metric.closedBall M δ, ContinuousOn (f m) K)
    (hf' : ContinuousOn (Function.uncurry f') (Metric.closedBall M δ ×ˢ K))
    (hd : ∀ m ∈ Metric.closedBall M δ, ∀ x ∈ K, HasDerivAt (f · x) (f' m x) m) :
    HasDerivAt (fun m => ∫ x in K, f m x ∂μ) (∫ x in K, f' M x ∂μ) M := by
  have hKm := hK.measurableSet
  obtain ⟨C, hC⟩ := ((isCompact_closedBall M δ).prod hK).exists_bound_of_continuousOn hf'
  have hMm : M ∈ Metric.closedBall M δ := Metric.mem_closedBall_self hδ.le
  have hball := Metric.closedBall_mem_nhds M hδ
  have hcf : ContinuousOn (f' M) K :=
    hf'.comp (f := fun x => (M, x)) (by fun_prop) fun x hx => ⟨hMm, hx⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) hball ?_
    ((hf M hMm).integrableOn_compact hK) (hcf.aestronglyMeasurable hKm) ?_
    (integrableOn_const (hK.measure_lt_top.ne)) ?_).2
  · filter_upwards [hball] with m hm using (hf m hm).aestronglyMeasurable hKm
  · filter_upwards [ae_restrict_mem hKm] with x hx m hm using hC (m, x) ⟨hm, hx⟩
  · filter_upwards [ae_restrict_mem hKm] with x hx m hm using hd m hm x hx

/-! ## The squared denominator -/

variable {N₁ N₂ : E4} {M lam L : ℝ}

private lemma hasDerivAt_outerDelta (N₁ N₂ : E4) (s u v m : ℝ) :
    HasDerivAt (fun m => outerDelta N₁ N₂ m s u v) (u * (1 - v)) m := by
  have h := (((hasDerivAt_id m).const_mul (u * (1 - v))).add_const ((1 - u) * s)).const_add
    (‖outerN N₁ N₂ u v‖ ^ 2)
  simpa [outerDelta] using h

private lemma continuous_outerDelta_M (N₁ N₂ : E4) : Continuous fun x : ℝ × ℝ × ℝ × ℝ =>
    outerDelta N₁ N₂ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [outerDelta_eq]; fun_prop

private lemma outerDelta_ne_zero (hN : N₁ ≠ 0) (hl : 0 < lam) (hM : 0 < M) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ paramBox lam L) : outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 ≠ 0 :=
  (outerDelta_pos hN hM ((by positivity : 0 < lam ^ 2).trans_le hw.1.1) hw.2.1 hw.2.2).ne'

/-- The integral over the photon mass. -/
private lemma integral_photonMass_cube (hN : N₁ ≠ 0) (hl : 0 < lam) (hL : lam ≤ L) (hM : 0 < M)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (a b : ℝ) :
    ∫ s in Icc (lam ^ 2) (L ^ 2), (1 - u) * (a * (2 * (outerDelta N₁ N₂ M s u v ^ 3)⁻¹)
        + b * (outerDelta N₁ N₂ M s u v ^ 2)⁻¹)
      = a * ((outerDelta N₁ N₂ M (lam ^ 2) u v ^ 2)⁻¹ - (outerDelta N₁ N₂ M (L ^ 2) u v ^ 2)⁻¹)
        + b * invDelta N₁ N₂ M lam L u v := by
  have hle : lam ^ 2 ≤ L ^ 2 := by gcongr
  have hpos : ∀ s ∈ uIcc (lam ^ 2) (L ^ 2), outerDelta N₁ N₂ M s u v ≠ 0 := fun s hs => by
    rw [uIcc_of_le hle] at hs
    exact (outerDelta_pos hN hM ((by positivity : 0 < lam ^ 2).trans_le hs.1) hu hv).ne'
  have hd : ∀ s, HasDerivAt (fun s => outerDelta N₁ N₂ M s u v) (1 - u) s := fun s => by
    have h := (((hasDerivAt_id s).const_mul (1 - u)).const_add (u * (1 - v) * M)).const_add
      (‖outerN N₁ N₂ u v‖ ^ 2)
    simpa [outerDelta] using h
  have hc : Continuous fun s => outerDelta N₁ N₂ M s u v :=
    continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => -(a * (outerDelta N₁ N₂ M s u v ^ 2)⁻¹ + b * (outerDelta N₁ N₂ M s u v)⁻¹))]
  · rw [invDelta]; ring
  · intro s hs
    have h0 := hpos s hs
    refine (((((hd s).pow 2).inv (pow_ne_zero 2 h0)).const_mul a).add
      (((hd s).inv h0).const_mul b)).neg.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp; ring
  · refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (ContinuousOn.add
      (continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.inv₀ (hc.pow 3).continuousOn
        fun s hs => pow_ne_zero _ (hpos s hs)))) (continuousOn_const.mul
          (ContinuousOn.inv₀ (hc.pow 2).continuousOn fun s hs => pow_ne_zero _ (hpos s hs)))))

/-- The magnetic part of the outer loop for a fixed denominator, as an integral over the photon mass
and two parameters. The numerator may have a trace with a magnetic part. -/
private noncomputable def boxPart (N₁ N₂ : E4) (g : ℝ × ℝ → ℂ) (τ : ℂ) (M : ℝ) (w : ℝ × ℝ × ℝ) : ℂ :=
  ((w.2.1 * (1 - w.2.1) : ℝ) : ℂ)
    * (((Real.pi ^ 2 * (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 ^ 2)⁻¹ : ℝ) : ℂ) * g w.2
      + ((Real.pi ^ 2 / 2 * (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2)⁻¹ : ℝ) : ℂ) * τ)

/-- The derivative of `boxPart` with respect to `M`. -/
private noncomputable def boxPart' (N₁ N₂ : E4) (g : ℝ × ℝ → ℂ) (τ : ℂ) (M : ℝ)
    (w : ℝ × ℝ × ℝ) : ℂ :=
  -(((w.2.1 * (1 - w.2.1) * (w.2.1 * (1 - w.2.2)) : ℝ) : ℂ)
    * (((Real.pi ^ 2 * (2 * (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 ^ 3)⁻¹) : ℝ) : ℂ) * g w.2
      + ((Real.pi ^ 2 / 2 * (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 ^ 2)⁻¹ : ℝ) : ℂ) * τ))

private lemma continuousOn_boxPart (hN : N₁ ≠ 0) (hl : 0 < lam) (hM : 0 < M) {g : ℝ × ℝ → ℂ}
    (hg : Continuous g) (τ : ℂ) : ContinuousOn (boxPart N₁ N₂ g τ M) (paramBox lam L) := by
  have hc : Continuous fun w : ℝ × ℝ × ℝ => outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 := by
    simp only [outerDelta_eq]; fun_prop
  have h1 := (hc.pow 2).continuousOn.inv₀ (s := paramBox lam L)
    fun w hw => pow_ne_zero 2 (outerDelta_ne_zero (N₂ := N₂) hN hl hM hw)
  have h2 := hc.continuousOn.inv₀ (s := paramBox lam L)
    fun w hw => outerDelta_ne_zero (N₂ := N₂) hN hl hM hw
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.add (ContinuousOn.mul
    (continuous_ofReal.comp_continuousOn (continuousOn_const.mul h1))
      (hg.comp continuous_snd).continuousOn) (ContinuousOn.mul
        (continuous_ofReal.comp_continuousOn (continuousOn_const.mul h2)) continuousOn_const))

private lemma continuousOn_boxPart' (hN : N₁ ≠ 0) (hl : 0 < lam) {g : ℝ × ℝ → ℂ}
    (hg : Continuous g) (τ : ℂ) {K : Set ℝ} (hK : ∀ m ∈ K, 0 < m) :
    ContinuousOn (Function.uncurry (boxPart' N₁ N₂ g τ)) (K ×ˢ paramBox lam L) := by
  have hc := continuous_outerDelta_M N₁ N₂
  have h1 := (hc.pow 3).continuousOn.inv₀ (s := K ×ˢ paramBox lam L)
    fun w hw => pow_ne_zero 3 (outerDelta_ne_zero (N₂ := N₂) hN hl (hK _ hw.1) hw.2)
  have h2 := (hc.pow 2).continuousOn.inv₀ (s := K ×ˢ paramBox lam L)
    fun w hw => pow_ne_zero 2 (outerDelta_ne_zero (N₂ := N₂) hN hl (hK _ hw.1) hw.2)
  refine ContinuousOn.neg (ContinuousOn.mul (by fun_prop) (ContinuousOn.add (ContinuousOn.mul
    (continuous_ofReal.comp_continuousOn (continuousOn_const.mul (continuousOn_const.mul h1)))
      (hg.comp (continuous_snd.comp continuous_snd)).continuousOn) (ContinuousOn.mul
        (continuous_ofReal.comp_continuousOn (continuousOn_const.mul h2)) continuousOn_const)))

private lemma hasDerivAt_boxPart (hN : N₁ ≠ 0) (hl : 0 < lam) (hM : 0 < M) {g : ℝ × ℝ → ℂ}
    (τ : ℂ) {w : ℝ × ℝ × ℝ} (hw : w ∈ paramBox lam L) :
    HasDerivAt (fun m => boxPart N₁ N₂ g τ m w) (boxPart' N₁ N₂ g τ M w) M := by
  have h0 := outerDelta_ne_zero (N₂ := N₂) hN hl hM hw
  have hd := hasDerivAt_outerDelta N₁ N₂ w.1 w.2.1 w.2.2 M
  have h1 := (((hd.pow 2).inv (pow_ne_zero 2 h0)).const_mul (Real.pi ^ 2)).ofReal_comp.mul_const
    (g w.2)
  have h2 := ((hd.inv h0).const_mul (Real.pi ^ 2 / 2)).ofReal_comp.mul_const τ
  refine ((h1.add h2).const_mul ((w.2.1 * (1 - w.2.1) : ℝ) : ℂ)).congr_deriv ?_
  simp only [boxPart', Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have h0' : (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
  push_cast
  field_simp; ring

/-- The difference of the inverse squared denominators for the two photon masses. -/
@[expose] noncomputable def invDeltaSq (N₁ N₂ : E4) (M lam L u v : ℝ) : ℝ :=
  (outerDelta N₁ N₂ M (lam ^ 2) u v ^ 2)⁻¹ - (outerDelta N₁ N₂ M (L ^ 2) u v ^ 2)⁻¹

private lemma integral_boxPart' (hN : N₁ ≠ 0) (hl : 0 < lam) (hL : lam ≤ L) (hM : 0 < M)
    {g : ℝ × ℝ → ℂ} (hg : Continuous g) (τ : ℂ) :
    ∫ w in paramBox lam L, boxPart' N₁ N₂ g τ M w
      = -(Real.pi ^ 2 * ∫ q in unitSq, ((q.1 ^ 2 * (1 - q.2) : ℝ) : ℂ)
        * (g q * invDeltaSq N₁ N₂ M lam L q.1 q.2 + τ / 2 * invDelta N₁ N₂ M lam L q.1 q.2)) := by
  have hi : IntegrableOn (boxPart' N₁ N₂ g τ M) (paramBox lam L) := by
    refine ContinuousOn.integrableOn_compact (isCompact_paramBox _ _) ?_
    exact (continuousOn_boxPart' (N₂ := N₂) (L := L) hN hl hg τ (K := {M}) (by simpa using hM)).comp
      (f := fun w => (M, w)) (by fun_prop) fun w hw => ⟨rfl, hw⟩
  rw [← integral_const_mul, ← integral_neg]
  unfold paramBox at hi ⊢
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q hq => ?_
  have hre := integral_photonMass_cube (N₂ := N₂) hN hl hL hM hq.1 hq.2 1 0
  have hre' := integral_photonMass_cube (N₂ := N₂) hN hl hL hM hq.1 hq.2 0 1
  simp only [one_mul, zero_mul, add_zero, zero_add] at hre hre'
  have hc : Continuous fun s => outerDelta N₁ N₂ M s q.1 q.2 := by
    simp only [outerDelta]; fun_prop
  have hne : ∀ s ∈ Icc (lam ^ 2) (L ^ 2), outerDelta N₁ N₂ M s q.1 q.2 ≠ 0 := fun s hs =>
    (outerDelta_pos hN hM ((by positivity : 0 < lam ^ 2).trans_le hs.1) hq.1 hq.2).ne'
  have j1 : IntegrableOn (fun s => (1 - q.1) * (2 * (outerDelta N₁ N₂ M s q.1 q.2 ^ 3)⁻¹))
      (Icc (lam ^ 2) (L ^ 2)) := ContinuousOn.integrableOn_compact isCompact_Icc
    (continuousOn_const.mul (continuousOn_const.mul ((hc.pow 3).continuousOn.inv₀
      fun s hs => pow_ne_zero 3 (hne s hs))))
  have j2 : IntegrableOn (fun s => (1 - q.1) * (outerDelta N₁ N₂ M s q.1 q.2 ^ 2)⁻¹)
      (Icc (lam ^ 2) (L ^ 2)) := ContinuousOn.integrableOn_compact isCompact_Icc
    (continuousOn_const.mul ((hc.pow 2).continuousOn.inv₀ fun s hs => pow_ne_zero 2 (hne s hs)))
  have e : ∀ s : ℝ, boxPart' N₁ N₂ g τ M (s, q)
      = -(Real.pi ^ 2 * ((q.1 ^ 2 * (1 - q.2) : ℝ) : ℂ) * g q)
          * (((1 - q.1) * (2 * (outerDelta N₁ N₂ M s q.1 q.2 ^ 3)⁻¹) : ℝ) : ℂ)
        + -(Real.pi ^ 2 * ((q.1 ^ 2 * (1 - q.2) : ℝ) : ℂ) * (τ / 2))
          * (((1 - q.1) * (outerDelta N₁ N₂ M s q.1 q.2 ^ 2)⁻¹ : ℝ) : ℂ) := fun s => by
    simp only [boxPart']; push_cast; ring
  simp only [e]
  rw [integral_add (j1.ofReal.const_mul _) (j2.ofReal.const_mul _), integral_const_mul,
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, hre, hre', invDeltaSq]
  ring

private lemma hasMagneticPart_outerRes_trace [CompleteSpace A] (hN : N₁ ≠ 0) (hl : 0 < lam) (hM : 0 < M)
    {Num : Fin 4 → QuadPoly A} {g : ℝ × ℝ → ℂ} {τ : ℂ} (hg : Continuous g)
    (hv : ∀ q ∈ unitSq, HasMagneticPart γ n
      (fun μ => (Num μ).eval fun i => I * outerN N₁ N₂ q.1 q.2 i) (g q))
    (ht : HasMagneticPart γ n (fun μ => (Num μ).trace) τ) :
    HasMagneticPart γ n (fun μ => ∫ w in paramBox lam L, outerRes N₁ N₂ M (Num μ) w)
      (∫ w in paramBox lam L, boxPart N₁ N₂ g τ M w) := by
  refine HasMagneticPart.integral ?_ (fun μ => ?_)
    ((continuousOn_boxPart hN hl hM hg τ).integrableOn_compact (isCompact_paramBox _ _))
  · filter_upwards [ae_restrict_mem (measurableSet_paramBox lam L)] with w hw
    have h1 := ((hv w.2 hw.2).smul ((Real.pi ^ 2
      * (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 ^ 2)⁻¹ : ℝ) : ℂ)).smul
        ((w.2.1 * (1 - w.2.1) : ℝ) : ℂ)
    have h2 := (ht.smul ((Real.pi ^ 2 / 2
      * (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2)⁻¹ : ℝ) : ℂ)).smul ((w.2.1 * (1 - w.2.1) : ℝ) : ℂ)
    exact (h1.add h2).congr (by rw [boxPart]; ring)
  · exact (continuousOn_outerRes hN hl hM _).integrableOn_compact (isCompact_paramBox _ _)

/-- A bound for the integrand with the squared denominator. -/
private lemma norm_sq_integrand_le {W : ℂ} {K C m₀ m : ℝ} (hm₀ : 0 < m₀) (hm : m₀ ≤ m) (hK : 0 ≤ K)
    {k : E4} (hk : k ≠ 0) (hW : ‖W‖ ≤ K * (1 + ‖k‖ ^ 2)⁻¹) {x : A}
    (hx : ‖x‖ ≤ C * (1 + ‖k‖ ^ 2)) :
    ‖(W * (shiftDen N₁ 0 k * shiftDen N₂ m k ^ 2)⁻¹) • x‖
      ≤ K * C * (min 1 m₀ ^ 2)⁻¹ * ((‖k‖ ^ 3)⁻¹ * (1 + ‖k‖ ^ 2)⁻¹) := by
  have hk' := norm_pos_iff.2 hk
  have h1 : ‖k‖ ^ 2 ≤ ‖shiftDen N₁ 0 k‖ := norm_sq_le_norm_shiftDen _ _
  have h2 : ‖k‖ ^ 2 + m₀ ≤ ‖shiftDen N₂ m k‖ := by
    refine le_trans ?_ (re_le_norm _); rw [shiftDen_re]; linarith
  have hmin : 0 < min 1 m₀ := lt_min one_pos hm₀
  have h4 : min 1 m₀ * (1 + ‖k‖ ^ 2) ≤ ‖shiftDen N₂ m k‖ := by
    refine le_trans ?_ h2
    nlinarith [min_le_left 1 m₀, min_le_right 1 m₀, sq_nonneg ‖k‖]
  have h3 : min 1 m₀ ^ 2 * (‖k‖ * (1 + ‖k‖ ^ 2)) ≤ ‖shiftDen N₂ m k‖ ^ 2 := by
    have e2 : ‖k‖ ≤ 1 + ‖k‖ ^ 2 := by nlinarith [sq_nonneg (‖k‖ - 1)]
    calc min 1 m₀ ^ 2 * (‖k‖ * (1 + ‖k‖ ^ 2))
        ≤ min 1 m₀ ^ 2 * ((1 + ‖k‖ ^ 2) * (1 + ‖k‖ ^ 2)) := by gcongr
      _ = (min 1 m₀ * (1 + ‖k‖ ^ 2)) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hC : 0 ≤ C := by
    by_contra h
    have : C * (1 + ‖k‖ ^ 2) < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (by positivity)
    linarith [norm_nonneg x]
  rw [norm_smul, norm_mul, norm_inv, norm_mul, norm_pow]
  calc ‖W‖ * (‖shiftDen N₁ 0 k‖ * ‖shiftDen N₂ m k‖ ^ 2)⁻¹ * ‖x‖
      ≤ (K * (1 + ‖k‖ ^ 2)⁻¹) * (‖k‖ ^ 2 * (min 1 m₀ ^ 2 * (‖k‖ * (1 + ‖k‖ ^ 2))))⁻¹
          * (C * (1 + ‖k‖ ^ 2)) := by gcongr
    _ = _ := by field_simp

private lemma continuous_numEval (p : QuadPoly A) :
    Continuous fun k : E4 => p.eval fun i => (k i : ℂ) := p.continuous_eval.comp (by fun_prop)

/-- **The outer loop with a squared denominator.** -/
theorem hasMagneticPart_outer_sq [CompleteSpace A] (hN : N₁ ≠ 0) (hl : 0 < lam) (hL : lam ≤ L)
    (hM : 0 < M) {Num : Fin 4 → QuadPoly A} {g : ℝ × ℝ → ℂ} {τ : ℂ} (hg : Continuous g)
    (hv : ∀ q ∈ unitSq, HasMagneticPart γ n
      (fun μ => (Num μ).eval fun i => I * outerN N₁ N₂ q.1 q.2 i) (g q))
    (ht : HasMagneticPart γ n (fun μ => (Num μ).trace) τ) :
    HasMagneticPart γ n (fun μ => ∫ k : E4, (photonReg lam L k
        * (shiftDen N₁ 0 k * shiftDen N₂ M k ^ 2)⁻¹) • (Num μ).eval fun i => (k i : ℂ))
      (Real.pi ^ 2 * ∫ q in unitSq, ((q.1 ^ 2 * (1 - q.2) : ℝ) : ℂ)
        * (g q * invDeltaSq N₁ N₂ M lam L q.1 q.2 + τ / 2 * invDelta N₁ N₂ M lam L q.1 q.2)) := by
  have hball : ∀ m ∈ Metric.closedBall M (M / 2), M / 2 ≤ m := fun m hm => by
    have := abs_le.1 (Real.dist_eq m M ▸ Metric.mem_closedBall.1 hm); linarith [this.1]
  have hpos : ∀ m ∈ Metric.closedBall M (M / 2), 0 < m := fun m hm => by linarith [hball m hm]
  have hnhds := Metric.closedBall_mem_nhds M (half_pos hM)
  -- the parameter side
  have hG : HasDerivAt (fun m => ∫ w in paramBox lam L, boxPart N₁ N₂ g τ m w)
      (∫ w in paramBox lam L, boxPart' N₁ N₂ g τ M w) M :=
    hasDerivAt_integral_compact (isCompact_paramBox _ _) (half_pos hM)
      (fun m hm => continuousOn_boxPart hN hl (hpos m hm) hg τ)
      (continuousOn_boxPart' hN hl hg τ hpos)
      fun m hm w hw => hasDerivAt_boxPart hN hl (hpos m hm) τ hw
  -- the loop side
  obtain ⟨K, hK0, hK⟩ := exists_norm_photonReg_le hl hL
  have hV : ∀ μ, HasDerivAt (fun m => ∫ k : E4, (photonReg lam L k
      * (shiftDen N₁ 0 k * shiftDen N₂ m k)⁻¹) • (Num μ).eval fun i => (k i : ℂ))
      (∫ k : E4, -((photonReg lam L k
        * (shiftDen N₁ 0 k * shiftDen N₂ M k ^ 2)⁻¹) • (Num μ).eval fun i => (k i : ℂ))) M :=
      fun μ => by
    obtain ⟨C, hC⟩ := (Num μ).exists_norm_eval_le
    have hc := continuous_numEval (Num μ)
    have hm1 : ∀ m, AEStronglyMeasurable (fun k : E4 => (photonReg lam L k
        * (shiftDen N₁ 0 k * shiftDen N₂ m k)⁻¹) • (Num μ).eval fun i => (k i : ℂ)) volume :=
      fun m => AEStronglyMeasurable.smul (Measurable.aestronglyMeasurable (by
        unfold photonReg shiftDen; fun_prop)) hc.aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun k => K * C * (min 1 (M / 2) ^ 2)⁻¹ * ((‖k‖ ^ 3)⁻¹ * (1 + ‖k‖ ^ 2)⁻¹))
      (F' := fun m k => -((photonReg lam L k
        * (shiftDen N₁ 0 k * shiftDen N₂ m k ^ 2)⁻¹) • (Num μ).eval fun i => (k i : ℂ)))
      hnhds (Eventually.of_forall hm1) (integrable_outer hl hL hM _) ?_ ?_
      (integrable_norm_inv_cube.const_mul _) ?_).2
    · exact (AEStronglyMeasurable.smul (Measurable.aestronglyMeasurable (by
        unfold photonReg shiftDen; fun_prop)) hc.aestronglyMeasurable).neg
    · filter_upwards [Measure.ae_ne volume 0] with k hk m hm
      rw [norm_neg]
      exact norm_sq_integrand_le (half_pos hM) (hball m hm) hK0 hk ((hK k).trans (by
        gcongr
        nlinarith [sq_nonneg ‖k‖])) (hC k)
    · filter_upwards [Measure.ae_ne volume 0] with k hk m hm
      have h1 := shiftDen_ne_zero hk (N := N₁) le_rfl
      have h2 := shiftDen_ne_zero hk (N := N₂) (hpos m hm).le
      have hd : HasDerivAt (fun m : ℝ => shiftDen N₂ m k) 1 m := by
        have := ((hasDerivAt_id m).ofReal_comp.const_add ((‖k‖ ^ 2 : ℝ) : ℂ)).sub_const
          (2 * I * (⟪N₂, k⟫ : ℝ))
        refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
        simp only [shiftDen, id]; push_cast; ring
      have h3 := (((hd.const_mul (shiftDen N₁ 0 k)).inv (mul_ne_zero h1 h2)).const_mul
        (photonReg lam L k)).smul_const ((Num μ).eval fun i => (k i : ℂ))
      refine h3.congr_deriv ?_
      rw [← neg_smul]; congr 1
      field_simp
  have h := HasMagneticPart.of_hasDerivAt (γ := γ) (n := n) (M := M)
    (V := fun m μ => ∫ k : E4, (photonReg lam L k
      * (shiftDen N₁ 0 k * shiftDen N₂ m k)⁻¹) • (Num μ).eval fun i => (k i : ℂ))
    (g := fun m => ∫ w in paramBox lam L, boxPart N₁ N₂ g τ m w) ?_ hV hG
  · rw [integral_boxPart' hN hl hL hM hg] at h
    convert h.smul (-1) using 1
    · funext μ
      rw [Pi.smul_apply, integral_neg, neg_smul, one_smul, neg_neg]
    · ring
  · filter_upwards [hnhds] with m hm
    have := hasMagneticPart_outerRes_trace (L := L) hN hl (hpos m hm) hg hv ht
    simpa only [← integral_outer hl hL (hpos m hm)] using this

/-! ## A photon without regulator -/

lemma tendsto_photonReg (lam : ℝ) (k : E4) : Tendsto (fun L => photonReg lam L k) atTop
    (𝓝 (((‖k‖ ^ 2 + lam ^ 2)⁻¹ : ℝ) : ℂ)) := by
  have h1 : Tendsto (fun L : ℝ => ‖k‖ ^ 2 + L ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have h2 := (tendsto_const_nhds (x := (‖k‖ ^ 2 + lam ^ 2)⁻¹)).sub h1.inv_tendsto_atTop
  rw [sub_zero] at h2
  exact (continuous_ofReal.tendsto _).comp h2

lemma tendsto_outerDelta_atTop {u v : ℝ} (hu : u < 1) :
    Tendsto (fun L : ℝ => outerDelta N₁ N₂ M (L ^ 2) u v) atTop atTop := by
  simp only [outerDelta, ← add_assoc]
  exact tendsto_atTop_add_const_left _ _
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by linarith))

lemma norm_photonReg_le (hl : 0 < lam) (hL : lam ≤ L) (k : E4) :
    ‖photonReg lam L k‖ ≤ (‖k‖ ^ 2 + lam ^ 2)⁻¹ := by
  have h1 : 0 < ‖k‖ ^ 2 + lam ^ 2 := by positivity
  have h2 : ‖k‖ ^ 2 + lam ^ 2 ≤ ‖k‖ ^ 2 + L ^ 2 := by gcongr
  have h3 := inv_anti₀ h1 h2
  have h4 : 0 ≤ (‖k‖ ^ 2 + L ^ 2)⁻¹ := by positivity
  rw [photonReg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

lemma inv_add_sq_le (hl : 0 < lam) (r : ℝ) :
    (r ^ 2 + lam ^ 2)⁻¹ ≤ (min 1 (lam ^ 2))⁻¹ * (1 + r ^ 2)⁻¹ := by
  have hm : 0 < min 1 (lam ^ 2) := lt_min one_pos (by positivity)
  rw [← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  nlinarith [min_le_left 1 (lam ^ 2), min_le_right 1 (lam ^ 2), sq_nonneg r]

/-- **The outer loop with a squared denominator and a photon without regulator.** -/
theorem hasMagneticPart_outer_sq_photon [CompleteSpace A] (hN : N₁ ≠ 0) (hl : 0 < lam)
    (hM : 0 < M) {Num : Fin 4 → QuadPoly A} {g : ℝ × ℝ → ℂ} {τ : ℂ} (hg : Continuous g)
    (hv : ∀ q ∈ unitSq, HasMagneticPart γ n
      (fun μ => (Num μ).eval fun i => I * outerN N₁ N₂ q.1 q.2 i) (g q))
    (ht : HasMagneticPart γ n (fun μ => (Num μ).trace) τ) :
    HasMagneticPart γ n (fun μ => ∫ k : E4, ((((‖k‖ ^ 2 + lam ^ 2)⁻¹ : ℝ) : ℂ)
        * (shiftDen N₁ 0 k * shiftDen N₂ M k ^ 2)⁻¹) • (Num μ).eval fun i => (k i : ℂ))
      (Real.pi ^ 2 * ∫ q in unitSq, ((q.1 ^ 2 * (1 - q.2) : ℝ) : ℂ)
        * (g q * ((outerDelta N₁ N₂ M (lam ^ 2) q.1 q.2 ^ 2)⁻¹ : ℝ)
          + τ / 2 * ((outerDelta N₁ N₂ M (lam ^ 2) q.1 q.2)⁻¹ : ℝ))) := by
  have hlarge := eventually_ge_atTop (α := ℝ) lam
  refine HasMagneticPart.of_tendsto (l := atTop)
    (hlarge.mono fun L hL => hasMagneticPart_outer_sq hN hl hL hM hg hv ht) (fun μ => ?_) ?_
  · obtain ⟨C, hC⟩ := (Num μ).exists_norm_eval_le
    refine tendsto_integral_filter_of_dominated_convergence (fun k => (min 1 (lam ^ 2))⁻¹ * C
      * (min 1 M ^ 2)⁻¹ * ((‖k‖ ^ 3)⁻¹ * (1 + ‖k‖ ^ 2)⁻¹)) ?_ ?_
      (integrable_norm_inv_cube.const_mul _) ?_
    · exact Eventually.of_forall fun L => AEStronglyMeasurable.smul
        (Measurable.aestronglyMeasurable (by unfold photonReg shiftDen; fun_prop))
        (continuous_numEval (Num μ)).aestronglyMeasurable
    · filter_upwards [hlarge] with L hL
      filter_upwards [Measure.ae_ne volume 0] with k hk
      exact norm_sq_integrand_le hM le_rfl (by positivity) hk
        ((norm_photonReg_le hl hL k).trans (inv_add_sq_le hl _)) (hC k)
    · exact ae_of_all _ fun k => ((tendsto_photonReg lam k).mul_const _).smul_const _
  · have hcΔ : Continuous fun q : ℝ × ℝ => outerDelta N₁ N₂ M (lam ^ 2) q.1 q.2 := by
      simp only [outerDelta_eq]; fun_prop
    have hne : ∀ q ∈ unitSq, outerDelta N₁ N₂ M (lam ^ 2) q.1 q.2 ≠ 0 := fun q hq =>
      (outerDelta_pos hN hM (by positivity : 0 < lam ^ 2) hq.1 hq.2).ne'
    have hK : IsCompact unitSq := isCompact_Icc.prod isCompact_Icc
    have hKm : MeasurableSet unitSq := measurableSet_Icc.prod measurableSet_Icc
    set b : ℝ × ℝ → ℝ := fun q => |q.1 ^ 2 * (1 - q.2)|
      * (‖g q‖ * (outerDelta N₁ N₂ M (lam ^ 2) q.1 q.2 ^ 2)⁻¹
        + ‖τ / 2‖ * (outerDelta N₁ N₂ M (lam ^ 2) q.1 q.2)⁻¹)
    have hb : IntegrableOn b unitSq := ContinuousOn.integrableOn_compact hK
      (ContinuousOn.mul (by fun_prop) (ContinuousOn.add
        (hg.norm.continuousOn.mul ((hcΔ.pow 2).continuousOn.inv₀ fun q hq => pow_ne_zero 2 (hne q hq)))
        (continuousOn_const.mul (hcΔ.continuousOn.inv₀ hne))))
    refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb ?_)
    · refine Eventually.of_forall fun L => AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable
        (by fun_prop)) (AEStronglyMeasurable.add (hg.aestronglyMeasurable.mul
          (Measurable.aestronglyMeasurable ?_)) (aestronglyMeasurable_const.mul
            (Measurable.aestronglyMeasurable ?_)))
      · simp only [invDeltaSq, outerDelta_eq]; fun_prop
      · simp only [invDelta, outerDelta_eq]; fun_prop
    · filter_upwards [hlarge] with L hL
      filter_upwards [ae_restrict_mem hKm] with q hq
      have h1 := invDelta_nonneg_le (N₂ := N₂) hN hl hL hM hq.1 hq.2
      have h0 := outerDelta_pos (N₂ := N₂) hN hM (by positivity : 0 < lam ^ 2) hq.1 hq.2
      have h2 : 0 ≤ invDeltaSq N₁ N₂ M lam L q.1 q.2 ∧ invDeltaSq N₁ N₂ M lam L q.1 q.2
          ≤ (outerDelta N₁ N₂ M (lam ^ 2) q.1 q.2 ^ 2)⁻¹ := by
        have h3 : 0 < outerDelta N₁ N₂ M (L ^ 2) q.1 q.2 :=
          outerDelta_pos hN hM (by have := hl.trans_le hL; positivity) hq.1 hq.2
        have h4 : outerDelta N₁ N₂ M (lam ^ 2) q.1 q.2 ≤ outerDelta N₁ N₂ M (L ^ 2) q.1 q.2 := by
          have h5 := h1.1
          rw [invDelta, sub_nonneg] at h5
          exact (inv_le_inv₀ h3 h0).1 h5
        have h6 : (outerDelta N₁ N₂ M (L ^ 2) q.1 q.2 ^ 2)⁻¹
            ≤ (outerDelta N₁ N₂ M (lam ^ 2) q.1 q.2 ^ 2)⁻¹ := by gcongr
        have h7 : 0 ≤ (outerDelta N₁ N₂ M (L ^ 2) q.1 q.2 ^ 2)⁻¹ := by positivity
        rw [invDeltaSq]; constructor <;> linarith
      simp only [b]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1.1,
        Real.norm_of_nonneg h2.1]
      exact add_le_add (mul_le_mul_of_nonneg_left h2.2 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left h1.2 (norm_nonneg _))
    · have h1 : ∀ᵐ q ∂(volume.restrict unitSq : Measure (ℝ × ℝ)), q ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 :=
        ae_mem_unitSq
      filter_upwards [h1] with q hq
      have h2 := tendsto_outerDelta_atTop (N₁ := N₁) (N₂ := N₂) (M := M) (v := q.2) hq.1.2
      have h3 := (tendsto_const_nhds (x := (outerDelta N₁ N₂ M (lam ^ 2) q.1 q.2)⁻¹)).sub
        h2.inv_tendsto_atTop
      have h4 := (tendsto_const_nhds (x := (outerDelta N₁ N₂ M (lam ^ 2) q.1 q.2 ^ 2)⁻¹)).sub
        ((tendsto_pow_atTop two_ne_zero).comp h2).inv_tendsto_atTop
      rw [sub_zero] at h3 h4
      exact ((((continuous_ofReal.tendsto _).comp h4).const_mul _).add
        (((continuous_ofReal.tendsto _).comp h3).const_mul _)).const_mul _

/-! ## Two electron denominators only -/

lemma norm_shiftDen_mono (N k : E4) {m : ℝ} (hm : 0 ≤ m) : ‖shiftDen N 0 k‖ ≤ ‖shiftDen N m k‖ := by
  have hi : (shiftDen N m k).im = (shiftDen N 0 k).im := by simp [shiftDen]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply,
    normSq_apply, hi, shiftDen_re, shiftDen_re]
  nlinarith [sq_nonneg ‖k‖, mul_nonneg hm (sq_nonneg ‖k‖)]

/-- For a vanishing third mass the denominator is bounded below near zero momentum transfer. -/
lemma outerDelta_ge (hn : n ∈ nearRest) {m s : ℝ} (hm : 0 ≤ m) (hs : 0 < s) {u v : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    min 1 s / 2 ≤ outerDelta n restVec m s u v := by
  have h1 := half_sq_le_norm_outerN_sq hn zero_le_one hu.1 hv
  have e : u * v + u * (1 - v) * 1 = u := by ring
  rw [e, one_smul] at h1
  have h2 : 0 ≤ u * (1 - v) * m := mul_nonneg (mul_nonneg hu.1 (by linarith [hv.2])) hm
  have h3 : 0 ≤ 1 - u := by linarith [hu.2]
  have h4 : 0 < min 1 s := lt_min one_pos hs
  rw [outerDelta]
  nlinarith [min_le_left 1 s, mul_le_mul_of_nonneg_right (min_le_right 1 s) h3,
    mul_nonneg h4.le (sq_nonneg (1 - u)), mul_nonneg (sub_nonneg.2 (min_le_left 1 s)) (sq_nonneg u)]

omit [NormedAlgebra ℂ A] in
/-- A bound for the loop with two electron denominators. -/
lemma norm_photonReg_mul_le {K C : ℝ} (hK : 0 ≤ K) {k : E4}
    (hW : ‖photonReg lam L k‖ ≤ K * ((1 + ‖k‖ ^ 2) ^ 2)⁻¹) {x : A}
    (hx : ‖x‖ ≤ C * (1 + ‖k‖ ^ 2)) (hk : k ≠ 0) :
    ‖photonReg lam L k‖ * (‖shiftDen n 0 k‖⁻¹ * ‖shiftDen restVec 0 k‖⁻¹) * ‖x‖
      ≤ 2 * K * C * loopWeight n k := by
  have hC : 0 ≤ C := by
    by_contra h
    have : C * (1 + ‖k‖ ^ 2) < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (by positivity)
    linarith [norm_nonneg x]
  have h1 : (1 + ‖k‖ ^ 2)⁻¹ ≤ 2 * (1 + ‖k‖)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (‖k‖ - 1), norm_nonneg k]
  calc _ ≤ (K * ((1 + ‖k‖ ^ 2) ^ 2)⁻¹) * (‖shiftDen n 0 k‖⁻¹ * ‖shiftDen restVec 0 k‖⁻¹)
        * (C * (1 + ‖k‖ ^ 2)) := by gcongr
    _ = K * C * (‖shiftDen n 0 k‖⁻¹ * ‖shiftDen restVec 0 k‖⁻¹ * (1 + ‖k‖ ^ 2)⁻¹) := by field_simp
    _ ≤ K * C * (‖shiftDen n 0 k‖⁻¹ * ‖shiftDen restVec 0 k‖⁻¹ * (2 * (1 + ‖k‖)⁻¹)) := by gcongr
    _ = 2 * K * C * (‖shiftDen n 0 k‖⁻¹ * ‖shiftDen restVec 0 k‖⁻¹ * (1 + ‖k‖)⁻¹) := by ring
    _ ≤ _ := by gcongr; exact inv_mul_inv_le_loopWeight n k

/-- **The outer loop with two electron denominators.** -/
theorem hasMagneticPart_outer_zero [CompleteSpace A] (hn : n ∈ nearRest) (hl : 0 < lam)
    (hL : lam ≤ L) {Num : Fin 4 → QuadPoly A} {g : ℝ × ℝ → ℂ} (hg : Continuous g)
    (hv : ∀ q ∈ unitSq, HasMagneticPart γ n
      (fun μ => (Num μ).eval fun i => I * outerN n restVec q.1 q.2 i) (g q))
    (ht : HasMagneticPart γ n (fun μ => (Num μ).trace) 0) :
    HasMagneticPart γ n (fun μ => ∫ k : E4, (photonReg lam L k
        * (shiftDen n 0 k * shiftDen restVec 0 k)⁻¹) • (Num μ).eval fun i => (k i : ℂ))
      (Real.pi ^ 2 * ∫ q in unitSq, (q.1 : ℂ) * g q * invDelta n restVec 0 lam L q.1 q.2) := by
  have hpos : ∀ᶠ m : ℝ in 𝓝[>] 0, 0 < m := self_mem_nhdsWithin
  have hN := ne_zero_of_mem_nearRest hn
  have hL0 := hl.trans_le hL
  obtain ⟨K, hK0, hK⟩ := exists_norm_photonReg_le hl hL
  refine HasMagneticPart.of_tendsto (l := 𝓝[>] (0:ℝ)) (V := fun m μ => ∫ k : E4, (photonReg lam L k
        * (shiftDen n 0 k * shiftDen restVec m k)⁻¹) • (Num μ).eval fun i => (k i : ℂ))
    (g := fun m => Real.pi ^ 2 * ∫ q in unitSq, (q.1 : ℂ) * g q * invDelta n restVec m lam L q.1 q.2)
    (hpos.mono fun m hm => ?_) (fun μ => ?_) ?_
  · have := hasMagneticPart_outerRes (γ := γ) (n := n) (N₂ := restVec) hN hl hL hm hg hv ht
    simpa only [← integral_outer hl hL hm] using this
  · obtain ⟨C, hC⟩ := (Num μ).exists_norm_eval_le
    refine tendsto_integral_filter_of_dominated_convergence (fun k => 2 * K * C * loopWeight n k)
      ?_ ?_ ((integrable_loopWeight hn.1).const_mul _) ?_
    · exact Eventually.of_forall fun m => AEStronglyMeasurable.smul
        (Measurable.aestronglyMeasurable (by unfold photonReg shiftDen; fun_prop))
        (continuous_numEval (Num μ)).aestronglyMeasurable
    · filter_upwards [hpos] with m hm
      filter_upwards [Measure.ae_ne volume 0] with k hk
      refine le_trans ?_ (norm_photonReg_mul_le hK0 (hK k) (hC k) hk)
      have h1 := norm_shiftDen_mono restVec k hm.le
      have h2 : 0 < ‖shiftDen restVec 0 k‖ := norm_pos_iff.2 (shiftDen_ne_zero hk le_rfl)
      rw [norm_smul, norm_mul, norm_inv, norm_mul, mul_inv]
      gcongr
    · filter_upwards [Measure.ae_ne volume 0] with k hk
      have h1 := shiftDen_ne_zero hk (N := n) le_rfl
      have h2 := shiftDen_ne_zero hk (N := restVec) le_rfl
      have hc : Continuous fun m : ℝ => shiftDen restVec m k := by unfold shiftDen; fun_prop
      have hc' := ((continuous_const.mul hc).tendsto 0).inv₀ (mul_ne_zero h1 h2)
      exact ((hc'.const_mul _).smul_const _).mono_left nhdsWithin_le_nhds
  · set c := min 1 (lam ^ 2) / 2
    have hc : 0 < c := by have : 0 < min 1 (lam ^ 2) := lt_min one_pos (by positivity); positivity
    have hge : ∀ m, 0 ≤ m → ∀ q ∈ unitSq, c ≤ outerDelta n restVec m (lam ^ 2) q.1 q.2 :=
      fun m hm q hq => outerDelta_ge hn hm (by positivity) hq.1 hq.2
    have hge' : ∀ m, 0 ≤ m → ∀ q ∈ unitSq, 0 < outerDelta n restVec m (L ^ 2) q.1 q.2 :=
      fun m hm q hq => lt_of_lt_of_le (by
        have : 0 < min 1 (L ^ 2) := lt_min one_pos (by positivity)
        positivity) (outerDelta_ge hn hm (by positivity) hq.1 hq.2)
    have hKm : MeasurableSet unitSq := measurableSet_Icc.prod measurableSet_Icc
    refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
      (fun q => ‖(q.1 : ℂ) * g q‖ * c⁻¹) ?_ ?_ ?_ ?_)
    · refine Eventually.of_forall fun m => ((by fun_prop : Continuous fun q : ℝ × ℝ =>
        (q.1 : ℂ) * g q).aestronglyMeasurable).mul (Measurable.aestronglyMeasurable ?_)
      simp only [invDelta, outerDelta_eq]; fun_prop
    · filter_upwards [hpos] with m hm
      filter_upwards [ae_restrict_mem hKm] with q hq
      have h1 := invDelta_nonneg_le (N₂ := restVec) hN hl hL hm hq.1 hq.2
      rw [norm_mul _ ((_ : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg h1.1]
      gcongr
      exact h1.2.trans (inv_anti₀ hc (hge m hm.le q hq))
    · exact ((by fun_prop : Continuous fun q : ℝ × ℝ => ‖(q.1 : ℂ) * g q‖ * c⁻¹).continuousOn
        ).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    · filter_upwards [ae_restrict_mem hKm] with q hq
      have hc1 : ∀ s, Continuous fun m => outerDelta n restVec m s q.1 q.2 := fun s => by
        simp only [outerDelta]; fun_prop
      have h1 := ((hc1 (lam ^ 2)).tendsto 0).inv₀ (hc.trans_le (hge 0 le_rfl q hq)).ne'
      have h2 := ((hc1 (L ^ 2)).tendsto 0).inv₀ (hge' 0 le_rfl q hq).ne'
      exact (((continuous_ofReal.tendsto _).comp (h1.sub h2)).const_mul _).mono_left
        nhdsWithin_le_nhds

end KarplusKroll
