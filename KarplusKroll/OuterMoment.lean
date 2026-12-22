/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.OuterLoop
public import KarplusKroll.FormFactors
import KarplusKroll.ForMathlib.MeasureTheory.Integral.RadialMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The magnetic form factor as an integral over parameters

The diagrams IIc and IId contain an inner loop, which is an integral over parameters `p`. For each
`p` the outer loop has the photon, the outgoing electron and one denominator
`k² - 2iρ e·k + M` that depends on `p`. Here the loop integral is done first, and the magnetic form
factor becomes an integral of rational functions over parameters.

## Main statements

* `KarplusKroll.hasMagneticPart_outer`: the magnetic part of the outer loop.
* `KarplusKroll.integrable_outer_family`: a criterion for the exchange of the integrals.
-/

public section

open Complex MeasureTheory Set
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {n : E4} {lam L : ℝ}

/-- The unit square. -/
abbrev unitSq : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The difference of the inverse denominators for the two photon masses. -/
@[expose] noncomputable def invDelta (N₁ N₂ : E4) (M lam L u v : ℝ) : ℝ :=
  (outerDelta N₁ N₂ M (lam ^ 2) u v)⁻¹ - (outerDelta N₁ N₂ M (L ^ 2) u v)⁻¹

variable {N₁ N₂ : E4} {M : ℝ}

private lemma outerDelta_mono (hl : 0 < lam) (hL : lam ≤ L) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    outerDelta N₁ N₂ M (lam ^ 2) u v ≤ outerDelta N₁ N₂ M (L ^ 2) u v := by
  have h1 : 0 ≤ 1 - u := by linarith [hu.2]
  have h2 : lam ^ 2 ≤ L ^ 2 := by gcongr
  rw [outerDelta, outerDelta]; gcongr

/-- The regulator makes the difference smaller. -/
lemma invDelta_nonneg_le (hN : N₁ ≠ 0) (hl : 0 < lam) (hL : lam ≤ L) (hM : 0 < M) {u v : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ invDelta N₁ N₂ M lam L u v ∧
      invDelta N₁ N₂ M lam L u v ≤ (outerDelta N₁ N₂ M (lam ^ 2) u v)⁻¹ := by
  have h1 := outerDelta_pos (N₂ := N₂) hN hM (by positivity : 0 < lam ^ 2) hu hv
  have h2 := outerDelta_mono (N₁ := N₁) (N₂ := N₂) (M := M) (v := v) hl hL hu
  have h3 := inv_anti₀ h1 h2
  have h4 : 0 ≤ (outerDelta N₁ N₂ M (L ^ 2) u v)⁻¹ := inv_nonneg.2 (h1.le.trans h2)
  rw [invDelta]; constructor <;> linarith

private lemma integral_photonMass (hN : N₁ ≠ 0) (hl : 0 < lam) (hL : lam ≤ L) (hM : 0 < M)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    ∫ s in Icc (lam ^ 2) (L ^ 2), (1 - u) * (outerDelta N₁ N₂ M s u v ^ 2)⁻¹
      = invDelta N₁ N₂ M lam L u v := by
  have hle : lam ^ 2 ≤ L ^ 2 := by gcongr
  have hpos : ∀ s ∈ uIcc (lam ^ 2) (L ^ 2), outerDelta N₁ N₂ M s u v ≠ 0 := fun s hs => by
    rw [uIcc_of_le hle] at hs
    exact (outerDelta_pos hN hM ((by positivity : 0 < lam ^ 2).trans_le hs.1) hu hv).ne'
  have hd : ∀ s, HasDerivAt (fun s => outerDelta N₁ N₂ M s u v) (1 - u) s := fun s => by
    have := ((hasDerivAt_id s).const_mul (1 - u)).const_add
      (‖outerN N₁ N₂ u v‖ ^ 2 + u * (1 - v) * M)
    simp only [mul_one, id] at this
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [outerDelta]; ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => -(outerDelta N₁ N₂ M s u v)⁻¹)]
  · rw [invDelta]; ring
  · intro s hs
    convert ((hd s).inv (hpos s hs)).neg using 1
    rw [neg_div, neg_neg, div_eq_mul_inv]
  · refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (ContinuousOn.inv₀ ?_
      fun s hs => pow_ne_zero _ (hpos s hs)))
    exact (Continuous.pow (continuous_iff_continuousAt.2 fun s => (hd s).continuousAt) 2).continuousOn

/-- The integral over the photon mass. -/
private lemma integral_paramBox (hN : N₁ ≠ 0) (hl : 0 < lam) (hL : lam ≤ L) (hM : 0 < M)
    {g : ℝ × ℝ → ℂ} (hg : Continuous g) :
    IntegrableOn (fun w : ℝ × ℝ × ℝ => ((w.2.1 * (1 - w.2.1) : ℝ) : ℂ)
        * (((Real.pi ^ 2 * (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 ^ 2)⁻¹ : ℝ) : ℂ) * g w.2))
      (paramBox lam L) ∧
    ∫ w in paramBox lam L, ((w.2.1 * (1 - w.2.1) : ℝ) : ℂ)
        * (((Real.pi ^ 2 * (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 ^ 2)⁻¹ : ℝ) : ℂ) * g w.2)
      = (Real.pi ^ 2 : ℂ) * ∫ q in unitSq, (q.1 : ℂ) * g q * invDelta N₁ N₂ M lam L q.1 q.2 := by
  have hi : IntegrableOn (fun w : ℝ × ℝ × ℝ => ((w.2.1 * (1 - w.2.1) : ℝ) : ℂ)
        * (((Real.pi ^ 2 * (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 ^ 2)⁻¹ : ℝ) : ℂ) * g w.2))
      (paramBox lam L) := by
    refine ContinuousOn.integrableOn_compact (isCompact_paramBox _ _) ?_
    have hc : Continuous fun w : ℝ × ℝ × ℝ => outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 := by
      simp only [outerDelta_eq]; fun_prop
    have h1 : ContinuousOn (fun w : ℝ × ℝ × ℝ =>
        (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 ^ 2)⁻¹) (paramBox lam L) :=
      (hc.pow 2).continuousOn.inv₀ fun w hw => pow_ne_zero _ (outerDelta_pos hN hM
        ((by positivity : 0 < lam ^ 2).trans_le hw.1.1) hw.2.1 hw.2.2).ne'
    exact (by fun_prop : Continuous fun w : ℝ × ℝ × ℝ =>
      ((w.2.1 * (1 - w.2.1) : ℝ) : ℂ)).continuousOn.mul
        ((continuous_ofReal.comp_continuousOn (continuousOn_const.mul h1)).mul
          (hg.comp continuous_snd).continuousOn)
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul]
  unfold paramBox at hi ⊢
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q hq => ?_
  simp only
  have e : ∀ s : ℝ, ((q.1 * (1 - q.1) : ℝ) : ℂ)
      * (((Real.pi ^ 2 * (outerDelta N₁ N₂ M s q.1 q.2 ^ 2)⁻¹ : ℝ) : ℂ) * g q)
      = (Real.pi ^ 2 * (q.1 : ℂ) * g q)
        * (((1 - q.1) * (outerDelta N₁ N₂ M s q.1 q.2 ^ 2)⁻¹ : ℝ) : ℂ) := fun s => by
    push_cast; ring
  simp only [e]
  rw [integral_const_mul, integral_complex_ofReal, integral_photonMass hN hl hL hM hq.1 hq.2]
  ring

/-- The magnetic part of the outer loop for a fixed denominator. -/
lemma hasMagneticPart_outerRes [CompleteSpace A] (hN : N₁ ≠ 0) (hl : 0 < lam)
    (hL : lam ≤ L) (hM : 0 < M) {Num : Fin 4 → QuadPoly A} {g : ℝ × ℝ → ℂ} (hg : Continuous g)
    (hv : ∀ q ∈ unitSq, HasMagneticPart γ n
      (fun μ => (Num μ).eval fun i => I * outerN N₁ N₂ q.1 q.2 i) (g q))
    (ht : HasMagneticPart γ n (fun μ => (Num μ).trace) 0) :
    HasMagneticPart γ n (fun μ => ∫ w in paramBox lam L, outerRes N₁ N₂ M (Num μ) w)
      (Real.pi ^ 2 * ∫ q in unitSq, (q.1 : ℂ) * g q * invDelta N₁ N₂ M lam L q.1 q.2) := by
  obtain ⟨hi, he⟩ := integral_paramBox (N₂ := N₂) hN hl hL hM hg
  rw [← he]
  refine HasMagneticPart.integral ?_ (fun μ => ?_) hi
  · filter_upwards [ae_restrict_mem (measurableSet_paramBox lam L)] with w hw
    have h1 := ((hv w.2 hw.2).smul ((Real.pi ^ 2
      * (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 ^ 2)⁻¹ : ℝ) : ℂ)).smul
        ((w.2.1 * (1 - w.2.1) : ℝ) : ℂ)
    have h2 := (ht.smul ((Real.pi ^ 2 / 2
      * (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2)⁻¹ : ℝ) : ℂ)).smul ((w.2.1 * (1 - w.2.1) : ℝ) : ℂ)
    exact (h1.add h2).congr (by ring)
  · exact (continuousOn_outerRes hN hl hM _).integrableOn_compact (isCompact_paramBox _ _)

/-- **The magnetic part of the outer loop.** The inner loop is an integral over parameters `p` with
weight `c p` and the denominator `k² - 2i N₂(p)·k + M(p)`, and the numerator is a quadratic
polynomial in `k`. -/
theorem hasMagneticPart_outer [CompleteSpace A] {P : Type*} [MeasurableSpace P] {ν : Measure P}
    [SFinite ν] (hn : n ≠ 0) (hl : 0 < lam) (hL : lam ≤ L) {M : P → ℝ} {N₂ : P → E4}
    (hM : ∀ᵐ p ∂ν, 0 < M p) {c : P → ℂ} {Num : P → Fin 4 → QuadPoly A} {g : P → ℝ × ℝ → ℂ}
    (hj : ∀ μ, Integrable (fun x : E4 × P => c x.2 •
      (photonReg lam L x.1 * (shiftDen n 0 x.1 * shiftDen (N₂ x.2) (M x.2) x.1)⁻¹)
        • (Num x.2 μ).eval fun i => (x.1 i : ℂ)) (volume.prod ν))
    (hg : ∀ p, Continuous (g p))
    (hv : ∀ᵐ p ∂ν, ∀ q ∈ unitSq, HasMagneticPart γ n
      (fun μ => (Num p μ).eval fun i => I * outerN n (N₂ p) q.1 q.2 i) (g p q))
    (ht : ∀ᵐ p ∂ν, HasMagneticPart γ n (fun μ => (Num p μ).trace) 0)
    (hi : Integrable (fun p => c p * ∫ q in unitSq, (q.1 : ℂ) * g p q
      * invDelta n (N₂ p) (M p) lam L q.1 q.2) ν) :
    HasMagneticPart γ n (fun μ => ∫ k : E4, ∫ p, c p •
        (photonReg lam L k * (shiftDen n 0 k * shiftDen (N₂ p) (M p) k)⁻¹)
          • ((Num p μ).eval fun i => (k i : ℂ)) ∂ν)
      (Real.pi ^ 2 * ∫ p, c p * (∫ q in unitSq, (q.1 : ℂ) * g p q
        * invDelta n (N₂ p) (M p) lam L q.1 q.2) ∂ν) := by
  have e : ∀ μ, ∫ k : E4, ∫ p, c p •
        (photonReg lam L k * (shiftDen n 0 k * shiftDen (N₂ p) (M p) k)⁻¹)
          • ((Num p μ).eval fun i => (k i : ℂ)) ∂ν
      = ∫ p, (∫ k : E4, c p •
        (photonReg lam L k * (shiftDen n 0 k * shiftDen (N₂ p) (M p) k)⁻¹)
          • ((Num p μ).eval fun i => (k i : ℂ))) ∂ν := fun μ => integral_integral_swap (hj μ)
  simp only [e]
  rw [← integral_const_mul]
  refine HasMagneticPart.integral ?_ (fun μ => (hj μ).integral_prod_right) (hi.const_mul _)
  filter_upwards [hM, hv, ht] with p hM hv ht
  have h := (hasMagneticPart_outerRes (γ := γ) (n := n) hn hl hL hM (hg p) hv ht).smul (c p)
  have e' : (fun μ => ∫ k : E4, c p •
        (photonReg lam L k * (shiftDen n 0 k * shiftDen (N₂ p) (M p) k)⁻¹)
          • ((Num p μ).eval fun i => (k i : ℂ)))
      = c p • fun μ => ∫ w in paramBox lam L, outerRes n (N₂ p) (M p) (Num p μ) w := by
    funext μ
    rw [Pi.smul_apply, ← integral_outer hl hL hM, integral_smul]
  rw [e']
  exact h.congr (by ring)

/-! ## Bounds for the exchange of the integrals -/

/-- The regularized photon propagator decreases like `k⁻⁴`. -/
lemma exists_norm_photonReg_le (hl : 0 < lam) (hL : lam ≤ L) :
    ∃ K, 0 ≤ K ∧ ∀ k : E4, ‖photonReg lam L k‖ ≤ K * ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ := by
  set m := min 1 (lam ^ 2)
  have hm : 0 < m := lt_min one_pos (by positivity)
  have hle : lam ^ 2 ≤ L ^ 2 := by gcongr
  have h3 : 0 ≤ L ^ 2 - lam ^ 2 := by linarith
  refine ⟨(L ^ 2 - lam ^ 2) * (m ^ 2)⁻¹, by positivity, fun k => ?_⟩
  set r := ‖k‖ ^ 2
  have hr : 0 ≤ r := sq_nonneg _
  have h1 : 0 < r + lam ^ 2 := by positivity
  have h2 : 0 < r + L ^ 2 := by linarith
  have h4 : m * (1 + r) ≤ r + lam ^ 2 := by
    nlinarith [min_le_left 1 (lam ^ 2), min_le_right 1 (lam ^ 2)]
  have h5 : m * (1 + r) ≤ r + L ^ 2 := by linarith
  have e : (r + lam ^ 2)⁻¹ - (r + L ^ 2)⁻¹
      = (L ^ 2 - lam ^ 2) * ((r + lam ^ 2) * (r + L ^ 2))⁻¹ := by field_simp; ring
  rw [photonReg, Complex.norm_real, e, Real.norm_of_nonneg (by positivity)]
  calc (L ^ 2 - lam ^ 2) * ((r + lam ^ 2) * (r + L ^ 2))⁻¹
      ≤ (L ^ 2 - lam ^ 2) * ((m * (1 + r)) * (m * (1 + r)))⁻¹ := by gcongr
    _ = _ := by field_simp

/-- `‖k‖⁻³ (1 + ‖k‖²)⁻¹` is integrable over `ℝ⁴`. -/
lemma integrable_norm_inv_cube : Integrable fun k : E4 => (‖k‖ ^ 3)⁻¹ * (1 + ‖k‖ ^ 2)⁻¹ := by
  refine (integrable_fun_norm_addHaar volume
    (f := fun r : ℝ => (r ^ 3)⁻¹ * (1 + r ^ 2)⁻¹)).2 ?_
  refine (integrable_inv_one_add_sq.integrableOn (s := Ioi 0)).congr_fun (fun r hr => ?_)
    measurableSet_Ioi
  have hr' : (0:ℝ) < r := hr
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  norm_num; field_simp

lemma shiftDen_ne_zero {k : E4} (hk : k ≠ 0) {N : E4} {m : ℝ} (hm : 0 ≤ m) :
    shiftDen N m k ≠ 0 := fun h => by
  have := congrArg re h
  rw [shiftDen_re, zero_re] at this
  have : 0 < ‖k‖ := norm_pos_iff.2 hk
  nlinarith [sq_pos_of_pos this]

/-- The joint integrand of the loop momentum and the parameters is integrable if the weight
compensates the inner denominator up to a factor `‖k‖⁻¹`. -/
lemma integrable_outer_family {F : Type*} [NormedAddCommGroup F] {P : Type*} [MeasurableSpace P]
    {ν : Measure P} [SFinite ν] (hl : 0 < lam) (hL : lam ≤ L) {Φ : E4 × P → F} {d : E4 → ℂ}
    (hΦ : AEStronglyMeasurable (fun x : E4 × P => (photonReg lam L x.1 * (d x.1)⁻¹ : ℂ))
      (volume.prod ν))
    (hΦ' : AEStronglyMeasurable Φ (volume.prod ν)) (hd : ∀ k, ‖k‖ ^ 2 ≤ ‖d k‖) {b : P → ℝ}
    (hb : Integrable b ν)
    (hle : ∀ᵐ p ∂ν, ∀ k : E4, k ≠ 0 → ‖Φ (k, p)‖ ≤ b p * (‖k‖⁻¹ * (1 + ‖k‖ ^ 2))) [NormedSpace ℂ F] :
    Integrable (fun x : E4 × P => (photonReg lam L x.1 * (d x.1)⁻¹ : ℂ) • Φ x)
      (volume.prod ν) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_photonReg_le hl hL
  refine ((integrable_norm_inv_cube.const_mul K).mul_prod hb).mono' (hΦ.smul hΦ') ?_
  have h0 : ∀ᵐ x : E4 × P ∂(volume.prod ν), x.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)
  filter_upwards [h0, Measure.quasiMeasurePreserving_snd.ae hle] with x hx h
  have hk := norm_pos_iff.2 hx
  have h1 := h x.1 hx
  have h2 := hK x.1
  have hd' : 0 < ‖d x.1‖ := (by positivity : 0 < ‖x.1‖ ^ 2).trans_le (hd x.1)
  rw [norm_smul, norm_mul, norm_inv]
  calc ‖photonReg lam L x.1‖ * ‖d x.1‖⁻¹ * ‖Φ x‖
      ≤ (K * ((1 + ‖x.1‖ ^ 2) ^ 2)⁻¹) * (‖x.1‖ ^ 2)⁻¹
          * (b x.2 * (‖x.1‖⁻¹ * (1 + ‖x.1‖ ^ 2))) := by
        gcongr
        exact hd _
    _ = _ := by field_simp

end KarplusKroll
