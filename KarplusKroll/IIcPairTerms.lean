/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcSimpleTerms
public import KarplusKroll.MergeParameters

/-!
# Diagram IIc: the terms with both electron propagators

The second electron and the inner loop are combined with a Feynman parameter `t`. Together with the
parameters `U, w` of the outer loop and `p = (u, v)` of the inner loop the magnetic part is an
integral over five parameters. The bound is uniform in the photon mass and near zero momentum
transfer.

## Main statements

* `KarplusKroll.hasMagneticPart_termPair`: the magnetic part for a photon of mass `s`.
* `KarplusKroll.isMagneticMoment_pair_fixed`: the moment for a photon of fixed mass.
* `KarplusKroll.isMagneticMoment_pair_regulator`: the regulator photon does not contribute.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {n : E4} {lam s : ℝ}
  {a b : ℝ × ℝ → ℝ} {Ca Cb : ℝ}

/-- The measure for the parameters `((u, v), t), (U, w)`. -/
noncomputable abbrev pairMeasure : Measure (((ℝ × ℝ) × ℝ) × ℝ × ℝ) :=
  ((volume.restrict unitSq).prod (volume.restrict (Icc 0 1))).prod (volume.restrict unitSq)

/-- The last denominator for the parameters `((u, v), t), (U, w)`. -/
@[expose] noncomputable def pairDelta (lam s : ℝ) (n : E4) (x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ) : ℝ :=
  outerDelta n ((x.1.2 + (1 - x.1.2) * rhoC x.1.1) • restVec) ((1 - x.1.2) * massC lam x.1.1) (s ^ 2)
    x.2.1 x.2.2

/-- The momentum fraction for the parameters `((u, v), t), (U, w)`. -/
@[expose] noncomputable def pairC (x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ) : ℝ :=
  x.2.1 * x.2.2 + x.2.1 * (1 - x.2.2) * (x.1.2 + (1 - x.1.2) * rhoC x.1.1)

/-- The magnetic part of the numerator. -/
@[expose] noncomputable def pairNum (n : E4) (a b : ℝ × ℝ → ℝ) (x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ) : ℝ :=
  a x.1.1 * (2 * pairC x * (1 - pairC x))
    + b x.1.1 * (2 * (x.2.1 * x.2.2) * (1 - x.2.1 * x.2.2) * (1 - ⟪n, restVec⟫))

/-- The integrand of the magnetic part. -/
@[expose] noncomputable def pairMag (lam s : ℝ) (n : E4) (a b : ℝ × ℝ → ℝ)
    (x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ) : ℝ :=
  coefC x.1.1 * (x.2.1 ^ 2 * (1 - x.2.2) * (pairNum n a b x * (pairDelta lam s n x ^ 2)⁻¹
    + b x.1.1 * (pairDelta lam s n x)⁻¹))

/-- The integrable function that bounds the magnetic part. -/
@[expose] noncomputable def pairBound (x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ) : ℝ :=
  (1 - x.2.2) • ((1 - (1 - x.2.2) * (1 - x.1.2))⁻¹
    * cubeBound (x.1.1, x.2.1, (1 - x.2.2) * (1 - x.1.2)))

lemma ae_pair : ∀ᵐ x ∂pairMeasure,
    x.1.1 ∈ openSq ∧ x.1.2 ∈ Ioo (0:ℝ) 1 ∧ x.2 ∈ openSq := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae ae_mem_unitSq), Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioo), Measure.quasiMeasurePreserving_snd.ae
    ae_mem_unitSq] with x h1 h2 h3 using ⟨h1, h2, h3⟩

lemma integrable_pairBound : Integrable pairBound pairMeasure := by
  refine integrable_merge (ν := volume.restrict unitSq)
    (F := fun x : (ℝ × ℝ) × ℝ × ℝ => (1 - x.2.2)⁻¹ * cubeBound x) ?_
  have h : Integrable cubeBound ((volume.restrict unitSq).prod (volume.restrict unitSq)) := by
    rw [← volume_restrict_openCube]; exact integrableOn_cubeBound
  refine h.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_mem_unitSq] with x hx
  have : 1 - x.2.2 ≠ 0 := by have := hx.2.2; exact (by linarith : 0 < 1 - x.2.2).ne'
  rw [smul_eq_mul, mul_inv_cancel_left₀ this]

lemma merged_mem {t w : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) :
    (1 - w) * (1 - t) ∈ Ioo (0:ℝ) 1 := by
  have h1 : 0 < 1 - w := by linarith [hw.2]
  have h2 : 0 < 1 - t := by linarith [ht.2]
  exact ⟨by positivity, by nlinarith [hw.1, ht.1]⟩

lemma pairC_eq {x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ} (hp : x.1.1 ∈ openSq) :
    pairC x = x.2.1 * inC x.1.1.1 x.1.1.2 ((1 - x.2.2) * (1 - x.1.2)) := outer_fraction hp _ _ _

lemma pairDelta_pos (hl : 0 < lam) (hs : 0 < s) (hn : n ∈ nearRest) {x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ}
    (h1 : x.1.1 ∈ openSq) (h2 : x.1.2 ∈ Ioo (0:ℝ) 1) (h3 : x.2 ∈ openSq) :
    0 < pairDelta lam s n x :=
  outerDelta_pos (ne_zero_of_mem_nearRest hn)
    (mul_pos (by linarith [h2.2]) (massC_pos hl h1)) (by positivity) ⟨h3.1.1.le, h3.1.2.le⟩
    ⟨h3.2.1.le, h3.2.2.le⟩

/-- The uniform bound. -/
private lemma norm_pairMag_le (hl : 0 < lam) (hs : 0 < s) (hn : n ∈ nearRest)
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (ha : ∀ p ∈ openSq, |a p| ≤ Ca)
    (hb : ∀ p ∈ openSq, |b p| ≤ Cb * (1 - p.1)) {x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ}
    (h1 : x.1.1 ∈ openSq) (h2 : x.1.2 ∈ Ioo (0:ℝ) 1) (h3 : x.2 ∈ openSq) :
    ‖pairMag lam s n a b x‖ ≤ (4 * Ca + 5 * Cb) * pairBound x := by
  have hD0 := pairDelta_pos hl hs hn h1 h2 h3
  have hle := le_outerDelta (lam := lam) hn h1 ⟨h2.1.le, h2.2.le⟩ ⟨h3.1.1.le, h3.1.2.le⟩
    ⟨h3.2.1.le, h3.2.2.le⟩ s
  have hy := merged_mem h2 h3.2
  have hc := pairC_eq h1
  have ha' := ha _ h1
  have hb' := hb _ h1
  obtain ⟨⟨⟨u, v⟩, t⟩, U, w⟩ := x
  simp only [pairMag, pairNum, pairBound] at *
  set Δ := pairDelta lam s n (((u, v), t), (U, w))
  set y := (1 - w) * (1 - t)
  change _ ≤ 2 * (v * (1 - u * v) * Δ) at hle
  set c := pairC (((u, v), t), (U, w))
  obtain ⟨c1, c2, c3, c4⟩ := inC_bounds h1.1 h1.2 hy
  obtain ⟨s1, -, -, s4⟩ := one_sub_mul_bounds h1.1 h1.2
  have b1 := bound_one h1.1 h1.2 h3.1 hy hle
  have b2 := bound_two h1.1 h1.2 h3.1 hy hle
  have hB := cubeBound_nonneg ((u, v), (U, y))
  set B := cubeBound ((u, v), (U, y))
  set c₀ := inC u v y
  have hu := h1.1.1; have hu1 : 0 < 1 - u := by linarith [h1.1.2]
  have hv := h1.2.1; have hU := h3.1.1; have hU1 := h3.1.2
  have hw := h3.2.1; have hw1 : 0 < 1 - w := by linarith [h3.2.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  simp only at hu hv hU hU1 hw s1 s4
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := by rw [hc]; nlinarith
  -- the fraction of the outgoing electron
  have hα : U * w ≤ c := by
    have : 0 ≤ U * (1 - w) * (t + (1 - t) * rhoC (u, v)) :=
      mul_nonneg (by positivity) (add_nonneg h2.1.le
        (mul_nonneg (by linarith [h2.2]) (rhoC_nonneg h1)))
    have e : c = U * w + U * (1 - w) * (t + (1 - t) * rhoC (u, v)) := rfl
    linarith
  have hα0 : 0 < U * w := by positivity
  have hζ : |1 - ⟪n, restVec⟫| ≤ 1 := by
    have h5 := abs_real_inner_le_norm n restVec
    rw [hn.1, norm_restVec, one_mul] at h5
    rw [abs_le]; constructor <;> linarith [hn.2, abs_le.1 h5]
  have hNum : |a (u, v) * (2 * c * (1 - c)) + b (u, v) * (2 * (U * w) * (1 - U * w)
      * (1 - ⟪n, restVec⟫))| ≤ (2 * Ca + 2 * Cb) * c := by
    refine (abs_add_le _ _).trans ?_
    have e1 : |2 * c * (1 - c)| ≤ 2 * c := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]; nlinarith
    have e2 : |2 * (U * w) * (1 - U * w) * (1 - ⟪n, restVec⟫)| ≤ 2 * c := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (by linarith) : 0 ≤ 2 * (U * w) * (1 - U * w))]
      calc _ ≤ 2 * (U * w) * (1 - U * w) * 1 := by
            have : 0 ≤ 2 * (U * w) * (1 - U * w) := mul_nonneg (by positivity) (by linarith)
            gcongr
        _ ≤ 2 * c := by nlinarith
    have e3 : |b (u, v)| ≤ Cb := hb'.trans (by nlinarith)
    rw [abs_mul (a _), abs_mul (b _)]
    calc _ ≤ Ca * (2 * c) + Cb * (2 * c) := by gcongr
      _ = _ := by ring
  have hvs : 0 < v * (1 - u * v) := by positivity
  -- the two bounds without the factor `1 - y`
  have b2' : U ^ 3 * c₀ * (v * (1 - u * v)) / (v * (1 - u * v) * Δ) ^ 2 ≤ 2 * ((1 - y)⁻¹ * B) := by
    have e : U ^ 3 * c₀ * (v * (1 - u * v)) / (v * (1 - u * v) * Δ) ^ 2 = (1 - y)⁻¹
        * ((1 - y) * U ^ 3 * c₀ * (v * (1 - u * v)) / (v * (1 - u * v) * Δ) ^ 2) := by field_simp
    rw [e]
    calc _ ≤ (1 - y)⁻¹ * (2 * B) := by gcongr
      _ = _ := by ring
  have b1' : U * (1 - u) / (v * (1 - u * v) * Δ) ≤ (1 - y)⁻¹ * B := by
    refine b1.trans (le_mul_of_one_le_left hB ?_)
    exact (one_le_inv₀ hy1).2 (by linarith [hy.1])
  have hcoef : 0 < coefC (u, v) := coefC_pos h1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hcoef,
    abs_of_nonneg (by positivity : 0 ≤ U ^ 2 * (1 - w))]
  calc _ ≤ coefC (u, v) * (U ^ 2 * (1 - w) * ((2 * Ca + 2 * Cb) * c * (Δ ^ 2)⁻¹
        + Cb * (1 - u) * Δ⁻¹)) := by
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Δ ^ 2)⁻¹),
          abs_of_nonneg (by positivity : 0 ≤ Δ⁻¹)]
        gcongr
    _ = (1 - w) * ((2 * Ca + 2 * Cb) * (U ^ 3 * c₀ * (v * (1 - u * v)) / (v * (1 - u * v) * Δ) ^ 2)
        + Cb * U * (U * (1 - u) / (v * (1 - u * v) * Δ))) := by
        rw [hc, coefC]; field_simp
    _ ≤ (1 - w) * ((2 * Ca + 2 * Cb) * (2 * ((1 - y)⁻¹ * B)) + Cb * 1 * ((1 - y)⁻¹ * B)) := by
        gcongr
    _ = _ := by rw [smul_eq_mul]; ring

lemma measurable_pairDelta (lam s : ℝ) (n : E4) : Measurable (pairDelta lam s n) := by
  have h1 := measurable_rhoC; have h2 := measurable_massC lam
  unfold pairDelta outerDelta outerN; fun_prop

lemma measurable_pairMag (lam s : ℝ) (n : E4) (ha : Measurable a) (hb : Measurable b) :
    Measurable (pairMag lam s n a b) := by
  have h1 := measurable_rhoC; have h2 := measurable_coefC
  have h3 := measurable_pairDelta lam s n
  unfold pairMag pairNum pairC; fun_prop

lemma integrable_pairMag (hl : 0 < lam) (hs : 0 < s) (hn : n ∈ nearRest) (ham : Measurable a)
    (hbm : Measurable b) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (ha : ∀ p ∈ openSq, |a p| ≤ Ca)
    (hb : ∀ p ∈ openSq, |b p| ≤ Cb * (1 - p.1)) : Integrable (pairMag lam s n a b) pairMeasure :=
  (integrable_pairBound.const_mul (4 * Ca + 5 * Cb)).mono'
    (measurable_pairMag lam s n ham hbm).aestronglyMeasurable
    (ae_pair.mono fun _ hx => norm_pairMag_le hl hs hn hCa hCb ha hb hx.1 hx.2.1 hx.2.2)

lemma norm_photon_le (hs : 0 < s) (k : E4) :
    ‖photon s k‖ ≤ (min 1 (s ^ 2))⁻¹ * (1 + ‖k‖ ^ 2)⁻¹ := by
  rw [photon, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_add_sq_le hs _

/-- **The magnetic part of the terms with both electron propagators**, for a photon of mass `s`. -/
theorem hasMagneticPart_termPair [CompleteSpace A] (h : EuclideanGamma γ) (hl : 0 < lam)
    (hs : 0 < s) (hn : n ∈ nearRest) (ham : Measurable a) (hbm : Measurable b) (hCa : 0 ≤ Ca)
    (hCb : 0 ≤ Cb) (ha : ∀ p ∈ openSq, |a p| ≤ Ca) (hb : ∀ p ∈ openSq, |b p| ≤ Cb * (1 - p.1)) :
    (∀ μ, Integrable (fun x : E4 × ℝ × ℝ => termPair γ (photon s) lam n a b x μ)
      (volume.prod (volume.restrict unitSq))) ∧
    HasMagneticPart γ n (fun μ => ∫ k : E4, ∫ p, termPair γ (photon s) lam n a b (k, p) μ
        ∂(volume.restrict unitSq))
      ((Real.pi ^ 2 * ∫ x, pairMag lam s n a b x ∂pairMeasure : ℝ) : ℂ) := by
  obtain ⟨K, hK, hd⟩ := exists_coefC_mul_le hl
  choose C hC hN using exists_numPair_le γ n
  have hmag := integrable_pairMag hl hs hn ham hbm hCa hCb ha hb
  set g : (ℝ × ℝ) × ℝ → ℂ := fun x => ((Real.pi ^ 2 * ∫ q in unitSq,
    q.1 ^ 2 * (1 - q.2) * (pairNum n a b (x, q) * (pairDelta lam s n (x, q) ^ 2)⁻¹
      + b x.1 * (pairDelta lam s n (x, q))⁻¹) : ℝ) : ℂ)
  have eg : ∀ x, (coefC x.1 : ℂ) * g x
      = ((Real.pi ^ 2 * ∫ q in unitSq, pairMag lam s n a b (x, q) : ℝ) : ℂ) := fun x => by
    simp only [g, pairMag]
    rw [integral_const_mul]; push_cast; ring
  have hgi : Integrable (fun x => (coefC x.1 : ℂ) * g x)
      ((volume.restrict unitSq).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    simp only [eg]
    exact (hmag.integral_prod_left.const_mul _).ofReal
  have hmain := hasMagneticPart_pair (γ := γ) (n := n) (ν := volume.restrict unitSq) hn.1
    (W := photon s) (by unfold photon; fun_prop) (measurable_massC lam) measurable_rhoC
    (ae_mem_unitSq.mono fun p hp => massC_pos hl hp)
    (ae_mem_unitSq.mono fun p hp => rhoC_nonneg hp) (c := fun p => (coefC p : ℂ))
    (Num := fun p μ => numPair γ n (a p) (b p) μ)
    (fun μ => AEStronglyMeasurable.smul
      ((Complex.measurable_ofReal.comp (measurable_coefC.comp measurable_snd)).aestronglyMeasurable)
      (sm_numPair n ham hbm μ))
    integrable_innerBound (C := fun μ => (min 1 (s ^ 2))⁻¹ * ((Ca + Cb) * C μ) * K) ?_ (g := g) ?_ hgi
  · refine ⟨hmain.1, hmain.2.congr ?_⟩
    simp only [eg]
    rw [integral_complex_ofReal, integral_const_mul, ← integral_prod _ hmag]
  · intro μ
    filter_upwards [ae_mem_unitSq] with p hp k _
    have h1 := norm_photon_le hs k
    have h2 := hd p hp k
    have h3 := hN μ (a p) (b p) k
    have hb1 : |b p| ≤ Cb := (hb p hp).trans (by nlinarith [hp.1.1])
    have h4 : |a p| + |b p| ≤ Ca + Cb := add_le_add (ha p hp) hb1
    have h5 : 0 < min 1 (s ^ 2) := lt_min one_pos (by positivity)
    have h6 := hC μ
    have h7 := innerBound_nonneg p
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (coefC_pos hp).le]
    calc _ = ‖photon s k‖ * ‖(numPair γ n (a p) (b p) μ).eval fun i => (k i : ℂ)‖
          * (coefC p * ‖denC lam p k‖⁻¹) := by rw [denC]; ring
      _ ≤ (min 1 (s ^ 2))⁻¹ * (1 + ‖k‖ ^ 2)⁻¹ * ((Ca + Cb) * C μ * (1 + ‖k‖ ^ 2))
          * (K * innerBound p * (1 + ‖k‖)⁻¹) := by
          have := (coefC_pos hp).le
          gcongr
          exact h3.trans (by gcongr)
      _ = _ := by field_simp
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_mem_unitSq,
      Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioo] with x hx ht
    have hM : 0 < (1 - x.2) * massC lam x.1 := mul_pos (by linarith [ht.2]) (massC_pos hl hx)
    have h1 := hasMagneticPart_outer_sq_photon (γ := γ) (n := n) (ne_zero_of_mem_nearRest hn) hs hM
      (N₂ := (x.2 + (1 - x.2) * rhoC x.1) • restVec) (Num := numPair γ n (a x.1) (b x.1))
      (g := fun q => ((pairNum n a b (x, q) : ℝ) : ℂ)) (τ := ((2 * b x.1 : ℝ) : ℂ))
      (continuous_ofReal.comp (by simp only [pairNum, pairC]; fun_prop))
      (fun q _ => hasMagneticPart_numPair h hn.1 (a x.1) (b x.1) _ q.1 q.2)
      (trace_numPair h n _ _)
    refine HasMagneticPart.congr (V := _) h1 ?_
    simp only [g]
    push_cast
    rw [← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [pairDelta]
    push_cast; ring

/-! ## A photon of fixed mass -/

/-- The integrand of the pair terms as a function of `((u, v), (U, y))`. -/
@[expose] noncomputable def kerPair (lam : ℝ) (a b : ℝ × ℝ → ℝ) (x : (ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  -(x.2.1 ^ 2 * (a x.1 * (x.2.1 * inC x.1.1 x.1.2 x.2.2) * (1 - x.2.1 * inC x.1.1 x.1.2 x.2.2)
      * (x.1.2 * (1 - x.1.1 * x.1.2)) / inDel lam x.1.1 x.1.2 x.2.1 x.2.2 ^ 2
    + b x.1 / (2 * inDel lam x.1.1 x.1.2 x.2.1 x.2.2)))

private lemma pairMag_restVec {x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ} (h1 : x.1.1 ∈ openSq) :
    pairMag lam lam restVec a b x
      = -2 * ((1 - x.2.2) • kerPair lam a b (x.1.1, x.2.1, (1 - x.2.2) * (1 - x.1.2))) := by
  have e1 := outerDelta_restVec (lam := lam) h1 x.1.2 x.2.1 x.2.2
  have hs := (one_sub_mul_bounds h1.1 h1.2).1.ne'
  have hv := h1.2.1.ne'
  have e2 : pairDelta lam lam restVec x = inDel lam x.1.1.1 x.1.1.2 x.2.1
      ((1 - x.2.2) * (1 - x.1.2)) / (x.1.1.2 * (1 - x.1.1.1 * x.1.1.2)) := by
    rw [← e1, mul_div_cancel_left₀ _ (mul_ne_zero hv hs)]; rfl
  have e3 : ⟪restVec, restVec⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_restVec]; norm_num
  rw [pairMag, pairNum, pairC_eq h1, e2, e3, kerPair, coefC, smul_eq_mul]
  simp only
  generalize inDel lam x.1.1.1 x.1.1.2 x.2.1 ((1 - x.2.2) * (1 - x.1.2)) = D
  generalize 1 - x.1.1.1 * x.1.1.2 = S at hs ⊢
  rcases eq_or_ne D 0 with rfl | hD
  · simp
  field_simp
  ring

lemma integral_pairMag_restVec
    (hi : IntegrableOn (fun x => (1 - x.2.2) * kerPair lam a b x) openCube) :
    ∫ x, pairMag lam lam restVec a b x ∂pairMeasure
      = -2 * ∫ x in openCube, (1 - x.2.2) * kerPair lam a b x := by
  have e : ∀ᵐ x ∂pairMeasure, pairMag lam lam restVec a b x = -2 * ((1 - x.2.2)
      • kerPair lam a b (x.1.1, x.2.1, (1 - x.2.2) * (1 - x.1.2))) :=
    ae_pair.mono fun x hx => pairMag_restVec hx.1
  rw [IntegrableOn, volume_restrict_openCube] at hi
  rw [integral_congr_ae e, integral_const_mul, volume_restrict_openCube,
    integral_merge (F := kerPair lam a b) (ν := volume.restrict unitSq) hi]
  rfl

/-- The limit of zero momentum transfer of the last denominator. -/
lemma tendsto_pairDelta (lam s : ℝ) (x : ((ℝ × ℝ) × ℝ) × ℝ × ℝ) :
    Tendsto (fun n => pairDelta lam s n x) softLimit (𝓝 (pairDelta lam s restVec x)) := by
  have hc : Continuous fun n : E4 => pairDelta lam s n x := by
    simp only [pairDelta, outerDelta, outerN]; fun_prop
  exact (hc.tendsto restVec).mono_left nhdsWithin_le_nhds

/-- **The pair terms for a photon of fixed mass.** -/
theorem isMagneticMoment_pair_fixed [CompleteSpace A] (h : EuclideanGamma γ) (hl : 0 < lam)
    (ham : Measurable a) (hbm : Measurable b) (hCa : 0 ≤ Ca)
    (hCb : 0 ≤ Cb) (ha : ∀ p ∈ openSq, |a p| ≤ Ca) (hb : ∀ p ∈ openSq, |b p| ≤ Cb * (1 - p.1))
    (hi : IntegrableOn (fun x => (1 - x.2.2) * kerPair lam a b x) openCube) :
    IsMagneticMoment γ (fun _ n μ => ∫ k : E4, ∫ p, termPair γ (photon lam) lam n a b (k, p) μ
        ∂(volume.restrict unitSq))
      ((4 * Real.pi ^ 2 * ∫ x in openCube, (1 - x.2.2) * kerPair lam a b x : ℝ) : ℂ) := by
  have hmain := IsMagneticMoment.of_integral (γ := γ) h (κ := pairMeasure)
    (V := fun _ n μ => ∫ k : E4, ∫ p, termPair γ (photon lam) lam n a b (k, p) μ
        ∂(volume.restrict unitSq)) (L₀ := 0)
    (Ψ := fun _ n x => ((Real.pi ^ 2 * pairMag lam lam n a b x : ℝ) : ℂ))
    (Ψ₀ := fun n x => ((Real.pi ^ 2 * pairMag lam lam n a b x : ℝ) : ℂ))
    (b := fun x => Real.pi ^ 2 * ((4 * Ca + 5 * Cb) * pairBound x)) ?_ ?_
    ((integrable_pairBound.const_mul _).const_mul _) ?_ ?_ ?_
  · refine hmain.congr_value ?_
    rw [integral_complex_ofReal, integral_const_mul, integral_pairMag_restVec hi]
    push_cast; ring
  · intro n hn _ _
    refine (hasMagneticPart_termPair h hl hl hn ham hbm hCa hCb ha hb).2.congr ?_
    rw [integral_complex_ofReal, integral_const_mul]
  · intro _ n
    exact (Complex.measurable_ofReal.comp
      ((measurable_pairMag lam lam n ham hbm).const_mul _)).aestronglyMeasurable
  · intro n hn _ _
    filter_upwards [ae_pair] with x hx
    rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity)]
    have := norm_pairMag_le hl hl hn hCa hCb ha hb hx.1 hx.2.1 hx.2.2
    gcongr
  · exact fun n _ => ae_of_all _ fun x => tendsto_const_nhds
  · filter_upwards [ae_pair] with x hx
    have h1 := tendsto_pairDelta lam lam x
    have h2 := (pairDelta_pos hl hl restVec_mem_nearRest hx.1 hx.2.1 hx.2.2).ne'
    have h3 : Tendsto (fun n => pairNum n a b x) softLimit (𝓝 (pairNum restVec a b x)) := by
      have hc : Continuous fun n : E4 => pairNum n a b x := by
        simp only [pairNum]; fun_prop
      exact (hc.tendsto restVec).mono_left nhdsWithin_le_nhds
    refine (continuous_ofReal.tendsto _).comp (Tendsto.const_mul _ ?_)
    exact ((((h3.mul ((h1.pow 2).inv₀ (pow_ne_zero 2 h2))).add
      ((h1.inv₀ h2).const_mul _)).const_mul _).const_mul _)

/-- **The regulator photon** does not contribute for a bounded numerator. -/
theorem isMagneticMoment_pair_regulator [CompleteSpace A] (h : EuclideanGamma γ) (hl : 0 < lam)
    (ham : Measurable a) (hbm : Measurable b) (hCa : 0 ≤ Ca)
    (hCb : 0 ≤ Cb) (ha : ∀ p ∈ openSq, |a p| ≤ Ca) (hb : ∀ p ∈ openSq, |b p| ≤ Cb * (1 - p.1)) :
    IsMagneticMoment γ (fun L n μ => ∫ k : E4, ∫ p, termPair γ (photon L) lam n a b (k, p) μ
        ∂(volume.restrict unitSq)) 0 := by
  have hmain := IsMagneticMoment.of_integral (γ := γ) h (κ := pairMeasure)
    (V := fun L n μ => ∫ k : E4, ∫ p, termPair γ (photon L) lam n a b (k, p) μ
        ∂(volume.restrict unitSq)) (L₀ := 1)
    (Ψ := fun L n x => ((Real.pi ^ 2 * pairMag lam L n a b x : ℝ) : ℂ))
    (Ψ₀ := fun _ _ => 0)
    (b := fun x => Real.pi ^ 2 * ((4 * Ca + 5 * Cb) * pairBound x)) ?_ ?_
    ((integrable_pairBound.const_mul _).const_mul _) ?_ ?_ ?_
  · refine hmain.congr_value ?_
    simp
  · intro n hn L hL
    have hL0 : 0 < L := by linarith
    refine (hasMagneticPart_termPair h hl hL0 hn ham hbm hCa hCb ha hb).2.congr ?_
    rw [integral_complex_ofReal, integral_const_mul]
  · intro L n
    exact (Complex.measurable_ofReal.comp
      ((measurable_pairMag lam L n ham hbm).const_mul _)).aestronglyMeasurable
  · intro n hn L hL
    have hL0 : 0 < L := by linarith
    filter_upwards [ae_pair] with x hx
    rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity)]
    have := norm_pairMag_le hl hL0 hn hCa hCb ha hb hx.1 hx.2.1 hx.2.2
    gcongr
  · intro n _
    filter_upwards [ae_pair] with x hx
    have h1 : Tendsto (fun L => pairDelta lam L n x) atTop atTop :=
      tendsto_outerDelta_atTop hx.2.2.1.2
    have h2 := tendsto_inv_atTop_zero.comp h1
    have h3 := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp h1)
    have h4 := (((h3.const_mul (pairNum n a b x)).add (h2.const_mul (b x.1.1))).const_mul
      (x.2.1 ^ 2 * (1 - x.2.2))).const_mul (coefC x.1.1)
    have h5 := h4.const_mul (Real.pi ^ 2)
    simp only [mul_zero, add_zero] at h5
    have h6 := (continuous_ofReal.tendsto _).comp h5
    rw [ofReal_zero] at h6
    exact h6
  · exact ae_of_all _ fun x => tendsto_const_nhds

end KarplusKroll
