module

public import PaperLib.Probability.SteinMethod.ExchangeablePair.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Exchangeable-Pair Stein Identity and Wasserstein Normal Approximation Bounds

Antisymmetric expectation vanishing, first- and second-moment identities, the exchangeable-pair
Stein identity for bounded measurable and `C¹` bounded-derivative test functions, and Charles
Stein's `1`-Wasserstein normal approximation theorem with cubic-moment and variance corollaries.

## Main declarations

* `ProbabilityTheory.IsExchangeablePair.integral_eq_zero_of_antisymm_map`,
  `ProbabilityTheory.IsExchangeablePair.integral_eq_zero_of_antisymm`,
  `ProbabilityTheory.IsExchangeablePair.memLp_iff`: antisymmetric expectation vanishing and `Lᵖ`
  preservation across coordinates of an exchangeable pair.
* `ProbabilityTheory.IsLinearSteinPair.integral_fst_eq_zero`,
  `ProbabilityTheory.IsLinearSteinPair.integral_snd_eq_zero`,
  `ProbabilityTheory.IsLinearSteinPair.memLp_snd`,
  `ProbabilityTheory.IsLinearSteinPair.integrable_sub_sq`,
  `ProbabilityTheory.IsLinearSteinPair.integral_sub_sq_eq`: moment identities for linear Stein
  exchangeable pairs.
* `ProbabilityTheory.IsLinearSteinPair.integral_mul_eq_of_bounded`,
  `ProbabilityTheory.IsLinearSteinPair.integral_mul_eq`: exchangeable-pair Stein identities for
  bounded measurable and `C¹` bounded-derivative test functions.
* `ProbabilityTheory.IsLinearSteinPair.wassersteinEDist_map_gaussianReal_le`,
  `ProbabilityTheory.IsLinearSteinPair.wassersteinEDist_gaussianReal_le_of_cube`,
  `ProbabilityTheory.IsLinearSteinPair.wassersteinEDist_gaussianReal_le_of_variance`: Stein's
  exchangeable-pair $W_1$ normal approximation theorem and its cubic-moment and variance
  corollaries.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Exchangeable-Pair Antisymmetry, Stein Identity, and Wasserstein Normal Bound -/

section ExchangeablePairStein

private lemma abs_sub_sub_mul_deriv_le_mul_sq {f : ℝ → ℝ} {C : ℝ}
    (hf : ContDiff ℝ 1 f) (hC : ∀ u v, |deriv f u - deriv f v| ≤ C * |u - v|) (x y : ℝ) :
    |f y - f x - (y - x) * deriv f x| ≤ (C / 2) * (y - x) ^ 2 := by
  have hbound (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      ε * (f y - f x - (y - x) * deriv f x) ≤ (C / 2) * (y - x) ^ 2 := by
    let ψ : ℝ → ℝ := fun u ↦ (C / 2) * (u - x) ^ 2 - ε * (f u - f x - (u - x) * deriv f x)
    have hψ_hd : ∀ u, HasDerivAt ψ (C * (u - x) - ε * (deriv f u - deriv f x)) u := fun u ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (C / 2) * (s - x) ^ 2) (C * (u - x)) u :=
        ((((hasDerivAt_id' u).sub_const x).pow 2).const_mul (C / 2)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ f s - f x - (s - x) * deriv f x)
          (deriv f u - deriv f x) u :=
        (((hf.differentiable_one u).hasDerivAt.sub_const (f x)).sub
          (((hasDerivAt_id' u).sub_const x).mul_const (deriv f x))).congr_deriv (by ring)
      exact hd1.sub (hd2.const_mul ε)
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rcases le_total x y with hxy | hyx
    · have hm := monotoneOn_of_deriv_nonneg (convex_Ici x)
        (Differentiable.continuous fun s ↦ (hψ_hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ_hd s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Ici] at hs; rw [(hψ_hd s).deriv]
          have hstep := hC s x
          rw [abs_of_pos (sub_pos.mpr hs)] at hstep
          have h1 : |ε * (deriv f s - deriv f x)| ≤ C * (s - x) := by
            rw [abs_mul, hε_abs, one_mul]; exact hstep
          linarith [le_abs_self (ε * (deriv f s - deriv f x))]
      have h0 : ψ x ≤ ψ y := hm self_mem_Ici hxy hxy
      dsimp only [ψ] at h0; linarith
    · have hm := antitoneOn_of_deriv_nonpos (convex_Iic x)
        (Differentiable.continuous fun s ↦ (hψ_hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ_hd s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Iic] at hs; rw [(hψ_hd s).deriv]
          have hstep := hC s x
          rw [abs_of_neg (sub_neg.mpr hs)] at hstep
          have h1 : |ε * (deriv f s - deriv f x)| ≤ -(C * (s - x)) := by
            rw [abs_mul, hε_abs, one_mul]; linarith
          linarith [neg_abs_le (ε * (deriv f s - deriv f x))]
      have h0 : ψ x ≤ ψ y := hm hyx self_mem_Iic hyx
      dsimp only [ψ] at h0; linarith
  exact abs_le.mpr ⟨by linarith [hbound (-1) (Or.inr rfl)], by linarith [hbound 1 (Or.inl rfl)]⟩

private lemma integral_mul_eq_integral_mul_condExp {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) {P : Measure Ω} [IsFiniteMeasure P]
    {g Z : Ω → ℝ} (hg_meas : Measurable[m] g) (hg_bdd : ∃ B, ∀ x, |g x| ≤ B)
    (hZ_int : Integrable Z P) :
    ∫ x, g x * Z x ∂P = ∫ x, g x * (P[Z | m]) x ∂P := by
  obtain ⟨B, hB⟩ := hg_bdd
  have hg_m0 : Measurable g := hg_meas.mono hm le_rfl
  have hgZ_int : Integrable (g * Z) P :=
    (hZ_int.norm.const_mul (max B 0)).mono' (hg_m0.aestronglyMeasurable.mul hZ_int.1)
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) (abs_nonneg _))
  have hp := condExp_mul_of_stronglyMeasurable_left hg_meas.stronglyMeasurable hgZ_int hZ_int
  calc ∫ x, g x * Z x ∂P
      = ∫ x, P[g * Z | m] x ∂P := (integral_condExp hm).symm
    _ = ∫ x, g x * (P[Z | m]) x ∂P := integral_congr_ae hp

private lemma wassersteinEDist_one_map_gaussianReal_le_of_forall_lipschitzWith {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : Measurable W) (hW_int : Integrable W P) {C : ℝ}
    (hC : ∀ h : ℝ → ℝ, LipschitzWith 1 h →
      |∫ x, h (W x) ∂P - ∫ z, h z ∂gaussianReal 0 1| ≤ C) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤ ENNReal.ofReal C := by
  have hprob_W : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have hmom_W : TauCeti.HasFiniteMoment 1 (P.map W) := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hW.aemeasurable 0]
    exact (memLp_congr_eNorm (measurable_edist_left.comp hW).aestronglyMeasurable
      hW_int.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).2 (memLp_one_iff_integrable.mpr hW_int)
  have hγ_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hmom_γ : TauCeti.HasFiniteMoment 1 (gaussianReal 0 1) := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
      hγ_int.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [edist_comm, eDist_eq_eNorm_sub])).2
      (memLp_one_iff_integrable.mpr hγ_int)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_W hmom_γ]
  refine iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_map hW.aemeasurable hh.continuous.aestronglyMeasurable]
  exact (le_abs_self _).trans (hC h hh)

/-- Antisymmetric expectation vanishing for an exchangeable pair `(W, W')` when `Function.uncurry F`
is integrable under the joint pushforward law `P.map (fun x ↦ (W x, W' x))`. -/
theorem IsExchangeablePair.integral_eq_zero_of_antisymm_map {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {W W' : Ω → α}
    (hexch : IsExchangeablePair P W W') {F : α → α → ℝ}
    (hF_int : Integrable (Function.uncurry F) (P.map (fun x ↦ (W x, W' x))))
    (hanti : ∀ a b, F b a = -F a b) :
    ∫ x, F (W x) (W' x) ∂P = 0 := by
  rcases isExchangeablePair_iff.mp hexch with ⟨hW, hW', hmap⟩
  have h1 : ∫ x, F (W x) (W' x) ∂P = ∫ p, Function.uncurry F p ∂P.map (fun x ↦ (W x, W' x)) :=
    (integral_map (hW.prodMk hW').aemeasurable hF_int.1).symm
  have hF_int' : Integrable (Function.uncurry F) (P.map (fun x ↦ (W' x, W x))) := hmap ▸ hF_int
  have h2 : ∫ p, Function.uncurry F p ∂P.map (fun x ↦ (W' x, W x)) = ∫ x, F (W' x) (W x) ∂P :=
    integral_map (hW'.prodMk hW).aemeasurable hF_int'.1
  have hswap : ∫ x, F (W x) (W' x) ∂P = ∫ x, F (W' x) (W x) ∂P := by
    rw [h1, hmap, h2]
  have hneg : ∫ x, F (W' x) (W x) ∂P = -∫ x, F (W x) (W' x) ∂P := by
    calc ∫ x, F (W' x) (W x) ∂P
        = ∫ x, -F (W x) (W' x) ∂P := integral_congr_ae (Eventually.of_forall fun x ↦ hanti _ _)
      _ = -∫ x, F (W x) (W' x) ∂P := integral_neg _
  linarith

private lemma normalSteinSol_lipschitzWith_one_bounds {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    ContDiff ℝ 1 (normalSteinSol g) ∧
      Measurable (normalSteinSol g) ∧
      Measurable (deriv (normalSteinSol g)) ∧
      (∀ u, |normalSteinSol g u| ≤ 1) ∧
      (∀ u, |deriv (normalSteinSol g) u| ≤ sqrt (2 / π)) ∧
      (∀ u v, |deriv (normalSteinSol g) u - deriv (normalSteinSol g) v| ≤ 2 * |u - v|) := by
  have hc1 := contDiff_one_normalSteinSol_of_lipschitzWith hg
  refine ⟨hc1, hc1.continuous.measurable, (hc1.continuous_deriv le_rfl).measurable,
    fun u ↦ by simpa only [NNReal.coe_one] using abs_normalSteinSol_le_of_lipschitzWith hg u,
    fun u ↦ by
      simpa only [NNReal.coe_one, mul_one] using
        abs_deriv_normalSteinSol_le_sqrt_two_div_pi_of_lipschitzWith hg u,
    fun u v ↦ by
      simpa only [NNReal.coe_one, mul_one] using
        abs_deriv_normalSteinSol_sub_le_of_lipschitzWith hg u v⟩

private lemma integral_sub_gaussianReal_eq_normalSteinSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W)
    (hW_int : Integrable W P) {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    ∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1 =
      ∫ x, deriv (normalSteinSol g) (W x) ∂P - ∫ x, W x * normalSteinSol g (W x) ∂P := by
  let f : ℝ → ℝ := normalSteinSol g
  obtain ⟨_, hf_meas, hdf_meas, hf_bdd, hdf_bdd, _⟩ := normalSteinSol_lipschitzWith_one_bounds hg
  have hgW_int : Integrable (fun x ↦ g (W x)) P := by
    refine ((integrable_const |g 0|).add (hW_int.norm.const_mul 1)).mono'
      (hg.continuous.measurable.comp hW).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hlip := hg.dist_le_mul (W x) 0
    simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at hlip
    simp only [Pi.add_apply, Real.norm_eq_abs, one_mul]
    linarith [abs_sub_abs_le_abs_sub (g (W x)) (g 0)]
  have hdfW_int : Integrable (fun x ↦ deriv f (W x)) P :=
    Integrable.of_bound (hdf_meas.comp hW).aestronglyMeasurable (sqrt (2 / π))
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hdf_bdd (W x))
  have hWf_int : Integrable (fun x ↦ W x * f (W x)) P :=
    (hW_int.norm.const_mul 1).mono' (hW.mul (hf_meas.comp hW)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf_bdd (W x)))
  calc ∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1
      = ∫ x, (g (W x) - ∫ z, g z ∂gaussianReal 0 1) ∂P := by
        rw [integral_sub hgW_int (integrable_const _), integral_const]
        simp [probReal_univ]
    _ = ∫ x, normalSteinOp f (W x) ∂P :=
        integral_congr_ae (Eventually.of_forall fun x ↦
          (normalSteinOp_normalSteinSol_of_lipschitzWith hg (W x)).symm)
    _ = ∫ x, (deriv f (W x) - W x * f (W x)) ∂P := by
        simp only [normalSteinOp_apply]
    _ = ∫ x, deriv f (W x) ∂P - ∫ x, W x * f (W x) ∂P := integral_sub hdfW_int hWf_int

/-- Antisymmetric expectation vanishing for an exchangeable pair `(W, W')` for a jointly measurable
kernel `F : α → α → ℝ` such that `x ↦ F (W x) (W' x)` is `P`-integrable. -/
theorem IsExchangeablePair.integral_eq_zero_of_antisymm {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {W W' : Ω → α}
    (hexch : IsExchangeablePair P W W') {F : α → α → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : Integrable (fun x ↦ F (W x) (W' x)) P)
    (hanti : ∀ a b, F b a = -F a b) :
    ∫ x, F (W x) (W' x) ∂P = 0 := by
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  exact hexch.integral_eq_zero_of_antisymm_map
    ((integrable_map_measure hF_meas.aestronglyMeasurable
      (hW.prodMk hW').aemeasurable).mpr hF_int) hanti

/-- An exchangeable pair preserves `MemLp` across its two coordinates. -/
theorem IsExchangeablePair.memLp_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W W' : Ω → ℝ} (hexch : IsExchangeablePair P W W') (p : ℝ≥0∞) :
    MemLp W p P ↔ MemLp W' p P := by
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  have h1 : MemLp (id : ℝ → ℝ) p (P.map W) ↔ MemLp W p P :=
    memLp_map_measure_iff aestronglyMeasurable_id hW.aemeasurable
  have h2 : MemLp (id : ℝ → ℝ) p (P.map W') ↔ MemLp W' p P :=
    memLp_map_measure_iff aestronglyMeasurable_id hW'.aemeasurable
  rw [← h1, hexch.map_eq, h2]

/-- First moment vanishing `∫ x, W x ∂P = 0` for any `lam`-linear Stein exchangeable pair under a
finite measure `P`. -/
theorem IsLinearSteinPair.integral_fst_eq_zero {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {lam : ℝ} {W W' : Ω → ℝ}
    (h : IsLinearSteinPair m P lam W W') :
    ∫ x, W x ∂P = 0 := by
  rcases isLinearSteinPair_iff.mp h with ⟨hm, hlam, -, hW_int, hW'_int, hexch, hreg⟩
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  have htower : ∫ x, (W' x - W x) ∂P = -lam * ∫ x, W x ∂P := by
    calc ∫ x, (W' x - W x) ∂P
        = ∫ x, (P[fun y ↦ W' y - W y | m]) x ∂P := (integral_condExp hm).symm
      _ = ∫ x, (-lam * W x) ∂P := integral_congr_ae hreg
      _ = -lam * ∫ x, W x ∂P := integral_const_mul _ _
  have heq_mean : ∫ x, W' x ∂P = ∫ x, W x ∂P := by
    calc ∫ x, W' x ∂P
        = ∫ u, u ∂P.map W' := (integral_map hW'.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ u, u ∂P.map W := by rw [hexch.map_eq]
      _ = ∫ x, W x ∂P := integral_map hW.aemeasurable aestronglyMeasurable_id
  rw [integral_sub hW'_int hW_int, heq_mean, sub_self] at htower
  exact (mul_eq_zero.mp htower.symm).resolve_left (neg_ne_zero.mpr hlam.ne')

/-- First moment vanishing `∫ x, W' x ∂P = 0` for any `lam`-linear Stein exchangeable pair under a
finite measure `P`. -/
theorem IsLinearSteinPair.integral_snd_eq_zero {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {lam : ℝ} {W W' : Ω → ℝ}
    (h : IsLinearSteinPair m P lam W W') :
    ∫ x, W' x ∂P = 0 := by
  obtain ⟨-, -, -, -, -, hexch, -⟩ := isLinearSteinPair_iff.mp h
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  have heq_mean : ∫ x, W' x ∂P = ∫ x, W x ∂P := by
    calc ∫ x, W' x ∂P
        = ∫ u, u ∂P.map W' := (integral_map hW'.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ u, u ∂P.map W := by rw [hexch.map_eq]
      _ = ∫ x, W x ∂P := integral_map hW.aemeasurable aestronglyMeasurable_id
  exact heq_mean.trans h.integral_fst_eq_zero

/-- Second-coordinate `Lᵖ` membership `MemLp W' p P` from `MemLp W p P` for a linear Stein pair. -/
theorem IsLinearSteinPair.memLp_snd {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ} {W W' : Ω → ℝ}
    (h : IsLinearSteinPair m P lam W W') {p : ℝ≥0∞} (hW : MemLp W p P) :
    MemLp W' p P :=
  ((isLinearSteinPair_iff.mp h).2.2.2.2.2.1.memLp_iff p).mp hW

/-- Integrability of `(W' - W) ^ 2` when `MemLp W 2 P` holds for a linear Stein pair. -/
theorem IsLinearSteinPair.integrable_sub_sq {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ} {W W' : Ω → ℝ}
    (h : IsLinearSteinPair m P lam W W') (hW2 : MemLp W 2 P) :
    Integrable (fun x ↦ (W' x - W x) ^ 2) P :=
  ((h.memLp_snd hW2).sub hW2).integrable_sq

/-- Second-moment identity `∫ x, (W' x - W x) ^ 2 ∂P = 2 * lam * ∫ x, W x ^ 2 ∂P` for a
`lam`-linear Stein exchangeable pair with `MemLp W 2 P` under a finite measure `P`. -/
theorem IsLinearSteinPair.integral_sub_sq_eq {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {lam : ℝ} {W W' : Ω → ℝ}
    (h : IsLinearSteinPair m P lam W W') (hW2 : MemLp W 2 P) :
    ∫ x, (W' x - W x) ^ 2 ∂P = 2 * lam * ∫ x, W x ^ 2 ∂P := by
  have hW'2 : MemLp W' 2 P := h.memLp_snd hW2
  rcases isLinearSteinPair_iff.mp h with ⟨hm, -, hWm, hW_int, hW'_int, hexch, hreg⟩
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  have hWsq : Integrable (fun x ↦ W x ^ 2) P := hW2.integrable_sq
  have hW'sq : Integrable (fun x ↦ W' x ^ 2) P := hW'2.integrable_sq
  have hprod : Integrable (fun x ↦ W x * W' x) P := hW2.integrable_mul hW'2
  have hcross : Integrable (fun x ↦ W x * (W' x - W x)) P :=
    (hprod.sub hWsq).congr (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  have heq_sq : ∫ x, W' x ^ 2 ∂P = ∫ x, W x ^ 2 ∂P := by
    have hm_sq : Measurable (fun u : ℝ ↦ u ^ 2) := by fun_prop
    rw [← integral_map hW'.aemeasurable hm_sq.aestronglyMeasurable,
      ← hexch.map_eq, integral_map hW.aemeasurable hm_sq.aestronglyMeasurable]
  have hexpand : ∫ x, (W' x - W x) ^ 2 ∂P =
      (∫ x, W' x ^ 2 ∂P + ∫ x, W x ^ 2 ∂P) - 2 * ∫ x, W x * W' x ∂P := by
    calc ∫ x, (W' x - W x) ^ 2 ∂P
        = ∫ x, ((W' x ^ 2 + W x ^ 2) - 2 * (W x * W' x)) ∂P :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      _ = (∫ x, (W' x ^ 2 + W x ^ 2) ∂P) - ∫ x, 2 * (W x * W' x) ∂P :=
          integral_sub (hW'sq.add hWsq) (hprod.const_mul 2)
      _ = (∫ x, W' x ^ 2 ∂P + ∫ x, W x ^ 2 ∂P) - 2 * ∫ x, W x * W' x ∂P := by
          rw [integral_add hW'sq hWsq, integral_const_mul]
  have hcross_eq : ∫ x, W x * (W' x - W x) ∂P = -lam * ∫ x, W x ^ 2 ∂P := by
    have hpull := condExp_mul_of_stronglyMeasurable_left hWm.stronglyMeasurable hcross
      (hW'_int.sub hW_int)
    calc ∫ x, W x * (W' x - W x) ∂P
        = ∫ x, (P[fun y ↦ W y * (W' y - W y) | m]) x ∂P := (integral_condExp hm).symm
      _ = ∫ x, W x * (P[fun y ↦ W' y - W y | m]) x ∂P := integral_congr_ae hpull
      _ = ∫ x, W x * (-lam * W x) ∂P :=
          integral_congr_ae (hreg.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      _ = -lam * ∫ x, W x ^ 2 ∂P := by
          rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hcross_split : ∫ x, W x * (W' x - W x) ∂P =
      ∫ x, W x * W' x ∂P - ∫ x, W x ^ 2 ∂P := by
    rw [show (fun x ↦ W x * (W' x - W x)) = fun x ↦ W x * W' x - W x ^ 2 from
      funext fun x ↦ by ring, integral_sub hprod hWsq]
  linarith

/-- **Exchangeable-Pair Stein Identity (Bounded Measurable Test Functions)**: if `(W, W')` is a
`lam`-linear Stein exchangeable pair under a finite measure `P`, then for every bounded measurable
function `f : ℝ → ℝ`,
`∫ x, W x * f (W x) ∂P = (1 / (2 * lam)) * ∫ x, (W' x - W x) * (f (W' x) - f (W x)) ∂P`. -/
theorem IsLinearSteinPair.integral_mul_eq_of_bounded {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {lam : ℝ} {W W' : Ω → ℝ}
    (h : IsLinearSteinPair m P lam W W') {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ A, ∀ u, |f u| ≤ A) :
    ∫ x, W x * f (W x) ∂P =
      (1 / (2 * lam)) * ∫ x, (W' x - W x) * (f (W' x) - f (W x)) ∂P := by
  obtain ⟨A, hA⟩ := hf_bdd
  rcases isLinearSteinPair_iff.mp h with ⟨hm, hlam, hWm, hW_int, hW'_int, hexch, hreg⟩
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  have hdiff_int : Integrable (fun x ↦ W' x - W x) P := hW'_int.sub hW_int
  let F : ℝ → ℝ → ℝ := fun u v ↦ (v - u) * (f v + f u)
  have hF_meas : Measurable (Function.uncurry F) := by
    dsimp only [Function.uncurry, F]
    exact (measurable_snd.sub measurable_fst).mul
      ((hf_meas.comp measurable_snd).add (hf_meas.comp measurable_fst))
  have hF_int : Integrable (fun x ↦ F (W x) (W' x)) P :=
    (hdiff_int.norm.const_mul (2 * max A 0)).mono'
      (hF_meas.comp (hW.prodMk hW')).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (2 * max A 0)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
        linarith [(hA (W' x)).trans (le_max_left A 0), (hA (W x)).trans (le_max_left A 0)])
  have hzero : ∫ x, F (W x) (W' x) ∂P = 0 :=
    hexch.integral_eq_zero_of_antisymm hF_meas hF_int (fun u v ↦ by dsimp only [F]; ring)
  have hterm1 : Integrable (fun x ↦ (W' x - W x) * (f (W' x) - f (W x))) P :=
    (hdiff_int.norm.const_mul (2 * max A 0)).mono'
      ((hW'.sub hW).mul
        ((hf_meas.comp hW').sub (hf_meas.comp hW))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (2 * max A 0)]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
        linarith [(hA (W' x)).trans (le_max_left A 0), (hA (W x)).trans (le_max_left A 0)])
  have hterm2 : Integrable (fun x ↦ f (W x) * (W' x - W x)) P :=
    (hdiff_int.norm.const_mul (max A 0)).mono'
      ((hf_meas.comp hW).mul (hW'.sub hW)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hA (W x)).trans (le_max_left A 0)) (abs_nonneg _))
  have hsplit : ∫ x, F (W x) (W' x) ∂P =
      ∫ x, (W' x - W x) * (f (W' x) - f (W x)) ∂P +
        2 * ∫ x, f (W x) * (W' x - W x) ∂P := by
    rw [show (fun x ↦ F (W x) (W' x)) =
        fun x ↦ (W' x - W x) * (f (W' x) - f (W x)) + 2 * (f (W x) * (W' x - W x)) from
        funext fun x ↦ by dsimp only [F]; ring,
      integral_add hterm1 (hterm2.const_mul 2), integral_const_mul]
  have hpull : ∫ x, f (W x) * (W' x - W x) ∂P = -lam * ∫ x, W x * f (W x) ∂P := by
    rw [integral_mul_eq_integral_mul_condExp hm (g := fun x ↦ f (W x))
      (Z := fun x ↦ W' x - W x) (hf_meas.comp hWm) ⟨A, fun x ↦ hA (W x)⟩ hdiff_int]
    calc ∫ x, f (W x) * (P[fun y ↦ W' y - W y | m]) x ∂P
        = ∫ x, f (W x) * (-lam * W x) ∂P :=
          integral_congr_ae (hreg.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      _ = -lam * ∫ x, W x * f (W x) ∂P := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hsplit, hpull] at hzero
  have h2lam : 2 * lam ≠ 0 := by positivity
  field_simp [h2lam]
  linarith

/-- **Exchangeable-Pair Stein Identity (`C¹` Functions with Bounded Derivative)**: if `(W, W')` is
a `lam`-linear Stein exchangeable pair with `MemLp W 2 P` under a finite measure `P`, then for
every `f ∈ C¹(ℝ)` whose derivative `deriv f` is bounded on `ℝ` (whether or not `f` itself is
bounded),
`∫ x, W x * f (W x) ∂P = (1 / (2 * lam)) * ∫ x, (W' x - W x) * (f (W' x) - f (W x)) ∂P`. -/
theorem IsLinearSteinPair.integral_mul_eq {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {lam : ℝ} {W W' : Ω → ℝ}
    (h : IsLinearSteinPair m P lam W W') (hW2 : MemLp W 2 P) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hdf_bdd : ∃ B, ∀ u, |deriv f u| ≤ B) :
    ∫ x, W x * f (W x) ∂P =
      (1 / (2 * lam)) * ∫ x, (W' x - W x) * (f (W' x) - f (W x)) ∂P := by
  obtain ⟨B, hB⟩ := hdf_bdd
  have hW'2 : MemLp W' 2 P := h.memLp_snd hW2
  rcases isLinearSteinPair_iff.mp h with ⟨hm, hlam, hWm, hW_int, hW'_int, hexch, hreg⟩
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  let L : ℝ≥0 := Real.toNNReal B
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hlip : LipschitzWith L f := lipschitzWith_of_nnNorm_deriv_le hf.differentiable_one fun u ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal B hB_nn]
    exact hB u
  have hf_meas : Measurable f := hf.continuous.measurable
  have hf_lin (u : ℝ) : |f u| ≤ |f 0| + B * |u| := by
    have hd := hlip.dist_le_mul u 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, Real.coe_toNNReal B hB_nn] at hd
    linarith [abs_sub_abs_le_abs_sub (f u) (f 0)]
  have hfW2 : MemLp (fun x ↦ f (W x)) 2 P :=
    ((memLp_const |f 0|).add (hW2.norm.const_mul B)).mono'
      (hf_meas.comp hW).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]; exact hf_lin (W x))
  have hfW'2 : MemLp (fun x ↦ f (W' x)) 2 P :=
    ((memLp_const |f 0|).add (hW'2.norm.const_mul B)).mono'
      (hf_meas.comp hW').aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]; exact hf_lin (W' x))
  have hdiff2 : MemLp (fun x ↦ W' x - W x) 2 P := hW'2.sub hW2
  let F : ℝ → ℝ → ℝ := fun u v ↦ (v - u) * (f v + f u)
  have hF_meas : Measurable (Function.uncurry F) := by
    dsimp only [Function.uncurry, F]
    exact (measurable_snd.sub measurable_fst).mul
      ((hf_meas.comp measurable_snd).add (hf_meas.comp measurable_fst))
  have hF_int : Integrable (fun x ↦ F (W x) (W' x)) P :=
    hdiff2.integrable_mul (hfW'2.add hfW2)
  have hzero : ∫ x, F (W x) (W' x) ∂P = 0 :=
    hexch.integral_eq_zero_of_antisymm hF_meas hF_int (fun u v ↦ by dsimp only [F]; ring)
  have hterm1 : Integrable (fun x ↦ (W' x - W x) * (f (W' x) - f (W x))) P :=
    hdiff2.integrable_mul (hfW'2.sub hfW2)
  have hterm2 : Integrable (fun x ↦ f (W x) * (W' x - W x)) P :=
    hfW2.integrable_mul hdiff2
  have hsplit : ∫ x, F (W x) (W' x) ∂P =
      ∫ x, (W' x - W x) * (f (W' x) - f (W x)) ∂P +
        2 * ∫ x, f (W x) * (W' x - W x) ∂P := by
    rw [show (fun x ↦ F (W x) (W' x)) =
        fun x ↦ (W' x - W x) * (f (W' x) - f (W x)) + 2 * (f (W x) * (W' x - W x)) from
        funext fun x ↦ by dsimp only [F]; ring,
      integral_add hterm1 (hterm2.const_mul 2), integral_const_mul]
  have hpull : ∫ x, f (W x) * (W' x - W x) ∂P = -lam * ∫ x, W x * f (W x) ∂P := by
    have hp := condExp_mul_of_stronglyMeasurable_left (hf_meas.comp hWm).stronglyMeasurable
      hterm2 (hW'_int.sub hW_int)
    calc ∫ x, f (W x) * (W' x - W x) ∂P
        = ∫ x, (P[fun y ↦ f (W y) * (W' y - W y) | m]) x ∂P := (integral_condExp hm).symm
      _ = ∫ x, f (W x) * (P[fun y ↦ W' y - W y | m]) x ∂P := integral_congr_ae hp
      _ = ∫ x, f (W x) * (-lam * W x) ∂P :=
          integral_congr_ae (hreg.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      _ = -lam * ∫ x, W x * f (W x) ∂P := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hsplit, hpull] at hzero
  have h2lam : 2 * lam ≠ 0 := by positivity
  field_simp [h2lam]
  linarith

/-- **Stein's Exchangeable-Pair $W_1$ Normal Approximation Theorem**: if `(W, W')` is a
`lam`-linear Stein exchangeable pair on a probability space `(Ω, m₀, P)` with `MemLp W 3 P`, then
the `1`-Wasserstein distance between `P.map W` and `gaussianReal 0 1` is bounded by the conditional
quadratic-variation defect plus the cubic increment moment. -/
theorem IsLinearSteinPair.wassersteinEDist_map_gaussianReal_le {Ω : Type*}
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ} {W W' : Ω → ℝ} (h : IsLinearSteinPair m P lam W W') (hW3 : MemLp W 3 P) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
      ENNReal.ofReal (sqrt (2 / π) *
        (∫ x, |1 - (1 / (2 * lam)) * (P[fun y ↦ (W' y - W y) ^ 2 | m]) x| ∂P) +
        (1 / (2 * lam)) * ∫ x, |W' x - W x| ^ 3 ∂P) := by
  have hW2 : MemLp W 2 P := hW3.mono_exponent (by norm_num)
  have hW'3 : MemLp W' 3 P := h.memLp_snd hW3
  have hdiff3_mem : MemLp (W' - W) 3 P := hW'3.sub hW3
  have hdiff3_int : Integrable (fun x ↦ |W' x - W x| ^ 3) P := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, Pi.sub_apply] using
      hdiff3_mem.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hsq_int : Integrable (fun x ↦ (W' x - W x) ^ 2) P := h.integrable_sub_sq hW2
  obtain ⟨hm, hlam, hWm, hW_int, hW'_int, hexch, _⟩ := isLinearSteinPair_iff.mp h
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  refine wassersteinEDist_one_map_gaussianReal_le_of_forall_lipschitzWith
    hW hW_int fun g hg ↦ ?_
  set f : ℝ → ℝ := normalSteinSol g
  obtain ⟨hf_c1, hf_meas, hdf_meas, _, hdf_bdd, hdf_lip⟩ :=
    normalSteinSol_lipschitzWith_one_bounds hg
  have hstein_id := h.integral_mul_eq hW2 hf_c1 ⟨sqrt (2 / π), hdf_bdd⟩
  have hdfW_int : Integrable (fun x ↦ deriv f (W x)) P :=
    Integrable.of_bound (hdf_meas.comp hW).aestronglyMeasurable
      (sqrt (2 / π)) (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hdf_bdd (W x))
  have hode_exp : ∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1 =
      ∫ x, deriv f (W x) ∂P - ∫ x, W x * f (W x) ∂P :=
    integral_sub_gaussianReal_eq_normalSteinSol hW hW_int hg
  have hdf_meas_m : Measurable[m] (fun x ↦ deriv f (W x)) := hdf_meas.comp hWm
  have hpull_sq : ∫ x, deriv f (W x) * (W' x - W x) ^ 2 ∂P =
      ∫ x, deriv f (W x) * (P[fun y ↦ (W' y - W y) ^ 2 | m]) x ∂P :=
    integral_mul_eq_integral_mul_condExp hm hdf_meas_m ⟨sqrt (2 / π), fun x ↦ hdf_bdd (W x)⟩
      hsq_int
  let V : Ω → ℝ := fun x ↦ (1 / (2 * lam)) * (P[fun y ↦ (W' y - W y) ^ 2 | m]) x
  have hV_int : Integrable V P := integrable_condExp.const_mul (1 / (2 * lam))
  have hdfV_int : Integrable (fun x ↦ deriv f (W x) * (1 - V x)) P := by
    have h1V : Integrable (fun x ↦ 1 - V x) P := (integrable_const 1).sub hV_int
    exact (h1V.norm.const_mul (sqrt (2 / π))).mono'
      ((hdf_meas.comp hW).aestronglyMeasurable.mul h1V.1)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hdf_bdd (W x)) (abs_nonneg _))
  have hrem_pt (x : Ω) :
      |(W' x - W x) * (f (W' x) - f (W x)) - (W' x - W x) ^ 2 * deriv f (W x)| ≤
        |W' x - W x| ^ 3 := by
    have htaylor := abs_sub_sub_mul_deriv_le_mul_sq hf_c1 hdf_lip (W x) (W' x)
    have h2 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h2, one_mul] at htaylor
    calc |(W' x - W x) * (f (W' x) - f (W x)) - (W' x - W x) ^ 2 * deriv f (W x)|
        = |W' x - W x| * |f (W' x) - f (W x) - (W' x - W x) * deriv f (W x)| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ |W' x - W x| * (W' x - W x) ^ 2 := mul_le_mul_of_nonneg_left htaylor (abs_nonneg _)
      _ = |W' x - W x| ^ 3 := by rw [← sq_abs]; ring
  have hrem_int :
      Integrable (fun x ↦ (W' x - W x) * (f (W' x) - f (W x)) -
        (W' x - W x) ^ 2 * deriv f (W x)) P :=
    hdiff3_int.mono'
      ((((hW'.sub hW).mul ((hf_meas.comp hW').sub (hf_meas.comp hW))).sub
        (((hW'.sub hW).pow_const 2).mul
          (hdf_meas.comp hW)))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hrem_pt x)
  have hsq_df_int : Integrable (fun x ↦ (W' x - W x) ^ 2 * deriv f (W x)) P :=
    (hsq_int.const_mul (sqrt (2 / π))).mono'
      (((hW'.sub hW).pow_const 2).mul (hdf_meas.comp hW)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hdf_bdd (W x)) (sq_nonneg _))
  have hterm_diff_int : Integrable (fun x ↦ (W' x - W x) * (f (W' x) - f (W x))) P :=
    (hrem_int.add hsq_df_int).congr
      (Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
  have hdecomp : ∫ x, deriv f (W x) ∂P - ∫ x, W x * f (W x) ∂P =
      (∫ x, deriv f (W x) * (1 - V x) ∂P) -
        (1 / (2 * lam)) * ∫ x, ((W' x - W x) * (f (W' x) - f (W x)) -
          (W' x - W x) ^ 2 * deriv f (W x)) ∂P := by
    have hv_prod_int : Integrable (fun x ↦ deriv f (W x) * V x) P :=
      (hdfW_int.sub hdfV_int).congr
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have h1 : ∫ x, deriv f (W x) * (1 - V x) ∂P =
        ∫ x, deriv f (W x) ∂P - (1 / (2 * lam)) * ∫ x, (W' x - W x) ^ 2 * deriv f (W x) ∂P := by
      rw [show (fun x ↦ deriv f (W x) * (1 - V x)) = fun x ↦ deriv f (W x) - deriv f (W x) * V x
          from funext fun x ↦ by ring,
        integral_sub hdfW_int hv_prod_int]
      congr 1
      dsimp only [V]
      calc ∫ x, deriv f (W x) * ((1 / (2 * lam)) * (P[fun y ↦ (W' y - W y) ^ 2 | m]) x) ∂P
          = (1 / (2 * lam)) * ∫ x, deriv f (W x) * (P[fun y ↦ (W' y - W y) ^ 2 | m]) x ∂P := by
            rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
        _ = (1 / (2 * lam)) * ∫ x, deriv f (W x) * (W' x - W x) ^ 2 ∂P := by rw [← hpull_sq]
        _ = (1 / (2 * lam)) * ∫ x, (W' x - W x) ^ 2 * deriv f (W x) ∂P := by
            congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    have h2 : ∫ x, ((W' x - W x) * (f (W' x) - f (W x)) -
        (W' x - W x) ^ 2 * deriv f (W x)) ∂P =
        ∫ x, (W' x - W x) * (f (W' x) - f (W x)) ∂P -
          ∫ x, (W' x - W x) ^ 2 * deriv f (W x) ∂P :=
      integral_sub hterm_diff_int hsq_df_int
    rw [hstein_id, h1, h2]
    ring
  rw [hode_exp, hdecomp]
  have hb1 : |∫ x, deriv f (W x) * (1 - V x) ∂P| ≤
      sqrt (2 / π) * ∫ x, |1 - V x| ∂P := by
    have h1V_abs : Integrable (fun x ↦ |1 - V x|) P := ((integrable_const 1).sub hV_int).abs
    calc |∫ x, deriv f (W x) * (1 - V x) ∂P|
        ≤ ∫ x, |deriv f (W x) * (1 - V x)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ x, sqrt (2 / π) * |1 - V x| ∂P :=
          integral_mono hdfV_int.abs (h1V_abs.const_mul _) fun x ↦ by
            dsimp only
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hdf_bdd (W x)) (abs_nonneg _)
      _ = sqrt (2 / π) * ∫ x, |1 - V x| ∂P := integral_const_mul _ _
  have hb2 : |(1 / (2 * lam)) * ∫ x, ((W' x - W x) * (f (W' x) - f (W x)) -
        (W' x - W x) ^ 2 * deriv f (W x)) ∂P| ≤
      (1 / (2 * lam)) * ∫ x, |W' x - W x| ^ 3 ∂P := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * lam))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact abs_integral_le_integral_abs.trans (integral_mono hrem_int.abs hdiff3_int hrem_pt)
  exact (abs_sub _ _).trans (add_le_add hb1 hb2)

/-- Equivalent formulation of `IsLinearSteinPair.wassersteinEDist_map_gaussianReal_le` phrased
directly under `Integrable (fun x ↦ |W x| ^ 3) P`. -/
theorem IsLinearSteinPair.wassersteinEDist_gaussianReal_le_of_cube
    {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ} {W W' : Ω → ℝ}
    (h : IsLinearSteinPair m P lam W W') (hW3 : Integrable (fun x ↦ |W x| ^ 3) P) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
      ENNReal.ofReal (sqrt (2 / π) *
        (∫ x, |1 - (1 / (2 * lam)) * (P[fun y ↦ (W' y - W y) ^ 2 | m]) x| ∂P) +
        (1 / (2 * lam)) * ∫ x, |W' x - W x| ^ 3 ∂P) := by
  obtain ⟨-, -, -, -, -, hexch, -⟩ := isLinearSteinPair_iff.mp h
  obtain ⟨hW, -, -⟩ := isExchangeablePair_iff.mp hexch
  have hmem : MemLp W 3 P := by
    refine (integrable_norm_rpow_iff hW.aestronglyMeasurable
      (by norm_num : (3 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp ?_
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using hW3
  exact h.wassersteinEDist_map_gaussianReal_le hmem

/-- Variance corollary of Stein's exchangeable-pair normal bound: when
`V := fun x ↦ (1 / (2 * lam)) * (P[fun y ↦ (W' y - W y) ^ 2 | m]) x` belongs to `L²(P)` and
`∫ x, W x ^ 2 ∂P = 1`, Cauchy–Schwarz bounds `∫ x, |1 - V x| ∂P ≤ √(variance V P)`. -/
theorem IsLinearSteinPair.wassersteinEDist_gaussianReal_le_of_variance {Ω : Type*}
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ} {W W' : Ω → ℝ} (h : IsLinearSteinPair m P lam W W') (hW3 : MemLp W 3 P)
    (hV2 : MemLp (fun x ↦ (1 / (2 * lam)) * (P[fun y ↦ (W' y - W y) ^ 2 | m]) x) 2 P)
    (hW_sq : ∫ x, W x ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
      ENNReal.ofReal (sqrt (2 / π) *
        sqrt (variance (fun x ↦ (1 / (2 * lam)) * (P[fun y ↦ (W' y - W y) ^ 2 | m]) x) P) +
        (1 / (2 * lam)) * ∫ x, |W' x - W x| ^ 3 ∂P) := by
  refine (h.wassersteinEDist_map_gaussianReal_le hW3).trans (ENNReal.ofReal_le_ofReal ?_)
  set V : Ω → ℝ := fun x ↦ (1 / (2 * lam)) * (P[fun y ↦ (W' y - W y) ^ 2 | m]) x
  have hW2 : MemLp W 2 P := hW3.mono_exponent (by norm_num)
  obtain ⟨hm, hlam, -, -, -, -, -⟩ := isLinearSteinPair_iff.mp h
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hmean_V : ∫ x, V x ∂P = 1 := by
    dsimp only [V]
    rw [integral_const_mul, integral_condExp hm, h.integral_sub_sq_eq hW2, hW_sq, mul_one]
    field_simp [hlam_ne]
  have hcs : ∫ x, |1 - V x| ∂P ≤ sqrt (variance V P) := by
    have hint_abs : Integrable (fun x ↦ |1 - V x|) P :=
      ((integrable_const 1).sub (hV2.integrable one_le_two)).abs
    have hint_sq : Integrable (fun x ↦ (V x - 1) ^ 2) P :=
      (hV2.sub (memLp_const 1)).integrable_sq
    set s := sqrt (variance V P)
    have hs_nn : 0 ≤ s := sqrt_nonneg _
    have hvar : variance V P = ∫ x, (V x - 1) ^ 2 ∂P := by
      rw [variance_eq_integral hV2.aemeasurable, hmean_V]
    by_cases hs0 : s = 0
    · have hv0 : variance V P = 0 := (sqrt_eq_zero (variance_nonneg V P)).mp hs0
      have hae : ∀ᵐ x ∂P, V x = 1 := by
        have hae0 := ae_eq_integral_of_variance_eq_zero hV2 hv0
        rwa [hmean_V] at hae0
      have hzero : ∫ x, |1 - V x| ∂P = 0 :=
        (integral_congr_ae (hae.mono fun x hx ↦ by rw [hx, sub_self, abs_zero])).trans
          (integral_zero Ω ℝ)
      linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      have hs_sq : s ^ 2 = variance V P := sq_sqrt (variance_nonneg V P)
      have hpt (x : Ω) : |1 - V x| ≤ (s ^ 2 + (V x - 1) ^ 2) / (2 * s) := by
        rw [le_div_iff₀ (by positivity)]
        have habs : |1 - V x| = |V x - 1| := abs_sub_comm 1 (V x)
        have hsq : |V x - 1| ^ 2 = (V x - 1) ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|V x - 1| - s)]
      calc ∫ x, |1 - V x| ∂P
          ≤ ∫ x, (s ^ 2 + (V x - 1) ^ 2) / (2 * s) ∂P :=
            integral_mono hint_abs
              (((integrable_const (s ^ 2)).add hint_sq).div_const (2 * s)) hpt
        _ = (s ^ 2 + variance V P) / (2 * s) := by
            rw [integral_div, integral_add (integrable_const _) hint_sq, integral_const, hvar]
            simp [probReal_univ]
        _ = s := by rw [← hs_sq]; field_simp [hs_pos.ne']; ring
  exact add_le_add (mul_le_mul_of_nonneg_left hcs (sqrt_nonneg _)) le_rfl

end ExchangeablePairStein

end ProbabilityTheory
