module

public import PaperLib.Topology.MetricSpace.BoxDimension
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.MeasureTheory.OptimalTransport.ArensEells
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Data.EReal.ENNReal
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Box-Counting Dimension Equivalence and Finite 1-Wasserstein Bridge

This module bridges two pairs of metric-geometry and optimal-transport formalizations across
`PaperLib` and `TauCeti`:

1. **Upper box-counting (Minkowski–Bouligand) dimension equivalence.**
   `PaperLib.Topology.MetricSpace.BoxDimension` defines `Metric.upperBoxDim : Set E → ℝ≥0∞` via
   bounded internal covering-number power laws (`Metric.HasBoxScaling`), whereas
   `PaperLib.Dynamics.Semigroup.BoxDimension` defines `Metric.eUpperBoxDim : Set E → EReal`,
   `Metric.HasFiniteUpperBoxDim`, and `Metric.realUpperBoxDim : Set E → ℝ` via logarithmic scale
   ratios of finite diameter coverings (`Metric.diamCoveringNumber`). We prove that on every
   totally bounded subset `K` of a pseudometric space,
   `(Metric.upperBoxDim K : EReal) = Metric.eUpperBoxDim K` and
   `Metric.realUpperBoxDim K = (Metric.upperBoxDim K).toReal`, establish the unconditional
   equivalence `Metric.HasFiniteUpperBoxDim K ↔ Metric.upperBoxDim K < ⊤`, exhibit a bounded
   non-totally-bounded witness in `ℓ^∞(ℕ, ℝ)` where `(Metric.upperBoxDim B : EReal) = ⊤ ≠ 0 =
   Metric.eUpperBoxDim B`, transfer Lipschitz, Hölder, bi-Lipschitz, and product inequalities
   between the two formulations, and record the Hausdorff comparison
   `dimH A ≤ Metric.upperBoxDim A` together with its strict-inequality witness `ℚ ∩ [0, 1]`.

2. **Finitely supported Arens–Eells `W_1` vs. measure-theoretic `TauCeti.wassersteinEDist 1`.**
   `PaperLib.MeasureTheory.OptimalTransport.ArensEells` defines finitely supported probability
   measures `OptimalTransport.FiniteProbMeasure X` and their finite-coupling `1`-Wasserstein metric
   `OptimalTransport.FiniteProbMeasure.wassersteinDist`, whereas
   `TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic` defines `TauCeti.wassersteinEDist p`
   on general Borel measures. On any metric space equipped with an opens-measurable structure, we
   construct the canonical Dirac-sum embedding `finiteProbToMeasure` and prove exact agreement
   `ENNReal.ofReal (μ.wassersteinDist ν) = TauCeti.wassersteinEDist 1 (finiteProbToMeasure μ)
   (finiteProbToMeasure ν)`, upgrading on separable standard Borel metric spaces to an isometric
   dense embedding into `TauCeti.WassersteinSpace 1 X`.

## Main declarations

- `Metric.DimTransportInterop.upperBoxDim_coe_eq_eUpperBoxDim`: exact agreement
  `(Metric.upperBoxDim K : EReal) = Metric.eUpperBoxDim K` for totally bounded `K`.
- `Metric.DimTransportInterop.realUpperBoxDim_eq_toReal_upperBoxDim`: real evaluation bridge
  `Metric.realUpperBoxDim K = (Metric.upperBoxDim K).toReal` for totally bounded `K`.
- `Metric.DimTransportInterop.hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top`,
  `Metric.DimTransportInterop.exists_isBounded_upperBoxDim_coe_ne_eUpperBoxDim`: unconditional
  finiteness equivalence and `ℓ^∞(ℕ, ℝ)` sharpness witness when total boundedness is omitted.
- `Metric.DimTransportInterop.upperBoxDim_image_le_of_lipschitzOnWith`,
  `Metric.DimTransportInterop.eUpperBoxDim_image_of_biLipschitzOnWith`,
  `Metric.DimTransportInterop.realUpperBoxDim_image_of_biLipschitzOnWith`,
  `Metric.DimTransportInterop.upperBoxDim_prod_le`: Lipschitz, bi-Lipschitz, and product bridges.
- `Metric.DimTransportInterop.hausdorffDim_le_upperBoxDim_bridge`,
  `Metric.DimTransportInterop.hausdorffDim_lt_upperBoxDim_ratUnitInterval`: Hausdorff dimension
  upper bound and strict-inequality witness on `ℚ ∩ [0, 1]`.
- `Metric.DimTransportInterop.finiteProbToMeasure`,
  `Metric.DimTransportInterop.finiteWassersteinDist_eq_tauCeti_wassersteinEDist`,
  `Metric.DimTransportInterop.isometry_finiteProbToWassersteinSpace`,
  `Metric.DimTransportInterop.denseRange_finiteProbToWassersteinSpace`: exact agreement between
  finitely supported Arens–Eells `W_1` and `TauCeti.wassersteinEDist 1`, plus isometric dense
  embedding into `TauCeti.WassersteinSpace 1 X`.
-/

public section

open Bornology Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Metric.DimTransportInterop

/-! ### 1. Upper Box-Counting Dimension Equivalence -/

section BoxDimUnification

/-- Coercion from `ℝ≥0∞` to `EReal` commutes with `Filter.limsup` along any non-trivial filter. -/
private lemma coe_ennreal_limsup {α : Type*} {l : Filter α} [l.NeBot] (u : α → ℝ≥0∞) :
    ((Filter.limsup u l : ℝ≥0∞) : EReal) = Filter.limsup (fun x ↦ (u x : EReal)) l := by
  rw [Filter.limsup_eq, Filter.limsup_eq, EReal.coe_ennreal_sInf]
  refine le_antisymm ?_ ?_
  · refine le_sInf fun b hb ↦ ?_
    obtain ⟨x₀, hx₀⟩ := hb.exists
    have hb0 : (0 : EReal) ≤ b := (EReal.coe_ennreal_nonneg (u x₀)).trans hx₀
    have hev : ∀ᶠ x in l, u x ≤ b.toENNReal := by
      filter_upwards [hb] with x hx
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mp (by rwa [EReal.coe_toENNReal hb0])
    exact (iInf₂_le b.toENNReal hev).trans_eq (EReal.coe_toENNReal hb0)
  · refine le_iInf₂ fun a ha ↦ sInf_le ?_
    filter_upwards [ha] with x hx
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hx

/-- Natural-number logarithm is nonnegative on `ℝ` (including `n = 0` via `Real.log 0 = 0`). -/
private lemma real_log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hn)

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- **Upper box-counting dimension equivalence.**
For every totally bounded subset `K` of a pseudometric space `E`, coercing the `ℝ≥0∞`-valued
covering-power-law dimension `Metric.upperBoxDim K` to `EReal` equals the logarithmic
diameter-covering `limsup` dimension `Metric.eUpperBoxDim K`. -/
theorem upperBoxDim_coe_eq_eUpperBoxDim {K : Set E} (hK : TotallyBounded K) :
    (Metric.upperBoxDim K : EReal) = Metric.eUpperBoxDim K := by
  have hlim : Metric.upperBoxDim K =
      Filter.limsup (fun ρ : ℝ ↦
        ENNReal.ofReal (Real.log (Metric.diamCoveringNumber ρ K : ℝ) / (-Real.log ρ)))
        (𝓝[>] 0) := by
    refine Metric.upperBoxDim_eq_limsup_log_div_neg_log hK.isBounded
      (c₁ := 1 / 2) (c₂ := 1) (r₀ := 1) (by norm_num) one_pos one_pos
      (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ ?_)
    · rw [one_mul]
      exact (Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded
        (Real.toNNReal_pos.mpr hρ.1) hK).trans_eq (by rw [Real.coe_toNNReal ρ hρ.1.le])
    · have hδ : 0 < (1 / 2 : ℝ) * ρ := by linarith [hρ.1]
      have htwo : 2 * ((Real.toNNReal ((1 / 2 : ℝ) * ρ) : ℝ≥0) : ℝ) = ρ := by
        rw [Real.coe_toNNReal _ hδ.le]; ring
      calc (Metric.diamCoveringNumber ρ K : ℕ∞)
        _ = (Metric.diamCoveringNumber (2 * (Real.toNNReal ((1 / 2 : ℝ) * ρ) : ℝ)) K : ℕ∞) := by
            rw [htwo]
        _ ≤ Metric.externalCoveringNumber (Real.toNNReal ((1 / 2 : ℝ) * ρ)) K :=
            Metric.natCast_diamCoveringNumber_two_mul_le_externalCoveringNumber _ K
        _ ≤ Metric.coveringNumber (Real.toNNReal ((1 / 2 : ℝ) * ρ)) K :=
            Metric.externalCoveringNumber_le_coveringNumber _ K
        _ ≤ Metric.packingNumber (Real.toNNReal ((1 / 2 : ℝ) * ρ)) K :=
            Metric.coveringNumber_le_packingNumber _ K
  rw [hlim, coe_ennreal_limsup, Metric.eUpperBoxDim_def]
  refine Filter.limsup_congr ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
  have hq : 0 ≤ Real.log (Metric.diamCoveringNumber ρ K : ℝ) / (-Real.log ρ) :=
    div_nonneg (real_log_natCast_nonneg _) (neg_nonneg.mpr (Real.log_nonpos hρ.1.le hρ.2.le))
  rw [EReal.coe_ennreal_ofReal, max_eq_left hq, Metric.boxDimScaleRatio_apply]

/-- Recovering `Metric.upperBoxDim K` from `Metric.eUpperBoxDim K` via `EReal.toENNReal` on
totally bounded sets. -/
theorem upperBoxDim_eq_toENNReal_eUpperBoxDim {K : Set E} (hK : TotallyBounded K) :
    Metric.upperBoxDim K = (Metric.eUpperBoxDim K).toENNReal := by
  rw [← upperBoxDim_coe_eq_eUpperBoxDim hK, EReal.toENNReal_coe]

/-- **Real upper box-counting dimension bridge.**
For every totally bounded subset `K` of a pseudometric space `E`, `Metric.realUpperBoxDim K`
agrees with `(Metric.upperBoxDim K).toReal`. -/
theorem realUpperBoxDim_eq_toReal_upperBoxDim {K : Set E} (hK : TotallyBounded K) :
    Metric.realUpperBoxDim K = (Metric.upperBoxDim K).toReal := by
  rw [Metric.realUpperBoxDim_def, ← upperBoxDim_coe_eq_eUpperBoxDim hK, EReal.toReal_coe_ennreal]

/-- Every subset `K ⊆ E` with `Metric.upperBoxDim K < ⊤` is automatically totally bounded. -/
theorem totallyBounded_of_upperBoxDim_lt_top {K : Set E} (hK : Metric.upperBoxDim K < ⊤) :
    TotallyBounded K := by
  obtain ⟨s, -, C, hC⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt hK
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  let δ : ℝ≥0 := min (Real.toNNReal (ε / 2)) 1
  have hδ_pos : 0 < δ := lt_min (Real.toNNReal_pos.mpr (half_pos hε)) zero_lt_one
  have hδ_le : δ ≤ 1 := min_le_right _ _
  have hcov_ne_top : Metric.coveringNumber δ K ≠ ⊤ := fun htop ↦ by
    have hle := hC.2 hδ_pos hδ_le
    have htop' : (Metric.coveringNumber δ K : ℝ≥0∞) = ⊤ := by simp [htop]
    rw [htop'] at hle
    exact (lt_of_le_of_lt hle ENNReal.coe_lt_top).false
  refine ⟨Metric.minimalCover δ K, Metric.finite_minimalCover, ?_⟩
  intro x hx
  rcases Set.mem_iUnion₂.mp
      (Metric.isCover_iff_subset_iUnion_closedBall.mp
        (Metric.isCover_minimalCover hcov_ne_top) hx) with ⟨y, hy, hxy⟩
  refine Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr ?_⟩
  have hδ_lt : (δ : ℝ) < ε := by
    calc (δ : ℝ)
      _ ≤ (Real.toNNReal (ε / 2) : ℝ) := NNReal.coe_le_coe.mpr (min_le_left _ _)
      _ = ε / 2 := Real.coe_toNNReal _ (half_pos hε).le
      _ < ε := half_lt_self hε
  exact (Metric.mem_closedBall.mp hxy).trans_lt hδ_lt

/-- **Unconditional finite-dimension equivalence.**
On any pseudometric space `E` and any subset `K ⊆ E` (with no a priori boundedness or total
boundedness hypothesis), `Metric.HasFiniteUpperBoxDim K` holds if and only if
`Metric.upperBoxDim K < ⊤`. -/
theorem hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top {K : Set E} :
    Metric.HasFiniteUpperBoxDim K ↔ Metric.upperBoxDim K < ⊤ := by
  constructor
  · intro hK
    have hlt : (Metric.upperBoxDim K : EReal) < (⊤ : ℝ≥0∞) := by
      simpa [upperBoxDim_coe_eq_eUpperBoxDim hK.totallyBounded] using hK.eUpperBoxDim_lt_top
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.mp hlt
  · intro hlt
    have htb : TotallyBounded K := totallyBounded_of_upperBoxDim_lt_top hlt
    refine ⟨htb, ?_⟩
    rw [← upperBoxDim_coe_eq_eUpperBoxDim htb, ← EReal.coe_ennreal_top]
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hlt

/-- Under `Metric.HasFiniteUpperBoxDim K`, `ENNReal.ofReal (Metric.realUpperBoxDim K)` recovers
`Metric.upperBoxDim K` without `⊤ ↦ 0` truncation. -/
theorem ofReal_realUpperBoxDim_eq_upperBoxDim {K : Set E}
    (hK : Metric.HasFiniteUpperBoxDim K) :
    ENNReal.ofReal (Metric.realUpperBoxDim K) = Metric.upperBoxDim K := by
  have hlt : Metric.upperBoxDim K < ⊤ := hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mp hK
  rw [realUpperBoxDim_eq_toReal_upperBoxDim hK.totallyBounded, ENNReal.ofReal_toReal hlt.ne]

/-! ### Sharpness Witness Without Total Boundedness -/

/-- On `ℓ^∞(ℕ, ℝ)`, the closed unit ball has `Metric.upperBoxDim = ⊤`. -/
theorem upperBoxDim_closedBall_lp_top :
    Metric.upperBoxDim (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1) = ⊤ := by
  rw [← not_lt_top_iff]
  exact Metric.not_hasFiniteUpperBoxDim_closedBall_lp_top ∘
    hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mpr

/-- On `ℓ^∞(ℕ, ℝ)`, the closed unit ball admits no finite diameter-`r` cover at any scale
`0 < r < 1`, so `Metric.diamCoveringNumber r` collapses to `sInf ∅ = 0` and
`Metric.eUpperBoxDim` evaluates to `0`. -/
theorem eUpperBoxDim_closedBall_lp_top :
    Metric.eUpperBoxDim (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1) = 0 := by
  let B : Set (lp (fun _ : ℕ ↦ ℝ) ⊤) := Metric.closedBall 0 1
  have hno_cov : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, ¬ Metric.HasDiamCover r B n := by
    rintro r ⟨_, hr1⟩ n ⟨U, hU_cov, hU_diam⟩
    let e : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤ := fun k ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ k 1
    have he_mem : ∀ k, e k ∈ B := fun k ↦ by
      rw [mem_closedBall_zero_iff, lp.norm_single ENNReal.zero_lt_top]; simp
    choose idx hidx using fun k : Fin (n + 1) ↦ Set.mem_iUnion.mp (hU_cov (he_mem k.1))
    obtain ⟨k₁, k₂, hne, hidx_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simp)
    have hdist_le : dist (e k₁.1) (e k₂.1) ≤ r :=
      (Metric.dist_le_diam_of_mem (hU_diam (idx k₁)).1 (hidx k₁)
        (hidx_eq ▸ hidx k₂)).trans (hU_diam (idx k₁)).2
    have hdist_ge : (1 : ℝ) ≤ dist (e k₁.1) (e k₂.1) := by
      rw [dist_eq_norm]
      simpa [e, lp.single_apply, show k₁.1 ≠ k₂.1 from fun h ↦ hne (Fin.ext h)] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero (e k₁.1 - e k₂.1) k₁.1
    linarith
  have hzero : Metric.boxDimScaleRatio (Metric.diamCoveringNumber · B) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hemp : {n : ℕ | Metric.HasDiamCover r B n} = ∅ :=
      Set.eq_empty_of_forall_notMem (hno_cov r hr)
    have h0 : Metric.diamCoveringNumber r B = 0 := by
      rw [Metric.diamCoveringNumber_def, hemp, Nat.sInf_empty]
    simp [Metric.boxDimScaleRatio_apply, h0]
  rw [Metric.eUpperBoxDim_def, Filter.limsup_congr hzero, Filter.limsup_const]

/-- **Sharpness of `TotallyBounded` in `upperBoxDim_coe_eq_eUpperBoxDim`.**
There exists a bounded subset of `ℓ^∞(ℕ, ℝ)` for which `(Metric.upperBoxDim B : EReal) = ⊤`
whereas `Metric.eUpperBoxDim B = 0`, showing that `Bornology.IsBounded` alone cannot replace
`TotallyBounded`. -/
theorem exists_isBounded_upperBoxDim_coe_ne_eUpperBoxDim :
    ∃ B : Set (lp (fun _ : ℕ ↦ ℝ) ⊤),
      Bornology.IsBounded B ∧ (Metric.upperBoxDim B : EReal) ≠ Metric.eUpperBoxDim B :=
  ⟨Metric.closedBall 0 1, Metric.isBounded_closedBall, by
    rw [upperBoxDim_closedBall_lp_top, eUpperBoxDim_closedBall_lp_top, EReal.coe_ennreal_top]
    exact EReal.top_ne_zero⟩

end BoxDimUnification

/-! ### 2. Lipschitz, Bi-Lipschitz, and Product Bridges -/

section LipschitzAndProductBridges

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- Boundedness of the image of a bounded set under a `LipschitzOnWith` map. -/
private lemma isBounded_image_of_lipschitzOnWith {L : ℝ≥0} {f : E → F} {K : Set E}
    (hf : LipschitzOnWith L f K) (hK : Bornology.IsBounded K) :
    Bornology.IsBounded (f '' K) := by
  rcases Metric.isBounded_iff.mp hK with ⟨D, hD⟩
  refine Metric.isBounded_iff.mpr ⟨(L : ℝ) * max D 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hf.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_left ((hD hx hy).trans (le_max_left D 0)) L.coe_nonneg)

/-- Total boundedness of the image of a totally bounded set under a `LipschitzOnWith` map. -/
private lemma totallyBounded_image_of_lipschitzOnWith {L : ℝ≥0} {f : E → F} {K : Set E}
    (hf : LipschitzOnWith L f K) (hK : TotallyBounded K) :
    TotallyBounded (f '' K) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  let M : ℝ := max (L : ℝ) 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right (L : ℝ) 1)
  let δ : ℝ≥0 := Real.toNNReal (ε / (2 * M))
  have hδ_pos : 0 < δ := Real.toNNReal_pos.mpr (by positivity)
  obtain ⟨N, hNK, hNf, hN_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hδ_pos.ne' hK
  refine ⟨f '' N, hNf.image f, ?_⟩
  rintro _ ⟨x, hxK, rfl⟩
  rcases Set.mem_iUnion₂.mp
      (Metric.isCover_iff_subset_iUnion_closedBall.mp hN_cov hxK) with ⟨y, hyN, hxy⟩
  refine Set.mem_iUnion₂.mpr ⟨f y, Set.mem_image_of_mem f hyN, Metric.mem_ball.mpr ?_⟩
  have hxy_le : dist x y ≤ ε / (2 * M) := by
    simpa [δ, Real.coe_toNNReal _ (by positivity : 0 ≤ ε / (2 * M))] using
      Metric.mem_closedBall.mp hxy
  calc dist (f x) (f y)
    _ ≤ (L : ℝ) * dist x y := hf.dist_le_mul x hxK y (hNK hyN)
    _ ≤ M * (ε / (2 * M)) :=
        mul_le_mul (le_max_left (L : ℝ) 1) hxy_le dist_nonneg hM_pos.le
    _ = ε / 2 := by field_simp [hM_pos.ne']
    _ < ε := half_lt_self hε

/-- **Unconditional Lipschitz upper bound for `Metric.upperBoxDim`.**
For any subset `K ⊆ E` and any `L`-Lipschitz map `f` on `K`,
`Metric.upperBoxDim (f '' K) ≤ Metric.upperBoxDim K`. -/
theorem upperBoxDim_image_le_of_lipschitzOnWith {L : ℝ≥0} {f : E → F} {K : Set E}
    (hf : LipschitzOnWith L f K) :
    Metric.upperBoxDim (f '' K) ≤ Metric.upperBoxDim K := by
  by_cases hK_bdd : Bornology.IsBounded K
  · let M : ℝ≥0 := max L 1
    have hM_one : (1 : ℝ≥0) ≤ M := le_max_right L 1
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_one
    have hfM : LipschitzOnWith M f K := hf.weaken (le_max_left L 1)
    refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
    refine Metric.upperBoxDim_le_of_hasBoxScaling (C := C * M ^ (s : ℝ))
      ⟨isBounded_image_of_lipschitzOnWith hf hK_bdd, fun ε hε0 hε1 ↦ ?_⟩
    let ε' : ℝ≥0 := ε / M
    have hε'_pos : 0 < ε' := div_pos hε0 hM_pos
    have hε'_le : ε' ≤ 1 := (div_le_self zero_le hM_one).trans hε1
    have hε_eq : ε = M * ε' := by
      ext; push_cast
      exact (mul_div_cancel₀ (ε : ℝ) (NNReal.coe_pos.mpr hM_pos).ne').symm
    have hcov : Metric.coveringNumber ε (f '' K) ≤ Metric.coveringNumber ε' K := by
      rw [hε_eq]
      exact Metric.coveringNumber_image_le_of_lipschitzOnWith hfM
    have hscale : C * ε'⁻¹ ^ (s : ℝ) = (C * M ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
      dsimp [ε']
      rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow, ← mul_assoc]
    exact (ENat.toENNReal_mono hcov).trans
      ((hC.2 hε'_pos hε'_le).trans_eq (congrArg ENNReal.ofNNReal hscale))
  · rw [Metric.upperBoxDim_eq_top_of_not_isBounded hK_bdd]
    exact le_top

/-- **Unconditional Lipschitz upper bound for `Metric.lowerBoxDim`.**
For any subset `K ⊆ E` and any `L`-Lipschitz map `f` on `K`,
`Metric.lowerBoxDim (f '' K) ≤ Metric.lowerBoxDim K`. -/
theorem lowerBoxDim_image_le_of_lipschitzOnWith {L : ℝ≥0} {f : E → F} {K : Set E}
    (hf : LipschitzOnWith L f K) :
    Metric.lowerBoxDim (f '' K) ≤ Metric.lowerBoxDim K := by
  by_cases hK_bdd : Bornology.IsBounded K
  · let M : ℝ≥0 := max L 1
    have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right L 1)
    have hfM : LipschitzOnWith M f K := hf.weaken (le_max_left L 1)
    refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
    refine Metric.lowerBoxDim_le_of_hasLowerBoxScaling (C := C * M ^ (s : ℝ))
      ⟨isBounded_image_of_lipschitzOnWith hf hK_bdd, fun δ hδ ↦ ?_⟩
    obtain ⟨ε', hε'0, hε'δ, hcov'⟩ := hC.2 (div_pos hδ hM_pos)
    refine ⟨M * ε', mul_pos hM_pos hε'0,
      (mul_le_mul_of_nonneg_left hε'δ zero_le).trans_eq (mul_div_cancel₀ δ hM_pos.ne'), ?_⟩
    have hcov := Metric.coveringNumber_image_le_of_lipschitzOnWith (ε := ε') hfM
    have hscale : C * ε'⁻¹ ^ (s : ℝ) = (C * M ^ (s : ℝ)) * (M * ε')⁻¹ ^ (s : ℝ) := by
      rw [mul_inv, NNReal.mul_rpow, NNReal.inv_rpow, NNReal.inv_rpow]
      calc C * (ε' ^ (s : ℝ))⁻¹
        _ = C * ((M ^ (s : ℝ) * (M ^ (s : ℝ))⁻¹) * (ε' ^ (s : ℝ))⁻¹) := by
            rw [mul_inv_cancel₀ (NNReal.rpow_pos hM_pos).ne', one_mul]
        _ = (C * M ^ (s : ℝ)) * ((M ^ (s : ℝ))⁻¹ * (ε' ^ (s : ℝ))⁻¹) := by ring
    exact (ENat.toENNReal_mono hcov).trans
      (hcov'.trans_eq (congrArg ENNReal.ofNNReal hscale))
  · rw [Metric.lowerBoxDim_eq_top_of_not_isBounded hK_bdd]
    exact le_top

/-- **Hölder image scaling for `Metric.upperBoxDim`.**
For any subset `K ⊆ E`, `L ≥ 0`, `θ > 0`, and a `θ`-Hölder map `f : E → F` on `K`,
`Metric.upperBoxDim (f '' K) ≤ ENNReal.ofReal θ⁻¹ * Metric.upperBoxDim K`. -/
theorem upperBoxDim_image_le_of_holderOnWith {f : E → F} {K : Set E} {L θ : ℝ}
    (hL : 0 ≤ L) (hθ : 0 < θ)
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ L * dist x y ^ θ) :
    Metric.upperBoxDim (f '' K) ≤ ENNReal.ofReal θ⁻¹ * Metric.upperBoxDim K := by
  by_cases hfin : Metric.upperBoxDim K < ⊤
  · have hK_fin : Metric.HasFiniteUpperBoxDim K :=
      hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mpr hfin
    have himg_fin : Metric.HasFiniteUpperBoxDim (f '' K) :=
      hK_fin.image_of_dist_le_mul_rpow hL hθ hf
    rw [← ofReal_realUpperBoxDim_eq_upperBoxDim himg_fin,
      ← ofReal_realUpperBoxDim_eq_upperBoxDim hK_fin,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hθ.le)]
    exact ENNReal.ofReal_le_ofReal (Metric.realUpperBoxDim_image_le_of_dist_le_mul_rpow hL hθ hf
      hK_fin)
  · have htop : Metric.upperBoxDim K = ⊤ := not_lt_top_iff.mp hfin
    have hpos : ENNReal.ofReal θ⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr hθ)).ne'
    rw [htop, ENNReal.mul_top hpos]
    exact le_top

/-- **Bi-Lipschitz invariance of `Metric.eUpperBoxDim` on totally bounded subsets.** -/
theorem eUpperBoxDim_image_of_biLipschitzOnWith {K₁ K₂ : ℝ≥0} {f : E → F} {K : Set E}
    (hK : TotallyBounded K) (hf : BiLipschitzOnWith K₁ K₂ f K) :
    Metric.eUpperBoxDim (f '' K) = Metric.eUpperBoxDim K := by
  have hfK : TotallyBounded (f '' K) :=
    totallyBounded_image_of_lipschitzOnWith hf.lipschitzOnWith hK
  rw [← upperBoxDim_coe_eq_eUpperBoxDim hfK, ← upperBoxDim_coe_eq_eUpperBoxDim hK,
    hf.upperBoxDim_image]

/-- **Unconditional bi-Lipschitz invariance of `Metric.HasFiniteUpperBoxDim`.** -/
theorem hasFiniteUpperBoxDim_image_iff_of_biLipschitzOnWith {K₁ K₂ : ℝ≥0} {f : E → F} {K : Set E}
    (hf : BiLipschitzOnWith K₁ K₂ f K) :
    Metric.HasFiniteUpperBoxDim (f '' K) ↔ Metric.HasFiniteUpperBoxDim K := by
  rw [hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top, hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top,
    hf.upperBoxDim_image]

/-- **Bi-Lipschitz invariance of `Metric.realUpperBoxDim` on totally bounded subsets.** -/
theorem realUpperBoxDim_image_of_biLipschitzOnWith {K₁ K₂ : ℝ≥0} {f : E → F} {K : Set E}
    (hK : TotallyBounded K) (hf : BiLipschitzOnWith K₁ K₂ f K) :
    Metric.realUpperBoxDim (f '' K) = Metric.realUpperBoxDim K := by
  rw [Metric.realUpperBoxDim_def, Metric.realUpperBoxDim_def,
    eUpperBoxDim_image_of_biLipschitzOnWith hK hf]

/-- **Unconditional product subadditivity for `Metric.upperBoxDim`.** -/
theorem upperBoxDim_prod_le (A : Set E) (B : Set F) :
    Metric.upperBoxDim (A ×ˢ B) ≤ Metric.upperBoxDim A + Metric.upperBoxDim B := by
  by_cases hfin : Metric.upperBoxDim A < ⊤ ∧ Metric.upperBoxDim B < ⊤
  · have hA_fin : Metric.HasFiniteUpperBoxDim A :=
      hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mpr hfin.1
    have hB_fin : Metric.HasFiniteUpperBoxDim B :=
      hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mpr hfin.2
    have hAB_fin : Metric.HasFiniteUpperBoxDim (A ×ˢ B) := hA_fin.prod hB_fin
    rw [← ofReal_realUpperBoxDim_eq_upperBoxDim hAB_fin,
      ← ofReal_realUpperBoxDim_eq_upperBoxDim hA_fin,
      ← ofReal_realUpperBoxDim_eq_upperBoxDim hB_fin,
      ← ENNReal.ofReal_add (Metric.realUpperBoxDim_nonneg A) (Metric.realUpperBoxDim_nonneg B)]
    exact ENNReal.ofReal_le_ofReal (Metric.realUpperBoxDim_prod_le hA_fin hB_fin)
  · rw [not_and_or] at hfin
    rcases hfin with hA_top | hB_top
    · rw [not_lt_top_iff.mp hA_top, top_add]; exact le_top
    · rw [not_lt_top_iff.mp hB_top, add_top]; exact le_top

end LipschitzAndProductBridges

/-! ### 3. Hausdorff Dimension Comparison and Strict-Inequality Witness -/

section HausdorffDimensionBridge

variable {X : Type*} [MetricSpace X]

/-- **Hausdorff-to-upper-box dimension bridge.**
For every subset `A` of a metric space `X`, `dimH A ≤ Metric.upperBoxDim A`. -/
theorem hausdorffDim_le_upperBoxDim_bridge (A : Set X) :
    dimH A ≤ Metric.upperBoxDim A :=
  (Metric.dimH_le_lowerBoxDim A).trans (Metric.lowerBoxDim_le_upperBoxDim A)

/-- For any totally bounded subset `A` of a metric space `X`, `(dimH A : EReal) ≤
Metric.eUpperBoxDim A`. -/
theorem hausdorffDim_le_eUpperBoxDim_of_totallyBounded {A : Set X} (hA : TotallyBounded A) :
    (dimH A : EReal) ≤ Metric.eUpperBoxDim A := by
  rw [← upperBoxDim_coe_eq_eUpperBoxDim hA]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hausdorffDim_le_upperBoxDim_bridge A)

/-- Under `Metric.HasFiniteUpperBoxDim A` on a metric space `X`,
`(dimH A).toReal ≤ Metric.realUpperBoxDim A`. -/
theorem toReal_hausdorffDim_le_realUpperBoxDim {A : Set X}
    (hA : Metric.HasFiniteUpperBoxDim A) :
    (dimH A).toReal ≤ Metric.realUpperBoxDim A := by
  rw [realUpperBoxDim_eq_toReal_upperBoxDim hA.totallyBounded]
  exact ENNReal.toReal_mono (hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mp hA).ne
    (hausdorffDim_le_upperBoxDim_bridge A)

/-- The rational points in the compact unit interval `[0, 1] ⊆ ℝ`. -/
def ratUnitInterval : Set ℝ :=
  Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc 0 1

/-- Definitional unfolding of `ratUnitInterval`. -/
theorem ratUnitInterval_def :
    ratUnitInterval = Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc 0 1 := by
  rfl

/-- The topological closure of `ratUnitInterval` in `ℝ` is `Set.Icc 0 1`. -/
private lemma closure_ratUnitInterval : closure ratUnitInterval = Set.Icc 0 1 := by
  refine Subset.antisymm (closure_minimal Set.inter_subset_right isClosed_Icc) fun x hx ↦ ?_
  rcases Set.mem_Icc.mp hx with ⟨hx0, hx1⟩
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let l : ℝ := max 0 (x - ε / 2)
  let u : ℝ := min 1 (x + ε / 2)
  have hlu : l < u := by
    simp only [l, u, lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨q, hlq, hqu⟩ := exists_rat_btwn hlu
  have h0q : (0 : ℝ) ≤ q := (le_max_left 0 (x - ε / 2)).trans hlq.le
  have hq1 : (q : ℝ) ≤ 1 := hqu.le.trans (min_le_left 1 (x + ε / 2))
  have hx_lo : x - ε / 2 < q := (le_max_right 0 (x - ε / 2)).trans_lt hlq
  have hx_hi : (q : ℝ) < x + ε / 2 := hqu.trans_le (min_le_right 1 (x + ε / 2))
  exact ⟨q, ⟨⟨q, rfl⟩, ⟨h0q, hq1⟩⟩, by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩

/-- Because `ratUnitInterval` is countable, its Hausdorff dimension vanishes. -/
@[simp]
theorem hausdorffDim_ratUnitInterval : dimH ratUnitInterval = 0 :=
  ((Set.countable_range ((↑) : ℚ → ℝ)).mono
    (Set.inter_subset_left : ratUnitInterval ⊆ Set.range ((↑) : ℚ → ℝ))).dimH_zero

/-- Because `ratUnitInterval` is dense in `[0, 1]`, closure invariance gives
`Metric.upperBoxDim ratUnitInterval = 1`. -/
@[simp]
theorem upperBoxDim_ratUnitInterval : Metric.upperBoxDim ratUnitInterval = 1 := by
  rw [← Metric.upperBoxDim_closure, closure_ratUnitInterval, Metric.upperBoxDim_Icc_zero_one]

/-- Real upper box-counting dimension evaluation `Metric.realUpperBoxDim ratUnitInterval = 1`. -/
@[simp]
theorem realUpperBoxDim_ratUnitInterval : Metric.realUpperBoxDim ratUnitInterval = 1 := by
  have htb : TotallyBounded ratUnitInterval :=
    isCompact_Icc.totallyBounded.subset Set.inter_subset_right
  rw [realUpperBoxDim_eq_toReal_upperBoxDim htb, upperBoxDim_ratUnitInterval, ENNReal.toReal_one]

/-- **Strict-inequality witness for `hausdorffDim_le_upperBoxDim_bridge`.**
On `ℚ ∩ [0, 1] ⊆ ℝ`, `dimH ratUnitInterval = 0 < 1 = Metric.upperBoxDim ratUnitInterval`. -/
theorem hausdorffDim_lt_upperBoxDim_ratUnitInterval :
    dimH ratUnitInterval < Metric.upperBoxDim ratUnitInterval := by
  rw [hausdorffDim_ratUnitInterval, upperBoxDim_ratUnitInterval]
  exact zero_lt_one

end HausdorffDimensionBridge

/-! ### 4. Canonical Measure Embedding and Exact Finite `W_1` Bridge -/

section FiniteWassersteinBridge

/-- Pointwise evaluation of a finite sum of measures on any set `t : Set α`. -/
private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, m i) t = ∑ i ∈ s, m i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Bochner integrability with respect to a finite sum of measures. -/
private lemma integrable_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {m : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (m i)) :
    Integrable f (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Bochner integral linearity with respect to a finite sum of measures. -/
private lemma integral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {m : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (m i)) :
    ∫ x, f x ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫ x, f x ∂(m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable f (m i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, integral_add_measure hfa (integrable_finset_sum_measure' s hfs),
      Finset.sum_insert ha, ih hfs]

/-- Canonical realization of an Arens–Eells finitely supported probability measure
`μ : OptimalTransport.FiniteProbMeasure X` as a Borel/measurable `MeasureTheory.Measure X`:
`∑ x ∈ μ.support, ENNReal.ofReal (μ.toFun x) • Measure.dirac x`. -/
noncomputable def finiteProbToMeasure {X : Type*} [MeasurableSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) : MeasureTheory.Measure X :=
  ∑ x ∈ μ.support, ENNReal.ofReal (μ.toFun x) • MeasureTheory.Measure.dirac x

/-- Definitional unfolding of `finiteProbToMeasure`. -/
theorem finiteProbToMeasure_def {X : Type*} [MeasurableSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) :
    finiteProbToMeasure μ =
      ∑ x ∈ μ.support, ENNReal.ofReal (μ.toFun x) • MeasureTheory.Measure.dirac x := by
  rfl

/-- Evaluation of `finiteProbToMeasure μ` on any measurable set `s : Set X`. -/
private lemma finiteProbToMeasure_apply {X : Type*} [MeasurableSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) {s : Set X} (hs : MeasurableSet s) :
    finiteProbToMeasure μ s =
      ∑ x ∈ μ.support, ENNReal.ofReal (μ.toFun x) * s.indicator 1 x := by
  simp [finiteProbToMeasure_def, Measure.dirac_apply' _ hs]

/-- `finiteProbToMeasure` sends `OptimalTransport.FiniteProbMeasure.dirac x` to
`MeasureTheory.Measure.dirac x`. -/
@[simp]
theorem finiteProbToMeasure_dirac {X : Type*} [MeasurableSpace X] (x : X) :
    finiteProbToMeasure (OptimalTransport.FiniteProbMeasure.dirac x) =
      MeasureTheory.Measure.dirac x := by
  simp [finiteProbToMeasure_def]

/-- Total mass of `finiteProbToMeasure μ` is `1`. -/
@[simp]
theorem finiteProbToMeasure_univ {X : Type*} [MeasurableSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) :
    finiteProbToMeasure μ Set.univ = 1 := by
  rw [finiteProbToMeasure_apply μ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ μ.nonneg x), μ.sum_support_eq_one,
    ENNReal.ofReal_one]

/-- Every `finiteProbToMeasure μ` is a probability measure. -/
theorem isProbabilityMeasure_finiteProbToMeasure {X : Type*} [MeasurableSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) :
    MeasureTheory.IsProbabilityMeasure (finiteProbToMeasure μ) :=
  ⟨finiteProbToMeasure_univ μ⟩

/-- On a measurable-singleton space, `finiteProbToMeasure μ` assigns mass `0` to the complement of
`μ.support`. -/
theorem finiteProbToMeasure_compl_support {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : OptimalTransport.FiniteProbMeasure X) :
    finiteProbToMeasure μ ((μ.support : Set X)ᶜ) = 0 := by
  rw [finiteProbToMeasure_def, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x μ.support.measurableSet.compl]
  have hx_not : x ∉ ((μ.support : Set X)ᶜ) := by simp [hx]
  simp [Set.indicator_of_notMem hx_not]

/-- On a measurable-singleton space, `finiteProbToMeasure μ {x}` recovers the point weight
`ENNReal.ofReal (μ.toFun x)`. -/
@[simp]
theorem finiteProbToMeasure_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : OptimalTransport.FiniteProbMeasure X) (x : X) :
    finiteProbToMeasure μ {x} = ENNReal.ofReal (μ.toFun x) := by
  classical
  rw [finiteProbToMeasure_apply μ (MeasurableSet.singleton x)]
  by_cases hx : x ∈ μ.support
  · rw [Finset.sum_eq_single x
      (fun y _ hyx ↦ by simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyx)])
      (fun h ↦ absurd hx h)]
    simp
  · rw [Finset.sum_eq_zero fun y hy ↦ by
      have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyx)]]
    have h0 : μ.toFun x = 0 := by
      simpa [OptimalTransport.FiniteProbMeasure.mem_support_iff] using hx
    simp [h0]

/-- On a measurable-singleton space, `finiteProbToMeasure` is injective. -/
theorem finiteProbToMeasure_injective {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] :
    Function.Injective (finiteProbToMeasure (X := X)) := by
  intro μ ν h
  ext x
  have hx := congrArg (fun m : Measure X ↦ (m {x}).toReal) h
  simpa only [finiteProbToMeasure_singleton, ENNReal.toReal_ofReal (μ.nonneg x),
    ENNReal.toReal_ofReal (ν.nonneg x)] using hx

/-- Helper: pushing a nonnegative finitely supported Dirac sum forward along a measurable map
matches `Finsupp.mapDomain`. -/
private lemma map_sum_dirac_eq_mapDomain {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (w : α →₀ ℝ) (hw : ∀ a, 0 ≤ w a) {g : α → β} (hg : Measurable g) :
    (∑ a ∈ w.support, ENNReal.ofReal (w a) • Measure.dirac a).map g =
      ∑ b ∈ (w.mapDomain g).support, ENNReal.ofReal ((w.mapDomain g) b) • Measure.dirac b := by
  ext s hs
  classical
  rw [Measure.map_apply hg hs, finset_sum_measure_apply, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hg hs),
    Measure.dirac_apply' _ hs]
  let indB : β → ℝ := fun b ↦ if b ∈ s then 1 else 0
  have hindA : ∀ a, (g ⁻¹' s).indicator (1 : α → ℝ≥0∞) a = ENNReal.ofReal (indB (g a)) := fun a ↦ by
    by_cases ha : g a ∈ s <;> simp [indB, ha]
  have hindB : ∀ b, s.indicator (1 : β → ℝ≥0∞) b = ENNReal.ofReal (indB b) := fun b ↦ by
    by_cases hb : b ∈ s <;> simp [indB, hb]
  have hindB_nonneg : ∀ b, 0 ≤ indB b := fun b ↦ by dsimp [indB]; split_ifs <;> norm_num
  have hmap_nonneg : ∀ b, 0 ≤ (w.mapDomain g) b := fun b ↦ by
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    dsimp only; rw [Finsupp.single_apply]; split_ifs; exacts [hw a, le_rfl]
  simp_rw [hindA, hindB]
  have lhs_eq : (∑ a ∈ w.support, ENNReal.ofReal (w a) * ENNReal.ofReal (indB (g a))) =
      ENNReal.ofReal (w.sum fun a r ↦ r * indB (g a)) := by
    rw [Finsupp.sum, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg (hw a) (hindB_nonneg _)]
    exact Finset.sum_congr rfl fun a _ ↦ (ENNReal.ofReal_mul (hw a)).symm
  have rhs_eq : (∑ b ∈ (w.mapDomain g).support,
        ENNReal.ofReal ((w.mapDomain g) b) * ENNReal.ofReal (indB b)) =
      ENNReal.ofReal ((w.mapDomain g).sum fun b r ↦ r * indB b) := by
    rw [Finsupp.sum,
      ENNReal.ofReal_sum_of_nonneg fun b _ ↦ mul_nonneg (hmap_nonneg b) (hindB_nonneg _)]
    exact Finset.sum_congr rfl fun b _ ↦ (ENNReal.ofReal_mul (hmap_nonneg b)).symm
  rw [lhs_eq, rhs_eq,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]

/-- `finiteProbToMeasure` intertwines `OptimalTransport.FiniteProbMeasure.map` with
`MeasureTheory.Measure.map` along any measurable map `f : X → Y`. -/
theorem finiteProbToMeasure_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : OptimalTransport.FiniteProbMeasure X) {f : X → Y} (hf : Measurable f) :
    finiteProbToMeasure (μ.map f) = (finiteProbToMeasure μ).map f := by
  simpa [finiteProbToMeasure_def, OptimalTransport.FiniteProbMeasure.support_def] using
    (map_sum_dirac_eq_mapDomain μ.toFun μ.nonneg hf).symm

/-- Every measurable real-valued function is Bochner integrable against `finiteProbToMeasure μ`. -/
theorem integrable_finiteProbToMeasure_of_measurable {X : Type*} [MeasurableSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) {f : X → ℝ} (hf : Measurable f) :
    Integrable f (finiteProbToMeasure μ) := by
  rw [finiteProbToMeasure_def]
  refine integrable_finset_sum_measure' μ.support fun x _ ↦ ?_
  have hdirac : Integrable f (Measure.dirac x) :=
    ⟨hf.aestronglyMeasurable, by simp [HasFiniteIntegral, lintegral_dirac' _ hf.eNorm]⟩
  exact hdirac.smul_measure ENNReal.ofReal_ne_top

/-- Bochner integration of an integrable function `f : X → ℝ` against `finiteProbToMeasure μ`
agrees with the finite expectation `μ.integral f`. -/
theorem integral_finiteProbToMeasure {X : Type*} [MeasurableSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) {f : X → ℝ}
    (hf : Integrable f (finiteProbToMeasure μ)) :
    ∫ x, f x ∂(finiteProbToMeasure μ) = μ.integral f := by
  have hsum : ∀ x ∈ μ.support,
      Integrable f (ENNReal.ofReal (μ.toFun x) • Measure.dirac x) := fun x hx ↦ by
    classical
    have hle : ENNReal.ofReal (μ.toFun x) • Measure.dirac x ≤ finiteProbToMeasure μ := by
      rw [finiteProbToMeasure_def, ← Finset.add_sum_erase _ _ hx]
      exact Measure.le_add_right le_rfl
    exact hf.mono_measure hle
  rw [finiteProbToMeasure_def, integral_finset_sum_measure' μ.support hsum]
  rw [OptimalTransport.FiniteProbMeasure.integral_def, Finsupp.sum,
    OptimalTransport.FiniteProbMeasure.support_def]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (μ.nonneg x)]
  have hpos : 0 < μ.toFun x := lt_of_le_of_ne (μ.nonneg x)
    (Ne.symm (Finsupp.mem_support_iff.mp hx))
  have hc0 : ENNReal.ofReal (μ.toFun x) ≠ 0 := ENNReal.ofReal_pos.mpr hpos |>.ne'
  have hdirac_int : Integrable f (Measure.dirac x) := by
    have hsm := hsum x hx
    simpa [smul_smul, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top] using
      hsm.smul_measure (c := (ENNReal.ofReal (μ.toFun x))⁻¹)
        (ENNReal.inv_ne_top.mpr hc0)
  have hasm := hdirac_int.aestronglyMeasurable
  have hfx : f x = hasm.mk f x := by
    by_contra hne
    have h0 : Measure.dirac x {y | ¬f y = hasm.mk f y} = 0 := ae_iff.mp hasm.ae_eq_mk
    rw [Measure.dirac_apply_of_mem hne] at h0
    exact one_ne_zero h0
  rw [integral_congr_ae hasm.ae_eq_mk, integral_dirac' _ x hasm.stronglyMeasurable_mk, ← hfx]

/-- Every `finiteProbToMeasure μ` has finite `p`-moment for every exponent `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_finiteProbToMeasure
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSingletonClass X]
    (p : ℝ≥0∞) (μ : OptimalTransport.FiniteProbMeasure X) :
    TauCeti.HasFiniteMoment p (finiteProbToMeasure μ) := by
  have : IsProbabilityMeasure (finiteProbToMeasure μ) := isProbabilityMeasure_finiteProbToMeasure μ
  exact TauCeti.hasFiniteMoment_of_ae_mem_finset (s := μ.support) μ.support_nonempty.choose
    (mem_ae_iff.mpr (finiteProbToMeasure_compl_support μ))

/-- Canonical realization of a finitely supported coupling weight `π : X × X →₀ ℝ` as a product
measure `Measure (X × X)`. -/
noncomputable def finiteCouplingToMeasure {X : Type*} [MeasurableSpace X]
    (π : X × X →₀ ℝ) : MeasureTheory.Measure (X × X) :=
  ∑ p ∈ π.support, ENNReal.ofReal (π p) • MeasureTheory.Measure.dirac p

/-- Definitional unfolding of `finiteCouplingToMeasure`. -/
theorem finiteCouplingToMeasure_def {X : Type*} [MeasurableSpace X] (π : X × X →₀ ℝ) :
    finiteCouplingToMeasure π =
      ∑ p ∈ π.support, ENNReal.ofReal (π p) • MeasureTheory.Measure.dirac p := by
  rfl

/-- Every finite Arens–Eells coupling `IsCoupling μ ν π` maps via `finiteCouplingToMeasure` to a
measure-theoretic coupling `TauCeti.IsCoupling` of `finiteProbToMeasure μ` and
`finiteProbToMeasure ν`. -/
theorem isCoupling_finiteCouplingToMeasure {X : Type*} [MeasurableSpace X]
    {μ ν : OptimalTransport.FiniteProbMeasure X} {π : X × X →₀ ℝ}
    (hπ : OptimalTransport.FiniteProbMeasure.IsCoupling μ ν π) :
    TauCeti.IsCoupling (finiteCouplingToMeasure π)
      (finiteProbToMeasure μ) (finiteProbToMeasure ν) where
  fst_eq := by
    change (finiteCouplingToMeasure π).map Prod.fst = finiteProbToMeasure μ
    rw [finiteCouplingToMeasure_def, map_sum_dirac_eq_mapDomain π hπ.1 measurable_fst, hπ.2.1,
      finiteProbToMeasure_def, OptimalTransport.FiniteProbMeasure.support_def]
  snd_eq := by
    change (finiteCouplingToMeasure π).map Prod.snd = finiteProbToMeasure ν
    rw [finiteCouplingToMeasure_def, map_sum_dirac_eq_mapDomain π hπ.1 measurable_snd, hπ.2.2,
      finiteProbToMeasure_def, OptimalTransport.FiniteProbMeasure.support_def]

/-- Upper bound on `eLpNorm edist 1 (finiteCouplingToMeasure π)` on any opens-measurable metric
space (requiring no second countability on `X`). -/
private lemma eLpNorm_edist_one_finiteCouplingToMeasure_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {π : X × X →₀ ℝ} (hπ_nonneg : ∀ p, 0 ≤ π p) :
    eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 (finiteCouplingToMeasure π) ≤
      ENNReal.ofReal (π.sum fun p w ↦ w * dist p.1 p.2) := by
  classical
  have hsing : ∀ p : X × X, MeasurableSet ({p} : Set (X × X)) := fun p ↦ by
    have hprod : ({p} : Set (X × X)) = {p.1} ×ˢ {p.2} := by ext ⟨a, b⟩; simp [Prod.ext_iff]
    rw [hprod]
    exact (MeasurableSet.singleton p.1).prod (MeasurableSet.singleton p.2)
  let dFin : X × X → ℝ≥0∞ :=
    fun z ↦ ∑ p ∈ π.support, ({p} : Set (X × X)).indicator (fun _ ↦ edist p.1 p.2) z
  have hdFin_meas : Measurable dFin :=
    Finset.measurable_sum π.support fun p _ ↦ measurable_const.indicator (hsing p)
  have hsupp_meas : MeasurableSet ((π.support : Set (X × X))ᶜ) := by
    have heq : (π.support : Set (X × X)) = ⋃ p ∈ π.support, ({p} : Set (X × X)) := by
      ext z; simp
    rw [heq]
    exact (Finset.measurableSet_biUnion π.support fun p _ ↦ hsing p).compl
  have hcompl_zero : finiteCouplingToMeasure π ((π.support : Set (X × X))ᶜ) = 0 := by
    rw [finiteCouplingToMeasure_def, finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' p hsupp_meas]
    have hp_not : p ∉ ((π.support : Set (X × X))ᶜ) := by simp [hp]
    simp [Set.indicator_of_notMem hp_not]
  have hae : (fun z : X × X ↦ edist z.1 z.2) =ᵐ[finiteCouplingToMeasure π] dFin := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(π.support : Set (X × X)), mem_ae_iff.mpr hcompl_zero, fun z hz ↦ ?_⟩
    dsimp [dFin]
    rw [Finset.sum_eq_single z
      (fun p _ hpz ↦ Set.indicator_of_notMem (fun h ↦ hpz (Set.mem_singleton_iff.mp h).symm) _)
      (fun h ↦ absurd (Finset.mem_coe.mp hz) h), Set.indicator_of_mem (Set.mem_singleton z)]
  rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm]
  swap
  · exact hdFin_meas.aestronglyMeasurable
  simp only [eNorm_eq_self]
  rw [finiteCouplingToMeasure_def, lintegral_finsetSum_measure]
  have hdFin_pt : ∀ p ∈ π.support, dFin p = ENNReal.ofReal (dist p.1 p.2) := fun p hp ↦ by
    dsimp [dFin]
    rw [Finset.sum_eq_single p
      (fun q _ hqp ↦ Set.indicator_of_notMem (fun h ↦ hqp (Set.mem_singleton_iff.mp h).symm) _)
      (fun h ↦ absurd hp h), Set.indicator_of_mem (Set.mem_singleton p), edist_dist]
  have hlhs : (∑ p ∈ π.support,
        ∫⁻ z, dFin z ∂(ENNReal.ofReal (π p) • Measure.dirac p)) =
      ∑ p ∈ π.support, ENNReal.ofReal (π p) * ENNReal.ofReal (dist p.1 p.2) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ hdFin_meas, hdFin_pt p hp, smul_eq_mul]
  rw [hlhs, Finsupp.sum,
    ENNReal.ofReal_sum_of_nonneg fun p _ ↦ mul_nonneg (hπ_nonneg p) dist_nonneg]
  exact le_of_eq (Finset.sum_congr rfl fun p _ ↦ (ENNReal.ofReal_mul (hπ_nonneg p)).symm)

/-- **Exact finite-to-Borel `W_1` agreement.**
On any metric space `X` equipped with a measurable space in which open sets are measurable, the
finitely supported Arens–Eells `1`-Wasserstein distance
`OptimalTransport.FiniteProbMeasure.wassersteinDist μ ν` coincides via `ENNReal.ofReal` with
`TauCeti.wassersteinEDist 1 (finiteProbToMeasure μ) (finiteProbToMeasure ν)`. -/
theorem finiteWassersteinDist_eq_tauCeti_wassersteinEDist
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ ν : OptimalTransport.FiniteProbMeasure X) :
    ENNReal.ofReal (OptimalTransport.FiniteProbMeasure.wassersteinDist μ ν) =
      TauCeti.wassersteinEDist 1 (finiteProbToMeasure μ) (finiteProbToMeasure ν) := by
  set W := TauCeti.wassersteinEDist 1 (finiteProbToMeasure μ) (finiteProbToMeasure ν)
  have hcouple_le : ∀ π : X × X →₀ ℝ, OptimalTransport.FiniteProbMeasure.IsCoupling μ ν π →
      W ≤ ENNReal.ofReal (π.sum fun p w ↦ w * dist p.1 p.2) := fun π hπ ↦
    (TauCeti.wassersteinEDist_le (isCoupling_finiteCouplingToMeasure hπ) 1).trans
      (eLpNorm_edist_one_finiteCouplingToMeasure_le hπ.1)
  have hW_ne_top : W ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hcouple_le _ (OptimalTransport.FiniteProbMeasure.isCoupling_prodCoupling μ ν))
  refine le_antisymm ?_ ?_
  · rw [OptimalTransport.FiniteProbMeasure.wassersteinDist_eq_krNorm_sub,
      OptimalTransport.ZeroMassSignedMeasure.norm_def,
      OptimalTransport.ZeroMassSignedMeasure.krNorm_def,
      ENNReal.ofReal_le_iff_le_toReal hW_ne_top]
    refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const (0 : ℝ)).weaken zero_le, by simp⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [OptimalTransport.ZeroMassSignedMeasure.integral_ofSub]
    have hpos_le : ∀ g : X → ℝ, LipschitzWith 1 g →
        μ.integral g - ν.integral g ≤ W.toReal := fun g hg ↦ by
      have hg_μ := integrable_finiteProbToMeasure_of_measurable μ hg.continuous.measurable
      have hg_ν := integrable_finiteProbToMeasure_of_measurable ν hg.continuous.measurable
      have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg hg_μ hg_ν
      rw [integral_finiteProbToMeasure μ hg_μ, integral_finiteProbToMeasure ν hg_ν] at hkr
      exact (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).mp hkr
    rcases le_total 0 (μ.integral f - ν.integral f) with hnonneg | hnonpos
    · rw [abs_of_nonneg hnonneg]
      exact hpos_le f hf
    · rw [abs_of_nonpos hnonpos]
      have hneg : -(μ.integral f - ν.integral f) =
          μ.integral (fun x ↦ -f x) - ν.integral (fun x ↦ -f x) := by
        have h1 : μ.integral (fun x ↦ -f x) = -μ.integral f := by
          simpa using μ.integral_smul (-1 : ℝ) f
        have h2 : ν.integral (fun x ↦ -f x) = -ν.integral f := by
          simpa using ν.integral_smul (-1 : ℝ) f
        linarith
      rw [hneg]
      exact hpos_le (fun x ↦ -f x) hf.neg
  · rw [← ENNReal.ofReal_toReal hW_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [OptimalTransport.FiniteProbMeasure.wassersteinDist_def]
    refine le_csInf
      ⟨_, OptimalTransport.FiniteProbMeasure.prodCoupling μ ν,
        OptimalTransport.FiniteProbMeasure.isCoupling_prodCoupling μ ν, rfl⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩
    have hcost_nonneg : 0 ≤ π.sum fun p w ↦ w * dist p.1 p.2 :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (hπ.1 p) dist_nonneg
    exact (ENNReal.toReal_le_of_le_ofReal hcost_nonneg (hcouple_le π hπ))

/-- Real-valued corollary of `finiteWassersteinDist_eq_tauCeti_wassersteinEDist`: applying
`ENNReal.toReal` to `TauCeti.wassersteinEDist 1 (finiteProbToMeasure μ) (finiteProbToMeasure ν)`
recovers `OptimalTransport.FiniteProbMeasure.wassersteinDist μ ν`. -/
theorem toReal_tauCeti_wassersteinEDist_eq_finiteWassersteinDist
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ ν : OptimalTransport.FiniteProbMeasure X) :
    (TauCeti.wassersteinEDist 1 (finiteProbToMeasure μ) (finiteProbToMeasure ν)).toReal =
      OptimalTransport.FiniteProbMeasure.wassersteinDist μ ν := by
  rw [← finiteWassersteinDist_eq_tauCeti_wassersteinEDist,
    ENNReal.toReal_ofReal
      (by rw [← OptimalTransport.FiniteProbMeasure.dist_def]; exact dist_nonneg)]

/-- Explicit two-atom evaluation witness for `TauCeti.wassersteinEDist 1` obtained via the
Arens–Eells bridge: transporting `(1 - t) δ_a + t δ_b` (`0 ≤ t ≤ 1`) to `δ_a` has exact
`1`-Wasserstein cost `ENNReal.ofReal (t * dist a b)`. -/
theorem tauCeti_wassersteinEDist_convexComb_dirac
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (a b : X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    TauCeti.wassersteinEDist 1
      (finiteProbToMeasure
        ((OptimalTransport.FiniteProbMeasure.dirac a).convexComb
          (OptimalTransport.FiniteProbMeasure.dirac b) ht0 ht1))
      (MeasureTheory.Measure.dirac a) = ENNReal.ofReal (t * dist a b) := by
  let μt := (OptimalTransport.FiniteProbMeasure.dirac a).convexComb
    (OptimalTransport.FiniteProbMeasure.dirac b) ht0 ht1
  rw [← finiteProbToMeasure_dirac a, ← finiteWassersteinDist_eq_tauCeti_wassersteinEDist]
  congr 1
  rw [← OptimalTransport.FiniteProbMeasure.dist_def]
  refine le_antisymm ?_ ?_
  · classical
    let π : X × X →₀ ℝ := (1 - t) • Finsupp.single (a, a) 1 + t • Finsupp.single (b, a) 1
    have hπ : OptimalTransport.FiniteProbMeasure.IsCoupling μt
        (OptimalTransport.FiniteProbMeasure.dirac a) π := by
      refine ⟨fun p ↦ ?_, ?_, ?_⟩
      · simp only [π, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        have h1 : 0 ≤ (1 - t) * (if (a, a) = p then (1 : ℝ) else 0) := by
          refine mul_nonneg (sub_nonneg.mpr ht1) ?_
          split_ifs <;> norm_num
        have h2 : 0 ≤ t * (if (b, a) = p then (1 : ℝ) else 0) := by
          refine mul_nonneg ht0 ?_
          split_ifs <;> norm_num
        exact add_nonneg h1 h2
      · ext x
        simp only [π, μt, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_single,
          OptimalTransport.FiniteProbMeasure.convexComb_toFun,
          OptimalTransport.FiniteProbMeasure.dirac_toFun, Finsupp.add_apply, Finsupp.smul_apply,
          smul_eq_mul, Finsupp.single_apply]
      · ext x
        simp only [π, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_single,
          OptimalTransport.FiniteProbMeasure.dirac_toFun, Finsupp.add_apply, Finsupp.smul_apply,
          smul_eq_mul, Finsupp.single_apply]
        split_ifs <;> linarith
    refine (OptimalTransport.FiniteProbMeasure.dist_le_of_coupling hπ).trans ?_
    let g : X × X → ℝ → ℝ := fun p w ↦ w * dist p.1 p.2
    change π.sum g ≤ t * dist a b
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_smul_index' (fun _ ↦ zero_mul _),
      Finsupp.sum_smul_index' (fun _ ↦ zero_mul _),
      Finsupp.sum_single_index (by simp [g]), Finsupp.sum_single_index (by simp [g])]
    simp [g, dist_self, dist_comm b a]
  · have hlip : LipschitzWith 1 (dist a) := LipschitzWith.dist_right a
    have hbd := OptimalTransport.FiniteProbMeasure.integral_sub_le_dist μt
      (OptimalTransport.FiniteProbMeasure.dirac a) hlip
    have hint : μt.integral (dist a) -
        (OptimalTransport.FiniteProbMeasure.dirac a).integral (dist a) =
        t * dist a b := by
      simp [μt, dist_self]
    rw [hint, abs_of_nonneg (mul_nonneg ht0 dist_nonneg)] at hbd
    exact hbd

/-! ### Isometric and Dense Embedding into `TauCeti.WassersteinSpace 1 X` -/

/-- Bundled `ProbabilityMeasure X` associated to `μ : OptimalTransport.FiniteProbMeasure X`. -/
noncomputable def finiteProbToProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) : MeasureTheory.ProbabilityMeasure X :=
  ⟨finiteProbToMeasure μ, isProbabilityMeasure_finiteProbToMeasure μ⟩

/-- Definitional unfolding of `finiteProbToProbabilityMeasure`. -/
theorem finiteProbToProbabilityMeasure_def {X : Type*} [MeasurableSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) :
    finiteProbToProbabilityMeasure μ =
      ⟨finiteProbToMeasure μ, isProbabilityMeasure_finiteProbToMeasure μ⟩ := by
  rfl

/-- Coercing `finiteProbToProbabilityMeasure μ` to `Measure X` yields `finiteProbToMeasure μ`. -/
@[simp]
theorem coe_finiteProbToProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (μ : OptimalTransport.FiniteProbMeasure X) :
    ((finiteProbToProbabilityMeasure μ : ProbabilityMeasure X) : Measure X) =
      finiteProbToMeasure μ := by
  rfl

/-- Canonical embedding of `OptimalTransport.FiniteProbMeasure X` into
`TauCeti.WassersteinSpace 1 X`. -/
noncomputable def finiteProbToWassersteinSpace
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSingletonClass X]
    (μ : OptimalTransport.FiniteProbMeasure X) : TauCeti.WassersteinSpace 1 X :=
  TauCeti.WassersteinSpace.mk (finiteProbToProbabilityMeasure μ)
    (by
      rw [coe_finiteProbToProbabilityMeasure]
      exact hasFiniteMoment_finiteProbToMeasure 1 μ)

/-- Definitional unfolding of `finiteProbToWassersteinSpace`. -/
theorem finiteProbToWassersteinSpace_def
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSingletonClass X]
    (μ : OptimalTransport.FiniteProbMeasure X) :
    finiteProbToWassersteinSpace μ =
      TauCeti.WassersteinSpace.mk (finiteProbToProbabilityMeasure μ)
        (by
          rw [coe_finiteProbToProbabilityMeasure]
          exact hasFiniteMoment_finiteProbToMeasure 1 μ) := by
  rfl

/-- Coercing `finiteProbToWassersteinSpace μ` to `Measure X` yields `finiteProbToMeasure μ`. -/
@[simp]
theorem coe_finiteProbToWassersteinSpace
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSingletonClass X]
    (μ : OptimalTransport.FiniteProbMeasure X) :
    (((finiteProbToWassersteinSpace μ : TauCeti.WassersteinSpace 1 X) :
      ProbabilityMeasure X) : Measure X) = finiteProbToMeasure μ := by
  rw [finiteProbToWassersteinSpace_def, TauCeti.WassersteinSpace.coe_mk,
    coe_finiteProbToProbabilityMeasure]

/-- Exact distance preservation of `finiteProbToWassersteinSpace` on standard Borel separable
metric spaces. -/
theorem dist_finiteProbToWassersteinSpace
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (μ ν : OptimalTransport.FiniteProbMeasure X) :
    dist (finiteProbToWassersteinSpace μ) (finiteProbToWassersteinSpace ν) =
      OptimalTransport.FiniteProbMeasure.wassersteinDist μ ν := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  rw [TauCeti.WassersteinSpace.dist_def, coe_finiteProbToWassersteinSpace,
    coe_finiteProbToWassersteinSpace, toReal_tauCeti_wassersteinEDist_eq_finiteWassersteinDist]

/-- `finiteProbToWassersteinSpace` is an isometry from `OptimalTransport.FiniteProbMeasure X` into
`TauCeti.WassersteinSpace 1 X`. -/
theorem isometry_finiteProbToWassersteinSpace
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    [BorelSpace X] [SecondCountableTopology X] :
    Isometry (finiteProbToWassersteinSpace (X := X)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  exact Isometry.of_dist_eq fun μ ν ↦ by
    rw [dist_finiteProbToWassersteinSpace, OptimalTransport.FiniteProbMeasure.dist_def]

/-- **Density of `FiniteProbMeasure X` in `TauCeti.WassersteinSpace 1 X`.**
On any second-countable standard Borel metric space `X`, the isometric image of
`OptimalTransport.FiniteProbMeasure X` under `finiteProbToWassersteinSpace` is dense in
`TauCeti.WassersteinSpace 1 X`. -/
theorem denseRange_finiteProbToWassersteinSpace
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    [BorelSpace X] [SecondCountableTopology X] :
    DenseRange (finiteProbToWassersteinSpace (X := X)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  refine (TauCeti.WassersteinSpace.dense_setOfPred_ae_mem_finset (p := 1)
    ENNReal.one_ne_top).mono ?_
  rintro ν ⟨s, hnull⟩
  classical
  set m : Measure X := ((ν : ProbabilityMeasure X) : Measure X)
  have hm_eq : m = ∑ x ∈ s, m {x} • Measure.dirac x :=
    Measure.ae_mem_finset_iff.mp (mem_ae_iff.mpr hnull)
  let w : X →₀ ℝ := ∑ x ∈ s, Finsupp.single x (m {x}).toReal
  have hw_apply : ∀ x, w x = if x ∈ s then (m {x}).toReal else 0 := fun x ↦ by
    simp only [w, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases hx : x ∈ s
    · rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx]) (fun h ↦ absurd hx h)]
      simp [hx]
    · rw [Finset.sum_eq_zero fun y hy ↦ by
        have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
        simp [hyx]]
      simp [hx]
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ by
    rw [hw_apply]; split_ifs <;> positivity
  have hw_sum : w.sum (fun _ r ↦ r) = 1 := by
    have hsupp_sub : w.support ⊆ s := fun x hx ↦ by
      by_contra hxs
      exact (Finsupp.mem_support_iff.mp hx) (by simp [hw_apply, hxs])
    rw [Finsupp.sum, Finset.sum_subset hsupp_sub (fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx),
      show ∑ x ∈ s, w x = ∑ x ∈ s, (m {x}).toReal from
        Finset.sum_congr rfl fun x hx ↦ by simp [hw_apply, hx]]
    have hsum_enn : ∑ x ∈ s, m {x} = 1 := by
      simpa using (congrArg (· Set.univ) hm_eq).symm
    have hfin : ∀ x ∈ s, m {x} ≠ ⊤ := fun x _ ↦ measure_ne_top m {x}
    rw [← ENNReal.toReal_sum hfin, hsum_enn, ENNReal.toReal_one]
  let μ₀ : OptimalTransport.FiniteProbMeasure X := ⟨w, hw_nonneg, hw_sum⟩
  refine ⟨μ₀, TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [coe_finiteProbToWassersteinSpace]
  change finiteProbToMeasure μ₀ = m
  ext t ht
  rw [hm_eq]
  have hsupp_sub : μ₀.support ⊆ s := fun x hx ↦ by
    by_contra hxs
    exact (OptimalTransport.FiniteProbMeasure.mem_support_iff μ₀ x |>.mp hx)
      (by simp [μ₀, hw_apply, hxs])
  rw [finiteProbToMeasure_def, finset_sum_measure_apply, finset_sum_measure_apply,
    Finset.sum_subset hsupp_sub (fun x _ hx ↦ by
      have h0 : μ₀.toFun x = 0 := by
        simpa [OptimalTransport.FiniteProbMeasure.mem_support_iff] using hx
      simp [h0])]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hmx : ENNReal.ofReal (μ₀.toFun x) = m {x} := by
    simp [μ₀, hw_apply, hx, ENNReal.ofReal_toReal (measure_ne_top m {x})]
  simp [hmx]

end FiniteWassersteinBridge

end Metric.DimTransportInterop
