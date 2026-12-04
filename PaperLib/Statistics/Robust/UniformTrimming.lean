/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Cdf.QuantileConvergence

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Set-Level Kolmogorov Distances, Uniform Trimming Classes, and Quantile Composition Isometry

This module develops the functional-analytic and quantile infrastructure for uniform
$\alpha$-trimming classes $\mathcal{C}_\alpha$, CDF trimming sets $R_\alpha(F)$, and set-level
Kolmogorov distances:

1. **Metric extensions and set-level Kolmogorov distances**: public metric inequalities for
   `ProbabilityTheory.kolmogorovCdfDist`, the set-level distances
   `ProbabilityTheory.kolmogorovCdfDistSet` and `ProbabilityTheory.kolmogorovSmirnovDistSet`
   bridged via `ProbabilityTheory.cdf`, sequential closedness characterization of vanishing set
   distance, and the general `PseudoMetricSpace` closure characterization
   `ProbabilityTheory.infDist_eq_zero_iff_mem_of_isClosed`.
2. **Uniform $\alpha$-trimming classes and Arzelà–Ascoli sequential compactness**:
   `ProbabilityTheory.uniformTrimmingSet`, `ProbabilityTheory.cdfTrimmingSet`, unit-interval
   clamped extensions `ProbabilityTheory.unitClampFun` built directly on `Mathlib`'s
   `Set.projIcc`, convexity, monotonicity in $\alpha$, `IsCdf` preservation,
   nontrivial positive and negative witnesses, and Arzelà–Ascoli sequential compactness
   `ProbabilityTheory.exists_subseq_tendsto_sSup_Icc_of_mem_uniformTrimmingSet` in the uniform norm
   on $[0, 1]$ and in `kolmogorovCdfDist`.
3. **Extended quantile composition and domination characterization**:
   `ProbabilityTheory.quantileComp` ($\Gamma = F_0 \circ F^{-1}$ extended to $[0, 1]$ with boundary
   values $0$ and $1$), its monotonicity and continuity under continuous strictly increasing $F$,
   the Kolmogorov isometry bridge
   `ProbabilityTheory.kolmogorovCdfDist_comp_eq_sSup_Icc_quantileComp`, and the slope-domination
   representation `ProbabilityTheory.exists_mem_uniformTrimmingSet_comp_eq_of_le_sub` realizing
   any dominated CDF $G$ as $h \circ F$ for $h \in \mathcal{C}_\alpha$.

## Main declarations

* `ProbabilityTheory.kolmogorovCdfDist_nonneg`,
  `ProbabilityTheory.kolmogorovCdfDist_le_one_of_mem_Icc`,
  `ProbabilityTheory.kolmogorovCdfDist_triangle`,
  `ProbabilityTheory.abs_kolmogorovCdfDist_sub_le`,
  `ProbabilityTheory.kolmogorovCdfDist_eq_zero_iff`: metric properties of `kolmogorovCdfDist`.
* `ProbabilityTheory.kolmogorovCdfDistSet`, `ProbabilityTheory.kolmogorovSmirnovDistSet`,
  `ProbabilityTheory.kolmogorovCdfDistSet_eq_zero_iff_mem_of_seqClosed`,
  `ProbabilityTheory.kolmogorovSmirnovDistSet_eq_kolmogorovCdfDistSet_image`,
  `ProbabilityTheory.infDist_eq_zero_iff_mem_of_isClosed`: set-level Kolmogorov distances and
  zero-distance closure criteria.
* `ProbabilityTheory.uniformTrimmingSet`, `ProbabilityTheory.cdfTrimmingSet`,
  `ProbabilityTheory.unitClampFun`, `ProbabilityTheory.convex_uniformTrimmingSet`,
  `ProbabilityTheory.convex_cdfTrimmingSet`, `ProbabilityTheory.IsCdf.comp_mem_uniformTrimmingSet`,
  `ProbabilityTheory.exists_subseq_tendsto_sSup_Icc_of_mem_uniformTrimmingSet`: uniform and CDF
  trimming classes, unit clamping, and Arzelà–Ascoli sequential compactness.
* `ProbabilityTheory.quantileComp`,
  `ProbabilityTheory.continuousOn_quantileComp_of_continuous_strictMono`,
  `ProbabilityTheory.kolmogorovCdfDist_comp_eq_sSup_Icc_quantileComp`,
  `ProbabilityTheory.exists_mem_uniformTrimmingSet_comp_eq_of_le_sub`: extended quantile
  composition, Kolmogorov isometry bridge, and continuous CDF domination factorization.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Metric extensions and set-level Kolmogorov distances -/

section SetLevelKolmogorov

/-- Functional Kolmogorov distance `kolmogorovCdfDist F G` is always nonnegative. -/
theorem kolmogorovCdfDist_nonneg (F G : ℝ → ℝ) : 0 ≤ kolmogorovCdfDist F G := by
  rw [kolmogorovCdfDist_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)

/-- For functions `F, G : ℝ → ℝ` taking values in `Set.Icc 0 1`, `kolmogorovCdfDist F G ≤ 1`. -/
theorem kolmogorovCdfDist_le_one_of_mem_Icc {F G : ℝ → ℝ}
    (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) (hG : ∀ x, G x ∈ Set.Icc (0 : ℝ) 1) :
    kolmogorovCdfDist F G ≤ 1 := by
  rw [kolmogorovCdfDist_le_iff (bddAbove_range_abs_sub_of_Icc hF hG)]
  intro x
  exact abs_sub_le_iff.mpr
    ⟨by linarith [(hF x).2, (hG x).1], by linarith [(hG x).2, (hF x).1]⟩

/-- Triangle inequality for `ProbabilityTheory.kolmogorovCdfDist` whenever the pairwise difference
ranges are bounded above. -/
theorem kolmogorovCdfDist_triangle {F G H : ℝ → ℝ}
    (hFG : BddAbove (Set.range fun x : ℝ ↦ |F x - G x|))
    (hGH : BddAbove (Set.range fun x : ℝ ↦ |G x - H x|)) :
    kolmogorovCdfDist F H ≤ kolmogorovCdfDist F G + kolmogorovCdfDist G H := by
  have hFH : BddAbove (Set.range fun x : ℝ ↦ |F x - H x|) := by
    refine ⟨kolmogorovCdfDist F G + kolmogorovCdfDist G H, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (abs_sub_le (F x) (G x) (H x)).trans
      (add_le_add (abs_sub_le_kolmogorovCdfDist hFG x) (abs_sub_le_kolmogorovCdfDist hGH x))
  rw [kolmogorovCdfDist_le_iff hFH]
  intro x
  exact (abs_sub_le (F x) (G x) (H x)).trans
    (add_le_add (abs_sub_le_kolmogorovCdfDist hFG x) (abs_sub_le_kolmogorovCdfDist hGH x))

/-- Reverse triangle inequality for `ProbabilityTheory.kolmogorovCdfDist` under bounded pairwise
discrepancy ranges. -/
theorem abs_kolmogorovCdfDist_sub_le {F G H : ℝ → ℝ}
    (hFG : BddAbove (Set.range fun x : ℝ ↦ |F x - G x|))
    (hFH : BddAbove (Set.range fun x : ℝ ↦ |F x - H x|))
    (hGH : BddAbove (Set.range fun x : ℝ ↦ |G x - H x|)) :
    |kolmogorovCdfDist F H - kolmogorovCdfDist G H| ≤ kolmogorovCdfDist F G := by
  have hGF : BddAbove (Set.range fun x : ℝ ↦ |G x - F x|) := by
    simpa only [abs_sub_comm] using hFG
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [kolmogorovCdfDist_triangle hFG hGH]
  · linarith [kolmogorovCdfDist_triangle hGF hFH, kolmogorovCdfDist_comm F G]

/-- Identity of indiscernibles for `ProbabilityTheory.kolmogorovCdfDist` when the discrepancy range
is bounded above: `kolmogorovCdfDist F G = 0 ↔ F = G`. -/
theorem kolmogorovCdfDist_eq_zero_iff {F G : ℝ → ℝ}
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ |F x - G x|)) :
    kolmogorovCdfDist F G = 0 ↔ F = G := by
  constructor
  · intro h
    ext x
    have hx : |F x - G x| ≤ 0 := h ▸ abs_sub_le_kolmogorovCdfDist hbdd x
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hx)
  · rintro rfl
    exact kolmogorovCdfDist_self F

/-- Set-level functional Kolmogorov distance `inf_{F ∈ S} kolmogorovCdfDist F₀ F`. -/
noncomputable def kolmogorovCdfDistSet (F₀ : ℝ → ℝ) (S : Set (ℝ → ℝ)) : ℝ :=
  sInf ((fun F ↦ kolmogorovCdfDist F₀ F) '' S)

/-- Unfolding identity for `ProbabilityTheory.kolmogorovCdfDistSet`. -/
theorem kolmogorovCdfDistSet_def (F₀ : ℝ → ℝ) (S : Set (ℝ → ℝ)) :
    kolmogorovCdfDistSet F₀ S = sInf ((fun F ↦ kolmogorovCdfDist F₀ F) '' S) :=
  (rfl)

/-- Every member `F ∈ S` gives an upper bound `kolmogorovCdfDistSet F₀ S ≤ kolmogorovCdfDist F₀ F`.
-/
theorem kolmogorovCdfDistSet_le_of_mem (F₀ : ℝ → ℝ) {S : Set (ℝ → ℝ)} {F : ℝ → ℝ} (hF : F ∈ S) :
    kolmogorovCdfDistSet F₀ S ≤ kolmogorovCdfDist F₀ F := by
  rw [kolmogorovCdfDistSet_def]
  refine csInf_le ⟨0, ?_⟩ ⟨F, hF, rfl⟩
  rintro _ ⟨G, _, rfl⟩
  exact kolmogorovCdfDist_nonneg F₀ G

/-- Set-level functional Kolmogorov distance is always nonnegative. -/
theorem kolmogorovCdfDistSet_nonneg (F₀ : ℝ → ℝ) (S : Set (ℝ → ℝ)) :
    0 ≤ kolmogorovCdfDistSet F₀ S := by
  rw [kolmogorovCdfDistSet_def]
  exact Real.sInf_nonneg (by rintro _ ⟨F, _, rfl⟩; exact kolmogorovCdfDist_nonneg F₀ F)

/-- For a nonempty family `S : Set (ℝ → ℝ)`, `kolmogorovCdfDistSet F₀ S = 0` holds if and only if
every `ε > 0` admits `F ∈ S` with `kolmogorovCdfDist F₀ F < ε`. -/
theorem kolmogorovCdfDistSet_eq_zero_iff_forall_pos (F₀ : ℝ → ℝ) {S : Set (ℝ → ℝ)}
    (hS : S.Nonempty) :
    kolmogorovCdfDistSet F₀ S = 0 ↔ ∀ ε > 0, ∃ F ∈ S, kolmogorovCdfDist F₀ F < ε := by
  constructor
  · intro h0 ε hε
    have hlt : sInf ((fun F ↦ kolmogorovCdfDist F₀ F) '' S) < ε := by
      rwa [← kolmogorovCdfDistSet_def, h0]
    obtain ⟨_, ⟨F, hFS, rfl⟩, hFlt⟩ := exists_lt_of_csInf_lt (hS.image _) hlt
    exact ⟨F, hFS, hFlt⟩
  · intro h
    refine le_antisymm ?_ (kolmogorovCdfDistSet_nonneg F₀ S)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨F, hFS, hFlt⟩ := h ε hε
    rw [zero_add]
    exact (kolmogorovCdfDistSet_le_of_mem F₀ hFS).trans hFlt.le

/-- If `S : Set (ℝ → ℝ)` is nonempty and sequentially closed in `kolmogorovCdfDist`, then
`kolmogorovCdfDistSet F₀ S = 0` holds if and only if `F₀ ∈ S`. -/
theorem kolmogorovCdfDistSet_eq_zero_iff_mem_of_seqClosed (F₀ : ℝ → ℝ) {S : Set (ℝ → ℝ)}
    (hS : S.Nonempty)
    (hclosed : ∀ u : ℕ → ℝ → ℝ, (∀ n, u n ∈ S) →
      Tendsto (fun n ↦ kolmogorovCdfDist F₀ (u n)) atTop (𝓝 0) → F₀ ∈ S) :
    kolmogorovCdfDistSet F₀ S = 0 ↔ F₀ ∈ S := by
  constructor
  · intro h0
    have hex : ∀ n : ℕ, ∃ F ∈ S, kolmogorovCdfDist F₀ F < 1 / ((n : ℝ) + 1) := fun n ↦
      (kolmogorovCdfDistSet_eq_zero_iff_forall_pos F₀ hS).mp h0 _ (by positivity)
    choose u hu_mem hu_lt using hex
    refine hclosed u hu_mem ?_
    exact squeeze_zero (fun n ↦ kolmogorovCdfDist_nonneg F₀ (u n)) (fun n ↦ (hu_lt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · intro hmem
    refine le_antisymm ?_ (kolmogorovCdfDistSet_nonneg F₀ S)
    calc kolmogorovCdfDistSet F₀ S ≤ kolmogorovCdfDist F₀ F₀ :=
        kolmogorovCdfDistSet_le_of_mem F₀ hmem
      _ = 0 := kolmogorovCdfDist_self F₀

/-- Set-level Kolmogorov–Smirnov distance `inf_{P ∈ S} kolmogorovSmirnovDist P₀ P` on Borel
measures on `ℝ`. -/
noncomputable def kolmogorovSmirnovDistSet (P₀ : Measure ℝ) (S : Set (Measure ℝ)) : ℝ :=
  sInf ((fun P ↦ kolmogorovSmirnovDist P₀ P) '' S)

/-- Unfolding identity for `ProbabilityTheory.kolmogorovSmirnovDistSet`. -/
theorem kolmogorovSmirnovDistSet_def (P₀ : Measure ℝ) (S : Set (Measure ℝ)) :
    kolmogorovSmirnovDistSet P₀ S = sInf ((fun P ↦ kolmogorovSmirnovDist P₀ P) '' S) :=
  (rfl)

/-- Every member `P ∈ S` yields `kolmogorovSmirnovDistSet P₀ S ≤ kolmogorovSmirnovDist P₀ P`. -/
theorem kolmogorovSmirnovDistSet_le_of_mem (P₀ : Measure ℝ) {S : Set (Measure ℝ)} {P : Measure ℝ}
    (hP : P ∈ S) : kolmogorovSmirnovDistSet P₀ S ≤ kolmogorovSmirnovDist P₀ P := by
  rw [kolmogorovSmirnovDistSet_def]
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
  rintro _ ⟨Q, _, rfl⟩
  exact kolmogorovSmirnovDist_nonneg P₀ Q

/-- Set-level Kolmogorov–Smirnov distance is always nonnegative. -/
theorem kolmogorovSmirnovDistSet_nonneg (P₀ : Measure ℝ) (S : Set (Measure ℝ)) :
    0 ≤ kolmogorovSmirnovDistSet P₀ S := by
  rw [kolmogorovSmirnovDistSet_def]
  exact Real.sInf_nonneg (by rintro _ ⟨P, _, rfl⟩; exact kolmogorovSmirnovDist_nonneg P₀ P)

/-- Exact bridge between measure-level `kolmogorovSmirnovDistSet` and functional
`kolmogorovCdfDistSet` via the cumulative distribution image `(fun P ↦ (cdf P : ℝ → ℝ)) '' S`. -/
theorem kolmogorovSmirnovDistSet_eq_kolmogorovCdfDistSet_image (P₀ : Measure ℝ)
    (S : Set (Measure ℝ)) :
    kolmogorovSmirnovDistSet P₀ S =
      kolmogorovCdfDistSet (cdf P₀) ((fun P : Measure ℝ ↦ (cdf P : ℝ → ℝ)) '' S) := by
  rw [kolmogorovSmirnovDistSet_def, kolmogorovCdfDistSet_def, Set.image_image]
  congr 1
  ext r
  simp only [Set.mem_image, kolmogorovCdfDist_cdf]

/-- In any `PseudoMetricSpace`, for a nonempty closed set `s`, `Metric.infDist x s = 0` holds if and
only if `x ∈ s`. -/
theorem infDist_eq_zero_iff_mem_of_isClosed {α : Type*} [PseudoMetricSpace α] {x : α}
    {s : Set α} (hs_ne : s.Nonempty) (hs_closed : IsClosed s) :
    Metric.infDist x s = 0 ↔ x ∈ s :=
  (hs_closed.mem_iff_infDist_zero hs_ne).symm

end SetLevelKolmogorov

/-! ### Uniform $\alpha$-trimming classes, unit clamping, and Arzelà–Ascoli compactness -/

section UniformTrimming

/-- The uniform $\alpha$-trimming class $\mathcal{C}_\alpha$ of functions `h : ℝ → ℝ` that are
monotone nondecreasing on `[0, 1]`, satisfy `h 0 = 0` and `h 1 = 1`, and are
`(1 - α)⁻¹`-Lipschitz on `[0, 1]`. -/
def uniformTrimmingSet (α : ℝ) : Set (ℝ → ℝ) :=
  {h | MonotoneOn h (Set.Icc 0 1) ∧ h 0 = 0 ∧ h 1 = 1 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |h x - h y| ≤ (1 - α)⁻¹ * |x - y|}

/-- Membership characterization of `ProbabilityTheory.uniformTrimmingSet`. -/
@[simp, grind =]
theorem mem_uniformTrimmingSet_iff {α : ℝ} {h : ℝ → ℝ} :
    h ∈ uniformTrimmingSet α ↔
      MonotoneOn h (Set.Icc 0 1) ∧ h 0 = 0 ∧ h 1 = 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |h x - h y| ≤ (1 - α)⁻¹ * |x - y| :=
  Iff.rfl

/-- The CDF $\alpha$-trimming set `R_α(F) = {h ∘ F | h ∈ uniformTrimmingSet α}`. -/
def cdfTrimmingSet (α : ℝ) (F : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {G | ∃ h ∈ uniformTrimmingSet α, G = h ∘ F}

/-- Membership characterization of `ProbabilityTheory.cdfTrimmingSet`. -/
@[simp, grind =]
theorem mem_cdfTrimmingSet_iff {α : ℝ} {F G : ℝ → ℝ} :
    G ∈ cdfTrimmingSet α F ↔ ∃ h ∈ uniformTrimmingSet α, G = h ∘ F :=
  Iff.rfl

/-- Unit-clamped extension `t ↦ h (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)` restricting a real
function `h` to `[0, 1]` and extending constantly by `h 0` on `(-∞, 0]` and `h 1` on `[1, ∞)`.
-/
noncomputable def unitClampFun (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  h (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)

/-- Function-level unfolding of `ProbabilityTheory.unitClampFun`. -/
theorem unitClampFun_def (h : ℝ → ℝ) :
    unitClampFun h = fun t ↦ h (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.unitClampFun`. -/
@[grind =]
theorem unitClampFun_apply (h : ℝ → ℝ) (t : ℝ) :
    unitClampFun h t = h (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) :=
  (rfl)

/-- For `t ≤ 0`, `unitClampFun h t = h 0`. -/
theorem unitClampFun_of_le_zero (h : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : unitClampFun h t = h 0 := by
  rw [unitClampFun_apply, Set.coe_projIcc, min_eq_right (ht.trans zero_le_one), max_eq_left ht]

/-- For `1 ≤ t`, `unitClampFun h t = h 1`. -/
theorem unitClampFun_of_one_le (h : ℝ → ℝ) {t : ℝ} (ht : 1 ≤ t) : unitClampFun h t = h 1 := by
  rw [unitClampFun_apply, Set.coe_projIcc, min_eq_left ht, max_eq_right zero_le_one]

/-- For `t ∈ Set.Icc 0 1`, `unitClampFun h t = h t`. -/
theorem unitClampFun_of_mem_Icc (h : ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    unitClampFun h t = h t := by
  rw [unitClampFun_apply, Set.coe_projIcc, min_eq_right ht.2, max_eq_right ht.1]

/-- Applying `unitClampFun` is idempotent. -/
@[simp]
theorem unitClampFun_idem (h : ℝ → ℝ) : unitClampFun (unitClampFun h) = unitClampFun h := by
  ext t
  rw [unitClampFun_apply, unitClampFun_of_mem_Icc h (Set.projIcc (0 : ℝ) 1 zero_le_one t).2,
    unitClampFun_apply]

/-- Clamping preserves membership in `ProbabilityTheory.uniformTrimmingSet`. -/
theorem unitClampFun_mem_uniformTrimmingSet {α : ℝ} {h : ℝ → ℝ} (hh : h ∈ uniformTrimmingSet α) :
    unitClampFun h ∈ uniformTrimmingSet α := by
  rw [mem_uniformTrimmingSet_iff] at hh ⊢
  refine ⟨fun x hx y hy hxy ↦ ?_, ?_, ?_, fun x hx y hy ↦ ?_⟩
  · rw [unitClampFun_of_mem_Icc h hx, unitClampFun_of_mem_Icc h hy]
    exact hh.1 hx hy hxy
  · rw [unitClampFun_of_le_zero h le_rfl, hh.2.1]
  · rw [unitClampFun_of_one_le h le_rfl, hh.2.2.1]
  · rw [unitClampFun_of_mem_Icc h hx, unitClampFun_of_mem_Icc h hy]
    exact hh.2.2.2 x hx y hy

/-- For `h ∈ uniformTrimmingSet α`, its clamped extension `unitClampFun h` is globally monotone on
`ℝ`. -/
theorem monotone_unitClampFun_of_mem_uniformTrimmingSet {α : ℝ} {h : ℝ → ℝ}
    (hh : h ∈ uniformTrimmingSet α) : Monotone (unitClampFun h) :=
  fun x y hxy ↦ hh.1 (Set.projIcc (0 : ℝ) 1 zero_le_one x).2
    (Set.projIcc (0 : ℝ) 1 zero_le_one y).2 (Set.monotone_projIcc zero_le_one hxy)

/-- Precomposing `unitClampFun h` with any `[0, 1]`-valued function `F` agrees with `h ∘ F`. -/
theorem unitClampFun_comp_of_mem_Icc (h : ℝ → ℝ) {F : ℝ → ℝ}
    (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) : unitClampFun h ∘ F = h ∘ F := by
  ext x
  exact unitClampFun_of_mem_Icc h (hF x)

/-- Every `h ∈ uniformTrimmingSet α` maps `Set.Icc 0 1` into `Set.Icc 0 1`. -/
theorem mem_Icc_of_mem_uniformTrimmingSet {α : ℝ} {h : ℝ → ℝ} (hh : h ∈ uniformTrimmingSet α)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : h t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hh.2.1 ▸ hh.1 ⟨le_rfl, zero_le_one⟩ ht ht.1, hh.2.2.1 ▸ hh.1 ht ⟨zero_le_one, le_rfl⟩ ht.2⟩

/-- Every `h ∈ uniformTrimmingSet α` is continuous on `Set.Icc 0 1`. -/
theorem continuousOn_of_mem_uniformTrimmingSet {α : ℝ} {h : ℝ → ℝ}
    (hh : h ∈ uniformTrimmingSet α) : ContinuousOn h (Set.Icc 0 1) := by
  have hL : 0 ≤ (1 - α)⁻¹ := by
    have h01 := hh.2.2.2 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
    rw [hh.2.2.1, hh.2.1, sub_zero, abs_one, mul_one] at h01
    linarith
  let L : NNReal := ⟨(1 - α)⁻¹, hL⟩
  have hlip : LipschitzOnWith L h (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    change |h x - h y| ≤ (1 - α)⁻¹ * |x - y|
    exact hh.2.2.2 x hx y hy
  exact hlip.continuousOn

/-- For `α ∈ [0, 1)`, the identity function belongs to `uniformTrimmingSet α`. -/
theorem id_mem_uniformTrimmingSet {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    id ∈ uniformTrimmingSet α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1le : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1α).mpr (by linarith)
  refine ⟨monotoneOn_id, rfl, rfl, fun x _ y _ ↦ ?_⟩
  simpa only [id_eq, one_mul] using mul_le_mul_of_nonneg_right h1le (abs_nonneg (x - y))

/-- Non-vacuity witness: for `α ∈ [0, 1)`, `uniformTrimmingSet α` is nonempty. -/
theorem nonempty_uniformTrimmingSet {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (uniformTrimmingSet α).Nonempty :=
  ⟨id, id_mem_uniformTrimmingSet hα0 hα1⟩

/-- Negative non-tautology witness: the constant zero function never belongs to
`uniformTrimmingSet α`. -/
theorem not_mem_uniformTrimmingSet_const_zero (α : ℝ) :
    (fun _ : ℝ ↦ (0 : ℝ)) ∉ uniformTrimmingSet α :=
  fun h ↦ zero_ne_one h.2.2.1

/-- Monotonicity of `uniformTrimmingSet α` in the trimming level `α`: if `α₁ ≤ α₂ < 1`, then
`uniformTrimmingSet α₁ ⊆ uniformTrimmingSet α₂`. -/
theorem uniformTrimmingSet_mono {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (hα₂ : α₂ < 1) :
    uniformTrimmingSet α₁ ⊆ uniformTrimmingSet α₂ := by
  intro h hh
  have hpos : 0 < 1 - α₂ := sub_pos.mpr hα₂
  have hinv : (1 - α₁)⁻¹ ≤ (1 - α₂)⁻¹ := inv_anti₀ hpos (by linarith)
  refine ⟨hh.1, hh.2.1, hh.2.2.1, fun x hx y hy ↦ ?_⟩
  exact (hh.2.2.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hinv (abs_nonneg (x - y)))

/-- At trimming level `α = 0`, every `h ∈ uniformTrimmingSet 0` agrees with `id` on `[0, 1]`. -/
theorem eqOn_id_of_mem_uniformTrimmingSet_zero {h : ℝ → ℝ} (hh : h ∈ uniformTrimmingSet 0) :
    Set.EqOn h id (Set.Icc 0 1) := by
  intro t ht
  have h1 := hh.2.2.2 t ht 0 ⟨le_rfl, zero_le_one⟩
  have h2 := hh.2.2.2 1 ⟨zero_le_one, le_rfl⟩ t ht
  have hht := mem_Icc_of_mem_uniformTrimmingSet hh ht
  rw [hh.2.1, sub_zero, sub_zero, sub_zero, inv_one, one_mul, abs_of_nonneg hht.1,
    abs_of_nonneg ht.1] at h1
  rw [hh.2.2.1, sub_zero, inv_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hht.2),
    abs_of_nonneg (sub_nonneg.mpr ht.2)] at h2
  rw [id_eq]
  exact le_antisymm h1 (by linarith)

/-- For every `α : ℝ`, `uniformTrimmingSet α` is a convex subset of `ℝ → ℝ`. -/
theorem convex_uniformTrimmingSet (α : ℝ) : Convex ℝ (uniformTrimmingSet α) := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb hab
  refine ⟨fun x hx y hy hxy ↦ ?_, ?_, ?_, fun x hx y hy ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hh₁.1 hx hy hxy) ha)
      (mul_le_mul_of_nonneg_left (hh₂.1 hx hy hxy) hb)
  · simp [hh₁.2.1, hh₂.2.1]
  · simp [hh₁.2.2.1, hh₂.2.2.1, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : a * h₁ x + b * h₂ x - (a * h₁ y + b * h₂ y) =
        a * (h₁ x - h₁ y) + b * (h₂ x - h₂ y) := by ring
    rw [hsplit]
    calc |a * (h₁ x - h₁ y) + b * (h₂ x - h₂ y)|
        ≤ |a * (h₁ x - h₁ y)| + |b * (h₂ x - h₂ y)| := abs_add_le _ _
      _ = a * |h₁ x - h₁ y| + b * |h₂ x - h₂ y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ((1 - α)⁻¹ * |x - y|) + b * ((1 - α)⁻¹ * |x - y|) :=
        add_le_add (mul_le_mul_of_nonneg_left (hh₁.2.2.2 x hx y hy) ha)
          (mul_le_mul_of_nonneg_left (hh₂.2.2.2 x hx y hy) hb)
      _ = (a + b) * ((1 - α)⁻¹ * |x - y|) := by ring
      _ = (1 - α)⁻¹ * |x - y| := by rw [hab, one_mul]

/-- Postcomposing a cumulative distribution function `F` with any `h ∈ uniformTrimmingSet α`
preserves `ProbabilityTheory.IsCdf`. -/
theorem IsCdf.comp_mem_uniformTrimmingSet {α : ℝ} {F h : ℝ → ℝ} (hF : IsCdf F)
    (hh : h ∈ uniformTrimmingSet α) : IsCdf (h ∘ F) := by
  have hcont : ContinuousOn h (Set.Icc 0 1) := continuousOn_of_mem_uniformTrimmingSet hh
  refine isCdf_iff.mpr ⟨fun x y hxy ↦ hh.1 (hF.mem_Icc x) (hF.mem_Icc y) (hF.monotone hxy),
    fun x ↦ (hcont (F x) (hF.mem_Icc x)).comp (hF.continuousWithinAt_Ici x)
      fun y _ ↦ hF.mem_Icc y, ?_, ?_⟩
  · simpa [hh.2.1] using (hcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within F hF.tendsto_atBot
        (Eventually.of_forall hF.mem_Icc))
  · simpa [hh.2.2.1] using (hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within F hF.tendsto_atTop
        (Eventually.of_forall hF.mem_Icc))

/-- For every `α : ℝ` and `F : ℝ → ℝ`, `cdfTrimmingSet α F` is convex. -/
theorem convex_cdfTrimmingSet (α : ℝ) (F : ℝ → ℝ) : Convex ℝ (cdfTrimmingSet α F) := by
  rintro _ ⟨h₁, hh₁, rfl⟩ _ ⟨h₂, hh₂, rfl⟩ a b ha hb hab
  refine ⟨a • h₁ + b • h₂, convex_uniformTrimmingSet α hh₁ hh₂ ha hb hab, ?_⟩
  ext x
  simp

/-- Non-vacuity witness: for `α ∈ [0, 1)`, `cdfTrimmingSet α F` is nonempty (containing `F`). -/
theorem nonempty_cdfTrimmingSet {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (F : ℝ → ℝ) :
    (cdfTrimmingSet α F).Nonempty :=
  ⟨F, id, id_mem_uniformTrimmingSet hα0 hα1, rfl⟩

/-- Negative non-tautology witness: for any cumulative distribution function `F`, the constant zero
function never belongs to `cdfTrimmingSet α F`. -/
theorem not_mem_cdfTrimmingSet_const_zero {α : ℝ} {F : ℝ → ℝ} (hF : IsCdf F) :
    (fun _ : ℝ ↦ (0 : ℝ)) ∉ cdfTrimmingSet α F := by
  rintro ⟨h, hh, h_eq⟩
  have hcdf : IsCdf (fun _ : ℝ ↦ (0 : ℝ)) := h_eq ▸ hF.comp_mem_uniformTrimmingSet hh
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hcdf.tendsto_atTop)

/-- Monotonicity of `cdfTrimmingSet α F` in `α`: if `α₁ ≤ α₂ < 1`, then
`cdfTrimmingSet α₁ F ⊆ cdfTrimmingSet α₂ F`. -/
theorem cdfTrimmingSet_mono {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (hα₂ : α₂ < 1) (F : ℝ → ℝ) :
    cdfTrimmingSet α₁ F ⊆ cdfTrimmingSet α₂ F := by
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨h, uniformTrimmingSet_mono hα hα₂ hh, rfl⟩

/-- At trimming level `α = 0`, `cdfTrimmingSet 0 F = {F}` whenever `F` takes values in `[0, 1]`. -/
theorem cdfTrimmingSet_zero {F : ℝ → ℝ} (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) :
    cdfTrimmingSet 0 F = {F} := by
  ext G
  simp only [mem_cdfTrimmingSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    ext x
    exact eqOn_id_of_mem_uniformTrimmingSet_zero hh (hF x)
  · rintro rfl
    exact ⟨id, id_mem_uniformTrimmingSet le_rfl zero_lt_one, rfl⟩

private lemma bddAbove_image_abs_sub_Icc_of_mem_Icc {f g : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove ((fun t : ℝ ↦ |f t - g t|) '' Set.Icc 0 1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact abs_sub_le_iff.mpr
    ⟨by linarith [(hf t ht).2, (hg t ht).1], by linarith [(hg t ht).2, (hf t ht).1]⟩

/-- Arzelà–Ascoli sequential compactness of `ProbabilityTheory.uniformTrimmingSet α`: every
sequence `h : ℕ → ℝ → ℝ` in `uniformTrimmingSet α` has a subsequence converging uniformly on
`Set.Icc 0 1` (and in `kolmogorovCdfDist` after `unitClampFun`) to a clamped limit
`h₀ ∈ uniformTrimmingSet α`. -/
theorem exists_subseq_tendsto_sSup_Icc_of_mem_uniformTrimmingSet {α : ℝ}
    {h : ℕ → ℝ → ℝ} (h_mem : ∀ n, h n ∈ uniformTrimmingSet α) :
    ∃ h₀ ∈ uniformTrimmingSet α, h₀ = unitClampFun h₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ sSup ((fun t ↦ |h (φ k) t - h₀ t|) '' Set.Icc 0 1)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ kolmogorovCdfDist (unitClampFun (h (φ k))) h₀) atTop (𝓝 0) := by
  let I : Type := Set.Icc (0 : ℝ) 1
  have hL_nonneg : 0 ≤ (1 - α)⁻¹ := by
    have h01 := (h_mem 0).2.2.2 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
    rw [(h_mem 0).2.2.1, (h_mem 0).2.1, sub_zero, abs_one, mul_one] at h01
    linarith
  let L : NNReal := ⟨(1 - α)⁻¹, hL_nonneg⟩
  let toBCF : ℕ → BoundedContinuousFunction I ℝ := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : I ↦ h n t.1, (continuousOn_of_mem_uniformTrimmingSet (h_mem n)).domRestrict⟩
  let A : Set (BoundedContinuousFunction I ℝ) := Set.range toBCF
  have h_in_Icc : ∀ (f : BoundedContinuousFunction I ℝ) (t : I), f ∈ A →
      f t ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ t ⟨n, rfl⟩
    exact mem_Icc_of_mem_uniformTrimmingSet (h_mem n) t.2
  have h_equi : Equicontinuous (fun (f : A) (t : I) ↦ f.1 t) := by
    have h_lip : ∀ f : A, LipschitzWith L (fun t : I ↦ f.1 t) := by
      rintro ⟨_, n, rfl⟩
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      change |h n x.1 - h n y.1| ≤ (1 - α)⁻¹ * |x.1 - y.1|
      exact (h_mem n).2.2.2 x.1 x.2 y.1 y.2
    exact (LipschitzWith.uniformEquicontinuous (fun (f : A) (t : I) ↦ f.1 t) L h_lip).equicontinuous
  have h_compact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (0 : ℝ) 1) isCompact_Icc A h_in_Icc h_equi
  obtain ⟨g, _, φ, hφ_mono, hφ_tendsto⟩ :=
    h_compact.isSeqCompact fun n ↦ subset_closure ⟨n, rfl⟩
  let h₀ : ℝ → ℝ := fun t ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hh₀_Icc : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), h₀ t = g ⟨t, ht⟩ := by
    intro t ht
    dsimp only [h₀]
    rw [Set.projIcc_of_mem zero_le_one ht]
  have h_dist_tendsto : Tendsto (fun k ↦ dist (toBCF (φ k)) g) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hφ_tendsto
  have h_pt : ∀ t : I, Tendsto (fun k ↦ h (φ k) t.1) atTop (𝓝 (g t)) := fun t ↦ by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) h_dist_tendsto
    exact BoundedContinuousFunction.dist_coe_le_dist (x := t) (f := toBCF (φ k)) (g := g)
  have hh₀_mem : h₀ ∈ uniformTrimmingSet α := by
    refine ⟨fun x hx y hy hxy ↦ ?_, ?_, ?_, fun x hx y hy ↦ ?_⟩
    · rw [hh₀_Icc x hx, hh₀_Icc y hy]
      exact le_of_tendsto_of_tendsto (h_pt ⟨x, hx⟩) (h_pt ⟨y, hy⟩)
        (Eventually.of_forall fun k ↦ (h_mem (φ k)).1 hx hy hxy)
    · rw [hh₀_Icc 0 ⟨le_rfl, zero_le_one⟩]
      exact tendsto_nhds_unique (h_pt ⟨0, le_rfl, zero_le_one⟩)
        (by simpa only [(h_mem _).2.1] using tendsto_const_nhds)
    · rw [hh₀_Icc 1 ⟨zero_le_one, le_rfl⟩]
      exact tendsto_nhds_unique (h_pt ⟨1, zero_le_one, le_rfl⟩)
        (by simpa only [(h_mem _).2.2.1] using tendsto_const_nhds)
    · rw [hh₀_Icc x hx, hh₀_Icc y hy]
      exact le_of_tendsto ((h_pt ⟨x, hx⟩).sub (h_pt ⟨y, hy⟩)).abs
        (Eventually.of_forall fun k ↦ (h_mem (φ k)).2.2.2 x hx y hy)
  have hh₀_clamp : h₀ = unitClampFun h₀ := by
    ext t
    rw [unitClampFun_apply, hh₀_Icc _ (Set.projIcc (0 : ℝ) 1 zero_le_one t).2]
  have h_sup_le : ∀ k,
      sSup ((fun t ↦ |h (φ k) t - h₀ t|) '' Set.Icc 0 1) ≤ dist (toBCF (φ k)) g := by
    intro k
    refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [hh₀_Icc t ht, ← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist (x := (⟨t, ht⟩ : I))
      (f := toBCF (φ k)) (g := g)
  have h_sup_nonneg : ∀ k, 0 ≤ sSup ((fun t ↦ |h (φ k) t - h₀ t|) '' Set.Icc 0 1) := fun k ↦
    Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact abs_nonneg _)
  have h_sup_tendsto :
      Tendsto (fun k ↦ sSup ((fun t ↦ |h (φ k) t - h₀ t|) '' Set.Icc 0 1)) atTop (𝓝 0) :=
    squeeze_zero h_sup_nonneg h_sup_le h_dist_tendsto
  have h_kol_le : ∀ k, kolmogorovCdfDist (unitClampFun (h (φ k))) h₀ ≤
      sSup ((fun t ↦ |h (φ k) t - h₀ t|) '' Set.Icc 0 1) := by
    intro k
    have hbdd_k : BddAbove (Set.range fun x : ℝ ↦ |unitClampFun (h (φ k)) x - h₀ x|) :=
      bddAbove_range_abs_sub_of_Icc
        (fun x ↦ mem_Icc_of_mem_uniformTrimmingSet (h_mem (φ k))
          (Set.projIcc (0 : ℝ) 1 zero_le_one x).2)
        (fun x ↦ by
          rw [hh₀_clamp, unitClampFun_apply]
          exact mem_Icc_of_mem_uniformTrimmingSet hh₀_mem
            (Set.projIcc (0 : ℝ) 1 zero_le_one x).2)
    have hbdd_Icc : BddAbove ((fun t : ℝ ↦ |h (φ k) t - h₀ t|) '' Set.Icc 0 1) :=
      bddAbove_image_abs_sub_Icc_of_mem_Icc
        (fun t ht ↦ mem_Icc_of_mem_uniformTrimmingSet (h_mem (φ k)) ht)
        (fun t ht ↦ mem_Icc_of_mem_uniformTrimmingSet hh₀_mem ht)
    rw [kolmogorovCdfDist_le_iff hbdd_k]
    intro x
    have hh₀_x : h₀ x = h₀ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) := by
      conv_lhs => rw [hh₀_clamp]
      rw [unitClampFun_apply]
    rw [unitClampFun_apply, hh₀_x]
    exact le_csSup hbdd_Icc
      ⟨(Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ),
        (Set.projIcc (0 : ℝ) 1 zero_le_one x).2, rfl⟩
  exact ⟨h₀, hh₀_mem, hh₀_clamp, φ, hφ_mono, h_sup_tendsto,
    squeeze_zero (fun k ↦ kolmogorovCdfDist_nonneg _ _) h_kol_le h_sup_tendsto⟩

end UniformTrimming

/-! ### Extended quantile composition, isometry bridge, and domination factorization -/

section QuantileCompAndFactorization

/-- Extended quantile composition $\Gamma(t) = F_0(F^{-1}(t))$ on $[0, 1]$, clamped to $0$ for
$t \le 0$ and to $1$ for $t \ge 1$. -/
noncomputable def quantileComp (F₀ F : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else F₀ (genInvCdf F t)

/-- Function-level unfolding of `ProbabilityTheory.quantileComp`. -/
theorem quantileComp_def (F₀ F : ℝ → ℝ) :
    quantileComp F₀ F = fun t ↦ if t ≤ 0 then 0 else if 1 ≤ t then 1 else F₀ (genInvCdf F t) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.quantileComp`. -/
theorem quantileComp_apply (F₀ F : ℝ → ℝ) (t : ℝ) :
    quantileComp F₀ F t = if t ≤ 0 then 0 else if 1 ≤ t then 1 else F₀ (genInvCdf F t) :=
  (rfl)

/-- Evaluation of `ProbabilityTheory.quantileComp` at `0`. -/
@[simp, grind =]
theorem quantileComp_zero (F₀ F : ℝ → ℝ) : quantileComp F₀ F 0 = 0 := by
  simp [quantileComp_apply]

/-- Evaluation of `ProbabilityTheory.quantileComp` at `1`. -/
@[simp, grind =]
theorem quantileComp_one (F₀ F : ℝ → ℝ) : quantileComp F₀ F 1 = 1 := by
  simp [quantileComp_apply]

/-- On the open unit interval `(0, 1)`, `quantileComp F₀ F t = F₀ (genInvCdf F t)`. -/
theorem quantileComp_of_mem_Ioo (F₀ F : ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    quantileComp F₀ F t = F₀ (genInvCdf F t) := by
  rw [quantileComp_apply, ite_eq_right (not_le.mpr ht.1), ite_eq_right (not_le.mpr ht.2)]

/-- Whenever `F₀` is a cumulative distribution function, `quantileComp F₀ F t ∈ Set.Icc 0 1` for
every `t : ℝ`. -/
theorem quantileComp_mem_Icc {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀) (F : ℝ → ℝ) (t : ℝ) :
    quantileComp F₀ F t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [quantileComp_apply]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hF₀.mem_Icc _

/-- For cumulative distribution functions `F₀` and `F`, `quantileComp F₀ F` is monotone
nondecreasing on `Set.Icc 0 1`. -/
theorem monotoneOn_quantileComp {F₀ F : ℝ → ℝ} (hF₀ : IsCdf F₀) (hF : IsCdf F) :
    MonotoneOn (quantileComp F₀ F) (Set.Icc 0 1) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [quantileComp_zero]
    exact (quantileComp_mem_Icc hF₀ F t).1
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [quantileComp_one]
      exact (quantileComp_mem_Icc hF₀ F s).2
    · have hs1 : s < 1 := hst.trans_lt ht1
      have ht0 : 0 < t := hs0.trans_le hst
      rw [quantileComp_of_mem_Ioo F₀ F ⟨hs0, hs1⟩, quantileComp_of_mem_Ioo F₀ F ⟨ht0, ht1⟩]
      exact hF₀.monotone (hF.genInvCdf_mono hs0 hst ht1)

private lemma tendsto_genInvCdf_atBot {F : ℝ → ℝ} (hF : IsCdf F) (hF_strict : StrictMono F) :
    Tendsto (genInvCdf F) (𝓝[>] (0 : ℝ)) atBot := by
  rw [tendsto_atBot]
  intro M
  have hFM : 0 < F M := hF.pos_of_strictMono hF_strict M
  filter_upwards [Ioo_mem_nhdsGT (lt_min hFM zero_lt_one)] with t ht
  exact (hF.genInvCdf_le_iff ht.1 (ht.2.trans_le (min_le_right _ _))).mpr
    (ht.2.le.trans (min_le_left _ _))

private lemma tendsto_genInvCdf_atTop {F : ℝ → ℝ} (hF : IsCdf F) (hF_strict : StrictMono F) :
    Tendsto (genInvCdf F) (𝓝[<] (1 : ℝ)) atTop := by
  rw [tendsto_atTop]
  intro M
  have hFM : F M < 1 := hF.lt_one_of_strictMono hF_strict M
  filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one hFM)] with t ht
  exact hF.le_genInvCdf_of_lt ht.2 ((le_max_right _ _).trans_lt ht.1)

private lemma continuousOn_genInvCdf_Ioo {F : ℝ → ℝ} (hF : IsCdf F) (hF_cont : Continuous F)
    (hF_strict : StrictMono F) : ContinuousOn (genInvCdf F) (Set.Ioo 0 1) := by
  intro u hu
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let q := genInvCdf F u
  have hq : F q = u := hF.apply_genInvCdf hF_cont hu.1 hu.2
  have hlo : F (q - ε) < u := hq ▸ hF_strict (sub_lt_self q hε)
  have hhi : u < F (q + ε) := hq ▸ hF_strict (lt_add_of_pos_right q hε)
  let δ := min (min (u - F (q - ε)) (F (q + ε) - u)) (min u (1 - u))
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi))
    (lt_min hu.1 (sub_pos.mpr hu.2))
  refine ⟨δ, hδ, fun v hv ↦ ?_⟩
  rw [Real.dist_eq] at hv ⊢
  have hv_abs : -δ < v - u ∧ v - u < δ := abs_lt.mp hv
  have hδ1 : δ ≤ u - F (q - ε) := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ F (q + ε) - u := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ 1 - u := (min_le_right _ _).trans (min_le_right _ _)
  have hv0 : 0 < v := by linarith
  have hv1 : v < 1 := by linarith
  have h1 : F (q - ε) < v := by linarith
  have h2 : v < F (q + ε) := by linarith
  have hlow : q - ε < genInvCdf F v := (hF.lt_genInvCdf_iff hv0 hv1).mpr h1
  have hup : genInvCdf F v < q + ε := by
    have hle := (hF.genInvCdf_le_iff hv0 hv1).mpr h2.le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have := hF.apply_genInvCdf hF_cont hv0 hv1
    rw [heq] at this
    exact h2.ne this.symm
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- For continuous `F₀` and continuous strictly increasing `F` (both satisfying `IsCdf`),
`quantileComp F₀ F` is continuous on `Set.Icc 0 1`. -/
theorem continuousOn_quantileComp_of_continuous_strictMono {F₀ F : ℝ → ℝ} (hF₀ : IsCdf F₀)
    (hF₀_cont : Continuous F₀) (hF : IsCdf F) (hF_cont : Continuous F)
    (hF_strict : StrictMono F) : ContinuousOn (quantileComp F₀ F) (Set.Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have h_ioi : ContinuousWithinAt (quantileComp F₀ F) (Set.Ioi 0) 0 := by
      rw [ContinuousWithinAt, quantileComp_zero]
      refine (hF₀.tendsto_atBot.comp (tendsto_genInvCdf_atBot hF hF_strict)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact (quantileComp_of_mem_Ioo F₀ F hs).symm
    exact (continuousWithinAt_Ioi_iff_Ici.mp h_ioi).mono Set.Icc_subset_Ici_self
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have h_iio : ContinuousWithinAt (quantileComp F₀ F) (Set.Iio 1) 1 := by
        rw [ContinuousWithinAt, quantileComp_one]
        refine (hF₀.tendsto_atTop.comp (tendsto_genInvCdf_atTop hF hF_strict)).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
        exact (quantileComp_of_mem_Ioo F₀ F hs).symm
      exact (continuousWithinAt_Iio_iff_Iic.mp h_iio).mono Set.Icc_subset_Iic_self
    · have hcont_at : ContinuousAt (fun s ↦ F₀ (genInvCdf F s)) t :=
        (hF₀_cont.comp_continuousOn (continuousOn_genInvCdf_Ioo hF hF_cont hF_strict)).continuousAt
          (IsOpen.mem_nhds isOpen_Ioo ⟨ht0, ht1⟩)
      refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_
        (quantileComp_of_mem_Ioo F₀ F ⟨ht0, ht1⟩)
      filter_upwards [nhdsWithin_le_nhds (IsOpen.mem_nhds isOpen_Ioo ⟨ht0, ht1⟩)] with s hs
      exact quantileComp_of_mem_Ioo F₀ F hs

/-- Kolmogorov isometry bridge: when `F₀` is a cumulative distribution function and `F` is a
continuous strictly increasing cumulative distribution function, for every
`h ∈ uniformTrimmingSet α`,
`kolmogorovCdfDist (h ∘ F) F₀ = sSup ((fun t ↦ |h t - quantileComp F₀ F t|) '' Set.Icc 0 1)`. -/
theorem kolmogorovCdfDist_comp_eq_sSup_Icc_quantileComp {α : ℝ} {F₀ F h : ℝ → ℝ} (hF₀ : IsCdf F₀)
    (hF : IsCdf F) (hF_cont : Continuous F) (hF_strict : StrictMono F)
    (hh : h ∈ uniformTrimmingSet α) :
    kolmogorovCdfDist (h ∘ F) F₀ =
      sSup ((fun t ↦ |h t - quantileComp F₀ F t|) '' Set.Icc 0 1) := by
  have hbdd_range : BddAbove (Set.range fun x : ℝ ↦ |(h ∘ F) x - F₀ x|) :=
    bddAbove_range_abs_sub_of_Icc
      (fun x ↦ mem_Icc_of_mem_uniformTrimmingSet hh (hF.mem_Icc x)) hF₀.mem_Icc
  have hbdd_Icc : BddAbove ((fun t : ℝ ↦ |h t - quantileComp F₀ F t|) '' Set.Icc 0 1) :=
    bddAbove_image_abs_sub_Icc_of_mem_Icc
      (fun t ht ↦ mem_Icc_of_mem_uniformTrimmingSet hh ht)
      (fun t _ ↦ quantileComp_mem_Icc hF₀ F t)
  refine le_antisymm ?_ ?_
  · rw [kolmogorovCdfDist_le_iff hbdd_range]
    intro x
    have hFx_oo : F x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hF.pos_of_strictMono hF_strict x, hF.lt_one_of_strictMono hF_strict x⟩
    have hq : quantileComp F₀ F (F x) = F₀ x := by
      rw [quantileComp_of_mem_Ioo F₀ F hFx_oo, hF.genInvCdf_apply_self_of_strictMono hF_strict x]
    rw [Function.comp_apply, ← hq]
    exact le_csSup hbdd_Icc ⟨F x, hF.mem_Icc x, rfl⟩
  · refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hh.2.1, quantileComp_zero, sub_self, abs_zero]
      exact kolmogorovCdfDist_nonneg _ _
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [hh.2.2.1, quantileComp_one, sub_self, abs_zero]
        exact kolmogorovCdfDist_nonneg _ _
      · let x := genInvCdf F t
        have hFx : F x = t := hF.apply_genInvCdf hF_cont ht0 ht1
        rw [quantileComp_of_mem_Ioo F₀ F ⟨ht0, ht1⟩]
        have h_eq : |h t - F₀ (genInvCdf F t)| = |(h ∘ F) x - F₀ x| := by
          rw [Function.comp_apply, hFx]
        rw [h_eq]
        exact abs_sub_le_kolmogorovCdfDist hbdd_range x

/-- Domination factorization for continuous CDFs: if `F` is a continuous CDF, `G` is a CDF, and
`α ∈ Set.Ico 0 1` satisfies `(1 - α) * (G y - G x) ≤ F y - F x` for all `x ≤ y`, then
`G ∈ cdfTrimmingSet α F` (explicitly realized by `h := quantileComp G F`). -/
theorem exists_mem_uniformTrimmingSet_comp_eq_of_le_sub {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {F G : ℝ → ℝ} (hF : IsCdf F) (hF_cont : Continuous F) (hG : IsCdf G)
    (hdom : ∀ x y : ℝ, x ≤ y → (1 - α) * (G y - G x) ≤ F y - F x) :
    G ∈ cdfTrimmingSet α F := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hlip_xy : ∀ x y : ℝ, |G x - G y| ≤ (1 - α)⁻¹ * |F x - F y| := by
    intro x y
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm (G x) (G y), abs_sub_comm (F x) (F y),
        abs_of_nonneg (sub_nonneg.mpr (hG.monotone hxy)),
        abs_of_nonneg (sub_nonneg.mpr (hF.monotone hxy))]
      exact (le_inv_mul_iff₀ h1α).mpr (hdom x y hxy)
    · rw [abs_of_nonneg (sub_nonneg.mpr (hG.monotone hyx)),
        abs_of_nonneg (sub_nonneg.mpr (hF.monotone hyx))]
      exact (le_inv_mul_iff₀ h1α).mpr (hdom y x hyx)
  have h_zero_imp : ∀ x : ℝ, F x = 0 → G x = 0 := by
    intro x hFx
    have hle : ∀ y ≤ x, G x - G y ≤ 0 := by
      intro y hyx
      have hFy : F y = 0 := le_antisymm (hFx ▸ hF.monotone hyx) (hF.nonneg y)
      have h := hdom y x hyx
      rw [hFx, hFy, sub_self] at h
      exact nonpos_of_mul_nonpos_right h h1α
    have hlim : Tendsto (fun y ↦ G x - G y) atBot (𝓝 (G x - 0)) :=
      tendsto_const_nhds.sub hG.tendsto_atBot
    rw [sub_zero] at hlim
    have hnonpos : G x ≤ 0 :=
      le_of_tendsto hlim (eventually_atBot.mpr ⟨x, fun y hy ↦ hle y hy⟩)
    exact le_antisymm hnonpos (hG.nonneg x)
  have h_one_imp : ∀ x : ℝ, F x = 1 → G x = 1 := by
    intro x hFx
    have hle : ∀ y, x ≤ y → G y - G x ≤ 0 := by
      intro y hxy
      have hFy : F y = 1 := le_antisymm (hF.le_one y) (hFx ▸ hF.monotone hxy)
      have h := hdom x y hxy
      rw [hFx, hFy, sub_self] at h
      exact nonpos_of_mul_nonpos_right h h1α
    have hlim : Tendsto (fun y ↦ G y - G x) atTop (𝓝 (1 - G x)) :=
      hG.tendsto_atTop.sub tendsto_const_nhds
    have hnonpos : 1 - G x ≤ 0 :=
      le_of_tendsto hlim (eventually_atTop.mpr ⟨x, fun y hy ↦ hle y hy⟩)
    exact le_antisymm (hG.le_one x) (by linarith)
  have hh_mem : quantileComp G F ∈ uniformTrimmingSet α := by
    refine ⟨monotoneOn_quantileComp hG hF, quantileComp_zero G F, quantileComp_one G F, ?_⟩
    have h_step : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u ≤ v →
        quantileComp G F v - quantileComp G F u ≤ (1 - α)⁻¹ * (v - u) := by
      intro u v hu hv huv
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · rcases eq_or_lt_of_le hv.2 with rfl | hv1
        · rw [quantileComp_one, quantileComp_zero, sub_zero, mul_one]
          exact (one_le_inv₀ h1α).mpr (by linarith [hα.1])
        · rcases eq_or_lt_of_le hv.1 with rfl | hv0
          · simp
          · rw [quantileComp_zero, sub_zero, sub_zero, quantileComp_of_mem_Ioo G F ⟨hv0, hv1⟩]
            have hlim : Tendsto (fun x ↦ (1 - α) * (G (genInvCdf F v) - G x)) atBot
                (𝓝 ((1 - α) * (G (genInvCdf F v) - 0))) :=
              tendsto_const_nhds.mul (tendsto_const_nhds.sub hG.tendsto_atBot)
            have hlimF : Tendsto (fun x ↦ F (genInvCdf F v) - F x) atBot
                (𝓝 (v - 0)) := by
              rw [hF.apply_genInvCdf hF_cont hv0 hv1]
              exact tendsto_const_nhds.sub hF.tendsto_atBot
            have hle := le_of_tendsto_of_tendsto hlim hlimF
              (eventually_atBot.mpr ⟨genInvCdf F v, fun x hx ↦ hdom x _ hx⟩)
            rw [sub_zero, sub_zero] at hle
            exact (le_inv_mul_iff₀ h1α).mpr hle
      · rcases eq_or_lt_of_le hv.2 with rfl | hv1
        · rcases eq_or_lt_of_le hu.2 with rfl | hu1
          · simp
          · rw [quantileComp_one, quantileComp_of_mem_Ioo G F ⟨hu0, hu1⟩]
            have hlim : Tendsto (fun y ↦ (1 - α) * (G y - G (genInvCdf F u))) atTop
                (𝓝 ((1 - α) * (1 - G (genInvCdf F u)))) :=
              tendsto_const_nhds.mul (hG.tendsto_atTop.sub tendsto_const_nhds)
            have hlimF : Tendsto (fun y ↦ F y - F (genInvCdf F u)) atTop (𝓝 (1 - u)) := by
              rw [hF.apply_genInvCdf hF_cont hu0 hu1]
              exact hF.tendsto_atTop.sub tendsto_const_nhds
            have hle := le_of_tendsto_of_tendsto hlim hlimF
              (eventually_atTop.mpr ⟨genInvCdf F u, fun y hy ↦ hdom _ y hy⟩)
            exact (le_inv_mul_iff₀ h1α).mpr hle
        · have hu1 : u < 1 := huv.trans_lt hv1
          have hv0 : 0 < v := hu0.trans_le huv
          rw [quantileComp_of_mem_Ioo G F ⟨hu0, hu1⟩, quantileComp_of_mem_Ioo G F ⟨hv0, hv1⟩]
          have hqle : genInvCdf F u ≤ genInvCdf F v := hF.genInvCdf_mono hu0 huv hv1
          have hstep := hdom _ _ hqle
          rw [hF.apply_genInvCdf hF_cont hu0 hu1, hF.apply_genInvCdf hF_cont hv0 hv1] at hstep
          exact (le_inv_mul_iff₀ h1α).mpr hstep
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm (quantileComp G F x) (quantileComp G F y), abs_sub_comm x y,
        abs_of_nonneg (sub_nonneg.mpr (monotoneOn_quantileComp hG hF hx hy hxy)),
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h_step x y hx hy hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (monotoneOn_quantileComp hG hF hy hx hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h_step y x hy hx hyx
  refine ⟨quantileComp G F, hh_mem, ?_⟩
  ext x
  rw [Function.comp_apply]
  have hFx_mem := hF.mem_Icc x
  rcases eq_or_lt_of_le hFx_mem.1 with hFx0 | hFx0
  · rw [← hFx0, quantileComp_zero]
    exact h_zero_imp x hFx0.symm
  · rcases eq_or_lt_of_le hFx_mem.2 with hFx1 | hFx1
    · rw [hFx1, quantileComp_one]
      exact h_one_imp x hFx1
    · rw [quantileComp_of_mem_Ioo G F ⟨hFx0, hFx1⟩]
      have h_eq := hlip_xy x (genInvCdf F (F x))
      rw [hF.apply_genInvCdf hF_cont hFx0 hFx1, sub_self, abs_zero, mul_zero] at h_eq
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h_eq)

/-- Positive `[Nontrivial]` witness on `ℝ`: the identity lies in `uniformTrimmingSet (1 / 2)`
and `cdf (Measure.dirac 0)` lies in `cdfTrimmingSet (1 / 2) (cdf (Measure.dirac 0))`. -/
theorem exists_mem_uniformTrimmingSet_and_cdfTrimmingSet :
    ∃ h ∈ uniformTrimmingSet (1 / 2 : ℝ),
      h ∘ (cdf (Measure.dirac (0 : ℝ)) : ℝ → ℝ) ∈
        cdfTrimmingSet (1 / 2 : ℝ) (cdf (Measure.dirac (0 : ℝ))) :=
  ⟨id, id_mem_uniformTrimmingSet (by norm_num) (by norm_num),
    ⟨id, id_mem_uniformTrimmingSet (by norm_num) (by norm_num), rfl⟩⟩

/-- Negative `[Nontrivial]` witness on `ℝ`: there exists a function failing `uniformTrimmingSet`
and a function failing `cdfTrimmingSet` for `cdf (Measure.dirac 0)`. -/
theorem exists_not_mem_uniformTrimmingSet_and_cdfTrimmingSet :
    ∃ f : ℝ → ℝ, f ∉ uniformTrimmingSet (1 / 2 : ℝ) ∧
      f ∉ cdfTrimmingSet (1 / 2 : ℝ) (cdf (Measure.dirac (0 : ℝ))) :=
  ⟨fun _ ↦ 0, not_mem_uniformTrimmingSet_const_zero (1 / 2 : ℝ),
    not_mem_cdfTrimmingSet_const_zero (isCdf_cdf (Measure.dirac (0 : ℝ)))⟩

end QuantileCompAndFactorization

end ProbabilityTheory
