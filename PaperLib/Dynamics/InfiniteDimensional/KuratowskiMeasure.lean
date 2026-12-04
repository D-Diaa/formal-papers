module

public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Dynamics.Semigroup.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Dynamics.Semigroup.GlobalAttractor
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Kuratowski Measure of Noncompactness and α-Contractive Semigroups

Kuratowski's measure of noncompactness `Metric.eKuratowskiMeasure` (`α_ext(B) ∈ ℝ≥0∞`) and its
real projection `Metric.kuratowskiMeasure` (`α(B) ∈ ℝ`) record the infimal diameter threshold at
which `B` admits a finite bounded covering (`Metric.HasDiamCover`). We establish their metric and
Darbo–Sadovskii normed-space calculus (including Darbo's convex-hull invariance, Riesz's
infinite-dimensional closed-ball lower bound, and exact evaluation on `ℓ^∞(ℕ, ℝ)`), Kuratowski's
nested intersection theorem with asymmetric Hausdorff semidistance convergence, and Hale's
asymptotic smoothness and unique compact global attractor theorems for α-contractive semigroups.

## Main declarations

* `Metric.eKuratowskiMeasure`, `Metric.kuratowskiMeasure`, `Metric.IsAlphaContractionOn`:
  extended and real Kuratowski measures of noncompactness and setwise α-contractions.
* `Metric.eKuratowskiMeasure_lt_top_iff_isBounded`, `Metric.eKuratowskiMeasure_union`,
  `LipschitzWith.eKuratowskiMeasure_image_le`, `Metric.eKuratowskiMeasure_eq_zero_iff`,
  `Metric.eKuratowskiMeasure_eq_zero_iff_isCompact_closure`: metric calculus and zero criteria.
* `Metric.eKuratowskiMeasure_add_le`, `Metric.eKuratowskiMeasure_vadd`,
  `Metric.eKuratowskiMeasure_smul`, `Metric.eKuratowskiMeasure_convexHull`,
  `Metric.kuratowskiMeasure_convexHull`: Darbo–Sadovskii normed calculus and convex hulls.
* `Metric.le_kuratowskiMeasure_closedBall`, `Metric.kuratowskiMeasure_closedBall_le`,
  `Metric.kuratowskiMeasure_closedBall_pos`, `Metric.kuratowskiMeasure_closedBall_lp_top`:
  Riesz infinite-dimensional ball bounds and exact `ℓ^∞(ℕ, ℝ)` evaluation.
* `Metric.nonempty_iInter_of_tendsto_eKuratowskiMeasure_zero`,
  `Metric.isCompact_iInter_of_tendsto_eKuratowskiMeasure_zero`,
  `Metric.tendsto_hausdorffESemidist_iInter_of_tendsto_eKuratowskiMeasure_zero`,
  `Metric.kuratowski_nested_iInter`: Kuratowski's nested intersection theorem.
* `Dynamics.Semigroup.IsAlphaContractive`,
  `Dynamics.Semigroup.isAlphaContractive_of_compact_add_lipschitz`,
  `Dynamics.Semigroup.IsAlphaContractive.isAsymptoticallySmooth`,
  `Dynamics.Semigroup.IsAlphaContractive.existsUnique_isCompactGlobalAttractor`,
  `Dynamics.Semigroup.isAlphaContractive_expContractionFlow`,
  `Dynamics.Semigroup.not_isAlphaContractive_expContractionFlow_zero`: α-contractive semigroups
  and Hale's compact global attractor theorem.
-/

@[expose] public section

namespace Metric

open Set Filter Topology Bornology
open scoped NNReal ENNReal Pointwise

section MetricCalculus
variable {E : Type*} [PseudoMetricSpace E]

/-- The extended Kuratowski measure of noncompactness of `B ⊆ E` in `ℝ≥0∞`, defined as the infimum
of `r : ℝ≥0` such that `B` admits a finite diameter-`r` covering (`Metric.HasDiamCover`). -/
noncomputable def eKuratowskiMeasure (B : Set E) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : ∃ n : ℕ, Metric.HasDiamCover (r : ℝ) B n), (r : ℝ≥0∞)

lemma eKuratowskiMeasure_def (B : Set E) :
    eKuratowskiMeasure B =
      ⨅ (r : ℝ≥0) (_ : ∃ n : ℕ, Metric.HasDiamCover (r : ℝ) B n), (r : ℝ≥0∞) := rfl

/-- The real-valued Kuratowski measure of noncompactness of `B ⊆ E`, defined as
`(eKuratowskiMeasure B).toReal` (guarded against `⊤ ↦ 0` truncation by `Bornology.IsBounded B`). -/
noncomputable def kuratowskiMeasure (B : Set E) : ℝ := (eKuratowskiMeasure B).toReal

lemma kuratowskiMeasure_def (B : Set E) : kuratowskiMeasure B = (eKuratowskiMeasure B).toReal := rfl

/-- `Metric.kuratowskiMeasure` is always nonnegative. -/
lemma kuratowskiMeasure_nonneg (B : Set E) : 0 ≤ kuratowskiMeasure B := ENNReal.toReal_nonneg

lemma eKuratowskiMeasure_le_of_hasDiamCover {B : Set E} {r : ℝ≥0} {n : ℕ}
    (h : HasDiamCover (r : ℝ) B n) : eKuratowskiMeasure B ≤ (r : ℝ≥0∞) := iInf₂_le r ⟨n, h⟩

private lemma eKuratowskiMeasure_le_ofReal_of_hasDiamCover {B : Set E} {r : ℝ} {n : ℕ} (hr : 0 ≤ r)
    (h : HasDiamCover r B n) : eKuratowskiMeasure B ≤ ENNReal.ofReal r :=
  ENNReal.ofReal_eq_coe_nnreal hr ▸ eKuratowskiMeasure_le_of_hasDiamCover (r := ⟨r, hr⟩) h

private lemma exists_hasDiamCover_of_eKuratowskiMeasure_lt {B : Set E} {r : ℝ≥0}
    (h : eKuratowskiMeasure B < (r : ℝ≥0∞)) : ∃ n : ℕ, HasDiamCover (r : ℝ) B n := by
  rcases iInf_lt_iff.mp h with ⟨s, hs⟩
  rcases iInf_lt_iff.mp hs with ⟨⟨n, hn⟩, hs_lt⟩
  exact ⟨n, hn.mono_scale (NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hs_lt).le)⟩

private lemma exists_hasDiamCover_add_pos {B : Set E} (hB : eKuratowskiMeasure B ≠ ⊤)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ r : ℝ≥0, (r : ℝ≥0∞) = eKuratowskiMeasure B + δ ∧ ∃ n : ℕ, HasDiamCover (r : ℝ) B n := by
  let r : ℝ≥0 := (eKuratowskiMeasure B).toNNReal + δ
  have hr_eq : (r : ℝ≥0∞) = eKuratowskiMeasure B + δ := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hB]
  exact ⟨r, hr_eq, exists_hasDiamCover_of_eKuratowskiMeasure_lt
    (hr_eq ▸ ENNReal.lt_add_right hB (ENNReal.coe_ne_zero.mpr hδ.ne'))⟩

private lemma eKuratowskiMeasure_le_iff {B : Set E} {a : ℝ≥0∞} :
    eKuratowskiMeasure B ≤ a ↔ ∀ r : ℝ≥0, a < (r : ℝ≥0∞) → ∃ n : ℕ, HasDiamCover (r : ℝ) B n := by
  refine ⟨fun h r har ↦ exists_hasDiamCover_of_eKuratowskiMeasure_lt (h.trans_lt har), fun h ↦ ?_⟩
  rcases eq_or_ne a ⊤ with rfl | ha_top; · exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hr_eq : ((a.toNNReal + ε : ℝ≥0) : ℝ≥0∞) = a + ε := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal ha_top]
  rcases h (a.toNNReal + ε)
    (hr_eq ▸ ENNReal.lt_add_right ha_top (ENNReal.coe_ne_zero.mpr hε.ne')) with ⟨_, hn⟩
  exact (eKuratowskiMeasure_le_of_hasDiamCover hn).trans_eq hr_eq

/-- The empty set has extended Kuratowski measure of noncompactness `0`. -/
@[simp, grind =]
theorem eKuratowskiMeasure_empty : eKuratowskiMeasure (∅ : Set E) = 0 :=
  le_antisymm
    (by simpa using eKuratowskiMeasure_le_of_hasDiamCover (r := 0) (hasDiamCover_empty 0)) zero_le

/-- The empty set has real Kuratowski measure of noncompactness `0`. -/
@[simp, grind =]
theorem kuratowskiMeasure_empty : kuratowskiMeasure (∅ : Set E) = 0 := by
  simp [kuratowskiMeasure_def]

/-- Every singleton `{x}` has extended Kuratowski measure of noncompactness `0`. -/
@[simp, grind =]
theorem eKuratowskiMeasure_singleton (x : E) : eKuratowskiMeasure ({x} : Set E) = 0 :=
  le_antisymm (by simpa using eKuratowskiMeasure_le_of_hasDiamCover (r := 0) (hasDiamCover_iff.mpr
    ⟨fun _ : Fin 1 ↦ {x}, fun _ hy ↦ mem_iUnion.mpr ⟨0, hy⟩,
      fun _ ↦ ⟨isBounded_singleton, by simp⟩⟩)) zero_le

/-- Every singleton `{x}` has real Kuratowski measure of noncompactness `0`. -/
@[simp, grind =]
theorem kuratowskiMeasure_singleton (x : E) : kuratowskiMeasure ({x} : Set E) = 0 := by
  simp [kuratowskiMeasure_def]

/-- Closure invariance `eKuratowskiMeasure (closure B) = eKuratowskiMeasure B`. -/
@[simp, grind =]
theorem eKuratowskiMeasure_closure (B : Set E) :
    eKuratowskiMeasure (closure B) = eKuratowskiMeasure B := by
  simp only [eKuratowskiMeasure_def, hasDiamCover_closure_iff]

/-- Closure invariance `kuratowskiMeasure (closure B) = kuratowskiMeasure B`. -/
@[simp, grind =]
theorem kuratowskiMeasure_closure (B : Set E) :
    kuratowskiMeasure (closure B) = kuratowskiMeasure B := by simp [kuratowskiMeasure_def]

private lemma eKuratowskiMeasure_le_ofReal_diam {B : Set E} (hB : IsBounded B) :
    eKuratowskiMeasure B ≤ ENNReal.ofReal (Metric.diam B) :=
  eKuratowskiMeasure_le_ofReal_of_hasDiamCover diam_nonneg
    (hasDiamCover_iff.mpr ⟨fun _ : Fin 1 ↦ B, fun _ hx ↦ mem_iUnion.mpr ⟨0, hx⟩,
      fun _ ↦ ⟨hB, le_rfl⟩⟩)

/-- `Metric.eKuratowskiMeasure B` is strictly less than `⊤` if and only if `B` is bounded. -/
theorem eKuratowskiMeasure_lt_top_iff_isBounded {B : Set E} :
    eKuratowskiMeasure B < ⊤ ↔ IsBounded B := by
  refine ⟨fun h ↦ ?_,
    fun hB ↦ (eKuratowskiMeasure_le_ofReal_diam hB).trans_lt ENNReal.ofReal_lt_top⟩
  rcases iInf_lt_iff.mp h with ⟨_, hr⟩
  rcases iInf_lt_iff.mp hr with ⟨⟨_, hn⟩, _⟩
  rcases hasDiamCover_iff.mp hn with ⟨U, hU, hd⟩
  exact (isBounded_iUnion.mpr fun i ↦ (hd i).1).subset hU

private lemma eKuratowskiMeasure_ne_top_of_isBounded {B : Set E} (hB : IsBounded B) :
    eKuratowskiMeasure B ≠ ⊤ := (eKuratowskiMeasure_lt_top_iff_isBounded.mpr hB).ne

/-- Coercing `kuratowskiMeasure B` to `ℝ≥0∞` recovers `eKuratowskiMeasure B` when `B` is bounded. -/
theorem ofReal_kuratowskiMeasure {B : Set E} (hB : IsBounded B) :
    ENNReal.ofReal (kuratowskiMeasure B) = eKuratowskiMeasure B :=
  ENNReal.ofReal_toReal (eKuratowskiMeasure_ne_top_of_isBounded hB)

/-- Unconditional extended diameter upper bound `eKuratowskiMeasure B ≤ Metric.ediam B`. -/
theorem eKuratowskiMeasure_le_ediam (B : Set E) : eKuratowskiMeasure B ≤ Metric.ediam B := by
  rcases eq_or_ne (Metric.ediam B) ⊤ with htop | hfin
  · exact htop ▸ le_top
  · exact (eKuratowskiMeasure_le_ofReal_diam (isBounded_iff_ediam_ne_top.mpr hfin)).trans_eq
      (ENNReal.ofReal_toReal hfin)

/-- Unconditional real diameter upper bound `kuratowskiMeasure B ≤ Metric.diam B`. -/
theorem kuratowskiMeasure_le_diam (B : Set E) : kuratowskiMeasure B ≤ Metric.diam B := by
  by_cases hB : IsBounded B
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eKuratowskiMeasure_le_ofReal_diam hB)).trans_eq (ENNReal.toReal_ofReal diam_nonneg)
  · have htop := not_lt_top_iff.mp (mt eKuratowskiMeasure_lt_top_iff_isBounded.mp hB)
    simpa [kuratowskiMeasure_def, htop] using diam_nonneg

/-- Closed-ball upper bound `kuratowskiMeasure (closedBall x r) ≤ 2 * r` for `r ≥ 0`. -/
theorem kuratowskiMeasure_closedBall_le {x : E} {r : ℝ} (hr : 0 ≤ r) :
    kuratowskiMeasure (Metric.closedBall x r) ≤ 2 * r :=
  (kuratowskiMeasure_le_diam _).trans (diam_closedBall hr)

/-- Subset monotonicity of `Metric.eKuratowskiMeasure`. -/
theorem eKuratowskiMeasure_mono {A B : Set E} (hAB : A ⊆ B) :
    eKuratowskiMeasure A ≤ eKuratowskiMeasure B :=
  le_iInf₂ fun _ ⟨_, hn⟩ ↦ eKuratowskiMeasure_le_of_hasDiamCover (hn.mono_set hAB)

/-- Subset monotonicity of `Metric.kuratowskiMeasure` when the ambient set `B₂` is bounded. -/
theorem kuratowskiMeasure_mono {A B₂ : Set E} (hAB : A ⊆ B₂) (hB₂ : IsBounded B₂) :
    kuratowskiMeasure A ≤ kuratowskiMeasure B₂ :=
  ENNReal.toReal_mono (eKuratowskiMeasure_ne_top_of_isBounded hB₂) (eKuratowskiMeasure_mono hAB)

/-- Binary-union maximum law for `Metric.eKuratowskiMeasure`. -/
@[simp, grind =]
theorem eKuratowskiMeasure_union (A B : Set E) :
    eKuratowskiMeasure (A ∪ B) = max (eKuratowskiMeasure A) (eKuratowskiMeasure B) := by
  refine le_antisymm (eKuratowskiMeasure_le_iff.mpr fun r hr ↦ ?_)
    (max_le (eKuratowskiMeasure_mono subset_union_left)
      (eKuratowskiMeasure_mono subset_union_right))
  rcases exists_hasDiamCover_of_eKuratowskiMeasure_lt ((le_max_left _ _).trans_lt hr) with ⟨m, hm⟩
  rcases exists_hasDiamCover_of_eKuratowskiMeasure_lt ((le_max_right _ _).trans_lt hr) with ⟨n, hn⟩
  rcases hasDiamCover_iff.mp hm with ⟨U, hU, hdU⟩
  rcases hasDiamCover_iff.mp hn with ⟨V, hV, hdV⟩
  refine ⟨m + n, hasDiamCover_iff.mpr ⟨Fin.addCases U V, fun x hx ↦ ?_, fun k ↦ ?_⟩⟩
  · rcases hx with hxA | hxB
    · rcases mem_iUnion.mp (hU hxA) with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨Fin.castAdd n i, by simpa using hi⟩
    · rcases mem_iUnion.mp (hV hxB) with ⟨j, hj⟩
      exact mem_iUnion.mpr ⟨Fin.natAdd m j, by simpa using hj⟩
  · exact Fin.addCases (motive := fun k ↦
        IsBounded (Fin.addCases U V k) ∧ Metric.diam (Fin.addCases U V k) ≤ r)
      (fun i ↦ by simpa using hdU i) (fun j ↦ by simpa using hdV j) k

/-- Binary-union maximum law for `Metric.kuratowskiMeasure` on bounded sets `A` and `B`. -/
theorem kuratowskiMeasure_union {A B : Set E} (hA : IsBounded A) (hB : IsBounded B) :
    kuratowskiMeasure (A ∪ B) = max (kuratowskiMeasure A) (kuratowskiMeasure B) := by
  rw [kuratowskiMeasure_def, eKuratowskiMeasure_union, ENNReal.toReal_max
    (eKuratowskiMeasure_ne_top_of_isBounded hA) (eKuratowskiMeasure_ne_top_of_isBounded hB)]
  rfl

private lemma eKuratowskiMeasure_iUnion_le {ι : Type*} [Finite ι] (U : ι → Set E) :
    eKuratowskiMeasure (⋃ i, U i) ≤ ⨆ i, eKuratowskiMeasure (U i) := by
  cases nonempty_fintype ι; classical
  rw [show (⋃ i, U i) = ⋃ i ∈ (Finset.univ : Finset ι), U i by simp]
  refine Finset.induction_on Finset.univ (by simp) fun a _ _ ih ↦ ?_
  rw [Finset.set_biUnion_insert, eKuratowskiMeasure_union]
  exact max_le (le_iSup (fun i ↦ eKuratowskiMeasure (U i)) a) ih

/-- Every finite subset `B ⊆ E` has `Metric.eKuratowskiMeasure B = 0`. -/
theorem _root_.Set.Finite.eKuratowskiMeasure_eq_zero {B : Set E} (hB : B.Finite) :
    eKuratowskiMeasure B = 0 := by
  rcases hB.exists_finset_coe with ⟨s, rfl⟩
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simpa [← singleton_union] using ih

/-- Every finite subset `B ⊆ E` has `Metric.kuratowskiMeasure B = 0`. -/
theorem _root_.Set.Finite.kuratowskiMeasure_eq_zero {B : Set E} (hB : B.Finite) :
    kuratowskiMeasure B = 0 := by
  rw [kuratowskiMeasure_def, hB.eKuratowskiMeasure_eq_zero, ENNReal.toReal_zero]

/-- `Metric.eKuratowskiMeasure B = 0` if and only if `B` is totally bounded. -/
theorem eKuratowskiMeasure_eq_zero_iff {B : Set E} :
    eKuratowskiMeasure B = 0 ↔ TotallyBounded B := by
  refine ⟨fun h0 ↦ ?_, fun htb ↦ le_antisymm (eKuratowskiMeasure_le_iff.mpr fun r hr ↦
    ⟨_, hasDiamCover_diamCoveringNumber_of_totallyBounded htb
      (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr))⟩) zero_le⟩
  rcases B.eq_empty_or_nonempty with rfl | hB_ne; · exact totallyBounded_empty
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  rw [ENNReal.ofReal_eq_coe_nnreal (half_pos hε).le] at hpos
  rcases exists_hasDiamCover_of_eKuratowskiMeasure_lt (h0 ▸ hpos) with ⟨n, hn⟩
  rcases hasDiamCover_iff.mp hn with ⟨U, hU, hd⟩
  have hex : ∀ i : Fin n, ∃ c : E, U i ⊆ ball c ε := fun i ↦ by
    rcases (U i).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
    · exact ⟨hB_ne.some, by simp [hemp]⟩
    · exact ⟨x, fun y hy ↦ mem_ball.mpr
        ((dist_le_diam_of_mem (hd i).1 hy hx).trans_lt ((hd i).2.trans_lt (half_lt_self hε)))⟩
  choose c hc using hex
  exact ⟨range c, finite_range c, hU.trans (iUnion_subset fun i _ hy ↦
    mem_iUnion₂.mpr ⟨c i, mem_range_self i, hc i hy⟩)⟩

/-- For a bounded set `B ⊆ E`, `kuratowskiMeasure B = 0` if and only if `B` is totally bounded. -/
theorem kuratowskiMeasure_eq_zero_iff_of_isBounded {B : Set E} (hB : IsBounded B) :
    kuratowskiMeasure B = 0 ↔ TotallyBounded B := by
  rw [← eKuratowskiMeasure_eq_zero_iff, ← ofReal_kuratowskiMeasure hB, ENNReal.ofReal_eq_zero]
  exact (kuratowskiMeasure_nonneg B).ge_iff_eq'.symm
end MetricCalculus

section CompleteMetricCalculus
variable {E : Type*} [PseudoMetricSpace E] [CompleteSpace E]

/-- In a complete pseudometric space `E`, `eKuratowskiMeasure B = 0` if and only if `closure B` is
compact. -/
theorem eKuratowskiMeasure_eq_zero_iff_isCompact_closure {B : Set E} :
    eKuratowskiMeasure B = 0 ↔ IsCompact (closure B) := by
  rw [eKuratowskiMeasure_eq_zero_iff, isCompact_iff_totallyBounded_isComplete,
    totallyBounded_closure]
  exact ⟨fun h ↦ ⟨h, isClosed_closure.isComplete⟩, And.left⟩

/-- In a complete pseudometric space `E`, a bounded set `B` satisfies `kuratowskiMeasure B = 0` if
and only if `closure B` is compact. -/
theorem kuratowskiMeasure_eq_zero_iff_isCompact_closure_of_isBounded {B : Set E}
    (hB : IsBounded B) : kuratowskiMeasure B = 0 ↔ IsCompact (closure B) := by
  rw [kuratowskiMeasure_eq_zero_iff_of_isBounded hB, ← eKuratowskiMeasure_eq_zero_iff,
    eKuratowskiMeasure_eq_zero_iff_isCompact_closure]
end CompleteMetricCalculus

section LipschitzDistortion
variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- Lipschitz distortion of `Metric.eKuratowskiMeasure`: if `f : E → F` is `K`-Lipschitz, then
`eKuratowskiMeasure (f '' B) ≤ K * eKuratowskiMeasure B`. -/
theorem _root_.LipschitzWith.eKuratowskiMeasure_image_le {K : ℝ≥0} {f : E → F}
    (hf : LipschitzWith K f) (B : Set E) :
    eKuratowskiMeasure (f '' B) ≤ (K : ℝ≥0∞) * eKuratowskiMeasure B := by
  rcases eq_zero_or_pos K with rfl | hK_pos
  · simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero]
    have h0 : ∀ a ∈ f '' B, ∀ b ∈ f '' B, dist a b ≤ 0 := by
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩; simpa using hf.dist_le_mul x y
    simpa using eKuratowskiMeasure_le_of_hasDiamCover (r := 0) (hasDiamCover_iff.mpr
      ⟨fun _ : Fin 1 ↦ f '' B, fun _ hy ↦ mem_iUnion.mpr ⟨0, hy⟩,
        fun _ ↦ ⟨isBounded_iff.mpr ⟨0, h0⟩, diam_le_of_forall_dist_le le_rfl h0⟩⟩)
  · rcases eq_or_ne (eKuratowskiMeasure B) ⊤ with htop | hfin
    · simp [htop, ENNReal.coe_ne_zero.mpr hK_pos.ne']
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rcases exists_hasDiamCover_add_pos hfin (div_pos hε hK_pos) with ⟨r, hr_eq, n, hn⟩
      rcases hasDiamCover_iff.mp hn with ⟨U, hU, hd⟩
      have hcov : HasDiamCover (((K * r : ℝ≥0) : ℝ)) (f '' B) n := by
        refine hasDiamCover_iff.mpr ⟨fun i ↦ f '' U i, ?_, fun i ↦ ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          rcases mem_iUnion.mp (hU hx) with ⟨i, hxi⟩; exact mem_iUnion.mpr ⟨i, ⟨x, hxi, rfl⟩⟩
        · have hdist : ∀ a ∈ f '' U i, ∀ b ∈ f '' U i, dist a b ≤ (K : ℝ) * r := by
            rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
            exact (hf.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left
              ((dist_le_diam_of_mem (hd i).1 hx hy).trans (hd i).2) K.coe_nonneg)
          exact ⟨isBounded_iff.mpr ⟨(K : ℝ) * r, hdist⟩,
            diam_le_of_forall_dist_le (mul_nonneg K.coe_nonneg r.coe_nonneg) hdist⟩
      calc eKuratowskiMeasure (f '' B)
        _ ≤ ((K * r : ℝ≥0) : ℝ≥0∞) := eKuratowskiMeasure_le_of_hasDiamCover hcov
        _ = (K : ℝ≥0∞) * eKuratowskiMeasure B + ε := by
            rw [ENNReal.coe_mul, hr_eq, mul_add, ← ENNReal.coe_mul, mul_div_cancel₀ _ hK_pos.ne']

/-- Real Lipschitz distortion of `Metric.kuratowskiMeasure` on bounded sets `B ⊆ E`. -/
theorem _root_.LipschitzWith.kuratowskiMeasure_image_le {K : ℝ≥0} {f : E → F}
    (hf : LipschitzWith K f) {B : Set E} (hB : IsBounded B) :
    kuratowskiMeasure (f '' B) ≤ (K : ℝ) * kuratowskiMeasure B := by
  have hne := ENNReal.mul_ne_top (a := (K : ℝ≥0∞)) ENNReal.coe_ne_top
    (eKuratowskiMeasure_ne_top_of_isBounded hB)
  exact (ENNReal.toReal_mono hne (hf.eKuratowskiMeasure_image_le B)).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal, kuratowskiMeasure_def])
end LipschitzDistortion

section AlphaContractionOn
variable {E : Type*} [PseudoMetricSpace E]

/-- A map `T : E → E` is an α-contraction with factor `q : ℝ≥0` on `X ⊆ E` if `(q : ℝ) < 1`,
`T(X) ⊆ X`, `T` maps bounded subsets of `X` to bounded sets, and
`eKuratowskiMeasure (T '' B) ≤ q * eKuratowskiMeasure B` for every bounded `B ⊆ X`. -/
def IsAlphaContractionOn (q : ℝ≥0) (T : E → E) (X : Set E) : Prop :=
  (q : ℝ) < 1 ∧ MapsTo T X X ∧ (∀ B ⊆ X, IsBounded B → IsBounded (T '' B)) ∧
    ∀ B ⊆ X, IsBounded B → eKuratowskiMeasure (T '' B) ≤ (q : ℝ≥0∞) * eKuratowskiMeasure B

lemma isAlphaContractionOn_def (q : ℝ≥0) (T : E → E) (X : Set E) :
    IsAlphaContractionOn q T X =
      ((q : ℝ) < 1 ∧ MapsTo T X X ∧ (∀ B ⊆ X, IsBounded B → IsBounded (T '' B)) ∧
        ∀ B ⊆ X, IsBounded B →
          eKuratowskiMeasure (T '' B) ≤ (q : ℝ≥0∞) * eKuratowskiMeasure B) := rfl

@[simp, grind =]
lemma isAlphaContractionOn_iff {q : ℝ≥0} {T : E → E} {X : Set E} :
    IsAlphaContractionOn q T X ↔
      (q : ℝ) < 1 ∧ MapsTo T X X ∧ (∀ B ⊆ X, IsBounded B → IsBounded (T '' B)) ∧
        ∀ B ⊆ X, IsBounded B →
          eKuratowskiMeasure (T '' B) ≤ (q : ℝ≥0∞) * eKuratowskiMeasure B := Iff.rfl

/-- Every `q`-Lipschitz self-map of `X` with `(q : ℝ) < 1` is an α-contraction on `X`. -/
theorem _root_.LipschitzWith.isAlphaContractionOn {q : ℝ≥0} {T : E → E} {X : Set E}
    (hT : LipschitzWith q T) (hq : (q : ℝ) < 1) (hX : MapsTo T X X) :
    IsAlphaContractionOn q T X :=
  ⟨hq, hX, fun B _ hB ↦ eKuratowskiMeasure_lt_top_iff_isBounded.mp
      ((hT.eKuratowskiMeasure_image_le B).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (eKuratowskiMeasure_lt_top_iff_isBounded.mpr hB))),
    fun B _ _ ↦ hT.eKuratowskiMeasure_image_le B⟩

/-- Non-vacuity witness: on any nontrivial pseudometric space `E`, there exist `q : ℝ≥0` and
`T : E → E` satisfying `IsAlphaContractionOn q T univ`. -/
theorem exists_isAlphaContractionOn [Nontrivial E] :
    ∃ (q : ℝ≥0) (T : E → E), IsAlphaContractionOn q T univ := by
  rcases exists_pair_ne E with ⟨x₀, _, _⟩
  exact ⟨0, fun _ ↦ x₀, (LipschitzWith.const x₀).isAlphaContractionOn zero_lt_one (mapsTo_univ _ _)⟩

/-- Non-tautology witness: on any pseudometric space `E`, there exist `q : ℝ≥0` and
`T : E → E` with `MapsTo T univ univ` that fail `IsAlphaContractionOn q T univ`. -/
theorem exists_not_isAlphaContractionOn :
    ∃ (q : ℝ≥0) (T : E → E), MapsTo T univ univ ∧ ¬ IsAlphaContractionOn q T univ :=
  ⟨1, id, mapsTo_univ _ _, fun h ↦ lt_irrefl (1 : ℝ) h.1⟩
end AlphaContractionOn

section SeminormedAddCommGroup
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Minkowski subadditivity
`eKuratowskiMeasure (A + B) ≤ eKuratowskiMeasure A + eKuratowskiMeasure B` in any seminormed
additive commutative group. -/
theorem eKuratowskiMeasure_add_le (A B : Set E) :
    eKuratowskiMeasure (A + B) ≤ eKuratowskiMeasure A + eKuratowskiMeasure B := by
  rcases eq_or_ne (eKuratowskiMeasure A) ⊤ with hA | hA; · simp [hA]
  rcases eq_or_ne (eKuratowskiMeasure B) ⊤ with hB | hB; · simp [hB]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rcases exists_hasDiamCover_add_pos hA (half_pos hε) with ⟨rA, hrA_eq, m, hm⟩
  rcases exists_hasDiamCover_add_pos hB (half_pos hε) with ⟨rB, hrB_eq, n, hn⟩
  rcases hasDiamCover_iff.mp hm with ⟨U, hU, hdU⟩
  rcases hasDiamCover_iff.mp hn with ⟨V, hV, hdV⟩
  have hcov : HasDiamCover (((rA + rB : ℝ≥0) : ℝ)) (A + B) (m * n) := by
    refine hasDiamCover_iff.mpr
      ⟨fun p ↦ U (finProdFinEquiv.symm p).1 + V (finProdFinEquiv.symm p).2, ?_, fun p ↦ ?_⟩
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      rcases mem_iUnion.mp (hU ha) with ⟨i, hi⟩
      rcases mem_iUnion.mp (hV hb) with ⟨j, hj⟩
      exact mem_iUnion.mpr ⟨finProdFinEquiv (i, j), by simpa using Set.add_mem_add hi hj⟩
    · let ij := finProdFinEquiv.symm p
      have hdist : ∀ x ∈ U ij.1 + V ij.2, ∀ y ∈ U ij.1 + V ij.2, dist x y ≤ (rA + rB : ℝ≥0) := by
        rintro _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ _ ⟨u₂, hu₂, v₂, hv₂, rfl⟩; push_cast
        exact (dist_add_add_le u₁ v₁ u₂ v₂).trans
          (add_le_add ((dist_le_diam_of_mem (hdU ij.1).1 hu₁ hu₂).trans (hdU ij.1).2)
            ((dist_le_diam_of_mem (hdV ij.2).1 hv₁ hv₂).trans (hdV ij.2).2))
      exact ⟨isBounded_iff.mpr ⟨_, hdist⟩, diam_le_of_forall_dist_le (NNReal.coe_nonneg _) hdist⟩
  calc eKuratowskiMeasure (A + B)
    _ ≤ ((rA + rB : ℝ≥0) : ℝ≥0∞) := eKuratowskiMeasure_le_of_hasDiamCover hcov
    _ = eKuratowskiMeasure A + eKuratowskiMeasure B + ε := by
        rw [ENNReal.coe_add, hrA_eq, hrB_eq, add_add_add_comm, ← ENNReal.coe_add, add_halves]

/-- Real Minkowski subadditivity of `Metric.kuratowskiMeasure` on bounded sets `A, B ⊆ E`. -/
theorem kuratowskiMeasure_add_le {A B : Set E} (hA : IsBounded A) (hB : IsBounded B) :
    kuratowskiMeasure (A + B) ≤ kuratowskiMeasure A + kuratowskiMeasure B :=
  ENNReal.toReal_le_add (eKuratowskiMeasure_add_le A B)
    (eKuratowskiMeasure_ne_top_of_isBounded hA) (eKuratowskiMeasure_ne_top_of_isBounded hB)

/-- Translation invariance `eKuratowskiMeasure (v +ᵥ B) = eKuratowskiMeasure B`. -/
@[simp, grind =]
theorem eKuratowskiMeasure_vadd (v : E) (B : Set E) :
    eKuratowskiMeasure (v +ᵥ B) = eKuratowskiMeasure B := by
  have hle : ∀ w : E, ∀ S : Set E, eKuratowskiMeasure (w +ᵥ S) ≤ eKuratowskiMeasure S :=
    fun w S ↦ by
      have hlip : LipschitzWith 1 (fun x : E ↦ w +ᵥ x) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_add_left]
      rw [← Set.image_vadd]; simpa using hlip.eKuratowskiMeasure_image_le S
  exact le_antisymm (hle v B) (by simpa [neg_vadd_vadd] using hle (-v) (v +ᵥ B))

/-- Real translation invariance `kuratowskiMeasure (v +ᵥ B) = kuratowskiMeasure B`. -/
@[simp, grind =]
theorem kuratowskiMeasure_vadd (v : E) (B : Set E) :
    kuratowskiMeasure (v +ᵥ B) = kuratowskiMeasure B := by simp [kuratowskiMeasure_def]
end SeminormedAddCommGroup

section SeminormedSpace
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar homogeneity `eKuratowskiMeasure (c • B) = ENNReal.ofReal |c| * eKuratowskiMeasure B`
for every `c : ℝ` and `B ⊆ E`. -/
theorem eKuratowskiMeasure_smul (c : ℝ) (B : Set E) :
    eKuratowskiMeasure (c • B) = ENNReal.ofReal |c| * eKuratowskiMeasure B := by
  have hlip : ∀ s : ℝ, ∀ S : Set E,
      eKuratowskiMeasure (s • S) ≤ ENNReal.ofReal |s| * eKuratowskiMeasure S := fun s S ↦ by
    have hs_lip : LipschitzWith |s|.toNNReal (fun x : E ↦ s • x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.coe_toNNReal _ (abs_nonneg s), dist_eq_norm, dist_eq_norm, ← smul_sub,
          norm_smul, Real.norm_eq_abs]
    rw [← Set.image_smul]; exact hs_lip.eKuratowskiMeasure_image_le S
  refine le_antisymm (hlip c B) ?_
  rcases eq_or_ne c 0 with rfl | hc; · simp
  calc ENNReal.ofReal |c| * eKuratowskiMeasure B
    _ = ENNReal.ofReal |c| * eKuratowskiMeasure (c⁻¹ • (c • B)) := by rw [inv_smul_smul₀ hc B]
    _ ≤ ENNReal.ofReal |c| * (ENNReal.ofReal |c⁻¹| * eKuratowskiMeasure (c • B)) :=
        mul_le_mul_of_nonneg_left (hlip c⁻¹ (c • B)) zero_le
    _ = eKuratowskiMeasure (c • B) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg c), abs_inv,
          mul_inv_cancel₀ (abs_pos.mpr hc).ne', ENNReal.ofReal_one, one_mul]

/-- Real scalar homogeneity `kuratowskiMeasure (c • B) = |c| * kuratowskiMeasure B`. -/
theorem kuratowskiMeasure_smul (c : ℝ) (B : Set E) :
    kuratowskiMeasure (c • B) = |c| * kuratowskiMeasure B := by
  rw [kuratowskiMeasure_def, eKuratowskiMeasure_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), ← kuratowskiMeasure_def]

private lemma eKuratowskiMeasure_convexJoin_le (A B : Set E) :
    eKuratowskiMeasure (convexJoin ℝ A B) ≤ max (eKuratowskiMeasure A) (eKuratowskiMeasure B) := by
  rcases A.eq_empty_or_nonempty with rfl | _; · simp
  rcases B.eq_empty_or_nonempty with rfl | _; · simp
  by_cases hA_bdd : IsBounded A
  · by_cases hB_bdd : IsBounded B
    · rcases (hA_bdd.union hB_bdd).subset_closedBall 0 with ⟨R, hR⟩
      let M : ℝ := max R 1
      have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right R 1)
      have hnorm : ∀ z ∈ A ∪ B, ‖z‖ ≤ M := fun z hz ↦
        (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left R 1)
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let denom : ℝ≥0 := ⟨4 * M, (mul_pos four_pos hM_pos).le⟩
      have hden_pos : 0 < denom := NNReal.coe_pos.mp (mul_pos four_pos hM_pos)
      let δ : ℝ≥0 := ε / denom
      rcases exists_finite_isCover_of_totallyBounded (div_pos hε hden_pos).ne'
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)).totallyBounded with ⟨T, hT_sub, hTf, hT_cov⟩
      have : Finite T := hTf
      let W : T → Set E := fun t ↦
        (t.1 • A + (1 - t.1) • B) + closedBall (0 : E) (2 * M * (δ : ℝ))
      have hcov : convexJoin ℝ A B ⊆ ⋃ t, W t := fun x hx ↦ by
        rcases mem_convexJoin.mp hx with ⟨a, ha, b, hb, u, v, hu, _, huv, rfl⟩
        have hv_eq : v = 1 - u := by linarith
        subst hv_eq
        rcases mem_iUnion₂.mp (hT_cov.subset_iUnion_closedBall ⟨hu, by linarith⟩) with ⟨t, htT, hut⟩
        refine mem_iUnion.mpr ⟨⟨t, htT⟩, ?_⟩
        rw [show u • a + (1 - u) • b = (t • a + (1 - t) • b) + (u - t) • (a - b) by module]
        refine Set.add_mem_add
          (Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb)) ?_
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
        have hut_le : |u - t| ≤ (δ : ℝ) := by simpa [Real.dist_eq, δ] using mem_closedBall.mp hut
        have haM := hnorm a (subset_union_left ha); have hbM := hnorm b (subset_union_right hb)
        have hab_norm : ‖a - b‖ ≤ 2 * M := (norm_sub_le a b).trans (by linarith)
        exact (mul_le_mul hut_le hab_norm (norm_nonneg _) δ.coe_nonneg).trans_eq (mul_comm _ _)
      refine (eKuratowskiMeasure_mono hcov).trans
        ((eKuratowskiMeasure_iUnion_le W).trans (iSup_le fun t ↦ ?_))
      rcases hT_sub t.2 with ⟨ht0, ht1⟩
      have ht1' : 0 ≤ 1 - t.1 := sub_nonneg.mpr ht1
      let μ := max (eKuratowskiMeasure A) (eKuratowskiMeasure B)
      calc eKuratowskiMeasure (W t)
        _ ≤ (eKuratowskiMeasure (t.1 • A) + eKuratowskiMeasure ((1 - t.1) • B)) +
              ENNReal.ofReal (4 * M * (δ : ℝ)) :=
            (eKuratowskiMeasure_add_le _ _).trans (add_le_add (eKuratowskiMeasure_add_le _ _)
              ((eKuratowskiMeasure_le_ofReal_diam isBounded_closedBall).trans
                (ENNReal.ofReal_le_ofReal ((diam_closedBall (by positivity)).trans_eq (by ring)))))
        _ ≤ (ENNReal.ofReal t.1 * μ + ENNReal.ofReal (1 - t.1) * μ) + (ε : ℝ≥0∞) := by
            rw [eKuratowskiMeasure_smul, eKuratowskiMeasure_smul, abs_of_nonneg ht0,
              abs_of_nonneg ht1']
            refine add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)) ?_
            have h4Mδ : 4 * M * (δ : ℝ) = (ε : ℝ) := by
              change (denom : ℝ) * ((ε / denom : ℝ≥0) : ℝ) = (ε : ℝ)
              exact_mod_cast mul_div_cancel₀ ε hden_pos.ne'
            rw [h4Mδ, ENNReal.ofReal_coe_nnreal]
        _ = μ + ε := by
            rw [← add_mul, ← ENNReal.ofReal_add ht0 ht1', add_sub_cancel, ENNReal.ofReal_one,
              one_mul]
    · have htop := not_lt_top_iff.mp (mt eKuratowskiMeasure_lt_top_iff_isBounded.mp hB_bdd)
      exact le_top.trans (htop ▸ le_max_right _ _)
  · have htop := not_lt_top_iff.mp (mt eKuratowskiMeasure_lt_top_iff_isBounded.mp hA_bdd)
    exact le_top.trans (htop ▸ le_max_left _ _)

private lemma eKuratowskiMeasure_convexHull_iUnion_le :
    ∀ (n : ℕ) (U : Fin n → Set E),
      eKuratowskiMeasure (convexHull ℝ (⋃ i, U i)) ≤ ⨆ i, eKuratowskiMeasure (convexHull ℝ (U i))
  | 0, _ => by simp
  | n + 1, U => by
      rw [show (⋃ i, U i) = U 0 ∪ ⋃ j : Fin n, U j.succ by ext x; simp [Fin.exists_fin_succ]]
      set B : Set E := ⋃ j : Fin n, U j.succ
      have hB_le : eKuratowskiMeasure (convexHull ℝ B) ≤
          ⨆ i, eKuratowskiMeasure (convexHull ℝ (U i)) :=
        (eKuratowskiMeasure_convexHull_iUnion_le n (fun j ↦ U j.succ)).trans
          (iSup_le fun j ↦ le_iSup (fun i ↦ eKuratowskiMeasure (convexHull ℝ (U i))) j.succ)
      rcases (U 0).eq_empty_or_nonempty with h0 | h0_ne
      · simpa [h0] using hB_le
      · rcases B.eq_empty_or_nonempty with hB0 | hB_ne
        · rw [hB0, union_empty]; exact le_iSup (fun i ↦ eKuratowskiMeasure (convexHull ℝ (U i))) 0
        · rw [convexHull_union h0_ne hB_ne]
          exact (eKuratowskiMeasure_convexJoin_le _ _).trans
            (max_le (le_iSup (fun i ↦ eKuratowskiMeasure (convexHull ℝ (U i))) 0) hB_le)

/-- **Darbo's convex-hull theorem** (extended version): taking the convex hull over `ℝ` in any
seminormed space preserves `Metric.eKuratowskiMeasure`. -/
@[simp, grind =]
theorem eKuratowskiMeasure_convexHull (B : Set E) :
    eKuratowskiMeasure (convexHull ℝ B) = eKuratowskiMeasure B := by
  refine le_antisymm (le_iInf₂ fun r ⟨n, hn⟩ ↦ ?_)
    (eKuratowskiMeasure_mono (subset_convexHull ℝ B))
  rcases hasDiamCover_iff.mp hn with ⟨U, hU, hdU⟩
  refine (eKuratowskiMeasure_mono (convexHull_mono hU)).trans
    ((eKuratowskiMeasure_convexHull_iUnion_le n U).trans (iSup_le fun i ↦ ?_))
  exact eKuratowskiMeasure_le_of_hasDiamCover (hasDiamCover_iff.mpr
    ⟨fun _ : Fin 1 ↦ convexHull ℝ (U i), fun _ hx ↦ mem_iUnion.mpr ⟨0, hx⟩,
      fun _ ↦ ⟨isBounded_convexHull.mpr (hdU i).1, (convexHull_diam (U i)).trans_le (hdU i).2⟩⟩)

/-- **Darbo's convex-hull theorem** (real version): taking the convex hull over `ℝ` in any
seminormed space preserves `Metric.kuratowskiMeasure`. -/
@[simp, grind =]
theorem kuratowskiMeasure_convexHull (B : Set E) :
    kuratowskiMeasure (convexHull ℝ B) = kuratowskiMeasure B := by simp [kuratowskiMeasure_def]
end SeminormedSpace

section RieszAndLpTop
private lemma le_eKuratowskiMeasure_of_forall_exists_pairwise_dist {E : Type*}
    [PseudoMetricSpace E] {B : Set E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ m : ℕ, ∃ s : Fin m → E, (∀ j, s j ∈ B) ∧
      Pairwise fun j₁ j₂ ↦ δ ≤ dist (s j₁) (s j₂)) :
    ENNReal.ofReal δ ≤ eKuratowskiMeasure B := by
  refine le_iInf₂ fun r ⟨n, hn⟩ ↦ ?_
  rcases hasDiamCover_iff.mp hn with ⟨U, hU, hdU⟩
  rcases hsep (n + 1) with ⟨s, hsB, hs_sep⟩
  choose g hg using fun j ↦ mem_iUnion.mp (hU (hsB j))
  obtain ⟨j₁, j₂, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hle : δ ≤ (r : ℝ) := (hs_sep hne).trans
    ((dist_le_diam_of_mem (hdU (g j₁)).1 (hg j₁) (hgeq ▸ hg j₂)).trans (hdU (g j₁)).2)
  simpa [ENNReal.ofReal_eq_coe_nnreal hδ] using ENNReal.ofReal_le_ofReal hle

section InfiniteDimensionalNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_pairwise_riesz_unit_sphere (hE : ¬ FiniteDimensional ℝ E)
    {θ : ℝ} (hθ : θ < 1) :
    ∀ n : ℕ, ∃ s : Fin n → E, (∀ i, ‖s i‖ = 1) ∧ Pairwise fun i j ↦ θ ≤ ‖s i - s j‖
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1 => by
      rcases exists_pairwise_riesz_unit_sphere hE hθ n with ⟨s, hs_norm, hs_sep⟩
      let F : Subspace ℝ E := Submodule.span ℝ (range s)
      have hF_fd : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (finite_range s)
      have hF_prop : ∃ x : E, x ∉ F := by
        by_contra! hall
        rw [Submodule.eq_top_iff'.mpr hall] at hF_fd
        exact hE (LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℝ) (M := E)))
      rcases riesz_lemma_of_lt_one (𝕜 := ℝ) F.isClosed_of_finiteDimensional hF_prop hθ with
        ⟨v, _, hv_norm, hv_dist⟩
      refine ⟨Fin.cons v s, Fin.cons hv_norm hs_norm, fun i j hij ↦ ?_⟩
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' => simpa using hv_dist (s j') (Submodule.subset_span (mem_range_self j'))
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          simpa [norm_sub_rev] using hv_dist (s i') (Submodule.subset_span (mem_range_self i'))
        | succ _ => simpa using hs_sep (fun heq ↦ hij (congr_arg Fin.succ heq))

/-- **Riesz's infinite-dimensional closed-ball lower bound**: on any real normed space `E` that is
not finite-dimensional over `ℝ`, every radius `r ≥ 0` satisfies
`r ≤ kuratowskiMeasure (closedBall 0 r)`. -/
theorem le_kuratowskiMeasure_closedBall (hE : ¬ FiniteDimensional ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ kuratowskiMeasure (Metric.closedBall (0 : E) r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos; · exact kuratowskiMeasure_nonneg _
  have h_smul : r • Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : E) r := by
    ext x; simp only [Set.mem_smul_set, mem_closedBall_zero_iff]
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; exact mul_le_of_le_one_right hr_pos.le hy,
      fun hx ↦ ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr_pos.ne' x⟩⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact (inv_mul_le_iff₀ hr_pos).mpr (by simpa using hx)
  have h_unit : 1 ≤ kuratowskiMeasure (Metric.closedBall (0 : E) 1) := by
    by_contra! hlt
    set θ : ℝ := (kuratowskiMeasure (Metric.closedBall (0 : E) 1) + 1) / 2 with hθ_def
    have hα_nn := kuratowskiMeasure_nonneg (Metric.closedBall (0 : E) 1)
    have hθ0 : 0 < θ := by linarith [hθ_def]
    have hθ1 : θ < 1 := by linarith [hθ_def]
    have hle_ext : ENNReal.ofReal θ ≤ eKuratowskiMeasure (Metric.closedBall (0 : E) 1) := by
      refine le_eKuratowskiMeasure_of_forall_exists_pairwise_dist hθ0.le fun m ↦ ?_
      rcases exists_pairwise_riesz_unit_sphere hE hθ1 m with ⟨s, hs1, hsep⟩
      exact ⟨s, fun j ↦ by simp [hs1 j], fun _ _ hij ↦ by simpa [dist_eq_norm] using hsep hij⟩
    have hle_real : θ ≤ kuratowskiMeasure (Metric.closedBall (0 : E) 1) :=
      (ENNReal.toReal_ofReal hθ0.le).symm.trans_le
        (ENNReal.toReal_mono (eKuratowskiMeasure_ne_top_of_isBounded isBounded_closedBall) hle_ext)
    linarith [hθ_def]
  rw [← h_smul, kuratowskiMeasure_smul, abs_of_pos hr_pos]; nlinarith

/-- On any infinite-dimensional real normed space `E`, every closed ball `closedBall 0 r` (`r > 0`)
has strictly positive Kuratowski measure of noncompactness. -/
theorem kuratowskiMeasure_closedBall_pos (hE : ¬ FiniteDimensional ℝ E) {r : ℝ} (hr : 0 < r) :
    0 < kuratowskiMeasure (Metric.closedBall (0 : E) r) :=
  hr.trans_le (le_kuratowskiMeasure_closedBall hE hr.le)
end InfiniteDimensionalNormedSpace

/-- Exact extended Kuratowski measure `eKuratowskiMeasure (closedBall 0 r) = ENNReal.ofReal (2 * r)`
in `ℓ^∞(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) ⊤`) for all `r ≥ 0`. -/
theorem eKuratowskiMeasure_closedBall_lp_top {r : ℝ} (hr : 0 ≤ r) :
    eKuratowskiMeasure (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) r) =
      ENNReal.ofReal (2 * r) := by
  refine le_antisymm ((eKuratowskiMeasure_le_ofReal_diam isBounded_closedBall).trans
    (ENNReal.ofReal_le_ofReal (diam_closedBall hr)))
    (le_eKuratowskiMeasure_of_forall_exists_pairwise_dist (by positivity) fun m ↦ ?_)
  let f : ℕ → ℕ → ℝ := fun k n ↦ if n < k then r else -r
  have hf_mem : ∀ k, Memℓp (f k) ⊤ := fun k ↦ memℓp_infty ⟨r, by
    rintro _ ⟨n, rfl⟩; dsimp [f]; split_ifs <;> simp [abs_of_nonneg hr]⟩
  let v : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤ := fun k ↦ ⟨f k, hf_mem k⟩
  have hv_ball : ∀ k, v k ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) r := fun k ↦
    mem_closedBall_zero_iff.mpr (lp.norm_le_of_forall_le hr fun n ↦ by
      change ‖f k n‖ ≤ r; dsimp [f]; split_ifs <;> simp [abs_of_nonneg hr])
  have hv_lt : ∀ ⦃j k : ℕ⦄, j < k → 2 * r ≤ dist (v j) (v k) := fun j k hjk ↦ by
    rw [dist_eq_norm]
    have hcoord : ‖(v j - v k : lp (fun _ : ℕ ↦ ℝ) ⊤) j‖ = 2 * r := by
      change |f j j - f k j| = 2 * r
      have hsub : f j j - f k j = -(2 * r) := by dsimp [f]; simp [hjk]; ring
      rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg zero_le_two hr)]
    exact hcoord ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero (v j - v k) j
  refine ⟨fun j : Fin m ↦ v j.1, fun j ↦ hv_ball j.1, fun j₁ j₂ hne ↦ ?_⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hv_lt hlt
  · exact dist_comm (v j₁.1) (v j₂.1) ▸ hv_lt hgt

/-- Exact real Kuratowski measure `kuratowskiMeasure (closedBall 0 r) = 2 * r` in `ℓ^∞(ℕ, ℝ)`
(`lp (fun _ : ℕ ↦ ℝ) ⊤`) for all `r ≥ 0`. -/
theorem kuratowskiMeasure_closedBall_lp_top {r : ℝ} (hr : 0 ≤ r) :
    kuratowskiMeasure (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) r) = 2 * r := by
  rw [kuratowskiMeasure_def, eKuratowskiMeasure_closedBall_lp_top hr,
    ENNReal.toReal_ofReal (by positivity)]

/-- Infinite-dimensional separation witness on `ℓ^∞(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) ⊤`): for every
factor `q : ℝ≥0` (including `q < 1`), the identity map is not an α-contraction on `univ`. -/
theorem not_isAlphaContractionOn_id_lp_top (q : ℝ≥0) :
    ¬ IsAlphaContractionOn q (id : lp (fun _ : ℕ ↦ ℝ) ⊤ → lp (fun _ : ℕ ↦ ℝ) ⊤) univ := by
  rintro ⟨hq, _, _, hcontr⟩
  have hle_ext := hcontr (Metric.closedBall 0 1) (subset_univ _) isBounded_closedBall
  rw [image_id, eKuratowskiMeasure_closedBall_lp_top zero_le_one] at hle_ext
  have h2 : ENNReal.ofReal (2 * (1 : ℝ)) = 2 := by norm_num
  rw [h2] at hle_ext
  have hne : (q : ℝ≥0∞) * 2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (by norm_num)
  have hle_real : (2 : ℝ) ≤ (q : ℝ) * 2 := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hne hle_ext
  linarith
end RieszAndLpTop

section NestedIntersection
variable {E : Type*} [PseudoMetricSpace E] [CompleteSpace E]

private lemma exists_subseq_tendsto_iInter_of_tendsto_eKuratowskiMeasure_zero
    {F : ℕ → Set E} (hanti : Antitone F) (hcl : ∀ n, IsClosed (F n))
    (hlim : Tendsto (fun n ↦ eKuratowskiMeasure (F n)) atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {z : ℕ → E} (hz : ∀ m, z m ∈ F (ψ m)) :
    ∃ y ∈ ⋂ k, F k, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 y) := by
  have hT_le : ∀ N : ℕ, eKuratowskiMeasure (range z) ≤ eKuratowskiMeasure (F (ψ N)) := fun N ↦ by
    have hdecomp : range z = z '' {m | m < N} ∪ z '' {m | N ≤ m} := by
      ext w; simp only [mem_range, mem_union, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨m, hm⟩ ↦ (lt_or_ge m N).imp (fun h ↦ ⟨m, h, hm⟩) (fun h ↦ ⟨m, h, hm⟩),
        by rintro (⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) <;> exact ⟨m, rfl⟩⟩
    have hfin : (z '' {m | m < N}).Finite := (Set.finite_lt_nat N).image z
    have htail : z '' {m | N ≤ m} ⊆ F (ψ N) := by
      rintro _ ⟨m, hm, rfl⟩; exact hanti (hψ.monotone hm) (hz m)
    rw [hdecomp, eKuratowskiMeasure_union, hfin.eKuratowskiMeasure_eq_zero, zero_max]
    exact eKuratowskiMeasure_mono htail
  have hT_zero : eKuratowskiMeasure (range z) = 0 :=
    le_antisymm (ge_of_tendsto' (hlim.comp hψ.tendsto_atTop) hT_le) zero_le
  rcases (eKuratowskiMeasure_eq_zero_iff_isCompact_closure.mp hT_zero).tendsto_subseq
    (fun m ↦ subset_closure (mem_range_self m)) with ⟨y, _, φ, hφ_mono, hφ_lim⟩
  refine ⟨y, mem_iInter.mpr fun k ↦ ?_, φ, hφ_mono, hφ_lim⟩
  exact (hcl k).mem_of_tendsto hφ_lim (eventually_atTop.mpr ⟨k, fun j hj ↦
    hanti (hj.trans ((hφ_mono.id_le j).trans (hψ.id_le (φ j)))) (hz (φ j))⟩)

/-- In a complete pseudometric space, the intersection `⋂ n, F n` of closed sets with
`eKuratowskiMeasure (F n) → 0` is compact. -/
theorem isCompact_iInter_of_tendsto_eKuratowskiMeasure_zero {F : ℕ → Set E}
    (hcl : ∀ n, IsClosed (F n))
    (hlim : Tendsto (fun n ↦ eKuratowskiMeasure (F n)) atTop (𝓝 0)) :
    IsCompact (⋂ n, F n) := by
  have hzero : eKuratowskiMeasure (⋂ n, F n) = 0 :=
    le_antisymm (ge_of_tendsto' hlim fun n ↦ eKuratowskiMeasure_mono (iInter_subset F n)) zero_le
  simpa [(isClosed_iInter hcl).closure_eq] using
    eKuratowskiMeasure_eq_zero_iff_isCompact_closure.mp hzero

/-- In a complete pseudometric space, any antitone sequence of nonempty closed sets with
`eKuratowskiMeasure (F n) → 0` has nonempty intersection `(⋂ n, F n).Nonempty`. -/
theorem nonempty_iInter_of_tendsto_eKuratowskiMeasure_zero {F : ℕ → Set E}
    (hanti : Antitone F) (hne : ∀ n, (F n).Nonempty) (hcl : ∀ n, IsClosed (F n))
    (hlim : Tendsto (fun n ↦ eKuratowskiMeasure (F n)) atTop (𝓝 0)) :
    (⋂ n, F n).Nonempty := by
  choose z hz using hne
  rcases exists_subseq_tendsto_iInter_of_tendsto_eKuratowskiMeasure_zero
    hanti hcl hlim strictMono_id hz with ⟨y, hy, _⟩
  exact ⟨y, hy⟩

/-- In a complete pseudometric space, any antitone sequence of closed sets with
`eKuratowskiMeasure (F n) → 0` converges to `⋂ k, F k` in `Metric.hausdorffESemidist`. -/
theorem tendsto_hausdorffESemidist_iInter_of_tendsto_eKuratowskiMeasure_zero {F : ℕ → Set E}
    (hanti : Antitone F) (hcl : ∀ n, IsClosed (F n))
    (hlim : Tendsto (fun n ↦ eKuratowskiMeasure (F n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ hausdorffESemidist (F n) (⋂ k, F k)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε; by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ε < hausdorffESemidist (F n) (⋂ k, F k) := by
    simpa only [Filter.not_eventually, not_le] using hnot
  rcases extraction_of_frequently_atTop hfreq with ⟨ψ, hψ_mono, hψ_gt⟩
  choose z hz_mem hz_gt using fun m ↦ lt_hausdorffESemidist_iff.mp (hψ_gt m)
  rcases exists_subseq_tendsto_iInter_of_tendsto_eKuratowskiMeasure_zero
    hanti hcl hlim hψ_mono hz_mem with ⟨y, hyK, φ, _, hφ_lim⟩
  have hedist_lim : Tendsto (fun j ↦ edist (z (φ j)) y) atTop (𝓝 0) := by
    have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
    exact (h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_iff_dist_tendsto_zero.mp hφ_lim)).congr fun j ↦ (edist_dist (z (φ j)) y).symm
  rcases eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hedist_lim) (ε / 2)
    (ENNReal.half_pos hε.ne')) with ⟨j, hj⟩
  have hle : infEDist (z (φ j)) (⋂ k, F k) ≤ ε / 2 :=
    (infEDist_le_edist_of_mem hyK).trans (hj j le_rfl)
  have hlt_eps : ε / 2 < ε := ENNReal.half_lt_self hε.ne'
    (fun htop ↦ not_lt_of_ge le_top (htop ▸ hz_gt (φ j)))
  exact not_lt_of_ge (hle.trans hlt_eps.le) (hz_gt (φ j))

/-- **Kuratowski's nested intersection theorem**: in a complete pseudometric space `E`, if
`F : ℕ → Set E` is an antitone sequence of nonempty closed sets satisfying
`eKuratowskiMeasure (F n) → 0`, then `⋂ n, F n` is nonempty and compact and
`hausdorffESemidist (F n) (⋂ k, F k) → 0` as `n → ∞`. -/
theorem kuratowski_nested_iInter {F : ℕ → Set E} (hanti : Antitone F)
    (hne : ∀ n, (F n).Nonempty) (hcl : ∀ n, IsClosed (F n))
    (hlim : Tendsto (fun n ↦ eKuratowskiMeasure (F n)) atTop (𝓝 0)) :
    (⋂ n, F n).Nonempty ∧ IsCompact (⋂ n, F n) ∧
      Tendsto (fun n ↦ hausdorffESemidist (F n) (⋂ k, F k)) atTop (𝓝 0) :=
  ⟨nonempty_iInter_of_tendsto_eKuratowskiMeasure_zero hanti hne hcl hlim,
    isCompact_iInter_of_tendsto_eKuratowskiMeasure_zero hcl hlim,
    tendsto_hausdorffESemidist_iInter_of_tendsto_eKuratowskiMeasure_zero hanti hcl hlim⟩
end NestedIntersection
end Metric

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

open Set Filter Topology Bornology Metric
open scoped NNReal ENNReal Pointwise

section Defs
variable {E : Type*} [PseudoMetricSpace E]

/-- A one-parameter dynamical family `S : ℝ → E → E` on a pseudometric space `E` is
α-contractive if there exist a step `t₀ > 0` and a contraction factor `q : ℝ≥0` with `(q : ℝ) < 1`
such that `eKuratowskiMeasure (S t₀ '' D) ≤ q * eKuratowskiMeasure D` for every bounded
forward-invariant set `D ⊆ E`. -/
def IsAlphaContractive (S : ℝ → E → E) : Prop :=
  ∃ t₀ > 0, ∃ q : ℝ≥0, (q : ℝ) < 1 ∧
    ∀ D : Set E, IsBounded D → IsForwardInvariant S D →
      Metric.eKuratowskiMeasure (S t₀ '' D) ≤ (q : ℝ≥0∞) * Metric.eKuratowskiMeasure D

lemma isAlphaContractive_def (S : ℝ → E → E) :
    IsAlphaContractive S =
      (∃ t₀ > 0, ∃ q : ℝ≥0, (q : ℝ) < 1 ∧
        ∀ D : Set E, IsBounded D → IsForwardInvariant S D →
          Metric.eKuratowskiMeasure (S t₀ '' D) ≤ (q : ℝ≥0∞) * Metric.eKuratowskiMeasure D) := rfl

@[simp, grind =]
lemma isAlphaContractive_iff {S : ℝ → E → E} :
    IsAlphaContractive S ↔
      ∃ t₀ > 0, ∃ q : ℝ≥0, (q : ℝ) < 1 ∧
        ∀ D : Set E, IsBounded D → IsForwardInvariant S D →
          Metric.eKuratowskiMeasure (S t₀ '' D) ≤ (q : ℝ≥0∞) * Metric.eKuratowskiMeasure D :=
  Iff.rfl
end Defs

section CompactPlusContraction
variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Compact-plus-contraction criterion**: if at some positive time `t₀ > 0`, `S t₀ x = K x + U x`
where `K` maps bounded sets to totally bounded sets and `U` is `q`-Lipschitz with `(q : ℝ) < 1`,
then `S` is α-contractive. -/
theorem isAlphaContractive_of_compact_add_lipschitz {S : ℝ → E → E} {K U : E → E} {t₀ : ℝ}
    {q : ℝ≥0} (ht₀ : 0 < t₀) (hq : (q : ℝ) < 1) (hdecomp : ∀ x, S t₀ x = K x + U x)
    (hK : ∀ B : Set E, IsBounded B → TotallyBounded (K '' B)) (hU : LipschitzWith q U) :
    IsAlphaContractive S := by
  refine ⟨t₀, ht₀, q, hq, fun D hD _ ↦ ?_⟩
  have hsub : S t₀ '' D ⊆ K '' D + U '' D := by
    rintro _ ⟨x, hx, rfl⟩
    exact hdecomp x ▸ Set.add_mem_add (mem_image_of_mem K hx) (mem_image_of_mem U hx)
  calc eKuratowskiMeasure (S t₀ '' D)
    _ ≤ eKuratowskiMeasure (K '' D) + eKuratowskiMeasure (U '' D) :=
        (eKuratowskiMeasure_mono hsub).trans (eKuratowskiMeasure_add_le _ _)
    _ ≤ (q : ℝ≥0∞) * eKuratowskiMeasure D := by
        rw [eKuratowskiMeasure_eq_zero_iff.mpr (hK D hD), zero_add]
        exact hU.eKuratowskiMeasure_image_le D
end CompactPlusContraction

section HaleAsymptoticSmoothness
/-- **Hale's asymptotic smoothness theorem**: on a complete pseudometric space `E`, every
α-contractive family `S : ℝ → E → E` satisfying the monoid laws `S 0 x = x` and
`S (t + s) x = S t (S s x)` (`t, s ≥ 0`) is asymptotically smooth. -/
theorem IsAlphaContractive.isAsymptoticallySmooth {E : Type*} [PseudoMetricSpace E]
    [CompleteSpace E] {S : ℝ → E → E} (hα : IsAlphaContractive S) (h0 : ∀ x, S 0 x = x)
    (hadd : ∀ ⦃t s⦄, 0 ≤ t → 0 ≤ s → ∀ x, S (t + s) x = S t (S s x)) :
    IsAsymptoticallySmooth S := by
  rcases hα with ⟨t₀, ht₀, q, hq, hcontr⟩
  rw [isAsymptoticallySmooth_iff]; intro D hD_bdd hD_inv
  let DSeq : ℕ → Set E := fun n ↦ S ((n : ℝ) * t₀) '' D
  let F : ℕ → Set E := fun n ↦ closure (DSeq n)
  have hDSeq_zero : DSeq 0 = D := by ext y; simp [DSeq, h0]
  have hDSeq_succ : ∀ n, DSeq (n + 1) = S t₀ '' DSeq n := fun n ↦ by
    dsimp only [DSeq]
    rw [Nat.cast_add, Nat.cast_one, add_one_mul, add_comm,
      Metric.semigroup_image_add_eq hadd D ht₀.le (mul_nonneg (Nat.cast_nonneg n) ht₀.le)]
  have hDSeq_props : ∀ n, DSeq n ⊆ D ∧ IsForwardInvariant S (DSeq n) ∧
      eKuratowskiMeasure (DSeq n) ≤ ((q : ℝ≥0∞) ^ n) * eKuratowskiMeasure D := fun n ↦ by
    induction n with
    | zero => exact ⟨hDSeq_zero.subset, hDSeq_zero.symm ▸ hD_inv, by simp [hDSeq_zero]⟩
    | succ n ih =>
      rcases ih with ⟨hsub, hinv, hmeas⟩; rw [hDSeq_succ n]
      refine ⟨(isForwardInvariant_iff_image_subset.mp hinv ht₀.le).trans hsub, ?_, ?_⟩
      · rw [isForwardInvariant_iff_image_subset]; intro s hs
        rw [← Metric.semigroup_image_add_eq hadd (DSeq n) hs ht₀.le, add_comm,
          Metric.semigroup_image_add_eq hadd (DSeq n) ht₀.le hs]
        exact image_mono (isForwardInvariant_iff_image_subset.mp hinv hs)
      · calc eKuratowskiMeasure (S t₀ '' DSeq n)
          _ ≤ (q : ℝ≥0∞) * eKuratowskiMeasure (DSeq n) := hcontr (DSeq n) (hD_bdd.subset hsub) hinv
          _ ≤ (q : ℝ≥0∞) * ((q : ℝ≥0∞) ^ n * eKuratowskiMeasure D) :=
              mul_le_mul_of_nonneg_left hmeas zero_le
          _ = (q : ℝ≥0∞) ^ (n + 1) * eKuratowskiMeasure D := by rw [pow_succ', mul_assoc]
  have hanti : Antitone F := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [F]; rw [hDSeq_succ n]
    exact closure_mono (isForwardInvariant_iff_image_subset.mp (hDSeq_props n).2.1 ht₀.le)
  have hF_lim : Tendsto (fun n ↦ eKuratowskiMeasure (F n)) atTop (𝓝 0) := by
    have hq_lt : (q : ℝ≥0∞) < 1 := by exact_mod_cast hq
    have hpow_lim : Tendsto (fun n : ℕ ↦ (q : ℝ≥0∞) ^ n * eKuratowskiMeasure D) atTop (𝓝 0) := by
      simpa [zero_mul] using ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt)
        (Or.inr (eKuratowskiMeasure_lt_top_iff_isBounded.mpr hD_bdd).ne)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim
      (fun _ ↦ zero_le) fun n ↦ by simpa [F] using (hDSeq_props n).2.2
  let K : Set E := ⋂ n, F n
  have hH_lim : Tendsto (fun n ↦ hausdorffESemidist (F n) K) atTop (𝓝 0) :=
    tendsto_hausdorffESemidist_iInter_of_tendsto_eKuratowskiMeasure_zero hanti
      (fun _ ↦ isClosed_closure) hF_lim
  refine ⟨K, isCompact_iInter_of_tendsto_eKuratowskiMeasure_zero (fun _ ↦ isClosed_closure) hF_lim,
    (iInter_subset F 0).trans_eq (congr_arg closure hDSeq_zero), uniformlyAttracts_iff.mpr ?_⟩
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  rcases eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hH_lim) ε hε) with ⟨N, hN⟩
  refine eventually_atTop.mpr ⟨(N : ℝ) * t₀, fun t ht ↦ ?_⟩
  have hts : 0 ≤ t - (N : ℝ) * t₀ := sub_nonneg.mpr ht
  have himg : S t '' D ⊆ F N := by
    rw [show t = (N : ℝ) * t₀ + (t - (N : ℝ) * t₀) from (add_sub_cancel _ _).symm,
      Metric.semigroup_image_add_eq hadd D (by positivity) hts]
    exact (image_mono (isForwardInvariant_iff_image_subset.mp hD_inv hts)).trans subset_closure
  exact (hausdorffESemidist_mono_left himg).trans (hN N le_rfl)

/-- **Hale's compact global attractor theorem**: on a complete metric space `E`, every ultimately
dissipative, α-contractive continuous dynamical semigroup `S` possesses a unique compact global
attractor `A ⊆ E`. -/
theorem IsAlphaContractive.existsUnique_isCompactGlobalAttractor {E : Type*} [MetricSpace E]
    [CompleteSpace E] {S : ℝ → E → E} (hS : IsContinuousSemigroup S)
    (hdiss : IsUltimatelyDissipative S) (hα : IsAlphaContractive S) :
    ∃! A : Set E, IsCompactGlobalAttractor S A := by
  obtain ⟨A, hA⟩ := (exists_isCompactGlobalAttractor_iff_isAsymptoticallySmooth hS hdiss).mpr
    (hα.isAsymptoticallySmooth hS.map_zero fun _ _ ht hs x ↦ hS.map_add ht hs x)
  exact ⟨A, hA, fun B hB ↦
    Dynamics.Semigroup.IsCompactGlobalAttractor.eq_of_isCompactGlobalAttractor hB hA⟩
end HaleAsymptoticSmoothness

section SeparationWitnesses
/-- On any real normed space `E`, the linear exponential contraction semigroup
`expContractionFlow γ` with decay rate `γ > 0` is α-contractive. -/
theorem isAlphaContractive_expContractionFlow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ} (hγ : 0 < γ) :
    IsAlphaContractive (expContractionFlow (E := E) γ) := by
  let q : ℝ≥0 := ⟨Real.exp (-γ), (Real.exp_pos _).le⟩
  refine ⟨1, zero_lt_one, q, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ), fun D _ _ ↦ ?_⟩
  have himg : expContractionFlow γ 1 '' D = Real.exp (-γ) • D := by
    ext y; simp [expContractionFlow_apply, Set.mem_smul_set]
  rw [himg, eKuratowskiMeasure_smul, abs_of_pos (Real.exp_pos _),
    ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
  exact le_rfl

/-- Non-vacuity witness: on any nontrivial real normed space `E`, there exists a non-identity
continuous dynamical semigroup that is α-contractive. -/
theorem exists_isAlphaContractive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ S : ℝ → E → E, IsContinuousSemigroup S ∧ IsAlphaContractive S ∧ ∃ x : E, S 1 x ≠ x := by
  rcases exists_ne (0 : E) with ⟨v₀, hv₀⟩
  refine ⟨expContractionFlow 1, isContinuousSemigroup_expContractionFlow 1,
    isAlphaContractive_expContractionFlow zero_lt_one, v₀, fun h ↦ hv₀ ?_⟩
  have heq : Real.exp (-1) • v₀ = v₀ := by simpa [expContractionFlow_apply] using h
  have hsub : (Real.exp (-1) - 1) • v₀ = 0 := by rw [sub_smul, one_smul, heq, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left
    (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by norm_num)).ne)

/-- Separation witness on `ℓ^∞(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) ⊤`): the continuous identity semigroup
`expContractionFlow 0` is not α-contractive. -/
theorem not_isAlphaContractive_expContractionFlow_zero :
    ¬ IsAlphaContractive (expContractionFlow (E := lp (fun _ : ℕ ↦ ℝ) ⊤) 0) := by
  rintro ⟨t₀, _, q, hq, hcontr⟩
  let B₁ : Set (lp (fun _ : ℕ ↦ ℝ) ⊤) := Metric.closedBall 0 1
  have himg : expContractionFlow 0 t₀ '' B₁ = B₁ := by ext x; simp [expContractionFlow_apply]
  have hle_ext := hcontr B₁ isBounded_closedBall
    (isForwardInvariant_closedBall_expContractionFlow le_rfl 1)
  rw [himg, eKuratowskiMeasure_closedBall_lp_top zero_le_one] at hle_ext
  have h2 : ENNReal.ofReal (2 * (1 : ℝ)) = 2 := by norm_num
  rw [h2] at hle_ext
  have hne : (q : ℝ≥0∞) * 2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (by norm_num)
  have hle_real : (2 : ℝ) ≤ (q : ℝ) * 2 := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hne hle_ext
  linarith
end SeparationWitnesses
end Dynamics.Semigroup
