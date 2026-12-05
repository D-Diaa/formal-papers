module

public import PaperLib.Probability.PointProcess.ContinuumGibbs.Basic
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite-Partition Disagreement Peeling for Continuum Gibbs Measures

Elementary finite-induction proof of the van den Berg--Maes / Hofer-Temmel--Houdebert disagreement
percolation bound for continuum Gibbs point processes with nonnegative symmetric pair potentials on
`ProbabilityTheory.PointConfig S`.

Given pairwise disjoint measurable cells `C : V → Set S`, a cell interaction graph
`G : SimpleGraph V` respected by `φ`, and a finite window union `cellUnion C W`, the
total-variation distance between the `window (cellUnion C U)` marginals under boundary conditions
`γ₁, γ₂` matching outside `B` is bounded by the independent Bernoulli site-percolation connection
probability from `U` to `B` inside `W` with occupancy probabilities
`cellOccProb z ν C v = 1 - exp(-z ν(C v))` (equivalently under `windowPoissonConfigMeasure` or
`poissonConfigMeasure`).

## Main declarations
- `cellUnion`, `PairPotentialRespectsGraph`, `MatchesOutsideBoundary`, `cellOccProb`,
  `gibbsSpecMeasure_eq_of_matchesOutsideBoundary`.
- `extendSiteBool`, `bernoulliSiteWeight`, `cellBernoulliProb`, `cellBernoulliProb_eq_add_erase`,
  `cellOccupancy`, `cellBernoulliProb_eq_poissonConfigMeasure_real`,
  `cellBernoulliProb_eq_windowPoissonConfigMeasure_real`.
- `neighborCells`, `HasOpenVertexPath`, `hasOpenVertexPath_bot_iff`,
  `hasOpenVertexPath_extendSiteBool_false_iff`, `hasOpenVertexPath_extendSiteBool_true_of_mem`,
  `hasOpenVertexPath_extendSiteBool_true_iff`, `cellBernoulliProb_hasOpenVertexPath_eq_of_mem`.
- `abs_measureReal_sub_gibbsSpecMeasure_le_cellBernoulliProb`,
  `probTvDist_map_window_gibbsSpecMeasure_le_cellBernoulliProb`,
  `probTvDist_map_window_gibbsSpecMeasure_le_windowPoissonConfigMeasure`,
  `probTvDist_map_window_gibbsSpecMeasure_le_poissonConfigMeasure`,
  `probTvDist_map_window_le_of_isContinuumGibbsMeasure`.
- Witnesses: `exists_pairPotentialRespectsGraph_witness`,
  `exists_not_pairPotentialRespectsGraph_witness`, `exists_not_matchesOutsideBoundary_witness`,
  `exists_disagreementCoupling_empty_vs_complete_witness`.
-/

public section
noncomputable section

open Bornology Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma tsum_set_congr {S : Type*} {A B : Set S} (h : A = B) (f : S → ℝ≥0∞) :
    (∑' x : A, f x.1) = ∑' x : B, f x.1 := by subst h; rfl

private lemma indicator_one_eq_iff {α β : Type*} {A : Set α} {B : Set β} {x : α} {y : β}
    (h : x ∈ A ↔ y ∈ B) : A.indicator (1 : α → ℝ≥0∞) x = B.indicator (1 : β → ℝ≥0∞) y := by
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, indicator_of_mem (h.mp hx)]; rfl
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt h.mpr hx)]

/-! ### Cell unions, graph-respecting potentials, and boundary matching -/

section CellPartition
variable {V S : Type*}

/-- The union `⋃ v ∈ W, C v` of a finite family of spatial cells indexed by `W : Finset V`. -/
def cellUnion (C : V → Set S) (W : Finset V) : Set S := ⋃ v ∈ W, C v

theorem cellUnion_def (C : V → Set S) (W : Finset V) : cellUnion C W = ⋃ v ∈ W, C v := (rfl)

@[simp, grind =] theorem cellUnion_empty (C : V → Set S) : cellUnion C ∅ = ∅ := by
  simp [cellUnion_def]

@[simp, grind =] theorem mem_cellUnion {C : V → Set S} {W : Finset V} {x : S} :
    x ∈ cellUnion C W ↔ ∃ v ∈ W, x ∈ C v := by simp [cellUnion_def]

@[simp, grind =] theorem cellUnion_singleton (C : V → Set S) (v : V) :
    cellUnion C {v} = C v := by simp [cellUnion_def]

theorem cellUnion_insert [DecidableEq V] (C : V → Set S) (v : V) (W : Finset V) :
    cellUnion C (insert v W) = C v ∪ cellUnion C W := by ext x; simp [mem_cellUnion]

theorem subset_cellUnion {C : V → Set S} {W : Finset V} {v : V} (hv : v ∈ W) :
    C v ⊆ cellUnion C W := fun _ hx ↦ mem_cellUnion.mpr ⟨v, hv, hx⟩

theorem cellUnion_mono {C : V → Set S} {W₁ W₂ : Finset V} (h : W₁ ⊆ W₂) :
    cellUnion C W₁ ⊆ cellUnion C W₂ := fun _ hx ↦
  let ⟨v, hv, hxv⟩ := mem_cellUnion.mp hx; mem_cellUnion.mpr ⟨v, h hv, hxv⟩

theorem cellUnion_union_erase [DecidableEq V] (C : V → Set S) {W : Finset V} {v : V} (hv : v ∈ W) :
    C v ∪ cellUnion C (W.erase v) = cellUnion C W := by
  rw [← cellUnion_insert, Finset.insert_erase hv]

theorem disjoint_cell_cellUnion_erase [DecidableEq V] {C : V → Set S}
    (hdisj : Pairwise (Disjoint on C)) (v : V) (W : Finset V) :
    Disjoint (C v) (cellUnion C (W.erase v)) :=
  disjoint_left.mpr fun _ hxv hx ↦ let ⟨_, hu, hxu⟩ := mem_cellUnion.mp hx
    (hdisj (Finset.ne_of_mem_erase hu).symm).le_bot ⟨hxv, hxu⟩

theorem disjoint_cell_cellUnion_of_notMem {C : V → Set S}
    (hdisj : Pairwise (Disjoint on C)) {v : V} {W : Finset V} (hv : v ∉ W) :
    Disjoint (C v) (cellUnion C W) :=
  disjoint_left.mpr fun _ hxv hx ↦ let ⟨u, hu, hxu⟩ := mem_cellUnion.mp hx
    (hdisj (show v ≠ u from fun heq ↦ hv (heq ▸ hu))).le_bot ⟨hxv, hxu⟩

theorem cellUnion_sdiff_cell [DecidableEq V] {C : V → Set S}
    (hdisj : Pairwise (Disjoint on C)) (W : Finset V) (v : V) :
    cellUnion C W \ C v = cellUnion C (W.erase v) := by
  ext x; simp only [mem_sdiff, mem_cellUnion, Finset.mem_erase]
  exact ⟨fun ⟨⟨u, huW, hxu⟩, hnv⟩ ↦ ⟨u, ⟨fun h ↦ hnv (h ▸ hxu), huW⟩, hxu⟩,
    fun ⟨u, ⟨huv, huW⟩, hxu⟩ ↦ ⟨⟨u, huW, hxu⟩, fun hxv ↦ (hdisj huv).le_bot ⟨hxu, hxv⟩⟩⟩

theorem measurableSet_cellUnion [MeasurableSpace S] {C : V → Set S} {W : Finset V}
    (hC : ∀ v ∈ W, MeasurableSet (C v)) : MeasurableSet (cellUnion C W) :=
  Finset.measurableSet_biUnion W hC

theorem isBounded_cellUnion [Bornology S] {C : V → Set S} {W : Finset V}
    (hC : ∀ v ∈ W, IsBounded (C v)) : IsBounded (cellUnion C W) := by
  classical induction W using Finset.induction_on with
  | empty => simp [isBounded_empty]
  | insert v W _ ih =>
    rw [cellUnion_insert]; exact (hC v (Finset.mem_insert_self v W)).union
      (ih fun u hu ↦ hC u (Finset.mem_insert_of_mem hu))

theorem measure_cellUnion_ne_top [MeasurableSpace S] {ν : Measure S} {C : V → Set S}
    {W : Finset V} (hfin : ∀ v ∈ W, ν (C v) ≠ ⊤) : ν (cellUnion C W) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun v hv ↦ (hfin v hv).lt_top).ne
    (measure_biUnion_finset_le W C)

/-- A pair potential `φ` respects the cell graph `G` if `φ x y = 0` whenever `x ∈ C u` and
`y ∈ C v` for distinct non-adjacent cells `u ≠ v` (`¬ G.Adj u v`). -/
def PairPotentialRespectsGraph (G : SimpleGraph V) (C : V → Set S) (φ : S → S → ℝ≥0∞) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∀ x ∈ C u, ∀ y ∈ C v, φ x y = 0

@[grind =] theorem pairPotentialRespectsGraph_iff {G : SimpleGraph V} {C : V → Set S}
    {φ : S → S → ℝ≥0∞} : PairPotentialRespectsGraph G C φ ↔
      ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∀ x ∈ C u, ∀ y ∈ C v, φ x y = 0 := Iff.rfl

@[simp] theorem pairPotentialRespectsGraph_zero (G : SimpleGraph V) (C : V → Set S) :
    PairPotentialRespectsGraph G C (fun _ _ ↦ 0) := fun _ _ _ _ _ _ _ _ ↦ rfl

@[simp] theorem pairPotentialRespectsGraph_top (C : V → Set S) (φ : S → S → ℝ≥0∞) :
    PairPotentialRespectsGraph ⊤ C φ := fun _ _ hne hadj ↦ (hadj hne).elim

theorem PairPotentialRespectsGraph.mono {G₁ G₂ : SimpleGraph V} {C : V → Set S}
    {φ : S → S → ℝ≥0∞} (hG : G₁ ≤ G₂) (h : PairPotentialRespectsGraph G₁ C φ) :
    PairPotentialRespectsGraph G₂ C φ := fun _ _ hne hadj ↦ h hne fun h1 ↦ hadj (hG h1)

section BoundaryMatch
variable [Bornology S]

/-- Two boundary configurations `γ₁, γ₂` agree in exterior interaction energy on every cell in
`W \ B` outside `cellUnion C W`. -/
def MatchesOutsideBoundary (C : V → Set S) (φ : S → S → ℝ≥0∞) (W B : Finset V)
    (γ₁ γ₂ : PointConfig S) : Prop :=
  ∀ v ∈ W, v ∉ B → ∀ x ∈ C v,
    insertionPairEnergy φ x (γ₁.window (cellUnion C W)ᶜ) =
      insertionPairEnergy φ x (γ₂.window (cellUnion C W)ᶜ)

@[grind =] theorem matchesOutsideBoundary_iff {C : V → Set S} {φ : S → S → ℝ≥0∞}
    {W B : Finset V} {γ₁ γ₂ : PointConfig S} :
    MatchesOutsideBoundary C φ W B γ₁ γ₂ ↔
      ∀ v ∈ W, v ∉ B → ∀ x ∈ C v,
        insertionPairEnergy φ x (γ₁.window (cellUnion C W)ᶜ) =
          insertionPairEnergy φ x (γ₂.window (cellUnion C W)ᶜ) := Iff.rfl

theorem MatchesOutsideBoundary.refl (C : V → Set S) (φ : S → S → ℝ≥0∞) (W B : Finset V)
    (γ : PointConfig S) : MatchesOutsideBoundary C φ W B γ γ := fun _ _ _ _ _ ↦ rfl

theorem MatchesOutsideBoundary.symm {C : V → Set S} {φ : S → S → ℝ≥0∞} {W B : Finset V}
    {γ₁ γ₂ : PointConfig S} (h : MatchesOutsideBoundary C φ W B γ₁ γ₂) :
    MatchesOutsideBoundary C φ W B γ₂ γ₁ := fun v hv hvB x hx ↦ (h v hv hvB x hx).symm

theorem MatchesOutsideBoundary.mono_boundary {C : V → Set S} {φ : S → S → ℝ≥0∞} {W B₁ B₂ : Finset V}
    {γ₁ γ₂ : PointConfig S} (hB : B₁ ⊆ B₂) (h : MatchesOutsideBoundary C φ W B₁ γ₁ γ₂) :
    MatchesOutsideBoundary C φ W B₂ γ₁ γ₂ := fun v hv hvB x hx ↦ h v hv (fun h1 ↦ hvB (hB h1)) x hx

/-- If `γ₁` and `γ₂` match outside `B` and `Disjoint W B`, then their Gibbs specifications on
`cellUnion C W` coincide identically. -/
theorem gibbsSpecMeasure_eq_of_matchesOutsideBoundary [TopologicalSpace S] [MeasurableSpace S]
    (ν : Measure S) [SigmaFinite ν] {C : V → Set S} {φ : S → S → ℝ≥0∞} (z β : ℝ≥0) {W B : Finset V}
    (hdisj : Disjoint W B) {γ₁ γ₂ : PointConfig S} (hmatch : MatchesOutsideBoundary C φ W B γ₁ γ₂) :
    gibbsSpecMeasure ν φ z β (cellUnion C W) γ₁ =
      gibbsSpecMeasure ν φ z β (cellUnion C W) γ₂ := by
  let Λ := cellUnion C W
  have hbd (ω : PointConfig S) : boundaryPairEnergy φ Λ ω γ₁ = boundaryPairEnergy φ Λ ω γ₂ := by
    rw [boundaryPairEnergy_def, boundaryPairEnergy_def]
    refine tsum_congr fun x ↦ ?_
    obtain ⟨v, hvW, hxv⟩ := mem_cellUnion.mp x.2.2
    rw [tsum_set_congr (PointConfig.pts_window Λᶜ γ₁).symm (fun y ↦ φ x.1 y),
      tsum_set_congr (PointConfig.pts_window Λᶜ γ₂).symm (fun y ↦ φ x.1 y)]
    simpa [insertionPairEnergy_def] using
      hmatch v hvW (Finset.disjoint_left.mp hdisj hvW) x.1 hxv
  have hw (ω : PointConfig S) :
      windowBoltzmannWeight φ β Λ ω γ₁ = windowBoltzmannWeight φ β Λ ω γ₂ := by
    simp [windowBoltzmannWeight_def, windowPairHamiltonian_def, hbd ω]
  rw [gibbsSpecMeasure_def, gibbsSpecMeasure_def,
    show windowPartitionFun ν φ z β Λ γ₁ = windowPartitionFun ν φ z β Λ γ₂ from
      by rw [windowPartitionFun_def, windowPartitionFun_def]; exact lintegral_congr hw]
  congr 1; ext ω; rw [hw ω]

end BoundaryMatch

section OccProb
variable [MeasurableSpace S]

/-- Independent Poisson occupancy probability `1 - exp(-z ν(C v))` of cell `v`. -/
def cellOccProb (z : ℝ≥0) (ν : Measure S) (C : V → Set S) (v : V) : ℝ :=
  1 - (expNegENNReal ((z : ℝ≥0∞) * ν (C v))).toReal

theorem cellOccProb_def (z : ℝ≥0) (ν : Measure S) (C : V → Set S) (v : V) :
    cellOccProb z ν C v = 1 - (expNegENNReal ((z : ℝ≥0∞) * ν (C v))).toReal := (rfl)

theorem cellOccProb_nonneg (z : ℝ≥0) (ν : Measure S) (C : V → Set S) (v : V) :
    0 ≤ cellOccProb z ν C v := by
  rw [cellOccProb_def, sub_nonneg]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (expNegENNReal_le_one ((z : ℝ≥0∞) * ν (C v)))

theorem cellOccProb_le_one (z : ℝ≥0) (ν : Measure S) (C : V → Set S) (v : V) :
    cellOccProb z ν C v ≤ 1 := by
  rw [cellOccProb_def]
  linarith [ENNReal.toReal_nonneg (a := expNegENNReal ((z : ℝ≥0∞) * ν (C v)))]

theorem one_sub_cellOccProb (z : ℝ≥0) (ν : Measure S) (C : V → Set S) (v : V) :
    1 - cellOccProb z ν C v = (expNegENNReal ((z : ℝ≥0∞) * ν (C v))).toReal := by
  rw [cellOccProb_def]; ring

@[simp, grind =] theorem cellOccProb_zero_activity (ν : Measure S) (C : V → Set S) (v : V) :
    cellOccProb 0 ν C v = 0 := by simp [cellOccProb_def]

end OccProb
end CellPartition

/-! ### Independent Bernoulli site probabilities and Poisson bridge -/

section BernoulliSite
variable {V : Type*}

/-- Extend a boolean assignment `b'` on `W.erase v` to `W` by setting site `v` to `t`. -/
def extendSiteBool [DecidableEq V] {W : Finset V} (v : V) (t : Bool)
    (b' : ↥(W.erase v) → Bool) : ↥W → Bool :=
  fun x ↦ if hx : x.1 = v then t else b' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩

theorem extendSiteBool_def [DecidableEq V] {W : Finset V} (v : V) (t : Bool)
    (b' : ↥(W.erase v) → Bool) (x : ↥W) :
    extendSiteBool v t b' x =
      if hx : x.1 = v then t else b' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ := (rfl)

@[simp, grind =] theorem extendSiteBool_self [DecidableEq V] {W : Finset V} {v : V} (hv : v ∈ W)
    (t : Bool) (b' : ↥(W.erase v) → Bool) : extendSiteBool v t b' ⟨v, hv⟩ = t := by
  simp [extendSiteBool_def]

@[grind =] theorem extendSiteBool_of_ne [DecidableEq V] {W : Finset V} {v : V} (t : Bool)
    (b' : ↥(W.erase v) → Bool) {x : ↥W} (hx : x.1 ≠ v) :
    extendSiteBool v t b' x = b' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ := by
  simp [extendSiteBool_def, hx]

/-- Independent Bernoulli product weight `∏ v : W, (if b v then p v else 1 - p v)`. -/
def bernoulliSiteWeight (p : V → ℝ) (W : Finset V) (b : ↥W → Bool) : ℝ :=
  ∏ v : ↥W, if b v then p v.1 else 1 - p v.1

theorem bernoulliSiteWeight_def (p : V → ℝ) (W : Finset V) (b : ↥W → Bool) :
    bernoulliSiteWeight p W b = ∏ v : ↥W, if b v then p v.1 else 1 - p v.1 := (rfl)

@[simp, grind =] theorem bernoulliSiteWeight_empty (p : V → ℝ) (b : ↥(∅ : Finset V) → Bool) :
    bernoulliSiteWeight p ∅ b = 1 := by simp [bernoulliSiteWeight_def]

theorem bernoulliSiteWeight_nonneg {p : V → ℝ} {W : Finset V}
    (hp : ∀ v ∈ W, 0 ≤ p v ∧ p v ≤ 1) (b : ↥W → Bool) : 0 ≤ bernoulliSiteWeight p W b :=
  Finset.prod_nonneg fun v _ ↦ by
    cases b v <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · linarith [(hp v.1 v.2).2]
    · exact (hp v.1 v.2).1

private lemma bernoulliSiteWeight_extendSiteBool [DecidableEq V] (p : V → ℝ) {W : Finset V} {v : V}
    (hv : v ∈ W) (t : Bool) (b' : ↥(W.erase v) → Bool) :
    bernoulliSiteWeight p W (extendSiteBool v t b') =
      (if t then p v else 1 - p v) * bernoulliSiteWeight p (W.erase v) b' := by
  rw [bernoulliSiteWeight_def, bernoulliSiteWeight_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨v, hv⟩), extendSiteBool_self hv]
  congr 1
  refine Finset.prod_bij (fun x hx ↦ ⟨x.1, Finset.mem_erase.mpr
    ⟨fun h ↦ Finset.ne_of_mem_erase hx (Subtype.ext h), x.2⟩⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(W.erase v) → V) h))
    (fun y _ ↦ ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ Finset.ne_of_mem_erase y.2 (congrArg (Subtype.val : ↥W → V) h),
        Finset.mem_univ _⟩, rfl⟩)
    fun x hx ↦ by
      rw [extendSiteBool_of_ne t b' (fun h ↦ Finset.ne_of_mem_erase hx (Subtype.ext h))]

/-- Independent Bernoulli site-percolation probability of an event `E : Set (↥W → Bool)` on `W`. -/
def cellBernoulliProb (p : V → ℝ) (W : Finset V) (E : Set (↥W → Bool)) : ℝ := by
  classical exact ∑ b : ↥W → Bool, if b ∈ E then bernoulliSiteWeight p W b else 0

theorem cellBernoulliProb_eq_sum [DecidableEq V] (p : V → ℝ) (W : Finset V)
    (E : Set (↥W → Bool)) :
    cellBernoulliProb p W E = ∑ b : ↥W → Bool,
      @ite _ (b ∈ E) (Classical.propDecidable (b ∈ E)) (bernoulliSiteWeight p W b) 0 := by
  unfold cellBernoulliProb
  refine Finset.sum_congr (congrArg (@Finset.univ (↥W → Bool)) (Subsingleton.elim _ _))
    fun b _ ↦ by by_cases h : b ∈ E <;> simp [h]

theorem cellBernoulliProb_congr {p : V → ℝ} {W : Finset V} {E₁ E₂ : Set (↥W → Bool)}
    (h : E₁ = E₂) : cellBernoulliProb p W E₁ = cellBernoulliProb p W E₂ := by subst h; rfl

@[simp, grind =] theorem cellBernoulliProb_empty_set (p : V → ℝ) (W : Finset V) :
    cellBernoulliProb p W ∅ = 0 := by classical rw [cellBernoulliProb_eq_sum]; simp

/-- Exact 1-vertex conditioning identity for `cellBernoulliProb` at `v ∈ W`. -/
theorem cellBernoulliProb_eq_add_erase [DecidableEq V] (p : V → ℝ) {W : Finset V} {v : V}
    (hv : v ∈ W) (E : Set (↥W → Bool)) :
    cellBernoulliProb p W E =
      (1 - p v) * cellBernoulliProb p (W.erase v) {b' | extendSiteBool v false b' ∈ E} +
        p v * cellBernoulliProb p (W.erase v) {b' | extendSiteBool v true b' ∈ E} := by
  let e : Bool × (↥(W.erase v) → Bool) ≃ (↥W → Bool) :=
    { toFun := fun q ↦ extendSiteBool v q.1 q.2
      invFun := fun b ↦ (b ⟨v, hv⟩, fun x ↦ b ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
      left_inv := fun ⟨t, b'⟩ ↦ Prod.ext (extendSiteBool_self hv t b')
        (funext fun x ↦ extendSiteBool_of_ne t b' (Finset.ne_of_mem_erase x.2))
      right_inv := fun b ↦ funext fun x ↦ by
        dsimp only; by_cases hx : x.1 = v
        · rw [extendSiteBool_def, dite_eq_left_iff.mpr fun h ↦ (h hx).elim]
          exact congrArg b (Subtype.ext hx.symm)
        · rw [extendSiteBool_of_ne _ _ hx] }
  rw [cellBernoulliProb_eq_sum, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1 <;>
    (rw [cellBernoulliProb_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
     dsimp only [e, Equiv.coe_fn_mk, mem_ofPred_eq])
  · by_cases h : extendSiteBool v false b' ∈ E <;>
      simp [h, bernoulliSiteWeight_extendSiteBool p hv false b']
  · by_cases h : extendSiteBool v true b' ∈ E <;>
      simp [h, bernoulliSiteWeight_extendSiteBool p hv true b']

@[simp, grind =] theorem cellBernoulliProb_univ (p : V → ℝ) (W : Finset V) :
    cellBernoulliProb p W Set.univ = 1 := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    rw [cellBernoulliProb_eq_sum]
    have : Unique (↥(∅ : Finset V) → Bool) := inferInstance; simp [bernoulliSiteWeight_empty]
  | insert v W hv ih =>
    rw [cellBernoulliProb_eq_add_erase p (Finset.mem_insert_self v W) Set.univ]
    have h1 (t : Bool) : cellBernoulliProb p ((insert v W).erase v)
        {b' | extendSiteBool v t b' ∈ (Set.univ : Set _)} = cellBernoulliProb p W Set.univ := by
      simp only [mem_univ, ofPred_true]; rw [Finset.erase_insert hv]
    rw [h1 false, h1 true, ih]; ring

theorem cellBernoulliProb_nonneg {p : V → ℝ} {W : Finset V}
    (hp : ∀ v ∈ W, 0 ≤ p v ∧ p v ≤ 1) (E : Set (↥W → Bool)) : 0 ≤ cellBernoulliProb p W E := by
  classical rw [cellBernoulliProb_eq_sum]
  exact Finset.sum_nonneg fun b _ ↦ by
    by_cases h : b ∈ E <;> simp [h, bernoulliSiteWeight_nonneg hp b]

theorem cellBernoulliProb_mono {p : V → ℝ} {W : Finset V}
    (hp : ∀ v ∈ W, 0 ≤ p v ∧ p v ≤ 1) {E₁ E₂ : Set (↥W → Bool)} (hE : E₁ ⊆ E₂) :
    cellBernoulliProb p W E₁ ≤ cellBernoulliProb p W E₂ := by
  classical rw [cellBernoulliProb_eq_sum, cellBernoulliProb_eq_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases h1 : b ∈ E₁
  · simp [h1, hE h1]
  · by_cases h2 : b ∈ E₂ <;> simp [h1, h2, bernoulliSiteWeight_nonneg hp b]

theorem cellBernoulliProb_le_one {p : V → ℝ} {W : Finset V}
    (hp : ∀ v ∈ W, 0 ≤ p v ∧ p v ≤ 1) (E : Set (↥W → Bool)) : cellBernoulliProb p W E ≤ 1 :=
  (cellBernoulliProb_mono hp (subset_univ E)).trans_eq (cellBernoulliProb_univ p W)

end BernoulliSite

section PoissonBridge
variable {V S : Type*}

/-- Boolean cell-occupancy vector recording which cells `C v` (`v ∈ W`) contain a point of `ω`. -/
def cellOccupancy [Bornology S] (C : V → Set S) (W : Finset V) (ω : PointConfig S) : ↥W → Bool := by
  classical exact fun v ↦ decide ((ω.pts ∩ C v.1).Nonempty)

theorem cellOccupancy_def [Bornology S] (C : V → Set S) (W : Finset V) (ω : PointConfig S)
    (v : ↥W) : cellOccupancy C W ω v =
      @decide ((ω.pts ∩ C v.1).Nonempty) (Classical.propDecidable _) := (rfl)

@[simp, grind =] theorem cellOccupancy_eq_true_iff [Bornology S] {C : V → Set S} {W : Finset V}
    {ω : PointConfig S} {v : ↥W} : cellOccupancy C W ω v = true ↔ (ω.pts ∩ C v.1).Nonempty := by
  simp [cellOccupancy_def]

@[simp, grind =] theorem cellOccupancy_eq_false_iff [Bornology S] {C : V → Set S} {W : Finset V}
    {ω : PointConfig S} {v : ↥W} : cellOccupancy C W ω v = false ↔ ω.pts ∩ C v.1 = ∅ := by
  rw [cellOccupancy_def, decide_eq_false_iff_not, not_nonempty_iff_eq_empty]

@[simp, grind =] theorem cellOccupancy_window_cellUnion [Bornology S] (C : V → Set S)
    (W : Finset V) (ω : PointConfig S) :
    cellOccupancy C W (ω.window (cellUnion C W)) = cellOccupancy C W ω := by
  ext v; refine Bool.eq_iff_iff.mpr ?_
  simp only [cellOccupancy_eq_true_iff, PointConfig.pts_window, inter_assoc,
    inter_eq_right.mpr (subset_cellUnion v.2)]

theorem measurable_cellOccupancy [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {C : V → Set S} {W : Finset V}
    (hC : ∀ v ∈ W, MeasurableSet (C v)) : Measurable (cellOccupancy C W) := by
  rw [measurable_pi_iff]; intro v
  refine measurable_to_countable' fun b ↦ ?_
  have hmf : MeasurableSet {ω : PointConfig S | cellOccupancy C W ω v = false} := by
    convert measurableSet_pts_inter_eq_empty (hC v.1 v.2) using 1
    ext ω; exact cellOccupancy_eq_false_iff
  cases b
  · exact hmf
  · convert hmf.compl using 1
    ext ω; simp [cellOccupancy_eq_true_iff, cellOccupancy_eq_false_iff, nonempty_iff_ne_empty]

private lemma cellOccupancy_concat_erase [DecidableEq V] [Bornology S] {C : V → Set S}
    (hC_disj : Pairwise (Disjoint on C)) {v : V} {W : Finset V} (ω γ : PointConfig S) :
    cellOccupancy C W (PointConfig.concat (C v) ω γ) =
      extendSiteBool v (@decide ((ω.pts ∩ C v).Nonempty) (Classical.propDecidable _))
        (cellOccupancy C (W.erase v) γ) := by
  classical
  ext x; refine Bool.eq_iff_iff.mpr ?_
  by_cases hx : x.1 = v
  · rw [extendSiteBool_def, dite_eq_left_iff.mpr (fun h ↦ (h hx).elim),
      cellOccupancy_eq_true_iff, hx, show (PointConfig.concat (C v) ω γ).pts ∩ C v = ω.pts ∩ C v by
        ext y; simp only [PointConfig.pts_concat, mem_inter_iff, mem_union, mem_compl_iff]; tauto,
      @decide_eq_true_iff _ (Classical.propDecidable _)]
  · rw [extendSiteBool_of_ne _ _ hx, cellOccupancy_eq_true_iff, cellOccupancy_eq_true_iff,
      show (PointConfig.concat (C v) ω γ).pts ∩ C x.1 = γ.pts ∩ C x.1 by
        ext y; simp only [PointConfig.pts_concat, mem_inter_iff, mem_union, mem_compl_iff]
        have : y ∈ C x.1 → y ∉ C v := fun h1 h2 ↦ (hC_disj hx).le_bot ⟨h1, h2⟩
        tauto]

/-- **Poisson bridge (full space)**: the independent Bernoulli site-percolation probability equals
the Poisson cell-occupancy probability under `poissonConfigMeasure z ν`. -/
theorem cellBernoulliProb_eq_poissonConfigMeasure_real [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (z : ℝ≥0) (ν : Measure S) [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] {C : V → Set S} (hC_disj : Pairwise (Disjoint on C))
    (hC_meas : ∀ v, MeasurableSet (C v)) (W : Finset V) (E : Set (↥W → Bool)) :
    cellBernoulliProb (cellOccProb z ν C) W E =
      (poissonConfigMeasure z ν).real {ω | cellOccupancy C W ω ∈ E} := by
  classical
  induction hn : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · let b₀ : ↥(∅ : Finset V) → Bool := fun x ↦ nomatch x.2
      have huniq (b : ↥(∅ : Finset V) → Bool) : b = b₀ := funext fun x ↦ nomatch x.2
      rw [cellBernoulliProb_eq_sum]
      by_cases h : b₀ ∈ E
      · rw [show {ω : PointConfig S | cellOccupancy C ∅ ω ∈ E} = univ from eq_univ_of_forall fun ω ↦
          by simp only [mem_ofPred_eq]; rwa [huniq (cellOccupancy C ∅ ω)], measureReal_def,
          measure_univ, ENNReal.toReal_one, Finset.sum_eq_single b₀
            (fun b _ hb ↦ (hb (huniq b)).elim) (fun hn ↦ (hn (Finset.mem_univ b₀)).elim)]
        simp [h]
      · rw [show {ω : PointConfig S | cellOccupancy C ∅ ω ∈ E} = ∅ from eq_empty_of_forall_notMem
          fun ω ↦ by simp only [mem_ofPred_eq]; rwa [huniq (cellOccupancy C ∅ ω)],
          measureReal_empty, Finset.sum_eq_zero fun b _ ↦ by simp [huniq b, h]]
    · let W' := W.erase v; let P := poissonConfigMeasure z ν
      have hcard : W'.card < n := hn ▸ Finset.card_erase_lt_of_mem hv
      let E_f : Set (↥W' → Bool) := {b' | extendSiteBool v false b' ∈ E}
      let E_t : Set (↥W' → Bool) := {b' | extendSiteBool v true b' ∈ E}
      rw [cellBernoulliProb_eq_add_erase (cellOccProb z ν C) hv E,
        ih W'.card hcard W' E_f rfl, ih W'.card hcard W' E_t rfl]
      have hm (W₀ : Finset V) (E₀ : Set (↥W₀ → Bool)) :
          MeasurableSet {ω : PointConfig S | cellOccupancy C W₀ ω ∈ E₀} :=
        measurable_cellOccupancy (fun u _ ↦ hC_meas u) MeasurableSet.of_discrete
      let A0 : Set (PointConfig S) := {ω | ω.pts ∩ C v = ∅}
      have hA0_m : MeasurableSet A0 := measurableSet_pts_inter_eq_empty (hC_meas v)
      have hPv_A0 : windowPoissonConfigMeasure z ν (C v) A0 =
          expNegENNReal ((z : ℝ≥0∞) * ν (C v)) := by
        rw [expNegENNReal_def, windowPoissonConfigMeasure_of_measurableSet z ν (hC_meas v),
          Measure.map_apply (measurable_window_of_measurableSet (hC_meas v)) hA0_m,
          show PointConfig.window (C v) ⁻¹' A0 = A0 by ext ω; simp [A0, PointConfig.pts_window],
          poissonConfigMeasure_inter_eq_empty z ν (hC_meas v)]
      have hlhs : P {ω | cellOccupancy C W ω ∈ E} =
          expNegENNReal ((z : ℝ≥0∞) * ν (C v)) * P {γ | cellOccupancy C W' γ ∈ E_f} +
            (1 - expNegENNReal ((z : ℝ≥0∞) * ν (C v))) * P {γ | cellOccupancy C W' γ ∈ E_t} := by
        rw [← lintegral_indicator_one (hm W E), lintegral_poissonConfigMeasure_eq_concat z ν
          (hC_meas v) (measurable_one.indicator (hm W E))]
        have hinner (γ : PointConfig S) :
            ∫⁻ ω, {ω | cellOccupancy C W ω ∈ E}.indicator (1 : PointConfig S → ℝ≥0∞)
                (PointConfig.concat (C v) ω γ) ∂windowPoissonConfigMeasure z ν (C v) =
              expNegENNReal ((z : ℝ≥0∞) * ν (C v)) *
                  {γ | cellOccupancy C W' γ ∈ E_f}.indicator 1 γ +
                (1 - expNegENNReal ((z : ℝ≥0∞) * ν (C v))) *
                  {γ | cellOccupancy C W' γ ∈ E_t}.indicator 1 γ := by
          have hstep (ω : PointConfig S) :
              {ω | cellOccupancy C W ω ∈ E}.indicator (1 : PointConfig S → ℝ≥0∞)
                (PointConfig.concat (C v) ω γ) =
              A0.indicator (fun _ ↦ {γ | cellOccupancy C W' γ ∈ E_f}.indicator 1 γ) ω +
              A0ᶜ.indicator (fun _ ↦ {γ | cellOccupancy C W' γ ∈ E_t}.indicator 1 γ) ω := by
            have hocc := cellOccupancy_concat_erase hC_disj (v := v) (W := W) ω γ
            by_cases hω : ω ∈ A0
            · rw [indicator_of_mem hω, indicator_of_notMem (notMem_compl_iff.mpr hω), add_zero]
              exact indicator_one_eq_iff (by
                change cellOccupancy C W _ ∈ E ↔ _
                rw [hocc, (decide_eq_false_iff_not (p := (ω.pts ∩ C v).Nonempty)).mpr
                  (not_nonempty_iff_eq_empty.mpr hω)]; rfl)
            · rw [indicator_of_notMem hω, indicator_of_mem (mem_compl hω), zero_add]
              exact indicator_one_eq_iff (by
                change cellOccupancy C W _ ∈ E ↔ _
                rw [hocc, (decide_eq_true_iff (p := (ω.pts ∩ C v).Nonempty)).mpr
                  (nonempty_iff_ne_empty.mpr hω)]; rfl)
          rw [lintegral_congr hstep, lintegral_add_left (measurable_const.indicator hA0_m),
            lintegral_indicator_const hA0_m, lintegral_indicator_const hA0_m.compl,
            prob_compl_eq_one_sub hA0_m, hPv_A0, mul_comm _ (expNegENNReal _),
            mul_comm _ (1 - expNegENNReal _)]
        rw [lintegral_congr hinner,
          lintegral_add_left
            (f := fun γ ↦ expNegENNReal ((z : ℝ≥0∞) * ν (C v)) *
              {γ | cellOccupancy C W' γ ∈ E_f}.indicator 1 γ)
            (measurable_const.mul (measurable_one.indicator (hm W' E_f))),
          lintegral_const_mul _ (measurable_one.indicator (hm W' E_f)),
          lintegral_const_mul _ (measurable_one.indicator (hm W' E_t)),
          lintegral_indicator_one (hm W' E_f), lintegral_indicator_one (hm W' E_t)]
      symm
      rw [measureReal_def, hlhs, ENNReal.toReal_add
          (ENNReal.mul_ne_top (expNegENNReal_ne_top _) (measure_ne_top P _))
          (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
            (measure_ne_top P _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_sub_of_le (expNegENNReal_le_one _) ENNReal.one_ne_top, ENNReal.toReal_one,
        ← cellOccProb_def, ← one_sub_cellOccProb, ← measureReal_def, ← measureReal_def]

/-- **Poisson bridge (window measure)**: the independent Bernoulli site-percolation probability
equals the cell-occupancy probability under `windowPoissonConfigMeasure z ν (cellUnion C W)`. -/
theorem cellBernoulliProb_eq_windowPoissonConfigMeasure_real [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (z : ℝ≥0) (ν : Measure S) [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] {C : V → Set S} (hC_disj : Pairwise (Disjoint on C))
    (hC_meas : ∀ v, MeasurableSet (C v)) (W : Finset V) (E : Set (↥W → Bool)) :
    cellBernoulliProb (cellOccProb z ν C) W E =
      (windowPoissonConfigMeasure z ν (cellUnion C W)).real {ω | cellOccupancy C W ω ∈ E} := by
  have hW : MeasurableSet (cellUnion C W) := measurableSet_cellUnion fun v _ ↦ hC_meas v
  have hE : MeasurableSet {ω : PointConfig S | cellOccupancy C W ω ∈ E} :=
    measurable_cellOccupancy (fun u _ ↦ hC_meas u) MeasurableSet.of_discrete
  rw [cellBernoulliProb_eq_poissonConfigMeasure_real z ν hC_disj hC_meas W E,
    measureReal_def, measureReal_def, windowPoissonConfigMeasure_of_measurableSet z ν hW,
    Measure.map_apply (measurable_window_of_measurableSet hW) hE]
  congr 2; ext ω; simp [cellOccupancy_window_cellUnion]

end PoissonBridge

/-! ### Open vertex paths and single-vertex peeling identities -/

section OpenVertexPath
variable {V : Type*}

/-- The finite set of `G`-neighbors of `v` inside `W`. -/
def neighborCells (G : SimpleGraph V) (W : Finset V) (v : V) : Finset V := by
  classical exact W.filter (G.Adj v)

@[simp, grind =] theorem mem_neighborCells {G : SimpleGraph V} {W : Finset V} {v u : V} :
    u ∈ neighborCells G W v ↔ u ∈ W ∧ G.Adj v u := by classical simp [neighborCells]

/-- Existence of an open vertex path in `G` inside `W` from `U` to `B` under boolean occupancy
`b : ↥W → Bool`. -/
def HasOpenVertexPath (G : SimpleGraph V) (W U B : Finset V) (b : ↥W → Bool) : Prop :=
  ∃ l : List V, ∃ hne : l ≠ [],
    l.head hne ∈ U ∧ l.getLast hne ∈ B ∧
      (∀ x ∈ l, ∃ hx : x ∈ W, b ⟨x, hx⟩ = true) ∧ l.IsChain G.Adj

@[grind =] theorem hasOpenVertexPath_iff {G : SimpleGraph V} {W U B : Finset V} {b : ↥W → Bool} :
    HasOpenVertexPath G W U B b ↔
      ∃ l : List V, ∃ hne : l ≠ [], l.head hne ∈ U ∧ l.getLast hne ∈ B ∧
        (∀ x ∈ l, ∃ hx : x ∈ W, b ⟨x, hx⟩ = true) ∧ l.IsChain G.Adj := Iff.rfl

@[simp] theorem hasOpenVertexPath_empty_window (G : SimpleGraph V) (U B : Finset V)
    (b : ↥(∅ : Finset V) → Bool) : ¬ HasOpenVertexPath G ∅ U B b :=
  fun ⟨l, hne, _, _, hopen, _⟩ ↦ Finset.notMem_empty _ (hopen (l.head hne) (List.head_mem hne)).1

@[simp] theorem hasOpenVertexPath_empty_target (G : SimpleGraph V) (W B : Finset V)
    (b : ↥W → Bool) : ¬ HasOpenVertexPath G W ∅ B b :=
  fun ⟨_, _, hh, _⟩ ↦ Finset.notMem_empty _ hh

@[simp] theorem hasOpenVertexPath_empty_boundary (G : SimpleGraph V) (W U : Finset V)
    (b : ↥W → Bool) : ¬ HasOpenVertexPath G W U ∅ b :=
  fun ⟨_, _, _, hl, _⟩ ↦ Finset.notMem_empty _ hl

theorem not_hasOpenVertexPath_of_disjoint_boundary {G : SimpleGraph V} {W U B : Finset V}
    (hdisj : Disjoint W B) (b : ↥W → Bool) : ¬ HasOpenVertexPath G W U B b :=
  fun ⟨l, hne, _, hl, ho, _⟩ ↦
    Finset.disjoint_left.mp hdisj (ho (l.getLast hne) (List.getLast_mem hne)).1 hl

theorem HasOpenVertexPath.mono_target {G : SimpleGraph V} {W U₁ U₂ B : Finset V} {b : ↥W → Bool}
    (hU : U₁ ⊆ U₂) (h : HasOpenVertexPath G W U₁ B b) : HasOpenVertexPath G W U₂ B b :=
  let ⟨l, hne, hh, hl, ho, hc⟩ := h; ⟨l, hne, hU hh, hl, ho, hc⟩

theorem HasOpenVertexPath.mono_boundary {G : SimpleGraph V} {W U B₁ B₂ : Finset V} {b : ↥W → Bool}
    (hB : B₁ ⊆ B₂) (h : HasOpenVertexPath G W U B₁ b) : HasOpenVertexPath G W U B₂ b :=
  let ⟨l, hne, hh, hl, ho, hc⟩ := h; ⟨l, hne, hh, hB hl, ho, hc⟩

theorem HasOpenVertexPath.mono_graph {G₁ G₂ : SimpleGraph V} {W U B : Finset V} {b : ↥W → Bool}
    (hG : G₁ ≤ G₂) (h : HasOpenVertexPath G₁ W U B b) : HasOpenVertexPath G₂ W U B b :=
  let ⟨l, hne, hh, hl, ho, hc⟩ := h; ⟨l, hne, hh, hl, ho, hc.imp fun _ _ hab ↦ hG hab⟩

theorem HasOpenVertexPath.symm {G : SimpleGraph V} {W U B : Finset V} {b : ↥W → Bool}
    (h : HasOpenVertexPath G W U B b) : HasOpenVertexPath G W B U b :=
  let ⟨l, hne, hh, hl, ho, hc⟩ := h
  ⟨l.reverse, by simpa using hne, by simpa [List.head_reverse] using hl,
    by simpa [List.getLast_reverse] using hh, fun x hx ↦ ho x (List.mem_reverse.mp hx),
    (List.isChain_reverse.mpr hc).imp fun _ _ hab ↦ hab.symm⟩

/-- On the empty graph `⊥`, an open path from `U` to `B` exists iff `U ∩ B ∩ W` contains an open
vertex. -/
theorem hasOpenVertexPath_bot_iff {W U B : Finset V} {b : ↥W → Bool} :
    HasOpenVertexPath (⊥ : SimpleGraph V) W U B b ↔
      ∃ v : ↥W, v.1 ∈ U ∧ v.1 ∈ B ∧ b v = true := by
  refine ⟨?_, fun ⟨v, hvU, hvB, hbv⟩ ↦ ⟨[v.1], by simp, by simpa using hvU, by simpa using hvB,
    fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact ⟨v.2, hbv⟩, List.IsChain.singleton v.1⟩⟩
  rintro ⟨l, hne, hhead, hlast, hopen, hch⟩
  match l, hne, hch with
  | [], hne, _ => exact (hne rfl).elim
  | [a], _, _ =>
    obtain ⟨haW, hab⟩ := hopen a (by simp)
    exact ⟨⟨a, haW⟩, by simpa using hhead, by simpa using hlast, hab⟩
  | _ :: _ :: _, _, hch => exact (List.isChain_cons_cons.mp hch).1.elim

private lemma exists_prefix_before_mem {G : SimpleGraph V} {v : V} :
    ∀ {l : List V} (hne : l ≠ []), l.IsChain G.Adj → l.head hne ≠ v → v ∈ l →
      ∃ p : List V, ∃ hp : p ≠ [], p.head hp = l.head hne ∧ G.Adj (p.getLast hp) v ∧
        (∀ x ∈ p, x ∈ l ∧ x ≠ v) ∧ p.IsChain G.Adj
  | [], hne, _, _, _ => (hne rfl).elim
  | [_], _, _, hne_a, hv => (hne_a (List.mem_singleton.mp hv).symm).elim
  | a :: b :: t, _, hch, hne_a, hv => by
    have ha_ne : a ≠ v := by simpa using hne_a
    obtain ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hch
    by_cases hbv : b = v
    · subst hbv; exact ⟨[a], by simp, by simp, by simpa using hab,
        fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact ⟨by simp, ha_ne⟩,
        List.IsChain.singleton a⟩
    · obtain ⟨p', hp', hh', hl', hm', hc'⟩ := exists_prefix_before_mem (by simp) hbt
        (by simpa using hbv) ((List.mem_cons.mp hv).resolve_left ha_ne.symm)
      refine ⟨a :: p', by simp, by simp, by simpa [List.getLast_cons hp'] using hl',
        fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ by rw [h]; exact ⟨by simp, ha_ne⟩)
          fun h ↦ ⟨List.mem_cons_of_mem a (hm' x h).1, (hm' x h).2⟩, ?_⟩
      cases hp_eq : p' with
      | nil => exact (hp' hp_eq).elim
      | cons c _ =>
        exact List.isChain_cons_cons.mpr ⟨(by simpa [hp_eq] using hh' : c = b) ▸ hab, hp_eq ▸ hc'⟩

private lemma isChain_append_singleton {G : SimpleGraph V} {v : V} :
    ∀ {l : List V} (hne : l ≠ []), l.IsChain G.Adj → G.Adj (l.getLast hne) v →
      (l ++ [v]).IsChain G.Adj
  | [], hne, _, _ => (hne rfl).elim
  | [_], _, _, hadj => List.isChain_cons_cons.mpr ⟨by simpa using hadj, List.IsChain.singleton v⟩
  | _ :: b :: t, _, hch, hadj =>
    let ⟨hab, hbt⟩ := List.isChain_cons_cons.mp hch
    List.isChain_cons_cons.mpr ⟨hab,
      isChain_append_singleton (l := b :: t) (by simp) hbt (by simpa using hadj)⟩

private lemma open_lift_erase [DecidableEq V] {W : Finset V} {v : V} (t : Bool)
    {b' : ↥(W.erase v) → Bool} {x : V} (hx : ∃ hx' : x ∈ W.erase v, b' ⟨x, hx'⟩ = true) :
    ∃ hxW : x ∈ W, extendSiteBool v t b' ⟨x, hxW⟩ = true :=
  let ⟨hx', ht⟩ := hx
  ⟨Finset.mem_of_mem_erase hx',
    by rw [extendSiteBool_of_ne t b' (Finset.ne_of_mem_erase hx')]; exact ht⟩

private lemma open_restrict_erase [DecidableEq V] {W : Finset V} {v : V} (t : Bool)
    {b' : ↥(W.erase v) → Bool} {x : V} (hxv : x ≠ v)
    (hx : ∃ hxW : x ∈ W, extendSiteBool v t b' ⟨x, hxW⟩ = true) :
    ∃ hx' : x ∈ W.erase v, b' ⟨x, hx'⟩ = true :=
  let ⟨hxW, ht⟩ := hx
  ⟨Finset.mem_erase.mpr ⟨hxv, hxW⟩, by rwa [extendSiteBool_of_ne t b' hxv] at ht⟩

/-- 1-vertex conditioning (`b v = false`): closing `v ∈ W` removes `v` from both `W` and `B`. -/
theorem hasOpenVertexPath_extendSiteBool_false_iff [DecidableEq V] (G : SimpleGraph V)
    {W U B : Finset V} {v : V} (hv : v ∈ W) (b' : ↥(W.erase v) → Bool) :
    HasOpenVertexPath G W U B (extendSiteBool v false b') ↔
      HasOpenVertexPath G (W.erase v) U (B.erase v) b' := by
  refine ⟨fun ⟨l, hne, hh, hl, ho, hc⟩ ↦ ?_, fun ⟨l, hne, hh, hl, ho, hc⟩ ↦
    ⟨l, hne, hh, Finset.mem_of_mem_erase hl, fun x hx ↦ open_lift_erase false (ho x hx), hc⟩⟩
  have hvn : v ∉ l := fun hvl ↦
    Bool.false_ne_true ((extendSiteBool_self hv false b').symm.trans (ho v hvl).2)
  exact ⟨l, hne, hh, Finset.mem_erase.mpr ⟨fun h ↦ hvn (h ▸ List.getLast_mem hne), hl⟩,
    fun x hx ↦ open_restrict_erase false (fun h ↦ hvn (h ▸ hx)) (ho x hx), hc⟩

/-- 1-vertex conditioning (`b v = true`, `v ∈ U ∩ B ∩ W`): length-0 open path `[v]`. -/
theorem hasOpenVertexPath_extendSiteBool_true_of_mem [DecidableEq V] (G : SimpleGraph V)
    {W U B : Finset V} {v : V} (hvW : v ∈ W) (hvU : v ∈ U) (hvB : v ∈ B)
    (b' : ↥(W.erase v) → Bool) : HasOpenVertexPath G W U B (extendSiteBool v true b') :=
  ⟨[v], by simp, by simpa using hvU, by simpa using hvB, fun x hx ↦ by
    rw [List.mem_singleton.mp hx]; exact ⟨hvW, extendSiteBool_self hvW true b'⟩,
    List.IsChain.singleton v⟩

/-- 1-vertex conditioning (`b v = true`, `v ∈ W ∩ B`, `v ∉ U`): opening `v` adds its neighbors
`neighborCells G (W.erase v) v` to the reduced boundary `B.erase v`. -/
theorem hasOpenVertexPath_extendSiteBool_true_iff [DecidableEq V] (G : SimpleGraph V)
    {W U B : Finset V} {v : V} (hvW : v ∈ W) (hvB : v ∈ B) (hvU : v ∉ U)
    (b' : ↥(W.erase v) → Bool) :
    HasOpenVertexPath G W U B (extendSiteBool v true b') ↔
      HasOpenVertexPath G (W.erase v) U ((B.erase v) ∪ neighborCells G (W.erase v) v) b' := by
  constructor
  · rintro ⟨l, hne, hh, hl, ho, hc⟩
    by_cases hvl : v ∈ l
    · obtain ⟨p, hp, hph, hpa, hpm, hpc⟩ :=
        exists_prefix_before_mem hne hc (fun h ↦ hvU (by rw [← h]; exact hh)) hvl
      have hlm := hpm (p.getLast hp) (List.getLast_mem hp)
      exact ⟨p, hp, hph ▸ hh, Finset.mem_union_right _
        (mem_neighborCells.mpr ⟨Finset.mem_erase.mpr ⟨hlm.2, (ho _ hlm.1).1⟩, hpa.symm⟩),
        fun x hx ↦ open_restrict_erase true (hpm x hx).2 (ho x (hpm x hx).1), hpc⟩
    · exact ⟨l, hne, hh, Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨fun h ↦ hvl (h ▸ List.getLast_mem hne), hl⟩),
        fun x hx ↦ open_restrict_erase true (fun h ↦ hvl (h ▸ hx)) (ho x hx), hc⟩
  · rintro ⟨l, hne, hh, hl, ho, hc⟩
    rcases Finset.mem_union.mp hl with hB' | hN
    · exact ⟨l, hne, hh, Finset.mem_of_mem_erase hB', fun x hx ↦ open_lift_erase true (ho x hx), hc⟩
    · exact ⟨l ++ [v], by simp, by simpa [List.head_append_of_ne_nil hne] using hh,
        by simpa using hvB, fun x hx ↦ (List.mem_append.mp hx).elim
          (fun hxl ↦ open_lift_erase true (ho x hxl))
          fun hxv ↦ by rw [List.mem_singleton.mp hxv]; exact ⟨hvW, extendSiteBool_self hvW true b'⟩,
        isChain_append_singleton hne hc (mem_neighborCells.mp hN).2.symm⟩

/-- Exact 1-vertex peeling recursion for the Bernoulli connection probability
`cellBernoulliProb p W {b | HasOpenVertexPath G W U B b}` at `v ∈ W ∩ B`. -/
theorem cellBernoulliProb_hasOpenVertexPath_eq_of_mem [DecidableEq V] (G : SimpleGraph V)
    (p : V → ℝ) {W U B : Finset V} {v : V} (hvW : v ∈ W) (hvB : v ∈ B) :
    cellBernoulliProb p W {b | HasOpenVertexPath G W U B b} =
      (1 - p v) *
          cellBernoulliProb p (W.erase v) {b' | HasOpenVertexPath G (W.erase v) U (B.erase v) b'} +
        p v * (if v ∈ U then 1 else cellBernoulliProb p (W.erase v)
          {b' | HasOpenVertexPath G (W.erase v) U
            ((B.erase v) ∪ neighborCells G (W.erase v) v) b'}) := by
  rw [cellBernoulliProb_eq_add_erase p hvW]
  congr 1
  · congr 1; exact cellBernoulliProb_congr (Set.ext fun b' ↦
      hasOpenVertexPath_extendSiteBool_false_iff G hvW b')
  · congr 1; by_cases hvU : v ∈ U
    · simp only [hvU, ↓reduceIte]
      rw [cellBernoulliProb_congr (E₂ := Set.univ) (eq_univ_of_forall fun b' ↦
        hasOpenVertexPath_extendSiteBool_true_of_mem G hvW hvU hvB b'), cellBernoulliProb_univ]
    · simp only [hvU, ↓reduceIte]
      exact cellBernoulliProb_congr (Set.ext fun b' ↦
        hasOpenVertexPath_extendSiteBool_true_iff G hvW hvB hvU b')

end OpenVertexPath

/-! ### Finite-partition disagreement peeling inequality -/

section AtomCoupling

private lemma abs_integral_sub_integral_le_of_atom_lower_bound {α : Type*} [MeasurableSpace α]
    {ρ₁ ρ₂ : Measure α} [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {x₀ : α} (hx₀ : MeasurableSet ({x₀} : Set α)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : c ≤ ρ₁.real {x₀}) (h2 : c ≤ ρ₂.real {x₀})
    {g₁ g₂ : α → ℝ} (hg₁ : Integrable g₁ ρ₁) (hg₂ : Integrable g₂ ρ₂)
    {M₀ M₁ : ℝ} (hM₀ : |g₁ x₀ - g₂ x₀| ≤ M₀) (hM₁ : ∀ x y, |g₁ x - g₂ y| ≤ M₁) :
    |(∫ x, g₁ x ∂ρ₁) - (∫ x, g₂ x ∂ρ₂)| ≤ c * M₀ + (1 - c) * M₁ := by
  let s : Set α := {x₀}
  have hsing (ρ : Measure α) [IsProbabilityMeasure ρ] (g : α → ℝ) :
      ∫ x in s, g x ∂ρ = ρ.real s * g x₀ := by
    rw [setIntegral_congr_fun hx₀ fun _ hx ↦ congrArg g (mem_singleton_iff.mp hx),
      setIntegral_const, smul_eq_mul]
  have hcompl (ρ : Measure α) [IsProbabilityMeasure ρ] : ρ.real s + ρ.real sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hx₀, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hset {ρ : Measure α} [IsProbabilityMeasure ρ] {f : α → ℝ} (hf : Integrable f ρ)
      {a M : ℝ} (hb : ∀ x, |a - f x| ≤ M) :
      |ρ.real sᶜ * a - ∫ x in sᶜ, f x ∂ρ| ≤ ρ.real sᶜ * M := by
    rw [show ρ.real sᶜ * a - ∫ x in sᶜ, f x ∂ρ = ∫ x in sᶜ, (a - f x) ∂ρ by
      rw [integral_sub (integrable_const a) hf.integrableOn, setIntegral_const, smul_eq_mul],
      ← Real.norm_eq_abs]
    have hle := norm_integral_le_of_norm_le_const (μ := ρ.restrict sᶜ) (C := M)
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hb x)
    rw [show (ρ.restrict sᶜ).real univ = ρ.real sᶜ by
      rw [measureReal_def, measureReal_def, Measure.restrict_apply_univ]] at hle; linarith
  set α₁ := ρ₁.real s - c; set α₂ := ρ₂.real s - c; set q := 1 - c
  set r₁ := ρ₁.real sᶜ; set r₂ := ρ₂.real sᶜ
  set J₁ := ∫ x in sᶜ, g₁ x ∂ρ₁; set J₂ := ∫ x in sᶜ, g₂ x ∂ρ₂
  set I₁ := α₁ * g₁ x₀ + J₁; set I₂ := α₂ * g₂ x₀ + J₂
  have hα₁ : 0 ≤ α₁ := sub_nonneg.mpr h1; have hα₂ : 0 ≤ α₂ := sub_nonneg.mpr h2
  have hr₁ : 0 ≤ r₁ := measureReal_nonneg; have hr₂ : 0 ≤ r₂ := measureReal_nonneg
  have hq : 0 ≤ q := sub_nonneg.mpr hc1
  have hq₁ : α₁ + r₁ = q := by linarith [hcompl ρ₁]
  have hq₂ : α₂ + r₂ = q := by linarith [hcompl ρ₂]
  have hint₁ : ∫ x, g₁ x ∂ρ₁ = c * g₁ x₀ + I₁ := by
    rw [← integral_add_compl hx₀ hg₁, hsing ρ₁ g₁]; dsimp only [I₁, α₁]; ring
  have hint₂ : ∫ x, g₂ x ∂ρ₂ = c * g₂ x₀ + I₂ := by
    rw [← integral_add_compl hx₀ hg₂, hsing ρ₂ g₂]; dsimp only [I₂, α₂]; ring
  have hI : |I₁ - I₂| ≤ q * M₁ := by
    by_cases hq0 : q = 0
    · have hρ0 (ρ : Measure α) [IsProbabilityMeasure ρ] (hr : ρ.real sᶜ = 0) : ρ sᶜ = 0 := by
        simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top ρ sᶜ] using hr
      have hJ₁ : J₁ = 0 := by simp [J₁, Measure.restrict_eq_zero.mpr (hρ0 ρ₁ (by linarith))]
      have hJ₂ : J₂ = 0 := by simp [J₂, Measure.restrict_eq_zero.mpr (hρ0 ρ₂ (by linarith))]
      have : α₁ = 0 := by linarith
      have : α₂ = 0 := by linarith
      simp [I₁, I₂, hJ₁, hJ₂, hq0, ‹α₁ = 0›, ‹α₂ = 0›]
    · have habs {a x M : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ M) : |a * x| ≤ a * M := by
        rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hx ha
      have ha4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
        linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
      have hR (x : α) : |r₂ * g₁ x - J₂| ≤ r₂ * M₁ := hset hg₂ (hM₁ x)
      have hL : |J₁ - r₁ * g₂ x₀| ≤ r₁ * M₁ := by
        rw [abs_sub_comm]; exact hset hg₁ fun x ↦ by rw [abs_sub_comm]; exact hM₁ x x₀
      have hX : |r₂ * J₁ - r₁ * J₂| ≤ r₁ * r₂ * M₁ := by
        rw [abs_sub_comm, show r₂ * J₁ = ∫ x in sᶜ, (r₂ * g₁ x) ∂ρ₁ by rw [integral_const_mul]]
        linarith [hset (hg₁.const_mul r₂) (a := J₂) (M := r₂ * M₁)
          fun x ↦ by rw [abs_sub_comm]; exact hR x]
      have hdec : q * (I₁ - I₂) = α₁ * α₂ * (g₁ x₀ - g₂ x₀) + α₁ * (r₂ * g₁ x₀ - J₂) +
          α₂ * (J₁ - r₁ * g₂ x₀) + (r₂ * J₁ - r₁ * J₂) := by
        linear_combination -I₁ * hq₂ + I₂ * hq₁
      refine le_of_mul_le_mul_left ?_ (lt_of_le_of_ne hq (Ne.symm hq0))
      calc q * |I₁ - I₂| = |q * (I₁ - I₂)| := by rw [abs_mul, abs_of_nonneg hq]
        _ ≤ α₁ * α₂ * M₁ + α₁ * (r₂ * M₁) + α₂ * (r₁ * M₁) + r₁ * r₂ * M₁ := by
            rw [hdec]; linarith [ha4 (α₁ * α₂ * (g₁ x₀ - g₂ x₀)) (α₁ * (r₂ * g₁ x₀ - J₂))
              (α₂ * (J₁ - r₁ * g₂ x₀)) (r₂ * J₁ - r₁ * J₂),
              habs (mul_nonneg hα₁ hα₂) (hM₁ x₀ x₀), habs hα₁ (hR x₀), habs hα₂ hL]
        _ = (α₁ + r₁) * (α₂ + r₂) * M₁ := by ring
        _ = q * (q * M₁) := by rw [hq₁, hq₂]; ring
  calc |(∫ x, g₁ x ∂ρ₁) - (∫ x, g₂ x ∂ρ₂)|
      = |c * (g₁ x₀ - g₂ x₀) + (I₁ - I₂)| := by rw [hint₁, hint₂]; ring_nf
    _ ≤ c * |g₁ x₀ - g₂ x₀| + |I₁ - I₂| := by
        simpa [abs_mul, abs_of_nonneg hc0] using abs_add_le (c * (g₁ x₀ - g₂ x₀)) (I₁ - I₂)
    _ ≤ c * M₀ + q * M₁ := add_le_add (mul_le_mul_of_nonneg_left hM₀ hc0) hI

private lemma abs_integral_sub_integral_le_of_forall {α : Type*} [MeasurableSpace α]
    {P₁ P₂ : Measure α} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : α → ℝ} (hf₁ : Integrable f P₁) (hf₂ : Integrable f P₂) {M : ℝ}
    (hM : ∀ x y, |f x - f y| ≤ M) : |(∫ x, f x ∂P₁) - (∫ y, f y ∂P₂)| ≤ M := by
  have h1 : ∀ (P : Measure α) [IsProbabilityMeasure P] (c : ℝ), ∫ _ : α, c ∂P = c := fun P _ c ↦ by
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  rw [show (∫ x, f x ∂P₁) - (∫ y, f y ∂P₂) = ∫ x, (f x - ∫ y, f y ∂P₂) ∂P₁ by
      rw [integral_sub hf₁ (integrable_const _), h1], ← Real.norm_eq_abs]
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const (μ := P₁) (C := M)
    (f := fun x ↦ f x - ∫ y, f y ∂P₂) (Filter.Eventually.of_forall fun x ↦ by
      rw [show f x - ∫ y, f y ∂P₂ = ∫ y, (f x - f y) ∂P₂ by
        rw [integral_sub (integrable_const _) hf₂, h1]]
      simpa [measureReal_def] using norm_integral_le_of_norm_le_const (μ := P₂) (C := M)
        (f := fun y ↦ f x - f y)
        (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hM x y))

end AtomCoupling

section DisagreementCoupling
variable {V S : Type*}

private lemma cellBernoulliProb_occ_nonneg [MeasurableSpace S] (z : ℝ≥0) (ν : Measure S)
    (C : V → Set S) (W : Finset V) (E : Set (↥W → Bool)) :
    0 ≤ cellBernoulliProb (cellOccProb z ν C) W E :=
  cellBernoulliProb_nonneg (fun v _ ↦ ⟨cellOccProb_nonneg z ν C v, cellOccProb_le_one z ν C v⟩) E

private lemma window_concat_of_subset [Bornology S] {A B : Set S} (h : B ⊆ A)
    (ω γ : PointConfig S) : (PointConfig.concat A ω γ).window B = ω.window B := by
  ext x; simp only [PointConfig.pts_window, PointConfig.pts_concat, mem_inter_iff, mem_union,
    mem_compl_iff]; have := @h x; tauto

private lemma disjoint_window_cell_compl [Bornology S] {C : V → Set S} {W : Finset V} {v : V}
    (hv : v ∈ W) (η γ : PointConfig S) :
    Disjoint (η.window (C v)).pts (γ.window (cellUnion C W)ᶜ).pts := by
  rw [PointConfig.pts_window, PointConfig.pts_window]
  exact disjoint_left.mpr fun _ h1 h2 ↦ h2.2 (subset_cellUnion hv h1.2)

private lemma window_compl_erase_concat [DecidableEq V] [Bornology S] {C : V → Set S}
    (hC_disj : Pairwise (Disjoint on C)) {W : Finset V} {v : V} (hv : v ∈ W) (η γ : PointConfig S) :
    (PointConfig.concat (cellUnion C W) η γ).window (cellUnion C (W.erase v))ᶜ =
      (η.window (C v)).union (γ.window (cellUnion C W)ᶜ) := by
  ext y
  simp only [PointConfig.pts_window, PointConfig.pts_concat, PointConfig.pts_union,
    mem_inter_iff, mem_union, mem_compl_iff]
  have hun := cellUnion_union_erase C hv; have hd := disjoint_cell_cellUnion_erase hC_disj v W
  exact ⟨fun ⟨h, h'⟩ ↦ h.elim (fun ⟨hη, hW⟩ ↦
      Or.inl ⟨hη, (hun ▸ hW : y ∈ C v ∪ cellUnion C (W.erase v)).resolve_right h'⟩) Or.inr,
    fun h ↦ h.elim
      (fun ⟨hη, hv'⟩ ↦ ⟨Or.inl ⟨hη, subset_cellUnion hv hv'⟩, fun h ↦ hd.le_bot ⟨hv', h⟩⟩)
      fun ⟨hγ, hWc⟩ ↦ ⟨Or.inr ⟨hγ, hWc⟩, fun h ↦ hWc (cellUnion_mono (Finset.erase_subset v W) h)⟩⟩

private lemma matchesOutsideBoundary_erase_same [DecidableEq V] [Bornology S]
    {C : V → Set S} (hC_disj : Pairwise (Disjoint on C)) {φ : S → S → ℝ≥0∞}
    {W B : Finset V} {v : V} (hv : v ∈ W) {γ₁ γ₂ : PointConfig S}
    (hmatch : MatchesOutsideBoundary C φ W B γ₁ γ₂) (η : PointConfig S) :
    MatchesOutsideBoundary C φ (W.erase v) (B.erase v)
      (PointConfig.concat (cellUnion C W) η γ₁) (PointConfig.concat (cellUnion C W) η γ₂) := by
  intro u hu huB x hx
  rw [window_compl_erase_concat hC_disj hv η γ₁, window_compl_erase_concat hC_disj hv η γ₂,
    insertionPairEnergy_union_disjoint φ x (disjoint_window_cell_compl hv η γ₁),
    insertionPairEnergy_union_disjoint φ x (disjoint_window_cell_compl hv η γ₂),
    hmatch u (Finset.mem_of_mem_erase hu)
      (fun h ↦ huB (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hu, h⟩)) x hx]

private lemma matchesOutsideBoundary_erase_diff [DecidableEq V] [Bornology S]
    {G : SimpleGraph V} {C : V → Set S} (hC_disj : Pairwise (Disjoint on C))
    {φ : S → S → ℝ≥0∞} (hφ_graph : PairPotentialRespectsGraph G C φ)
    {W B : Finset V} {v : V} (hv : v ∈ W) {γ₁ γ₂ : PointConfig S}
    (hmatch : MatchesOutsideBoundary C φ W B γ₁ γ₂) (η₁ η₂ : PointConfig S) :
    MatchesOutsideBoundary C φ (W.erase v) ((B.erase v) ∪ neighborCells G (W.erase v) v)
      (PointConfig.concat (cellUnion C W) η₁ γ₁) (PointConfig.concat (cellUnion C W) η₂ γ₂) := by
  intro u hu huB x hx
  have huv : u ≠ v := Finset.ne_of_mem_erase hu
  have huB' : u ∉ B := fun h ↦ huB (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huv, h⟩))
  have hnadj : ¬ G.Adj u v :=
    fun h ↦ huB (Finset.mem_union_right _ (mem_neighborCells.mpr ⟨hu, h.symm⟩))
  have hzero (η : PointConfig S) : insertionPairEnergy φ x (η.window (C v)) = 0 := by
    rw [insertionPairEnergy_def, tsum_eq_zero_iff]; intro y
    have hy : y.1 ∈ η.pts ∩ C v := by simpa [PointConfig.pts_window] using y.2
    exact hφ_graph huv hnadj x hx y.1 hy.2
  rw [window_compl_erase_concat hC_disj hv η₁ γ₁, window_compl_erase_concat hC_disj hv η₂ γ₂,
    insertionPairEnergy_union_disjoint φ x (disjoint_window_cell_compl hv η₁ γ₁),
    insertionPairEnergy_union_disjoint φ x (disjoint_window_cell_compl hv η₂ γ₂),
    hzero η₁, hzero η₂, zero_add, zero_add, hmatch u (Finset.mem_of_mem_erase hu) huB' x hx]

private lemma isProbabilityMeasure_map_window [PseudoMetricSpace S] [MeasurableSpace S]
    {μ : Measure (PointConfig S)} [IsProbabilityMeasure μ] {Λ : Set S} (hΛ : MeasurableSet Λ) :
    IsProbabilityMeasure (μ.map (PointConfig.window Λ)) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_window_of_measurableSet hΛ).aemeasurable).mpr inferInstance

private lemma probTvDist_map_window_le_of_forall [PseudoMetricSpace S] [MeasurableSpace S]
    {P₁ P₂ : Measure (PointConfig S)} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {ΛU : Set S} (hΛU : MeasurableSet ΛU) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ E, MeasurableSet E →
      |P₁.real (PointConfig.window ΛU ⁻¹' E) - P₂.real (PointConfig.window ΛU ⁻¹' E)| ≤ M) :
    probTvDist (P₁.map (PointConfig.window ΛU)) (P₂.map (PointConfig.window ΛU)) ≤ M := by
  have := isProbabilityMeasure_map_window (μ := P₁) hΛU
  have := isProbabilityMeasure_map_window (μ := P₂) hΛU
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun E ↦ ?_
  by_cases hE : MeasurableSet E
  · have hwU := measurable_window_of_measurableSet (S := S) hΛU
    rw [ciSup_pos hE, measureReal_def, measureReal_def, Measure.map_apply hwU hE,
      Measure.map_apply hwU hE, ← measureReal_def, ← measureReal_def]
    exact hb E hE
  · simp [hE, hM]

variable [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]

private lemma ae_window_eq_self_gibbsSpecMeasure (ν : Measure S) [SigmaFinite ν]
    (φ : S → S → ℝ≥0∞) (z β : ℝ≥0) {Λ : Set S} (hΛ : MeasurableSet Λ) (γ : PointConfig S) :
    ∀ᵐ ω ∂gibbsSpecMeasure ν φ z β Λ γ, ω.window Λ = ω := by
  have hset : MeasurableSet {ω : PointConfig S | ω.window Λ = ω} :=
    measurableSet_eq_fun (measurable_window_of_measurableSet hΛ) measurable_id
  have h0 : windowPoissonConfigMeasure z ν Λ {ω : PointConfig S | ω.window Λ = ω}ᶜ = 0 :=
    (prob_compl_eq_zero_iff hset).mpr (windowPoissonConfigMeasure_window_eq_self z ν hΛ)
  rw [ae_iff, show {a : PointConfig S | ¬ a.window Λ = a} = {ω | ω.window Λ = ω}ᶜ from rfl,
    gibbsSpecMeasure_def, withDensity_apply _ hset.compl, Measure.restrict_eq_zero.mpr h0,
    lintegral_zero_measure]

private def peeledCondProb [DecidableEq V] (ν : Measure S) [SigmaFinite ν] (φ : S → S → ℝ≥0∞)
    (z β : ℝ≥0) (C : V → Set S) (W U : Finset V) (v : V) (E : Set (PointConfig S))
    (γ η : PointConfig S) : ℝ :=
  (∫⁻ ω, E.indicator (1 : PointConfig S → ℝ≥0∞)
      (((PointConfig.concat (cellUnion C (W.erase v)) ω
        (PointConfig.concat (cellUnion C W) (η.window (C v)) γ)).window
          (cellUnion C W)).window (cellUnion C U))
    ∂gibbsSpecMeasure ν φ z β (cellUnion C (W.erase v))
      (PointConfig.concat (cellUnion C W) (η.window (C v)) γ)).toReal

section ProperAtomless
variable (ν : Measure S) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]

private lemma gibbsSpecMeasure_map_window_singleton_empty_ge {φ : S → S → ℝ≥0∞}
    (hφ_symm : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
    (z β : ℝ≥0) {Δ Λ : Set S} (hΔ : MeasurableSet Δ) (hΛ : MeasurableSet Λ)
    (hΔΛ : Δ ⊆ Λ) (hνΛ : ν Λ ≠ ⊤) (γ : PointConfig S) :
    expNegENNReal ((z : ℝ≥0∞) * ν Δ) ≤
      ((gibbsSpecMeasure ν φ z β Λ γ).map (PointConfig.window Δ)) {PointConfig.empty} := by
  have := isProbabilityMeasure_gibbsSpecMeasure ν hφ_meas z β hΛ hνΛ γ
  let A : Set (PointConfig S) := PointConfig.window Δ ⁻¹' {PointConfig.empty}
  have hA : MeasurableSet A :=
    (measurableSet_singleton _).preimage (measurable_window_of_measurableSet hΔ)
  have hcons := lintegral_gibbsSpecMeasure_consistency ν hφ_symm hφ_meas z β hΔ hΛ hΔΛ hνΛ γ
    (f := A.indicator 1) (measurable_one.indicator hA)
  have hrhs : ∫⁻ η, A.indicator (1 : PointConfig S → ℝ≥0∞) (PointConfig.concat Λ η γ)
      ∂gibbsSpecMeasure ν φ z β Λ γ =
      ((gibbsSpecMeasure ν φ z β Λ γ).map (PointConfig.window Δ)) {PointConfig.empty} := by
    rw [Measure.map_apply (measurable_window_of_measurableSet hΔ) (measurableSet_singleton _),
      ← lintegral_indicator_one hA]
    exact lintegral_congr fun η ↦ indicator_one_eq_iff (by simp [A, window_concat_of_subset hΔΛ])
  rw [hrhs] at hcons; rw [← hcons]
  calc expNegENNReal ((z : ℝ≥0∞) * ν Δ)
      = ∫⁻ _, expNegENNReal ((z : ℝ≥0∞) * ν Δ) ∂gibbsSpecMeasure ν φ z β Λ γ := by simp
    _ ≤ _ := lintegral_mono fun η ↦ by
        rw [show (∫⁻ ω, A.indicator (1 : PointConfig S → ℝ≥0∞)
            (PointConfig.concat Δ ω (PointConfig.concat Λ η γ))
            ∂gibbsSpecMeasure ν φ z β Δ (PointConfig.concat Λ η γ)) =
            gibbsSpecMeasure ν φ z β Δ (PointConfig.concat Λ η γ) A by
          rw [← lintegral_indicator_one hA]
          exact lintegral_congr fun ω ↦
            indicator_one_eq_iff (by simp [A, window_concat_of_subset Subset.rfl])]
        exact (gibbsSpecMeasure_singleton_empty ν φ z β hΔ _).trans
          (measure_mono fun ω hω ↦ by simp [A, mem_singleton_iff.mp hω])

private lemma peeledCondProb_props [DecidableEq V] {φ : S → S → ℝ≥0∞}
    (hφ_symm : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
    {C : V → Set S} (hC_disj : Pairwise (Disjoint on C)) (hC_meas : ∀ v, MeasurableSet (C v))
    (z β : ℝ≥0) {W : Finset V} (U : Finset V) {v : V} (hvW : v ∈ W)
    (hC_fin : ∀ u ∈ W, ν (C u) ≠ ⊤) {E : Set (PointConfig S)} (hE : MeasurableSet E)
    (γ : PointConfig S) :
    let Λ := cellUnion C W; let Λ' := cellUnion C (W.erase v); let Λv := C v
    let ΛU := cellUnion C U; let gf := peeledCondProb ν φ z β C W U v E γ
    Integrable gf ((gibbsSpecMeasure ν φ z β Λ γ).map (PointConfig.window Λv)) ∧
    (∀ η, 0 ≤ gf η ∧ gf η ≤ 1) ∧
    (gibbsSpecMeasure ν φ z β Λ γ).real (PointConfig.window ΛU ⁻¹' E) =
      ∫ η, gf η ∂((gibbsSpecMeasure ν φ z β Λ γ).map (PointConfig.window Λv)) ∧
    gf PointConfig.empty =
      (gibbsSpecMeasure ν φ z β Λ' (PointConfig.concat Λ PointConfig.empty γ)).real
        (PointConfig.window ΛU ⁻¹' E) ∧
    (v ∉ U → ∀ η, gf η =
      (gibbsSpecMeasure ν φ z β Λ' (PointConfig.concat Λ (η.window Λv) γ)).real
        (PointConfig.window ΛU ⁻¹' E)) := by
  intro Λ Λ' Λv ΛU gf
  have hcm (T : Finset V) : MeasurableSet (cellUnion C T) :=
    measurableSet_cellUnion fun u _ ↦ hC_meas u
  have hΛ : MeasurableSet Λ := hcm W; have hΛ' : MeasurableSet Λ' := hcm (W.erase v)
  have hΛv : MeasurableSet Λv := hC_meas v; have hΛU : MeasurableSet ΛU := hcm U
  have hΛ'_sub : Λ' ⊆ Λ := cellUnion_mono (Finset.erase_subset v W)
  have hνΛ : ν Λ ≠ ⊤ := measure_cellUnion_ne_top hC_fin
  have hνΛ' : ν Λ' ≠ ⊤ := measure_cellUnion_ne_top fun u hu ↦ hC_fin u (Finset.mem_of_mem_erase hu)
  have := isProbabilityMeasure_gibbsSpecMeasure ν hφ_meas z β hΛ hνΛ γ
  have := isProbabilityMeasure_map_window (μ := gibbsSpecMeasure ν φ z β Λ γ) hΛv
  let mw {Λ₀ : Set S} (hΛ₀ : MeasurableSet Λ₀) := measurable_window_of_measurableSet (S := S) hΛ₀
  let f₀ : PointConfig S × PointConfig S → ℝ≥0∞ :=
    fun p ↦ E.indicator 1 (((PointConfig.concat Λ' p.1 p.2).window Λ).window ΛU)
  have hf₀ : Measurable f₀ := (measurable_one.indicator hE).comp
    ((mw hΛU).comp ((mw hΛ).comp (measurable_concat_of_measurableSet hΛ')))
  let Gf (η : PointConfig S) : ℝ≥0∞ :=
    ∫⁻ ω, f₀ (ω, PointConfig.concat Λ (η.window Λv) γ)
      ∂gibbsSpecMeasure ν φ z β Λ' (PointConfig.concat Λ (η.window Λv) γ)
  have hGf_meas : Measurable Gf :=
    (measurable_lintegral_gibbsSpecMeasure ν hφ_meas z β hΛ' hf₀).comp
      ((measurable_concat_of_measurableSet hΛ).comp ((mw hΛv).prodMk measurable_const))
  have hGf_le (η : PointConfig S) : Gf η ≤ 1 := by
    have := isProbabilityMeasure_gibbsSpecMeasure ν hφ_meas z β hΛ' hνΛ'
      (PointConfig.concat Λ (η.window Λv) γ)
    exact (lintegral_mono fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq (by simp)
  have hbd (η : PointConfig S) : 0 ≤ gf η ∧ gf η ≤ 1 :=
    ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_mono ENNReal.one_ne_top (hGf_le η)).trans_eq ENNReal.toReal_one⟩
  have htoReal (η : PointConfig S)
      (hconc : ∀ ω, ω.window Λ' = ω →
        ((PointConfig.concat Λ' ω (PointConfig.concat Λ (η.window Λv) γ)).window Λ).window ΛU =
          ω.window ΛU) :
      gf η = (gibbsSpecMeasure ν φ z β Λ' (PointConfig.concat Λ (η.window Λv) γ)).real
        (PointConfig.window ΛU ⁻¹' E) := by
    rw [measureReal_def]; refine congrArg ENNReal.toReal ?_
    rw [← lintegral_indicator_one (hE.preimage (mw hΛU))]
    exact lintegral_congr_ae ((ae_window_eq_self_gibbsSpecMeasure ν φ z β hΛ' _).mono fun ω hω ↦ by
      dsimp only; rw [hconc ω hω]; exact indicator_one_eq_iff Iff.rfl)
  refine ⟨Integrable.of_bound hGf_meas.ennreal_toReal.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun η ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbd η).1]; exact (hbd η).2), hbd, ?_, ?_, ?_⟩
  · have hGf_full (η : PointConfig S) : Gf η =
        ∫⁻ ω, f₀ (ω, PointConfig.concat Λ η γ)
          ∂gibbsSpecMeasure ν φ z β Λ' (PointConfig.concat Λ η γ) := by
      have hwc : (PointConfig.concat Λ (η.window Λv) γ).window (Λ')ᶜ =
          (PointConfig.concat Λ η γ).window (Λ')ᶜ := by
        rw [window_compl_erase_concat hC_disj hvW (η.window Λv) γ,
          window_compl_erase_concat hC_disj hvW η γ, PointConfig.window_window, inter_self]
      dsimp only [Gf]
      rw [← gibbsSpecMeasure_window_compl ν φ z β Λ' (PointConfig.concat Λ (η.window Λv) γ),
        hwc, gibbsSpecMeasure_window_compl]
      refine lintegral_congr fun ω ↦
        congrArg (fun ξ : PointConfig S ↦ E.indicator 1 ((ξ.window Λ).window ΛU)) ?_
      rw [← PointConfig.concat_window_compl_right Λ' ω, hwc, PointConfig.concat_window_compl_right]
    have hcons := lintegral_gibbsSpecMeasure_consistency ν hφ_symm hφ_meas z β hΛ' hΛ hΛ'_sub
      hνΛ γ (f := fun ξ ↦ E.indicator 1 ((ξ.window Λ).window ΛU))
      ((measurable_one.indicator hE).comp ((mw hΛU).comp (mw hΛ)))
    rw [show gf = fun η ↦ (Gf η).toReal from rfl, integral_toReal hGf_meas.aemeasurable
        (Filter.Eventually.of_forall fun η ↦ (hGf_le η).trans_lt ENNReal.one_lt_top),
      lintegral_map hGf_meas (mw hΛv),
      show ∫⁻ η, Gf (η.window Λv) ∂gibbsSpecMeasure ν φ z β Λ γ =
        ∫⁻ η, Gf η ∂gibbsSpecMeasure ν φ z β Λ γ from
        lintegral_congr fun η ↦ by dsimp only [Gf]; rw [PointConfig.window_window, inter_self],
      measureReal_def]
    congr 1; symm; simp_rw [hGf_full]
    rw [hcons, ← lintegral_indicator_one (hE.preimage (mw hΛU))]
    exact lintegral_congr_ae ((ae_window_eq_self_gibbsSpecMeasure ν φ z β hΛ γ).mono fun η hη ↦ by
      dsimp only; rw [window_concat_of_subset Subset.rfl, hη]; exact indicator_one_eq_iff Iff.rfl)
  · simpa only [PointConfig.empty_window] using htoReal PointConfig.empty fun ω hω ↦ by
      congr 1; rw [← hω, PointConfig.empty_window]; ext x
      simp only [PointConfig.pts_window, PointConfig.pts_concat, PointConfig.pts_empty,
        mem_inter_iff, mem_union, mem_compl_iff, mem_empty_iff_false, false_and, false_or]
      have := @hΛ'_sub x; tauto
  · intro hvU η
    have hdisj : Disjoint Λv ΛU := disjoint_cell_cellUnion_of_notMem hC_disj hvU
    exact htoReal η fun ω hω ↦ by
      rw [← hω]; ext x; simp only [PointConfig.pts_window, PointConfig.pts_concat,
        mem_inter_iff, mem_union, mem_compl_iff]
      have h1 := @hΛ'_sub x; have h2 : x ∈ Λv → x ∉ ΛU := fun a b ↦ hdisj.le_bot ⟨a, b⟩; tauto

variable {φ : S → S → ℝ≥0∞} (hφ_symm : IsSymmetricPairPotential φ)
  (hφ_meas : Measurable (Function.uncurry φ)) {G : SimpleGraph V} {C : V → Set S}
  (hC_disj : Pairwise (Disjoint on C)) (hC_meas : ∀ v, MeasurableSet (C v))
  (hφ_graph : PairPotentialRespectsGraph G C φ)
include hφ_symm hφ_meas hC_disj hC_meas hφ_graph

/-- **Main finite-partition disagreement peeling bound** (van den Berg--Maes / Hofer-Temmel--
Houdebert): for a symmetric measurable pair potential `φ` respecting cell graph `G` on pairwise
disjoint measurable cells `C`, any finite window union `cellUnion C W` with finite cell masses,
any target `U` and boundary `B`, any `γ₁, γ₂` matching outside `B`, and any measurable event `E`,
the difference in `window (cellUnion C U)` probabilities is bounded by the independent Bernoulli
connection probability from `U` to `B` inside `W`. -/
theorem abs_measureReal_sub_gibbsSpecMeasure_le_cellBernoulliProb
    (z β : ℝ≥0) {W U B : Finset V} (hC_fin : ∀ v ∈ W, ν (C v) ≠ ⊤)
    {γ₁ γ₂ : PointConfig S} (hmatch : MatchesOutsideBoundary C φ W B γ₁ γ₂)
    {E : Set (PointConfig S)} (hE : MeasurableSet E) :
    |(gibbsSpecMeasure ν φ z β (cellUnion C W) γ₁).real
        (PointConfig.window (cellUnion C U) ⁻¹' E) -
      (gibbsSpecMeasure ν φ z β (cellUnion C W) γ₂).real
        (PointConfig.window (cellUnion C U) ⁻¹' E)| ≤
      cellBernoulliProb (cellOccProb z ν C) W {b | HasOpenVertexPath G W U B b} := by
  classical
  induction hn : W.card using Nat.strong_induction_on generalizing W B γ₁ γ₂ with
  | _ n ih =>
    by_cases hdisjWB : Disjoint W B
    · rw [gibbsSpecMeasure_eq_of_matchesOutsideBoundary ν z β hdisjWB hmatch, sub_self, abs_zero]
      exact cellBernoulliProb_occ_nonneg z ν C W _
    · obtain ⟨v, hvW, hvB⟩ := Finset.not_disjoint_iff.mp hdisjWB
      let W' := W.erase v; let Λ := cellUnion C W; let Λv := C v
      have hcard : W'.card < n := hn ▸ Finset.card_erase_lt_of_mem hvW
      have hC_fin' : ∀ u ∈ W', ν (C u) ≠ ⊤ := fun u hu ↦ hC_fin u (Finset.mem_of_mem_erase hu)
      have hΛ : MeasurableSet Λ := measurableSet_cellUnion fun u _ ↦ hC_meas u
      have hνΛ : ν Λ ≠ ⊤ := measure_cellUnion_ne_top hC_fin
      have := isProbabilityMeasure_gibbsSpecMeasure ν hφ_meas z β hΛ hνΛ γ₁
      have := isProbabilityMeasure_gibbsSpecMeasure ν hφ_meas z β hΛ hνΛ γ₂
      let ρ₁ := (gibbsSpecMeasure ν φ z β Λ γ₁).map (PointConfig.window Λv)
      let ρ₂ := (gibbsSpecMeasure ν φ z β Λ γ₂).map (PointConfig.window Λv)
      have := isProbabilityMeasure_map_window (μ := gibbsSpecMeasure ν φ z β Λ γ₁) (hC_meas v)
      have := isProbabilityMeasure_map_window (μ := gibbsSpecMeasure ν φ z β Λ γ₂) (hC_meas v)
      obtain ⟨hg1_int, hg1_bd, hrep1, hemp1, hnotU1⟩ :=
        peeledCondProb_props ν hφ_symm hφ_meas hC_disj hC_meas z β U hvW hC_fin hE γ₁
      obtain ⟨hg2_int, hg2_bd, hrep2, hemp2, hnotU2⟩ :=
        peeledCondProb_props ν hφ_symm hφ_meas hC_disj hC_meas z β U hvW hC_fin hE γ₂
      let p := cellOccProb z ν C; let c := 1 - p v
      have hc_eq : c = (expNegENNReal ((z : ℝ≥0∞) * ν Λv)).toReal := one_sub_cellOccProb z ν C v
      have hc0 : 0 ≤ c := hc_eq ▸ ENNReal.toReal_nonneg
      have hc1 : c ≤ 1 := by linarith [cellOccProb_nonneg z ν C v]
      have hlow (γ : PointConfig S) : c ≤
          ((gibbsSpecMeasure ν φ z β Λ γ).map (PointConfig.window Λv)).real
            {PointConfig.empty} := by
        have := isProbabilityMeasure_gibbsSpecMeasure ν hφ_meas z β hΛ hνΛ γ
        have := isProbabilityMeasure_map_window (μ := gibbsSpecMeasure ν φ z β Λ γ) (hC_meas v)
        rw [hc_eq, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _)
          (gibbsSpecMeasure_map_window_singleton_empty_ge ν hφ_symm hφ_meas z β (hC_meas v) hΛ
            (subset_cellUnion hvW) hνΛ γ)
      have hM₀ : |peeledCondProb ν φ z β C W U v E γ₁ PointConfig.empty -
          peeledCondProb ν φ z β C W U v E γ₂ PointConfig.empty| ≤
          cellBernoulliProb p W' {b' | HasOpenVertexPath G W' U (B.erase v) b'} := by
        rw [hemp1, hemp2]
        exact ih W'.card hcard hC_fin'
          (matchesOutsideBoundary_erase_same hC_disj hvW hmatch PointConfig.empty) rfl
      rw [cellBernoulliProb_hasOpenVertexPath_eq_of_mem G p hvW hvB, hrep1, hrep2]
      by_cases hvU : v ∈ U
      · simp only [hvU, ↓reduceIte]
        simpa [c, p] using abs_integral_sub_integral_le_of_atom_lower_bound
          (ρ₁ := ρ₁) (ρ₂ := ρ₂) (M₁ := 1) (measurableSet_singleton PointConfig.empty) hc0 hc1
          (hlow γ₁) (hlow γ₂) hg1_int hg2_int hM₀ fun η₁ η₂ ↦
            abs_le.mpr ⟨by linarith [(hg1_bd η₁).1, (hg2_bd η₂).2],
              by linarith [(hg1_bd η₁).2, (hg2_bd η₂).1]⟩
      · simp only [hvU, ↓reduceIte]
        simpa [c, p] using abs_integral_sub_integral_le_of_atom_lower_bound
          (ρ₁ := ρ₁) (ρ₂ := ρ₂) (measurableSet_singleton PointConfig.empty) hc0 hc1
          (hlow γ₁) (hlow γ₂) hg1_int hg2_int hM₀ fun η₁ η₂ ↦ by
            rw [hnotU1 hvU η₁, hnotU2 hvU η₂]
            exact ih W'.card hcard hC_fin'
              (matchesOutsideBoundary_erase_diff hC_disj hφ_graph hvW hmatch
                (η₁.window Λv) (η₂.window Λv)) rfl

/-- **Total-variation disagreement peeling bound** (Bernoulli form): normalized total-variation
distance between the `window (cellUnion C U)` marginals of `gibbsSpecMeasure` under `γ₁, γ₂`
matching outside `B` is bounded by `cellBernoulliProb`. -/
theorem probTvDist_map_window_gibbsSpecMeasure_le_cellBernoulliProb
    (z β : ℝ≥0) {W U B : Finset V} (hC_fin : ∀ v ∈ W, ν (C v) ≠ ⊤)
    {γ₁ γ₂ : PointConfig S} (hmatch : MatchesOutsideBoundary C φ W B γ₁ γ₂) :
    probTvDist
        ((gibbsSpecMeasure ν φ z β (cellUnion C W) γ₁).map (PointConfig.window (cellUnion C U)))
        ((gibbsSpecMeasure ν φ z β (cellUnion C W) γ₂).map (PointConfig.window (cellUnion C U))) ≤
      cellBernoulliProb (cellOccProb z ν C) W {b | HasOpenVertexPath G W U B b} := by
  have hΛ : MeasurableSet (cellUnion C W) := measurableSet_cellUnion fun u _ ↦ hC_meas u
  have hνΛ : ν (cellUnion C W) ≠ ⊤ := measure_cellUnion_ne_top hC_fin
  have := isProbabilityMeasure_gibbsSpecMeasure ν hφ_meas z β hΛ hνΛ γ₁
  have := isProbabilityMeasure_gibbsSpecMeasure ν hφ_meas z β hΛ hνΛ γ₂
  exact probTvDist_map_window_le_of_forall (measurableSet_cellUnion fun u _ ↦ hC_meas u)
    (cellBernoulliProb_occ_nonneg z ν C W _) fun _ hE ↦
      abs_measureReal_sub_gibbsSpecMeasure_le_cellBernoulliProb ν hφ_symm hφ_meas
        hC_disj hC_meas hφ_graph z β hC_fin hmatch hE

/-- **Total-variation disagreement peeling bound** (window-Poisson form). -/
theorem probTvDist_map_window_gibbsSpecMeasure_le_windowPoissonConfigMeasure
    (z β : ℝ≥0) {W U B : Finset V} (hC_fin : ∀ v ∈ W, ν (C v) ≠ ⊤)
    {γ₁ γ₂ : PointConfig S} (hmatch : MatchesOutsideBoundary C φ W B γ₁ γ₂) :
    probTvDist
        ((gibbsSpecMeasure ν φ z β (cellUnion C W) γ₁).map (PointConfig.window (cellUnion C U)))
        ((gibbsSpecMeasure ν φ z β (cellUnion C W) γ₂).map (PointConfig.window (cellUnion C U))) ≤
      (windowPoissonConfigMeasure z ν (cellUnion C W)).real
        {ω | HasOpenVertexPath G W U B (cellOccupancy C W ω)} := by
  rw [show {ω | HasOpenVertexPath G W U B (cellOccupancy C W ω)} =
        {ω | cellOccupancy C W ω ∈ {b | HasOpenVertexPath G W U B b}} from rfl,
    ← cellBernoulliProb_eq_windowPoissonConfigMeasure_real z ν hC_disj hC_meas W]
  exact probTvDist_map_window_gibbsSpecMeasure_le_cellBernoulliProb ν hφ_symm hφ_meas
    hC_disj hC_meas hφ_graph z β hC_fin hmatch

/-- **Total-variation disagreement peeling bound** (full-space Poisson form). -/
theorem probTvDist_map_window_gibbsSpecMeasure_le_poissonConfigMeasure
    (z β : ℝ≥0) {W U B : Finset V} (hC_fin : ∀ v ∈ W, ν (C v) ≠ ⊤)
    {γ₁ γ₂ : PointConfig S} (hmatch : MatchesOutsideBoundary C φ W B γ₁ γ₂) :
    probTvDist
        ((gibbsSpecMeasure ν φ z β (cellUnion C W) γ₁).map (PointConfig.window (cellUnion C U)))
        ((gibbsSpecMeasure ν φ z β (cellUnion C W) γ₂).map (PointConfig.window (cellUnion C U))) ≤
      (poissonConfigMeasure z ν).real
        {ω | HasOpenVertexPath G W U B (cellOccupancy C W ω)} := by
  rw [show {ω | HasOpenVertexPath G W U B (cellOccupancy C W ω)} =
        {ω | cellOccupancy C W ω ∈ {b | HasOpenVertexPath G W U B b}} from rfl,
    ← cellBernoulliProb_eq_poissonConfigMeasure_real z ν hC_disj hC_meas W]
  exact probTvDist_map_window_gibbsSpecMeasure_le_cellBernoulliProb ν hφ_symm hφ_meas
    hC_disj hC_meas hφ_graph z β hC_fin hmatch

/-- **DLR Gibbs measure consequence**: if `P₁, P₂` are continuum Gibbs measures for `(ν, φ, z, β)`,
`U ⊆ W` with `cellUnion C W` bounded, and every cell in `W \ B` has zero interaction with
`(cellUnion C W)ᶜ`, then `probTvDist` between the `window (cellUnion C U)` marginals of `P₁` and
`P₂` is bounded by the Bernoulli connection probability from `U` to `B`. -/
theorem probTvDist_map_window_le_of_isContinuumGibbsMeasure
    {z β : ℝ≥0} {W U B : Finset V} (hUW : U ⊆ W)
    (hC_bdd : ∀ v ∈ W, IsBounded (C v)) (hC_fin : ∀ v ∈ W, ν (C v) ≠ ⊤)
    (hzero_ext : ∀ v ∈ W, v ∉ B → ∀ x ∈ C v, ∀ y ∈ (cellUnion C W)ᶜ, φ x y = 0)
    {P₁ P₂ : Measure (PointConfig S)}
    (hP₁ : IsContinuumGibbsMeasure ν φ z β P₁) (hP₂ : IsContinuumGibbsMeasure ν φ z β P₂) :
    probTvDist (P₁.map (PointConfig.window (cellUnion C U)))
        (P₂.map (PointConfig.window (cellUnion C U))) ≤
      cellBernoulliProb (cellOccProb z ν C) W {b | HasOpenVertexPath G W U B b} := by
  have := hP₁.isProbabilityMeasure; have := hP₂.isProbabilityMeasure
  let Λ := cellUnion C W; let ΛU := cellUnion C U
  have hΛ : MeasurableSet Λ := measurableSet_cellUnion fun u _ ↦ hC_meas u
  have hΛU : MeasurableSet ΛU := measurableSet_cellUnion fun u _ ↦ hC_meas u
  have hνΛ : ν Λ ≠ ⊤ := measure_cellUnion_ne_top hC_fin
  have hmatch_all (γ₁ γ₂ : PointConfig S) : MatchesOutsideBoundary C φ W B γ₁ γ₂ := by
    intro v hvW hvB x hx
    have hz (γ : PointConfig S) : insertionPairEnergy φ x (γ.window Λᶜ) = 0 := by
      rw [insertionPairEnergy_def, tsum_eq_zero_iff]; intro y
      have hy : y.1 ∈ γ.pts ∩ Λᶜ := by simpa [PointConfig.pts_window] using y.2
      exact hzero_ext v hvW hvB x hx y.1 hy.2
    rw [hz γ₁, hz γ₂]
  refine probTvDist_map_window_le_of_forall hΛU (cellBernoulliProb_occ_nonneg z ν C W _)
    fun E hE ↦ ?_
  let A := PointConfig.window ΛU ⁻¹' E
  have hA : MeasurableSet A := hE.preimage (measurable_window_of_measurableSet hΛU)
  let hfun : PointConfig S → ℝ := fun γ ↦ (gibbsSpecMeasure ν φ z β Λ γ).real A
  have hm_enn : Measurable fun γ ↦ gibbsSpecMeasure ν φ z β Λ γ A := by
    simpa only [Function.comp_apply, lintegral_indicator_one hA] using
      measurable_lintegral_gibbsSpecMeasure ν hφ_meas z β hΛ
        ((measurable_one.indicator hA).comp measurable_fst)
  have hfun_int (P : Measure (PointConfig S)) [IsProbabilityMeasure P] : Integrable hfun P :=
    Integrable.of_bound hm_enn.ennreal_toReal.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun γ ↦ by
        have := isProbabilityMeasure_gibbsSpecMeasure ν hφ_meas z β hΛ hνΛ γ
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hrep (P : Measure (PointConfig S)) [IsProbabilityMeasure P]
      (hP : IsContinuumGibbsMeasure ν φ z β P) : P.real A = ∫ γ, hfun γ ∂P := by
    have hdlr := hP.lintegral_eq (isBounded_cellUnion hC_bdd) hΛ (f := A.indicator 1)
      (measurable_one.indicator hA)
    rw [lintegral_indicator_one hA] at hdlr
    have hdlr' : P A = ∫⁻ γ, gibbsSpecMeasure ν φ z β Λ γ A ∂P :=
      hdlr.trans (lintegral_congr fun γ ↦ by
        rw [← lintegral_indicator_one hA]
        exact lintegral_congr fun ω ↦ indicator_one_eq_iff (by
          change (PointConfig.concat Λ ω γ).window ΛU ∈ E ↔ ω.window ΛU ∈ E
          rw [window_concat_of_subset (cellUnion_mono hUW)]))
    rw [measureReal_def, hdlr', ← integral_toReal hm_enn.aemeasurable
      (Filter.Eventually.of_forall fun γ ↦ by
        have := isProbabilityMeasure_gibbsSpecMeasure ν hφ_meas z β hΛ hνΛ γ
        exact measure_lt_top _ _)]; rfl
  rw [hrep P₁ hP₁, hrep P₂ hP₂]
  exact abs_integral_sub_integral_le_of_forall (hfun_int P₁) (hfun_int P₂) fun γ₁ γ₂ ↦
    abs_measureReal_sub_gibbsSpecMeasure_le_cellBernoulliProb ν hφ_symm hφ_meas
      hC_disj hC_meas hφ_graph z β hC_fin (hmatch_all γ₁ γ₂) hE

end ProperAtomless
end DisagreementCoupling

/-! ### Non-vacuity and sharpness witnesses on `ℝ` (`Fin 2`, `G = ⊥` vs `G = ⊤`) -/

section Witnesses

private def twoCell (v : Fin 2) : Set ℝ := if v = 0 then Ico 0 1 else Ico 1 2

private lemma twoCell_disjoint : Pairwise (Disjoint on twoCell) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact disjoint_left.mpr fun x h0 h1 ↦ by simp [twoCell] at h0 h1; linarith
  · exact disjoint_left.mpr fun x h1 h0 ↦ by simp [twoCell] at h0 h1; linarith
  · exact (hij rfl).elim

private lemma twoCell_measurable (v : Fin 2) : MeasurableSet (twoCell v) := by
  fin_cases v <;> simp [twoCell, measurableSet_Ico]

private lemma volume_twoCell (v : Fin 2) : (volume : Measure ℝ) (twoCell v) = 1 := by
  fin_cases v <;> simp [twoCell, Real.volume_Ico]; norm_num

private lemma cellOccProb_twoCell (v : Fin 2) :
    cellOccProb 1 (volume : Measure ℝ) twoCell v = 1 - Real.exp (-1) := by
  rw [cellOccProb_def, volume_twoCell v, ENNReal.coe_one, one_mul,
    toReal_expNegENNReal ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Positive witness for `PairPotentialRespectsGraph` on `[Nontrivial ℝ]` with `Fin 2` cells. -/
theorem exists_pairPotentialRespectsGraph_witness :
    ∃ (V S : Type) (_ : Nontrivial V) (_ : Nontrivial S)
      (G : SimpleGraph V) (C : V → Set S) (φ : S → S → ℝ≥0∞),
      Pairwise (Disjoint on C) ∧ (∃ x y, φ x y ≠ 0) ∧ PairPotentialRespectsGraph G C φ :=
  ⟨Fin 2, ℝ, inferInstance, inferInstance, ⊤, twoCell, fun _ _ ↦ 1,
    twoCell_disjoint, ⟨0, 0, one_ne_zero⟩, pairPotentialRespectsGraph_top twoCell _⟩

/-- Negative witness for `PairPotentialRespectsGraph`: the constant potential `1` does not respect
the empty graph `⊥` on `[0, 1)` and `[1, 2)`. -/
theorem exists_not_pairPotentialRespectsGraph_witness :
    ∃ (V S : Type) (_ : Nontrivial V) (_ : Nontrivial S)
      (G : SimpleGraph V) (C : V → Set S) (φ : S → S → ℝ≥0∞),
      Pairwise (Disjoint on C) ∧ ¬ PairPotentialRespectsGraph G C φ :=
  ⟨Fin 2, ℝ, inferInstance, inferInstance, ⊥, twoCell, fun _ _ ↦ 1, twoCell_disjoint, fun h ↦
    one_ne_zero (h (by decide : (0 : Fin 2) ≠ 1) (by simp) 0 (by simp [twoCell]) 1
      (by simp [twoCell]))⟩

/-- Negative witness for `MatchesOutsideBoundary`: on `[0, 1)` with `B = ∅` and `φ = 1`, the empty
configuration and `{2}` disagree in exterior insertion energy at `0`. -/
theorem exists_not_matchesOutsideBoundary_witness :
    ∃ (V S : Type) (_ : Nontrivial V) (_ : Nontrivial S) (_ : Bornology S)
      (C : V → Set S) (φ : S → S → ℝ≥0∞) (W B : Finset V) (γ₁ γ₂ : PointConfig S),
      ¬ MatchesOutsideBoundary C φ W B γ₁ γ₂ := by
  refine ⟨Fin 2, ℝ, inferInstance, inferInstance, inferInstance, twoCell, fun _ _ ↦ 1,
    {0}, ∅, PointConfig.empty, PointConfig.singleton 2, fun h ↦ ?_⟩
  have h0 := h 0 (Finset.mem_singleton_self 0) (Finset.notMem_empty 0) 0 (by simp [twoCell])
  have hw2 : (PointConfig.singleton (2 : ℝ)).window (cellUnion twoCell {0})ᶜ =
      PointConfig.singleton 2 := by
    ext x; simp only [PointConfig.pts_window, PointConfig.pts_singleton, cellUnion_singleton,
      mem_inter_iff, mem_singleton_iff, mem_compl_iff]
    exact ⟨And.left, fun hx ↦ ⟨hx, by subst hx; simp [twoCell]⟩⟩
  rw [PointConfig.empty_window, insertionPairEnergy_empty, hw2,
    insertionPairEnergy_singleton] at h0
  exact zero_ne_one h0

/-- **Sharp separation witness (`G = ⊥` vs `G = ⊤` on two unit intervals in `ℝ`)**: for the two
disjoint unit intervals `[0, 1)` and `[1, 2)` under Lebesgue measure at activity `z = 1`, target
`U = {0}` and boundary `B = {1}`, the Bernoulli connection bound is `0` on `⊥` and
`(1 - exp(-1)) ^ 2 ∈ (0, 1)` on `⊤`. -/
theorem exists_disagreementCoupling_empty_vs_complete_witness :
    Nontrivial (Fin 2) ∧ Nontrivial ℝ ∧
      ∃ (C : Fin 2 → Set ℝ),
        Pairwise (Disjoint on C) ∧ (∀ v, MeasurableSet (C v)) ∧
        (∀ v, (volume : Measure ℝ) (C v) ≠ ⊤) ∧
        cellBernoulliProb (cellOccProb 1 volume C) Finset.univ
          {b | HasOpenVertexPath (⊥ : SimpleGraph (Fin 2)) Finset.univ {0} {1} b} = 0 ∧
        cellBernoulliProb (cellOccProb 1 volume C) Finset.univ
          {b | HasOpenVertexPath (⊤ : SimpleGraph (Fin 2)) Finset.univ {0} {1} b} =
          (1 - Real.exp (-1)) ^ 2 ∧
        0 < (1 - Real.exp (-1)) ^ 2 ∧ (1 - Real.exp (-1)) ^ 2 < 1 := by
  refine ⟨inferInstance, inferInstance, twoCell, twoCell_disjoint, twoCell_measurable,
    fun v ↦ by rw [volume_twoCell v]; exact ENNReal.one_ne_top, ?_, ?_,
    sq_pos_of_pos (sub_pos.mpr (by simp)), by
      have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
      have hlt : Real.exp (-1) < 1 := by simp
      nlinarith⟩
  · have hemp : {b : ↥(Finset.univ : Finset (Fin 2)) → Bool |
        HasOpenVertexPath (⊥ : SimpleGraph (Fin 2)) Finset.univ {0} {1} b} = ∅ := by
      ext b; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, hasOpenVertexPath_bot_iff]
      rintro ⟨v, hv0, hv1, _⟩
      exact absurd ((Finset.mem_singleton.mp hv0).symm.trans (Finset.mem_singleton.mp hv1))
        (by decide)
    rw [hemp, cellBernoulliProb_empty_set]
  · let b_all : ↥(Finset.univ : Finset (Fin 2)) → Bool := fun _ ↦ true
    have hset : {b : ↥(Finset.univ : Finset (Fin 2)) → Bool |
        HasOpenVertexPath (⊤ : SimpleGraph (Fin 2)) Finset.univ {0} {1} b} = {b_all} := by
      ext b; simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨l, hne, hhead, hlast, hopen, _⟩ ↦ funext fun x ↦ by
          obtain ⟨_, hb0⟩ := hopen 0 ((Finset.mem_singleton.mp hhead) ▸ List.head_mem hne)
          obtain ⟨_, hb1⟩ := hopen 1 ((Finset.mem_singleton.mp hlast) ▸ List.getLast_mem hne)
          fin_cases x <;> assumption,
        fun hb ↦ hb ▸ ⟨[0, 1], by simp, by simp, by simp, fun x _ ↦ ⟨Finset.mem_univ x, rfl⟩,
          by simp [List.isChain_cons_cons]⟩⟩
    rw [hset, cellBernoulliProb_eq_sum, Finset.sum_eq_single b_all
      (fun b _ hb ↦ by simp [hb]) (fun hn ↦ (hn (Finset.mem_univ b_all)).elim)]
    simp only [mem_singleton_iff, ↓reduceIte, bernoulliSiteWeight_def, b_all]
    have hprod : (∏ v : ↥(Finset.univ : Finset (Fin 2)), cellOccProb 1 volume twoCell v.1) =
        ∏ v : Fin 2, cellOccProb 1 volume twoCell v :=
      Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ ↦ rfl
    rw [hprod, Fin.prod_univ_two, cellOccProb_twoCell 0, cellOccProb_twoCell 1]; ring

end Witnesses

end ProbabilityTheory
