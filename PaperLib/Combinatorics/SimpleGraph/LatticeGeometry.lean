module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lattice Geometry on Finite Simple Graphs

Extended metric subset distance, augmented subset diameter, exterior surface boundary, metric ball
extensions, and polynomial lattice growth bounds on finite simple graphs under standard Lean
axioms.

## Main declarations

- `SimpleGraph.subsetDist`: Extended graph distance `⨅ x ∈ X, ⨅ y ∈ Y, G.edist x y` between two
  finite vertex subsets `X` and `Y` (taking the value `⊤` when either subset is empty or no pair
  is reachable).
- `SimpleGraph.subsetDiam`: Augmented subset diameter `1 + ⨆ x ∈ X, ⨆ y ∈ X, G.edist x y` for
  nonempty `X` (and `0` for `∅`).
- `SimpleGraph.surfaceBoundary`: Exterior vertex boundary `{i ∈ X | subsetDist G {i} Xᶜ = 1}`.
- `SimpleGraph.ballExtension`: Closed `r`-neighborhood `{i | ∃ d : ℕ, subsetDist G X {i} = d ∧
  (d : ℝ) ≤ r}`.
- `SimpleGraph.HasLatticeGrowth`: Polynomial growth predicate with `1 ≤ D` and `γ > 0` bounding
  the cardinalities of `ballExtension G {i} r` and its `surfaceBoundary` for all `r ≥ 1` and
  `i : V`.
- `SimpleGraph.hasLatticeGrowth_pathGraph`, `SimpleGraph.not_hasLatticeGrowth_pathGraph_zero`,
  `SimpleGraph.not_hasLatticeGrowth_pathGraph_half`,
  `SimpleGraph.surfaceBoundary_pathGraph_five_pair`, `SimpleGraph.subsetDiam_bot_univ`, and
  `SimpleGraph.ballExtension_bot_singleton_zero`:
  Positive, negative, and disconnected-graph witnesses.
-/

public section

namespace SimpleGraph

universe u

/-! ### 1. Subset Distance -/

/-- Extended graph distance between two finite vertex subsets `X` and `Y`, taking values in `ℕ∞`
and returning `⊤` when either subset is empty or no vertex in `X` can reach any vertex in `Y`. -/
@[expose]
noncomputable def subsetDist {V : Type u} (G : SimpleGraph V) (X Y : Finset V) : ℕ∞ :=
  ⨅ x ∈ X, ⨅ y ∈ Y, G.edist x y

/-- Unfolding lemma for `subsetDist`. -/
theorem subsetDist_def {V : Type u} (G : SimpleGraph V) (X Y : Finset V) :
    subsetDist G X Y = ⨅ x ∈ X, ⨅ y ∈ Y, G.edist x y :=
  rfl

/-- Distance from the empty set is `⊤`. -/
@[simp]
theorem subsetDist_empty_left {V : Type u} (G : SimpleGraph V) (Y : Finset V) :
    subsetDist G ∅ Y = ⊤ := by
  simp [subsetDist]

/-- Distance to the empty set is `⊤`. -/
@[simp]
theorem subsetDist_empty_right {V : Type u} (G : SimpleGraph V) (X : Finset V) :
    subsetDist G X ∅ = ⊤ := by
  simp [subsetDist]

/-- Distance between singletons `{x}` and `{y}` equals `G.edist x y`. -/
@[simp]
theorem subsetDist_singleton {V : Type u} (G : SimpleGraph V) (x y : V) :
    subsetDist G {x} {y} = G.edist x y := by
  simp [subsetDist]

/-- For any `x ∈ X` and `y ∈ Y`, `subsetDist G X Y ≤ G.edist x y`. -/
theorem subsetDist_le_edist {V : Type u} {G : SimpleGraph V} {X Y : Finset V} {x y : V}
    (hx : x ∈ X) (hy : y ∈ Y) : subsetDist G X Y ≤ G.edist x y :=
  (iInf₂_le x hx).trans (iInf₂_le y hy)

/-- Lower bound characterization of `subsetDist G X Y`. -/
theorem le_subsetDist_iff {V : Type u} {G : SimpleGraph V} {X Y : Finset V} {d : ℕ∞} :
    d ≤ subsetDist G X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, d ≤ G.edist x y := by
  simp only [subsetDist, le_iInf_iff]

/-- When `X` and `Y` are nonempty, `subsetDist G X Y` is attained by some pair `(x, y) ∈ X ×ˢ Y`. -/
theorem exists_mem_edist_eq_subsetDist {V : Type u} {G : SimpleGraph V} {X Y : Finset V}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ x ∈ X, ∃ y ∈ Y, G.edist x y = subsetDist G X Y := by
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ :=
    Finset.exists_min_image (X ×ˢ Y) (fun p : V × V ↦ G.edist p.1 p.2) (hX.product hY)
  rw [Finset.mem_product] at hxy
  refine ⟨x, hxy.1, y, hxy.2, le_antisymm ?_ (subsetDist_le_edist hxy.1 hxy.2)⟩
  rw [le_subsetDist_iff]
  intro x' hx' y' hy'
  exact hmin (x', y') (Finset.mem_product.mpr ⟨hx', hy'⟩)

/-- Symmetry of `subsetDist G X Y`. -/
theorem subsetDist_symm {V : Type u} (G : SimpleGraph V) (X Y : Finset V) :
    subsetDist G X Y = subsetDist G Y X := by
  apply le_antisymm
  · rw [le_subsetDist_iff]
    intro y hy x hx
    rw [G.edist_comm]
    exact subsetDist_le_edist hx hy
  · rw [le_subsetDist_iff]
    intro x hx y hy
    rw [G.edist_comm]
    exact subsetDist_le_edist hy hx

/-- If `X` and `Y` share an element, `subsetDist G X Y = 0`. -/
theorem subsetDist_eq_zero_of_mem_inter {V : Type u} {G : SimpleGraph V} {X Y : Finset V} {x : V}
    (hxX : x ∈ X) (hxY : x ∈ Y) : subsetDist G X Y = 0 :=
  le_bot_iff.mp (by simpa using subsetDist_le_edist hxX hxY)

/-- `subsetDist G X Y = 0` if and only if `X` and `Y` intersect. -/
theorem subsetDist_eq_zero_iff {V : Type u} {G : SimpleGraph V} {X Y : Finset V} :
    subsetDist G X Y = 0 ↔ ∃ x ∈ X, x ∈ Y := by
  constructor
  · intro h
    by_cases hX : X.Nonempty
    · by_cases hY : Y.Nonempty
      · obtain ⟨x, hx, y, hy, hxy⟩ := exists_mem_edist_eq_subsetDist hX hY
        rw [h, G.edist_eq_zero_iff] at hxy
        exact ⟨x, hx, hxy ▸ hy⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hY, subsetDist_empty_right] at h
        exact absurd h (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hX, subsetDist_empty_left] at h
      exact absurd h (by simp)
  · rintro ⟨x, hxX, hxY⟩
    exact subsetDist_eq_zero_of_mem_inter hxX hxY

/-- Antitonicity of `subsetDist` in the first argument. -/
theorem subsetDist_anti_left {V : Type u} {G : SimpleGraph V} {X₁ X₂ Y : Finset V}
    (hsub : X₁ ⊆ X₂) : subsetDist G X₂ Y ≤ subsetDist G X₁ Y := by
  rw [le_subsetDist_iff]
  intro x hx y hy
  exact subsetDist_le_edist (hsub hx) hy

/-- Antitonicity of `subsetDist` in the second argument. -/
theorem subsetDist_anti_right {V : Type u} {G : SimpleGraph V} {X Y₁ Y₂ : Finset V}
    (hsub : Y₁ ⊆ Y₂) : subsetDist G X Y₂ ≤ subsetDist G X Y₁ := by
  rw [subsetDist_symm G X Y₂, subsetDist_symm G X Y₁]
  exact subsetDist_anti_left hsub

/-! ### 2. Subset Diameter -/

/-- Augmented subset diameter `1 + ⨆ x ∈ X, ⨆ y ∈ X, G.edist x y` for nonempty `X`, and `0` for
`∅`. Takes the value `⊤` if `X` contains two vertices in different connected components. -/
@[expose]
noncomputable def subsetDiam {V : Type u} (G : SimpleGraph V) (X : Finset V) : ℕ∞ :=
  if X.Nonempty then 1 + ⨆ x ∈ X, ⨆ y ∈ X, G.edist x y else 0

/-- Unfolding lemma for `subsetDiam`. -/
theorem subsetDiam_def {V : Type u} (G : SimpleGraph V) (X : Finset V) :
    subsetDiam G X = if X.Nonempty then 1 + ⨆ x ∈ X, ⨆ y ∈ X, G.edist x y else 0 :=
  rfl

/-- Unfolding lemma for `subsetDiam` on a nonempty subset. -/
theorem subsetDiam_of_nonempty {V : Type u} {G : SimpleGraph V} {X : Finset V} (h : X.Nonempty) :
    subsetDiam G X = 1 + ⨆ x ∈ X, ⨆ y ∈ X, G.edist x y := by
  simp [subsetDiam, h]

/-- Augmented diameter of the empty set is `0`. -/
@[simp]
theorem subsetDiam_empty {V : Type u} (G : SimpleGraph V) : subsetDiam G ∅ = 0 := by
  simp [subsetDiam]

/-- Augmented diameter of a singleton `{x}` is `1`. -/
@[simp]
theorem subsetDiam_singleton {V : Type u} (G : SimpleGraph V) (x : V) :
    subsetDiam G {x} = 1 := by
  simp [subsetDiam]

/-- For any `x, y ∈ X`, `1 + G.edist x y ≤ subsetDiam G X`. -/
theorem one_add_edist_le_subsetDiam {V : Type u} {G : SimpleGraph V} {X : Finset V} {x y : V}
    (hx : x ∈ X) (hy : y ∈ X) : 1 + G.edist x y ≤ subsetDiam G X := by
  have h : X.Nonempty := ⟨x, hx⟩
  rw [subsetDiam_of_nonempty h]
  refine add_le_add_right ?_ 1
  calc G.edist x y
      ≤ ⨆ y ∈ X, G.edist x y := le_iSup_of_le y (le_iSup_of_le hy le_rfl)
    _ ≤ ⨆ x ∈ X, ⨆ y ∈ X, G.edist x y := le_iSup_of_le x (le_iSup_of_le hx le_rfl)

/-- Monotonicity of `subsetDiam` with respect to subset inclusion. -/
theorem subsetDiam_mono {V : Type u} {G : SimpleGraph V} {X Y : Finset V} (hsub : X ⊆ Y) :
    subsetDiam G X ≤ subsetDiam G Y := by
  by_cases hX : X.Nonempty
  · have hY : Y.Nonempty := hX.mono hsub
    rw [subsetDiam_of_nonempty hX, subsetDiam_of_nonempty hY]
    refine add_le_add_right (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_) 1
    calc G.edist x y
        ≤ ⨆ y ∈ Y, G.edist x y := le_iSup_of_le y (le_iSup_of_le (hsub hy) le_rfl)
      _ ≤ ⨆ x ∈ Y, ⨆ y ∈ Y, G.edist x y := le_iSup_of_le x (le_iSup_of_le (hsub hx) le_rfl)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX, subsetDiam_empty]
    exact bot_le

/-! ### 3. Exterior Surface Boundary -/

/-- Exterior vertex boundary of `X`, consisting of vertices in `X` at distance `1` from `Xᶜ`. -/
@[expose]
noncomputable def surfaceBoundary {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) : Finset V :=
  X.filter fun i ↦ subsetDist G {i} Xᶜ = 1

/-- Unfolding lemma for `surfaceBoundary`. -/
theorem surfaceBoundary_def {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) :
    surfaceBoundary G X = X.filter fun i ↦ subsetDist G {i} Xᶜ = 1 :=
  rfl

/-- The surface boundary of `X` is a subset of `X`. -/
theorem surfaceBoundary_subset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) : surfaceBoundary G X ⊆ X :=
  Finset.filter_subset _ X

/-- Membership characterization for `surfaceBoundary`. -/
@[simp]
theorem mem_surfaceBoundary_iff {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X : Finset V} {i : V} :
    i ∈ surfaceBoundary G X ↔ i ∈ X ∧ subsetDist G {i} Xᶜ = 1 :=
  Finset.mem_filter

/-- The surface boundary of `∅` is `∅`. -/
@[simp]
theorem surfaceBoundary_empty {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    surfaceBoundary G ∅ = ∅ := by
  simp [surfaceBoundary]

/-- The surface boundary of `Finset.univ` is `∅`. -/
@[simp]
theorem surfaceBoundary_univ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    surfaceBoundary G Finset.univ = ∅ := by
  ext i
  simp

/-- Every vertex in `surfaceBoundary G X` has an adjacent vertex outside `X`. -/
theorem exists_adj_of_mem_surfaceBoundary {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X : Finset V} {i : V} (hi : i ∈ surfaceBoundary G X) :
    ∃ j ∉ X, G.Adj i j := by
  rw [mem_surfaceBoundary_iff] at hi
  by_cases hXc : Xᶜ.Nonempty
  · obtain ⟨x, hx, j, hj, hdist⟩ :=
      exists_mem_edist_eq_subsetDist ⟨i, Finset.mem_singleton_self i⟩ hXc
    rw [Finset.mem_singleton] at hx
    subst hx
    rw [hi.2, G.edist_eq_one_iff_adj] at hdist
    exact ⟨j, Finset.mem_compl.mp hj, hdist⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hXc, subsetDist_empty_right] at hi
    exact absurd hi.2 (by simp)

/-- Unconditional adjacency characterization of `surfaceBoundary`: `i ∈ surfaceBoundary G X` iff
`i ∈ X` and `i` has a neighbor outside `X`. -/
theorem mem_surfaceBoundary_iff_exists_adj {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X : Finset V} {i : V} :
    i ∈ surfaceBoundary G X ↔ i ∈ X ∧ ∃ j ∉ X, G.Adj i j := by
  constructor
  · intro hi
    exact ⟨surfaceBoundary_subset G X hi, exists_adj_of_mem_surfaceBoundary hi⟩
  · rintro ⟨hiX, j, hjX, hadj⟩
    rw [mem_surfaceBoundary_iff]
    refine ⟨hiX, le_antisymm ?_ ?_⟩
    · have hle : subsetDist G {i} Xᶜ ≤ G.edist i j :=
        subsetDist_le_edist (Finset.mem_singleton_self i) (Finset.mem_compl.mpr hjX)
      rwa [G.edist_eq_one_iff_adj.mpr hadj] at hle
    · rw [le_subsetDist_iff]
      intro x hx y hy
      rw [Finset.mem_singleton.mp hx]
      exact Order.one_le_iff_pos.mpr
        (G.edist_pos_of_ne fun h ↦ Finset.mem_compl.mp hy (h ▸ hiX))

/-! ### 4. Ball Extension -/

/-- Closed `r`-neighborhood of `X` in `G`: all vertices `i` at finite subset distance `d : ℕ`
from `X` satisfying `(d : ℝ) ≤ r`. -/
@[expose]
noncomputable def ballExtension {V : Type u} [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (r : ℝ) : Finset V :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun i ↦ ∃ d : ℕ, subsetDist G X {i} = d ∧ (d : ℝ) ≤ r

/-- Unfolding lemma for `ballExtension`. -/
theorem ballExtension_def {V : Type u} [Fintype V] (G : SimpleGraph V) (X : Finset V) (r : ℝ) :
    ballExtension G X r =
      let _ := Classical.propDecidable
      Finset.univ.filter fun i ↦ ∃ d : ℕ, subsetDist G X {i} = d ∧ (d : ℝ) ≤ r :=
  rfl

/-- Membership characterization for `ballExtension`. -/
@[simp]
theorem mem_ballExtension_iff {V : Type u} [Fintype V]
    {G : SimpleGraph V} {X : Finset V} {r : ℝ} {i : V} :
    i ∈ ballExtension G X r ↔ ∃ d : ℕ, subsetDist G X {i} = d ∧ (d : ℝ) ≤ r := by
  simp [ballExtension]

/-- Membership characterization for `ballExtension` of a singleton `{i}`. -/
theorem mem_ballExtension_singleton_iff {V : Type u} [Fintype V]
    {G : SimpleGraph V} {i j : V} {r : ℝ} :
    j ∈ ballExtension G {i} r ↔ ∃ d : ℕ, G.edist i j = d ∧ (d : ℝ) ≤ r := by
  simp

/-- Membership characterization for `ballExtension` of a singleton `{i}` when `i` and `j` are
reachable. -/
theorem mem_ballExtension_singleton_iff_of_reachable {V : Type u} [Fintype V]
    {G : SimpleGraph V} {i j : V} {r : ℝ} (h : G.Reachable i j) :
    j ∈ ballExtension G {i} r ↔ (G.dist i j : ℝ) ≤ r := by
  rw [mem_ballExtension_singleton_iff, ← h.coe_dist_eq_edist]
  constructor
  · rintro ⟨d, hd, hdr⟩
    rw [ENat.natCast_inj.mp hd]
    exact hdr
  · intro hdr
    exact ⟨G.dist i j, rfl, hdr⟩

/-- The ball extension of `∅` is `∅` for every radius `r`. -/
@[simp]
theorem ballExtension_empty {V : Type u} [Fintype V] (G : SimpleGraph V) (r : ℝ) :
    ballExtension G ∅ r = ∅ := by
  ext i
  simp

/-- For every graph `G` and subset `X`, the radius-`0` ball extension equals `X`. -/
@[simp]
theorem ballExtension_zero {V : Type u} [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    ballExtension G X 0 = X := by
  ext i
  rw [mem_ballExtension_iff]
  constructor
  · rintro ⟨d, hd, hdr⟩
    have hd0 : d = 0 := by exact_mod_cast le_antisymm hdr (Nat.cast_nonneg d)
    subst hd0
    rw [Nat.cast_zero, subsetDist_eq_zero_iff] at hd
    obtain ⟨x, hxX, hxi⟩ := hd
    rwa [Finset.mem_singleton.mp hxi] at hxX
  · intro hi
    refine ⟨0, ?_, by simp⟩
    rw [Nat.cast_zero]
    exact subsetDist_eq_zero_of_mem_inter hi (Finset.mem_singleton_self i)

/-- For a negative radius `r < 0`, `ballExtension G X r = ∅`. -/
theorem ballExtension_of_neg {V : Type u} [Fintype V] (G : SimpleGraph V) (X : Finset V)
    {r : ℝ} (hr : r < 0) : ballExtension G X r = ∅ := by
  ext i
  simp only [mem_ballExtension_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro d _ hdr
  linarith [Nat.cast_nonneg (α := ℝ) d]

/-- For `0 ≤ r`, `X` is contained in `ballExtension G X r`. -/
theorem subset_ballExtension {V : Type u} [Fintype V] {G : SimpleGraph V}
    {X : Finset V} {r : ℝ} (hr : 0 ≤ r) : X ⊆ ballExtension G X r := by
  intro i hi
  rw [mem_ballExtension_iff]
  refine ⟨0, ?_, by simpa using hr⟩
  rw [Nat.cast_zero]
  exact subsetDist_eq_zero_of_mem_inter hi (Finset.mem_singleton_self i)

/-- Monotonicity of `ballExtension` in the base set `X`. -/
theorem ballExtension_mono_subset {V : Type u} [Fintype V] {G : SimpleGraph V}
    {X Y : Finset V} (hsub : X ⊆ Y) (r : ℝ) :
    ballExtension G X r ⊆ ballExtension G Y r := by
  intro i hi
  rw [mem_ballExtension_iff] at hi ⊢
  obtain ⟨d, hd, hdr⟩ := hi
  have hle : subsetDist G Y {i} ≤ d := (subsetDist_anti_left hsub).trans_eq hd
  have hne : subsetDist G Y {i} ≠ ⊤ := (hle.trans_lt (ENat.natCast_lt_top d)).ne
  refine ⟨(subsetDist G Y {i}).toNat, (ENat.natCast_toNat hne).symm, ?_⟩
  have hnat : (subsetDist G Y {i}).toNat ≤ d := ENat.toNat_le_of_le_natCast hle
  exact le_trans (by exact_mod_cast hnat) hdr

/-- Monotonicity of `ballExtension` in the radius `r`. -/
theorem ballExtension_mono_radius {V : Type u} [Fintype V] {G : SimpleGraph V}
    (X : Finset V) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ballExtension G X r₁ ⊆ ballExtension G X r₂ := by
  intro i hi
  rw [mem_ballExtension_iff] at hi ⊢
  obtain ⟨d, hd, hdr⟩ := hi
  exact ⟨d, hd, hdr.trans hr⟩

/-! ### 5. Lattice Growth Predicate -/

/-- Polynomial lattice growth of dimension `D ≥ 1` and constant `γ > 0`: for every radius `r ≥ 1`
and vertex `i`, both the surface boundary and volume of the `r`-ball around `{i}` grow at most
as `γ * (r ^ (D - 1) + 1)` and `γ * (r ^ D + 1)`. -/
@[expose]
def HasLatticeGrowth {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : ℕ) (γ : ℝ) : Prop :=
  0 < γ ∧ 1 ≤ D ∧ ∀ r : ℝ, 1 ≤ r →
    (∀ i : V, ((surfaceBoundary G (ballExtension G {i} r)).card : ℝ) ≤ γ * (r ^ (D - 1) + 1)) ∧
    (∀ i : V, ((ballExtension G {i} r).card : ℝ) ≤ γ * (r ^ D + 1))

/-- Unfolding lemma for `HasLatticeGrowth`. -/
theorem hasLatticeGrowth_iff {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : ℕ} {γ : ℝ} :
    HasLatticeGrowth G D γ ↔
      0 < γ ∧ 1 ≤ D ∧ ∀ r : ℝ, 1 ≤ r →
        (∀ i : V, ((surfaceBoundary G (ballExtension G {i} r)).card : ℝ) ≤
          γ * (r ^ (D - 1) + 1)) ∧
        (∀ i : V, ((ballExtension G {i} r).card : ℝ) ≤ γ * (r ^ D + 1)) :=
  Iff.rfl

/-- Positivity of the growth constant `γ` from `HasLatticeGrowth G D γ`. -/
theorem HasLatticeGrowth.pos {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : ℕ} {γ : ℝ} (h : HasLatticeGrowth G D γ) : 0 < γ :=
  h.1

/-- Dimension bound `1 ≤ D` from `HasLatticeGrowth G D γ`. -/
theorem HasLatticeGrowth.one_le_dim {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : ℕ} {γ : ℝ} (h : HasLatticeGrowth G D γ) : 1 ≤ D :=
  h.2.1

/-- Surface boundary growth bound from `HasLatticeGrowth G D γ`. -/
theorem HasLatticeGrowth.surfaceBoundary_card_le {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : ℕ} {γ : ℝ} (h : HasLatticeGrowth G D γ)
    {r : ℝ} (hr : 1 ≤ r) (i : V) :
    ((surfaceBoundary G (ballExtension G {i} r)).card : ℝ) ≤ γ * (r ^ (D - 1) + 1) :=
  (h.2.2 r hr).1 i

/-- Ball volume growth bound from `HasLatticeGrowth G D γ`. -/
theorem HasLatticeGrowth.ballExtension_card_le {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : ℕ} {γ : ℝ} (h : HasLatticeGrowth G D γ)
    {r : ℝ} (hr : 1 ≤ r) (i : V) :
    ((ballExtension G {i} r).card : ℝ) ≤ γ * (r ^ D + 1) :=
  (h.2.2 r hr).2 i

/-- Monotonicity of `HasLatticeGrowth` in the growth constant `γ`. -/
theorem HasLatticeGrowth.mono {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : ℕ} {γ₁ γ₂ : ℝ} (h : HasLatticeGrowth G D γ₁) (hγ : γ₁ ≤ γ₂) :
    HasLatticeGrowth G D γ₂ := by
  refine ⟨h.1.trans_le hγ, h.one_le_dim, fun r hr ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · exact (h.surfaceBoundary_card_le hr i).trans
      (mul_le_mul_of_nonneg_right hγ (by positivity))
  · exact (h.ballExtension_card_le hr i).trans
      (mul_le_mul_of_nonneg_right hγ (by positivity))

/-! ### 6. Path Graph Distance and Witnesses -/

private lemma nat_dist_le_walk_length {n : ℕ} {u v : Fin n} (w : (pathGraph n).Walk u v) :
    Nat.dist u.val v.val ≤ w.length := by
  induction w with
  | nil =>
    simp
  | @cons x y z hadj w ih =>
    rw [pathGraph_adj] at hadj
    simp only [Walk.length_cons, Nat.dist_eq_max_sub_min] at ih ⊢
    omega

private lemma pathGraph_dist_le_sub {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n), u.val ≤ v.val → v.val - u.val = d → (pathGraph n).dist u v ≤ d := by
  intro d
  induction d with
  | zero =>
    intro u v huv hdiff
    obtain rfl : u = v := Fin.ext (by omega)
    simp
  | succ k ih =>
    intro u v huv hdiff
    let u' : Fin n := ⟨u.val + 1, by omega⟩
    have hadj : (pathGraph n).Adj u u' := pathGraph_adj.mpr (Or.inl rfl)
    have h1 : (pathGraph n).dist u u' ≤ 1 := dist_le (Walk.cons hadj Walk.nil)
    have hu'v : u'.val ≤ v.val := by simp [u']; omega
    have hdiff' : v.val - u'.val = k := by simp [u']; omega
    have h2 : (pathGraph n).dist u' v ≤ k := ih u' v hu'v hdiff'
    have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
    have htri := hconn.dist_triangle (u := u) (v := u') (w := v)
    omega

/-- Exact graph distance on the `n`-vertex path graph `pathGraph n`. -/
theorem pathGraph_dist_eq (n : ℕ) (u v : Fin n) :
    (pathGraph n).dist u v = Nat.dist u.val v.val := by
  apply le_antisymm
  · rcases le_total u.val v.val with huv | hvu
    · exact (pathGraph_dist_le_sub (v.val - u.val) u v huv rfl).trans
        (by rw [Nat.dist_eq_max_sub_min]; omega)
    · rw [dist_comm, Nat.dist_comm]
      exact (pathGraph_dist_le_sub (u.val - v.val) v u hvu rfl).trans
        (by rw [Nat.dist_eq_max_sub_min]; omega)
  · have hn : n ≠ 0 := Fin.pos u |>.ne'
    obtain ⟨w, hw⟩ := (connected_pathGraph.mpr hn).exists_walk_length_eq_dist u v
    rw [← hw]
    exact nat_dist_le_walk_length w

/-- Exact extended graph distance on the `n`-vertex path graph `pathGraph n`. -/
theorem pathGraph_edist_eq (n : ℕ) (u v : Fin n) :
    (pathGraph n).edist u v = Nat.dist u.val v.val := by
  have hn : n ≠ 0 := Fin.pos u |>.ne'
  rw [← (connected_pathGraph.mpr hn u v).coe_dist_eq_edist, pathGraph_dist_eq]

private lemma mem_ballExtension_pathGraph_singleton_iff {n : ℕ} {i j : Fin n} {r : ℝ} :
    j ∈ ballExtension (pathGraph n) {i} r ↔ (Nat.dist i.val j.val : ℝ) ≤ r := by
  have hn : n ≠ 0 := Fin.pos i |>.ne'
  rw [mem_ballExtension_singleton_iff_of_reachable (connected_pathGraph.mpr hn i j),
    pathGraph_dist_eq]

private lemma pathGraph_surfaceBoundary_card_le {n : ℕ} {r : ℝ} (hr : 1 ≤ r) (i : Fin n) :
    (surfaceBoundary (pathGraph n) (ballExtension (pathGraph n) {i} r)).card ≤ 2 := by
  classical
  set S := surfaceBoundary (pathGraph n) (ballExtension (pathGraph n) {i} r)
  set S₁ := S.filter fun j : Fin n ↦ i.val ≤ j.val
  set S₂ := S.filter fun j : Fin n ↦ ¬ (i.val ≤ j.val)
  have hS₁ : S₁.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    obtain ⟨hj₁_mem, hij₁⟩ := Finset.mem_filter.mp hj₁
    obtain ⟨hj₂_mem, hij₂⟩ := Finset.mem_filter.mp hj₂
    obtain ⟨m₁, hm₁_not, hadj₁⟩ := exists_adj_of_mem_surfaceBoundary hj₁_mem
    obtain ⟨m₂, hm₂_not, hadj₂⟩ := exists_adj_of_mem_surfaceBoundary hj₂_mem
    have hball₁ : (Nat.dist i.val j₁.val : ℝ) ≤ r := by
      have := (mem_surfaceBoundary_iff.mp hj₁_mem).1
      rwa [mem_ballExtension_pathGraph_singleton_iff] at this
    have hball₂ : (Nat.dist i.val j₂.val : ℝ) ≤ r := by
      have := (mem_surfaceBoundary_iff.mp hj₂_mem).1
      rwa [mem_ballExtension_pathGraph_singleton_iff] at this
    simp only [mem_ballExtension_pathGraph_singleton_iff, not_le] at hm₁_not hm₂_not
    rw [pathGraph_adj] at hadj₁ hadj₂
    have hdist_j₁ : Nat.dist i.val j₁.val = j₁.val - i.val := by
      rw [Nat.dist_eq_max_sub_min]; omega
    have hdist_j₂ : Nat.dist i.val j₂.val = j₂.val - i.val := by
      rw [Nat.dist_eq_max_sub_min]; omega
    have hm₁_val : m₁.val = j₁.val + 1 := by
      rcases hadj₁ with h | h
      · exact h.symm
      · exfalso
        by_cases hij_lt : i.val < j₁.val
        · have hle' : Nat.dist i.val m₁.val ≤ Nat.dist i.val j₁.val := by
            rw [Nat.dist_eq_max_sub_min, Nat.dist_eq_max_sub_min]; omega
          have : (Nat.dist i.val m₁.val : ℝ) ≤ r :=
            le_trans (by exact_mod_cast hle') hball₁
          linarith
        · have hij_eq : i.val = j₁.val := by omega
          have hdist1 : Nat.dist i.val m₁.val = 1 := by
            rw [Nat.dist_eq_max_sub_min]; omega
          rw [hdist1, Nat.cast_one] at hm₁_not
          linarith
    have hm₂_val : m₂.val = j₂.val + 1 := by
      rcases hadj₂ with h | h
      · exact h.symm
      · exfalso
        by_cases hij_lt : i.val < j₂.val
        · have hle' : Nat.dist i.val m₂.val ≤ Nat.dist i.val j₂.val := by
            rw [Nat.dist_eq_max_sub_min, Nat.dist_eq_max_sub_min]; omega
          have : (Nat.dist i.val m₂.val : ℝ) ≤ r :=
            le_trans (by exact_mod_cast hle') hball₂
          linarith
        · have hij_eq : i.val = j₂.val := by omega
          have hdist1 : Nat.dist i.val m₂.val = 1 := by
            rw [Nat.dist_eq_max_sub_min]; omega
          rw [hdist1, Nat.cast_one] at hm₂_not
          linarith
    have hdist_m₁ : Nat.dist i.val m₁.val = (j₁.val - i.val) + 1 := by
      rw [Nat.dist_eq_max_sub_min]; omega
    have hdist_m₂ : Nat.dist i.val m₂.val = (j₂.val - i.val) + 1 := by
      rw [Nat.dist_eq_max_sub_min]; omega
    rw [hdist_j₁] at hball₁
    rw [hdist_j₂] at hball₂
    rw [hdist_m₁, Nat.cast_add, Nat.cast_one] at hm₁_not
    rw [hdist_m₂, Nat.cast_add, Nat.cast_one] at hm₂_not
    have hlt1 : ((j₁.val - i.val : ℕ) : ℝ) < ((j₂.val - i.val : ℕ) : ℝ) + 1 := by linarith
    have hlt2 : ((j₂.val - i.val : ℕ) : ℝ) < ((j₁.val - i.val : ℕ) : ℝ) + 1 := by linarith
    have hlt1' : j₁.val - i.val < (j₂.val - i.val) + 1 := by exact_mod_cast hlt1
    have hlt2' : j₂.val - i.val < (j₁.val - i.val) + 1 := by exact_mod_cast hlt2
    exact Fin.ext (by omega)
  have hS₂ : S₂.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    obtain ⟨hj₁_mem, hij₁⟩ := Finset.mem_filter.mp hj₁
    obtain ⟨hj₂_mem, hij₂⟩ := Finset.mem_filter.mp hj₂
    obtain ⟨m₁, hm₁_not, hadj₁⟩ := exists_adj_of_mem_surfaceBoundary hj₁_mem
    obtain ⟨m₂, hm₂_not, hadj₂⟩ := exists_adj_of_mem_surfaceBoundary hj₂_mem
    have hball₁ : (Nat.dist i.val j₁.val : ℝ) ≤ r := by
      have := (mem_surfaceBoundary_iff.mp hj₁_mem).1
      rwa [mem_ballExtension_pathGraph_singleton_iff] at this
    have hball₂ : (Nat.dist i.val j₂.val : ℝ) ≤ r := by
      have := (mem_surfaceBoundary_iff.mp hj₂_mem).1
      rwa [mem_ballExtension_pathGraph_singleton_iff] at this
    simp only [mem_ballExtension_pathGraph_singleton_iff, not_le] at hm₁_not hm₂_not
    rw [pathGraph_adj] at hadj₁ hadj₂
    have hdist_j₁ : Nat.dist i.val j₁.val = i.val - j₁.val := by
      rw [Nat.dist_eq_max_sub_min]; omega
    have hdist_j₂ : Nat.dist i.val j₂.val = i.val - j₂.val := by
      rw [Nat.dist_eq_max_sub_min]; omega
    have hm₁_val : m₁.val + 1 = j₁.val := by
      rcases hadj₁ with h | h
      · exfalso
        have hle' : Nat.dist i.val m₁.val ≤ Nat.dist i.val j₁.val := by
          rw [Nat.dist_eq_max_sub_min, Nat.dist_eq_max_sub_min]; omega
        have : (Nat.dist i.val m₁.val : ℝ) ≤ r := le_trans (by exact_mod_cast hle') hball₁
        linarith
      · exact h
    have hm₂_val : m₂.val + 1 = j₂.val := by
      rcases hadj₂ with h | h
      · exfalso
        have hle' : Nat.dist i.val m₂.val ≤ Nat.dist i.val j₂.val := by
          rw [Nat.dist_eq_max_sub_min, Nat.dist_eq_max_sub_min]; omega
        have : (Nat.dist i.val m₂.val : ℝ) ≤ r := le_trans (by exact_mod_cast hle') hball₂
        linarith
      · exact h
    have hdist_m₁ : Nat.dist i.val m₁.val = (i.val - j₁.val) + 1 := by
      rw [Nat.dist_eq_max_sub_min]; omega
    have hdist_m₂ : Nat.dist i.val m₂.val = (i.val - j₂.val) + 1 := by
      rw [Nat.dist_eq_max_sub_min]; omega
    rw [hdist_j₁] at hball₁
    rw [hdist_j₂] at hball₂
    rw [hdist_m₁, Nat.cast_add, Nat.cast_one] at hm₁_not
    rw [hdist_m₂, Nat.cast_add, Nat.cast_one] at hm₂_not
    have hlt1 : ((i.val - j₁.val : ℕ) : ℝ) < ((i.val - j₂.val : ℕ) : ℝ) + 1 := by linarith
    have hlt2 : ((i.val - j₂.val : ℕ) : ℝ) < ((i.val - j₁.val : ℕ) : ℝ) + 1 := by linarith
    have hlt1' : i.val - j₁.val < (i.val - j₂.val) + 1 := by exact_mod_cast hlt1
    have hlt2' : i.val - j₂.val < (i.val - j₁.val) + 1 := by exact_mod_cast hlt2
    exact Fin.ext (by omega)
  have hsum : S₁.card + S₂.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun j : Fin n ↦ i.val ≤ j.val)
  omega

private lemma pathGraph_ballExtension_card_le {n : ℕ} {r : ℝ} (hr : 1 ≤ r) (i : Fin n) :
    ((ballExtension (pathGraph n) {i} r).card : ℝ) ≤ 3 * (r ^ 1 + 1) := by
  classical
  set B := ballExtension (pathGraph n) {i} r
  set B₁ := B.filter fun j : Fin n ↦ i.val ≤ j.val
  set B₂ := B.filter fun j : Fin n ↦ ¬ (i.val ≤ j.val)
  set K := Nat.floor r
  have hK_le : (K : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hB₁ : B₁.card ≤ K + 1 := by
    have hmaps : Set.MapsTo (fun j : Fin n ↦ j.val - i.val) B₁ (Finset.range (K + 1)) := by
      intro j hj
      simp only [B₁, B, Finset.mem_coe, Finset.mem_filter,
        mem_ballExtension_pathGraph_singleton_iff] at hj
      have hdist : Nat.dist i.val j.val = j.val - i.val := by
        rw [Nat.dist_eq_max_sub_min]; omega
      have hle_r : ((j.val - i.val : ℕ) : ℝ) ≤ r := by
        rw [← hdist]
        exact hj.1
      have hleK : j.val - i.val ≤ K := Nat.le_floor hle_r
      dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    have hinj : (B₁ : Set (Fin n)).InjOn fun j : Fin n ↦ j.val - i.val := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [B₁, Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
      dsimp only at heq
      exact Fin.ext (by omega)
    simpa using Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.val - i.val) hmaps hinj
  have hB₂ : B₂.card ≤ K + 1 := by
    have hmaps : Set.MapsTo (fun j : Fin n ↦ i.val - j.val) B₂ (Finset.range (K + 1)) := by
      intro j hj
      simp only [B₂, B, Finset.mem_coe, Finset.mem_filter,
        mem_ballExtension_pathGraph_singleton_iff, not_le] at hj
      have hdist : Nat.dist i.val j.val = i.val - j.val := by
        rw [Nat.dist_eq_max_sub_min]; omega
      have hle_r : ((i.val - j.val : ℕ) : ℝ) ≤ r := by
        rw [← hdist]
        exact hj.1
      have hleK : i.val - j.val ≤ K := Nat.le_floor hle_r
      dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    have hinj : (B₂ : Set (Fin n)).InjOn fun j : Fin n ↦ i.val - j.val := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [B₂, Finset.mem_coe, Finset.mem_filter, not_le] at hj₁ hj₂
      dsimp only at heq
      exact Fin.ext (by omega)
    simpa using Finset.card_le_card_of_injOn (fun j : Fin n ↦ i.val - j.val) hmaps hinj
  have hsum : B₁.card + B₂.card = B.card :=
    Finset.card_filter_add_card_filter_not (fun j : Fin n ↦ i.val ≤ j.val)
  have hcard : (B.card : ℝ) ≤ 2 * (K : ℝ) + 2 := by
    have hnat : B.card ≤ 2 * K + 2 := by omega
    exact_mod_cast hnat
  rw [pow_one]
  linarith

/-- Positive witness: every `n`-vertex path graph `pathGraph n` satisfies 1-dimensional lattice
growth with constant `γ = 3`. -/
theorem hasLatticeGrowth_pathGraph (n : ℕ) : HasLatticeGrowth (pathGraph n) 1 3 := by
  refine ⟨by norm_num, le_rfl, fun r hr ↦ ⟨fun i ↦ ?_,
    fun i ↦ pathGraph_ballExtension_card_le hr i⟩⟩
  have hcard :
      ((surfaceBoundary (pathGraph n) (ballExtension (pathGraph n) {i} r)).card : ℝ) ≤ 2 := by
    exact_mod_cast pathGraph_surfaceBoundary_card_le hr i
  simp only [Nat.sub_self, pow_zero]
  linarith

/-- Negative witness: no finite graph has lattice growth with a nonpositive constant `γ ≤ 0`. -/
theorem not_hasLatticeGrowth_nonpos {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : ℕ) {γ : ℝ} (hγ : γ ≤ 0) : ¬ HasLatticeGrowth G D γ :=
  fun h ↦ not_lt_of_ge hγ h.pos

/-- Negative witness: no finite graph has `0`-dimensional lattice growth. -/
theorem not_hasLatticeGrowth_dim_zero {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (γ : ℝ) : ¬ HasLatticeGrowth G 0 γ :=
  fun h ↦ Nat.not_succ_le_zero 0 h.one_le_dim

/-- Negative witness: `pathGraph 5` does not satisfy `HasLatticeGrowth (pathGraph 5) 1 0`. -/
theorem not_hasLatticeGrowth_pathGraph_zero : ¬ HasLatticeGrowth (pathGraph 5) 1 0 :=
  not_hasLatticeGrowth_nonpos (pathGraph 5) 1 le_rfl

/-- Negative witness with positive `γ`: `pathGraph 5` fails
`HasLatticeGrowth (pathGraph 5) 1 (1 / 2)` because the radius-`1` ball around `0` has `2`
vertices while `(1 / 2) * (1 ^ 1 + 1) = 1`. -/
theorem not_hasLatticeGrowth_pathGraph_half : ¬ HasLatticeGrowth (pathGraph 5) 1 (1 / 2) := by
  intro h
  have hle := h.ballExtension_card_le (le_refl (1 : ℝ)) (0 : Fin 5)
  have h0 : (0 : Fin 5) ∈ ballExtension (pathGraph 5) {0} 1 := by
    rw [mem_ballExtension_pathGraph_singleton_iff]
    simp
  have h1 : (1 : Fin 5) ∈ ballExtension (pathGraph 5) {0} 1 := by
    rw [mem_ballExtension_pathGraph_singleton_iff, Nat.dist_eq_max_sub_min]
    norm_num
  have hpair : ({0, 1} : Finset (Fin 5)) ⊆ ballExtension (pathGraph 5) {0} 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : (2 : ℝ) ≤ ((ballExtension (pathGraph 5) {0} 1).card : ℝ) := by
    have h2 : ({0, 1} : Finset (Fin 5)).card ≤ (ballExtension (pathGraph 5) {0} 1).card :=
      Finset.card_le_card hpair
    have hpair_card : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
    rw [hpair_card] at h2
    exact_mod_cast h2
  norm_num at hle
  have hle' : ((ballExtension (pathGraph 5) {0} 1).card : ℝ) ≤ 1 := by exact_mod_cast hle
  linarith

/-- Explicit boundary witness on `pathGraph 5`: the surface boundary of `{0, 1}` is `{1}`. -/
theorem surfaceBoundary_pathGraph_five_pair :
    surfaceBoundary (pathGraph 5) ({0, 1} : Finset (Fin 5)) = {1} := by
  ext i
  rw [mem_surfaceBoundary_iff_exists_adj]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, pathGraph_adj]
  constructor
  · rintro ⟨rfl | rfl, j, ⟨hj0, hj1⟩, hadj⟩
    · exfalso
      have hjv : j.val = 1 := by
        change (0 : ℕ) + 1 = j.val ∨ j.val + 1 = 0 at hadj
        omega
      exact hj1 (Fin.ext hjv)
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, 2, ⟨by decide, by decide⟩, Or.inl (by decide)⟩

/-- Disconnectedness sharpness witness: the augmented diameter of `Finset.univ` in the empty graph
on `Fin 2` is `⊤`. -/
theorem subsetDiam_bot_univ :
    subsetDiam (⊥ : SimpleGraph (Fin 2)) Finset.univ = ⊤ := by
  have hle : 1 + (⊥ : SimpleGraph (Fin 2)).edist 0 1 ≤
      subsetDiam (⊥ : SimpleGraph (Fin 2)) Finset.univ :=
    one_add_edist_le_subsetDiam (Finset.mem_univ 0) (Finset.mem_univ 1)
  rw [edist_bot_of_ne (by decide)] at hle
  simpa using hle

/-- Disconnectedness witness for `ballExtension`: on the empty graph on `Fin 2`, the radius-`0`
ball extension of `{0}` is `{0}` (not `Finset.univ`). -/
theorem ballExtension_bot_singleton_zero :
    ballExtension (⊥ : SimpleGraph (Fin 2)) {0} 0 = {0} :=
  ballExtension_zero (⊥ : SimpleGraph (Fin 2)) {0}

/-- Disconnectedness witness for `ballExtension` at arbitrary nonnegative radius: on the empty
graph on `Fin 2`, `ballExtension ⊥ {0} r = {0}` for all `r ≥ 0`. -/
theorem ballExtension_bot_singleton_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ballExtension (⊥ : SimpleGraph (Fin 2)) {0} r = {0} := by
  ext i
  rw [mem_ballExtension_singleton_iff]
  fin_cases i
  · simp only [Finset.mem_singleton]
    refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, by simp, by simpa using hr⟩⟩
  · simp [edist_bot_of_ne (by decide : (0 : Fin 2) ≠ 1)]

/-- Disconnectedness witness for `surfaceBoundary`: in a `3`-vertex graph with a single edge
`0 ~ 1` and isolated vertex `2`, the surface boundary of `{0}` is `{0}` despite the disconnected
component `{2}`. -/
theorem surfaceBoundary_singleEdge_fin_three :
    surfaceBoundary (SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)}) {0} = {0} := by
  ext i
  rw [mem_surfaceBoundary_iff_exists_adj]
  fin_cases i
  · simp only [Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, fun _ ↦ ⟨rfl, 1, by decide, ?_⟩⟩
    simp [SimpleGraph.fromEdgeSet_adj]
  · simp
  · simp

end SimpleGraph
