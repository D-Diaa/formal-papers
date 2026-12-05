module

public import PaperLib.Order.Betweenness.MedianAlgebra.Basic
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Data.Fintype.BigOperators

/-!
# Median Algebras: Gates, Gate-Convexity, Interval Distributive Lattices, and Median Rank

Foundational gate-projection and rank theory of median algebras inside `namespace PaperLib`,
extending `PaperLib.Order.Betweenness.MedianAlgebra.Basic`:

1. **Product and Boolean equivalences**: `PaperLib.Bool.notMedianEquiv` and
   `PaperLib.Pi.medianEquiv`.
2. **Gates and gate-convexity**: `PaperLib.MedianAlgebra.IsGate`,
   `PaperLib.MedianAlgebra.IsGateConvex`, `PaperLib.MedianAlgebra.gateProj`,
   `PaperLib.MedianAlgebra.gateProj_median`, `PaperLib.MedianAlgebra.gateProjHom`,
   convex-image preservation under gate projections, intersection stability of gate-convexity,
   commutativity of gate projections onto intersecting gate-convex sets, and subset composition.
3. **Interval distributive lattices and finite median rank**:
   `PaperLib.MedianAlgebra.intervalDistribLattice`, `PaperLib.MedianAlgebra.intervalBoundedOrder`,
   agreement of `PaperLib.DistribLattice.toMedianAlgebra` with
   `PaperLib.Subtype.instMedianAlgebra`, and `PaperLib.MedianAlgebra.HasFiniteMedianRank` with its
   exact value on `Fin n → Bool` and its characterization via pairwise `⊓`-disjoint families in
   intervals.
4. **Nontrivial positive and negative witnesses**: Subcube gate-projection witnesses on
   `Fin 2 → Bool`, eventually-false sequences in `ℕ → Bool` separating convexity from
   gate-convexity, and exact median rank witnesses on `Fin 2 → Bool`.

## Main declarations

- `PaperLib.Bool.notMedianEquiv`, `PaperLib.Pi.medianEquiv`
- `PaperLib.MedianAlgebra.IsGate`, `PaperLib.MedianAlgebra.IsGateConvex`,
  `PaperLib.MedianAlgebra.gateProj`, `PaperLib.MedianAlgebra.gateProj_median`,
  `PaperLib.MedianAlgebra.gateProjHom`, `PaperLib.MedianAlgebra.IsConvex.image_gateProj`,
  `PaperLib.MedianAlgebra.IsConvex.image_gateProj_eq_inter`,
  `PaperLib.MedianAlgebra.IsGateConvex.inter`, `PaperLib.MedianAlgebra.gateProj_inter_comm`,
  `PaperLib.MedianAlgebra.gateProj_subset_comp`
- `PaperLib.MedianAlgebra.intervalDistribLattice`, `PaperLib.MedianAlgebra.intervalBoundedOrder`,
  `PaperLib.MedianAlgebra.intervalDistribLattice_toMedianAlgebra_eq`,
  `PaperLib.MedianAlgebra.HasFiniteMedianRank`,
  `PaperLib.MedianAlgebra.hasFiniteMedianRank_fin_bool`,
  `PaperLib.MedianAlgebra.hasFiniteMedianRank_iff_no_disjoint_family`
-/

public section

namespace PaperLib

/-! ### Auxiliary product and Boolean equivalences -/

section AuxEquiv

namespace Bool

/-- Boolean negation as an involutive median algebra automorphism of `Bool`. -/
@[expose] def notMedianEquiv : MedianEquiv Bool Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  map_median' a b c := by cases a <;> cases b <;> cases c <;> rfl

lemma notMedianEquiv_def : (notMedianEquiv : Bool → Bool) = Bool.not := rfl

@[simp, grind =] lemma notMedianEquiv_apply (b : Bool) : notMedianEquiv b = !b := rfl

@[simp] lemma notMedianEquiv_symm : notMedianEquiv.symm = notMedianEquiv := rfl

end Bool

namespace Pi

/-- Coordinatewise median algebra equivalence on an indexed product `∀ i, M i`. -/
@[expose] def medianEquiv {ι : Type*} {M N : ι → Type*} [∀ i, MedianAlgebra (M i)]
    [∀ i, MedianAlgebra (N i)] (e : ∀ i, MedianEquiv (M i) (N i)) :
    MedianEquiv (∀ i, M i) (∀ i, N i) where
  toFun f i := e i (f i)
  invFun g i := (e i).symm (g i)
  left_inv f := funext fun i ↦ (e i).symm_apply_apply (f i)
  right_inv g := funext fun i ↦ (e i).apply_symm_apply (g i)
  map_median' f g h := funext fun i ↦ (e i).map_median (f i) (g i) (h i)

@[simp, grind =] lemma medianEquiv_apply {ι : Type*} {M N : ι → Type*} [∀ i, MedianAlgebra (M i)]
    [∀ i, MedianAlgebra (N i)] (e : ∀ i, MedianEquiv (M i) (N i)) (f : ∀ i, M i) (i : ι) :
    medianEquiv e f i = e i (f i) := rfl

@[simp, grind =] lemma medianEquiv_symm_apply {ι : Type*} {M N : ι → Type*}
    [∀ i, MedianAlgebra (M i)] [∀ i, MedianAlgebra (N i)]
    (e : ∀ i, MedianEquiv (M i) (N i)) (g : ∀ i, N i) (i : ι) :
    (medianEquiv e).symm g i = (e i).symm (g i) := rfl

end Pi

end AuxEquiv

/-! ### Gates and gate-convexity -/

namespace MedianAlgebra

section Gates

variable {M : Type*} [MedianAlgebra M]

/-- An element `y ∈ C` is a **gate** for `x` in `C` if `y ∈ interval x z` for every `z ∈ C`. -/
@[expose] def IsGate (C : Set M) (x y : M) : Prop := y ∈ C ∧ ∀ z ∈ C, y ∈ interval x z

lemma isGate_def (C : Set M) (x y : M) :
    IsGate C x y = (y ∈ C ∧ ∀ z ∈ C, y ∈ interval x z) := rfl

@[grind =] lemma isGate_iff {C : Set M} {x y : M} :
    IsGate C x y ↔ y ∈ C ∧ ∀ z ∈ C, y ∈ interval x z := Iff.rfl

/-- Membership in `C` extracted from `IsGate C x y`. -/
theorem IsGate.mem {C : Set M} {x y : M} (h : IsGate C x y) : y ∈ C := h.1

/-- Interval property extracted from `IsGate C x y`. -/
theorem IsGate.mem_interval {C : Set M} {x y : M} (h : IsGate C x y) {z : M} (hz : z ∈ C) :
    y ∈ interval x z := h.2 z hz

/-- A point `x` admits at most one gate in `C`. -/
theorem IsGate.unique {C : Set M} {x y₁ y₂ : M} (h₁ : IsGate C x y₁) (h₂ : IsGate C x y₂) :
    y₁ = y₂ :=
  ((mem_interval_iff.mp (h₁.2 y₂ h₂.1)).symm.trans (median_comm_right x y₂ y₁)).trans
    (mem_interval_iff.mp (h₂.2 y₁ h₁.1))

/-- Every element `x ∈ C` is its own gate in `C`. -/
theorem isGate_of_mem {C : Set M} {x : M} (hx : x ∈ C) : IsGate C x x :=
  ⟨hx, fun _ _ ↦ left_mem_interval x _⟩

/-- In any interval `interval x y`, the median `median x y z` is the gate of `z`. -/
theorem isGate_interval (x y z : M) : IsGate (interval x y) z (median x y z) := by
  refine ⟨median_mem_interval x y z, fun w hw ↦ ?_⟩
  rw [mem_interval_iff] at hw ⊢
  calc median z w (median x y z)
      = median (median x y z) w z := median_comm_outer z w (median x y z)
    _ = median (median x y z) (median x y w) z := by rw [hw]
    _ = median x y (median z w z) := (median_distrib_right x y z w z).symm
    _ = median x y z := by rw [median_self_mid]

/-- A subset `C : Set M` is **gate-convex** if every `x : M` admits a gate in `C`. -/
@[expose] def IsGateConvex (C : Set M) : Prop := ∀ x : M, ∃ y, IsGate C x y

lemma isGateConvex_def (C : Set M) : IsGateConvex C = (∀ x : M, ∃ y, IsGate C x y) := rfl

@[grind =] lemma isGateConvex_iff {C : Set M} :
    IsGateConvex C ↔ ∀ x : M, ∃ y, IsGate C x y := Iff.rfl

/-- Every gate-convex subset of a nonempty median algebra is nonempty. -/
theorem IsGateConvex.nonempty [Nonempty M] {C : Set M} (hC : IsGateConvex C) : C.Nonempty :=
  let ⟨x⟩ := ‹Nonempty M›
  let ⟨y, hy⟩ := hC x
  ⟨y, hy.1⟩

/-- Every gate-convex subset of a median algebra is convex. -/
theorem IsGateConvex.isConvex {C : Set M} (hC : IsGateConvex C) : IsConvex C := by
  intro a ha b hb u hu
  obtain ⟨y, hyC, hy⟩ := hC u
  have hy_mem : y ∈ interval a u ∩ interval u b := ⟨interval_comm u a ▸ hy a ha, hy b hb⟩
  rw [mem_interval_iff_inter_eq.mp hu, Set.mem_singleton_iff] at hy_mem
  exact hy_mem ▸ hyC

/-- Every median interval `interval x y` is gate-convex. -/
theorem isGateConvex_interval (x y : M) : IsGateConvex (interval x y) :=
  fun z ↦ ⟨median x y z, isGate_interval x y z⟩

/-- The whole carrier `Set.univ` is gate-convex. -/
theorem isGateConvex_univ : IsGateConvex (Set.univ : Set M) :=
  fun x ↦ ⟨x, isGate_of_mem (Set.mem_univ x)⟩

/-- Every singleton `{x}` is gate-convex. -/
theorem isGateConvex_singleton (x : M) : IsGateConvex ({x} : Set M) :=
  fun z ↦ ⟨x, Set.mem_singleton x, fun w hw ↦ by
    rw [Set.mem_singleton_iff] at hw; subst hw; exact right_mem_interval z w⟩

/-- The **gate projection** onto a gate-convex subset `C`. -/
@[expose] noncomputable def gateProj (C : Set M) (hC : IsGateConvex C) (x : M) : M := (hC x).choose

lemma gateProj_def (C : Set M) (hC : IsGateConvex C) :
    gateProj C hC = fun x ↦ (hC x).choose := rfl

/-- `gateProj C hC x` is the gate of `x` in `C`. -/
theorem isGate_gateProj (C : Set M) (hC : IsGateConvex C) (x : M) :
    IsGate C x (gateProj C hC x) := (hC x).choose_spec

@[simp] theorem gateProj_mem (C : Set M) (hC : IsGateConvex C) (x : M) :
    gateProj C hC x ∈ C := (isGate_gateProj C hC x).1

/-- For any `z ∈ C`, `gateProj C hC x ∈ interval x z`. -/
theorem mem_interval_gateProj (C : Set M) (hC : IsGateConvex C) (x : M) {z : M} (hz : z ∈ C) :
    gateProj C hC x ∈ interval x z := (isGate_gateProj C hC x).2 z hz

@[simp] theorem gateProj_of_mem {C : Set M} (hC : IsGateConvex C) {x : M} (hx : x ∈ C) :
    gateProj C hC x = x := (isGate_gateProj C hC x).unique (isGate_of_mem hx)

/-- Gate projection is idempotent: `gateProj C hC (gateProj C hC x) = gateProj C hC x`. -/
theorem gateProj_idem (C : Set M) (hC : IsGateConvex C) (x : M) :
    gateProj C hC (gateProj C hC x) = gateProj C hC x :=
  gateProj_of_mem hC (gateProj_mem C hC x)

/-- Characterization of the gate projection: `y = gateProj C hC x ↔ IsGate C x y`. -/
theorem eq_gateProj_iff {C : Set M} (hC : IsGateConvex C) {x y : M} :
    y = gateProj C hC x ↔ IsGate C x y :=
  ⟨fun h ↦ h ▸ isGate_gateProj C hC x, fun h ↦ h.unique (isGate_gateProj C hC x)⟩

/-- On an interval `interval a b`, gate projection is given by `median a b x`. -/
theorem gateProj_interval (a b x : M) :
    gateProj (interval a b) (isGateConvex_interval a b) x = median a b x :=
  ((eq_gateProj_iff (isGateConvex_interval a b)).mpr (isGate_interval a b x)).symm

private lemma gateProj_median_pair {x y o g a b : M}
    (ha : a ∈ interval x g) (hb : b ∈ interval y g)
    (hga : g ∈ interval o a) (hgb : g ∈ interval o b) (ho : o ∈ interval x y) :
    g ∈ interval a b := by
  rw [mem_interval_iff] at ha hb hga hgb ho ⊢
  let w := median a b g
  have hxw : median x g w = w := by
    calc median x g w = median x (median g b g) (median a b g) := by rw [median_self_mid]
      _ = median (median x g a) b g := (median_distrib x g a b g).symm
      _ = w := by rw [ha]
  have hyw : median y g w = w := by
    calc median y g w = median y (median g a g) (median b a g) := by
          dsimp only [w]; rw [median_self_mid, median_comm_left a b g]
      _ = median (median y g b) a g := (median_distrib y g b a g).symm
      _ = median b a g := by rw [hb]
      _ = w := median_comm_left b a g
  have how : median o w g = g := by
    calc median o w g = median o g (median a b g) := median_comm_right o w g
      _ = median (median o g a) (median o g b) g := median_distrib_right o g a b g
      _ = g := by rw [median_comm_right o g a, hga, median_comm_right o g b, hgb, median_self_left]
  calc median a b g = median x w g := by rw [median_comm_right x w g, hxw]
    _ = median x (median y w g) (median o w g) := by rw [median_comm_right y w g, hyw, how]
    _ = median (median x y o) w g := (median_distrib x y o w g).symm
    _ = g := by rw [ho, how]

/-- Gate projection onto a gate-convex set preserves the ternary `median` operation. -/
theorem gateProj_median (C : Set M) (hC : IsGateConvex C) (x y z : M) :
    gateProj C hC (median x y z) =
      median (gateProj C hC x) (gateProj C hC y) (gateProj C hC z) := by
  let o := median x y z; let g := gateProj C hC o
  let a := gateProj C hC x; let b := gateProj C hC y; let c := gateProj C hC z
  have ho_mem : o ∈ interval x y ∩ interval y z ∩ interval z x := by
    rw [interval_inter_interval_inter_interval x y z]; exact Set.mem_singleton o
  have hg_all : g ∈ interval a b ∩ interval b c ∩ interval c a :=
    ⟨⟨gateProj_median_pair (mem_interval_gateProj C hC x (gateProj_mem C hC o))
        (mem_interval_gateProj C hC y (gateProj_mem C hC o))
        (mem_interval_gateProj C hC o (gateProj_mem C hC x))
        (mem_interval_gateProj C hC o (gateProj_mem C hC y)) ho_mem.1.1,
      gateProj_median_pair (mem_interval_gateProj C hC y (gateProj_mem C hC o))
        (mem_interval_gateProj C hC z (gateProj_mem C hC o))
        (mem_interval_gateProj C hC o (gateProj_mem C hC y))
        (mem_interval_gateProj C hC o (gateProj_mem C hC z)) ho_mem.1.2⟩,
      gateProj_median_pair (mem_interval_gateProj C hC z (gateProj_mem C hC o))
        (mem_interval_gateProj C hC x (gateProj_mem C hC o))
        (mem_interval_gateProj C hC o (gateProj_mem C hC z))
        (mem_interval_gateProj C hC o (gateProj_mem C hC x)) ho_mem.2⟩
  rw [interval_inter_interval_inter_interval a b c, Set.mem_singleton_iff] at hg_all
  exact hg_all

/-- Bundled median algebra endomorphism given by gate projection onto a gate-convex set. -/
@[expose] noncomputable def gateProjHom (C : Set M) (hC : IsGateConvex C) : MedianHom M M :=
  ⟨gateProj C hC, gateProj_median C hC⟩

lemma gateProjHom_def (C : Set M) (hC : IsGateConvex C) :
    ⇑(gateProjHom C hC) = gateProj C hC := rfl

@[simp, grind =] lemma gateProjHom_apply (C : Set M) (hC : IsGateConvex C) (x : M) :
    gateProjHom C hC x = gateProj C hC x := rfl

/-- The image of a convex set under a gate projection is convex. -/
theorem IsConvex.image_gateProj {C₁ C₂ : Set M} (h₁ : IsConvex C₁) (h₂ : IsGateConvex C₂) :
    IsConvex (gateProj C₂ h₂ '' C₁) := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ w hw
  have hwC₂ : w ∈ C₂ := h₂.isConvex (gateProj_mem C₂ h₂ x₁) (gateProj_mem C₂ h₂ x₂) hw
  refine ⟨median x₁ x₂ w, h₁ hx₁ hx₂ (median_mem_interval x₁ x₂ w), ?_⟩
  rw [gateProj_median, gateProj_of_mem h₂ hwC₂]
  exact mem_interval_iff.mp hw

/-- If a convex set `C₁` intersects a gate-convex set `C₂`, its gate projection onto `C₂`
equals `C₁ ∩ C₂`. -/
theorem IsConvex.image_gateProj_eq_inter {C₁ C₂ : Set M} (h₁ : IsConvex C₁)
    (h₂ : IsGateConvex C₂) (hne : (C₁ ∩ C₂).Nonempty) :
    gateProj C₂ h₂ '' C₁ = C₁ ∩ C₂ := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨y, hy.1, gateProj_of_mem h₂ hy.2⟩⟩
  rintro ⟨x, hx, rfl⟩
  obtain ⟨z, hz₁, hz₂⟩ := hne
  exact ⟨h₁ hx hz₁ (mem_interval_gateProj C₂ h₂ x hz₂), gateProj_mem C₂ h₂ x⟩

private theorem isGate_inter_comp {C₁ C₂ : Set M} (h₁ : IsGateConvex C₁)
    (h₂ : IsGateConvex C₂) (hne : (C₁ ∩ C₂).Nonempty) (x : M) :
    IsGate (C₁ ∩ C₂) x (gateProj C₂ h₂ (gateProj C₁ h₁ x)) := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have himg : gateProj C₂ h₂ (gateProj C₁ h₁ x) ∈ gateProj C₂ h₂ '' C₁ :=
      ⟨gateProj C₁ h₁ x, gateProj_mem C₁ h₁ x, rfl⟩
    rwa [h₁.isConvex.image_gateProj_eq_inter h₂ hne] at himg
  · exact interval_comm z x ▸ interval_subset_of_mem
      (interval_comm x z ▸ mem_interval_gateProj C₁ h₁ x hz.1)
      (interval_comm (gateProj C₁ h₁ x) z ▸ mem_interval_gateProj C₂ h₂ _ hz.2)

/-- The nonempty intersection of two gate-convex sets is gate-convex. -/
theorem IsGateConvex.inter {C₁ C₂ : Set M} (h₁ : IsGateConvex C₁) (h₂ : IsGateConvex C₂)
    (hne : (C₁ ∩ C₂).Nonempty) : IsGateConvex (C₁ ∩ C₂) :=
  fun x ↦ ⟨gateProj C₂ h₂ (gateProj C₁ h₁ x), isGate_inter_comp h₁ h₂ hne x⟩

/-- Gate projection onto a nonempty intersection `C₁ ∩ C₂` equals `gateProj C₂ ∘ gateProj C₁`. -/
theorem gateProj_inter_left {C₁ C₂ : Set M} (h₁ : IsGateConvex C₁) (h₂ : IsGateConvex C₂)
    (hne : (C₁ ∩ C₂).Nonempty) (x : M) :
    gateProj (C₁ ∩ C₂) (h₁.inter h₂ hne) x = gateProj C₂ h₂ (gateProj C₁ h₁ x) :=
  ((eq_gateProj_iff (h₁.inter h₂ hne)).mpr (isGate_inter_comp h₁ h₂ hne x)).symm

/-- Gate projection onto a nonempty intersection `C₁ ∩ C₂` equals `gateProj C₁ ∘ gateProj C₂`. -/
theorem gateProj_inter_right {C₁ C₂ : Set M} (h₁ : IsGateConvex C₁) (h₂ : IsGateConvex C₂)
    (hne : (C₁ ∩ C₂).Nonempty) (x : M) :
    gateProj (C₁ ∩ C₂) (h₁.inter h₂ hne) x = gateProj C₁ h₁ (gateProj C₂ h₂ x) := by
  have hg : IsGate (C₁ ∩ C₂) x (gateProj C₁ h₁ (gateProj C₂ h₂ x)) := by
    rw [Set.inter_comm C₁ C₂]
    exact isGate_inter_comp h₂ h₁ (Set.inter_comm C₁ C₂ ▸ hne) x
  exact ((eq_gateProj_iff (h₁.inter h₂ hne)).mpr hg).symm

/-- Gate projections onto intersecting gate-convex sets commute. -/
theorem gateProj_inter_comm {C₁ C₂ : Set M} (h₁ : IsGateConvex C₁) (h₂ : IsGateConvex C₂)
    (hne : (C₁ ∩ C₂).Nonempty) (x : M) :
    gateProj C₂ h₂ (gateProj C₁ h₁ x) = gateProj C₁ h₁ (gateProj C₂ h₂ x) :=
  (gateProj_inter_left h₁ h₂ hne x).symm.trans (gateProj_inter_right h₁ h₂ hne x)

/-- If `C₂ ⊆ C₁`, projecting onto `C₁` and then onto `C₂` agrees with projecting directly
onto `C₂`. -/
theorem gateProj_subset_comp {C₁ C₂ : Set M} (hsub : C₂ ⊆ C₁) (h₁ : IsGateConvex C₁)
    (h₂ : IsGateConvex C₂) (x : M) :
    gateProj C₂ h₂ (gateProj C₁ h₁ x) = gateProj C₂ h₂ x := by
  refine (eq_gateProj_iff h₂).mpr ⟨gateProj_mem C₂ h₂ _, fun z hz ↦ ?_⟩
  exact interval_comm z x ▸ interval_subset_of_mem
    (interval_comm x z ▸ mem_interval_gateProj C₁ h₁ x (hsub hz))
    (interval_comm (gateProj C₁ h₁ x) z ▸
      mem_interval_gateProj C₂ h₂ (gateProj C₁ h₁ x) hz)

end Gates

/-! ### Interval distributive lattices and finite median rank -/

section IntervalLattice

variable {M : Type*} [MedianAlgebra M]

/-- Every median interval `interval b d` is a median subalgebra of `M`. -/
instance isMedianSubalgebra_interval (b d : M) : IsMedianSubalgebra (interval b d) :=
  (isConvex_interval b d).isMedianSubalgebra

/-- In an interval `interval b d`, `x` lies between `b` and `y` iff `y` lies between `x` and `d`. -/
theorem interval_le_iff_sup {b d x y : M} (hx : x ∈ interval b d) (hy : y ∈ interval b d) :
    median x y b = x ↔ median x y d = y := by
  rw [mem_interval_iff] at hx hy
  constructor
  · intro h
    have hby : median b y x = x := (median_comm_outer x y b).symm.trans h
    have hdyb : median d y b = y := (median_rotate b d y).symm.trans hy
    calc median x y d = median d y x := median_comm_outer x y d
      _ = median d y (median b y x) := by rw [hby]
      _ = median (median d y b) (median d y y) x := median_distrib_right d y b y x
      _ = y := by rw [hdyb, median_self_right, median_self_left]
  · intro h
    have hdxy : median d x y = y := (median_rotate d x y).trans h
    have hbxd : median b x d = x := (median_comm_right b d x).symm.trans hx
    calc median x y b = median b x y := (median_rotate b x y).symm
      _ = median b x (median d x y) := by rw [hdxy]
      _ = median (median b x d) (median b x x) y := median_distrib_right b x d x y
      _ = x := by rw [hbxd, median_self_right, median_self_left]

private lemma interval_mem_of_le_le {b u v x : M}
    (hu : median u v b = u) (hx : median x u b = x) : u ∈ interval v x := by
  rw [mem_interval_iff]
  have h1 : median v u b = u := (median_comm_left u v b).symm.trans hu
  have h2 : median b u x = x := (median_comm_outer x u b).symm.trans hx
  calc median v x u = median v u x := median_comm_right v x u
    _ = median v u (median b u x) := by rw [h2]
    _ = median (median v u b) (median v u u) x := median_distrib_right v u b u x
    _ = u := by rw [h1, median_self_right, median_self_left]

/-- Absorption identity `median (median u v b) u b = median u v b` for interval meets. -/
lemma interval_inf_le_left (u v b : M) : median (median u v b) u b = median u v b :=
  calc median (median u v b) u b = median u b (median u v b) := median_rotate _ _ _
    _ = median u b (median u b v) := by rw [median_comm_right u v b]
    _ = median u b v := median_absorb_right u b v
    _ = median u v b := median_comm_right u b v

/-- Absorption identity `median x (median x y d) d = median x y d` for interval joins. -/
lemma interval_le_sup_left (x y d : M) : median x (median x y d) d = median x y d :=
  calc median x (median x y d) d = median x d (median x y d) := median_comm_right _ _ _
    _ = median x d (median x d y) := by rw [median_comm_right x y d]
    _ = median x d y := median_absorb_right x d y
    _ = median x y d := median_comm_right x d y

/-- Canonical `DistribLattice` structure on a median interval `interval b d` with meet
`median x y b` and join `median x y d`. Registered as `@[instance_reducible] def` to avoid
typeclass clashes when `M` itself already carries an order. -/
@[expose, instance_reducible]
def intervalDistribLattice (b d : M) : DistribLattice (interval b d) where
  le x y := median x.1 y.1 b = x.1
  le_refl x := median_self_left x.1 b
  le_trans x y z hxy hyz := by
    have hxz := interval_subset_of_mem
      (mem_interval_iff.mpr ((median_comm_outer y.1 z.1 b).symm.trans hyz))
      (mem_interval_iff.mpr ((median_comm_outer x.1 y.1 b).symm.trans hxy))
    exact (median_comm_outer x.1 z.1 b).trans (mem_interval_iff.mp hxz)
  le_antisymm x y hxy hyx := Subtype.ext (hxy.symm.trans ((median_comm_left x.1 y.1 b).trans hyx))
  inf x y := ⟨median x.1 y.1 b, IsMedianSubalgebra.median_mem x.2 y.2 (left_mem_interval b d)⟩
  inf_le_left x y := interval_inf_le_left x.1 y.1 b
  inf_le_right x y := by
    change median (median x.1 y.1 b) y.1 b = median x.1 y.1 b
    rw [median_comm_left x.1 y.1 b]; exact interval_inf_le_left y.1 x.1 b
  le_inf x y z hxy hxz := by
    change median x.1 (median y.1 z.1 b) b = x.1
    calc median x.1 (median y.1 z.1 b) b
        = median x.1 b (median y.1 z.1 b) := median_comm_right _ _ _
      _ = median (median x.1 b y.1) (median x.1 b z.1) b := median_distrib_right x.1 b y.1 z.1 b
      _ = x.1 := by rw [median_comm_right x.1 b y.1, hxy, median_comm_right x.1 b z.1, hxz,
          median_self_left]
  sup x y := ⟨median x.1 y.1 d, IsMedianSubalgebra.median_mem x.2 y.2 (right_mem_interval b d)⟩
  le_sup_left x y := by
    rw [interval_le_iff_sup x.2 (IsMedianSubalgebra.median_mem x.2 y.2 (right_mem_interval b d))]
    exact interval_le_sup_left x.1 y.1 d
  le_sup_right x y := by
    rw [interval_le_iff_sup y.2 (IsMedianSubalgebra.median_mem x.2 y.2 (right_mem_interval b d))]
    rw [median_comm_left x.1 y.1 d]; exact interval_le_sup_left y.1 x.1 d
  sup_le x y z hxz hyz := by
    have hxz' := (interval_le_iff_sup x.2 z.2).mp hxz
    have hyz' := (interval_le_iff_sup y.2 z.2).mp hyz
    rw [interval_le_iff_sup (IsMedianSubalgebra.median_mem x.2 y.2 (right_mem_interval b d)) z.2]
    calc median (median x.1 y.1 d) z.1 d = median z.1 d (median x.1 y.1 d) := median_rotate _ _ _
      _ = median (median z.1 d x.1) (median z.1 d y.1) d := median_distrib_right z.1 d x.1 y.1 d
      _ = z.1 := by rw [median_comm_outer z.1 d x.1, median_comm_right x.1 d z.1, hxz',
          median_comm_outer z.1 d y.1, median_comm_right y.1 d z.1, hyz', median_self_left]
  le_sup_inf x y z := by
    let u := median x.1 y.1 d; let v := median x.1 z.1 d; let m := median u v b
    have hx_le_u : median x.1 u b = x.1 :=
      (interval_le_iff_sup x.2 (IsMedianSubalgebra.median_mem x.2 y.2
        (right_mem_interval b d))).mpr (interval_le_sup_left x.1 y.1 d)
    have hx_le_v : median x.1 v b = x.1 :=
      (interval_le_iff_sup x.2 (IsMedianSubalgebra.median_mem x.2 z.2
        (right_mem_interval b d))).mpr (interval_le_sup_left x.1 z.1 d)
    have hx_le_m : median x.1 m b = x.1 := by
      calc median x.1 m b = median x.1 b (median u v b) := median_comm_right _ _ _
        _ = median (median x.1 b u) (median x.1 b v) b := median_distrib_right x.1 b u v b
        _ = x.1 := by rw [median_comm_right x.1 b u, hx_le_u, median_comm_right x.1 b v, hx_le_v,
            median_self_left]
    have hmu : m ∈ interval u x.1 := interval_mem_of_le_le (interval_inf_le_left u v b) hx_le_m
    have hmv : m ∈ interval v x.1 := by
      have hm_le_v : median m v b = m := by
        dsimp [m]; rw [median_comm_left u v b]; exact interval_inf_le_left v u b
      exact interval_mem_of_le_le hm_le_v hx_le_m
    have hmall : m ∈ interval u v ∩ interval v x.1 ∩ interval x.1 u :=
      ⟨⟨median_mem_interval u v b, hmv⟩, interval_comm u x.1 ▸ hmu⟩
    rw [interval_inter_interval_inter_interval u v x.1, Set.mem_singleton_iff] at hmall
    have hx_eq : median x.1 (median y.1 z.1 b) d = m := by
      calc median x.1 (median y.1 z.1 b) d
          = median x.1 d (median y.1 z.1 b) := median_comm_right _ _ _
        _ = median (median x.1 d y.1) (median x.1 d z.1) (median x.1 d b) :=
            median_distrib_three x.1 d y.1 z.1 b
        _ = m := by rw [median_comm_right x.1 d y.1, median_comm_right x.1 d z.1,
            (median_comm_outer x.1 d b).trans x.2, hmall]
    change median m (median x.1 (median y.1 z.1 b) d) b = m
    rw [hx_eq, median_self_left]

/-- Canonical `BoundedOrder` structure on `interval b d` with `⊥ = b` and `⊤ = d`. -/
@[expose, instance_reducible]
def intervalBoundedOrder (b d : M) :
    @BoundedOrder (interval b d) (intervalDistribLattice b d).toLE :=
  let _ := intervalDistribLattice b d
  { top := ⟨d, right_mem_interval b d⟩
    le_top x := (median_comm_outer x.1 d b).trans x.2
    bot := ⟨b, left_mem_interval b d⟩
    bot_le x := median_self_mid b x.1 }

lemma intervalDistribLattice_le_iff (b d : M) (x y : interval b d) :
    @LE.le (interval b d) (intervalDistribLattice b d).toLE x y ↔ median x.1 y.1 b = x.1 :=
  Iff.rfl

@[simp] lemma intervalDistribLattice_inf_coe (b d : M) (x y : interval b d) :
    ((@Min.min (interval b d)
      (@SemilatticeInf.toMin _ (intervalDistribLattice b d).toSemilatticeInf)
      x y : interval b d) : M) = median x.1 y.1 b := rfl

@[simp] lemma intervalDistribLattice_sup_coe (b d : M) (x y : interval b d) :
    ((@Max.max (interval b d)
      (@SemilatticeSup.toMax _ (intervalDistribLattice b d).toSemilatticeSup)
      x y : interval b d) : M) = median x.1 y.1 d := rfl

@[simp] lemma intervalBoundedOrder_bot_coe (b d : M) :
    ((@Bot.bot (interval b d) (intervalBoundedOrder b d).toBot : interval b d) : M) = b := rfl

@[simp] lemma intervalBoundedOrder_top_coe (b d : M) :
    ((@Top.top (interval b d) (intervalBoundedOrder b d).toTop : interval b d) : M) = d := rfl

private lemma interval_eq_interval_inf_sup {b d : M} (x y : interval b d) :
    interval x.1 y.1 = interval (median x.1 y.1 b) (median x.1 y.1 d) := by
  apply Set.Subset.antisymm
  · refine (isConvex_interval _ _) ?_ ?_
    · rw [mem_interval_iff]
      calc median (median x.1 y.1 b) (median x.1 y.1 d) x.1
          = median (median x.1 y.1 b) (median x.1 y.1 d) (median x.1 y.1 x.1) := by
            rw [median_self_mid]
        _ = median x.1 y.1 (median b d x.1) := (median_distrib_three x.1 y.1 b d x.1).symm
        _ = x.1 := by rw [show median b d x.1 = x.1 from x.2, median_self_mid]
    · rw [mem_interval_iff]
      calc median (median x.1 y.1 b) (median x.1 y.1 d) y.1
          = median (median x.1 y.1 b) (median x.1 y.1 d) (median x.1 y.1 y.1) := by
            rw [median_self_right]
        _ = median x.1 y.1 (median b d y.1) := (median_distrib_three x.1 y.1 b d y.1).symm
        _ = y.1 := by rw [show median b d y.1 = y.1 from y.2, median_self_right]
  · exact (isConvex_interval x.1 y.1) (median_mem_interval x.1 y.1 b)
      (median_mem_interval x.1 y.1 d)

/-- The `DistribLattice.toMedianAlgebra` induced by `intervalDistribLattice b d` coincides with
the subtype median algebra structure `Subtype.instMedianAlgebra (interval b d)`. -/
theorem intervalDistribLattice_toMedianAlgebra_eq (b d : M) :
    @DistribLattice.toMedianAlgebra (interval b d) (intervalDistribLattice b d) =
      Subtype.instMedianAlgebra (interval b d) := by
  let _ := intervalDistribLattice b d
  ext x y z
  let p : interval b d := (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)
  have hmem (u v w : interval b d) (hle : u ≤ w) (hge : w ≤ v) : w.1 ∈ interval u.1 v.1 :=
    interval_comm v.1 u.1 ▸ interval_mem_of_le_le hge hle
  have hxy : p.1 ∈ interval x.1 y.1 := by
    rw [interval_eq_interval_inf_sup x y]
    exact hmem (x ⊓ y) (x ⊔ y) p (le_sup_left.trans le_sup_left)
      (sup_le (sup_le inf_le_sup (inf_le_left.trans le_sup_right))
        (inf_le_right.trans le_sup_left))
  have hyz : p.1 ∈ interval y.1 z.1 := by
    rw [interval_eq_interval_inf_sup y z]
    exact hmem (y ⊓ z) (y ⊔ z) p (le_sup_right.trans le_sup_left)
      (sup_le (sup_le (inf_le_right.trans le_sup_left) inf_le_sup)
        (inf_le_left.trans le_sup_right))
  have hzx : p.1 ∈ interval z.1 x.1 := by
    rw [interval_eq_interval_inf_sup z x]
    exact hmem (z ⊓ x) (z ⊔ x) p le_sup_right
      (sup_le (sup_le (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_left))
        inf_le_sup)
  have hall : p.1 ∈ interval x.1 y.1 ∩ interval y.1 z.1 ∩ interval z.1 x.1 := ⟨⟨hxy, hyz⟩, hzx⟩
  rw [interval_inter_interval_inter_interval x.1 y.1 z.1, Set.mem_singleton_iff] at hall
  exact hall

end IntervalLattice

section MedianRank

/-- A median algebra `M` has **median rank at most `r`** (`HasFiniteMedianRank M r`) if no
`(r + 1)`-cube `Fin (r + 1) → Bool` embeds injectively into `M`. -/
@[expose] def HasFiniteMedianRank (M : Type*) [MedianAlgebra M] (r : ℕ) : Prop :=
  ∀ f : MedianHom (Fin (r + 1) → Bool) M, ¬ Function.Injective f

lemma hasFiniteMedianRank_def (M : Type*) [MedianAlgebra M] (r : ℕ) :
    HasFiniteMedianRank M r = (∀ f : MedianHom (Fin (r + 1) → Bool) M, ¬ Function.Injective f) :=
  rfl

section RankAPI

variable {M : Type*} [MedianAlgebra M]

@[grind =] lemma hasFiniteMedianRank_iff {r : ℕ} :
    HasFiniteMedianRank M r ↔
      ∀ f : MedianHom (Fin (r + 1) → Bool) M, ¬ Function.Injective f := Iff.rfl

private def cubeExtendHom (r s : ℕ) :
    MedianHom (Fin (r + 1) → Bool) (Fin (s + 1) → Bool) where
  toFun g k := if h : k.1 < r + 1 then g ⟨k.1, h⟩ else false
  map_median' _ _ _ := by ext k; simp only [Pi.median_apply]; split_ifs <;> rfl

private lemma cubeExtendHom_injective {r s : ℕ} (hrs : r ≤ s) :
    Function.Injective (cubeExtendHom r s) := fun g₁ g₂ heq ↦ by
  ext j
  simpa [cubeExtendHom, j.2] using congrFun heq ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ hrs)⟩

/-- Monotonicity of `HasFiniteMedianRank` in the rank bound `r`. -/
theorem HasFiniteMedianRank.mono {r s : ℕ} (hr : HasFiniteMedianRank M r) (hrs : r ≤ s) :
    HasFiniteMedianRank M s :=
  fun f hf ↦ hr (f.comp (cubeExtendHom r s)) (hf.comp (cubeExtendHom_injective hrs))

/-- Transfer of `HasFiniteMedianRank` backwards along an injective `MedianHom`. -/
theorem HasFiniteMedianRank.of_injective {N : Type*} [MedianAlgebra N] {r : ℕ}
    (hN : HasFiniteMedianRank N r) {g : MedianHom M N} (hg : Function.Injective g) :
    HasFiniteMedianRank M r := fun f hf ↦ hN (g.comp f) (hg.comp hf)

/-- The `n`-cube `Fin n → Bool` has median rank at most `n`. -/
theorem hasFiniteMedianRank_fin_bool (n : ℕ) : HasFiniteMedianRank (Fin n → Bool) n := by
  intro f hf
  have hle := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have hlt : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
  omega

/-- The `n`-cube `Fin n → Bool` has median rank at most `r` iff `n ≤ r`. -/
theorem hasFiniteMedianRank_fin_bool_iff {n r : ℕ} :
    HasFiniteMedianRank (Fin n → Bool) r ↔ n ≤ r := by
  constructor
  · intro hr
    by_contra hlt
    push Not at hlt
    let e : MedianHom (Fin (r + 1) → Bool) (Fin n → Bool) :=
      { toFun := fun g k ↦ if hk : k.1 < r + 1 then g ⟨k.1, hk⟩ else false
        map_median' := fun _ _ _ ↦ by ext k; simp only [Pi.median_apply]; split_ifs <;> rfl }
    have he_inj : Function.Injective e := fun g₁ g₂ eq ↦ by
      ext j; simpa [e, j.2] using congrFun eq ⟨j.1, Nat.lt_of_lt_of_le j.2 hlt⟩
    exact hr e he_inj
  · exact (hasFiniteMedianRank_fin_bool n).mono

/-- Characterization of `HasFiniteMedianRank M r`: `M` has rank at most `r` iff no interval
`interval b d` contains `r + 1` pairwise `⊓`-disjoint non-bottom elements. -/
theorem hasFiniteMedianRank_iff_no_disjoint_family (r : ℕ) :
    HasFiniteMedianRank M r ↔
      ∀ b d : M, let _ := intervalDistribLattice b d; let _ := intervalBoundedOrder b d
        ¬ ∃ a : Fin (r + 1) → interval b d,
          (∀ i, a i ≠ ⊥) ∧ Pairwise (fun i j ↦ a i ⊓ a j = ⊥) := by
  constructor
  · intro hr b d
    let _ := intervalDistribLattice b d
    let _ := intervalBoundedOrder b d
    dsimp only
    rintro ⟨a, ha_ne, ha_pw⟩
    let S : (Fin (r + 1) → Bool) → Finset (Fin (r + 1)) :=
      fun u ↦ Finset.univ.filter fun i ↦ u i = true
    have hsup_inf (A B : Finset (Fin (r + 1))) : A.sup a ⊓ B.sup a = (A ∩ B).sup a := by
      rw [Finset.sup_inf_distrib_right]
      have hterm : ∀ i ∈ A, a i ⊓ B.sup a = if i ∈ B then a i else ⊥ := fun i _ ↦ by
        rw [Finset.sup_inf_distrib_left]
        by_cases hiB : i ∈ B
        · simp only [hiB, ↓reduceIte]
          refine le_antisymm (Finset.sup_le fun j _ ↦ ?_)
            (le_trans (by rw [inf_idem]) (Finset.le_sup hiB))
          by_cases hij : i = j
          · subst hij; exact inf_le_left
          · rw [ha_pw hij]; exact bot_le
        · simp only [hiB, ↓reduceIte, Finset.sup_eq_bot_iff]
          exact fun j hj ↦ ha_pw (fun hij ↦ hiB (hij ▸ hj))
      rw [Finset.sup_congr rfl hterm]
      ext1; simp [Finset.sup_ite, Finset.filter_mem_eq_inter]
    let g : MedianHom (Fin (r + 1) → Bool) (interval b d) :=
      { toFun := fun u ↦ (S u).sup a
        map_median' := fun u v w ↦ by
          have hmed_eq : S (median u v w) = (S u ∩ S v) ∪ (S v ∩ S w) ∪ (S w ∩ S u) := by
            ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_inter, Pi.median_apply, Bool.median_eq_true_iff]; tauto
          have hmap : (S (median u v w)).sup a =
              (S u).sup a ⊓ (S v).sup a ⊔ (S v).sup a ⊓ (S w).sup a ⊔
                (S w).sup a ⊓ (S u).sup a := by
            rw [hmed_eq, Finset.sup_union, Finset.sup_union, hsup_inf, hsup_inf, hsup_inf]
          have heq := congrArg (fun I : MedianAlgebra (interval b d) ↦
            @median _ I ((S u).sup a) ((S v).sup a) ((S w).sup a))
            (intervalDistribLattice_toMedianAlgebra_eq b d)
          simpa only [DistribLattice.toMedianAlgebra_median] using hmap.trans heq }
    refine hr ((IsMedianSubalgebra.subtypeHom (interval b d)).comp g) fun u v heq ↦ ?_
    have hgv : (S u).sup a = (S v).sup a := Subtype.ext heq
    ext i; apply Bool.eq_iff_iff.mpr
    have hsub (x y : Fin (r + 1) → Bool) (hxy : (S x).sup a = (S y).sup a) (hxi : x i = true) :
        y i = true := by
      have hbot : a i ⊓ (S y).sup a = a i :=
        inf_eq_left.mpr (hxy ▸ Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩))
      rw [Finset.sup_inf_distrib_left] at hbot
      by_contra hyi
      have hzero : (S y).sup (fun j ↦ a i ⊓ a j) = ⊥ := by
        rw [Finset.sup_eq_bot_iff]
        intro j hj
        exact ha_pw (fun h ↦ hyi (h ▸ (Finset.mem_filter.mp hj).2))
      exact ha_ne i (hbot.symm.trans hzero)
    exact ⟨hsub u v hgv, hsub v u hgv.symm⟩
  · intro hno f hf
    let b := f (fun _ ↦ false); let d := f (fun _ ↦ true)
    let _ := intervalDistribLattice b d; let _ := intervalBoundedOrder b d
    have hmem (u : Fin (r + 1) → Bool) : f u ∈ interval b d :=
      f.mapsTo_interval _ _ (mem_interval_iff.mpr (by ext k; simp))
    let e (i : Fin (r + 1)) : Fin (r + 1) → Bool := fun k ↦ decide (k = i)
    refine hno b d ⟨fun i ↦ ⟨f (e i), hmem (e i)⟩, fun i hbot ↦ ?_, fun i j hij ↦ ?_⟩
    · have hval : f (e i) = b := by
        simpa only [intervalBoundedOrder_bot_coe] using congrArg Subtype.val hbot
      exact absurd (congrFun (hf hval) i) (by simp [e])
    · apply Subtype.ext
      rw [intervalDistribLattice_inf_coe, intervalBoundedOrder_bot_coe, ← f.map_median]
      congr 1; ext k; simp only [Pi.median_apply, e]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]

end RankAPI

end MedianRank

end MedianAlgebra

/-- Median rank is invariant under `MedianEquiv`. -/
theorem MedianEquiv.hasFiniteMedianRank_iff {M N : Type*} [MedianAlgebra M] [MedianAlgebra N]
    (e : MedianEquiv M N) (r : ℕ) :
    MedianAlgebra.HasFiniteMedianRank M r ↔ MedianAlgebra.HasFiniteMedianRank N r :=
  ⟨fun hM ↦ hM.of_injective (g := e.symm.toMedianHom) e.symm.injective,
    fun hN ↦ hN.of_injective (g := e.toMedianHom) e.injective⟩

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive nontrivial witness: `{f : Fin 2 → Bool | f 0 = false}` is gate-convex in
`Fin 2 → Bool`. -/
theorem isGateConvex_subcube_finTwoBool :
    MedianAlgebra.IsGateConvex {f : Fin 2 → Bool | f 0 = false} := by
  intro f
  refine ⟨Function.update f 0 false, by simp, fun g hg ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hg
  rw [MedianAlgebra.mem_interval_iff]; ext k; rw [Pi.median_apply]
  match k with
  | ⟨0, _⟩ => simp [hg]
  | ⟨1, _⟩ => simp [Function.update]

/-- Positive nontrivial witness: gate projection of `fun _ ↦ true` onto
`{f : Fin 2 → Bool | f 0 = false}` sends coordinate `0` to `false` and preserves coordinate `1`. -/
theorem gateProj_subcube_finTwoBool_true :
    MedianAlgebra.gateProj {f : Fin 2 → Bool | f 0 = false} isGateConvex_subcube_finTwoBool
        (fun _ ↦ true) =
      fun k ↦ decide (k = 1) := by
  symm; rw [MedianAlgebra.eq_gateProj_iff]
  refine ⟨rfl, fun g hg ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hg
  rw [MedianAlgebra.mem_interval_iff]; ext k; rw [Pi.median_apply]
  match k with
  | ⟨0, _⟩ => simp [hg]
  | ⟨1, _⟩ => simp

/-- Negative nontrivial witness separating `IsConvex` from `IsGateConvex`: the eventually-false
sequences in `ℕ → Bool` form a nonempty convex set that is not gate-convex. -/
theorem not_isGateConvex_eventuallyFalse_natBool :
    MedianAlgebra.IsConvex {f : ℕ → Bool | ∃ N, ∀ n ≥ N, f n = false} ∧
    ({f : ℕ → Bool | ∃ N, ∀ n ≥ N, f n = false}).Nonempty ∧
    ¬ MedianAlgebra.IsGateConvex {f : ℕ → Bool | ∃ N, ∀ n ≥ N, f n = false} := by
  have hconv : MedianAlgebra.IsConvex {f : ℕ → Bool | ∃ N, ∀ n ≥ N, f n = false} := by
    rintro f ⟨Nf, hf⟩ g ⟨Ng, hg⟩ u hu
    refine ⟨max Nf Ng, fun n hn ↦ ?_⟩
    have hun := congrFun (MedianAlgebra.mem_interval_iff.mp hu) n
    rw [Pi.median_apply, hf n (le_trans (le_max_left _ _) hn),
      hg n (le_trans (le_max_right _ _) hn), MedianAlgebra.median_self_left] at hun
    exact hun.symm
  refine ⟨hconv, ⟨fun _ ↦ false, 0, fun _ _ ↦ rfl⟩, fun hgc ↦ ?_⟩
  obtain ⟨y, ⟨N, hy⟩, hy_gate⟩ := hgc (fun _ ↦ true)
  let z : ℕ → Bool := fun n ↦ if n = N then true else y n
  have hz : z ∈ {f : ℕ → Bool | ∃ M, ∀ n ≥ M, f n = false} :=
    ⟨N + 1, fun n hn ↦ by
      have hne : n ≠ N := by omega
      simp [z, hne, hy n (by omega)]⟩
  have hN := congrFun (MedianAlgebra.mem_interval_iff.mp (hy_gate z hz)) N
  simp only [Pi.median_apply, z, ↓reduceIte, hy N (le_refl N)] at hN
  exact absurd hN (by decide)

/-- Positive and negative exact median rank witness: `Fin 2 → Bool` has median rank `2` and
does not have median rank `1`. -/
private theorem hasFiniteMedianRank_finTwoBool_witness :
    MedianAlgebra.HasFiniteMedianRank (Fin 2 → Bool) 2 ∧
    ¬ MedianAlgebra.HasFiniteMedianRank (Fin 2 → Bool) 1 :=
  ⟨MedianAlgebra.hasFiniteMedianRank_fin_bool 2, by
    rw [MedianAlgebra.hasFiniteMedianRank_fin_bool_iff]; omega⟩

end Witnesses

end PaperLib

end
