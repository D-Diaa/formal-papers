module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import PaperLib.Combinatorics.AbstractCubeComplex.Links
public import PaperLib.Topology.Homotopy.CofiberGluing

import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.NDRPair

/-!
# Alpha-Thickenings, Minimal Cubes, and Pushout Gluing

This module defines the `α`-thickening `X.thickening α` (`Th_α(X)`) and Osajda thickening
`X.osajdaThickening` (`Th_1(X)`) of an abstract cube complex `X`, proves the unique minimal cube
lemma (`minCubeOfThickening`), and establishes pushout-gluing and contractibility helpers for
geometric realizations of `PreAbstractSimplicialComplex` unions.

## Main declarations

- **Thickenings**: `AbstractCubeComplex.thickening`, `AbstractCubeComplex.osajdaThickening`,
  `AbstractCubeComplex.mem_thickening_iff`, `AbstractCubeComplex.mem_osajdaThickening_iff`,
  `AbstractCubeComplex.oneSkeleton_thickening_adj_iff`,
  `AbstractCubeComplex.oneSkeleton_osajdaThickening_adj_iff`,
  `AbstractCubeComplex.thickeningComap`, `AbstractCubeComplex.thickeningProj`,
  `AbstractCubeComplex.thickeningSection`.
- **Minimal cube**: `AbstractCubeComplex.minCube`, `AbstractCubeComplex.minCube_subset_iff`,
  `AbstractCubeComplex.minCubeOfThickening`,
  `AbstractCubeComplex.minCubeOfThickening_subset_iff`,
  `AbstractCubeComplex.minCubeOfThickening_unique`, `AbstractCubeComplex.minCubeOfThickening_mono`.
- **Pushout gluing & realization helpers**:
  `PreAbstractSimplicialComplex.Realization.homotopyEquiv_of_sup_inf`,
  `PreAbstractSimplicialComplex.Realization.homotopyEquivOfIsEmpty`,
  `PreAbstractSimplicialComplex.Realization.homotopyEquivOfContractible`,
  `PreAbstractSimplicialComplex.Realization.contractibleSpace_of_isCone`,
  `PreAbstractSimplicialComplex.Realization.cast`.
-/

public section

noncomputable section

open Finset Set CategoryTheory ContinuousMap Topology
open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

universe u v

/-! ### 1. Alpha-Thickening and Osajda Thickening -/

namespace AbstractCubeComplex

section ThickeningDefs
variable {V : Type*}

/-- The `α`-thickening `Th_α(X)` of an abstract cube complex `X` along a map `α : Y → V`:
a nonempty finite set `τ : Finset Y` spans a simplex iff `α '' τ` is contained in a common cube
of `X`. -/
@[expose] def thickening (X : AbstractCubeComplex V) {Y : Type*} (α : Y → V) :
    AbstractSimplicialComplex Y where
  faces := { τ : Finset Y | τ.Nonempty ∧ ∃ σ ∈ X, ∀ y ∈ τ, α y ∈ σ }
  isRelLowerSet_faces := fun {_} ⟨hne, σ, hσ, hsub⟩ ↦
    ⟨hne, fun _ hle hne' ↦ ⟨hne', σ, hσ, fun y hy ↦ hsub y (hle hy)⟩⟩
  singleton_mem y := ⟨Finset.singleton_nonempty y, {α y}, X.singleton_mem (α y), fun z hz ↦ by
    simp only [Finset.mem_singleton] at hz; simp [hz]⟩

/-- Osajda's thickening `Th_1(X) = Th_id(X)` on the vertex type `V` of `X`. -/
@[expose] def osajdaThickening (X : AbstractCubeComplex V) : AbstractSimplicialComplex V :=
  X.thickening id

lemma thickening_def (X : AbstractCubeComplex V) {Y : Type*} (α : Y → V) :
    (X.thickening α).faces = { τ : Finset Y | τ.Nonempty ∧ ∃ σ ∈ X, ∀ y ∈ τ, α y ∈ σ } := rfl

lemma osajdaThickening_def (X : AbstractCubeComplex V) :
    X.osajdaThickening = X.thickening id := rfl

@[simp, grind =] lemma mem_thickening_iff {X : AbstractCubeComplex V} {Y : Type*} {α : Y → V}
    {τ : Finset Y} :
    τ ∈ X.thickening α ↔ τ.Nonempty ∧ ∃ σ ∈ X, ∀ y ∈ τ, α y ∈ σ := Iff.rfl

lemma mem_thickening_image_iff [DecidableEq V] {X : AbstractCubeComplex V} {Y : Type*}
    {α : Y → V} {τ : Finset Y} :
    τ ∈ X.thickening α ↔ τ.Nonempty ∧ ∃ σ ∈ X, τ.image α ⊆ σ := by
  simp only [mem_thickening_iff, Finset.image_subset_iff]

@[simp, grind =] lemma mem_osajdaThickening_iff {X : AbstractCubeComplex V} {τ : Finset V} :
    τ ∈ X.osajdaThickening ↔ τ.Nonempty ∧ ∃ σ ∈ X, τ ⊆ σ := by
  simp [osajdaThickening_def, Finset.subset_iff]

lemma mem_osajdaThickening_of_mem {X : AbstractCubeComplex V} {σ : Finset V} (hσ : σ ∈ X) :
    σ ∈ X.osajdaThickening :=
  mem_osajdaThickening_iff.mpr ⟨X.nonempty_of_mem hσ, σ, hσ, Finset.Subset.rfl⟩

@[simp, grind =] lemma oneSkeleton_thickening_adj_iff {X : AbstractCubeComplex V} {Y : Type*}
    {α : Y → V} {y₁ y₂ : Y} :
    (X.thickening α).oneSkeleton.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ X.cubicalAdj (α y₁) (α y₂) := by
  classical
  rw [AbstractSimplicialComplex.oneSkeleton_adj]
  refine and_congr_right fun _ ↦ ?_
  simp only [mem_thickening_iff, Finset.insert_nonempty, true_and, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, cubicalAdj_iff]

@[simp, grind =] lemma oneSkeleton_osajdaThickening_adj_iff {X : AbstractCubeComplex V}
    {u v : V} :
    X.osajdaThickening.oneSkeleton.Adj u v ↔ u ≠ v ∧ X.cubicalAdj u v :=
  oneSkeleton_thickening_adj_iff

lemma oneSkeleton_osajdaThickening_eq (X : AbstractCubeComplex V) :
    X.osajdaThickening.oneSkeleton = X.cubicalAdjGraph := by
  ext u v; simp [oneSkeleton_osajdaThickening_adj_iff]

/-- Precomposition of `α` induces a simplicial map `Th_{α ∘ f}(X) → Th_α(X)`. -/
def thickeningComap (X : AbstractCubeComplex V) {Y Z : Type*} (α : Y → V) (f : Z → Y)
    [DecidableEq Y] :
    SimplicialMap (X.thickening (α ∘ f)).toPreAbstractSimplicialComplex
      (X.thickening α).toPreAbstractSimplicialComplex where
  toFun := f
  map_face' _ hτ := by
    obtain ⟨hne, σ, hσ, hsub⟩ := mem_thickening_iff.mp hτ
    refine mem_thickening_iff.mpr ⟨hne.image f, σ, hσ, fun y hy ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact hsub z hz

@[simp] lemma coe_thickeningComap (X : AbstractCubeComplex V) {Y Z : Type*} (α : Y → V)
    (f : Z → Y) [DecidableEq Y] : ⇑(X.thickeningComap α f) = f := by
  unfold thickeningComap; rfl

/-- Canonical simplicial projection `α : Th_α(X) → Th_1(X)`. -/
def thickeningProj (X : AbstractCubeComplex V) {Y : Type*} (α : Y → V) [DecidableEq V] :
    SimplicialMap (X.thickening α).toPreAbstractSimplicialComplex
      X.osajdaThickening.toPreAbstractSimplicialComplex :=
  X.thickeningComap id α

@[simp] lemma coe_thickeningProj (X : AbstractCubeComplex V) {Y : Type*} (α : Y → V)
    [DecidableEq V] : ⇑(X.thickeningProj α) = α := by
  unfold thickeningProj; exact coe_thickeningComap X id α

/-- Any right inverse `s : V → Y` of `α` (`∀ v, α (s v) = v`) defines a simplicial inclusion
`Th_1(X) → Th_α(X)`. -/
def thickeningSection (X : AbstractCubeComplex V) {Y : Type*} {α : Y → V}
    (s : V → Y) (hs : ∀ v, α (s v) = v) [DecidableEq Y] :
    SimplicialMap X.osajdaThickening.toPreAbstractSimplicialComplex
      (X.thickening α).toPreAbstractSimplicialComplex where
  toFun := s
  map_face' _ hτ := by
    obtain ⟨hne, σ, hσ, hsub⟩ := mem_osajdaThickening_iff.mp hτ
    refine mem_thickening_iff.mpr ⟨hne.image s, σ, hσ, fun y hy ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    rw [hs v]; exact hsub hv

@[simp] lemma coe_thickeningSection (X : AbstractCubeComplex V) {Y : Type*} {α : Y → V}
    (s : V → Y) (hs : ∀ v, α (s v) = v) [DecidableEq Y] :
    ⇑(X.thickeningSection s hs) = s := by
  unfold thickeningSection; rfl

/-- Monotonicity of thickening under subcomplex inclusion `X ≤ X'`. -/
lemma thickening_mono {X X' : AbstractCubeComplex V} (h : ∀ σ ∈ X, σ ∈ X')
    {Y : Type*} (α : Y → V) : X.thickening α ≤ X'.thickening α :=
  fun _ ⟨hne, σ, hσ, hsub⟩ ↦ ⟨hne, σ, h σ hσ, hsub⟩

/-- Restriction inclusion `(X.restrict U).thickening α ≤ X.thickening (Subtype.val ∘ α)`. -/
lemma thickening_restrict_le (X : AbstractCubeComplex V) (U : Set V) {Y : Type*} (α : Y → U) :
    (X.restrict U).thickening α ≤ X.thickening (Subtype.val ∘ α) := by
  classical
  rintro τ ⟨hne, σ, hσ, hsub⟩
  exact ⟨hne, σ.image Subtype.val, (mem_restrict_iff.mp hσ), fun y hy ↦
    Finset.mem_image_of_mem _ (hsub y hy)⟩

/-- When `α` is constant onto a singleton vertex, `X.thickening α = ⊤` (a single full simplex). -/
lemma thickening_const_eq_top (X : AbstractCubeComplex V) {Y : Type*} (v₀ : V) :
    X.thickening (fun _ : Y ↦ v₀) = ⊤ := by
  ext τ
  change τ ∈ X.thickening (fun _ : Y ↦ v₀) ↔ τ ∈ (⊤ : AbstractSimplicialComplex Y)
  rw [mem_thickening_iff, TauCeti.AbstractSimplicialComplex.mem_top_iff]
  exact ⟨And.left, fun hne ↦
    ⟨hne, {v₀}, X.singleton_mem v₀, fun _ _ ↦ Finset.mem_singleton_self v₀⟩⟩

end ThickeningDefs

/-! ### 2. Minimal Cube Containing a Simplex -/

section MinCube
variable {V : Type*}

private lemma exists_unique_minCube {X : AbstractCubeComplex V} {S : Finset V}
    (hSne : S.Nonempty) (hS : ∃ σ ∈ X, S ⊆ σ) :
    ∃ c ∈ X, S ⊆ c ∧ ∀ ρ ∈ X, S ⊆ ρ → c ⊆ ρ := by
  classical
  let P : Finset V → Prop := fun τ ↦ τ ∈ X ∧ S ⊆ τ
  have hP : ∃ n : ℕ, ∃ τ : Finset V, P τ ∧ τ.card = n :=
    let ⟨σ, hσ, hSσ⟩ := hS; ⟨σ.card, σ, ⟨hσ, hSσ⟩, rfl⟩
  obtain ⟨c, ⟨hcX, hSc⟩, hccard⟩ := Nat.find_spec hP
  refine ⟨c, hcX, hSc, fun ρ hρ hSρ ↦ ?_⟩
  have hne_inter : (c ∩ ρ).Nonempty :=
    let ⟨v, hv⟩ := hSne; ⟨v, Finset.mem_inter.mpr ⟨hSc hv, hSρ hv⟩⟩
  have hinterX : c ∩ ρ ∈ X := X.inter_mem hcX hρ hne_inter
  have hle : c.card ≤ (c ∩ ρ).card := hccard ▸
    Nat.find_min' hP ⟨c ∩ ρ, ⟨hinterX, Finset.subset_inter hSc hSρ⟩, rfl⟩
  exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle) ▸ Finset.inter_subset_right

/-- The unique minimal cube `□_S ∈ X` containing a nonempty finite vertex set `S` that lies in at
least one cube of `X`. -/
def minCube (X : AbstractCubeComplex V) {S : Finset V} (hSne : S.Nonempty)
    (hS : ∃ σ ∈ X, S ⊆ σ) : { c : Finset V // c ∈ X } :=
  ⟨(exists_unique_minCube hSne hS).choose, (exists_unique_minCube hSne hS).choose_spec.1⟩

lemma subset_minCube {X : AbstractCubeComplex V} {S : Finset V} (hSne : S.Nonempty)
    (hS : ∃ σ ∈ X, S ⊆ σ) : S ⊆ (X.minCube hSne hS).1 :=
  (exists_unique_minCube hSne hS).choose_spec.2.1

lemma minCube_subset_of_subset {X : AbstractCubeComplex V} {S : Finset V} (hSne : S.Nonempty)
    (hS : ∃ σ ∈ X, S ⊆ σ) {ρ : Finset V} (hρ : ρ ∈ X) (hSρ : S ⊆ ρ) :
    (X.minCube hSne hS).1 ⊆ ρ :=
  (exists_unique_minCube hSne hS).choose_spec.2.2 ρ hρ hSρ

@[simp, grind =] lemma minCube_subset_iff {X : AbstractCubeComplex V} {S : Finset V}
    (hSne : S.Nonempty) (hS : ∃ σ ∈ X, S ⊆ σ) {ρ : Finset V} (hρ : ρ ∈ X) :
    (X.minCube hSne hS).1 ⊆ ρ ↔ S ⊆ ρ :=
  ⟨fun h ↦ (subset_minCube hSne hS).trans h, minCube_subset_of_subset hSne hS hρ⟩

lemma minCube_unique {X : AbstractCubeComplex V} {S : Finset V} (hSne : S.Nonempty)
    (hS : ∃ σ ∈ X, S ⊆ σ) {c : Finset V} (hc : c ∈ X) (hSc : S ⊆ c)
    (hmin : ∀ ρ ∈ X, S ⊆ ρ → c ⊆ ρ) : c = (X.minCube hSne hS).1 :=
  Finset.Subset.antisymm (hmin _ (X.minCube hSne hS).2 (subset_minCube hSne hS))
    (minCube_subset_of_subset hSne hS hc hSc)

/-- **Unique minimal cube of a thickening simplex**: for any simplex `σ ∈ X.thickening α`,
`X.minCubeOfThickening hσ` is the unique minimal cube `□_σ ∈ X` containing `{ α y | y ∈ σ }`. -/
def minCubeOfThickening {X : AbstractCubeComplex V} {Y : Type*} {α : Y → V}
    {σ : Finset Y} (hσ : σ ∈ X.thickening α) : { c : Finset V // c ∈ X } := by
  classical
  exact X.minCube ((mem_thickening_iff.mp hσ).1.image α)
    (let ⟨ρ, hρ, hsub⟩ := (mem_thickening_iff.mp hσ).2
     ⟨ρ, hρ, Finset.image_subset_iff.mpr hsub⟩)

lemma mem_minCubeOfThickening_of_mem {X : AbstractCubeComplex V} {Y : Type*} {α : Y → V}
    {σ : Finset Y} (hσ : σ ∈ X.thickening α) {y : Y} (hy : y ∈ σ) :
    α y ∈ (X.minCubeOfThickening hσ).1 := by
  classical
  exact subset_minCube _ _ (Finset.mem_image_of_mem α hy)

@[simp, grind =] lemma minCubeOfThickening_subset_iff {X : AbstractCubeComplex V} {Y : Type*}
    {α : Y → V} {σ : Finset Y} (hσ : σ ∈ X.thickening α) {ρ : Finset V} (hρ : ρ ∈ X) :
    (X.minCubeOfThickening hσ).1 ⊆ ρ ↔ ∀ y ∈ σ, α y ∈ ρ := by
  classical
  rw [minCubeOfThickening, minCube_subset_iff _ _ hρ, Finset.image_subset_iff]

lemma minCubeOfThickening_unique {X : AbstractCubeComplex V} {Y : Type*} {α : Y → V}
    {σ : Finset Y} (hσ : σ ∈ X.thickening α) {c : Finset V} (hc : c ∈ X)
    (hsub : ∀ y ∈ σ, α y ∈ c) (hmin : ∀ ρ ∈ X, (∀ y ∈ σ, α y ∈ ρ) → c ⊆ ρ) :
    c = (X.minCubeOfThickening hσ).1 :=
  Finset.Subset.antisymm
    (hmin _ (X.minCubeOfThickening hσ).2 (fun _ hy ↦ mem_minCubeOfThickening_of_mem hσ hy))
    ((minCubeOfThickening_subset_iff hσ hc).mpr hsub)

lemma minCubeOfThickening_mono {X : AbstractCubeComplex V} {Y : Type*} {α : Y → V}
    {τ σ : Finset Y} (hτ : τ ∈ X.thickening α) (hσ : σ ∈ X.thickening α) (hτσ : τ ⊆ σ) :
    (X.minCubeOfThickening hτ).1 ⊆ (X.minCubeOfThickening hσ).1 :=
  (minCubeOfThickening_subset_iff hτ (X.minCubeOfThickening hσ).2).mpr
    fun _ hy ↦ mem_minCubeOfThickening_of_mem hσ (hτσ hy)

@[simp] lemma minCubeOfThickening_singleton {X : AbstractCubeComplex V} {Y : Type*} {α : Y → V}
    (y : Y) :
    (X.minCubeOfThickening ((X.thickening α).singleton_mem y)).1 = {α y} :=
  (minCubeOfThickening_unique ((X.thickening α).singleton_mem y) (X.singleton_mem (α y))
    (fun z hz ↦ by simp only [Finset.mem_singleton] at hz; simp [hz])
    (fun ρ _ hsub ↦ Finset.singleton_subset_iff.mpr (hsub y (Finset.mem_singleton_self y)))).symm

end MinCube

end AbstractCubeComplex

/-! ### 3. Pushout Gluing for Realizations of Precomplex Unions -/

namespace PreAbstractSimplicialComplex.Realization

section PushoutGluing

private lemma hasHomotopyExtensionProperty_precomplex_inclusion {ι : Type u}
    {P Q : PreAbstractSimplicialComplex ι} (hPQ : P ≤ Q) :
    TauCeti.HasHomotopyExtensionProperty
      (Set.range (PreAbstractSimplicialComplex.inclusion hPQ)) := by
  classical
  let e : Q.Realization ≃ₜ AbstractSimplicialComplex.Realization Q.vertexComplex :=
    (AbstractSimplicialComplex.subcomplexPolyhedronHomeomorph (le_top Q)).symm
  have hhep : TauCeti.HasHomotopyExtensionProperty
      {y : AbstractSimplicialComplex.Realization Q.vertexComplex |
        y.1.support ∈ P.comap Subtype.val} :=
    AbstractSimplicialComplex.hasHomotopyExtensionProperty_setOf_support_mem
      Q.vertexComplex (P.comap Subtype.val)
  have himg : e.symm '' {y : AbstractSimplicialComplex.Realization Q.vertexComplex |
      y.1.support ∈ P.comap Subtype.val} =
      Set.range (PreAbstractSimplicialComplex.inclusion hPQ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hsupp : (e.symm y).1.1.support ∈ P := by
        change ((AbstractSimplicialComplex.subcomplexPolyhedronHomeomorph (le_top Q))
          y).1.1.support ∈ P
        rw [AbstractSimplicialComplex.subcomplexPolyhedronHomeomorph_apply_val,
          TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
        exact hy
      exact ⟨⟨(e.symm y).1, hsupp⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨e ⟨y.1, hPQ y.2⟩, ?_, e.symm_apply_apply _⟩
      change (e ⟨y.1, hPQ y.2⟩).1.support.image Subtype.val ∈ P
      have hsupp : ((AbstractSimplicialComplex.subcomplexPolyhedronHomeomorph (le_top Q))
          (e ⟨y.1, hPQ y.2⟩)).1.1.support ∈ P := by
        change (e.symm (e ⟨y.1, hPQ y.2⟩)).1.1.support ∈ P
        rw [e.symm_apply_apply]; exact y.2
      rwa [AbstractSimplicialComplex.subcomplexPolyhedronHomeomorph_apply_val,
        TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap] at hsupp
  simpa only [himg] using hhep.image e.symm

private lemma isEmbedding_inclusion {ι : Type u}
    {P Q : PreAbstractSimplicialComplex ι} (hPQ : P ≤ Q) :
    IsEmbedding (PreAbstractSimplicialComplex.inclusion hPQ) :=
  Topology.IsEmbedding.inclusion
    (s := {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) |
      x.1.support ∈ P})
    (t := {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) |
      x.1.support ∈ Q})
    fun _ hx ↦ hPQ hx

private lemma isClosedEmbedding_inclusion {ι : Type u}
    {P Q : PreAbstractSimplicialComplex ι} (hPQ : P ≤ Q) :
    IsClosedEmbedding (PreAbstractSimplicialComplex.inclusion hPQ) where
  toIsEmbedding := isEmbedding_inclusion hPQ
  isClosed_range := by
    have hrg : Set.range (PreAbstractSimplicialComplex.inclusion hPQ) =
        {x : Q.Realization | x.1.1.support ∈ P} := by
      ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
    rw [hrg]
    exact (AbstractSimplicialComplex.isClosed_setOf_support_mem (le_top P)).preimage
      continuous_subtype_val

private theorem isPushout_sup_inf {ι : Type u} (A B : PreAbstractSimplicialComplex ι) :
    IsPushout
      (TopCat.ofHom (PreAbstractSimplicialComplex.inclusion (inf_le_left : A ⊓ B ≤ A)))
      (TopCat.ofHom (PreAbstractSimplicialComplex.inclusion (inf_le_right : A ⊓ B ≤ B)))
      (TopCat.ofHom (PreAbstractSimplicialComplex.inclusion (le_sup_left : A ≤ A ⊔ B)))
      (TopCat.ofHom (PreAbstractSimplicialComplex.inclusion (le_sup_right : B ≤ A ⊔ B))) := by
  classical
  let f := TopCat.ofHom (PreAbstractSimplicialComplex.inclusion (inf_le_left : A ⊓ B ≤ A))
  let g := TopCat.ofHom (PreAbstractSimplicialComplex.inclusion (inf_le_right : A ⊓ B ≤ B))
  let j := TopCat.ofHom (PreAbstractSimplicialComplex.inclusion (le_sup_left : A ≤ A ⊔ B))
  let k := TopCat.ofHom (PreAbstractSimplicialComplex.inclusion (le_sup_right : B ≤ A ⊔ B))
  have hw : f ≫ j = g ≫ k := by ext x; rfl
  refine IsPushout.of_isColimit' ⟨hw⟩ (Limits.PushoutCocone.IsColimit.mk hw
    (fun s ↦ TopCat.ofHom ⟨fun x ↦
        if hx : x.1.1.support ∈ A then s.inl ⟨x.1, hx⟩
        else s.inr ⟨x.1, x.2.resolve_left hx⟩, by
      let descFun : (A ⊔ B).Realization → s.pt := fun x ↦
        if hx : x.1.1.support ∈ A then s.inl ⟨x.1, hx⟩ else s.inr ⟨x.1, x.2.resolve_left hx⟩
      rw [continuous_iff_isClosed]
      intro F hF
      have heq : descFun ⁻¹' F =
          (j.hom '' (s.inl.hom ⁻¹' F)) ∪ (k.hom '' (s.inr.hom ⁻¹' F)) := by
        ext x; constructor
        · intro hxF
          by_cases hxA : x.1.1.support ∈ A
          · exact Or.inl ⟨⟨x.1, hxA⟩, by simpa [descFun, hxA] using hxF, rfl⟩
          · exact Or.inr ⟨⟨x.1, x.2.resolve_left hxA⟩, by simpa [descFun, hxA] using hxF, rfl⟩
        · rintro (⟨y, hyF, rfl⟩ | ⟨y, hyF, rfl⟩)
          · change (if hx : y.1.1.support ∈ A then s.inl ⟨y.1, hx⟩
              else s.inr ⟨y.1, (Or.inl y.2 : y.1.1.support ∈ A ⊔ B).resolve_left hx⟩) ∈ F
            rwa [dite_eq_left y.2]
          · change (if hx : y.1.1.support ∈ A then s.inl ⟨y.1, hx⟩
              else s.inr ⟨y.1, (Or.inr y.2 : y.1.1.support ∈ A ⊔ B).resolve_left hx⟩) ∈ F
            by_cases hxA : y.1.1.support ∈ A
            · rw [dite_eq_left hxA]
              have hcond := ConcreteCategory.congr_hom s.condition ⟨y.1, hxA, y.2⟩
              change s.inl ⟨y.1, hxA⟩ = s.inr y at hcond; rwa [hcond]
            · rwa [dite_eq_right hxA]
      rw [heq]
      exact ((isClosedEmbedding_inclusion (le_sup_left : A ≤ A ⊔ B)).isClosedMap _
          (hF.preimage s.inl.hom.continuous)).union
        ((isClosedEmbedding_inclusion (le_sup_right : B ≤ A ⊔ B)).isClosedMap _
          (hF.preimage s.inr.hom.continuous))⟩)
    (fun s ↦ by ext y; exact dite_eq_left y.2)
    (fun s ↦ by
      ext y
      change (if hy : y.1.1.support ∈ A then s.inl ⟨y.1, hy⟩
          else s.inr ⟨y.1, (Or.inr y.2 : y.1.1.support ∈ A ⊔ B).resolve_left hy⟩) = s.inr y
      by_cases hyA : y.1.1.support ∈ A
      · rw [dite_eq_left hyA]; exact ConcreteCategory.congr_hom s.condition ⟨y.1, hyA, y.2⟩
      · rw [dite_eq_right hyA])
    (fun s d h1 h2 ↦ by
      ext x; symm
      change (if hx : x.1.1.support ∈ A then s.inl ⟨x.1, hx⟩
          else s.inr ⟨x.1, x.2.resolve_left hx⟩) = d x
      by_cases hxA : x.1.1.support ∈ A
      · rw [dite_eq_left hxA]; exact (ConcreteCategory.congr_hom h1 ⟨x.1, hxA⟩).symm
      · rw [dite_eq_right hxA]
        exact (ConcreteCategory.congr_hom h2 ⟨x.1, x.2.resolve_left hxA⟩).symm))

private def castHomotopyPushout {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {f₁ f₂ : C(A, X)} {g₁ g₂ : C(A, Y)} (hf : f₁ = f₂) (hg : g₁ = g₂) :
    HomotopyPushout f₁ g₁ ≃ₜ HomotopyPushout f₂ g₂ := by
  subst hf; subst hg; exact Homeomorph.refl _

private lemma castHomotopyPushout_mkCyl {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {f₁ f₂ : C(A, X)} {g₁ g₂ : C(A, Y)} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (q : unitInterval × A) :
    castHomotopyPushout hf hg (HomotopyPushout.mkCyl f₁ g₁ q) =
      HomotopyPushout.mkCyl f₂ g₂ q := by subst hf hg; rfl

private lemma castHomotopyPushout_inl {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {f₁ f₂ : C(A, X)} {g₁ g₂ : C(A, Y)} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (x : X) :
    castHomotopyPushout hf hg (HomotopyPushout.inl f₁ g₁ x) = HomotopyPushout.inl f₂ g₂ x := by
  subst hf hg; rfl

private lemma castHomotopyPushout_inr {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {f₁ f₂ : C(A, X)} {g₁ g₂ : C(A, Y)} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (y : Y) :
    castHomotopyPushout hf hg (HomotopyPushout.inr f₁ g₁ y) = HomotopyPushout.inr f₂ g₂ y := by
  subst hf hg; rfl

/-- **Pushout gluing for precomplex unions**: if `F : |(A ⊔ B)| → |(A' ⊔ B')|` restricts on
`|A|`, `|B|`, and `|(A ⊓ B)|` to homotopy equivalences into `|A'|`, `|B'|`, and `|(A' ⊓ B')|`
respectively, then `F` itself is the forward map of a homotopy equivalence
`|(A ⊔ B)| ≃ₕ |(A' ⊔ B')|`. -/
theorem homotopyEquiv_of_sup_inf {ι : Type u} {ι' : Type v}
    (A B : PreAbstractSimplicialComplex ι) (A' B' : PreAbstractSimplicialComplex ι')
    (F : C((A ⊔ B).Realization, (A' ⊔ B').Realization))
    (eA : A.Realization ≃ₕ A'.Realization)
    (eB : B.Realization ≃ₕ B'.Realization)
    (eAB : (A ⊓ B).Realization ≃ₕ (A' ⊓ B').Realization)
    (hA : F.comp (PreAbstractSimplicialComplex.inclusion le_sup_left) =
      (PreAbstractSimplicialComplex.inclusion le_sup_left).comp eA.toFun)
    (hB : F.comp (PreAbstractSimplicialComplex.inclusion le_sup_right) =
      (PreAbstractSimplicialComplex.inclusion le_sup_right).comp eB.toFun)
    (hAB_left : eA.toFun.comp (PreAbstractSimplicialComplex.inclusion inf_le_left) =
      (PreAbstractSimplicialComplex.inclusion inf_le_left).comp eAB.toFun)
    (hAB_right : eB.toFun.comp (PreAbstractSimplicialComplex.inclusion inf_le_right) =
      (PreAbstractSimplicialComplex.inclusion inf_le_right).comp eAB.toFun) :
    ∃ e : (A ⊔ B).Realization ≃ₕ (A' ⊔ B').Realization, e.toFun = F := by
  have hp := isPushout_sup_inf A B
  have hp' := isPushout_sup_inf A' B'
  let f : TopCat.of (A ⊓ B).Realization ⟶ TopCat.of A.Realization :=
    TopCat.ofHom (PreAbstractSimplicialComplex.inclusion inf_le_left)
  let g : TopCat.of (A ⊓ B).Realization ⟶ TopCat.of B.Realization :=
    TopCat.ofHom (PreAbstractSimplicialComplex.inclusion inf_le_right)
  let f' : TopCat.of (A' ⊓ B').Realization ⟶ TopCat.of A'.Realization :=
    TopCat.ofHom (PreAbstractSimplicialComplex.inclusion inf_le_left)
  let g' : TopCat.of (A' ⊓ B').Realization ⟶ TopCat.of B'.Realization :=
    TopCat.ofHom (PreAbstractSimplicialComplex.inclusion inf_le_right)
  have hAB_l' : eA.toFun.comp f.hom = f'.hom.comp eAB.toFun := hAB_left
  have hAB_r' : eB.toFun.comp g.hom = g'.hom.comp eAB.toFun := hAB_right
  let e₁ := HomotopyPushout.homotopyEquivLeft f.hom g.hom eA
  let e₂ := ((HomotopyPushout.symmHomeomorph (eA.toFun.comp f.hom) g.hom).toHomotopyEquiv.trans
      (HomotopyPushout.homotopyEquivLeft g.hom (eA.toFun.comp f.hom) eB)).trans
    (HomotopyPushout.symmHomeomorph (eB.toFun.comp g.hom) (eA.toFun.comp f.hom)).toHomotopyEquiv
  let eC := (castHomotopyPushout hAB_l' hAB_r').toHomotopyEquiv
  let e₃ := HomotopyPushout.homotopyEquivMid f'.hom g'.hom eAB
  let e_cyl : HomotopyPushout f.hom g.hom ≃ₕ HomotopyPushout f'.hom g'.hom :=
    ((e₁.trans e₂).trans eC).trans e₃
  have he_cyl : e_cyl.toFun =
      HomotopyPushout.map eAB.toFun eA.toFun eB.toFun hAB_l' hAB_r' := by
    refine HomotopyPushout.hom_ext (fun q ↦ ?_) (fun x ↦ ?_) (fun y ↦ ?_)
    · change e₃ (eC ((HomotopyPushout.symmHomeomorph (eB.toFun.comp g.hom) (eA.toFun.comp f.hom))
        ((HomotopyPushout.homotopyEquivLeft g.hom (eA.toFun.comp f.hom) eB)
          ((HomotopyPushout.symmHomeomorph (eA.toFun.comp f.hom) g.hom)
            (e₁ (HomotopyPushout.mkCyl f.hom g.hom q)))))) = _
      rw [HomotopyPushout.homotopyEquivLeft_mkCyl, HomotopyPushout.symmHomeomorph_mkCyl,
        HomotopyPushout.homotopyEquivLeft_mkCyl, HomotopyPushout.symmHomeomorph_mkCyl,
        unitInterval.symm_symm]
      change e₃ (castHomotopyPushout hAB_l' hAB_r'
        (HomotopyPushout.mkCyl (eA.toFun.comp f.hom) (eB.toFun.comp g.hom) q)) = _
      rw [castHomotopyPushout_mkCyl, HomotopyPushout.homotopyEquivMid_mkCyl,
        HomotopyPushout.map_mkCyl]
    · change e₃ (eC ((HomotopyPushout.symmHomeomorph (eB.toFun.comp g.hom) (eA.toFun.comp f.hom))
        ((HomotopyPushout.homotopyEquivLeft g.hom (eA.toFun.comp f.hom) eB)
          ((HomotopyPushout.symmHomeomorph (eA.toFun.comp f.hom) g.hom)
            (e₁ (HomotopyPushout.inl f.hom g.hom x)))))) = _
      rw [HomotopyPushout.homotopyEquivLeft_inl, HomotopyPushout.symmHomeomorph_inl,
        HomotopyPushout.homotopyEquivLeft_inr, HomotopyPushout.symmHomeomorph_inr]
      change e₃ (castHomotopyPushout hAB_l' hAB_r'
        (HomotopyPushout.inl (eA.toFun.comp f.hom) (eB.toFun.comp g.hom) (eA x))) = _
      rw [castHomotopyPushout_inl, HomotopyPushout.homotopyEquivMid_inl, HomotopyPushout.map_inl]
    · change e₃ (eC ((HomotopyPushout.symmHomeomorph (eB.toFun.comp g.hom) (eA.toFun.comp f.hom))
        ((HomotopyPushout.homotopyEquivLeft g.hom (eA.toFun.comp f.hom) eB)
          ((HomotopyPushout.symmHomeomorph (eA.toFun.comp f.hom) g.hom)
            (e₁ (HomotopyPushout.inr f.hom g.hom y)))))) = _
      rw [HomotopyPushout.homotopyEquivLeft_inr, HomotopyPushout.symmHomeomorph_inr,
        HomotopyPushout.homotopyEquivLeft_inl, HomotopyPushout.symmHomeomorph_inl]
      change e₃ (castHomotopyPushout hAB_l' hAB_r'
        (HomotopyPushout.inr (eA.toFun.comp f.hom) (eB.toFun.comp g.hom) (eB y))) = _
      rw [castHomotopyPushout_inr, HomotopyPushout.homotopyEquivMid_inr, HomotopyPushout.map_inr]
  have hcomm : F.comp (HomotopyPushout.toPushout hp) =
      (HomotopyPushout.toPushout hp').comp e_cyl.toFun := by
    rw [he_cyl]
    refine HomotopyPushout.hom_ext (fun q ↦ ?_) (fun x ↦ ?_) (fun y ↦ ?_)
    · change F (HomotopyPushout.toPushout hp (HomotopyPushout.mkCyl f.hom g.hom q)) =
        HomotopyPushout.toPushout hp' (HomotopyPushout.map eAB.toFun eA.toFun eB.toFun
          hAB_l' hAB_r' (HomotopyPushout.mkCyl f.hom g.hom q))
      rw [HomotopyPushout.toPushout_mkCyl, HomotopyPushout.map_mkCyl,
        HomotopyPushout.toPushout_mkCyl]
      exact (DFunLike.congr_fun hA (f.hom q.2)).trans
        (congrArg (PreAbstractSimplicialComplex.inclusion le_sup_left)
          (DFunLike.congr_fun hAB_left q.2))
    · change F (HomotopyPushout.toPushout hp (HomotopyPushout.inl f.hom g.hom x)) =
        HomotopyPushout.toPushout hp' (HomotopyPushout.map eAB.toFun eA.toFun eB.toFun
          hAB_l' hAB_r' (HomotopyPushout.inl f.hom g.hom x))
      rw [HomotopyPushout.toPushout_inl, HomotopyPushout.map_inl, HomotopyPushout.toPushout_inl]
      exact DFunLike.congr_fun hA x
    · change F (HomotopyPushout.toPushout hp (HomotopyPushout.inr f.hom g.hom y)) =
        HomotopyPushout.toPushout hp' (HomotopyPushout.map eAB.toFun eA.toFun eB.toFun
          hAB_l' hAB_r' (HomotopyPushout.inr f.hom g.hom y))
      rw [HomotopyPushout.toPushout_inr, HomotopyPushout.map_inr, HomotopyPushout.toPushout_inr]
      exact DFunLike.congr_fun hB y
  have hf_hep : TauCeti.HasHomotopyExtensionProperty (Set.range f) :=
    hasHomotopyExtensionProperty_precomplex_inclusion (inf_le_left : A ⊓ B ≤ A)
  have hf'_hep : TauCeti.HasHomotopyExtensionProperty (Set.range f') :=
    hasHomotopyExtensionProperty_precomplex_inclusion (inf_le_left : A' ⊓ B' ≤ A')
  let eP := HomotopyPushout.homotopyEquivPushoutOfLeft hp
    (isEmbedding_inclusion (inf_le_left : A ⊓ B ≤ A)) hf_hep
  let eP' := HomotopyPushout.homotopyEquivPushoutOfLeft hp'
    (isEmbedding_inclusion (inf_le_left : A' ⊓ B' ≤ A')) hf'_hep
  let E : (A ⊔ B).Realization ≃ₕ (A' ⊔ B').Realization := eP.symm.trans (e_cyl.trans eP')
  have hE : E.toFun.Homotopic F := by
    have h1 : E.toFun = (F.comp eP.toFun).comp eP.invFun := by
      change eP'.toFun.comp (e_cyl.toFun.comp eP.invFun) = _
      rw [← ContinuousMap.comp_assoc, HomotopyPushout.homotopyEquivPushoutOfLeft_toFun,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun, ← hcomm, ContinuousMap.comp_assoc]
    rw [h1, ContinuousMap.comp_assoc]
    simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl F).comp eP.right_inv
  exact ⟨⟨F, E.invFun,
    ((ContinuousMap.Homotopic.refl E.invFun).comp hE.symm).trans E.left_inv,
    (hE.symm.comp (ContinuousMap.Homotopic.refl E.invFun)).trans E.right_inv⟩, rfl⟩

/-- Any continuous map between empty topological spaces is the forward map of a homotopy
equivalence. -/
def homotopyEquivOfIsEmpty {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [IsEmpty A] [IsEmpty B] (f : C(A, B)) : A ≃ₕ B where
  toFun := f
  invFun := ⟨isEmptyElim, continuous_of_discreteTopology⟩
  left_inv := ⟨ContinuousMap.Homotopy.mk ⟨fun p ↦ p.2, continuous_snd⟩ isEmptyElim isEmptyElim⟩
  right_inv := ⟨ContinuousMap.Homotopy.mk ⟨fun p ↦ p.2, continuous_snd⟩ isEmptyElim isEmptyElim⟩

@[simp] lemma homotopyEquivOfIsEmpty_toFun {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [IsEmpty A] [IsEmpty B] (f : C(A, B)) :
    (homotopyEquivOfIsEmpty f).toFun = f := by
  unfold homotopyEquivOfIsEmpty; rfl

private lemma homotopic_of_contractible {Z : Type*} [TopologicalSpace Z] [ContractibleSpace Z]
    (g h : C(Z, Z)) : g.Homotopic h := by
  obtain ⟨z₀, hz₀⟩ := id_nullhomotopic Z
  have hc : ∀ φ : C(Z, Z), φ.Homotopic (ContinuousMap.const Z z₀) := fun φ ↦ by
    have h1 := hz₀.comp (ContinuousMap.Homotopic.refl φ)
    rwa [ContinuousMap.id_comp, ContinuousMap.const_comp] at h1
  exact (hc g).trans (hc h).symm

/-- Any continuous map between contractible spaces is the forward map of a homotopy equivalence. -/
def homotopyEquivOfContractible {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [ContractibleSpace A] [ContractibleSpace B] (f : C(A, B)) : A ≃ₕ B :=
  ⟨f, ContinuousMap.const B (Classical.arbitrary A),
    homotopic_of_contractible _ _, homotopic_of_contractible _ _⟩

@[simp] lemma homotopyEquivOfContractible_toFun {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [ContractibleSpace A] [ContractibleSpace B] (f : C(A, B)) :
    (homotopyEquivOfContractible f).toFun = f := by
  unfold homotopyEquivOfContractible; rfl

/-- The realization of a cone `PreAbstractSimplicialComplex` is contractible. -/
theorem contractibleSpace_of_isCone {ι : Type*} [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {v : ι} (hP : P.IsCone v) :
    ContractibleSpace P.Realization := by
  have : ContractibleSpace (AbstractSimplicialComplex.Realization P.vertexComplex) :=
    hP.isStronglyCollapsible.contractibleSpace_realization_vertexComplex
  exact (AbstractSimplicialComplex.subcomplexPolyhedronHomeomorph
    (le_top P)).symm.toHomotopyEquiv.contractibleSpace

/-- Homeomorphism between realizations of equal `PreAbstractSimplicialComplex`es. -/
def cast {ι : Type*} {P Q : PreAbstractSimplicialComplex ι}
    (h : P = Q) : P.Realization ≃ₜ Q.Realization :=
  Homeomorph.setCongr (congrArg (fun R : PreAbstractSimplicialComplex ι ↦
    { x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) |
      x.1.support ∈ R }) h)

@[simp] lemma cast_apply_val {ι : Type*} {P Q : PreAbstractSimplicialComplex ι}
    (h : P = Q) (x : P.Realization) : (cast h x).1 = x.1 := by
  subst h; rfl

@[simp] lemma cast_symm_apply_val {ι : Type*} {P Q : PreAbstractSimplicialComplex ι}
    (h : P = Q) (x : Q.Realization) : ((cast h).symm x).1 = x.1 := by
  subst h; rfl

end PushoutGluing

end PreAbstractSimplicialComplex.Realization
