module

public import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.Duality
public import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.Simplicial
public import PaperLib.AlgebraicTopology.Singular.SimplicialVolume
public import PaperLib.GroupTheory.Amenable.Elementary
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Data.ENat.Lattice
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
public import TauCeti.Topology.Homotopy.Covering

import Mathlib.Topology.Connected.Basic
import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.AmenableCoverDescent
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.Finite
import TauCeti.GroupTheory.Amenable.Subgroup

/-!
# Amenable Lusternik–Schnirelmann Category and Gromov's Vanishing Theorem

This file develops the amenable category $\mathrm{cat}_{\mathrm{Am}}(X)$ of a topological space $X$
(the minimal cardinality of an open cover by $\pi_1$-amenable subsets) together with its basic
functorial properties, barycentric-star multiplicity bound, Gromov's vanishing theorem for the
bounded singular cohomology comparison homomorphism and simplicial volume, and base cases and
sharpness witnesses — all proved under standard Lean axioms.

Specifically:
1. **Amenable subsets and amenable category** (`namespace PaperLib.TopologicalSpace`): an open
   subset $U \subseteq X$ is amenable (`IsAmenableSubset`) when for every basepoint $x \in U$, the
   image $\iota_* \pi_1(U, x) \le \pi_1(X, x)$ has Følner sets (`TauCeti.HasFoelnerSets`). The
   amenable category `amenableCategory X : ℕ∞` is the infimum of sizes $n$ of open covers of $X$ by
   amenable subsets (`IsAmenableOpenCover`).
2. **Permanence and barycentric multiplicity** (`namespace PaperLib.TopologicalSpace`): monotonicity
   of cover size, $\pi_1$-injective continuous maps, covering maps, continuous retractions/left
   inverses, disjoint unions of amenable open sets, and the multiplicity bound
   $\mathrm{cat}_{\mathrm{Am}}(M) \le k + 1$ from a continuous map to the barycentric subdivision
   of a $k$-dimensional abstract simplicial complex pulling back open vertex stars to amenable
   subsets.
3. **Gromov's vanishing theorem and corollaries** (`namespace PaperLib.TopCat`, `namespace
   PaperLib.HomologicalOrientation`, `namespace PaperLib.TopologicalSpace`):
   `PaperLib.TopCat.boundedSingularCohomologyComparison_eq_zero_of_amenableCategory_le` asserting
   that $\mathrm{cat}_{\mathrm{Am}}(M) \le n$ implies vanishing of the comparison map
   $c^n \colon H_b^n(M; \mathbb{R}) \to H^n(M; \mathbb{R})$ on any closed manifold $M$ (proved in
   `AmenableCoverDescent.lean` via the universal cover, equivariant bounded primitives, and Weil's
   Čech–singular descent), together with consequences for the homology $\ell^1$-seminorm,
   simplicial volume, and lower bounds on $\mathrm{cat}_{\mathrm{Am}}(M)$.
4. **Base cases and sharpness witnesses** (`Empty`, simply connected spaces, `PUnit` in degree $0$,
   and $S^0$).

## Main declarations

* `PaperLib.TopologicalSpace.IsAmenableSubset`, `PaperLib.TopologicalSpace.IsAmenableOpenCover`,
  `PaperLib.TopologicalSpace.amenableCategory`, `PaperLib.TopologicalSpace.amenableCategory_le_iff`,
  `PaperLib.TopologicalSpace.amenableCategory_eq_top_iff`.
* `PaperLib.TopologicalSpace.IsAmenableSubset.mono`,
  `PaperLib.TopologicalSpace.IsAmenableSubset.preimage`,
  `PaperLib.TopologicalSpace.amenableCategory_le_of_fundamentalGroup_injective`,
  `PaperLib.TopologicalSpace.amenableCategory_le_of_isCoveringMap`,
  `PaperLib.TopologicalSpace.amenableCategory_le_of_leftInverse`,
  `PaperLib.TopologicalSpace.amenableCategory_eq_one_of_forall_hasFoelnerSets`,
  `PaperLib.TopologicalSpace.isAmenableSubset_iUnion_pairwiseDisjoint`,
  `PaperLib.TopologicalSpace.amenableCategory_le_of_barycentric_star_cover`.
* `PaperLib.TopCat.boundedSingularCohomologyComparison_eq_zero_of_amenableCategory_le`,
  `PaperLib.TopCat.homologyL1Seminorm_eq_zero_of_amenableCategory_le`,
  `PaperLib.HomologicalOrientation.simplicialVolume_eq_zero_of_amenableCategory_le`,
  `PaperLib.TopologicalSpace.le_amenableCategory_of_boundedSingularCohomologyComparison_ne_zero`,
  `PaperLib.TopologicalSpace.le_amenableCategory_of_simplicialVolume_pos`.
* `PaperLib.TopologicalSpace.amenableCategory_empty`,
  `PaperLib.TopologicalSpace.amenableCategory_of_simplyConnectedSpace`,
  `PaperLib.TopCat.boundedSingularCohomologyComparison_punit_zero_ne_zero`.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Set Topology
open scoped Simplicial

universe u v

/-! ### Private Group-Theoretic and Fundamental-Group Helpers -/

private lemma hasFoelnerSets_of_injective {H : Type u} {G : Type v} [Group H] [Group G]
    (φ : H →* G) (hφ : Function.Injective φ) (hG : TauCeti.HasFoelnerSets G) :
    TauCeti.HasFoelnerSets H := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := discreteTopology_bot G
  let : TopologicalSpace H := ⊥
  have : DiscreteTopology H := discreteTopology_bot H
  have : TauCeti.Amenable G := TauCeti.amenable_iff_hasFoelnerSets.mpr hG
  have : TauCeti.Amenable H := TauCeti.Amenable.of_injective φ hφ
  exact TauCeti.amenable_iff_hasFoelnerSets.mp this

private lemma hasFoelnerSets_of_subsingleton {G : Type u} [Group G] [Subsingleton G] :
    TauCeti.HasFoelnerSets G := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := discreteTopology_bot G
  have : Finite G := Finite.of_subsingleton
  exact TauCeti.Amenable.hasFoelnerSets

private lemma hasFoelnerSets_of_le {G : Type u} [Group G] {H₁ H₂ : Subgroup G}
    (hle : H₁ ≤ H₂) (hH₂ : TauCeti.HasFoelnerSets H₂) : TauCeti.HasFoelnerSets H₁ :=
  hasFoelnerSets_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle) hH₂

private lemma enat_le_of_not_succ_le {a : ℕ∞} {k : ℕ} (h : ¬ ((k + 1 : ℕ) : ℕ∞) ≤ a) :
    a ≤ (k : ℕ∞) := by
  cases a with
  | top => simp at h
  | coe m =>
    exact Nat.cast_le.mpr (by
      have hm : ¬ k + 1 ≤ m := by exact_mod_cast h
      omega)

private lemma fundamentalGroup_map_comp_eq {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (h : C(X, Z))
    (hcomp : g.comp f = h) (x : X) (γ : FundamentalGroup X x) :
    FundamentalGroup.map g (f x) (FundamentalGroup.map f x γ) =
      FundamentalGroup.mapOfEq h (congrFun (congrArg DFunLike.coe hcomp.symm) x) γ := by
  subst hcomp
  rw [FundamentalGroup.mapOfEq_rfl, FundamentalGroup.map_comp, MonoidHom.comp_apply]

/-! ### Amenable Subsets, Open Covers, and Amenable Category -/

namespace PaperLib.TopologicalSpace

section Defs

variable {X : Type u} [TopologicalSpace X]

/-- A subset `U : Set X` is **amenable** in `X` if for every basepoint `x : U`, the image
of `π₁(U, x)` in `π₁(X, x)` under the inclusion map admits counting-measure Følner sets. -/
def IsAmenableSubset (U : Set X) : Prop :=
  ∀ x : U,
    TauCeti.HasFoelnerSets (FundamentalGroup.map (ContinuousMap.subtypeVal U) x).range

/-- Definitional characterization of `PaperLib.TopologicalSpace.IsAmenableSubset`. -/
theorem isAmenableSubset_def (U : Set X) :
    IsAmenableSubset U =
      ∀ x : U,
        TauCeti.HasFoelnerSets (FundamentalGroup.map (ContinuousMap.subtypeVal U) x).range := by
  rw [IsAmenableSubset]

/-- Unfolding equivalence for `PaperLib.TopologicalSpace.IsAmenableSubset`. -/
theorem isAmenableSubset_iff (U : Set X) :
    IsAmenableSubset U ↔
      ∀ x : U,
        TauCeti.HasFoelnerSets (FundamentalGroup.map (ContinuousMap.subtypeVal U) x).range := by
  rw [isAmenableSubset_def]

/-- An `n`-indexed family `U : Fin n → Set X` is an **amenable open cover** of `X` if each `U i`
is open and amenable in `X`, and `⋃ i, U i = Set.univ`. -/
def IsAmenableOpenCover {n : ℕ} (U : Fin n → Set X) : Prop :=
  (∀ i, IsOpen (U i)) ∧ (∀ i, IsAmenableSubset (U i)) ∧ ⋃ i, U i = Set.univ

/-- Definitional characterization of `PaperLib.TopologicalSpace.IsAmenableOpenCover`. -/
theorem isAmenableOpenCover_def {n : ℕ} (U : Fin n → Set X) :
    IsAmenableOpenCover U =
      ((∀ i, IsOpen (U i)) ∧ (∀ i, IsAmenableSubset (U i)) ∧ ⋃ i, U i = Set.univ) := by
  rw [IsAmenableOpenCover]

/-- Unfolding equivalence for `PaperLib.TopologicalSpace.IsAmenableOpenCover`. -/
theorem isAmenableOpenCover_iff {n : ℕ} (U : Fin n → Set X) :
    IsAmenableOpenCover U ↔
      (∀ i, IsOpen (U i)) ∧ (∀ i, IsAmenableSubset (U i)) ∧ ⋃ i, U i = Set.univ := by
  rw [isAmenableOpenCover_def]

end Defs

/-- The **amenable category** `cat_Am(X) : ℕ∞` of a topological space `X`: the infimum of all
`n : ℕ` for which `X` admits an `n`-element amenable open cover. -/
def amenableCategory (X : Type u) [TopologicalSpace X] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ U : Fin n → Set X, IsAmenableOpenCover U), (n : ℕ∞)

/-- Definitional characterization of `TopologicalSpace.amenableCategory`. -/
theorem amenableCategory_def (X : Type u) [TopologicalSpace X] :
    amenableCategory X =
      ⨅ (n : ℕ) (_ : ∃ U : Fin n → Set X, IsAmenableOpenCover U), (n : ℕ∞) := by
  rw [amenableCategory]

section BasicAPI

variable {X : Type u} [TopologicalSpace X]

/-- The empty subset of any topological space is amenable. -/
@[simp] theorem isAmenableSubset_empty : IsAmenableSubset (∅ : Set X) := by
  rw [isAmenableSubset_def]
  exact fun x ↦ False.elim x.2

private lemma isAmenableOpenCover_extend {m n : ℕ} (hmn : m ≤ n) {U : Fin m → Set X}
    (hU : IsAmenableOpenCover U) :
    ∃ V : Fin n → Set X, IsAmenableOpenCover V := by
  rw [isAmenableOpenCover_iff] at hU
  let V : Fin n → Set X := fun i ↦ if h : i.1 < m then U ⟨i.1, h⟩ else ∅
  refine ⟨V, (isAmenableOpenCover_iff V).mpr ⟨?_, ?_, ?_⟩⟩
  · intro i
    by_cases h : i.1 < m
    · simp only [V]
      split_ifs
      exact hU.1 ⟨i.1, h⟩
    · simp only [V]
      split_ifs
      exact isOpen_empty
  · intro i
    by_cases h : i.1 < m
    · simp only [V]
      split_ifs
      exact hU.2.1 ⟨i.1, h⟩
    · simp only [V]
      split_ifs
      exact isAmenableSubset_empty
  · apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ j : Fin m, U j := by rw [hU.2.2]; exact Set.mem_univ x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨⟨j.1, lt_of_lt_of_le j.2 hmn⟩, ?_⟩
    simpa [V, j.2] using hj

/-- `amenableCategory X ≤ n` if and only if `X` admits an `n`-element amenable open cover. -/
theorem amenableCategory_le_iff {n : ℕ} :
    amenableCategory X ≤ (n : ℕ∞) ↔ ∃ U : Fin n → Set X, IsAmenableOpenCover U := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hex : ∃ m ≤ n, ∃ U : Fin m → Set X, IsAmenableOpenCover U := by
      by_contra hno
      push Not at hno
      have hle : (n + 1 : ℕ∞) ≤ amenableCategory X := by
        rw [amenableCategory_def]
        refine le_iInf fun m ↦ le_iInf fun ⟨U, hU⟩ ↦ ?_
        have hnm : n < m := by
          by_contra hmn
          exact hno m (not_lt.1 hmn) U hU
        exact_mod_cast Nat.succ_le_of_lt hnm
      have hlt : (n : ℕ∞) < (n + 1 : ℕ∞) := by
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact Nat.cast_lt.mpr (Nat.lt_succ_self n)
      exact not_lt_of_ge h (lt_of_lt_of_le hlt hle)
    obtain ⟨m, hmn, U, hU⟩ := hex
    exact isAmenableOpenCover_extend hmn hU
  · rw [amenableCategory_def]
    exact iInf₂_le n h

/-- `amenableCategory X = ⊤` if and only if `X` admits no finite amenable open cover. -/
theorem amenableCategory_eq_top_iff :
    amenableCategory X = ⊤ ↔ ∀ (n : ℕ) (U : Fin n → Set X), ¬ IsAmenableOpenCover U := by
  refine ⟨fun h n U hU ↦ ?_, fun h ↦ ?_⟩
  · have hle : amenableCategory X ≤ (n : ℕ∞) := amenableCategory_le_iff.mpr ⟨U, hU⟩
    rw [h] at hle
    exact absurd hle (by simp)
  · rw [amenableCategory_def]
    exact eq_top_iff.mpr (le_iInf fun n ↦ le_iInf fun ⟨U, hU⟩ ↦ False.elim (h n U hU))

/-- Every subset of an amenable subset is amenable. -/
theorem IsAmenableSubset.mono {U V : Set X} (hUV : U ⊆ V) (hV : IsAmenableSubset V) :
    IsAmenableSubset U := by
  rw [isAmenableSubset_def] at hV ⊢
  intro x
  let xV : V := ContinuousMap.inclusion hUV x
  have hsub :
      (FundamentalGroup.map (ContinuousMap.subtypeVal U) x).range ≤
        (FundamentalGroup.map (ContinuousMap.subtypeVal V) xV).range := by
    rintro g ⟨γ, rfl⟩
    refine ⟨FundamentalGroup.map (ContinuousMap.inclusion hUV) x γ, ?_⟩
    refine (fundamentalGroup_map_comp_eq (ContinuousMap.subtypeVal V)
      (ContinuousMap.inclusion hUV) (ContinuousMap.subtypeVal U)
      (ContinuousMap.subtypeVal_comp_inclusion hUV) x γ).trans ?_
    change FundamentalGroup.mapOfEq (ContinuousMap.subtypeVal U) rfl γ = _
    rw [FundamentalGroup.mapOfEq_rfl]
  exact hasFoelnerSets_of_le hsub (hV xV)

/-- `Set.univ` is amenable in `X` iff `π₁(X, x)` has Følner sets at every basepoint `x : X`. -/
theorem isAmenableSubset_univ_iff :
    IsAmenableSubset (Set.univ : Set X) ↔
      ∀ x : X, TauCeti.HasFoelnerSets (FundamentalGroup X x) := by
  rw [isAmenableSubset_def]
  constructor
  · intro h x
    let e : (Set.univ : Set X) ≃ₜ X := Homeomorph.Set.univ X
    let x' : (Set.univ : Set X) := ⟨x, Set.mem_univ x⟩
    let iso : FundamentalGroup (Set.univ : Set X) x' ≃* FundamentalGroup X x :=
      FundamentalGroup.homeomorphMulEquiv e x'
    have hrange :
        (FundamentalGroup.map (ContinuousMap.subtypeVal (Set.univ : Set X)) x').range = ⊤ := by
      rw [eq_top_iff]
      intro g _
      refine ⟨iso.symm g, ?_⟩
      have hmap :
          FundamentalGroup.map (ContinuousMap.subtypeVal (Set.univ : Set X)) x' =
            iso.toMonoidHom := by
        refine MonoidHom.ext fun γ ↦ ?_
        change FundamentalGroup.map (ContinuousMap.subtypeVal (Set.univ : Set X)) x' γ =
          FundamentalGroup.homeomorphMulEquiv e x' γ
        rw [FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_rfl]
        rfl
      rw [hmap]
      exact iso.apply_symm_apply g
    have htop := h x'
    rw [hrange] at htop
    exact (MulEquiv.hasFoelnerSets_iff Subgroup.topEquiv).mp htop
  · intro h x
    exact hasFoelnerSets_of_injective
      (FundamentalGroup.map (ContinuousMap.subtypeVal (Set.univ : Set X)) x).range.subtype
      Subtype.coe_injective (h x.1)

/-- The preimage of an amenable subset under a `π₁`-injective continuous map is amenable. -/
theorem IsAmenableSubset.preimage {Y : Type v} [TopologicalSpace Y] (f : C(Y, X))
    (hf : ∀ y : Y, Function.Injective (FundamentalGroup.map f y)) {U : Set X}
    (hU : IsAmenableSubset U) : IsAmenableSubset (f ⁻¹' U) := by
  rw [isAmenableSubset_def] at hU ⊢
  intro y
  let fU : C(f ⁻¹' U, U) :=
    ⟨fun z ↦ ⟨f z.1, z.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let x : U := fU y
  have hcomm : (ContinuousMap.subtypeVal U).comp fU =
      f.comp (ContinuousMap.subtypeVal (f ⁻¹' U)) :=
    ContinuousMap.ext fun _ ↦ rfl
  let G₁ := (FundamentalGroup.map (ContinuousMap.subtypeVal (f ⁻¹' U)) y).range
  let G₂ := (FundamentalGroup.map (ContinuousMap.subtypeVal U) x).range
  have hmaps : ∀ g ∈ G₁, FundamentalGroup.map f y.1 g ∈ G₂ := by
    rintro g ⟨γ, rfl⟩
    refine ⟨FundamentalGroup.map fU y γ, ?_⟩
    refine (fundamentalGroup_map_comp_eq (ContinuousMap.subtypeVal U) fU
      (f.comp (ContinuousMap.subtypeVal (f ⁻¹' U))) hcomm y γ).trans ?_
    change FundamentalGroup.mapOfEq (f.comp (ContinuousMap.subtypeVal (f ⁻¹' U))) rfl γ = _
    rw [FundamentalGroup.mapOfEq_rfl, FundamentalGroup.map_comp, MonoidHom.comp_apply]
    rfl
  let φ : G₁ →* G₂ :=
    { toFun := fun g ↦ ⟨FundamentalGroup.map f y.1 g.1, hmaps g.1 g.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _) }
  have hφ : Function.Injective φ := fun a b hab ↦
    Subtype.ext (hf y.1 (congrArg Subtype.val hab))
  exact hasFoelnerSets_of_injective φ hφ (hU x)

/-- A `π₁`-injective continuous map `f : C(Y, X)` satisfies `cat_Am(Y) ≤ cat_Am(X)`. -/
theorem amenableCategory_le_of_fundamentalGroup_injective {Y : Type v} [TopologicalSpace Y]
    (f : C(Y, X)) (hf : ∀ y : Y, Function.Injective (FundamentalGroup.map f y)) :
    amenableCategory Y ≤ amenableCategory X := by
  rw [amenableCategory_def (X := X)]
  refine le_iInf fun n ↦ le_iInf fun ⟨U, hU⟩ ↦ amenableCategory_le_iff.mpr ?_
  rw [isAmenableOpenCover_iff] at hU
  refine ⟨fun i ↦ f ⁻¹' U i, (isAmenableOpenCover_iff _).mpr
    ⟨fun i ↦ (hU.1 i).preimage f.continuous, fun i ↦ (hU.2.1 i).preimage f hf, ?_⟩⟩
  rw [← Set.preimage_iUnion, hU.2.2, Set.preimage_univ]

/-- Any covering map `p : E → X` satisfies `cat_Am(E) ≤ cat_Am(X)`. -/
theorem amenableCategory_le_of_isCoveringMap {E : Type v} [TopologicalSpace E] {p : E → X}
    (hp : IsCoveringMap p) : amenableCategory E ≤ amenableCategory X :=
  amenableCategory_le_of_fundamentalGroup_injective ⟨p, hp.continuous⟩
    (IsCoveringMap.map_injective hp)

/-- If `f : C(Y, X)` admits a continuous left inverse `r : C(X, Y)`, then
`cat_Am(Y) ≤ cat_Am(X)`. -/
theorem amenableCategory_le_of_leftInverse {Y : Type v} [TopologicalSpace Y]
    {f : C(Y, X)} {r : C(X, Y)} (h : r.comp f = ContinuousMap.id Y) :
    amenableCategory Y ≤ amenableCategory X := by
  refine amenableCategory_le_of_fundamentalGroup_injective f fun y ↦ ?_
  have hbase : r (f y) = y := congrFun (congrArg DFunLike.coe h) y
  have hleft : Function.LeftInverse (FundamentalGroup.mapOfEq r hbase)
      (FundamentalGroup.map f y) := fun γ ↦ by
    simpa only [FundamentalGroup.mapOfEq_rfl] using
      FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id r f rfl hbase h γ
  exact hleft.injective

/-- If `π₁(X, x)` has Følner sets for every `x : X`, then `cat_Am(X) ≤ 1`. -/
theorem amenableCategory_le_one_of_forall_hasFoelnerSets
    (h : ∀ x : X, TauCeti.HasFoelnerSets (FundamentalGroup X x)) :
    amenableCategory X ≤ 1 := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, amenableCategory_le_iff]
  refine ⟨fun _ ↦ Set.univ, (isAmenableOpenCover_iff _).mpr ⟨fun _ ↦ isOpen_univ, ?_, ?_⟩⟩
  · exact fun _ ↦ isAmenableSubset_univ_iff.mpr h
  · exact Set.iUnion_const (Set.univ : Set X)

/-- If `X` is nonempty and `π₁(X, x)` has Følner sets for every `x : X`, then `cat_Am(X) = 1`. -/
theorem amenableCategory_eq_one_of_forall_hasFoelnerSets [Nonempty X]
    (h : ∀ x : X, TauCeti.HasFoelnerSets (FundamentalGroup X x)) :
    amenableCategory X = 1 := by
  refine le_antisymm (amenableCategory_le_one_of_forall_hasFoelnerSets h) ?_
  by_contra hlt
  have hle : amenableCategory X ≤ ((0 : ℕ) : ℕ∞) :=
    enat_le_of_not_succ_le (a := amenableCategory X) (k := 0) hlt
  obtain ⟨U, hU⟩ := amenableCategory_le_iff.mp hle
  rw [isAmenableOpenCover_iff] at hU
  have huniv := hU.2.2
  rw [Set.iUnion_of_empty] at huniv
  exact Set.empty_ne_univ huniv

/-- Every empty space has amenable category `0`. -/
theorem amenableCategory_of_isEmpty [IsEmpty X] : amenableCategory X = 0 := by
  refine le_antisymm ?_ zero_le
  rw [← Nat.cast_zero, amenableCategory_le_iff]
  refine ⟨Fin.elim0, (isAmenableOpenCover_iff _).mpr
    ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩⟩
  exact Set.eq_univ_of_forall fun x ↦ IsEmpty.elim ‹IsEmpty X› x

/-- The canonical empty space `Empty` has amenable category `0`. -/
@[simp] theorem amenableCategory_empty : amenableCategory Empty = 0 :=
  amenableCategory_of_isEmpty

/-- Every nonempty simply connected space has amenable category `1`. -/
theorem amenableCategory_of_simplyConnectedSpace [Nonempty X] [SimplyConnectedSpace X] :
    amenableCategory X = 1 :=
  amenableCategory_eq_one_of_forall_hasFoelnerSets fun _ ↦ hasFoelnerSets_of_subsingleton

/-- Every nonempty discrete space has amenable category `1`. -/
theorem amenableCategory_of_discreteTopology [Nonempty X] [DiscreteTopology X] :
    amenableCategory X = 1 := by
  refine amenableCategory_eq_one_of_forall_hasFoelnerSets fun x ↦ ?_
  have : Subsingleton (FundamentalGroup X x) := by
    rw [TauCeti.subsingleton_fundamentalGroup_iff]
    intro γ
    have hconst : ∀ t : unitInterval, γ t = x := fun t ↦
      (isPreconnected_univ.image γ γ.continuous.continuousOn).subsingleton
        ⟨t, Set.mem_univ t, rfl⟩ ⟨0, Set.mem_univ 0, γ.source⟩
    have hγ : γ = Path.refl x := Path.ext (funext hconst)
    rw [hγ]
  exact hasFoelnerSets_of_subsingleton

end BasicAPI

section DisjointAndBarycentric

variable {X : Type u} [TopologicalSpace X]

/-- A pairwise disjoint union of open amenable subsets of `X` is amenable in `X`. -/
theorem isAmenableSubset_iUnion_pairwiseDisjoint {ι : Type*} {s : Set ι} {U : ι → Set X}
    (hopen : ∀ i ∈ s, IsOpen (U i)) (hdisj : s.PairwiseDisjoint U)
    (hU : ∀ i ∈ s, IsAmenableSubset (U i)) :
    IsAmenableSubset (⋃ i ∈ s, U i) := by
  rw [isAmenableSubset_def]
  intro x
  obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.1 x.2
  let S : Set X := ⋃ j ∈ s, U j
  let xS : S := x
  let xU : U i := ⟨x.1, hxi⟩
  let ιU : C(U i, S) := ContinuousMap.inclusion (Set.subset_biUnion_of_mem his)
  have hsub :
      (FundamentalGroup.map (ContinuousMap.subtypeVal S) xS).range ≤
        (FundamentalGroup.map (ContinuousMap.subtypeVal (U i)) xU).range := by
    rintro g ⟨γ, rfl⟩
    rw [← FundamentalGroup.fromPath_mk_out γ]
    set p : Path xS xS := Quotient.out γ.toPath
    let A : Set unitInterval := (fun t ↦ (p t).1) ⁻¹' U i
    let B : Set unitInterval := (fun t ↦ (p t).1) ⁻¹' (⋃ j ∈ s \ {i}, U j)
    have hcont : Continuous (fun t : unitInterval ↦ (p t).1) :=
      continuous_subtype_val.comp p.continuous
    have hA_open : IsOpen A := (hopen i his).preimage hcont
    have hB_open : IsOpen B :=
      (isOpen_iUnion fun j ↦ isOpen_iUnion fun hj ↦ hopen j hj.1).preimage hcont
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro t htA htB
      obtain ⟨j, hjs, hjt⟩ := Set.mem_iUnion₂.1 htB
      exact (hdisj his hjs.1 (Ne.symm hjs.2)).le_bot ⟨htA, hjt⟩
    have hAB_univ : A ∪ B = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      obtain ⟨j, hjs, hjt⟩ := Set.mem_iUnion₂.1 (p t).2
      by_cases hji : j = i
      · exact Or.inl (by subst hji; exact hjt)
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, ⟨hjs, hji⟩, hjt⟩)
    have hA_compl : Aᶜ = B := by
      ext t
      constructor
      · intro htA
        have ht : t ∈ A ∪ B := by rw [hAB_univ]; exact Set.mem_univ t
        exact ht.resolve_left htA
      · intro htB htA
        exact hAB_disj.le_bot ⟨htA, htB⟩
    have hA_clopen : IsClopen A :=
      ⟨by rw [← isOpen_compl_iff, hA_compl]; exact hB_open, hA_open⟩
    have h0A : (0 : unitInterval) ∈ A := by
      change (p 0).1 ∈ U i
      rw [congrArg (Subtype.val : S → X) p.source]
      exact hxi
    have hA_univ : A = Set.univ := hA_clopen.eq_univ ⟨0, h0A⟩
    have hpU : ∀ t : unitInterval, (p t).1 ∈ U i := fun t ↦ by
      have ht : t ∈ A := by rw [hA_univ]; exact Set.mem_univ t
      exact ht
    let pU : Path xU xU :=
      { toFun := fun t ↦ ⟨(p t).1, hpU t⟩
        continuous_toFun := hcont.subtype_mk hpU
        source' := Subtype.ext (congrArg (Subtype.val : S → X) p.source)
        target' := Subtype.ext (congrArg (Subtype.val : S → X) p.target) }
    have hp_eq : pU.map ιU.continuous = p := Path.ext rfl
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pU), ?_⟩
    have hιU_comp : (ContinuousMap.subtypeVal S).comp ιU = ContinuousMap.subtypeVal (U i) :=
      ContinuousMap.subtypeVal_comp_inclusion (Set.subset_biUnion_of_mem his)
    refine ((fundamentalGroup_map_comp_eq (ContinuousMap.subtypeVal S) ιU
      (ContinuousMap.subtypeVal (U i)) hιU_comp xU _).trans (by
      change FundamentalGroup.mapOfEq (ContinuousMap.subtypeVal (U i)) rfl _ = _
      rw [FundamentalGroup.mapOfEq_rfl])).symm.trans ?_
    change FundamentalGroup.map (ContinuousMap.subtypeVal S) xS
        (FundamentalGroup.map ιU xU
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pU))) =
      FundamentalGroup.map (ContinuousMap.subtypeVal S) xS
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    rw [TauCeti.FundamentalGroup.map_fromPath, hp_eq]
    rfl
  exact hasFoelnerSets_of_le hsub ((isAmenableSubset_iff (U i)).1 (hU i his) xU)

/-- Indexed pairwise disjoint union variant of
`TopologicalSpace.isAmenableSubset_iUnion_pairwiseDisjoint`. -/
theorem isAmenableSubset_iUnion_pairwise {ι : Type*} {U : ι → Set X}
    (hopen : ∀ i, IsOpen (U i)) (hdisj : Pairwise (Function.onFun Disjoint U))
    (hU : ∀ i, IsAmenableSubset (U i)) :
    IsAmenableSubset (⋃ i, U i) := by
  have h := isAmenableSubset_iUnion_pairwiseDisjoint (s := Set.univ) (U := U)
    (fun i _ ↦ hopen i) (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hU i)
  simpa using h

/-- `Finset`-indexed pairwise disjoint union variant of
`TopologicalSpace.isAmenableSubset_iUnion_pairwiseDisjoint`. -/
theorem isAmenableSubset_biUnion_finset_pairwiseDisjoint {ι : Type*} {s : Finset ι}
    {U : ι → Set X} (hopen : ∀ i ∈ s, IsOpen (U i))
    (hdisj : (s : Set ι).PairwiseDisjoint U) (hU : ∀ i ∈ s, IsAmenableSubset (U i)) :
    IsAmenableSubset (⋃ i ∈ s, U i) :=
  isAmenableSubset_iUnion_pairwiseDisjoint hopen hdisj hU

/-- **Gromov's barycentric star-cover multiplicity bound**: if `K` is an abstract simplicial
complex whose faces all have cardinality at most `k + 1` (dimension at most `k`) and
`p : C(M, |K'|)` pulls back every open vertex star of the first barycentric subdivision `K'` to
an amenable subset of `M`, then `cat_Am(M) ≤ k + 1`. -/
theorem amenableCategory_le_of_barycentric_star_cover {V : Type*} {M : Type u}
    [TopologicalSpace M] (K : AbstractSimplicialComplex V) {k : ℕ}
    (hdim : ∀ σ ∈ K, σ.card ≤ k + 1)
    (p : C(M, (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization))
    (ham : ∀ σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex,
      IsAmenableSubset (p ⁻¹' (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).openStarRealization σ)) :
    amenableCategory M ≤ ((k + 1 : ℕ) : ℕ∞) := by
  classical
  let SdK :=
    TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex
  let S : Fin (k + 1) → Set (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex) :=
    fun j ↦ {σ | σ.1.card = j.1 + 1}
  let W : Fin (k + 1) → Set M := fun j ↦ ⋃ σ ∈ S j, p ⁻¹' SdK.openStarRealization σ
  rw [amenableCategory_le_iff]
  refine ⟨W, (isAmenableOpenCover_iff _).mpr ⟨?_, ?_, ?_⟩⟩
  · intro j
    exact isOpen_iUnion fun σ ↦ isOpen_iUnion fun _ ↦
      (SdK.isOpen_openStarRealization σ).preimage p.continuous
  · intro j
    refine isAmenableSubset_iUnion_pairwiseDisjoint
      (fun σ _ ↦ (SdK.isOpen_openStarRealization σ).preimage p.continuous)
      ?_ (fun σ _ ↦ ham σ)
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro m hm₁ hm₂
    have hmem₁ : σ₁ ∈ (p m).1.support :=
      (SdK.mem_openStarRealization_iff_mem_support).1 hm₁
    have hmem₂ : σ₂ ∈ (p m).1.support :=
      (SdK.mem_openStarRealization_iff_mem_support).1 hm₂
    have hsupp : (p m).1.support ∈ SdK := AbstractSimplicialComplex.support_mem SdK (p m)
    have hnest :=
      TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        hsupp hmem₁ hmem₂
    have hcard : σ₁.1.card = σ₂.1.card := hσ₁.trans hσ₂.symm
    rcases hnest with hsub | hsub
    · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.ge))
    · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.le).symm)
  · apply Set.eq_univ_of_forall
    intro m
    obtain ⟨σ, hσ⟩ := SdK.exists_mem_openStarRealization (p m)
    have hpos : 1 ≤ σ.1.card := Finset.card_pos.2 (K.isRelLowerSet_faces.prop_of_mem σ.2)
    have hle : σ.1.card ≤ k + 1 := hdim σ.1 σ.2
    refine Set.mem_iUnion.2 ⟨⟨σ.1.card - 1, by omega⟩, Set.mem_iUnion₂.2 ⟨σ, ?_, hσ⟩⟩
    change σ.1.card = (σ.1.card - 1) + 1
    omega

end DisjointAndBarycentric

end PaperLib.TopologicalSpace

/-! ### Gromov's Vanishing Theorem and Corollaries -/

namespace PaperLib.TopCat

/-- **Gromov's Vanishing Theorem for Amenable Covers** (M. Gromov, *Volume and bounded
cohomology*, Inst. Hautes Études Sci. Publ. Math. 56 (1982), 5–99, §3.1; R. Frigerio, *Bounded
cohomology of discrete groups*, Math. Surveys Monogr. 227, AMS, 2017, Theorem 9.1):
for every compact Hausdorff manifold `M` with `PaperLib.TopologicalSpace.amenableCategory M ≤ n`,
the bounded singular cohomology comparison homomorphism `c^n : H_b^n(M; ℝ) ⟶ H^n(M; ℝ)` vanishes. -/
@[nolint unusedArguments]
theorem boundedSingularCohomologyComparison_eq_zero_of_amenableCategory_le
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (h : PaperLib.TopologicalSpace.amenableCategory M ≤ (n : ℕ∞)) :
    boundedSingularCohomologyComparison (_root_.TopCat.of M) ℝ ℝ n = 0 := by
  obtain ⟨U, hU⟩ := PaperLib.TopologicalSpace.amenableCategory_le_iff.mp h
  rw [PaperLib.TopologicalSpace.isAmenableOpenCover_iff] at hU
  exact PaperLib.BoundedCohomology.boundedSingularCohomologyComparison_eq_zero_of_amenableOpenCover
    (E := E) U hU.1
    (fun i ↦ (PaperLib.TopologicalSpace.isAmenableSubset_iff _).mp (hU.2.1 i)) hU.2.2

/-- Vanishing of the homology `ℓ¹`-seminorm from Gromov's vanishing theorem and Kronecker
duality: if `cat_Am(M) ≤ n`, then every `β ∈ H_n(M; ℝ)` has `‖β‖_1 = 0`. -/
theorem homologyL1Seminorm_eq_zero_of_amenableCategory_le
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (h : PaperLib.TopologicalSpace.amenableCategory M ≤ (n : ℕ∞))
    (β : (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj
      (_root_.TopCat.of M))) :
    (_root_.TopCat.toSSet.obj (_root_.TopCat.of M)).homologyL1Seminorm β = 0 := by
  rw [homologyL1Seminorm_eq_zero_iff_forall_singularKronecker_eq_zero]
  intro α
  rw [boundedSingularCohomologyComparison_eq_zero_of_amenableCategory_le (E := E) h]
  simp

end PaperLib.TopCat

namespace PaperLib.HomologicalOrientation

/-- **Vanishing of simplicial volume under low amenable category**: if `(M, o)` is a closed
homologically oriented `n`-manifold with `cat_Am(M) ≤ n`, then `o.simplicialVolume hE = 0`. -/
theorem simplicialVolume_eq_zero_of_amenableCategory_le
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (o : TauCeti.HomologicalOrientation M E n) (hE : Module.finrank ℝ E = n)
    (h : PaperLib.TopologicalSpace.amenableCategory M ≤ (n : ℕ∞)) :
    o.simplicialVolume hE = 0 := by
  rw [simplicialVolume_eq_zero_iff_forall_singularKronecker_eq_zero o hE]
  intro α
  rw [PaperLib.TopCat.boundedSingularCohomologyComparison_eq_zero_of_amenableCategory_le (E := E) h]
  simp

end PaperLib.HomologicalOrientation

namespace PaperLib.TopologicalSpace

/-- Non-vanishing of the degree-`k` bounded cohomology comparison map forces
`k + 1 ≤ cat_Am(M)`. -/
theorem le_amenableCategory_of_boundedSingularCohomologyComparison_ne_zero
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {k : ℕ}
    (h : PaperLib.TopCat.boundedSingularCohomologyComparison (_root_.TopCat.of M) ℝ ℝ k ≠ 0) :
    ((k + 1 : ℕ) : ℕ∞) ≤ amenableCategory M := by
  by_contra hlt
  have hle : amenableCategory M ≤ (k : ℕ∞) := enat_le_of_not_succ_le hlt
  exact h
    (PaperLib.TopCat.boundedSingularCohomologyComparison_eq_zero_of_amenableCategory_le
      (E := E) hle)

/-- Strictly positive simplicial volume on a closed `n`-manifold forces `n + 1 ≤ cat_Am(M)`. -/
theorem le_amenableCategory_of_simplicialVolume_pos
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (o : TauCeti.HomologicalOrientation M E n) (hE : Module.finrank ℝ E = n)
    (h : 0 < o.simplicialVolume hE) :
    ((n + 1 : ℕ) : ℕ∞) ≤ amenableCategory M := by
  by_contra hlt
  have hle : amenableCategory M ≤ (n : ℕ∞) := enat_le_of_not_succ_le hlt
  exact h.ne' (PaperLib.HomologicalOrientation.simplicialVolume_eq_zero_of_amenableCategory_le
    o hE hle)

end PaperLib.TopologicalSpace

/-! ### Sharpness Witnesses (under standard Lean axioms) -/

namespace PaperLib.TopCat

/-- **Sharpness witness in degree `0`**: on the one-point space `PUnit`, which has
`amenableCategory PUnit = 1`, the degree-`0` bounded singular cohomology comparison homomorphism
`c⁰ : H_b⁰(PUnit; ℝ) ⟶ H⁰(PUnit; ℝ)` is nonzero, showing that `cat_Am(M) ≤ n` in Gromov's
vanishing theorem cannot be weakened to `cat_Am(M) ≤ n + 1`. -/
theorem boundedSingularCohomologyComparison_punit_zero_ne_zero :
    boundedSingularCohomologyComparison (_root_.TopCat.of PUnit.{1}) ℝ ℝ 0 ≠ 0 ∧
      PaperLib.TopologicalSpace.amenableCategory PUnit.{1} = 1 := by
  refine ⟨fun h0 ↦ ?_, PaperLib.TopologicalSpace.amenableCategory_of_simplyConnectedSpace⟩
  let pt : _root_.TopCat.{0} := _root_.TopCat.of PUnit.{1}
  let α : boundedSingularCohomology pt ℝ ℝ 0 :=
    (boundedSingularCohomologyZeroEquiv PUnit.{1} ℝ ℝ).symm (1 : ℝ)
  have hcomp : boundedSingularCohomologyComparison pt ℝ ℝ 0 α = 0 := by
    rw [h0]; rfl
  have hα : α = (boundedSingularCochainComplex pt ℝ ℝ).homologyπ 0
      (PaperLib.SSet.constBoundedCocycle (_root_.TopCat.toSSet.obj pt) ℝ ℝ 1) :=
    boundedSingularCohomologyZeroEquiv_symm_apply PUnit.{1} ℝ ℝ (1 : ℝ)
  let c1 : ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ ℝ (1 : ℝ))
  have h1 : HomologicalComplex.homologyMap
        (PaperLib.SSet.boundedCochainInclusion (_root_.TopCat.toSSet.obj pt) ℝ ℝ) 0
      ((boundedSingularCochainComplex pt ℝ ℝ).homologyπ 0
        (PaperLib.SSet.constBoundedCocycle (_root_.TopCat.toSSet.obj pt) ℝ ℝ 1)) =
      (pt.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)).homologyπ 0
        (pt.constSingularCocycle ℝ c1) := by
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
    congr 1
    apply (pt.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
      (ModuleCat.of ℝ ℝ)).moduleCat_iCycles_injective 0
    rw [_root_.TopCat.iCycles_constSingularCocycle,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      PaperLib.SSet.boundedCochainInclusion_f_apply,
      PaperLib.SSet.iCycles_constBoundedCocycle_val (_root_.TopCat.toSSet.obj pt) ℝ ℝ 1]
    exact PaperLib.SSet.cochain_ext fun _ ↦ by
      rw [PaperLib.SSet.cochainEval_constCochain, PaperLib.SSet.cochainEval_mkCochain]
  change PaperLib.SSet.boundedCohomologyComparison (_root_.TopCat.toSSet.obj pt) ℝ ℝ 0 α = 0
    at hcomp
  rw [PaperLib.SSet.boundedCohomologyComparison_def, hα, h1] at hcomp
  have hiso := congrArg (TauCeti.singularCohomologyPointZeroIso
    (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) pt).hom hcomp
  rw [TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle, map_zero] at hiso
  have hev := congrArg (fun φ : ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ ↦ φ (1 : ℝ)) hiso
  change (1 : ℝ) * (1 : ℝ) = (0 : ℝ) at hev
  norm_num at hev

end PaperLib.TopCat

namespace PaperLib.HomologicalOrientation

/-- **Sharpness witness on `S⁰`**: the `0`-sphere `S⁰ = sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`
satisfies `‖S⁰‖ = 2 > 0` while `amenableCategory S⁰ = 1`, witnessing `n + 1 ≤ cat_Am(S⁰)` at
`n = 0` and showing `cat_Am(M) ≤ n` cannot be weakened to `cat_Am(M) ≤ n + 1`. -/
private theorem simplicialVolume_sphere_zero_pos_witness :
    0 < TauCeti.HomologicalOrientation.sphereZeroHomologicalOrientation.simplicialVolume
        finrank_euclideanSpace_fin ∧
      PaperLib.TopologicalSpace.amenableCategory
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) = 1 := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have : DiscreteTopology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    TauCeti.HomologicalOrientation.discreteTopology_of_finrank_eq_zero
      (D := Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (E := EuclideanSpace ℝ (Fin 0)) finrank_euclideanSpace_fin
  exact ⟨TauCeti.HomologicalOrientation.simplicialVolume_sphere_zero_pos,
    PaperLib.TopologicalSpace.amenableCategory_of_discreteTopology⟩

end PaperLib.HomologicalOrientation

end
