/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.Topology.MetricSpace.CATZero

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Connected.Clopen
import PaperLib.Geometry.Metric.Hadamard

/-!
# Simplicial Automorphism Actions and Farb's Property $\mathrm{FA}_r$

This module develops simplicial group actions on `AbstractSimplicialComplex`es, their induced
geometric-realization homeomorphism actions, and Farb's higher-dimensional fixed-point property
$\mathrm{FA}_r$ (`Group.HasPropertyFAr`) for isometric simplicial actions on contractible
$d$-dimensional ($d \le r$) $\mathrm{CAT}(0)$ simplicial complexes (`r = 1` recovering Serre's
property $\mathrm{FA}$ on simplicial trees). All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MulAction.IsSimplicialAction`: face-preserving vertex group actions on
  `AbstractSimplicialComplex`es.
* `MulAction.IsSimplicialAction.simplicialMap`: bundled `SimplicialMap` induced by `g : G`.
* `MulAction.IsSimplicialAction.realizationAct`: continuous self-map of
  `AbstractSimplicialComplex.Realization K` induced by `g : G`.
* `MulAction.IsSimplicialAction.realizationHomeomorph`: induced homeomorphism of
  `AbstractSimplicialComplex.Realization K`.
* `Group.HasPropertyFAr`, `Group.HasSimplicialPropertyFA`: Farb's property $\mathrm{FA}_r$ and
  Serre's property $\mathrm{FA} = \mathrm{FA}_1$.

## Main results

* `MulAction.IsSimplicialAction.simplicialMap_one`,
  `MulAction.IsSimplicialAction.simplicialMap_mul`,
  `MulAction.IsSimplicialAction.realizationAct_vertex`,
  `MulAction.IsSimplicialAction.realizationAct_one`,
  `MulAction.IsSimplicialAction.realizationAct_mul`: functoriality of induced simplicial and
  realization actions.
* `Group.HasPropertyFAr.anti`, `Group.HasPropertyFAr.of_surjective`,
  `MulEquiv.hasPropertyFAr_iff`: dimension antitonicity (`r₁ ≤ r₂`), quotient inheritance along
  surjective group homomorphisms, and isomorphism invariance.
* `Group.hasPropertyFAr_zero`: universal base case `HasPropertyFAr 0 G` for every group `G`.
* `Group.hasPropertyFAr_of_finite_simplicial_orbits`, `Group.hasPropertyFAr_of_finite`: the
  Bruhat–Tits finite-orbit reduction for `HasPropertyFAr r G` and the finite-group theorem.
* `Group.not_hasPropertyFAr_one_multiplicative_int`: negative separation witness
  `¬ Group.HasPropertyFAr.{0} 1 (Multiplicative ℤ)` via the standard unit-interval triangulation
  of `ℝ` with vertex set `ℤ`.

## References

* B. Farb, *Group actions and Helly's theorem*, Adv. Math. (2009),
  `doi:10.1016/j.aim.2009.06.004`, `arXiv:0806.1692`.
* J.-P. Serre, *Trees*, Springer-Verlag, Berlin, 1980,
  `doi:10.1007/978-3-642-61856-7`.

## Tags

group action, simplicial complex, geometric realization, property FA_r, Serre property FA,
CAT(0) space
-/

public noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex Set Topology
open scoped ENNReal Topology

/-! ### 1. Simplicial automorphism actions on abstract simplicial complexes -/

namespace MulAction

/-- A group action of `G` on the vertex type `ι` is a *simplicial action* on
`K : AbstractSimplicialComplex ι` if every `g : G` maps faces of `K` into `K`. -/
def IsSimplicialAction (G : Type*) [Group G] {ι : Type*} [MulAction G ι]
    (K : AbstractSimplicialComplex ι) : Prop :=
  ∀ (g : G) ⦃σ : Finset ι⦄, σ ∈ K → σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ K

/-- Definitional unfolding of `MulAction.IsSimplicialAction`. -/
theorem isSimplicialAction_def (G : Type*) [Group G] {ι : Type*} [MulAction G ι]
    (K : AbstractSimplicialComplex ι) :
    IsSimplicialAction G K ↔
      ∀ (g : G) ⦃σ : Finset ι⦄, σ ∈ K → σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ K := by
  rfl

/-- A group action on vertices is simplicial iff every group element maps each face into `K`. -/
@[simp]
theorem isSimplicialAction_iff (G : Type*) [Group G] {ι : Type*} [MulAction G ι]
    (K : AbstractSimplicialComplex ι) :
    IsSimplicialAction G K ↔
      ∀ (g : G) ⦃σ : Finset ι⦄, σ ∈ K → σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ K := by
  rfl

namespace IsSimplicialAction

variable {G : Type*} [Group G] {ι : Type*} [MulAction G ι] {K : AbstractSimplicialComplex ι}

/-- Bundled `SimplicialMap` induced by `g : G` on `K.toPreAbstractSimplicialComplex`. -/
def simplicialMap (hact : IsSimplicialAction G K) (g : G) :
    let _ : DecidableEq ι := Classical.decEq ι
    SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
  let _ : DecidableEq ι := Classical.decEq ι
  { toFun := (g • ·)
    map_face' := fun σ hσ ↦ by
      rw [mem_toPreAbstractSimplicialComplex] at hσ ⊢
      simpa [Finset.map_eq_image] using hact g hσ }

/-- The underlying vertex map of `hact.simplicialMap g` is left scalar multiplication by `g`. -/
@[simp]
theorem simplicialMap_apply (hact : IsSimplicialAction G K) (g : G) (v : ι) :
    hact.simplicialMap g v = g • v := by
  rfl

/-- The identity group element induces the identity simplicial map. -/
@[simp]
theorem simplicialMap_one (hact : IsSimplicialAction G K) :
    hact.simplicialMap (1 : G) =
      (let _ : DecidableEq ι := Classical.decEq ι;
        SimplicialMap.id K.toPreAbstractSimplicialComplex) := by
  let _ : DecidableEq ι := Classical.decEq ι
  ext v
  change hact.simplicialMap (1 : G) v = SimplicialMap.id K.toPreAbstractSimplicialComplex v
  rw [simplicialMap_apply, SimplicialMap.id_apply, one_smul]

/-- Multiplication in `G` corresponds to composition of induced simplicial maps. -/
@[simp]
theorem simplicialMap_mul (hact : IsSimplicialAction G K) (g₁ g₂ : G) :
    hact.simplicialMap (g₁ * g₂) =
      (let _ : DecidableEq ι := Classical.decEq ι;
        (hact.simplicialMap g₁).comp (hact.simplicialMap g₂)) := by
  let _ : DecidableEq ι := Classical.decEq ι
  ext v
  change hact.simplicialMap (g₁ * g₂) v =
    ((hact.simplicialMap g₁).comp (hact.simplicialMap g₂)) v
  rw [simplicialMap_apply, SimplicialMap.comp_apply, simplicialMap_apply, simplicialMap_apply,
    mul_smul]

/-- Continuous self-map of `Realization K` induced by `g : G`. -/
def realizationAct (hact : IsSimplicialAction G K) (g : G) :
    C(Realization K, Realization K) :=
  let _ : DecidableEq ι := Classical.decEq ι
  (hact.simplicialMap g).realizationMap

/-- Barycentric coordinate formula for `hact.realizationAct g`. -/
@[simp]
theorem realizationAct_val (hact : IsSimplicialAction G K) (g : G) (x : Realization K) :
    (hact.realizationAct g x : ι →₀ ℝ) =
      Finsupp.embDomain ⟨(g • ·), MulAction.injective g⟩ x.1 := by
  let _ : DecidableEq ι := Classical.decEq ι
  rw [realizationAct, SimplicialMap.realizationMap_val, Finsupp.embDomain_eq_mapDomain]
  rfl

/-- `hact.realizationAct g` sends the vertex `vertex K v` to `vertex K (g • v)`. -/
@[simp]
theorem realizationAct_vertex (hact : IsSimplicialAction G K) (g : G) (v : ι) :
    hact.realizationAct g (vertex K v) = vertex K (g • v) := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact SimplicialMap.realizationMap_vertex (hact.simplicialMap g) v

/-- The identity element acts as the identity map on `Realization K`. -/
@[simp]
theorem realizationAct_one (hact : IsSimplicialAction G K) (x : Realization K) :
    hact.realizationAct (1 : G) x = x := by
  let _ : DecidableEq ι := Classical.decEq ι
  change (hact.simplicialMap (1 : G)).realizationMap x = x
  rw [simplicialMap_one, SimplicialMap.realizationMap_id, ContinuousMap.id_apply]

/-- The realization action is compatible with multiplication in `G`. -/
@[simp]
theorem realizationAct_mul (hact : IsSimplicialAction G K) (g₁ g₂ : G) (x : Realization K) :
    hact.realizationAct (g₁ * g₂) x = hact.realizationAct g₁ (hact.realizationAct g₂ x) := by
  let _ : DecidableEq ι := Classical.decEq ι
  change (hact.simplicialMap (g₁ * g₂)).realizationMap x = _
  rw [simplicialMap_mul, SimplicialMap.realizationMap_comp, ContinuousMap.comp_apply]
  rfl

/-- Homeomorphism of `Realization K` induced by `g : G`. -/
def realizationHomeomorph (hact : IsSimplicialAction G K) (g : G) :
    Realization K ≃ₜ Realization K :=
  let _ : DecidableEq ι := Classical.decEq ι
  (hact.simplicialMap g).realizationHomeomorph (hact.simplicialMap g⁻¹)
    (by rw [← simplicialMap_mul, inv_mul_cancel, simplicialMap_one])
    (by rw [← simplicialMap_mul, mul_inv_cancel, simplicialMap_one])

/-- Evaluation of `hact.realizationHomeomorph g` agrees with `hact.realizationAct g`. -/
@[simp]
theorem realizationHomeomorph_apply (hact : IsSimplicialAction G K) (g : G) (x : Realization K) :
    hact.realizationHomeomorph g x = hact.realizationAct g x := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact SimplicialMap.realizationHomeomorph_apply _ _ _ _ x

end IsSimplicialAction

end MulAction

/-! ### 2. Farb's Property `FA_r` and basic functoriality -/

namespace Group

/-- **Farb's Property `FA_r`.** A group `G` has property `FA_r` (in universe `u`) if every
simplicial action of `G` on a contractible abstract simplicial complex `K` of dimension `≤ r` whose
geometric realization maps `G`-equivariantly by a continuous bijection onto a complete `CAT(0)`
metric space `X` on which `G` acts by isometries admits a global fixed point in `X`. -/
def HasPropertyFAr.{u} (r : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ (ι : Type u) [MulAction G ι] (K : AbstractSimplicialComplex ι)
    (hact : MulAction.IsSimplicialAction G K),
    K.dimension ≤ (r : WithBot ℕ∞) →
    ContractibleSpace (Realization K) →
    ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
      [MulAction G X] [IsIsometricSMul G X]
      (φ : C(Realization K, X)),
      Function.Bijective φ →
      (∀ (g : G) (z : Realization K), φ (hact.realizationAct g z) = g • φ z) →
      ∃ c : X, ∀ g : G, g • c = c

/-- **Serre's Property `FA` for simplicial `CAT(0)` trees**, defined as `HasPropertyFAr 1`. -/
abbrev HasSimplicialPropertyFA.{u} (G : Type*) [Group G] : Prop :=
  HasPropertyFAr.{u} 1 G

/-- Definitional unfolding of `Group.HasPropertyFAr`. -/
theorem hasPropertyFAr_def.{u} (r : ℕ) (G : Type*) [Group G] :
    HasPropertyFAr.{u} r G ↔
      ∀ (ι : Type u) [MulAction G ι] (K : AbstractSimplicialComplex ι)
        (hact : MulAction.IsSimplicialAction G K),
        K.dimension ≤ (r : WithBot ℕ∞) →
        ContractibleSpace (Realization K) →
        ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
          [MulAction G X] [IsIsometricSMul G X]
          (φ : C(Realization K, X)),
          Function.Bijective φ →
          (∀ (g : G) (z : Realization K), φ (hact.realizationAct g z) = g • φ z) →
          ∃ c : X, ∀ g : G, g • c = c := by
  rfl

/-- Characterization of `Group.HasPropertyFAr` by its defining fixed-point condition. -/
@[simp]
theorem hasPropertyFAr_iff.{u} (r : ℕ) (G : Type*) [Group G] :
    HasPropertyFAr.{u} r G ↔
      ∀ (ι : Type u) [MulAction G ι] (K : AbstractSimplicialComplex ι)
        (hact : MulAction.IsSimplicialAction G K),
        K.dimension ≤ (r : WithBot ℕ∞) →
        ContractibleSpace (Realization K) →
        ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
          [MulAction G X] [IsIsometricSMul G X]
          (φ : C(Realization K, X)),
          Function.Bijective φ →
          (∀ (g : G) (z : Realization K), φ (hact.realizationAct g z) = g • φ z) →
          ∃ c : X, ∀ g : G, g • c = c := by
  rfl

/-- Dimension antitonicity: if `r₁ ≤ r₂` and `G` has property `FA_{r₂}`, then `G` has property
`FA_{r₁}`. -/
theorem HasPropertyFAr.anti.{u} {r₁ r₂ : ℕ} {G : Type*} [Group G] (hr : r₁ ≤ r₂)
    (h : HasPropertyFAr.{u} r₂ G) : HasPropertyFAr.{u} r₁ G := by
  rw [hasPropertyFAr_def] at h ⊢
  intro ι _ K hact hdim hcontr X _ _ _ _ _ φ hbij hequiv
  have hr_cast : ((r₁ : WithBot ℕ∞) ≤ (r₂ : WithBot ℕ∞)) := by exact_mod_cast hr
  exact h ι K hact (hdim.trans hr_cast) hcontr X φ hbij hequiv

/-- Surjective group homomorphisms push forward property `FA_r` (quotient inheritance). -/
theorem HasPropertyFAr.of_surjective.{u} {r : ℕ} {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (hG : HasPropertyFAr.{u} r G) :
    HasPropertyFAr.{u} r H := by
  rw [hasPropertyFAr_def] at hG ⊢
  intro ι mι K hact hdim hcontr X mX cX catX actX isomX φ hbij hequiv
  let actιG : MulAction G ι := MulAction.compHom ι f
  let actXG : MulAction G X := MulAction.compHom X f
  have isomXG : @IsIsometricSMul G X mX.toPseudoEMetricSpace actXG.toSMul :=
    ⟨fun g ↦ @isometry_smul H X mX.toPseudoEMetricSpace actX.toSMul isomX (f g)⟩
  have hactG : @MulAction.IsSimplicialAction G _ ι actιG K := fun g σ hσ ↦ by
    convert hact (f g) hσ using 1
    ext v
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    rfl
  have hequivG : ∀ (g : G) (z : Realization K),
      φ (hactG.realizationAct g z) = @SMul.smul G X actXG.toSMul g (φ z) := fun g z ↦ by
    have hrea : hactG.realizationAct g z = hact.realizationAct (f g) z := by
      apply Subtype.ext
      rw [hactG.realizationAct_val, hact.realizationAct_val]
      rfl
    rw [hrea]
    exact hequiv (f g) z
  obtain ⟨c, hc⟩ := @hG ι actιG K hactG hdim hcontr X mX cX catX actXG isomXG φ hbij hequivG
  refine ⟨c, fun h ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hf h
  exact hc g

/-- Group isomorphisms preserve property `FA_r`. -/
theorem _root_.MulEquiv.hasPropertyFAr_iff.{u} {r : ℕ} {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : HasPropertyFAr.{u} r G ↔ HasPropertyFAr.{u} r H :=
  ⟨HasPropertyFAr.of_surjective e.toMonoidHom e.surjective,
    HasPropertyFAr.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

private lemma standardSimplex_eq_single_of_eq_singleton {ι : Type*} {σ : Finset ι} {w : ι}
    (hw : σ = {w}) (y : StandardSimplex σ) : y.1 = Finsupp.single w 1 := by
  have hsupp : y.1.support ⊆ {w} := hw ▸ StandardSimplex.support_subset y
  have hsum := StandardSimplex.sum_eq_one y
  have hyw : y.1 w = 1 := by
    have h := Finsupp.sum_of_support_subset y.1 hsupp (fun _ r ↦ r) (fun _ _ ↦ rfl)
    rw [hsum, Finset.sum_singleton] at h
    exact h.symm
  ext u
  by_cases hu : u = w
  · subst hu
    simp [hyw]
  · have hu0 : y.1 u = 0 :=
      Finsupp.notMem_support_iff.mp fun h ↦ hu (Finset.mem_singleton.mp (hsupp h))
    simp [hu, hu0]

/-- **Universal base case `r = 0`.** Every group `G` has property `FA_0`, because a contractible
`0`-dimensional simplicial complex is a single vertex. -/
theorem hasPropertyFAr_zero.{u} (G : Type*) [Group G] : HasPropertyFAr.{u} 0 G := by
  rw [hasPropertyFAr_def]
  intro ι _ K _ hdim hcontr X _ _ _ _ _ φ hbij _
  -- Step 1: every face of `K` is a singleton, so every point of `Realization K` is a vertex.
  obtain ⟨z₀⟩ : Nonempty (Realization K) := inferInstance
  have hsingle : ∀ σ ∈ K, ∃ v : ι, σ = {v} := fun σ hσ ↦ by
    have hle := AbstractSimplicialComplex.dimension_le_iff.mp hdim σ hσ
    have hcard : σ.card - 1 ≤ 0 := by exact_mod_cast hle
    have hpos := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ).1
    exact Finset.card_eq_one.mp (by omega)
  obtain ⟨v₀, -⟩ : ∃ v : ι, z₀ = vertex K v := by
    obtain ⟨σ, hσ, hz⟩ := (mem_realization_iff (K := K)).mp z₀.2
    obtain ⟨v, hw⟩ := hsingle σ hσ
    exact ⟨v, Subtype.ext ((standardSimplex_eq_single_of_eq_singleton hw ⟨z₀.1, hz⟩).trans
      (vertex_val K v).symm)⟩
  -- Step 2: `{vertex K v₀}` is clopen in `Realization K`, hence equals `univ` by connectedness.
  have hcl : IsClosed ({vertex K v₀} : Set (Realization K)) := isClosed_singleton
  have hop : IsOpen ({vertex K v₀} : Set (Realization K)) := by
    rw [← isClosed_compl_iff, isClosed_iff_faceInclusion]
    intro σ
    obtain ⟨w, hw⟩ := hsingle σ.1 σ.2
    by_cases hwv : w = v₀
    · convert isClosed_empty
      ext y
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
        Classical.not_not]
      apply Subtype.ext
      rw [faceInclusion_val,
        standardSimplex_eq_single_of_eq_singleton (hw.trans (congrArg singleton hwv)) y,
        vertex_val]
    · convert isClosed_univ
      ext y
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
      intro h_eq
      have hval := congrArg (fun q : Realization K ↦ q.1 w) h_eq
      simp [faceInclusion_val, standardSimplex_eq_single_of_eq_singleton hw y, vertex_val, hwv]
        at hval
  have huniv : ({vertex K v₀} : Set (Realization K)) = univ :=
    IsClopen.eq_univ ⟨hcl, hop⟩ ⟨vertex K v₀, mem_singleton _⟩
  -- Step 3: `φ` maps `Realization K = {vertex K v₀}` onto a single `G`-fixed point in `X`.
  refine ⟨φ (vertex K v₀), fun g ↦ ?_⟩
  obtain ⟨z, hz⟩ := hbij.2 (g • φ (vertex K v₀))
  have hz_eq : z = vertex K v₀ := mem_singleton_iff.mp (huniv.symm ▸ mem_univ z)
  rw [← hz, hz_eq]

/-- **Bruhat–Tits Finite-Orbit Criterion for Property `FA_r`.** If every simplicial action of `G`
on a contractible abstract simplicial complex `K` of dimension `≤ r` admits a finite `G`-orbit in
`Realization K`, then `G` has property `FA_r`. -/
theorem hasPropertyFAr_of_finite_simplicial_orbits.{u} {r : ℕ} {G : Type*} [Group G]
    (horb : ∀ (ι : Type u) [MulAction G ι] (K : AbstractSimplicialComplex ι)
      (hact : MulAction.IsSimplicialAction G K),
      K.dimension ≤ (r : WithBot ℕ∞) →
      ContractibleSpace (Realization K) →
      ∃ z : Realization K, (Set.range fun g : G ↦ hact.realizationAct g z).Finite) :
    HasPropertyFAr.{u} r G := by
  rw [hasPropertyFAr_def]
  intro ι _ K hact hdim hcontr X _ _ _ _ _ φ _ hequiv
  obtain ⟨z, hfin⟩ := horb ι K hact hdim hcontr
  have horb_eq : MulAction.orbit G (φ z) =
      φ '' Set.range (fun g : G ↦ hact.realizationAct g z) := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨hact.realizationAct g z, ⟨g, rfl⟩, hequiv g z⟩
    · rintro ⟨w, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (hequiv g z).symm⟩
  have hbdd : Bornology.IsBounded (MulAction.orbit G (φ z)) := by
    rw [horb_eq]
    exact (hfin.image φ).isBounded
  exact TauCeti.IsCATZeroSpace.exists_fixedPoint_of_isBounded_orbit hbdd

/-- Every finite group `G` has property `FA_r` for every `r : ℕ`. -/
theorem hasPropertyFAr_of_finite.{u} (r : ℕ) (G : Type*) [Group G] [Finite G] :
    HasPropertyFAr.{u} r G := by
  refine hasPropertyFAr_of_finite_simplicial_orbits fun ι _ K hact _ hcontr ↦ ?_
  obtain ⟨z⟩ : Nonempty (Realization K) := inferInstance
  exact ⟨z, Set.finite_range _⟩

/-! ### 3. Standard triangulation of `ℝ` and `¬ HasPropertyFAr 1 (Multiplicative ℤ)` -/

section IntCounterexample

/-- Standard `1`-dimensional abstract simplicial complex triangulating `ℝ` with vertex set `ℤ`
and `1`-simplices `{n, n + 1}` (`n : ℤ`). -/
private def intLineComplex : AbstractSimplicialComplex ℤ where
  faces := {σ : Finset ℤ | σ.Nonempty ∧ ∃ n : ℤ, σ ⊆ ({n, n + 1} : Finset ℤ)}
  isRelLowerSet_faces := fun {_} ⟨hne, n, hsub⟩ ↦
    ⟨hne, fun _ ht htn ↦ ⟨htn, n, ht.trans hsub⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, v, by simp⟩

private lemma intLineComplex_edge_mem (n : ℤ) : ({n, n + 1} : Finset ℤ) ∈ intLineComplex :=
  ⟨⟨n, by simp⟩, n, Subset.rfl⟩

private lemma dimension_intLineComplex_le_one :
    intLineComplex.dimension ≤ (1 : WithBot ℕ∞) := by
  rw [AbstractSimplicialComplex.dimension_le_iff]
  intro σ ⟨_, n, hsub⟩
  have hcard : σ.card ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hsub1 : σ.card - 1 ≤ 1 := by omega
  exact_mod_cast hsub1

private def intLineToReal : C(Realization intLineComplex, ℝ) where
  toFun x := x.1.sum fun m r ↦ r * (m : ℝ)
  continuous_toFun := by
    rw [continuous_iff_faceInclusion]
    intro σ
    have hfn : (fun y : StandardSimplex σ.1 ↦
        (faceInclusion intLineComplex σ y).1.sum fun m r ↦ r * (m : ℝ)) =
        fun y : StandardSimplex σ.1 ↦ ∑ m ∈ σ.1, y.1 m * (m : ℝ) := by
      funext y
      rw [faceInclusion_val, Finsupp.sum_of_support_subset y.1
        (StandardSimplex.support_subset y) _ fun _ _ ↦ by simp]
    change Continuous fun y : StandardSimplex σ.1 ↦
      (faceInclusion intLineComplex σ y).1.sum fun m r ↦ r * (m : ℝ)
    rw [hfn]
    have hc : Continuous (fun y : StandardSimplex σ.1 ↦ (y.1 : ℤ → ℝ)) := continuous_induced_dom
    have hsum_cont : ∀ s : Finset ℤ,
        Continuous (fun y : StandardSimplex σ.1 ↦ ∑ m ∈ s, y.1 m * (m : ℝ)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (((continuous_apply a).comp hc).mul continuous_const).add ih
    exact hsum_cont σ.1

private def intEdgeSimplexPoint (m : ℤ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    StandardSimplex ({m, m + 1} : Finset ℤ) :=
  let d : DecidableEq (ℤ →₀ ℝ) := @Finsupp.instDecidableEq ℤ ℝ _ (Classical.decEq ℤ) _
  have hv0 : Finsupp.single m (1 : ℝ) ∈
      convexHull ℝ ((@Finset.image ℤ (ℤ →₀ ℝ) d
        (fun v ↦ Finsupp.single v (1 : ℝ)) {m, m + 1} : Finset (ℤ →₀ ℝ)) : Set (ℤ →₀ ℝ)) := by
    refine subset_convexHull ℝ _ (Finset.mem_coe.mpr ?_)
    exact (@Finset.mem_image ℤ (ℤ →₀ ℝ) d _ _ _).mpr ⟨m, Finset.mem_insert_self m {m + 1}, rfl⟩
  have hv1 : Finsupp.single (m + 1) (1 : ℝ) ∈
      convexHull ℝ ((@Finset.image ℤ (ℤ →₀ ℝ) d
        (fun v ↦ Finsupp.single v (1 : ℝ)) {m, m + 1} : Finset (ℤ →₀ ℝ)) : Set (ℤ →₀ ℝ)) := by
    refine subset_convexHull ℝ _ (Finset.mem_coe.mpr ?_)
    exact (@Finset.mem_image ℤ (ℤ →₀ ℝ) d _ _ _).mpr
      ⟨m + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self (m + 1)), rfl⟩
  ⟨(1 - a) • Finsupp.single m (1 : ℝ) + a • Finsupp.single (m + 1) (1 : ℝ),
    convex_convexHull ℝ _ hv0 hv1 (sub_nonneg.mpr ha1) ha0 (by ring)⟩

private def intLineEdgeMap (m : ℤ) (t : ℝ) (ht : t ∈ Icc (m : ℝ) (m + 1)) :
    Realization intLineComplex :=
  faceInclusion intLineComplex ⟨{m, m + 1}, intLineComplex_edge_mem m⟩
    (intEdgeSimplexPoint m (t - m) (by linarith [ht.1]) (by linarith [ht.2]))

private def realToIntLine (t : ℝ) : Realization intLineComplex :=
  intLineEdgeMap ⌊t⌋ t ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩

private lemma realToIntLine_eq_intLineEdgeMap (m : ℤ) {t : ℝ} (ht : t ∈ Icc (m : ℝ) (m + 1)) :
    realToIntLine t = intLineEdgeMap m t ht := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · apply Subtype.ext
    have hfl : ⌊(m : ℝ) + 1⌋ = m + 1 := by
      exact_mod_cast Int.floor_intCast (m + 1)
    dsimp only [realToIntLine, intLineEdgeMap]
    rw [faceInclusion_val, faceInclusion_val]
    dsimp only [intEdgeSimplexPoint]
    rw [hfl, Int.cast_add, Int.cast_one]
    ext k
    simp [sub_self]
  · have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩
    apply Subtype.ext
    dsimp only [realToIntLine, intLineEdgeMap]
    rw [faceInclusion_val, faceInclusion_val]
    dsimp only [intEdgeSimplexPoint]
    rw [hfl]

private lemma continuousOn_realToIntLine_Icc (m : ℤ) :
    ContinuousOn realToIntLine (Icc (m : ℝ) (m + 1)) := by
  let g : Icc (m : ℝ) (m + 1) → StandardSimplex ({m, m + 1} : Finset ℤ) := fun s ↦
    intEdgeSimplexPoint m (s.1 - m) (by linarith [s.2.1]) (by linarith [s.2.2])
  have hg_cont : Continuous g := by
    rw [continuous_induced_rng]
    refine continuous_pi fun k ↦ ?_
    change Continuous fun s : Icc (m : ℝ) (m + 1) ↦
      (1 - (s.1 - m)) * Finsupp.single m (1 : ℝ) k +
        (s.1 - m) * Finsupp.single (m + 1) (1 : ℝ) k
    fun_prop
  have hcomp : Continuous fun s : Icc (m : ℝ) (m + 1) ↦
      faceInclusion intLineComplex ⟨{m, m + 1}, intLineComplex_edge_mem m⟩ (g s) :=
    (continuous_faceInclusion intLineComplex _).comp hg_cont
  rw [continuousOn_iff_continuous_domRestrict]
  refine hcomp.congr fun s ↦ ?_
  exact (realToIntLine_eq_intLineEdgeMap m s.2).symm

private lemma continuous_realToIntLine : Continuous realToIntLine := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set m : ℤ := ⌊t₀⌋
  have h1 : ContinuousOn realToIntLine (Icc ((m - 1 : ℤ) : ℝ) (((m - 1 : ℤ) : ℝ) + 1)) :=
    continuousOn_realToIntLine_Icc (m - 1)
  have h2 : ContinuousOn realToIntLine (Icc (m : ℝ) (m + 1)) :=
    continuousOn_realToIntLine_Icc m
  have hunion_eq : Icc ((m - 1 : ℤ) : ℝ) (((m - 1 : ℤ) : ℝ) + 1) ∪ Icc (m : ℝ) (m + 1) =
      Icc ((m : ℝ) - 1) ((m : ℝ) + 1) := by
    have hcast1 : ((m - 1 : ℤ) : ℝ) = (m : ℝ) - 1 := by push_cast; ring
    have hcast2 : ((m - 1 : ℤ) : ℝ) + 1 = (m : ℝ) := by push_cast; ring
    rw [hcast2, hcast1]
    exact Icc_union_Icc_eq_Icc (by linarith) (by linarith)
  have hcont_big : ContinuousOn realToIntLine (Icc ((m : ℝ) - 1) ((m : ℝ) + 1)) := by
    rw [← hunion_eq]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  exact hcont_big.continuousAt
    (Icc_mem_nhds (by linarith [Int.floor_le t₀]) (Int.lt_floor_add_one t₀))

private def intLineHomeomorph : Realization intLineComplex ≃ₜ ℝ where
  toFun := intLineToReal
  invFun := realToIntLine
  left_inv x := by
    -- Step 1: decompose `x` in the barycentric basis of an enclosing edge `{n, n + 1}`.
    obtain ⟨σ, ⟨_, n, hsub⟩, hx⟩ := (mem_realization_iff (K := intLineComplex)).mp x.2
    let x' : StandardSimplex σ := ⟨x.1, hx⟩
    have hnn : ∀ v : ℤ, 0 ≤ x.1 v := StandardSimplex.nonneg x'
    have hsum : x.1.sum (fun _ r ↦ r) = 1 := StandardSimplex.sum_eq_one x'
    have hsupp : x.1.support ⊆ {n, n + 1} := (StandardSimplex.support_subset x').trans hsub
    have hne : n ≠ n + 1 := by omega
    have hx_decomp : x.1 =
        x.1 n • Finsupp.single n (1 : ℝ) + x.1 (n + 1) • Finsupp.single (n + 1) (1 : ℝ) := by
      ext k
      by_cases hkn : k = n
      · subst hkn; simp [hne]
      · by_cases hkn1 : k = n + 1
        · subst hkn1; simp [Ne.symm hne]
        · have hk0 : x.1 k = 0 := by
            by_contra hk_ne
            have hmem := hsupp (Finsupp.mem_support_iff.mpr hk_ne)
            simp [hkn, hkn1] at hmem
          simp [hkn, hkn1, hk0]
    have hsum1 : x.1 n + x.1 (n + 1) = 1 := by
      have h := Finsupp.sum_of_support_subset x.1 hsupp (fun _ r ↦ r) (fun _ _ ↦ rfl)
      rw [hsum, Finset.sum_pair hne] at h
      exact h.symm
    -- Step 2: evaluate `intLineToReal x = n + x.1 (n + 1)` and apply `realToIntLine`.
    have heval : intLineToReal x = (n : ℝ) + x.1 (n + 1) := by
      change x.1.sum (fun m r ↦ r * (m : ℝ)) = _
      rw [Finsupp.sum_of_support_subset x.1 hsupp _ (fun _ _ ↦ by simp), Finset.sum_pair hne]
      have hxn : x.1 n = 1 - x.1 (n + 1) := by linarith
      rw [hxn]
      push_cast
      ring
    have ht_mem : intLineToReal x ∈ Icc (n : ℝ) (n + 1) := by
      rw [heval]
      exact ⟨by linarith [hnn (n + 1)], by linarith [hnn n]⟩
    rw [realToIntLine_eq_intLineEdgeMap n ht_mem]
    apply Subtype.ext
    dsimp only [intLineEdgeMap]
    rw [faceInclusion_val]
    dsimp only [intEdgeSimplexPoint]
    rw [heval]
    have h1 : (1 : ℝ) - ((n : ℝ) + x.1 (n + 1) - n) = x.1 n := by linarith
    have h2 : (n : ℝ) + x.1 (n + 1) - n = x.1 (n + 1) := by ring
    rw [h1, h2, ← hx_decomp]
  right_inv t := by
    set n : ℤ := ⌊t⌋
    have hne : n ≠ n + 1 := by omega
    change (realToIntLine t).1.sum (fun m r ↦ r * (m : ℝ)) = t
    dsimp only [realToIntLine, intLineEdgeMap]
    rw [faceInclusion_val]
    dsimp only [intEdgeSimplexPoint]
    have hsupp : ((1 - (t - (n : ℝ))) • Finsupp.single n (1 : ℝ) +
        (t - (n : ℝ)) • Finsupp.single (n + 1) (1 : ℝ)).support ⊆ ({n, n + 1} : Finset ℤ) := by
      intro k hk
      rcases Finset.mem_union.mp (Finsupp.support_add hk) with hk1 | hk2
      · have := Finsupp.support_smul hk1
        have hk_eq := Finset.mem_singleton.mp (Finsupp.support_single_subset this)
        simp [hk_eq]
      · have := Finsupp.support_smul hk2
        have hk_eq := Finset.mem_singleton.mp (Finsupp.support_single_subset this)
        simp [hk_eq]
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp), Finset.sum_pair hne]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne (Ne.symm hne)]
    push_cast
    ring
  continuous_toFun := intLineToReal.continuous
  continuous_invFun := continuous_realToIntLine

private lemma intLineToReal_shift_equivariant
    (actZ : MulAction (Multiplicative ℤ) ℤ)
    (hactZ : ∀ g m, @SMul.smul _ _ actZ.toSMul g m = Multiplicative.toAdd g + m)
    (hact : @MulAction.IsSimplicialAction (Multiplicative ℤ) _ ℤ actZ intLineComplex)
    (g : Multiplicative ℤ) (z : Realization intLineComplex) :
    intLineToReal (@MulAction.IsSimplicialAction.realizationAct
      (Multiplicative ℤ) _ ℤ actZ intLineComplex hact g z) =
      ((Multiplicative.toAdd g : ℤ) : ℝ) + intLineToReal z := by
  obtain ⟨σ, _, hz⟩ := (mem_realization_iff (K := intLineComplex)).mp z.2
  let z' : StandardSimplex σ := ⟨z.1, hz⟩
  have hsum : z.1.sum (fun _ r ↦ r) = 1 := StandardSimplex.sum_eq_one z'
  have hsupp : z.1.support ⊆ σ := StandardSimplex.support_subset z'
  let emb : ℤ ↪ ℤ := ⟨fun v ↦ @SMul.smul _ _ actZ.toSMul g v,
    @MulAction.injective (Multiplicative ℤ) ℤ _ actZ g⟩
  change (hact.realizationAct g z).1.sum (fun m r ↦ r * (m : ℝ)) =
    ((Multiplicative.toAdd g : ℤ) : ℝ) + z.1.sum (fun m r ↦ r * (m : ℝ))
  rw [hact.realizationAct_val]
  change (Finsupp.embDomain emb z.1).sum (fun m r ↦ r * (m : ℝ)) = _
  rw [Finsupp.sum_embDomain]
  have hlhs : z.1.sum (fun m r ↦ r * ((emb m : ℤ) : ℝ)) =
      ∑ m ∈ σ, z.1 m * (((Multiplicative.toAdd g : ℤ) : ℝ) + (m : ℝ)) := by
    rw [Finsupp.sum_of_support_subset z.1 hsupp _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change z.1 m * ((@SMul.smul _ _ actZ.toSMul g m : ℤ) : ℝ) = _
    rw [hactZ]
    push_cast
    rfl
  have hrhs1 : z.1.sum (fun m r ↦ r * (m : ℝ)) = ∑ m ∈ σ, z.1 m * (m : ℝ) :=
    Finsupp.sum_of_support_subset z.1 hsupp _ fun _ _ ↦ by simp
  have hrhs2 : ∑ m ∈ σ, z.1 m = 1 := by
    have := Finsupp.sum_of_support_subset z.1 hsupp (fun _ r ↦ r) (fun _ _ ↦ rfl)
    linarith
  rw [hlhs, hrhs1]
  have hdistrib : ∑ m ∈ σ, z.1 m * (((Multiplicative.toAdd g : ℤ) : ℝ) + (m : ℝ)) =
      ((Multiplicative.toAdd g : ℤ) : ℝ) * (∑ m ∈ σ, z.1 m) + ∑ m ∈ σ, z.1 m * (m : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hdistrib, hrhs2, mul_one]

/-- **Infinite cyclic group counterexample.** `Multiplicative ℤ` does not have property `FA_1`,
since its translation action on the `1`-dimensional triangulation of `ℝ` with vertex set `ℤ` is
isometric, simplicial, and fixed-point-free. -/
theorem not_hasPropertyFAr_one_multiplicative_int :
    ¬ HasPropertyFAr.{0} 1 (Multiplicative ℤ) := by
  intro hFA
  -- Step 1: define the translation actions of `Multiplicative ℤ` on `ℤ` and `ℝ`.
  let actZ : MulAction (Multiplicative ℤ) ℤ :=
    { smul g m := Multiplicative.toAdd g + m
      one_smul m := zero_add m
      mul_smul g₁ g₂ m := by
        change Multiplicative.toAdd (g₁ * g₂) + m =
          Multiplicative.toAdd g₁ + (Multiplicative.toAdd g₂ + m)
        rw [toAdd_mul, add_assoc] }
  let actR : MulAction (Multiplicative ℤ) ℝ :=
    { smul g t := ((Multiplicative.toAdd g : ℤ) : ℝ) + t
      one_smul t := by
        change ((0 : ℤ) : ℝ) + t = t
        simp
      mul_smul g₁ g₂ t := by
        change ((Multiplicative.toAdd (g₁ * g₂) : ℤ) : ℝ) + t =
          ((Multiplicative.toAdd g₁ : ℤ) : ℝ) + (((Multiplicative.toAdd g₂ : ℤ) : ℝ) + t)
        rw [toAdd_mul, Int.cast_add, add_assoc] }
  have isomR : @IsIsometricSMul (Multiplicative ℤ) ℝ _ actR.toSMul :=
    ⟨fun g ↦ isometry_add_left ((Multiplicative.toAdd g : ℤ) : ℝ)⟩
  -- Step 2: verify simpliciality, contractibility of the realization, and equivariance.
  have hact : @MulAction.IsSimplicialAction (Multiplicative ℤ) _ ℤ actZ intLineComplex := by
    intro g σ ⟨hne, n, hsub⟩
    refine ⟨hne.map, Multiplicative.toAdd g + n, fun k hk ↦ ?_⟩
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hk
    rcases Finset.mem_insert.mp (hsub hm) with rfl | hm1
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp hm1]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by change _ + (n + 1) = _; omega))
  have hcontrR : ContractibleSpace ℝ := TauCeti.IsCATZeroSpace.contractibleSpace
  have hcontr : ContractibleSpace (Realization intLineComplex) :=
    @Homeomorph.contractibleSpace _ _ _ _ hcontrR intLineHomeomorph
  have hequiv : ∀ (g : Multiplicative ℤ) (z : Realization intLineComplex),
      intLineToReal (hact.realizationAct g z) = @SMul.smul _ _ actR.toSMul g (intLineToReal z) :=
    intLineToReal_shift_equivariant actZ (fun _ _ ↦ rfl) hact
  -- Step 3: any global fixed point `c ∈ ℝ` contradicts `1 + c ≠ c`.
  obtain ⟨c, hc⟩ := @hFA ℤ actZ intLineComplex hact dimension_intLineComplex_le_one hcontr
    ℝ _ _ _ actR isomR intLineToReal intLineHomeomorph.bijective hequiv
  have h1 : ((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) : ℤ) : ℝ) + c = c :=
    hc (Multiplicative.ofAdd (1 : ℤ))
  simp at h1

end IntCounterexample

end Group
