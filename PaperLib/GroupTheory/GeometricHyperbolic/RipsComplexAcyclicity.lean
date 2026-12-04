module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityHomology
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyFiniteHomology
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedHomology.Homology
public import PaperLib.GroupTheory.GeometricHyperbolic.WordHyperbolic
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rips Complexes and Simplicial Acyclicity for Hyperbolic Groups

This module formalizes reduced finite oriented simplicial homology and cohomology, the Rips complex
$P_t(G, S)$ and its ball/sphere/exterior subcomplexes, local finiteness, and Gromov's simplicial
Rips acyclicity theorem at scale $t > 4\delta + 4$ under standard Lean axioms.

## Main declarations

- `AbstractSimplicialComplex.finiteOrientedAugmentation`,
  `AbstractSimplicialComplex.finiteOrientedChainEquivOrdered`,
  `AbstractSimplicialComplex.ReducedFiniteOrientedHomology`,
  `AbstractSimplicialComplex.ReducedFiniteOrientedCohomology`,
  `AbstractSimplicialComplex.FiniteOrientedChain.pushforward`.
- `Group.ripsComplex`, `Group.isLocallyFinite_ripsComplex`, `Group.ripsOpenBallSubcomplex`,
  `Group.ripsClosedBallSubcomplex`, `Group.ripsSphereSubcomplex`, `Group.ripsExteriorComplex`,
  `Group.isLocallyFinite_ripsExteriorComplex`.
- `Group.exists_ripsComplex_boundary_of_reducedCycle`,
  `Group.subsingleton_reducedFiniteOrientedHomology_ripsComplex`,
  `Group.subsingleton_finiteOrientedHomology_ripsComplex`.
-/

@[expose] public section

open Set Filter Topology

namespace AbstractSimplicialComplex

universe u v

section ReducedChainsAndOrderedBridge

/-- Degree-`0` augmentation map `ε : C_0(K; R) →ₗ[R] R` summing all `0`-simplex coefficients. -/
noncomputable def finiteOrientedAugmentation {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] : K.FiniteOrientedChain R 0 →ₗ[R] R where
  toFun c := ∑ σ ∈ c.finite_support.toFinset, c σ
  map_add' c₁ c₂ := by
    classical
    let U := (c₁ + c₂).finite_support.toFinset ∪
      (c₁.finite_support.toFinset ∪ c₂.finite_support.toFinset)
    have hexp : ∀ (d : K.FiniteOrientedChain R 0) (hd : d.finite_support.toFinset ⊆ U),
        ∑ σ ∈ d.finite_support.toFinset, d σ = ∑ σ ∈ U, d σ := fun d hd ↦
      Finset.sum_subset hd fun σ _ hnot ↦ by
        by_contra hnz
        exact hnot (d.finite_support.mem_toFinset.mpr hnz)
    rw [hexp (c₁ + c₂) Finset.subset_union_left,
      hexp c₁ (Finset.subset_union_left.trans Finset.subset_union_right),
      hexp c₂ (Finset.subset_union_right.trans Finset.subset_union_right),
      ← Finset.sum_add_distrib]
    rfl
  map_smul' r c := by
    classical
    let U := (r • c).finite_support.toFinset ∪ c.finite_support.toFinset
    have h1 : ∑ σ ∈ (r • c).finite_support.toFinset, (r • c) σ = ∑ σ ∈ U, (r • c) σ :=
      Finset.sum_subset Finset.subset_union_left fun σ _ hnot ↦ by
        by_contra hnz; exact hnot ((r • c).finite_support.mem_toFinset.mpr hnz)
    have h2 : ∑ σ ∈ c.finite_support.toFinset, c σ = ∑ σ ∈ U, c σ :=
      Finset.sum_subset Finset.subset_union_right fun σ _ hnot ↦ by
        by_contra hnz; exact hnot (c.finite_support.mem_toFinset.mpr hnz)
    rw [h1, h2, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    rfl

/-- Two `0`-simplices with the same underlying face are equal. -/
theorem orientedSimplex_zero_eq_of_face {ι : Type u} {K : AbstractSimplicialComplex ι}
    {σ₁ σ₂ : K.OrientedSimplex 0} (h : σ₁.face = σ₂.face) : σ₁ = σ₂ := by
  by_contra hne
  exact OrientedSimplex.not_isOpposite_zero σ₁ σ₂
    ((OrientedSimplex.isOpposite_iff σ₁ σ₂).mpr ⟨h, hne⟩)

/-- Canonical `R`-linear equivalence `K.FiniteOrientedChain R p ≃ₗ[R] OrderedSimplicialChain K R p`
induced by a linear order on the vertex type `ι`. -/
noncomputable def finiteOrientedChainEquivOrdered {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (p : ℕ) :
    K.FiniteOrientedChain R p ≃ₗ[R] TauCeti.OrderedSimplicialChain K R p :=
  let ω := canonicalOrientationChoice K p
  { toFun := fun c ↦
      Finsupp.onFinset (c.finite_support.image OrientedSimplex.face).toFinset
        (fun d ↦ c (ω.simplex d))
        (fun d hd ↦ (c.finite_support.image OrientedSimplex.face).mem_toFinset.mpr
          ⟨ω.simplex d, hd, rfl⟩)
    map_add' := fun c₁ c₂ ↦ by ext d; rfl
    map_smul' := fun r c ↦ by ext d; rfl
    invFun := fun f ↦
      { toFun := fun σ ↦ ((elementaryChain (ω.simplex σ.face)) σ) • f σ.face
        map_opposite' := fun {σ σ'} h ↦ by
          have hface : σ'.face = σ.face := h.1.symm
          rw [hface, (elementaryChain (ω.simplex σ.face)).map_opposite h, neg_smul]
        finite_support' := by
          classical
          refine (f.support.finite_toSet.biUnion fun d _ ↦
            (elementaryChain (ω.simplex d)).finite_support).subset fun σ hσ ↦ ?_
          rw [Function.mem_support] at hσ
          have hfd : σ.face ∈ f.support := by
            rw [Finsupp.mem_support_iff]
            intro h0; rw [h0, smul_zero] at hσ; exact hσ rfl
          refine Set.mem_biUnion hfd ?_
          rw [Function.mem_support]
          intro h0; rw [h0, zero_smul] at hσ; exact hσ rfl }
    left_inv := fun c ↦ by
      ext σ
      change ((elementaryChain (ω.simplex σ.face)) σ) • c (ω.simplex σ.face) = c σ
      rcases eq_or_isOpposite_orientationChoice_simplex ω σ with h | h
      · rw [← h, elementaryChain_apply_self, one_smul]
      · rw [elementaryChain_apply_of_isOpposite h.symm, neg_one_smul, c.map_opposite h.symm]
    right_inv := fun f ↦ by
      ext d
      change ((elementaryChain (ω.simplex (ω.simplex d).face)) (ω.simplex d)) •
        f (ω.simplex d).face = f d
      rw [OrientationChoice.simplex_face, elementaryChain_apply_self, one_smul] }

private lemma faceDelete_canonical_eq' {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (i : Fin (p + 2)) :
    OrientedSimplex.faceDelete K c (canonicalOrdering c) i =
      (canonicalOrientationChoice K p).simplex (c.face i) := by
  have hmem : Finset.univ.map (c.face i).vertexEmbedding ∈ K := by
    rw [Finset.map_eq_image, RealizationCell.image_vertexEmbedding]
    exact (c.face i).1.2
  have hcan : (canonicalOrientationChoice K p).simplex (c.face i) =
      OrientedSimplex.ofMap K (c.face i).vertexEmbedding hmem := by
    change OrientedSimplex.ofOrdering K (c.face i) (canonicalOrdering (c.face i)) = _
    rw [ofOrdering_eq_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff]
    exact ⟨1, Subgroup.one_mem _, rfl⟩
  rw [hcan, OrientedSimplex.faceDelete_def, OrientedSimplex.ofMap_eq_ofMap_iff]
  refine ⟨1, Subgroup.one_mem _, funext fun j ↦ ?_⟩
  simp only [Equiv.Perm.coe_one, Function.comp_id, OrientedSimplex.faceDeleteEmbedding_apply,
    canonicalOrdering_apply_val]
  exact (congrFun (RealizationCell.vertexEmbedding_face c i) j).symm

/-- `finiteOrientedChainEquivOrdered` intertwines `finiteOrientedBoundary` and
`TauCeti.OrderedSimplicialChain.boundary`. -/
theorem finiteOrientedChainEquivOrdered_boundary {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (p : ℕ)
    (c : K.FiniteOrientedChain R (p + 1)) :
    finiteOrientedChainEquivOrdered K R p (K.finiteOrientedBoundary R p c) =
      TauCeti.OrderedSimplicialChain.boundary R p
        (finiteOrientedChainEquivOrdered K R (p + 1) c) := by
  classical
  let ω₀ := canonicalOrientationChoice K p
  let ω₁ := canonicalOrientationChoice K (p + 1)
  ext d
  change (K.finiteOrientedBoundary R p c) (ω₀.simplex d) = _
  rw [K.finiteOrientedBoundary_apply R ω₁ c (ω₀.simplex d)]
  let fc := finiteOrientedChainEquivOrdered K R (p + 1) c
  have hsupp : fc.support ⊆ (c.finite_support.image OrientedSimplex.face).toFinset := by
    intro s hs
    rw [Finsupp.mem_support_iff] at hs
    exact (c.finite_support.image OrientedSimplex.face).mem_toFinset.mpr
      ⟨ω₁.simplex s, hs, rfl⟩
  have hfc_eq : fc = ∑ s ∈ (c.finite_support.image OrientedSimplex.face).toFinset,
      fc s • Finsupp.single s (1 : R) := by
    conv_lhs => rw [← Finsupp.sum_single fc]
    rw [Finsupp.sum]
    refine (Finset.sum_subset hsupp fun s _ hnot ↦ ?_).trans
      (Finset.sum_congr rfl fun s _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one])
    have h0 : fc s = 0 := by rwa [Finsupp.mem_support_iff, not_not] at hnot
    rw [h0, Finsupp.single_zero]
  have hrhs : (TauCeti.OrderedSimplicialChain.boundary R p fc) d =
      ∑ s ∈ (c.finite_support.image OrientedSimplex.face).toFinset,
        (fc s • TauCeti.OrderedSimplicialChain.boundaryCell R s) d := by
    conv_lhs => rw [hfc_eq, map_sum]
    simp only [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one]
    exact map_sum (Finsupp.lapply d (R := R)) _ _
  rw [hrhs]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcell : (orientedBoundarySimplex ⟨s, ω₁ s⟩) (ω₀.simplex d) =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) *
        (if s.face j = d then (1 : ℤ) else 0) := by
    change (orientedBoundarySimplex (OrientedSimplex.ofOrdering K s (canonicalOrdering s)))
      (ω₀.simplex d) = _
    rw [orientedBoundarySimplex_ofOrdering, orientedBoundaryOrdering_def, OrientedChain.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [OrientedChain.zsmul_apply, faceDelete_canonical_eq', zsmul_eq_mul]
    congr 1
    by_cases hjd : s.face j = d
    · rw [ite_eq_left hjd, hjd, elementaryChain_apply_self]
    · rw [ite_eq_right hjd]
      exact elementaryChain_apply_of_ne_face (fun h ↦ hjd h.symm)
  have hsum_d :
      (∑ j : Fin (p + 2), (-1 : R) ^ (j : ℕ) • Finsupp.single (s.face j) (1 : R)) d =
        ∑ j : Fin (p + 2), ((-1 : R) ^ (j : ℕ) • Finsupp.single (s.face j) (1 : R)) d :=
    map_sum (Finsupp.lapply d (R := R)) _ _
  rw [hcell, TauCeti.OrderedSimplicialChain.boundaryCell_def, Finsupp.smul_apply, hsum_d]
  have hfc_s : fc s = c (ω₁.simplex s) := rfl
  change (∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) * (if s.face j = d then 1 else 0)) •
      c (ω₁.simplex s) =
    fc s • ∑ j : Fin (p + 2), ((-1 : R) ^ (j : ℕ) • Finsupp.single (s.face j) 1) d
  rw [hfc_s, smul_eq_mul, Finset.sum_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases hjd : s.face j = d
  · rw [ite_eq_left hjd, ite_eq_left hjd, mul_one, mul_one, zpow_neg_one_nat_smul_eq]
  · rw [ite_eq_right hjd, ite_eq_right hjd, mul_zero, zero_smul, mul_zero, mul_zero]
where
  zpow_neg_one_nat_smul_eq {R' : Type v} [Ring R'] (j : ℕ) (x : R') :
      ((-1 : ℤ) ^ j) • x = x * (-1 : R') ^ j := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, mul_neg_one, neg_zsmul, ih, mul_neg_one, ← mul_neg]

/-- `finiteOrientedAugmentation` agrees with `Finsupp.linearCombination R (fun _ ↦ 1)` under
`finiteOrientedChainEquivOrdered`. -/
theorem finiteOrientedAugmentation_eq_ordered {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (c : K.FiniteOrientedChain R 0) :
    K.finiteOrientedAugmentation R c =
      Finsupp.linearCombination R (fun _ : K.RealizationCell 0 ↦ (1 : R))
        (finiteOrientedChainEquivOrdered K R 0 c) := by
  classical
  let ω := canonicalOrientationChoice K 0
  let f := finiteOrientedChainEquivOrdered K R 0 c
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  change ∑ σ ∈ c.finite_support.toFinset, c σ = ∑ d ∈ f.support, f d • (1 : R)
  simp only [smul_eq_mul, mul_one]
  refine Finset.sum_bij (fun σ _ ↦ σ.face) ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [Set.Finite.mem_toFinset, Function.mem_support] at hσ
    rw [Finsupp.mem_support_iff]
    have hω : ω.simplex σ.face = σ := orientedSimplex_zero_eq_of_face rfl
    have hval : f σ.face = c (ω.simplex σ.face) := rfl
    rw [hval, hω]
    exact hσ
  · intro σ₁ _ σ₂ _ hface
    exact orientedSimplex_zero_eq_of_face hface
  · intro d hd
    rw [Finsupp.mem_support_iff] at hd
    exact ⟨ω.simplex d, c.finite_support.mem_toFinset.mpr hd, rfl⟩
  · intro σ _
    have hω : ω.simplex σ.face = σ := orientedSimplex_zero_eq_of_face rfl
    exact congrArg c hω.symm

/-- Every `0`-boundary has augmentation `0`. -/
theorem finiteOrientedAugmentation_comp_boundary {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (d : K.FiniteOrientedChain R 1) :
    K.finiteOrientedAugmentation R (K.finiteOrientedBoundary R 0 d) = 0 := by
  let _ : LinearOrder ι := PreAbstractSimplicialComplex.wellOrderLinearOrder ι
  rw [finiteOrientedAugmentation_eq_ordered, finiteOrientedChainEquivOrdered_boundary]
  exact LinearMap.congr_fun
    (TauCeti.OrderedSimplicialChain.augmentation_comp_boundary (K := K) (R := R))
    (finiteOrientedChainEquivOrdered K R 1 d)

/-- Reduced finitely supported `p`-cycles (`ker ε` in degree `0`, `ker ∂` in degree `m + 1`). -/
noncomputable def reducedFiniteOrientedCycles {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] : (p : ℕ) → Submodule R (K.FiniteOrientedChain R p)
  | 0 => LinearMap.ker (K.finiteOrientedAugmentation R)
  | m + 1 => LinearMap.ker (K.finiteOrientedBoundary R m)

/-- Reduced finitely supported `p`-boundaries inside `reducedFiniteOrientedCycles`. -/
noncomputable def reducedFiniteOrientedBoundaries {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (p : ℕ) : Submodule R (K.reducedFiniteOrientedCycles R p) :=
  (LinearMap.range (K.finiteOrientedBoundary R p)).comap
    (K.reducedFiniteOrientedCycles R p).subtype

/-- Reduced finitely supported oriented simplicial homology `H̃_p(K; R)`. -/
abbrev ReducedFiniteOrientedHomology {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (p : ℕ) : Type (max u v) :=
  (K.reducedFiniteOrientedCycles R p) ⧸ (K.reducedFiniteOrientedBoundaries R p)

noncomputable instance instAddCommGroupReducedFiniteOrientedHomology {ι : Type u}
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (p : ℕ) :
    AddCommGroup (K.ReducedFiniteOrientedHomology R p) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance instModuleReducedFiniteOrientedHomology {ι : Type u}
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (p : ℕ) :
    Module R (K.ReducedFiniteOrientedHomology R p) :=
  Submodule.Quotient.module _

/-- Finitely supported cochains `C^p(K; R) = Hom_R(C_p(K; R), R)` and coboundary `δ^p`. -/
abbrev FiniteOrientedCochain {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [CommRing R] (p : ℕ) : Type (max u v) :=
  Module.Dual R (K.FiniteOrientedChain R p)

/-- Simplicial coboundary `δ^p : C^p(K; R) →ₗ[R] C^{p+1}(K; R)` given by `α ↦ α ∘ₗ ∂_p`. -/
noncomputable def finiteOrientedCoboundary {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [CommRing R] (p : ℕ) :
    K.FiniteOrientedCochain R p →ₗ[R] K.FiniteOrientedCochain R (p + 1) :=
  Module.Dual.transpose (K.finiteOrientedBoundary R p)

@[simp]
theorem finiteOrientedCoboundary_apply {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [CommRing R] (p : ℕ) (α : K.FiniteOrientedCochain R p)
    (c : K.FiniteOrientedChain R (p + 1)) :
    K.finiteOrientedCoboundary R p α c = α (K.finiteOrientedBoundary R p c) :=
  rfl

/-- Reduced `p`-cocycles `ker δ^p`. -/
noncomputable def reducedFiniteOrientedCocycles {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [CommRing R] (p : ℕ) : Submodule R (K.FiniteOrientedCochain R p) :=
  LinearMap.ker (K.finiteOrientedCoboundary R p)

/-- Reduced `p`-coboundaries (`span {ε}` in degree `0`, `im δ^m` in degree `m + 1`). -/
noncomputable def reducedFiniteOrientedCoboundaries {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [CommRing R] : (p : ℕ) → Submodule R (K.reducedFiniteOrientedCocycles R p)
  | 0 => (Submodule.span R {K.finiteOrientedAugmentation R}).comap
      (K.reducedFiniteOrientedCocycles R 0).subtype
  | m + 1 => (LinearMap.range (K.finiteOrientedCoboundary R m)).comap
      (K.reducedFiniteOrientedCocycles R (m + 1)).subtype

@[simp]
theorem mem_reducedFiniteOrientedCoboundaries_zero_iff {ι : Type u}
    (K : AbstractSimplicialComplex ι) (R : Type v) [CommRing R]
    (α : K.reducedFiniteOrientedCocycles R 0) :
    α ∈ K.reducedFiniteOrientedCoboundaries R 0 ↔
      α.1 ∈ Submodule.span R {K.finiteOrientedAugmentation R} :=
  Iff.rfl

@[simp]
theorem mem_reducedFiniteOrientedCoboundaries_succ_iff {ι : Type u}
    (K : AbstractSimplicialComplex ι) (R : Type v) [CommRing R] (m : ℕ)
    (α : K.reducedFiniteOrientedCocycles R (m + 1)) :
    α ∈ K.reducedFiniteOrientedCoboundaries R (m + 1) ↔
      ∃ β : K.FiniteOrientedCochain R m, K.finiteOrientedCoboundary R m β = α.1 :=
  Iff.rfl

/-- Reduced finitely supported simplicial cohomology `H̃^p(K; R)`. -/
abbrev ReducedFiniteOrientedCohomology {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [CommRing R] (p : ℕ) : Type (max u v) :=
  (K.reducedFiniteOrientedCocycles R p) ⧸ (K.reducedFiniteOrientedCoboundaries R p)

noncomputable instance instAddCommGroupReducedFiniteOrientedCohomology {ι : Type u}
    (K : AbstractSimplicialComplex ι) (R : Type v) [CommRing R] (p : ℕ) :
    AddCommGroup (K.ReducedFiniteOrientedCohomology R p) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance instModuleReducedFiniteOrientedCohomology {ι : Type u}
    (K : AbstractSimplicialComplex ι) (R : Type v) [CommRing R] (p : ℕ) :
    Module R (K.ReducedFiniteOrientedCohomology R p) :=
  Submodule.Quotient.module _

/-- Covariant pushforward of finitely supported oriented chains along an injective simplicial
map. -/
noncomputable def FiniteOrientedChain.pushforward {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces)
    (R : Type v) [Ring R] (p : ℕ) :
    K₁.FiniteOrientedChain R p →ₗ[R] K₂.FiniteOrientedChain R p where
  toFun c :=
    { toFun := (LocallyFiniteChain.pushforward hf hMap R p
        (FiniteOrientedChain.toLocallyFinite K₁ R p c)).toFun
      map_opposite' := (LocallyFiniteChain.pushforward hf hMap R p
        (FiniteOrientedChain.toLocallyFinite K₁ R p c)).map_opposite'
      finite_support' := by
        classical
        refine (c.finite_support.image (OrientedSimplex.mapInjective hf hMap)).subset fun τ hτ ↦ ?_
        rw [Function.mem_support] at hτ
        by_contra hnot
        have h0 : LocallyFiniteChain.pushforward hf hMap R p
            (FiniteOrientedChain.toLocallyFinite K₁ R p c) τ = 0 := by
          by_cases hex : ∃ σ : K₁.OrientedSimplex p,
              OrientedSimplex.mapInjective hf hMap σ = τ
          · obtain ⟨σ, rfl⟩ := hex
            rw [LocallyFiniteChain.pushforward_apply_mapInjective]
            by_contra hc0
            exact hnot ⟨σ, hc0, rfl⟩
          · exact LocallyFiniteChain.pushforward_apply_of_not_exists hf hMap _ τ hex
        exact hτ h0 }
  map_add' c₁ c₂ := by
    ext τ
    change (LocallyFiniteChain.pushforward hf hMap R p
        (FiniteOrientedChain.toLocallyFinite K₁ R p (c₁ + c₂))) τ =
      (LocallyFiniteChain.pushforward hf hMap R p
        (FiniteOrientedChain.toLocallyFinite K₁ R p c₁)) τ +
      (LocallyFiniteChain.pushforward hf hMap R p
        (FiniteOrientedChain.toLocallyFinite K₁ R p c₂)) τ
    rw [map_add, map_add, LocallyFiniteChain.add_apply]
  map_smul' r c := by
    ext τ
    change (LocallyFiniteChain.pushforward hf hMap R p
        (FiniteOrientedChain.toLocallyFinite K₁ R p (r • c))) τ =
      r * (LocallyFiniteChain.pushforward hf hMap R p
        (FiniteOrientedChain.toLocallyFinite K₁ R p c)) τ
    rw [map_smul, map_smul, LocallyFiniteChain.smul_apply]

theorem toLocallyFinite_pushforward {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces)
    (R : Type v) [Ring R] (p : ℕ) (c : K₁.FiniteOrientedChain R p) :
    FiniteOrientedChain.toLocallyFinite K₂ R p
        (FiniteOrientedChain.pushforward hf hMap R p c) =
      LocallyFiniteChain.pushforward hf hMap R p
        (FiniteOrientedChain.toLocallyFinite K₁ R p c) :=
  LocallyFiniteChain.ext fun _ ↦ rfl

theorem toLocallyFinite_injective {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (p : ℕ) :
    Function.Injective (FiniteOrientedChain.toLocallyFinite K R p) := fun _ _ h ↦
  FiniteOrientedChain.ext fun σ ↦ congrArg (fun z : K.LocallyFiniteChain R p ↦ z σ) h

/-- `FiniteOrientedChain.pushforward` commutes with `finiteOrientedBoundary` on locally finite
complexes. -/
theorem finiteOrientedBoundary_pushforward {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces)
    (hK₁ : K₁.IsLocallyFinite) (hK₂ : K₂.IsLocallyFinite)
    (R : Type v) [Ring R] (p : ℕ) (c : K₁.FiniteOrientedChain R (p + 1)) :
    K₂.finiteOrientedBoundary R p (FiniteOrientedChain.pushforward hf hMap R (p + 1) c) =
      FiniteOrientedChain.pushforward hf hMap R p (K₁.finiteOrientedBoundary R p c) := by
  apply toLocallyFinite_injective K₂ R p
  rw [toLocallyFinite_finiteOrientedBoundary hK₂, toLocallyFinite_pushforward,
    locallyFiniteBoundary_pushforward hf hMap hK₁ hK₂ R p,
    ← toLocallyFinite_finiteOrientedBoundary hK₁, ← toLocallyFinite_pushforward]

/-- `FiniteOrientedChain.pushforward` preserves `finiteOrientedAugmentation`. -/
theorem finiteOrientedAugmentation_pushforward {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces)
    (R : Type v) [Ring R] (c : K₁.FiniteOrientedChain R 0) :
    K₂.finiteOrientedAugmentation R (FiniteOrientedChain.pushforward hf hMap R 0 c) =
      K₁.finiteOrientedAugmentation R c := by
  classical
  let c' := FiniteOrientedChain.pushforward hf hMap R 0 c
  change ∑ τ ∈ c'.finite_support.toFinset, c' τ = ∑ σ ∈ c.finite_support.toFinset, c σ
  symm
  refine Finset.sum_bij (fun σ _ ↦ OrientedSimplex.mapInjective hf hMap σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [Set.Finite.mem_toFinset, Function.mem_support] at hσ ⊢
    have heq : c' (OrientedSimplex.mapInjective hf hMap σ) = c σ :=
      LocallyFiniteChain.pushforward_apply_mapInjective hf hMap
        (FiniteOrientedChain.toLocallyFinite K₁ R 0 c) σ
    rw [heq]
    exact hσ
  · intro σ₁ _ σ₂ _ h
    have hface : Finset.map ⟨f, hf⟩ σ₁.face.1.1 = Finset.map ⟨f, hf⟩ σ₂.face.1.1 := by
      rw [← mapInjective_face_val hf hMap σ₁, ← mapInjective_face_val hf hMap σ₂, h]
    have hf1 : σ₁.face = σ₂.face := Subtype.ext (Subtype.ext (by
      ext x; simpa using Finset.ext_iff.mp hface (f x)))
    exact orientedSimplex_zero_eq_of_face hf1
  · intro τ hτ
    rw [Set.Finite.mem_toFinset, Function.mem_support] at hτ
    by_cases hex : ∃ σ : K₁.OrientedSimplex 0, OrientedSimplex.mapInjective hf hMap σ = τ
    · obtain ⟨σ, rfl⟩ := hex
      refine ⟨σ, c.finite_support.mem_toFinset.mpr ?_, rfl⟩
      intro h0
      apply hτ
      have heq : c' (OrientedSimplex.mapInjective hf hMap σ) = c σ :=
        LocallyFiniteChain.pushforward_apply_mapInjective hf hMap
          (FiniteOrientedChain.toLocallyFinite K₁ R 0 c) σ
      rw [heq]
      exact h0
    · exfalso
      exact hτ (LocallyFiniteChain.pushforward_apply_of_not_exists hf hMap _ τ hex)
  · intro σ _
    symm
    exact LocallyFiniteChain.pushforward_apply_mapInjective hf hMap
      (FiniteOrientedChain.toLocallyFinite K₁ R 0 c) σ

private theorem sameContiguityClass_comp_right {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {M : PreAbstractSimplicialComplex γ}
    {f g : PreAbstractSimplicialComplex.SimplicialMap L M}
    (h : PreAbstractSimplicialComplex.SameContiguityClass f g)
    (φ : PreAbstractSimplicialComplex.SimplicialMap K L) :
    PreAbstractSimplicialComplex.SameContiguityClass (f.comp φ) (g.comp φ) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    refine ih.tail fun σ hσ ↦ ?_
    have hφ : φ.toFun = ⇑φ := rfl
    simpa only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Finset.image_image, hφ] using
      hbc (φ.map_face' hσ)

private theorem orderedChain_diff_mem_range_of_sameContiguityClass
    {α β : Type u} [LinearOrder α] [LinearOrder β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (R : Type v) [Ring R]
    {f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : PreAbstractSimplicialComplex.SameContiguityClass f g) :
    (∀ z : TauCeti.OrderedSimplicialChain K R 0,
      TauCeti.OrderedSimplicialChain.map R g 0 z -
        TauCeti.OrderedSimplicialChain.map R f 0 z ∈
          LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := L) R 0)) ∧
    (∀ (m : ℕ) (z : TauCeti.OrderedSimplicialChain K R (m + 1)),
      TauCeti.OrderedSimplicialChain.boundary R m z = 0 →
      TauCeti.OrderedSimplicialChain.map R g (m + 1) z -
        TauCeti.OrderedSimplicialChain.map R f (m + 1) z ∈
          LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := L) R (m + 1))) := by
  induction hfg with
  | refl =>
    exact ⟨fun z ↦ by rw [sub_self]; exact Submodule.zero_mem _,
      fun _ z _ ↦ by rw [sub_self]; exact Submodule.zero_mem _⟩
  | @tail b c _ hbc ih =>
    refine ⟨fun z ↦ ?_, fun m z hz ↦ ?_⟩
    · have h1 := ih.1 z
      have h2 : TauCeti.OrderedSimplicialChain.map R c 0 z -
          TauCeti.OrderedSimplicialChain.map R b 0 z ∈
            LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := L) R 0) :=
        ⟨prism R b c 0 z,
          LinearMap.congr_fun (boundary_comp_prism_zero (R := R) hbc) z⟩
      have heq : TauCeti.OrderedSimplicialChain.map R c 0 z -
          TauCeti.OrderedSimplicialChain.map R f 0 z =
        (TauCeti.OrderedSimplicialChain.map R c 0 z -
          TauCeti.OrderedSimplicialChain.map R b 0 z) +
        (TauCeti.OrderedSimplicialChain.map R b 0 z -
          TauCeti.OrderedSimplicialChain.map R f 0 z) := by abel
      rw [heq]
      exact Submodule.add_mem _ h2 h1
    · have h1 := ih.2 m z hz
      have h2 : TauCeti.OrderedSimplicialChain.map R c (m + 1) z -
          TauCeti.OrderedSimplicialChain.map R b (m + 1) z ∈
            LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := L) R (m + 1)) := by
        refine ⟨prism R b c (m + 1) z, ?_⟩
        have hid := LinearMap.congr_fun
          (boundary_comp_prism_add_prism_comp_boundary (R := R) hbc m) z
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, hz,
          map_zero, add_zero] at hid
        exact hid
      have heq : TauCeti.OrderedSimplicialChain.map R c (m + 1) z -
          TauCeti.OrderedSimplicialChain.map R f (m + 1) z =
        (TauCeti.OrderedSimplicialChain.map R c (m + 1) z -
          TauCeti.OrderedSimplicialChain.map R b (m + 1) z) +
        (TauCeti.OrderedSimplicialChain.map R b (m + 1) z -
          TauCeti.OrderedSimplicialChain.map R f (m + 1) z) := by abel
      rw [heq]
      exact Submodule.add_mem _ h2 h1

end ReducedChainsAndOrderedBridge

end AbstractSimplicialComplex

namespace Group

open AbstractSimplicialComplex

universe u v

/-! ### 1. Rips Complex, Ball/Exterior Subcomplexes, and Simplicial Acyclicity -/

section RipsComplexAndAcyclicity

variable {G : Type u} [Group G] {S : Set G}

/-- Positivity `0 < t` from the Gromov hyperbolicity Rips scale bound `4δ + 4 < t`. -/
theorem pos_of_hyperbolic_scale (hS : Group.IsFiniteSymmGenSet S) {δ t : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) : 0 < t := by
  let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
  linarith [(Metric.isGromovHyperbolicWith_iff.mp hδ).1]

/-- The **Rips complex** `P_t(G, S)` of `(G, d_S)` at scale `t > 0`, whose simplices are nonempty
finite subsets `σ ⊆ G` with `d_S(x, y) < t` for all `x, y ∈ σ`. -/
noncomputable def ripsComplex (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t) :
    AbstractSimplicialComplex G :=
  @AbstractSimplicialComplex.vietorisRipsComplex G hS.wordMetricSpace.toPseudoMetricSpace t ht

/-- Membership in `ripsComplex hS t ht` iff nonempty and pairwise `cayleyWordDist S x y < t`. -/
theorem mem_ripsComplex_iff (hS : Group.IsFiniteSymmGenSet S) {t : ℝ} {ht : 0 < t}
    {σ : Finset G} :
    σ ∈ ripsComplex hS t ht ↔
      σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, (cayleyWordDist S x y : ℝ) < t := by
  change σ ∈ @vietorisRipsComplex G hS.wordMetricSpace.toPseudoMetricSpace t ht ↔ _
  rw [@mem_vietorisRipsComplex_iff G hS.wordMetricSpace.toPseudoMetricSpace t ht σ]
  simp only [hS.wordMetricSpace_dist]

/-- `ripsComplex hS t ht` is locally finite because word-metric balls are finite. -/
theorem isLocallyFinite_ripsComplex (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t) :
    (ripsComplex hS t ht).IsLocallyFinite := by
  intro v
  have hball : (@Metric.closedBall G hS.wordMetricSpace.toPseudoMetricSpace v t).Finite :=
    hS.finite_closedBall_wordMetricSpace v t
  classical
  refine (hball.toFinset.powerset.finite_toSet).subset fun σ hσ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro x hx
  rw [Set.Finite.mem_toFinset]
  change @dist G hS.wordMetricSpace.toDist x v ≤ t
  rw [hS.wordMetricSpace_dist]
  exact ((mem_ripsComplex_iff hS).mp hσ.1 |>.2 x hx v hσ.2).le

/-- Left translation by `g ∈ G` preserves simplices of `ripsComplex hS t ht`. -/
theorem ripsComplex_smul_mem (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t) (g : G) :
    ∀ σ ∈ (ripsComplex hS t ht).faces,
      Finset.map ⟨(g • ·), MulAction.injective g⟩ σ ∈ (ripsComplex hS t ht).faces := by
  intro σ hσ
  change σ ∈ ripsComplex hS t ht at hσ
  change _ ∈ ripsComplex hS t ht
  rw [mem_ripsComplex_iff] at hσ
  refine (mem_ripsComplex_iff hS).mpr ⟨hσ.1.map, fun x hx y hy ↦ ?_⟩
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
  change (cayleyWordDist S (g * x₀) (g * y₀) : ℝ) < t
  rw [cayleyWordDist_mul_left]
  exact hσ.2 x₀ hx₀ y₀ hy₀

/-- Induced Rips complex on the open word-metric ball `{g ∈ G | d_S(1, g) < n}`. -/
noncomputable def ripsOpenBallSubcomplex (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t)
    (n : ℕ) : AbstractSimplicialComplex { g : G // cayleyWordLength S g < n } :=
  let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
  vietorisRipsComplex { g : G // cayleyWordLength S g < n } t ht

/-- Induced Rips complex on the closed word-metric ball `{g ∈ G | d_S(1, g) ≤ n}`. -/
noncomputable def ripsClosedBallSubcomplex (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t)
    (n : ℕ) : AbstractSimplicialComplex { g : G // cayleyWordLength S g ≤ n } :=
  let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
  vietorisRipsComplex { g : G // cayleyWordLength S g ≤ n } t ht

/-- Induced Rips complex on the word-metric sphere `{g ∈ G | d_S(1, g) = n}`. -/
noncomputable def ripsSphereSubcomplex (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t)
    (n : ℕ) : AbstractSimplicialComplex { g : G // cayleyWordLength S g = n } :=
  let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
  vietorisRipsComplex { g : G // cayleyWordLength S g = n } t ht

/-- Exterior Rips complex `P_t(G_{> n})` modeling `P_t(G) \ B̄(n)` on `{g ∈ G | n < d_S(1, g)}`. -/
noncomputable def ripsExteriorComplex (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t)
    (n : ℕ) : AbstractSimplicialComplex { g : G // n < cayleyWordLength S g } :=
  let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
  vietorisRipsComplex { g : G // n < cayleyWordLength S g } t ht

@[simp]
theorem mem_ripsExteriorComplex_iff (hS : Group.IsFiniteSymmGenSet S) {t : ℝ} {ht : 0 < t}
    {n : ℕ} {σ : Finset { g : G // n < cayleyWordLength S g }} :
    σ ∈ ripsExteriorComplex hS t ht n ↔
      σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, (cayleyWordDist S x.1 y.1 : ℝ) < t := by
  let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
  change σ ∈ vietorisRipsComplex { g : G // n < cayleyWordLength S g } t ht ↔ _
  rw [mem_vietorisRipsComplex_iff]
  simp only [Subtype.dist_eq, hS.wordMetricSpace_dist]

/-- Every `ripsExteriorComplex hS t ht n` is locally finite. -/
theorem isLocallyFinite_ripsExteriorComplex (hS : Group.IsFiniteSymmGenSet S)
    (t : ℝ) (ht : 0 < t) (n : ℕ) :
    (ripsExteriorComplex hS t ht n).IsLocallyFinite := by
  intro v
  have hball : (@Metric.closedBall G hS.wordMetricSpace.toPseudoMetricSpace v.1 t).Finite :=
    hS.finite_closedBall_wordMetricSpace v.1 t
  have hpre : { u : { g : G // n < cayleyWordLength S g } |
      u.1 ∈ @Metric.closedBall G hS.wordMetricSpace.toPseudoMetricSpace v.1 t }.Finite :=
    hball.preimage Subtype.val_injective.injOn
  classical
  refine (hpre.toFinset.powerset.finite_toSet).subset fun σ hσ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro x hx
  rw [Set.Finite.mem_toFinset]
  change @dist G hS.wordMetricSpace.toDist x.1 v.1 ≤ t
  rw [hS.wordMetricSpace_dist]
  exact ((mem_ripsExteriorComplex_iff hS).mp hσ.1 |>.2 x hx v hσ.2).le

private noncomputable def ripsFinsetComplex (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t)
    (F : Finset G) : AbstractSimplicialComplex ↥F :=
  let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
  vietorisRipsComplex ↥F t ht

private noncomputable def ripsFinsetIncl (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t)
    (F : Finset G) [DecidableEq G] :
    PreAbstractSimplicialComplex.SimplicialMap
      (ripsFinsetComplex hS t ht F).toPreAbstractSimplicialComplex
      (ripsComplex hS t ht).toPreAbstractSimplicialComplex where
  toFun x := x.1
  map_face' σ hσ := by
    let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
    change Finset.image Subtype.val σ ∈ ripsComplex hS t ht
    rw [mem_ripsComplex_iff]
    change σ ∈ vietorisRipsComplex ↥F t ht at hσ
    rw [mem_vietorisRipsComplex_iff] at hσ
    refine ⟨hσ.1.image _, fun x hx y hy ↦ ?_⟩
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
    have hd := hσ.2 x₀ hx₀ y₀ hy₀
    simpa [Subtype.dist_eq, hS.wordMetricSpace_dist] using hd

private theorem ripsFinsetIncl_sameContiguityClass_const [DecidableEq G]
    (hS : Group.IsFiniteSymmGenSet S) {δ t : ℝ} (ht : 0 < t)
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t)
    (M : ℕ) (F : Finset G) :
    (1 : G) ∈ F → (∀ v ∈ F, cayleyWordLength S v ≤ M) →
      PreAbstractSimplicialComplex.SameContiguityClass
        (ripsFinsetIncl hS t ht F)
        (PreAbstractSimplicialComplex.SimplicialMap.const
          (ripsFinsetComplex hS t ht F).toPreAbstractSimplicialComplex
          (ripsComplex hS t ht).toPreAbstractSimplicialComplex (1 : G)
          ((ripsComplex hS t ht).singleton_mem 1)) := by
  let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
  have hδ0 : 0 ≤ δ := (Metric.isGromovHyperbolicWith_iff.mp hδ).1
  have h4pt := (Metric.isGromovHyperbolicWith_iff_four_point.mp hδ).2
  let k : ℕ := ⌊2 * δ⌋₊ + 1
  have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_gt_2δ : 2 * δ < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one (2 * δ)
  have hk_le_2δ1 : (k : ℝ) ≤ 2 * δ + 1 := by
    dsimp only [k]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 2 * δ)]
  revert F
  induction M using Nat.strong_induction_on with
  | ind M ihM =>
    suffices hcard : ∀ (c : ℕ) (F : Finset G), (1 : G) ∈ F →
        (∀ v ∈ F, cayleyWordLength S v ≤ M) →
        (F.filter (fun v ↦ cayleyWordLength S v = M)).card = c →
        PreAbstractSimplicialComplex.SameContiguityClass
          (ripsFinsetIncl hS t ht F)
          (PreAbstractSimplicialComplex.SimplicialMap.const
            (ripsFinsetComplex hS t ht F).toPreAbstractSimplicialComplex
            (ripsComplex hS t ht).toPreAbstractSimplicialComplex (1 : G)
            ((ripsComplex hS t ht).singleton_mem 1)) by
      intro F h1F hMF
      exact hcard _ F h1F hMF rfl
    intro c
    induction c with
    | zero =>
      intro F h1F hMF hcard0
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · refine Relation.ReflTransGen.single fun σ hσ ↦ ?_
        have hσ' := (ripsFinsetIncl hS t ht F).map_face' hσ
        change _ ∈ ripsComplex hS t ht at hσ' ⊢
        rw [mem_ripsComplex_iff] at hσ' ⊢
        refine ⟨hσ'.1.mono Finset.subset_union_left, fun x hx y hy ↦ ?_⟩
        have hx1 : x = 1 := by
          rcases Finset.mem_union.mp hx with hx | hx
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
            exact (hS.cayleyWordLength_eq_zero_iff u.1).mp (Nat.le_zero.mp (hMF u.1 u.2))
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; rfl
        have hy1 : y = 1 := by
          rcases Finset.mem_union.mp hy with hy | hy
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
            exact (hS.cayleyWordLength_eq_zero_iff u.1).mp (Nat.le_zero.mp (hMF u.1 u.2))
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy; rfl
        rw [hx1, hy1, cayleyWordDist_self, Nat.cast_zero]; exact ht
      · have hltM : ∀ v ∈ F, cayleyWordLength S v ≤ M - 1 := fun v hv ↦ by
          have hne : cayleyWordLength S v ≠ M := fun heq ↦ by
            have hmem : v ∈ F.filter (fun u ↦ cayleyWordLength S u = M) :=
              Finset.mem_filter.mpr ⟨hv, heq⟩
            rw [Finset.card_eq_zero.mp hcard0] at hmem
            exact Finset.notMem_empty v hmem
          have hle := hMF v hv
          omega
        exact ihM (M - 1) (by omega) F h1F hltM
    | succ c' ihc =>
      intro F h1F hMF hcard
      by_cases hMk : M < k
      · refine Relation.ReflTransGen.single fun σ hσ ↦ ?_
        have hσ' := (ripsFinsetIncl hS t ht F).map_face' hσ
        change _ ∈ ripsComplex hS t ht at hσ' ⊢
        rw [mem_ripsComplex_iff] at hσ' ⊢
        refine ⟨hσ'.1.mono Finset.subset_union_left, fun x hx y hy ↦ ?_⟩
        rcases Finset.mem_union.mp hx with hx | hx <;>
          rcases Finset.mem_union.mp hy with hy | hy
        · exact hσ'.2 x hx y hy
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy
          change (cayleyWordDist S u.1 1 : ℝ) < t
          rw [hS.cayleyWordDist_comm, cayleyWordDist_one_left]
          have hu : (cayleyWordLength S u.1 : ℝ) < (k : ℝ) := by
            exact_mod_cast Nat.lt_of_le_of_lt (hMF u.1 u.2) hMk
          linarith
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
          change (cayleyWordDist S 1 u.1 : ℝ) < t
          rw [cayleyWordDist_one_left]
          have hu : (cayleyWordLength S u.1 : ℝ) < (k : ℝ) := by
            exact_mod_cast Nat.lt_of_le_of_lt (hMF u.1 u.2) hMk
          linarith
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy
          change (cayleyWordDist S 1 1 : ℝ) < t
          rw [cayleyWordDist_self, Nat.cast_zero]; exact ht
      · push Not at hMk
        have hpos_filt : (F.filter (fun v ↦ cayleyWordLength S v = M)).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨v₀, hv₀_mem⟩ := hpos_filt
        have hv₀F : v₀ ∈ F := (Finset.mem_filter.mp hv₀_mem).1
        have hv₀M : cayleyWordLength S v₀ = M := (Finset.mem_filter.mp hv₀_mem).2
        have hv₀_ne_1 : v₀ ≠ 1 := fun h1 ↦ by
          rw [h1, cayleyWordLength_one] at hv₀M; omega
        let _ : MetricSpace G := hS.wordMetricSpace
        obtain ⟨N, γ, hγ0, hγN, hγ⟩ := hS.isRoughlyGeodesicWith_zero.2 (1 : G) v₀
        have hdist_eq : ∀ i j : ℕ, i ≤ j → j ≤ N →
            (cayleyWordDist S (γ i) (γ j) : ℝ) = (j : ℝ) - (i : ℝ) := by
          intro i j hij hjN
          have habs := hγ hij hjN
          rw [hS.wordMetricSpace_dist] at habs
          linarith [abs_nonneg ((j : ℝ) - (i : ℝ) - (cayleyWordDist S (γ i) (γ j) : ℝ)),
            abs_le.mp habs]
        have hNM : N = M := by
          have h0N := hdist_eq 0 N (Nat.zero_le N) le_rfl
          rw [hγ0, hγN, cayleyWordDist_one_left, hv₀M, Nat.cast_zero, sub_zero] at h0N
          exact_mod_cast h0N.symm
        let w₀ : G := γ (M - k)
        have hw₀_len : cayleyWordLength S w₀ = M - k := by
          have h1 := hdist_eq 0 (M - k) (Nat.zero_le _) (by omega)
          rw [hγ0, cayleyWordDist_one_left, Nat.cast_zero, sub_zero] at h1
          exact_mod_cast h1
        have hw₀_v₀ : (cayleyWordDist S w₀ v₀ : ℝ) = (k : ℝ) := by
          have h2 := hdist_eq (M - k) N (by omega) le_rfl
          rw [hγN, hNM] at h2
          have hcast : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hMk
          linarith
        have hdom : ∀ u ∈ F, (cayleyWordDist S u v₀ : ℝ) < t →
            (cayleyWordDist S u w₀ : ℝ) < t := by
          intro u huF huv₀
          have h4 := h4pt u w₀ 1 v₀
          simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left] at h4
          rw [hS.cayleyWordDist_comm u 1, hS.cayleyWordDist_comm w₀ 1,
            cayleyWordDist_one_left, cayleyWordDist_one_left, hv₀M, hw₀_len, hw₀_v₀] at h4
          have huM : (cayleyWordLength S u : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMF u huF
          have hcast : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hMk
          rw [hcast] at h4
          by_cases hmx : (cayleyWordLength S u : ℝ) + (k : ℝ) ≤
              (cayleyWordDist S u v₀ : ℝ) + ((M : ℝ) - (k : ℝ))
          · rw [max_eq_right hmx] at h4; linarith
          · push Not at hmx; rw [max_eq_left hmx.le] at h4; linarith
        let F' : Finset G := insert w₀ (F.erase v₀)
        have h1F' : (1 : G) ∈ F' :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hv₀_ne_1.symm, h1F⟩)
        have hMF' : ∀ v ∈ F', cayleyWordLength S v ≤ M := fun v hv ↦ by
          rcases Finset.mem_insert.mp hv with rfl | hv
          · omega
          · exact hMF v (Finset.mem_of_mem_erase hv)
        have hfilt_eq : F'.filter (fun v ↦ cayleyWordLength S v = M) =
            (F.filter (fun v ↦ cayleyWordLength S v = M)).erase v₀ := by
          ext v
          simp only [F', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hne, hvF⟩, hvM⟩
            · omega
            · exact ⟨hne, hvF, hvM⟩
          · rintro ⟨hne, hvF, hvM⟩
            exact ⟨Or.inr ⟨hne, hvF⟩, hvM⟩
        have hcard' : (F'.filter (fun v ↦ cayleyWordLength S v = M)).card = c' := by
          rw [hfilt_eq, Finset.card_erase_of_mem hv₀_mem, hcard]; rfl
        let φFun : ↥F → ↥F' := fun x ↦
          if hx : x.1 = v₀ then ⟨w₀, Finset.mem_insert_self w₀ _⟩
          else ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx, x.2⟩)⟩
        let φ : PreAbstractSimplicialComplex.SimplicialMap
            (ripsFinsetComplex hS t ht F).toPreAbstractSimplicialComplex
            (ripsFinsetComplex hS t ht F').toPreAbstractSimplicialComplex :=
          { toFun := φFun
            map_face' := fun σ hσ ↦ by
              change σ.image φFun ∈ vietorisRipsComplex ↥F' t ht
              rw [mem_vietorisRipsComplex_iff]
              change σ ∈ vietorisRipsComplex ↥F t ht at hσ
              rw [mem_vietorisRipsComplex_iff] at hσ
              refine ⟨hσ.1.image _, fun a ha b hb ↦ ?_⟩
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
              simp only [Subtype.dist_eq, hS.wordMetricSpace_dist, φFun]
              by_cases hxv : x.1 = v₀ <;> by_cases hyv : y.1 = v₀
              · simp [hxv, hyv, cayleyWordDist_self, ht]
              · rw [dite_eq_left hxv, dite_eq_right hyv, hS.cayleyWordDist_comm]
                apply hdom y.1 y.2
                have hd := hσ.2 y hy x hx
                rw [Subtype.dist_eq, hS.wordMetricSpace_dist, hxv] at hd
                exact hd
              · rw [dite_eq_right hxv, dite_eq_left hyv]
                apply hdom x.1 x.2
                have hd := hσ.2 x hx y hy
                rw [Subtype.dist_eq, hS.wordMetricSpace_dist, hyv] at hd
                exact hd
              · rw [dite_eq_right hxv, dite_eq_right hyv]
                have hd := hσ.2 x hx y hy
                simpa [Subtype.dist_eq, hS.wordMetricSpace_dist] using hd }
        have hstep : PreAbstractSimplicialComplex.AreContiguous
            (ripsFinsetIncl hS t ht F) ((ripsFinsetIncl hS t ht F').comp φ) := by
          intro σ hσ
          have hσF := (ripsFinsetIncl hS t ht F).map_face' hσ
          have hσF' := ((ripsFinsetIncl hS t ht F').comp φ).map_face' hσ
          change _ ∈ ripsComplex hS t ht at hσF hσF' ⊢
          rw [mem_ripsComplex_iff] at hσF hσF' ⊢
          refine ⟨hσF.1.mono Finset.subset_union_left, fun a ha b hb ↦ ?_⟩
          rcases Finset.mem_union.mp ha with ha | ha <;>
            rcases Finset.mem_union.mp hb with hb | hb
          · exact hσF.2 a ha b hb
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
            simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
              ripsFinsetIncl, PreAbstractSimplicialComplex.SimplicialMap.coe_mk]
            change (cayleyWordDist S x.1 (φFun y).1 : ℝ) < t
            dsimp only [φFun]
            by_cases hyv : y.1 = v₀
            · rw [dite_eq_left hyv]
              apply hdom x.1 x.2
              have hd := hσF.2 x.1 (Finset.mem_image_of_mem _ hx)
                y.1 (Finset.mem_image_of_mem _ hy)
              rwa [hyv] at hd
            · rw [dite_eq_right hyv]
              exact hσF.2 x.1 (Finset.mem_image_of_mem _ hx)
                y.1 (Finset.mem_image_of_mem _ hy)
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
            simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
              ripsFinsetIncl, PreAbstractSimplicialComplex.SimplicialMap.coe_mk]
            change (cayleyWordDist S (φFun x).1 y.1 : ℝ) < t
            rw [hS.cayleyWordDist_comm]
            dsimp only [φFun]
            by_cases hxv : x.1 = v₀
            · rw [dite_eq_left hxv]
              apply hdom y.1 y.2
              have hd := hσF.2 y.1 (Finset.mem_image_of_mem _ hy)
                x.1 (Finset.mem_image_of_mem _ hx)
              rwa [hxv] at hd
            · rw [dite_eq_right hxv]
              exact hσF.2 y.1 (Finset.mem_image_of_mem _ hy)
                x.1 (Finset.mem_image_of_mem _ hx)
          · exact hσF'.2 a ha b hb
        have hih := sameContiguityClass_comp_right (ihc F' h1F' hMF' hcard') φ
        have hconst_eq : (PreAbstractSimplicialComplex.SimplicialMap.const
            (ripsFinsetComplex hS t ht F').toPreAbstractSimplicialComplex
            (ripsComplex hS t ht).toPreAbstractSimplicialComplex (1 : G)
            ((ripsComplex hS t ht).singleton_mem 1)).comp φ =
          PreAbstractSimplicialComplex.SimplicialMap.const
            (ripsFinsetComplex hS t ht F).toPreAbstractSimplicialComplex
            (ripsComplex hS t ht).toPreAbstractSimplicialComplex (1 : G)
            ((ripsComplex hS t ht).singleton_mem 1) :=
          DFunLike.ext _ _ fun _ ↦ by
            simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
              PreAbstractSimplicialComplex.SimplicialMap.const_apply]
        rw [hconst_eq] at hih
        exact (Relation.ReflTransGen.single hstep).trans hih

/-- Every reduced finite oriented `p`-cycle in `ripsComplex hS t ht` at scale `t > 4δ + 4` bounds a
finite `(p + 1)`-chain. -/
theorem exists_ripsComplex_boundary_of_reducedCycle
    (hS : Group.IsFiniteSymmGenSet S) {δ t : ℝ} {ht : 0 < t}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (R : Type v) [Ring R] (p : ℕ)
    (z : (ripsComplex hS t ht).FiniteOrientedChain R p)
    (hz : z ∈ (ripsComplex hS t ht).reducedFiniteOrientedCycles R p) :
    ∃ b : (ripsComplex hS t ht).FiniteOrientedChain R (p + 1),
      (ripsComplex hS t ht).finiteOrientedBoundary R p b = z := by
  classical
  let _ : PseudoMetricSpace G := hS.wordMetricSpace.toPseudoMetricSpace
  let loG : LinearOrder G := PreAbstractSimplicialComplex.wellOrderLinearOrder G
  let K := ripsComplex hS t ht
  let zOrd := finiteOrientedChainEquivOrdered K R p z
  let F : Finset G := insert (1 : G) (zOrd.support.biUnion fun c ↦ c.1.1)
  have h1F : (1 : G) ∈ F := Finset.mem_insert_self 1 _
  let loF : LinearOrder ↥F := Subtype.instLinearOrder _
  let KF := ripsFinsetComplex hS t ht F
  let liftCell : ∀ c ∈ zOrd.support, KF.RealizationCell p := fun c hc ↦
    ⟨⟨c.1.1.attach.map ⟨fun x ↦ (⟨x.1, Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨c, hc, x.2⟩)⟩ : ↥F),
        by intro a b h; dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩, by
      have hcK := c.1.2
      rw [mem_ripsComplex_iff] at hcK
      change _ ∈ vietorisRipsComplex ↥F t ht
      rw [mem_vietorisRipsComplex_iff]
      refine ⟨hcK.1.attach.map, fun x hx y hy ↦ ?_⟩
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y₀, _, rfl⟩ := Finset.mem_map.mp hy
      rw [Subtype.dist_eq, hS.wordMetricSpace_dist]
      exact hcK.2 x₀.1 x₀.2 y₀.1 y₀.2⟩,
      by simp [c.2]⟩
  let zF : TauCeti.OrderedSimplicialChain KF R p :=
    ∑ c ∈ zOrd.support.attach, Finsupp.single (liftCell c.1 c.2) (zOrd c.1)
  have hmap_lift : ∀ c (hc : c ∈ zOrd.support),
      TauCeti.OrderedSimplicialChain.map R (ripsFinsetIncl hS t ht F) p
        (Finsupp.single (liftCell c hc) (zOrd c)) = Finsupp.single c (zOrd c) := by
    intro c hc
    have hsm : StrictMonoOn (ripsFinsetIncl hS t ht F) (↑(liftCell c hc).1.1 : Set ↥F) :=
      fun _ _ _ _ hlt ↦ hlt
    rw [TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn
      (R := R) (f := ripsFinsetIncl hS t ht F) (liftCell c hc) hsm (zOrd c)]
    congr 1
    refine RealizationCell.ext ?_
    rw [RealizationCell.map_face,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
    ext g
    simp only [liftCell, ripsFinsetIncl, Finset.mem_image, Finset.mem_map,
      Finset.mem_attach, true_and, PreAbstractSimplicialComplex.SimplicialMap.coe_mk]
    refine ⟨?_, fun hg ↦ ⟨⟨g, Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨c, hc, hg⟩)⟩, ⟨⟨g, hg⟩, rfl⟩, rfl⟩⟩
    rintro ⟨y, ⟨x, hx⟩, rfl⟩
    have hxy : x.1 = y.1 := congrArg Subtype.val hx
    exact hxy ▸ x.2
  have hmap_zF : TauCeti.OrderedSimplicialChain.map R (ripsFinsetIncl hS t ht F) p zF = zOrd := by
    dsimp only [zF]
    rw [map_sum]
    conv_rhs => rw [← Finsupp.sum_single zOrd]
    rw [Finsupp.sum, ← Finset.sum_attach zOrd.support]
    exact Finset.sum_congr rfl fun c _ ↦ hmap_lift c.1 c.2
  let M := F.sup (cayleyWordLength S)
  have hcont := ripsFinsetIncl_sameContiguityClass_const hS ht hδ ht_scale M F h1F
    (fun v hv ↦ Finset.le_sup hv)
  let cMap := PreAbstractSimplicialComplex.SimplicialMap.const
    KF.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex (1 : G) (K.singleton_mem 1)
  have hdiff := orderedChain_diff_mem_range_of_sameContiguityClass R hcont
  cases p with
  | zero =>
    have haug0 : Finsupp.linearCombination R (fun _ ↦ (1 : R)) zOrd = 0 := by
      rw [← finiteOrientedAugmentation_eq_ordered]
      exact hz
    have hconst_map : TauCeti.OrderedSimplicialChain.map R cMap 0 zF = 0 := by
      let v1Cell : K.RealizationCell 0 := ⟨⟨{1}, K.singleton_mem 1⟩, by simp⟩
      have hcell1 : ∀ d : KF.RealizationCell 0, ∀ r : R,
          TauCeti.OrderedSimplicialChain.map R cMap 0 (Finsupp.single d r) =
            Finsupp.single v1Cell r := by
        intro d r
        rw [TauCeti.OrderedSimplicialChain.map_single]
        have hve : cMap ∘ RealizationCell.vertexEmbedding d =
            RealizationCell.vertexEmbedding v1Cell := by
          funext i
          have hmem := RealizationCell.vertexEmbedding_mem v1Cell i
          exact (Finset.mem_singleton.mp hmem).symm
        rw [hve, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      have hzF_sum : TauCeti.OrderedSimplicialChain.map R cMap 0 zF =
          Finsupp.single v1Cell (∑ c ∈ zOrd.support, zOrd c) := by
        dsimp only [zF]
        rw [map_sum]
        simp_rw [hcell1]
        rw [Finset.sum_attach zOrd.support (fun c ↦ Finsupp.single v1Cell (zOrd c))]
        induction zOrd.support using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Finsupp.single_add]
      have hsum0 : ∑ c ∈ zOrd.support, zOrd c = 0 := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using haug0
      rw [hzF_sum, hsum0, Finsupp.single_zero]
    obtain ⟨bOrd, hbOrd⟩ := hdiff.1 zF
    rw [hmap_zF, hconst_map, zero_sub] at hbOrd
    refine ⟨(finiteOrientedChainEquivOrdered K R 1).symm (-bOrd), ?_⟩
    apply (finiteOrientedChainEquivOrdered K R 0).injective
    rw [finiteOrientedChainEquivOrdered_boundary, LinearEquiv.apply_symm_apply, map_neg, hbOrd,
      neg_neg]
  | succ m =>
    have hbd_zOrd : TauCeti.OrderedSimplicialChain.boundary R m zOrd = 0 := by
      have hz' : K.finiteOrientedBoundary R m z = 0 := hz
      rw [← finiteOrientedChainEquivOrdered_boundary, hz', map_zero]
    have hinj_map : Function.Injective
        (TauCeti.OrderedSimplicialChain.map R (ripsFinsetIncl hS t ht F) m) := by
      intro x y hxy
      ext d
      have hsm : ∀ e : KF.RealizationCell m,
          StrictMonoOn (ripsFinsetIncl hS t ht F) (↑e.1.1 : Set ↥F) := fun _ _ _ _ _ h ↦ h
      have happ : ∀ u : TauCeti.OrderedSimplicialChain KF R m,
          (TauCeti.OrderedSimplicialChain.map R (ripsFinsetIncl hS t ht F) m u)
            (d.map (ripsFinsetIncl hS t ht F) (hsm d).injOn) = u d := by
        intro u
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂]
        | single e r =>
          rw [TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn
            (R := R) (f := ripsFinsetIncl hS t ht F) e (hsm e) r,
            Finsupp.single_apply, Finsupp.single_apply]
          by_cases hed : d = e
          · subst hed; simp
          · have hne_map : d.map (ripsFinsetIncl hS t ht F) (hsm d).injOn ≠
                e.map (ripsFinsetIncl hS t ht F) (hsm e).injOn := fun h ↦
              hed (RealizationCell.ext (by
                have hv := congrArg (fun q : K.RealizationCell m ↦ q.1.1) h
                rw [RealizationCell.map_face, RealizationCell.map_face] at hv
                ext x
                simpa [ripsFinsetIncl] using Finset.ext_iff.mp hv x.1))
            rw [ite_eq_right (Ne.symm hne_map), ite_eq_right (Ne.symm hed)]
      rw [← happ x, ← happ y, hxy]
    have hbd_zF : TauCeti.OrderedSimplicialChain.boundary R m zF = 0 := by
      apply hinj_map
      rw [map_zero, ← LinearMap.comp_apply, ← TauCeti.OrderedSimplicialChain.boundary_comp_map,
        LinearMap.comp_apply, hmap_zF, hbd_zOrd]
    have hconst_map : TauCeti.OrderedSimplicialChain.map R cMap (m + 1) zF = 0 := by
      have h0 : ∀ e : KF.RealizationCell (m + 1), ∀ r : R,
          TauCeti.OrderedSimplicialChain.map R cMap (m + 1) (Finsupp.single e r) = 0 := by
        intro e r
        rw [TauCeti.OrderedSimplicialChain.map_single,
          TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective, smul_zero]
        intro hinj
        have h01 : (0 : Fin (m + 2)) = 1 := hinj rfl
        exact Fin.zero_ne_one h01
      dsimp only [zF]
      rw [map_sum]
      exact Finset.sum_eq_zero fun c _ ↦ h0 _ _
    obtain ⟨bOrd, hbOrd⟩ := hdiff.2 m zF hbd_zF
    rw [hmap_zF, hconst_map, zero_sub] at hbOrd
    refine ⟨(finiteOrientedChainEquivOrdered K R (m + 2)).symm (-bOrd), ?_⟩
    apply (finiteOrientedChainEquivOrdered K R (m + 1)).injective
    rw [finiteOrientedChainEquivOrdered_boundary, LinearEquiv.apply_symm_apply, map_neg, hbOrd,
      neg_neg]

/-- **Simplicial Rips Acyclicity Theorem**: if `(G, d_S)` is `δ`-hyperbolic and `t > 4δ + 4`, then
the reduced finite oriented simplicial homology `H̃_p(P_t(G, S); R)` vanishes in every degree
`p ≥ 0` over every ring `R`. -/
theorem subsingleton_reducedFiniteOrientedHomology_ripsComplex
    (hS : Group.IsFiniteSymmGenSet S) {δ t : ℝ} {ht : 0 < t}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (R : Type v) [Ring R] (p : ℕ) :
    Subsingleton ((ripsComplex hS t ht).ReducedFiniteOrientedHomology R p) := by
  refine ⟨fun x y ↦ ?_⟩
  refine Submodule.Quotient.induction_on _ x fun ⟨zx, hzx⟩ ↦ ?_
  refine Submodule.Quotient.induction_on _ y fun ⟨zy, hzy⟩ ↦ ?_
  rw [Submodule.Quotient.eq]
  obtain ⟨b, hb⟩ := exists_ripsComplex_boundary_of_reducedCycle hS hδ ht_scale R p (zx - zy)
    (Submodule.sub_mem _ hzx hzy)
  exact ⟨b, hb⟩

/-- In positive degrees `m + 1 ≥ 1`, unreduced `FiniteOrientedHomology` of `P_t(G, S)` vanishes
for `t > 4δ + 4`. -/
theorem subsingleton_finiteOrientedHomology_ripsComplex
    (hS : Group.IsFiniteSymmGenSet S) {δ t : ℝ} {ht : 0 < t}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (R : Type v) [Ring R] (m : ℕ) :
    Subsingleton ((ripsComplex hS t ht).FiniteOrientedHomology R (m + 1)) := by
  refine ⟨fun x y ↦ ?_⟩
  refine Submodule.Quotient.induction_on _ x fun ⟨zx, hzx⟩ ↦ ?_
  refine Submodule.Quotient.induction_on _ y fun ⟨zy, hzy⟩ ↦ ?_
  let K := ripsComplex hS t ht
  change (Submodule.Quotient.mk (⟨zx, hzx⟩ : K.finiteOrientedCycles R (m + 1)) : _ ⧸ _) =
    Submodule.Quotient.mk (⟨zy, hzy⟩ : K.finiteOrientedCycles R (m + 1))
  rw [Submodule.Quotient.eq]
  obtain ⟨b, hb⟩ := exists_ripsComplex_boundary_of_reducedCycle hS hδ ht_scale R (m + 1) (zx - zy)
    (Submodule.sub_mem _ hzx hzy)
  exact ⟨b, hb⟩

end RipsComplexAndAcyclicity

end Group
