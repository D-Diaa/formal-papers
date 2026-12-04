module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.Order.Chain

/-!
# Abstract Conversion and Bredon Quotient Lemma for Simplicial Complexes

This module converts finite geometric simplicial complexes `Geometry.SimplicialComplex ℝ E`
into `AbstractSimplicialComplex` and proves the **Bredon quotient lemma** (Bredon, Ch. III):
for a simplicial group action `H` on a finite simplicial complex `K` satisfying the Bredon
condition (if `v ∈ σ` and `h • v ∈ σ`, then `h • v = v`), the orbit space
`Quotient (MulAction.orbitRel H K.Realization)` is homeomorphic to the realization of the
orbit-quotient complex `sd(K) / H`, and for every `H`-invariant subcomplex `A ≤ K`, `sd(A) / H`
is a full subcomplex of `sd(K) / H`.

## Main definitions

* `PaperLib.Geometry.Orbifold.GeometricVertex`: vertex subtype `{v : E // {v} ∈ T.faces}`.
* `PaperLib.Geometry.Orbifold.toAbstractSimplicialComplex`: abstract simplicial complex of `T`.
* `PaperLib.Geometry.Orbifold.realizationHomeomorphSpace`: affine homeomorphism
  `|T_abs| ≃ₜ T.space`.
* `PaperLib.Geometry.Orbifold.IsFullSubcomplex`: full subcomplex predicate.
* `PaperLib.Geometry.Orbifold.bredonQuotientComplex`: the orbit-quotient complex `sd(K) / H`.
* `PaperLib.Geometry.Orbifold.bredonQuotientHomeomorph`: homeomorphism
  `Quotient (MulAction.orbitRel H K.Realization) ≃ₜ (sd(K) / H).Realization`.
* `PaperLib.Geometry.Orbifold.geometricBredonQuotientHomeomorph`: geometric version for
  `T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim))`.

## Main results

* `PaperLib.Geometry.Orbifold.barycentricSubdivisionRealizationHomeomorph_equivariant`:
  `H`-equivariance of `barycentricSubdivisionRealizationHomeomorph`.
* `PaperLib.Geometry.Orbifold.bredonQuotientRealizationMap_properties`: surjectivity,
  `H`-invariance, and orbit-separation of `q_real : sd(K).Realization → (sd(K) / H).Realization`.
* `PaperLib.Geometry.Orbifold.bredonQuotient_subdivisionSubcomplex_isFull`: `sd(A) / H` is a
  full subcomplex of `sd(K) / H` for every `H`-invariant subcomplex `A`.
* `PaperLib.Geometry.Orbifold.geometricBredonQuotient_card_le`: every face of `sd(T_abs) / H`
  has cardinality `≤ dim + 1`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter III.
-/

public section

namespace PaperLib.Geometry.Orbifold

open Set Finset

/-! ### 1. Abstract Simplicial Complex Conversion -/

section AbstractConversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vertex subtype `{v : E // {v} ∈ T.faces}` of a geometric simplicial complex `T`. -/
abbrev GeometricVertex (T : Geometry.SimplicialComplex ℝ E) : Type _ :=
  {v : E // ({v} : Finset E) ∈ T.faces}

/-- A finite geometric simplicial complex has finitely many vertices. -/
theorem finite_geometricVertex {T : Geometry.SimplicialComplex ℝ E} (hTfin : T.faces.Finite) :
    Finite (GeometricVertex T) :=
  (hTfin.preimage fun _ _ _ _ h => Finset.singleton_injective h).to_subtype

variable [DecidableEq E]

/-- Convert a geometric simplicial complex `T` into an `AbstractSimplicialComplex` on
`GeometricVertex T`. -/
def toAbstractSimplicialComplex (T : Geometry.SimplicialComplex ℝ E) :
    AbstractSimplicialComplex (GeometricVertex T) where
  faces := {σ : Finset (GeometricVertex T) | σ.image Subtype.val ∈ T.faces}
  isRelLowerSet_faces := fun {_} hσ =>
    ⟨Finset.image_nonempty.1 (T.isRelLowerSet_faces hσ).1, fun _ hτσ hτ =>
      T.down_closed hσ (Finset.image_subset_image hτσ) (hτ.image _)⟩
  singleton_mem v := by simpa [Finset.image_singleton] using v.2

@[simp]
theorem mem_toAbstractSimplicialComplex_iff (T : Geometry.SimplicialComplex ℝ E)
    {σ : Finset (GeometricVertex T)} :
    σ ∈ toAbstractSimplicialComplex T ↔ σ.image Subtype.val ∈ T.faces := Iff.rfl

private noncomputable def evalRealization (T : Geometry.SimplicialComplex ℝ E)
    (x : (toAbstractSimplicialComplex T).Realization) : E :=
  x.1.sum fun v r => r • v.1

private lemma evalRealization_mem_convexHull (T : Geometry.SimplicialComplex ℝ E)
    (x : (toAbstractSimplicialComplex T).Realization) :
    evalRealization T x ∈ convexHull ℝ ((x.1.support.image Subtype.val : Finset E) : Set E) := by
  classical
  obtain ⟨hnn, hsum, _⟩ := TauCeti.mem_standardGeometricComplex_space_iff.1 x.2
  refine Finset.mem_convexHull'.2
    ⟨fun u => if hu : ({u} : Finset E) ∈ T.faces then x.1 ⟨u, hu⟩ else 0,
      fun _ _ => by dsimp only; split_ifs; exacts [hnn _, le_rfl], ?_, ?_⟩
  · rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    exact (Finset.sum_congr rfl fun v _ => by simp [v.2]).trans hsum
  · rw [Finset.sum_image
      (f := fun u => (if hu : ({u} : Finset E) ∈ T.faces then x.1 ⟨u, hu⟩ else 0) • u)
      (fun _ _ _ _ h => Subtype.ext h)]
    exact Finset.sum_congr rfl fun v _ => by simp [v.2]

private lemma evalRealization_mem_space (T : Geometry.SimplicialComplex ℝ E)
    (x : (toAbstractSimplicialComplex T).Realization) :
    evalRealization T x ∈ T.space :=
  Geometry.SimplicialComplex.mem_space_iff.2 ⟨x.1.support.image Subtype.val,
    (mem_toAbstractSimplicialComplex_iff T).1
      (TauCeti.mem_standardGeometricComplex_space_iff.1 x.2).2.2,
    evalRealization_mem_convexHull T x⟩

private lemma continuous_evalRealization (T : Geometry.SimplicialComplex ℝ E) :
    Continuous (fun x : (toAbstractSimplicialComplex T).Realization =>
      (⟨evalRealization T x, evalRealization_mem_space T x⟩ : T.space)) := by
  refine Continuous.subtype_mk
    (AbstractSimplicialComplex.continuous_iff_faceInclusion.2 fun σ => ?_) _
  have hEq : (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 =>
      evalRealization T (AbstractSimplicialComplex.faceInclusion _ σ y)) =
      fun y => ∑ v ∈ σ.1, y.1 v • v.1 := funext fun y => by
    dsimp only [evalRealization]; rw [AbstractSimplicialComplex.faceInclusion_val]
    exact Finsupp.sum_of_support_subset y.1
      (AbstractSimplicialComplex.StandardSimplex.support_subset y)
      (fun v r => r • v.1) (fun _ _ => zero_smul ℝ _)
  rw [Function.comp_def, hEq]
  refine continuous_finsetSum σ.1 fun v _ => ?_
  have hcoe : Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 =>
      (y.1 : GeometricVertex T → ℝ)) := continuous_induced_dom
  exact ((continuous_apply v).comp hcoe).smul continuous_const

private lemma bijective_evalRealization (T : Geometry.SimplicialComplex ℝ E) :
    Function.Bijective (fun x : (toAbstractSimplicialComplex T).Realization =>
      (⟨evalRealization T x, evalRealization_mem_space T x⟩ : T.space)) := by
  classical
  constructor
  · intro x y hxy
    have heval : evalRealization T x = evalRealization T y := congrArg Subtype.val hxy
    obtain ⟨_, hxsum, hxsupp⟩ := TauCeti.mem_standardGeometricComplex_space_iff.1 x.2
    obtain ⟨_, hysum, hysupp⟩ := TauCeti.mem_standardGeometricComplex_space_iff.1 y.2
    let s := x.1.support.image Subtype.val; let t := y.1.support.image Subtype.val
    have hs : s ∈ T.faces := (mem_toAbstractSimplicialComplex_iff T).1 hxsupp
    have ht : t ∈ T.faces := (mem_toAbstractSimplicialComplex_iff T).1 hysupp
    obtain ⟨u, _, hu1, hux⟩ := Finset.mem_convexHull'.1
      (Finset.coe_inter s t ▸ T.inter_subset_convexHull hs ht
        ⟨evalRealization_mem_convexHull T x, heval ▸ evalRealization_mem_convexHull T y⟩)
    have hsub_of : ∀ (a : (toAbstractSimplicialComplex T).Realization)
        (has : a.1.support.image Subtype.val ∈ T.faces) (ha_sum : a.1.sum (fun _ r => r) = 1)
        (ha_eq : evalRealization T a = ∑ z ∈ s ∩ t, u z • z)
        (hsub : s ∩ t ⊆ a.1.support.image Subtype.val),
        a.1.support.image Subtype.val ⊆ s ∩ t ∧ ∀ v ∈ a.1.support, a.1 v = u v.1 := by
      intro a has ha_sum ha_eq hsub
      let sa := a.1.support.image Subtype.val
      let c : sa → ℝ := fun z => if hz : ({z.1} : Finset E) ∈ T.faces then a.1 ⟨z.1, hz⟩ else 0
      let d : sa → ℝ := fun z => if z.1 ∈ s ∩ t then u z.1 else 0
      have hc1 : ∑ z : sa, c z = 1 := by
        rw [Finset.sum_coe_sort sa (fun z =>
          if hz : ({z} : Finset E) ∈ T.faces then a.1 ⟨z, hz⟩ else 0),
          Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        exact (Finset.sum_congr rfl fun v _ => by simp [v.2]).trans ha_sum
      have hd1 : ∑ z : sa, d z = 1 := by
        rw [Finset.sum_coe_sort sa (fun z => if z ∈ s ∩ t then u z else 0),
          ← Finset.sum_subset (s₁ := s ∩ t) (s₂ := sa) hsub fun _ _ hn => ite_eq_right hn]
        exact (Finset.sum_congr rfl fun _ hv => ite_eq_left hv).trans hu1
      have hcomb : Finset.univ.affineCombination ℝ ((↑) : sa → E) c =
          Finset.univ.affineCombination ℝ ((↑) : sa → E) d := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hc1,
          Finset.affineCombination_eq_linear_combination _ _ _ hd1,
          Finset.sum_coe_sort sa (fun z =>
            (if hz : ({z} : Finset E) ∈ T.faces then a.1 ⟨z, hz⟩ else 0) • z),
          Finset.sum_coe_sort sa (fun z => (if z ∈ s ∩ t then u z else 0) • z),
          Finset.sum_image
            (f := fun z => (if hz : ({z} : Finset E) ∈ T.faces then a.1 ⟨z, hz⟩ else 0) • z)
            (fun _ _ _ _ h => Subtype.ext h)]
        rw [show (∑ v ∈ a.1.support,
            (if hz : ({v.1} : Finset E) ∈ T.faces then a.1 ⟨v.1, hz⟩ else 0) • v.1) =
            evalRealization T a from Finset.sum_congr rfl fun v _ => by simp [v.2], ha_eq]
        symm
        rw [← Finset.sum_subset (s₁ := s ∩ t) (s₂ := sa) hsub fun _ _ hn => by simp [hn]]
        exact Finset.sum_congr rfl fun _ hv => by simp [hv]
      have hcd := (T.indep has).injOn_affineCombination_fintypeAffineCoords
        (mem_fintypeAffineCoords_iff_sum.2 hc1) (mem_fintypeAffineCoords_iff_sum.2 hd1) hcomb
      have hsub' : sa ⊆ s ∩ t := fun z hz => by
        rcases Finset.mem_image.1 hz with ⟨v, hv, rfl⟩
        by_contra hnot
        have h1 := congrFun hcd ⟨v.1, hz⟩; dsimp [c, d] at h1
        rw [dite_eq_left v.2, ite_eq_right hnot] at h1
        exact Finsupp.mem_support_iff.1 hv h1
      refine ⟨hsub', fun v hv => ?_⟩
      have hvmem : v.1 ∈ sa := Finset.mem_image_of_mem Subtype.val hv
      have h1 := congrFun hcd ⟨v.1, hvmem⟩; dsimp [c, d] at h1
      rwa [dite_eq_left v.2, ite_eq_left (hsub' hvmem)] at h1
    have ⟨hs_sub, hx_u⟩ := hsub_of x hs hxsum hux.symm Finset.inter_subset_left
    have ⟨ht_sub, hy_u⟩ := hsub_of y ht hysum (heval.symm.trans hux.symm) Finset.inter_subset_right
    have hsuppEq : x.1.support = y.1.support :=
      Finset.image_injective Subtype.val_injective
        (Finset.Subset.antisymm (hs_sub.trans Finset.inter_subset_right)
          (ht_sub.trans Finset.inter_subset_left))
    apply Subtype.ext; ext v
    by_cases hv : v ∈ x.1.support
    · rw [hx_u v hv, hy_u v (hsuppEq ▸ hv)]
    · rw [Finsupp.notMem_support_iff.1 hv, Finsupp.notMem_support_iff.1 (hsuppEq ▸ hv)]
  · rintro ⟨p, hp⟩
    obtain ⟨s, hs, hps⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hp
    obtain ⟨w, hw0, hw1, hwp⟩ := Finset.mem_convexHull'.1 hps
    have hvert : ∀ u ∈ s, ({u} : Finset E) ∈ T.faces := fun u hu =>
      T.down_closed hs (Finset.singleton_subset_iff.2 hu) (Finset.singleton_nonempty u)
    let σ : Finset (GeometricVertex T) := s.attach.image fun u => ⟨u.1, hvert u.1 u.2⟩
    have hσ_img : σ.image Subtype.val = s := by
      ext u
      simp only [σ, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨a, _, ⟨v, hv, hEq⟩, rfl⟩
        have hvu : v = a := congrArg Subtype.val hEq
        exact hvu ▸ hv
      · intro hu
        exact ⟨u, hvert u hu, ⟨u, hu, rfl⟩, rfl⟩
    let x : GeometricVertex T →₀ ℝ := ∑ v ∈ σ, Finsupp.single v (w v.1)
    have hx_apply : ∀ v, x v = if v ∈ σ then w v.1 else 0 := fun v => by
      simp [x, Finset.sum_apply', Finsupp.single_apply]
    have hx_supp_sub : x.support ⊆ σ := fun v hv => by
      by_contra hnot; exact Finsupp.mem_support_iff.1 hv (by rw [hx_apply, ite_eq_right hnot])
    have hx_sum : x.sum (fun _ r => r) = 1 := by
      rw [Finsupp.sum_of_support_subset x hx_supp_sub _ (fun _ _ => rfl)]
      calc
        ∑ v ∈ σ, x v = ∑ v ∈ σ, w v.1 :=
          Finset.sum_congr rfl fun v hv => by rw [hx_apply, ite_eq_left hv]
        _ = ∑ u ∈ σ.image Subtype.val, w u :=
          (Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)).symm
        _ = 1 := by rw [hσ_img, hw1]
    have hx_supp_ne : x.support.Nonempty := by
      by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt; simp [Finsupp.sum, hmt] at hx_sum
    have hx_mem : x ∈ (AbstractSimplicialComplex.standardGeometricComplex
        (toAbstractSimplicialComplex T)).space :=
      TauCeti.mem_standardGeometricComplex_space_iff.2
        ⟨fun v => by
          rw [hx_apply]; split_ifs with hv
          · exact hw0 v.1 (hσ_img ▸ Finset.mem_image_of_mem Subtype.val hv)
          · exact le_rfl, hx_sum, (mem_toAbstractSimplicialComplex_iff T).2
          (T.down_closed hs (hσ_img ▸ Finset.image_subset_image hx_supp_sub) (hx_supp_ne.image _))⟩
    refine ⟨⟨x, hx_mem⟩, Subtype.ext ?_⟩
    dsimp only [evalRealization]
    rw [Finsupp.sum_of_support_subset x hx_supp_sub (fun v r => r • v.1) (fun _ _ => zero_smul ℝ _)]
    calc
      ∑ v ∈ σ, x v • v.1 = ∑ v ∈ σ, w v.1 • v.1 :=
        Finset.sum_congr rfl fun v hv => by rw [hx_apply, ite_eq_left hv]
      _ = ∑ u ∈ σ.image Subtype.val, w u • u :=
        (Finset.sum_image (f := fun u => w u • u) (fun _ _ _ _ h => Subtype.ext h)).symm
      _ = p := by rw [hσ_img, hwp]

/-- The affine homeomorphism from the weak realization of `toAbstractSimplicialComplex T` to
`T.space`, sending each vertex `v` to `v.1`. -/
noncomputable def realizationHomeomorphSpace (T : Geometry.SimplicialComplex ℝ E)
    (hTfin : T.faces.Finite) :
    (toAbstractSimplicialComplex T).Realization ≃ₜ T.space :=
  let _ : Finite (GeometricVertex T) := finite_geometricVertex hTfin
  let _ : CompactSpace (toAbstractSimplicialComplex T).Realization :=
    (AbstractSimplicialComplex.compactSpace_realization_iff_finite _).2 inferInstance
  (continuous_evalRealization T).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_evalRealization T))

@[simp]
theorem realizationHomeomorphSpace_val (T : Geometry.SimplicialComplex ℝ E)
    (hTfin : T.faces.Finite) (x : (toAbstractSimplicialComplex T).Realization) :
    (realizationHomeomorphSpace T hTfin x).1 = x.1.sum fun v r => r • v.1 := by
  let _ : Finite (GeometricVertex T) := finite_geometricVertex hTfin
  let _ : CompactSpace (toAbstractSimplicialComplex T).Realization :=
    (AbstractSimplicialComplex.compactSpace_realization_iff_finite _).2 inferInstance
  dsimp only [realizationHomeomorphSpace]
  rw [← Homeomorph.coe_toEquiv, Continuous.toEquiv_homeoOfEquivCompactToT2]
  rfl

theorem realizationHomeomorphSpace_vertex (T : Geometry.SimplicialComplex ℝ E)
    (hTfin : T.faces.Finite) (v : GeometricVertex T) :
    (realizationHomeomorphSpace T hTfin (AbstractSimplicialComplex.vertex _ v)).1 = v.1 := by
  simp [realizationHomeomorphSpace_val]

end AbstractConversion

/-! ### 2. Abstract & Geometric Bredon Quotient Lemma -/

section BredonQuotient

/-- A pre-abstract subcomplex `L ≤ K` is a **full subcomplex** if every face of `K` whose
vertices all belong to `L` is itself a face of `L`. -/
@[expose] def IsFullSubcomplex {α : Type*} (L : PreAbstractSimplicialComplex α)
    (K : AbstractSimplicialComplex α) : Prop :=
  L ≤ K.toPreAbstractSimplicialComplex ∧
    ∀ σ ∈ K, (∀ v ∈ σ, ({v} : Finset α) ∈ L) → σ ∈ L

section AbstractBredon

variable {H V : Type*} [Group H] [MulAction H V] [DecidableEq V]

/-- The simplicial map on `K` given by multiplication by `h : H`. -/
def actionSimplicialMap (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K) (h : H) :
    PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex where
  toFun := (h • ·)
  map_face' σ hσ := hK_inv h σ hσ

private lemma actionSimplicialMap_one (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K) :
    actionSimplicialMap K hK_inv 1 =
      PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex :=
  DFunLike.ext _ _ fun v => by simp [actionSimplicialMap]

private lemma actionSimplicialMap_mul (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K) (h₁ h₂ : H) :
    actionSimplicialMap K hK_inv (h₁ * h₂) =
      (actionSimplicialMap K hK_inv h₁).comp (actionSimplicialMap K hK_inv h₂) :=
  DFunLike.ext _ _ fun v => by simp [actionSimplicialMap, mul_smul]

/-- The `H`-action on the face poset `V(sd K)` induced by an `H`-simplicial action on `K`. -/
@[expose, instance_reducible]
def faceMulAction (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K) :
    MulAction H (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex) where
  smul h σ := ⟨σ.1.image (h • ·), hK_inv h σ.1 σ.2⟩
  one_smul σ := Subtype.ext (by
    ext v; change v ∈ σ.1.image ((1 : H) • ·) ↔ v ∈ σ.1
    simp)
  mul_smul h₁ h₂ σ := Subtype.ext (by
    ext v
    change v ∈ σ.1.image ((h₁ * h₂) • ·) ↔ v ∈ (σ.1.image (h₂ • ·)).image (h₁ • ·)
    simp only [Finset.mem_image]
    exact ⟨fun ⟨u, hu, huv⟩ => ⟨h₂ • u, ⟨u, hu, rfl⟩, by rw [← huv, mul_smul]⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, huv⟩ => ⟨u, hu, by rw [← huv, mul_smul]⟩⟩)

/-- The `H`-action on the realization of `K` induced by an `H`-simplicial action on `K`. -/
@[instance_reducible]
noncomputable def realizationMulAction (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K) :
    MulAction H K.Realization where
  smul h x := (actionSimplicialMap K hK_inv h).realizationMap x
  one_smul x := by
    change (actionSimplicialMap K hK_inv 1).realizationMap x = x
    rw [actionSimplicialMap_one, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]; rfl
  mul_smul h₁ h₂ x := by
    change (actionSimplicialMap K hK_inv (h₁ * h₂)).realizationMap x = _
    rw [actionSimplicialMap_mul, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
    rfl

/-- The `H`-action on the realization of `sd(K)` induced by an `H`-simplicial action on `K`. -/
@[instance_reducible]
noncomputable def subdivisionRealizationMulAction (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K) :
    MulAction H
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).Realization where
  smul h x :=
    (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
      (actionSimplicialMap K hK_inv h)).realizationMap x
  one_smul x := by
    change (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
      (actionSimplicialMap K hK_inv 1)).realizationMap x = x
    rw [actionSimplicialMap_one,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap_id,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]; rfl
  mul_smul h₁ h₂ x := by
    change (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
      (actionSimplicialMap K hK_inv (h₁ * h₂))).realizationMap x = _
    rw [actionSimplicialMap_mul,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap_comp,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]; rfl

private lemma realizationMulAction_smul_val (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K) (h : H) (x : K.Realization) :
    ((realizationMulAction K hK_inv).smul h x).1 = Finsupp.mapDomain (h • ·) x.1 :=
  PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ x

private lemma subdivisionRealizationMulAction_smul_val (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K) (h : H)
    (x : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization) :
    ((subdivisionRealizationMulAction K hK_inv).smul h x).1 =
      Finsupp.mapDomain ((faceMulAction K hK_inv).smul h) x.1 := by
  have h1 := PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val
    (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
      (actionSimplicialMap K hK_inv h)) x
  refine h1.trans (congrArg (fun f => Finsupp.mapDomain f x.1) ?_)
  funext σ; apply Subtype.ext
  exact TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_barycentricSubdivisionMap_apply
    (actionSimplicialMap K hK_inv h) σ

/-- The barycentric subdivision realization homeomorphism is `H`-equivariant. -/
theorem barycentricSubdivisionRealizationHomeomorph_equivariant
    (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K)
    (h : H)
    (x : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization) :
    AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K
        ((subdivisionRealizationMulAction K hK_inv).smul h x) =
      (realizationMulAction K hK_inv).smul h
        (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K x) := by
  classical
  apply Subtype.ext
  have hbar : ∀ σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.faceBarycenter K ((faceMulAction K hK_inv).smul h σ) =
      Finsupp.mapDomain (h • ·) (AbstractSimplicialComplex.faceBarycenter K σ) := by
    intro σ; ext v
    have hinj : Function.Injective (fun u : V => h • u) := MulAction.injective h
    rw [AbstractSimplicialComplex.faceBarycenter_apply,
      show Finsupp.mapDomain (h • ·) (AbstractSimplicialComplex.faceBarycenter K σ) v =
        AbstractSimplicialComplex.faceBarycenter K σ (h⁻¹ • v) by
          conv_lhs => rw [← smul_inv_smul h v]
          exact Finsupp.mapDomain_apply_of_injective hinj
            (AbstractSimplicialComplex.faceBarycenter K σ) (h⁻¹ • v),
      AbstractSimplicialComplex.faceBarycenter_apply]
    have hval : ((faceMulAction K hK_inv).smul h σ).1 = σ.1.image (h • ·) := rfl
    rw [hval, Finset.card_image_of_injective _ hinj]
    have hmem : v ∈ σ.1.image (h • ·) ↔ h⁻¹ • v ∈ σ.1 := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨u, hu, huv⟩ => by rw [← huv, inv_smul_smul]; exact hu,
        fun hv => ⟨h⁻¹ • v, hv, smul_inv_smul h v⟩⟩
    by_cases hv : h⁻¹ • v ∈ σ.1
    · simp [hv, hmem.2 hv]
    · simp [hv, mt hmem.1 hv]
  rw [AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply,
    AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_val,
    realizationMulAction_smul_val,
    AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply,
    AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_val,
    subdivisionRealizationMulAction_smul_val,
    AbstractSimplicialComplex.barycentricSubdivisionLinearMap_eq_linearCombination]
  change (Finsupp.linearCombination ℝ (AbstractSimplicialComplex.faceBarycenter K))
      (Finsupp.mapDomain _ x.1) =
    (Finsupp.lmapDomain ℝ ℝ (h • ·))
      ((Finsupp.linearCombination ℝ (AbstractSimplicialComplex.faceBarycenter K)) x.1)
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [map_smul, Function.comp_apply, hbar σ]; rfl

/-- The orbit-quotient abstract simplicial complex `sd(K) / H` on the orbit space of vertices of
`sd(K)`. -/
noncomputable def bredonQuotientComplex (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K)
    [DecidableEq (Quotient (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv)))] :
    AbstractSimplicialComplex
      (Quotient (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv))) :=
  let _ := faceMulAction K hK_inv
  let T₂ := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPreAbstractSimplicialComplex
  (T₂.toPreAbstractSimplicialComplex.map
    (@Quotient.mk'' _ (MulAction.orbitRel H _))).toAbstractSimplicialComplex
      (Quotient (MulAction.orbitRel H _))
      fun q => by
        obtain ⟨σ, rfl⟩ := Quotient.exists_rep q
        exact PreAbstractSimplicialComplex.singleton_mem_map_iff.2 ⟨σ, T₂.singleton_mem σ, rfl⟩

theorem mem_bredonQuotientComplex_iff (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K)
    [DecidableEq (Quotient (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv)))]
    {τ : Finset (Quotient (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv)))} :
    τ ∈ bredonQuotientComplex K hK_inv ↔
      ∃ ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K.toPreAbstractSimplicialComplex,
        ρ.image (@Quotient.mk'' _ (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv))) = τ :=
  Iff.rfl

/-- Every face of `sd(K) / H` has cardinality bounded by the maximum face cardinality of `K`. -/
theorem bredonQuotientComplex_card_le (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K)
    [DecidableEq (Quotient (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv)))]
    {D : ℕ} (hD : ∀ σ ∈ K, σ.card ≤ D)
    {τ : Finset (Quotient (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv)))}
    (hτ : τ ∈ bredonQuotientComplex K hK_inv) : τ.card ≤ D := by
  rcases (mem_bredonQuotientComplex_iff K hK_inv).1 hτ with ⟨ρ, hρ, rfl⟩
  exact Finset.card_image_le.trans
    (TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision hD hρ)

/-- The canonical quotient simplicial map `sd(K) → sd(K) / H`. -/
@[expose] noncomputable def bredonQuotientSimplicialMap (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K)
    [DecidableEq (Quotient (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv)))] :
    PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      (bredonQuotientComplex K hK_inv).toPreAbstractSimplicialComplex where
  toFun := @Quotient.mk'' _ (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv))
  map_face' ρ hρ := (mem_bredonQuotientComplex_iff K hK_inv).2 ⟨ρ, hρ, rfl⟩

private lemma injOn_quotient_of_mem_barycentricSubdivision
    (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K)
    {ρ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hρ : ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex) :
    Set.InjOn (@Quotient.mk'' _ (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv)))
      (ρ : Set _) := by
  let _ := faceMulAction K hK_inv
  intro σ₁ hσ₁ σ₂ hσ₂ hq
  obtain ⟨h, hEq⟩ := Quotient.exact' hq
  have hcard : σ₁.1.card = σ₂.1.card := by
    rw [← congrArg Subtype.val hEq]
    exact Finset.card_image_of_injective σ₂.1 (MulAction.injective h)
  apply Subtype.ext
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hρ hσ₁ hσ₂ with hsub | hsub
  · exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  · exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm

private lemma exists_smul_eq_of_image_quotient_eq
    (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K)
    [DecidableEq (Quotient (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv)))]
    (hBredon : ∀ h : H, ∀ σ ∈ K, ∀ v ∈ σ, h • v ∈ σ → h • v = v)
    {ρ₁ ρ₂ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)}
    (hρ₁ : ρ₁ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (hρ₂ : ρ₂ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)
    (himg : ρ₁.image (@Quotient.mk'' _ (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv))) =
      ρ₂.image (@Quotient.mk'' _ (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv)))) :
    ∃ h : H, ρ₁.image ((faceMulAction K hK_inv).smul h) = ρ₂ := by
  let _ := faceMulAction K hK_inv
  let q := @Quotient.mk'' _ (MulAction.orbitRel H
    (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex))
  have hρ₁' := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.1 hρ₁
  obtain ⟨σmax, hσmax_mem, hσmax_top⟩ := IsChain.exists_isGreatest hρ₁'.2 ρ₁.finite_toSet hρ₁'.1
  obtain ⟨τmax, hτmax_mem, hqmax_eq⟩ := Finset.mem_image.1
    (himg ▸ Finset.mem_image_of_mem q hσmax_mem)
  obtain ⟨h, hhmax⟩ := Quotient.exact' hqmax_eq
  have hτmax_top : ∀ τ ∈ ρ₂, τ.1 ⊆ τmax.1 := fun τ hτ => by
    obtain ⟨σ, hσ, hqσ⟩ := Finset.mem_image.1 (himg.symm ▸ Finset.mem_image_of_mem q hτ)
    obtain ⟨g, hg⟩ := Quotient.exact' hqσ
    have hcard : τ.1.card ≤ τmax.1.card := by
      have h1 : τ.1.card = σ.1.card := by
        rw [← congrArg Subtype.val hg]
        exact (Finset.card_image_of_injective τ.1 (MulAction.injective g)).symm
      have h2 : τmax.1.card = σmax.1.card := by
        rw [← congrArg Subtype.val hhmax]
        exact Finset.card_image_of_injective σmax.1 (MulAction.injective h)
      exact h1.symm ▸ h2.symm ▸ Finset.card_le_card (hσmax_top hσ)
    rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        hρ₂ hτ hτmax_mem with hsub | hsub
    · exact hsub
    · exact (Finset.eq_of_subset_of_card_le hsub hcard).symm.subset
  refine ⟨h, Finset.eq_of_subset_of_card_le (fun _ hτ' => ?_) ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hτ'
    obtain ⟨τ, hτ, hqτ⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_image_of_mem q hσ)
    obtain ⟨g, hg⟩ := Quotient.exact' hqτ
    have hsub_max : (h⁻¹ * g) • σ = σ := by
      apply Subtype.ext
      have h_in_max : ∀ v ∈ σ.1, (h⁻¹ * g) • v ∈ σmax.1 := fun v hv => by
        have hgv : g • v ∈ τ.1 :=
          congrArg Subtype.val hg ▸ Finset.mem_image_of_mem (g • ·) hv
        rcases Finset.mem_image.1 (hhmax ▸ hτmax_top τ hτ hgv) with ⟨u, hu, huEq⟩
        rwa [show (h⁻¹ * g) • v = u by rw [mul_smul, ← huEq, inv_smul_smul]]
      ext v
      change v ∈ σ.1.image ((h⁻¹ * g) • ·) ↔ v ∈ σ.1
      simp only [Finset.mem_image]
      exact ⟨fun ⟨u, hu, hEq⟩ => hEq ▸ (hBredon (h⁻¹ * g) σmax.1 σmax.2 u (hσmax_top hσ hu)
          (h_in_max u hu)).symm ▸ hu,
        fun hv => ⟨v, hv, hBredon (h⁻¹ * g) σmax.1 σmax.2 v (hσmax_top hσ hv) (h_in_max v hv)⟩⟩
    have hEq : (faceMulAction K hK_inv).smul h σ = τ := by
      change h • σ = τ
      calc
        h • σ = h • ((h⁻¹ * g) • σ) := by rw [hsub_max]
        _ = (h * (h⁻¹ * g)) • σ := (mul_smul h (h⁻¹ * g) σ).symm
        _ = g • σ := by rw [mul_inv_cancel_left]
        _ = τ := hg
    rwa [hEq]
  · have hinj1 := injOn_quotient_of_mem_barycentricSubdivision K hK_inv hρ₁
    have hinj2 := injOn_quotient_of_mem_barycentricSubdivision K hK_inv hρ₂
    exact le_of_eq <|
      (Finset.card_image_of_injOn hinj2).symm.trans <|
      (congrArg Finset.card himg.symm).trans <|
      (Finset.card_image_of_injOn hinj1).trans
        (Finset.card_image_of_injective ρ₁ (MulAction.injective h)).symm

/-- **Bredon Quotient Lemma (orbit-separation and surjectivity)**: the realization map
`q_real : sd(K).Realization → (sd(K) / H).Realization` is surjective, `H`-invariant, and
separates `H`-orbits (`q_real x = q_real y ↔ ∃ h, h • x = y`). -/
theorem bredonQuotientRealizationMap_properties
    (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K)
    [DecidableEq (Quotient (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv)))]
    (hBredon : ∀ h : H, ∀ σ ∈ K, ∀ v ∈ σ, h • v ∈ σ → h • v = v) :
    let q_real := (bredonQuotientSimplicialMap K hK_inv).realizationMap
    Function.Surjective q_real ∧
      (∀ h : H, ∀ x, q_real ((subdivisionRealizationMulAction K hK_inv).smul h x) = q_real x) ∧
      (∀ x y, q_real x = q_real y ↔
        ∃ h : H, (subdivisionRealizationMulAction K hK_inv).smul h x = y) := by
  let _ := faceMulAction K hK_inv
  let q := @Quotient.mk'' _ (MulAction.orbitRel H
    (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex))
  let T₂ := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPreAbstractSimplicialComplex
  let q_real := (bredonQuotientSimplicialMap K hK_inv).realizationMap
  have hq_val : ∀ a : T₂.Realization, (q_real a).1 = Finsupp.mapDomain q a.1 := fun a =>
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ a
  have hinv : ∀ h : H, ∀ x : T₂.Realization,
      q_real ((subdivisionRealizationMulAction K hK_inv).smul h x) = q_real x := by
    intro h x; apply Subtype.ext
    rw [hq_val, hq_val, subdivisionRealizationMulAction_smul_val, ← Finsupp.mapDomain_comp]
    congr 1; funext σ; exact Quotient.sound' ⟨h, rfl⟩
  have hsurj : Function.Surjective q_real := by
    intro z
    obtain ⟨hznn, hzsum, hzsupp⟩ := TauCeti.mem_standardGeometricComplex_space_iff.1 z.2
    rcases (mem_bredonQuotientComplex_iff K hK_inv).1 hzsupp with ⟨ρ, hρ, hρeq⟩
    have hinj := injOn_quotient_of_mem_barycentricSubdivision K hK_inv hρ
    let x : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex →₀ ℝ :=
      ∑ σ ∈ ρ, Finsupp.single σ (z.1 (q σ))
    have hx_apply : ∀ σ, x σ = if σ ∈ ρ then z.1 (q σ) else 0 := fun σ => by
      simp [x, Finset.sum_apply', Finsupp.single_apply]
    have hx_supp : x.support = ρ := by
      ext σ; rw [Finsupp.mem_support_iff, hx_apply]; constructor
      · intro hne; by_contra hnot; exact hne (ite_eq_right hnot)
      · intro hσ; rw [ite_eq_left hσ]
        exact Finsupp.mem_support_iff.1 (hρeq ▸ Finset.mem_image_of_mem q hσ)
    have hx_sum : x.sum (fun _ r => r) = 1 := by
      rw [Finsupp.sum, hx_supp]
      calc
        ∑ σ ∈ ρ, x σ = ∑ σ ∈ ρ, z.1 (q σ) :=
          Finset.sum_congr rfl fun σ hσ => by rw [hx_apply, ite_eq_left hσ]
        _ = ∑ w ∈ ρ.image q, z.1 w := (Finset.sum_image hinj).symm
        _ = 1 := by rw [hρeq]; exact hzsum
    have hx_mem : x ∈ (AbstractSimplicialComplex.standardGeometricComplex T₂).space :=
      TauCeti.mem_standardGeometricComplex_space_iff.2
        ⟨fun σ => by rw [hx_apply]; split_ifs; exacts [hznn _, le_rfl], hx_sum, hx_supp ▸ hρ⟩
    refine ⟨⟨x, hx_mem⟩, Subtype.ext ?_⟩; ext w
    rw [hq_val, Finsupp.mapDomain_apply]
    change ∑ σ ∈ x.support, (Finsupp.single (q σ) (x σ)) w = z.1 w
    rw [hx_supp]
    by_cases hw : w ∈ ρ.image q
    · obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.1 hw
      rw [Finset.sum_eq_single σ₀]
      · simp [hx_apply, hσ₀]
      · intro σ hσ hne
        simp [show q σ ≠ q σ₀ from fun h => hne (hinj hσ hσ₀ h)]
      · intro hnot; exact absurd hσ₀ hnot
    · rw [Finsupp.notMem_support_iff.1 (hρeq ▸ hw)]
      exact Finset.sum_eq_zero fun σ hσ => by
        simp [show q σ ≠ w from fun h => hw (h ▸ Finset.mem_image_of_mem q hσ)]
  have hsep : ∀ x y : T₂.Realization,
      q_real x = q_real y ↔
        ∃ h : H, (subdivisionRealizationMulAction K hK_inv).smul h x = y := by
    intro x y
    refine ⟨fun hqxy => ?_, fun ⟨h, hh⟩ => hh ▸ (hinv h x).symm⟩
    have hxsupp := (TauCeti.mem_standardGeometricComplex_space_iff.1 x.2).2.2
    have hysupp := (TauCeti.mem_standardGeometricComplex_space_iff.1 y.2).2.2
    have hval_eval : ∀ (a : T₂.Realization) (hinja : Set.InjOn q (a.1.support : Set _)),
        (q_real a).1.support = a.1.support.image q ∧
        ∀ σ ∈ a.1.support, (q_real a).1 (q σ) = a.1 σ := by
      intro a hinja
      have hcoord : ∀ σ ∈ a.1.support, (q_real a).1 (q σ) = a.1 σ := fun σ hσ => by
        rw [hq_val, Finsupp.mapDomain_apply]
        change ∑ τ ∈ a.1.support, (Finsupp.single (q τ) (a.1 τ)) (q σ) = a.1 σ
        rw [Finset.sum_eq_single σ]
        · simp
        · intro τ hτ hne
          simp [show q τ ≠ q σ from fun h => hne (hinja hτ hσ h)]
        · intro hnot; exact absurd hσ hnot
      refine ⟨?_, hcoord⟩; ext w; constructor
      · intro hw; rw [hq_val] at hw; exact Finsupp.mapDomain_support hw
      · intro hw
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hw
        rw [Finsupp.mem_support_iff, hcoord σ hσ]; exact Finsupp.mem_support_iff.1 hσ
    obtain ⟨hx_img, hx_coord⟩ :=
      hval_eval x (injOn_quotient_of_mem_barycentricSubdivision K hK_inv hxsupp)
    obtain ⟨hy_img, hy_coord⟩ :=
      hval_eval y (injOn_quotient_of_mem_barycentricSubdivision K hK_inv hysupp)
    obtain ⟨h, hsmul_supp⟩ := exists_smul_eq_of_image_quotient_eq K hK_inv hBredon hxsupp hysupp
      (hx_img.symm.trans ((congrArg (fun z => z.1.support) hqxy).trans hy_img))
    refine ⟨h, Subtype.ext ?_⟩; ext τ
    have hsmul_apply : ((subdivisionRealizationMulAction K hK_inv).smul h x).1 τ =
        x.1 (h⁻¹ • τ) := by
      have hinj : Function.Injective
          (fun σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex => h • σ) :=
        MulAction.injective h
      rw [subdivisionRealizationMulAction_smul_val]
      conv_lhs => rw [← smul_inv_smul h τ]
      exact Finsupp.mapDomain_apply_of_injective hinj x.1 (h⁻¹ • τ)
    rw [hsmul_apply]
    by_cases hτ : τ ∈ y.1.support
    · have hτ' : h⁻¹ • τ ∈ x.1.support := by
        rcases Finset.mem_image.1 (hsmul_supp ▸ hτ) with ⟨σ, hσ, rfl⟩
        change h⁻¹ • (h • σ) ∈ x.1.support; rwa [inv_smul_smul]
      have hqeq : q (h⁻¹ • τ) = q τ := Quotient.sound' ⟨h⁻¹, rfl⟩
      calc
        x.1 (h⁻¹ • τ) = (q_real x).1 (q (h⁻¹ • τ)) := (hx_coord _ hτ').symm
        _ = (q_real y).1 (q τ) := by rw [hqeq, hqxy]
        _ = y.1 τ := hy_coord τ hτ
    · have hτ' : h⁻¹ • τ ∉ x.1.support := fun hmem =>
        hτ (hsmul_supp ▸ Finset.mem_image.2 ⟨h⁻¹ • τ, hmem, smul_inv_smul h τ⟩)
      rw [Finsupp.notMem_support_iff.1 hτ', Finsupp.notMem_support_iff.1 hτ]
  exact ⟨hsurj, hinv, hsep⟩

/-- **Abstract Bredon Quotient Homeomorphism**: when `V` is finite and `H` acts simplicially on
`K` satisfying the Bredon condition, the orbit space of `K.Realization` is homeomorphic to
`(sd(K) / H).Realization`. -/
noncomputable def bredonQuotientHomeomorph [Finite V]
    (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K)
    [DecidableEq (Quotient (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv)))]
    (hBredon : ∀ h : H, ∀ σ ∈ K, ∀ v ∈ σ, h • v ∈ σ → h • v = v) :
    Quotient (@MulAction.orbitRel H _ _ (realizationMulAction K hK_inv)) ≃ₜ
      (bredonQuotientComplex K hK_inv).Realization := by
  let _ := realizationMulAction K hK_inv
  let _ := subdivisionRealizationMulAction K hK_inv
  let _ : CompactSpace K.Realization :=
    (AbstractSimplicialComplex.compactSpace_realization_iff_finite K).2 inferInstance
  let _ : CompactSpace (Quotient (MulAction.orbitRel H K.Realization)) := Quotient.compactSpace
  let eSD := AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K
  let q_real := (bredonQuotientSimplicialMap K hK_inv).realizationMap
  obtain ⟨hsurj, hinv, hsep⟩ := bredonQuotientRealizationMap_properties K hK_inv hBredon
  have heSD_symm_eq : ∀ h : H, ∀ x : K.Realization, eSD.symm (h • x) = h • eSD.symm x :=
    fun h x => eSD.injective (by
      rw [eSD.apply_symm_apply]
      exact ((barycentricSubdivisionRealizationHomeomorph_equivariant K hK_inv h (eSD.symm x)).trans
        (congrArg (h • ·) (eSD.apply_symm_apply x))).symm)
  let f : Quotient (MulAction.orbitRel H K.Realization) →
      (bredonQuotientComplex K hK_inv).Realization :=
    Quotient.lift (q_real ∘ eSD.symm) fun _ y ⟨h, hx⟩ => by
      dsimp only [Function.comp_apply]; rw [← hx, heSD_symm_eq]; exact hinv h _
  have hf_cont : Continuous f :=
    Continuous.quotient_lift (q_real.continuous.comp eSD.symm.continuous) _
  have hf_surj : Function.Surjective f := fun z =>
    let ⟨u, hu⟩ := hsurj z
    ⟨Quotient.mk'' (eSD u), by
      change q_real (eSD.symm (eSD u)) = z; rw [eSD.symm_apply_apply]; exact hu⟩
  have hf_inj : Function.Injective f := fun a b hab => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a; obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    obtain ⟨h, hh⟩ := (hsep (eSD.symm x) (eSD.symm y)).1 hab
    refine Quotient.sound' ⟨h⁻¹, eSD.symm.injective ?_⟩
    rw [heSD_symm_eq]; have hsm : h • eSD.symm x = eSD.symm y := hh
    rw [← hsm, inv_smul_smul]
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)

/-- Evaluating `bredonQuotientHomeomorph` on the orbit of a barycentric-subdivision point recovers
the simplicial orbit map. -/
theorem bredonQuotientHomeomorph_mk [Finite V]
    (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K)
    [DecidableEq (Quotient (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv)))]
    (hBredon : ∀ h : H, ∀ σ ∈ K, ∀ v ∈ σ, h • v ∈ σ → h • v = v)
    (u : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization) :
    bredonQuotientHomeomorph K hK_inv hBredon
        (@Quotient.mk'' _ (@MulAction.orbitRel H _ _ (realizationMulAction K hK_inv))
          (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K u)) =
      (bredonQuotientSimplicialMap K hK_inv).realizationMap u := by
  change (bredonQuotientSimplicialMap K hK_inv).realizationMap
    ((AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K).symm
      (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K u)) = _
  rw [Homeomorph.symm_apply_apply]

/-- For any `H`-invariant subcomplex `A ≤ K`, the quotient `sd(A) / H` is a **full subcomplex**
of `sd(K) / H`. -/
theorem bredonQuotient_subdivisionSubcomplex_isFull
    (K : AbstractSimplicialComplex V)
    (hK_inv : ∀ h : H, ∀ σ ∈ K, σ.image (h • ·) ∈ K)
    [DecidableEq (Quotient (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv)))]
    {A : PreAbstractSimplicialComplex V}
    (hA_inv : ∀ h : H, ∀ σ ∈ A, σ.image (h • ·) ∈ A) :
    IsFullSubcomplex
      ((K.subdivisionSubcomplex A).map
        (@Quotient.mk'' _ (@MulAction.orbitRel H _ _ (faceMulAction K hK_inv))))
      (bredonQuotientComplex K hK_inv) := by
  let _ := faceMulAction K hK_inv
  let q := @Quotient.mk'' _ (MulAction.orbitRel H
    (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex))
  refine ⟨fun _ hτ => ?_, fun _ hτ hverts => ?_⟩
  · rcases PreAbstractSimplicialComplex.mem_map_iff.1 hτ with ⟨ρ, hρ, rfl⟩
    exact (mem_bredonQuotientComplex_iff K hK_inv).2
      ⟨ρ, (AbstractSimplicialComplex.mem_subdivisionSubcomplex_iff K A).1 hρ |>.1, rfl⟩
  · rcases (mem_bredonQuotientComplex_iff K hK_inv).1 hτ with ⟨ρ, hρ, rfl⟩
    refine PreAbstractSimplicialComplex.mem_map_iff.2
      ⟨ρ, (AbstractSimplicialComplex.mem_subdivisionSubcomplex_iff K A).2 ⟨hρ, fun σ hσ => ?_⟩, rfl⟩
    obtain ⟨σ', hσ'sub, hqeq⟩ := PreAbstractSimplicialComplex.singleton_mem_map_iff.1
      (hverts (q σ) (Finset.mem_image_of_mem q hσ))
    obtain ⟨h, hh⟩ := Quotient.exact' hqeq
    have hσ'A : σ'.1 ∈ A :=
      ((AbstractSimplicialComplex.mem_subdivisionSubcomplex_iff K A).1 hσ'sub).2 σ'
        (Finset.mem_singleton_self σ')
    have hσA : σ.1 = σ'.1.image (h⁻¹ • ·) :=
      (congrArg Subtype.val (show h⁻¹ • σ' = σ by rw [← hh, inv_smul_smul])).symm
    exact hσA ▸ hA_inv h⁻¹ σ'.1 hσ'A

end AbstractBredon

section GeometricBredon

variable {dim : ℕ} {H : Type*} [Group H]

/-- The `H`-action on `GeometricVertex T` induced by `ρ : H →* (E ≃ₗᵢ[ℝ] E)`. -/
@[expose, instance_reducible]
def geometricVertexMulAction
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim)))
    (hT_inv : ∀ h : H, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces) :
    MulAction H (GeometricVertex T) where
  smul h v := ⟨ρ h v.1, by simpa [Finset.image_singleton] using hT_inv h {v.1} v.2⟩
  one_smul v := Subtype.ext (by change ρ 1 v.1 = v.1; simp)
  mul_smul h₁ h₂ v := Subtype.ext (by
    change ρ (h₁ * h₂) v.1 = ρ h₁ (ρ h₂ v.1); rw [map_mul]; rfl)

/-- The `H`-action on `T.space` induced by `ρ : H →* (E ≃ₗᵢ[ℝ] E)`. -/
@[expose, instance_reducible]
def geometricSpaceMulAction
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim)))
    (hT_inv : ∀ h : H, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces) :
    MulAction H T.space where
  smul h x := ⟨ρ h x.1, by
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 x.2
    refine Geometry.SimplicialComplex.mem_space_iff.2 ⟨s.image (ρ h), hT_inv h s hs, ?_⟩
    rw [Finset.coe_image]
    change (ρ h).toLinearMap x.1 ∈ convexHull ℝ ((ρ h).toLinearMap '' (s : Set _))
    rw [← (ρ h).toLinearMap.image_convexHull]
    exact ⟨x.1, hxs, rfl⟩⟩
  one_smul x := Subtype.ext (by change ρ 1 x.1 = x.1; simp)
  mul_smul h₁ h₂ x := Subtype.ext (by
    change ρ (h₁ * h₂) x.1 = ρ h₁ (ρ h₂ x.1); rw [map_mul]; rfl)

/-- The geometric `H`-invariance of `T.faces` induces simplicial `H`-invariance of
`toAbstractSimplicialComplex T`. -/
theorem toAbstract_inv_of_geometric_inv
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim)))
    (hT_inv : ∀ h : H, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces)
    (h : H) {σ : Finset (GeometricVertex T)} (hσ : σ ∈ toAbstractSimplicialComplex T) :
    σ.image ((geometricVertexMulAction ρ T hT_inv).smul h) ∈ toAbstractSimplicialComplex T := by
  rw [mem_toAbstractSimplicialComplex_iff] at hσ ⊢
  have hEq : (σ.image ((geometricVertexMulAction ρ T hT_inv).smul h)).image Subtype.val =
      (σ.image Subtype.val).image (ρ h) := by
    ext x; simp only [Finset.mem_image]; constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨(geometricVertexMulAction ρ T hT_inv).smul h v, ⟨v, hv, rfl⟩, rfl⟩
  exact hEq ▸ hT_inv h _ hσ

/-- **Geometric Bredon Quotient Homeomorphism**: for a finite `H`-invariant geometric simplicial
complex `T` in `EuclideanSpace ℝ (Fin dim)` satisfying the Bredon condition, the orbit space
`Quotient (MulAction.orbitRel H T.space)` is homeomorphic to the realization of the orbit-quotient
abstract simplicial complex `sd(T_abs) / H`. -/
noncomputable def geometricBredonQuotientHomeomorph
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim)))
    (hTfin : T.faces.Finite)
    (hT_inv : ∀ h : H, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces)
    (hBredon : ∀ h : H, ∀ s ∈ T.faces, ∀ v ∈ s, ρ h v ∈ s → ρ h v = v)
    [DecidableEq (Quotient (@MulAction.orbitRel H _ _
      (@faceMulAction H (GeometricVertex T) _ (geometricVertexMulAction ρ T hT_inv) _
        (toAbstractSimplicialComplex T)
        (fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ))))] :
    Quotient (@MulAction.orbitRel H _ _ (geometricSpaceMulAction ρ T hT_inv)) ≃ₜ
      (@bredonQuotientComplex H (GeometricVertex T) _ (geometricVertexMulAction ρ T hT_inv) _
        (toAbstractSimplicialComplex T)
        (fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ) _).Realization := by
  let _ := geometricVertexMulAction ρ T hT_inv
  let _ := geometricSpaceMulAction ρ T hT_inv
  let _ : Finite (GeometricVertex T) := finite_geometricVertex hTfin
  let hK_inv : ∀ h : H, ∀ σ ∈ toAbstractSimplicialComplex T,
      σ.image (h • ·) ∈ toAbstractSimplicialComplex T :=
    fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ
  have hK_bredon : ∀ h : H, ∀ σ ∈ toAbstractSimplicialComplex T,
      ∀ v ∈ σ, h • v ∈ σ → h • v = v := fun h σ hσ v hv hhv =>
    Subtype.ext (hBredon h (σ.image Subtype.val) hσ v.1
      (Finset.mem_image_of_mem Subtype.val hv) (Finset.mem_image_of_mem Subtype.val hhv))
  let _ := realizationMulAction (toAbstractSimplicialComplex T) hK_inv
  let eSp := realizationHomeomorphSpace T hTfin
  have heSp_eq : ∀ h : H, ∀ x : (toAbstractSimplicialComplex T).Realization,
      eSp (h • x) = h • eSp x := by
    intro h x; apply Subtype.ext
    rw [realizationHomeomorphSpace_val]
    have hsm : (h • x).1 = Finsupp.mapDomain (h • ·) x.1 :=
      realizationMulAction_smul_val (toAbstractSimplicialComplex T) hK_inv h x
    rw [hsm]
    change (Finsupp.mapDomain (h • ·) x.1).sum (fun v r => r • v.1) = ρ h (eSp x).1
    rw [realizationHomeomorphSpace_val,
      Finsupp.sum_mapDomain_index (h := fun (v : GeometricVertex T) (r : ℝ) => r • v.1)
        (fun _ => zero_smul ℝ _) (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul]; rfl
  have heSp_symm_eq : ∀ h : H, ∀ p : T.space, eSp.symm (h • p) = h • eSp.symm p := fun h p =>
    eSp.injective (by rw [eSp.apply_symm_apply, heSp_eq, eSp.apply_symm_apply])
  let eQuot : Quotient (MulAction.orbitRel H T.space) ≃ₜ
      Quotient (MulAction.orbitRel H (toAbstractSimplicialComplex T).Realization) :=
    { toFun := Quotient.lift (Quotient.mk'' ∘ eSp.symm) fun _ q ⟨h, hp⟩ =>
        Quotient.sound' ⟨h, by rw [← hp, heSp_symm_eq]⟩
      invFun := Quotient.lift (Quotient.mk'' ∘ eSp) fun _ y ⟨h, hx⟩ =>
        Quotient.sound' ⟨h, by rw [← hx, heSp_eq]⟩
      left_inv := fun a => by obtain ⟨p, rfl⟩ := Quotient.exists_rep a; simp
      right_inv := fun b => by obtain ⟨x, rfl⟩ := Quotient.exists_rep b; simp
      continuous_toFun :=
        Continuous.quotient_lift (continuous_quotient_mk'.comp eSp.symm.continuous) _
      continuous_invFun :=
        Continuous.quotient_lift (continuous_quotient_mk'.comp eSp.continuous) _ }
  exact eQuot.trans (bredonQuotientHomeomorph (toAbstractSimplicialComplex T) hK_inv hK_bredon)

/-- Evaluating `geometricBredonQuotientHomeomorph` on the orbit of a geometric barycentric
subdivision point recovers the simplicial orbit map. -/
theorem geometricBredonQuotientHomeomorph_mk
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim)))
    (hTfin : T.faces.Finite)
    (hT_inv : ∀ h : H, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces)
    (hBredon : ∀ h : H, ∀ s ∈ T.faces, ∀ v ∈ s, ρ h v ∈ s → ρ h v = v)
    [DecidableEq (Quotient (@MulAction.orbitRel H _ _
      (@faceMulAction H (GeometricVertex T) _ (geometricVertexMulAction ρ T hT_inv) _
        (toAbstractSimplicialComplex T)
        (fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ))))]
    (u : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (toAbstractSimplicialComplex T).toPreAbstractSimplicialComplex).Realization) :
    geometricBredonQuotientHomeomorph ρ T hTfin hT_inv hBredon
        (@Quotient.mk'' _ (@MulAction.orbitRel H _ _ (geometricSpaceMulAction ρ T hT_inv))
          (realizationHomeomorphSpace T hTfin
            (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
              (toAbstractSimplicialComplex T) u))) =
      (@bredonQuotientSimplicialMap H (GeometricVertex T) _ (geometricVertexMulAction ρ T hT_inv) _
        (toAbstractSimplicialComplex T)
        (fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ) _).realizationMap u := by
  let _ := geometricVertexMulAction ρ T hT_inv
  let _ := geometricSpaceMulAction ρ T hT_inv
  let _ : Finite (GeometricVertex T) := finite_geometricVertex hTfin
  have hK_bredon : ∀ h : H, ∀ σ ∈ toAbstractSimplicialComplex T,
      ∀ v ∈ σ, h • v ∈ σ → h • v = v := fun h σ hσ v hv hhv =>
    Subtype.ext (hBredon h (σ.image Subtype.val) hσ v.1
      (Finset.mem_image_of_mem Subtype.val hv) (Finset.mem_image_of_mem Subtype.val hhv))
  change bredonQuotientHomeomorph (toAbstractSimplicialComplex T)
    (fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ) hK_bredon
    (@Quotient.mk'' _ (@MulAction.orbitRel H _ _ (realizationMulAction
      (toAbstractSimplicialComplex T)
      (fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ)))
      ((realizationHomeomorphSpace T hTfin).symm
        (realizationHomeomorphSpace T hTfin
          (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
            (toAbstractSimplicialComplex T) u)))) = _
  rw [Homeomorph.symm_apply_apply]
  exact bredonQuotientHomeomorph_mk (toAbstractSimplicialComplex T)
    (fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ) hK_bredon u

/-- Evaluating the inverse of `geometricBredonQuotientHomeomorph` on the simplicial orbit image of
a barycentric-subdivision point recovers its geometric orbit in `T.space / H`. -/
theorem geometricBredonQuotientHomeomorph_symm_apply
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim)))
    (hTfin : T.faces.Finite)
    (hT_inv : ∀ h : H, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces)
    (hBredon : ∀ h : H, ∀ s ∈ T.faces, ∀ v ∈ s, ρ h v ∈ s → ρ h v = v)
    [DecidableEq (Quotient (@MulAction.orbitRel H _ _
      (@faceMulAction H (GeometricVertex T) _ (geometricVertexMulAction ρ T hT_inv) _
        (toAbstractSimplicialComplex T)
        (fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ))))]
    (u : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (toAbstractSimplicialComplex T).toPreAbstractSimplicialComplex).Realization) :
    (geometricBredonQuotientHomeomorph ρ T hTfin hT_inv hBredon).symm
        ((@bredonQuotientSimplicialMap H (GeometricVertex T) _ (geometricVertexMulAction ρ T hT_inv)
          _ (toAbstractSimplicialComplex T)
          (fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ) _).realizationMap u) =
      @Quotient.mk'' _ (@MulAction.orbitRel H _ _ (geometricSpaceMulAction ρ T hT_inv))
        (realizationHomeomorphSpace T hTfin
          (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
            (toAbstractSimplicialComplex T) u)) := by
  rw [← geometricBredonQuotientHomeomorph_mk ρ T hTfin hT_inv hBredon u,
    Homeomorph.symm_apply_apply]

/-- Every face of the geometric Bredon quotient `sd(T_abs) / H` in `EuclideanSpace ℝ (Fin dim)`
has cardinality at most `dim + 1`. -/
theorem geometricBredonQuotient_card_le
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin dim)))
    (hT_inv : ∀ h : H, ∀ s ∈ T.faces, s.image (ρ h) ∈ T.faces)
    [DecidableEq (Quotient (@MulAction.orbitRel H _ _
      (@faceMulAction H (GeometricVertex T) _ (geometricVertexMulAction ρ T hT_inv) _
        (toAbstractSimplicialComplex T)
        (fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ))))]
    {τ : Finset (Quotient (@MulAction.orbitRel H _ _
      (@faceMulAction H (GeometricVertex T) _ (geometricVertexMulAction ρ T hT_inv) _
        (toAbstractSimplicialComplex T)
        (fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ))))}
    (hτ : τ ∈ @bredonQuotientComplex H (GeometricVertex T) _ (geometricVertexMulAction ρ T hT_inv) _
      (toAbstractSimplicialComplex T)
      (fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ) _) :
    τ.card ≤ dim + 1 := by
  let _ := geometricVertexMulAction ρ T hT_inv
  refine bredonQuotientComplex_card_le (toAbstractSimplicialComplex T)
    (fun h _ hσ => toAbstract_inv_of_geometric_inv ρ T hT_inv h hσ) (fun σ hσ => ?_) hτ
  have hle := AffineIndependent.card_le_finrank_succ (T.indep hσ)
  rw [Fintype.card_coe, Finset.card_image_of_injective σ Subtype.val_injective] at hle
  exact hle.trans (Nat.add_le_add_right
    ((Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ))) 1)

end GeometricBredon

end BredonQuotient

end PaperLib.Geometry.Orbifold
