/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedSimplicialHomology.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Functoriality, Order-Independence, and Augmented Simplicial Homology

Functoriality of ordered simplicial homology `AbstractSimplicialComplex.SimplicialHomology` and
canonical reduced simplicial homology `AbstractSimplicialComplex.ReducedSimplicialHomology` under
arbitrary simplicial maps and equivalences across arbitrary vertex universes, vertex-order
independence, degree-`0` augmentation, `ℤ`-indexed augmented simplicial homology, positive-degree
identification with ordinary homology, and the base-vertex splitting
`H₀(K; R) ≃ₗ[R] \tilde{H}₀(K; R) × R`.

## Main declarations

- `AbstractSimplicialComplex.orderedOutBoundary_map_eq_zero`,
  `AbstractSimplicialComplex.simplicialHomologyMap`,
  `AbstractSimplicialComplex.simplicialHomologyMap_mk`,
  `AbstractSimplicialComplex.simplicialHomologyMap_id`,
  `AbstractSimplicialComplex.simplicialHomologyMap_comp`,
  `AbstractSimplicialComplex.simplicialHomologyEquivOfSimplicialEquiv`,
  `AbstractSimplicialComplex.simplicialHomologyEquivOfSimplicialEquiv_apply`,
  `AbstractSimplicialComplex.simplicialHomologyEquivOfSimplicialEquiv_symm_apply`,
  `AbstractSimplicialComplex.simplicialHomologyOrderEquiv`,
  `AbstractSimplicialComplex.canonicalLinearOrder`.
- `AbstractSimplicialComplex.orderedAugmentation`,
  `AbstractSimplicialComplex.orderedAugmentation_def`,
  `AbstractSimplicialComplex.orderedAugmentation_single`,
  `AbstractSimplicialComplex.orderedAugmentation_comp_boundary`,
  `AbstractSimplicialComplex.orderedAugmentation_comp_map`,
  `AbstractSimplicialComplex.ker_augmentedChainBoundary_zero`,
  `AbstractSimplicialComplex.reducedSimplicialHomologyZeroEquivAugQuot`,
  `AbstractSimplicialComplex.reducedSimplicialHomologySuccEquiv`.
- `AbstractSimplicialComplex.augmentedSimplicialHomology`,
  `AbstractSimplicialComplex.instAddCommGroupAugmentedSimplicialHomology`,
  `AbstractSimplicialComplex.instModuleAugmentedSimplicialHomology`,
  `AbstractSimplicialComplex.augmentedSimplicialHomology_ofNat`,
  `AbstractSimplicialComplex.augmentedSimplicialHomologyNegOneEquiv`,
  `AbstractSimplicialComplex.subsingleton_augmentedSimplicialHomology_neg_one`,
  `AbstractSimplicialComplex.subsingleton_augmentedSimplicialHomology_of_lt_neg_one`.
- `AbstractSimplicialComplex.simplicialHomologyZeroEquivChainsQuot`,
  `AbstractSimplicialComplex.simplicialHomologyZeroEquivChainsQuot_mk`,
  `AbstractSimplicialComplex.simplicialHomologyZeroSplitting`,
  `AbstractSimplicialComplex.snd_simplicialHomologyZeroSplitting_mk`,
  `AbstractSimplicialComplex.orderedAugmentation_map_eq_zero`,
  `AbstractSimplicialComplex.reducedSimplicialHomologyMap`,
  `AbstractSimplicialComplex.reducedSimplicialHomologyMap_id`,
  `AbstractSimplicialComplex.reducedSimplicialHomologyMap_comp`,
  `AbstractSimplicialComplex.reducedSimplicialHomologyEquivOfSimplicialEquiv`,
  `AbstractSimplicialComplex.reducedSimplicialHomologyEquivOfSimplicialEquiv_apply`,
  `AbstractSimplicialComplex.reducedSimplicialHomologyEquivOfSimplicialEquiv_symm_apply`,
  `AbstractSimplicialComplex.reducedSimplicialHomologyOrderEquiv`.
-/

public section

noncomputable section

universe u v w

namespace AbstractSimplicialComplex

/-! ### 1. Induced maps on `SimplicialHomology` and order-independence -/

section HomologyMap
section
variable {ι : Type u} {κ : Type w} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ} (R : Type v) [Ring R]

/-- Simplicial maps preserve cycles of `orderedOutBoundary`. -/
theorem orderedOutBoundary_map_eq_zero (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) {z : TauCeti.OrderedSimplicialChain K R n}
    (hz : z ∈ LinearMap.ker (K.orderedOutBoundary R n)) :
    L.orderedOutBoundary R n (TauCeti.OrderedSimplicialChain.map R f n z) = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hc := LinearMap.congr_fun (TauCeti.OrderedSimplicialChain.boundary_comp_map f m) z
    simp only [LinearMap.comp_apply] at hc
    have hz' : TauCeti.OrderedSimplicialChain.boundary R m z = 0 := LinearMap.mem_ker.mp hz
    exact hc.trans ((congrArg _ hz').trans (map_zero _))

/-- The `R`-linear map on `n`-th simplicial homology induced by a simplicial map `f : K → L`. -/
@[expose] def simplicialHomologyMap (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (n : ℕ) :
    K.SimplicialHomology R n →ₗ[R] L.SimplicialHomology R n :=
  let cm : LinearMap.ker (K.orderedOutBoundary R n) →ₗ[R]
      LinearMap.ker (L.orderedOutBoundary R n) :=
    { toFun := fun x ↦ ⟨TauCeti.OrderedSimplicialChain.map R f n x.1,
        LinearMap.mem_ker.mpr (orderedOutBoundary_map_eq_zero R f n x.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  Submodule.mapQ _ _ cm (by
    rintro ⟨x, _⟩ ⟨y, hy⟩; refine ⟨TauCeti.OrderedSimplicialChain.map R f (n + 1) y, ?_⟩
    have hc := LinearMap.congr_fun (TauCeti.OrderedSimplicialChain.boundary_comp_map f n) y
    simp only [LinearMap.comp_apply] at hc; rw [hc, hy]; rfl)

/-- Action of `AbstractSimplicialComplex.simplicialHomologyMap` on a homology class. -/
@[simp] theorem simplicialHomologyMap_mk (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (n : ℕ)
    (x : LinearMap.ker (K.orderedOutBoundary R n)) :
    simplicialHomologyMap R f n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨TauCeti.OrderedSimplicialChain.map R f n x.1,
        LinearMap.mem_ker.mpr (orderedOutBoundary_map_eq_zero R f n x.2)⟩ := rfl

private theorem simplicialHomologyMap_congr {f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (h : f = g) (n : ℕ) : simplicialHomologyMap R f n = simplicialHomologyMap R g n := by
  subst h; rfl

end

/-- The identity simplicial map induces the identity on `SimplicialHomology`. -/
@[simp] theorem simplicialHomologyMap_id {ι : Type u} [LinearOrder ι] (R : Type v) [Ring R]
    (K : AbstractSimplicialComplex ι) (n : ℕ) :
    simplicialHomologyMap R
      (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) n =
      LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [simplicialHomologyMap_mk, LinearMap.id_apply]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (by simp [TauCeti.OrderedSimplicialChain.map_id]))

/-- Composition of simplicial maps induces the composition of maps on `SimplicialHomology`. -/
theorem simplicialHomologyMap_comp {ι : Type u} {κ : Type w} {τ : Type*}
    [LinearOrder ι] [LinearOrder κ] [LinearOrder τ] (R : Type v) [Ring R]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {P : AbstractSimplicialComplex τ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex) (n : ℕ) :
    simplicialHomologyMap R (g.comp f) n =
      (simplicialHomologyMap R g n).comp (simplicialHomologyMap R f n) := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.comp_apply, simplicialHomologyMap_mk]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (by simp [TauCeti.OrderedSimplicialChain.map_comp]))

section
variable {ι : Type u} {κ : Type w} [LinearOrder ι] [LinearOrder κ] (R : Type v) [Ring R]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
  (e : PreAbstractSimplicialComplex.SimplicialEquiv
    K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (n : ℕ)

/-- A simplicial equivalence `e : K ≃ L` induces an `R`-linear isomorphism on `SimplicialHomology`
in every degree `n`. -/
@[expose] def simplicialHomologyEquivOfSimplicialEquiv :
    K.SimplicialHomology R n ≃ₗ[R] L.SimplicialHomology R n :=
  LinearEquiv.ofLinearMap
    (simplicialHomologyMap R e.toSimplicialMap n)
    (simplicialHomologyMap R e.symm.toSimplicialMap n)
    (by
      have hc : e.toSimplicialMap.comp e.symm.toSimplicialMap =
          PreAbstractSimplicialComplex.SimplicialMap.id L.toPreAbstractSimplicialComplex := by
        apply DFunLike.coe_injective; ext x; simp
      rw [← simplicialHomologyMap_comp, simplicialHomologyMap_congr R hc n,
        simplicialHomologyMap_id])
    (by
      have hc : e.symm.toSimplicialMap.comp e.toSimplicialMap =
          PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex := by
        apply DFunLike.coe_injective; ext x; simp
      rw [← simplicialHomologyMap_comp, simplicialHomologyMap_congr R hc n,
        simplicialHomologyMap_id])

/-- Forward evaluation of `simplicialHomologyEquivOfSimplicialEquiv`. -/
@[simp] theorem simplicialHomologyEquivOfSimplicialEquiv_apply (x : K.SimplicialHomology R n) :
    simplicialHomologyEquivOfSimplicialEquiv R e n x =
      simplicialHomologyMap R e.toSimplicialMap n x := rfl

/-- Inverse evaluation of `simplicialHomologyEquivOfSimplicialEquiv`. -/
@[simp] theorem simplicialHomologyEquivOfSimplicialEquiv_symm_apply
    (y : L.SimplicialHomology R n) :
    (simplicialHomologyEquivOfSimplicialEquiv R e n).symm y =
      simplicialHomologyMap R e.symm.toSimplicialMap n y := rfl

end

/-- Vertex-order independence of `SimplicialHomology`. -/
@[expose] def simplicialHomologyOrderEquiv {ι : Type u} (K : AbstractSimplicialComplex ι)
    (o₁ o₂ : LinearOrder ι) (R : Type v) [Ring R] (n : ℕ) :
    @SimplicialHomology ι o₁ K R _ n ≃ₗ[R] @SimplicialHomology ι o₂ K R _ n :=
  @simplicialHomologyEquivOfSimplicialEquiv ι ι o₁ o₂ R _ K K
    (PreAbstractSimplicialComplex.SimplicialEquiv.refl K.toPreAbstractSimplicialComplex) n

/-- A canonical noncomputable linear order on any type `ι` obtained from `WellOrderingRel`. -/
@[expose, instance_reducible] def canonicalLinearOrder (ι : Type u) : LinearOrder ι :=
  @linearOrderOfSTO ι WellOrderingRel _ (Classical.decRel WellOrderingRel)

end HomologyMap

/-! ### 2. Augmentation, canonical `ReducedSimplicialHomology` bridges, and augmented homology -/

section ReducedHomology
section
variable {ι : Type u} (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]

/-- The scalar augmentation map `ε : C₀(K; R) →ₗ[R] R` summing the coefficients of a `0`-chain. -/
@[expose] def orderedAugmentation : TauCeti.OrderedSimplicialChain K R 0 →ₗ[R] R :=
  Finsupp.linearCombination R fun _ ↦ 1

/-- Definitional equation for `AbstractSimplicialComplex.orderedAugmentation`. -/
theorem orderedAugmentation_def :
    K.orderedAugmentation R = Finsupp.linearCombination R fun _ ↦ (1 : R) := rfl

/-- Evaluation of `orderedAugmentation` on a single `0`-cell multiple. -/
@[simp, grind =] theorem orderedAugmentation_single (c : RealizationCell K 0) (r : R) :
    K.orderedAugmentation R (Finsupp.single c r) = r := by
  rw [orderedAugmentation_def, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

end

/-- The augmentation vanishes on `1`-boundaries. -/
theorem orderedAugmentation_comp_boundary {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    K.orderedAugmentation R ∘ₗ TauCeti.OrderedSimplicialChain.boundary (K := K) R 0 = 0 :=
  TauCeti.OrderedSimplicialChain.augmentation_comp_boundary R

/-- Simplicial maps commute with the augmentation in degree `0`. -/
theorem orderedAugmentation_comp_map {ι : Type u} {κ : Type w} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ} (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    L.orderedAugmentation R ∘ₗ TauCeti.OrderedSimplicialChain.map R f 0 =
      K.orderedAugmentation R := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply,
    TauCeti.OrderedSimplicialChain.map_single, one_smul]
  have hf : f ∘ c.vertexEmbedding =
      (RealizationCell.vertex L (f (c.vertexEmbedding 0))).vertexEmbedding := by
    ext i; rw [Fin.fin_one_eq_zero i, Function.comp_apply, RealizationCell.vertexEmbedding_vertex]
  rw [hf, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding,
    orderedAugmentation_single, orderedAugmentation_single]

section
variable {ι : Type u} (K : AbstractSimplicialComplex ι) [LinearOrder ι] (R : Type v) [Ring R]

/-- The kernel of `K.augmentedChainBoundary R 0` coincides with the kernel of the scalar
augmentation `K.orderedAugmentation R`. -/
theorem ker_augmentedChainBoundary_zero :
    LinearMap.ker (PaperLib.AbstractSimplicialComplex.augmentedChainBoundary K R 0) =
      LinearMap.ker (K.orderedAugmentation R) := by
  ext z
  simp only [LinearMap.mem_ker, PaperLib.AbstractSimplicialComplex.augmentedChainBoundary_zero,
    orderedAugmentation_def]
  let eU : (PUnit.{u + 1} →₀ R) ≃ₗ[R] R := Finsupp.uniqueLinearEquiv R R PUnit.unit
  have hcomp : eU.toLinearMap.comp
        (Finsupp.linearCombination R
          fun _ : K.RealizationCell 0 ↦ Finsupp.single PUnit.unit (1 : R)) =
      Finsupp.linearCombination R (fun _ : K.RealizationCell 0 ↦ (1 : R)) := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp [eU]
  rw [← hcomp, LinearMap.comp_apply]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ eU.injective (h.trans (map_zero _).symm)⟩

/-- Canonical `R`-linear isomorphism between degree-`0` canonical `K.ReducedSimplicialHomology R 0`
and the concrete quotient `ker (K.orderedAugmentation R) / im ∂₀`. -/
def reducedSimplicialHomologyZeroEquivAugQuot :
    PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R 0 ≃ₗ[R]
      LinearMap.ker (K.orderedAugmentation R) ⧸
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0)).comap
          (LinearMap.ker (K.orderedAugmentation R)).subtype :=
  (PaperLib.AbstractSimplicialComplex.reducedSimplicialHomologyEquivQuotient K R 0).trans
    (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (K.ker_augmentedChainBoundary_zero R)) (by
      ext ⟨z, hz⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        PaperLib.AbstractSimplicialComplex.augmentedChainBoundary_succ]
      constructor
      · rintro ⟨x, hx, hxz⟩
        have hval : x.1 = z := congrArg Subtype.val hxz
        exact hval ▸ hx
      · intro h
        exact ⟨⟨z, (K.ker_augmentedChainBoundary_zero R).symm ▸ hz⟩, h, rfl⟩))

/-- Canonical `R`-linear isomorphism identifying positive-degree canonical
`K.ReducedSimplicialHomology R (n + 1)` with ordinary `K.SimplicialHomology R (n + 1)`. -/
def reducedSimplicialHomologySuccEquiv (n : ℕ) :
    PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R (n + 1) ≃ₗ[R]
      K.SimplicialHomology R (n + 1) :=
  PaperLib.AbstractSimplicialComplex.reducedSimplicialHomologyEquivQuotient K R (n + 1)

/-- Augmented simplicial homology `\tilde{H}_k(K; R)` indexed by `k : ℤ`, built directly on
canonical `K.ReducedSimplicialHomology R n` in nonnegative degrees. -/
@[expose] def augmentedSimplicialHomology : ℤ → Type (max u v)
  | Int.ofNat n => PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R n
  | Int.negSucc 0 => ULift.{u} (R ⧸ LinearMap.range (K.orderedAugmentation R))
  | Int.negSucc (_ + 1) => PUnit.{max u v + 1}

/-- Additive commutative group structure on `augmentedSimplicialHomology`. -/
instance instAddCommGroupAugmentedSimplicialHomology :
    (k : ℤ) → AddCommGroup (K.augmentedSimplicialHomology R k)
  | Int.ofNat n =>
    inferInstanceAs
      (AddCommGroup (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R n))
  | Int.negSucc 0 =>
    inferInstanceAs (AddCommGroup (ULift.{u} (R ⧸ LinearMap.range (K.orderedAugmentation R))))
  | Int.negSucc (_ + 1) => inferInstanceAs (AddCommGroup PUnit.{max u v + 1})

/-- `R`-module structure on `augmentedSimplicialHomology`. -/
instance instModuleAugmentedSimplicialHomology :
    (k : ℤ) → Module R (K.augmentedSimplicialHomology R k)
  | Int.ofNat n =>
    inferInstanceAs
      (Module R (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R n))
  | Int.negSucc 0 =>
    inferInstanceAs (Module R (ULift.{u} (R ⧸ LinearMap.range (K.orderedAugmentation R))))
  | Int.negSucc (_ + 1) => inferInstanceAs (Module R PUnit.{max u v + 1})

/-- In nonnegative integer degrees, `augmentedSimplicialHomology` is canonical
`ReducedSimplicialHomology`. -/
@[simp] theorem augmentedSimplicialHomology_ofNat (n : ℕ) :
    K.augmentedSimplicialHomology R n =
      PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R n := rfl

/-- Canonical `R`-linear isomorphism between `K.augmentedSimplicialHomology R (-1)` and
`R ⧸ LinearMap.range (K.orderedAugmentation R)`. -/
@[expose] def augmentedSimplicialHomologyNegOneEquiv :
    K.augmentedSimplicialHomology R (-1) ≃ₗ[R]
      R ⧸ LinearMap.range (K.orderedAugmentation R) := ULift.moduleEquiv

/-- On a nonempty vertex type, the degree-`(-1)` augmented homology vanishes. -/
theorem subsingleton_augmentedSimplicialHomology_neg_one [Nonempty ι] :
    Subsingleton (K.augmentedSimplicialHomology R (-1)) := by
  obtain ⟨v₀⟩ := ‹Nonempty ι›
  have hr : LinearMap.range (K.orderedAugmentation R) = ⊤ := eq_top_iff.mpr fun r _ ↦
    ⟨Finsupp.single (RealizationCell.vertex K v₀) r, K.orderedAugmentation_single R _ r⟩
  have hs : Subsingleton (R ⧸ LinearMap.range (K.orderedAugmentation R)) := by
    rw [hr]; infer_instance
  exact (K.augmentedSimplicialHomologyNegOneEquiv R).toEquiv.subsingleton

/-- Below degree `-1`, augmented homology is `Subsingleton`. -/
theorem subsingleton_augmentedSimplicialHomology_of_lt_neg_one {k : ℤ} (hk : k < -1) :
    Subsingleton (K.augmentedSimplicialHomology R k) := by
  cases k with
  | ofNat n => change (n : ℤ) < -1 at hk; omega
  | negSucc m =>
    cases m with
    | zero => exact absurd hk (by decide)
    | succ _ => exact ⟨fun _ _ ↦ rfl⟩

/-- Canonical `R`-linear isomorphism identifying `K.SimplicialHomology R 0` with `C₀ / im ∂₀`. -/
@[expose] def simplicialHomologyZeroEquivChainsQuot :
    K.SimplicialHomology R 0 ≃ₗ[R] TauCeti.OrderedSimplicialChain K R 0 ⧸
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0) :=
  let eTop : (LinearMap.ker (K.orderedOutBoundary R 0) : Type (max u v)) ≃ₗ[R]
      TauCeti.OrderedSimplicialChain K R 0 :=
    { toFun := Subtype.val, invFun := fun z ↦ ⟨z, LinearMap.mem_ker.mpr rfl⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  Submodule.Quotient.equiv _ _ eTop (by
    ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eTop,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, LinearMap.mem_ker.mpr rfl⟩, hx, rfl⟩⟩)

/-- Action of `simplicialHomologyZeroEquivChainsQuot` on a `0`-cycle class. -/
@[simp] theorem simplicialHomologyZeroEquivChainsQuot_mk
    (z : LinearMap.ker (K.orderedOutBoundary R 0)) :
    K.simplicialHomologyZeroEquivChainsQuot R (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk z.1 := rfl

/-- Splitting `H₀(K; R) ≃ₗ[R] \tilde{H}₀(K; R) × R` on canonical `ReducedSimplicialHomology`
determined by a base vertex `v₀ : ι`. -/
def simplicialHomologyZeroSplitting (v₀ : ι) :
    K.SimplicialHomology R 0 ≃ₗ[R]
      PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R 0 × R :=
  let c₀ : RealizationCell K 0 := RealizationCell.vertex K v₀
  let e₀ : TauCeti.OrderedSimplicialChain K R 0 := Finsupp.single c₀ 1
  let ε := K.orderedAugmentation R
  let B := LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0)
  let hB : B ≤ LinearMap.ker ε :=
    LinearMap.range_le_ker_iff.mpr (K.orderedAugmentation_comp_boundary R)
  let p : TauCeti.OrderedSimplicialChain K R 0 →ₗ[R] LinearMap.ker ε :=
    { toFun := fun z ↦ ⟨z - ε z • e₀, by
        rw [LinearMap.mem_ker, map_sub, map_smul, K.orderedAugmentation_single R c₀ 1,
          smul_eq_mul, mul_one, sub_self]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by
        rw [Submodule.coe_add]; simp only [map_add, add_smul]; abel)
      map_smul' := fun _ _ ↦ Subtype.ext (by
        rw [RingHom.id_apply, SetLike.val_smul]
        simp only [map_smul, smul_sub, smul_eq_mul, mul_smul]) }
  let H₀ := LinearMap.ker ε ⧸ B.comap (LinearMap.ker ε).subtype
  let toF : (TauCeti.OrderedSimplicialChain K R 0 ⧸ B) →ₗ[R] H₀ × R :=
    LinearMap.prod (Submodule.mapQ B (B.comap (LinearMap.ker ε).subtype) p fun z hz ↦ by
      change (p z).1 ∈ B; simpa [p, LinearMap.mem_ker.mp (hB hz)] using hz) (Submodule.liftQ B ε hB)
  let invF : H₀ × R →ₗ[R] (TauCeti.OrderedSimplicialChain K R 0 ⧸ B) :=
    LinearMap.coprod
      (Submodule.mapQ (B.comap (LinearMap.ker ε).subtype) B (LinearMap.ker ε).subtype le_rfl)
      (LinearMap.toSpanSingleton R (TauCeti.OrderedSimplicialChain K R 0 ⧸ B)
        (Submodule.Quotient.mk e₀))
  let eQuot : (TauCeti.OrderedSimplicialChain K R 0 ⧸ B) ≃ₗ[R] H₀ × R :=
    LinearEquiv.ofLinearMap toF invF
      (by
        refine LinearMap.ext fun q ↦ ?_; rcases q with ⟨x, r⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (B.comap (LinearMap.ker ε).subtype) x
        rw [LinearMap.comp_apply, LinearMap.id_apply]; dsimp [toF, invF]; apply Prod.ext
        · change Submodule.mapQ B _ p _ (Submodule.mapQ _ B _ _ (Submodule.Quotient.mk x) +
            r • Submodule.Quotient.mk e₀) = Submodule.Quotient.mk x
          rw [Submodule.mapQ_apply, Submodule.coe_subtype, ← Submodule.Quotient.mk_smul,
            ← Submodule.Quotient.mk_add, Submodule.mapQ_apply]
          exact congrArg Submodule.Quotient.mk
            (Subtype.ext (by simp [p, e₀, ε, LinearMap.mem_ker.mp x.2]))
        · change Submodule.liftQ B ε hB (Submodule.mapQ _ B _ _ (Submodule.Quotient.mk x) +
            r • Submodule.Quotient.mk e₀) = r
          rw [Submodule.mapQ_apply, Submodule.coe_subtype, ← Submodule.Quotient.mk_smul,
            ← Submodule.Quotient.mk_add, Submodule.liftQ_apply]
          simp [ε, e₀, LinearMap.mem_ker.mp x.2])
      (by
        refine LinearMap.ext fun z ↦ ?_; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective B z
        rw [LinearMap.comp_apply, LinearMap.id_apply]; dsimp [toF, invF]
        change Submodule.mapQ _ B _ _ (Submodule.mapQ B _ p _ (Submodule.Quotient.mk z)) +
          Submodule.liftQ B ε hB (Submodule.Quotient.mk z) • Submodule.Quotient.mk e₀ =
          Submodule.Quotient.mk z
        rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.liftQ_apply,
          ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk (sub_add_cancel z (ε z • e₀)))
  ((K.simplicialHomologyZeroEquivChainsQuot R).trans eQuot).trans
    ((K.reducedSimplicialHomologyZeroEquivAugQuot R).symm.prodCongr (LinearEquiv.refl R R))

/-- The second component of `simplicialHomologyZeroSplitting` on a `0`-cycle class equals its
augmentation. -/
@[simp] theorem snd_simplicialHomologyZeroSplitting_mk (v₀ : ι)
    (z : LinearMap.ker (K.orderedOutBoundary R 0)) :
    (K.simplicialHomologyZeroSplitting R v₀ (Submodule.Quotient.mk z)).2 =
      K.orderedAugmentation R z.1 := by rfl

end

section
variable {ι : Type u} {κ : Type w} [LinearOrder ι] [LinearOrder κ] (R : Type v) [Ring R]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- Simplicial maps preserve cycles of `orderedAugmentation`. -/
theorem orderedAugmentation_map_eq_zero (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {z : TauCeti.OrderedSimplicialChain K R 0}
    (hz : z ∈ LinearMap.ker (K.orderedAugmentation R)) :
    L.orderedAugmentation R (TauCeti.OrderedSimplicialChain.map R f 0 z) = 0 := by
  have hc := LinearMap.congr_fun (orderedAugmentation_comp_map R f) z
  simp only [LinearMap.comp_apply] at hc; rw [hc]; exact LinearMap.mem_ker.mp hz

private def reducedHomologyZeroAugMap (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    (LinearMap.ker (K.orderedAugmentation R) ⧸
      (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0)).comap
        (LinearMap.ker (K.orderedAugmentation R)).subtype) →ₗ[R]
    (LinearMap.ker (L.orderedAugmentation R) ⧸
      (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := L) R 0)).comap
        (LinearMap.ker (L.orderedAugmentation R)).subtype) :=
  let cm : LinearMap.ker (K.orderedAugmentation R) →ₗ[R]
      LinearMap.ker (L.orderedAugmentation R) :=
    { toFun := fun x ↦ ⟨TauCeti.OrderedSimplicialChain.map R f 0 x.1,
        LinearMap.mem_ker.mpr (orderedAugmentation_map_eq_zero R f x.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  Submodule.mapQ _ _ cm (by
    rintro ⟨x, _⟩ ⟨y, hy⟩; refine ⟨TauCeti.OrderedSimplicialChain.map R f 1 y, ?_⟩
    have hc := LinearMap.congr_fun (TauCeti.OrderedSimplicialChain.boundary_comp_map f 0) y
    simp only [LinearMap.comp_apply] at hc; rw [hc, hy]; rfl)

/-- The `R`-linear map on canonical `n`-th `ReducedSimplicialHomology` induced by an arbitrary
simplicial map `f : K → L` across arbitrary vertex universes. -/
def reducedSimplicialHomologyMap (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    (n : ℕ) →
      PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R n →ₗ[R]
        PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology L R n
  | 0 =>
    (L.reducedSimplicialHomologyZeroEquivAugQuot R).symm.toLinearMap.comp
      ((reducedHomologyZeroAugMap R f).comp
        (K.reducedSimplicialHomologyZeroEquivAugQuot R).toLinearMap)
  | n + 1 =>
    (L.reducedSimplicialHomologySuccEquiv R n).symm.toLinearMap.comp
      ((simplicialHomologyMap R f (n + 1)).comp
        (K.reducedSimplicialHomologySuccEquiv R n).toLinearMap)

private theorem reducedSimplicialHomologyMap_congr
    {f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (h : f = g) (n : ℕ) :
    reducedSimplicialHomologyMap R f n = reducedSimplicialHomologyMap R g n := by subst h; rfl

end

/-- The identity simplicial map induces the identity on `ReducedSimplicialHomology`. -/
@[simp] theorem reducedSimplicialHomologyMap_id {ι : Type u} [LinearOrder ι]
    (R : Type v) [Ring R] (K : AbstractSimplicialComplex ι) :
    (n : ℕ) → reducedSimplicialHomologyMap R
      (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) n =
      LinearMap.id
  | 0 => by
    refine LinearMap.ext fun x ↦ ?_
    simp only [reducedSimplicialHomologyMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.id_apply]
    have hq : reducedHomologyZeroAugMap R
        (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
        (K.reducedSimplicialHomologyZeroEquivAugQuot R x) =
        K.reducedSimplicialHomologyZeroEquivAugQuot R x := by
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _
        (K.reducedSimplicialHomologyZeroEquivAugQuot R x)
      rw [← hy]; simp only [reducedHomologyZeroAugMap]
      exact congrArg Submodule.Quotient.mk
        (Subtype.ext (by simp [TauCeti.OrderedSimplicialChain.map_id]))
    rw [hq, LinearEquiv.symm_apply_apply]
  | n + 1 => by
    refine LinearMap.ext fun x ↦ ?_
    simp only [reducedSimplicialHomologyMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      simplicialHomologyMap_id, LinearMap.id_apply, LinearEquiv.symm_apply_apply]

/-- Composition of simplicial maps induces the composition on `ReducedSimplicialHomology`. -/
theorem reducedSimplicialHomologyMap_comp {ι : Type u} {κ : Type w} {τ : Type*}
    [LinearOrder ι] [LinearOrder κ] [LinearOrder τ] (R : Type v) [Ring R]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {P : AbstractSimplicialComplex τ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex) :
    (n : ℕ) → reducedSimplicialHomologyMap R (g.comp f) n =
      (reducedSimplicialHomologyMap R g n).comp (reducedSimplicialHomologyMap R f n)
  | 0 => by
    refine LinearMap.ext fun x ↦ ?_
    simp only [reducedSimplicialHomologyMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    congr 1
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _
      (K.reducedSimplicialHomologyZeroEquivAugQuot R x)
    rw [← hy]; simp only [reducedHomologyZeroAugMap]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (by simp [TauCeti.OrderedSimplicialChain.map_comp]))
  | n + 1 => by
    refine LinearMap.ext fun x ↦ ?_
    simp only [reducedSimplicialHomologyMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, simplicialHomologyMap_comp]

section
variable {ι : Type u} {κ : Type w} [LinearOrder ι] [LinearOrder κ] (R : Type v) [Ring R]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
  (e : PreAbstractSimplicialComplex.SimplicialEquiv
    K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (n : ℕ)

/-- A simplicial equivalence `e : K ≃ L` induces an `R`-linear isomorphism on canonical
`ReducedSimplicialHomology` in every degree `n` across arbitrary vertex universes. -/
def reducedSimplicialHomologyEquivOfSimplicialEquiv :
    PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R n ≃ₗ[R]
      PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology L R n :=
  LinearEquiv.ofLinearMap
    (reducedSimplicialHomologyMap R e.toSimplicialMap n)
    (reducedSimplicialHomologyMap R e.symm.toSimplicialMap n)
    (by
      have hc : e.toSimplicialMap.comp e.symm.toSimplicialMap =
          PreAbstractSimplicialComplex.SimplicialMap.id L.toPreAbstractSimplicialComplex := by
        apply DFunLike.coe_injective; ext x; simp
      rw [← reducedSimplicialHomologyMap_comp, reducedSimplicialHomologyMap_congr R hc n,
        reducedSimplicialHomologyMap_id])
    (by
      have hc : e.symm.toSimplicialMap.comp e.toSimplicialMap =
          PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex := by
        apply DFunLike.coe_injective; ext x; simp
      rw [← reducedSimplicialHomologyMap_comp, reducedSimplicialHomologyMap_congr R hc n,
        reducedSimplicialHomologyMap_id])

/-- Forward evaluation of `reducedSimplicialHomologyEquivOfSimplicialEquiv`. -/
@[simp] theorem reducedSimplicialHomologyEquivOfSimplicialEquiv_apply
    (x : PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R n) :
    reducedSimplicialHomologyEquivOfSimplicialEquiv R e n x =
      reducedSimplicialHomologyMap R e.toSimplicialMap n x := by rfl

/-- Inverse evaluation of `reducedSimplicialHomologyEquivOfSimplicialEquiv`. -/
@[simp] theorem reducedSimplicialHomologyEquivOfSimplicialEquiv_symm_apply
    (y : PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology L R n) :
    (reducedSimplicialHomologyEquivOfSimplicialEquiv R e n).symm y =
      reducedSimplicialHomologyMap R e.symm.toSimplicialMap n y := by rfl

end

/-- Vertex-order independence of canonical `ReducedSimplicialHomology`. -/
def reducedSimplicialHomologyOrderEquiv {ι : Type u} (K : AbstractSimplicialComplex ι)
    (o₁ o₂ : LinearOrder ι) (R : Type v) [Ring R] (n : ℕ) :
    @PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology ι o₁ K R _ n ≃ₗ[R]
      @PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology ι o₂ K R _ n :=
  @reducedSimplicialHomologyEquivOfSimplicialEquiv ι ι o₁ o₂ R _ K K
    (PreAbstractSimplicialComplex.SimplicialEquiv.refl K.toPreAbstractSimplicialComplex) n

end ReducedHomology

end AbstractSimplicialComplex
