/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.PreTannakian.CommFrobeniusAlg
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Representation

/-!
# Orthogonal Hopf Group Partitions and Constant-Group Comodule Equivalence

This module introduces orthogonal Hopf group partitions of commutative Hopf algebras together with
their exact `k`-linear braided strong monoidal functors `FDRep k G ⥤ TauCeti.FGComoduleCat k H`,
and proves the unconditional symmetric monoidal equivalence
`FDRep k G ≌ TauCeti.FGComoduleCat k (TauCeti.ConstantGroup.coordinateRing k G)` for every finite
group `G`.

## Main declarations

* `CategoryTheory.OrthogonalHopfGroupPartition`: an orthogonal family `{p_g}_{g ∈ G}` of
  idempotents in a commutative Hopf `k`-algebra `H` summing to `1` and transforming under `Δ`,
  `ε`, and `S` like the indicator functions of a finite group `G`.
* `CategoryTheory.OrthogonalHopfGroupPartition.comapOfInjective`: restriction along an injective
  group homomorphism `ι : K →* G` whose image contains the support of `P`.
* `CategoryTheory.OrthogonalHopfGroupPartition.toFGComoduleCat`: the exact `k`-linear braided
  strong monoidal functor `FDRep k G ⥤ TauCeti.FGComoduleCat k H`.
* `CategoryTheory.ConstantGroup.deltaPartition`,
  `CategoryTheory.ConstantGroup.fdRepEquivFGComoduleCat`,
  `CategoryTheory.ConstantGroup.finiteType_coordinateRing`: unconditional `k`-linear braided strong
  monoidal equivalence `FDRep k G ≌ TauCeti.FGComoduleCat k (coordinateRing k G)` and finite-type
  property of `coordinateRing k G`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory SymmetricCategory
open TauCeti
open scoped TensorProduct BigOperators PaperLib.CategoryTheory

universe u v w

namespace CategoryTheory

section OrthogonalPartition

/-- An orthogonal Hopf group partition of a commutative Hopf `k`-algebra `H` indexed by a finite
group `G`: pairwise orthogonal idempotents `{p_g}_{g ∈ G}` in `H` summing to `1` and transforming
under comultiplication, counit, and antipode like indicator functions of `G`. -/
structure OrthogonalHopfGroupPartition (k : Type u) [Field k] (H : Type v) [CommRing H]
    [HopfAlgebra k H] (G : Type w) [Group G] [Fintype G] [DecidableEq G] where
  /-- The partition element `p_g ∈ H` attached to `g ∈ G`. -/
  p : G → H
  /-- The elements `p_g` sum to `1` in `H`. -/
  sum_eq_one : ∑ g : G, p g = 1
  /-- Orthogonality and idempotence: `p g * p h = if g = h then p g else 0`. -/
  mul_eq : ∀ g h : G, p g * p h = if g = h then p g else 0
  /-- Comultiplication formula `Δ(p_g) = ∑ h, p_h ⊗ p_{h⁻¹ * g}`. -/
  comul_eq : ∀ g : G, Coalgebra.comul (R := k) (p g) = ∑ h : G, p h ⊗ₜ[k] p (h⁻¹ * g)
  /-- Counit formula `ε(p_g) = δ_{g, 1}`. -/
  counit_eq : ∀ g : G, Coalgebra.counit (R := k) (p g) = if g = 1 then 1 else 0
  /-- Antipode formula `S(p_g) = p_{g⁻¹}`. -/
  antipode_eq : ∀ g : G, HopfAlgebra.antipode k (p g) = p g⁻¹

namespace OrthogonalHopfGroupPartition

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable {G : Type w} [Group G] [Fintype G] [DecidableEq G]

/-- Restricting an orthogonal Hopf group partition along an injective group homomorphism
`ι : K →* G` whose image contains the support of `P` (i.e. `P.p g = 0` for `g ∉ range ι`). -/
@[expose] def comapOfInjective {K : Type*} [Group K] [Fintype K] [DecidableEq K]
    (P : OrthogonalHopfGroupPartition k H G) (ι : K →* G) (hι : Function.Injective ι)
    (hsupp : ∀ g : G, g ∉ Set.range ι → P.p g = 0) :
    OrthogonalHopfGroupPartition k H K where
  p a := P.p (ι a)
  sum_eq_one := by
    rw [← P.sum_eq_one, ← Finset.sum_subset (Finset.subset_univ (Finset.image ι Finset.univ))]
    · exact (Finset.sum_image (fun a _ b _ h ↦ hι h)).symm
    · intro g _ hg
      apply hsupp
      rintro ⟨a, rfl⟩
      exact hg (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
  mul_eq a b := by
    rw [P.mul_eq]
    by_cases h : a = b
    · subst h; simp
    · simp [h, hι.ne h]
  comul_eq a := by
    rw [P.comul_eq (ι a)]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image ι Finset.univ))]
    · rw [Finset.sum_image (fun x _ y _ h ↦ hι h)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← map_inv, ← map_mul]
    · intro g _ hg
      have h0 : P.p g = 0 := hsupp g fun ⟨b, hb⟩ ↦
        hg (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)
      rw [h0, TensorProduct.zero_tmul]
  counit_eq a := by
    rw [P.counit_eq (ι a)]
    by_cases h : a = 1
    · subst h; simp
    · have hne : ι a ≠ 1 := by
        intro heq
        exact h (hι (heq.trans (map_one ι).symm))
      simp [h, hne]
  antipode_eq a := by
    rw [P.antipode_eq (ι a), map_inv]

@[simp]
theorem comapOfInjective_p {K : Type*} [Group K] [Fintype K] [DecidableEq K]
    (P : OrthogonalHopfGroupPartition k H G) (ι : K →* G) (hι : Function.Injective ι)
    (hsupp : ∀ g : G, g ∉ Set.range ι → P.p g = 0) (a : K) :
    (P.comapOfInjective ι hι hsupp).p a = P.p (ι a) := by rfl

/-- The `k`-linear right `H`-coaction `v ↦ ∑ g, ρ g v ⊗ p_g` on a representation `V : FDRep k G`.
-/
noncomputable def repCoact (P : OrthogonalHopfGroupPartition k H G) (V : FDRep.{u} k G) :
    V →ₗ[k] V ⊗[k] H :=
  ∑ g : G, (TensorProduct.mk k V H).flip (P.p g) ∘ₗ V.ρ g

@[simp]
theorem repCoact_apply (P : OrthogonalHopfGroupPartition k H G) (V : FDRep.{u} k G) (v : V) :
    P.repCoact V v = ∑ g : G, V.ρ g v ⊗ₜ[k] P.p g := by
  simp [repCoact]

/-- Right `H`-comodule structure on the carrier of `V : FDRep k G` induced by `P`. -/
@[expose, instance_reducible]
noncomputable def repComodule (P : OrthogonalHopfGroupPartition k H G) (V : FDRep.{u} k G) :
    Comodule k H V where
  coact := P.repCoact V
  coassoc := by
    ext v
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, repCoact_apply,
      map_sum, LinearMap.rTensor_tmul, TensorProduct.sum_tmul, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, P.comul_eq, TensorProduct.tmul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun g h ↦ V.ρ g v ⊗ₜ[k] (P.p h ⊗ₜ[k] P.p (h⁻¹ * g)))]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft h)
      (fun g ↦ V.ρ g v ⊗ₜ[k] (P.p h ⊗ₜ[k] P.p (h⁻¹ * g)))]
    simp
  lTensor_counit_comp_coact := by
    ext v
    simp only [LinearMap.coe_comp, Function.comp_apply, repCoact_apply, map_sum,
      LinearMap.lTensor_tmul, P.counit_eq, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single 1 (fun g _ hg ↦ by simp [hg]) (by simp)]
    simp

/-- The object of `FGComoduleCat k H` obtained by equipping `V : FDRep k G` with `P.repComodule V`.
-/
@[expose] noncomputable def toObj (P : OrthogonalHopfGroupPartition k H G) (V : FDRep.{u} k G) :
    FGComoduleCat.{u, v, u} k H :=
  let _ : Comodule k H V := P.repComodule V
  FGComoduleCat.of (R := k) (C := H) V

/-- Morphisms in `FGComoduleCat k H` are determined by their underlying `k`-linear maps. -/
private lemma fgComoduleCat_hom_ext {M N : FGComoduleCat.{u, v, u} k H} {f g : M ⟶ N}
    (h : f.hom.toLinearMap = g.hom.toLinearMap) : f = g :=
  InducedCategory.hom_ext (Comodule.Hom.ext (LinearMap.congr_fun h))

/-- The exact `k`-linear braided strong monoidal functor `FDRep k G ⥤ FGComoduleCat k H` induced by
an orthogonal Hopf group partition `P`. -/
@[expose] noncomputable def toFGComoduleCat (P : OrthogonalHopfGroupPartition k H G) :
    FDRep.{u} k G ⥤ FGComoduleCat.{u, v, u} k H where
  obj V := P.toObj V
  map {V W} f :=
    let _ : Comodule k H V := P.repComodule V
    let _ : Comodule k H W := P.repComodule W
    FGComoduleCat.ofHom
      { toLinearMap := f.hom.hom.hom
        map_coact := by
          ext v
          change (TensorProduct.map f.hom.hom.hom LinearMap.id) (P.repCoact V v) =
            P.repCoact W (f.hom.hom.hom v)
          simp only [repCoact_apply, map_sum, TensorProduct.map_tmul, LinearMap.id_apply]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hc := LinearMap.congr_fun (congrArg (fun φ : V.V ⟶ W.V ↦ φ.hom.hom) (f.comm g)) v
          exact congrArg (· ⊗ₜ[k] P.p g) hc }
  map_id _ := by exact fgComoduleCat_hom_ext rfl
  map_comp _ _ := by exact fgComoduleCat_hom_ext rfl

/-- `P.toFGComoduleCat` followed by forgetting to `ModuleCat k` is naturally isomorphic to
forgetting `FDRep k G` to `ModuleCat k`. -/
noncomputable def toFGComoduleCatCompForget₂Iso (P : OrthogonalHopfGroupPartition k H G) :
    P.toFGComoduleCat ⋙ forget₂ (FGComoduleCat.{u, v, u} k H) (ModuleCat.{u} k) ≅
      Action.forget (FGModuleCat.{u} k) G ⋙ forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun V ↦
      LinearEquiv.toModuleIso
        (X₁ := (forget₂ (FGComoduleCat.{u, v, u} k H) (ModuleCat.{u} k)).obj (P.toObj V))
        (X₂ := (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj V.V)
        (LinearEquiv.refl k V))
    (fun _ ↦ by
      apply ModuleCat.hom_ext
      ext v
      rfl)

instance instAdditiveToFGComoduleCat (P : OrthogonalHopfGroupPartition k H G) :
    P.toFGComoduleCat.Additive where
  map_add := by
    intro V W f g
    exact fgComoduleCat_hom_ext rfl

instance instLinearToFGComoduleCat (P : OrthogonalHopfGroupPartition k H G) :
    P.toFGComoduleCat.Linear k where
  map_smul := by
    intro V W f c
    exact fgComoduleCat_hom_ext rfl

/-- The monoidal structure isomorphism `P.toObj V ⊗ P.toObj W ≅ P.toObj (V ⊗ W)`. -/
@[expose] noncomputable def toFGComoduleCatμIso (P : OrthogonalHopfGroupPartition k H G)
    (V W : FDRep.{u} k G) :
    P.toFGComoduleCat.obj V ⊗ P.toFGComoduleCat.obj W ≅ P.toFGComoduleCat.obj (V ⊗ W) :=
  FGComoduleCat.isoOfLinearEquiv (R := k) (C := H)
    (M := P.toFGComoduleCat.obj V ⊗ P.toFGComoduleCat.obj W)
    (N := P.toFGComoduleCat.obj (V ⊗ W))
    (LinearEquiv.refl k (V ⊗[k] W)) <| by
    let _ : Comodule k H V := P.repComodule V
    let _ : Comodule k H W := P.repComodule W
    have h : TensorProduct.map (LinearEquiv.refl k (V ⊗[k] W)).toLinearMap
          (LinearMap.id : H →ₗ[k] H) ∘ₗ
          Comodule.tensorCoact (R := k) (C := H) (M := V) (N := W) =
        P.repCoact (V ⊗ W) ∘ₗ (LinearEquiv.refl k (V ⊗[k] W)).toLinearMap := by
      refine TensorProduct.ext' fun v w ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
        LinearMap.id_apply, Comodule.tensorCoact_tmul]
      change Comodule.tensorCombine (R := k) (C := H) (M := V) (N := W)
          (P.repCoact V v ⊗ₜ[k] P.repCoact W w) =
        P.repCoact (V ⊗ W) (v ⊗ₜ[k] w)
      simp only [repCoact_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
        Comodule.tensorCombine_tmul_tmul, P.mul_eq]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.sum_eq_single g]
      · simp only [ite_true]
        rfl
      · intro h _ hhg
        simp only [hhg, ↓reduceIte, TensorProduct.tmul_zero]
      · intro hg; exact absurd (Finset.mem_univ g) hg
    exact h

/-- The unit isomorphism `𝟙_ (FGComoduleCat k H) ≅ P.toFGComoduleCat.obj (𝟙_ (FDRep k G))`. -/
@[expose] noncomputable def toFGComoduleCatεIso (P : OrthogonalHopfGroupPartition k H G) :
    𝟙_ (FGComoduleCat.{u, v, u} k H) ≅ P.toFGComoduleCat.obj (𝟙_ (FDRep.{u} k G)) :=
  FGComoduleCat.isoOfLinearEquiv (R := k) (C := H)
    (M := 𝟙_ (FGComoduleCat.{u, v, u} k H))
    (N := P.toFGComoduleCat.obj (𝟙_ (FDRep.{u} k G)))
    (LinearEquiv.refl k k) <| by
    ext1
    simp only [LinearMap.comp_apply]
    change (1 : k) ⊗ₜ[k] (1 : H) = P.repCoact (𝟙_ (FDRep.{u} k G)) (1 : k)
    rw [P.repCoact_apply]
    change (1 : k) ⊗ₜ[k] (1 : H) = ∑ g : G, (1 : k) ⊗ₜ[k] P.p g
    rw [← TensorProduct.tmul_sum, P.sum_eq_one]

/-- `P.toFGComoduleCat` is a strong monoidal functor. -/
noncomputable instance instMonoidalToFGComoduleCat (P : OrthogonalHopfGroupPartition k H G) :
    P.toFGComoduleCat.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := P.toFGComoduleCatεIso
      μIso V W := P.toFGComoduleCatμIso V W
      μIso_hom_natural_left f W := by
        exact fgComoduleCat_hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
      μIso_hom_natural_right V g := by
        exact fgComoduleCat_hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
      associativity V W Z := by
        refine fgComoduleCat_hom_ext (TensorProduct.ext_threefold fun v w z ↦ ?_)
        change (P.toFGComoduleCat.map (α_ V W Z).hom)
            ((P.toFGComoduleCatμIso (V ⊗ W) Z).hom
              (((P.toFGComoduleCatμIso V W).hom ▷ P.toFGComoduleCat.obj Z)
                (v ⊗ₜ[k] w ⊗ₜ[k] z))) =
          (P.toFGComoduleCatμIso V (W ⊗ Z)).hom
            ((P.toFGComoduleCat.obj V ◁ (P.toFGComoduleCatμIso W Z).hom)
              ((α_ (P.toFGComoduleCat.obj V) (P.toFGComoduleCat.obj W)
                (P.toFGComoduleCat.obj Z)).hom (v ⊗ₜ[k] w ⊗ₜ[k] z)))
        rw [FGComoduleCat.associator_hom_apply]
        exact TensorProduct.assoc_tmul (v : V.V) (w : W.V) (z : Z.V)
      left_unitality V := by
        refine fgComoduleCat_hom_ext (TensorProduct.ext' fun c v ↦ ?_)
        change (λ_ (P.toFGComoduleCat.obj V)).hom (c ⊗ₜ[k] v) =
          (P.toFGComoduleCat.map (λ_ V).hom)
            ((P.toFGComoduleCatμIso (𝟙_ (FDRep.{u} k G)) V).hom
              ((P.toFGComoduleCatεIso.hom ▷ P.toFGComoduleCat.obj V) (c ⊗ₜ[k] v)))
        rw [FGComoduleCat.leftUnitor_hom_apply]
        exact (TensorProduct.lid_tmul (v : V.V) c).symm
      right_unitality V := by
        refine fgComoduleCat_hom_ext (TensorProduct.ext' fun v c ↦ ?_)
        change (ρ_ (P.toFGComoduleCat.obj V)).hom (v ⊗ₜ[k] c) =
          (P.toFGComoduleCat.map (ρ_ V).hom)
            ((P.toFGComoduleCatμIso V (𝟙_ (FDRep.{u} k G))).hom
              ((P.toFGComoduleCat.obj V ◁ P.toFGComoduleCatεIso.hom) (v ⊗ₜ[k] c)))
        rw [FGComoduleCat.rightUnitor_hom_apply]
        exact (TensorProduct.rid_tmul (v : V.V) c).symm }

/-- `P.toFGComoduleCat` is a braided (symmetric) strong monoidal functor. -/
noncomputable instance instBraidedToFGComoduleCat (P : OrthogonalHopfGroupPartition k H G) :
    P.toFGComoduleCat.Braided where
  braided V W := by
    refine fgComoduleCat_hom_ext (TensorProduct.ext' fun v w ↦ ?_)
    change (P.toFGComoduleCat.map (β_ V W).hom)
        ((P.toFGComoduleCatμIso V W).hom (v ⊗ₜ[k] w)) =
      (P.toFGComoduleCatμIso W V).hom
        ((β_ (P.toFGComoduleCat.obj V) (P.toFGComoduleCat.obj W)).hom (v ⊗ₜ[k] w))
    rw [FGComoduleCat.braiding_hom_apply]
    exact TensorProduct.comm_tmul k V.V W.V v w

theorem μ_toFGComoduleCat_apply (P : OrthogonalHopfGroupPartition k H G)
    (V W : FDRep.{u} k G) (x : V ⊗[k] W) :
    (Functor.LaxMonoidal.μ P.toFGComoduleCat V W).hom.toLinearMap x = x :=
  rfl

theorem ε_toFGComoduleCat_apply (P : OrthogonalHopfGroupPartition k H G) (c : k) :
    (Functor.LaxMonoidal.ε P.toFGComoduleCat).hom.toLinearMap c = c :=
  rfl

theorem δ_toFGComoduleCat_apply (P : OrthogonalHopfGroupPartition k H G)
    (V W : FDRep.{u} k G) (x : V ⊗[k] W) :
    (Functor.OplaxMonoidal.δ P.toFGComoduleCat V W).hom.toLinearMap x = x :=
  rfl

theorem η_toFGComoduleCat_apply (P : OrthogonalHopfGroupPartition k H G) (c : k) :
    (Functor.OplaxMonoidal.η P.toFGComoduleCat).hom.toLinearMap c = c :=
  rfl

private lemma reflectsIsomorphisms_forget₂_moduleCat :
    (forget₂ (FGComoduleCat.{u, v, u} k H) (ModuleCat.{u} k)).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    have hforget : IsIso ((forget (ComoduleCat.{u, v, u} k H)).map f.hom) := by
      have : IsIso ((forget (ModuleCat.{u} k)).map
          ((forget₂ (FGComoduleCat.{u, v, u} k H) (ModuleCat.{u} k)).map f)) := inferInstance
      exact this
    have _ : IsIso ((FGComoduleCat.incl (R := k) (C := H)).map f) :=
      isIso_of_reflects_iso f.hom (forget (ComoduleCat.{u, v, u} k H))
    exact isIso_of_reflects_iso f (FGComoduleCat.incl (R := k) (C := H))

/-- `P.toFGComoduleCat` preserves all finite limits (descended along
`forget₂ _ (ModuleCat k)`). -/
noncomputable instance instPreservesFiniteLimitsToFGComoduleCat
    (P : OrthogonalHopfGroupPartition k H G) :
    PreservesFiniteLimits P.toFGComoduleCat := by
  let U := forget₂ (FGComoduleCat.{u, v, u} k H) (ModuleCat.{u} k)
  have _ : U.ReflectsIsomorphisms := reflectsIsomorphisms_forget₂_moduleCat
  have _ : ReflectsFiniteLimits U :=
    { reflects := fun J _ ↦ reflectsLimitsOfShape_of_reflectsIsomorphisms }
  have _ : PreservesFiniteLimits (P.toFGComoduleCat ⋙ U) :=
    preservesFiniteLimits_of_natIso P.toFGComoduleCatCompForget₂Iso.symm
  exact preservesFiniteLimits_of_reflects_of_preserves P.toFGComoduleCat U

/-- `P.toFGComoduleCat` preserves all finite colimits (descended along
`forget₂ _ (ModuleCat k)`). -/
noncomputable instance instPreservesFiniteColimitsToFGComoduleCat
    (P : OrthogonalHopfGroupPartition k H G) :
    PreservesFiniteColimits P.toFGComoduleCat := by
  let U := forget₂ (FGComoduleCat.{u, v, u} k H) (ModuleCat.{u} k)
  have _ : U.ReflectsIsomorphisms := reflectsIsomorphisms_forget₂_moduleCat
  have _ : ReflectsFiniteColimits U :=
    { reflects := fun J _ ↦ reflectsColimitsOfShape_of_reflectsIsomorphisms }
  have _ : PreservesFiniteColimits (P.toFGComoduleCat ⋙ U) :=
    preservesFiniteColimits_of_natIso P.toFGComoduleCatCompForget₂Iso.symm
  exact preservesFiniteColimits_of_reflects_of_preserves P.toFGComoduleCat U

end OrthogonalHopfGroupPartition

end OrthogonalPartition

/-! ### 2. Constant-Group Equivalence `FDRep k G ≌ FGComoduleCat k (coordinateRing k G)` -/

namespace ConstantGroup

open TauCeti.ConstantGroup

variable (k : Type u) [Field k] (G : Type w) [Group G] [Fintype G] [DecidableEq G]

/-- The indicator functions `delta k G g` form an orthogonal Hopf group partition of
`ConstantGroup.coordinateRing k G`. -/
noncomputable def deltaPartition :
    OrthogonalHopfGroupPartition k (coordinateRing k G) G where
  p g := delta k G g
  sum_eq_one := by
    apply (functionAlgEquiv k G).injective
    ext h
    simp
  mul_eq g₁ g₂ := by
    apply (functionAlgEquiv k G).injective
    ext h
    by_cases hg : g₁ = g₂
    · subst hg; simp
    · simp only [map_mul, functionAlgEquiv_delta, Pi.mul_apply, hg, ite_false, map_zero,
        Pi.zero_apply]
      by_cases h1 : h = g₁
      · subst h1; simp [Pi.single_eq_of_ne hg]
      · simp [Pi.single_eq_of_ne h1]
  comul_eq g := comul_delta k G g
  counit_eq g := by
    rw [ConvolutionDual.counit_apply, ofConv_delta_one]
  antipode_eq g := by
    apply (functionAlgEquiv k G).injective
    ext h
    rw [antipode_apply, functionAlgEquiv_delta, functionAlgEquiv_delta]
    change (Pi.single g (1 : k) : G → k) h⁻¹ = (Pi.single g⁻¹ (1 : k) : G → k) h
    simp only [Pi.single_apply]
    by_cases h1 : h = g⁻¹
    · subst h1; simp
    · have h2 : h⁻¹ ≠ g := fun heq ↦ h1 (by simpa using congrArg Inv.inv heq)
      simp [h1, h2]

/-- For a finite group `G`, the canonical functor
`(deltaPartition k G).toFGComoduleCat : FDRep k G ⥤ FGComoduleCat k (coordinateRing k G)` is an
exact `k`-linear braided strong monoidal equivalence. -/
noncomputable def fdRepEquivFGComoduleCat :
    FDRep.{u} k G ≌ FGComoduleCat.{u, max u w, u} k (coordinateRing k G) := by
  let F := (deltaPartition k G).toFGComoduleCat
  have hfaith : F.Faithful :=
    { map_injective := fun {V W} f g hfg ↦ by
        apply Action.hom_ext
        apply FGModuleCat.hom_ext
        apply LinearMap.ext
        intro v
        exact LinearMap.congr_fun (congrArg (fun φ : F.obj V ⟶ F.obj W ↦ φ.hom.toLinearMap) hfg) v }
  have hfull : F.Full :=
    { map_surjective := fun {V W} φ ↦ by
        let φL : V →ₗ[k] W := φ.hom.toLinearMap
        refine ⟨⟨FGModuleCat.ofHom φL, fun g ↦ ?_⟩, ?_⟩
        · apply FGModuleCat.hom_ext
          apply LinearMap.ext
          intro v
          have hco := LinearMap.congr_fun φ.hom.map_coact v
          have heval := congrArg
            (fun x : W ⊗[k] coordinateRing k G ↦
              (TensorProduct.rid k W) (TensorProduct.map LinearMap.id (eval k G g).toLinearMap x))
            hco
          change (TensorProduct.rid k W)
              (TensorProduct.map LinearMap.id (eval k G g).toLinearMap
                ((TensorProduct.map φL LinearMap.id)
                  ((deltaPartition k G).repCoact V v))) =
            (TensorProduct.rid k W)
              (TensorProduct.map LinearMap.id (eval k G g).toLinearMap
                ((deltaPartition k G).repCoact W (φL v))) at heval
          simp only [OrthogonalHopfGroupPartition.repCoact_apply, deltaPartition, map_sum,
            TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, eval_apply,
            functionAlgEquiv_delta, Pi.single_apply, TensorProduct.rid_tmul, ite_smul, one_smul,
            zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at heval
          exact heval
        · apply InducedCategory.hom_ext
          apply Comodule.Hom.ext
          intro v
          rfl }
  have hess : F.EssSurj :=
    { mem_essImage := fun M ↦ by
        let ρ : Representation k G M :=
          (Comodule.basePointsRepresentation (R := k) (H := coordinateRing k G) M).comp
            (toPoints k G)
        let V : FDRep.{u} k G := FDRep.of ρ
        refine ⟨V, ⟨FGComoduleCat.isoOfLinearEquiv (R := k) (C := coordinateRing k G)
          (M := F.obj V) (N := M) (LinearEquiv.refl k M) ?_⟩⟩
        have h : TensorProduct.map (LinearEquiv.refl k M).toLinearMap
              (LinearMap.id : coordinateRing k G →ₗ[k] coordinateRing k G) ∘ₗ
              (deltaPartition k G).repCoact V =
            Comodule.coact (R := k) (C := coordinateRing k G) ∘ₗ
              (LinearEquiv.refl k M).toLinearMap := by
          ext m
          have hbasis : ∀ f : coordinateRing k G,
              f = ∑ g : G, eval k G g f • delta k G g := fun f ↦ by
            apply (functionAlgEquiv k G).injective
            ext h
            simp
          have hco : ∀ z : M ⊗[k] coordinateRing k G,
              z = ∑ g : G,
                ((TensorProduct.rid k M)
                  (LinearMap.lTensor M (eval k G g).toLinearMap z)) ⊗ₜ[k] delta k G g := by
            intro z
            induction z using TensorProduct.inductionOn with
            | tmul x f =>
                conv_lhs => rw [hbasis f]
                rw [TensorProduct.tmul_sum]
                refine Finset.sum_congr rfl fun g _ ↦ ?_
                simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.rid_tmul,
                  TensorProduct.tmul_smul, TensorProduct.smul_tmul']
            | add z₁ z₂ hz₁ hz₂ =>
                simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
                exact congrArg₂ (· + ·) hz₁ hz₂
          have hpt : ∀ (g : G) (x : M),
              ρ g x = (TensorProduct.rid k M)
                (LinearMap.lTensor M (eval k G g).toLinearMap
                  (Comodule.coact (R := k) (C := coordinateRing k G) x)) := fun g x ↦ by
            change Comodule.basePointsRepresentation (R := k) (H := coordinateRing k G) M
                (toPoints k G g) x = _
            rw [Comodule.basePointsRepresentation_apply, Comodule.endOfPoint_tmul, one_smul,
              TensorProduct.lid_comm]
            rw [toPoints_apply]
          simp only [LinearMap.comp_apply, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
            LinearMap.id_apply]
          rw [OrthogonalHopfGroupPartition.repCoact_apply]
          conv_rhs => rw [hco (Comodule.coact (R := k) (C := coordinateRing k G) m)]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          exact congrArg (· ⊗ₜ[k] delta k G g) (hpt g m)
        exact h }
  let _ : F.IsEquivalence := {}
  exact F.asEquivalence

theorem fdRepEquivFGComoduleCat_functor :
    (fdRepEquivFGComoduleCat k G).functor = (deltaPartition k G).toFGComoduleCat := by
  rfl

noncomputable instance instAdditiveFdRepEquivFunctor :
    (fdRepEquivFGComoduleCat k G).functor.Additive := by
  rw [fdRepEquivFGComoduleCat_functor]
  infer_instance

noncomputable instance instLinearFdRepEquivFunctor :
    (fdRepEquivFGComoduleCat k G).functor.Linear k := by
  rw [fdRepEquivFGComoduleCat_functor]
  infer_instance

noncomputable instance instMonoidalFdRepEquivFunctor :
    (fdRepEquivFGComoduleCat k G).functor.Monoidal := by
  rw [fdRepEquivFGComoduleCat_functor]
  infer_instance

noncomputable instance instBraidedFdRepEquivFunctor :
    (fdRepEquivFGComoduleCat k G).functor.Braided := by
  rw [fdRepEquivFGComoduleCat_functor]
  infer_instance

noncomputable instance instAdditiveFdRepEquivInverse :
    (fdRepEquivFGComoduleCat k G).inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

noncomputable instance instLinearFdRepEquivInverse :
    (fdRepEquivFGComoduleCat k G).inverse.Linear k := by
  let e := fdRepEquivFGComoduleCat k G
  have : (e.functor ⋙ e.inverse).Linear k :=
    Functor.linear_of_iso (R := k) e.unitIso
  exact Functor.linear_of_full_essSurj_comp (R := k) (F := e.functor) (G := e.inverse)

noncomputable instance instMonoidalFdRepEquivInverse :
    (fdRepEquivFGComoduleCat k G).inverse.Monoidal :=
  (fdRepEquivFGComoduleCat k G).inverseMonoidal

noncomputable instance instBraidedFdRepEquivInverse :
    (fdRepEquivFGComoduleCat k G).inverse.Braided := by
  let e := fdRepEquivFGComoduleCat k G
  let _ : e.IsMonoidal := inferInstance
  have hμinv : ∀ (A B : FGComoduleCat.{u, max u w, u} k (coordinateRing k G)),
      e.functor.map (Functor.LaxMonoidal.μ e.inverse A B) =
        Functor.OplaxMonoidal.δ e.functor (e.inverse.obj A) (e.inverse.obj B) ≫
          (e.counitIso.hom.app A ⊗ₘ e.counitIso.hom.app B) ≫
          e.counitIso.inv.app (A ⊗ B) := fun A B ↦ by
    have h := e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor A B
    calc
      e.functor.map (Functor.LaxMonoidal.μ e.inverse A B)
        = (e.functor.map (Functor.LaxMonoidal.μ e.inverse A B) ≫ e.counitIso.hom.app (A ⊗ B)) ≫
            e.counitIso.inv.app (A ⊗ B) := by
            rw [Category.assoc, Iso.hom_inv_id_app]
            exact (Category.comp_id _).symm
      _ = _ := by rw [h, Category.assoc]
  refine { braided := fun X Y ↦ ?_ }
  apply e.functor.map_injective
  calc
    e.functor.map (Functor.LaxMonoidal.μ e.inverse X Y ≫ e.inverse.map (β_ X Y).hom)
      = e.functor.map (Functor.LaxMonoidal.μ e.inverse X Y) ≫
          e.functor.map (e.inverse.map (β_ X Y).hom) := by rw [Functor.map_comp]
    _ = Functor.OplaxMonoidal.δ e.functor (e.inverse.obj X) (e.inverse.obj Y) ≫
          (e.counitIso.hom.app X ⊗ₘ e.counitIso.hom.app Y) ≫ (β_ X Y).hom ≫
          e.counitIso.inv.app (Y ⊗ X) := by
          rw [hμinv X Y, Category.assoc, Category.assoc]
          have hcou : e.counitIso.inv.app (X ⊗ Y) ≫ e.functor.map (e.inverse.map (β_ X Y).hom) =
              (β_ X Y).hom ≫ e.counitIso.inv.app (Y ⊗ X) :=
            (e.counitIso.inv.naturality (β_ X Y).hom).symm
          rw [hcou]
    _ = Functor.OplaxMonoidal.δ e.functor (e.inverse.obj X) (e.inverse.obj Y) ≫
          (β_ (e.functor.obj (e.inverse.obj X)) (e.functor.obj (e.inverse.obj Y))).hom ≫
          (e.counitIso.hom.app Y ⊗ₘ e.counitIso.hom.app X) ≫
          e.counitIso.inv.app (Y ⊗ X) := by
          rw [← BraidedCategory.braiding_naturality_assoc]
          rfl
    _ = e.functor.map (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom ≫
          Functor.OplaxMonoidal.δ e.functor (e.inverse.obj Y) (e.inverse.obj X) ≫
          (e.counitIso.hom.app Y ⊗ₘ e.counitIso.hom.app X) ≫
          e.counitIso.inv.app (Y ⊗ X) := by
          have hδb : Functor.OplaxMonoidal.δ e.functor (e.inverse.obj X) (e.inverse.obj Y) ≫
              (β_ (e.functor.obj (e.inverse.obj X)) (e.functor.obj (e.inverse.obj Y))).hom =
              e.functor.map (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom ≫
                Functor.OplaxMonoidal.δ e.functor (e.inverse.obj Y) (e.inverse.obj X) := by
            have hb : (β_ (e.functor.obj (e.inverse.obj X)) (e.functor.obj (e.inverse.obj Y))).hom ≫
                Functor.LaxMonoidal.μ e.functor (e.inverse.obj Y) (e.inverse.obj X) =
                Functor.LaxMonoidal.μ e.functor (e.inverse.obj X) (e.inverse.obj Y) ≫
                  e.functor.map (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom :=
              (Functor.LaxBraided.braided (e.inverse.obj X) (e.inverse.obj Y)).symm
            have hμδ := Functor.Monoidal.μ_δ e.functor (e.inverse.obj Y) (e.inverse.obj X)
            have hδμ := Functor.Monoidal.δ_μ e.functor (e.inverse.obj X) (e.inverse.obj Y)
            have step1 :
                Functor.OplaxMonoidal.δ e.functor (e.inverse.obj X) (e.inverse.obj Y) ≫
                  (β_ (e.functor.obj (e.inverse.obj X)) (e.functor.obj (e.inverse.obj Y))).hom =
                Functor.OplaxMonoidal.δ e.functor (e.inverse.obj X) (e.inverse.obj Y) ≫
                  ((β_ (e.functor.obj (e.inverse.obj X)) (e.functor.obj (e.inverse.obj Y))).hom ≫
                    Functor.LaxMonoidal.μ e.functor (e.inverse.obj Y) (e.inverse.obj X)) ≫
                  Functor.OplaxMonoidal.δ e.functor (e.inverse.obj Y) (e.inverse.obj X) := by
              rw [Category.assoc]
              exact congrArg (Functor.OplaxMonoidal.δ e.functor _ _ ≫ ·) (by
                calc
                  (β_ (e.functor.obj (e.inverse.obj X)) (e.functor.obj (e.inverse.obj Y))).hom
                    = (β_ (e.functor.obj (e.inverse.obj X)) (e.functor.obj (e.inverse.obj Y))).hom ≫
                        𝟙 _ := (Category.comp_id _).symm
                  _ = _ := congrArg (_ ≫ ·) hμδ.symm)
            calc
              Functor.OplaxMonoidal.δ e.functor (e.inverse.obj X) (e.inverse.obj Y) ≫
                  (β_ (e.functor.obj (e.inverse.obj X)) (e.functor.obj (e.inverse.obj Y))).hom
                = _ := step1
              _ = (Functor.OplaxMonoidal.δ e.functor (e.inverse.obj X) (e.inverse.obj Y) ≫
                    Functor.LaxMonoidal.μ e.functor (e.inverse.obj X) (e.inverse.obj Y)) ≫
                    e.functor.map (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom ≫
                    Functor.OplaxMonoidal.δ e.functor (e.inverse.obj Y) (e.inverse.obj X) := by
                    rw [hb]
                    simp only [Category.assoc]
              _ = 𝟙 _ ≫ e.functor.map (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom ≫
                    Functor.OplaxMonoidal.δ e.functor (e.inverse.obj Y) (e.inverse.obj X) := by
                    exact congrArg (· ≫ _) hδμ
              _ = e.functor.map (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom ≫
                    Functor.OplaxMonoidal.δ e.functor (e.inverse.obj Y) (e.inverse.obj X) :=
                    Category.id_comp _
          rw [← Category.assoc, hδb, Category.assoc]
    _ = e.functor.map ((β_ (e.inverse.obj X) (e.inverse.obj Y)).hom ≫
          Functor.LaxMonoidal.μ e.inverse Y X) := by
          rw [Functor.map_comp, hμinv Y X]

omit [Group G] [Fintype G] [DecidableEq G] in
/-- `ConstantGroup.coordinateRing k G` is of finite type over `k` when `G` is finite. -/
theorem finiteType_coordinateRing [Finite G] : Algebra.FiniteType k (coordinateRing k G) := by
  have _ : Fintype G := Fintype.ofFinite G
  have _ : Module.Finite k (coordinateRing k G) :=
    Module.Finite.equiv (functionAlgEquiv k G).toLinearEquiv.symm
  exact Module.Finite.finiteType (coordinateRing k G)

end ConstantGroup

end CategoryTheory
