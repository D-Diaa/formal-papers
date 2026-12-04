module

public import Mathlib.RepresentationTheory.FDRep

import PaperLib.RepresentationTheory.Rep.Isocategorical
import Mathlib.Algebra.Group.Shrink
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Tannaka
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.FDRep.Invariants
import TauCeti.RepresentationTheory.FDRep.Pivotal

/-!
# Deligne–Tannaka Symmetric Reconstruction for Finite Groups

This module establishes (under standard Lean axioms) Deligne–Tannaka symmetric reconstruction for
finite groups over an
algebraically closed field `k` of characteristic zero: if `E : FDRep k H ≌ FDRep k K` is a
`k`-linear braided (symmetric) strong monoidal equivalence between representation categories of
finite groups `H` and `K`, then `H` and `K` are isomorphic (`Nonempty (H ≃* K)`).

## Main declarations

* `FDRep.nonempty_mulEquiv_of_symmetricEquivalence`: Deligne–Tannaka symmetric reconstruction for
  finite groups over an algebraically closed field of characteristic zero.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal TauCeti
open scoped BigOperators

universe u v w

/-! ### Categorical trace pairing and transport along braided equivalences -/

section CategoricalAlgTrace

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] [RigidCategory C]

/-- The categorical multiplication-trace functional `a ↦ Tr(L_a) : M ⟶ 𝟙_ C` for an object `M`
equipped with a multiplication morphism `m : M ⊗ M ⟶ M`. -/
private noncomputable def algTrace (M : C) (m : M ⊗ M ⟶ M) : M ⟶ 𝟙_ C :=
  (ρ_ M).inv ≫ M ◁ η_ M Mᘁ ≫ (α_ M M Mᘁ).inv ≫ m ▷ Mᘁ ≫ (β_ M Mᘁ).hom ≫ ε_ M Mᘁ

/-- The mate `M ⟶ Mᘁ` of the trace pairing `m ≫ algTrace M m : M ⊗ M ⟶ 𝟙_ C`. -/
private noncomputable def algTraceMate (M : C) (m : M ⊗ M ⟶ M) : M ⟶ Mᘁ :=
  (λ_ M).inv ≫ (η_ M Mᘁ ≫ (β_ M Mᘁ).hom) ▷ M ≫ (α_ Mᘁ M M).hom ≫
    Mᘁ ◁ (m ≫ algTrace M m) ≫ (ρ_ Mᘁ).hom

variable {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D] [RigidCategory D]

/-- A braided strong monoidal functor transports `algTrace` to the transported multiplication. -/
private theorem map_algTrace (F : C ⥤ D) [F.Braided] (M : C) (m : M ⊗ M ⟶ M) :
    F.map (algTrace M m) ≫ η F = algTrace (F.obj M) (μ F M M ≫ F.map m) := by
  dsimp only [algTrace]
  have hρ : F.map (ρ_ M).inv = (ρ_ (F.obj M)).inv ≫ F.obj M ◁ ε F ≫ μ F M (𝟙_ C) := by
    rw [← cancel_mono (F.map (ρ_ M).hom), ← F.map_comp, Iso.inv_hom_id, F.map_id,
      Category.assoc, Category.assoc, ← Functor.LaxMonoidal.right_unitality, Iso.inv_hom_id]
  have hα : F.map (α_ M M Mᘁ).inv =
      δ F M (M ⊗ Mᘁ) ≫ F.obj M ◁ δ F M Mᘁ ≫ (α_ (F.obj M) (F.obj M) (F.obj Mᘁ)).inv ≫
        μ F M M ▷ F.obj Mᘁ ≫ μ F (M ⊗ M) Mᘁ := by
    rw [← cancel_epi (μ F M (M ⊗ Mᘁ)), ← cancel_epi (F.obj M ◁ μ F M Mᘁ),
      Functor.LaxMonoidal.associativity_inv]
    simp only [μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, μ_δ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have h1 : F.map (β_ M Mᘁ).hom ≫ F.map (ε_ M Mᘁ) ≫ η F =
      δ F M Mᘁ ≫ F.obj M ◁ (F.mapRightDualIso M).hom ≫ (β_ (F.obj M) (F.obj M)ᘁ).hom ≫
        ε_ (F.obj M) (F.obj M)ᘁ := by
    rw [Functor.map_braiding, Category.assoc, Category.assoc,
      ← F.mapRightDualIso_hom_whiskerRight_evaluation M,
      ← BraidedCategory.braiding_naturality_right_assoc]
  simp only [Functor.map_comp, Category.assoc, h1, hρ, hα, map_whiskerLeft, map_whiskerRight,
    μ_δ_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (F.obj M),
    ← MonoidalCategory.whiskerLeft_comp_assoc (F.obj M), Category.assoc (ε F),
    ← F.coevaluation_whiskerLeft_mapRightDualIso_inv M,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    ← comp_whiskerRight_assoc (μ F M M), whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc (F.obj M), Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A braided strong monoidal functor transports `algTraceMate` along `F.mapRightDualIso`. -/
private theorem map_algTraceMate (F : C ⥤ D) [F.Braided] (M : C) (m : M ⊗ M ⟶ M) :
    F.map (algTraceMate M m) ≫ (F.mapRightDualIso M).hom =
      algTraceMate (F.obj M) (μ F M M ≫ F.map m) := by
  dsimp only [algTraceMate]
  have hl : F.map (λ_ M).inv = (λ_ (F.obj M)).inv ≫ ε F ▷ F.obj M ≫ μ F (𝟙_ C) M := by
    rw [← cancel_mono (F.map (λ_ M).hom), ← F.map_comp, Iso.inv_hom_id, F.map_id,
      Category.assoc, Category.assoc, ← Functor.LaxMonoidal.left_unitality, Iso.inv_hom_id]
  have hρ : F.map (ρ_ Mᘁ).hom = δ F Mᘁ (𝟙_ C) ≫ F.obj Mᘁ ◁ η F ≫ (ρ_ (F.obj Mᘁ)).hom := by
    rw [← cancel_epi (μ F Mᘁ (𝟙_ C)), ← cancel_epi (F.obj Mᘁ ◁ ε F),
      ← Functor.LaxMonoidal.right_unitality]
    simp only [μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ε_η,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hα : F.map (α_ Mᘁ M M).hom =
      δ F (Mᘁ ⊗ M) M ≫ δ F Mᘁ M ▷ F.obj M ≫ (α_ (F.obj Mᘁ) (F.obj M) (F.obj M)).hom ≫
        F.obj Mᘁ ◁ μ F M M ≫ μ F Mᘁ (M ⊗ M) := by
    rw [← cancel_epi (μ F (Mᘁ ⊗ M) M), ← cancel_epi (μ F Mᘁ M ▷ F.obj M),
      Functor.LaxMonoidal.associativity]
    simp only [μ_δ_assoc, ← comp_whiskerRight_assoc, μ_δ, id_whiskerRight, Category.id_comp]
  have hpair : μ F M M ≫ F.map m ≫ F.map (algTrace M m) ≫ η F =
      (μ F M M ≫ F.map m) ≫ algTrace (F.obj M) (μ F M M ≫ F.map m) := by
    rw [map_algTrace, Category.assoc]
  simp only [Functor.map_comp, Category.assoc, hl, hρ, hα, map_whiskerRight,
    map_whiskerLeft, μ_δ_assoc, Functor.map_braiding]
  rw [← comp_whiskerRight_assoc _ (δ F Mᘁ M)]
  simp only [Category.assoc, μ_δ, Category.comp_id]
  have hswap : ε F ≫ F.map (η_ M Mᘁ) ≫ δ F M Mᘁ ≫ (β_ (F.obj M) (F.obj Mᘁ)).hom =
      η_ (F.obj M) (F.obj M)ᘁ ≫ (β_ (F.obj M) (F.obj M)ᘁ).hom ≫
        (F.mapRightDualIso M).inv ▷ F.obj M := by
    rw [← Category.assoc (ε F), ← Category.assoc (ε F ≫ F.map (η_ M Mᘁ)), Category.assoc (ε F),
      ← F.coevaluation_whiskerLeft_mapRightDualIso_inv M, Category.assoc,
      BraidedCategory.braiding_naturality_right]
  rw [← comp_whiskerRight_assoc (ε F), hswap]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc (F.obj Mᘁ),
    ← MonoidalCategory.whiskerLeft_comp_assoc (F.obj Mᘁ),
    Category.assoc (μ F M M), Category.assoc (F.map m), hpair, Category.assoc,
    ← whisker_exchange_assoc, ← rightUnitor_naturality,
    ← comp_whiskerRight_assoc (F.mapRightDualIso M).inv, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

end CategoricalAlgTrace

section SameUniverseReconstruction

open scoped TensorProduct

variable {k : Type u} [Field k]

/-- Evaluation of `algTrace` on `FDRep k G`: it computes the linear trace of left multiplication. -/
private theorem algTrace_apply_fdRep {G : Type v} [Group G]
    (M : FDRep k G) (m : (M ⊗ M : FDRep k G) ⟶ M) (a : M) :
    (algTrace M m).hom.hom.hom a =
      LinearMap.trace k M
        { toFun := fun x ↦ m.hom.hom.hom (a ⊗ₜ[k] x)
          map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun r x ↦ by rw [TensorProduct.tmul_smul, map_smul]; rfl } := by
  let L : M →ₗ[k] M :=
    { toFun := fun x ↦ m.hom.hom.hom (a ⊗ₜ[k] x)
      map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun r x ↦ by rw [TensorProduct.tmul_smul, map_smul]; rfl }
  change (algTrace M m).hom.hom.hom a = LinearMap.trace k M L
  rw [LinearMap.trace_eq_contractLeft_comm_rTensor_coevaluation]
  have hε_hom : (ε_ M Mᘁ).hom.hom.hom = contractLeft k M :=
    (congrArg (fun f : M.Vᘁ ⊗ M.V ⟶ 𝟙_ (FGModuleCat k) ↦ f.hom.hom) (Action.evaluation_hom M)).trans
      (FGModuleCat.evaluation_hom_hom M.V)
  dsimp only [algTrace]
  simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  let lhsMap : (M ⊗[k] Module.Dual k M) →ₗ[k] (M ⊗[k] Module.Dual k M) :=
    (m ▷ Mᘁ).hom.hom.hom ∘ₗ (α_ M M Mᘁ).inv.hom.hom.hom ∘ₗ
      TensorProduct.mk k M (M ⊗[k] Module.Dual k M) a
  have hlhs : lhsMap = L.rTensor (Module.Dual k M) := by
    apply TensorProduct.ext'
    intro x φ
    rfl
  have hcoev : (M ◁ η_ M Mᘁ).hom.hom.hom ((ρ_ M).inv.hom.hom.hom a) =
      TensorProduct.mk k M (M ⊗[k] Module.Dual k M) a (coevaluation k M 1) := by
    rw [Action.whiskerLeft_hom, Action.coevaluation_hom]
    change TensorProduct.map LinearMap.id (coevaluation k M) (a ⊗ₜ[k] (1 : k)) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  have h1 : (m ▷ Mᘁ).hom.hom.hom
      ((α_ M M Mᘁ).inv.hom.hom.hom ((M ◁ η_ M Mᘁ).hom.hom.hom ((ρ_ M).inv.hom.hom.hom a))) =
      L.rTensor (Module.Dual k M) (coevaluation k M 1) := by
    rw [hcoev]
    exact LinearMap.congr_fun hlhs (coevaluation k M 1)
  rw [h1, hε_hom]
  rfl

/-- Evaluation of `algTraceMate` on `FDRep k G` via the categorical evaluation pairing `ε_ M Mᘁ`. -/
private theorem algTraceMate_apply_fdRep {G : Type v} [Group G]
    (M : FDRep k G) (m : (M ⊗ M : FDRep k G) ⟶ M) (a b : M) :
    (ε_ M Mᘁ).hom.hom.hom ((algTraceMate M m).hom.hom.hom a ⊗ₜ[k] b) =
      (algTrace M m).hom.hom.hom (m.hom.hom.hom (b ⊗ₜ[k] a)) := by
  classical
  let p : (M ⊗[k] M) →ₗ[k] k := (m ≫ algTrace M m).hom.hom.hom
  let B := Module.Basis.ofVectorSpace k M
  have hη_hom : (η_ M Mᘁ).hom.hom.hom = coevaluation k M :=
    (congrArg (fun f : 𝟙_ (FGModuleCat k) ⟶ M.V ⊗ M.Vᘁ ↦ f.hom.hom)
      (Action.coevaluation_hom M)).trans (FGModuleCat.coevaluation_hom_hom M.V)
  have hε_hom : (ε_ M Mᘁ).hom.hom.hom = contractLeft k M :=
    (congrArg (fun f : M.Vᘁ ⊗ M.V ⟶ 𝟙_ (FGModuleCat k) ↦ f.hom.hom) (Action.evaluation_hom M)).trans
      (FGModuleCat.evaluation_hom_hom M.V)
  have hcoev : (η_ M Mᘁ).hom.hom.hom (1 : k) = ∑ i, B i ⊗ₜ[k] B.coord i := by
    rw [hη_hom]
    exact coevaluation_apply_one k M
  let swapCo : Module.Dual k M ⊗[k] M :=
    (η_ M Mᘁ ≫ (β_ M Mᘁ).hom).hom.hom.hom (1 : k)
  have hswap : swapCo = ∑ i, B.coord i ⊗ₜ[k] B i := by
    change TensorProduct.comm k M (Module.Dual k M) ((η_ M Mᘁ).hom.hom.hom (1 : k)) = _
    rw [hcoev, map_sum]
    simp [TensorProduct.comm_tmul]
  let evalAtA : (Module.Dual k M ⊗[k] M) →ₗ[k] Module.Dual k M :=
    ((α_ Mᘁ M M).hom ≫ Mᘁ ◁ (m ≫ algTrace M m) ≫ (ρ_ Mᘁ).hom).hom.hom.hom ∘ₗ
      (TensorProduct.mk k (Module.Dual k M ⊗[k] M) M).flip a
  have hval : (show Module.Dual k M from (algTraceMate M m).hom.hom.hom a) = evalAtA swapCo := by
    dsimp only [algTraceMate]
    simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
    change ((α_ Mᘁ M M).hom ≫ Mᘁ ◁ (m ≫ algTrace M m) ≫ (ρ_ Mᘁ).hom).hom.hom.hom
      ((TensorProduct.map (η_ M Mᘁ ≫ (β_ M Mᘁ).hom).hom.hom.hom LinearMap.id)
        ((1 : k) ⊗ₜ[k] a)) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  rw [hε_hom]
  change contractLeft k M ((show Module.Dual k M from (algTraceMate M m).hom.hom.hom a) ⊗ₜ[k] b) = _
  rw [contractLeft_apply, hval, hswap, map_sum, LinearMap.sum_apply]
  have hterm : ∀ i, evalAtA (B.coord i ⊗ₜ[k] B i) b = p (B i ⊗ₜ[k] a) * B.coord i b := by
    intro i
    change (TensorProduct.rid k (Module.Dual k M) (B.coord i ⊗ₜ[k] p (B i ⊗ₜ[k] a))) b = _
    rw [TensorProduct.rid_tmul, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [hterm]
  have hlin : ∑ i, p (B i ⊗ₜ[k] a) * B.coord i b = p ((∑ i, B.coord i b • B i) ⊗ₜ[k] a) := by
    rw [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul, mul_comm]
  rw [hlin]
  simp_rw [Module.Basis.coord_apply]
  rw [B.sum_repr b]
  rfl

/-- A dual element in `FDRep k G` vanishing under `ε_ M Mᘁ` on all vectors is zero. -/
private theorem eq_zero_of_evaluation_eq_zero {G : Type v} [Group G] {M : FDRep k G}
    (f : (Mᘁ : FDRep k G)) (h : ∀ b : M, (ε_ M Mᘁ).hom.hom.hom (f ⊗ₜ[k] b) = 0) : f = 0 := by
  have hε : (ε_ M Mᘁ).hom.hom.hom = contractLeft k M :=
    (congrArg (fun g : M.Vᘁ ⊗ M.V ⟶ 𝟙_ (FGModuleCat k) ↦ g.hom.hom) (Action.evaluation_hom M)).trans
      (FGModuleCat.evaluation_hom_hom M.V)
  change (show Module.Dual k M from f) = 0
  ext b
  have hb := h b
  rw [hε] at hb
  exact hb

/-- A braided functor between symmetric rigid `FDRep` categories preserves linear traces. -/
private theorem trace_map_eq_of_braided {H K : Type v} [Group H] [Group K]
    (F : FDRep k H ⥤ FDRep k K) [F.Linear k] [F.Braided]
    {V : FDRep k H} (f : V ⟶ V) :
    LinearMap.trace k (F.obj V) (F.map f).hom.hom.hom = LinearMap.trace k V f.hom.hom.hom := by
  have h := F.trace_map f
  rw [FDRep.trace_eq_smul, FDRep.trace_eq_smul, F.map_smul, F.map_id,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, ε_η] at h
  have h1 := congrArg (fun g : 𝟙_ (FDRep k K) ⟶ 𝟙_ (FDRep k K) ↦ g.hom.hom.hom (1 : k)) h
  simpa only [Action.smul_hom, Action.id_hom, FGModuleCat.hom_hom_smul, FGModuleCat.hom_hom_id,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one] using h1

/-- A `k`-linear braided strong monoidal functor between `FDRep` categories preserves `finrank`
in characteristic zero. -/
private theorem finrank_obj_eq_of_braided [CharZero k] {H K : Type v} [Group H] [Group K]
    (F : FDRep k H ⥤ FDRep k K) [F.Linear k] [F.Braided] (V : FDRep k H) :
    Module.finrank k (F.obj V) = Module.finrank k V := by
  have h := trace_map_eq_of_braided F (𝟙 V)
  rw [F.map_id, Action.id_hom, Action.id_hom, FGModuleCat.hom_hom_id, FGModuleCat.hom_hom_id,
    LinearMap.trace_id, LinearMap.trace_id] at h
  exact Nat.cast_injective h

/-- The inverse of a braided strong monoidal equivalence is braided. -/
@[instance_reducible]
private noncomputable def inverseBraided {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    (E : C ≌ D) [E.functor.Braided] :
    let _ : E.inverse.Monoidal := E.inverseMonoidal
    E.inverse.Braided := by
  let _ : E.inverse.Monoidal := E.inverseMonoidal
  have : E.IsMonoidal := inferInstance
  refine Functor.Braided.mk fun X Y ↦ ?_
  apply E.functor.map_injective
  have hnat : ∀ U V : D,
      E.functor.map (μ E.inverse U V) =
        δ E.functor (E.inverse.obj U) (E.inverse.obj V) ≫
          ((E.counitIso.app U).hom ⊗ₘ (E.counitIso.app V).hom) ≫
          (E.counitIso.app (U ⊗ V)).inv := by
    intro U V
    rw [← cancel_mono (E.counitIso.app (U ⊗ V)).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact E.functor_map_μ_inverse_comp_counitIso_hom_app_tensor U V
  rw [E.functor.map_comp, E.functor.map_comp, hnat, hnat, E.functor.map_braiding]
  simp only [Category.assoc, μ_δ_assoc]
  rw [← BraidedCategory.braiding_naturality_assoc]
  have hc : (E.counitIso.app (X ⊗ Y)).inv ≫ E.functor.map (E.inverse.map (β_ X Y).hom) =
      (β_ X Y).hom ≫ (E.counitIso.app (Y ⊗ X)).inv :=
    (E.counitIso.inv.naturality (β_ X Y).hom).symm
  simpa only [Functor.id_obj] using congrArg
    (fun t ↦ δ E.functor (E.inverse.obj X) (E.inverse.obj Y) ≫
      ((E.counitIso.app X).hom ⊗ₘ (E.counitIso.app Y).hom) ≫ t) hc

/-- Every finite-dimensional reduced commutative `k`-algebra over an algebraically closed field `k`
is canonically isomorphic via Gelfand evaluation to `(A →ₐ[k] k) → k`. -/
private theorem finite_algHom_and_gelfand_bijective [IsAlgClosed k]
    {A : Type u} [CommRing A] [Algebra k A] [FiniteDimensional k A] [IsReduced A] :
    Finite (A →ₐ[k] k) ∧ Function.Bijective (fun (a : A) (χ : A →ₐ[k] k) ↦ χ a) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  let ePi : A ≃ₐ[A] ∀ I : MaximalSpectrum A, A ⧸ I.asIdeal := IsArtinianRing.equivPi A
  have hbij : ∀ I : MaximalSpectrum A, Function.Bijective (algebraMap k (A ⧸ I.asIdeal)) := by
    intro I
    have : I.asIdeal.IsMaximal := I.isMaximal
    have : Field (A ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have : Module.Finite k (A ⧸ I.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ k I.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    have : Algebra.IsIntegral k (A ⧸ I.asIdeal) := Algebra.IsIntegral.of_finite k (A ⧸ I.asIdeal)
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
  let eQ (I : MaximalSpectrum A) : (A ⧸ I.asIdeal) ≃ₐ[k] k :=
    (AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ I.asIdeal)) (hbij I)).symm
  let eSpec : A ≃ₐ[k] (MaximalSpectrum A → k) :=
    { toFun := fun a I ↦ eQ I (ePi a I)
      invFun := fun f ↦ ePi.symm (fun I ↦ (eQ I).symm (f I))
      left_inv := fun a ↦ by
        change ePi.symm (fun I ↦ (eQ I).symm (eQ I (ePi a I))) = a
        have h : (fun I ↦ (eQ I).symm (eQ I (ePi a I))) = ePi a := by ext I; simp
        rw [h, ePi.symm_apply_apply]
      right_inv := fun f ↦ by ext I; simp
      map_mul' := fun a b ↦ by ext I; simp [map_mul]
      map_add' := fun a b ↦ by ext I; simp [map_add]
      commutes' := fun c ↦ by
        ext I
        have h1 : ePi (algebraMap k A c) I = algebraMap k (A ⧸ I.asIdeal) c := by
          rw [IsArtinianRing.equivPi_apply]; rfl
        rw [h1]
        exact (eQ I).commutes c }
  have : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let φ : MaximalSpectrum A → (A →ₐ[k] k) := fun I ↦ (Pi.evalAlgHom k _ I).comp eSpec.toAlgHom
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro I J hIJ
      classical
      have h1 := congrArg (fun ψ : A →ₐ[k] k ↦ ψ (eSpec.symm (Pi.single I (1 : k)))) hIJ
      change eSpec (eSpec.symm (Pi.single I (1 : k))) I =
        eSpec (eSpec.symm (Pi.single I (1 : k))) J at h1
      rw [eSpec.apply_symm_apply] at h1
      by_contra hne
      simp [Ne.symm hne] at h1
    · intro χ
      obtain ⟨I, hI⟩ := (χ.comp eSpec.symm.toAlgHom).eq_piEvalAlgHom
      refine ⟨I, AlgHom.ext fun a ↦ ?_⟩
      have h1 := congrArg (fun ψ : (MaximalSpectrum A → k) →ₐ[k] k ↦ ψ (eSpec a)) hI
      simpa [φ] using h1.symm
  have hfinHom : Finite (A →ₐ[k] k) := Finite.of_surjective φ hφ_bij.2
  refine ⟨hfinHom, ?_⟩
  let eφ : MaximalSpectrum A ≃ (A →ₐ[k] k) := Equiv.ofBijective φ hφ_bij
  have hcomp : (fun f : MaximalSpectrum A → k ↦ fun χ : A →ₐ[k] k ↦ f (eφ.symm χ)) ∘ eSpec =
      fun (a : A) (χ : A →ₐ[k] k) ↦ χ a := by
    ext a χ
    obtain ⟨I, rfl⟩ := hφ_bij.2 χ
    have hI : eφ.symm (φ I) = I := eφ.symm_apply_apply I
    change eSpec a (eφ.symm (φ I)) = φ I a
    rw [hI]
    rfl
  rw [← hcomp]
  exact (Equiv.arrowCongr eφ (Equiv.refl k)).bijective.comp eSpec.bijective

/-- If a group `G` acts on a finite type `X` and the subspace of `G`-invariant functions `X → k`
has dimension `1`, then `X` is nonempty and `G` acts transitively on `X`. -/
private theorem nonempty_and_transitive_of_finrank_invariants_eq_one
    {G X : Type*} [Group G] [MulAction G X] [Finite X]
    (invSub : Submodule k (X → k))
    (hmem : ∀ f : X → k, f ∈ invSub ↔ ∀ g : G, ∀ x : X, f (g • x) = f x)
    (h1 : Module.finrank k invSub = 1) :
    Nonempty X ∧ MulAction.IsPretransitive G X := by
  classical
  have hne : Nonempty X := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have : Subsingleton invSub := inferInstance
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  refine ⟨hne, ⟨fun x y ↦ ?_⟩⟩
  by_contra hnot
  have horb : ∀ (g : G) (z : X), g • z ∈ MulAction.orbit G x ↔ z ∈ MulAction.orbit G x := by
    intro g z
    rw [MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h, by rw [mul_smul, hh, inv_smul_smul]⟩,
      fun ⟨h, hh⟩ ↦ ⟨g * h, by rw [mul_smul, hh]⟩⟩
  let f₁ : invSub :=
    ⟨fun z ↦ if z ∈ MulAction.orbit G x then 1 else 0,
      (hmem _).mpr fun g z ↦ by simp [horb g z]⟩
  let f₂ : invSub :=
    ⟨fun z ↦ if z ∈ MulAction.orbit G x then 0 else 1,
      (hmem _).mpr fun g z ↦ by simp [horb g z]⟩
  have hli : LinearIndependent k ![f₁, f₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have hx := congrArg (fun v : invSub ↦ v.1 x) hc
    have hy := congrArg (fun v : invSub ↦ v.1 y) hc
    have hynot : y ∉ MulAction.orbit G x := hnot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add, SetLike.val_smul,
      Pi.add_apply, Pi.smul_apply, Submodule.coe_zero, Pi.zero_apply, smul_eq_mul, f₁, f₂,
      MulAction.mem_orbit_self, ↓reduceIte, mul_one, mul_zero, add_zero] at hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add, SetLike.val_smul,
      Pi.add_apply, Pi.smul_apply, Submodule.coe_zero, Pi.zero_apply, smul_eq_mul, f₁, f₂,
      hynot, ↓reduceIte, mul_one, mul_zero, zero_add] at hy
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have hle : 2 ≤ Module.finrank k invSub := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  omega

/-- For a finite group `H : Type u` and a group `K : Type u`, a `k`-linear braided strong monoidal
equivalence `E : FDRep k H ≌ FDRep k K` produces a finite type `X` of cardinality `Nat.card H`
carrying commuting transitive actions of `H` and `K`. -/
private theorem exists_commuting_transitive_actions [IsAlgClosed k] [CharZero k]
    {H K : Type u} [Group H] [Finite H] [Group K]
    (E : FDRep k H ≌ FDRep k K) [E.functor.Linear k] [E.functor.Braided] :
    ∃ (X : Type u) (_ : Finite X) (_ : Nonempty X)
      (_ : MulAction H X) (_ : MulAction K X),
      Nat.card X = Nat.card H ∧
      MulAction.IsPretransitive H X ∧
      MulAction.IsPretransitive K X ∧
      (∀ (h : H) (g : K) (x : X), h • (g • x) = g • (h • x)) := by
  classical
  have : Fintype H := Fintype.ofFinite H
  let F := E.functor
  -- Step 1: The commutative algebra object `O(H) = (H → k)` in `FDRep k H`.
  let O : FDRep k H := FDRep.of (TannakaDuality.FiniteGroup.leftRegular (k := k) (G := H))
  let μO : (O ⊗ O : FDRep k H) ⟶ O :=
    { hom := FGModuleCat.ofHom (LinearMap.mul' k (H → k))
      comm := fun h ↦ by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext; intro u
        refine TensorProduct.inductionOn u (fun f g ↦ rfl) (fun u v hu hv ↦ by
          simp only [map_add, hu, hv]) }
  let ηO : 𝟙_ (FDRep k H) ⟶ O :=
    { hom := FGModuleCat.ofHom (Algebra.linearMap k (H → k))
      comm := fun h ↦ by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro c; rfl }
  have hμO_comm : (β_ O O).hom ≫ μO = μO := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
    refine TensorProduct.inductionOn u (fun f g ↦ ?_) (fun u v hu hv ↦ by
      simp only [map_add, hu, hv])
    funext x; exact mul_comm (g x) (f x)
  have hμO_assoc : (μO ▷ O) ≫ μO = (α_ O O O).hom ≫ (O ◁ μO) ≫ μO := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
    refine TensorProduct.inductionOn u (fun fg w ↦ ?_) (fun u v hu hv ↦ by
      simp only [map_add, hu, hv])
    refine TensorProduct.inductionOn fg (fun f g ↦ ?_) (fun u v hu hv ↦ by
      simp only [TensorProduct.add_tmul, map_add, hu, hv])
    funext x; exact mul_assoc (f x) (g x) (w x)
  have hμO_one_left : (λ_ O).inv ≫ (ηO ▷ O) ≫ μO = 𝟙 O := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro f
    exact one_mul f
  have hμO_one_right : (ρ_ O).inv ≫ (O ◁ ηO) ≫ μO = 𝟙 O := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro f
    exact mul_one f
  -- Step 2: Nondegeneracy of the trace pairing on `O(H)`.
  have hisoO : IsIso (algTraceMate O μO) := by
    have hinj : Function.Injective (algTraceMate O μO).hom.hom.hom := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      funext x
      let e_x : O := (Pi.single x (1 : k) : H → k)
      have hfx : (ε_ O Oᘁ).hom.hom.hom
          ((algTraceMate O μO).hom.hom.hom f ⊗ₜ[k] e_x) = 0 := by
        rw [hf, TensorProduct.zero_tmul, map_zero]
      rw [algTraceMate_apply_fdRep, algTrace_apply_fdRep] at hfx
      let Lxf : (H → k) →ₗ[k] (H → k) :=
        { toFun := fun u ↦ μO.hom.hom.hom (μO.hom.hom.hom (e_x ⊗ₜ[k] f) ⊗ₜ[k] u)
          map_add' := fun u v ↦ by rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun r u ↦ by rw [TensorProduct.tmul_smul, map_smul]; rfl }
      change LinearMap.trace k (H → k) Lxf = 0 at hfx
      let bO := Pi.basisFun k H
      rw [LinearMap.trace_eq_matrix_trace k bO, Matrix.trace] at hfx
      have hdiag : ∀ y : H, (LinearMap.toMatrix bO bO Lxf) y y = if y = x then f x else 0 := by
        intro y
        rw [LinearMap.toMatrix_apply]
        change ((Pi.single x (1 : k) : H → k) y * f y) * (Pi.single y (1 : k) : H → k) y = _
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [hyx]
      simp only [Matrix.diag_apply, hdiag, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hfx
      exact hfx
    have hfin : Module.finrank k O = Module.finrank k (Oᘁ : FDRep k H) :=
      (Subspace.dual_finrank_eq (K := k) (V := O)).symm
    have hbij : Function.Bijective (algTraceMate O μO).hom.hom.hom :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
    let eO : O ≃ₗ[k] (Oᘁ : FDRep k H) :=
      LinearEquiv.ofBijective (algTraceMate O μO).hom.hom.hom hbij
    let invO : Oᘁ ⟶ O :=
      { hom := FGModuleCat.ofHom eO.symm.toLinearMap
        comm := fun h ↦ by
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ
          apply eO.injective
          change eO (eO.symm ((Oᘁ.ρ h) φ)) = eO ((O.ρ h) (eO.symm φ))
          have hcomm :=
            LinearMap.congr_fun (FDRep.hom_hom_hom_comm (algTraceMate O μO) h) (eO.symm φ)
          change eO ((O.ρ h) (eO.symm φ)) = (Oᘁ.ρ h) (eO (eO.symm φ)) at hcomm
          rw [eO.apply_symm_apply] at hcomm ⊢
          exact hcomm.symm }
    refine ⟨invO, ?_, ?_⟩
    · apply Action.hom_ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro f
      exact eO.symm_apply_apply f
    · apply Action.hom_ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro φ
      exact eO.apply_symm_apply φ
  -- Step 3: Transport `(O, μO, ηO)` along `F` to a finite-dimensional commutative `k`-algebra `A`.
  let Aobj : FDRep k K := F.obj O
  let μA : (Aobj ⊗ Aobj : FDRep k K) ⟶ Aobj := μ F O O ≫ F.map μO
  let ηA : 𝟙_ (FDRep k K) ⟶ Aobj := ε F ≫ F.map ηO
  have hμA_comm : (β_ Aobj Aobj).hom ≫ μA = μA := by
    dsimp only [μA]
    rw [← Functor.LaxBraided.braided_assoc, ← F.map_comp, hμO_comm]
  have hμA_assoc : (μA ▷ Aobj) ≫ μA = (α_ Aobj Aobj Aobj).hom ≫ (Aobj ◁ μA) ≫ μA := by
    dsimp only [μA]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp, ← F.map_comp, hμO_assoc,
      F.map_comp, F.map_comp, Functor.LaxMonoidal.associativity_assoc]
  have hμA_one_left : (λ_ Aobj).inv ≫ (ηA ▷ Aobj) ≫ μA = 𝟙 Aobj := by
    dsimp only [μA, ηA]
    rw [comp_whiskerRight_assoc, μ_natural_left_assoc, ← F.map_comp,
      Functor.LaxMonoidal.left_unitality_inv_assoc, ← F.map_comp, hμO_one_left, F.map_id]
  have hμA_one_right : (ρ_ Aobj).inv ≫ (Aobj ◁ ηA) ≫ μA = 𝟙 Aobj := by
    dsimp only [μA, ηA]
    rw [MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc, ← F.map_comp,
      Functor.LaxMonoidal.right_unitality_inv_assoc, ← F.map_comp, hμO_one_right, F.map_id]
  -- Build the `CommRing` and `Algebra k` structures on `Aobj`.
  let instMulA : Mul Aobj := ⟨fun a b ↦ μA.hom.hom.hom (a ⊗ₜ[k] b)⟩
  let instOneA : One Aobj := ⟨ηA.hom.hom.hom (1 : k)⟩
  have hmul_add : ∀ a b c : Aobj, a * (b + c) = a * b + a * c := fun a b c ↦ by
    change μA.hom.hom.hom (a ⊗ₜ[k] (b + c)) = _
    rw [TensorProduct.tmul_add, map_add]; rfl
  have hadd_mul : ∀ a b c : Aobj, (a + b) * c = a * c + b * c := fun a b c ↦ by
    change μA.hom.hom.hom ((a + b) ⊗ₜ[k] c) = _
    rw [TensorProduct.add_tmul, map_add]; rfl
  have hmul_assoc : ∀ a b c : Aobj, a * b * c = a * (b * c) := fun a b c ↦
    congrArg (fun f : ((Aobj ⊗ Aobj) ⊗ Aobj : FDRep k K) ⟶ Aobj ↦
      f.hom.hom.hom ((a ⊗ₜ[k] b) ⊗ₜ[k] c)) hμA_assoc
  have hmul_comm : ∀ a b : Aobj, a * b = b * a := fun a b ↦
    (congrArg (fun f : (Aobj ⊗ Aobj : FDRep k K) ⟶ Aobj ↦ f.hom.hom.hom (a ⊗ₜ[k] b)) hμA_comm).symm
  have hone_mul : ∀ a : Aobj, (1 : Aobj) * a = a := fun a ↦
    congrArg (fun f : Aobj ⟶ Aobj ↦ f.hom.hom.hom a) hμA_one_left
  have hmul_one : ∀ a : Aobj, a * (1 : Aobj) = a := fun a ↦
    congrArg (fun f : Aobj ⟶ Aobj ↦ f.hom.hom.hom a) hμA_one_right
  have hsmul_mul : ∀ (c : k) (a b : Aobj), (c • a) * b = c • (a * b) := fun c a b ↦ by
    change μA.hom.hom.hom ((c • a) ⊗ₜ[k] b) = c • μA.hom.hom.hom (a ⊗ₜ[k] b)
    rw [← TensorProduct.smul_tmul', map_smul]
  have hmul_smul : ∀ (c : k) (a b : Aobj), a * (c • b) = c • (a * b) := fun c a b ↦ by
    change μA.hom.hom.hom (a ⊗ₜ[k] (c • b)) = c • μA.hom.hom.hom (a ⊗ₜ[k] b)
    rw [TensorProduct.tmul_smul, map_smul]
  let instCommRingA : CommRing Aobj :=
    { (inferInstance : AddCommGroup Aobj) with
      mul := (· * ·)
      one := 1
      left_distrib := hmul_add
      right_distrib := hadd_mul
      zero_mul := fun a ↦ by change μA.hom.hom.hom (0 ⊗ₜ[k] a) = 0; simp
      mul_zero := fun a ↦ by change μA.hom.hom.hom (a ⊗ₜ[k] 0) = 0; simp
      mul_assoc := hmul_assoc
      one_mul := hone_mul
      mul_one := hmul_one
      mul_comm := hmul_comm }
  let instAlgebraA : Algebra k Aobj := Algebra.ofModule hsmul_mul hmul_smul
  -- Step 4: `Aobj` is reduced because `algTraceMate Aobj μA` is an isomorphism.
  have hisoA : IsIso (algTraceMate Aobj μA) := by
    rw [← map_algTraceMate F O μO]
    infer_instance
  have instReducedA : IsReduced Aobj := by
    refine ⟨fun a ⟨n, hn⟩ ↦ ?_⟩
    have hinjA : Function.Injective (algTraceMate Aobj μA).hom.hom.hom := by
      have h1 : (FDRep.isoToLinearEquiv (asIso (algTraceMate Aobj μA))).toLinearMap =
          (algTraceMate Aobj μA).hom.hom.hom := rfl
      rw [← h1]
      exact (FDRep.isoToLinearEquiv (asIso (algTraceMate Aobj μA))).injective
    apply hinjA
    rw [map_zero]
    apply eq_zero_of_evaluation_eq_zero
    intro b
    rw [algTraceMate_apply_fdRep, algTrace_apply_fdRep]
    let Lba : Module.End k Aobj :=
      { toFun := fun x ↦ μA.hom.hom.hom (μA.hom.hom.hom (b ⊗ₜ[k] a) ⊗ₜ[k] x)
        map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add]
        map_smul' := fun r x ↦ by rw [TensorProduct.tmul_smul, map_smul]; rfl }
    have hLba_nilp : IsNilpotent Lba := by
      refine ⟨n, ?_⟩
      ext x
      have hpow : ∀ m : ℕ, (Lba ^ m) x = (b * a) ^ m * x := by
        intro m
        induction m with
        | zero => simp [hone_mul]
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
          exact (hmul_assoc (b * a) ((b * a) ^ m) x).symm
      rw [hpow n, mul_pow, hn, mul_zero, zero_mul, LinearMap.zero_apply]
    exact IsReduced.eq_zero _ (LinearMap.isNilpotent_trace_of_isNilpotent hLba_nilp)
  -- Step 5: Gelfand spectrum `X := (Aobj →ₐ[k] k)` has cardinality `Nat.card H`.
  obtain ⟨hfinX, hgelfBij⟩ := finite_algHom_and_gelfand_bijective (k := k) (A := Aobj)
  let X := (Aobj →ₐ[k] k)
  let gelf : Aobj ≃ₐ[k] (X → k) :=
    AlgEquiv.ofBijective
      { toFun := fun a χ ↦ χ a
        map_one' := by ext χ; exact map_one χ
        map_mul' := fun a b ↦ by ext χ; exact map_mul χ a b
        map_zero' := by ext χ; exact map_zero χ
        map_add' := fun a b ↦ by ext χ; exact map_add χ a b
        commutes' := fun c ↦ by ext χ; exact χ.commutes c }
      hgelfBij
  have hcardX : Nat.card X = Nat.card H := by
    have : Fintype X := Fintype.ofFinite X
    have h1 : Module.finrank k Aobj = Nat.card X := by
      rw [gelf.toLinearEquiv.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]
    have h2 : Module.finrank k Aobj = Module.finrank k O := finrank_obj_eq_of_braided F O
    have h3 : Module.finrank k O = Nat.card H := by
      change Module.finrank k (H → k) = Nat.card H
      rw [Module.finrank_pi, Nat.card_eq_fintype_card]
    omega
  -- Step 6: `K`-action on `Aobj` by `k`-algebra automorphisms and induced action on `X`.
  have hK_mul : ∀ (g : K) (a b : Aobj), Aobj.ρ g (a * b) = Aobj.ρ g a * Aobj.ρ g b := by
    intro g a b
    exact (LinearMap.congr_fun (FDRep.hom_hom_hom_comm μA g) (a ⊗ₜ[k] b)).symm
  have hK_one : ∀ g : K, Aobj.ρ g 1 = 1 := by
    intro g
    exact (LinearMap.congr_fun (FDRep.hom_hom_hom_comm ηA g) (1 : k)).symm
  let actKAlg (g : K) : Aobj →ₐ[k] Aobj :=
    AlgHom.ofLinearMap (Aobj.ρ g) (hK_one g) (hK_mul g)
  let instMulActionK : MulAction K X :=
    { smul := fun g χ ↦ χ.comp (actKAlg g⁻¹)
      one_smul := fun χ ↦ by
        ext a
        change χ (Aobj.ρ (1 : K)⁻¹ a) = χ a
        simp
      mul_smul := fun g₁ g₂ χ ↦ by
        ext a
        change χ (Aobj.ρ (g₁ * g₂)⁻¹ a) = χ (Aobj.ρ g₂⁻¹ (Aobj.ρ g₁⁻¹ a))
        rw [mul_inv_rev, map_mul, mul_apply_eq_comp] }
  -- Step 7: `H`-action on `O` by right translation, transported by `F` to `Aobj` and `X`.
  let rH (h : H) : O ⟶ O :=
    { hom := FGModuleCat.ofHom (TannakaDuality.FiniteGroup.rightRegular (k := k) (G := H) h)
      comm := fun h' ↦ by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro f; funext x
        exact congrArg f (mul_assoc _ _ _).symm }
  have hrH_one : rH 1 = 𝟙 O := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro f; funext x
    change f (x * 1) = f x
    rw [mul_one]
  have hrH_mul : ∀ h₁ h₂ : H, rH (h₁ * h₂) = rH h₂ ≫ rH h₁ := by
    intro h₁ h₂
    apply Action.hom_ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro f; funext x
    change f (x * (h₁ * h₂)) = f (x * h₁ * h₂)
    rw [mul_assoc]
  have hrH_μ : ∀ h : H, (rH h ⊗ₘ rH h) ≫ μO = μO ≫ rH h := by
    intro h
    apply Action.hom_ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro u
    refine TensorProduct.inductionOn u (fun f g ↦ rfl) (fun u v hu hv ↦ by
      simp only [map_add, hu, hv])
  have hrH_η : ∀ h : H, ηO ≫ rH h = ηO := by
    intro h
    apply Action.hom_ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro c; rfl
  have hFrH_mul : ∀ (h : H) (a b : Aobj),
      (F.map (rH h)).hom.hom.hom (a * b) =
        (F.map (rH h)).hom.hom.hom a * (F.map (rH h)).hom.hom.hom b := by
    intro h a b
    have hdiag : (F.map (rH h) ⊗ₘ F.map (rH h)) ≫ μA = μA ≫ F.map (rH h) := by
      dsimp only [μA]
      rw [Functor.LaxMonoidal.μ_natural_assoc, ← F.map_comp, hrH_μ, F.map_comp, Category.assoc]
    exact (congrArg (fun f : (Aobj ⊗ Aobj : FDRep k K) ⟶ Aobj ↦ f.hom.hom.hom (a ⊗ₜ[k] b))
      hdiag).symm
  have hFrH_one : ∀ h : H, (F.map (rH h)).hom.hom.hom 1 = 1 := by
    intro h
    have hdiag : ηA ≫ F.map (rH h) = ηA := by
      dsimp only [ηA]
      rw [Category.assoc, ← F.map_comp, hrH_η]
    exact congrArg (fun f : 𝟙_ (FDRep k K) ⟶ Aobj ↦ f.hom.hom.hom (1 : k)) hdiag
  let actHAlg (h : H) : Aobj →ₐ[k] Aobj :=
    AlgHom.ofLinearMap (F.map (rH h)).hom.hom.hom (hFrH_one h) (hFrH_mul h)
  let instMulActionH : MulAction H X :=
    { smul := fun h χ ↦ χ.comp (actHAlg h⁻¹)
      one_smul := fun χ ↦ by
        ext a
        change χ ((F.map (rH (1 : H)⁻¹)).hom.hom.hom a) = χ a
        rw [inv_one, hrH_one, F.map_id]; rfl
      mul_smul := fun h₁ h₂ χ ↦ by
        ext a
        change χ ((F.map (rH (h₁ * h₂)⁻¹)).hom.hom.hom a) =
          χ ((F.map (rH h₂⁻¹)).hom.hom.hom ((F.map (rH h₁⁻¹)).hom.hom.hom a))
        rw [mul_inv_rev, hrH_mul, F.map_comp]; rfl }
  -- Step 8: The actions of `H` and `K` on `X` commute!
  have hcomm : ∀ (h : H) (g : K) (x : X), h • (g • x) = g • (h • x) := by
    intro h g χ
    ext a
    change χ (Aobj.ρ g⁻¹ ((F.map (rH h⁻¹)).hom.hom.hom a)) =
      χ ((F.map (rH h⁻¹)).hom.hom.hom (Aobj.ρ g⁻¹ a))
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      FDRep.hom_hom_hom_comm (F.map (rH h⁻¹)) g⁻¹]
  -- Step 9: Transitivity of `K` on `X` via `finrank k A^K = finrank k O^H = 1`.
  have htransK : Nonempty X ∧ MulAction.IsPretransitive K X := by
    let invSubK : Submodule k (X → k) :=
      { carrier := {f : X → k | ∀ g : K, ∀ x : X, f (g • x) = f x}
        add_mem' := fun hf hg g x ↦ by simp [hf g x, hg g x]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c _ hf g x ↦ by simp [hf g x] }
    apply nonempty_and_transitive_of_finrank_invariants_eq_one (k := k) invSubK (fun _ ↦ Iff.rfl)
    have hOinv : Module.finrank k (Representation.invariants O.ρ) = 1 := by
      let eConst : k ≃ₗ[k] Representation.invariants O.ρ :=
        { toFun := fun c ↦ ⟨Function.const H c, fun _ ↦ rfl⟩
          invFun := fun f ↦ f.1 1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨f, hf⟩ ↦ by
            ext x
            have hx := congrFun (hf x⁻¹) 1
            simpa [O] using hx.symm
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [← eConst.finrank_eq, Module.finrank_self]
    have hAinv : Module.finrank k (Representation.invariants Aobj.ρ) = 1 := by
      have : F.Additive := Functor.additive_of_preserves_binary_products F
      let e1 : (𝟙_ (FDRep k H) ⟶ O) ≃ₗ[k] (F.obj (𝟙_ (FDRep k H)) ⟶ Aobj) :=
        LinearEquiv.ofBijective (F.mapLinearMap k)
          ⟨fun _ _ h ↦ F.map_injective h, F.map_surjective⟩
      let e2 : (F.obj (𝟙_ (FDRep k H)) ⟶ Aobj) ≃ₗ[k] (𝟙_ (FDRep k K) ⟶ Aobj) :=
        { toFun := fun g ↦ ε F ≫ g
          invFun := fun g ↦ η F ≫ g
          left_inv := fun g ↦ by dsimp only; rw [← Category.assoc, η_ε, Category.id_comp]
          right_inv := fun g ↦ by dsimp only; rw [← Category.assoc, ε_η, Category.id_comp]
          map_add' := fun g₁ g₂ ↦ Preadditive.comp_add _ _ _ _ _ _
          map_smul' := fun c g ↦ Linear.comp_smul _ _ _ _ _ _ }
      rw [← (FDRep.tensorUnitHomEquivInvariants Aobj).finrank_eq, ← (e1.trans e2).finrank_eq,
        (FDRep.tensorUnitHomEquivInvariants O).finrank_eq, hOinv]
    let eInvK : Representation.invariants Aobj.ρ ≃ₗ[k] invSubK :=
      { toFun := fun a ↦ ⟨gelf a.1, fun g χ ↦ by
          change χ (Aobj.ρ g⁻¹ a.1) = χ a.1
          rw [a.2 g⁻¹]⟩
        invFun := fun f ↦ ⟨gelf.symm f.1, fun g ↦ by
          apply gelf.injective
          ext χ
          have h1 : gelf (gelf.symm f.1) (g⁻¹ • χ) = gelf (gelf.symm f.1) χ := by
            simpa only [gelf.apply_symm_apply] using f.2 g⁻¹ χ
          change χ (Aobj.ρ (g⁻¹)⁻¹ (gelf.symm f.1)) = χ (gelf.symm f.1) at h1
          rwa [inv_inv] at h1⟩
        left_inv := fun a ↦ Subtype.ext (gelf.symm_apply_apply a.1)
        right_inv := fun f ↦ Subtype.ext (gelf.apply_symm_apply f.1)
        map_add' := fun a b ↦ Subtype.ext (map_add gelf a.1 b.1)
        map_smul' := fun c a ↦ Subtype.ext (map_smul gelf c a.1) }
    rw [← eInvK.finrank_eq, hAinv]
  -- Step 10: Transitivity of `H` on `X` via the averaging idempotent `pH : O ⟶ O`.
  have htransH : Nonempty X ∧ MulAction.IsPretransitive H X := by
    let invSubH : Submodule k (X → k) :=
      { carrier := {f : X → k | ∀ h : H, ∀ x : X, f (h • x) = f x}
        add_mem' := fun hf hg h x ↦ by simp [hf h x, hg h x]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c _ hf h x ↦ by simp [hf h x] }
    apply nonempty_and_transitive_of_finrank_invariants_eq_one (k := k) invSubH (fun _ ↦ Iff.rfl)
    have : F.Additive := Functor.additive_of_preserves_binary_products F
    have hsum_hom : ∀ {G : Type u} [Group G] {V : FDRep k G} (s : Finset H)
        (g : H → (V ⟶ V)), (∑ i ∈ s, g i).hom.hom.hom = ∑ i ∈ s, (g i).hom.hom.hom := by
      intro G _ V s g
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        rfl
    let pH : O ⟶ O := (Nat.card H : k)⁻¹ • ∑ h : H, rH h
    have hpH_apply : ∀ (f : H → k) (x : H),
        pH.hom.hom.hom f x = (Nat.card H : k)⁻¹ * ∑ y : H, f y := by
      intro f x
      have h1 : pH.hom.hom.hom = (Nat.card H : k)⁻¹ • ∑ h : H, (rH h).hom.hom.hom := by
        dsimp only [pH]
        rw [Action.smul_hom, FGModuleCat.hom_hom_smul, hsum_hom Finset.univ rH]
      rw [h1, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul]
      congr 1
      change ∑ h : H, f (x * h) = ∑ y : H, f y
      exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ ↦ rfl
    have hcardH_ne : (Nat.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne'
    have hpH_idem : pH ≫ pH = pH := by
      apply Action.hom_ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro f; funext x
      simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply, hpH_apply]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ← Nat.card_eq_fintype_card, inv_mul_cancel₀ hcardH_ne, one_mul]
    have hpH_rH : ∀ h : H, pH ≫ rH h = pH := by
      intro h
      apply Action.hom_ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro f; funext x
      change pH.hom.hom.hom f (x * h) = pH.hom.hom.hom f x
      rw [hpH_apply, hpH_apply]
    have hpH_trace : LinearMap.trace k O pH.hom.hom.hom = 1 := by
      let bO := Pi.basisFun k H
      rw [LinearMap.trace_eq_matrix_trace k bO, Matrix.trace]
      have hdiag : ∀ x : H, (LinearMap.toMatrix bO bO pH.hom.hom.hom) x x = (Nat.card H : k)⁻¹ := by
        intro x
        rw [LinearMap.toMatrix_apply]
        change pH.hom.hom.hom (Pi.single x (1 : k)) x = _
        rw [hpH_apply, Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [hyx]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, mul_inv_cancel₀ hcardH_ne]
    let qH : Module.End k Aobj := (F.map pH).hom.hom.hom
    have hqH_idem : IsIdempotentElem qH := by
      change qH ∘ₗ qH = qH
      have hcomp : F.map pH ≫ F.map pH = F.map pH := by rw [← F.map_comp, hpH_idem]
      exact congrArg (fun f : Aobj ⟶ Aobj ↦ f.hom.hom.hom) hcomp
    have hqH_trace : LinearMap.trace k Aobj qH = 1 := by
      rw [trace_map_eq_of_braided F pH, hpH_trace]
    have hqH_finrank : Module.finrank k (LinearMap.range qH) = 1 := by
      have ht := (LinearMap.IsIdempotentElem.isProj_range qH hqH_idem).trace
      rw [hqH_trace, ← Nat.cast_one] at ht
      exact Nat.cast_injective ht.symm
    have hqH_eq : ∀ a : Aobj,
        a ∈ LinearMap.range qH ↔ ∀ h : H, (F.map (rH h)).hom.hom.hom a = a := by
      intro a
      constructor
      · rintro ⟨b, rfl⟩ h
        have hc : F.map pH ≫ F.map (rH h) = F.map pH := by rw [← F.map_comp, hpH_rH]
        exact congrArg (fun f : Aobj ⟶ Aobj ↦ f.hom.hom.hom b) hc
      · intro ha
        refine ⟨a, ?_⟩
        have hmap : F.map pH = (Nat.card H : k)⁻¹ • ∑ h : H, F.map (rH h) := by
          dsimp only [pH]; rw [F.map_smul, F.map_sum]
        have hlin : qH = (Nat.card H : k)⁻¹ • ∑ h : H, (F.map (rH h)).hom.hom.hom := by
          change (F.map pH).hom.hom.hom = _
          rw [hmap, Action.smul_hom, FGModuleCat.hom_hom_smul,
            hsum_hom Finset.univ (fun h ↦ F.map (rH h))]
        rw [hlin, LinearMap.smul_apply, LinearMap.sum_apply]
        simp only [ha, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hcardH_ne, one_smul]
    let eInvH : LinearMap.range qH ≃ₗ[k] invSubH :=
      { toFun := fun a ↦ ⟨gelf a.1, fun h χ ↦ by
          change χ ((F.map (rH h⁻¹)).hom.hom.hom a.1) = χ a.1
          rw [(hqH_eq a.1).mp a.2 h⁻¹]⟩
        invFun := fun f ↦ ⟨gelf.symm f.1, (hqH_eq (gelf.symm f.1)).mpr fun h ↦ by
          apply gelf.injective
          ext χ
          have h1 : gelf (gelf.symm f.1) (h⁻¹ • χ) = gelf (gelf.symm f.1) χ := by
            simpa only [gelf.apply_symm_apply] using f.2 h⁻¹ χ
          change χ ((F.map (rH (h⁻¹)⁻¹)).hom.hom.hom (gelf.symm f.1)) =
            χ (gelf.symm f.1) at h1
          rwa [inv_inv] at h1⟩
        left_inv := fun a ↦ Subtype.ext (gelf.symm_apply_apply a.1)
        right_inv := fun f ↦ Subtype.ext (gelf.apply_symm_apply f.1)
        map_add' := fun a b ↦ Subtype.ext (map_add gelf a.1 b.1)
        map_smul' := fun c a ↦ Subtype.ext (map_smul gelf c a.1) }
    rw [← eInvH.finrank_eq, hqH_finrank]
  exact ⟨X, hfinX, htransK.1, instMulActionH, instMulActionK, hcardX, htransH.2, htransK.2, hcomm⟩

/-- Deligne–Tannaka symmetric reconstruction in the same universe: a `k`-linear braided
equivalence `FDRep k H ≌ FDRep k K` yields `Nonempty (H ≃* K)`. -/
private theorem nonempty_mulEquiv_sameUniv [IsAlgClosed k] [CharZero k]
    {H K : Type u} [Group H] [Finite H] [Group K] [Finite K]
    (E : FDRep k H ≌ FDRep k K) [E.functor.Linear k] [E.functor.Braided] :
    Nonempty (H ≃* K) := by
  have hle : ∀ {G₁ G₂ : Type u} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
      (e : FDRep k G₁ ≌ FDRep k G₂) [e.functor.Linear k] [e.functor.Braided],
      Nat.card G₁ ≤ Nat.card G₂ := by
    intro G₁ G₂ _ _ _ _ e _ _
    obtain ⟨X, _, ⟨x₀⟩, _, _, hcardX, _, htransK, _⟩ := exists_commuting_transitive_actions e
    rw [← hcardX]
    exact Nat.card_le_card_of_surjective (fun g : G₂ ↦ g • x₀) fun x ↦ htransK.exists_smul_eq x₀ x
  have hcardHK : Nat.card H = Nat.card K := by
    have h1 := hle E
    let _ : E.symm.functor.Monoidal := E.inverseMonoidal
    let _ : E.symm.functor.Braided := inverseBraided E
    have _ : E.symm.functor.Linear k := inferInstanceAs (E.inverse.Linear k)
    have h2 := hle E.symm
    omega
  obtain ⟨X, _, ⟨x₀⟩, _, _, hcardX, htransH, htransK, hcomm⟩ :=
    exists_commuting_transitive_actions E
  have : Fintype H := Fintype.ofFinite H
  have : Fintype K := Fintype.ofFinite K
  have : Fintype X := Fintype.ofFinite X
  have hφH_surj : Function.Surjective (fun h : H ↦ h • x₀) := fun x ↦ htransH.exists_smul_eq x₀ x
  have hφK_surj : Function.Surjective (fun g : K ↦ g⁻¹ • x₀) := fun x ↦ by
    obtain ⟨g, hg⟩ := htransK.exists_smul_eq x₀ x
    exact ⟨g⁻¹, by simpa using hg⟩
  have hφH_bij : Function.Bijective (fun h : H ↦ h • x₀) :=
    ⟨(Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcardX.symm))).mpr hφH_surj,
      hφH_surj⟩
  have hφK_bij : Function.Bijective (fun g : K ↦ g⁻¹ • x₀) :=
    ⟨(Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq
        (by simpa [Nat.card_eq_fintype_card] using (hcardX.trans hcardHK).symm))).mpr hφK_surj,
      hφK_surj⟩
  let eH : H ≃ X := Equiv.ofBijective _ hφH_bij
  let eK : K ≃ X := Equiv.ofBijective _ hφK_bij
  refine ⟨MulEquiv.mk (eH.trans eK.symm) fun h₁ h₂ ↦ ?_⟩
  apply eK.injective
  have hspec : ∀ h : H, ((eH.trans eK.symm) h)⁻¹ • x₀ = h • x₀ := fun h ↦ by
    change eK (eK.symm (eH h)) = eH h
    exact eK.apply_symm_apply _
  change ((eH.trans eK.symm) (h₁ * h₂))⁻¹ • x₀ =
    ((eH.trans eK.symm) h₁ * (eH.trans eK.symm) h₂)⁻¹ • x₀
  rw [hspec (h₁ * h₂), mul_inv_rev, mul_smul, mul_smul, hspec h₁, ← hcomm, hspec h₂]

end SameUniverseReconstruction

namespace FDRep

/-- Braided structure on the restriction functor along a group isomorphism. -/
private instance instBraidedResEquivFunctor {R : Type u} [CommRing R]
    {G : Type v} {H : Type w} [Group G] [Group H] (φ : G ≃* H) :
    (FDRep.resEquiv R φ).functor.Braided where
  braided X Y := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext; rfl

/-- **Deligne–Tannaka symmetric reconstruction for finite groups**: if `H` and `K` are finite
groups and `E : FDRep k H ≌ FDRep k K` is a `k`-linear braided strong monoidal equivalence over an
algebraically closed field `k` of characteristic zero, then `H` and `K` are isomorphic. -/
theorem nonempty_mulEquiv_of_symmetricEquivalence
    {k : Type u} {H : Type v} {K : Type w}
    [Field k] [IsAlgClosed k] [CharZero k]
    [Group H] [Finite H] [Group K] [Finite K]
    (E : FDRep k H ≌ FDRep k K) [E.functor.Linear k] [E.functor.Braided] :
    Nonempty (H ≃* K) := by
  have : Small.{u} H := Small.mk' ((Finite.equivFin H).trans Equiv.ulift.symm)
  have : Small.{u} K := Small.mk' ((Finite.equivFin K).trans Equiv.ulift.symm)
  have : Finite (Shrink.{u} H) := Finite.of_equiv H (equivShrink H)
  have : Finite (Shrink.{u} K) := Finite.of_equiv K (equivShrink K)
  let φH : H ≃* Shrink.{u} H := (Shrink.mulEquiv (α := H)).symm
  let φK : K ≃* Shrink.{u} K := (Shrink.mulEquiv (α := K)).symm
  let E' : FDRep k (Shrink.{u} H) ≌ FDRep k (Shrink.{u} K) :=
    (FDRep.resEquiv k φH).trans (E.trans (FDRep.resEquiv k φK.symm))
  have : E'.functor.Linear k :=
    inferInstanceAs
      (((FDRep.resEquiv k φH).functor ⋙ E.functor ⋙ (FDRep.resEquiv k φK.symm).functor).Linear k)
  let _ : E'.functor.Monoidal :=
    inferInstanceAs
      (((FDRep.resEquiv k φH).functor ⋙ E.functor ⋙ (FDRep.resEquiv k φK.symm).functor).Monoidal)
  let _ : E'.functor.Braided :=
    inferInstanceAs
      (((FDRep.resEquiv k φH).functor ⋙ E.functor ⋙ (FDRep.resEquiv k φK.symm).functor).Braided)
  obtain ⟨ψ⟩ := nonempty_mulEquiv_sameUniv E'
  exact ⟨φH.trans (ψ.trans φK.symm)⟩

end FDRep
