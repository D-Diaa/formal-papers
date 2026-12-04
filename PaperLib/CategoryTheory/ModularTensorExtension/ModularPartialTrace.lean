module

public import PaperLib.CategoryTheory.ModularTensorExtension.AlphaInduction
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.CategoryTheory.ModularTensorExtension.ModuleFunctorSemisimple
public import PaperLib.CategoryTheory.ModularTensorExtension.PivotalMates
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor

/-!
# Modular Realization Dimensions and Left Partial Traces

Provides real quantum dimensions, trace-zero idempotent vanishing, left partial traces in `B` and
on `LeftLinearFunctor B M₁ M₂`, and generalized $\alpha^\pm$-commutors for module functors.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open PaperLib.CategoryTheory
open Category Limits MonoidalCategory BraidedCategory MonoidalLeftAction ExactPairing
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open Module TauCeti HasRightDual

/-! ### Shared Action-Coherence Helpers -/

section ActionCoherenceHelpers

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction B M]

lemma actionLeftUnitor_inv (X : B) (m : M) :
    (λ_ X).inv ⊵ₗ m = (λₗ[B] (X ⊙ₗ m)).inv ≫ (αₗ (𝟙_ B) X m).inv := by
  rw [← cancel_epi ((λ_ X).hom ⊵ₗ m), hom_inv_actionHomLeft, leftUnitor_actionHom,
    assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

lemma actionRightUnitor_inv (X : B) (m : M) :
    (ρ_ X).inv ⊵ₗ m = X ⊴ₗ (λₗ[B] m).inv ≫ (αₗ X (𝟙_ B) m).inv := by
  rw [← cancel_mono ((αₗ X (𝟙_ B) m).hom ≫ X ⊴ₗ (λₗ[B] m).hom), assoc, Iso.inv_hom_id_assoc,
    ← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id, ← rightUnitor_actionHom,
    inv_hom_actionHomLeft]

lemma actionAssoc_hom_eq (X Y Z : B) (m : M) :
    (α_ X Y Z).hom ⊵ₗ m =
      (αₗ (X ⊗ Y) Z m).hom ≫ (αₗ X Y (Z ⊙ₗ m)).hom ≫
        X ⊴ₗ (αₗ Y Z m).inv ≫ (αₗ X (Y ⊗ Z) m).inv := by
  rw [← cancel_mono (αₗ X (Y ⊗ Z) m).hom, assoc, assoc, assoc, Iso.inv_hom_id, comp_id,
    ← cancel_mono (X ⊴ₗ (αₗ Y Z m).hom), assoc, assoc, assoc, ← actionHomRight_comp,
    Iso.inv_hom_id, actionHomRight_id, comp_id, associator_actionHom]

lemma actionAssoc_inv_eq (X Y Z : B) (m : M) :
    (α_ X Y Z).inv ⊵ₗ m =
      (αₗ X (Y ⊗ Z) m).hom ≫ X ⊴ₗ (αₗ Y Z m).hom ≫
        (αₗ X Y (Z ⊙ₗ m)).inv ≫ (αₗ (X ⊗ Y) Z m).inv := by
  rw [← cancel_epi ((α_ X Y Z).hom ⊵ₗ m), hom_inv_actionHomLeft, actionAssoc_hom_eq]
  simp [← actionHomRight_comp_assoc]

end ActionCoherenceHelpers

/-! ### Real Quantum Dimensions and Vanishing of Trace-Zero Idempotents -/

section ModularRealizationDim

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
  {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [IsFiniteSemisimpleCategory B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [BraidedCategory B] [RigidCategory B] [PivotalCategory B]
  [SphericalCategory B] [BalancedCategory B] [RibbonCategory B]
  [Simple (𝟙_ B)] [FiniteDimensional ℂ (𝟙_ B ⟶ 𝟙_ B)]

/-- Cancel `c • 𝟙 X = 0` when `X` is simple. -/
lemma eq_zero_of_smul_id_eq_zero {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {X : C} [Simple X] {c : ℂ} (h : c • 𝟙 X = 0) : c = 0 :=
  (smul_eq_zero.mp h).resolve_right (CategoryTheory.id_ne_zero X)

/-- Cancel `c₁ • 𝟙 X = c₂ • 𝟙 X` when `X` is simple. -/
lemma eq_of_smul_id_eq_smul_id {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {X : C} [Simple X] {c₁ c₂ : ℂ} (h : c₁ • 𝟙 X = c₂ • 𝟙 X) : c₁ = c₂ :=
  sub_eq_zero.mp (eq_zero_of_smul_id_eq_zero (X := X) (by rw [sub_smul, h, sub_self]))

/-- Scalar `quantumDim` on a simple representative of a modular realization. -/
theorem IsModularRealization.quantumDim_eq {e : I ≃ SimpleClasses B}
    (h : IsModularRealization M B e) (i : I) :
    TauCeti.quantumDim (e i).repr = (M.qdim i : ℂ) • 𝟙 (𝟙_ B) := by
  have hs := endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (TauCeti.quantumDim (e i).repr))
  rw [h.map_qdim i] at hs
  exact hs.symm

/-- Scalar `hopfLink` on simple representatives of a modular realization. -/
theorem IsModularRealization.hopfLink_eq {e : I ≃ SimpleClasses B}
    (h : IsModularRealization M B e) (i j : I) :
    hopfLink (e i).repr (e j).repr = M.sMatrix i j • 𝟙 (𝟙_ B) := by
  have hs := endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (hopfLink (e i).repr (e j).repr))
  rw [h.map_sMatrix i j] at hs
  exact hs.symm

/-- Scalar `leftDim` on a simple representative of a modular realization. -/
theorem IsModularRealization.leftDim_eq {e : I ≃ SimpleClasses B}
    (h : IsModularRealization M B e) (i : I) :
    leftDim (e i).repr = (M.qdim i : ℂ) • 𝟙 (𝟙_ B) := by
  rw [← TauCeti.quantumDim_eq_leftDim, h.quantumDim_eq i]

/-- The real quantum dimension `∑ i, mult(X, e i) * d_i` of an object `X : B`. -/
def realQuantumDim {e : I ≃ SimpleClasses B} (_h : IsModularRealization M B e) (X : B) : ℝ :=
  ∑ i : I, (simpleMultiplicities X (e i) : ℝ) * M.qdim i

theorem realQuantumDim_nonneg {e : I ≃ SimpleClasses B}
    (h : IsModularRealization M B e) (X : B) : 0 ≤ realQuantumDim h X :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (M.qdim_pos i).le

theorem realQuantumDim_congr {e : I ≃ SimpleClasses B}
    (h : IsModularRealization M B e) {X Y : B} (iso : X ≅ Y) :
    realQuantumDim h X = realQuantumDim h Y := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [simpleMultiplicities_eq_of_iso iso]

theorem quantumDim_eq_realQuantumDim_smul {e : I ≃ SimpleClasses B}
    (h : IsModularRealization M B e) (X : B) :
    TauCeti.quantumDim X = (realQuantumDim h X : ℂ) • 𝟙 (𝟙_ B) := by
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι; let _ := hf; let _ := hbf
  rw [TauCeti.quantumDim_congr d, TauCeti.quantumDim_biproduct]
  have hterm (a : ι) :
      TauCeti.quantumDim (f a) =
        (M.qdim (e.symm (SimpleClasses.classOf (f a))) : ℂ) • 𝟙 (𝟙_ B) := by
    let k := e.symm (SimpleClasses.classOf (f a))
    have hk : f a ≅ (e k).repr := by
      simpa [k] using (SimpleClasses.classOfReprIso (f a)).symm
    rw [TauCeti.quantumDim_congr hk, h.quantumDim_eq k]
  simp_rw [hterm]
  rw [← Finset.sum_smul]
  congr 1
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset I))
    (g := fun a ↦ e.symm (SimpleClasses.classOf (f a))) (fun _ _ ↦ Finset.mem_univ _)]
  rw [realQuantumDim, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
    Finset.sum_const, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  have hcard :
      (Finset.univ.filter (fun a ↦ e.symm (SimpleClasses.classOf (f a)) = k)).card =
        simpleMultiplicities X (e k) := by
    rw [simpleMultiplicities_apply_eq_card f d (e k), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    congr 1; ext a; simp [Equiv.symm_apply_eq]
  rw [hcard]

theorem realQuantumDim_eq_zero_iff {e : I ≃ SimpleClasses B}
    (h : IsModularRealization M B e) (X : B) :
    realQuantumDim h X = 0 ↔ IsZero X := by
  constructor
  · intro h0
    rw [realQuantumDim, Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (M.qdim_pos i).le)] at h0
    obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    let _ := hι; let _ := hf; let _ := hbf
    classical
    have hempty : IsEmpty ι := ⟨fun a ↦ by
      let k := e.symm (SimpleClasses.classOf (f a))
      have hi := h0 k (Finset.mem_univ _)
      rw [mul_eq_zero] at hi
      have hm0 : simpleMultiplicities X (e k) = 0 :=
        hi.elim Nat.cast_eq_zero.mp fun hq ↦ ((M.qdim_pos k).ne' hq).elim
      rw [simpleMultiplicities_apply_eq_card f d (e k), Nat.card_eq_fintype_card,
        Fintype.card_subtype] at hm0
      have hmem : a ∈ Finset.univ.filter (fun b : ι ↦ SimpleClasses.classOf (f b) = e k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, (e.apply_symm_apply _).symm⟩
      exact Finset.card_ne_zero_of_mem hmem hm0⟩
    refine IsZero.of_iso ?_ d
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext' _ _ fun a ↦ (hempty.false a).elim
  · intro hZ
    have hq : TauCeti.quantumDim X = 0 := by
      rw [TauCeti.quantumDim_congr hZ.isoZero, TauCeti.quantumDim_zero]
    rw [quantumDim_eq_realQuantumDim_smul h X] at hq
    exact Complex.ofReal_eq_zero.mp (eq_zero_of_smul_id_eq_zero hq)

theorem realQuantumDim_tensor {e : I ≃ SimpleClasses B}
    (h : IsModularRealization M B e) (X Y : B) :
    realQuantumDim h (X ⊗ Y) = realQuantumDim h X * realQuantumDim h Y := by
  have hq := TauCeti.quantumDim_tensor X Y
  rw [quantumDim_eq_realQuantumDim_smul h (X ⊗ Y), quantumDim_eq_realQuantumDim_smul h X,
    quantumDim_eq_realQuantumDim_smul h Y, Linear.smul_comp, Linear.comp_smul, id_comp,
    smul_smul] at hq
  have hc := eq_of_smul_id_eq_smul_id hq
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hc)

/-- Any trace-zero idempotent in a modular category realizing `M` is zero. -/
theorem idempotent_eq_zero_of_trace_eq_zero {e : I ≃ SimpleClasses B}
    (h : IsModularRealization M B e) {X : B} (q : X ⟶ X) (hq : q ≫ q = q)
    (htr : TauCeti.trace q = 0) : q = 0 := by
  have hsec : image.ι q ≫ factorThruImage q = 𝟙 (image q) := by
    rw [← cancel_mono (image.ι q), ← cancel_epi (factorThruImage q)]
    simp only [assoc, image.fac, id_comp, image.fac_assoc, hq]
  have htr_im : TauCeti.quantumDim (image q) = 0 := by
    rw [← TauCeti.trace_id, ← hsec, TauCeti.trace_comm, image.fac, htr]
  rw [quantumDim_eq_realQuantumDim_smul h (image q)] at htr_im
  have hr : realQuantumDim h (image q) = 0 :=
    Complex.ofReal_eq_zero.mp (eq_zero_of_smul_id_eq_zero htr_im)
  have hZ : IsZero (image q) := (realQuantumDim_eq_zero_iff h (image q)).1 hr
  rw [← image.fac q, hZ.eq_of_tgt (factorThruImage q) 0, zero_comp]

end ModularRealizationDim

/-! ### Left Partial Trace in `B` -/

section LeftPartialTrace

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [RigidCategory B]
  [PivotalCategory B]

/-- Left partial trace over `Z` of an endomorphism `f : Z ⊗ X ⟶ Z ⊗ X`. -/
def leftPartialTrace (Z : B) {X : B} (f : Z ⊗ X ⟶ Z ⊗ X) : X ⟶ X :=
  (λ_ X).inv ≫ pivCoev Z ▷ X ≫ (α_ Zᘁ Z X).hom ≫ Zᘁ ◁ f ≫
    (α_ Zᘁ Z X).inv ≫ ε_ Z Zᘁ ▷ X ≫ (λ_ X).hom

lemma leftPartialTrace_def (Z : B) {X : B} (f : Z ⊗ X ⟶ Z ⊗ X) :
    leftPartialTrace Z f =
      (λ_ X).inv ≫ pivCoev Z ▷ X ≫ (α_ Zᘁ Z X).hom ≫ Zᘁ ◁ f ≫
        (α_ Zᘁ Z X).inv ≫ ε_ Z Zᘁ ▷ X ≫ (λ_ X).hom := rfl

theorem trace_leftPartialTrace [SphericalCategory B] (Z : B) {X : B} (f : Z ⊗ X ⟶ Z ⊗ X) :
    TauCeti.trace (leftPartialTrace Z f) = TauCeti.trace f := by
  rw [TauCeti.trace_eq_leftTrace, TauCeti.trace_eq_leftTrace, TauCeti.leftTrace_tensorObj]
  rfl

theorem leftPartialTrace_id (Z X : B) :
    leftPartialTrace Z (𝟙 (Z ⊗ X)) = (λ_ X).inv ≫ leftDim Z ▷ X ≫ (λ_ X).hom := by
  rw [leftPartialTrace, whiskerLeft_id, id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    pivCoev_comp_eval]

theorem leftPartialTrace_doubleBraiding {I : Type*} [Fintype I] [DecidableEq I]
    {M : ModularFusionRing I} [Abelian B] [Linear ℂ B] [IsFiniteSemisimpleCategory B]
    [MonoidalPreadditive B] [MonoidalLinear ℂ B] [BraidedCategory B] [SphericalCategory B]
    [BalancedCategory B] [RibbonCategory B] [Simple (𝟙_ B)] [FiniteDimensional ℂ (𝟙_ B ⟶ 𝟙_ B)]
    {e : I ≃ SimpleClasses B} (h : IsModularRealization M B e) (k j : I) :
    leftPartialTrace (e k).repr
      ((β_ (e k).repr (e j).repr).hom ≫ (β_ (e j).repr (e k).repr).hom) =
      (M.sMatrix k j / (M.qdim j : ℂ)) • 𝟙 (e j).repr := by
  have _ : ∀ U V : B, FiniteDimensional ℂ (U ⟶ V) := finiteDimensional_hom_of_rightRigid
  let f := leftPartialTrace (e k).repr
    ((β_ (e k).repr (e j).repr).hom ≫ (β_ (e j).repr (e k).repr).hom)
  let c : ℂ := endAlgEquivOfSimple ℂ (e j).repr (End.of f)
  have hf : f = c • 𝟙 (e j).repr := (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of f)).symm
  have htr : TauCeti.trace f = (c * (M.qdim j : ℂ)) • 𝟙 (𝟙_ B) := by
    rw [hf, TauCeti.trace_smul, TauCeti.trace_id, h.quantumDim_eq j, smul_smul]
  have htr2 : TauCeti.trace f = M.sMatrix k j • 𝟙 (𝟙_ B) := by
    rw [trace_leftPartialTrace, ← hopfLink_def, h.hopfLink_eq k j]
  have hcq : c * (M.qdim j : ℂ) = M.sMatrix k j :=
    eq_of_smul_id_eq_smul_id (htr.symm.trans htr2)
  have hq : (M.qdim j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero j)
  have hc : c = M.sMatrix k j / (M.qdim j : ℂ) := (eq_div_iff hq).2 hcq
  rw [← hc]; exact hf

end LeftPartialTrace

/-! ### Whiskering, Structural Isomorphisms, and Generalized Commutors on `LeftLinearFunctor` -/

section LeftLinearHelpers

end LeftLinearHelpers

end CategoryTheory

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Category Limits MonoidalCategory BraidedCategory MonoidalLeftAction ExactPairing
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open Module TauCeti HasRightDual

section LeftLinearHelpers

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  {M₁ : Type u₂} [Category.{v₂} M₁] [MonoidalLeftAction B M₁]
  {M₂ : Type u₃} [Category.{v₃} M₂] [MonoidalLeftAction B M₂]
  {M₃ : Type*} [Category* M₃] [MonoidalLeftAction B M₃]
  {M₄ : Type*} [Category* M₄] [MonoidalLeftAction B M₄]

/-- Left whiskering of a morphism in `LeftLinearFunctor B M₂ M₃` by `F : LeftLinearFunctor B M₁ M₂`.
-/
def LeftLinearFunctor.whiskerLeftComp (F : LeftLinearFunctor B M₁ M₂)
    {G₁ G₂ : LeftLinearFunctor B M₂ M₃} (α : G₁ ⟶ G₂) : F.comp G₁ ⟶ F.comp G₂ where
  hom := Functor.whiskerLeft F.toFunctor α.hom
  isLeftLinear := ⟨fun X m ↦ by
    change (μₗ G₁.toFunctor X (F.toFunctor.obj m) ≫ G₁.toFunctor.map (μₗ F.toFunctor X m)) ≫
        α.hom.app (F.toFunctor.obj (X ⊙ₗ m)) =
      X ⊴ₗ α.hom.app (F.toFunctor.obj m) ≫
        μₗ G₂.toFunctor X (F.toFunctor.obj m) ≫ G₂.toFunctor.map (μₗ F.toFunctor X m)
    rw [assoc, α.hom.naturality (μₗ F.toFunctor X m),
      ← NatTrans.IsLeftLinear.μₗ_comp_app_assoc α.hom X (F.toFunctor.obj m)]⟩

/-- Right whiskering of a morphism in `LeftLinearFunctor B M₁ M₂` by
`G : LeftLinearFunctor B M₂ M₃`. -/
def LeftLinearFunctor.whiskerRightComp {F₁ F₂ : LeftLinearFunctor B M₁ M₂} (α : F₁ ⟶ F₂)
    (G : LeftLinearFunctor B M₂ M₃) : F₁.comp G ⟶ F₂.comp G where
  hom := Functor.whiskerRight α.hom G.toFunctor
  isLeftLinear := ⟨fun X m ↦ by
    change (μₗ G.toFunctor X (F₁.toFunctor.obj m) ≫ G.toFunctor.map (μₗ F₁.toFunctor X m)) ≫
        G.toFunctor.map (α.hom.app (X ⊙ₗ m)) =
      X ⊴ₗ G.toFunctor.map (α.hom.app m) ≫
        μₗ G.toFunctor X (F₂.toFunctor.obj m) ≫ G.toFunctor.map (μₗ F₂.toFunctor X m)
    rw [assoc, ← G.toFunctor.map_comp, NatTrans.IsLeftLinear.μₗ_comp_app α.hom X m,
      G.toFunctor.map_comp, μₗ_naturality_right_assoc G.toFunctor X (α.hom.app m)]⟩

/-- Right unitor isomorphism `F.comp (id B M₂) ≅ F` in `LeftLinearFunctor B M₁ M₂`. -/
def LeftLinearFunctor.rightUnitorComp (F : LeftLinearFunctor B M₁ M₂) :
    F.comp (LeftLinearFunctor.id B M₂) ≅ F :=
  let _ : NatTrans.IsLeftLinear
      (F₁ := (F.comp (LeftLinearFunctor.id B M₂)).toFunctor) (F₂ := F.toFunctor)
      F.toFunctor.rightUnitor.hom B :=
    ⟨fun X m ↦ by
      change (𝟙 (X ⊙ₗ F.toFunctor.obj m) ≫ μₗ F.toFunctor X m) ≫ 𝟙 (F.toFunctor.obj (X ⊙ₗ m)) =
        X ⊴ₗ 𝟙 (F.toFunctor.obj m) ≫ μₗ F.toFunctor X m
      simp only [actionHomRight_id, id_comp, comp_id]⟩
  LeftLinearFunctor.isoMk (F := F.comp (LeftLinearFunctor.id B M₂)) (G := F)
    F.toFunctor.rightUnitor

/-- Associator isomorphism `(F.comp G).comp H ≅ F.comp (G.comp H)`. -/
def LeftLinearFunctor.assocComp (F : LeftLinearFunctor B M₁ M₂)
    (G : LeftLinearFunctor B M₂ M₃) (H : LeftLinearFunctor B M₃ M₄) :
    (F.comp G).comp H ≅ F.comp (G.comp H) :=
  let _ : NatTrans.IsLeftLinear
      (F₁ := ((F.comp G).comp H).toFunctor) (F₂ := (F.comp (G.comp H)).toFunctor)
      (Functor.associator F.toFunctor G.toFunctor H.toFunctor).hom B :=
    ⟨fun X m ↦ by
      change (μₗ H.toFunctor X (G.toFunctor.obj (F.toFunctor.obj m)) ≫
          H.toFunctor.map (μₗ G.toFunctor X (F.toFunctor.obj m) ≫
            G.toFunctor.map (μₗ F.toFunctor X m))) ≫ 𝟙 _ =
        X ⊴ₗ 𝟙 _ ≫
          (μₗ H.toFunctor X (G.toFunctor.obj (F.toFunctor.obj m)) ≫
            H.toFunctor.map (μₗ G.toFunctor X (F.toFunctor.obj m))) ≫
          H.toFunctor.map (G.toFunctor.map (μₗ F.toFunctor X m))
      simp only [actionHomRight_id, id_comp, comp_id, H.toFunctor.map_comp, assoc]⟩
  LeftLinearFunctor.isoMk (F := (F.comp G).comp H) (G := F.comp (G.comp H))
    (Functor.associator F.toFunctor G.toFunctor H.toFunctor)

@[simp] lemma LeftLinearFunctor.whiskerLeftComp_app (F : LeftLinearFunctor B M₁ M₂)
    {G₁ G₂ : LeftLinearFunctor B M₂ M₃} (α : G₁ ⟶ G₂) (m : M₁) :
    (LeftLinearFunctor.whiskerLeftComp F α).hom.app m = α.hom.app (F.toFunctor.obj m) := rfl

@[simp] lemma LeftLinearFunctor.whiskerRightComp_app {F₁ F₂ : LeftLinearFunctor B M₁ M₂}
    (α : F₁ ⟶ F₂) (G : LeftLinearFunctor B M₂ M₃) (m : M₁) :
    (LeftLinearFunctor.whiskerRightComp α G).hom.app m = G.toFunctor.map (α.hom.app m) := rfl

@[simp] lemma LeftLinearFunctor.rightUnitorComp_hom_app (F : LeftLinearFunctor B M₁ M₂) (m : M₁) :
    (LeftLinearFunctor.rightUnitorComp F).hom.hom.app m = 𝟙 (F.toFunctor.obj m) := rfl

@[simp] lemma LeftLinearFunctor.rightUnitorComp_inv_app (F : LeftLinearFunctor B M₁ M₂) (m : M₁) :
    (LeftLinearFunctor.rightUnitorComp F).inv.hom.app m = 𝟙 (F.toFunctor.obj m) := rfl

@[simp] lemma LeftLinearFunctor.assocComp_hom_app (F : LeftLinearFunctor B M₁ M₂)
    (G : LeftLinearFunctor B M₂ M₃) (H : LeftLinearFunctor B M₃ M₄) (m : M₁) :
    (LeftLinearFunctor.assocComp F G H).hom.hom.app m =
      𝟙 (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj m))) := rfl

@[simp] lemma LeftLinearFunctor.assocComp_inv_app (F : LeftLinearFunctor B M₁ M₂)
    (G : LeftLinearFunctor B M₂ M₃) (H : LeftLinearFunctor B M₃ M₄) (m : M₁) :
    (LeftLinearFunctor.assocComp F G H).inv.hom.app m =
      𝟙 (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj m))) := rfl

end LeftLinearHelpers

end PaperLib.CategoryTheory

namespace CategoryTheory

open PaperLib.CategoryTheory
open Category Limits MonoidalCategory BraidedCategory MonoidalLeftAction ExactPairing
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open Module TauCeti HasRightDual

section LeftLinearHelpers

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  {M₁ : Type u₂} [Category.{v₂} M₁] [MonoidalLeftAction B M₁]
  {M₂ : Type u₃} [Category.{v₃} M₂] [MonoidalLeftAction B M₂]
  {M₃ : Type*} [Category* M₃] [MonoidalLeftAction B M₃]
  {M₄ : Type*} [Category* M₄] [MonoidalLeftAction B M₄]

/-- Generalized positive half-braiding commutor
`F.comp (alphaPlusObj B M₂ X) ≅ (alphaPlusObj B M₁ X).comp F`. -/
def alphaPlusCommutorGen [BraidedCategory B] (X : B) (F : LeftLinearFunctor B M₁ M₂) :
    F.comp (alphaPlusObj B M₂ X) ≅ (alphaPlusObj B M₁ X).comp F :=
  let e : (F.comp (alphaPlusObj B M₂ X)).toFunctor ≅ ((alphaPlusObj B M₁ X).comp F).toFunctor :=
    { hom := { app := fun m ↦ μₗ F.toFunctor X m
               naturality := fun {_ _} g ↦ μₗ_naturality_right F.toFunctor X g }
      inv := { app := fun m ↦ δₗ F.toFunctor X m
               naturality := fun {_ _} g ↦ δₗ_naturality_right F.toFunctor X g }
      hom_inv_id := by ext m; simp
      inv_hom_id := by ext m; simp }
  let _ : NatTrans.IsLeftLinear e.hom B := ⟨fun Y m ↦ by
    change (((αₗ Y X (F.toFunctor.obj m)).inv ≫ (β_ Y X).hom ⊵ₗ (F.toFunctor.obj m) ≫
          (αₗ X Y (F.toFunctor.obj m)).hom) ≫
        X ⊴ₗ μₗ F.toFunctor Y m) ≫ μₗ F.toFunctor X (Y ⊙ₗ m) =
      Y ⊴ₗ μₗ F.toFunctor X m ≫
        μₗ F.toFunctor Y (X ⊙ₗ m) ≫
        F.toFunctor.map ((αₗ Y X m).inv ≫ (β_ Y X).hom ⊵ₗ m ≫ (αₗ X Y m).hom)
    simp only [assoc]
    have ha₁ : X ⊴ₗ μₗ F.toFunctor Y m ≫ μₗ F.toFunctor X (Y ⊙ₗ m) =
        (αₗ X Y (F.toFunctor.obj m)).inv ≫ μₗ F.toFunctor (X ⊗ Y) m ≫
          F.toFunctor.map (αₗ X Y m).hom := by
      rw [← cancel_epi (αₗ X Y (F.toFunctor.obj m)).hom, Iso.hom_inv_id_assoc,
        ← μₗ_associativity F.toFunctor X Y m]
    have ha₂ : Y ⊴ₗ μₗ F.toFunctor X m ≫ μₗ F.toFunctor Y (X ⊙ₗ m) =
        (αₗ Y X (F.toFunctor.obj m)).inv ≫ μₗ F.toFunctor (Y ⊗ X) m ≫
          F.toFunctor.map (αₗ Y X m).hom := by
      rw [← cancel_epi (αₗ Y X (F.toFunctor.obj m)).hom, Iso.hom_inv_id_assoc,
        ← μₗ_associativity F.toFunctor Y X m]
    rw [ha₁, reassoc_of% ha₂]
    simp only [Iso.hom_inv_id_assoc, μₗ_naturality_left_assoc, ← F.toFunctor.map_comp]⟩
  LeftLinearFunctor.isoMk (F := F.comp (alphaPlusObj B M₂ X))
    (G := (alphaPlusObj B M₁ X).comp F) e

/-- Generalized negative half-braiding commutor
`F.comp (alphaMinusObj B M₂ X) ≅ (alphaMinusObj B M₁ X).comp F`. -/
def alphaMinusCommutorGen [BraidedCategory B] (X : B) (F : LeftLinearFunctor B M₁ M₂) :
    F.comp (alphaMinusObj B M₂ X) ≅ (alphaMinusObj B M₁ X).comp F :=
  @alphaPlusCommutorGen B _ _ M₁ _ _ M₂ _ _ (reverseBraiding B) X F

@[simp] lemma alphaPlusCommutorGen_hom_app [BraidedCategory B] (X : B)
    (F : LeftLinearFunctor B M₁ M₂) (m : M₁) :
    (alphaPlusCommutorGen X F).hom.hom.app m = μₗ F.toFunctor X m := rfl

@[simp] lemma alphaPlusCommutorGen_inv_app [BraidedCategory B] (X : B)
    (F : LeftLinearFunctor B M₁ M₂) (m : M₁) :
    (alphaPlusCommutorGen X F).inv.hom.app m = δₗ F.toFunctor X m := rfl

@[simp] lemma alphaMinusCommutorGen_hom_app [BraidedCategory B] (X : B)
    (F : LeftLinearFunctor B M₁ M₂) (m : M₁) :
    (alphaMinusCommutorGen X F).hom.hom.app m = μₗ F.toFunctor X m := rfl

@[simp] lemma alphaMinusCommutorGen_inv_app [BraidedCategory B] (X : B)
    (F : LeftLinearFunctor B M₁ M₂) (m : M₁) :
    (alphaMinusCommutorGen X F).inv.hom.app m = δₗ F.toFunctor X m := rfl

end LeftLinearHelpers

/-! ### Left Partial Trace on `LeftLinearFunctor B M₁ M₂` -/

section ModPartialTrace

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  [RigidCategory B] [PivotalCategory B]
  {M₁ : Type u₂} [Category.{v₂} M₁] [MonoidalLeftAction B M₁]
  {M₂ : Type u₃} [Category.{v₃} M₂] [MonoidalLeftAction B M₂]

/-- Left partial trace over `Z : B` of a module-functor endomorphism
`h : F.comp (alphaPlusObj B M₂ Z) ⟶ F.comp (alphaPlusObj B M₂ Z)`. -/
def modPartialTrace (Z : B) {F : LeftLinearFunctor B M₁ M₂}
    (h : F.comp (alphaPlusObj B M₂ Z) ⟶ F.comp (alphaPlusObj B M₂ Z)) : F ⟶ F :=
  (LeftLinearFunctor.rightUnitorComp F).inv ≫
    LeftLinearFunctor.whiskerLeftComp F (ε (alphaPlus B M₂)) ≫
    LeftLinearFunctor.whiskerLeftComp F ((alphaPlus B M₂).map (pivCoev Z)) ≫
    LeftLinearFunctor.whiskerLeftComp F (δ (alphaPlus B M₂) Zᘁ Z) ≫
    (LeftLinearFunctor.assocComp F (alphaPlusObj B M₂ Z) (alphaPlusObj B M₂ Zᘁ)).inv ≫
    LeftLinearFunctor.whiskerRightComp h (alphaPlusObj B M₂ Zᘁ) ≫
    (LeftLinearFunctor.assocComp F (alphaPlusObj B M₂ Z) (alphaPlusObj B M₂ Zᘁ)).hom ≫
    LeftLinearFunctor.whiskerLeftComp F (μ (alphaPlus B M₂) Zᘁ Z) ≫
    LeftLinearFunctor.whiskerLeftComp F ((alphaPlus B M₂).map (ε_ Z Zᘁ)) ≫
    LeftLinearFunctor.whiskerLeftComp F (η (alphaPlus B M₂)) ≫
    (LeftLinearFunctor.rightUnitorComp F).hom

lemma modPartialTrace_app (Z : B) {F : LeftLinearFunctor B M₁ M₂}
    (h : F.comp (alphaPlusObj B M₂ Z) ⟶ F.comp (alphaPlusObj B M₂ Z)) (m : M₁) :
    (modPartialTrace Z h).hom.app m =
      (λₗ[B] (F.toFunctor.obj m)).inv ≫
        pivCoev Z ⊵ₗ (F.toFunctor.obj m) ≫
        (αₗ Zᘁ Z (F.toFunctor.obj m)).hom ≫
        Zᘁ ⊴ₗ (h.hom.app m) ≫
        (αₗ Zᘁ Z (F.toFunctor.obj m)).inv ≫
        ε_ Z Zᘁ ⊵ₗ (F.toFunctor.obj m) ≫
        (λₗ[B] (F.toFunctor.obj m)).hom := by
  let hm : Z ⊙ₗ F.toFunctor.obj m ⟶ Z ⊙ₗ F.toFunctor.obj m := h.hom.app m
  change 𝟙 (F.toFunctor.obj m) ≫ (λₗ[B] (F.toFunctor.obj m)).inv ≫
    pivCoev Z ⊵ₗ (F.toFunctor.obj m) ≫ (αₗ Zᘁ Z (F.toFunctor.obj m)).hom ≫
    𝟙 ((Zᘁ : B) ⊙ₗ Z ⊙ₗ F.toFunctor.obj m) ≫ Zᘁ ⊴ₗ hm ≫
    𝟙 ((Zᘁ : B) ⊙ₗ Z ⊙ₗ F.toFunctor.obj m) ≫ (αₗ Zᘁ Z (F.toFunctor.obj m)).inv ≫
    ε_ Z Zᘁ ⊵ₗ (F.toFunctor.obj m) ≫ (λₗ[B] (F.toFunctor.obj m)).hom ≫
    𝟙 (F.toFunctor.obj m) =
    (λₗ[B] (F.toFunctor.obj m)).inv ≫ pivCoev Z ⊵ₗ (F.toFunctor.obj m) ≫
    (αₗ Zᘁ Z (F.toFunctor.obj m)).hom ≫ Zᘁ ⊴ₗ hm ≫
    (αₗ Zᘁ Z (F.toFunctor.obj m)).inv ≫ ε_ Z Zᘁ ⊵ₗ (F.toFunctor.obj m) ≫
    (λₗ[B] (F.toFunctor.obj m)).hom
  simp only [id_comp, comp_id]

lemma modPartialTrace_naturality (Z : B) {F G : LeftLinearFunctor B M₁ M₂} (τ : F ⟶ G)
    (hF : F.comp (alphaPlusObj B M₂ Z) ⟶ F.comp (alphaPlusObj B M₂ Z))
    (hG : G.comp (alphaPlusObj B M₂ Z) ⟶ G.comp (alphaPlusObj B M₂ Z))
    (hcomm : LeftLinearFunctor.whiskerRightComp τ (alphaPlusObj B M₂ Z) ≫ hG =
      hF ≫ LeftLinearFunctor.whiskerRightComp τ (alphaPlusObj B M₂ Z)) :
    τ ≫ modPartialTrace Z hG = modPartialTrace Z hF ≫ τ := by
  ext m
  let fF : Z ⊙ₗ F.toFunctor.obj m ⟶ Z ⊙ₗ F.toFunctor.obj m := hF.hom.app m
  let fG : Z ⊙ₗ G.toFunctor.obj m ⟶ Z ⊙ₗ G.toFunctor.obj m := hG.hom.app m
  have hc : Z ⊴ₗ τ.hom.app m ≫ fG = fF ≫ Z ⊴ₗ τ.hom.app m :=
    congrArg (fun k ↦ k.hom.app m) hcomm
  have hinv : Zᘁ ⊴ₗ Z ⊴ₗ τ.hom.app m ≫ (αₗ Zᘁ Z (G.toFunctor.obj m)).inv =
      (αₗ Zᘁ Z (F.toFunctor.obj m)).inv ≫ (Zᘁ ⊗ Z) ⊴ₗ τ.hom.app m := by
    rw [tensor_actionHomRight, Iso.inv_hom_id_assoc]
  rw [LeftLinearFunctor.comp_hom_app, LeftLinearFunctor.comp_hom_app,
    modPartialTrace_app, modPartialTrace_app]
  change τ.hom.app m ≫ (λₗ[B] (G.toFunctor.obj m)).inv ≫ pivCoev Z ⊵ₗ G.toFunctor.obj m ≫
      (αₗ Zᘁ Z (G.toFunctor.obj m)).hom ≫ Zᘁ ⊴ₗ fG ≫ (αₗ Zᘁ Z (G.toFunctor.obj m)).inv ≫
      ε_ Z Zᘁ ⊵ₗ G.toFunctor.obj m ≫ (λₗ[B] (G.toFunctor.obj m)).hom =
    ((λₗ[B] (F.toFunctor.obj m)).inv ≫ pivCoev Z ⊵ₗ F.toFunctor.obj m ≫
      (αₗ Zᘁ Z (F.toFunctor.obj m)).hom ≫ Zᘁ ⊴ₗ fF ≫ (αₗ Zᘁ Z (F.toFunctor.obj m)).inv ≫
      ε_ Z Zᘁ ⊵ₗ F.toFunctor.obj m ≫ (λₗ[B] (F.toFunctor.obj m)).hom) ≫ τ.hom.app m
  simp only [assoc]
  rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc,
    tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, hc,
    actionHomRight_comp_assoc, reassoc_of% hinv, action_exchange_assoc,
    ← actionUnitIso_hom_naturality]

/-- Cyclicity of `modPartialTrace` with respect to morphisms `g : Z ⟶ Z'` in `B`. -/
theorem modPartialTrace_cyclicity {Z Z' : B} {F : LeftLinearFunctor B M₁ M₂}
    (g : Z ⟶ Z') (h : F.comp (alphaPlusObj B M₂ Z') ⟶ F.comp (alphaPlusObj B M₂ Z)) :
    modPartialTrace Z (LeftLinearFunctor.whiskerLeftComp F ((alphaPlus B M₂).map g) ≫ h) =
      modPartialTrace Z' (h ≫ LeftLinearFunctor.whiskerLeftComp F ((alphaPlus B M₂).map g)) := by
  ext m
  let n := F.toFunctor.obj m
  let hm : Z' ⊙ₗ n ⟶ Z ⊙ₗ n := h.hom.app m
  rw [modPartialTrace_app, modPartialTrace_app]
  change (λₗ[B] n).inv ≫ pivCoev Z ⊵ₗ n ≫ (αₗ Zᘁ Z n).hom ≫
      Zᘁ ⊴ₗ (g ⊵ₗ n ≫ hm) ≫ (αₗ Zᘁ Z n).inv ≫ ε_ Z Zᘁ ⊵ₗ n ≫ (λₗ[B] n).hom =
    (λₗ[B] n).inv ≫ pivCoev Z' ⊵ₗ n ≫ (αₗ Z'ᘁ Z' n).hom ≫
      Z'ᘁ ⊴ₗ (hm ≫ g ⊵ₗ n) ≫ (αₗ Z'ᘁ Z' n).inv ≫ ε_ Z' Z'ᘁ ⊵ₗ n ≫ (λₗ[B] n).hom
  congr 1
  have hcoev : pivCoev Z ⊵ₗ n ≫ (αₗ Zᘁ Z n).hom ≫ Zᘁ ⊴ₗ (g ⊵ₗ n) =
      pivCoev Z' ⊵ₗ n ≫ (αₗ Z'ᘁ Z' n).hom ≫ (gᘁ) ⊵ₗ (Z' ⊙ₗ n) := by
    rw [← cancel_mono (αₗ Zᘁ Z' n).inv, assoc, assoc, assoc, assoc]
    have h1 : (αₗ Zᘁ Z n).hom ≫ Zᘁ ⊴ₗ (g ⊵ₗ n) ≫ (αₗ Zᘁ Z' n).inv = (Zᘁ ◁ g) ⊵ₗ n :=
      (whiskerLeft_actionHomLeft Zᘁ g n).symm
    have h2 : (αₗ Z'ᘁ Z' n).hom ≫ (gᘁ) ⊵ₗ (Z' ⊙ₗ n) ≫ (αₗ Zᘁ Z' n).inv = (gᘁ ▷ Z') ⊵ₗ n :=
      (whiskerRight_actionHomLeft Z' (gᘁ) n).symm
    rw [h1, h2, ← comp_actionHomLeft, ← comp_actionHomLeft,
      pivotalExactPairing_coevaluation_comp_rightAdjointMate_whiskerRight g]
  have hev : (gᘁ) ⊵ₗ (Z ⊙ₗ n) ≫ (αₗ Zᘁ Z n).inv ≫ ε_ Z Zᘁ ⊵ₗ n =
      Z'ᘁ ⊴ₗ (g ⊵ₗ n) ≫ (αₗ Z'ᘁ Z' n).inv ≫ ε_ Z' Z'ᘁ ⊵ₗ n := by
    rw [← cancel_epi (αₗ Z'ᘁ Z n).hom]
    have h1 : (αₗ Z'ᘁ Z n).hom ≫ (gᘁ) ⊵ₗ (Z ⊙ₗ n) ≫ (αₗ Zᘁ Z n).inv = (gᘁ ▷ Z) ⊵ₗ n :=
      (whiskerRight_actionHomLeft Z (gᘁ) n).symm
    have h2 : (αₗ Z'ᘁ Z n).hom ≫ Z'ᘁ ⊴ₗ (g ⊵ₗ n) ≫ (αₗ Z'ᘁ Z' n).inv = (Z'ᘁ ◁ g) ⊵ₗ n :=
      (whiskerLeft_actionHomLeft Z'ᘁ g n).symm
    rw [reassoc_of% h1, reassoc_of% h2, ← comp_actionHomLeft, ← comp_actionHomLeft,
      rightAdjointMate_comp_evaluation g]
  rw [actionHomRight_comp_assoc, reassoc_of% hcoev, ← action_exchange_assoc,
    reassoc_of% hev, ← actionHomRight_comp_assoc]

/-- Compatibility of `modPartialTrace` with `alphaPlus B M₂` on `B`. -/
theorem modPartialTrace_alphaPlus (Z X : B) (f : Z ⊗ X ⟶ Z ⊗ X) :
    modPartialTrace (M₁ := M₂) (M₂ := M₂) Z
      (μ (alphaPlus B M₂) Z X ≫ (alphaPlus B M₂).map f ≫ δ (alphaPlus B M₂) Z X) =
      (alphaPlus B M₂).map (leftPartialTrace Z f) := by
  ext m
  rw [modPartialTrace_app]
  change (λₗ[B] (X ⊙ₗ m)).inv ≫ pivCoev Z ⊵ₗ (X ⊙ₗ m) ≫ (αₗ Zᘁ Z (X ⊙ₗ m)).hom ≫
      Zᘁ ⊴ₗ ((αₗ Z X m).inv ≫ f ⊵ₗ m ≫ (αₗ Z X m).hom) ≫
      (αₗ Zᘁ Z (X ⊙ₗ m)).inv ≫ ε_ Z Zᘁ ⊵ₗ (X ⊙ₗ m) ≫ (λₗ[B] (X ⊙ₗ m)).hom =
    (leftPartialTrace Z f) ⊵ₗ m
  rw [leftPartialTrace]
  simp only [comp_actionHomLeft, leftUnitor_actionHom, whiskerRight_actionHomLeft,
    whiskerLeft_actionHomLeft, actionHomRight_comp, assoc,
    actionLeftUnitor_inv, actionAssoc_hom_eq, actionAssoc_inv_eq]
  simp [-actionHomRight_comp, ← actionHomRight_comp_assoc]

/-- Compatibility of `modPartialTrace` with precomposition by `G : LeftLinearFunctor B M₃ M₁`. -/
lemma modPartialTrace_precomp {M₃ : Type*} [Category* M₃] [MonoidalLeftAction B M₃]
    (Z : B) (G : LeftLinearFunctor B M₃ M₁) {F : LeftLinearFunctor B M₁ M₂}
    (h : F.comp (alphaPlusObj B M₂ Z) ⟶ F.comp (alphaPlusObj B M₂ Z))
    (h' : (G.comp F).comp (alphaPlusObj B M₂ Z) ⟶ (G.comp F).comp (alphaPlusObj B M₂ Z))
    (hh' : ∀ m₃ : M₃, h'.hom.app m₃ = h.hom.app (G.toFunctor.obj m₃)) (m₃ : M₃) :
    (modPartialTrace Z h').hom.app m₃ = (modPartialTrace Z h).hom.app (G.toFunctor.obj m₃) := by
  simp only [modPartialTrace_app, LeftLinearFunctor.comp_toFunctor, Functor.comp_obj, hh']

section ModPartialTraceLinear

variable [Preadditive B] [Linear ℂ B] [Preadditive M₂] [Linear ℂ M₂]

lemma modPartialTrace_zero (hb₂ : IsBilinearLeftAction ℂ B M₂) (Z : B)
    (F : LeftLinearFunctor B M₁ M₂) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    modPartialTrace Z (0 : F.comp (alphaPlusObj B M₂ Z) ⟶ F.comp (alphaPlusObj B M₂ Z)) = 0 := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  ext m
  rw [modPartialTrace_app, LeftLinearFunctor.zero_hom_app, LeftLinearFunctor.zero_hom_app]
  have hzero : Zᘁ ⊴ₗ (0 : Z ⊙ₗ F.toFunctor.obj m ⟶ Z ⊙ₗ F.toFunctor.obj m) = 0 := by
    let _ := (hb₂.1 Zᘁ).1
    exact Functor.map_zero (actionLeft M₂ Zᘁ) _ _
  change (λₗ[B] (F.toFunctor.obj m)).inv ≫ pivCoev Z ⊵ₗ (F.toFunctor.obj m) ≫
    (αₗ Zᘁ Z (F.toFunctor.obj m)).hom ≫
    Zᘁ ⊴ₗ (0 : Z ⊙ₗ F.toFunctor.obj m ⟶ Z ⊙ₗ F.toFunctor.obj m) ≫
    (αₗ Zᘁ Z (F.toFunctor.obj m)).inv ≫ ε_ Z Zᘁ ⊵ₗ (F.toFunctor.obj m) ≫
    (λₗ[B] (F.toFunctor.obj m)).hom = 0
  rw [hzero, zero_comp, comp_zero, comp_zero, comp_zero]

lemma modPartialTrace_add (hb₂ : IsBilinearLeftAction ℂ B M₂) (Z : B)
    {F : LeftLinearFunctor B M₁ M₂}
    (h₁ h₂ : F.comp (alphaPlusObj B M₂ Z) ⟶ F.comp (alphaPlusObj B M₂ Z)) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    modPartialTrace Z (h₁ + h₂) = modPartialTrace Z h₁ + modPartialTrace Z h₂ := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  ext m
  let f₁ : Z ⊙ₗ F.toFunctor.obj m ⟶ Z ⊙ₗ F.toFunctor.obj m := h₁.hom.app m
  let f₂ : Z ⊙ₗ F.toFunctor.obj m ⟶ Z ⊙ₗ F.toFunctor.obj m := h₂.hom.app m
  have hadd : Zᘁ ⊴ₗ (f₁ + f₂) = Zᘁ ⊴ₗ f₁ + Zᘁ ⊴ₗ f₂ :=
    @Functor.map_add _ _ _ _ _ _ (actionLeft M₂ Zᘁ) (hb₂.1 Zᘁ).1 _ _ f₁ f₂
  rw [modPartialTrace_app, LeftLinearFunctor.add_hom_app, LeftLinearFunctor.add_hom_app,
    modPartialTrace_app, modPartialTrace_app]
  change (λₗ[B] (F.toFunctor.obj m)).inv ≫ pivCoev Z ⊵ₗ (F.toFunctor.obj m) ≫
      (αₗ Zᘁ Z (F.toFunctor.obj m)).hom ≫ Zᘁ ⊴ₗ (f₁ + f₂) ≫
      (αₗ Zᘁ Z (F.toFunctor.obj m)).inv ≫ ε_ Z Zᘁ ⊵ₗ (F.toFunctor.obj m) ≫
      (λₗ[B] (F.toFunctor.obj m)).hom =
    (λₗ[B] (F.toFunctor.obj m)).inv ≫ pivCoev Z ⊵ₗ (F.toFunctor.obj m) ≫
      (αₗ Zᘁ Z (F.toFunctor.obj m)).hom ≫ Zᘁ ⊴ₗ f₁ ≫
      (αₗ Zᘁ Z (F.toFunctor.obj m)).inv ≫ ε_ Z Zᘁ ⊵ₗ (F.toFunctor.obj m) ≫
      (λₗ[B] (F.toFunctor.obj m)).hom +
    (λₗ[B] (F.toFunctor.obj m)).inv ≫ pivCoev Z ⊵ₗ (F.toFunctor.obj m) ≫
      (αₗ Zᘁ Z (F.toFunctor.obj m)).hom ≫ Zᘁ ⊴ₗ f₂ ≫
      (αₗ Zᘁ Z (F.toFunctor.obj m)).inv ≫ ε_ Z Zᘁ ⊵ₗ (F.toFunctor.obj m) ≫
      (λₗ[B] (F.toFunctor.obj m)).hom
  rw [hadd, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add]

lemma modPartialTrace_smul (hb₂ : IsBilinearLeftAction ℂ B M₂) (Z : B)
    {F : LeftLinearFunctor B M₁ M₂} (c : ℂ)
    (h : F.comp (alphaPlusObj B M₂ Z) ⟶ F.comp (alphaPlusObj B M₂ Z)) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
    modPartialTrace Z (c • h) = c • modPartialTrace Z h := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  let _ := LeftLinearFunctor.linearOfBilinear (M₁ := M₁) hb₂
  ext m
  let f : Z ⊙ₗ F.toFunctor.obj m ⟶ Z ⊙ₗ F.toFunctor.obj m := h.hom.app m
  have hsmul : Zᘁ ⊴ₗ (c • f) = c • (Zᘁ ⊴ₗ f) := by
    let _ := (hb₂.1 Zᘁ).1
    let _ := (hb₂.1 Zᘁ).2
    exact Functor.map_smul (actionLeft M₂ Zᘁ) c f
  rw [modPartialTrace_app, LeftLinearFunctor.smul_hom_app, LeftLinearFunctor.smul_hom_app,
    modPartialTrace_app]
  change (λₗ[B] (F.toFunctor.obj m)).inv ≫ pivCoev Z ⊵ₗ (F.toFunctor.obj m) ≫
      (αₗ Zᘁ Z (F.toFunctor.obj m)).hom ≫ Zᘁ ⊴ₗ (c • f) ≫
      (αₗ Zᘁ Z (F.toFunctor.obj m)).inv ≫ ε_ Z Zᘁ ⊵ₗ (F.toFunctor.obj m) ≫
      (λₗ[B] (F.toFunctor.obj m)).hom =
    c • ((λₗ[B] (F.toFunctor.obj m)).inv ≫ pivCoev Z ⊵ₗ (F.toFunctor.obj m) ≫
      (αₗ Zᘁ Z (F.toFunctor.obj m)).hom ≫ Zᘁ ⊴ₗ f ≫
      (αₗ Zᘁ Z (F.toFunctor.obj m)).inv ≫ ε_ Z Zᘁ ⊵ₗ (F.toFunctor.obj m) ≫
      (λₗ[B] (F.toFunctor.obj m)).hom)
  rw [hsmul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]

lemma modPartialTrace_sum (hb₂ : IsBilinearLeftAction ℂ B M₂) (Z : B)
    {F : LeftLinearFunctor B M₁ M₂} {ι : Type*} (s : Finset ι)
    (h : ι → (F.comp (alphaPlusObj B M₂ Z) ⟶ F.comp (alphaPlusObj B M₂ Z))) :
    let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
    modPartialTrace Z (∑ i ∈ s, h i) = ∑ i ∈ s, modPartialTrace Z (h i) := by
  let _ := LeftLinearFunctor.preadditiveOfBilinear (M₁ := M₁) hb₂
  dsimp only
  classical
  induction s using Finset.induction with
  | empty => simp [modPartialTrace_zero hb₂]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, modPartialTrace_add hb₂, ih]

end ModPartialTraceLinear

end ModPartialTrace

end CategoryTheory
