/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedCoverDvr
public import PaperLib.FieldTheory.GaloisCohomology.FiniteField
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Clopen Splitting and Exactness of Closed-Fiber Pushforward

For a number field `F`, a set `S` of finite places, and `v : HeightOneSpectrum (S.integer F)`,
let `k_v := S.integer F ⧸ v.asIdeal` and `A_v := closedFiberRing F S v = R_∞ ⧸ v R_∞` be the closed
fiber ring of `R_∞ := sMaximalIntegralClosure F S S`. Following Artin--Grothendieck--Verdier
(SGA 4, Tome 2, Exp. VIII, §5, Cor. VIII.5.6) and Milne (*Étale Cohomology*, Ch. II--III), we prove:

1. **Clopen idempotent splitting** (`exists_layerFiber_split`, `exists_clopen_idempotent_lift`):
   every finite finitely-presented covering of `Spec (A_v ⊗_{k_v} M)` descends to a finite layer
   `B = layerFiberRing F S v L` and splits over a finite normal `M' ≥ M` into clopen charts.
2. **Exactness of closed-fiber pushforward** (`preservesEpimorphisms_closedFiberPushforward`):
   pushforward along `Spec A_v ⟶ Spec k_v` preserves epimorphisms of small étale abelian sheaves.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.Iwasawa.EtaleDim.ClosedFiberSplit

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits Opposite
open NumberField IsDedekindDomain
open scoped TensorProduct ZeroObject
open PaperLib.FieldTheory.GaloisCohomology PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.DedekindEtalePic PaperLib.NumberTheory.Iwasawa.UnramifiedPicVanish
  PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
  PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
  PaperLib.NumberTheory.Iwasawa.EtaleDim.StrictHenselPush
  PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointVanishing
  PaperLib.NumberTheory.Iwasawa.EtaleDim.ClosedImmersionExact
  PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedCoverDvr

universe u

variable {F : Type u} [Field F] [NumberField F]

/-! ### Section 1: Constant `ℤ/n` Sheaf and Clopen Splitting Helpers -/

section ClopenSplitting

/-- Constant small étale sheaf `ℤ/n` on `Spec R` (in `AddCommGrpCat.{u}`). -/
@[expose] def constZMod (R : Type u) [CommRing R] (n : ℕ) : EtSh R :=
  (constantSheaf (specScheme R).smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} (ZMod n)))

/-- Structural morphism `Spec (closedFiberRing F S v) ⟶ Spec (S.integer F ⧸ v.asIdeal)`. -/
@[expose] def closedFiberHom (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) :
    specScheme (closedFiberRing F S v) ⟶ specScheme (S.integer F ⧸ v.asIdeal) :=
  specHom (algebraMap (S.integer F ⧸ v.asIdeal) (closedFiberRing F S v))

/-- Unfolding `closedFiberHom` as `specHom` of the residue-field algebra map. -/
theorem closedFiberHom_def (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) : closedFiberHom (F := F) S v =
      specHom (algebraMap (S.integer F ⧸ v.asIdeal) (closedFiberRing F S v)) := rfl

private theorem etale_specAlgebraMap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] : Etale (specHom (algebraMap R S)) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

private theorem eqToHom_comp_eq {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) (hX : X = X)
    (hY : Y = Y) : eqToHom hX ≫ f ≫ eqToHom hY = f := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

attribute [local instance high] Algebra.TensorProduct.rightAlgebra in
private def algTensorEquivPi {k K M : Type u} [Field k] [Field K] [Field M] [Algebra k K]
    [Algebra k M] [FiniteDimensional k K] (hcard : Nat.card (K →ₐ[k] M) = Module.finrank k K) :
    K ⊗[k] M ≃ₐ[M] ((K →ₐ[k] M) → M) := by
  classical
  have : Finite (K →ₐ[k] M) := inferInstance; let _ : Fintype (K →ₐ[k] M) := Fintype.ofFinite _
  let ev : K ⊗[k] M →ₐ[M] ((K →ₐ[k] M) → M) := AlgHom.pi fun σ : K →ₐ[k] M ↦
    { toRingHom := (Algebra.TensorProduct.lift (σ.restrictScalars k) (AlgHom.id k M)
        (fun _ _ ↦ Commute.all _ _)).toRingHom
      commutes' := fun m ↦ by
        change Algebra.TensorProduct.lift (σ.restrictScalars k) (AlgHom.id k M) _ (1 ⊗ₜ[k] m) = m
        simp [Algebra.TensorProduct.lift_tmul] }
  have hsurj : Function.Surjective ev := by
    by_contra hns
    obtain ⟨φ, hφ0, hφker⟩ := (LinearMap.range ev.toLinearMap).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr fun htop ↦ hns fun y ↦
        LinearMap.mem_range.mp (htop ▸ Submodule.mem_top))
    have hcomb : ∑ σ : K →ₐ[k] M, φ (Pi.single σ 1) • (σ.toLinearMap : K →ₗ[k] M) = 0 := by
      ext x; simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        AlgHom.toLinearMap_apply, smul_eq_mul, LinearMap.zero_apply]
      have h0 : φ (ev (x ⊗ₜ 1)) = 0 := hφker (LinearMap.mem_range_self ev.toLinearMap (x ⊗ₜ 1))
      rw [show ev (x ⊗ₜ 1) = ∑ σ : K →ₐ[k] M, σ x • Pi.single σ (1 : M) by
        funext τ; simp [ev, Algebra.TensorProduct.lift_tmul, Finset.sum_apply, Pi.single_apply],
        map_sum] at h0; simpa [map_smul, smul_eq_mul, mul_comm] using h0
    have hall : ∀ σ : K →ₐ[k] M, φ (Pi.single σ 1) = 0 :=
      Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap k K M) _ hcomb
    apply hφ0; refine LinearMap.ext fun v ↦ ?_
    rw [show v = ∑ σ : K →ₐ[k] M, v σ • Pi.single σ (1 : M) by
      funext τ; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_eq_zero fun σ _ ↦ by rw [map_smul, hall σ, smul_zero]
  let eC := Algebra.TensorProduct.commRight k M K
  have : FiniteDimensional M (K ⊗[k] M) := Module.Finite.equiv eC.toLinearEquiv
  have hfin : Module.finrank M (K ⊗[k] M) = Module.finrank M ((K →ₐ[k] M) → M) := by
    rw [← eC.toLinearEquiv.finrank_eq, Module.finrank_baseChange, Module.finrank_pi,
      ← Nat.card_eq_fintype_card, hcard]
  exact AlgEquiv.ofBijective ev
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f := ev.toLinearMap)).mpr
      hsurj, hsurj⟩

/-- Glues sections of an étale abelian sheaf over pairwise orthogonal clopen idempotent charts
covering an affine étale chart `Spec T ⟶ Spec A`. -/
theorem exists_unique_glued_clopen_section {A T : Type u} [CommRing A] [CommRing T]
    [Algebra A T] [Algebra.Etale A T] {ι : Type u} [Fintype ι] (e : ι → T)
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0) (he_sum : ∑ i, e i = 1) (G : EtSh A)
    (UT : (specScheme A).Etale) (hUT : UT = MorphismProperty.Over.mk _ (specHom (algebraMap A T))
      ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr
        (RingHom.etale_algebraMap.mpr inferInstance)))
    (U : ι → (specScheme A).Etale)
    (hU : ∀ i, U i = MorphismProperty.Over.mk _ (specHom (algebraMap A (Localization.Away (e i))))
      ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr
        (RingHom.etale_algebraMap.mpr inferInstance)))
    (fU : ∀ i, U i ⟶ UT)
    (hfU : ∀ i, (fU i).left = eqToHom (congrArg (fun X : (specScheme A).Etale ↦ X.left) (hU i)) ≫
      specHom (algebraMap T (Localization.Away (e i))) ≫
        eqToHom (congrArg (fun X : (specScheme A).Etale ↦ X.left) hUT.symm))
    (s : ∀ i, G.obj.obj (op (U i))) :
    ∃! t : G.obj.obj (op UT), ∀ i, (G.obj.map (fU i).op).hom t = s i := by
  classical
  subst hUT; let mkZ {C : AddCommGrpCat.{u}} (a : C) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ C :=
    AddCommGrpCat.ofHom ({ toFun := fun n ↦ n.down • a, map_zero' := by simp
                           map_add' := fun _ _ ↦ by simp [add_zsmul] } : ULift.{u} ℤ →+ C)
  have hfU_eq (i : ι) : (fU i).left = eqToHom (congrArg (fun X : (specScheme A).Etale ↦ X.left)
      (hU i)) ≫ specHom (algebraMap T (Localization.Away (e i))) :=
    (hfU i).trans (congrArg (eqToHom _ ≫ ·) (Category.comp_id _))
  have hcov : Sieve.ofArrows U fU ∈ (specScheme A).smallEtaleTopology
      (MorphismProperty.Over.mk _ (specHom (algebraMap A T)) etale_specAlgebraMap) := by
    refine (ofArrows_mem_smallEtaleTopology_iff fU).mpr (Set.eq_univ_iff_forall.mpr fun p ↦ ?_)
    obtain ⟨i, hi⟩ : ∃ i : ι, e i ∉ p.asIdeal := by
      by_contra hall; push Not at hall
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal
        (he_sum ▸ p.asIdeal.sum_mem fun i _ ↦ hall i) isUnit_one)
    obtain ⟨q, hq⟩ := (PrimeSpectrum.localization_away_comap_range
      (Localization.Away (e i)) (e i)).symm.subset hi
    let hUiL : (U i).left = specScheme (Localization.Away (e i)) :=
      congrArg (fun X : (specScheme A).Etale ↦ X.left) (hU i)
    refine Set.mem_iUnion.mpr ⟨i, (eqToHom hUiL.symm : _ ⟶ (U i).left) q, ?_⟩; rw [hfU_eq i]
    refine (Scheme.Hom.comp_apply (eqToHom hUiL.symm)
      (eqToHom hUiL ≫ specHom (algebraMap T (Localization.Away (e i)))) q).symm.trans ?_
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]; exact hq
  have hsh := (Presieve.isSheafFor_iff_generate (Presieve.ofArrows U fU)).mpr
    (G.property (AddCommGrpCat.of (ULift.{u} ℤ)) (Sieve.ofArrows U fU) hcov)
  have hhr {V : (specScheme A).Etale} {g : V ⟶ _} (hg : Presieve.ofArrows U fU g) :
      ∃ (i : ι) (h : U i = V), eqToHom h.symm ≫ fU i = g := by
    rcases hg with ⟨i⟩; exact ⟨i, rfl, Category.id_comp _⟩
  let fam : Presieve.FamilyOfElements (G.obj ⋙ coyoneda.obj (op (AddCommGrpCat.of (ULift.{u} ℤ))))
      (Presieve.ofArrows U fU) := fun _ _ hg ↦ mkZ (s (Classical.choose (hhr hg))) ≫
    G.obj.map (eqToHom (congrArg op (Classical.choose_spec (hhr hg)).1))
  have hempty {V : (specScheme A).Etale} {i j : ι} (hij : i ≠ j) (g₁ : V ⟶ U i) (g₂ : V ⟶ U j)
      (hcomm : g₁ ≫ fU i = g₂ ≫ fU j) : IsEmpty V.left := ⟨fun x ↦ by
    have hnotMem (k : ι) (gk : V ⟶ U k) : e k ∉ ((fU k).left (gk.left x)).asIdeal := by
      let hUkL : (U k).left = _ := congrArg (fun X : (specScheme A).Etale ↦ X.left) (hU k)
      rw [show (fU k).left (gk.left x) = PrimeSpectrum.comap
        (algebraMap T (Localization.Away (e k))) ((eqToHom hUkL) (gk.left x)) by
          rw [hfU_eq k]; exact Scheme.Hom.comp_apply (eqToHom hUkL) _ (gk.left x)]
      exact (PrimeSpectrum.localization_away_comap_range _ (e k)).subset ⟨_, rfl⟩
    exact ((fU i).left (g₁.left x)).isPrime.mul_notMem (hnotMem i g₁)
      ((congrArg (fun ψ : V ⟶ _ ↦ ψ.left x) hcomm : (fU i).left (g₁.left x) = _) ▸ hnotMem j g₂)
      ((he_orth i j hij).symm ▸ ((fU i).left (g₁.left x)).asIdeal.zero_mem)⟩
  have hsub {V : (specScheme A).Etale} (hV : IsEmpty V.left) : Subsingleton (G.obj.obj (op V)) :=
    ⟨fun a b ↦ by simpa [mkZ] using ConcreteCategory.congr_hom ((G.property
      (AddCommGrpCat.of (ULift.{u} ℤ)) ⊥ ((mem_smallEtaleTopology_iff _).mpr fun x ↦
        hV.elim x)).isSeparatedFor.ext (t₁ := mkZ a) (t₂ := mkZ b) fun _ _ hf ↦ hf.elim) ⟨1⟩⟩
  have hfam (i : ι) : fam (fU i) ⟨i⟩ = mkZ (s i) := by
    dsimp only [fam]; have hspec := Classical.choose_spec (hhr (Presieve.ofArrows.mk i))
    by_cases hii' : Classical.choose (hhr (Presieve.ofArrows.mk i)) = i
    · exact (by rintro _ rfl hEq; simp : ∀ (j : ι) (_ : j = i) (hEq : U j = U i),
        mkZ (s j) ≫ G.obj.map (eqToHom (congrArg op hEq)) = mkZ (s i)) _ hii' hspec.1
    · have := hsub (hempty hii' (eqToHom hspec.1.symm) (𝟙 (U i))
        (hspec.2.trans (Category.id_comp _).symm))
      exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ Subsingleton.elim _ _)
  obtain ⟨φ, hφ, hφ_uniq⟩ := hsh fam fun _ _ V g₁ g₂ _ _ hf₁ hf₂ hcomm ↦ by
    rcases hf₁ with ⟨i⟩; rcases hf₂ with ⟨j⟩; rw [hfam i, hfam j]
    by_cases hij : i = j
    · subst hij
      have hopen : IsOpenImmersion (fU i).left := by
        rw [hfU_eq i]; exact @IsOpenImmersion.comp _ _ _ _ _ inferInstance
          (AlgebraicGeometry.IsOpenImmersion.of_isLocalization (e i))
      have : Mono (fU i).left := hopen.mono
      rw [MorphismProperty.Over.Hom.ext ((cancel_mono (fU i).left).mp
        (congrArg (fun ψ : V ⟶ _ ↦ ψ.left) hcomm))]
    · have := hsub (hempty hij g₁ g₂ hcomm)
      exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ Subsingleton.elim _ _)
  refine ⟨φ.hom ⟨1⟩, fun i ↦ by
    simpa [mkZ] using ConcreteCategory.congr_hom ((hφ (fU i) ⟨i⟩).trans (hfam i)) ⟨1⟩,
    fun t' ht' ↦ by
      simpa [mkZ] using ConcreteCategory.congr_hom (hφ_uniq (mkZ t') fun _ _ hf ↦ by
        rcases hf with ⟨i⟩; rw [hfam i]; exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ by
          change (G.obj.map (fU i).op).hom (n.down • t') = n.down • s i; rw [map_zsmul, ht' i]))
        ⟨1⟩⟩

attribute [local instance high] Algebra.TensorProduct.rightAlgebra Pi.algebra in
private theorem exists_piField_split {k B W : Type u} [Field k] [Finite k] [CommRing B]
    [Algebra k B] [Finite W] (K : W → Type u) [∀ w, Field (K w)] [∀ w, Finite (K w)]
    [∀ w, Algebra k (K w)] (ePi : B ≃ₐ[k] ∀ w : W, K w)
    (M : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M] :
    ∃ (M₁ : IntermediateField k (SeparableClosure k)) (_ : FiniteDimensional k M₁)
      (_ : Normal k M₁), Finite (B →ₐ[k] SeparableClosure k) ∧ M ≤ M₁ ∧
      ∀ (N : IntermediateField k (SeparableClosure k)) [FiniteDimensional k N] [Normal k N],
        M₁ ≤ N →
        ∃ e : B ⊗[k] N ≃+* ((B →ₐ[k] SeparableClosure k) → N),
          ∀ (b : B) (n : N) (τ : B →ₐ[k] SeparableClosure k),
            ((e (b ⊗ₜ n) τ : N) : SeparableClosure k) = τ b * (n : SeparableClosure k) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W; have : PerfectField k := PerfectField.ofFinite
  have (w : W) : Module.Finite k (K w) := Module.Finite.of_finite
  let embW (w : W) : K w →ₐ[k] SeparableClosure k := IsSepClosed.lift
  have (w : W) : FiniteDimensional k (embW w).fieldRange :=
    have : Finite (embW w).fieldRange := Finite.of_surjective
      (fun x : K w ↦ (⟨embW w x, ⟨x, rfl⟩⟩ : (embW w).fieldRange))
      fun ⟨_, x, h⟩ ↦ ⟨x, Subtype.ext h⟩
    Module.Finite.of_finite
  let supW : IntermediateField k (SeparableClosure k) := ⨆ w : W, (embW w).fieldRange
  let M₁0 := M ⊔ supW
  have : FiniteDimensional k M₁0 :=
    have : FiniteDimensional k supW := IntermediateField.finiteDimensional_iSup_of_finite
    IntermediateField.finiteDimensional_sup M supW
  let M₁ := IntermediateField.normalClosure k M₁0 (SeparableClosure k)
  have hS (w : W) (f : ∀ u : W, K u) : f * Pi.single w 1 = Pi.single w (f w) := by
    funext u; by_cases h : u = w; · { subst h; simp }; · simp [h]
  have hex (τ : B →ₐ[k] SeparableClosure k) : ∃ w : W, τ (ePi.symm (Pi.single w 1)) = 1 := by
    have hsum1 : ∑ w : W, τ (ePi.symm (Pi.single w 1)) = 1 := by
      rw [← map_sum, ← map_sum, show (∑ w : W, Pi.single w (1 : K w)) = 1 by
        funext u; simp [Finset.sum_apply], map_one, map_one]
    by_contra hall; push Not at hall
    have h0 (w : W) : τ (ePi.symm (Pi.single w 1)) = 0 := (mul_eq_zero.mp (by
      rw [mul_sub, mul_one, ← map_mul, ← map_mul, hS, Pi.single_eq_same, sub_self])).resolve_right
        (sub_ne_zero.mpr (hall w))
    simp [h0] at hsum1
  let hHomEquiv : (B →ₐ[k] SeparableClosure k) ≃ Σ w : W, (K w →ₐ[k] SeparableClosure k) :=
    { toFun := fun τ ↦ let w := Classical.choose (hex τ)
        ⟨w, { toFun := fun y ↦ τ (ePi.symm (Pi.single w y))
              map_one' := Classical.choose_spec (hex τ)
              map_mul' := fun x y ↦ by rw [← map_mul, ← map_mul, Pi.single_mul]
              map_zero' := by rw [Pi.single_zero, map_zero, map_zero]
              map_add' := fun x y ↦ by rw [← map_add, ← map_add, Pi.single_add]
              commutes' := fun c ↦ by
                change τ (ePi.symm (Pi.single w (algebraMap k (∀ u : W, K u) c w))) = _
                rw [← hS, map_mul, map_mul, ePi.symm.commutes, AlgHom.commutes,
                  Classical.choose_spec (hex τ), mul_one] }⟩
      invFun := fun ⟨w, σ⟩ ↦ (σ.comp (Pi.evalAlgHom k K w)).comp ePi.toAlgHom
      left_inv := fun τ ↦ AlgHom.ext fun b ↦ by
        let w := Classical.choose (hex τ); change τ (ePi.symm (Pi.single w (ePi b w))) = τ b
        rw [← hS w (ePi b), map_mul, map_mul, Classical.choose_spec (hex τ), mul_one,
          ePi.symm_apply_apply]
      right_inv := fun ⟨w, σ⟩ ↦ by
        let τ := (σ.comp (Pi.evalAlgHom k K w)).comp ePi.toAlgHom
        have hw : Classical.choose (hex τ) = w := by
          have hsp := Classical.choose_spec (hex τ); by_contra hne
          change σ (ePi (ePi.symm (Pi.single _ 1)) w) = 1 at hsp
          rw [ePi.apply_symm_apply, Pi.single_eq_of_ne' hne 1, map_zero] at hsp
          exact zero_ne_one hsp
        refine Sigma.ext hw ((by rintro _ rfl f hf; exact heq_of_eq (AlgHom.ext hf) :
          ∀ (u : W) (hu : u = w) (f : K u →ₐ[k] SeparableClosure k),
            (∀ y : K u, f y = σ (hu ▸ y)) → HEq f σ) _ hw _ fun y ↦ ?_)
        change σ (ePi (ePi.symm (Pi.single (Classical.choose (hex τ)) y)) w) = _
        rw [ePi.apply_symm_apply, show ∀ (u : W) (hu : u = w) (y : K u),
          Pi.single (M := K) u y w = hu ▸ y by rintro _ rfl _; simp] }
  have hfinHom : Finite (B →ₐ[k] SeparableClosure k) :=
    have _inst (w : W) : Finite (K w →ₐ[k] SeparableClosure k) := inferInstance
    Finite.of_equiv _ hHomEquiv.symm
  refine ⟨M₁, _root_.normalClosure.is_finiteDimensional k M₁0 _,
    _root_.normalClosure.normal k M₁0 _, hfinHom,
    le_sup_left.trans (IntermediateField.le_normalClosure M₁0), fun N _ _ hM₁N ↦ ?_⟩
  have hfac (w : W) (σ : K w →ₐ[k] SeparableClosure k) : σ.fieldRange ≤ N := by
    have h1 : (embW w).fieldRange ≤ N := ((le_iSup (fun u : W ↦ (embW u).fieldRange) w).trans
      (le_sup_right.trans (IntermediateField.le_normalClosure M₁0))).trans hM₁N
    rintro _ ⟨x, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (σ x)).mem_intermediateField_of_minpoly_splits <| by
      rw [(minpoly.algHom_eq σ σ.injective x).trans
        (minpoly.algHom_eq (embW w) (embW w).injective x).symm,
        ← IntermediateField.minpoly_eq (⟨embW w x, h1 ⟨x, rfl⟩⟩ : N)]
      exact Normal.splits inferInstance (⟨embW w x, h1 ⟨x, rfl⟩⟩ : N)
  let eqHom (w : W) : (K w →ₐ[k] N) ≃ (K w →ₐ[k] SeparableClosure k) :=
    { toFun := fun f ↦ N.val.comp f
      invFun := fun g ↦ g.codRestrict N.toSubalgebra fun x ↦ hfac w g ⟨x, rfl⟩
      left_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl, right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl }
  have hcardW (w : W) : Nat.card (K w →ₐ[k] N) = Module.finrank k (K w) := by
    have : PerfectField (SeparableClosure k) := Algebra.IsAlgebraic.perfectField (K := k)
    have : IsAlgClosed (SeparableClosure k) := IsSepClosed.isAlgClosed_of_perfectField _
    rw [Nat.card_congr (eqHom w), Nat.card_eq_fintype_card]; exact AlgHom.card k (K w) _
  let eEach (w : W) : K w ⊗[k] N ≃ₐ[N] (K w →ₐ[k] SeparableClosure k) → N :=
    (algTensorEquivPi (hcardW w)).trans (AlgEquiv.piCongrLeft' N (fun _ ↦ N) (eqHom w))
  let eTens1 : B ⊗[k] N ≃ₐ[N] (∀ w : W, K w ⊗[k] N) :=
    let e0 := ((Algebra.TensorProduct.congr ePi (AlgEquiv.refl : N ≃ₐ[k] N)).trans
      (Algebra.TensorProduct.comm k (∀ w : W, K w) N)).trans
      ((Algebra.TensorProduct.piRight k k N K).trans
        (AlgEquiv.piCongrRight fun w ↦ Algebra.TensorProduct.comm k N (K w)))
    AlgEquiv.ofRingEquiv (f := e0.toRingEquiv) fun n ↦ by
      funext w; change e0 (1 ⊗ₜ[k] n) w = 1 ⊗ₜ[k] n; dsimp only [e0]; simp
  let eTens3 : (∀ w : W, (K w →ₐ[k] SeparableClosure k) → N) ≃ₐ[N]
      ((B →ₐ[k] SeparableClosure k) → N) :=
    { toFun := fun f τ ↦ f (hHomEquiv τ).1 (hHomEquiv τ).2
      invFun := fun g w σ ↦ g (hHomEquiv.symm ⟨w, σ⟩)
      left_inv := fun f ↦ by funext w σ; dsimp only; rw [hHomEquiv.apply_symm_apply]
      right_inv := fun g ↦ by funext τ; simp
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  refine ⟨(eTens1.trans ((AlgEquiv.piCongrRight eEach).trans eTens3)).toRingEquiv, fun b n τ ↦ ?_⟩
  change ((eEach (hHomEquiv τ).1 (eTens1 (b ⊗ₜ n) (hHomEquiv τ).1) (hHomEquiv τ).2 : N) :
    SeparableClosure k) = τ b * (n : SeparableClosure k)
  rw [show eTens1 (b ⊗ₜ n) (hHomEquiv τ).1 = ePi b (hHomEquiv τ).1 ⊗ₜ n by
        dsimp only [eTens1]; simp,
    show (eEach (hHomEquiv τ).1 (ePi b (hHomEquiv τ).1 ⊗ₜ n) (hHomEquiv τ).2 : N) =
      ((eqHom (hHomEquiv τ).1).symm (hHomEquiv τ).2) (ePi b (hHomEquiv τ).1) * n by
      dsimp only [eEach, AlgEquiv.piCongrLeft']; unfold algTensorEquivPi
      simp [Algebra.TensorProduct.lift_tmul], Subalgebra.coe_mul]
  exact congrArg (· * (n : SeparableClosure k))
    (congrArg (fun φ : B →ₐ[k] SeparableClosure k ↦ φ b) (hHomEquiv.left_inv τ))

/-- Splits the finite-layer closed fiber `B = layerFiberRing F S v L` over a sufficiently large
finite normal extension `M₁ ≥ M` of `k_v`, with explicit evaluation on pure tensors. -/
theorem exists_layerFiber_split (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S) :
    let k := S.integer F ⧸ v.asIdeal; let _ : Field k := Ideal.Quotient.field v.asIdeal
    let B := layerFiberRing F S v L
    ∀ (M : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M],
    ∃ (M₁ : IntermediateField k (SeparableClosure k)) (_ : FiniteDimensional k M₁)
      (_ : Normal k M₁), Finite (B →ₐ[k] SeparableClosure k) ∧ M ≤ M₁ ∧
      ∀ (N : IntermediateField k (SeparableClosure k)) [FiniteDimensional k N] [Normal k N],
        M₁ ≤ N →
        ∃ e : B ⊗[k] N ≃+* ((B →ₐ[k] SeparableClosure k) → N),
          ∀ (b : B) (n : N) (τ : B →ₐ[k] SeparableClosure k),
            ((e (b ⊗ₜ n) τ : N) : SeparableClosure k) = τ b * (n : SeparableClosure k) := by
  classical
  intro k _ B M _; have : Finite k := finite_residueField_sInteger F S v
  have : NumberField L.field := instNumberFieldUnramifiedSepLayer L; let RL := layerSInt F S L
  let W := { w : HeightOneSpectrum RL // w.asIdeal.comap (algebraMap (S.integer F) RL) = v.asIdeal }
  have : Finite W := finite_primesOverSInteger F S v L; let _ : Fintype W := Fintype.ofFinite W
  let _ (w : W) : Field (RL ⧸ w.1.asIdeal) := Ideal.Quotient.field w.1.asIdeal
  have (w : W) : Finite (RL ⧸ w.1.asIdeal) :=
    finite_residueField_sInteger L.field (primesAbovePullback (E := L.field) S) w.1
  let _ (w : W) : Algebra k (RL ⧸ w.1.asIdeal) := (layerQuotHom F S v L w).toAlgebra
  exact exists_piField_split (fun w : W ↦ RL ⧸ w.1.asIdeal) (layerFiberEquivPi F S v L) M

/-- Natural transition `k_v`-algebra homomorphism between finite-layer closed fibers. -/
@[expose] def layerFiberInc (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) {L₁ L₂ : UnramifiedSepLayer F S}
    (h : L₁.field ≤ L₂.field) :
    layerFiberRing F S v L₁ →ₐ[S.integer F ⧸ v.asIdeal] layerFiberRing F S v L₂ :=
  let _ : Algebra L₁.field L₂.field := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower F L₁.field L₂.field := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : NumberField L₁.field := instNumberFieldUnramifiedSepLayer L₁
  have : NumberField L₂.field := instNumberFieldUnramifiedSepLayer L₂
  let inc : layerSInt F S L₁ →+* layerSInt F S L₂ :=
    { toFun := fun x ↦ ⟨IntermediateField.inclusion h x.val, fun w hw ↦
        val_algMap_le_one (x.property (w.under (𝓞 L₁.field)) (by
          change (w.under (𝓞 L₁.field)).under (𝓞 F) ∉ S
          rwa [show (w.under (𝓞 L₁.field)).under (𝓞 F) = w.under (𝓞 F) from
            HeightOneSpectrum.ext (Ideal.ext fun _ ↦ Iff.rfl)]))⟩
      map_one' := Subtype.ext rfl, map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hcomp : inc.comp (algebraMap (S.integer F) (layerSInt F S L₁)) =
      algebraMap (S.integer F) (layerSInt F S L₂) :=
    RingHom.ext fun r ↦ Subtype.ext ((IntermediateField.inclusion h).commutes r.1)
  { toRingHom := Ideal.Quotient.lift (layerFiberIdeal F S v L₁)
      ((Ideal.Quotient.mk (layerFiberIdeal F S v L₂)).comp inc) (fun _ hu ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr <| by
          change inc _ ∈ v.asIdeal.map (algebraMap (S.integer F) (layerSInt F S L₂))
          rw [← hcomp, ← Ideal.map_map]; exact Ideal.mem_map_of_mem _ hu)
    commutes' := fun q ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact congrArg (Ideal.Quotient.mk (layerFiberIdeal F S v L₂)) (DFunLike.congr_fun hcomp r) }

/-- Action of `layerFiberInc` on quotient classes from `layerSInt`. -/
theorem layerFiberInc_mk (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) {L₁ L₂ : UnramifiedSepLayer F S}
    (h : L₁.field ≤ L₂.field) (y : layerSInt F S L₁) (y' : layerSInt F S L₂)
    (hy : (y'.1 : SeparableClosure F) = (y.1 : SeparableClosure F)) :
    layerFiberInc (F := F) S v h (Ideal.Quotient.mk (layerFiberIdeal F S v L₁) y) =
      Ideal.Quotient.mk (layerFiberIdeal F S v L₂) y' :=
  congrArg (Ideal.Quotient.mk (layerFiberIdeal F S v L₂)) (Subtype.ext (Subtype.ext hy.symm))

/-- The transition map `layerFiberInc` for `L.field ≤ L.field` is the identity. -/
@[simp] theorem layerFiberInc_refl (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S)
    (x : layerFiberRing F S v L) :
    layerFiberInc (F := F) S v le_rfl x = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact layerFiberInc_mk (F := F) S v le_rfl y y rfl

private theorem exists_residue_model_lift {k R S : Type u} [Field k] [Finite k] [CommRing R]
    [Algebra k R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (hRS_inj : Function.Injective (algebraMap R S)) (M₁ : IntermediateField k (SeparableClosure k))
    [FiniteDimensional k M₁] (ev : R →ₐ[k] M₁) {r : ℕ} (C₀ C : Fin r → Type u)
    [∀ j, CommRing (C₀ j)] [∀ j, Algebra R (C₀ j)] [∀ j, Algebra.FiniteType R (C₀ j)]
    [∀ j, CommRing (C j)] [∀ j, Algebra S (C j)] [∀ j, Algebra R (C j)]
    [∀ j, IsScalarTower R S (C j)] (φC₀ : ∀ j, C₀ j →ₐ[R] C j)
    (hcov : ∀ q : PrimeSpectrum S,
      ∃ (j : Fin r) (p : PrimeSpectrum (C j)), PrimeSpectrum.comap (algebraMap S (C j)) p = q) :
    ∃ (j : Fin r) (Lτ : IntermediateField k (SeparableClosure k)), FiniteDimensional k Lτ ∧
      M₁ ≤ Lτ ∧ ∃ ψ : C₀ j →+* Lτ, ∀ x : R,
        ((ψ (algebraMap R (C₀ j) x) : Lτ) : SeparableClosure k) = (ev x : SeparableClosure k) := by
  classical
  let mτ : Ideal R := RingHom.ker ev.toRingHom; have : mτ.IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, _, hq_prime, hq_under⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := R) (S := S)
    mτ ⊥ (by rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp hRS_inj]; exact bot_le)
  obtain ⟨j, p, hp⟩ := hcov ⟨q, hq_prime⟩
  let p₀ : Ideal (C₀ j) := p.asIdeal.comap (φC₀ j).toRingHom; have : p₀.IsPrime := .comap _
  have hp₀_under : p₀.comap (algebraMap R (C₀ j)) = mτ := by
    rw [Ideal.comap_comap, show (φC₀ j).toRingHom.comp (algebraMap R (C₀ j)) = algebraMap R (C j)
      from RingHom.ext (φC₀ j).commutes, IsScalarTower.algebraMap_eq R S (C j), ← Ideal.comap_comap]
    change Ideal.comap (algebraMap R S) (PrimeSpectrum.comap (algebraMap S (C j)) p).asIdeal = mτ
    rw [hp]; exact hq_under
  have : Nontrivial (C₀ j ⧸ p₀) := Ideal.Quotient.nontrivial_iff.mpr ‹p₀.IsPrime›.ne_top
  obtain ⟨n, _⟩ := Ideal.exists_maximal (C₀ j ⧸ p₀)
  let Eτ := (C₀ j ⧸ p₀) ⧸ n; let _ : Field Eτ := Ideal.Quotient.field n
  let qE : C₀ j →+* Eτ := (Ideal.Quotient.mk n).comp (Ideal.Quotient.mk p₀)
  have hqE_surj : Function.Surjective qE := Ideal.Quotient.mk_surjective.comp
    Ideal.Quotient.mk_surjective
  have hker_mτ : mτ ≤ RingHom.ker (qE.comp (algebraMap R (C₀ j))) := fun x hx ↦ by
    simp [qE, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_comap.mp (hp₀_under.symm ▸ hx))]
  let Kτ := R ⧸ mτ; have : IsDomain Kτ := Ideal.Quotient.isDomain mτ
  have : Finite M₁ := Module.finite_of_finite k; have : Finite Kτ :=
    Finite.of_injective _ (RingHom.kerLift_injective ev.toRingHom)
  let _ : Field Kτ := (Finite.isField_of_domain Kτ).toField
  let fKE : Kτ →+* Eτ := Ideal.Quotient.lift mτ (qE.comp (algebraMap R (C₀ j))) hker_mτ
  let _ : Algebra Kτ Eτ := fKE.toAlgebra; let _ : Module Kτ Eτ := Algebra.toModule
  have : IsScalarTower R Kτ Eτ := ⟨fun r x e ↦ by
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨c, rfl⟩ := hqE_surj e
    change qE (algebraMap R (C₀ j) (r * r')) * qE c = qE (r • (algebraMap R (C₀ j) r' * c))
    rw [Algebra.smul_def, map_mul, map_mul, map_mul, map_mul, mul_assoc]⟩
  have : Finite Eτ :=
    have : Algebra.FiniteType R Eτ := Algebra.FiniteType.of_surjective
      ({ toRingHom := qE, commutes' := fun _ ↦ rfl } : C₀ j →ₐ[R] Eτ) hqE_surj
    have : Algebra.FiniteType Kτ Eτ := Algebra.FiniteType.of_restrictScalars_finiteType R Kτ Eτ
    have : Module.Finite Kτ Eτ := finite_of_finite_type_of_isJacobsonRing Kτ Eτ
    Module.finite_of_finite Kτ
  have : PerfectField Kτ := PerfectField.ofFinite
  let _ : Algebra Kτ (SeparableClosure k) :=
    (M₁.val.toRingHom.comp (RingHom.kerLift ev.toRingHom)).toAlgebra
  let ιE : Eτ →ₐ[Kτ] SeparableClosure k := IsSepClosed.lift
  let _ : Algebra k Eτ := (fKE.comp ((Ideal.Quotient.mk mτ).comp (algebraMap k R))).toAlgebra
  let ιEk : Eτ →ₐ[k] SeparableClosure k :=
    { toRingHom := ιE.toRingHom
      commutes' := fun c ↦ by
        change ιE (algebraMap Kτ Eτ (Ideal.Quotient.mk mτ (algebraMap k R c))) = _
        rw [AlgHom.commutes]; change M₁.val (ev (algebraMap k R c)) = _; rw [AlgHom.commutes]; rfl }
  have : FiniteDimensional k ιEk.fieldRange :=
    have : Finite ιEk.fieldRange := Finite.of_surjective
      (fun x : Eτ ↦ (⟨ιEk x, ⟨x, rfl⟩⟩ : ιEk.fieldRange)) fun ⟨_, x, h⟩ ↦ ⟨x, Subtype.ext h⟩
    Module.Finite.of_finite
  refine ⟨j, M₁ ⊔ ιEk.fieldRange, IntermediateField.finiteDimensional_sup M₁ ιEk.fieldRange,
    le_sup_left, { toFun := fun c ↦ ⟨ιEk (qE c), le_sup_right (a := M₁) ⟨qE c, rfl⟩⟩
                   map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp)
                   map_zero' := Subtype.ext (by simp)
                   map_add' := fun _ _ ↦ Subtype.ext (by simp) }, fun x ↦ by
      change ιE (algebraMap Kτ Eτ (Ideal.Quotient.mk mτ x)) = _; rw [AlgHom.commutes]; rfl⟩

private def tensorMapRingHom {k A B C D : Type u} [CommRing k] [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]
    (f : A →ₐ[k] C) (g : B →ₐ[k] D) : A ⊗[k] B →+* C ⊗[k] D :=
  (Algebra.TensorProduct.map f g).toRingHom

private def tensorIncludeRightRingHom {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] : B →+* A ⊗[k] B :=
  (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom

private def modelToPresentation {R S C : Type u} {ι σ : Type} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing C] [Algebra S C] [Algebra R C] [IsScalarTower R S C]
    (P : Algebra.Presentation S C ι σ) [P.HasCoeffs R] : P.ModelOfHasCoeffs R →ₐ[R] C :=
  { toRingHom := (P.tensorModelOfHasCoeffsEquiv R).toRingHom.comp
      (tensorIncludeRightRingHom (k := R) (A := S) (B := P.ModelOfHasCoeffs R))
    commutes' := fun x ↦ by
      change (P.tensorModelOfHasCoeffsEquiv R) (1 ⊗ₜ algebraMap R (P.ModelOfHasCoeffs R) x) = _
      rw [show (1 : S) ⊗ₜ[R] algebraMap R (P.ModelOfHasCoeffs R) x = algebraMap R S x ⊗ₜ[R] 1 by
        rw [← mul_one (algebraMap R _ x), ← Algebra.smul_def, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', Algebra.smul_def, mul_one],
        IsScalarTower.algebraMap_apply R S C]
      exact (P.tensorModelOfHasCoeffsEquiv R).commutes (algebraMap R S x) }

@[instance_reducible] private def tensorAlg {k A B M : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Field M] [Algebra k M] (fBA : B →ₐ[k] A) :
    Algebra (B ⊗[k] M) (A ⊗[k] M) :=
  (Algebra.TensorProduct.map fBA (AlgHom.id k M)).toRingHom.toAlgebra

@[instance_reducible] private def tensorCompAlg {k A B M C : Type u} [Field k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] [Field M] [Algebra k M] [CommRing C]
    [Algebra (A ⊗[k] M) C] (fBA : B →ₐ[k] A) : Algebra (B ⊗[k] M) C :=
  ((algebraMap (A ⊗[k] M) C).comp (tensorMapRingHom fBA (AlgHom.id k M))).toAlgebra

private theorem tensorCompTower {k A B M C : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Field M] [Algebra k M] [CommRing C] [Algebra (A ⊗[k] M) C]
    (fBA : B →ₐ[k] A) :
    let _ := tensorAlg (M := M) fBA; let _ := tensorCompAlg (M := M) (C := C) fBA
    IsScalarTower (B ⊗[k] M) (A ⊗[k] M) C :=
  let _ := tensorAlg (M := M) fBA; let _ := tensorCompAlg (M := M) (C := C) fBA
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private def evalTensorHom {k B M M₁ α : Type u} [Field k] [CommRing B] [Algebra k B]
    [Field M] [Algebra k M] [Field M₁] [Algebra k M₁] (ι : M →ₐ[k] M₁)
    (eB₁ : B ⊗[k] M₁ ≃+* (α → M₁)) (τ : α)
    (hcomm : ∀ c : k, eB₁ (algebraMap k B c ⊗ₜ[k] 1) τ = algebraMap k M₁ c) : B ⊗[k] M →ₐ[k] M₁ :=
  { toRingHom := (Pi.evalRingHom (fun _ ↦ M₁) τ).comp
      (eB₁.toRingHom.comp (tensorMapRingHom (AlgHom.id k B) ι))
    commutes' := fun c ↦ by
      change eB₁ (AlgHom.id k B (algebraMap k B c) ⊗ₜ[k] ι 1) τ = algebraMap k M₁ c
      rw [AlgHom.id_apply, map_one]; exact hcomm c }

private theorem isIntegral_tensorMap {k A B M : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Field M] [Algebra k M] (fBA : B →ₐ[k] A)
    (hA_int : Algebra.IsIntegral k A) :
    let _ := tensorAlg (M := M) fBA; Algebra.IsIntegral (B ⊗[k] M) (A ⊗[k] M) := by
  intro _; let _ : Algebra M (A ⊗[k] M) := (tensorIncludeRightRingHom (k := k) (A := A)).toAlgebra
  have hAM_int : Algebra.IsIntegral M (A ⊗[k] M) := ⟨fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a m =>
      obtain ⟨p, hpm, hpa⟩ := hA_int.isIntegral a
      have ha_int : IsIntegral M (a ⊗ₜ[k] (1 : M)) := ⟨p.map (algebraMap k M), hpm.map _, by
        have h1 := congrArg (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] M) hpa
        rw [Polynomial.eval₂_map, show (algebraMap M (A ⊗[k] M)).comp (algebraMap k M) =
          algebraMap k (A ⊗[k] M) from RingHom.ext fun c ↦ by
            change (1 : A) ⊗ₜ[k] (algebraMap k M c) = algebraMap k A c ⊗ₜ[k] 1
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
              TensorProduct.smul_tmul', Algebra.smul_def, mul_one]]
        simpa [Polynomial.hom_eval₂] using h1⟩
      exact (show (a ⊗ₜ[k] (1 : M)) * algebraMap M (A ⊗[k] M) m = a ⊗ₜ[k] m by
        change (a ⊗ₜ[k] (1 : M)) * ((1 : A) ⊗ₜ[k] m) = a ⊗ₜ[k] m
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]) ▸
        ha_int.mul (isIntegral_algebraMap (x := m))
    | add _ _ hx hy => exact hx.add hy⟩
  refine ⟨fun z ↦ ?_⟩; obtain ⟨p, hpm, hpz⟩ := hAM_int.isIntegral z
  refine ⟨p.map (tensorIncludeRightRingHom (k := k) (A := B) (B := M)), hpm.map _, ?_⟩
  rw [Polynomial.eval₂_map, show (algebraMap (B ⊗[k] M) (A ⊗[k] M)).comp
    (tensorIncludeRightRingHom (k := k) (A := B) (B := M)) = algebraMap M (A ⊗[k] M) from
      RingHom.ext fun m ↦ by
        change Algebra.TensorProduct.map fBA (AlgHom.id k M) (1 ⊗ₜ[k] m) = (1 : A) ⊗ₜ[k] m; simp]
  exact hpz

private theorem exists_layer_range_finset (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) :
    let k := S.integer F ⧸ v.asIdeal; let _ : Field k := Ideal.Quotient.field v.asIdeal
    let A := closedFiberRing F S v
    ∀ {M : Type u} [CommRing M] [Algebra k M] (s : Finset (A ⊗[k] M)), ∃ L : UnramifiedSepLayer F S,
      ∀ z ∈ s, z ∈ Set.range (Algebra.TensorProduct.map (R := k) (layerFiberToClosed F S v L)
        (AlgHom.id k M)) := by
  intro k _ A M _ _ s
  let mF (L : UnramifiedSepLayer F S) :=
    Algebra.TensorProduct.map (R := k) (layerFiberToClosed F S v L) (AlgHom.id k M)
  let mI {L₁ L₂ : UnramifiedSepLayer F S} (h : L₁.field ≤ L₂.field) :=
    Algebra.TensorProduct.map (R := k) (layerFiberInc (F := F) S v h) (AlgHom.id k M)
  have hmkInc {L₁ L₂ : UnramifiedSepLayer F S} (h : L₁.field ≤ L₂.field) (z) :
      mF L₂ (mI h z) = mF L₁ z := by
    induction z using TensorProduct.inductionOn with
    | tmul a m =>
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective (I := layerFiberIdeal F S v L₁) a; rfl
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hmem (z : A ⊗[k] M) : ∃ L, z ∈ Set.range (mF L) := by
    induction z using TensorProduct.inductionOn with
    | tmul a m =>
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := closedFiberIdeal F S v) a
      obtain ⟨L, y, hy, hyx⟩ := (mem_sMaximalIntegralClosure_iff_exists_layer F S S x.1).mp x.2
      exact ⟨L, (Ideal.Quotient.mk _ ⟨y, hy⟩ : layerFiberRing F S v L) ⊗ₜ[k] m,
        (Algebra.TensorProduct.map_tmul _ _ _ m).trans (congrArg (· ⊗ₜ[k] m)
          (congrArg (Ideal.Quotient.mk (closedFiberIdeal F S v)) (Subtype.ext (Subtype.ext hyx))))⟩
    | add _ _ ihx ihy =>
      obtain ⟨L₁, x₁, rfl⟩ := ihx; obtain ⟨L₂, y₂, rfl⟩ := ihy
      let L : UnramifiedSepLayer F S := ⟨L₁.field ⊔ L₂.field, sup_mem_unramifiedSepSet L₁.2 L₂.2⟩
      exact ⟨L, mI (L₂ := L) le_sup_left x₁ + mI (L₂ := L) le_sup_right y₂, by
        rw [map_add, hmkInc, hmkInc]⟩
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨⊥, bot_mem_unramifiedSepSet F S⟩, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a t _ ih =>
    obtain ⟨L₁, hL₁⟩ := ih; obtain ⟨L₂, x₂, hx₂⟩ := hmem a
    let L : UnramifiedSepLayer F S := ⟨L₁.field ⊔ L₂.field, sup_mem_unramifiedSepSet L₁.2 L₂.2⟩
    refine ⟨L, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzt
    · exact ⟨mI (L₂ := L) le_sup_right x₂, (hmkInc (L₁ := L₂) (L₂ := L) le_sup_right x₂).trans hx₂⟩
    · obtain ⟨x₁, hx₁⟩ := hL₁ z hzt
      exact ⟨mI (L₂ := L) le_sup_left x₁, (hmkInc (L₁ := L₁) (L₂ := L) le_sup_left x₁).trans hx₁⟩

/-- Predicate asserting that every clopen idempotent chart `Localization.Away e_τ` attached to a
splitting `eB : B ⊗_k M' ≃+* ((B →ₐ[k] k^s) → M')` admits a compatible ring map from some member of
a finite family `C` of `(A ⊗_k M)`-algebras along `id_A ⊗ ι`. -/
@[expose] def ClopenChartLift {k A B M M' : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Field M] [Algebra k M] [Field M'] [Algebra k M']
    (fBA : B →ₐ[k] A) (ι : M →ₐ[k] M') {r : ℕ} (C : Fin r → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra (A ⊗[k] M) (C j)] [DecidableEq (B →ₐ[k] SeparableClosure k)]
    (eB : B ⊗[k] M' ≃+* ((B →ₐ[k] SeparableClosure k) → M')) : Prop :=
  ∀ τ : B →ₐ[k] SeparableClosure k,
    let eτ : A ⊗[k] M' :=
      Algebra.TensorProduct.map fBA (AlgHom.id k M') (eB.symm (Pi.single τ 1))
    ∃ (j : Fin r) (φ : C j →+* Localization.Away eτ),
      ∀ z : A ⊗[k] M, φ (algebraMap (A ⊗[k] M) (C j) z) =
        algebraMap (A ⊗[k] M') (Localization.Away eτ)
          (Algebra.TensorProduct.map (AlgHom.id k A) ι z)

private theorem hasCoeffs_tensorAlg {k A B M C : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Field M] [Algebra k M] [CommRing C] [Algebra (A ⊗[k] M) C]
    {ι σ : Type} (P : Algebra.Presentation (A ⊗[k] M) C ι σ) (fBA : B →ₐ[k] A)
    (h : ∀ z ∈ P.coeffs, z ∈ Set.range (Algebra.TensorProduct.map fBA (AlgHom.id k M))) :
    let _ := tensorAlg (M := M) fBA; let _ := tensorCompAlg (M := M) (C := C) fBA
    have := tensorCompTower (M := M) (C := C) fBA; P.HasCoeffs (B ⊗[k] M) :=
  let _ := tensorAlg (M := M) fBA; let _ := tensorCompAlg (M := M) (C := C) fBA
  have := tensorCompTower (M := M) (C := C) fBA; ⟨h⟩

private theorem exists_tensor_residue_lift {k A B M : Type u} [Field k] [Finite k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] [Field M] [Algebra k M] (fBA : B →ₐ[k] A)
    (hfBA_inj : Function.Injective fBA) (hA_int : Algebra.IsIntegral k A)
    (M₁ : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M₁]
    (ev : B ⊗[k] M →ₐ[k] M₁) {r : ℕ} (C : Fin r → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra (A ⊗[k] M) (C j)] [∀ j, Algebra.FinitePresentation (A ⊗[k] M) (C j)]
    (hHas : let _ := tensorAlg (M := M) fBA
      ∀ j : Fin r, let _ := tensorCompAlg (M := M) (C := C j) fBA
        have := tensorCompTower (M := M) (C := C j) fBA
        (Algebra.Presentation.ofFinitePresentation (A ⊗[k] M) (C j)).HasCoeffs (B ⊗[k] M))
    (hcov : ∀ q : PrimeSpectrum (A ⊗[k] M),
      ∃ (j : Fin r) (p : PrimeSpectrum (C j)), PrimeSpectrum.comap (algebraMap _ (C j)) p = q) :
    let _ := tensorAlg (M := M) fBA
    ∃ (j : Fin r) (Lτ : IntermediateField k (SeparableClosure k)), FiniteDimensional k Lτ ∧
      M₁ ≤ Lτ ∧ let _ := tensorCompAlg (M := M) (C := C j) fBA
      have := tensorCompTower (M := M) (C := C j) fBA; have := hHas j
      ∃ ψ : (Algebra.Presentation.ofFinitePresentation (A ⊗[k] M) (C j)).ModelOfHasCoeffs
          (B ⊗[k] M) →+* Lτ, ∀ x : B ⊗[k] M,
        ((ψ (algebraMap (B ⊗[k] M) _ x) : Lτ) : SeparableClosure k) =
          (ev x : SeparableClosure k) := by
  let _ := tensorAlg (M := M) fBA
  let P (j : Fin r) := Algebra.Presentation.ofFinitePresentation (A ⊗[k] M) (C j)
  let _ (j : Fin r) := tensorCompAlg (M := M) (C := C j) fBA
  have _inst (j : Fin r) := tensorCompTower (M := M) (C := C j) fBA
  have _inst (j : Fin r) := hHas j
  have : Algebra.IsIntegral (B ⊗[k] M) (A ⊗[k] M) := isIntegral_tensorMap fBA hA_int
  exact exists_residue_model_lift
    (Module.Flat.rTensor_preserves_injective_linearMap (M := M) fBA.toLinearMap hfBA_inj)
    M₁ ev (fun j ↦ (P j).ModelOfHasCoeffs (B ⊗[k] M)) C (fun j ↦ modelToPresentation (P j)) hcov

private theorem clopen_lift_at_hom {k A B M M₁ M' L C α E : Type u} [Field k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] [Field M] [Algebra k M] [Field M₁] [Algebra k M₁]
    [Field M'] [Algebra k M'] [CommRing L] [CommRing C] [Algebra (A ⊗[k] M) C] [CommRing E]
    {ι σ : Type} (P : Algebra.Presentation (A ⊗[k] M) C ι σ) (fBA : B →ₐ[k] A)
    (ι₁ : M →ₐ[k] M₁) (ιMM' : M →ₐ[k] M') (ιLM' : L →+* M') [DecidableEq α]
    (eB₁ : B ⊗[k] M₁ ≃+* (α → M₁)) (eB : B ⊗[k] M' ≃+* (α → M')) (τ : α)
    (hcomm : ∀ c : k, eB₁ (algebraMap k B c ⊗ₜ[k] 1) τ = algebraMap k M₁ c)
    (heB1 : ∀ c : M', eB (1 ⊗ₜ[k] c) τ = c) (j₁ : M₁ →+* E) (j' : M' →+* E) (jL : L →+* E)
    (hj'_inj : Function.Injective j') (hjL : ∀ y : L, j' (ιLM' y) = jL y)
    (ht : ∀ (b : B) (m : M), j' (eB (b ⊗ₜ[k] ιMM' m) τ) = j₁ (eB₁ (b ⊗ₜ[k] ι₁ m) τ))
    (hMod : let _ := tensorAlg (M := M) fBA; let _ := tensorCompAlg (M := M) (C := C) fBA
      have := tensorCompTower (M := M) (C := C) fBA
      ∃ (_ : P.HasCoeffs (B ⊗[k] M)) (ψL : P.ModelOfHasCoeffs (B ⊗[k] M) →+* L),
        ∀ x : B ⊗[k] M, jL (ψL (algebraMap (B ⊗[k] M) (P.ModelOfHasCoeffs (B ⊗[k] M)) x)) =
          j₁ (evalTensorHom ι₁ eB₁ τ hcomm x)) :
    let eτ : A ⊗[k] M' := Algebra.TensorProduct.map fBA (AlgHom.id k M') (eB.symm (Pi.single τ 1))
    ∃ φ : C →+* Localization.Away eτ, ∀ z : A ⊗[k] M, φ (algebraMap (A ⊗[k] M) C z) =
      algebraMap (A ⊗[k] M') (Localization.Away eτ)
        (Algebra.TensorProduct.map (AlgHom.id k A) ιMM' z) := by
  let _ := tensorAlg (M := M) fBA; let _ := tensorCompAlg (M := M) (C := C) fBA
  have := tensorCompTower (M := M) (C := C) fBA; obtain ⟨_, ψL, hψ⟩ := hMod
  let ψ : P.ModelOfHasCoeffs (B ⊗[k] M) →+* M' := ιLM'.comp ψL
  have hψ' (x : B ⊗[k] M) : eB (Algebra.TensorProduct.map (AlgHom.id k B) ιMM' x) τ =
      ψ (algebraMap (B ⊗[k] M) (P.ModelOfHasCoeffs (B ⊗[k] M)) x) := hj'_inj <|
    (show j' (eB (Algebra.TensorProduct.map (AlgHom.id k B) ιMM' x) τ) =
        j₁ (evalTensorHom ι₁ eB₁ τ hcomm x) by
      induction x using TensorProduct.inductionOn with
      | tmul b m => exact ht b m
      | add _ _ hx₁ hx₂ =>
        rw [map_add, eB.map_add, Pi.add_apply, map_add, hx₁, hx₂, map_add, map_add]).trans
      ((hψ x).symm.trans (hjL _).symm)
  let eτ : A ⊗[k] M' := Algebra.TensorProduct.map fBA (AlgHom.id k M') (eB.symm (Pi.single τ 1))
  let locA := Localization.Away eτ
  let _ : Algebra (A ⊗[k] M) locA :=
    ((algebraMap (A ⊗[k] M') locA).comp (tensorMapRingHom (AlgHom.id k A) ιMM')).toAlgebra
  let _ : Algebra (B ⊗[k] M) locA :=
    ((algebraMap (A ⊗[k] M) locA).comp (algebraMap (B ⊗[k] M) (A ⊗[k] M))).toAlgebra
  have : IsScalarTower (B ⊗[k] M) (A ⊗[k] M) locA := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let incBM : B ⊗[k] M →ₐ[k] B ⊗[k] M' := Algebra.TensorProduct.map (AlgHom.id k B) ιMM'
  let ψ_loc : P.ModelOfHasCoeffs (B ⊗[k] M) →ₐ[B ⊗[k] M] locA :=
    { toRingHom := (algebraMap (A ⊗[k] M') locA).comp
        ((tensorIncludeRightRingHom (k := k) (A := A) (B := M')).comp ψ)
      commutes' := fun x ↦ by
        let c : M' := ψ (algebraMap (B ⊗[k] M) (P.ModelOfHasCoeffs (B ⊗[k] M)) x)
        have hprodB : incBM x * eB.symm (Pi.single τ 1) = (1 ⊗ₜ[k] c) * eB.symm (Pi.single τ 1) :=
          eB.injective <| by
            rw [eB.map_mul, eB.map_mul, eB.apply_symm_apply]; funext τ'
            simp only [Pi.mul_apply, Pi.single_apply]; by_cases hτ : τ' = τ
            · subst hτ; simp only [ite_true, mul_one, heB1 c]; exact hψ' x
            · simp [hτ]
        have h1 := congrArg (Algebra.TensorProduct.map fBA (AlgHom.id k M')) hprodB
        rw [map_mul, map_mul, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
          (AlgHom.comp_apply _ _ x).symm.trans ((congrArg (fun φ : _ →ₐ[k] _ ↦ φ x)
            (Algebra.TensorProduct.ext (AlgHom.ext fun _ ↦ rfl) (AlgHom.ext fun _ ↦ rfl) :
              (Algebra.TensorProduct.map fBA (AlgHom.id k M')).comp incBM =
              (Algebra.TensorProduct.map (AlgHom.id k A) ιMM').comp
                (Algebra.TensorProduct.map fBA (AlgHom.id k M)))).trans
            (AlgHom.comp_apply _ _ x))] at h1
        have hloc := congrArg (algebraMap (A ⊗[k] M') locA) h1; rw [map_mul, map_mul] at hloc
        exact ((IsLocalization.Away.algebraMap_isUnit eτ).mul_left_inj.mp hloc).symm }
  let Φ : C →ₐ[A ⊗[k] M] locA :=
    (Algebra.TensorProduct.lift (Algebra.ofId (A ⊗[k] M) locA) ψ_loc (fun _ _ ↦ mul_comm _ _)).comp
      (P.tensorModelOfHasCoeffsEquiv (B ⊗[k] M)).symm.toAlgHom
  exact ⟨Φ.toRingHom, fun z ↦ Φ.commutes z⟩

private theorem exists_normal_sup_bound {k : Type u} [Field k]
    (M₁ : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M₁]
    {α : Type u} [Finite α] (L : α → IntermediateField k (SeparableClosure k))
    (hL : ∀ a, FiniteDimensional k (L a)) : ∃ M' : IntermediateField k (SeparableClosure k),
      FiniteDimensional k M' ∧ Normal k M' ∧ M₁ ≤ M' ∧ ∀ a, L a ≤ M' :=
  let supL : IntermediateField k (SeparableClosure k) := ⨆ a, L a; let M'0 := M₁ ⊔ supL
  have : FiniteDimensional k supL := IntermediateField.finiteDimensional_iSup_of_finite
  have : FiniteDimensional k M'0 := IntermediateField.finiteDimensional_sup M₁ supL
  ⟨IntermediateField.normalClosure k M'0 _, _root_.normalClosure.is_finiteDimensional k M'0 _,
    _root_.normalClosure.normal k M'0 _, le_sup_left.trans (IntermediateField.le_normalClosure _),
    fun a ↦ ((le_iSup L a).trans le_sup_right).trans (IntermediateField.le_normalClosure M'0)⟩

private theorem exists_clopen_lift_of_split {k A B : Type u} [Field k] [Finite k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] (fBA : B →ₐ[k] A) (hfBA_inj : Function.Injective fBA)
    (hA_int : Algebra.IsIntegral k A) (M : IntermediateField k (SeparableClosure k))
    {r : ℕ} (C : Fin r → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra (A ⊗[k] M) (C j)] [∀ j, Algebra.FinitePresentation (A ⊗[k] M) (C j)]
    (hL_coeffs : ∀ z ∈ ⋃ j : Fin r, (Algebra.Presentation.ofFinitePresentation (A ⊗[k] M)
      (C j)).coeffs, z ∈ Set.range (Algebra.TensorProduct.map fBA (AlgHom.id k M)))
    (hcov : ∀ q : PrimeSpectrum (A ⊗[k] M),
      ∃ (j : Fin r) (p : PrimeSpectrum (C j)), PrimeSpectrum.comap (algebraMap _ (C j)) p = q)
    (M₁ : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M₁] [Normal k M₁]
    (hfinHom : Finite (B →ₐ[k] SeparableClosure k)) (hMM₁ : M ≤ M₁)
    (hSplitN : ∀ (N : IntermediateField k (SeparableClosure k)) [FiniteDimensional k N]
      [Normal k N], M₁ ≤ N → ∃ e : B ⊗[k] N ≃+* ((B →ₐ[k] SeparableClosure k) → N),
        ∀ (b : B) (n : N) (τ : B →ₐ[k] SeparableClosure k),
          ((e (b ⊗ₜ n) τ : N) : SeparableClosure k) = τ b * (n : SeparableClosure k)) :
    let _ : DecidableEq (B →ₐ[k] SeparableClosure k) := Classical.decEq _
    ∃ (M' : IntermediateField k (SeparableClosure k)) (_ : FiniteDimensional k M')
      (_ : Normal k M') (_ : Finite (B →ₐ[k] SeparableClosure k)) (hMM' : M ≤ M')
      (eB : B ⊗[k] M' ≃+* ((B →ₐ[k] SeparableClosure k) → M')),
      (∀ (b : B) (n : M') (τ : B →ₐ[k] SeparableClosure k),
        ((eB (b ⊗ₜ n) τ : M') : SeparableClosure k) = τ b * (n : SeparableClosure k)) ∧
      ClopenChartLift fBA (IntermediateField.inclusion hMM') C eB := by
  classical
  let P (j : Fin r) := Algebra.Presentation.ofFinitePresentation (A ⊗[k] M) (C j)
  let _ := tensorAlg (M := M) fBA
  have hHas (j : Fin r) : let _ := tensorCompAlg (M := M) (C := C j) fBA
      have := tensorCompTower (M := M) (C := C j) fBA; (P j).HasCoeffs (B ⊗[k] M) :=
    hasCoeffs_tensorAlg (P j) fBA fun z hz ↦ hL_coeffs z (Set.mem_iUnion.mpr ⟨j, hz⟩)
  obtain ⟨eB₁, heB₁⟩ := hSplitN M₁ le_rfl
  have hcomm (τ : B →ₐ[k] SeparableClosure k) (c : k) :
      eB₁ (algebraMap k B c ⊗ₜ[k] 1) τ = algebraMap k M₁ c :=
    Subtype.ext <| (heB₁ (algebraMap k B c) 1 τ).trans
      (by rw [AlgHom.commutes, OneMemClass.coe_one, mul_one]; rfl)
  let evTau (τ : B →ₐ[k] SeparableClosure k) : B ⊗[k] M →ₐ[k] M₁ :=
    evalTensorHom (IntermediateField.inclusion hMM₁) eB₁ τ (hcomm τ)
  choose jTau Lτ hLτ_fin hM₁Lτ ψTau hψTau using
    fun τ ↦ exists_tensor_residue_lift fBA hfBA_inj hA_int M₁ (evTau τ) C hHas hcov
  have : Finite (B →ₐ[k] SeparableClosure k) := hfinHom
  obtain ⟨M', _, _, hM₁M', hLτM'⟩ := exists_normal_sup_bound M₁ Lτ hLτ_fin
  clear hLτ_fin hM₁Lτ; have hMM' : M ≤ M' := hMM₁.trans hM₁M'
  obtain ⟨eB, heB⟩ := hSplitN M' hM₁M'
  refine ⟨M', inferInstance, inferInstance, hfinHom, hMM', eB, heB, fun τ ↦
    ⟨jTau τ, clopen_lift_at_hom (P (jTau τ)) fBA (IntermediateField.inclusion hMM₁)
      (IntermediateField.inclusion hMM') (IntermediateField.inclusion (hLτM' τ)).toRingHom
      eB₁ eB τ (hcomm τ) (fun c ↦ Subtype.ext ((heB 1 c τ).trans (by rw [map_one, one_mul])))
      M₁.val.toRingHom M'.val.toRingHom (Lτ τ).val.toRingHom Subtype.val_injective (fun _ ↦ rfl)
      (fun b m ↦ (heB b (IntermediateField.inclusion hMM' m) τ).trans
        (heB₁ b (IntermediateField.inclusion hMM₁ m) τ).symm)
      ⟨hHas (jTau τ), ψTau τ, hψTau τ⟩⟩⟩

private theorem isIntegral_closedFiberRing
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (S.integer F)) :
    Algebra.IsIntegral (S.integer F ⧸ v.asIdeal) (closedFiberRing F S v) := ⟨fun a ↦ by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := closedFiberIdeal F S v) a
  have ha : a = (Ideal.Quotient.mk _ x : closedFiberRing F S v) := hx.symm
  obtain ⟨p, hpm, hpx⟩ := x.2
  refine ⟨p.map (Ideal.Quotient.mk v.asIdeal), hpm.map _, ?_⟩
  have hcomp : (algebraMap (S.integer F ⧸ v.asIdeal) (closedFiberRing F S v)).comp
      (Ideal.Quotient.mk v.asIdeal) =
      (Ideal.Quotient.mk (closedFiberIdeal F S v) : _ →+* closedFiberRing F S v).comp
        (algebraMap (S.integer F) (sMaximalIntegralClosure F S S)) := RingHom.ext fun _ ↦ rfl
  have h0 : Polynomial.eval₂ (algebraMap (S.integer F) (sMaximalIntegralClosure F S S)) x p = 0 :=
    Subtype.ext <| by
      change (sMaximalIntegralClosure F S S).val.toRingHom _ = 0; rw [Polynomial.hom_eval₂]
      exact (congrArg (fun φ ↦ Polynomial.eval₂ φ x.1 p) (RingHom.ext fun _ ↦ rfl)).trans hpx
  rw [Polynomial.eval₂_map, ha, hcomp]
  exact (Polynomial.hom_eval₂ p (algebraMap (S.integer F) (sMaximalIntegralClosure F S S))
    (Ideal.Quotient.mk (closedFiberIdeal F S v) : _ →+* closedFiberRing F S v) x).symm.trans
    ((congrArg (Ideal.Quotient.mk (closedFiberIdeal F S v) : _ →+* closedFiberRing F S v) h0).trans
      (map_zero _))⟩

/-- Every finite finitely-presented covering family of `Spec (A_v ⊗_{k_v} M)` splits over a finite
layer `B = layerFiberRing F S v L` and finite normal `M' ≥ M` into clopen idempotent charts. -/
theorem exists_clopen_idempotent_lift (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) :
    let k := S.integer F ⧸ v.asIdeal; let _ : Field k := Ideal.Quotient.field v.asIdeal
    let A := closedFiberRing F S v
    ∀ (M : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M]
      {r : ℕ} (C : Fin r → Type u) [∀ j, CommRing (C j)]
      [∀ j, Algebra (A ⊗[k] M) (C j)] [∀ j, Algebra.FinitePresentation (A ⊗[k] M) (C j)]
      (_ : ∀ q : PrimeSpectrum (A ⊗[k] M),
        ∃ (j : Fin r) (p : PrimeSpectrum (C j)),
          PrimeSpectrum.comap (algebraMap _ (C j)) p = q),
    ∃ (L : UnramifiedSepLayer F S),
      let B := layerFiberRing F S v L
      let _ : DecidableEq (B →ₐ[k] SeparableClosure k) := Classical.decEq _
      ∃ (M' : IntermediateField k (SeparableClosure k)) (_ : FiniteDimensional k M')
        (_ : Normal k M') (_ : Finite (B →ₐ[k] SeparableClosure k)) (hMM' : M ≤ M')
        (eB : B ⊗[k] M' ≃+* ((B →ₐ[k] SeparableClosure k) → M')),
        (∀ (b : B) (n : M') (τ : B →ₐ[k] SeparableClosure k),
          ((eB (b ⊗ₜ n) τ : M') : SeparableClosure k) = τ b * (n : SeparableClosure k)) ∧
        ClopenChartLift (layerFiberToClosed F S v L) (IntermediateField.inclusion hMM') C eB := by
  classical
  intro k _ A M _ r C _ _ _ hcov; have : Finite k := finite_residueField_sInteger F S v
  let P (j : Fin r) := Algebra.Presentation.ofFinitePresentation (A ⊗[k] M) (C j)
  have hall_fin : (⋃ j : Fin r, (P j).coeffs).Finite :=
    Set.finite_iUnion fun j ↦ (P j).finite_coeffs
  obtain ⟨L, hL_fin⟩ := exists_layer_range_finset (F := F) S v hall_fin.toFinset
  have hA_int : Algebra.IsIntegral k A := isIntegral_closedFiberRing (F := F) S v
  obtain ⟨M₁, _, _, hfinHom, hMM₁, hSplitN⟩ := exists_layerFiber_split (F := F) S v L M
  exact ⟨L, exists_clopen_lift_of_split (layerFiberToClosed F S v L)
    (layerFiberToClosed_injective F S v L) hA_int M C
    (fun z hz ↦ hL_fin z (hall_fin.mem_toFinset.mpr hz)) hcov M₁ hfinHom hMM₁ hSplitN⟩

end ClopenSplitting

/-! ### Section 2: Exactness of Closed-Fiber Pushforward -/

section ClosedFiberExactness

/-- Every finite extension of a finite field is étale. -/
theorem etale_finiteField_ext {k M : Type u} [Field k] [Finite k] [Field M] [Algebra k M]
    [Module.Finite k M] : Algebra.Etale k M :=
  have : PerfectField k := PerfectField.ofFinite
  have : Algebra.FormallyEtale k M := Algebra.FormallyEtale.of_isSeparable k M
  have : Algebra.FinitePresentation k M := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  {}

/-- Affine étale chart `Spec M ⟶ Spec k` for a finite intermediate field `M / k`. -/
@[expose] def fieldChart (k : Type u) [Field k] [Finite k]
    (M : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M] :
    (specScheme k).Etale :=
  have : Algebra.Etale k M := etale_finiteField_ext
  MorphismProperty.Over.mk _ (specHom (algebraMap k M))
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance))

/-- Canonical geometric fiber point of `fieldChart k M` induced by `M ↪ k^s`. -/
@[expose] def fieldChartPt (k : Type u) [Field k] [Finite k]
    (M : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M] :
    (fieldPoint k).fiber.obj (fieldChart k M) :=
  Over.homMk (specHom M.val.toRingHom) ((specHom_comp _ _).trans (specHom_eq fun _ ↦ rfl))

/-- Base-changed affine étale chart `Spec (A ⊗_k M) ⟶ Spec A`. -/
@[expose] def tensorChart {k A : Type u} [Field k] [Finite k] [CommRing A] [Algebra k A]
    (M : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M] :
    (specScheme A).Etale :=
  have : Algebra.Etale k M := etale_finiteField_ext
  have : Algebra.Etale A (A ⊗[k] M) := inferInstance
  MorphismProperty.Over.mk _ (specHom (algebraMap A (A ⊗[k] M)))
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance))

private def tensorCommSpecIso {k A M : Type u} [CommRing k] [CommRing A] [CommRing M]
    [Algebra k A] [Algebra k M] : specScheme (M ⊗[k] A) ≅ specScheme (A ⊗[k] M) :=
  let eComm : M ⊗[k] A ≃ₐ[k] A ⊗[k] M := Algebra.TensorProduct.comm k M A
  { hom := specHom eComm.symm.toRingHom, inv := specHom eComm.toRingHom
    hom_inv_id := (specHom_comp _ _).trans
      ((specHom_eq fun _ ↦ eComm.symm_apply_apply _).trans (Spec.map_id _))
    inv_hom_id := (specHom_comp _ _).trans
      ((specHom_eq fun _ ↦ eComm.apply_symm_apply _).trans (Spec.map_id _)) }

private theorem pbSpecTensor_nat {k A M₁ M₂ : Type u} [CommRing k] [CommRing A] [CommRing M₁]
    [CommRing M₂] [Algebra k A] [Algebra k M₁] [Algebra k M₂] (h : M₁ →ₐ[k] M₂) :
    let Pmap := pullback.map (specHom (algebraMap k M₂)) (specHom (algebraMap k A))
      (specHom (algebraMap k M₁)) (specHom (algebraMap k A))
      (specHom h.toRingHom) (𝟙 (specScheme A)) (𝟙 (specScheme k))
      (((specHom_comp _ _).trans (specHom_eq fun c ↦ h.commutes c)).trans
        (Category.comp_id _).symm).symm (by simp)
    Pmap ≫ (pullbackSpecIso k M₁ A).hom ≫ (tensorCommSpecIso (k := k) (A := A) (M := M₁)).hom =
      (pullbackSpecIso k M₂ A).hom ≫ (tensorCommSpecIso (k := k) (A := A) (M := M₂)).hom ≫
        specHom (tensorMapRingHom (AlgHom.id k A) h) := by
  intro Pmap
  have hpb : (pullbackSpecIso k M₂ A).inv ≫ Pmap =
      specHom (tensorMapRingHom h (AlgHom.id k A)) ≫ (pullbackSpecIso k M₁ A).inv := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst,
        Category.assoc, pullbackSpecIso_inv_fst]
      let iL1 : M₁ →+* M₁ ⊗[k] A := Algebra.TensorProduct.includeLeftRingHom
      let iL2 : M₂ →+* M₂ ⊗[k] A := Algebra.TensorProduct.includeLeftRingHom
      exact (Spec.map_comp (CommRingCat.ofHom h.toRingHom) (CommRingCat.ofHom iL2)).symm.trans
        ((congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))).trans (Spec.map_comp
          (CommRingCat.ofHom iL1) (CommRingCat.ofHom (tensorMapRingHom h (AlgHom.id k A)))))
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackSpecIso_inv_snd,
        Category.assoc, pullbackSpecIso_inv_snd]
      exact (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by
        change (1 : M₂) ⊗ₜ[k] a = h 1 ⊗ₜ[k] a; rw [map_one]))).trans (Spec.map_comp _ _)
  have hspec : specHom (tensorMapRingHom h (AlgHom.id k A)) ≫
      (tensorCommSpecIso (k := k) (A := A) (M := M₁)).hom =
      (tensorCommSpecIso (k := k) (A := A) (M := M₂)).hom ≫
        specHom (tensorMapRingHom (AlgHom.id k A) h) :=
    (specHom_comp _ _).trans ((specHom_eq fun x ↦ congrArg (fun φ : A ⊗[k] M₁ →ₐ[k] M₂ ⊗[k] A ↦ φ x)
      (Algebra.TensorProduct.ext (AlgHom.ext fun _ ↦ rfl) (AlgHom.ext fun _ ↦ rfl) :
        (Algebra.TensorProduct.map h (AlgHom.id k A)).comp
          (Algebra.TensorProduct.comm k M₁ A).symm.toAlgHom =
        (Algebra.TensorProduct.comm k M₂ A).symm.toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k A) h))).trans (specHom_comp _ _).symm)
  rw [← Iso.inv_comp_eq, ← Category.assoc, hpb, Category.assoc, Iso.inv_hom_id_assoc, hspec]

/-- Identification of the small étale base change of `fieldChart k M` to `Spec A` with
`tensorChart M`. -/
def pbTensorIso {k A : Type u} [Field k] [Finite k] [CommRing A] [Algebra k A]
    (M : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M] :
    (specHom (algebraMap k A)).smallEtaleBaseChange.obj (fieldChart k M) ≅
      tensorChart (A := A) M := by
  let f := specHom (algebraMap k A)
  let iso0 := f.smallEtaleBaseChangeCompForgetIso.app (fieldChart k M)
  refine MorphismProperty.Over.isoMk
    (((Over.forget _).mapIso iso0) ≪≫ pullbackSpecIso k M A ≪≫ tensorCommSpecIso) ?_
  have hcomm : (tensorCommSpecIso (k := k) (A := A) (M := M)).hom ≫ (tensorChart (A := A) M).hom =
      Spec.map (CommRingCat.ofHom (tensorIncludeRightRingHom (k := k) (A := M) (B := A))) :=
    (specHom_comp _ _).trans (specHom_eq fun _ ↦ rfl)
  exact (Category.assoc iso0.hom.left ((pullbackSpecIso k M A).hom ≫ _) _).trans
    ((congrArg (iso0.hom.left ≫ ·) ((Category.assoc _ _ _).trans ((congrArg
      ((pullbackSpecIso k M A).hom ≫ ·) hcomm).trans (pullbackSpecIso_hom_snd k M A)))).trans
      (Over.w iso0.hom))

/-- Naturality of `pbTensorIso` with respect to `k`-algebra morphisms `M₁ →ₐ[k] M₂`. -/
theorem pbTensorIso_naturality {k A : Type u} [Field k] [Finite k] [CommRing A]
    [Algebra k A] {M₁ M₂ : IntermediateField k (SeparableClosure k)}
    [FiniteDimensional k M₁] [FiniteDimensional k M₂] (h : M₁ →ₐ[k] M₂) :
    let f := specHom (algebraMap k A)
    let mF : fieldChart k M₂ ⟶ fieldChart k M₁ :=
      MorphismProperty.Over.homMk (specHom h.toRingHom)
        ((specHom_comp _ _).trans (specHom_eq fun c ↦ h.commutes c))
    let mT : tensorChart (A := A) M₂ ⟶ tensorChart (A := A) M₁ :=
      MorphismProperty.Over.homMk
        (specHom (Algebra.TensorProduct.map (AlgHom.id k A) h).toRingHom)
        ((specHom_comp _ _).trans (specHom_eq fun _ ↦ by simp))
    f.smallEtaleBaseChange.map mF ≫ (pbTensorIso (A := A) M₁).hom =
      (pbTensorIso (A := A) M₂).hom ≫ mT := by
  intro f mF mT; apply MorphismProperty.Over.Hom.ext
  let iso1 := f.smallEtaleBaseChangeCompForgetIso.app (fieldChart k M₁)
  let iso2 := f.smallEtaleBaseChangeCompForgetIso.app (fieldChart k M₂)
  have hPmap : ((Over.pullback f).map ((Scheme.Etale.forget _).map mF)).left =
      pullback.map (specHom (algebraMap k M₂)) (specHom (algebraMap k A))
        (specHom (algebraMap k M₁)) (specHom (algebraMap k A))
        (specHom h.toRingHom) (𝟙 (specScheme A)) (𝟙 (specScheme k))
        (((specHom_comp _ _).trans (specHom_eq fun c ↦ h.commutes c)).trans
          (Category.comp_id _).symm).symm (by simp) :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
      ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)
  change (f.smallEtaleBaseChange.map mF).left ≫ iso1.hom.left ≫ (pullbackSpecIso k M₁ A).hom ≫
    (tensorCommSpecIso (k := k) (A := A) (M := M₁)).hom = iso2.hom.left ≫
    ((pullbackSpecIso k M₂ A).hom ≫ (tensorCommSpecIso (k := k) (A := A) (M := M₂)).hom) ≫ mT.left
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (congrArg Over.Hom.left (f.smallEtaleBaseChangeCompForgetIso.hom.naturality mF))).trans
    ((Category.assoc _ _ _).trans (congrArg (iso2.hom.left ≫ ·) ((congrArg (· ≫ _) hPmap).trans
      ((pbSpecTensor_nat (k := k) (A := A) h).trans ((congrArg (fun ψ ↦ _ ≫ _ ≫ ψ)
        (specHom_eq fun _ ↦ rfl : specHom (tensorMapRingHom (AlgHom.id k A) h) = mT.left)).trans
          (Category.assoc _ _ _).symm))))))

/-- Every germ in the geometric stalk of `(Spec A ⟶ Spec k)_* G` is represented over a finite
normal chart `Spec M ⟶ Spec k` pulled back to `Spec (A ⊗_k M)`. -/
theorem exists_normalFieldChart_germ {k A : Type u} [Field k] [Finite k] [CommRing A]
    [Algebra k A] (G : EtSh A)
    (x : FieldEtaleStalk k (((specHom (algebraMap k A)).smallEtalePushforward
      AddCommGrpCat.{u}).obj G)) :
    ∃ (M : IntermediateField k (SeparableClosure k)) (_ : FiniteDimensional k M) (_ : Normal k M)
      (s : G.obj.obj (op (tensorChart (A := A) M))),
      x = ((fieldPoint k).toPresheafFiber (fieldChart k M) (fieldChartPt k M)
        (((specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}).obj G).obj).hom
        ((G.obj.map (pbTensorIso (A := A) M).hom.op).hom s) := by
  let H := ((specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}).obj G
  obtain ⟨U, u, s₀, rfl⟩ := (fieldPoint k).toPresheafFiber_jointly_surjective (P := H.obj) x
  obtain ⟨L, _, _, _, _, het, fU, emb, hfU⟩ := exists_fieldChartFactor k U u
  let embR : L →ₐ[k] emb.fieldRange := emb.codRestrict emb.fieldRange.toSubalgebra fun x ↦ ⟨x, rfl⟩
  have : FiniteDimensional k emb.fieldRange :=
    Module.Finite.of_surjective embR.toLinearMap fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  let M := IntermediateField.normalClosure k emb.fieldRange (SeparableClosure k)
  have : FiniteDimensional k M := _root_.normalClosure.is_finiteDimensional k emb.fieldRange _
  have : Normal k M := _root_.normalClosure.normal k emb.fieldRange _
  let hLM : L →ₐ[k] M :=
    (IntermediateField.inclusion (IntermediateField.le_normalClosure _)).comp embR
  let UL : (specScheme k).Etale := MorphismProperty.Over.mk _ (specHom (algebraMap k L))
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr het))
  let gML : fieldChart k M ⟶ UL := MorphismProperty.Over.homMk (specHom hLM.toRingHom)
    ((specHom_comp _ _).trans (specHom_eq fun c ↦ hLM.commutes c))
  let gMU : fieldChart k M ⟶ U := gML ≫ fU
  have hgMU : (fieldPoint k).fiber.map gMU (fieldChartPt k M) = u := by
    rw [show gMU = gML ≫ fU from rfl, Functor.map_comp, ConcreteCategory.comp_apply]
    exact (congrArg ((fieldPoint k).fiber.map fU)
      (Over.OverMorphism.ext ((specHom_comp _ _).trans (specHom_eq fun _ ↦ rfl)))).trans hfU
  let s₁ : G.obj.obj (op ((specHom (algebraMap k A)).smallEtaleBaseChange.obj (fieldChart k M))) :=
    (H.obj.map gMU.op).hom s₀
  refine ⟨M, inferInstance, inferInstance, (G.obj.map (pbTensorIso (A := A) M).inv.op).hom s₁, ?_⟩
  have hw := ConcreteCategory.congr_hom ((fieldPoint k).toPresheafFiber_w (P := H.obj) gMU
    (fieldChartPt k M)) s₀; simp only [ConcreteCategory.comp_apply, hgMU] at hw
  exact hw.symm.trans (congrArg _ (by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id,
      CategoryTheory.Functor.map_id]; rfl : (G.obj.map (pbTensorIso (A := A) M).hom.op).hom
        ((G.obj.map (pbTensorIso (A := A) M).inv.op).hom s₁) = s₁).symm)

/-- Every small étale covering sieve of an affine étale chart `Spec T ⟶ Spec A` admits a
finite refinement by affine finitely-presented étale `T`-algebras. -/
theorem exists_finite_affine_refinement {A T : Type u} [CommRing A] [CommRing T]
    [Algebra A T] [Algebra.Etale A T] (U : (specScheme A).Etale)
    (hU : U = MorphismProperty.Over.mk _ (specHom (algebraMap A T))
      ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr
        (RingHom.etale_algebraMap.mpr inferInstance)))
    (S : Sieve U) (hS : S ∈ (specScheme A).smallEtaleTopology U) :
    ∃ (r : ℕ) (C : Fin r → Type u) (_ : ∀ j, CommRing (C j)) (_ : ∀ j, Algebra T (C j))
      (_ : ∀ j, Algebra.FinitePresentation T (C j)) (_ : ∀ j, Algebra.Etale T (C j)),
      (∀ q : PrimeSpectrum T, ∃ (j : Fin r) (p : PrimeSpectrum (C j)),
        PrimeSpectrum.comap (algebraMap T (C j)) p = q) ∧
      ∀ j : Fin r,
        let _ : Algebra A (C j) := ((algebraMap T (C j)).comp (algebraMap A T)).toAlgebra
        have : IsScalarTower A T (C j) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        have : Algebra.Etale A (C j) := Algebra.Etale.comp A T (C j)
        let U₀ : (specScheme A).Etale := MorphismProperty.Over.mk _ (specHom (algebraMap A T))
          ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr
            (RingHom.etale_algebraMap.mpr inferInstance))
        let Vj : (specScheme A).Etale := MorphismProperty.Over.mk _ (specHom (algebraMap A (C j)))
          ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr
            (RingHom.etale_algebraMap.mpr inferInstance))
        S.arrows ((MorphismProperty.Over.homMk (specHom (algebraMap T (C j)))
          ((specHom_comp _ _).trans (specHom_eq fun _ ↦ rfl)) : Vj ⟶ U₀) ≫ eqToHom hU.symm) := by
  classical
  subst hU
  let U₀ : (specScheme A).Etale :=
    MorphismProperty.Over.mk _ (specHom (algebraMap A T)) etale_specAlgebraMap
  have hpt (q : PrimeSpectrum T) : ∃ (R : Type u) (_ : CommRing R) (_ : Algebra T R)
      (_ : Algebra.Etale T R), (∃ p : PrimeSpectrum R, PrimeSpectrum.comap (algebraMap T R) p = q) ∧
      (let _ : Algebra A R := ((algebraMap T R).comp (algebraMap A T)).toAlgebra
       have : IsScalarTower A T R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
       have : Algebra.Etale A R := Algebra.Etale.comp A T R
       let VR : (specScheme A).Etale :=
         MorphismProperty.Over.mk _ (specHom (algebraMap A R)) etale_specAlgebraMap
       S.arrows (MorphismProperty.Over.homMk (specHom (algebraMap T R))
         ((specHom_comp _ _).trans (specHom_eq fun _ ↦ rfl)) : VR ⟶ U₀)) := by
    obtain ⟨V, g, y, hSg, hy⟩ := (mem_smallEtaleTopology_iff _).mp hS q
    let j := V.left.affineCover.idx y; let Uaff := V.left.affineCover.X j; let R := Γ(Uaff, ⊤)
    let fAff : specScheme R ⟶ V.left := Uaff.isoSpec.inv ≫ V.left.affineCover.f j
    let φ : specScheme R ⟶ specScheme T := fAff ≫ g.left
    have : Etale (g.left ≫ U₀.hom) := by rw [MorphismProperty.Over.w g]; exact V.prop
    have : Etale g.left := Etale.of_comp g.left U₀.hom
    have : IsOpenImmersion fAff :=
      @IsOpenImmersion.comp _ _ _ _ _ inferInstance (V.left.affineCover.map_prop j)
    have : Etale φ := MorphismProperty.comp_mem @Etale fAff g.left inferInstance inferInstance
    let ρ : T →+* R := (Spec.preimage φ).hom; have hρ : specHom ρ = φ := Spec.map_preimage φ
    let _ : Algebra T R := ρ.toAlgebra
    have : Algebra.Etale T R := RingHom.etale_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @Etale)).mp (by change Etale (specHom ρ); rwa [hρ]))
    let _ : Algebra A R := (ρ.comp (algebraMap A T)).toAlgebra
    have : IsScalarTower A T R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.Etale A R := Algebra.Etale.comp A T R
    refine ⟨R, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · obtain ⟨p₀, hp₀⟩ := V.left.affineCover.covers y; refine ⟨Uaff.isoSpec.hom p₀, ?_⟩
      change (specHom ρ) (Uaff.isoSpec.hom p₀) = q; rw [hρ]
      change g.left ((V.left.affineCover.f j) (Uaff.isoSpec.inv (Uaff.isoSpec.hom p₀))) = q
      rw [show Uaff.isoSpec.inv (Uaff.isoSpec.hom p₀) = p₀ by
        rw [← Scheme.Hom.comp_apply, Uaff.isoSpec.hom_inv_id]; rfl, hp₀, hy]
    · let VR : (specScheme A).Etale :=
        MorphismProperty.Over.mk _ (specHom (algebraMap A R)) etale_specAlgebraMap
      let iAff : VR ⟶ V := MorphismProperty.Over.homMk fAff <|
        have hcomp : φ ≫ U₀.hom = VR.hom :=
          hρ.symm ▸ (specHom_comp _ _).trans (specHom_eq fun _ ↦ rfl)
        (congrArg (fAff ≫ ·) (MorphismProperty.Over.w g)).symm.trans
          ((Category.assoc fAff g.left U₀.hom).symm.trans hcomp)
      dsimp only; change S.arrows (MorphismProperty.Over.homMk (specHom ρ) _ : VR ⟶ U₀)
      exact Eq.mp (congrArg (fun ψ : VR ⟶ U₀ ↦ S.arrows ψ)
        (MorphismProperty.Over.Hom.ext hρ).symm) (S.downward_closed hSg iAff)
  choose C hCR hCA hCEt hCcov hCS using hpt
  have hopen (q : PrimeSpectrum T) : IsOpen (Set.range (specHom (algebraMap T (C q)))) :=
    have : Etale (specHom (algebraMap T (C q))) := @etale_specAlgebraMap T (C q) _ _ _ (hCEt q)
    have : UniversallyOpen (specHom (algebraMap T (C q))) := UniversallyOpen.of_flat _
    (specHom (algebraMap T (C q))).isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover
    (isCompact_univ : IsCompact (Set.univ : Set (PrimeSpectrum T))) _ hopen
    fun q _ ↦ Set.mem_iUnion.mpr ⟨q, hCcov q⟩
  let e := t.equivFin
  refine ⟨t.card, fun j ↦ C (e.symm j).1, fun j ↦ hCR _, fun j ↦ hCA _,
    fun j ↦ (hCEt (e.symm j).1).finitePresentation, fun j ↦ hCEt _, fun q ↦ ?_, fun j ↦ by
      have h1 := hCS (e.symm j).1; dsimp only at h1 ⊢
      exact Eq.mp (congrArg (fun ψ : _ ⟶ U₀ ↦ S.arrows ψ) (Category.comp_id _).symm) h1⟩
  obtain ⟨q', hq't, p, hp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ q))
  exact ⟨e ⟨q', hq't⟩, (by rintro _ rfl; exact ⟨p, hp⟩ : ∀ u : t, u = ⟨q', hq't⟩ →
    let _ := hCR u.1; let _ := hCA u.1
    ∃ p : PrimeSpectrum (C u.1), PrimeSpectrum.comap (algebraMap T (C u.1)) p = q)
    (e.symm (e ⟨q', hq't⟩)) (e.symm_apply_apply _)⟩

private theorem clopenIdempotent_orth_sum_aux {k A B M α : Type u} [Field k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] [CommRing M] [Algebra k M] [Fintype α] [DecidableEq α]
    (fBA : B →ₐ[k] A) (eB : B ⊗[k] M ≃+* (α → M)) :
    let e : α → A ⊗[k] M :=
      fun τ ↦ Algebra.TensorProduct.map fBA (AlgHom.id k M) (eB.symm (Pi.single τ 1))
    (∀ τ₁ τ₂, τ₁ ≠ τ₂ → e τ₁ * e τ₂ = 0) ∧ ∑ τ, e τ = 1 := by
  refine ⟨fun τ₁ τ₂ hne ↦ ?_, ?_⟩
  · dsimp only; rw [← map_mul, ← eB.symm.map_mul, (show Pi.single (M := fun _ ↦ M) τ₁ 1 *
      Pi.single τ₂ 1 = 0 by funext τ; simp only [Pi.mul_apply, Pi.single_apply, Pi.zero_apply]
                            by_cases h1 : τ = τ₁; · { subst h1; simp [hne] }; · simp [h1]),
      eB.symm.map_zero, map_zero]
  · dsimp only; rw [← map_sum]
    have hsum : ∑ τ : α, eB.symm (Pi.single (M := fun _ ↦ M) τ 1) =
        eB.symm (∑ τ : α, Pi.single (M := fun _ ↦ M) τ 1) :=
      (map_sum eB.symm.toAddMonoidHom _ _).symm
    rw [hsum, show (∑ τ : α, Pi.single (M := fun _ ↦ M) τ 1) = 1 by
      funext τ; simp [Finset.sum_apply], eB.symm.map_one, map_one]

/-- Clopen idempotents attached to a splitting `B ⊗_k M ≃+* ((B →ₐ[k] k^s) → M)` pushed along
`fBA : B →ₐ[k] A` are pairwise orthogonal and sum to `1` in `A ⊗_k M`. -/
theorem clopenIdempotent_orth_sum {k A B : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (fBA : B →ₐ[k] A)
    (M : IntermediateField k (SeparableClosure k)) [Fintype (B →ₐ[k] SeparableClosure k)]
    (eB : B ⊗[k] M ≃+* ((B →ₐ[k] SeparableClosure k) → M)) :
    let _ : DecidableEq (B →ₐ[k] SeparableClosure k) := Classical.decEq _
    let e : (B →ₐ[k] SeparableClosure k) → A ⊗[k] M :=
      fun τ ↦ Algebra.TensorProduct.map fBA (AlgHom.id k M) (eB.symm (Pi.single τ 1))
    (∀ τ₁ τ₂, τ₁ ≠ τ₂ → e τ₁ * e τ₂ = 0) ∧ ∑ τ, e τ = 1 :=
  let _ : DecidableEq (B →ₐ[k] SeparableClosure k) := Classical.decEq _
  clopenIdempotent_orth_sum_aux fBA eB

/-- The Frobenius tensor automorphism `id_A ⊗ Frob_M` sends the clopen idempotent at
`Frob⁻¹ ∘ τ` to the clopen idempotent at `τ`. -/
theorem frobMap_clopenIdempotent {k A B : Type u} [Field k] [Finite k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (fBA : B →ₐ[k] A)
    (M : IntermediateField k (SeparableClosure k)) [Normal k M]
    (eB : B ⊗[k] M ≃+* ((B →ₐ[k] SeparableClosure k) → M))
    (heB : ∀ (b : B) (n : M) (τ : B →ₐ[k] SeparableClosure k),
      ((eB (b ⊗ₜ n) τ : M) : SeparableClosure k) = τ b * (n : SeparableClosure k))
    (τ : B →ₐ[k] SeparableClosure k) :
    let _ : DecidableEq (B →ₐ[k] SeparableClosure k) := Classical.decEq _
    let σM : M →ₐ[k] M := ((absoluteFrobenius k).restrictNormal M).toAlgHom
    let φσ : A ⊗[k] M →ₐ[k] A ⊗[k] M := Algebra.TensorProduct.map (AlgHom.id k A) σM
    let e : (B →ₐ[k] SeparableClosure k) → A ⊗[k] M :=
      fun τ' ↦ Algebra.TensorProduct.map fBA (AlgHom.id k M) (eB.symm (Pi.single τ' 1))
    φσ (e (((absoluteFrobenius k)⁻¹).toAlgHom.comp τ)) = e τ := by
  classical
  intro _ σM φσ e
  let φ : Equiv.Perm (B →ₐ[k] SeparableClosure k) :=
    { toFun := fun τ' ↦ ((absoluteFrobenius k)⁻¹).toAlgHom.comp τ'
      invFun := fun τ' ↦ (absoluteFrobenius k).toAlgHom.comp τ'
      left_inv := fun τ' ↦ AlgHom.ext fun b ↦ (absoluteFrobenius k).apply_symm_apply (τ' b)
      right_inv := fun τ' ↦ AlgHom.ext fun b ↦ (absoluteFrobenius k).symm_apply_apply (τ' b) }
  have hBσ : Algebra.TensorProduct.map (AlgHom.id k B) σM (eB.symm (Pi.single (φ τ) 1)) =
      eB.symm (Pi.single τ 1) := by
    apply eB.injective; funext τ''; apply Subtype.ext; rw [eB.apply_symm_apply]
    have hact (z : B ⊗[k] M) :
        ((eB (Algebra.TensorProduct.map (AlgHom.id k B) σM z) τ'' : M) : SeparableClosure k) =
        absoluteFrobenius k ((eB z (φ τ'') : M) : SeparableClosure k) := by
      induction z using TensorProduct.inductionOn with
      | tmul b n =>
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, heB b (σM n) τ'', heB b n (φ τ''),
          map_mul, show absoluteFrobenius k (φ τ'' b) = τ'' b from
            (absoluteFrobenius k).apply_symm_apply (τ'' b)]
        exact congrArg (τ'' b * ·) (AlgEquiv.restrictNormal_commutes (absoluteFrobenius k) M n)
      | add x y hx hy =>
        have hadd (u v : B ⊗[k] M) : eB (u + v) = eB u + eB v := eB.map_add' u v
        rw [map_add, hadd, Pi.add_apply, Subalgebra.coe_add, hx, hy,
          hadd, Pi.add_apply, Subalgebra.coe_add, map_add]
    rw [hact, eB.apply_symm_apply]; by_cases hτ : τ'' = τ
    · subst hτ; rw [Pi.single_eq_same, Pi.single_eq_same, OneMemClass.coe_one, map_one]
    · rw [Pi.single_eq_of_ne hτ, Pi.single_eq_of_ne (fun h ↦ hτ (φ.injective h)),
        ZeroMemClass.coe_zero, map_zero]
  have hcomm : (Algebra.TensorProduct.map fBA (AlgHom.id k M)).comp
      (Algebra.TensorProduct.map (AlgHom.id k B) σM) =
      φσ.comp (Algebra.TensorProduct.map fBA (AlgHom.id k M)) :=
    Algebra.TensorProduct.ext (AlgHom.ext fun _ ↦ rfl) (AlgHom.ext fun _ ↦ rfl)
  exact ((AlgHom.comp_apply _ _ _).symm.trans ((congrArg (fun ψ : _ →ₐ[k] _ ↦ ψ _)
    hcomm.symm).trans (AlgHom.comp_apply _ _ _))).trans
    (congrArg (Algebra.TensorProduct.map fBA (AlgHom.id k M)) hBσ)

/-- Geometric stalk action of `absoluteFrobenius k` on a section over `tensorChart M`. -/
theorem frobSmul_tensorChart_germ {k A : Type u} [Field k] [Finite k] [CommRing A]
    [Algebra k A] (G : EtSh A) (M : IntermediateField k (SeparableClosure k))
    [FiniteDimensional k M] [Normal k M] (t : G.obj.obj (op (tensorChart (A := A) M))) :
    let push := (specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}
    let σM : M →ₐ[k] M := ((absoluteFrobenius k).restrictNormal M).toAlgHom
    let mFrobT : tensorChart (A := A) M ⟶ tensorChart (A := A) M := MorphismProperty.Over.homMk
      (specHom (Algebra.TensorProduct.map (AlgHom.id k A) σM).toRingHom)
      ((specHom_comp _ _).trans (specHom_eq fun _ ↦ by simp))
    let germ : FieldEtaleStalk k (push.obj G) :=
      ((fieldPoint k).toPresheafFiber (fieldChart k M) (fieldChartPt k M) (push.obj G).obj).hom
        ((G.obj.map (pbTensorIso (A := A) M).hom.op).hom t)
    absoluteFrobenius k • germ =
    ((fieldPoint k).toPresheafFiber (fieldChart k M) (fieldChartPt k M) (push.obj G).obj).hom
      ((G.obj.map (pbTensorIso (A := A) M).hom.op).hom ((G.obj.map mFrobT.op).hom t)) := by
  intro push σM mFrobT germ
  let mFrobF : fieldChart k M ⟶ fieldChart k M := MorphismProperty.Over.homMk
    (specHom σM.toRingHom) ((specHom_comp _ _).trans (specHom_eq fun c ↦ σM.commutes c))
  have h1 := fieldStalkAut_toPresheafFiber k (absoluteFrobenius k) (push.obj G)
    (fieldChart k M) (fieldChartPt k M) ((G.obj.map (pbTensorIso (A := A) M).hom.op).hom t)
  have hpt : fieldFiberSmul k (fieldChart k M) (absoluteFrobenius k) (fieldChartPt k M) =
      (fieldPoint k).fiber.map mFrobF (fieldChartPt k M) := Over.OverMorphism.ext
    ((specHom_comp _ _).trans ((specHom_eq fun c ↦
      (AlgEquiv.restrictNormal_commutes (absoluteFrobenius k) M c).symm).trans
      (specHom_comp _ _).symm))
  have hw := ConcreteCategory.congr_hom ((fieldPoint k).toPresheafFiber_w (P := (push.obj G).obj)
    mFrobF (fieldChartPt k M)) ((G.obj.map (pbTensorIso (A := A) M).hom.op).hom t)
  change (fieldStalkAut k (absoluteFrobenius k) (push.obj G)).hom _ = _; rw [h1, hpt, ← hw]
  change ((fieldPoint k).toPresheafFiber (fieldChart k M) (fieldChartPt k M) (push.obj G).obj).hom
    (((push.obj G).obj.map mFrobF.op).hom ((G.obj.map (pbTensorIso (A := A) M).hom.op).hom t)) = _
  congr 1; change (G.obj.map ((specHom (algebraMap k A)).smallEtaleBaseChange.map mFrobF).op).hom
    ((G.obj.map (pbTensorIso (A := A) M).hom.op).hom t) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← op_comp, pbTensorIso_naturality (A := A) σM]

/-- Compatibility of geometric germs under base-change inclusions `M ≤ M'`. -/
theorem pull_tensorChart_germ {k A : Type u} [Field k] [Finite k] [CommRing A] [Algebra k A]
    (G : EtSh A) {M M' : IntermediateField k (SeparableClosure k)}
    [FiniteDimensional k M] [FiniteDimensional k M'] (hMM' : M ≤ M')
    (s : G.obj.obj (op (tensorChart (A := A) M))) :
    let push := (specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}
    let mT : tensorChart (A := A) M' ⟶ tensorChart (A := A) M := MorphismProperty.Over.homMk
      (specHom (Algebra.TensorProduct.map (AlgHom.id k A)
        (IntermediateField.inclusion hMM')).toRingHom)
      ((specHom_comp _ _).trans (specHom_eq fun _ ↦ by simp))
    ((fieldPoint k).toPresheafFiber (fieldChart k M') (fieldChartPt k M') (push.obj G).obj).hom
      ((G.obj.map (pbTensorIso (A := A) M').hom.op).hom ((G.obj.map mT.op).hom s)) =
    ((fieldPoint k).toPresheafFiber (fieldChart k M) (fieldChartPt k M) (push.obj G).obj).hom
      ((G.obj.map (pbTensorIso (A := A) M).hom.op).hom s) := by
  intro push mT
  let mF : fieldChart k M' ⟶ fieldChart k M := MorphismProperty.Over.homMk
    (specHom (IntermediateField.inclusion hMM').toRingHom)
    ((specHom_comp _ _).trans (specHom_eq fun _ ↦ rfl))
  have hpt : (fieldPoint k).fiber.map mF (fieldChartPt k M') = fieldChartPt k M :=
    Over.OverMorphism.ext ((specHom_comp _ _).trans (specHom_eq fun _ ↦ rfl))
  have hw := ConcreteCategory.congr_hom ((fieldPoint k).toPresheafFiber_w (P := (push.obj G).obj)
    mF (fieldChartPt k M')) ((G.obj.map (pbTensorIso (A := A) M).hom.op).hom s)
  change ((fieldPoint k).toPresheafFiber (fieldChart k M') (fieldChartPt k M') (push.obj G).obj).hom
    (((push.obj G).obj.map mF.op).hom ((G.obj.map (pbTensorIso (A := A) M).hom.op).hom s)) =
    ((fieldPoint k).toPresheafFiber (fieldChart k M) ((fieldPoint k).fiber.map mF
      (fieldChartPt k M')) (push.obj G).obj).hom
      ((G.obj.map (pbTensorIso (A := A) M).hom.op).hom s) at hw
  rw [hpt] at hw; rw [← hw]; congr 1
  change (G.obj.map (pbTensorIso (A := A) M').hom.op).hom ((G.obj.map mT.op).hom s) =
    (G.obj.map ((specHom (algebraMap k A)).smallEtaleBaseChange.map mF).op).hom
      ((G.obj.map (pbTensorIso (A := A) M).hom.op).hom s)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← op_comp,
    pbTensorIso_naturality (A := A) (IntermediateField.inclusion hMM')]

private theorem epi_isLocallySurjective_smallEtale {R : Type u} [CommRing R]
    {G₁ G₂ : EtSh R} (α : G₁ ⟶ G₂) [Epi α] :
    Presheaf.IsLocallySurjective (specScheme R).smallEtaleTopology α.hom := by
  let J := (specScheme R).smallEtaleTopology; refine ⟨fun {U} k ↦ ?_⟩
  let Q := cokernel α.hom; let π := cokernel.π α.hom
  let sh := presheafToSheaf J AddCommGrpCat.{u}
  let ε := (sheafificationAdjunction J AddCommGrpCat.{u}).counit
  have hEpiSh : Epi (sh.map α.hom) := by
    have : Epi (sh.map α.hom ≫ ε.app G₂) :=
      (ε.naturality α : sh.map α.hom ≫ ε.app G₂ = _) ▸ inferInstance
    rw [← (by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] :
      (sh.map α.hom ≫ ε.app G₂) ≫ inv (ε.app G₂) = sh.map α.hom)]; exact epi_comp _ _
  have hEq : ((CategoryTheory.toSheafify J Q).app (op U)).hom ((π.app (op U)).hom k) =
      ((CategoryTheory.toSheafify J Q).app (op U)).hom 0 := by
    rw [map_zero]; exact (AddCommGrpCat.isZero_iff_subsingleton.mp
      ((sheafToPresheaf J AddCommGrpCat.{u} ⋙ (CategoryTheory.evaluation _ _).obj (op U)).map_isZero
        ((Limits.isZero_zero _).of_iso ((PreservesCokernel.iso sh α.hom).trans
          (cokernel.ofEpi (sh.map α.hom)))))).elim _ _
  refine GrothendieckTopology.superset_covering J (fun V h hh ↦ ?_)
    (Presheaf.equalizerSieve_mem J (CategoryTheory.toSheafify J Q) ((π.app (op U)).hom k) 0 hEq)
  have hex := (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk α.hom π
    (cokernel.condition α.hom)) (cokernelIsCokernel α.hom)).map
    ((CategoryTheory.evaluation _ _).obj (op V))
  rw [ShortComplex.ab_exact_iff_function_exact] at hex
  exact (hex _).mp
    ((ConcreteCategory.congr_hom (π.naturality h.op) k).trans (hh.trans (map_zero _)))

private theorem exists_glued_preimage {A T T' ι : Type u} [CommRing A] [CommRing T] [Algebra A T]
    [Algebra.Etale A T] [CommRing T'] [Algebra A T'] [Algebra.Etale A T'] [Fintype ι]
    (ψ : T →+* T') (hψA : ∀ a : A, ψ (algebraMap A T a) = algebraMap A T' a) (eτ : ι → T')
    (he_orth : ∀ i j, i ≠ j → eτ i * eτ j = 0) (he_sum : ∑ i, eτ i = 1) {r : ℕ} (C : Fin r → Type u)
    [∀ j, CommRing (C j)] [∀ j, Algebra T (C j)] [∀ j, Algebra.Etale T (C j)]
    (hLift : ∀ i, ∃ (j : Fin r) (φ : C j →+* Localization.Away (eτ i)),
      ∀ z : T, φ (algebraMap T (C j) z) = algebraMap T' (Localization.Away (eτ i)) (ψ z))
    {G₁ G₂ : EtSh A} (α : G₁ ⟶ G₂) :
    let U₀ : (specScheme A).Etale :=
      MorphismProperty.Over.mk _ (specHom (algebraMap A T)) etale_specAlgebraMap
    let U₀' : (specScheme A).Etale :=
      MorphismProperty.Over.mk _ (specHom (algebraMap A T')) etale_specAlgebraMap
    let mT : U₀' ⟶ U₀ :=
      MorphismProperty.Over.homMk (specHom ψ) ((specHom_comp _ _).trans (specHom_eq hψA))
    ∀ (s : G₂.obj.obj (op U₀)), (∀ j : Fin r,
      let _ : Algebra A (C j) := ((algebraMap T (C j)).comp (algebraMap A T)).toAlgebra
      have : IsScalarTower A T (C j) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : Algebra.Etale A (C j) := Algebra.Etale.comp A T (C j)
      let Vj : (specScheme A).Etale :=
        MorphismProperty.Over.mk _ (specHom (algebraMap A (C j))) etale_specAlgebraMap
      (Presheaf.imageSieve α.hom s).arrows ((MorphismProperty.Over.homMk
        (specHom (algebraMap T (C j))) ((specHom_comp _ _).trans (specHom_eq fun _ ↦ rfl)) :
        Vj ⟶ U₀) ≫ eqToHom rfl)) →
    ∃ u : G₁.obj.obj (op U₀'), (α.hom.app (op U₀')).hom u = (G₂.obj.map mT.op).hom s := by
  intro U₀ U₀' mT s hCS
  let Uτ (i : ι) : (specScheme A).Etale := MorphismProperty.Over.mk _
    (specHom (algebraMap A (Localization.Away (eτ i)))) etale_specAlgebraMap
  let fUτ (i : ι) : Uτ i ⟶ U₀' := MorphismProperty.Over.homMk
    (specHom (algebraMap T' (Localization.Away (eτ i))))
    ((specHom_comp _ _).trans (specHom_eq fun _ ↦ rfl))
  have hpre (i : ι) : ∃ u : G₁.obj.obj (op (Uτ i)),
      (α.hom.app (op (Uτ i))).hom u = (G₂.obj.map (fUτ i ≫ mT).op).hom s := by
    obtain ⟨j, φ, hφ⟩ := hLift i
    let _ : Algebra A (C j) := ((algebraMap T (C j)).comp (algebraMap A T)).toAlgebra
    have : IsScalarTower A T (C j) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.Etale A (C j) := Algebra.Etale.comp A T (C j)
    let V : (specScheme A).Etale :=
      MorphismProperty.Over.mk _ (specHom (algebraMap A (C j))) etale_specAlgebraMap
    obtain ⟨t, ht⟩ := hCS j
    let gτ : Uτ i ⟶ V := MorphismProperty.Over.homMk (specHom φ)
      ((specHom_comp _ _).trans (specHom_eq fun a ↦ by
        change φ (algebraMap T (C j) (algebraMap A T a)) = _; rw [hφ, hψA]
        exact (IsScalarTower.algebraMap_apply A T' (Localization.Away (eτ i)) a).symm))
    let gV : V ⟶ U₀ := MorphismProperty.Over.homMk (specHom (algebraMap T (C j)))
      ((specHom_comp _ _).trans (specHom_eq fun _ ↦ rfl))
    have hfac : gτ ≫ gV = fUτ i ≫ mT := MorphismProperty.Over.Hom.ext <|
      (specHom_comp _ _).trans ((specHom_eq fun z ↦ hφ z).trans (specHom_comp _ _).symm)
    refine ⟨(G₁.obj.map gτ.op).hom t, ?_⟩
    have hnat := ConcreteCategory.congr_hom (α.hom.naturality gτ.op) t
    change (α.hom.app _).hom ((G₁.obj.map gτ.op).hom t) =
      (G₂.obj.map gτ.op).hom ((α.hom.app (op V)).hom t) at hnat
    rw [hnat, ht.trans (congrArg (fun ψ : V ⟶ U₀ ↦ (G₂.obj.map ψ.op).hom s) (Category.comp_id gV)),
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hfac]
  choose uτ huτ using hpre
  obtain ⟨u, hu, _⟩ := exists_unique_glued_clopen_section eτ he_orth he_sum G₁ U₀' rfl Uτ
    (fun _ ↦ rfl) fUτ (fun _ ↦ (eqToHom_comp_eq _ _ _).symm) uτ
  refine ⟨u, ?_⟩
  obtain ⟨_, _, huniq⟩ := exists_unique_glued_clopen_section eτ he_orth he_sum G₂ U₀' rfl Uτ
    (fun _ ↦ rfl) fUτ (fun _ ↦ (eqToHom_comp_eq _ _ _).symm)
    (fun i ↦ (G₂.obj.map (fUτ i ≫ mT).op).hom s)
  exact (huniq _ fun i ↦ by
    have hnat := ConcreteCategory.congr_hom (α.hom.naturality (fUτ i).op) u
    change (α.hom.app (op (Uτ i))).hom ((G₁.obj.map (fUτ i).op).hom u) =
      (G₂.obj.map (fUτ i).op).hom ((α.hom.app (op U₀')).hom u) at hnat
    rw [← hnat, hu i, huτ i]).trans (huniq _ fun i ↦
    (ConcreteCategory.comp_apply _ _ s).symm.trans
      (congrArg (fun φ ↦ φ.hom s) (G₂.obj.map_comp mT.op (fUτ i).op).symm)).symm

private theorem tensorMap_algebraMap {k A M M' : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing M] [Algebra k M] [CommRing M'] [Algebra k M'] (ι : M →ₐ[k] M') (a : A) :
    tensorMapRingHom (AlgHom.id k A) ι (algebraMap A (A ⊗[k] M) a) =
      algebraMap A (A ⊗[k] M') a := by
  change (AlgHom.id k A a) ⊗ₜ[k] (ι 1) = a ⊗ₜ[k] 1; rw [AlgHom.id_apply, map_one]

private theorem preservesEpimorphisms_of_clopen_lift {k A : Type u} [Field k] [Finite k]
    [CommRing A] [Algebra k A]
    (hClopen : ∀ (M : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M]
      {r : ℕ} (C : Fin r → Type u) [∀ j, CommRing (C j)]
      [∀ j, Algebra (A ⊗[k] M) (C j)] [∀ j, Algebra.FinitePresentation (A ⊗[k] M) (C j)]
      (_ : ∀ q : PrimeSpectrum (A ⊗[k] M), ∃ (j : Fin r) (p : PrimeSpectrum (C j)),
        PrimeSpectrum.comap (algebraMap _ (C j)) p = q),
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (fBA : B →ₐ[k] A)
        (M' : IntermediateField k (SeparableClosure k)) (_ : FiniteDimensional k M')
        (_ : Normal k M') (_ : Finite (B →ₐ[k] SeparableClosure k)) (hMM' : M ≤ M')
        (eB : B ⊗[k] M' ≃+* ((B →ₐ[k] SeparableClosure k) → M')),
        let _ : DecidableEq (B →ₐ[k] SeparableClosure k) := Classical.decEq _
        ClopenChartLift fBA (IntermediateField.inclusion hMM') C eB) :
    ((specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}).PreservesEpimorphisms := by
  classical
  let f := specHom (algebraMap k A); let push := f.smallEtalePushforward AddCommGrpCat.{u}
  let fib := (fieldPoint k).sheafFiber (A := AddCommGrpCat.{u})
  refine ⟨fun {G₁ G₂} α _ ↦ ?_⟩
  have hSurj : Function.Surjective (fib.map (push.map α)).hom := fun y ↦ by
    obtain ⟨M, _, _, s, rfl⟩ := exists_normalFieldChart_germ (k := k) (A := A) G₂ y
    have : Algebra.Etale k M := etale_finiteField_ext
    have : Algebra.Etale A (A ⊗[k] M) := inferInstance
    have : Presheaf.IsLocallySurjective (specScheme A).smallEtaleTopology α.hom :=
      epi_isLocallySurjective_smallEtale α
    obtain ⟨r, C, _, _, _, _, hcov, hCS⟩ := exists_finite_affine_refinement
      (tensorChart (A := A) M) rfl _ (Presheaf.imageSieve_mem _ α.hom s)
    obtain ⟨B, _, _, fBA, M', _, _, hfinHom, hMM', eB, hLift⟩ := hClopen M C hcov
    let _ : Fintype (B →ₐ[k] SeparableClosure k) := Fintype.ofFinite _
    let eτ (τ : B →ₐ[k] SeparableClosure k) : A ⊗[k] M' :=
      Algebra.TensorProduct.map fBA (AlgHom.id k M') (eB.symm (Pi.single τ 1))
    obtain ⟨he_orth, he_sum⟩ := clopenIdempotent_orth_sum fBA M' eB
    have : Algebra.Etale k M' := etale_finiteField_ext
    have : Algebra.Etale A (A ⊗[k] M') := inferInstance
    let ψMM' := tensorMapRingHom (AlgHom.id k A) (IntermediateField.inclusion hMM')
    have hψA := tensorMap_algebraMap (A := A) (IntermediateField.inclusion hMM')
    obtain ⟨u, hαu⟩ := exists_glued_preimage ψMM' hψA eτ he_orth he_sum C hLift α s hCS
    let sG₁ : (push.obj G₁).obj.obj (op (fieldChart k M')) :=
      (G₁.obj.map (pbTensorIso (A := A) M').hom.op).hom u
    refine ⟨((fieldPoint k).toPresheafFiber (fieldChart k M') (fieldChartPt k M')
      (push.obj G₁).obj).hom sG₁, ?_⟩
    have hnatF := ConcreteCategory.congr_hom ((fieldPoint k).toPresheafFiber_naturality
      (push.map α).hom (fieldChart k M') (fieldChartPt k M')) sG₁
    have hnatα := ConcreteCategory.congr_hom (α.hom.naturality (pbTensorIso (A := A) M').hom.op) u
    change (α.hom.app (op (f.smallEtaleBaseChange.obj (fieldChart k M')))).hom
        ((G₁.obj.map (pbTensorIso (A := A) M').hom.op).hom u) =
      (G₂.obj.map (pbTensorIso (A := A) M').hom.op).hom
        ((α.hom.app (op (tensorChart M'))).hom u) at hnatα
    have hmT_pb : (MorphismProperty.Over.homMk (specHom ψMM')
        ((specHom_comp _ _).trans (specHom_eq hψA)) : tensorChart M' ⟶ tensorChart M) =
      MorphismProperty.Over.homMk (specHom (Algebra.TensorProduct.map (AlgHom.id k A)
        (IntermediateField.inclusion hMM')).toRingHom)
        ((specHom_comp _ _).trans (specHom_eq hψA)) :=
      MorphismProperty.Over.Hom.ext (specHom_eq fun _ ↦ rfl)
    refine ((ConcreteCategory.comp_apply _ _ sG₁).symm.trans (hnatF.trans
      (ConcreteCategory.comp_apply _ _ sG₁))).trans ?_
    refine (congrArg ((fieldPoint k).toPresheafFiber (fieldChart k M') (fieldChartPt k M')
      (push.obj G₂).obj).hom (hnatα.trans (congrArg (G₂.obj.map (pbTensorIso M').hom.op).hom
        (hαu.trans (congrArg (fun ψ : tensorChart M' ⟶ tensorChart M ↦ (G₂.obj.map ψ.op).hom s)
          hmT_pb))))).trans (pull_tensorChart_germ (k := k) (A := A) G₂ hMM' s)
  have hEpiFib : Epi (fib.map (push.map α)) := (AddCommGrpCat.epi_iff_surjective _).mpr hSurj
  have : IsIso (0 : (0 : EtSh k) ⟶ cokernel (push.map α)) := isIso_of_isIso_fieldStalk k _ <|
    have : Subsingleton (fib.obj (cokernel (push.map α))) :=
      AddCommGrpCat.isZero_iff_subsingleton.mp ((Limits.isZero_zero _).of_iso
        ((PreservesCokernel.iso fib (push.map α)).trans (cokernel.ofEpi (fib.map (push.map α)))))
    have : Subsingleton (fib.obj (0 : EtSh k)) :=
      AddCommGrpCat.isZero_iff_subsingleton.mp (fib.map_isZero (Limits.isZero_zero _))
    isIso_of_bijective_addCommGrp _
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  exact Preadditive.epi_of_cokernel_zero (((Limits.isZero_zero _).of_iso
    (asIso (0 : (0 : EtSh k) ⟶ cokernel (push.map α))).symm).eq_of_tgt _ _)

/-- **Exactness of closed-fiber pushforward**: for every finite place `v` of `S.integer F`,
pushforward along `Spec (closedFiberRing F S v) ⟶ Spec (S.integer F ⧸ v.asIdeal)` preserves
epimorphisms of small étale abelian sheaves. -/
theorem preservesEpimorphisms_closedFiberPushforward (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) :
    ((closedFiberHom (F := F) S v).smallEtalePushforward
      AddCommGrpCat.{u}).PreservesEpimorphisms := by
  let _ : Field (S.integer F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (S.integer F ⧸ v.asIdeal) := finite_residueField_sInteger F S v
  refine preservesEpimorphisms_of_clopen_lift (k := S.integer F ⧸ v.asIdeal)
    (A := closedFiberRing F S v) fun M _ _ C _ _ _ hcov ↦ ?_
  obtain ⟨L, M', hfin, hnorm, hfinHom, hMM', eB, _, hLift⟩ :=
    exists_clopen_idempotent_lift (F := F) S v M C hcov
  exact ⟨layerFiberRing F S v L, inferInstance, inferInstance, layerFiberToClosed F S v L,
    M', hfin, hnorm, hfinHom, hMM', eB, hLift⟩

end ClosedFiberExactness

end PaperLib.NumberTheory.Iwasawa.EtaleDim.ClosedFiberSplit
