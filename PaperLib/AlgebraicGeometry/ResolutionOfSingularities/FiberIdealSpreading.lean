module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MultiplierIdeal

import PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
import PaperLib.AlgebraicGeometry.Cohomology.ClosedPointReduction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# Spreading Out Ideal Faithfulness and Properness to Closed Fibers

Let `K` be a field of characteristic zero, `A ⊆ K` a finitely generated `ℤ`-subalgebra, `X` a
smooth algebraic variety over `K`, and `M = (X_A, π_A)` an integral model of `X` over `A`. This
module establishes two unconditional spreading-out theorems for quasi-coherent ideal sheaves on
`M` under standard Lean axioms, together with the basic integral-scheme nonvanishing lemma on
nonempty affine opens:

- `ideal_ne_bot_of_ne_bot_of_isIntegral`: a nonzero quasi-coherent ideal sheaf on an integral
  scheme evaluates to a nonzero ideal on every nonempty affine open.
- `exists_basicOpen_fiberIdeal_annihilator_bot`: if `I_A` models a nonzero ideal sheaf `I ≠ ⊥`,
  then on a dense open `PrimeSpectrum.basicOpen a ⊆ Spec A`, every closed-fiber ideal `I_{A,t}`
  has zero annihilator on every affine open chart of `X_t`.
- `exists_basicOpen_genericReduction_ne_top`: if `J ≠ ⊤` is a proper ideal sheaf on `X`, then
  its canonical reduction `M.genericReduction J t` remains proper (`≠ ⊤`) on closed fibers over a
  dense open `PrimeSpectrum.basicOpen a ⊆ Spec A`.

## Main definitions

None (this module proves spreading-out theorems on `AlgebraicGeometry.Scheme.ModelOver` and
`AlgebraicGeometry.Scheme.IdealSheafData`).

## Main results

* `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ideal_ne_bot_of_ne_bot_of_isIntegral`
* `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.exists_basicOpen_fiberIdeal_annihilator_bot`
* `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.exists_basicOpen_genericReduction_ne_top`

## References

* N. Hara and K.-i. Yoshida, *A generalization of tight closure and multiplier ideals*,
  Trans. Amer. Math. Soc. 355 (2003), no. 8, 3143–3174.
-/

public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

private lemma subsingleton_sections_bot (X : Scheme.{u}) : Subsingleton Γ(X, ⊥) := by
  have hT := X.sheaf.isTerminalOfEmpty
  let f₀ : CommRingCat.of (ULift.{u} (Polynomial ℤ)) ⟶ Γ(X, ⊥) :=
    CommRingCat.ofHom
      ((Polynomial.eval₂RingHom (Int.castRingHom _) 0).comp ULift.ringEquiv.toRingHom)
  let f₁ : CommRingCat.of (ULift.{u} (Polynomial ℤ)) ⟶ Γ(X, ⊥) :=
    CommRingCat.ofHom
      ((Polynomial.eval₂RingHom (Int.castRingHom _) 1).comp ULift.ringEquiv.toRingHom)
  have heq := congrArg
    (fun g : CommRingCat.of (ULift.{u} (Polynomial ℤ)) ⟶ Γ(X, ⊥) ↦
      g.hom (ULift.up Polynomial.X))
    (hT.hom_ext f₀ f₁)
  have h01 : (0 : Γ(X, ⊥)) = 1 := by
    dsimp [f₀, f₁] at heq
    simpa [ULift.ringEquiv] using heq
  exact subsingleton_of_zero_eq_one h01

private lemma isDomain_sections_of_isIntegral {X : Scheme.{u}} [IsIntegral X] (U : X.Opens)
    (hU : (U : Set X).Nonempty) : IsDomain Γ(X, U) := by
  have _ : Nonempty U := hU.to_subtype
  have _ : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  exact Function.Injective.isDomain U.topIso.symm.commRingCatIsoToRingEquiv.toRingHom
    U.topIso.symm.commRingCatIsoToRingEquiv.injective

private lemma mem_nonZeroDivisors_away {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (h : R) [IsLocalization.Away h S] {f : R} (hf : f ∈ nonZeroDivisors R) :
    algebraMap R S f ∈ nonZeroDivisors S := by
  rw [mem_nonZeroDivisors_iff]
  have hreg : ∀ x : S, algebraMap R S f * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨⟨r, s⟩, hr⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) x
    dsimp only at hr
    have hmul : algebraMap R S (f * r) = algebraMap R S 0 := by
      rw [map_zero, map_mul, ← IsLocalization.mk'_spec S r s, hr, ← mul_assoc, hx, zero_mul]
    obtain ⟨u, huk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers h) S).mp hmul
    rw [mul_zero] at huk
    have hfur : f * (u.1 * r) = 0 := by linear_combination huk
    have hur : u.1 * r = 0 := (mem_nonZeroDivisors_iff.mp hf).1 (u.1 * r) hfur
    rw [← hr, IsLocalization.mk'_eq_zero_iff]
    exact ⟨u, hur⟩
  exact ⟨hreg, fun x hx ↦ hreg x (mul_comm x _ ▸ hx)⟩

private lemma mem_nonZeroDivisors_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {r : R} (hr : r ∈ nonZeroDivisors R) : e r ∈ nonZeroDivisors S := by
  rw [mem_nonZeroDivisors_iff] at hr ⊢
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · apply e.symm.injective
    rw [map_zero]
    exact hr.1 (e.symm x) (by apply e.injective; simpa using hx)
  · apply e.symm.injective
    rw [map_zero]
    exact hr.2 (e.symm x) (by apply e.injective; simpa using hx)

private noncomputable def pullbackAffineOpenTensorEquiv {P Y : Scheme.{u}} {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] {fst : P ⟶ Y} {snd : P ⟶ Spec (.of B)}
    {g : Y ⟶ Spec (.of A)}
    (hpb : IsPullback fst snd g (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (U : Y.affineOpens) :
    let _ : Algebra A Γ(Y, U.1) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appLE ⊤ U.1 (g.preimage_top ▸ le_top)).hom.toAlgebra
    { e : (B ⊗[A] Γ(Y, U.1)) ≃+* Γ(P, fst ⁻¹ᵁ U.1) //
      ∀ d : Γ(Y, U.1), e (1 ⊗ₜ[A] d) = (fst.app U.1).hom d } := by
  intro _
  let D := Γ(Y, U.1)
  have hpb_res : IsPullback (fst ∣_ U.1) ((fst ⁻¹ᵁ U.1).ι ≫ snd) (U.1.ι ≫ g)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    (isPullback_morphismRestrict fst U.1).paste_vert hpb
  have hφD : Spec.map (CommRingCat.ofHom (algebraMap A D)) = U.2.isoSpec.inv ≫ U.1.ι ≫ g := by
    have h1 := U.2.fromSpec_comp_eq_SpecMap g
    have h2 : U.2.fromSpec = U.2.isoSpec.inv ≫ U.1.ι := U.2.isoSpec_inv_ι
    exact h1.symm.trans (by rw [h2, Category.assoc])
  have hU_pb : IsPullback ((fst ∣_ U.1) ≫ U.2.isoSpec.hom) ((fst ⁻¹ᵁ U.1).ι ≫ snd)
      (Spec.map (CommRingCat.ofHom (algebraMap A D)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
    refine hpb_res.of_iso (Iso.refl _) U.2.isoSpec (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) ?_ (by simp)
    rw [Iso.refl_hom, Category.comp_id, hφD, Iso.hom_inv_id_assoc]
  let eU : (fst ⁻¹ᵁ U.1).toScheme ≅ Spec (.of (D ⊗[A] B)) :=
    hU_pb.isoPullback ≪≫ pullbackSpecIso A D B
  let eΓ : Γ(P, fst ⁻¹ᵁ U.1) ≃+* (D ⊗[A] B) :=
    (fst ⁻¹ᵁ U.1).topIso.symm.commRingCatIsoToRingEquiv.trans
      ((Scheme.Γ.mapIso eU.op).symm.commRingCatIsoToRingEquiv.trans
        (Scheme.ΓSpecIso (.of (D ⊗[A] B))).commRingCatIsoToRingEquiv)
  let incL : CommRingCat.of D ⟶ CommRingCat.of (D ⊗[A] B) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  have hcompL : eU.hom ≫ Spec.map incL = (fst ∣_ U.1) ≫ U.2.isoSpec.hom := by
    dsimp only [eU, incL]
    rw [Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst]
    exact hU_pb.isoPullback_hom_fst
  have hmor := congrArg
    (fun h : (fst ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of D) ↦
      (Scheme.ΓSpecIso (.of D)).inv ≫ h.appTop ≫ (fst ⁻¹ᵁ U.1).topIso.hom)
    hcompL
  have hLHS_hom : (Scheme.ΓSpecIso (.of D)).inv ≫ (eU.hom ≫ Spec.map incL).appTop ≫
      (fst ⁻¹ᵁ U.1).topIso.hom =
      incL ≫ (Scheme.ΓSpecIso (.of (D ⊗[A] B))).inv ≫
        eU.hom.appTop ≫ (fst ⁻¹ᵁ U.1).topIso.hom := by
    rw [Scheme.Hom.comp_appTop]
    simp only [← Category.assoc]
    rw [← Scheme.ΓSpecIso_inv_naturality]
  have hres_eq : U.1.topIso.inv ≫ (fst ∣_ U.1).appTop =
      fst.appLE U.1 (fst ⁻¹ᵁ U.1) le_rfl ≫ (fst ⁻¹ᵁ U.1).topIso.inv := by
    have h1 : (fst.resLE U.1 (fst ⁻¹ᵁ U.1) le_rfl).appTop =
        U.1.topIso.hom ≫ fst.appLE U.1 (fst ⁻¹ᵁ U.1) le_rfl ≫
          (fst ⁻¹ᵁ U.1).topIso.inv :=
      fst.resLE_app_top (U := U.1) (V := fst ⁻¹ᵁ U.1) le_rfl
    have heq := fst.resLE_eq_morphismRestrict (U := U.1)
    have hcongr : ∀ {g₁ g₂ : (fst ⁻¹ᵁ U.1).toScheme ⟶ U.1.toScheme},
        g₁ = g₂ → g₁.appTop = g₂.appTop := by rintro g _ rfl; rfl
    rw [← hcongr heq, h1]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hRHS_hom : (Scheme.ΓSpecIso (.of D)).inv ≫
      ((fst ∣_ U.1) ≫ U.2.isoSpec.hom).appTop ≫ (fst ⁻¹ᵁ U.1).topIso.hom =
      fst.app U.1 := by
    rw [Scheme.Hom.comp_appTop, U.2.isoSpec_hom_appTop]
    simp only [← Category.assoc]
    rw [show (Scheme.ΓSpecIso (.of D)).inv ≫ (Scheme.ΓSpecIso Γ(Y, U.1)).hom = 𝟙 _ from
      Iso.inv_hom_id _, Category.id_comp, hres_eq, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Scheme.Hom.appLE_eq_app]
  let eRing : (B ⊗[A] D) ≃+* Γ(P, fst ⁻¹ᵁ U.1) :=
    (Algebra.TensorProduct.comm A B D).toRingEquiv.trans eΓ.symm
  refine ⟨eRing, fun d ↦ ?_⟩
  apply eΓ.injective
  have h1 : eΓ (eRing ((1 : B) ⊗ₜ[A] d)) = d ⊗ₜ[A] (1 : B) := eΓ.apply_symm_apply _
  have heΓ_D : eΓ ((fst.app U.1).hom d) = d ⊗ₜ[A] (1 : B) := by
    apply eΓ.symm.injective
    rw [eΓ.symm_apply_apply]
    exact (ConcreteCategory.congr_hom (hLHS_hom.symm.trans (hmor.trans hRHS_hom)) d).symm
  exact h1.trans heΓ_D.symm

private lemma isEmpty_opens_of_subsingleton {Y : Scheme.{u}} (V : Y.Opens)
    (hV : Subsingleton Γ(Y, V)) : (V : Set Y) = ∅ := by
  by_contra hne
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let ev : Γ(Y, V) →+* Y.residueField y := (Y.evaluation V y hy).hom
  have h01 : (0 : Γ(Y, V)) = (1 : Γ(Y, V)) := @Subsingleton.elim Γ(Y, V) hV 0 1
  exact zero_ne_one (α := Y.residueField y) (by simpa using congrArg ev h01)

private lemma model_affineOpen_finite_cover {K : Type u} [Field K] {A : Subalgebra ℤ K}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.ModelOver K A) :
    ∃ 𝒰 : Finset M.model.affineOpens, ⨆ U ∈ 𝒰, U.1 = ⊤ := by
  have hcov : (Set.univ : Set M.model) ⊆ ⋃ U : M.model.affineOpens, (U.1 : Set M.model) := by
    intro x _
    have hx : x ∈ (⨆ U : M.model.affineOpens, U.1 : M.model.Opens) := by
      rw [iSup_affineOpens_eq_top]
      trivial
    simpa [TopologicalSpace.Opens.mem_iSup] using hx
  obtain ⟨𝒰, h𝒰⟩ := isCompact_univ.elim_finite_subcover
    (fun U : M.model.affineOpens ↦ (U.1 : Set M.model)) (fun U ↦ U.1.isOpen) hcov
  refine ⟨𝒰, le_antisymm le_top fun x _ ↦ ?_⟩
  obtain ⟨U, hU_mem, hxU⟩ := Set.mem_iUnion₂.mp (h𝒰 (Set.mem_univ x))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨U, TopologicalSpace.Opens.mem_iSup.mpr ⟨hU_mem, hxU⟩⟩

private lemma isAffineHom_toModel {K : Type u} [Field K] {A : Subalgebra ℤ K}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.ModelOver K A) :
    IsAffineHom M.toModel := by
  have _ : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap A K))) :=
    isAffineHom_of_isAffine _
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback M.isPullback_toModel.flip
    inferInstance

private lemma isAffineHom_fiberι {K : Type u} [Field K] {A : Subalgebra ℤ K}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.ModelOver K A) (t : Spec (.of A)) :
    IsAffineHom (M.proj.fiberι t) := by
  have _ : IsAffineHom ((Spec (.of A)).fromSpecResidueField t) :=
    isAffineHom_of_isAffine _
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback M.proj ((Spec (.of A)).fromSpecResidueField t)).flip
    inferInstance

/-- A nonzero quasi-coherent ideal sheaf on an integral scheme evaluates to a nonzero ideal on
every nonempty affine open. -/
theorem ideal_ne_bot_of_ne_bot_of_isIntegral {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} (hI : I ≠ ⊥) {W : X.affineOpens} (hW : (W.1 : Set X).Nonempty) :
    I.ideal W ≠ ⊥ := by
  intro hbot
  apply hI
  refine Scheme.IdealSheafData.ext (funext fun V ↦ ?_)
  rw [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  by_cases hV : (V.1 : Set X).Nonempty
  · have _ : IrreducibleSpace X := irreducibleSpace_of_isIntegral X
    have hWV : ((W.1 ⊓ V.1 : X.Opens) : Set X).Nonempty := by
      simpa using (PreirreducibleSpace.isPreirreducible_univ (X := X)) W.1 V.1 W.1.isOpen
        V.1.isOpen (by simpa using hW) (by simpa using hV)
    obtain ⟨x, hx⟩ := hWV
    obtain ⟨Z, hZ, hxZ, hZWV⟩ := exists_isAffineOpen_mem_and_subset hx
    let Z' : X.affineOpens := ⟨Z, hZ⟩
    have hZW : Z' ≤ W := hZWV.trans inf_le_left
    have hZV : Z' ≤ V := hZWV.trans inf_le_right
    have hIZ : I.ideal Z' = ⊥ := by
      rw [← I.map_ideal hZW, hbot, Ideal.map_bot]
    let iZV : Z ⟶ V.1 := homOfLE hZV
    have hle : I.ideal V ≤ Ideal.comap (X.presheaf.map iZV.op).hom (I.ideal Z') :=
      I.ideal_le_comap_ideal hZV
    rw [hIZ] at hle
    have hinj := AlgebraicGeometry.map_injective_of_isIntegral X iZV (H := ⟨⟨x, hxZ⟩⟩)
    rw [eq_bot_iff]
    intro r hr
    rw [Ideal.mem_bot]
    apply hinj
    have hr0 : (X.presheaf.map iZV.op).hom r = 0 := Ideal.mem_bot.mp (hle hr)
    exact hr0.trans (map_zero (X.presheaf.map iZV.op).hom).symm
  · have hV_bot : V.1 = ⊥ := TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty.mp hV)
    have hsub : Subsingleton Γ(X, V.1) := hV_bot ▸ subsingleton_sections_bot X
    exact Ideal.ext fun x ↦ by
      simp only [Ideal.mem_bot]
      exact ⟨fun _ ↦ @Subsingleton.elim _ hsub x 0, fun hx ↦ hx ▸ Ideal.zero_mem _⟩

private lemma isPullback_fiber_residueField {K : Type u} [Field K] {A : Subalgebra ℤ K}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.ModelOver K A) (t : Spec (.of A)) :
    let _ : t.asIdeal.IsPrime := t.isPrime
    let eRes := Scheme.Spec.residueFieldIso (.of A) t
    IsPullback (M.proj.fiberι t)
      (M.proj.fiberToSpecResidueField t ≫ Spec.map eRes.inv)
      M.proj (Spec.map (CommRingCat.ofHom (algebraMap A t.asIdeal.ResidueField))) := by
  intro _ eRes
  have hpb : IsPullback (M.proj.fiberι t) (M.proj.fiberToSpecResidueField t)
      M.proj ((Spec (.of A)).fromSpecResidueField t) :=
    IsPullback.of_hasPullback M.proj ((Spec (.of A)).fromSpecResidueField t)
  refine hpb.of_iso (Iso.refl (M.proj.fiber t)) (Iso.refl M.model)
    (Scheme.Spec.mapIso eRes.symm.op) (Iso.refl (Spec (.of A)))
    (by simp) (by rw [Iso.refl_hom, Category.id_comp]; rfl) (by simp) ?_
  simp only [Iso.refl_hom, Category.comp_id]
  exact (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of A) t).symm

private lemma mem_nonZeroDivisors_tensor_residueField {A B R_A κ : Type u}
    [CommRing A] [CommRing B] [CommRing R_A] [CommRing κ]
    [Algebra A B] [Algebra A R_A] [Algebra A κ] [Algebra B κ] [IsScalarTower A B κ]
    {f_A : R_A} (hreg_B : ((1 : B) ⊗ₜ[A] f_A) ∈ nonZeroDivisors (B ⊗[A] R_A))
    [Module.Flat B ((B ⊗[A] R_A) ⧸ Ideal.span {(1 : B) ⊗ₜ[A] f_A})] :
    ((1 : κ) ⊗ₜ[A] f_A) ∈ nonZeroDivisors (κ ⊗[A] R_A) := by
  have hnzd_Bκ := AlgebraicGeometry.mem_nonZeroDivisors_fiber_of_flat_quotient κ hreg_B
  let eCancel : (κ ⊗[B] (B ⊗[A] R_A)) ≃+* (κ ⊗[A] R_A) :=
    (Algebra.TensorProduct.cancelBaseChange A B κ κ R_A).toRingEquiv
  have h1 : eCancel ((1 : κ) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] f_A)) = (1 : κ) ⊗ₜ[A] f_A := by
    change (Algebra.TensorProduct.cancelBaseChange A B κ κ R_A)
        ((1 : κ) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] f_A)) = (1 : κ) ⊗ₜ[A] f_A
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  rw [← h1]
  exact mem_nonZeroDivisors_ringEquiv eCancel hnzd_Bκ

private lemma exists_basicOpen_chart_annihilator_aux {K : Type u} [Field K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    (M : X.ModelOver K A) {I : X.IdealSheafData} (hI_bot : I ≠ ⊥)
    {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A) (U : M.model.affineOpens) :
    ∃ a : A, a ≠ 0 ∧ ∀ t : Spec (.of A), t ∈ PrimeSpectrum.basicOpen a →
      (¬ (M.proj.fiberι t ⁻¹ᵁ U.1 : Set (M.fiber t)).Nonempty) ∨
      ∃ (hUt : IsAffineOpen (M.proj.fiberι t ⁻¹ᵁ U.1)) (f_t : Γ(M.fiber t,
        M.proj.fiberι t ⁻¹ᵁ U.1)),
        f_t ∈ (M.fiberIdeal I_A t).ideal ⟨M.proj.fiberι t ⁻¹ᵁ U.1, hUt⟩ ∧
        f_t ∈ nonZeroDivisors Γ(M.fiber t, M.proj.fiberι t ⁻¹ᵁ U.1) := by
  have _ : IsAffineHom M.toModel := isAffineHom_toModel M
  let W_U : X.Opens := M.toModel ⁻¹ᵁ U.1
  have hW_aff : IsAffineOpen W_U := IsAffineHom.isAffine_preimage U.1 U.2
  let W : X.affineOpens := ⟨W_U, hW_aff⟩
  let _ : Algebra A Γ(M.model, U.1) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫
      M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
  have _ : Algebra.FiniteType A Γ(M.model, U.1) :=
    Scheme.Hom.finiteType_ΓSpecIso_inv_comp_appLE M.proj U.2
  obtain ⟨eK, heK⟩ := pullbackAffineOpenTensorEquiv M.isPullback_toModel U
  by_cases hW_ne : (W_U : Set X).Nonempty
  · have hIW_ne : I.ideal W ≠ ⊥ := ideal_ne_bot_of_ne_bot_of_isIntegral hI_bot hW_ne
    have hmap_eq : I.ideal W = Ideal.map (M.toModel.app U.1).hom (I_A.ideal U) := by
      have h1 : I = I_A.comap M.toModel := hmod.symm
      rw [h1, Scheme.IdealSheafData.ideal_comap_of_le I_A M.toModel U W le_rfl,
        Scheme.Hom.appLE_eq_app]
    have hne_zero : ∃ f_A ∈ I_A.ideal U, (M.toModel.app U.1).hom f_A ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply hIW_ne
      rw [hmap_eq, eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, Ideal.mem_bot]
      exact h_all f hf
    obtain ⟨f_A, hfA_mem, hfA_ne⟩ := hne_zero
    have _ : IsDomain Γ(X, W_U) := isDomain_sections_of_isIntegral W_U hW_ne
    have htmul_ne : (1 : K) ⊗ₜ[A] f_A ≠ 0 := by
      intro h0
      apply hfA_ne
      rw [← heK f_A, h0, map_zero]
    have htmul_nzd : ((1 : K) ⊗ₜ[A] f_A) ∈ nonZeroDivisors (K ⊗[A] Γ(M.model, U.1)) := by
      rw [mem_nonZeroDivisors_iff]
      have hreg : ∀ z : K ⊗[A] Γ(M.model, U.1), ((1 : K) ⊗ₜ[A] f_A) * z = 0 → z = 0 := by
        intro z hz
        apply eK.injective
        rw [map_zero]
        have hmul0 : eK ((1 : K) ⊗ₜ[A] f_A) * eK z = 0 := by rw [← map_mul, hz, map_zero]
        have he_ne : eK ((1 : K) ⊗ₜ[A] f_A) ≠ 0 :=
          fun h0 ↦ htmul_ne (eK.injective (h0.trans (map_zero _).symm))
        exact (mul_eq_zero.mp hmul0).resolve_left he_ne
      exact ⟨hreg, fun z hz ↦ hreg z (mul_comm z _ ▸ hz)⟩
    obtain ⟨a, ha_ne, B, _, _, _, _, _, hreg_B, hflat_B⟩ :=
      AlgebraicGeometry.exists_adjoinInv_isSMulRegular_and_flat_quotient A hA htmul_nzd
    refine ⟨a, ha_ne, fun t ht ↦ Or.inr ?_⟩
    have _ : IsAffineHom (M.proj.fiberι t) := isAffineHom_fiberι M t
    have hUt_aff : IsAffineOpen (M.proj.fiberι t ⁻¹ᵁ U.1) :=
      IsAffineHom.isAffine_preimage U.1 U.2
    let _ : t.asIdeal.IsPrime := t.isPrime
    let κ : Type u := t.asIdeal.ResidueField
    have ha_unit : IsUnit (algebraMap A κ a) := by
      refine IsUnit.mk0 (algebraMap A κ a) fun h0 ↦ ?_
      change a ∉ t.asIdeal at ht
      exact ht ((Ideal.ker_algebraMap_residueField t.asIdeal) ▸ RingHom.mem_ker.mpr h0)
    let φ_B : B →+* κ := IsLocalization.Away.lift a ha_unit
    let _ : Algebra B κ := φ_B.toAlgebra
    have _ : IsScalarTower A B κ :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq a ha_unit x).symm
    obtain ⟨et, het⟩ := pullbackAffineOpenTensorEquiv (B := κ) (isPullback_fiber_residueField M t) U
    have hnzd_κ : ((1 : κ) ⊗ₜ[A] f_A) ∈ nonZeroDivisors (κ ⊗[A] Γ(M.model, U.1)) :=
      mem_nonZeroDivisors_tensor_residueField hreg_B
    let f_t : Γ(M.fiber t, M.proj.fiberι t ⁻¹ᵁ U.1) := ((M.proj.fiberι t).app U.1).hom f_A
    have hf_t_nzd : f_t ∈ nonZeroDivisors Γ(M.fiber t, M.proj.fiberι t ⁻¹ᵁ U.1) := by
      change ((M.proj.fiberι t).app U.1).hom f_A ∈ _
      rw [← het f_A]
      exact mem_nonZeroDivisors_ringEquiv et hnzd_κ
    have hf_t_mem : f_t ∈ (M.fiberIdeal I_A t).ideal ⟨M.proj.fiberι t ⁻¹ᵁ U.1, hUt_aff⟩ := by
      rw [Scheme.ModelOver.fiberIdeal_def,
        Scheme.IdealSheafData.ideal_comap_of_le I_A (M.proj.fiberι t) U _ le_rfl,
        Scheme.Hom.appLE_eq_app]
      exact Ideal.mem_map_of_mem _ hfA_mem
    exact ⟨hUt_aff, f_t, hf_t_mem, hf_t_nzd⟩
  · have hW_bot : W_U = ⊥ := TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty.mp hW_ne)
    have hsub : Subsingleton Γ(X, W_U) := hW_bot ▸ subsingleton_sections_bot X
    have h10 : ((1 : K) ⊗ₜ[A] (1 : Γ(M.model, U.1))) = 0 := by
      apply eK.injective
      exact @Subsingleton.elim _ hsub _ _
    obtain ⟨a, ha_ne, ha_kill⟩ :=
      AlgebraicGeometry.exists_smul_eq_zero_of_tmul_eq_zero A h10
    refine ⟨a, ha_ne, fun t ht ↦ Or.inl ?_⟩
    let _ : t.asIdeal.IsPrime := t.isPrime
    let κ : Type u := t.asIdeal.ResidueField
    have ha_unit : IsUnit (algebraMap A κ a) := by
      refine IsUnit.mk0 (algebraMap A κ a) fun h0 ↦ ?_
      change a ∉ t.asIdeal at ht
      exact ht ((Ideal.ker_algebraMap_residueField t.asIdeal) ▸ RingHom.mem_ker.mpr h0)
    obtain ⟨et, _⟩ := pullbackAffineOpenTensorEquiv (B := κ) (isPullback_fiber_residueField M t) U
    have hκ_zero : (1 : κ ⊗[A] Γ(M.model, U.1)) = 0 := by
      obtain ⟨u, hu⟩ := ha_unit
      calc (1 : κ ⊗[A] Γ(M.model, U.1))
          = (1 : κ) ⊗ₜ[A] (1 : Γ(M.model, U.1)) := rfl
        _ = (↑u⁻¹ * algebraMap A κ a) ⊗ₜ[A] (1 : Γ(M.model, U.1)) := by rw [← hu, Units.inv_mul]
        _ = ((↑u⁻¹ : κ) • algebraMap A κ a) ⊗ₜ[A] (1 : Γ(M.model, U.1)) := by rfl
        _ = (↑u⁻¹ : κ) • (algebraMap A κ a ⊗ₜ[A] (1 : Γ(M.model, U.1))) := by
            rw [TensorProduct.smul_tmul']
        _ = (↑u⁻¹ : κ) • ((1 : κ) ⊗ₜ[A] (a • (1 : Γ(M.model, U.1)))) := by
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
        _ = 0 := by rw [ha_kill, TensorProduct.tmul_zero, smul_zero]
    have hsub_t : Subsingleton Γ(M.fiber t, M.proj.fiberι t ⁻¹ᵁ U.1) :=
      subsingleton_of_zero_eq_one (by rw [← map_zero et, ← map_one et, hκ_zero])
    rw [Set.not_nonempty_iff_eq_empty]
    exact isEmpty_opens_of_subsingleton _ hsub_t

/-- If `I_A` models a nonzero ideal sheaf `I ≠ ⊥` on an integral model `M : X.ModelOver K A`,
then on a nonempty basic open `PrimeSpectrum.basicOpen a ⊆ Spec A`, every closed-fiber ideal
`(M.fiberIdeal I_A t).ideal U` has zero annihilator on every affine open `U` of `M.fiber t`. -/
theorem exists_basicOpen_fiberIdeal_annihilator_bot (K : Type u) [Field K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    (M : X.ModelOver K A) {I : X.IdealSheafData} (hI_bot : I ≠ ⊥)
    {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A) :
    ∃ a : A, a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        ∀ U : (M.fiber t).affineOpens,
          (((M.fiberIdeal I_A t).ideal U : Submodule Γ(M.fiber t, U.1) Γ(M.fiber t, U.1)
            ).annihilator = ⊥) := by
  classical
  obtain ⟨𝒰, h𝒰_top⟩ := model_affineOpen_finite_cover M
  have hchart : ∀ U ∈ 𝒰, ∃ a_U : A, a_U ≠ 0 ∧
      ∀ t : Spec (.of A), t ∈ PrimeSpectrum.basicOpen a_U →
        (¬ (M.proj.fiberι t ⁻¹ᵁ U.1 : Set (M.fiber t)).Nonempty) ∨
        ∃ (hUt : IsAffineOpen (M.proj.fiberι t ⁻¹ᵁ U.1))
          (f_t : Γ(M.fiber t, M.proj.fiberι t ⁻¹ᵁ U.1)),
          f_t ∈ (M.fiberIdeal I_A t).ideal ⟨M.proj.fiberι t ⁻¹ᵁ U.1, hUt⟩ ∧
          f_t ∈ nonZeroDivisors Γ(M.fiber t, M.proj.fiberι t ⁻¹ᵁ U.1) :=
    fun U _ ↦ exists_basicOpen_chart_annihilator_aux hA M hI_bot hmod U
  choose a_chart ha_ne ha_prop using hchart
  let a : A := 𝒰.attach.prod fun U ↦ a_chart U.1 U.2
  have ha_prod_ne : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun U _ ↦ ha_ne U.1 U.2
  refine ⟨a, ha_prod_ne, fun t _ hta V ↦ ?_⟩
  rw [eq_bot_iff]
  intro r hr
  rw [Submodule.mem_bot]
  rw [Submodule.mem_annihilator] at hr
  refine TopCat.Presheaf.IsSheaf.section_ext (M.fiber t).sheaf.2 fun x hxV ↦ ?_
  have hx_top : (M.proj.fiberι t) x ∈ (⊤ : M.model.Opens) := trivial
  rw [← h𝒰_top, TopologicalSpace.Opens.mem_iSup] at hx_top
  obtain ⟨U, hxU⟩ := hx_top
  rw [TopologicalSpace.Opens.mem_iSup] at hxU
  obtain ⟨hU_mem, hxU_in⟩ := hxU
  have hta_U : t ∈ PrimeSpectrum.basicOpen (a_chart U hU_mem) := by
    change a ∉ t.asIdeal at hta
    change a_chart U hU_mem ∉ t.asIdeal
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun W : {W // W ∈ 𝒰} ↦ a_chart W.1 W.2)
      (Finset.mem_attach 𝒰 ⟨U, hU_mem⟩)
    have ha_eq : a = a_chart U hU_mem * q := hq
    exact fun hmem ↦ hta (ha_eq ▸ t.asIdeal.mul_mem_right q hmem)
  have hxUt : x ∈ M.proj.fiberι t ⁻¹ᵁ U.1 := hxU_in
  obtain ⟨hUt, f_t, hft_mem, hft_nzd⟩ :=
    (ha_prop U hU_mem t hta_U).resolve_left (fun hne ↦ hne ⟨x, hxUt⟩)
  let U_t : (M.fiber t).affineOpens := ⟨M.proj.fiberι t ⁻¹ᵁ U.1, hUt⟩
  obtain ⟨h, hZ_le, hxZ⟩ :=
    hUt.exists_basicOpen_le (V := V.1 ⊓ U_t.1) ⟨x, hxV, hxUt⟩ hxUt
  let Z : (M.fiber t).Opens := (M.fiber t).basicOpen h
  let Z_aff : (M.fiber t).affineOpens := (M.fiber t).affineBasicOpen (U := U_t) h
  have hZV : Z_aff ≤ V := hZ_le.trans inf_le_left
  have hZUt : Z_aff ≤ U_t := hZ_le.trans inf_le_right
  have hZV' : Z ≤ V.1 := hZV
  have hZUt' : Z ≤ U_t.1 := hZUt
  let resZV := ((M.fiber t).presheaf.map (homOfLE hZV').op).hom
  let resZUt := ((M.fiber t).presheaf.map (homOfLE hZUt').op).hom
  have hft_Z : resZUt f_t ∈ (M.fiberIdeal I_A t).ideal Z_aff := by
    have hle := (M.fiberIdeal I_A t).ideal_le_comap_ideal hZUt
    exact hle hft_mem
  have hrZ_kill : resZV r * resZUt f_t = 0 := by
    have hmapZ : (M.fiberIdeal I_A t).ideal Z_aff =
        Ideal.map resZV ((M.fiberIdeal I_A t).ideal V) :=
      ((M.fiberIdeal I_A t).map_ideal hZV).symm
    rw [hmapZ] at hft_Z
    refine Submodule.span_induction (p := fun y _ ↦ resZV r * y = 0) ?_ (mul_zero _)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add, ha, hb, add_zero])
      (fun c _ _ ha ↦ by rw [smul_eq_mul, mul_left_comm, ha, mul_zero]) hft_Z
    rintro _ ⟨s, hs, rfl⟩
    have hrs : r * s = 0 := by simpa [smul_eq_mul] using hr s hs
    rw [← map_mul, hrs, map_zero]
  have _ : IsLocalization.Away h Γ(M.fiber t, Z) := hUt.isLocalization_basicOpen h
  have hresZUt_eq : resZUt = algebraMap Γ(M.fiber t, U_t.1) Γ(M.fiber t, Z) := rfl
  have hft_Z_nzd : resZUt f_t ∈ nonZeroDivisors Γ(M.fiber t, Z) := by
    rw [hresZUt_eq]
    exact mem_nonZeroDivisors_away h hft_nzd
  have hrZ_zero : resZV r = 0 := (mem_nonZeroDivisors_iff.mp hft_Z_nzd).2 (resZV r) hrZ_kill
  exact ⟨Z, hZV, hxZ, hrZ_zero.trans (map_zero _).symm⟩

private lemma one_tmul_one_ne_zero_tensor_residueField {A K A_t κ Q : Type u}
    [CommRing A] [Field K] [CommRing A_t] [Field κ] [CommRing Q]
    [Algebra A K] [Algebra A A_t] [Algebra A κ] [Algebra A Q]
    [Algebra A_t K] [IsScalarTower A A_t K] [Algebra A_t κ] [IsScalarTower A A_t κ]
    (hKQ : (1 : K ⊗[A] Q) ≠ 0) (hfree : Module.Free A_t (A_t ⊗[A] Q)) :
    ((1 : κ) ⊗ₜ[A] (1 : Q)) ≠ 0 := by
  let eAtK : (K ⊗[A_t] (A_t ⊗[A] Q)) ≃ₐ[K] (K ⊗[A] Q) :=
    Algebra.TensorProduct.cancelBaseChange A A_t K K Q
  have h1K : (1 : K ⊗[A_t] (A_t ⊗[A] Q)) ≠ 0 := fun h0 ↦
    hKQ (by rw [← map_one eAtK, h0, map_zero])
  have hAtQ_nontriv : Nontrivial (A_t ⊗[A] Q) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h10 : (1 : K ⊗[A_t] (A_t ⊗[A] Q)) = 0 := by
      change (1 : K) ⊗ₜ[A_t] (1 : A_t ⊗[A] Q) = 0
      rw [@Subsingleton.elim _ hsub 1 0, TensorProduct.tmul_zero]
    exact h1K h10
  let b := Module.Free.chooseBasis A_t (A_t ⊗[A] Q)
  obtain ⟨i₀⟩ := b.index_nonempty
  let bκ : Module.Basis _ κ (κ ⊗[A_t] (A_t ⊗[A] Q)) := b.baseChange κ
  have h1_bκ : (1 : κ ⊗[A_t] (A_t ⊗[A] Q)) ≠ 0 := fun h0 ↦ by
    have hsub : Subsingleton (κ ⊗[A_t] (A_t ⊗[A] Q)) := subsingleton_of_zero_eq_one h0.symm
    have h1 : bκ.repr (bκ i₀) i₀ = (1 : κ) := by simp
    rw [@Subsingleton.elim _ hsub (bκ i₀) 0, LinearEquiv.map_zero, Finsupp.zero_apply] at h1
    exact one_ne_zero h1.symm
  let eAtκ : (κ ⊗[A_t] (A_t ⊗[A] Q)) ≃ₐ[κ] (κ ⊗[A] Q) :=
    Algebra.TensorProduct.cancelBaseChange A A_t κ κ Q
  intro h0
  change (1 : κ ⊗[A] Q) = 0 at h0
  exact h1_bκ (eAtκ.injective (by rw [map_one, map_zero, h0]))

private lemma exists_basicOpen_quotient_tensor_ne_zero {A K R_A : Type u}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] [Algebra A K]
    (hAK_inj : Function.Injective (algebraMap A K))
    [CommRing R_A] [Algebra A R_A] [Algebra.FiniteType A R_A]
    (L_A : Ideal R_A) (hKQ : (1 : K ⊗[A] (R_A ⧸ L_A)) ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ t : Spec (.of A), t ∈ PrimeSpectrum.basicOpen a →
      let _ : t.asIdeal.IsPrime := t.isPrime
      ((1 : t.asIdeal.ResidueField) ⊗ₜ[A] (1 : R_A ⧸ L_A)) ≠ 0 := by
  let Q := R_A ⧸ L_A
  let _ : Module.Finite R_A Q :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R_A L_A).toLinearMap
      Ideal.Quotient.mk_surjective
  have hbot : (⊥ : Ideal A) ∈ minimalPrimes A :=
    ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ ↦ bot_le⟩
  have hnhds := Module.freeLocus_mem_nhds_of_mem_minimalPrimes (A := A) (B := R_A) Q hbot
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff] at hnhds
  obtain ⟨_, ⟨a, rfl⟩, ha_bot, ha_sub⟩ := hnhds
  have ha_ne : a ≠ 0 := by
    have ha_bot' : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a :=
      ha_bot
    rw [PrimeSpectrum.mem_basicOpen] at ha_bot'
    exact fun h0 ↦ ha_bot' (h0 ▸ Submodule.zero_mem _)
  refine ⟨a, ha_ne, fun t hta ↦ ?_⟩
  let _ : t.asIdeal.IsPrime := t.isPrime
  let A_t := Localization.AtPrime t.asIdeal
  have ht_free : t ∈ Module.freeLocus A Q := ha_sub hta
  have hAt_free : Module.Free A_t (A_t ⊗[A] Q) :=
    (Module.mem_freeLocus_iff_tensor t A_t).mp ht_free
  have hAtK_unit : ∀ y : t.asIdeal.primeCompl, IsUnit (algebraMap A K y) := fun y ↦ by
    refine IsUnit.mk0 _ fun h0 ↦ y.2 ?_
    have hy0 : (y : A) = 0 := hAK_inj (h0.trans (map_zero _).symm)
    exact hy0 ▸ t.asIdeal.zero_mem
  let φ_At_K : A_t →+* K := IsLocalization.lift (M := t.asIdeal.primeCompl) hAtK_unit
  let _ : Algebra A_t K := φ_At_K.toAlgebra
  have _ : IsScalarTower A A_t K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq hAtK_unit x).symm
  exact one_tmul_one_ne_zero_tensor_residueField (A := A) (K := K) (A_t := A_t)
    (κ := t.asIdeal.ResidueField) (Q := Q) hKQ hAt_free

/-- If `J ≠ ⊤` is a proper quasi-coherent ideal sheaf on `X`, then its canonical reduction
`M.genericReduction J t` remains proper (`≠ ⊤`) for all closed points `t` in a nonempty basic
open `PrimeSpectrum.basicOpen a ⊆ Spec A`. -/
theorem exists_basicOpen_genericReduction_ne_top (K : Type u) [Field K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (M : X.ModelOver K A) {J : X.IdealSheafData} (hJ_top : J ≠ ⊤) :
    ∃ a : A, a ≠ 0 ∧ ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
      t ∈ PrimeSpectrum.basicOpen a →
        M.genericReduction J t ≠ ⊤ := by
  classical
  have _ : IsAffineHom M.toModel := isAffineHom_toModel M
  have hex_U : ∃ U : M.model.affineOpens,
      J.ideal ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩ ≠ ⊤ := by
    by_contra h_all
    push Not at h_all
    apply hJ_top
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun U : M.model.affineOpens ↦
        ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩) ?_ fun U ↦ ?_
    · change (⨆ U : M.model.affineOpens, M.toModel ⁻¹ᵁ U.1) = ⊤
      rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
    · rw [h_all U, Scheme.IdealSheafData.ideal_top, Pi.top_apply]
  obtain ⟨U, hJU_ne_top⟩ := hex_U
  let W_U : X.Opens := M.toModel ⁻¹ᵁ U.1
  have hW_aff : IsAffineOpen W_U := IsAffineHom.isAffine_preimage U.1 U.2
  let W : X.affineOpens := ⟨W_U, hW_aff⟩
  let _ : Algebra A Γ(M.model, U.1) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫
      M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
  have _ : Algebra.FiniteType A Γ(M.model, U.1) :=
    Scheme.Hom.finiteType_ΓSpecIso_inv_comp_appLE M.proj U.2
  have _ : IsNoetherianRing A := AlgebraicGeometry.isNoetherianRing_of_fg hA
  let J_A : M.model.IdealSheafData := J.map M.toModel
  let L_A : Ideal Γ(M.model, U.1) := J_A.ideal U
  have hLA_eq : L_A = Ideal.comap (M.toModel.app U.1).hom (J.ideal W) := by
    have _ : QuasiCompact M.toModel := inferInstance
    exact J.ideal_map M.toModel U hW_aff
  let Q := Γ(M.model, U.1) ⧸ L_A
  obtain ⟨eK, heK⟩ := pullbackAffineOpenTensorEquiv M.isPullback_toModel U
  have hKQ_ne : (1 : K ⊗[A] Q) ≠ 0 := by
    let S := Γ(X, W_U) ⧸ J.ideal W
    have _ : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr hJU_ne_top
    let ψ_K : K →+* S :=
      (Ideal.Quotient.mk (J.ideal W)).comp
        (eK.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom)
    let _ : Algebra A S := (ψ_K.comp (algebraMap A K)).toAlgebra
    let ψ_K_alg : K →ₐ[A] S := { ψ_K with commutes' := fun _ ↦ rfl }
    let φ_Q : Q →+* S :=
      Ideal.Quotient.lift L_A ((Ideal.Quotient.mk (J.ideal W)).comp (M.toModel.app U.1).hom)
        fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by rwa [hLA_eq, Ideal.mem_comap] at hr)
    let φ_Q_alg : Q →ₐ[A] S :=
      { φ_Q with
        commutes' := fun x ↦ by
          change Ideal.Quotient.mk (J.ideal W) ((M.toModel.app U.1).hom (algebraMap A _ x)) =
            Ideal.Quotient.mk (J.ideal W) (eK ((algebraMap A K x) ⊗ₜ[A] 1))
          rw [← heK (algebraMap A Γ(M.model, U.1) x), Algebra.algebraMap_eq_smul_one,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one] }
    let liftHom : (K ⊗[A] Q) →+* S :=
      (Algebra.TensorProduct.lift ψ_K_alg φ_Q_alg fun _ _ ↦ Commute.all _ _).toRingHom
    intro h0
    exact one_ne_zero (α := S) (by rw [← map_one liftHom, h0, map_zero])
  obtain ⟨a, ha_ne, ha_tmul⟩ := exists_basicOpen_quotient_tensor_ne_zero
    (fun _ _ h ↦ Subtype.ext h) L_A hKQ_ne
  refine ⟨a, ha_ne, fun t _ hta htop ↦ ?_⟩
  let _ : t.asIdeal.IsPrime := t.isPrime
  let κ : Type u := t.asIdeal.ResidueField
  have _ : IsAffineHom (M.proj.fiberι t) := isAffineHom_fiberι M t
  have hUt_aff : IsAffineOpen (M.proj.fiberι t ⁻¹ᵁ U.1) :=
    IsAffineHom.isAffine_preimage U.1 U.2
  let U_t : (M.fiber t).affineOpens := ⟨M.proj.fiberι t ⁻¹ᵁ U.1, hUt_aff⟩
  obtain ⟨et, het⟩ := pullbackAffineOpenTensorEquiv (B := κ) (isPullback_fiber_residueField M t) U
  have hmap_top : Ideal.map ((M.proj.fiberι t).app U.1).hom L_A = ⊤ := by
    have h1 : (M.genericReduction J t).ideal U_t = ⊤ := by
      rw [htop, Scheme.IdealSheafData.ideal_top, Pi.top_apply]
    rwa [Scheme.ModelOver.genericReduction_def,
      Scheme.IdealSheafData.ideal_comap_of_le J_A (M.proj.fiberι t) U U_t le_rfl,
      Scheme.Hom.appLE_eq_app] at h1
  let π : Γ(M.fiber t, U_t.1) →+* (κ ⊗[A] Q) :=
    (Algebra.TensorProduct.map (AlgHom.id A κ) (Ideal.Quotient.mkₐ A L_A)).toRingHom.comp
      et.symm.toRingHom
  have hle_ker : Ideal.map ((M.proj.fiberι t).app U.1).hom L_A ≤ RingHom.ker π := by
    rw [Ideal.map_le_iff_le_comap]
    intro l hl
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (Algebra.TensorProduct.map (AlgHom.id A κ) (Ideal.Quotient.mkₐ A L_A))
      (et.symm (((M.proj.fiberι t).app U.1).hom l)) = 0
    rw [← het l, et.symm_apply_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hl, TensorProduct.tmul_zero]
  rw [hmap_top, top_le_iff] at hle_ker
  have hmem : (1 : Γ(M.fiber t, U_t.1)) ∈ RingHom.ker π := hle_ker ▸ Submodule.mem_top
  have hπ1 : π 1 = ((1 : κ) ⊗ₜ[A] (1 : Q)) := by
    change (Algebra.TensorProduct.map (AlgHom.id A κ) (Ideal.Quotient.mkₐ A L_A)) (et.symm 1) = _
    rw [← map_one et, et.symm_apply_apply]
    change (Algebra.TensorProduct.map (AlgHom.id A κ) (Ideal.Quotient.mkₐ A L_A))
      ((1 : κ) ⊗ₜ[A] (1 : Γ(M.model, U.1))) = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  exact ha_tmul t hta (hπ1.symm.trans (RingHom.mem_ker.mp hmem))

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities
