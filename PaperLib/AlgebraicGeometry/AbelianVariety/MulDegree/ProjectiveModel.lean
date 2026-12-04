module

public import PaperLib.AlgebraicGeometry.Normalization.Absolute
public import PaperLib.AlgebraicGeometry.Normalization.Nagata
public import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver

import PaperLib.AlgebraicGeometry.Compactification.Existence
import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
import PaperLib.AlgebraicGeometry.Picard.Ample
import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.VeryAmple
import PaperLib.AlgebraicGeometry.ProjectiveSpace.Segre
import TauCeti.AlgebraicGeometry.Compactification.Closure
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# Centered Normal Projective Models of Abelian Varieties (Chow's Lemma)

This module constructs a normal projective birational model centered at the origin for every
abelian variety `A` over an algebraically closed field `K`:

* `isProjectiveOver_normalization`: the normalization of an integral projective `K`-scheme is
  projective over `K`.
* `exists_normal_projective_model_centered`: there exists a projective, integral, normal, locally
  Noetherian `K`-scheme `X` with a `K`-morphism `φ : X ⟶ A.toScheme`, a `K`-rational point
  `x₀ : Spec K ⟶ X` lying over `A.zeroSection`, and an open neighbourhood `W ∋ A.zeroPoint` over
  which `φ ∣_ W` is an isomorphism. In particular, `x₀` lies in `X.regularLocus`, and
  `topologicalKrullDim X = Module.finrank K A.TangentSpace`.
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open scoped TauCeti.AlgebraicGeometry MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

section Helpers

/-- Any affine scheme of finite type over a field `K` admits a quasi-compact open immersion over
`Spec K` into a scheme projective over `K`. -/
private theorem exists_projective_openImmersion_of_isAffine {K : Type u} [Field K]
    {U : Scheme.{u}} [IsAffine U] (f : U ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    ∃ (P : Scheme.{u}) (_ : P.Over (Spec (.of K))) (j : U ⟶ P),
      P.IsProjectiveOver K ∧ IsOpenImmersion j ∧ QuasiCompact j ∧
        j ≫ (P ↘ Spec (.of K)) = f := by
  have hf_ft : f.appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance
  let rK : CommRingCat.of K ⟶ Γ(U, ⊤) := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop
  have hrK_ft : rK.hom.FiniteType := by
    have he : ((Scheme.ΓSpecIso (.of K)).inv).hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        ((Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.surjective)
    exact hf_ft.comp he
  let _ : Algebra K Γ(U, ⊤) := rK.hom.toAlgebra
  have hAlgFT : Algebra.FiniteType K Γ(U, ⊤) := RingHom.finiteType_algebraMap.mp hrK_ft
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hAlgFT
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  let J := RingHom.ker π
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) :=
    MvPolynomial.gradedAlgebra
  let C := TauCeti.DenseCompactification.projectiveClosure J
  let P : Scheme.{u} := Proj ((J.homogenization 0).quotientGrading)
  let j : U ⟶ P := U.isoSpec.hom ≫ Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ C.obj.j
  refine ⟨P, inferInstance, j, inferInstance, inferInstance, inferInstance, ?_⟩
  have hC : C.obj.j ≫ (P ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K ⧸ J))) := by
    rw [← TauCeti.DenseCompactification.projectiveClosure_p J]
    exact C.obj.obj.ι_π
  have he_alg : CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K ⧸ J)) ≫
      e.toRingEquiv.toCommRingCatIso.hom = rK := by
    ext1
    exact e.toAlgHom.comp_algebraMap
  dsimp only [j]
  rw [Category.assoc, Category.assoc, hC, ← Spec.map_comp, he_alg]
  dsimp only [rK]
  rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- Finite fiber product of a nonempty family of projective `K`-schemes is projective over `K`. -/
private theorem exists_projective_finProd {K : Type u} [Field K] :
    ∀ {m : ℕ} (P : Fin (m + 1) → Scheme.{u}) [∀ i, (P i).Over (Spec (.of K))]
      [∀ i, (P i).IsProjectiveOver K],
      ∃ (Q : Scheme.{u}) (_ : Q.Over (Spec (.of K))) (π : ∀ i : Fin (m + 1), Q ⟶ P i),
        Q.IsProjectiveOver K ∧ (∀ i, (π i).IsOver (Spec (.of K))) ∧
        (∀ (W : Scheme.{u}) [W.Over (Spec (.of K))] (f : ∀ i : Fin (m + 1), W ⟶ P i),
            (∀ i, (f i).IsOver (Spec (.of K))) →
          ∃ h : W ⟶ Q, h.IsOver (Spec (.of K)) ∧ ∀ i, h ≫ π i = f i)
  | 0, P, _, _ => by
    refine ⟨P 0, inferInstance, fun i ↦ eqToHom (by rw [Fin.eq_zero i]), inferInstance,
      fun i ↦ ?_, fun W _ f hf ↦ ?_⟩
    · obtain rfl : i = 0 := Fin.eq_zero i; exact ⟨by simp⟩
    · refine ⟨f 0, hf 0, fun i ↦ ?_⟩
      obtain rfl : i = 0 := Fin.eq_zero i; simp
  | m + 1, P, _, _ => by
    obtain ⟨Q', hQ'Over, π', hQ'Proj, hπ'Over, hQ'Univ⟩ :=
      exists_projective_finProd (K := K) (fun i : Fin (m + 1) ↦ P i.castSucc)
    let _ := hQ'Over
    have _ := hQ'Proj
    let Q : Scheme.{u} :=
      pullback (Q' ↘ Spec (.of K)) (P (Fin.last (m + 1)) ↘ Spec (.of K))
    let π : ∀ i : Fin (m + 2), Q ⟶ P i :=
      Fin.lastCases (pullback.snd _ _) (fun i ↦ pullback.fst _ _ ≫ π' i)
    refine ⟨Q, inferInstance, π, Scheme.instIsProjectiveOverPullback K, fun i ↦ ?_,
      fun W _ f hf ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [π, Fin.lastCases_last]; exact ⟨rfl⟩
      · simp only [π, Fin.lastCases_castSucc]
        refine ⟨?_⟩
        rw [Category.assoc, (hπ'Over j).comp_over]
        exact pullback.condition
    · obtain ⟨h', hh'Over, hh'Fac⟩ :=
        hQ'Univ W (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)
      let h : W ⟶ Q := pullback.lift h' (f (Fin.last (m + 1)))
        (by rw [hh'Over.comp_over, (hf (Fin.last (m + 1))).comp_over])
      refine ⟨h, ⟨by
        change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ (P (Fin.last (m + 1)) ↘ Spec (.of K)) = _
        rw [pullback.lift_snd_assoc, (hf (Fin.last (m + 1))).comp_over]⟩, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [π, h]
      · simp [π, h, hh'Fac j]

/-- Membership in a finite infimum of opens equals membership in each open. -/
private lemma mem_iInf_opens_of_finite {X : Type*} [TopologicalSpace X] {J : Type*} [Finite J]
    (U : J → Opens X) {x : X} : x ∈ (⨅ i, U i : Opens X) ↔ ∀ i, x ∈ U i := by
  refine ⟨fun hx i ↦ iInf_le U i hx, fun hx ↦ ?_⟩
  have hle : (⟨⋂ i, (U i : Set X), isOpen_iInter_of_finite fun i ↦ (U i).isOpen⟩ : Opens X) ≤
      ⨅ i, U i := le_iInf fun i y hy ↦ Set.mem_iInter.mp hy i
  exact hle (Set.mem_iInter.mpr hx)

/-- Finite intersection of nonempty open sets in an irreducible space is nonempty. -/
private lemma iInf_opens_nonempty_of_irreducible {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] :
    ∀ {m : ℕ} (U : Fin (m + 1) → Opens X), (∀ i, (U i : Set X).Nonempty) →
      ((⨅ i, U i : Opens X) : Set X).Nonempty
  | 0, U, hU => by
    simpa [Fin.univ_succ] using hU 0
  | m + 1, U, hU => by
    have h1 : ((⨅ i : Fin (m + 1), U i.castSucc : Opens X) : Set X).Nonempty :=
      iInf_opens_nonempty_of_irreducible (fun i ↦ U i.castSucc) (fun i ↦ hU i.castSucc)
    have h2 : (U (Fin.last (m + 1)) : Set X).Nonempty := hU (Fin.last (m + 1))
    obtain ⟨x, -, hx1, hx2⟩ :=
      (IrreducibleSpace.isIrreducible_univ (X := X)).isPreirreducible _ _
        (⨅ i : Fin (m + 1), U i.castSucc).isOpen (U (Fin.last (m + 1))).isOpen
        (by simpa using h1) (by simpa using h2)
    refine ⟨x, (mem_iInf_opens_of_finite U).mpr ?_⟩
    exact Fin.lastCases hx2 (fun j ↦ (mem_iInf_opens_of_finite _).mp hx1 j)

/-- Every abelian variety over an algebraically closed field admits a finite affine open cover
whose opens all contain `A.zeroPoint`. -/
private theorem exists_affine_cover_mem_zeroPoint {K : Type u} [Field K] [IsAlgClosed K]
    (A : AbelianVariety K) :
    ∃ (m : ℕ) (U : Fin (m + 1) → A.toScheme.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i = ⊤) ∧ A.zeroPoint ∈ ⨅ i, U i := by
  have _ : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  obtain ⟨Us, hUs_aff, hUs_fin, hUs_cov⟩ :=
    A.toScheme.isBasis_affineOpens.exists_finite_of_isCompact (U := ⊤) isCompact_univ
  let UsNe : Set A.toScheme.Opens := { V ∈ Us | (V : Set A.toScheme).Nonempty }
  have hUsNe_fin : UsNe.Finite := hUs_fin.subset fun _ h ↦ h.1
  have hUsNe_cov : sSup UsNe = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨V, hVUs, hxV⟩ := Opens.mem_sSup.mp (hUs_cov ▸ Opens.mem_top x)
    exact Opens.mem_sSup.mpr ⟨V, ⟨hVUs, ⟨x, hxV⟩⟩, hxV⟩
  have hUsNe_ne : UsNe.Nonempty := by
    obtain ⟨V, hV, -⟩ := Opens.mem_sSup.mp (hUsNe_cov.symm ▸ Opens.mem_top A.zeroPoint)
    exact ⟨V, hV⟩
  let e : Fin hUsNe_fin.toFinset.card ≃ hUsNe_fin.toFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  have hcard : 0 < hUsNe_fin.toFinset.card :=
    Finset.card_pos.mpr (hUsNe_fin.toFinset_nonempty.mpr hUsNe_ne)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  let V : Fin (m + 1) → A.toScheme.Opens := fun i ↦ (e (i.cast hm.symm)).1
  have hV_aff : ∀ i, IsAffineOpen (V i) := fun i ↦
    hUs_aff (hUsNe_fin.mem_toFinset.mp (e (i.cast hm.symm)).2).1
  have hV_ne : ∀ i, (V i : Set A.toScheme).Nonempty := fun i ↦
    (hUsNe_fin.mem_toFinset.mp (e (i.cast hm.symm)).2).2
  have hV_cov : ⨆ i, V i = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨W, hW, hxW⟩ := Opens.mem_sSup.mp (hUsNe_cov.symm ▸ Opens.mem_top x)
    let j : Fin hUsNe_fin.toFinset.card := e.symm ⟨W, hUsNe_fin.mem_toFinset.mpr hW⟩
    refine Opens.mem_iSup.mpr ⟨j.cast hm, ?_⟩
    simpa [V, j] using hxW
  let W₀ : A.toScheme.Opens := ⨅ i, V i
  have hW₀_ne : (W₀ : Set A.toScheme).Nonempty := iInf_opens_nonempty_of_irreducible V hV_ne
  obtain ⟨a_sch, ha_w, ha_mem⟩ :=
    W₀.isOpen.isLocallyClosed.exists_rationalPoint_mem A.toOver.hom hW₀_ne
  let a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver :=
    Over.homMk a_sch (by simpa only [Over.tensorUnit_hom] using ha_w)
  let τ : A.toScheme ⟶ A.toScheme := (TauCeti.rightTranslation a).hom.left
  have _ : IsIso τ := ((Over.forget (Spec (.of K))).mapIso (TauCeti.rightTranslation a)).isIso_hom
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  have hτ_zero : τ A.zeroPoint = a_sch pt := by
    have hcomp : A.zeroSection ≫ τ = a_sch := by
      have h0 : η[A.toOver] ≫ (TauCeti.rightTranslation a).hom = a := by
        rw [TauCeti.comp_rightTranslation_hom, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
        have h1 : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) = η[A.toOver] := by
          change toUnit (𝟙_ (Over (Spec (.of K)))) ≫ η[A.toOver] = η[A.toOver]
          rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
        rw [← h1, one_mul]
      exact congrArg CommaMorphism.left h0
    have h0pt : A.zeroPoint = A.zeroSection pt := A.zeroPoint_def
    rw [h0pt, ← Scheme.Hom.comp_apply, hcomp]
  refine ⟨m, fun i ↦ τ ⁻¹ᵁ (V i), fun i ↦ (hV_aff i).preimage τ, ?_, ?_⟩
  · rw [← Scheme.Hom.preimage_iSup, hV_cov, Scheme.Hom.preimage_top]
  · refine (mem_iInf_opens_of_finite _).mpr fun i ↦ ?_
    change τ A.zeroPoint ∈ V i
    rw [hτ_zero]
    exact (mem_iInf_opens_of_finite V).mp ha_mem i

/-- Factor a morphism `f : Z ⟶ X` landing inside an open subscheme `U : X.Opens` through `U.ι`. -/
private noncomputable def liftOpen {Z X : Scheme.{u}} (f : Z ⟶ X) (U : X.Opens)
    (hf : Set.range f ⊆ (U : Set X)) : Z ⟶ (U : Scheme.{u}) :=
  IsOpenImmersion.lift U.ι f (by simpa [Scheme.Opens.range_ι] using hf)

@[reassoc (attr := simp)]
private lemma liftOpen_ι {Z X : Scheme.{u}} (f : Z ⟶ X) (U : X.Opens)
    (hf : Set.range f ⊆ (U : Set X)) :
    liftOpen f U hf ≫ U.ι = f :=
  IsOpenImmersion.lift_fac U.ι f _

/-- If `f : Z ⟶ X` is dominant and lands in an open `U`, the factored map `Z ⟶ U` is dominant. -/
private lemma isDominant_liftOpen {Z X : Scheme.{u}} (f : Z ⟶ X) [IsDominant f] (U : X.Opens)
    (hf : Set.range f ⊆ (U : Set X)) : IsDominant (liftOpen f U hf) := by
  refine ⟨?_⟩
  change Dense _
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro u
  rw [mem_closure_iff]
  intro o ho huo
  have ho_img : IsOpen (U.ι '' o) :=
    U.ι.isOpenEmbedding.isOpenMap o ho
  have hne : ((U.ι '' o) ∩ Set.range f).Nonempty :=
    (inferInstance : IsDominant f).denseRange.inter_open_nonempty _ ho_img ⟨U.ι u, u, huo, rfl⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, ⟨z, hz⟩⟩ := hne
  have hzv : liftOpen f U hf z = v := by
    apply U.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, liftOpen_ι, hz]
  exact ⟨v, hv, z, hzv⟩

/-- Restriction of a composite morphism factors through the composite of restrictions. -/
private lemma morphismRestrict_comp_eq {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (W : Z.Opens) :
    (f ≫ g) ∣_ W =
      (X.isoOfEq (Scheme.Hom.comp_preimage f g W)).hom ≫
        (f ∣_ (g ⁻¹ᵁ W)) ≫ (g ∣_ W) := by
  rw [← cancel_mono W.ι, morphismRestrict_ι, Category.assoc, Category.assoc, morphismRestrict_ι,
    ← Category.assoc (f ∣_ (g ⁻¹ᵁ W)), morphismRestrict_ι, Category.assoc,
    Scheme.isoOfEq_hom_ι_assoc]

end Helpers

/-- **Projectivity of normalization**: the normalization of an integral projective `K`-scheme is
projective over `K`. -/
theorem isProjectiveOver_normalization {K : Type u} [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsProjectiveOver K] [IsIntegral X] :
    let _ : X.normalization.Over (Spec (.of K)) := ⟨X.fromNormalization ≫ (X ↘ Spec (.of K))⟩
    X.normalization.IsProjectiveOver K := by
  let _ : X.normalization.Over (Spec (.of K)) := ⟨X.fromNormalization ≫ (X ↘ Spec (.of K))⟩
  have _ : IsNagataScheme X := IsNagataScheme.of_locallyOfFiniteType_field (X ↘ Spec (.of K))
  have _ : IsFinite X.fromNormalization := IsNagataScheme.isFinite_fromNormalization
  have _ : IsProper (X.normalization ↘ Spec (.of K)) := by
    change IsProper (X.fromNormalization ≫ (X ↘ Spec (.of K)))
    infer_instance
  obtain ⟨a, ha_va⟩ :=
    (Scheme.isProjectiveOver_iff_exists_isVeryAmpleOver K (X := X)).mp inferInstance
  have ha_amp : a.IsAmple := ha_va.isAmple
  have ha_pb : (LineBundleClass.pullback X.fromNormalization a).IsAmple :=
    ha_amp.pullback_of_isFinite X.fromNormalization
  exact ha_pb.isProjectiveOver (R := K)

/-- **Chow's lemma centered at `A.zeroPoint`**: every abelian variety `A` over an algebraically
closed field `K` admits a projective integral `K`-scheme `X₁` with a `K`-morphism
`φ₁ : X₁ ⟶ A.toScheme` that is an isomorphism over an open neighbourhood `W` of `A.zeroPoint`. -/
private theorem exists_projective_model_centered {K : Type u} [Field K] [IsAlgClosed K]
    (A : AbelianVariety K) :
    ∃ (X₁ : Scheme.{u}) (_ : X₁.Over (Spec (.of K))) (φ₁ : X₁ ⟶ A.toScheme)
      (W : A.toScheme.Opens),
      X₁.IsProjectiveOver K ∧ IsIntegral X₁ ∧ φ₁.IsOver (Spec (.of K)) ∧
        A.zeroPoint ∈ W ∧ IsIso (φ₁ ∣_ W) := by
  let S : Scheme.{u} := Spec (.of K)
  obtain ⟨m, U, hU_aff, hU_cov, h0_W⟩ := exists_affine_cover_mem_zeroPoint A
  let W : A.toScheme.Opens := ⨅ i, U i
  have hWU : ∀ i, W ≤ U i := fun i ↦ iInf_le U i
  have hW_ne : Nonempty (W : Scheme.{u}) := ⟨⟨A.zeroPoint, h0_W⟩⟩
  have _ : IrreducibleSpace (W : Scheme.{u}) := W.ι.isOpenEmbedding.irreducibleSpace
  have _ : IsIntegral (W : Scheme.{u}) := isIntegral_of_isOpenImmersion W.ι
  have hcomp_each : ∀ i : Fin (m + 1),
      ∃ (P : Scheme.{u}) (_ : P.Over S) (j : (U i : Scheme.{u}) ⟶ P),
        P.IsProjectiveOver K ∧ IsOpenImmersion j ∧ QuasiCompact j ∧
          j ≫ (P ↘ S) = (U i).ι ≫ A.toOver.hom := by
    intro i
    have _ : IsAffine (U i : Scheme.{u}) := hU_aff i
    exact exists_projective_openImmersion_of_isAffine ((U i).ι ≫ A.toOver.hom)
  choose P hP_over j hP_proj hj_open hj_qc hj_fac using hcomp_each
  let _ := hP_over
  have _ := hP_proj
  have _ := hj_open
  have _ := hj_qc
  obtain ⟨Q, hQ_over, π, hQ_proj, hπ_over, hQ_univ⟩ := exists_projective_finProd (K := K) P
  let _ := hQ_over
  have _ := hQ_proj
  have _ := hπ_over
  let _ : (W : Scheme.{u}).Over S := ⟨W.ι ≫ A.toOver.hom⟩
  obtain ⟨f, hf_over, hf_fac⟩ := hQ_univ (W : Scheme.{u})
    (fun i ↦ A.toScheme.homOfLE (hWU i) ≫ j i)
    (fun i ↦ ⟨by
      rw [Category.assoc, hj_fac i]
      change (A.toScheme.homOfLE (hWU i) ≫ (U i).ι) ≫ A.toOver.hom = W.ι ≫ A.toOver.hom
      simp⟩)
  let AQ : Scheme.{u} := pullback A.toOver.hom (Q ↘ S)
  let pA : AQ ⟶ A.toScheme := pullback.fst A.toOver.hom (Q ↘ S)
  let pQ : AQ ⟶ Q := pullback.snd A.toOver.hom (Q ↘ S)
  let γ : (W : Scheme.{u}) ⟶ AQ := pullback.lift W.ι f hf_over.comp_over.symm
  have hγ_pA : γ ≫ pA = W.ι := pullback.lift_fst _ _ _
  have hγ_pQ : γ ≫ pQ = f := pullback.lift_snd _ _ _
  have hγ_imm : IsImmersion γ := by
    have hγ_range : Set.range γ ⊆ (pA ⁻¹ᵁ W : Set AQ) := by
      rintro _ ⟨w, rfl⟩
      change pA (γ w) ∈ W
      rw [← Scheme.Hom.comp_apply, hγ_pA]
      exact w.2
    let gW : (W : Scheme.{u}) ⟶ (pA ⁻¹ᵁ W : Scheme.{u}) := liftOpen γ (pA ⁻¹ᵁ W) hγ_range
    have hgW_sec : gW ≫ (pA ∣_ W) = 𝟙 (W : Scheme.{u}) := by
      rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, Category.id_comp,
        ← Category.assoc, liftOpen_ι, hγ_pA]
    have _ : IsSeparated (pA ∣_ W) := by
      have _ : IsSeparated pA := inferInstance
      infer_instance
    have _ : IsClosedImmersion gW := gW.isClosedImmersion_of_comp_eq_id hgW_sec
    rw [← liftOpen_ι γ (pA ⁻¹ᵁ W) hγ_range]
    infer_instance
  have _ : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  have _ : AlgebraicGeometry.IsNoetherian A.toScheme := ⟨⟩
  have _ : CompactSpace (W : Scheme.{u}) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  have _ : QuasiCompact γ := inferInstance
  let X₁ : Scheme.{u} := γ.image
  have _ : IsOpenImmersion γ.toImage := inferInstance
  have _ : IsClosedImmersion γ.imageι := inferInstance
  have _ : IsReduced X₁ := inferInstance
  have _ : IrreducibleSpace X₁ :=
    { isPreirreducible_univ := by
        have hcl : closure (Set.range γ.toImage) = Set.univ :=
          (inferInstance : IsDominant γ.toImage).denseRange.closure_eq
        rw [← hcl]
        have hirr : IsIrreducible (Set.range γ.toImage) := by
          rw [← Set.image_univ]
          exact (IrreducibleSpace.isIrreducible_univ (X := (W : Scheme.{u}))).image
            _ γ.toImage.continuous.continuousOn
        exact hirr.closure.isPreirreducible
      toNonempty := ⟨γ.toImage ⟨A.zeroPoint, h0_W⟩⟩ }
  have _ : IsIntegral X₁ := isIntegral_of_irreducibleSpace_of_isReduced X₁
  let φ₁ : X₁ ⟶ A.toScheme := γ.imageι ≫ pA
  let q : X₁ ⟶ Q := γ.imageι ≫ pQ
  let _ : X₁.Over S := ⟨φ₁ ≫ A.toOver.hom⟩
  have hφ₁_over : φ₁.IsOver S := ⟨rfl⟩
  have hq_over : q.IsOver S := ⟨by
    change (γ.imageι ≫ pQ) ≫ (Q ↘ S) = (γ.imageι ≫ pA) ≫ A.toOver.hom
    rw [Category.assoc, Category.assoc, ← pullback.condition]⟩
  have _ : IsProper (X₁ ↘ S) := by
    change IsProper ((γ.imageι ≫ pA) ≫ A.toOver.hom)
    rw [Category.assoc]
    infer_instance
  have _ : IsProper φ₁ := IsProper.of_comp φ₁ A.toOver.hom
  have _ : IsProper q := by
    have _ : IsProper (q ≫ (Q ↘ S)) := by
      rw [hq_over.comp_over]; infer_instance
    exact IsProper.of_comp q (Q ↘ S)
  have htoImage_φ₁ : γ.toImage ≫ φ₁ = W.ι := by
    dsimp only [φ₁]; rw [← Category.assoc, γ.toImage_imageι, hγ_pA]
  have htoImage_q : γ.toImage ≫ q = f := by
    dsimp only [q]; rw [← Category.assoc, γ.toImage_imageι, hγ_pQ]
  -- Step 1: `φ₁ ∣_ W` is an isomorphism.
  have hiso_W : IsIso (φ₁ ∣_ W) := by
    have hrange : Set.range γ.toImage ⊆ (φ₁ ⁻¹ᵁ W : Set X₁) := by
      rintro _ ⟨w, rfl⟩
      change φ₁ (γ.toImage w) ∈ W
      rw [← Scheme.Hom.comp_apply, htoImage_φ₁]
      exact w.2
    let s : (W : Scheme.{u}) ⟶ (φ₁ ⁻¹ᵁ W : Scheme.{u}) := liftOpen γ.toImage (φ₁ ⁻¹ᵁ W) hrange
    have hs_sec : s ≫ (φ₁ ∣_ W) = 𝟙 (W : Scheme.{u}) := by
      rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, Category.id_comp,
        ← Category.assoc, liftOpen_ι, htoImage_φ₁]
    have _ : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs_sec
    have _ : IsOpenImmersion s := by
      have hcomp : IsOpenImmersion (s ≫ (φ₁ ⁻¹ᵁ W).ι) := by
        rw [liftOpen_ι]; infer_instance
      exact IsOpenImmersion.of_comp s (φ₁ ⁻¹ᵁ W).ι
    have hne_pre : Nonempty (φ₁ ⁻¹ᵁ W : Scheme.{u}) := ⟨s ⟨A.zeroPoint, h0_W⟩⟩
    have _ : IrreducibleSpace (φ₁ ⁻¹ᵁ W : Scheme.{u}) :=
      (φ₁ ⁻¹ᵁ W).ι.isOpenEmbedding.irreducibleSpace
    have hclopen : IsClopen (Set.range s) :=
      ⟨s.isClosedEmbedding.isClosed_range, s.isOpenEmbedding.isOpen_range⟩
    have hrange_eq : Set.range s = Set.univ :=
      hclopen.eq_univ (Set.range_nonempty s)
    have _ : IsIso s :=
      isIso_of_isOpenImmersion_of_opensRange_eq_top s (Opens.ext hrange_eq)
    have hinv : φ₁ ∣_ W = inv s := by rw [← cancel_epi s, hs_sec, IsIso.hom_inv_id]
    rw [hinv]; infer_instance
  -- Step 2: `q : X₁ ⟶ Q` is a closed immersion, hence `X₁.IsProjectiveOver K`.
  let V : Fin (m + 1) → Q.Opens := fun i ↦ π i ⁻¹ᵁ (j i).opensRange
  have hpre_le : ∀ i, φ₁ ⁻¹ᵁ (U i) ≤ q ⁻¹ᵁ (V i) := by
    intro i x hx
    let Yi : X₁.Opens := φ₁ ⁻¹ᵁ (U i)
    have hW_Yi : Set.range γ.toImage ⊆ (Yi : Set X₁) := by
      rintro _ ⟨w, rfl⟩
      change φ₁ (γ.toImage w) ∈ U i
      rw [← Scheme.Hom.comp_apply, htoImage_φ₁]
      exact hWU i w.2
    let ui : (W : Scheme.{u}) ⟶ (Yi : Scheme.{u}) := liftOpen γ.toImage Yi hW_Yi
    have _ : IsDominant ui := isDominant_liftOpen γ.toImage Yi hW_Yi
    have _ : IsReduced (Yi : Scheme.{u}) := isReduced_of_isOpenImmersion Yi.ι
    let hi : (Yi : Scheme.{u}) ⟶ P i := (φ₁ ∣_ (U i)) ≫ j i
    let ki : (Yi : Scheme.{u}) ⟶ P i := Yi.ι ≫ q ≫ π i
    have hui_h : ui ≫ hi = A.toScheme.homOfLE (hWU i) ≫ j i := by
      dsimp only [hi]
      rw [← Category.assoc]
      congr 1
      rw [← cancel_mono (U i).ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        liftOpen_ι, htoImage_φ₁, Scheme.homOfLE_ι]
    have hui_k : ui ≫ ki = A.toScheme.homOfLE (hWU i) ≫ j i := by
      dsimp only [ki]
      rw [← Category.assoc, liftOpen_ι, ← Category.assoc, htoImage_q, hf_fac i]
    have hhk_over : hi ≫ (P i ↘ S) = ki ≫ (P i ↘ S) := by
      calc hi ≫ (P i ↘ S)
          = (φ₁ ∣_ (U i)) ≫ (U i).ι ≫ A.toOver.hom := by rw [Category.assoc, hj_fac i]
        _ = Yi.ι ≫ φ₁ ≫ A.toOver.hom := by
            rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
        _ = Yi.ι ≫ (X₁ ↘ S) := rfl
        _ = Yi.ι ≫ q ≫ (Q ↘ S) := by rw [hq_over.comp_over]
        _ = Yi.ι ≫ q ≫ π i ≫ (P i ↘ S) := by rw [(hπ_over i).comp_over]
        _ = ki ≫ (P i ↘ S) := by dsimp only [ki]; simp only [Category.assoc]
    have hhk : hi = ki :=
      ext_of_isDominant_of_isSeparated (P i ↘ S) hhk_over ui (hui_h.trans hui_k.symm)
    change (π i) (q x) ∈ (j i).opensRange
    have hval : (π i) (q x) = ki ⟨x, hx⟩ := rfl
    rw [hval, ← hhk]
    exact ⟨(φ₁ ∣_ (U i)) ⟨x, hx⟩, rfl⟩
  have hq_closed : IsClosedImmersion q := by
    let Vinf : Q.Opens := ⟨(Set.range q)ᶜ, q.isClosedMap.isClosed_range.isOpen_compl⟩
    refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsClosedImmersion)
      fun y ↦ ?_
    by_cases hy : y ∈ Set.range q
    · obtain ⟨x, rfl⟩ := hy
      obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hU_cov.symm ▸ Opens.mem_top (φ₁ x))
      refine ⟨V i, hpre_le i hxi, ?_⟩
      let gi : (V i : Scheme.{u}) ⟶ A.toScheme :=
        (π i ∣_ (j i).opensRange) ≫ (j i).isoOpensRange.inv ≫ (U i).ι
      have hgi_over : gi ≫ A.toOver.hom = (V i).ι ≫ (Q ↘ S) := by
        have hcomp_j : (j i).isoOpensRange.inv ≫ (U i).ι ≫ A.toOver.hom =
            (j i).opensRange.ι ≫ (P i ↘ S) := by
          rw [← hj_fac i, Iso.inv_comp_eq, ← Category.assoc,
            Scheme.Hom.isoOpensRange_hom_ι]
        dsimp only [gi]
        rw [Category.assoc, Category.assoc, hcomp_j, ← Category.assoc, morphismRestrict_ι,
          Category.assoc, (hπ_over i).comp_over]
      have hW_qV : Set.range γ.toImage ⊆ (q ⁻¹ᵁ (V i) : Set X₁) := by
        rintro _ ⟨w, rfl⟩
        exact hpre_le i (by
          change φ₁ (γ.toImage w) ∈ U i
          rw [← Scheme.Hom.comp_apply, htoImage_φ₁]
          exact hWU i w.2)
      let wi : (W : Scheme.{u}) ⟶ (q ⁻¹ᵁ (V i) : Scheme.{u}) :=
        liftOpen γ.toImage (q ⁻¹ᵁ (V i)) hW_qV
      have _ : IsDominant wi := isDominant_liftOpen γ.toImage (q ⁻¹ᵁ (V i)) hW_qV
      have _ : IsReduced (q ⁻¹ᵁ (V i) : Scheme.{u}) :=
        isReduced_of_isOpenImmersion (q ⁻¹ᵁ (V i)).ι
      have hphi_eq : (q ⁻¹ᵁ (V i)).ι ≫ φ₁ = (q ∣_ (V i)) ≫ gi := by
        refine ext_of_isDominant_of_isSeparated A.toOver.hom ?_ wi ?_
        · rw [Category.assoc (q ⁻¹ᵁ (V i)).ι, Category.assoc (q ∣_ (V i)), hgi_over,
            ← Category.assoc (q ∣_ (V i)), morphismRestrict_ι, Category.assoc (q ⁻¹ᵁ (V i)).ι q,
            hq_over.comp_over]
          rfl
        · rw [← Category.assoc, liftOpen_ι, htoImage_φ₁]
          dsimp only [gi]
          have h1 : wi ≫ (q ∣_ (V i)) ≫ (π i ∣_ (j i).opensRange) =
              A.toScheme.homOfLE (hWU i) ≫ (j i).isoOpensRange.hom := by
            rw [← cancel_mono (j i).opensRange.ι, Category.assoc, Category.assoc,
              morphismRestrict_ι, ← Category.assoc (q ∣_ (V i)), morphismRestrict_ι,
              Category.assoc, ← Category.assoc, liftOpen_ι, ← Category.assoc, htoImage_q,
              hf_fac i, Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
          rw [← Category.assoc (q ∣_ (V i)), ← Category.assoc wi, h1, Category.assoc,
            Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]
      let Γi : (V i : Scheme.{u}) ⟶ AQ := pullback.lift gi (V i).ι hgi_over
      have hΓi_range : Set.range Γi ⊆ (pQ ⁻¹ᵁ (V i) : Set AQ) := by
        rintro _ ⟨v, rfl⟩
        change pQ (Γi v) ∈ V i
        rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
        exact v.2
      let Γ'i : (V i : Scheme.{u}) ⟶ (pQ ⁻¹ᵁ (V i) : Scheme.{u}) :=
        liftOpen Γi (pQ ⁻¹ᵁ (V i)) hΓi_range
      have hΓ'i_sec : Γ'i ≫ (pQ ∣_ (V i)) = 𝟙 (V i : Scheme.{u}) := by
        rw [← cancel_mono (V i).ι, Category.assoc, morphismRestrict_ι, Category.id_comp,
          ← Category.assoc, liftOpen_ι, pullback.lift_snd]
      have _ : IsSeparated Γ'i := by
        have _ : IsSeparated (pQ ∣_ (V i)) := inferInstance
        have _ : IsClosedImmersion Γ'i := Γ'i.isClosedImmersion_of_comp_eq_id hΓ'i_sec
        infer_instance
      have hcomp_eq : (q ∣_ (V i)) ≫ Γ'i =
          (X₁.isoOfEq (Scheme.Hom.comp_preimage γ.imageι pQ (V i))).hom ≫
            (γ.imageι ∣_ (pQ ⁻¹ᵁ (V i))) := by
        rw [← cancel_mono (pQ ⁻¹ᵁ (V i)).ι, Category.assoc, liftOpen_ι, Category.assoc,
          morphismRestrict_ι]
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, pullback.lift_fst, ← hphi_eq, Category.assoc, Category.assoc,
            Scheme.isoOfEq_hom_ι_assoc]
        · rw [Category.assoc, pullback.lift_snd, morphismRestrict_ι, Category.assoc, Category.assoc,
            Scheme.isoOfEq_hom_ι_assoc]
      have _ : IsClosedImmersion ((q ∣_ (V i)) ≫ Γ'i) := by
        rw [hcomp_eq]
        exact IsClosedImmersion.comp _ _
      exact IsClosedImmersion.of_comp (q ∣_ (V i)) Γ'i
    · refine ⟨Vinf, hy, ?_⟩
      have _ : IsEmpty (q ⁻¹ᵁ Vinf : Scheme.{u}) :=
        ⟨fun ⟨x, hx⟩ ↦ hx ⟨x, rfl⟩⟩
      infer_instance
  have hX₁_proj : X₁.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K q
  exact ⟨X₁, inferInstance, φ₁, W, hX₁_proj, inferInstance, hφ₁_over, h0_W, hiso_W⟩

/-- **Centered normal projective model (Chow's lemma + normalization)**:
Every abelian variety `A` over an algebraically closed field `K` admits a projective, integral,
normal, locally Noetherian `K`-scheme `X` with a birational morphism `φ : X ⟶ A.toScheme` over
`Spec K`, a `K`-rational point `x₀ : Spec K ⟶ X` lying over `A.zeroSection`, and an open
neighbourhood `W` of `A.zeroPoint` such that `φ ∣_ W` is an isomorphism, `x₀` lies in
`X.regularLocus`, and `topologicalKrullDim X = Module.finrank K A.TangentSpace`. -/
theorem exists_normal_projective_model_centered {K : Type u} [Field K] [IsAlgClosed K]
    (A : AbelianVariety K) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of K))) (φ : X ⟶ A.toScheme)
      (W : A.toScheme.Opens) (x₀ : Spec (.of K) ⟶ X),
      X.IsProjectiveOver K ∧ IsIntegral X ∧ TauCeti.AlgebraicGeometry.IsNormalScheme X ∧
      IsLocallyNoetherian X ∧ IsProper (X ↘ Spec (.of K)) ∧
      φ.IsOver (Spec (.of K)) ∧ A.zeroPoint ∈ W ∧ IsIso (φ ∣_ W) ∧
      x₀ ≫ φ = A.zeroSection ∧ x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) ∧
      x₀ (IsLocalRing.closedPoint K) ∈ X.regularLocus ∧
      topologicalKrullDim X = (Module.finrank K A.TangentSpace : WithBot ℕ∞) := by
  obtain ⟨X₁, hX₁_over, φ₁, W, hX₁_proj, hX₁_int, hφ₁_over, h0_W, hiso_W₁⟩ :=
    exists_projective_model_centered A
  let _ := hX₁_over
  have _ := hX₁_proj
  have _ := hX₁_int
  have _ := hφ₁_over
  have _ := hiso_W₁
  let X : Scheme.{u} := X₁.normalization
  let _ : X.Over (Spec (.of K)) := ⟨X₁.fromNormalization ≫ (X₁ ↘ Spec (.of K))⟩
  have hX_proj : X.IsProjectiveOver K := isProjectiveOver_normalization X₁
  have _ : IsNagataScheme X₁ := IsNagataScheme.of_locallyOfFiniteType_field (X₁ ↘ Spec (.of K))
  have _ : IsFinite X₁.fromNormalization := IsNagataScheme.isFinite_fromNormalization
  have _ : IsProper (X ↘ Spec (.of K)) := by
    change IsProper (X₁.fromNormalization ≫ (X₁ ↘ Spec (.of K)))
    infer_instance
  have _ : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have _ : IsRegular (Spec (.of K)) := inferInstance
  have _ : IsRegular A.toScheme := IsRegular.of_smooth A.toOver.hom
  have _ : IsNormalScheme (W : Scheme.{u}) := inferInstance
  have _ : IsNormalScheme (φ₁ ⁻¹ᵁ W : Scheme.{u}) := IsNormalScheme.of_isOpenImmersion (φ₁ ∣_ W)
  have hnorm_iso : IsIso (X₁.fromNormalization ∣_ (φ₁ ⁻¹ᵁ W)) :=
    (X₁.isIso_morphismRestrict_fromNormalization_iff_isNormalScheme (φ₁ ⁻¹ᵁ W)).mpr inferInstance
  let φ : X ⟶ A.toScheme := X₁.fromNormalization ≫ φ₁
  have hφ_over : φ.IsOver (Spec (.of K)) := ⟨by
    change (X₁.fromNormalization ≫ φ₁) ≫ (A.toScheme ↘ Spec (.of K)) =
      X₁.fromNormalization ≫ (X₁ ↘ Spec (.of K))
    rw [Category.assoc, hφ₁_over.comp_over]⟩
  have hiso_W : IsIso (φ ∣_ W) := by
    rw [morphismRestrict_comp_eq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hnorm_iso hiso_W₁)
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  have hzero_range : Set.range A.zeroSection ⊆ (W : Set A.toScheme) := by
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t pt]
    change A.zeroSection (IsLocalRing.closedPoint K) ∈ W
    rw [← A.zeroPoint_def]
    exact h0_W
  let zW : Spec (.of K) ⟶ (W : Scheme.{u}) := liftOpen A.zeroSection W hzero_range
  let x₀ : Spec (.of K) ⟶ X := zW ≫ inv (φ ∣_ W) ≫ (φ ⁻¹ᵁ W).ι
  have hx₀_φ : x₀ ≫ φ = A.zeroSection := by
    dsimp only [x₀]
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι φ W, IsIso.inv_hom_id_assoc,
      liftOpen_ι]
  have hx₀_over : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    rw [← hφ_over.comp_over, ← Category.assoc, hx₀_φ]
    exact A.zeroSection_comp_toOver_hom
  have hx₀_reg : x₀ (IsLocalRing.closedPoint K) ∈ X.regularLocus := by
    have _ : IsRegular (W : Scheme.{u}) := inferInstance
    have hreg_pre : IsRegular (φ ⁻¹ᵁ W : Scheme.{u}) := IsRegular.of_isOpenImmersion (φ ∣_ W)
    have hsub : ((φ ⁻¹ᵁ W : X.Opens) : Set X) ⊆ X.regularLocus :=
      (Scheme.isRegular_opens_iff_subset_regularLocus (φ ⁻¹ᵁ W)).mp hreg_pre
    refine hsub ?_
    change φ (x₀ pt) ∈ W
    rw [← Scheme.Hom.comp_apply, hx₀_φ, ← A.zeroPoint_def]
    exact h0_W
  have hdim : topologicalKrullDim X = (Module.finrank K A.TangentSpace : WithBot ℕ∞) := by
    have hx₀_closed : IsClosed ({x₀ (IsLocalRing.closedPoint K)} : Set X) :=
      isClosed_singleton_of_section hx₀_over
    have hdim_X :
        ringKrullDim (X.presheaf.stalk (x₀ (IsLocalRing.closedPoint K))) =
          topologicalKrullDim X :=
      ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed (X ↘ Spec (.of K)) hx₀_closed
    let pW : (φ ⁻¹ᵁ W : Scheme.{u}) := (zW ≫ inv (φ ∣_ W)) pt
    have hpW_val : (φ ⁻¹ᵁ W).ι pW = x₀ pt := by
      dsimp only [x₀, pW]; rw [← Scheme.Hom.comp_apply, Category.assoc]
    have hφ_pW : φ (x₀ pt) = A.zeroPoint := by
      rw [← Scheme.Hom.comp_apply, hx₀_φ, A.zeroPoint_def]
    have _ : IsIso (φ.stalkMap (x₀ pt)) := by
      have h1 : IsIso ((φ ⁻¹ᵁ W).ι.stalkMap pW) := inferInstance
      have h2 : IsIso ((φ ∣_ W).stalkMap pW) := inferInstance
      have h3 : IsIso (W.ι.stalkMap ((φ ∣_ W) pW)) := inferInstance
      have hfac : (φ ⁻¹ᵁ W).ι ≫ φ = (φ ∣_ W) ≫ W.ι := (morphismRestrict_ι φ W).symm
      have hcomp_iso : IsIso (((φ ⁻¹ᵁ W).ι ≫ φ).stalkMap pW) := by
        rw [hfac, Scheme.Hom.stalkMap_comp]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ h3 h2
      rw [Scheme.Hom.stalkMap_comp] at hcomp_iso
      have h_iso : IsIso (φ.stalkMap ((φ ⁻¹ᵁ W).ι pW)) :=
        @IsIso.of_isIso_comp_right _ _ _ _ _
          (φ.stalkMap ((φ ⁻¹ᵁ W).ι pW)) ((φ ⁻¹ᵁ W).ι.stalkMap pW) h1 hcomp_iso
      rwa [hpW_val] at h_iso
    have hring_eq :
        ringKrullDim (X.presheaf.stalk (x₀ pt)) =
          ringKrullDim (A.toScheme.presheaf.stalk A.zeroPoint) := by
      have hst : ringKrullDim (A.toScheme.presheaf.stalk (φ (x₀ pt))) =
          ringKrullDim (X.presheaf.stalk (x₀ pt)) :=
        ringKrullDim_eq_of_ringEquiv
          (asIso (φ.stalkMap (x₀ pt))).commRingCatIsoToRingEquiv
      rw [hφ_pW] at hst
      exact hst.symm
    change topologicalKrullDim X = _
    rw [← hdim_X]
    change ringKrullDim (X.presheaf.stalk (x₀ pt)) = _
    rw [hring_eq,
      ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed A.toOver.hom
        A.isClosed_singleton_zeroPoint,
      ← A.dim_def, A.finrank_tangentSpace_eq_dim]
  exact ⟨X, inferInstance, φ, W, x₀, hX_proj, inferInstance, inferInstance, inferInstance,
    inferInstance, hφ_over, h0_W, hiso_W, hx₀_φ, hx₀_over, hx₀_reg, hdim⟩

end TauCeti.AlgebraicGeometry.AbelianVariety

end
