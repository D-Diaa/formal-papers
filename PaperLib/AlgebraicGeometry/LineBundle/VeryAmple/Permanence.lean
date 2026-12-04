module

public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic

import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Segre
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Very Ample Line Bundles: Tensor Closure, Base Change, and Projective-Line Witnesses

Building on `PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic` and the Segre closed
immersion from `PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Segre`, this module establishes
the multiplicative permanence laws, base-ring change invariance, and complete projective-line
classification of very ample invertible sheaves and Picard classes
(`prop:lb-very-ample-permanence`(c)–(d)):

1. **Tensor-product and positive-power closure (`prop:lb-very-ample-permanence`(c))**: composition
   of the graph-product immersion with `segreEmbedding` shows that very ampleness over $R$ is closed
   under multiplication in $\mathrm{Pic}(X)$ (`LineBundleClass.IsVeryAmple.mul`), tensor product
   (`InvertibleSheaf.IsVeryAmple.tensorProduct`), and positive powers (`pow`, `npow`).
2. **Base-ring change permanence (`prop:lb-very-ample-permanence`(c))**: in any cartesian
   base-change square over $\mathrm{Spec}\,S \to \mathrm{Spec}\,R$, pulling back a class very ample
   over $R$ yields a class very ample over $S$ (`of_isPullback_algebraMap`, `baseChange`).
3. **Projective-line classification and `[Nontrivial]` witnesses
   (`prop:lb-very-ample-permanence`(d))**: on $\mathbb{P}^1_K$ over any field $K$,
   $[\mathcal{O}_{\mathbb{P}^1_K}(d)]$ is very ample over $K$ if and only if $1 \le d$, supplying
   sharp positive ($d = 1$) and negative ($d = 0$) witnesses on $\mathbb{P}^1_{\mathbb{Q}}$.

## Main declarations

All declarations below lie in `TauCeti.AlgebraicGeometry`:

* `LineBundleClass.IsVeryAmple.mul`,
  `InvertibleSheaf.IsVeryAmple.tensorProduct`,
  `LineBundleClass.IsVeryAmple.pow`, and
  `InvertibleSheaf.IsVeryAmple.npow`.
* `LineBundleClass.IsVeryAmple.of_isPullback_algebraMap`,
  `InvertibleSheaf.IsVeryAmple.of_isPullback_algebraMap`,
  `LineBundleClass.IsVeryAmple.baseChange`, and
  `InvertibleSheaf.IsVeryAmple.baseChange`.
* `projectiveLine.isVeryAmple_twistingSheaf_one`,
  `projectiveLine.isVeryAmple_twistingSheaf_of_one_le`,
  `projectiveLine.not_isVeryAmple_one`,
  `projectiveLine.not_isVeryAmple_twistingSheaf_of_nonpos`,
  `projectiveLine.isVeryAmple_twistingSheaf_iff`,
  `projectiveLine.isVeryAmple_twistingSheaf_iff_pos`,
  `projectiveLine.exists_isVeryAmple_projectiveLine_rat`,
  `projectiveLine.exists_not_isVeryAmple_projectiveLine_rat`,
  `projectiveLine.exists_invertibleSheaf_isVeryAmple_projectiveLine_rat`, and
  `projectiveLine.exists_invertibleSheaf_not_isVeryAmple_projectiveLine_rat`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-! ### Tensor closure, powers, and base-ring change (`prop:lb-very-ample-permanence`(c)) -/

section ProductAndPowers

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

/-- **Product closure of very ample Picard classes** (`prop:lb-very-ample-permanence`(c)): if
$a, b \in \mathrm{Pic}(X)$ are very ample over $R$, then $a \cdot b \in \mathrm{Pic}(X)$ is very
ample over $R$ via the graph-product immersion into
$\mathbb{P}^n_R \times_{\mathrm{Spec}\,R} \mathbb{P}^m_R$ composed with `segreEmbedding R n m`. -/
theorem LineBundleClass.IsVeryAmple.mul {a b : LineBundleClass X} (ha : a.IsVeryAmple R)
    (hb : b.IsVeryAmple R) : (a * b).IsVeryAmple R := by
  obtain ⟨n, i₁, _, _, rfl⟩ := ha
  obtain ⟨m, i₂, _, _, rfl⟩ := hb
  have hw : i₁ ≫ (projectiveSpace R n ↘ Spec (.of R)) =
      i₂ ≫ (projectiveSpace R m ↘ Spec (.of R)) :=
    (comp_over i₁ (Spec (.of R))).trans (comp_over i₂ (Spec (.of R))).symm
  let pair := Limits.pullback.lift i₁ i₂ hw
  have : IsImmersion pair := isImmersion_pullback_lift_left i₁ i₂ hw
  have hpair_over : pair ≫ (Limits.pullback (projectiveSpace R n ↘ Spec (.of R))
      (projectiveSpace R m ↘ Spec (.of R)) ↘ Spec (.of R)) = X ↘ Spec (.of R) := by
    change pair ≫ Limits.pullback.snd _ _ ≫ (projectiveSpace R m ↘ Spec (.of R)) = _
    rw [Limits.pullback.lift_snd_assoc, comp_over i₂ (Spec (.of R))]
  let _ : pair.IsOver (Spec (.of R)) := ⟨hpair_over⟩
  refine ⟨n * m + n + m, pair ≫ segreEmbedding R n m, inferInstance, inferInstance, ?_⟩
  rw [← LineBundleClass.pullback_comp, pullback_segreEmbedding_twistingOne,
    LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    Limits.pullback.lift_fst, Limits.pullback.lift_snd]

/-- **Tensor-product closure of very ample invertible sheaves**
(`prop:lb-very-ample-permanence`(c)). -/
theorem InvertibleSheaf.IsVeryAmple.tensorProduct {L M : InvertibleSheaf X}
    (hL : L.IsVeryAmple R) (hM : M.IsVeryAmple R) : (L.tensorProduct M).IsVeryAmple R := by
  rw [← LineBundleClass.isVeryAmple_mk_iff, LineBundleClass.mk_tensorProduct]
  exact (LineBundleClass.isVeryAmple_mk_iff.mpr hL).mul
    (LineBundleClass.isVeryAmple_mk_iff.mpr hM)

/-- Every positive integer power $a^d$ ($d > 0$) of a Picard class $a$ very ample over $R$ is very
ample over $R$ (`prop:lb-very-ample-permanence`(c)). -/
theorem LineBundleClass.IsVeryAmple.pow {a : LineBundleClass X} {d : ℕ} (hd : 0 < d)
    (ha : a.IsVeryAmple R) : (a ^ d).IsVeryAmple R := by
  induction d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simpa only [zero_add, pow_one] using ha
    · rw [pow_succ]
      exact (ih hk).mul ha

/-- Every positive tensor power $\mathcal{L}^{\otimes d}$ ($d > 0$) of an invertible sheaf
$\mathcal{L}$ very ample over $R$ is very ample over $R$. -/
theorem InvertibleSheaf.IsVeryAmple.npow {L : InvertibleSheaf X} {d : ℕ} (hd : 0 < d)
    (hL : L.IsVeryAmple R) : (L.npow d).IsVeryAmple R := by
  rw [← LineBundleClass.isVeryAmple_mk_iff, InvertibleSheaf.mk_npow]
  exact (LineBundleClass.isVeryAmple_mk_iff.mpr hL).pow hd

end ProductAndPowers

section BaseRingChange

private def symBasisBaseChangeIso (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) :
    Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin (n + 1) → S)) ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] (Fin (n + 1) → R))) :=
  let e := ((Pi.basisFun R (Fin (n + 1))).baseChange S).equivFun
  Proj.mapIso
    (SymmetricAlgebra.gradedMap S e.toLinearMap)
    (SymmetricAlgebra.gradedMap S e.symm.toLinearMap)
    (fun x ↦ by
      rw [SymmetricAlgebra.gradedMap_apply, SymmetricAlgebra.gradedMap_apply]
      exact SymmetricAlgebra.map_leftInverse (R := S) e.apply_symm_apply x)
    (fun y ↦ by
      rw [SymmetricAlgebra.gradedMap_apply, SymmetricAlgebra.gradedMap_apply]
      exact SymmetricAlgebra.map_leftInverse (R := S) e.symm_apply_apply y)

private lemma symBasisBaseChangeIso_hom_projToSpec (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) :
    (symBasisBaseChangeIso R S n).hom ≫
      TauCeti.SymmetricAlgebra.projToSpec S (S ⊗[R] (Fin (n + 1) → R)) =
      TauCeti.SymmetricAlgebra.projToSpec S (Fin (n + 1) → S) := by
  rw [← Proj.toSpecCoeff_homogeneousSubmodule, ← Proj.toSpecCoeff_homogeneousSubmodule]
  refine (congrArg (· ≫ _) (Proj.mapIso_hom _ _ _ _)).trans <|
    Proj.map_toSpecCoeff _ _ _ fun s ↦ Subtype.ext <| by
      rw [GradedRingHom.gradedZeroRingHom_apply_coe, SymmetricAlgebra.gradedMap_apply,
        SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap, AlgHom.commutes]

/-- **Base-ring change permanence of very ample Picard classes**: in any cartesian base-change
square of schemes over `Spec S ⟶ Spec R` (`Algebra R S`), pulling back a class very ample over `R`
yields a class very ample over `S`. -/
theorem LineBundleClass.IsVeryAmple.of_isPullback_algebraMap {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    [Scheme.Over Y (Spec (.of S))]
    {π : Y ⟶ X}
    (hpb : IsPullback π (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {a : LineBundleClass X} (ha : a.IsVeryAmple R) :
    (LineBundleClass.pullback π a).IsVeryAmple S := by
  obtain ⟨n, i, _, _, rfl⟩ := ha
  let 𝒜R := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)
  let 𝒜S := TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin (n + 1) → S)
  let eR := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))
  let eS := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun S (Fin (n + 1)))
  let iR : X ⟶ Proj 𝒜R := i ≫ eR.inv
  have hiR_over : iR ≫ TauCeti.SymmetricAlgebra.projToSpec R (Fin (n + 1) → R) =
      X ↘ Spec (.of R) := by
    dsimp [iR]
    rw [Category.assoc, ← TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      comp_over eR.inv (Spec (.of R)), comp_over i (Spec (.of R))]
  let eb := ((Pi.basisFun R (Fin (n + 1))).baseChange S).equivFun
  let F₁ := TauCeti.GradedAlgebra.baseChangeMap S 𝒜R
  let F₂ := (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom
    (R := R) (S := S) (M := Fin (n + 1) → R)).toGradedRingHom
  let F₃ := SymmetricAlgebra.gradedMap S eb.toLinearMap
  let F : 𝒜R →+*ᵍ 𝒜S := F₃.comp (F₂.comp F₁)
  have hF₁ := HomogeneousIdeal.irrelevant_le_map_baseChangeMap S 𝒜R
  have hF₂ := HomogeneousIdeal.irrelevant_le_map_of_surjective F₂
    TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom_rightInverse.surjective
  have hF₃ := HomogeneousIdeal.irrelevant_le_map_of_surjective F₃ <| fun z ↦
    ⟨SymmetricAlgebra.gradedMap S eb.symm.toLinearMap z, by
      dsimp [F₃]
      rw [SymmetricAlgebra.gradedMap_apply, SymmetricAlgebra.gradedMap_apply]
      exact SymmetricAlgebra.map_leftInverse (R := S) eb.apply_symm_apply z⟩
  have hF₁₂ := HomogeneousIdeal.irrelevant_le_map_comp hF₁ hF₂
  have hF := HomogeneousIdeal.irrelevant_le_map_comp hF₁₂ hF₃
  let πP : Proj 𝒜S ⟶ Proj 𝒜R := Proj.map F hF
  have hπP_fac : πP = (symBasisBaseChangeIso R S n).hom ≫
      ((Proj.symmetricAlgebraScalarTensorIso R S (Fin (n + 1) → R)).hom ≫
        Proj.baseChangeProjection 𝒜R S) := by
    have hmap3 : (symBasisBaseChangeIso R S n).hom = Proj.map F₃ hF₃ := Proj.mapIso_hom _ _ _ _
    have hmap2 : (Proj.symmetricAlgebraScalarTensorIso R S (Fin (n + 1) → R)).hom =
        Proj.map F₂ hF₂ := Proj.symmetricAlgebraScalarTensorIso_hom R S (Fin (n + 1) → R)
    rw [hmap3, hmap2, Proj.baseChangeProjection_def, ← Proj.map_comp, ← Proj.map_comp]
  have hpb_P : IsPullback πP (TauCeti.SymmetricAlgebra.projToSpec S (Fin (n + 1) → S))
      (TauCeti.SymmetricAlgebra.projToSpec R (Fin (n + 1) → R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
    refine (Proj.isPullback_symmetricAlgebra_baseChange R S (Fin (n + 1) → R)).of_iso
      (symBasisBaseChangeIso R S n).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
      (by simp) (by simp)
    · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, (symBasisBaseChangeIso R S n).eq_inv_comp,
        hπP_fac]
    · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, (symBasisBaseChangeIso R S n).eq_inv_comp,
        symBasisBaseChangeIso_hom_projToSpec]
  let iS₀ : Y ⟶ Proj 𝒜S := hpb_P.lift (π ≫ iR) (Y ↘ Spec (.of S))
    (by rw [Category.assoc, hiR_over, hpb.w])
  have hpb_paste : IsPullback π (iS₀ ≫ TauCeti.SymmetricAlgebra.projToSpec S (Fin (n + 1) → S))
      (iR ≫ TauCeti.SymmetricAlgebra.projToSpec R (Fin (n + 1) → R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
    rw [hpb_P.lift_snd, hiR_over]; exact hpb
  have hpb_top : IsPullback π iS₀ iR πP :=
    IsPullback.of_bot hpb_paste (hpb_P.lift_fst _ _ _).symm hpb_P
  have : IsImmersion iR := inferInstance
  have : IsImmersion iS₀ := MorphismProperty.of_isPullback hpb_top inferInstance
  let iS : Y ⟶ projectiveSpace S n := iS₀ ≫ eS.hom
  have hiS_over : iS ≫ (projectiveSpace S n ↘ Spec (.of S)) = Y ↘ Spec (.of S) := by
    dsimp [iS]
    rw [Category.assoc, comp_over eS.hom (Spec (.of S)),
      TauCeti.SymmetricAlgebra.over_eq_projToSpec, hpb_P.lift_snd]
  let _ : iS.IsOver (Spec (.of S)) := ⟨hiS_over⟩
  refine ⟨n, iS, inferInstance, inferInstance, ?_⟩
  have htwist : LineBundleClass.pullback πP (LineBundleClass.mk (symTwistingOne R _)) =
      LineBundleClass.mk (symTwistingOne S _) := by
    rw [LineBundleClass.pullback_mk]
    have hisoF : IsIso (Proj.pullbackTwistingSheafMap F hF 1) :=
      TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap F hF 1
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap F hF 1) hisoF⟩
  rw [projectiveSpaceTwistingOne_def, projectiveSpaceTwistingOne_def,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    LineBundleClass.pullback_comp]
  have heS_cancel : (iS₀ ≫ eS.hom) ≫ eS.inv = iS₀ := by
    rw [Category.assoc, eS.hom_inv_id, Category.comp_id]
  change LineBundleClass.pullback ((π ≫ i) ≫ eR.inv) (LineBundleClass.mk (symTwistingOne R _)) =
    LineBundleClass.pullback ((iS₀ ≫ eS.hom) ≫ eS.inv) (LineBundleClass.mk (symTwistingOne S _))
  rw [heS_cancel, ← htwist, LineBundleClass.pullback_comp, hpb_P.lift_fst, Category.assoc]

/-- Sheaf form of `LineBundleClass.IsVeryAmple.of_isPullback_algebraMap`. -/
theorem InvertibleSheaf.IsVeryAmple.of_isPullback_algebraMap {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    [Scheme.Over Y (Spec (.of S))]
    {π : Y ⟶ X}
    (hpb : IsPullback π (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {L : InvertibleSheaf X} (hL : L.IsVeryAmple R) :
    ((InvertibleSheaf.pullback π).obj L).IsVeryAmple S := by
  rw [← LineBundleClass.isVeryAmple_mk_iff, ← LineBundleClass.pullback_mk]
  exact (LineBundleClass.isVeryAmple_mk_iff.mpr hL).of_isPullback_algebraMap hpb

/-- Base-ring change specialization to the canonical fiber product
`pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S)))` over `Spec S`. -/
theorem LineBundleClass.IsVeryAmple.baseChange {R : Type u} (S : Type u) [CommRing R]
    [CommRing S] [Algebra R S] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    {a : LineBundleClass X} (ha : a.IsVeryAmple R) :
    (LineBundleClass.pullback
      (Limits.pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))))
      a).IsVeryAmple S :=
  ha.of_isPullback_algebraMap (IsPullback.of_hasPullback _ _)

/-- Invertible-sheaf form of `LineBundleClass.IsVeryAmple.baseChange`. -/
theorem InvertibleSheaf.IsVeryAmple.baseChange {R : Type u} (S : Type u) [CommRing R]
    [CommRing S] [Algebra R S] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    {L : InvertibleSheaf X} (hL : L.IsVeryAmple R) :
    ((InvertibleSheaf.pullback
      (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))))).obj L).IsVeryAmple S :=
  hL.of_isPullback_algebraMap (IsPullback.of_hasPullback _ _)

end BaseRingChange

/-! ### Projective-line classification and `[Nontrivial]` witnesses
(`prop:lb-very-ample-permanence`(d)) -/

namespace projectiveLine

section ProjectiveLineWitnesses

variable (K : Type u) [Field K]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)

/-- On `ℙ¹_K` over any field `K`, Serre's twisting class `[𝒪_{ℙ¹_K}(1)]` is very ample over `K`
(`prop:lb-very-ample-permanence`(d)). -/
theorem isVeryAmple_twistingSheaf_one :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ : InvertibleSheaf (projectiveLine K))).IsVeryAmple
      K := by
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin 2))
  refine ⟨1, e.hom, inferInstance, inferInstance, ?_⟩
  rw [projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp, e.hom_inv_id, LineBundleClass.pullback_id]
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨Iso.refl _⟩

/-- On `ℙ¹_K` over any field `K`, `[𝒪_{ℙ¹_K}(d)]` is very ample over `K` for every `d ≥ 1`
(`prop:lb-very-ample-permanence`(d)). -/
theorem isVeryAmple_twistingSheaf_of_one_le {d : ℤ} (hd : 1 ≤ d) :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 d, inferInstance⟩ : InvertibleSheaf (projectiveLine K))).IsVeryAmple
      K := by
  lift d to ℕ using (by omega)
  rw [Proj.lineBundleClass_twistingSheaf_eq_zpow
      (fun i : ULift.{u} (Fin 2) ↦ coord K i.down) (fun i ↦ coord_mem K i.down)
      (by simpa only [iSup_ulift] using iSup_basicOpen_coord_eq_top K) d, zpow_natCast]
  exact (isVeryAmple_twistingSheaf_one K).pow (by omega)

/-- On `ℙ¹_K` over any field `K`, the trivial Picard class `1 = [𝒪_{ℙ¹_K}]` is not very ample over
`K`. -/
theorem not_isVeryAmple_one : ¬ (1 : LineBundleClass (projectiveLine K)).IsVeryAmple K :=
  fun h ↦ not_isAmple_one K h.isAmple

/-- On `ℙ¹_K` over any field `K`, no nonpositive twisting class `[𝒪_{ℙ¹_K}(d)]` (`d ≤ 0`) is very
ample over `K` (`prop:lb-very-ample-permanence`(d)). -/
theorem not_isVeryAmple_twistingSheaf_of_nonpos {d : ℤ} (hd : d ≤ 0) :
    ¬ (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 d, inferInstance⟩ : InvertibleSheaf (projectiveLine K))).IsVeryAmple
      K :=
  fun h ↦ not_isAmple_twistingSheaf_of_nonpos K hd h.isAmple

/-- **Complete characterization of very ampleness on `ℙ¹_K`** (`prop:lb-very-ample-permanence`(d)):
over any field `K`, `[𝒪_{ℙ¹_K}(d)]` is very ample over `K` if and only if `1 ≤ d`. -/
theorem isVeryAmple_twistingSheaf_iff (d : ℤ) :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 d, inferInstance⟩ : InvertibleSheaf (projectiveLine K))).IsVeryAmple
      K ↔ 1 ≤ d :=
  ⟨fun h ↦ Int.add_one_le_iff.mpr (lt_of_not_ge fun hd ↦
      not_isVeryAmple_twistingSheaf_of_nonpos K hd h),
    isVeryAmple_twistingSheaf_of_one_le K⟩

/-- Strict-positivity phrasing of `isVeryAmple_twistingSheaf_iff`: `[𝒪_{ℙ¹_K}(d)]` is very ample
over `K` if and only if `0 < d`. -/
theorem isVeryAmple_twistingSheaf_iff_pos (d : ℤ) :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 d, inferInstance⟩ : InvertibleSheaf (projectiveLine K))).IsVeryAmple
      K ↔ 0 < d := by
  rw [isVeryAmple_twistingSheaf_iff, Int.lt_iff_add_one_le, zero_add]

/-- Positive `[Nontrivial]` witness for `LineBundleClass.IsVeryAmple` on `ℙ¹_ℚ`: `[𝒪_{ℙ¹_ℚ}(1)]`
is very ample over `ℚ`. -/
theorem exists_isVeryAmple_projectiveLine_rat :
    ∃ a : LineBundleClass (projectiveLine ℚ), a.IsVeryAmple ℚ :=
  ⟨LineBundleClass.mk
    ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1, inferInstance⟩,
    isVeryAmple_twistingSheaf_one ℚ⟩

/-- Negative `[Nontrivial]` witness for `LineBundleClass.IsVeryAmple` on `ℙ¹_ℚ`: `1 = [𝒪_{ℙ¹_ℚ}]`
is not very ample over `ℚ`. -/
theorem exists_not_isVeryAmple_projectiveLine_rat :
    ∃ a : LineBundleClass (projectiveLine ℚ), ¬ a.IsVeryAmple ℚ :=
  ⟨1, not_isVeryAmple_one ℚ⟩

/-- Positive `[Nontrivial]` witness for `InvertibleSheaf.IsVeryAmple` on `ℙ¹_ℚ`: `𝒪_{ℙ¹_ℚ}(1)` is
very ample over `ℚ`. -/
theorem exists_invertibleSheaf_isVeryAmple_projectiveLine_rat :
    ∃ L : InvertibleSheaf (projectiveLine ℚ), L.IsVeryAmple ℚ :=
  ⟨⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1, inferInstance⟩,
    LineBundleClass.isVeryAmple_mk_iff.mp (isVeryAmple_twistingSheaf_one ℚ)⟩

/-- Negative `[Nontrivial]` witness for `InvertibleSheaf.IsVeryAmple` on `ℙ¹_ℚ`: the trivial
invertible sheaf `𝒪_{ℙ¹_ℚ}` is not very ample over `ℚ`. -/
theorem exists_invertibleSheaf_not_isVeryAmple_projectiveLine_rat :
    ∃ L : InvertibleSheaf (projectiveLine ℚ), ¬ L.IsVeryAmple ℚ :=
  ⟨InvertibleSheaf.trivial (projectiveLine ℚ), fun h ↦
    not_isVeryAmple_one ℚ (by rw [← LineBundleClass.mk_trivial]; exact
      LineBundleClass.isVeryAmple_mk_iff.mpr h)⟩

end ProjectiveLineWitnesses

end projectiveLine

end TauCeti.AlgebraicGeometry

end
