module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MultiplicationDegree

import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Scheme-Theoretic Image Complement from an Up-to-Isogeny Retraction

For abelian varieties over an arbitrary field `K`, this module proves that if an abelian subvariety
`ι : B ⟶ A` (`IsClosedImmersion (Hom.toSchemeHom ι)`) admits an up-to-isogeny retraction `r : A ⟶ B`
satisfying `ι ≫ r = mulBy B M` for some `M > 0`, then `ι` admits an explicit isogeny complement
`j : C ⟶ A` (`exists_isogenyComplement_of_comp_eq_mulBy`).

Specifically, let `ψ := mulBy A M * (r ≫ ι)⁻¹ : A ⟶ A` and take `C` to be the scheme-theoretic
image `(Hom.toSchemeHom ψ).image` over `Spec K`. Because `ψ` is proper over `A`, the factorization
`q : A ⟶ C` onto the scheme-theoretic image is surjective, quasi-compact, and scheme-theoretically
dominant; flat base change transfers scheme-theoretic dominance and surjectivity to every field
extension of `K`, establishing that `C` is proper and geometrically integral over `Spec K`. The
closed-subgroup criterion (`TauCeti.GroupScheme.grpObjOfClosedImmersion`) equips `C` with a group
law over `Spec K` because `ψ` is a homomorphism of group schemes and pre-composition by the
scheme-theoretically dominant morphisms `q` and `q ×_K q` preserves ideal-sheaf kernels. Finally,
rigidity (`Hom.equivPointed`) promotes `j` and `q` to homomorphisms of abelian varieties whose
pairing `Φ = (prod.fst B C ≫ ι) * (prod.snd B C ≫ j)` with `α = prod.lift r q` composes in both
orders to `[M]`, an isogeny by Mumford's multiplication-by-`n` degree theorem
(`isIsogeny_and_degree_mulBy`).

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_isogenyComplement_of_comp_eq_mulBy`: an
  up-to-isogeny retraction `ι ≫ r = mulBy B M` (`0 < M`) of a closed immersion `ι : B ⟶ A`
  produces a complementary abelian subvariety `j : C ⟶ A` such that
  `(prod.fst B C ≫ ι) * (prod.snd B C ≫ j) : B.prod C ⟶ A` is an isogeny.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom
open scoped PaperLib.AlgebraicGeometry.AbelianVariety.Hom

universe u

noncomputable section

section Helpers

private lemma ker_comp_of_isSchemeTheoreticallyDominant {W X Y : Scheme.{u}}
    (u : W ⟶ X) [IsSchemeTheoreticallyDominant u] (v : X ⟶ Y) :
    (u ≫ v).ker = v.ker := by
  rw [Scheme.Hom.ker_comp, u.ker_eq_bot, Scheme.IdealSheafData.map_bot]

private lemma isPullback_whiskerRight_fst {S : Scheme.{u}} {R X Y : Over S} (q : X ⟶ Y) :
    IsPullback (q ▷ R).left (pullback.fst X.hom R.hom)
      (pullback.fst Y.hom R.hom) q.left := by
  have houter : IsPullback
      ((q ▷ R).left ≫ pullback.snd Y.hom R.hom)
      (pullback.fst X.hom R.hom)
      R.hom
      (q.left ≫ Y.hom) := by
    rw [Over.whiskerRight_left_snd, q.w]
    exact (IsPullback.of_hasPullback X.hom R.hom).flip
  have hcomm : (q ▷ R).left ≫ pullback.fst Y.hom R.hom =
      pullback.fst X.hom R.hom ≫ q.left :=
    Over.whiskerRight_left_fst q
  exact IsPullback.of_right houter hcomm (IsPullback.of_hasPullback Y.hom R.hom).flip

private lemma isPullback_whiskerLeft_snd {S : Scheme.{u}} {R X Y : Over S} (q : X ⟶ Y) :
    IsPullback (R ◁ q).left (pullback.snd R.hom X.hom)
      (pullback.snd R.hom Y.hom) q.left := by
  have houter : IsPullback
      ((R ◁ q).left ≫ pullback.fst R.hom Y.hom)
      (pullback.snd R.hom X.hom)
      R.hom
      (q.left ≫ Y.hom) := by
    rw [Over.whiskerLeft_left_fst, q.w]
    exact IsPullback.of_hasPullback R.hom X.hom
  have hcomm : (R ◁ q).left ≫ pullback.snd R.hom Y.hom =
      pullback.snd R.hom X.hom ≫ q.left :=
    Over.whiskerLeft_left_snd q
  exact IsPullback.of_right houter hcomm (IsPullback.of_hasPullback R.hom Y.hom)

private lemma isSchemeTheoreticallyDominant_tensorHom_left {K : Type u} [Field K]
    {X Y : Over (Spec (.of K))} (q : X ⟶ Y)
    [IsSchemeTheoreticallyDominant q.left] [QuasiCompact q.left] :
    IsSchemeTheoreticallyDominant (q ⊗ₘ q).left := by
  have hfac : (q ⊗ₘ q).left = (q ▷ X).left ≫ (Y ◁ q).left := by
    rw [← Over.comp_left, tensorHom_def]
  have hdom1 : IsSchemeTheoreticallyDominant (q ▷ X).left :=
    IsSchemeTheoreticallyDominant.of_isPullback (isPullback_whiskerRight_fst q).flip
  have hdom2 : IsSchemeTheoreticallyDominant (Y ◁ q).left :=
    IsSchemeTheoreticallyDominant.of_isPullback (isPullback_whiskerLeft_snd q).flip
  rw [hfac]
  infer_instance

private lemma geometricallyIntegral_of_surjective_isSchemeTheoreticallyDominant
    {K : Type u} [Field K] {X Y : Over (Spec (.of K))}
    [GeometricallyIntegral X.hom] (q : X ⟶ Y)
    [Surjective q.left] [IsSchemeTheoreticallyDominant q.left] [QuasiCompact q.left] :
    GeometricallyIntegral Y.hom := by
  have hclosed : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) IsIntegral :=
    ⟨fun e _ ↦ IsIntegral.of_isIso e.hom⟩
  rw [geometricallyIntegral_iff, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro L _ s
  let q_L : pullback X.hom s ⟶ pullback Y.hom s :=
    pullback.map X.hom s Y.hom s q.left (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id]; exact q.w.symm) (by simp)
  have hpb_qL : IsPullback q_L (pullback.fst X.hom s) (pullback.fst Y.hom s) q.left := by
    have houter : IsPullback
        (q_L ≫ pullback.snd Y.hom s)
        (pullback.fst X.hom s)
        s
        (q.left ≫ Y.hom) := by
      have hcond : q_L ≫ pullback.snd Y.hom s = pullback.snd X.hom s := by
        simp [q_L]
      rw [hcond, q.w]
      exact (IsPullback.of_hasPullback X.hom s).flip
    have hcomm : q_L ≫ pullback.fst Y.hom s = pullback.fst X.hom s ≫ q.left := by
      simp [q_L]
    exact IsPullback.of_right houter hcomm (IsPullback.of_hasPullback Y.hom s).flip
  have hsurj_qL : Surjective q_L := MorphismProperty.of_isPullback hpb_qL.flip inferInstance
  have hdom_qL : IsSchemeTheoreticallyDominant q_L :=
    IsSchemeTheoreticallyDominant.of_isPullback hpb_qL.flip
  have hqc_qL : QuasiCompact q_L := MorphismProperty.of_isPullback hpb_qL.flip inferInstance
  have hint_XL : IsIntegral (pullback X.hom s) :=
    pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral L s
  have hirr_YL : IrreducibleSpace ↥(pullback Y.hom s) :=
    q_L.surjective.irreducibleSpace q_L.continuous
  have hred_YL : IsReduced (pullback Y.hom s) :=
    IsSchemeTheoreticallyDominant.isReduced q_L
  exact isIntegral_of_irreducibleSpace_of_isReduced (pullback Y.hom s)

private lemma grpObj_of_image_factorization {K : Type u} [Field K]
    {A : AbelianVariety K} (ψ : A ⟶ A) (C_over : Over (Spec (.of K)))
    (q_over : A.toOver ⟶ C_over) (i_over : C_over ⟶ A.toOver)
    [IsClosedImmersion i_over.left]
    [IsSchemeTheoreticallyDominant q_over.left] [QuasiCompact q_over.left]
    (hqi : q_over ≫ i_over = Hom.toOverHom ψ)
    (hker : i_over.left.ker = (Hom.toSchemeHom ψ).ker) :
    ∃ hG : GrpObj C_over,
      @IsMonHom _ _ _ C_over A.toOver hG.toMonObj inferInstance i_over := by
  open scoped CategoryTheory.MonObj in
  have he : i_over.left.ker ≤ η[A.toOver].left.ker := by
    have h1 : η[A.toOver].left ≫ Hom.toSchemeHom ψ = η[A.toOver].left :=
      congrArg Over.Hom.left (Hom.one_hom ψ)
    rw [hker, ← h1]
    exact Scheme.Hom.le_ker_comp η[A.toOver].left (Hom.toSchemeHom ψ)
  open scoped CategoryTheory.MonObj in
  have hm : i_over.left.ker ≤ ((i_over ⊗ₘ i_over) ≫ μ[A.toOver]).left.ker := by
    have hdom_qq : IsSchemeTheoreticallyDominant (q_over ⊗ₘ q_over).left :=
      isSchemeTheoreticallyDominant_tensorHom_left q_over
    have hmul :
        (q_over ⊗ₘ q_over).left ≫ ((i_over ⊗ₘ i_over) ≫ μ[A.toOver]).left =
          μ[A.toOver].left ≫ Hom.toSchemeHom ψ := by
      rw [← Over.comp_left, tensorHom_comp_tensorHom_assoc, hqi,
        ← Hom.mul_hom ψ, Over.comp_left]
    rw [hker, ← ker_comp_of_isSchemeTheoreticallyDominant (q_over ⊗ₘ q_over).left, hmul]
    exact Scheme.Hom.le_ker_comp μ[A.toOver].left (Hom.toSchemeHom ψ)
  open scoped CategoryTheory.MonObj in
  have hj : i_over.left.ker ≤ (i_over ≫ ι[A.toOver]).left.ker := by
    have hinv : q_over.left ≫ (i_over ≫ ι[A.toOver]).left =
        ι[A.toOver].left ≫ Hom.toSchemeHom ψ := by
      rw [← Over.comp_left, ← Category.assoc, hqi, ← Hom.inv_hom ψ, Over.comp_left]
    rw [hker, ← ker_comp_of_isSchemeTheoreticallyDominant q_over.left, hinv]
    exact Scheme.Hom.le_ker_comp ι[A.toOver].left (Hom.toSchemeHom ψ)
  exact ⟨TauCeti.GroupScheme.grpObjOfClosedImmersion i_over he hm hj,
    TauCeti.GroupScheme.isMonHom_grpObjOfClosedImmersion i_over he hm hj⟩

private lemma mono_of_isClosedImmersion {K : Type u} [Field K]
    {X Y : AbelianVariety K} (f : X ⟶ Y) (hf : IsClosedImmersion (Hom.toSchemeHom f)) :
    Mono f := by
  refine ⟨fun {W} g₁ g₂ hg ↦ Hom.ext ?_⟩
  have hg_sch : Hom.toSchemeHom g₁ ≫ Hom.toSchemeHom f =
      Hom.toSchemeHom g₂ ≫ Hom.toSchemeHom f := by
    simpa only [Hom.toSchemeHom_comp] using congrArg Hom.toSchemeHom hg
  exact (cancel_mono (Hom.toSchemeHom f)).mp hg_sch

private lemma isIsogeny_prod_mul_of_retraction {K : Type u} [Field K]
    {A B C : AbelianVariety K} (ι : B ⟶ A) (r : A ⟶ B)
    (j : C ⟶ A) (q : A ⟶ C) [Mono j] [IsReduced C.toScheme]
    [IsDominant (Hom.toSchemeHom q)] {M : ℕ} (hM : 0 < M)
    (hιr : ι ≫ r = mulBy B M)
    (hιψ : ι ≫ (q ≫ j) = 1)
    (hψr : (q ≫ j) ≫ r = 1)
    (hψψ : (q ≫ j) ≫ (q ≫ j) = (q ≫ j) ≫ mulBy A M)
    (hsplit : (r ≫ ι) * (q ≫ j) = mulBy A M) :
    IsIsogeny ((prod.fst B C ≫ ι) * (prod.snd B C ≫ j)) := by
  have hepi_q : ∀ {D : AbelianVariety K} {g₁ g₂ : C ⟶ D}, q ≫ g₁ = q ≫ g₂ → g₁ = g₂ := by
    intro D g₁ g₂ hg
    apply Hom.ext
    have hg_sch : Hom.toSchemeHom q ≫ Hom.toSchemeHom g₁ =
        Hom.toSchemeHom q ≫ Hom.toSchemeHom g₂ := by
      simpa only [Hom.toSchemeHom_comp] using congrArg Hom.toSchemeHom hg
    exact ext_of_isDominant_of_isSeparated D.toOver.hom
      (by rw [Hom.toSchemeHom_comp_hom, Hom.toSchemeHom_comp_hom]) (Hom.toSchemeHom q) hg_sch
  have hjr : j ≫ r = 1 := by
    refine hepi_q ?_
    rw [← Category.assoc, hψr, Hom.comp_one]
  have hιq : ι ≫ q = 1 := by
    rw [← cancel_mono j, Category.assoc, hιψ, Hom.one_comp]
  have hjq : j ≫ q = mulBy C M := by
    refine hepi_q ?_
    rw [← cancel_mono j, Category.assoc, Category.assoc, ← Category.assoc q, hψψ,
      Category.assoc, Category.assoc, mulBy_comp M j]
  let α : A ⟶ B.prod C := prod.lift r q
  let Φ : B.prod C ⟶ A := (prod.fst B C ≫ ι) * (prod.snd B C ≫ j)
  have hαΦ : α ≫ Φ = mulBy A M := by
    simp only [α, Φ, Hom.comp_mul, ← Category.assoc, prod.lift_fst, prod.lift_snd, hsplit]
  have hΦα : Φ ≫ α = mulBy (B.prod C) M := by
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, mulBy_comp]
      simp only [Φ, Hom.mul_comp, Category.assoc, hιr, hjr, Hom.comp_one, mul_one]
    · rw [Category.assoc, prod.lift_snd, mulBy_comp]
      simp only [Φ, Hom.mul_comp, Category.assoc, hιq, hjq, Hom.comp_one, one_mul]
  have hM_ne : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM.ne'
  have hisog_A : IsIsogeny (mulBy A M) :=
    (PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_and_degree_mulBy A hM_ne).1
  have hisog_BC : IsIsogeny (mulBy (B.prod C) M) :=
    (PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_and_degree_mulBy (B.prod C) hM_ne).1
  have hsurj_Φ : Surjective (Hom.toSchemeHom Φ) := by
    have hsurj_comp : Surjective (Hom.toSchemeHom α ≫ Hom.toSchemeHom Φ) := by
      rw [← Hom.toSchemeHom_comp, hαΦ]
      exact hisog_A.surjective
    exact Surjective.of_comp (f := Hom.toSchemeHom α) (g := Hom.toSchemeHom Φ)
  have hfin_Φ : IsFinite (Hom.toSchemeHom Φ) := by
    have hfin_comp : IsFinite (Hom.toSchemeHom Φ ≫ Hom.toSchemeHom α) := by
      rw [← Hom.toSchemeHom_comp, hΦα]
      exact hisog_BC.isFinite
    exact IsFinite.of_comp (Hom.toSchemeHom Φ) (Hom.toSchemeHom α)
  exact (isIsogeny_iff Φ).mpr ⟨hfin_Φ, hsurj_Φ⟩

end Helpers

section ImageComplement

/-- **Scheme-theoretic image complement from an up-to-isogeny retraction.**
Let `ι : B ⟶ A` be a homomorphism of abelian varieties over a field `K` whose underlying scheme
morphism is a closed immersion. If `r : A ⟶ B` satisfies `ι ≫ r = mulBy B M` for some positive
natural number `0 < M`, then there exist an abelian variety `C` over `K` and a homomorphism
`j : C ⟶ A` whose underlying scheme morphism is a closed immersion such that the addition map
`(prod.fst B C ≫ ι) * (prod.snd B C ≫ j) : B.prod C ⟶ A` is an isogeny. -/
theorem exists_isogenyComplement_of_comp_eq_mulBy {K : Type u} [Field K]
    {A B : AbelianVariety K} (ι : B ⟶ A)
    (hι : IsClosedImmersion (Hom.toSchemeHom ι))
    (r : A ⟶ B) {M : ℕ} (hM : 0 < M)
    (hιr : ι ≫ r = mulBy B M) :
    ∃ (C : AbelianVariety K) (j : C ⟶ A),
      IsClosedImmersion (Hom.toSchemeHom j) ∧
      IsIsogeny ((prod.fst B C ≫ ι) * (prod.snd B C ≫ j)) := by
  -- Step 1: Algebraic identities for `ψ = [M]_A * (r ≫ ι)⁻¹`, using `Mono ι` from `hι`.
  have hmono_ι : Mono ι := mono_of_isClosedImmersion ι hι
  let ψ : A ⟶ A := mulBy A M * (r ≫ ι)⁻¹
  have hιψ : ι ≫ ψ = 1 := by
    simp only [ψ, Hom.comp_mul, Hom.comp_inv, ← Category.assoc, hιr, mulBy_comp, mul_inv_cancel]
  have hψr : ψ ≫ r = 1 := by
    rw [← cancel_mono ι, Category.assoc, Hom.one_comp]
    have hri : r ≫ ι ≫ r ≫ ι = mulBy A M ≫ r ≫ ι := by
      rw [← Category.assoc ι, hιr, ← Category.assoc, ← mulBy_comp, Category.assoc]
    simp only [ψ, Hom.mul_comp, Hom.inv_comp, Category.assoc, hri, mul_inv_cancel]
  have hψψ : ψ ≫ ψ = ψ ≫ mulBy A M := by
    calc
      ψ ≫ ψ = ψ ≫ (mulBy A M * (r ≫ ι)⁻¹) := rfl
      _ = (ψ ≫ mulBy A M) * ((ψ ≫ r) ≫ ι)⁻¹ := by
        simp only [Hom.comp_mul, Hom.comp_inv, Category.assoc]
      _ = ψ ≫ mulBy A M := by
        rw [hψr, Hom.one_comp, inv_one, mul_one]
  -- Step 2: Scheme-theoretic image factorization `f = q_sch ≫ j_sch`.
  let f : A.toScheme ⟶ A.toScheme := Hom.toSchemeHom ψ
  let j_sch : f.image ⟶ A.toScheme := f.imageι
  let q_sch : A.toScheme ⟶ f.image := f.toImage
  have hqj_sch : q_sch ≫ j_sch = f := f.toImage_imageι
  have hsurj_q : Surjective q_sch :=
    ⟨f.toImage_surjective_of_isClosed_range f.isClosedMap.isClosed_range⟩
  -- Step 3: Over-category carrier `C_over`, properness, geometric integrality, and group law.
  let C_over : Over (Spec (.of K)) := Over.mk (j_sch ≫ A.toOver.hom)
  let i_over : C_over ⟶ A.toOver := Over.homMk j_sch rfl
  let q_over : A.toOver ⟶ C_over := Over.homMk q_sch (by
    dsimp [C_over]
    rw [← Category.assoc, hqj_sch, Hom.toSchemeHom_comp_hom])
  have hqi_over : q_over ≫ i_over = Hom.toOverHom ψ := Over.OverMorphism.ext hqj_sch
  have hci_i : IsClosedImmersion i_over.left := by
    change IsClosedImmersion j_sch
    infer_instance
  have hdom_q : IsSchemeTheoreticallyDominant q_over.left := by
    change IsSchemeTheoreticallyDominant q_sch
    infer_instance
  have hqc_q : QuasiCompact q_over.left := by
    change QuasiCompact q_sch
    infer_instance
  have hsurj_q_over : Surjective q_over.left := hsurj_q
  have hprop_C : IsProper C_over.hom := by
    change IsProper (j_sch ≫ A.toOver.hom)
    infer_instance
  have hgi_C : GeometricallyIntegral C_over.hom :=
    geometricallyIntegral_of_surjective_isSchemeTheoreticallyDominant q_over
  have hker_i : i_over.left.ker = f.ker := by
    change f.ker.subschemeι.ker = f.ker
    exact f.ker.ker_subschemeι
  obtain ⟨hGrpC, hMon_i⟩ := grpObj_of_image_factorization ψ C_over q_over i_over hqi_over hker_i
  -- Step 4: Construct `C : AbelianVariety K` and homomorphisms `j : C ⟶ A`, `q : A ⟶ C`.
  let C : AbelianVariety K :=
    { toOver := C_over
      grpObj := hGrpC
      isProper := hprop_C
      geometricallyIntegral := hgi_C }
  have hj_one : (MonObj.one : 𝟙_ _ ⟶ C.toOver) ≫ i_over = MonObj.one :=
    hMon_i.one_hom
  have hq_one : (MonObj.one : 𝟙_ _ ⟶ A.toOver) ≫ q_over = MonObj.one := by
    have hmono : Mono i_over := Over.mono_of_mono_left i_over
    rw [← cancel_mono i_over, Category.assoc, hqi_over, Hom.one_hom ψ, hj_one]
  let j : C ⟶ A := (Hom.equivPointed C A).symm ⟨i_over, hj_one⟩
  let q : A ⟶ C := (Hom.equivPointed A C).symm ⟨q_over, hq_one⟩
  have hj_toScheme : Hom.toSchemeHom j = j_sch := by
    change (Hom.toOverHom j).left = j_sch
    rw [Hom.toOverHom_equivPointed_symm_apply]
    rfl
  have hq_toScheme : Hom.toSchemeHom q = q_sch := by
    change (Hom.toOverHom q).left = q_sch
    rw [Hom.toOverHom_equivPointed_symm_apply]
    rfl
  have hci_j : IsClosedImmersion (Hom.toSchemeHom j) := by
    rw [hj_toScheme]
    infer_instance
  have hqj : q ≫ j = ψ := by
    apply Hom.toOverHom_injective
    rw [Hom.toOverHom_comp, Hom.toOverHom_equivPointed_symm_apply,
      Hom.toOverHom_equivPointed_symm_apply, hqi_over]
  have hmono_j : Mono j := mono_of_isClosedImmersion j hci_j
  have hred_C : IsReduced C.toScheme := IsSchemeTheoreticallyDominant.isReduced q_sch
  have hdom_q_hom : IsDominant (Hom.toSchemeHom q) := by
    rw [hq_toScheme]
    infer_instance
  have hsplit : (r ≫ ι) * (q ≫ j) = mulBy A M := by
    rw [hqj]
    dsimp only [ψ]
    rw [mul_comm (r ≫ ι), inv_mul_cancel_right]
  refine ⟨C, j, hci_j, isIsogeny_prod_mul_of_retraction ι r j q hM hιr
    (by rwa [hqj]) (by rwa [hqj]) (by rwa [hqj]) hsplit⟩

end ImageComplement

end

end TauCeti.AlgebraicGeometry.AbelianVariety
