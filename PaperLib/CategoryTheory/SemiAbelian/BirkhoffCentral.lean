module

public import PaperLib.CategoryTheory.RegularCategory.NormalSubobject
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono

/-!
# Birkhoff Subcategories and Janelidze--Kelly Categorical Galois Theory of Central Extensions

This module develops regular pushouts of regular epimorphisms in Barr-exact Bourn-protomodular
categories, Birkhoff subcategories, and the Janelidze--Kelly Galois theory of trivial, central,
and normal extensions relative to a Birkhoff subcategory.

## Main declarations
- `CategoryTheory.IsBarrExact.isRegularPushout_of_isPushout_of_isBournProtomodular`: in any
  Barr-exact Bourn-protomodular category, pushouts of regular epimorphisms along regular
  epimorphisms are regular pushouts.
- `CategoryTheory.ObjectProperty.IsClosedUnderRegularQuotients`,
  `CategoryTheory.ObjectProperty.IsBirkhoff`: closure under regular quotients and Birkhoff
  subcategories.
- `CategoryTheory.ObjectProperty.reflectiveOfQuotient`,
  `CategoryTheory.ObjectProperty.IsBirkhoff.isRegularEpi_unit`,
  `CategoryTheory.ObjectProperty.IsBirkhoff.isRegularPushout_unit`: reflector constructor from
  universal quotients, regular epimorphic units, and regular pushout naturality squares.
- `CategoryTheory.IsTrivialExtension`, `CategoryTheory.IsCentralExtension`,
  `CategoryTheory.IsNormalExtension`, `CategoryTheory.isCentralExtension_iff_isNormalExtension`:
  Janelidze--Kelly trivial, central, and normal extensions, pullback stability, joint-monomorphism
  and kernel-intersection characterizations, and the Janelidze--Kelly equivalence between central
  and normal extensions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CategoryTheory
universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc

section RegularPushoutsOfPushouts
variable {C : Type u} [Category.{v} C]

private lemma bourn_isIso_of_mono_of_fac' [HasPullbacks C] (hB : IsBournProtomodular C)
    {E B M : C} (f : E ⟶ B) (Q : PtCat B) (m : M ⟶ Q.obj) [Mono m]
    (s' : B ⟶ M) (hs : s' ≫ m = Q.s) (k' : pullback Q.p f ⟶ M)
    (hk : k' ≫ m = pullback.fst Q.p f) : IsIso m := by
  let P : PtCat B := ⟨M, m ≫ Q.p, s', by rw [← assoc, hs, Q.sec]⟩
  let u : P ⟶ Q := ⟨m, rfl, hs⟩
  have : (PtCat.pullback f).ReflectsIsomorphisms := isBournProtomodular_iff.mp hB f
  let uPb : pullback P.p f ⟶ pullback Q.p f := ((PtCat.pullback f).map u).hom
  let invPb : pullback Q.p f ⟶ pullback P.p f :=
    pullback.lift k' (pullback.snd Q.p f) (by dsimp [P]; rw [← assoc, hk, pullback.condition])
  have h1 : uPb ≫ invPb = 𝟙 _ := pullback.hom_ext
    ((cancel_mono m).mp <| by
      calc ((uPb ≫ invPb) ≫ pullback.fst P.p f) ≫ m
        _ = uPb ≫ (invPb ≫ pullback.fst P.p f) ≫ m := by simp only [assoc]
        _ = uPb ≫ pullback.fst Q.p f := by dsimp [invPb]; rw [pullback.lift_fst, hk]
        _ = (𝟙 (pullback P.p f) ≫ pullback.fst P.p f) ≫ m := by dsimp [uPb, u]; simp)
    (by dsimp [uPb, invPb]; simp)
  have h2 : invPb ≫ uPb = 𝟙 _ := pullback.hom_ext
    (by dsimp [uPb, invPb, u]; simp [hk])
    (by dsimp [uPb, invPb]; simp)
  have : IsIso ((PtCat.pullback f).map u).hom := ⟨⟨invPb, h1, h2⟩⟩
  have : IsIso ((PtCat.pullback f).map u) := PtCat.isIso_of_isIso_hom _
  exact (PtCat.isIso_iff_isIso_hom u).mp (isIso_of_reflects_iso u (PtCat.pullback f))

private lemma bourn_prod_factor' [HasFiniteLimits C] (hB : IsBournProtomodular C)
    {E B X R : C} (f : E ⟶ B) (Q : PtCat B) (φ : Q.obj ⟶ Limits.prod X X)
    {r₀ r₁ : R ⟶ X} (hmono : Mono (Limits.prod.lift r₀ r₁))
    (sR : B ⟶ R) (hsR : Q.s ≫ φ = sR ≫ Limits.prod.lift r₀ r₁)
    (kR : pullback Q.p f ⟶ R) (hkR : pullback.fst Q.p f ≫ φ = kR ≫ Limits.prod.lift r₀ r₁) :
    ∃ d : Q.obj ⟶ R, d ≫ r₀ = φ ≫ Limits.prod.fst ∧ d ≫ r₁ = φ ≫ Limits.prod.snd := by
  let m := pullback.fst φ (Limits.prod.lift r₀ r₁)
  have : Mono m := pullback.fst_of_mono
  have : IsIso m := bourn_isIso_of_mono_of_fac' hB f Q m (pullback.lift Q.s sR hsR)
    (pullback.lift_fst _ _ _) (pullback.lift (pullback.fst Q.p f) kR hkR) (pullback.lift_fst _ _ _)
  let d : Q.obj ⟶ R := inv m ≫ pullback.snd φ (Limits.prod.lift r₀ r₁)
  have hd : d ≫ Limits.prod.lift r₀ r₁ = φ := by
    dsimp [d, m]; rw [assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨d, by simpa only [assoc, Limits.prod.lift_fst] using hd =≫ Limits.prod.fst,
    by simpa only [assoc, Limits.prod.lift_snd] using hd =≫ Limits.prod.snd⟩

private lemma isInternalEqRel_of_refl [HasFiniteLimits C] (hB : IsBournProtomodular C) {R X : C}
    {r₀ r₁ : R ⟶ X} (hmono : Mono (Limits.prod.lift r₀ r₁)) {δ : X ⟶ R}
    (hδ₀ : δ ≫ r₀ = 𝟙 X) (hδ₁ : δ ≫ r₁ = 𝟙 X) : IsInternalEqRel r₀ r₁ := by
  rw [isInternalEqRel_iff]
  let Qsym : PtCat R := ⟨pullback r₀ r₀, pullback.fst r₀ r₀,
    pullback.lift (𝟙 R) (𝟙 R) rfl, pullback.lift_fst _ _ _⟩
  obtain ⟨dsym, hdsym₀, hdsym₁⟩ := bourn_prod_factor' hB δ Qsym
    (Limits.prod.lift (pullback.fst r₀ r₀ ≫ r₁) (pullback.snd r₀ r₀ ≫ r₁)) hmono (r₁ ≫ δ)
    (Limits.prod.hom_ext (by dsimp [Qsym]; simp [hδ₀]) (by dsimp [Qsym]; simp [hδ₁]))
    (pullback.fst Qsym.p δ ≫ pullback.snd r₀ r₀)
    (Limits.prod.hom_ext
      (by
        have hc1 : pullback.fst Qsym.p δ ≫ pullback.fst r₀ r₀ = pullback.snd Qsym.p δ ≫ δ :=
          pullback.condition
        dsimp [Qsym] at hc1 ⊢; simp only [assoc, Limits.prod.lift_fst]
        rw [← assoc, hc1, assoc, hδ₁, comp_id, ← pullback.condition, ← assoc, hc1, assoc, hδ₀,
          comp_id])
      (by dsimp [Qsym]; simp))
  let Qtr : PtCat R := ⟨pullback r₁ r₀, pullback.fst r₁ r₀,
    pullback.lift (𝟙 R) (r₁ ≫ δ) (by rw [id_comp, assoc, hδ₀, comp_id]), pullback.lift_fst _ _ _⟩
  obtain ⟨dtr, hdtr₀, hdtr₁⟩ := bourn_prod_factor' hB δ Qtr
    (Limits.prod.lift (pullback.fst r₁ r₀ ≫ r₀) (pullback.snd r₁ r₀ ≫ r₁)) hmono (𝟙 R)
    (Limits.prod.hom_ext (by dsimp [Qtr]; simp) (by dsimp [Qtr]; simp [hδ₁]))
    (pullback.fst Qtr.p δ ≫ pullback.snd r₁ r₀)
    (Limits.prod.hom_ext
      (by
        have hc1 : pullback.fst Qtr.p δ ≫ pullback.fst r₁ r₀ = pullback.snd Qtr.p δ ≫ δ :=
          pullback.condition
        dsimp [Qtr] at hc1 ⊢; simp only [assoc, Limits.prod.lift_fst]
        rw [← assoc, hc1, assoc, hδ₀, comp_id, ← pullback.condition, ← assoc, hc1, assoc, hδ₁,
          comp_id])
      (by dsimp [Qtr]; simp))
  exact ⟨fun W u v hu₀ hu₁ ↦ (cancel_mono (Limits.prod.lift r₀ r₁)).mp
      (Limits.prod.hom_ext (by simp [hu₀]) (by simp [hu₁])), ⟨δ, hδ₀, hδ₁⟩,
    ⟨pullback.lift (𝟙 R) (r₀ ≫ δ) (by rw [id_comp, assoc, hδ₀, comp_id]) ≫ dsym,
      by simp [hdsym₀], by simp [hdsym₁, hδ₁]⟩,
    fun W a b hab ↦ ⟨pullback.lift a b hab ≫ dtr, by simp [hdtr₀], by simp [hdtr₁]⟩⟩

/-- In a Barr-exact Bourn-protomodular category `C`, every pushout square `(q₁, q₂, i₁, i₂)` of
regular epimorphisms `q₁ : A ⟶ Q₁` and `q₂ : A ⟶ Q₂` is a regular pushout. -/
theorem IsBarrExact.isRegularPushout_of_isPushout_of_isBournProtomodular (hExact : IsBarrExact C)
    (hB : ∀ [HasPullbacks C], IsBournProtomodular C) {A Q₁ Q₂ P : C}
    {q₁ : A ⟶ Q₁} {q₂ : A ⟶ Q₂} {i₁ : Q₁ ⟶ P} {i₂ : Q₂ ⟶ P}
    [hq₁ : IsRegularEpi q₁] [hq₂ : IsRegularEpi q₂] (hpo : IsPushout q₁ q₂ i₁ i₂) :
    IsRegularPushout q₁ q₂ i₁ i₂ := by
  have : Regular C := hExact.regular
  have hi₁ : IsRegularEpi i₁ := ⟨⟨regularOfIsPushoutSndOfRegular
    (IsRegularEpi.getStruct q₂) hpo.w hpo.isColimit⟩⟩
  have hi₂ : IsRegularEpi i₂ := ⟨⟨regularOfIsPushoutFstOfRegular
    (IsRegularEpi.getStruct q₁) hpo.w hpo.isColimit⟩⟩
  rw [isRegularPushout_iff_of_hasPullback]
  refine ⟨hpo.w, hq₁, hq₂, hi₁, hi₂, ?_⟩
  let r₁₀ := pullback.fst q₁ q₁; let r₁₁ := pullback.snd q₁ q₁
  let r₂₀ := pullback.fst q₂ q₂; let r₂₁ := pullback.snd q₂ q₂
  let δ₁ : A ⟶ pullback q₁ q₁ := pullback.lift (𝟙 A) (𝟙 A) rfl
  let δ₂ : A ⟶ pullback q₂ q₂ := pullback.lift (𝟙 A) (𝟙 A) rfl
  let S := pullback r₁₁ r₂₀
  let φ := Limits.prod.lift (pullback.fst r₁₁ r₂₀ ≫ r₁₀) (pullback.snd r₁₁ r₂₀ ≫ r₂₁)
  let fac := Regular.strongEpiMonoFactorisation φ
  let t₀ := fac.m ≫ Limits.prod.fst; let t₁ := fac.m ≫ Limits.prod.snd
  have hmono_t : Mono (Limits.prod.lift t₀ t₁) := by
    have heq : Limits.prod.lift t₀ t₁ = fac.m := Limits.prod.hom_ext (by simp [t₀]) (by simp [t₁])
    exact heq ▸ fac.m_mono
  let δS : A ⟶ S := pullback.lift δ₁ δ₂ (by simp [δ₁, δ₂, r₁₁, r₂₀])
  have hδt₀ : (δS ≫ fac.e) ≫ t₀ = 𝟙 A := by
    dsimp [t₀, δS, φ]; rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_fst]; simp [δ₁, r₁₀]
  have hδt₁ : (δS ≫ fac.e) ≫ t₁ = 𝟙 A := by
    dsimp [t₁, δS, φ]; rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_snd]; simp [δ₂, r₂₁]
  obtain ⟨_, f₀, hkp₀⟩ := hExact.exists_isKernelPair (isInternalEqRel_of_refl hB hmono_t hδt₀ hδt₁)
  obtain ⟨hcoeq, hkpπ⟩ :=
    ((isEffectiveEqRel_iff t₀ t₁).mpr ⟨_, f₀, hkp₀⟩).hasCoequalizer_and_isKernelPair
  let π := @coequalizer.π _ _ _ _ t₀ t₁ hcoeq
  have : IsRegularEpi π := ⟨⟨@coequalizerRegular _ _ _ _ t₀ t₁ hcoeq⟩⟩
  have : Epi fac.e := (IsRegularEpi.getStruct fac.e).epi
  have : Epi q₁ := hq₁.regularEpi.some.epi; have : Epi i₁ := hi₁.regularEpi.some.epi
  have : Epi π := ‹IsRegularEpi π›.regularEpi.some.epi
  let j₁ : pullback q₁ q₁ ⟶ S := pullback.lift (𝟙 _) (r₁₁ ≫ δ₂) (by simp [δ₂, r₂₀])
  let j₂ : pullback q₂ q₂ ⟶ S := pullback.lift (r₂₀ ≫ δ₁) (𝟙 _) (by simp [δ₁, r₁₁])
  have hj₁₀ : (j₁ ≫ fac.e) ≫ t₀ = r₁₀ := by
    dsimp [t₀, j₁, φ]
    rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_fst, pullback.lift_fst_assoc, id_comp]
  have hj₁₁ : (j₁ ≫ fac.e) ≫ t₁ = r₁₁ := by
    dsimp [t₁, j₁, φ]; rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_snd]; simp [δ₂, r₂₁]
  have hj₂₀ : (j₂ ≫ fac.e) ≫ t₀ = r₂₀ := by
    dsimp [t₀, j₂, φ]; rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_fst]; simp [δ₁, r₁₀]
  have hj₂₁ : (j₂ ≫ fac.e) ≫ t₁ = r₂₁ := by
    dsimp [t₁, j₂, φ]
    rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_snd, pullback.lift_snd_assoc, id_comp]
  let hc₁ :=
    (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct q₁)).isColimitCoforkOfIsPullback
      (IsKernelPair.of_hasPullback q₁)
  let hc₂ :=
    (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct q₂)).isColimitCoforkOfIsPullback
      (IsKernelPair.of_hasPullback q₂)
  let i₁' := hc₁.desc (Cofork.ofπ π (by
    calc r₁₀ ≫ π = ((j₁ ≫ fac.e) ≫ t₀) ≫ π := congrArg (· ≫ π) hj₁₀.symm
      _ = (j₁ ≫ fac.e) ≫ t₀ ≫ π := by rw [assoc]
      _ = (j₁ ≫ fac.e) ≫ t₁ ≫ π := by rw [@coequalizer.condition _ _ _ _ t₀ t₁ hcoeq]
      _ = ((j₁ ≫ fac.e) ≫ t₁) ≫ π := by simp only [assoc]
      _ = r₁₁ ≫ π := congrArg (· ≫ π) hj₁₁))
  let i₂' := hc₂.desc (Cofork.ofπ π (by
    calc r₂₀ ≫ π = ((j₂ ≫ fac.e) ≫ t₀) ≫ π := congrArg (· ≫ π) hj₂₀.symm
      _ = (j₂ ≫ fac.e) ≫ t₀ ≫ π := by rw [assoc]
      _ = (j₂ ≫ fac.e) ≫ t₁ ≫ π := by rw [@coequalizer.condition _ _ _ _ t₀ t₁ hcoeq]
      _ = ((j₂ ≫ fac.e) ≫ t₁) ≫ π := by simp only [assoc]
      _ = r₂₁ ≫ π := congrArg (· ≫ π) hj₂₁))
  have hi₁' : q₁ ≫ i₁' = π := Cofork.IsColimit.π_desc hc₁
  have hi₂' : q₂ ≫ i₂' = π := Cofork.IsColimit.π_desc hc₂
  have he₀ : fac.e ≫ t₀ = pullback.fst r₁₁ r₂₀ ≫ r₁₀ := by
    dsimp [t₀, φ]; rw [← assoc, fac.fac, Limits.prod.lift_fst]
  have he₁ : fac.e ≫ t₁ = pullback.snd r₁₁ r₂₀ ≫ r₂₁ := by
    dsimp [t₁, φ]; rw [← assoc, fac.fac, Limits.prod.lift_snd]
  have hs : t₀ ≫ (q₁ ≫ i₁) = t₁ ≫ (q₁ ≫ i₁) := by
    rw [← cancel_epi fac.e, ← assoc fac.e t₀, he₀, ← assoc fac.e t₁, he₁]
    calc (pullback.fst r₁₁ r₂₀ ≫ r₁₀) ≫ q₁ ≫ i₁
      _ = (pullback.fst r₁₁ r₂₀ ≫ r₁₁) ≫ q₂ ≫ i₂ := by
          dsimp [r₁₀, r₁₁]
          rw [assoc, pullback.condition_assoc, hpo.w, assoc]
      _ = (pullback.snd r₁₁ r₂₀ ≫ r₂₁) ≫ q₁ ≫ i₁ := by
          rw [pullback.condition (f := r₁₁) (g := r₂₀)]
          dsimp [r₂₀, r₂₁]
          rw [assoc, pullback.condition_assoc, ← hpo.w, assoc]
  let uP := @coequalizer.desc _ _ _ _ t₀ t₁ hcoeq _ (q₁ ≫ i₁) hs
  have huP : π ≫ uP = q₁ ≫ i₁ := @coequalizer.π_desc _ _ _ _ t₀ t₁ hcoeq _ (q₁ ≫ i₁) hs
  let eP : @coequalizer _ _ _ _ t₀ t₁ hcoeq ≅ P :=
    { hom := uP, inv := hpo.desc i₁' i₂' (hi₁'.trans hi₂'.symm)
      hom_inv_id := (cancel_epi π).mp (by rw [← assoc, huP, assoc, hpo.inl_desc, hi₁', comp_id])
      inv_hom_id := (cancel_epi i₁).mp ((cancel_epi q₁).mp
        (by rw [← assoc i₁, hpo.inl_desc, ← assoc, hi₁', huP, comp_id])) }
  have hkpDiag : IsKernelPair (q₁ ≫ i₁) t₀ t₁ :=
    hkpπ.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) eP
      (by simp) (by simp) (by simpa [eP] using huP) (by simpa [eP] using huP)
  let l := pullback.lift q₂ q₁ hpo.w.symm; let m : S ⟶ A := pullback.fst r₁₁ r₂₀ ≫ r₁₁
  let k₁ : fac.I ⟶ pullback i₂ (q₁ ≫ i₁) :=
    pullback.lift (t₁ ≫ q₂) t₀ (by rw [assoc, ← hpo.w, ← hkpDiag.w])
  have : IsRegularEpi k₁ := Regular.regularEpiIsStableUnderBaseChange.of_isPullback
    (IsPullback.of_bot (by
      have hr : k₁ ≫ pullback.snd i₂ (q₁ ≫ i₁) = t₀ := by simp [k₁]
      rw [hr, ← hpo.w]; exact hkpDiag.flip)
      (by simp [k₁]) (IsPullback.of_hasPullback i₂ (q₁ ≫ i₁))) hq₂
  let k₂ : pullback i₂ (q₁ ≫ i₁) ⟶ pullback i₂ i₁ :=
    pullback.lift (pullback.fst i₂ (q₁ ≫ i₁)) (pullback.snd i₂ (q₁ ≫ i₁) ≫ q₁)
      (by rw [assoc, pullback.condition])
  have : IsRegularEpi k₂ := Regular.regularEpiIsStableUnderBaseChange.of_isPullback
    (IsPullback.of_bot (by
      have hr : k₂ ≫ pullback.fst i₂ i₁ = pullback.fst i₂ (q₁ ≫ i₁) := by simp [k₂]
      rw [hr]; exact (IsPullback.of_hasPullback i₂ (q₁ ≫ i₁)).flip)
      (by simp [k₂]) (IsPullback.of_hasPullback i₂ i₁).flip) hq₁
  have hml : m ≫ l = fac.e ≫ k₁ ≫ k₂ := pullback.hom_ext
    (by
      have hm₂ : m = pullback.snd r₁₁ r₂₀ ≫ r₂₀ := pullback.condition
      calc (m ≫ l) ≫ pullback.fst i₂ i₁
        _ = (pullback.snd r₁₁ r₂₀ ≫ r₂₁) ≫ q₂ := by
            simp only [l, hm₂, assoc, pullback.lift_fst]
            rw [pullback.condition (f := q₂) (g := q₂)]
        _ = (fac.e ≫ k₁ ≫ k₂) ≫ pullback.fst i₂ i₁ := by rw [← he₁]; simp [k₁, k₂])
    (by
      calc (m ≫ l) ≫ pullback.snd i₂ i₁
        _ = (pullback.fst r₁₁ r₂₀ ≫ r₁₀) ≫ q₁ := by
            simp only [l, m, assoc, pullback.lift_snd]
            rw [← pullback.condition (f := q₁) (g := q₁)]
        _ = (fac.e ≫ k₁ ≫ k₂) ≫ pullback.snd i₂ i₁ := by rw [← he₀]; simp [k₁, k₂])
  have : StrongEpi (m ≫ l) := hml ▸ strongEpi_comp fac.e (k₁ ≫ k₂)
  have : StrongEpi l := strongEpi_of_strongEpi m l
  exact isRegularEpi_of_strongEpi l

/-- In a semi-abelian category `C`, every pushout square `(q₁, q₂, i₁, i₂)` of regular epimorphisms
`q₁ : A ⟶ Q₁` and `q₂ : A ⟶ Q₂` is a regular pushout. -/
theorem IsSemiAbelian.isRegularPushout_of_isPushout [HasZeroMorphisms C] (hC : IsSemiAbelian C)
    {A Q₁ Q₂ P : C} {q₁ : A ⟶ Q₁} {q₂ : A ⟶ Q₂} {i₁ : Q₁ ⟶ P} {i₂ : Q₂ ⟶ P}
    [IsRegularEpi q₁] [IsRegularEpi q₂] (hpo : IsPushout q₁ q₂ i₁ i₂) :
    IsRegularPushout q₁ q₂ i₁ i₂ :=
  hC.isBarrExact.isRegularPushout_of_isPushout_of_isBournProtomodular
    (fun {_} ↦ hC.isHomological.isBournProtomodular) hpo

end RegularPushoutsOfPushouts

namespace ObjectProperty

section BirkhoffSubcategories
variable {C : Type u} [Category.{v} C]

/-- Given `P : ObjectProperty C`, `P` is closed under regular quotients if for any regular
epimorphism `f : X ⟶ Y`, `P X` implies `P Y`. -/
@[mk_iff]
class IsClosedUnderRegularQuotients (P : ObjectProperty C) : Prop where
  /-- Membership in `P` descends along regular epimorphisms. -/
  prop_of_isRegularEpi {X Y : C} (f : X ⟶ Y) [IsRegularEpi f] (hX : P X) : P Y

/-- If `P` is closed under regular quotients, `P` descends along any regular epimorphism. -/
lemma prop_of_isRegularEpi (P : ObjectProperty C) [P.IsClosedUnderRegularQuotients]
    {X Y : C} (f : X ⟶ Y) [IsRegularEpi f] (hX : P X) : P Y :=
  IsClosedUnderRegularQuotients.prop_of_isRegularEpi f hX

/-- Every object property closed under regular quotients is closed under isomorphisms. -/
instance (P : ObjectProperty C) [P.IsClosedUnderRegularQuotients] :
    P.IsClosedUnderIsomorphisms where
  of_iso e := by
    have : IsRegularEpi e.hom := ⟨⟨RegularEpi.ofIso e⟩⟩
    exact P.prop_of_isRegularEpi e.hom

/-- Every object property closed under quotients is closed under regular quotients. -/
instance (priority := 100) (P : ObjectProperty C) [P.IsClosedUnderQuotients] :
    P.IsClosedUnderRegularQuotients where
  prop_of_isRegularEpi f _ hX := by
    have : Epi f := (IsRegularEpi.getStruct f).epi
    exact P.prop_of_epi f hX

/-- The top object property `⊤` is closed under regular quotients. -/
instance : (⊤ : ObjectProperty C).IsClosedUnderRegularQuotients := inferInstance

/-- In a category with zero morphisms, `IsZero` is closed under regular quotients. -/
instance [HasZeroMorphisms C] : IsClosedUnderRegularQuotients (IsZero (C := C)) := inferInstance

/-- Construct a `Reflective P.ι` instance from an assignment of an epimorphic reflection
`η A : A ⟶ Q A` with `P (Q A)` to each `A : C` through which every morphism into `P` factors. -/
@[instance_reducible]
noncomputable def reflectiveOfQuotient (P : ObjectProperty C) (Q : C → C)
    (hQ : ∀ A, P (Q A)) (η : ∀ A, A ⟶ Q A) [hEpi : ∀ A, Epi (η A)]
    (hfac : ∀ ⦃A X : C⦄, P X → ∀ g : A ⟶ X, ∃ u : Q A ⟶ X, η A ≫ u = g) : Reflective P.ι := by
  let e (A : C) (X : P.FullSubcategory) : (⟨Q A, hQ A⟩ ⟶ X) ≃ (A ⟶ P.ι.obj X) :=
    { toFun := fun u ↦ η A ≫ u.hom
      invFun := fun g ↦ ObjectProperty.homMk (hfac X.property g).choose
      left_inv := fun u ↦ ObjectProperty.hom_ext P
        ((cancel_epi (η A)).mp (hfac X.property (η A ≫ u.hom)).choose_spec)
      right_inv := fun g ↦ (hfac X.property g).choose_spec }
  have he : ∀ (A : C) (X Y : P.FullSubcategory) (g : X ⟶ Y) (h : ⟨Q A, hQ A⟩ ⟶ X),
      e A Y (h ≫ g) = e A X h ≫ P.ι.map g := fun A _ _ g h ↦ (assoc (η A) h.hom g.hom).symm
  exact ⟨Adjunction.leftAdjointOfEquiv e he, Adjunction.adjunctionOfEquivLeft e he⟩

/-- Construct a `Reflective P.ι` instance from a normal subobject assignment `k : ∀ A, N A ⟶ A`
whose cokernel `cokernel.π (k A)` lies in `P` and annihilates `k A` under morphisms into `P`. -/
@[instance_reducible]
noncomputable def reflectiveOfNormalSubobject [HasZeroMorphisms C] (P : ObjectProperty C)
    (N : C → C) (k : ∀ A, N A ⟶ A) [∀ A, HasCokernel (k A)] (hQ : ∀ A, P (cokernel (k A)))
    (hker : ∀ ⦃A X : C⦄, P X → ∀ g : A ⟶ X, k A ≫ g = 0) : Reflective P.ι :=
  P.reflectiveOfQuotient (fun A ↦ cokernel (k A)) hQ (fun A ↦ cokernel.π (k A))
    (fun A _ hX g ↦ ⟨cokernel.desc (k A) g (hker hX g), cokernel.π_desc (k A) g (hker hX g)⟩)

/-- An object property `P : ObjectProperty C` defines a Birkhoff subcategory of `C` if its full
subcategory inclusion `P.ι` is reflective and `P` is closed under subobjects and regular quotients.
-/
def IsBirkhoff (P : ObjectProperty C) : Prop :=
  Nonempty (Reflective P.ι) ∧ P.IsClosedUnderSubobjects ∧ P.IsClosedUnderRegularQuotients

/-- Definitional characterization of `CategoryTheory.ObjectProperty.IsBirkhoff`. -/
@[simp, grind =]
lemma isBirkhoff_iff (P : ObjectProperty C) :
    P.IsBirkhoff ↔
      Nonempty (Reflective P.ι) ∧ P.IsClosedUnderSubobjects ∧ P.IsClosedUnderRegularQuotients :=
  Iff.rfl

/-- Extract a `Reflective P.ι` structure from `P.IsBirkhoff`. -/
@[instance_reducible]
noncomputable def IsBirkhoff.reflective {P : ObjectProperty C} (hP : P.IsBirkhoff) :
    Reflective P.ι := hP.1.some

/-- Every Birkhoff object property is closed under subobjects. -/
lemma IsBirkhoff.isClosedUnderSubobjects {P : ObjectProperty C} (hP : P.IsBirkhoff) :
    P.IsClosedUnderSubobjects := hP.2.1

/-- Every Birkhoff object property is closed under regular quotients. -/
lemma IsBirkhoff.isClosedUnderRegularQuotients {P : ObjectProperty C} (hP : P.IsBirkhoff) :
    P.IsClosedUnderRegularQuotients := hP.2.2

/-- Construct `P.IsBirkhoff` from subobject closure, regular-quotient closure, and a universal
epimorphic quotient assignment into `P`. -/
lemma IsBirkhoff.of_quotient {P : ObjectProperty C} [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderRegularQuotients] (Q : C → C) (hQ : ∀ A, P (Q A))
    (η : ∀ A, A ⟶ Q A) [∀ A, Epi (η A)]
    (hfac : ∀ ⦃A X : C⦄, P X → ∀ g : A ⟶ X, ∃ u : Q A ⟶ X, η A ≫ u = g) : P.IsBirkhoff :=
  ⟨⟨P.reflectiveOfQuotient Q hQ η hfac⟩, inferInstance, inferInstance⟩

/-- Construct `P.IsBirkhoff` from subobject closure, regular-quotient closure, and a universal
normal subobject assignment. -/
lemma IsBirkhoff.of_normalSubobject [HasZeroMorphisms C] {P : ObjectProperty C}
    [P.IsClosedUnderSubobjects] [P.IsClosedUnderRegularQuotients] (N : C → C)
    (k : ∀ A, N A ⟶ A) [∀ A, HasCokernel (k A)] (hQ : ∀ A, P (cokernel (k A)))
    (hker : ∀ ⦃A X : C⦄, P X → ∀ g : A ⟶ X, k A ≫ g = 0) : P.IsBirkhoff :=
  ⟨⟨P.reflectiveOfNormalSubobject N k hQ hker⟩, inferInstance, inferInstance⟩

/-- The top object property `⊤` is a Birkhoff subcategory of `C`. -/
lemma isBirkhoff_top : (⊤ : ObjectProperty C).IsBirkhoff :=
  IsBirkhoff.of_quotient id (fun _ ↦ trivial) (fun A ↦ 𝟙 A) (fun _ _ _ g ↦ ⟨g, id_comp g⟩)

/-- In a category with a zero object, `IsZero` is a Birkhoff subcategory of `C`. -/
lemma isBirkhoff_isZero [HasZeroMorphisms C] [HasZeroObject C] :
    IsBirkhoff (IsZero : ObjectProperty C) := by
  open ZeroObject in
  have : ∀ A : C, Epi (0 : A ⟶ (0 : C)) := fun _ ↦ ⟨fun _ _ _ ↦ (isZero_zero C).eq_of_src _ _⟩
  open ZeroObject in
  exact IsBirkhoff.of_quotient (P := (IsZero : ObjectProperty C)) (fun _ ↦ (0 : C))
    (fun _ ↦ isZero_zero C) (fun _ ↦ 0)
    (fun _ _ hX g ↦ ⟨0, by rw [comp_zero]; exact IsZero.eq_of_tgt hX 0 g⟩)

/-- In a regular category `C`, if `P` is a Birkhoff subcategory, then every component
`(reflectorAdjunction P.ι).unit.app A` of the reflection unit is a regular epimorphism. -/
theorem IsBirkhoff.isRegularEpi_unit [Regular C] {P : ObjectProperty C} (hP : P.IsBirkhoff)
    [Reflective P.ι] (A : C) : IsRegularEpi ((reflectorAdjunction P.ι).unit.app A) := by
  have := hP.isClosedUnderSubobjects
  let adj := reflectorAdjunction P.ι
  let fac := Regular.strongEpiMonoFactorisation (adj.unit.app A)
  let I' : P.FullSubcategory := ⟨fac.I, P.prop_of_mono fac.m ((reflector P.ι).obj A).property⟩
  let r : (reflector P.ι).obj A ⟶ I' := (adj.homEquiv A I').symm fac.e
  have hr : adj.unit.app A ≫ P.ι.map r = fac.e := by
    simpa [r] using (Adjunction.homEquiv_unit adj A I' r).symm
  have hrm : r ≫ ObjectProperty.homMk fac.m = 𝟙 ((reflector P.ι).obj A) :=
    (adj.homEquiv A ((reflector P.ι).obj A)).injective <| by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, P.ι.map_id,
        P.ι.map_comp, ← assoc, hr]; exact fac.fac.trans (comp_id _).symm
  have : IsSplitEpi fac.m := ⟨⟨{ section_ := P.ι.map r, id := congr_arg P.ι.map hrm }⟩⟩
  have : IsIso fac.m := isIso_of_mono_of_isSplitEpi fac.m
  have : StrongEpi (adj.unit.app A) := fac.fac ▸ strongEpi_comp fac.e fac.m
  exact isRegularEpi_of_strongEpi (adj.unit.app A)

/-- In a regular category `C`, if `P` is a Birkhoff subcategory and `f : A ⟶ B` is a regular
epimorphism, then the reflection naturality square at `f` is a pushout square. -/
theorem IsBirkhoff.isPushout_unit_of_isRegularEpi [Regular C] {P : ObjectProperty C}
    (hP : P.IsBirkhoff) [Reflective P.ι] {A B : C} {f : A ⟶ B} [IsRegularEpi f] :
    IsPushout ((reflectorAdjunction P.ι).unit.app A) f
      (P.ι.map ((reflector P.ι).map f)) ((reflectorAdjunction P.ι).unit.app B) := by
  have := hP.isClosedUnderRegularQuotients
  let adj := reflectorAdjunction P.ι; let η := adj.unit
  have : Epi (η.app A) := (hP.isRegularEpi_unit A).regularEpi.some.epi
  have : Epi (η.app B) := (hP.isRegularEpi_unit B).regularEpi.some.epi
  have hw : η.app A ≫ P.ι.map ((reflector P.ι).map f) = f ≫ η.app B := (η.naturality f).symm
  let liftCocone (s : PushoutCocone (η.app A) f) :
      { d : P.ι.obj ((reflector P.ι).obj B) ⟶ s.pt // η.app B ≫ d = s.inr } := by
    let fac := Regular.strongEpiMonoFactorisation s.inl
    let I' : P.FullSubcategory := ⟨fac.I, P.prop_of_isRegularEpi fac.e ((reflector P.ι).obj A).2⟩
    have hsq : CommSq (η.app A ≫ fac.e) f fac.m s.inr := ⟨by rw [assoc, fac.fac, s.condition]⟩
    let u : (reflector P.ι).obj B ⟶ I' := (adj.homEquiv B I').symm hsq.lift
    refine ⟨P.ι.map u ≫ fac.m, ?_⟩
    have hu : η.app B ≫ P.ι.map u = hsq.lift := by
      simpa [u] using (Adjunction.homEquiv_unit adj B I' u).symm
    rw [← assoc, hu, hsq.fac_right]
  exact ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw (fun s ↦ (liftCocone s).1)
    (fun s ↦ (cancel_epi (η.app A)).mp
      (by rw [← assoc, hw, assoc, (liftCocone s).2, s.condition]))
    (fun s ↦ (liftCocone s).2)
    (fun s m _ hm₂ ↦ (cancel_epi (η.app B)).mp (hm₂.trans (liftCocone s).2.symm))⟩⟩

/-- In a Barr-exact Bourn-protomodular category `C`, if `P` is a Birkhoff subcategory and
`f : A ⟶ B` is a regular epimorphism, then the reflection naturality square at `f` is a regular
pushout. -/
theorem IsBirkhoff.isRegularPushout_unit {P : ObjectProperty C} (hP : P.IsBirkhoff)
    [Reflective P.ι] (hExact : IsBarrExact C) (hB : ∀ [HasPullbacks C], IsBournProtomodular C)
    {A B : C} (f : A ⟶ B) [IsRegularEpi f] :
    IsRegularPushout ((reflectorAdjunction P.ι).unit.app A) f
      (P.ι.map ((reflector P.ι).map f)) ((reflectorAdjunction P.ι).unit.app B) := by
  have : Regular C := hExact.regular
  have := hP.isRegularEpi_unit A
  exact hExact.isRegularPushout_of_isPushout_of_isBournProtomodular (fun {_} ↦ hB)
    (hP.isPushout_unit_of_isRegularEpi (f := f))

/-- In a semi-abelian category `C`, if `P` is a Birkhoff subcategory and `f : A ⟶ B` is a regular
epimorphism, then the reflection naturality square at `f` is a regular pushout. -/
theorem IsBirkhoff.isRegularPushout_unit_of_isSemiAbelian [HasZeroMorphisms C]
    {P : ObjectProperty C} (hP : P.IsBirkhoff) [Reflective P.ι] (hC : IsSemiAbelian C)
    {A B : C} (f : A ⟶ B) [IsRegularEpi f] :
    IsRegularPushout ((reflectorAdjunction P.ι).unit.app A) f
      (P.ι.map ((reflector P.ι).map f)) ((reflectorAdjunction P.ι).unit.app B) :=
  hP.isRegularPushout_unit hC.isBarrExact (fun {_} ↦ hC.isHomological.isBournProtomodular) f

end BirkhoffSubcategories

end ObjectProperty

section JanelidzeKellyExtensions
variable {C : Type u} [Category.{v} C]

/-- A morphism `f : A ⟶ B` is a `P`-trivial extension (relative to a reflective object property `P`)
if `f` is a regular epimorphism and the reflection naturality square at `f` is a pullback square. -/
def IsTrivialExtension (P : ObjectProperty C) [Reflective P.ι] {A B : C} (f : A ⟶ B) : Prop :=
  IsRegularEpi f ∧
    IsPullback ((reflectorAdjunction P.ι).unit.app A) f
      (P.ι.map ((reflector P.ι).map f)) ((reflectorAdjunction P.ι).unit.app B)

/-- Definitional characterization of `CategoryTheory.IsTrivialExtension`. -/
@[simp, grind =]
lemma isTrivialExtension_iff (P : ObjectProperty C) [Reflective P.ι] {A B : C} (f : A ⟶ B) :
    IsTrivialExtension P f ↔
      IsRegularEpi f ∧
        IsPullback ((reflectorAdjunction P.ι).unit.app A) f
          (P.ι.map ((reflector P.ι).map f)) ((reflectorAdjunction P.ι).unit.app B) :=
  Iff.rfl

/-- Every `P`-trivial extension is a regular epimorphism. -/
lemma IsTrivialExtension.isRegularEpi {P : ObjectProperty C} [Reflective P.ι]
    {A B : C} {f : A ⟶ B} (hf : IsTrivialExtension P f) : IsRegularEpi f := hf.1

/-- The reflection naturality square of a `P`-trivial extension is a pullback square. -/
lemma IsTrivialExtension.isPullback {P : ObjectProperty C} [Reflective P.ι]
    {A B : C} {f : A ⟶ B} (hf : IsTrivialExtension P f) :
    IsPullback ((reflectorAdjunction P.ι).unit.app A) f
      (P.ι.map ((reflector P.ι).map f)) ((reflectorAdjunction P.ι).unit.app B) := hf.2

/-- A morphism `f : A ⟶ B` is a `P`-central extension if `f` is a regular epimorphism and there
exists a regular epimorphism `p : E ⟶ B` such that `pullback.fst p f : pullback p f ⟶ E` is a
`P`-trivial extension. -/
def IsCentralExtension (P : ObjectProperty C) [Reflective P.ι] [HasPullbacks C]
    {A B : C} (f : A ⟶ B) : Prop :=
  IsRegularEpi f ∧ ∃ (E : C) (p : E ⟶ B), IsRegularEpi p ∧ IsTrivialExtension P (pullback.fst p f)

/-- Definitional characterization of `CategoryTheory.IsCentralExtension`. -/
@[simp, grind =]
lemma isCentralExtension_iff (P : ObjectProperty C) [Reflective P.ι] [HasPullbacks C]
    {A B : C} (f : A ⟶ B) :
    IsCentralExtension P f ↔
      IsRegularEpi f ∧
        ∃ (E : C) (p : E ⟶ B), IsRegularEpi p ∧ IsTrivialExtension P (pullback.fst p f) :=
  Iff.rfl

/-- Every `P`-central extension is a regular epimorphism. -/
lemma IsCentralExtension.isRegularEpi {P : ObjectProperty C} [Reflective P.ι] [HasPullbacks C]
    {A B : C} {f : A ⟶ B} (hf : IsCentralExtension P f) : IsRegularEpi f := hf.1

/-- A morphism `f : A ⟶ B` is a `P`-normal extension if `f` is a regular epimorphism and the first
projection `pullback.fst f f` of its kernel pair is a `P`-trivial extension. -/
def IsNormalExtension (P : ObjectProperty C) [Reflective P.ι] [HasPullbacks C]
    {A B : C} (f : A ⟶ B) : Prop :=
  IsRegularEpi f ∧ IsTrivialExtension P (pullback.fst f f)

/-- Definitional characterization of `CategoryTheory.IsNormalExtension`. -/
@[simp, grind =]
lemma isNormalExtension_iff (P : ObjectProperty C) [Reflective P.ι] [HasPullbacks C]
    {A B : C} (f : A ⟶ B) :
    IsNormalExtension P f ↔ IsRegularEpi f ∧ IsTrivialExtension P (pullback.fst f f) := Iff.rfl

/-- Every `P`-normal extension is a regular epimorphism. -/
lemma IsNormalExtension.isRegularEpi {P : ObjectProperty C} [Reflective P.ι] [HasPullbacks C]
    {A B : C} {f : A ⟶ B} (hf : IsNormalExtension P f) : IsRegularEpi f := hf.1

/-- Every `P`-normal extension has `P`-trivial first kernel-pair projection `pullback.fst f f`. -/
lemma IsNormalExtension.isTrivialExtension_fst {P : ObjectProperty C} [Reflective P.ι]
    [HasPullbacks C] {A B : C} {f : A ⟶ B} (hf : IsNormalExtension P f) :
    IsTrivialExtension P (pullback.fst f f) := hf.2

/-- Every `P`-normal extension is a `P`-central extension (taking `p = f`). -/
lemma IsNormalExtension.isCentralExtension {P : ObjectProperty C} [Reflective P.ι] [HasPullbacks C]
    {A B : C} {f : A ⟶ B} (hf : IsNormalExtension P f) : IsCentralExtension P f :=
  ⟨hf.1, A, f, hf.1, hf.2⟩

/-- Every isomorphism is a `P`-trivial extension. -/
lemma isTrivialExtension_of_isIso (P : ObjectProperty C) [Reflective P.ι]
    {A B : C} (f : A ⟶ B) [IsIso f] : IsTrivialExtension P f :=
  ⟨⟨⟨RegularEpi.ofIso (asIso f)⟩⟩,
    IsPullback.of_vert_isIso ⟨((reflectorAdjunction P.ι).unit.naturality f).symm⟩⟩

/-- In a Barr-exact Bourn-protomodular category `C` with Birkhoff subcategory `P`, a regular
epimorphism `f : A ⟶ B` is a `P`-trivial extension if and only if `(reflectorAdjunction
P.ι).unit.app A` and `f` are jointly monomorphic. -/
theorem isTrivialExtension_iff_jointlyMono {P : ObjectProperty C} (hP : P.IsBirkhoff)
    [Reflective P.ι] (hExact : IsBarrExact C) (hB : ∀ [HasPullbacks C], IsBournProtomodular C)
    {A B : C} (f : A ⟶ B) [hf : IsRegularEpi f] :
    IsTrivialExtension P f ↔
      ∀ ⦃W : C⦄ (u v : W ⟶ A),
        u ≫ (reflectorAdjunction P.ι).unit.app A = v ≫ (reflectorAdjunction P.ι).unit.app A →
        u ≫ f = v ≫ f → u = v := by
  have : Regular C := hExact.regular
  refine ⟨fun h W u v hη hf_eq ↦ h.isPullback.hom_ext hη hf_eq, fun hmono ↦ ⟨hf, ?_⟩⟩
  let η := (reflectorAdjunction P.ι).unit
  have hrp := hP.isRegularPushout_unit hExact (fun {_} ↦ hB) f
  let hp := IsPullback.of_hasPullback (η.app B) (P.ι.map ((reflector P.ι).map f))
  let r := hp.lift f (η.app A) hrp.w.symm
  have : IsRegularEpi r := hrp.isRegularEpi_lift hp
  have : Mono r := ⟨fun {W} u v huv ↦ hmono u v
    (by simpa [r] using huv =≫ pullback.snd (η.app B) (P.ι.map ((reflector P.ι).map f)))
    (by simpa [r] using huv =≫ pullback.fst (η.app B) (P.ι.map ((reflector P.ι).map f)))⟩
  have : IsIso r := isIso_of_mono_of_strongEpi r
  exact hp.flip.of_iso (asIso r).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [r, η]) (by simp [r]) (by simp) (by simp [η])

/-- In a Barr-exact Bourn-protomodular category `C` with Birkhoff subcategory `P`, if `f : X ⟶ Y` is
a regular epimorphism and `ψ : X ⟶ E` is a morphism into an object `E` satisfying `P E` such that
`ψ` and `f` are jointly monomorphic, then `f` is a `P`-trivial extension. -/
theorem isTrivialExtension_of_jointlyMono_of_prop {P : ObjectProperty C} (hP : P.IsBirkhoff)
    [Reflective P.ι] (hExact : IsBarrExact C) (hB : ∀ [HasPullbacks C], IsBournProtomodular C)
    {X Y E : C} (f : X ⟶ Y) [IsRegularEpi f] (ψ : X ⟶ E) (hPE : P E)
    (hmono : ∀ ⦃W : C⦄ (u v : W ⟶ X), u ≫ ψ = v ≫ ψ → u ≫ f = v ≫ f → u = v) :
    IsTrivialExtension P f := by
  let adj := reflectorAdjunction P.ι
  let uE : (reflector P.ι).obj X ⟶ ⟨E, hPE⟩ := (adj.homEquiv X ⟨E, hPE⟩).symm ψ
  have huE : adj.unit.app X ≫ P.ι.map uE = ψ := by
    simpa [uE] using (Adjunction.homEquiv_unit adj X ⟨E, hPE⟩ uE).symm
  exact (isTrivialExtension_iff_jointlyMono hP hExact (fun {_} ↦ hB) f).mpr fun W u v hη hf_eq ↦
    hmono u v (by rw [← huE, ← assoc, hη, assoc]) hf_eq

/-- In a Barr-exact Bourn-protomodular category `C` with Birkhoff subcategory `P`, if `f : X ⟶ Y` is
a regular epimorphism fitting into a pullback square `(ψ, f, f', φ)` where `P E` holds for the
codomain `E` of `ψ`, then `f` is a `P`-trivial extension. -/
theorem isTrivialExtension_of_isPullback_of_prop {P : ObjectProperty C} (hP : P.IsBirkhoff)
    [Reflective P.ι] (hExact : IsBarrExact C) (hB : ∀ [HasPullbacks C], IsBournProtomodular C)
    {X Y E Q : C} {f : X ⟶ Y} [IsRegularEpi f] {ψ : X ⟶ E} {f' : E ⟶ Q} {φ : Y ⟶ Q}
    (hPE : P E) (hpb : IsPullback ψ f f' φ) : IsTrivialExtension P f :=
  isTrivialExtension_of_jointlyMono_of_prop hP hExact (fun {_} ↦ hB) f ψ hPE
    (fun _ _ _ hψ hf_eq ↦ hpb.hom_ext hψ hf_eq)

/-- Pullback stability of `P`-trivial extensions: in a Barr-exact Bourn-protomodular category `C`
with Birkhoff subcategory `P`, pulling back a `P`-trivial extension `f : A ⟶ B` along any morphism
`g : B' ⟶ B` yields a `P`-trivial extension. -/
theorem IsTrivialExtension.of_isPullback {P : ObjectProperty C} (hP : P.IsBirkhoff)
    [Reflective P.ι] (hExact : IsBarrExact C) (hB : ∀ [HasPullbacks C], IsBournProtomodular C)
    {P₀ B' A B : C} {p₁ : P₀ ⟶ B'} {p₂ : P₀ ⟶ A} {g : B' ⟶ B} {f : A ⟶ B}
    (hf : IsTrivialExtension P f) (hpb : IsPullback p₁ p₂ g f) : IsTrivialExtension P p₁ := by
  have : Regular C := hExact.regular
  have : IsRegularEpi p₁ :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback hpb.flip hf.isRegularEpi
  exact isTrivialExtension_of_jointlyMono_of_prop hP hExact (fun {_} ↦ hB) p₁
    (p₂ ≫ (reflectorAdjunction P.ι).unit.app A) ((reflector P.ι).obj A).property
    fun W u v hη hp₁ ↦ hpb.hom_ext hp₁ (hf.isPullback.hom_ext (by simpa only [assoc] using hη)
      (by rw [assoc, ← hpb.w, ← assoc, hp₁, assoc, hpb.w, ← assoc]))

/-- Every `P`-trivial extension in a Barr-exact Bourn-protomodular category `C` with Birkhoff
subcategory `P` is a `P`-normal extension, hence a `P`-central extension. -/
lemma IsTrivialExtension.isNormalExtension {P : ObjectProperty C} (hP : P.IsBirkhoff)
    [Reflective P.ι] (hExact : IsBarrExact C) (hB : ∀ [HasPullbacks C], IsBournProtomodular C)
    {A B : C} {f : A ⟶ B} [HasPullbacks C] (hf : IsTrivialExtension P f) : IsNormalExtension P f :=
  ⟨hf.isRegularEpi, hf.of_isPullback hP hExact (fun {_} ↦ hB) (IsPullback.of_hasPullback f f)⟩

/-- In a pointed Barr-exact Bourn-protomodular category `C` with Birkhoff subcategory `P`, a regular
epimorphism `f : A ⟶ B` is a `P`-trivial extension if and only if every morphism `u : W ⟶ A` with
`u ≫ η_A = 0` and `u ≫ f = 0` vanishes. -/
theorem isTrivialExtension_iff_zero_of_comp_eq_zero [HasZeroMorphisms C] [HasZeroObject C]
    {P : ObjectProperty C} (hP : P.IsBirkhoff) [Reflective P.ι]
    (hExact : IsBarrExact C) (hP_proto : IsProtomodular C) {A B : C} (f : A ⟶ B) [IsRegularEpi f] :
    IsTrivialExtension P f ↔
      ∀ ⦃W : C⦄ (u : W ⟶ A),
        u ≫ (reflectorAdjunction P.ι).unit.app A = 0 → u ≫ f = 0 → u = 0 := by
  have : Regular C := hExact.regular
  rw [isTrivialExtension_iff_jointlyMono hP hExact (fun {_} ↦ hP_proto.isBournProtomodular) f]
  let ηA := (reflectorAdjunction P.ι).unit.app A
  refine ⟨fun hmono W u hη hfu ↦ hmono u 0 (by simp [hη]) (by simp [hfu]), fun hzero ↦ ?_⟩
  let gProd := Limits.prod.lift ηA f
  have : Mono gProd := mono_of_zero_kernel_of_isProtomodular hP_proto gProd fun {W} u hu ↦
    hzero u (by simpa [gProd, ηA] using hu =≫ Limits.prod.fst)
      (by simpa [gProd] using hu =≫ Limits.prod.snd)
  exact fun W u v hη hfu ↦ (cancel_mono gProd).mp
    (Limits.prod.hom_ext (by simp [gProd, ηA, hη]) (by simp [gProd, hfu]))

/-- In a pointed Barr-exact Bourn-protomodular category `C` with Birkhoff subcategory `P`, a regular
epimorphism `f : A ⟶ B` is a `P`-trivial extension if and only if the meet of normal subobjects
`NormalSubobject.ofKernel ((reflectorAdjunction P.ι).unit.app A) ⊓ NormalSubobject.ofKernel f` is
the zero normal subobject `NormalSubobject.ofKernel (𝟙 A)`. -/
theorem isTrivialExtension_iff_kernel_inf_eq_bot [HasZeroMorphisms C] [HasZeroObject C]
    {P : ObjectProperty C} (hP : P.IsBirkhoff) [Reflective P.ι]
    (hExact : IsBarrExact C) (hP_proto : IsProtomodular C) {A B : C} (f : A ⟶ B) [IsRegularEpi f] :
    let _ : HasFiniteLimits C := hExact.regular.toHasFiniteLimits
    IsTrivialExtension P f ↔
      NormalSubobject.ofKernel ((reflectorAdjunction P.ι).unit.app A) ⊓
          NormalSubobject.ofKernel f = NormalSubobject.ofKernel (𝟙 A) := by
  have : Regular C := hExact.regular
  change IsTrivialExtension P f ↔
    NormalSubobject.ofKernel ((reflectorAdjunction P.ι).unit.app A) ⊓
        NormalSubobject.ofKernel f = NormalSubobject.ofKernel (𝟙 A)
  rw [isTrivialExtension_iff_zero_of_comp_eq_zero hP hExact hP_proto f]
  let ηA := (reflectorAdjunction P.ι).unit.app A
  rw [NormalSubobject.ofKernel_def, NormalSubobject.ofKernel_def, NormalSubobject.ofKernel_def,
    NormalSubobject.mk_inf_mk, le_antisymm_iff, NormalSubobject.mk_le_mk_iff,
    NormalSubobject.mk_le_mk_iff]
  have hk_id : kernel.ι (𝟙 A) = 0 := by simpa using kernel.condition (𝟙 A)
  refine ⟨fun hzero ↦ ⟨?_, ⟨0, by rw [zero_comp, hk_id]⟩⟩, fun ⟨⟨v, hv⟩, _⟩ W u hη hfu ↦ ?_⟩
  · let m : pullback (kernel.ι ηA) (kernel.ι f) ⟶ A :=
      pullback.fst (kernel.ι ηA) (kernel.ι f) ≫ kernel.ι ηA
    have hm_η : m ≫ ηA = 0 := by dsimp [m]; rw [assoc, kernel.condition, comp_zero]
    have hm_f : m ≫ f = 0 := by
      dsimp [m]; rw [assoc, pullback.condition_assoc, kernel.condition, comp_zero]
    exact ⟨kernel.lift (𝟙 A) m (by simp [hzero m hm_η hm_f]), kernel.lift_ι _ _ _⟩
  · let l : W ⟶ pullback (kernel.ι ηA) (kernel.ι f) :=
      pullback.lift (kernel.lift ηA u hη) (kernel.lift f u hfu) (by simp)
    calc u = l ≫ pullback.fst (kernel.ι ηA) (kernel.ι f) ≫ kernel.ι ηA := by simp [l]
      _ = l ≫ v ≫ kernel.ι (𝟙 A) := by rw [hv]
      _ = 0 := by rw [hk_id, comp_zero, comp_zero]

/-- **Janelidze--Kelly Central Extension Theorem**: in any Barr-exact Bourn-protomodular category
`C` with a Birkhoff subcategory `P`, a morphism `f : A ⟶ B` is a `P`-central extension if and only
if it is a `P`-normal extension. -/
theorem isCentralExtension_iff_isNormalExtension {P : ObjectProperty C} (hP : P.IsBirkhoff)
    [Reflective P.ι] (hExact : IsBarrExact C) (hB : ∀ [HasPullbacks C], IsBournProtomodular C)
    {A B : C} (f : A ⟶ B) :
    let _ : HasPullbacks C := by have := hExact.regular; infer_instance
    IsCentralExtension P f ↔ IsNormalExtension P f := by
  have : Regular C := hExact.regular
  refine ⟨fun ⟨hf, E, p, hp, htriv⟩ ↦ ⟨hf, ?_⟩, fun hnorm ↦ hnorm.isCentralExtension⟩
  let f₁ := pullback.fst f f; let f₂ := pullback.snd f f
  let P₀ := pullback p f; let q₂ : P₀ ⟶ A := pullback.snd p f
  have hq₂ : IsRegularEpi q₂ := Regular.regularEpiIsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p f) hp
  let X' := pullback q₂ f₁; let π₁' : X' ⟶ P₀ := pullback.fst q₂ f₁
  let e' : X' ⟶ pullback f f := pullback.snd q₂ f₁
  have : IsRegularEpi e' := Regular.regularEpiIsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback q₂ f₁) hq₂
  let π₂' : X' ⟶ P₀ := pullback.lift (π₁' ≫ pullback.fst p f) (e' ≫ f₂) (by
    dsimp [π₁', e', q₂, f₁, f₂]
    rw [assoc, pullback.condition (f := p), ← assoc, pullback.condition (f := pullback.snd p f),
      assoc, pullback.condition (f := f), assoc])
  have hpb_π : IsPullback π₁' π₂' (pullback.fst p f) (pullback.fst p f) := by
    have hw : π₁' ≫ pullback.fst p f = π₂' ≫ pullback.fst p f := by simp [π₂']
    let l (s : PullbackCone (pullback.fst p f) (pullback.fst p f)) : s.pt ⟶ X' :=
      pullback.lift s.fst (pullback.lift (s.fst ≫ q₂) (s.snd ≫ q₂) (by
        dsimp [q₂]; rw [assoc, ← pullback.condition (f := p), ← assoc, s.condition,
          assoc, pullback.condition (f := p), assoc])) (by simp [f₁])
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw l (fun s ↦ by simp [l, π₁'])
      (fun s ↦ pullback.hom_ext (by dsimp [l, π₁', π₂']; simp [s.condition])
        (by simp [l, π₂', e', f₂, q₂]))
      (fun s m hm₁ hm₂ ↦ pullback.hom_ext (by simpa [l, π₁'] using hm₁) (pullback.hom_ext
        (by
          have h1 : m ≫ π₁' ≫ q₂ = s.fst ≫ q₂ := by rw [← assoc, hm₁]
          dsimp [π₁'] at h1; rw [pullback.condition (f := q₂)] at h1; simpa [l] using h1)
        (by
          have h2 : m ≫ π₂' ≫ q₂ = s.snd ≫ q₂ := by rw [← assoc, hm₂]
          simpa [l, π₂', e', f₂, q₂] using h2)))⟩⟩
  have htriv_π₁' : IsTrivialExtension P π₁' := htriv.of_isPullback hP hExact (fun {_} ↦ hB) hpb_π
  let δ : A ⟶ pullback f f := pullback.lift (𝟙 A) (𝟙 A) rfl
  let s' : P₀ ⟶ X' := pullback.lift (𝟙 P₀) (q₂ ≫ δ) (by simp [δ, f₁])
  let η := (reflectorAdjunction P.ι).unit; let rI := reflector P.ι
  have hrp := hP.isRegularPushout_unit hExact (fun {_} ↦ hB) e'
  let Pη := pullback (η.app (pullback f f)) (P.ι.map (rI.map e'))
  let hp_η := IsPullback.of_hasPullback (η.app (pullback f f)) (P.ι.map (rI.map e'))
  let r : X' ⟶ Pη := hp_η.lift e' (η.app X') hrp.w.symm
  have hr_epi : IsRegularEpi r := hrp.isRegularEpi_lift hp_η
  exact (isTrivialExtension_iff_jointlyMono hP hExact (fun {_} ↦ hB) f₁).mpr fun W u v hη hf₁ ↦ by
    let w₁ := pullback.fst (u ≫ f₁) q₂; let y₀ := pullback.snd (u ≫ f₁) q₂
    have : IsRegularEpi w₁ := Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (u ≫ f₁) q₂).flip hq₂
    have : Epi w₁ := ‹IsRegularEpi w₁›.regularEpi.some.epi
    let x₁ : pullback (u ≫ f₁) q₂ ⟶ X' := pullback.lift y₀ (w₁ ≫ u)
      (by dsimp [y₀, w₁]; rw [assoc]; exact (pullback.condition (f := u ≫ f₁) (g := q₂)).symm)
    let x₂ : pullback (u ≫ f₁) q₂ ⟶ X' := pullback.lift y₀ (w₁ ≫ v) (by
      dsimp [y₀, w₁]; rw [assoc, ← hf₁]
      exact (pullback.condition (f := u ≫ f₁) (g := q₂)).symm)
    let z : pullback (u ≫ f₁) q₂ ⟶ Pη := hp_η.lift (w₁ ≫ v) (x₁ ≫ η.app X') (by
      have hx₁_e : w₁ ≫ u = x₁ ≫ e' := by simp [x₁, e']
      rw [assoc, ← hη, ← assoc, hx₁_e, assoc, ← hrp.w, assoc])
    let w₂ := pullback.fst z r; let x₃ := pullback.snd z r
    have : IsRegularEpi w₂ := Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback z r).flip hr_epi
    have : Epi w₂ := ‹IsRegularEpi w₂›.regularEpi.some.epi
    have hx₃_e : x₃ ≫ e' = w₂ ≫ x₂ ≫ e' := by
      simpa [r, z, x₂, e', hp_η] using
        (pullback.condition (f := z) (g := r) =≫ pullback.fst _ _).symm
    have hx₃_η : x₃ ≫ η.app X' = (w₂ ≫ x₁) ≫ η.app X' := by
      simpa [r, z, hp_η] using (pullback.condition (f := z) (g := r) =≫ pullback.snd _ _).symm
    let gP := Limits.prod.lift q₂ (η.app P₀); let Kg := pullback gP gP
    let p₀ : Kg ⟶ P₀ := pullback.fst gP gP; let p₁ : Kg ⟶ P₀ := pullback.snd gP gP
    have hp_q₂ : p₀ ≫ q₂ = p₁ ≫ q₂ := by
      simpa [p₀, p₁, gP] using pullback.condition (f := gP) (g := gP) =≫ Limits.prod.fst
    have hp_ηP : p₀ ≫ η.app P₀ = p₁ ≫ η.app P₀ := by
      simpa [p₀, p₁, gP] using pullback.condition (f := gP) (g := gP) =≫ Limits.prod.snd
    let δg : P₀ ⟶ Kg := pullback.lift (𝟙 P₀) (𝟙 P₀) rfl
    let Qpt : PtCat Kg := ⟨pullback π₁' p₀, pullback.snd π₁' p₀,
      pullback.lift (p₀ ≫ s') (𝟙 Kg) (by simp [s', π₁']), pullback.lift_snd _ _ _⟩
    let rX₀ := pullback.fst (η.app X') (η.app X')
    let rX₁ := pullback.snd (η.app X') (η.app X')
    have hmono_RX : Mono (Limits.prod.lift rX₀ rX₁) := ⟨fun {Z} a b hab ↦
      pullback.hom_ext (by simpa [rX₀] using hab =≫ Limits.prod.fst)
        (by simpa [rX₁] using hab =≫ Limits.prod.snd)⟩
    let φQ : Qpt.obj ⟶ Limits.prod X' X' := Limits.prod.lift
      (pullback.lift (pullback.snd π₁' p₀ ≫ p₁) (pullback.fst π₁' p₀ ≫ e') (by
        dsimp [e', π₁']
        rw [assoc, ← hp_q₂, ← assoc, ← pullback.condition (f := pullback.fst q₂ f₁),
          assoc, pullback.condition (f := q₂), assoc]))
      (pullback.fst π₁' p₀)
    have hs_η : (p₁ ≫ s') ≫ η.app X' = (p₀ ≫ s') ≫ η.app X' := by
      have hnat : s' ≫ η.app X' = η.app P₀ ≫ P.ι.map (rI.map s') := η.naturality s'
      rw [assoc, hnat, ← assoc, ← hp_ηP, assoc, ← hnat, assoc]
    obtain ⟨dQ, hdQ₀, hdQ₁⟩ := bourn_prod_factor' hB δg Qpt φQ hmono_RX
      (pullback.lift (p₁ ≫ s') (p₀ ≫ s') hs_η)
      (Limits.prod.hom_ext
        (pullback.hom_ext (by dsimp [Qpt, φQ, rX₀, s', π₁']; simp)
          (by suffices p₀ ≫ q₂ ≫ δ = p₁ ≫ q₂ ≫ δ by simpa [Qpt, φQ, rX₀, s', e'] using this
              rw [← assoc, hp_q₂, assoc]))
        (by dsimp [Qpt, φQ, rX₁]; simp))
      (pullback.lift (pullback.fst Qpt.p δg ≫ pullback.fst π₁' p₀)
        (pullback.fst Qpt.p δg ≫ pullback.fst π₁' p₀) rfl)
      (Limits.prod.hom_ext
        (pullback.hom_ext
          (by
            have hc : pullback.fst Qpt.p δg ≫ pullback.snd π₁' p₀ = pullback.snd Qpt.p δg ≫ δg :=
              pullback.condition
            dsimp [Qpt, φQ, rX₀, δg, p₁, p₀, π₁'] at hc ⊢
            simp only [assoc, Limits.prod.lift_fst, pullback.lift_fst]
            rw [← assoc (pullback.fst _ _), hc, assoc, pullback.lift_snd, comp_id,
              pullback.condition (f := pullback.fst q₂ f₁), ← assoc, hc, assoc, pullback.lift_fst,
              comp_id])
          (by dsimp [Qpt, φQ, rX₀, e']; simp))
        (by dsimp [Qpt, φQ, rX₁]; simp))
    have hy_gP : (x₃ ≫ π₁') ≫ gP = (w₂ ≫ x₁ ≫ π₁') ≫ gP := Limits.prod.hom_ext
      (by
        dsimp [gP, π₁', e']
        rw [assoc, Limits.prod.lift_fst, assoc, assoc, Limits.prod.lift_fst,
          pullback.condition (f := q₂), ← assoc x₃, show x₃ ≫ pullback.snd q₂ f₁ = w₂ ≫ x₂ ≫ e'
            from hx₃_e]
        dsimp [x₁, x₂, e']; simp only [assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
        rw [← hf₁, ← assoc w₁, ← pullback.condition (f := u ≫ f₁) (g := q₂)]; simp [w₁])
      (by
        have hnat : π₁' ≫ η.app P₀ = η.app X' ≫ P.ι.map (rI.map π₁') := η.naturality π₁'
        dsimp [gP]
        rw [assoc, Limits.prod.lift_snd, assoc, assoc, Limits.prod.lift_snd, hnat,
          ← assoc x₃, hx₃_η, assoc (w₂ ≫ x₁), ← hnat]; simp only [assoc])
    let kg : pullback z r ⟶ Kg := pullback.lift (x₃ ≫ π₁') (w₂ ≫ x₁ ≫ π₁') hy_gP
    let q_in : pullback z r ⟶ Qpt.obj := pullback.lift x₃ kg (by simp [kg, p₀])
    have h_eq_η : (w₂ ≫ x₂) ≫ η.app X' = x₃ ≫ η.app X' := by
      have h0 : (q_in ≫ dQ) ≫ rX₀ = w₂ ≫ x₂ := by
        rw [assoc, hdQ₀]; dsimp [q_in, φQ, kg, p₁]
        exact pullback.hom_ext (by simp [x₁, x₂, π₁']) (by simp [x₂, e', hx₃_e])
      have h1 : (q_in ≫ dQ) ≫ rX₁ = x₃ := by rw [assoc, hdQ₁]; dsimp [q_in, φQ]; simp
      calc (w₂ ≫ x₂) ≫ η.app X'
        _ = (q_in ≫ dQ) ≫ rX₀ ≫ η.app X' := by rw [← h0, assoc]
        _ = (q_in ≫ dQ) ≫ rX₁ ≫ η.app X' := by rw [pullback.condition (f := η.app X')]
        _ = x₃ ≫ η.app X' := by rw [← assoc, h1]
    have hx₂_eq_x₁ : w₂ ≫ x₂ = w₂ ≫ x₁ :=
      htriv_π₁'.isPullback.hom_ext (h_eq_η.trans hx₃_η) (by simp [x₁, x₂, π₁'])
    exact (cancel_epi w₁).mp ((cancel_epi w₂).mp (by simpa [x₁, x₂, e'] using hx₂_eq_x₁.symm =≫ e'))

/-- **Janelidze--Kelly Central Extension Theorem** in a semi-abelian category: relative to any
Birkhoff subcategory `P`, a morphism `f` is `P`-central if and only if it is `P`-normal. -/
theorem isCentralExtension_iff_isNormalExtension_of_isSemiAbelian [HasZeroMorphisms C]
    {P : ObjectProperty C} (hP : P.IsBirkhoff) [Reflective P.ι] (hC : IsSemiAbelian C)
    {A B : C} (f : A ⟶ B) :
    let _ : HasPullbacks C := by have := hC.regular; infer_instance
    IsCentralExtension P f ↔ IsNormalExtension P f :=
  isCentralExtension_iff_isNormalExtension hP hC.isBarrExact
    (fun {_} ↦ hC.isHomological.isBournProtomodular) f

end JanelidzeKellyExtensions

section BirkhoffCentralWitnesses

/-- Positive non-vacuity witness: `IsZero` is a Birkhoff subcategory on the nontrivial category
`ModuleCat.{0} ℤ` for which `𝟙 ℤ` is a nontrivial `IsZero`-central (and `IsZero`-trivial)
extension. -/
lemma exists_nontrivial_isCentralExtension :
    ∃ (P : ObjectProperty (ModuleCat.{0} ℤ)) (hP : P.IsBirkhoff)
      (A : ModuleCat.{0} ℤ) (_ : Nontrivial A) (f : A ⟶ A),
      @IsCentralExtension _ _ P hP.reflective inferInstance _ _ f := by
  let P : ObjectProperty (ModuleCat.{0} ℤ) := IsZero
  have hP : P.IsBirkhoff := ObjectProperty.isBirkhoff_isZero (C := ModuleCat.{0} ℤ)
  let _ : Reflective P.ι := hP.reflective
  let Z0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  exact ⟨P, hP, Z0, inferInstance, 𝟙 Z0, ((isTrivialExtension_of_isIso P (𝟙 Z0)).isNormalExtension
    hP (isBarrExact_of_abelian _) (fun {_} ↦ ModuleCat.isBournProtomodular ℤ)).isCentralExtension⟩

/-- Negative non-tautology witness: on `ModuleCat.{0} ℤ` relative to the Birkhoff subcategory
`IsZero`, the surjective morphism `0 : ℤ ⟶ 0` is not `IsZero`-central (nor `IsZero`-normal or
`IsZero`-trivial). -/
lemma exists_nontrivial_not_isCentralExtension :
    ∃ (P : ObjectProperty (ModuleCat.{0} ℤ)) (hP : P.IsBirkhoff)
      (A B : ModuleCat.{0} ℤ) (_ : Nontrivial A) (f : A ⟶ B) (_ : IsRegularEpi f),
      ¬ @IsCentralExtension _ _ P hP.reflective inferInstance _ _ f := by
  let P : ObjectProperty (ModuleCat.{0} ℤ) := IsZero
  have hP : P.IsBirkhoff := ObjectProperty.isBirkhoff_isZero (C := ModuleCat.{0} ℤ)
  let _ : Reflective P.ι := hP.reflective
  let Z0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ; let U0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ PUnit
  let f : Z0 ⟶ U0 := 0
  have : Epi f := ⟨fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    cases x; exact (map_zero _).trans (map_zero _).symm⟩
  have hf : IsRegularEpi f := IsRegularEpiCategory.regularEpiOfEpi f
  refine ⟨P, hP, Z0, U0, inferInstance, f, hf, fun hcent ↦ ?_⟩
  have hnorm := (isCentralExtension_iff_isNormalExtension_of_isSemiAbelian hP
    (ModuleCat.isSemiAbelian ℤ) f).mp hcent
  have : IsRegularEpi (pullback.fst f f) := hnorm.isTrivialExtension_fst.isRegularEpi
  have hmono := (isTrivialExtension_iff_jointlyMono hP (isBarrExact_of_abelian _)
    (fun {_} ↦ ModuleCat.isBournProtomodular ℤ) (pullback.fst f f)).mp hnorm.isTrivialExtension_fst
  let u : Z0 ⟶ pullback f f := pullback.lift 0 (𝟙 Z0) (by simp [f])
  have hu0 : u = 0 := hmono u 0
    (((reflector P.ι).obj (pullback f f)).property.eq_of_tgt _ _) (by simp [u])
  exact not_id_eq_zero_int (by simpa [u] using hu0 =≫ pullback.snd f f)

/-- Negative non-tautology witness for `IsBirkhoff` and `IsClosedUnderRegularQuotients`: the
property of being a nontrivial `ℤ`-module is not closed under regular quotients (since `ℤ ⟶ 0` is a
regular epimorphism onto a subsingleton module) and hence is not a Birkhoff subcategory. -/
lemma exists_not_isBirkhoff :
    ∃ (P : ObjectProperty (ModuleCat.{0} ℤ)),
      (∃ A : ModuleCat.{0} ℤ, P A) ∧ ¬ P.IsClosedUnderRegularQuotients ∧ ¬ P.IsBirkhoff := by
  let P : ObjectProperty (ModuleCat.{0} ℤ) := fun M ↦ Nontrivial M
  let Z0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ; let U0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ PUnit
  let f : Z0 ⟶ U0 := 0
  have : Epi f := ⟨fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    cases x; exact (map_zero _).trans (map_zero _).symm⟩
  have : IsRegularEpi f := IsRegularEpiCategory.regularEpiOfEpi f
  have hnot_reg : ¬ P.IsClosedUnderRegularQuotients := fun hreg ↦ by
    obtain ⟨a, b, hab⟩ := hreg.prop_of_isRegularEpi f (show Nontrivial Z0 from inferInstance)
    exact hab (Subsingleton.elim a b)
  exact ⟨P, ⟨Z0, inferInstance⟩, hnot_reg, fun hB ↦ hnot_reg hB.isClosedUnderRegularQuotients⟩

end BirkhoffCentralWitnesses
end CategoryTheory
