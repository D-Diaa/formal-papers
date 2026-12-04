module

public import PaperLib.AlgebraicGeometry.Morphisms.Projective

import PaperLib.AlgebraicGeometry.Compactification.Existence
import PaperLib.AlgebraicGeometry.Morphisms.RelativeGraph
import PaperLib.AlgebraicGeometry.ProjectiveSpace.Segre

/-!
# Chow's Lemma for Integral Proper Schemes over Affine Bases

This module proves Chow's lemma for an integral proper scheme `X` over an arbitrary affine base
`Spec R`: there exists a projective `R`-scheme `X'`, a `Spec R`-morphism `f : X' ⟶ X`, and a
nonempty open subset `W ⊆ X` such that `f` restricts to an isomorphism over `W` and `f` is
projective over every affine open subscheme of `X`.

## Main declarations

* `AlgebraicGeometry.exists_chow_dominating_projective`: Chow's lemma producing a projective
  `R`-scheme dominating an integral proper `Spec R`-scheme `X`, restricting to an isomorphism over
  a nonempty open subset `W ⊆ X` and projective over every affine open of `X`.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

universe u

namespace AlgebraicGeometry

private lemma isProjective_restrict_comp_isoSpec
    {R : Type u} [CommRing R] {X X' : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [Scheme.Over X' (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] [X'.IsProjectiveOver R]
    (f : X' ⟶ X) (hf : f ≫ (X ↘ Spec (.of R)) = (X' ↘ Spec (.of R)))
    (U : X.affineOpens) :
    IsProjective ((f ∣_ U.1) ≫ U.2.isoSpec.hom) := by
  let g := X ↘ Spec (.of R)
  let g' := X' ↘ Spec (.of R)
  have hU : IsAffineOpen U.1 := U.2
  let φ : Spec (.of Γ(X, U.1)) ⟶ Spec (.of R) := hU.isoSpec.inv ≫ U.1.ι ≫ g
  let _ : Algebra R Γ(X, U.1) := (Spec.preimage φ).hom.toAlgebra
  have hpb_proj : IsProjective (pullback.snd g' φ) :=
    (Spec.map_preimage φ).symm ▸ IsProjective.pullback_snd_spec_algebraMap g'
  let j : (f ⁻¹ᵁ U.1 : Scheme.{u}) ⟶ pullback g' φ :=
    pullback.lift (f ⁻¹ᵁ U.1).ι ((f ∣_ U.1) ≫ hU.isoSpec.hom) (by
      dsimp only [g, g', φ]
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← hf, ← Category.assoc,
        ← morphismRestrict_ι, Category.assoc])
  let p : pullback g' φ ⟶ pullback (f ≫ g) g :=
    pullback.map g' φ (f ≫ g) g (𝟙 X') (hU.isoSpec.inv ≫ U.1.ι) (𝟙 _)
      (by rw [Category.id_comp, Category.comp_id, hf]) (by simp [φ])
  have hcomm : j ≫ p = (f ⁻¹ᵁ U.1).ι ≫ f.graphOver g := by
    apply pullback.hom_ext <;> simp [j, p]
  have hR : IsPullback p (pullback.snd g' φ) (pullback.snd (f ≫ g) g)
      (hU.isoSpec.inv ≫ U.1.ι) := by
    refine IsPullback.of_right ?_ (by simp [p]) (IsPullback.of_hasPullback (f ≫ g) g)
    have h1 : p ≫ pullback.fst (f ≫ g) g = pullback.fst g' φ := by simp [p]
    rw [h1, hf]; simpa [φ] using IsPullback.of_hasPullback g' φ
  have hOut : IsPullback ((f ∣_ U.1) ≫ hU.isoSpec.hom) (f ⁻¹ᵁ U.1).ι
      (hU.isoSpec.inv ≫ U.1.ι) f := by
    simpa only [Category.comp_id] using (isPullback_morphismRestrict f U.1).paste_horiz
      (IsPullback.of_horiz_isIso (fst := hU.isoSpec.hom) (snd := U.1.ι)
        (f := hU.isoSpec.inv ≫ U.1.ι) (g := 𝟙 X) ⟨by simp⟩)
  have hpb : IsPullback j (f ⁻¹ᵁ U.1).ι p (f.graphOver g) :=
    IsPullback.of_right (by simpa [j] using hOut) hcomm hR.flip
  have _ : IsClosedImmersion j := MorphismProperty.of_isPullback hpb.flip inferInstance
  have hfac : j ≫ pullback.snd g' φ = (f ∣_ U.1) ≫ hU.isoSpec.hom := pullback.lift_snd _ _ _
  rw [← hfac]
  exact IsProjective.comp_closedImmersion j (pullback.snd g' φ)

private structure FinProjProd (R : Type u) [CommRing R] {m : ℕ}
    (P : Fin m → Scheme.{u}) [∀ i, (P i).Over (Spec (.of R))] where
  carrier : Scheme.{u}
  over : carrier.Over (Spec (.of R))
  proj : carrier.IsProjectiveOver R
  π : ∀ i : Fin m, carrier ⟶ P i
  π_over : ∀ i : Fin m, π i ≫ (P i ↘ Spec (.of R)) = carrier ↘ Spec (.of R)
  lift : ∀ {T : Scheme.{u}} [T.Over (Spec (.of R))] (k : ∀ i : Fin m, T ⟶ P i),
    (∀ i, k i ≫ (P i ↘ Spec (.of R)) = T ↘ Spec (.of R)) →
    { h : T ⟶ carrier //
      h ≫ (carrier ↘ Spec (.of R)) = T ↘ Spec (.of R) ∧ ∀ i, h ≫ π i = k i }

private noncomputable def finProjProdMk (R : Type u) [CommRing R] :
    ∀ (m : ℕ) (P : Fin (m + 1) → Scheme.{u}) [∀ i, (P i).Over (Spec (.of R))]
      [∀ i, (P i).IsProjectiveOver R], FinProjProd R P
  | 0, P, _, _ =>
    { carrier := P 0
      over := inferInstance
      proj := inferInstance
      π := fun i ↦ eqToHom (congrArg P (Fin.ext (by omega)))
      π_over := fun i ↦ by obtain rfl : i = 0 := Fin.ext (by omega); simp
      lift := fun k hk ↦ ⟨k 0, hk 0, fun i ↦ by obtain rfl : i = 0 := Fin.ext (by omega); simp⟩ }
  | m + 1, P, _, _ => by
    let prev := finProjProdMk R m (fun i : Fin (m + 1) ↦ P i.castSucc)
    let _ := prev.over
    let _ := prev.proj
    let Q := pullback (prev.carrier ↘ Spec (.of R)) (P (Fin.last (m + 1)) ↘ Spec (.of R))
    refine
      { carrier := Q
        over := inferInstance
        proj := Scheme.instIsProjectiveOverPullback R
        π := Fin.lastCases (pullback.snd _ _) (fun j ↦ pullback.fst _ _ ≫ prev.π j)
        π_over := Fin.lastCases (by simp; rfl) (fun j ↦ by
          simp only [Fin.lastCases_castSucc, Category.assoc, prev.π_over j]
          exact pullback.condition)
        lift := fun {T} _ k hk ↦ ?_ }
    let hPrev := prev.lift (fun j ↦ k j.castSucc) (fun j ↦ hk j.castSucc)
    refine ⟨pullback.lift hPrev.1 (k (Fin.last (m + 1)))
      (hPrev.2.1.trans (hk (Fin.last (m + 1))).symm), ?_,
      Fin.lastCases (by simp) (fun j ↦ by simp [hPrev.2.2 j])⟩
    change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ _ = _
    rw [pullback.lift_snd_assoc, hk]

private lemma isDominant_lift_openImmersion
    {W X : Scheme.{u}} (j : W ⟶ X) [IsDominant j] (U : X.Opens)
    (hU : Set.range j ⊆ Set.range U.ι) :
    IsDominant (IsOpenImmersion.lift U.ι j hU) := by
  refine ⟨denseRange_iff_closure_range.mpr <| Set.eq_univ_of_forall fun u ↦
    mem_closure_iff.mpr fun V hV huV ↦ ?_⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, w, hw⟩ := j.denseRange.inter_open_nonempty _
    (U.2.isOpenEmbedding_subtypeVal.isOpenMap V hV) ⟨U.ι u, u, huV, rfl⟩
  exact ⟨v, hv, w, U.ι.isOpenEmbedding.injective <| by
    have hv' : U.ι v = v.1 := rfl
    rw [hv']
    simpa only [Scheme.Hom.comp_apply] using
      (congrArg (fun φ : W ⟶ X ↦ φ w) (IsOpenImmersion.lift_fac U.ι j hU)).trans hw⟩

private lemma isClosedImmersion_of_isEmpty_source {X Y : Scheme.{u}} [IsEmpty X] (f : X ⟶ Y) :
    IsClosedImmersion f where
  isClosedEmbedding :=
    { toIsInducing := ⟨TopologicalSpace.ext (funext fun s ↦ by
        rw [Set.eq_empty_of_isEmpty s]; simp)⟩
      injective := fun x ↦ isEmptyElim x
      isClosed_range := (Set.range_eq_empty_iff.mpr ‹_›).symm ▸ isClosed_empty }
  stalkMap_surjective x := isEmptyElim x

private lemma exists_finite_nonempty_affineOpens_cover
    (X : Scheme.{u}) [CompactSpace X] [Nonempty X] :
    ∃ (m : ℕ) (U : Fin (m + 1) → X.affineOpens),
      (⨆ i, (U i).1) = ⊤ ∧ ∀ i, ((U i).1 : Set X).Nonempty := by
  let 𝒰 := X.affineCover.finiteSubcover
  classical
  let t := Finset.univ.filter fun i : 𝒰.I₀ ↦ ((𝒰.f i).opensRange : Set X).Nonempty
  have hcard : 0 < t.card := Finset.card_pos.mpr <| by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (𝒰.iSup_opensRange ▸ Opens.mem_top x)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi⟩⟩
  let idx (i : Fin (t.card - 1 + 1)) := t.equivFin.symm (i.cast (Nat.sub_add_cancel hcard))
  refine ⟨t.card - 1, fun i ↦ ⟨(𝒰.f (idx i).1).opensRange, isAffineOpen_opensRange _⟩,
    top_unique fun x _ ↦ ?_, fun i ↦ (Finset.mem_filter.mp (idx i).2).2⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (𝒰.iSup_opensRange ▸ Opens.mem_top x)
  let j := (t.equivFin ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hi⟩⟩⟩).cast
    (Nat.sub_add_cancel hcard).symm
  have hj : (idx j).1 = i := by
    have hcast : j.cast (Nat.sub_add_cancel hcard) =
        t.equivFin ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hi⟩⟩⟩ := Fin.ext rfl
    dsimp only [idx]; rw [hcast, Equiv.symm_apply_apply]
  refine Opens.mem_iSup.mpr ⟨j, ?_⟩
  change x ∈ (𝒰.f (idx j).1).opensRange
  exact hj.symm ▸ hi

private lemma isAffineOpen_iInf_fin {X : Scheme.{u}} [X.IsSeparated] :
    ∀ {m : ℕ} (U : Fin (m + 1) → X.affineOpens), IsAffineOpen (⨅ i, (U i).1)
  | 0, U => by
    have heq : (⨅ i : Fin 1, (U i).1) = (U 0).1 := by ext x; simp
    exact heq ▸ (U 0).2
  | m + 1, U => by
    have heq : (⨅ i : Fin (m + 2), (U i).1) =
        (⨅ i : Fin (m + 1), (U i.castSucc).1) ⊓ (U (Fin.last (m + 1))).1 := by
      ext x; simp only [Opens.coe_iInf, Opens.coe_inf, Set.mem_iInter, Set.mem_inter_iff,
        Fin.forall_fin_succ']
    exact heq ▸ (isAffineOpen_iInf_fin (fun i ↦ U i.castSucc)).inf (U (Fin.last (m + 1))).2

private lemma exists_projective_open_compactification
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [LocallyOfFiniteType (X ↘ Spec (.of R))] (U : X.affineOpens) :
    ∃ (P : Scheme.{u}) (_ : P.Over (Spec (.of R))) (_ : P.IsProjectiveOver R)
      (j : U.1.toScheme ⟶ P),
      IsOpenImmersion j ∧ j ≫ (P ↘ Spec (.of R)) = U.1.ι ≫ (X ↘ Spec (.of R)) := by
  have _ : IsAffine U.1.toScheme := U.2
  obtain ⟨D, hD⟩ := exists_isProjectiveOver_denseCompactification_of_isQuasiAffine
    (U.1.ι ≫ (X ↘ Spec (.of R)))
  let _ : D.obj.Xbar.Over (Spec (.of R)) := ⟨D.obj.p⟩
  have hproj_p : IsProjective D.obj.p :=
    (MorphismProperty.cancel_right_of_respectsIso @IsProjective D.obj.p
      (Spec (.of R)).toSpecΓ).mp
      (@Scheme.IsProjectiveOver.isProjective Γ(Spec (.of R), ⊤) _ D.obj.Xbar
        ⟨D.obj.p ≫ (Spec (.of R)).toSpecΓ⟩ hD)
  exact ⟨D.obj.Xbar, ⟨D.obj.p⟩, @IsProjective.isProjectiveOver R _ D.obj.Xbar ⟨D.obj.p⟩ hproj_p,
    D.obj.j, inferInstance, D.obj.obj.ι_π⟩

/-- **Chow's lemma for an integral proper scheme over an affine base**: for any integral proper
scheme `X` over `Spec R` (with `R` an arbitrary commutative ring), there exist a projective
`R`-scheme `X'`, a `Spec R`-morphism `f : X' ⟶ X`, and a nonempty open subset `W ⊆ X` such that
`f ∣_ W` is an isomorphism and `(f ∣_ U.1) ≫ U.2.isoSpec.hom` is projective for every affine open
`U` of `X`. -/
theorem exists_chow_dominating_projective
    {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of R))] :
    ∃ (X' : Scheme.{u}) (_ : X'.Over (Spec (.of R))) (_ : X'.IsProjectiveOver R)
      (f : X' ⟶ X) (W : X.Opens),
      f ≫ (X ↘ Spec (.of R)) = (X' ↘ Spec (.of R)) ∧
      (W : Set X).Nonempty ∧
      IsIso (f ∣_ W) ∧
      ∀ U : X.affineOpens, IsProjective ((f ∣_ U.1) ≫ U.2.isoSpec.hom) := by
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have _ : X.IsSeparated := ⟨by rw [← terminal.comp_from (X ↘ Spec (.of R))]; infer_instance⟩
  obtain ⟨m, U, hU_cov, hU_ne⟩ := exists_finite_nonempty_affineOpens_cover X
  choose P hPover hPproj j hj_open hj_fac using fun i ↦
    exists_projective_open_compactification (R := R) (U i)
  let _ := hPover; let _ := hPproj; let _ := hj_open
  let prod := finProjProdMk R m P
  let _ := prod.over; let _ := prod.proj
  let W : X.Opens := ⨅ i, (U i).1
  have hW_ne : (W : Set X).Nonempty := ⟨genericPoint X, by
    rw [Opens.coe_iInf, Set.mem_iInter]
    exact fun i ↦ let ⟨x, hx⟩ := hU_ne i; (genericPoint_specializes x).mem_open (U i).1.isOpen hx⟩
  have _ : IsAffine W.toScheme := isAffineOpen_iInf_fin U
  have _ : IsReduced W.toScheme := inferInstance
  let _ : W.toScheme.Over (Spec (.of R)) := ⟨W.ι ≫ (X ↘ Spec (.of R))⟩
  let kLift := prod.lift (fun i ↦ X.homOfLE (iInf_le (fun l ↦ (U l).1) i) ≫ j i)
    (fun i ↦ by rw [Category.assoc, hj_fac i, Scheme.homOfLE_ι_assoc]; rfl)
  let k := kLift.1
  let XP := pullback (X ↘ Spec (.of R)) (prod.carrier ↘ Spec (.of R))
  let ψ : W.toScheme ⟶ XP := pullback.lift W.ι k kLift.2.1.symm
  have _ : XP.IsSeparated := ⟨by
    rw [← terminal.comp_from (pullback.fst (X ↘ Spec (.of R)) (prod.carrier ↘ Spec (.of R)) ≫
      (X ↘ Spec (.of R)))]
    infer_instance⟩
  have _ : QuasiCompact ψ := by
    have hψfst : ψ ≫ pullback.fst (X ↘ Spec (.of R)) (prod.carrier ↘ Spec (.of R)) = W.ι :=
      pullback.lift_fst _ _ _
    have _ : QuasiCompact
        (ψ ≫ pullback.fst (X ↘ Spec (.of R)) (prod.carrier ↘ Spec (.of R)) ≫
          (X ↘ Spec (.of R))) := by rw [← Category.assoc, hψfst]; infer_instance
    exact QuasiCompact.of_comp ψ
      (pullback.fst (X ↘ Spec (.of R)) (prod.carrier ↘ Spec (.of R)) ≫ (X ↘ Spec (.of R)))
  let X' := ψ.image
  let ι' : X' ⟶ XP := ψ.imageι
  let j' : W.toScheme ⟶ X' := ψ.toImage
  have _ : IsReduced X' := inferInstance
  have _ : IsDominant j' := inferInstance
  let f : X' ⟶ X := ι' ≫ pullback.fst _ _
  let g : X' ⟶ prod.carrier := ι' ≫ pullback.snd _ _
  have hf_over : f ≫ (X ↘ Spec (.of R)) = g ≫ (prod.carrier ↘ Spec (.of R)) := by
    simp only [f, g, Category.assoc, pullback.condition]
  have hj'f : j' ≫ f = W.ι := by
    rw [← Category.assoc, ψ.toImage_imageι]; exact pullback.lift_fst _ _ _
  have hj'g : j' ≫ g = k := by
    rw [← Category.assoc, ψ.toImage_imageι]; exact pullback.lift_snd _ _ _
  have hfw (w : W.toScheme) : f (j' w) = W.ι w := by
    simpa [Scheme.Hom.comp_apply] using congrArg (fun φ : W.toScheme ⟶ X ↦ φ w) hj'f
  have liftDom (V : X'.Opens) (hV : ∀ w : W.toScheme, j' w ∈ V) :
      ∃ s : W.toScheme ⟶ V.toScheme, s ≫ V.ι = j' ∧ IsDominant s := by
    have hr : Set.range j' ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨w, rfl⟩; exact hV w
    exact ⟨IsOpenImmersion.lift V.ι j' hr, IsOpenImmersion.lift_fac _ _ _,
      isDominant_lift_openImmersion j' V hr⟩
  have hW_iso : IsIso (f ∣_ W) := by
    obtain ⟨s, hsι, _⟩ := liftDom (f ⁻¹ᵁ W) fun w ↦ Set.mem_preimage.mpr (hfw w ▸ w.2)
    have hsf : s ≫ (f ∣_ W) = 𝟙 W.toScheme := by
      rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hsι, hj'f,
        Category.id_comp]
    have _ : IsReduced (f ⁻¹ᵁ W).toScheme := inferInstance
    have _ : IsSeparated ((f ⁻¹ᵁ W).ι ≫ f ≫ (X ↘ Spec (.of R))) := inferInstance
    refine ⟨⟨s, ext_of_isDominant_of_isSeparated ((f ⁻¹ᵁ W).ι ≫ f ≫ (X ↘ Spec (.of R))) ?_ s ?_,
      hsf⟩⟩
    · rw [Category.id_comp, Category.assoc, ← Category.assoc s, hsι, ← Category.assoc j',
        hj'f, ← Category.assoc (f ∣_ W), morphismRestrict_ι, Category.assoc]
    · rw [← Category.assoc, hsf, Category.id_comp, Category.comp_id]
  have _ : IsProper g := inferInstance
  let O (i : Fin (m + 1)) : prod.carrier.Opens := prod.π i ⁻¹ᵁ (j i).opensRange
  let αU (i : Fin (m + 1)) : (O i).toScheme ⟶ (U i).1.toScheme :=
    IsOpenImmersion.lift (j i) ((O i).ι ≫ prod.π i) (by rintro _ ⟨p, rfl⟩; exact p.2)
  have hαU (i) : αU i ≫ j i = (O i).ι ≫ prod.π i := IsOpenImmersion.lift_fac _ _ _
  let α (i : Fin (m + 1)) : (O i).toScheme ⟶ X := αU i ≫ (U i).1.ι
  have hα_over (i) : α i ≫ (X ↘ Spec (.of R)) = (O i).ι ≫ (prod.carrier ↘ Spec (.of R)) := by
    rw [← prod.π_over i, ← Category.assoc, ← hαU i, Category.assoc, Category.assoc, hj_fac i]
  have hU_le_O (i) : f ⁻¹ᵁ (U i).1 ≤ g ⁻¹ᵁ O i := by
    obtain ⟨j'_i, hj'_i, _⟩ := liftDom (f ⁻¹ᵁ (U i).1) fun w ↦
      Set.mem_preimage.mpr (hfw w ▸ (iInf_le (fun l ↦ (U l).1) i) w.2)
    have _ : IsReduced (f ⁻¹ᵁ (U i).1).toScheme := inferInstance
    have heq_i : (f ⁻¹ᵁ (U i).1).ι ≫ g ≫ prod.π i = (f ∣_ (U i).1) ≫ j i := by
      refine ext_of_isDominant_of_isSeparated (P i ↘ Spec (.of R)) ?_ j'_i ?_
      · rw [Category.assoc, Category.assoc, prod.π_over i, ← hf_over, Category.assoc (f ∣_ (U i).1),
          hj_fac i, ← Category.assoc (f ∣_ (U i).1), morphismRestrict_ι, Category.assoc]
        simp only [f, Category.assoc]
      · have hj'f_i : j'_i ≫ (f ∣_ (U i).1) = X.homOfLE (iInf_le (fun l ↦ (U l).1) i) := by
          rw [← cancel_mono (U i).1.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc j'_i,
            hj'_i, hj'f, Scheme.homOfLE_ι]
        rw [← Category.assoc j'_i, hj'_i, ← Category.assoc j', hj'g, kLift.2.2 i,
          ← Category.assoc j'_i, hj'f_i]
    intro x hx
    exact ⟨(f ∣_ (U i).1) ⟨x, hx⟩,
      (congrArg (fun φ : (f ⁻¹ᵁ (U i).1).toScheme ⟶ P i ↦ φ ⟨x, hx⟩) heq_i).symm⟩
  have hg_O_closed (i) : IsClosedImmersion (g ∣_ O i) := by
    obtain ⟨j'_Oi, hj'_Oi, _⟩ := liftDom (g ⁻¹ᵁ O i) fun w ↦
      hU_le_O i (Set.mem_preimage.mpr (hfw w ▸ (iInf_le (fun l ↦ (U l).1) i) w.2))
    have _ : IsReduced (g ⁻¹ᵁ O i).toScheme := inferInstance
    have hf_eq_gα : (g ⁻¹ᵁ O i).ι ≫ f = (g ∣_ O i) ≫ α i := by
      refine ext_of_isDominant_of_isSeparated (X ↘ Spec (.of R)) ?_ j'_Oi ?_
      · rw [Category.assoc, hf_over, Category.assoc (g ∣_ O i), hα_over i,
          ← Category.assoc (g ∣_ O i), morphismRestrict_ι]
        simp only [g, Category.assoc]
      · have hj'g_Oi : j'_Oi ≫ (g ∣_ O i) ≫ αU i = X.homOfLE (iInf_le (fun l ↦ (U l).1) i) := by
          rw [← cancel_mono (j i), Category.assoc, Category.assoc, hαU i,
            ← Category.assoc (g ∣_ O i), morphismRestrict_ι, Category.assoc, ← Category.assoc j'_Oi,
            hj'_Oi, ← Category.assoc j', hj'g, kLift.2.2 i]
        dsimp only [α]
        rw [← Category.assoc j'_Oi, hj'_Oi, hj'f, ← Category.assoc (g ∣_ O i),
          ← Category.assoc j'_Oi, hj'g_Oi, Scheme.homOfLE_ι]
    let σ : (O i).toScheme ⟶ XP := pullback.lift (α i) (O i).ι (hα_over i)
    let Vi : XP.Opens := pullback.snd (X ↘ Spec (.of R)) (prod.carrier ↘ Spec (.of R)) ⁻¹ᵁ O i
    have hσ_range : Set.range σ ⊆ Set.range Vi.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      have hsp : pullback.snd (X ↘ Spec (.of R)) (prod.carrier ↘ Spec (.of R)) (σ p) = (O i).ι p :=
        by simpa only [Scheme.Hom.comp_apply] using
          congrArg (fun φ : (O i).toScheme ⟶ prod.carrier ↦ φ p) (pullback.lift_snd _ _ _)
      exact Set.mem_preimage.mpr (hsp ▸ p.2)
    let σ' := IsOpenImmersion.lift Vi.ι σ hσ_range
    have hσ'sep : IsSeparated σ' := by
      have _ : IsSeparated (σ' ≫ Vi.ι ≫ pullback.snd (X ↘ Spec (.of R))
          (prod.carrier ↘ Spec (.of R))) := by
        rw [← Category.assoc, IsOpenImmersion.lift_fac, pullback.lift_snd]; infer_instance
      exact IsSeparated.of_comp σ' (Vi.ι ≫ pullback.snd (X ↘ Spec (.of R))
        (prod.carrier ↘ Spec (.of R)))
    let ePre : (g ⁻¹ᵁ O i).toScheme ≅ (ι' ⁻¹ᵁ Vi).toScheme := X'.isoOfEq rfl
    have hcomp_closed : (g ∣_ O i) ≫ σ' = ePre.hom ≫ (ι' ∣_ Vi) := by
      rw [← cancel_mono Vi.ι, Category.assoc, IsOpenImmersion.lift_fac, Category.assoc,
        morphismRestrict_ι, ← Category.assoc ePre.hom]
      dsimp only [ePre, Scheme.isoOfEq]
      rw [IsOpenImmersion.isoOfRangeEq_hom_fac]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← hf_eq_gα]; rfl
      · rw [Category.assoc, pullback.lift_snd, morphismRestrict_ι]; rfl
    have _ : IsClosedImmersion ((g ∣_ O i) ≫ σ') := hcomp_closed ▸ inferInstance
    exact IsClosedImmersion.of_comp (f := g ∣_ O i) (g := σ')
  let Ocompl : prod.carrier.Opens := ⟨(Set.range g)ᶜ,
    (Set.image_univ ▸ g.isClosedMap _ isClosed_univ).isOpen_compl⟩
  let Ucov : Option (Fin (m + 1)) → prod.carrier.Opens := fun o ↦ o.elim Ocompl O
  have hg_closed : IsClosedImmersion g := by
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) Ucov
      (top_unique fun p _ ↦ by
        by_cases hp : p ∈ Set.range g
        · obtain ⟨x, rfl⟩ := hp
          obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU_cov ▸ Opens.mem_top (f x))
          exact Opens.mem_iSup.mpr ⟨some i, hU_le_O i hi⟩
        · exact Opens.mem_iSup.mpr ⟨none, hp⟩)]
    rintro (_ | i)
    · have _ : IsEmpty (g ⁻¹ᵁ Ocompl).toScheme := ⟨fun x ↦ x.2 ⟨x.1, rfl⟩⟩
      exact isClosedImmersion_of_isEmpty_source (g ∣_ Ocompl)
    · exact hg_O_closed i
  let X'over : X'.Over (Spec (.of R)) := ⟨g ≫ (prod.carrier ↘ Spec (.of R))⟩
  have hX'proj : @Scheme.IsProjectiveOver R _ X' X'over :=
    @Scheme.IsProjectiveOver.of_isClosedImmersion R _ X' X'over prod.carrier prod.over prod.proj
      g hg_closed ⟨rfl⟩
  exact ⟨X', X'over, hX'proj, f, W, hf_over, hW_ne, hW_iso, fun U ↦
    @isProjective_restrict_comp_isoSpec R _ X X' _ X'over _ hX'proj f hf_over U⟩

end AlgebraicGeometry
