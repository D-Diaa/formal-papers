module

public import PaperLib.AlgebraicGeometry.MotivicHomotopy.NisnevichExcision.DistinguishedSquare

import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Mayer--Vietoris Sheaf Excision on Nisnevich Sites and Witnesses

This module proves Morel--Voevodsky Mayer--Vietoris pullback excision
$\mathcal{F}(X) \xrightarrow{\sim} \mathcal{F}(U) \times_{\mathcal{F}(W)} \mathcal{F}(V)$ for
Nisnevich sheaves of types on the big Nisnevich site `Scheme.{u}`, the smooth Nisnevich site
`SmoothOver S`, and the small Nisnevich site `B.Etale`, together with explicit excision
equivalences and domain-authentic positive and negative witnesses over `ℚ` and `ℙ¹_R`.

## Main declarations

- `AlgebraicGeometry.isPullback_sheaf_of_isElementaryDistinguishedSquare`,
  `AlgebraicGeometry.sheafExcisionEquiv`: Mayer--Vietoris excision on the big Nisnevich site.
- `AlgebraicGeometry.SmoothOver.isPullback_sheaf_of_isElementaryDistinguishedSquare`,
  `AlgebraicGeometry.SmoothOver.sheafExcisionEquiv`: Mayer--Vietoris excision on the smooth
  Nisnevich site $(\mathrm{Sm}_S)_{\mathrm{Nis}}$.
- `AlgebraicGeometry.Scheme.isPullback_smallNisnevich_sheaf_of_distinguishedSquare`,
  `AlgebraicGeometry.Scheme.smallNisnevichSheafExcisionEquiv`: Mayer--Vietoris excision on the
  small Nisnevich site $B_{\mathrm{Nis}}$.
- `AlgebraicGeometry.isElementaryDistinguishedSquare_projectiveLineCharts`,
  `AlgebraicGeometry.RatQuadraticEtaleRing`, `AlgebraicGeometry.ratQuadraticEtaleHom`,
  `AlgebraicGeometry.not_exists_field_lift_ratQuadraticEtaleHom`,
  `AlgebraicGeometry.not_isNisnevichCovering_ratQuadraticEtaleHom`,
  `AlgebraicGeometry.SmoothOver.not_isNisnevichCovering_ratQuadraticEtale`,
  `AlgebraicGeometry.not_isElementaryDistinguishedSquare_ratQuadraticEtaleHom`: positive and
  negative witnesses over $\mathbb{P}^1_R$ and $\mathbb{Q}$.
-/

@[expose] public noncomputable section

universe v u

open CategoryTheory Limits Opposite TopologicalSpace Polynomial
  AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

/-! ### 1. Mayer--Vietoris Sheaf Excision on Big, Smooth, and Small Nisnevich Sites -/

section SheafExcision

private lemma isPullback_of_faithful_full_over {C : Type*} [Category* C] {S : Scheme.{u}}
    (G : C ⥤ Over S) [G.Full] [G.Faithful] {W U V X : C}
    (r : W ⟶ U) (q : W ⟶ V) (j : U ⟶ X) (p : V ⟶ X)
    (hpb₀ : IsPullback (G.map r).left (G.map q).left (G.map j).left (G.map p).left) :
    IsPullback r q j p := by
  have hw : r ≫ j = q ≫ p := G.map_injective <| Over.OverMorphism.ext <| by
    rw [G.map_comp, G.map_comp, Over.comp_left, Over.comp_left]; exact hpb₀.w
  refine IsPullback.of_isLimit (c := PullbackCone.mk r q hw) <| PullbackCone.IsLimit.mk _
    (fun s ↦ G.preimage <| Over.homMk
      (hpb₀.lift (G.map s.fst).left (G.map s.snd).left
        (by simpa only [Functor.map_comp, Over.comp_left] using
          congrArg (fun m ↦ (G.map m).left) s.condition))
      (by rw [← Over.w (G.map r), ← Category.assoc, IsPullback.lift_fst, Over.w (G.map s.fst)]))
    (fun s ↦ G.map_injective <| Over.OverMorphism.ext <| by
      rw [G.map_comp, G.map_preimage]; exact hpb₀.lift_fst _ _ _)
    (fun s ↦ G.map_injective <| Over.OverMorphism.ext <| by
      rw [G.map_comp, G.map_preimage]; exact hpb₀.lift_snd _ _ _)
    (fun s m hm1 hm2 ↦ G.map_injective <| Over.OverMorphism.ext <| by
      rw [G.map_preimage]
      refine hpb₀.hom_ext ?_ ?_
      · have h1 := congrArg (fun k ↦ (G.map k).left) hm1
        rw [G.map_comp, Over.comp_left] at h1; exact h1.trans (hpb₀.lift_fst _ _ _).symm
      · have h2 := congrArg (fun k ↦ (G.map k).left) hm2
        rw [G.map_comp, Over.comp_left] at h2; exact h2.trans (hpb₀.lift_snd _ _ _).symm)

private lemma isPullback_sheaf_of_twoArrows {C : Type*} [Category* C] {W U V X VV Q : C}
    (r : W ⟶ U) (q : W ⟶ V) (j : U ⟶ X) (p : V ⟶ X) [Mono j] (hpb : IsPullback r q j p)
    (π₁ π₂ : VV ⟶ V) (hpb_VV : IsPullback π₁ π₂ p p)
    (Δ : V ⟶ VV) (hΔ₁ : Δ ≫ π₁ = 𝟙 V) (hΔ₂ : Δ ≫ π₂ = 𝟙 V)
    (ιQ : Q ⟶ VV) (πU : Q ⟶ U) (hQ : ιQ ≫ π₁ ≫ p = πU ≫ j) (F : Cᵒᵖ ⥤ Type v)
    (hsheaf_X : Presieve.IsSheafFor F
      (Presieve.ofArrows (fun b : Bool ↦ Bool.rec U V b) (fun b ↦ Bool.rec j p b)))
    (hsheaf_VV : Presieve.IsSheafFor F
      (Presieve.ofArrows (fun b : Bool ↦ Bool.rec V Q b) (fun b ↦ Bool.rec Δ ιQ b))) :
    IsPullback (F.map j.op) (F.map p.op) (F.map r.op) (F.map q.op) := by
  let fam : Bool → C := fun b ↦ Bool.rec U V b
  let arr : ∀ b, fam b ⟶ X := fun b ↦ Bool.rec j p b
  let famV : Bool → C := fun b ↦ Bool.rec V Q b
  let arrV : ∀ b, famV b ⟶ VV := fun b ↦ Bool.rec Δ ιQ b
  change Presieve.IsSheafFor F (Presieve.ofArrows fam arr) at hsheaf_X
  change Presieve.IsSheafFor F (Presieve.ofArrows famV arrV) at hsheaf_VV
  rw [Presieve.isSheafFor_arrows_iff] at hsheaf_X hsheaf_VV
  have hVV_sep {t₁ t₂ : F.obj (op VV)}
      (h1 : F.map Δ.op t₁ = F.map Δ.op t₂) (h2 : F.map ιQ.op t₁ = F.map ιQ.op t₂) : t₁ = t₂ := by
    obtain ⟨_, _, huniq⟩ := hsheaf_VV (fun b ↦ Bool.rec (F.map Δ.op t₁) (F.map ιQ.op t₁) b)
      (fun i₁ i₂ Z g₁ g₂ hg ↦ by
        have := congrArg (fun m ↦ F.map m.op t₁) hg; dsimp [arrV] at this
        cases i₁ <;> cases i₂ <;> simpa [Functor.map_comp] using this)
    exact (huniq t₁ (fun b ↦ by cases b <;> rfl)).trans
      (huniq t₂ (fun b ↦ by
        cases b
        · exact h1.symm
        · exact h2.symm)).symm
  have hVV_compat (sU : F.obj (op U)) (sV : F.obj (op V)) (hsUV : F.map r.op sU = F.map q.op sV) :
      F.map π₁.op sV = F.map π₂.op sV := by
    refine hVV_sep ?_ ?_
    · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hΔ₁, hΔ₂]
    · let l₁ : Q ⟶ W := hpb.lift πU (ιQ ≫ π₁) (by rw [Category.assoc]; exact hQ.symm)
      let l₂ : Q ⟶ W := hpb.lift πU (ιQ ≫ π₂) (by rw [Category.assoc, ← hpb_VV.w]; exact hQ.symm)
      have hl1_q : l₁ ≫ q = ιQ ≫ π₁ := hpb.lift_snd _ _ _
      have hl2_q : l₂ ≫ q = ιQ ≫ π₂ := hpb.lift_snd _ _ _
      have hl1_r : l₁ ≫ r = πU := hpb.lift_fst _ _ _
      have hl2_r : l₂ ≫ r = πU := hpb.lift_fst _ _ _
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        ← hl1_q, ← hl2_q, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
        ← hsUV, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        hl1_r, hl2_r]
  have hpair_compat (sU : F.obj (op U)) (sV : F.obj (op V))
      (hsUV : F.map r.op sU = F.map q.op sV) :
      Presieve.Arrows.Compatible F arr (fun b ↦ Bool.rec sU sV b) := by
    intro i₁ i₂ Z g₁ g₂ hg
    cases i₁ <;> cases i₂ <;> dsimp [arr, fam] at g₁ g₂ hg ⊢
    · rw [(cancel_mono j).mp hg]
    · let l : Z ⟶ W := hpb.lift g₁ g₂ hg
      have hl1 : l ≫ r = g₁ := hpb.lift_fst _ _ _; have hl2 : l ≫ q = g₂ := hpb.lift_snd _ _ _
      rw [← hl1, ← hl2, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hsUV]
    · let l : Z ⟶ W := hpb.lift g₂ g₁ hg.symm
      have hl1 : l ≫ q = g₁ := hpb.lift_snd _ _ _; have hl2 : l ≫ r = g₂ := hpb.lift_fst _ _ _
      rw [← hl1, ← hl2, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hsUV]
    · let l : Z ⟶ VV := hpb_VV.lift g₁ g₂ hg
      have hl1 : l ≫ π₁ = g₁ := hpb_VV.lift_fst _ _ _
      have hl2 : l ≫ π₂ = g₂ := hpb_VV.lift_snd _ _ _
      rw [← hl1, ← hl2, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
        hVV_compat sU sV hsUV]
  have hcomm : F.map j.op ≫ F.map r.op = F.map p.op ≫ F.map q.op := by
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, hpb.w]
  refine IsPullback.of_isLimit (c := PullbackCone.mk (F.map j.op) (F.map p.op) hcomm) <|
    (PullbackCone.isLimitEquivBijective _).symm ⟨fun x₁ x₂ hx ↦ ?_, fun ⟨⟨sU, sV⟩, hsUV⟩ ↦ ?_⟩
  · have hjx : F.map j.op x₁ = F.map j.op x₂ := congrArg (fun t ↦ t.1.1) hx
    have hpx : F.map p.op x₁ = F.map p.op x₂ := congrArg (fun t ↦ t.1.2) hx
    obtain ⟨_, _, huniq⟩ := hsheaf_X (fun b ↦ Bool.rec (F.map j.op x₁) (F.map p.op x₁) b)
      (fun i₁ i₂ Z g₁ g₂ hg ↦ by
        have := congrArg (fun m ↦ F.map m.op x₁) hg; dsimp [arr] at this
        cases i₁ <;> cases i₂ <;> simpa [Functor.map_comp] using this)
    exact (huniq x₁ (fun b ↦ by cases b <;> rfl)).trans
      (huniq x₂ (fun b ↦ by
        cases b
        · exact hjx.symm
        · exact hpx.symm)).symm
  · obtain ⟨x, hx, _⟩ := hsheaf_X (fun b ↦ Bool.rec sU sV b) (hpair_compat sU sV hsUV)
    exact ⟨x, Subtype.ext (Prod.ext (hx false) (hx true))⟩

private lemma zariskiPrecoverage_diagonal_and_open_of_distinguished
    {W U V X VV Q : Scheme.{u}} {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X}
    (h : IsElementaryDistinguishedSquare r q j p)
    {π₁ π₂ : VV ⟶ V} (hpb_VV : IsPullback π₁ π₂ p p)
    (Δ : V ⟶ VV) (hΔ₁ : Δ ≫ π₁ = 𝟙 V) (hΔ₂ : Δ ≫ π₂ = 𝟙 V)
    {ιQ : Q ⟶ VV} {πU : Q ⟶ U} (hpb_Q : IsPullback ιQ πU (π₁ ≫ p) j) :
    Presieve.ofArrows (fun b : Bool ↦ Bool.rec V Q b) (fun b ↦ Bool.rec Δ ιQ b) ∈
      Scheme.zariskiPrecoverage VV := by
  obtain ⟨hj, hp, hpb, hbij, hres⟩ := (isElementaryDistinguishedSquare_iff_bijOn r q j p).mp h
  have hΔ_iso : Δ ≫ hpb_VV.isoPullback.hom = pullback.diagonal p := pullback.hom_ext
    (by rw [Category.assoc, IsPullback.isoPullback_hom_fst, hΔ₁, pullback.diagonal_fst])
    (by rw [Category.assoc, IsPullback.isoPullback_hom_snd, hΔ₂, pullback.diagonal_snd])
  have hΔ_open : IsOpenImmersion Δ := by
    have heq : Δ = pullback.diagonal p ≫ hpb_VV.isoPullback.inv := by
      rw [← hΔ_iso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact heq ▸ (inferInstance : IsOpenImmersion (pullback.diagonal p ≫ hpb_VV.isoPullback.inv))
  have hιQ_open : IsOpenImmersion ιQ :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb_Q.flip hj
  rw [Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨fun z ↦ ?_, fun b ↦ by cases b <;> dsimp <;> infer_instance⟩
  let z' : ↑(pullback p p) := hpb_VV.isoPullback.hom z
  let v₁ := pullback.fst p p z'
  let v₂ := pullback.snd p p z'
  have hv1_eq : v₁ = π₁ z := by
    dsimp [v₁, z']; rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_hom_fst]
  have hp12 : p v₁ = p v₂ := by
    change (pullback.fst p p ≫ p) z' = (pullback.snd p p ≫ p) z'; rw [pullback.condition]
  by_cases hxj : p v₁ ∈ Set.range j
  · obtain ⟨u, hu⟩ := hxj
    obtain ⟨w₀, hw1, _⟩ := Scheme.Pullback.exists_preimage_pullback z u
      (by rw [Scheme.Hom.comp_apply, ← hv1_eq, hu])
    exact ⟨true, hpb_Q.isoPullback.inv w₀, by
      rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hw1]⟩
  · have hv1 : v₁ ∈ (Set.range q)ᶜ := fun ⟨w, hw⟩ ↦
      hxj ⟨r w, by rw [← hw, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hpb.w]⟩
    have hv2 : v₂ ∈ (Set.range q)ᶜ := fun ⟨w, hw⟩ ↦
      (hp12 ▸ hxj) ⟨r w, by rw [← hw, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hpb.w]⟩
    have hv_eq : v₁ = v₂ := hbij.injOn hv1 hv2 hp12
    have hz'_eq : pullback.diagonal p v₁ = z' :=
      @Scheme.Pullback.eq_of_fst_eq_snd_eq_of_isIso _ _ _ p p (pullback.diagonal p v₁) z'
        (by rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]; rfl)
        (by rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]; exact hv_eq)
        (hres v₂ (hp12 ▸ hxj))
    exact ⟨false, v₁, (Scheme.homeoOfIso hpb_VV.isoPullback).injective <| by
      change (Δ ≫ hpb_VV.isoPullback.hom) v₁ = z'; rw [hΔ_iso, hz'_eq]⟩

private lemma isPullback_sheaf_over_of_distinguished {C : Type*} [Category* C] {S : Scheme.{u}}
    (G₀ : C ⥤ Over S) [G₀.Full] [G₀.Faithful]
    {W U V X : C} {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X}
    (h : IsElementaryDistinguishedSquare
      ((G₀ ⋙ Over.forget S).map r) ((G₀ ⋙ Over.forget S).map q)
      ((G₀ ⋙ Over.forget S).map j) ((G₀ ⋙ Over.forget S).map p))
    [HasPullback p p] [PreservesLimit (cospan p p) (G₀ ⋙ Over.forget S)]
    [HasPullback (pullback.fst p p ≫ p) j]
    [PreservesLimit (cospan (pullback.fst p p ≫ p) j) (G₀ ⋙ Over.forget S)]
    (F : Cᵒᵖ ⥤ Type v)
    (hsheaf_X : Presieve.IsSheafFor F
      (Presieve.ofArrows (fun b : Bool ↦ Bool.rec U V b) (fun b ↦ Bool.rec j p b)))
    (hsheaf_VV :
      Presieve.ofArrows
        (fun b : Bool ↦ (G₀ ⋙ Over.forget S).obj
          (Bool.rec V (pullback (pullback.fst p p ≫ p) j) b))
        (fun b ↦ (G₀ ⋙ Over.forget S).map
          (Bool.rec (pullback.diagonal p) (pullback.fst (pullback.fst p p ≫ p) j) b)) ∈
          Scheme.zariskiPrecoverage ((G₀ ⋙ Over.forget S).obj (pullback p p)) →
      Presieve.IsSheafFor F
        (Presieve.ofArrows
          (fun b : Bool ↦ Bool.rec V (pullback (pullback.fst p p ≫ p) j) b)
          (fun b ↦ Bool.rec (pullback.diagonal p) (pullback.fst (pullback.fst p p ≫ p) j) b))) :
    IsPullback (F.map j.op) (F.map p.op) (F.map r.op) (F.map q.op) := by
  let G : C ⥤ Scheme.{u} := G₀ ⋙ Over.forget S
  have : G.Faithful := Functor.Faithful.comp G₀ (Over.forget S)
  have : IsOpenImmersion (G.map j) := h.isOpenImmersion_j
  have : Mono j := G.mono_of_mono_map (inferInstanceAs (Mono (G.map j)))
  let π₁ : pullback p p ⟶ V := pullback.fst p p
  let π₂ : pullback p p ⟶ V := pullback.snd p p
  let Δ : V ⟶ pullback p p := pullback.diagonal p
  let Q : C := pullback (π₁ ≫ p) j
  let ιQ : Q ⟶ pullback p p := pullback.fst (π₁ ≫ p) j
  let πU : Q ⟶ U := pullback.snd (π₁ ≫ p) j
  have hpb_VV0 : IsPullback (G.map π₁) (G.map π₂) (G.map p) (G.map p) :=
    Functor.map_isPullback G (IsPullback.of_hasPullback p p)
  have hpb_Q0 : IsPullback (G.map ιQ) (G.map πU) (G.map π₁ ≫ G.map p) (G.map j) := by
    rw [← G.map_comp]; exact Functor.map_isPullback G (IsPullback.of_hasPullback (π₁ ≫ p) j)
  have hΔ1 : G.map Δ ≫ G.map π₁ = 𝟙 (G.obj V) :=
    (G.map_comp Δ π₁).symm.trans ((congrArg G.map (pullback.diagonal_fst p)).trans (G.map_id V))
  have hΔ2 : G.map Δ ≫ G.map π₂ = 𝟙 (G.obj V) :=
    (G.map_comp Δ π₂).symm.trans ((congrArg G.map (pullback.diagonal_snd p)).trans (G.map_id V))
  have hzar0 := zariskiPrecoverage_diagonal_and_open_of_distinguished h hpb_VV0 (G.map Δ)
    hΔ1 hΔ2 hpb_Q0
  have hzar : Presieve.ofArrows (fun b : Bool ↦ G.obj (Bool.rec V Q b))
      (fun b ↦ G.map (Bool.rec Δ ιQ b)) ∈
        Scheme.zariskiPrecoverage (G.obj (pullback p p)) := by
    rw [Scheme.ofArrows_mem_precoverage_iff] at hzar0 ⊢
    refine ⟨fun z ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨b, y, hy⟩ := hzar0.1 z
      cases b
      · exact ⟨false, y, hy⟩
      · exact ⟨true, y, hy⟩
    · cases b
      · exact hzar0.2 false
      · exact hzar0.2 true
  exact isPullback_sheaf_of_twoArrows r q j p
    (isPullback_of_faithful_full_over G₀ r q j p h.isPullback)
    π₁ π₂ (IsPullback.of_hasPullback p p) Δ (pullback.diagonal_fst p) (pullback.diagonal_snd p)
    ιQ πU pullback.condition F hsheaf_X (hsheaf_VV hzar)

/-- **Morel--Voevodsky Nisnevich sheaf excision (big Nisnevich site).**
For any elementary distinguished square `(r, q, j, p)` in `Scheme.{u}` and any Nisnevich sheaf of
types `F : Scheme.{u}ᵒᵖ ⥤ Type v`, applying `F` yields a pullback square of types
`F(X) ⟶ F(U) ×_{F(W)} F(V)`. -/
theorem isPullback_sheaf_of_isElementaryDistinguishedSquare
    {W U V X : Scheme.{u}} {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X}
    (h : IsElementaryDistinguishedSquare r q j p)
    (F : Scheme.{u}ᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf nisnevichTopology F) :
    IsPullback (F.map j.op) (F.map p.op) (F.map r.op) (F.map q.op) := by
  have := h.isOpenImmersion_j
  have hzarV := zariskiPrecoverage_diagonal_and_open_of_distinguished h
    (IsPullback.of_hasPullback p p) (pullback.diagonal p)
    (pullback.diagonal_fst p) (pullback.diagonal_snd p)
    (IsPullback.of_hasPullback (pullback.fst p p ≫ p) j)
  exact isPullback_sheaf_of_twoArrows r q j p h.isPullback
    (pullback.fst p p) (pullback.snd p p) (IsPullback.of_hasPullback p p)
    (pullback.diagonal p) (pullback.diagonal_fst p) (pullback.diagonal_snd p)
    (pullback.fst (pullback.fst p p ≫ p) j) (pullback.snd (pullback.fst p p ≫ p) j)
    pullback.condition F
    (hF.isSheafFor_of_mem_precoverage (ofArrows_mem_nisnevichPrecoverage_iff.mpr
      (isNisnevichCovering_of_isElementaryDistinguishedSquare h)))
    (hF.isSheafFor_of_mem_precoverage (ofArrows_mem_nisnevichPrecoverage_iff.mpr
      (isNisnevichCovering_of_zariski hzarV)))

section BigExcisionEquiv
variable {W U V X : Scheme.{u}} {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X}
  (h : IsElementaryDistinguishedSquare r q j p)
  (F : Scheme.{u}ᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf nisnevichTopology F)

/-- Explicit Mayer--Vietoris excision equivalence
`F(X) ≃ { s : F.obj (op U) × F.obj (op V) // F.map r.op s.1 = F.map q.op s.2 }` for a Nisnevich
sheaf of types `F` on `Scheme.{u}`. -/
def sheafExcisionEquiv :
    F.obj (op X) ≃ { s : F.obj (op U) × F.obj (op V) // F.map r.op s.1 = F.map q.op s.2 } :=
  PullbackCone.IsLimit.equivPullbackObj
    (isPullback_sheaf_of_isElementaryDistinguishedSquare h F hF).isLimit

/-- The first projection of `sheafExcisionEquiv h F hF x` is the restriction `F.map j.op x`. -/
@[simp, grind =]
theorem sheafExcisionEquiv_apply_fst (x : F.obj (op X)) :
    (sheafExcisionEquiv h F hF x).1.1 = F.map j.op x := rfl

/-- The second projection of `sheafExcisionEquiv h F hF x` is the restriction `F.map p.op x`. -/
@[simp, grind =]
theorem sheafExcisionEquiv_apply_snd (x : F.obj (op X)) :
    (sheafExcisionEquiv h F hF x).1.2 = F.map p.op x := rfl

/-- Restricting `(sheafExcisionEquiv h F hF).symm s` along `j` recovers `s.1.1`. -/
@[simp, grind =]
theorem sheafExcisionEquiv_symm_fst
    (s : { s : F.obj (op U) × F.obj (op V) // F.map r.op s.1 = F.map q.op s.2 }) :
    F.map j.op ((sheafExcisionEquiv h F hF).symm s) = s.1.1 :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst
    (isPullback_sheaf_of_isElementaryDistinguishedSquare h F hF).isLimit s

/-- Restricting `(sheafExcisionEquiv h F hF).symm s` along `p` recovers `s.1.2`. -/
@[simp, grind =]
theorem sheafExcisionEquiv_symm_snd
    (s : { s : F.obj (op U) × F.obj (op V) // F.map r.op s.1 = F.map q.op s.2 }) :
    F.map p.op ((sheafExcisionEquiv h F hF).symm s) = s.1.2 :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd
    (isPullback_sheaf_of_isElementaryDistinguishedSquare h F hF).isLimit s

end BigExcisionEquiv

namespace SmoothOver

/-- **Morel--Voevodsky Nisnevich sheaf excision on $(\mathrm{Sm}_S)_{\mathrm{Nis}}$.**
For any elementary distinguished square `(r, q, j, p)` in `SmoothOver S` and any Nisnevich sheaf of
types `F : (SmoothOver S)ᵒᵖ ⥤ Type v` for `smoothNisnevichTopology S`, applying `F` yields a
pullback square of types `F(X) ⟶ F(U) ×_{F(W)} F(V)`. -/
theorem isPullback_sheaf_of_isElementaryDistinguishedSquare {S : Scheme.{u}}
    {W U V X : SmoothOver S} {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X}
    (h : IsElementaryDistinguishedSquare r q j p)
    (F : (SmoothOver S)ᵒᵖ ⥤ Type v)
    (hF : Presieve.IsSheaf (smoothNisnevichTopology S) F) :
    IsPullback (F.map j.op) (F.map p.op) (F.map r.op) (F.map q.op) := by
  have : IsOpenImmersion ((forgetToScheme S).map j) := h.isOpenImmersion_j
  have : Etale ((forgetToScheme S).map p) := h.etale_p
  have : Smooth ((forget S).map p).left :=
    inferInstanceAs (Smooth ((forgetToScheme S).map p))
  have : Smooth ((forget S).map j).left :=
    inferInstanceAs (Smooth ((forgetToScheme S).map j))
  have : HasPullback p p := hasPullback_of_smooth_right p p
  let _ := createsPullbackOfSmoothRight p p
  have : PreservesLimit (cospan p p) (forget S ⋙ Over.forget S) :=
    Limits.comp_preservesLimit (forget S) (Over.forget S)
  have : HasPullback (pullback.fst p p ≫ p) j :=
    hasPullback_of_smooth_right (pullback.fst p p ≫ p) j
  let _ := createsPullbackOfSmoothRight (pullback.fst p p ≫ p) j
  have : PreservesLimit (cospan (pullback.fst p p ≫ p) j)
      (forget S ⋙ Over.forget S) :=
    Limits.comp_preservesLimit (forget S) (Over.forget S)
  exact isPullback_sheaf_over_of_distinguished (forget S) h F
    (hF.isSheafFor_of_mem_precoverage (ofArrows_mem_smoothNisnevichPrecoverage_iff.mpr
      (isNisnevichCovering_of_distinguishedSquare h)))
    (fun hzar ↦ hF.isSheafFor_of_mem_precoverage
      (ofArrows_mem_smoothNisnevichPrecoverage_iff.mpr
        (isNisnevichCovering_of_zariski hzar)))

section SmoothExcisionEquiv
variable {S : Scheme.{u}} {W U V X : SmoothOver S} {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X}
  (h : IsElementaryDistinguishedSquare r q j p)
  (F : (SmoothOver S)ᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf (smoothNisnevichTopology S) F)

/-- Explicit Mayer--Vietoris excision equivalence
`F(X) ≃ { s : F.obj (op U) × F.obj (op V) // F.map r.op s.1 = F.map q.op s.2 }` for a Nisnevich
sheaf of types `F` on `(SmoothOver S, smoothNisnevichTopology S)`. -/
def sheafExcisionEquiv :
    F.obj (op X) ≃ { s : F.obj (op U) × F.obj (op V) // F.map r.op s.1 = F.map q.op s.2 } :=
  PullbackCone.IsLimit.equivPullbackObj
    (isPullback_sheaf_of_isElementaryDistinguishedSquare h F hF).isLimit

/-- The first projection of `SmoothOver.sheafExcisionEquiv h F hF x` is `F.map j.op x`. -/
@[simp, grind =]
theorem sheafExcisionEquiv_apply_fst (x : F.obj (op X)) :
    (sheafExcisionEquiv h F hF x).1.1 = F.map j.op x := rfl

/-- The second projection of `SmoothOver.sheafExcisionEquiv h F hF x` is `F.map p.op x`. -/
@[simp, grind =]
theorem sheafExcisionEquiv_apply_snd (x : F.obj (op X)) :
    (sheafExcisionEquiv h F hF x).1.2 = F.map p.op x := rfl

/-- Restricting `(SmoothOver.sheafExcisionEquiv h F hF).symm s` along `j` recovers `s.1.1`. -/
@[simp, grind =]
theorem sheafExcisionEquiv_symm_fst
    (s : { s : F.obj (op U) × F.obj (op V) // F.map r.op s.1 = F.map q.op s.2 }) :
    F.map j.op ((sheafExcisionEquiv h F hF).symm s) = s.1.1 :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst
    (isPullback_sheaf_of_isElementaryDistinguishedSquare h F hF).isLimit s

/-- Restricting `(SmoothOver.sheafExcisionEquiv h F hF).symm s` along `p` recovers `s.1.2`. -/
@[simp, grind =]
theorem sheafExcisionEquiv_symm_snd
    (s : { s : F.obj (op U) × F.obj (op V) // F.map r.op s.1 = F.map q.op s.2 }) :
    F.map p.op ((sheafExcisionEquiv h F hF).symm s) = s.1.2 :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd
    (isPullback_sheaf_of_isElementaryDistinguishedSquare h F hF).isLimit s

end SmoothExcisionEquiv

end SmoothOver

namespace Scheme

/-- **Morel--Voevodsky Nisnevich sheaf excision on the small Nisnevich site $B_{\mathrm{Nis}}$.**
For any square `(r, q, j, p)` in `B.Etale` whose underlying scheme morphisms form an elementary
distinguished square and any Nisnevich sheaf of types `F : B.Etaleᵒᵖ ⥤ Type v` for
`B.smallNisnevichTopology`, applying `F` yields a pullback square of types
`F(X) ⟶ F(U) ×_{F(W)} F(V)`. -/
theorem isPullback_smallNisnevich_sheaf_of_distinguishedSquare
    {B : Scheme.{u}} {W U V X : B.Etale} {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X}
    (h : IsElementaryDistinguishedSquare r.left q.left j.left p.left)
    (F : B.Etaleᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf B.smallNisnevichTopology F) :
    IsPullback (F.map j.op) (F.map p.op) (F.map r.op) (F.map q.op) := by
  have : PreservesLimitsOfShape WalkingCospan (Etale.forget B ⋙ Over.forget B) :=
    Limits.comp_preservesLimitsOfShape (Etale.forget B) (Over.forget B)
  have hsheaf_of_cov {Z : B.Etale} {fam : Bool → B.Etale} (arr : ∀ b, fam b ⟶ Z)
      (hcov : IsNisnevichCovering (fun b ↦ (arr b).left)) :
      Presieve.IsSheafFor F (Presieve.ofArrows fam arr) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact hF _ ((B.ofArrows_mem_smallNisnevichTopology_iff arr).mpr hcov)
  have hcov_X : IsNisnevichCovering (fun b : Bool ↦
      (Bool.rec (motive := fun b ↦ Bool.rec U V b ⟶ X) j p b).left) := by
    have h0 := isNisnevichCovering_of_isElementaryDistinguishedSquare h
    refine ⟨fun b ↦ ?_, fun x ↦ ?_⟩
    · cases b
      · exact h0.etale false
      · exact h0.etale true
    · obtain ⟨b, y, hy, hiso⟩ := h0.exists_isIso x
      cases b
      · exact ⟨false, y, hy, hiso⟩
      · exact ⟨true, y, hy, hiso⟩
  refine isPullback_sheaf_over_of_distinguished (Etale.forget B) h F
    (hsheaf_of_cov _ hcov_X) fun hzar ↦ hsheaf_of_cov _ ?_
  have h0 := isNisnevichCovering_of_zariski hzar
  refine ⟨fun b ↦ ?_, fun x ↦ ?_⟩
  · cases b
    · exact h0.etale false
    · exact h0.etale true
  · obtain ⟨b, y, hy, hiso⟩ := h0.exists_isIso x
    cases b
    · exact ⟨false, y, hy, hiso⟩
    · exact ⟨true, y, hy, hiso⟩

section SmallExcisionEquiv
variable {B : Scheme.{u}} {W U V X : B.Etale} {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X}
  (h : IsElementaryDistinguishedSquare r.left q.left j.left p.left)
  (F : B.Etaleᵒᵖ ⥤ Type v) (hF : Presieve.IsSheaf B.smallNisnevichTopology F)

/-- Explicit Mayer--Vietoris excision equivalence
`F(X) ≃ { s : F.obj (op U) × F.obj (op V) // F.map r.op s.1 = F.map q.op s.2 }` for a Nisnevich
sheaf of types `F` on `(B.Etale, B.smallNisnevichTopology)`. -/
def smallNisnevichSheafExcisionEquiv :
    F.obj (op X) ≃ { s : F.obj (op U) × F.obj (op V) // F.map r.op s.1 = F.map q.op s.2 } :=
  PullbackCone.IsLimit.equivPullbackObj
    (isPullback_smallNisnevich_sheaf_of_distinguishedSquare h F hF).isLimit

/-- The first projection of `Scheme.smallNisnevichSheafExcisionEquiv h F hF x` is
`F.map j.op x`. -/
@[simp, grind =]
theorem smallNisnevichSheafExcisionEquiv_apply_fst (x : F.obj (op X)) :
    (smallNisnevichSheafExcisionEquiv h F hF x).1.1 = F.map j.op x := rfl

/-- The second projection of `Scheme.smallNisnevichSheafExcisionEquiv h F hF x` is
`F.map p.op x`. -/
@[simp, grind =]
theorem smallNisnevichSheafExcisionEquiv_apply_snd (x : F.obj (op X)) :
    (smallNisnevichSheafExcisionEquiv h F hF x).1.2 = F.map p.op x := rfl

/-- Restricting `(Scheme.smallNisnevichSheafExcisionEquiv h F hF).symm s` along `j` recovers
`s.1.1`. -/
@[simp, grind =]
theorem smallNisnevichSheafExcisionEquiv_symm_fst
    (s : { s : F.obj (op U) × F.obj (op V) // F.map r.op s.1 = F.map q.op s.2 }) :
    F.map j.op ((smallNisnevichSheafExcisionEquiv h F hF).symm s) = s.1.1 :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst
    (isPullback_smallNisnevich_sheaf_of_distinguishedSquare h F hF).isLimit s

/-- Restricting `(Scheme.smallNisnevichSheafExcisionEquiv h F hF).symm s` along `p` recovers
`s.1.2`. -/
@[simp, grind =]
theorem smallNisnevichSheafExcisionEquiv_symm_snd
    (s : { s : F.obj (op U) × F.obj (op V) // F.map r.op s.1 = F.map q.op s.2 }) :
    F.map p.op ((smallNisnevichSheafExcisionEquiv h F hF).symm s) = s.1.2 :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd
    (isPullback_smallNisnevich_sheaf_of_distinguishedSquare h F hF).isLimit s

end SmallExcisionEquiv

end Scheme

end SheafExcision

/-! ### 2. Domain-Authentic Positive and Negative Witnesses over `ℚ` and `ℙ¹_R` -/

section Witnesses

/-- **Positive witness on $\mathbb{P}^1_R$.** For any commutative ring $R$, the two standard
polynomial charts $\mathbb{A}^1_R \hookrightarrow \mathbb{P}^1_R$ and their fiber product form a
Zariski elementary distinguished square. -/
theorem isElementaryDistinguishedSquare_projectiveLineCharts (R : Type u) [CommRing R] :
    let j₀ := TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι R 0
    let j₁ := TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι R 1
    IsElementaryDistinguishedSquare (pullback.fst j₀ j₁) (pullback.snd j₀ j₁) j₀ j₁ := by
  intro j₀ j₁
  refine isElementaryDistinguishedSquare_of_isOpenImmersion
    (pullback.fst j₀ j₁) (pullback.snd j₀ j₁) j₀ j₁ (IsPullback.of_hasPullback j₀ j₁) ?_
  rw [TauCeti.AlgebraicGeometry.projectiveLine.opensRange_polynomialChartι,
    TauCeti.AlgebraicGeometry.projectiveLine.opensRange_polynomialChartι]
  exact TauCeti.AlgebraicGeometry.projectiveLine.basicOpen_coord_sup_eq_top R

/-- The quadratic étale $\mathbb{Q}$-algebra $\mathbb{Q}[X] / (X^2 - (-1)) \cong \mathbb{Q}(i)$. -/
abbrev RatQuadraticEtaleRing : Type := AdjoinRoot ((X : ℚ[X]) ^ 2 - C (-1))

/-- `RatQuadraticEtaleRing` is a nontrivial commutative ring. -/
scoped instance instNontrivialRatQuadraticEtaleRing : Nontrivial RatQuadraticEtaleRing :=
  AdjoinRoot.nontrivial _ (by rw [degree_X_pow_sub_C (by decide) (-1)]; decide)

/-- The quadratic étale scheme morphism
$\mathrm{Spec}(\mathbb{Q}[X]/(X^2 + 1)) \to \mathrm{Spec}(\mathbb{Q})$. -/
def ratQuadraticEtaleHom : Spec (.of RatQuadraticEtaleRing) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ RatQuadraticEtaleRing))

/-- Definitional expansion of `ratQuadraticEtaleHom` as `Spec.map` of the structure algebra map. -/
theorem ratQuadraticEtaleHom_def :
    ratQuadraticEtaleHom = Spec.map (CommRingCat.ofHom (algebraMap ℚ RatQuadraticEtaleRing)) := rfl

/-- `ratQuadraticEtaleHom` is an étale morphism of schemes. -/
scoped instance instEtaleRatQuadraticEtaleHom : Etale ratQuadraticEtaleHom := by
  let p : ℚ[X] := X ^ 2 - C (-1)
  have hp_monic : p.Monic := monic_X_pow_sub_C (-1) (by decide)
  have hp_sep : p.Separable := separable_X_pow_sub_C (-1) (by norm_num) (by norm_num)
  exact HasRingHomProperty.Spec_iff.mpr
    (RingHom.etale_algebraMap.mpr (hp_monic.etale_adjoinRoot_iff.mpr hp_sep))

/-- `ratQuadraticEtaleHom` is smooth, separated, locally of finite type, and quasi-compact. -/
theorem isSmoothSepFiniteType_ratQuadraticEtaleHom :
    isSmoothSepFiniteType ratQuadraticEtaleHom :=
  ⟨⟨⟨inferInstance, inferInstance⟩, inferInstance⟩, inferInstance⟩

/-- `ratQuadraticEtaleHom` is surjective on underlying scheme points. -/
scoped instance instSurjectiveRatQuadraticEtaleHom : Surjective ratQuadraticEtaleHom := ⟨fun _ ↦ by
  obtain ⟨y⟩ : Nonempty (Spec (.of RatQuadraticEtaleRing)) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  exact ⟨y, Subsingleton.elim _ _⟩⟩

/-- **Negative field-lifting witness over $\mathbb{Q}$.** The identity $\mathbb{Q}$-point
$\mathrm{id}_{\mathrm{Spec}(\mathbb{Q})}$ admits no lift along `ratQuadraticEtaleHom`. -/
theorem not_exists_field_lift_ratQuadraticEtaleHom :
    ¬ ∃ g : Spec (.of ℚ) ⟶ Spec (.of RatQuadraticEtaleRing),
        g ≫ ratQuadraticEtaleHom = 𝟙 (Spec (.of ℚ)) := by
  rintro ⟨g, hg⟩
  let ψ : CommRingCat.of RatQuadraticEtaleRing ⟶ CommRingCat.of ℚ := Spec.preimage g
  have hcomp : CommRingCat.ofHom (algebraMap ℚ RatQuadraticEtaleRing) ≫ ψ =
      𝟙 (CommRingCat.of ℚ) := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]; exact hg)
  let p : ℚ[X] := X ^ 2 - C (-1)
  let r : ℚ := ψ.hom (AdjoinRoot.root p)
  have hr : r ^ 2 - (-1) = 0 := by
    have hmap := congrArg ψ.hom (by simpa [p] using AdjoinRoot.eval₂_root p :
      (AdjoinRoot.root p) ^ 2 - algebraMap ℚ (AdjoinRoot p) (-1) = 0)
    have h1 : ψ.hom (algebraMap ℚ (AdjoinRoot p) (-1)) = -1 := congr($hcomp (-1))
    simpa [r, h1] using hmap
  linarith [sq_nonneg r]

/-- **Negative Nisnevich covering witness over $\mathbb{Q}$.** Although `ratQuadraticEtaleHom` is
surjective and étale, the singleton family `{ratQuadraticEtaleHom}` is not a Nisnevich covering. -/
theorem not_isNisnevichCovering_ratQuadraticEtaleHom :
    ¬ IsNisnevichCovering (Function.const PUnit.{1} ratQuadraticEtaleHom) := by
  rw [TauCeti.AlgebraicGeometry.Scheme.isNisnevichCovering_iff_forall_field_lift]
  rintro ⟨_, hlift⟩
  obtain ⟨_, g, hg⟩ := hlift ℚ (𝟙 (Spec (.of ℚ)))
  exact not_exists_field_lift_ratQuadraticEtaleHom ⟨g, hg⟩

namespace SmoothOver

/-- `Spec (.of RatQuadraticEtaleRing)` as an object of `SmoothOver (Spec (.of ℚ))`. -/
def ratQuadraticEtaleObj : SmoothOver (Spec (.of ℚ)) :=
  mk ratQuadraticEtaleHom

/-- Structure morphism `ratQuadraticEtaleObj ⟶ base (Spec (.of ℚ))` in
`SmoothOver (Spec (.of ℚ))`. -/
def ratQuadraticEtaleMor : ratQuadraticEtaleObj ⟶ base (Spec (.of ℚ)) :=
  homMk ratQuadraticEtaleHom (Category.comp_id _)

/-- In `SmoothOver (Spec (.of ℚ))`, the singleton family `{ratQuadraticEtaleMor}` is étale and
surjective on schemes but is not a Nisnevich covering. -/
theorem not_isNisnevichCovering_ratQuadraticEtale :
    ¬ IsNisnevichCovering (Function.const PUnit.{1} ratQuadraticEtaleMor) :=
  not_isNisnevichCovering_ratQuadraticEtaleHom

end SmoothOver

/-- Pairing the empty open immersion $\bot \hookrightarrow \mathrm{Spec}(\mathbb{Q})$ with
`ratQuadraticEtaleHom` forms a Cartesian square of an open immersion and an étale morphism that is
**not** an elementary distinguished square. -/
theorem not_isElementaryDistinguishedSquare_ratQuadraticEtaleHom :
    let j : (⊥ : (Spec (.of ℚ)).Opens).toScheme ⟶ Spec (.of ℚ) := (⊥ : (Spec (.of ℚ)).Opens).ι
    ¬ IsElementaryDistinguishedSquare
        (pullback.fst j ratQuadraticEtaleHom) (pullback.snd j ratQuadraticEtaleHom)
        j ratQuadraticEtaleHom := by
  intro j hsq
  have hnis := isNisnevichCovering_of_isElementaryDistinguishedSquare hsq
  rw [TauCeti.AlgebraicGeometry.Scheme.isNisnevichCovering_iff_forall_field_lift] at hnis
  obtain ⟨b, g, hg⟩ := hnis.2 ℚ (𝟙 (Spec (.of ℚ)))
  cases b
  · exact False.elim ((g (IsLocalRing.closedPoint ℚ)).2)
  · exact not_exists_field_lift_ratQuadraticEtaleHom ⟨g, hg⟩

end Witnesses

end AlgebraicGeometry
