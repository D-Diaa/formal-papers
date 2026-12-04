module

public import PaperLib.CategoryTheory.HigherToposAlgebra.HigherFoundations
public import PaperLib.CategoryTheory.HigherToposAlgebra.JoinAssoc
public import PaperLib.CategoryTheory.HigherToposAlgebra.MinimalSerre
public import PaperLib.CategoryTheory.InfinityCategory.TerminalPermanence

/-!
# Colimits and Compactness in Presentable Pullback Slices

This module establishes the structural properties of pullback slices
`E := Limits.pullback F (slice.π (SSet.const y))` for a map `F : C ⟶ D` between quasicategories:

- `SSet.coslice.isPullback_map`: coslices preserve pullback squares.
- `SSet.isInitialVertex_pullback_slice`: initial vertices lift to `X ×_Y Y_{/z}` when preserved
  by `G : X ⟶ Y`, proved conceptually via `isInitialVertex_iff_rlp_π` and `cosliceSliceIso`.
- `SSet.coslicePullbackSliceIso`: for any diagram `q : K ⟶ E`,
  `E_{q/} ≅ C_{q₁/} ×_{D_{q₁F/}} (D_{q₁F/})_{/b_y}`.
- `SSet.hasSmallColimits_and_preserves_pullback_slice`: if `C` has small colimits and `F` preserves
  small colimits, then `E` has small colimits and `pullback.fst : E ⟶ C` preserves them.
- `SSet.isKappaCompact_pullback_slice`: `κ`-compact vertices of `C` lift to `κ`-compact vertices of
  `E`, proved via right properness of the Kan–Quillen model structure (`MinimalSerre.lean`).
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MorphismProperty
open scoped SSet.modelCategoryQuillen

namespace SSet

section PullbackSlice

private lemma coslice_map_comp_eq {K A B C D : SSet.{u}} {pA : K ⟶ A} {pB : K ⟶ B}
    {pC : K ⟶ C} {pD : K ⟶ D} (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ C) (k : C ⟶ D)
    (hf : 𝟙 K ≫ pA ≫ f = pB) (hg : 𝟙 K ≫ pB ≫ g = pD)
    (hh : 𝟙 K ≫ pA ≫ h = pC) (hk : 𝟙 K ≫ pC ≫ k = pD) (hsq : f ≫ g = h ≫ k) :
    coslice.map (𝟙 K) f hf ≫ coslice.map (𝟙 K) g hg =
      coslice.map (𝟙 K) h hh ≫ coslice.map (𝟙 K) k hk := by
  apply coslice.hom_ext
  rw [coslice.homEquiv_comp_map_coe, ← Category.id_comp (coslice.map (𝟙 K) f hf),
    coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_map_coe,
    ← Category.id_comp (coslice.map (𝟙 K) h hh), coslice.homEquiv_comp_map_coe]
  simp only [join.map_id, Category.id_comp, Category.assoc, hsq]

private lemma eqToIso_cosliceSliceIso_π' {K L D : SSet.{u}} {p : K ⟶ D} {q : L ⟶ D}
    (τ : join K L ⟶ D) (hl : join.inl K L ≫ τ = p) (hr : join.inr K L ≫ τ = q)
    (r : K ⟶ slice q) (hr' : slice.homEquiv.symm ⟨τ, hr⟩ = r)
    (h1 : 𝟙 K ≫ r ≫ slice.π q = p) :
    ((eqToIso (congrArg coslice hr')).symm ≪≫ cosliceSliceIso τ hl hr).hom ≫
        slice.π (coslice.homEquiv.symm ⟨τ, hl⟩) =
      coslice.map (𝟙 K) (slice.π q) h1 := by
  subst hr'; dsimp; rw [Category.id_comp]; exact cosliceSliceIso_hom_π τ hl hr

private lemma eqToIso_cosliceSliceIso_slice_π {K L D : SSet.{u}} {p : K ⟶ D} {q : L ⟶ D}
    (τ : join K L ⟶ D) (hl : join.inl K L ≫ τ = p) (hr : join.inr K L ≫ τ = q)
    (r : K ⟶ slice q) (hr' : slice.homEquiv.symm ⟨τ, hr⟩ = r)
    (s : L ⟶ coslice p) (hs : coslice.homEquiv.symm ⟨τ, hl⟩ = s)
    (h1 : 𝟙 K ≫ r ≫ slice.π q = p) :
    ((eqToIso (congrArg coslice hr')).symm ≪≫ cosliceSliceIso τ hl hr ≪≫
        eqToIso (congrArg slice hs)).hom ≫ slice.π s =
      coslice.map (𝟙 K) (slice.π q) h1 := by
  subst hr'; subst hs; dsimp; rw [Category.id_comp, Category.comp_id]
  exact cosliceSliceIso_hom_π τ hl hr

private lemma eqToIso_cosliceSliceIso_map_π' {K L D : SSet.{u}} {p : K ⟶ D} {q : L ⟶ D}
    (τ : join K L ⟶ D) (hl : join.inl K L ≫ τ = p) (hr : join.inr K L ≫ τ = q)
    (r : K ⟶ slice q) (hr' : slice.homEquiv.symm ⟨τ, hr⟩ = r)
    (h2 : 𝟙 L ≫ coslice.homEquiv.symm ⟨τ, hl⟩ ≫ coslice.π p = q) :
    ((eqToIso (congrArg coslice hr')).symm ≪≫ cosliceSliceIso τ hl hr).hom ≫
        slice.map (𝟙 L) (coslice.π p) h2 =
      coslice.π r := by
  subst hr'; dsimp; rw [Category.id_comp]; exact cosliceSliceIso_hom_map_π τ hl hr

/-- Coslices preserve pullbacks (dual to `SSet.slice.isPullback_map`). -/
lemma coslice.isPullback_map {K C D C' D' : SSet.{u}}
    {t : C' ⟶ C} {l : C' ⟶ D'} {r : C ⟶ D} {b : D' ⟶ D}
    (sq : IsPullback t l r b) {p' : K ⟶ C'} {p : K ⟶ C} {pD' : K ⟶ D'} {pD : K ⟶ D}
    (ht : 𝟙 K ≫ p' ≫ t = p) (hl : 𝟙 K ≫ p' ≫ l = pD') (hr : 𝟙 K ≫ p ≫ r = pD)
    (hb : 𝟙 K ≫ pD' ≫ b = pD) :
    IsPullback (coslice.map (𝟙 K) t ht) (coslice.map (𝟙 K) l hl)
      (coslice.map (𝟙 K) r hr) (coslice.map (𝟙 K) b hb) := by
  have hw : coslice.map (𝟙 K) t ht ≫ coslice.map (𝟙 K) r hr =
      coslice.map (𝟙 K) l hl ≫ coslice.map (𝟙 K) b hb :=
    coslice_map_comp_eq t r l b ht hr hl hb sq.w
  have hcond (s : Limits.PullbackCone (coslice.map (𝟙 K) r hr) (coslice.map (𝟙 K) b hb)) :
      (coslice.homEquiv s.fst).1 ≫ r = (coslice.homEquiv s.snd).1 ≫ b := by
    have h := congrArg (fun F ↦ (coslice.homEquiv F).1) s.condition
    rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_map_coe, join.map_id,
      Category.id_comp, Category.id_comp] at h
    exact h
  refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk hw
    (fun s ↦ coslice.homEquiv.symm ⟨sq.lift _ _ (hcond s), sq.hom_ext
      (by rw [Category.assoc, sq.lift_fst, (coslice.homEquiv s.fst).2, ← ht, Category.id_comp])
      (by rw [Category.assoc, sq.lift_snd, (coslice.homEquiv s.snd).2, ← hl, Category.id_comp])⟩)
    (fun s ↦ coslice.hom_ext (by
      rw [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp,
        sq.lift_fst]))
    (fun s ↦ coslice.hom_ext (by
      rw [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp,
        sq.lift_snd]))
    (fun s m hm₁ hm₂ ↦ coslice.hom_ext ?_))
  have h₁ := congrArg (fun F ↦ (coslice.homEquiv F).1) hm₁
  have h₂ := congrArg (fun F ↦ (coslice.homEquiv F).1) hm₂
  simp only [coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp] at h₁ h₂
  rw [Equiv.apply_symm_apply]
  exact sq.hom_ext (by simp [h₁]) (by simp [h₂])

/-- If `π : E ⟶ B` has the right lifting property with respect to all monomorphisms, then for every
diagram `b : K ⟶ E`, the relative slice comparison map `E_{/b} ⟶ E ×_B B_{/(b ≫ π)}` also has
the right lifting property with respect to all monomorphisms. -/
theorem rlp_monomorphisms_slice_pullbackLift_π {K E B : SSet.{u}} (π : E ⟶ B)
    (hπ : (monomorphisms SSet.{u}).rlp π) (b : K ⟶ E)
    (hcomm : slice.π b ≫ π = slice.map (𝟙 K) π (by simp) ≫ slice.π (b ≫ π) :=
      by rw [slice.map_π]) :
    (monomorphisms SSet.{u}).rlp
      (Limits.pullback.lift (slice.π b) (slice.map (𝟙 K) π (by simp)) hcomm) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a c} sq ↦ ?_⟩
  let B₀ : K.Subcomplex := ⊥
  have hB₀ : ¬ (B₀ : SSet.{u}).Nonempty := fun ⟨z⟩ ↦ z.2
  have : IsIso (join.inl (Δ[n] : SSet.{u}) (B₀ : SSet.{u})) := join.isIso_inl hB₀
  have : IsIso (join.inl (∂Δ[n] : SSet.{u}) (B₀ : SSet.{u})) := join.isIso_inl hB₀
  let c₁ : Δ[n] ⟶ E := c ≫ Limits.pullback.fst _ _
  let c₂ : Δ[n] ⟶ slice (b ≫ π) := c ≫ Limits.pullback.snd _ _
  let a' : join (∂Δ[n] : SSet.{u}) K ⟶ E := (slice.homEquiv a).1
  let c₂' : join Δ[n] K ⟶ B := (slice.homEquiv c₂).1
  have ha'_c₁ : join.inl (∂Δ[n] : SSet.{u}) K ≫ a' = ∂Δ[n].ι ≫ c₁ := by
    rw [← slice.comp_π]
    have h := sq.w =≫ Limits.pullback.fst _ _
    simpa [c₁] using h
  have hc₂'_inl : join.inl Δ[n] K ≫ c₂' = c₁ ≫ π := by
    rw [← slice.comp_π]
    have h := c ≫= Limits.pullback.condition
    simpa [c₁, c₂] using h.symm
  have ha'_c₂' : a' ≫ π = join.map ∂Δ[n].ι (𝟙 K) ≫ c₂' := by
    have h := congrArg (fun F ↦ (slice.homEquiv F).1) (sq.w =≫ Limits.pullback.snd _ _)
    rw [Category.assoc, Limits.pullback.lift_snd, slice.homEquiv_comp_map_coe, join.map_id,
      Category.id_comp, Category.assoc, slice.homEquiv_comp_coe] at h
    exact h
  let c₁_bot : join Δ[n] (B₀ : SSet.{u}) ⟶ E :=
    inv (join.inl Δ[n] (B₀ : SSet.{u})) ≫ c₁
  have hpo := Subcomplex.unionJoin.isPushout ∂Δ[n] B₀
  have hglue : join.map (𝟙 (∂Δ[n] : SSet.{u})) B₀.ι ≫ a' =
      join.map ∂Δ[n].ι (𝟙 (B₀ : SSet.{u})) ≫ c₁_bot := by
    rw [← cancel_epi (join.inl (∂Δ[n] : SSet.{u}) (B₀ : SSet.{u})), join.inl_map_assoc,
      Category.id_comp, ha'_c₁, join.inl_map_assoc]
    dsimp [c₁_bot]
    rw [IsIso.hom_inv_id_assoc]
  let u : (Subcomplex.unionJoin ∂Δ[n] B₀ : SSet.{u}) ⟶ E := hpo.desc a' c₁_bot hglue
  have hsq : CommSq u (Subcomplex.unionJoin ∂Δ[n] B₀).ι π c₂' := ⟨by
    refine hpo.hom_ext ?_ ?_
    · rw [IsPushout.inl_desc_assoc, Subcomplex.unionJoin.ι₁_ι_assoc, ha'_c₂']
    · rw [IsPushout.inr_desc_assoc, Subcomplex.unionJoin.ι₂_ι_assoc,
        ← cancel_epi (join.inl Δ[n] (B₀ : SSet.{u})), join.inl_map_assoc, Category.id_comp,
        hc₂'_inl]
      dsimp [c₁_bot]
      rw [← Category.assoc, IsIso.hom_inv_id_assoc]⟩
  have := hπ (Subcomplex.unionJoin ∂Δ[n] B₀).ι (monomorphisms.infer_property _)
  let l : join Δ[n] K ⟶ E := hsq.lift
  have hl_left : join.map ∂Δ[n].ι (𝟙 K) ≫ l = a' := by
    rw [← Subcomplex.unionJoin.ι₁_ι_assoc, hsq.fac_left, IsPushout.inl_desc]
  have hl_inl : join.inl Δ[n] K ≫ l = c₁ := by
    have h := join.inl Δ[n] (B₀ : SSet.{u}) ≫=
      (Subcomplex.unionJoin.ι₂_ι_assoc ∂Δ[n] B₀ l).symm.trans
        (by rw [hsq.fac_left, IsPushout.inr_desc])
    rw [join.inl_map_assoc, Category.id_comp] at h
    dsimp [c₁_bot] at h
    rwa [IsIso.hom_inv_id_assoc] at h
  have hl_inr : join.inr Δ[n] K ≫ l = b := by
    calc join.inr Δ[n] K ≫ l
        = join.inr (∂Δ[n] : SSet.{u}) K ≫ join.map ∂Δ[n].ι (𝟙 K) ≫ l := by
          rw [join.inr_map_assoc, Category.id_comp]
      _ = b := by rw [hl_left, (slice.homEquiv a).2]
  refine ⟨⟨{ l := slice.homEquiv.symm ⟨l, hl_inr⟩
             fac_left := slice.hom_ext (by
               rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, hl_left])
             fac_right := Limits.pullback.hom_ext ?_ ?_ }⟩⟩
  · rw [Category.assoc, Limits.pullback.lift_fst, slice.comp_π, Equiv.apply_symm_apply, hl_inl]
  · rw [Category.assoc, Limits.pullback.lift_snd]
    apply slice.hom_ext
    rw [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp,
      hsq.fac_right]

private lemma rlp_monomorphisms_slice_pullbackLift_π_of_eq {K E B : SSet.{u}} (π : E ⟶ B)
    (hπ : (monomorphisms SSet.{u}).rlp π) (b : K ⟶ E) (q : K ⟶ B) (hq : b ≫ π = q)
    (hcomm : slice.π b ≫ π = slice.map (𝟙 K) π (by rw [Category.id_comp, hq]) ≫ slice.π q :=
      by rw [slice.map_π]) :
    (monomorphisms SSet.{u}).rlp
      (Limits.pullback.lift (slice.π b)
        (slice.map (𝟙 K) π (by rw [Category.id_comp, hq])) hcomm) := by
  subst hq
  exact rlp_monomorphisms_slice_pullbackLift_π π hπ b

private lemma isPullback_pullbackLift_of_isPullback {P X Y B P' X' Y' B' : SSet.{u}}
    {p₁ : P ⟶ X} {p₂ : P ⟶ B} {G : X ⟶ Y} {sπ : B ⟶ Y} (hpb : IsPullback p₁ p₂ G sπ)
    {m₁ : P' ⟶ X'} {m₂ : P' ⟶ B'} {mG : X' ⟶ Y'} {ms : B' ⟶ Y'}
    (hpb' : IsPullback m₁ m₂ mG ms)
    (πP : P' ⟶ P) (πX : X' ⟶ X) (πB : B' ⟶ B) (πY : Y' ⟶ Y)
    (h₁ : m₁ ≫ πX = πP ≫ p₁) (h₂ : m₂ ≫ πB = πP ≫ p₂)
    (hG : mG ≫ πY = πX ≫ G) (hs : ms ≫ πY = πB ≫ sπ) :
    IsPullback
      m₂
      (Limits.pullback.lift m₁ πP h₁)
      (Limits.pullback.lift πB ms hs.symm)
      (Limits.pullback.lift
        (Limits.pullback.snd πX p₁ ≫ p₂)
        (Limits.pullback.fst πX p₁ ≫ mG)
        (by
          calc (Limits.pullback.snd πX p₁ ≫ p₂) ≫ sπ
              = Limits.pullback.snd πX p₁ ≫ (p₁ ≫ G) := by rw [Category.assoc, ← hpb.w]
            _ = (Limits.pullback.fst πX p₁ ≫ πX) ≫ G := by
                rw [← Category.assoc, ← Limits.pullback.condition]
            _ = (Limits.pullback.fst πX p₁ ≫ mG) ≫ πY := by
                rw [Category.assoc, Category.assoc, hG])) := by
  let f₁ := Limits.pullback.lift m₁ πP h₁
  let ψ := Limits.pullback.lift πB ms hs.symm
  let g_bot := Limits.pullback.lift (Limits.pullback.snd πX p₁ ≫ p₂)
    (Limits.pullback.fst πX p₁ ≫ mG) (by
      calc (Limits.pullback.snd πX p₁ ≫ p₂) ≫ sπ
          = Limits.pullback.snd πX p₁ ≫ (p₁ ≫ G) := by rw [Category.assoc, ← hpb.w]
        _ = (Limits.pullback.fst πX p₁ ≫ πX) ≫ G := by
            rw [← Category.assoc, ← Limits.pullback.condition]
        _ = (Limits.pullback.fst πX p₁ ≫ mG) ≫ πY := by
            rw [Category.assoc, Category.assoc, hG])
  have hw : m₂ ≫ ψ = f₁ ≫ g_bot := Limits.pullback.hom_ext
    (by
      dsimp [ψ, f₁, g_bot]
      rw [Category.assoc, Limits.pullback.lift_fst, h₂, Category.assoc, Limits.pullback.lift_fst,
        Limits.pullback.lift_snd_assoc])
    (by
      dsimp [ψ, f₁, g_bot]
      rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd,
        Limits.pullback.lift_fst_assoc, hpb'.w])
  let liftS (s : Limits.PullbackCone ψ g_bot) : s.pt ⟶ P' :=
    hpb'.lift (s.snd ≫ Limits.pullback.fst πX p₁) s.fst (by
      have h := s.condition =≫ Limits.pullback.snd sπ πY
      dsimp [ψ, g_bot] at h
      simp only [Category.assoc, Limits.pullback.lift_snd] at h
      exact h.symm)
  have hlift₁ (s : Limits.PullbackCone ψ g_bot) :
      liftS s ≫ m₁ = s.snd ≫ Limits.pullback.fst πX p₁ :=
    hpb'.lift_fst _ _ _
  have hlift₂ (s : Limits.PullbackCone ψ g_bot) : liftS s ≫ m₂ = s.fst :=
    hpb'.lift_snd _ _ _
  refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk hw liftS hlift₂
    (fun s ↦ Limits.pullback.hom_ext
      (by dsimp [f₁]; rw [Category.assoc, Limits.pullback.lift_fst, hlift₁ s])
      (hpb.hom_ext
        (by
          dsimp [f₁]
          calc (liftS s ≫ Limits.pullback.lift m₁ πP h₁) ≫ Limits.pullback.snd πX p₁ ≫ p₁
              = liftS s ≫ (πP ≫ p₁) := by rw [Category.assoc, Limits.pullback.lift_snd_assoc]
            _ = liftS s ≫ (m₁ ≫ πX) := by rw [← h₁]
            _ = (s.snd ≫ Limits.pullback.fst πX p₁) ≫ πX := by rw [← Category.assoc, hlift₁ s]
            _ = (s.snd ≫ Limits.pullback.snd πX p₁) ≫ p₁ := by
                rw [Category.assoc, Limits.pullback.condition, ← Category.assoc])
        (by
          dsimp [f₁]
          have h := s.condition =≫ Limits.pullback.fst sπ πY
          dsimp [ψ, g_bot] at h
          simp only [Category.assoc, Limits.pullback.lift_fst] at h
          calc (liftS s ≫ Limits.pullback.lift m₁ πP h₁) ≫ Limits.pullback.snd πX p₁ ≫ p₂
              = liftS s ≫ (πP ≫ p₂) := by rw [Category.assoc, Limits.pullback.lift_snd_assoc]
            _ = liftS s ≫ (m₂ ≫ πB) := by rw [← h₂]
            _ = s.fst ≫ πB := by rw [← Category.assoc, hlift₂ s]
            _ = (s.snd ≫ Limits.pullback.snd πX p₁) ≫ p₂ := by rw [Category.assoc, h])))
    (fun s m hm₁ hm₂ ↦ hpb'.hom_ext
      (by rw [hlift₁ s, ← hm₂]; dsimp [f₁]; rw [Category.assoc, Limits.pullback.lift_fst])
      (by rw [hlift₂ s, ← hm₁])))

/-- If `G : X ⟶ Y`, `z : Y _⦋0⦌`, and `v` is a vertex of
`P := Limits.pullback G (slice.π (const z))` whose images in `X` and `Y` are initial vertices, then
`v` is an initial vertex of `P`. -/
theorem isInitialVertex_pullback_slice {X Y : SSet.{u}} (G : X ⟶ Y) (z : Y _⦋0⦌)
    (v : (Limits.pullback G (slice.π (const z : Δ[0] ⟶ Y))) _⦋0⦌)
    (hX : X.IsInitialVertex ((Limits.pullback.fst G (slice.π (const z))).app (op ⦋0⦌) v))
    (hY : Y.IsInitialVertex
      (G.app (op ⦋0⦌) ((Limits.pullback.fst G (slice.π (const z))).app (op ⦋0⦌) v))) :
    (Limits.pullback G (slice.π (const z : Δ[0] ⟶ Y))).IsInitialVertex v := by
  let P := Limits.pullback G (slice.π (const z : Δ[0] ⟶ Y))
  let p₁ : P ⟶ X := Limits.pullback.fst G (slice.π (const z))
  let p₂ : P ⟶ slice (const z : Δ[0] ⟶ Y) := Limits.pullback.snd G (slice.π (const z))
  let x : X _⦋0⦌ := p₁.app (op ⦋0⦌) v
  let b₀ : (slice (const z : Δ[0] ⟶ Y)) _⦋0⦌ := p₂.app (op ⦋0⦌) v
  let y₀ : Y _⦋0⦌ := G.app (op ⦋0⦌) x
  have hy₀ : (slice.π (const z)).app (op ⦋0⦌) b₀ = y₀ := by
    change (p₂ ≫ slice.π (const z)).app (op ⦋0⦌) v = (p₁ ≫ G).app (op ⦋0⦌) v
    rw [Limits.pullback.condition]
  rw [isInitialVertex_iff_rlp_π]
  have hrlpX : (monomorphisms SSet.{u}).rlp (coslice.π (const x : Δ[0] ⟶ X)) :=
    (isInitialVertex_iff_rlp_π x).1 hX
  have hrlpY : (monomorphisms SSet.{u}).rlp (coslice.π (const y₀ : Δ[0] ⟶ Y)) :=
    (isInitialVertex_iff_rlp_π y₀).1 hY
  -- The comparison map `ψ : (Y_{/z})_{b₀/} ⟶ Y_{/z} ×_Y Y_{y₀/}` is a trivial fibration.
  let τ : join Δ[0] Δ[0] ⟶ Y := (slice.homEquiv (const b₀ : Δ[0] ⟶ slice (const z))).1
  have hr : join.inr Δ[0] Δ[0] ≫ τ = const z := (slice.homEquiv _).2
  have hl : join.inl Δ[0] Δ[0] ≫ τ = const y₀ := by
    rw [← slice.comp_π, const_comp, hy₀]
  have hb₀ : slice.homEquiv.symm ⟨τ, hr⟩ = (const b₀ : Δ[0] ⟶ slice (const z)) :=
    Equiv.symm_apply_apply slice.homEquiv _
  let b₀' : Δ[0] ⟶ coslice (const y₀ : Δ[0] ⟶ Y) := coslice.homEquiv.symm ⟨τ, hl⟩
  have hb₀'_π : b₀' ≫ coslice.π (const y₀) = const z := by
    dsimp [b₀']; rw [coslice.comp_π, Equiv.apply_symm_apply, hr]
  let ψ' := Limits.pullback.lift
    (slice.π b₀')
    (slice.map (𝟙 Δ[0]) (coslice.π (const y₀)) (by rw [Category.id_comp, hb₀'_π]))
    (by rw [slice.map_π])
  have hrlpψ' : (monomorphisms SSet.{u}).rlp ψ' :=
    rlp_monomorphisms_slice_pullbackLift_π_of_eq (coslice.π (const y₀)) hrlpY b₀' (const z) hb₀'_π
  let ψ := Limits.pullback.lift
    (coslice.π (const b₀ : Δ[0] ⟶ slice (const z)))
    (coslice.map (𝟙 Δ[0]) (slice.π (const z)) (by rw [Category.id_comp, const_comp, hy₀]))
    (by rw [coslice.map_π])
  let eDom : coslice (const b₀ : Δ[0] ⟶ slice (const z)) ≅ slice b₀' :=
    (eqToIso (congrArg coslice hb₀)).symm ≪≫ cosliceSliceIso τ hl hr
  let eCod : Limits.pullback (slice.π (const z)) (coslice.π (const y₀)) ≅
      Limits.pullback (coslice.π (const y₀)) (slice.π (const z)) :=
    Limits.pullbackSymmetry (slice.π (const z : Δ[0] ⟶ Y)) (coslice.π (const y₀ : Δ[0] ⟶ Y))
  have hfac : ψ ≫ eCod.hom = eDom.hom ≫ ψ' := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      dsimp [ψ, ψ', eCod, eDom]
      rw [Limits.pullbackSymmetry_hom_comp_fst, Limits.pullback.lift_snd, Limits.pullback.lift_fst]
      exact (eqToIso_cosliceSliceIso_π' τ hl hr (const b₀) hb₀ _).symm
    · rw [Category.assoc, Category.assoc]
      dsimp [ψ, ψ', eCod, eDom]
      rw [Limits.pullbackSymmetry_hom_comp_snd, Limits.pullback.lift_fst, Limits.pullback.lift_snd]
      exact (eqToIso_cosliceSliceIso_map_π' τ hl hr (const b₀) hb₀ _).symm
  have hrlpψ : (monomorphisms SSet.{u}).rlp ψ := by
    rw [show ψ = eDom.hom ≫ ψ' ≫ eCod.inv by
      rw [← Category.assoc, ← hfac, Category.assoc, eCod.hom_inv_id, Category.comp_id]]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_of_isIso _ _)
      ((monomorphisms SSet.{u}).rlp.comp_mem _ _ hrlpψ' (rlp_of_isIso _ _))
  -- Factor `coslice.π (const v) : P_{v/} ⟶ P` as `P_{v/} ⟶ X_{x/} ×_X P ⟶ P`.
  have hpb_v := coslice.isPullback_map (K := Δ[0])
    (IsPullback.of_hasPullback G (slice.π (const z)))
    (p' := const v) (p := const x) (pD' := const b₀) (pD := const y₀)
    (by rw [Category.id_comp, const_comp]) (by rw [Category.id_comp, const_comp])
    (by rw [Category.id_comp, const_comp]) (by rw [Category.id_comp, const_comp, hy₀])
  let f₁ : coslice (const v : Δ[0] ⟶ P) ⟶
      Limits.pullback (coslice.π (const x : Δ[0] ⟶ X)) p₁ :=
    Limits.pullback.lift
      (coslice.map (𝟙 Δ[0]) p₁ (by rw [Category.id_comp, const_comp]))
      (coslice.π (const v : Δ[0] ⟶ P))
      (by rw [coslice.map_π])
  let f₂ := Limits.pullback.snd (coslice.π (const x : Δ[0] ⟶ X)) p₁
  have hcomp : coslice.π (const v : Δ[0] ⟶ P) = f₁ ≫ f₂ := by
    dsimp [f₁, f₂]; rw [Limits.pullback.lift_snd]
  have hrlpf₂ : (monomorphisms SSet.{u}).rlp f₂ :=
    (monomorphisms SSet.{u}).rlp.of_isPullback
      (IsPullback.of_hasPullback (coslice.π (const x : Δ[0] ⟶ X)) p₁) hrlpX
  have hf₁_pb := isPullback_pullbackLift_of_isPullback
    (IsPullback.of_hasPullback G (slice.π (const z))) hpb_v
    (coslice.π (const v)) (coslice.π (const x)) (coslice.π (const b₀)) (coslice.π (const y₀))
    (coslice.map_π _ _ _) (coslice.map_π _ _ _) (coslice.map_π _ _ _) (coslice.map_π _ _ _)
  have hrlpf₁ : (monomorphisms SSet.{u}).rlp f₁ :=
    (monomorphisms SSet.{u}).rlp.of_isPullback hf₁_pb hrlpψ
  rw [hcomp]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hrlpf₁ hrlpf₂

private noncomputable def isoPullbackOfIsPullbackRight {A B C D E : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D} (hpb : IsPullback f g h k)
    (e : C ≅ E) (k' : E ⟶ D) (hk : e.hom ≫ k' = k) :
    A ≅ Limits.pullback h k' where
  hom := Limits.pullback.lift f (g ≫ e.hom) (by rw [Category.assoc, hk, hpb.w])
  inv := hpb.lift (Limits.pullback.fst h k') (Limits.pullback.snd h k' ≫ e.inv)
    (by rw [Category.assoc, ← hk, Iso.inv_hom_id_assoc, Limits.pullback.condition])
  hom_inv_id := hpb.hom_ext
    (by rw [Category.assoc, hpb.lift_fst, Limits.pullback.lift_fst, Category.id_comp])
    (by rw [Category.assoc, hpb.lift_snd, Limits.pullback.lift_snd_assoc, Category.assoc,
      e.hom_inv_id, Category.comp_id, Category.id_comp])
  inv_hom_id := Limits.pullback.hom_ext
    (by rw [Category.assoc, Limits.pullback.lift_fst, hpb.lift_fst, Category.id_comp])
    (by rw [Category.assoc, Limits.pullback.lift_snd, hpb.lift_snd_assoc, Category.assoc,
      e.inv_hom_id, Category.comp_id, Category.id_comp])

private lemma isoPullbackOfIsPullbackRight_hom_fst {A B C D E : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D} (hpb : IsPullback f g h k)
    (e : C ≅ E) (k' : E ⟶ D) (hk : e.hom ≫ k' = k) :
    (isoPullbackOfIsPullbackRight hpb e k' hk).hom ≫ Limits.pullback.fst h k' = f :=
  Limits.pullback.lift_fst _ _ _

/-- For a diagram `q : K ⟶ E` into `E := Limits.pullback F (slice.π (const y))`, its coslice
`coslice q` is canonically isomorphic to
`Limits.pullback (coslice.map (𝟙 K) F _) (slice.π (const c_y))`, where `c_y` is the cocone in `D`
over `y` induced by `q ≫ pullback.snd`. -/
noncomputable def coslicePullbackSliceIso {C D K : SSet.{u}} (F : C ⟶ D) (y : D _⦋0⦌)
    (q : K ⟶ Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))) :
    coslice q ≅
      Limits.pullback
        (coslice.map (𝟙 K) F (by simp) :
          coslice (q ≫ Limits.pullback.fst F (slice.π (const y))) ⟶
            coslice ((q ≫ Limits.pullback.fst F (slice.π (const y))) ≫ F))
        (slice.π (const (yonedaEquiv (coslice.homEquiv.symm
          ⟨(slice.homEquiv (q ≫ Limits.pullback.snd F (slice.π (const y)))).1, by
            rw [← slice.comp_π, Category.assoc, ← Limits.pullback.condition, Category.assoc]⟩ :
          Δ[0] ⟶ coslice ((q ≫ Limits.pullback.fst F (slice.π (const y))) ≫ F))) :
          Δ[0] ⟶ coslice ((q ≫ Limits.pullback.fst F (slice.π (const y))) ≫ F))) := by
  let p₁ := Limits.pullback.fst F (slice.π (const y : Δ[0] ⟶ D))
  let p₂ := Limits.pullback.snd F (slice.π (const y : Δ[0] ⟶ D))
  let q₁ := q ≫ p₁
  let q₂ := q ≫ p₂
  let τ : join K Δ[0] ⟶ D := (slice.homEquiv q₂).1
  have hr : join.inr K Δ[0] ≫ τ = const y := (slice.homEquiv q₂).2
  have hl : join.inl K Δ[0] ≫ τ = q₁ ≫ F := by
    rw [← slice.comp_π, Category.assoc, ← Limits.pullback.condition, Category.assoc]
  let bR : Δ[0] ⟶ coslice (q₁ ≫ F) := coslice.homEquiv.symm ⟨τ, hl⟩
  have hbR : bR = const (yonedaEquiv bR) :=
    (Equiv.symm_apply_apply yonedaEquiv bR).symm.trans (yonedaEquiv_symm_zero _)
  have hq₂ : slice.homEquiv.symm ⟨τ, hr⟩ = q₂ := Equiv.symm_apply_apply slice.homEquiv q₂
  have hpb := coslice.isPullback_map (K := K) (IsPullback.of_hasPullback F (slice.π (const y)))
    (p' := q) (p := q₁) (pD' := q₂) (pD := q₁ ≫ F) (by simp [q₁, p₁]) (by simp [q₂, p₂])
    (by simp) (by rw [Category.id_comp, Category.assoc, ← Limits.pullback.condition,
      Category.assoc])
  let e_cs : coslice q₂ ≅ slice (const (yonedaEquiv bR)) :=
    (eqToIso (congrArg coslice hq₂)).symm ≪≫ cosliceSliceIso τ hl hr ≪≫
      eqToIso (congrArg slice hbR)
  have he_cs_π : e_cs.hom ≫ slice.π (const (yonedaEquiv bR)) =
      coslice.map (𝟙 K) (slice.π (const y))
        (by
          rw [Category.id_comp, Category.assoc, ← Limits.pullback.condition, Category.assoc]) :=
    eqToIso_cosliceSliceIso_slice_π τ hl hr q₂ hq₂ (const (yonedaEquiv bR)) hbR _
  exact isoPullbackOfIsPullbackRight hpb e_cs _ he_cs_π

@[reassoc (attr := simp)]
lemma coslicePullbackSliceIso_hom_fst {C D K : SSet.{u}} (F : C ⟶ D) (y : D _⦋0⦌)
    (q : K ⟶ Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))) :
    (coslicePullbackSliceIso F y q).hom ≫ Limits.pullback.fst _ _ =
      coslice.map (𝟙 K) (Limits.pullback.fst F (slice.π (const y))) (by simp) := by
  dsimp [coslicePullbackSliceIso, isoPullbackOfIsPullbackRight]
  exact Limits.pullback.lift_fst _ _ _

/-- The pullback projection `pullback.fst : C ×_D D_{/y} ⟶ C` is a right fibration. -/
theorem rightFibration_fst_pullback_slice {C D : SSet.{u}} [Quasicategory D]
    (F : C ⟶ D) (y : D _⦋0⦌) :
    RightFibration (Limits.pullback.fst F (slice.π (const y : Δ[0] ⟶ D))) := by
  rw [rightFibration_iff_hasLiftingProperty]
  intro m i h0
  have := (rightFibration_iff_hasLiftingProperty (slice.π (const y : Δ[0] ⟶ D))).1
    inferInstance i h0
  exact (MorphismProperty.rlp
    (MorphismProperty.ofHoms fun _ : PUnit.{u + 1} ↦ Λ[m, i].ι)).of_isPullback
    (IsPullback.of_hasPullback F (slice.π (const y))).flip
    (by rintro _ _ _ ⟨_⟩; exact inferInstance) Λ[m, i].ι ⟨.unit⟩

/-- The pullback slice `Limits.pullback F (slice.π (const y))` of a map between quasicategories
is a quasicategory. -/
theorem quasicategory_pullback_slice {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D) (y : D _⦋0⦌) :
    Quasicategory (Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))) := by
  have := rightFibration_fst_pullback_slice F y
  exact quasicategory_of_innerFibration (Limits.pullback.fst F (slice.π (const y)))

/-- If `C` has small colimits and `F : C ⟶ D` preserves small colimits, then
`E := Limits.pullback F (slice.π (const y))` has small colimits and `pullback.fst : E ⟶ C`
preserves small colimits. -/
theorem hasSmallColimits_and_preserves_pullback_slice {C D : SSet.{u + 1}}
    [Quasicategory C] [Quasicategory D] (hColim : HasSmallColimits C)
    (F : C ⟶ D) (hF : PreservesSmallColimits F) (y : D _⦋0⦌) :
    HasSmallColimits (Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))) ∧
      PreservesSmallColimits (Limits.pullback.fst F (slice.π (const y : Δ[0] ⟶ D))) := by
  let E := Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))
  let p₁ : E ⟶ C := Limits.pullback.fst F (slice.π (const y))
  have : Quasicategory E := quasicategory_pullback_slice F y
  have hlifts : ∀ (K : SSet.{u}) (q : uliftFunctor.{u + 1, u}.obj K ⟶ E),
      ∃ c : (coslice q) _⦋0⦌, coslice.IsColimit q c ∧
        coslice.IsColimit (q ≫ p₁)
          ((coslice.map (𝟙 _) p₁ (Category.id_comp _)).app (op ⦋0⦌) c) := by
    intro K q
    obtain ⟨c₁, hc₁⟩ := (hasColimit_iff _).1 ((hasSmallColimits_iff C).1 hColim K (q ≫ p₁))
    let eIso := coslicePullbackSliceIso F y q
    let G : coslice (q ≫ p₁) ⟶ coslice ((q ≫ p₁) ≫ F) :=
      coslice.map (𝟙 (uliftFunctor.{u + 1, u}.obj K)) F (Category.id_comp _)
    let cF := G.app (op ⦋0⦌) c₁
    have hcF : (coslice ((q ≫ p₁) ≫ F)).IsInitialVertex cF :=
      (coslice.isColimit_iff _).1
        ((preservesColimit_iff F _).1 ((preservesSmallColimits_iff F).1 hF K (q ≫ p₁)) c₁ hc₁)
    let cy := yonedaEquiv (coslice.homEquiv.symm
      ⟨(slice.homEquiv (q ≫ Limits.pullback.snd F (slice.π (const y)))).1, by
        rw [← slice.comp_π, Category.assoc, ← Limits.pullback.condition, Category.assoc]⟩ :
      Δ[0] ⟶ coslice ((q ≫ p₁) ≫ F))
    obtain ⟨ed⟩ := hcF.nonempty_edge cy
    let w₂ : (slice (const cy : Δ[0] ⟶ coslice ((q ≫ p₁) ≫ F))) _⦋0⦌ :=
      (slice.constObj₀Equiv cy).symm ⟨cF, ed⟩
    have hw₂_π : (slice.π (const cy)).app (op ⦋0⦌) w₂ = G.app (op ⦋0⦌) c₁ := by
      rw [← slice.constObj₀Equiv_apply_fst cy w₂, Equiv.apply_symm_apply]
    let w : (Limits.pullback G (slice.π (const cy))) _⦋0⦌ :=
      yonedaEquiv (Limits.pullback.lift (yonedaEquiv.symm c₁) (yonedaEquiv.symm w₂) (by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hw₂_π.symm))
    have hw_fst : (Limits.pullback.fst G (slice.π (const cy))).app (op ⦋0⦌) w = c₁ := by
      dsimp [w]; rw [← yonedaEquiv_comp, Limits.pullback.lift_fst, Equiv.apply_symm_apply]
    have hw_init : (Limits.pullback G (slice.π (const cy))).IsInitialVertex w :=
      isInitialVertex_pullback_slice G cy w
        (hw_fst ▸ (coslice.isColimit_iff _).1 hc₁) (hw_fst ▸ hcF)
    let c : (coslice q) _⦋0⦌ := eIso.inv.app (op ⦋0⦌) w
    have hc_init : (coslice q).IsInitialVertex c := by
      rw [isInitialVertex_iff_rlp_π] at hw_init ⊢
      have hc_hom : (const w : Δ[0] ⟶ _) ≫ eIso.inv = const c := by rw [const_comp]
      have hw_hom : (const c : Δ[0] ⟶ _) ≫ eIso.hom = const w := by
        simp only [← hc_hom, Category.assoc, eIso.inv_hom_id]
        exact Category.comp_id _
      let e' : coslice (const w : Δ[0] ⟶ Limits.pullback G (slice.π (const cy))) ≅
          coslice (const c : Δ[0] ⟶ coslice q) :=
        { hom := coslice.map (𝟙 Δ[0]) eIso.inv (by rw [Category.id_comp, hc_hom])
          inv := coslice.map (𝟙 Δ[0]) eIso.hom (by rw [Category.id_comp, hw_hom])
          hom_inv_id := coslice.hom_ext (by
            rw [coslice.homEquiv_comp_map_coe, ← Category.id_comp (coslice.map _ eIso.inv _),
              coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp, Category.id_comp]
            simp only [Category.assoc, eIso.inv_hom_id, Category.comp_id])
          inv_hom_id := coslice.hom_ext (by
            rw [coslice.homEquiv_comp_map_coe, ← Category.id_comp (coslice.map _ eIso.hom _),
              coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp, Category.id_comp]
            simp only [Category.assoc, eIso.hom_inv_id, Category.comp_id]) }
      have hcomm : e'.hom ≫ coslice.π (const c) = coslice.π (const w) ≫ eIso.inv :=
        coslice.map_π _ _ _
      exact ((monomorphisms SSet.{u + 1}).rlp.arrow_mk_iso_iff
        (CategoryTheory.Arrow.isoMk e' eIso.symm hcomm)).1 hw_init
    have hc_proj : (coslice.map (𝟙 _) p₁ (by simp)).app (op ⦋0⦌) c = c₁ := by
      dsimp [c]
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        ← coslicePullbackSliceIso_hom_fst F y q, eIso.inv_hom_id_assoc]
      exact hw_fst
    exact ⟨c, (coslice.isColimit_iff _).2 hc_init, hc_proj ▸ hc₁⟩
  refine ⟨(hasSmallColimits_iff E).2 fun K q ↦
      let ⟨c, hc, _⟩ := hlifts K q; (hasColimit_iff q).2 ⟨c, hc⟩,
    (preservesSmallColimits_iff p₁).2 fun K q ↦ (preservesColimit_iff p₁ q).2 fun c hc ↦ ?_⟩
  obtain ⟨d, hd, hd₁⟩ := hlifts K q
  obtain ⟨e⟩ := hd.nonempty_edge c
  exact (coslice.isColimit_iff_of_isEquivalence (p := q ≫ p₁)
    (e.map (coslice.map (𝟙 _) p₁ (Category.id_comp _))) ((hd.isEquivalence hc e).map _)).1 hd₁

/-! ### Preservation of `κ`-compactness via right properness -/

/-- Pulling back the coslice projection along a pullback square expresses the relative coslice
pullback as a pullback of the base comparison map `B_{b₀/} ⟶ B ×_D D_{d₀/}`. -/
lemma isPullback_pullback_coslice_right {E C B D U' : SSet.{u}}
    {p₁ : E ⟶ C} {p₂ : E ⟶ B} {F : C ⟶ D} {g : B ⟶ D} (hpb : IsPullback p₁ p₂ F g)
    (e₀ : E _⦋0⦌) (c₀ : C _⦋0⦌) (b₀ : B _⦋0⦌) (d₀ : D _⦋0⦌)
    (hc₀ : p₁.app (op ⦋0⦌) e₀ = c₀) (hb₀ : p₂.app (op ⦋0⦌) e₀ = b₀)
    (hFd₀ : F.app (op ⦋0⦌) c₀ = d₀) (hgd₀ : g.app (op ⦋0⦌) b₀ = d₀)
    (u : U' ⟶ E) (u₁ : U' ⟶ C) (hu₁ : u₁ = u ≫ p₁) :
    IsPullback
      (Limits.pullback.snd u (coslice.π (const e₀)) ≫
        coslice.map (𝟙 Δ[0]) p₂ (by rw [Category.id_comp, const_comp, hb₀]))
      (Limits.pullback.map u (coslice.π (const e₀)) u₁ (coslice.π (const c₀))
        (𝟙 U') (coslice.map (𝟙 Δ[0]) p₁ (by rw [Category.id_comp, const_comp, hc₀])) p₁
        (by rw [Category.id_comp, hu₁]) (by rw [coslice.map_π]))
      (Limits.pullback.lift
        (coslice.π (const b₀ : Δ[0] ⟶ B))
        (coslice.map (𝟙 Δ[0]) g (by rw [Category.id_comp, const_comp, hgd₀]))
        (by rw [coslice.map_π]))
      (Limits.pullback.lift (f := g) (g := coslice.π (const d₀ : Δ[0] ⟶ D))
        (Limits.pullback.fst u₁ (coslice.π (const c₀)) ≫ u ≫ p₂)
        (Limits.pullback.snd u₁ (coslice.π (const c₀)) ≫
          coslice.map (𝟙 Δ[0]) F (by rw [Category.id_comp, const_comp, hFd₀]))
        (by
          rw [Category.assoc, Category.assoc, ← hpb.w, ← Category.assoc u,
            ← hu₁, Limits.pullback.condition_assoc, Category.assoc, coslice.map_π])) := by
  have hpb_e₀ := coslice.isPullback_map (K := Δ[0]) hpb
    (p' := const e₀) (p := const c₀) (pD' := const b₀) (pD := const d₀)
    (by rw [Category.id_comp, const_comp, hc₀]) (by rw [Category.id_comp, const_comp, hb₀])
    (by rw [Category.id_comp, const_comp, hFd₀]) (by rw [Category.id_comp, const_comp, hgd₀])
  let m₁ := coslice.map (𝟙 Δ[0]) p₁ (by rw [Category.id_comp, const_comp, hc₀])
  let m₂ := coslice.map (𝟙 Δ[0]) p₂ (by rw [Category.id_comp, const_comp, hb₀])
  let mF := coslice.map (𝟙 Δ[0]) F (by rw [Category.id_comp, const_comp, hFd₀])
  let mg := coslice.map (𝟙 Δ[0]) g (by rw [Category.id_comp, const_comp, hgd₀])
  let fTop := Limits.pullback.snd u (coslice.π (const e₀)) ≫ m₂
  let fLeft := Limits.pullback.map u (coslice.π (const e₀)) u₁ (coslice.π (const c₀))
    (𝟙 U') m₁ p₁ (by rw [Category.id_comp, hu₁]) (by rw [coslice.map_π])
  let fRight := Limits.pullback.lift (coslice.π (const b₀ : Δ[0] ⟶ B)) mg (by rw [coslice.map_π])
  let fBot := Limits.pullback.lift (Limits.pullback.fst u₁ (coslice.π (const c₀)) ≫ u ≫ p₂)
    (Limits.pullback.snd u₁ (coslice.π (const c₀)) ≫ mF)
    (by
      rw [Category.assoc, Category.assoc, ← hpb.w, ← Category.assoc u,
        ← hu₁, Limits.pullback.condition_assoc, Category.assoc, coslice.map_π])
  have hπ₁ : m₁ ≫ coslice.π (const c₀) = coslice.π (const e₀) ≫ p₁ := coslice.map_π _ _ _
  have hπ₂ : m₂ ≫ coslice.π (const b₀) = coslice.π (const e₀) ≫ p₂ := coslice.map_π _ _ _
  have hw : fTop ≫ fRight = fLeft ≫ fBot := by
    apply Limits.pullback.hom_ext
    · calc (fTop ≫ fRight) ≫ Limits.pullback.fst _ _
          = Limits.pullback.snd u (coslice.π (const e₀)) ≫ (m₂ ≫ coslice.π (const b₀)) := by
            dsimp [fTop, fRight]; rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc]
        _ = (Limits.pullback.snd u (coslice.π (const e₀)) ≫ coslice.π (const e₀)) ≫ p₂ := by
            rw [hπ₂, Category.assoc]
        _ = Limits.pullback.fst u (coslice.π (const e₀)) ≫ u ≫ p₂ := by
            rw [← Limits.pullback.condition, Category.assoc]
        _ = (fLeft ≫ fBot) ≫ Limits.pullback.fst _ _ := by
            symm; dsimp [fLeft, fBot]
            rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc,
              Category.comp_id]
    · calc (fTop ≫ fRight) ≫ Limits.pullback.snd _ _
          = Limits.pullback.snd u (coslice.π (const e₀)) ≫ (m₂ ≫ mg) := by
            dsimp [fTop, fRight]; rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc]
        _ = Limits.pullback.snd u (coslice.π (const e₀)) ≫ (m₁ ≫ mF) := by
            congr 1; exact coslice_map_comp_eq p₂ g p₁ F _ _ _ _ hpb.w.symm
        _ = (fLeft ≫ fBot) ≫ Limits.pullback.snd _ _ := by
            symm; dsimp [fLeft, fBot]
            rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc,
              Category.assoc]
  have hliftCond (s : Limits.PullbackCone fRight fBot) :
      (s.snd ≫ Limits.pullback.snd u₁ (coslice.π (const c₀))) ≫ mF = s.fst ≫ mg := by
    have h := s.condition =≫ Limits.pullback.snd _ _
    dsimp [fRight, fBot] at h
    rw [Category.assoc s.fst, Limits.pullback.lift_snd, Category.assoc s.snd,
      Limits.pullback.lift_snd] at h
    exact h.symm
  have hpbCond (s : Limits.PullbackCone fRight fBot) :
      (s.snd ≫ Limits.pullback.fst u₁ (coslice.π (const c₀))) ≫ u =
      hpb_e₀.lift (s.snd ≫ Limits.pullback.snd u₁ (coslice.π (const c₀))) s.fst (hliftCond s) ≫
        coslice.π (const e₀) := by
    apply hpb.hom_ext
    · calc ((s.snd ≫ Limits.pullback.fst u₁ (coslice.π (const c₀))) ≫ u) ≫ p₁
          = s.snd ≫ (Limits.pullback.fst u₁ (coslice.π (const c₀)) ≫ u₁) := by
            rw [Category.assoc, Category.assoc, ← hu₁]
        _ = s.snd ≫ (Limits.pullback.snd u₁ (coslice.π (const c₀)) ≫ coslice.π (const c₀)) := by
            rw [Limits.pullback.condition]
        _ = (hpb_e₀.lift _ _ (hliftCond s) ≫ coslice.π (const e₀)) ≫ p₁ := by
            rw [Category.assoc, ← hπ₁, hpb_e₀.lift_fst_assoc, Category.assoc]
    · have h := s.condition =≫ Limits.pullback.fst _ _
      dsimp [fRight, fBot] at h
      rw [Category.assoc s.fst, Limits.pullback.lift_fst, Category.assoc s.snd,
        Limits.pullback.lift_fst] at h
      calc ((s.snd ≫ Limits.pullback.fst u₁ (coslice.π (const c₀))) ≫ u) ≫ p₂
          = s.snd ≫ (Limits.pullback.fst u₁ (coslice.π (const c₀)) ≫ u ≫ p₂) := by
            rw [Category.assoc, Category.assoc]
        _ = s.fst ≫ coslice.π (const b₀) := h.symm
        _ = (hpb_e₀.lift _ _ (hliftCond s) ≫ coslice.π (const e₀)) ≫ p₂ := by
            rw [Category.assoc, ← hπ₂, hpb_e₀.lift_snd_assoc]
  refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk hw
    (fun s ↦ Limits.pullback.lift (s.snd ≫ Limits.pullback.fst u₁ (coslice.π (const c₀)))
      (hpb_e₀.lift (s.snd ≫ Limits.pullback.snd u₁ (coslice.π (const c₀))) s.fst (hliftCond s))
      (hpbCond s))
    (fun s ↦ by
      dsimp [fTop]
      rw [Limits.pullback.lift_snd_assoc, hpb_e₀.lift_snd])
    (fun s ↦ Limits.pullback.hom_ext
      (by
        dsimp [fLeft]
        rw [Category.assoc, Limits.pullback.lift_fst, Category.comp_id, Limits.pullback.lift_fst])
      (by
        dsimp [fLeft]
        rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc,
          hpb_e₀.lift_fst]))
    (fun s m hm₁ hm₂ ↦ Limits.pullback.hom_ext
      (by
        rw [Limits.pullback.lift_fst, ← hm₂]
        dsimp [fLeft]
        rw [Category.assoc, Limits.pullback.lift_fst, Category.comp_id])
      (hpb_e₀.hom_ext
        (by
          rw [Limits.pullback.lift_snd, hpb_e₀.lift_fst, ← hm₂]
          dsimp [fLeft]
          simp only [Category.assoc, Limits.pullback.lift_snd]
          rfl)
        (by
          rw [Limits.pullback.lift_snd, hpb_e₀.lift_snd, ← hm₁]
          dsimp [fTop]
          rw [Category.assoc]))))

private lemma isPullback_pullback_map_left {U U' E C P Q : SSet.{u}}
    (i : U ⟶ U') (q : U ⟶ E) (u : U' ⟶ E) (hi : i ≫ u = q)
    (p₁ : E ⟶ C) (q₁ : U ⟶ C) (u₁ : U' ⟶ C) (hq₁ : q₁ = q ≫ p₁) (hu₁ : u₁ = u ≫ p₁)
    (πE : P ⟶ E) (πC : Q ⟶ C) (m : P ⟶ Q) (hm : m ≫ πC = πE ≫ p₁) :
    IsPullback
      (Limits.pullback.map q πE u πE i (𝟙 P) (𝟙 E)
        (by rw [Category.comp_id, hi]) (by rw [Category.id_comp, Category.comp_id]))
      (Limits.pullback.map q πE q₁ πC (𝟙 U) m p₁
        (by rw [Category.id_comp, hq₁]) hm.symm)
      (Limits.pullback.map u πE u₁ πC (𝟙 U') m p₁
        (by rw [Category.id_comp, hu₁]) hm.symm)
      (Limits.pullback.map q₁ πC u₁ πC i (𝟙 Q) (𝟙 C)
        (by rw [Category.comp_id, hq₁, hu₁, ← Category.assoc, hi])
        (by rw [Category.id_comp, Category.comp_id])) := by
  let mapE := Limits.pullback.map q πE u πE i (𝟙 P) (𝟙 E)
    (by rw [Category.comp_id, hi]) (by rw [Category.id_comp, Category.comp_id])
  let vL := Limits.pullback.map q πE q₁ πC (𝟙 U) m p₁ (by rw [Category.id_comp, hq₁]) hm.symm
  let vR := Limits.pullback.map u πE u₁ πC (𝟙 U') m p₁ (by rw [Category.id_comp, hu₁]) hm.symm
  let mapC := Limits.pullback.map q₁ πC u₁ πC i (𝟙 Q) (𝟙 C)
    (by rw [Category.comp_id, hq₁, hu₁, ← Category.assoc, hi])
    (by rw [Category.id_comp, Category.comp_id])
  have hw : mapE ≫ vR = vL ≫ mapC := Limits.pullback.hom_ext
    (by
      dsimp [mapE, vR, vL, mapC]
      simp only [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc,
        Category.comp_id])
    (by
      dsimp [mapE, vR, vL, mapC]
      simp only [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc,
        Category.comp_id])
  have hfst (s : Limits.PullbackCone vR mapC) :
      s.fst ≫ Limits.pullback.fst u πE = s.snd ≫ Limits.pullback.fst q₁ πC ≫ i := by
    have h := s.condition =≫ Limits.pullback.fst u₁ πC
    dsimp [vR, mapC] at h
    simp only [Category.assoc, Limits.pullback.lift_fst, Category.comp_id] at h
    exact h
  have hsnd (s : Limits.PullbackCone vR mapC) :
      s.fst ≫ Limits.pullback.snd u πE ≫ m = s.snd ≫ Limits.pullback.snd q₁ πC := by
    have h := s.condition =≫ Limits.pullback.snd u₁ πC
    dsimp [vR, mapC] at h
    simp only [Category.assoc, Limits.pullback.lift_snd, Category.comp_id] at h
    exact h
  refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk hw
    (fun s ↦ Limits.pullback.lift (s.snd ≫ Limits.pullback.fst q₁ πC)
      (s.fst ≫ Limits.pullback.snd u πE) (by
        calc (s.snd ≫ Limits.pullback.fst q₁ πC) ≫ q
            = (s.snd ≫ Limits.pullback.fst q₁ πC ≫ i) ≫ u := by
              rw [← hi, Category.assoc, Category.assoc, Category.assoc]
          _ = (s.fst ≫ Limits.pullback.fst u πE) ≫ u := by rw [hfst s]
          _ = (s.fst ≫ Limits.pullback.snd u πE) ≫ πE := by
              rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]))
    (fun s ↦ Limits.pullback.hom_ext
      (by
        dsimp [mapE]
        rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc,
          Category.assoc, ← hfst s])
      (by
        dsimp [mapE]
        rw [Category.assoc, Limits.pullback.lift_snd, Category.comp_id, Limits.pullback.lift_snd]))
    (fun s ↦ Limits.pullback.hom_ext
      (by
        dsimp [vL]
        rw [Category.assoc, Limits.pullback.lift_fst, Category.comp_id, Limits.pullback.lift_fst])
      (by
        dsimp [vL]
        rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc,
          Category.assoc, hsnd s]))
    (fun s k hk₁ hk₂ ↦ Limits.pullback.hom_ext
      (by
        rw [Limits.pullback.lift_fst, ← hk₂]
        dsimp [vL]
        rw [Category.assoc, Limits.pullback.lift_fst, Category.comp_id])
      (by
        rw [Limits.pullback.lift_snd, ← hk₁]
        dsimp [mapE]
        rw [Category.assoc, Limits.pullback.lift_snd, Category.comp_id])))

/-- If `C` has small colimits, `F : C ⟶ D` preserves small colimits, and `e₀` is a vertex of
`E := Limits.pullback F (slice.π (const y))` whose image in `C` is `κ`-compact, then `e₀` is
`κ`-compact in `E`. -/
theorem isKappaCompact_pullback_slice {C D : SSet.{u + 1}}
    [Quasicategory C] [Quasicategory D] (hColim : HasSmallColimits C)
    (F : C ⟶ D) (hF : PreservesSmallColimits F) (y : D _⦋0⦌)
    (κ : Cardinal.{u}) (e₀ : (Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))) _⦋0⦌)
    (hcomp : IsKappaCompact κ C
      ((Limits.pullback.fst F (slice.π (const y : Δ[0] ⟶ D))).app (op ⦋0⦌) e₀)) :
    IsKappaCompact κ (Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))) e₀ := by
  let E := Limits.pullback F (slice.π (const y : Δ[0] ⟶ D))
  let p₁ : E ⟶ C := Limits.pullback.fst F (slice.π (const y))
  let p₂ : E ⟶ slice (const y : Δ[0] ⟶ D) := Limits.pullback.snd F (slice.π (const y))
  have hp₁_pres : PreservesSmallColimits p₁ :=
    (hasSmallColimits_and_preserves_pullback_slice hColim F hF y).2
  let c₀ : C _⦋0⦌ := p₁.app (op ⦋0⦌) e₀
  let b₀ : (slice (const y : Δ[0] ⟶ D)) _⦋0⦌ := p₂.app (op ⦋0⦌) e₀
  let d₀ : D _⦋0⦌ := (slice.π (const y)).app (op ⦋0⦌) b₀
  have hFc₀ : F.app (op ⦋0⦌) c₀ = d₀ := by
    change (p₁ ≫ F).app (op ⦋0⦌) e₀ = (p₂ ≫ slice.π (const y)).app (op ⦋0⦌) e₀
    rw [Limits.pullback.condition]
  let ψ := Limits.pullback.lift
    (coslice.π (const b₀ : Δ[0] ⟶ slice (const y)))
    (coslice.map (𝟙 Δ[0]) (slice.π (const y)) (by rw [Category.id_comp, const_comp]))
    (by rw [coslice.map_π])
  have hψ_fib : Fibration ψ := fibration_coslice_slice_pullback y b₀
  rw [isKappaCompact_iff]
  intro K hK q c hc
  let U := uliftFunctor.{u + 1, u}.obj K
  let U' := join U Δ[0]
  let u : U' ⟶ E := (coslice.objEquiv c).1
  let c₁ : (coslice (q ≫ p₁)) _⦋0⦌ :=
    (coslice.map (𝟙 U) p₁ (Category.id_comp _)).app (op ⦋0⦌) c
  have hc₁ : coslice.IsColimit (q ≫ p₁) c₁ :=
    (preservesColimit_iff p₁ q).1 ((preservesSmallColimits_iff p₁).1 hp₁_pres K q) c hc
  have hu₁ : (coslice.objEquiv c₁).1 = u ≫ p₁ := by
    dsimp [c₁, u]
    rw [coslice.objEquiv_apply, coslice.objEquiv_apply, ← yonedaEquiv_symm_comp,
      coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp]
  have hbot : WeakEquivalence (Limits.pullback.map (q ≫ p₁) (coslice.π (const c₀ : Δ[0] ⟶ C))
      (coslice.objEquiv c₁).1 (coslice.π (const c₀ : Δ[0] ⟶ C))
      (join.inl U Δ[0]) (𝟙 _) (𝟙 C)
      (by rw [Category.comp_id, (coslice.objEquiv c₁).2])
      (by rw [Category.id_comp, Category.comp_id])) :=
    (isKappaCompact_iff κ C c₀).1 hcomp K (q ≫ p₁) c₁ hc₁
  let vR : Limits.pullback u (coslice.π (const e₀ : Δ[0] ⟶ E)) ⟶
      Limits.pullback (coslice.objEquiv c₁).1 (coslice.π (const c₀ : Δ[0] ⟶ C)) :=
    Limits.pullback.map u (coslice.π (const e₀)) (coslice.objEquiv c₁).1 (coslice.π (const c₀))
      (𝟙 U') (coslice.map (𝟙 Δ[0]) p₁ (by rw [Category.id_comp, const_comp])) p₁
      (by rw [Category.id_comp, hu₁]) (by rw [coslice.map_π])
  have hvR_pb := isPullback_pullback_coslice_right
    (IsPullback.of_hasPullback F (slice.π (const y : Δ[0] ⟶ D)))
    e₀ c₀ b₀ d₀ rfl rfl hFc₀ rfl u (coslice.objEquiv c₁).1 hu₁
  have : Fibration vR :=
    (modelCategoryQuillen.fibration_iff vR).2
      ((MorphismProperty.rlp modelCategoryQuillen.J).of_isPullback hvR_pb
        ((modelCategoryQuillen.fibration_iff ψ).1 hψ_fib))
  have hsq_pb := isPullback_pullback_map_left (join.inl U Δ[0]) q u (coslice.objEquiv c).2
    p₁ (q ≫ p₁) (coslice.objEquiv c₁).1 rfl hu₁
    (coslice.π (const e₀)) (coslice.π (const c₀))
    (coslice.map (𝟙 Δ[0]) p₁ (by rw [Category.id_comp, const_comp])) (by rw [coslice.map_π])
  have : WeakEquivalence _ := hbot
  exact weakEquivalence_of_isPullback_of_fibration hsq_pb

end PullbackSlice

end SSet
