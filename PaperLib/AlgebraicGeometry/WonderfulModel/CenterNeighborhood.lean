module

public import PaperLib.AlgebraicGeometry.WonderfulModel.AtlasGluing

import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Single-Center Neighborhood and Blowup Homotopy Equivalences

This module proves the deformation retraction of each single-center isolating chart union `W_I(ℂ)`
in `((permutohedralStage ℂ m k).scheme).Analytification ℂ` onto
`((permutohedralStage ℂ k k).scheme).Analytification ℂ` together with the compatible projective
bundle homotopy equivalence on any blowup of `W_I` along `centerBlowupSheaf hk I`.

## Main declarations

* `AlgebraicGeometry.centerBlowupSheaf`, `AlgebraicGeometry.centerChartOpenHomotopyEquiv`,
  `AlgebraicGeometry.centerBlowupHomotopyEquiv`, `AlgebraicGeometry.centerBlowupHomotopyEquiv_fst`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite TopologicalSpace Topology
open HomogeneousLocalization TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

section CenterNeighborhoodHomotopy

private noncomputable local instance blowupOverSpec {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (J : X.IdealSheafData) : J.blowup.Over (Spec (.of ℂ)) where
  hom := J.blowupToBase ≫ (X ↘ Spec (.of ℂ))

private local instance blowupToBase_isOver {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (J : X.IdealSheafData) : J.blowupToBase.IsOver (Spec (.of ℂ)) where
  comp_over := rfl

private lemma t2Space_blowup_analytification {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (hX : IsSeparated (X ↘ Spec (.of ℂ))) (J : X.IdealSheafData) :
    T2Space (J.blowup.Analytification ℂ) := by
  have hsep : IsSeparated (J.blowup ↘ Spec (.of ℂ)) :=
    MorphismProperty.comp_mem @IsSeparated J.blowupToBase (X ↘ Spec (.of ℂ))
      (Scheme.IdealSheafData.instIsSeparatedBlowupToBase J) hX
  exact Scheme.Analytification.instT2SpaceOfIsSeparated

private noncomputable def complEquiv {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) : Fin (k + 1) ≃ {x : Fin (m + 1) // x ∈ Iᶜ} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hI]
    omega)).symm

private noncomputable def subIEquiv {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) : Fin ((m - k - 1) + 1) ≃ {x : Fin (m + 1) // x ∈ I} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hI]
    omega)).symm

private noncomputable def complEmb {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) : Fin (k + 1) ↪ Fin (m + 1) :=
  (complEquiv hk hI).toEmbedding.trans (Function.Embedding.subtype _)

private noncomputable def subIEmb {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) : Fin ((m - k - 1) + 1) ↪ Fin (m + 1) :=
  (subIEquiv hk hI).toEmbedding.trans (Function.Embedding.subtype _)

private lemma complEmb_mem_compl {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (b : Fin (k + 1)) : complEmb hk hI b ∉ I :=
  Finset.mem_compl.mp (complEquiv hk hI b).2

private lemma subIEmb_mem {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (q : Fin ((m - k - 1) + 1)) : subIEmb hk hI q ∈ I :=
  (subIEquiv hk hI q).2

private lemma complEmb_symm_apply {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (x : Fin (m + 1)) (hx : x ∈ Iᶜ) :
    complEmb hk hI ((complEquiv hk hI).symm ⟨x, hx⟩) = x :=
  congrArg (Subtype.val : {y : Fin (m + 1) // y ∈ Iᶜ} → Fin (m + 1))
    ((complEquiv hk hI).apply_symm_apply ⟨x, hx⟩)

private lemma subIEmb_symm_apply {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (x : Fin (m + 1)) (hx : x ∈ I) :
    subIEmb hk hI ((subIEquiv hk hI).symm ⟨x, hx⟩) = x :=
  congrArg (Subtype.val : {y : Fin (m + 1) // y ∈ I} → Fin (m + 1))
    ((subIEquiv hk hI).apply_symm_apply ⟨x, hx⟩)

private lemma disjoint_trans_complEmb {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1)) :
    Disjoint I (Finset.univ.image (g.trans (complEmb hk hI))) := by
  refine Finset.disjoint_right.mpr fun x hx hxI ↦ ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
  exact complEmb_mem_compl hk hI (g u) hxI

private lemma exists_eq_trans_complEmb {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) {f : Fin (k + 1) ↪ Fin (m + 1)}
    (hdisj : Disjoint I (Finset.univ.image f)) :
    ∃ g : Fin (k + 1) ↪ Fin (k + 1), g.trans (complEmb hk hI) = f := by
  have hmem (u : Fin (k + 1)) : f u ∈ Iᶜ :=
    Finset.mem_compl.mpr fun hI_u ↦
      Finset.disjoint_left.mp hdisj hI_u (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
  refine ⟨⟨fun u ↦ (complEquiv hk hI).symm ⟨f u, hmem u⟩, fun u₁ u₂ h ↦ ?_⟩, ?_⟩
  · have hsub := (complEquiv hk hI).symm.injective h
    exact f.injective (congrArg Subtype.val hsub)
  · apply Function.Embedding.ext
    intro u
    exact complEmb_symm_apply hk hI (f u) (hmem u)

private lemma mem_image_fin_self {k : ℕ} (g : Fin (k + 1) ↪ Fin (k + 1)) (b : Fin (k + 1)) :
    b ∈ Finset.univ.image g := by
  obtain ⟨u, rfl⟩ := (Finite.injective_iff_bijective.mp g.injective).2 b
  exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩

private noncomputable def splitChartVarEquiv {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1)) :
    PermutohedralChartVar g ⊕ Fin ((m - k - 1) + 1) ≃
      PermutohedralChartVar (g.trans (complEmb hk hI)) where
  toFun s := match s with
    | Sum.inl a => ⟨complEmb hk hI a.1, fun h ↦ a.2 ((complEmb hk hI).injective h)⟩
    | Sum.inr q => ⟨subIEmb hk hI q,
        fun h ↦ complEmb_mem_compl hk hI (g ⟨0, Nat.zero_lt_succ k⟩) (h ▸ subIEmb_mem hk hI q)⟩
  invFun x :=
    if hxI : x.1 ∈ I then Sum.inr ((subIEquiv hk hI).symm ⟨x.1, hxI⟩)
    else Sum.inl ⟨(complEquiv hk hI).symm ⟨x.1, Finset.mem_compl.mpr hxI⟩, fun hb ↦
      x.2 ((complEmb_symm_apply hk hI x.1 (Finset.mem_compl.mpr hxI)).symm.trans
        (congrArg (complEmb hk hI) hb))⟩
  left_inv s := by
    rcases s with a | q
    · have hnot : complEmb hk hI a.1 ∉ I := complEmb_mem_compl hk hI a.1
      simp only [hnot, ↓reduceDIte]
      congr 1
      refine Subtype.ext ?_
      change (complEquiv hk hI).symm (complEquiv hk hI a.1) = a.1
      exact (complEquiv hk hI).symm_apply_apply a.1
    · have hmem : subIEmb hk hI q ∈ I := subIEmb_mem hk hI q
      simp only [hmem, ↓reduceDIte]
      congr 1
      change (subIEquiv hk hI).symm (subIEquiv hk hI q) = q
      exact (subIEquiv hk hI).symm_apply_apply q
  right_inv x := by
    by_cases hxI : x.1 ∈ I
    · simp only [hxI, ↓reduceDIte]
      exact Subtype.ext (subIEmb_symm_apply hk hI x.1 hxI)
    · simp only [hxI, ↓reduceDIte]
      exact Subtype.ext (complEmb_symm_apply hk hI x.1 (Finset.mem_compl.mpr hxI))

private noncomputable def combineUV {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1))
    (uv : (PermutohedralChartVar g → ℂ) × (Fin ((m - k - 1) + 1) → ℂ)) :
    PermutohedralChartVar (g.trans (complEmb hk hI)) → ℂ :=
  Sum.elim uv.1 uv.2 ∘ (splitChartVarEquiv hk hI g).symm

private lemma combineUV_inl {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1))
    (u : PermutohedralChartVar g → ℂ) (v : Fin ((m - k - 1) + 1) → ℂ)
    (a : PermutohedralChartVar g) :
    combineUV hk hI g (u, v) (splitChartVarEquiv hk hI g (Sum.inl a)) = u a := by
  dsimp only [combineUV, Function.comp_apply]
  rw [(splitChartVarEquiv hk hI g).symm_apply_apply]
  rfl

private lemma combineUV_inr {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1))
    (u : PermutohedralChartVar g → ℂ) (v : Fin ((m - k - 1) + 1) → ℂ)
    (q : Fin ((m - k - 1) + 1)) :
    combineUV hk hI g (u, v) (splitChartVarEquiv hk hI g (Sum.inr q)) = v q := by
  dsimp only [combineUV, Function.comp_apply]
  rw [(splitChartVarEquiv hk hI g).symm_apply_apply]
  rfl

private noncomputable def combineUVHomeo {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1)) :
    ((PermutohedralChartVar g → ℂ) × (Fin ((m - k - 1) + 1) → ℂ)) ≃ₜ
      (PermutohedralChartVar (g.trans (complEmb hk hI)) → ℂ) where
  toFun := combineUV hk hI g
  invFun w := (fun a ↦ w (splitChartVarEquiv hk hI g (Sum.inl a)),
    fun q ↦ w (splitChartVarEquiv hk hI g (Sum.inr q)))
  left_inv uv := Prod.ext
    (funext fun a ↦ combineUV_inl hk hI g uv.1 uv.2 a)
    (funext fun q ↦ combineUV_inr hk hI g uv.1 uv.2 q)
  right_inv w := funext fun x ↦ by
    obtain ⟨s, rfl⟩ := (splitChartVarEquiv hk hI g).surjective x
    rcases s with a | q
    · exact combineUV_inl hk hI g _ _ a
    · exact combineUV_inr hk hI g _ _ q
  continuous_toFun := by
    refine continuous_pi fun x ↦ ?_
    dsimp only [combineUV, Function.comp_apply]
    rcases (splitChartVarEquiv hk hI g).symm x with a | q
    · exact (continuous_apply a).comp continuous_fst
    · exact (continuous_apply q).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun a ↦ continuous_apply _).prodMk (continuous_pi fun q ↦ continuous_apply _)

private noncomputable def torusMonomial {k : ℕ} (g : Fin (k + 1) ↪ Fin (k + 1))
    (u : PermutohedralChartVar g → ℂ) : ℂ :=
  ∏ s : Fin k, u ⟨g s.succ, map_fin_succ_ne_zero g s⟩

private lemma torusMonomial_ne_zero {k : ℕ} (g : Fin (k + 1) ↪ Fin (k + 1))
    {u : PermutohedralChartVar g → ℂ} (hu : u ∈ affineTorus (PermutohedralChartVar g)) :
    torusMonomial g u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hu _

private lemma chartHomogCoords_combineUV_compl {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1))
    (uv : (PermutohedralChartVar g → ℂ) × (Fin ((m - k - 1) + 1) → ℂ)) (b : Fin (k + 1)) :
    chartHomogCoords (g.trans (complEmb hk hI)) (combineUV hk hI g uv) (complEmb hk hI b) =
      chartHomogCoords g uv.1 b := by
  rcases uv with ⟨u, v⟩
  let f := g.trans (complEmb hk hI)
  by_cases hb : b = g ⟨0, Nat.zero_lt_succ k⟩
  · subst hb
    have h0 : complEmb hk hI (g ⟨0, Nat.zero_lt_succ k⟩) = f ⟨0, Nat.zero_lt_succ k⟩ := rfl
    rw [chartHomogCoords_of_eq f _ h0, chartHomogCoords_of_eq g _ rfl]
  · have hne : complEmb hk hI b ≠ f ⟨0, Nat.zero_lt_succ k⟩ :=
      fun h ↦ hb ((complEmb hk hI).injective h)
    have him_g : b ∈ Finset.univ.image g := mem_image_fin_self g b
    have him_f : complEmb hk hI b ∈ Finset.univ.image f := by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp him_g
      exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
    rw [chartHomogCoords_of_ne f _ hne, chartHomogCoords_of_ne g _ hb,
      ite_eq_left him_f, ite_eq_left him_g, mul_one, mul_one]
    have hfilt :
        Finset.univ.filter (fun s : Fin k ↦ ∀ t : Fin k, f t.succ = complEmb hk hI b → s ≤ t) =
          Finset.univ.filter (fun s : Fin k ↦ ∀ t : Fin k, g t.succ = b → s ≤ t) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall_congr' fun t ↦ imp_congr_left (complEmb hk hI).injective.eq_iff
    rw [hfilt]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hvar : (⟨f s.succ, map_fin_succ_ne_zero f s⟩ : PermutohedralChartVar f) =
        splitChartVarEquiv hk hI g (Sum.inl ⟨g s.succ, map_fin_succ_ne_zero g s⟩) := rfl
    rw [hvar, combineUV_inl]

private lemma chartHomogCoords_combineUV_subI {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1))
    (uv : (PermutohedralChartVar g → ℂ) × (Fin ((m - k - 1) + 1) → ℂ))
    (q : Fin ((m - k - 1) + 1)) :
    chartHomogCoords (g.trans (complEmb hk hI)) (combineUV hk hI g uv) (subIEmb hk hI q) =
      torusMonomial g uv.1 * uv.2 q := by
  rcases uv with ⟨u, v⟩
  let f := g.trans (complEmb hk hI)
  have hmemI : subIEmb hk hI q ∈ I := subIEmb_mem hk hI q
  have hne : subIEmb hk hI q ≠ f ⟨0, Nat.zero_lt_succ k⟩ :=
    fun h ↦ complEmb_mem_compl hk hI (g ⟨0, Nat.zero_lt_succ k⟩) (h ▸ hmemI)
  have hnot_im : subIEmb hk hI q ∉ Finset.univ.image f :=
    Finset.disjoint_left.mp (disjoint_trans_complEmb hk hI g) hmemI
  rw [chartHomogCoords_of_ne f _ hne, ite_eq_right hnot_im]
  have hfilt :
      Finset.univ.filter (fun s : Fin k ↦ ∀ t : Fin k, f t.succ = subIEmb hk hI q → s ≤ t) =
        Finset.univ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro t ht
    exact False.elim (complEmb_mem_compl hk hI (g t.succ) (ht ▸ hmemI))
  rw [hfilt]
  congr 1
  · dsimp only [torusMonomial]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hvar : (⟨f s.succ, map_fin_succ_ne_zero f s⟩ : PermutohedralChartVar f) =
        splitChartVarEquiv hk hI g (Sum.inl ⟨g s.succ, map_fin_succ_ne_zero g s⟩) := rfl
    rw [hvar, combineUV_inl]
  · have hvar : (⟨subIEmb hk hI q, hne⟩ : PermutohedralChartVar f) =
        splitChartVarEquiv hk hI g (Sum.inr q) := rfl
    rw [hvar, combineUV_inr]

private lemma chartHomogCoords_combineUV_ne_zero {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1))
    {u : PermutohedralChartVar g → ℂ} (hu : u ∈ affineTorus (PermutohedralChartVar g))
    {v : Fin ((m - k - 1) + 1) → ℂ} (hv : v ∈ affineTorus (Fin ((m - k - 1) + 1)))
    (x : Fin (m + 1)) :
    chartHomogCoords (g.trans (complEmb hk hI)) (combineUV hk hI g (u, v)) x ≠ 0 := by
  by_cases hxI : x ∈ I
  · rw [← subIEmb_symm_apply hk hI x hxI, chartHomogCoords_combineUV_subI]
    exact mul_ne_zero (torusMonomial_ne_zero g hu) (hv _)
  · rw [← complEmb_symm_apply hk hI x (Finset.mem_compl.mpr hxI),
      chartHomogCoords_combineUV_compl]
    exact chartHomogCoords_ne_zero_of_affineTorus g hu _

private lemma homogCoords_eq_of_compl_and_subI {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) {z₁ z₂ : Fin (m + 1) → ℂ}
    (hc : ∀ b : Fin (k + 1), z₁ (complEmb hk hI b) = z₂ (complEmb hk hI b))
    (hs : ∀ q : Fin ((m - k - 1) + 1), z₁ (subIEmb hk hI q) = z₂ (subIEmb hk hI q)) :
    z₁ = z₂ := by
  ext x
  by_cases hxI : x ∈ I
  · rw [← subIEmb_symm_apply hk hI x hxI, hs]
  · rw [← complEmb_symm_apply hk hI x (Finset.mem_compl.mpr hxI), hc]

private noncomputable def centerChartEmbed {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1))
    (uv : (PermutohedralChartVar g → ℂ) × (Fin ((m - k - 1) + 1) → ℂ)) :
    {p : ((permutohedralStage ℂ m k).scheme).Analytification ℂ //
      p.toScheme ∈ centerChartOpen ℂ m hk.le I} :=
  ⟨stageChartEmbed hk.le (g.trans (complEmb hk hI)) (combineUV hk hI g uv), by
    have hmem :
        (stageChartEmbed hk.le (g.trans (complEmb hk hI)) (combineUV hk hI g uv)).toScheme ∈
          (permutohedralChart ℂ m hk.le (g.trans (complEmb hk hI))).opensRange := by
      have hr : stageChartEmbed hk.le (g.trans (complEmb hk hI)) (combineUV hk hI g uv) ∈
          Set.range (stageChartEmbed hk.le (g.trans (complEmb hk hI))) := ⟨_, rfl⟩
      rwa [range_stageChartEmbed] at hr
    exact Opens.mem_iSup.mpr ⟨g.trans (complEmb hk hI),
      Opens.mem_iSup.mpr ⟨disjoint_trans_complEmb hk hI g, hmem⟩⟩⟩

private lemma isOpenEmbedding_centerChartEmbed {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1)) :
    Topology.IsOpenEmbedding (centerChartEmbed hk hI g) := by
  let embAmb :
      ((PermutohedralChartVar g → ℂ) × (Fin ((m - k - 1) + 1) → ℂ)) →
        ((permutohedralStage ℂ m k).scheme).Analytification ℂ :=
    stageChartEmbed hk.le (g.trans (complEmb hk hI)) ∘ combineUVHomeo hk hI g
  have hembAmb : Topology.IsOpenEmbedding embAmb :=
    (isOpenEmbedding_stageChartEmbed hk.le (g.trans (complEmb hk hI))).comp
      (combineUVHomeo hk hI g).isOpenEmbedding
  exact .of_continuous_injective_isOpenMap (hembAmb.continuous.subtype_mk _)
    (fun _ _ h ↦ hembAmb.injective (congrArg Subtype.val h))
    (hembAmb.isOpenMap.subtype_mk _)

private lemma exists_centerChartEmbed {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k)
    (p : {p : ((permutohedralStage ℂ m k).scheme).Analytification ℂ //
      p.toScheme ∈ centerChartOpen ℂ m hk.le I}) :
    ∃ (g : Fin (k + 1) ↪ Fin (k + 1))
      (uv : (PermutohedralChartVar g → ℂ) × (Fin ((m - k - 1) + 1) → ℂ)),
      centerChartEmbed hk hI g uv = p := by
  obtain ⟨f, hf1⟩ := Opens.mem_iSup.mp p.2
  obtain ⟨hdisj, hf_mem⟩ := Opens.mem_iSup.mp hf1
  obtain ⟨g, rfl⟩ := exists_eq_trans_complEmb hk hI hdisj
  have hmem_range : p.1 ∈ Set.range (stageChartEmbed hk.le (g.trans (complEmb hk hI))) := by
    rw [range_stageChartEmbed]
    exact hf_mem
  obtain ⟨w, hw⟩ := hmem_range
  exact ⟨g, (combineUVHomeo hk hI g).symm w, Subtype.ext <| by
    change stageChartEmbed hk.le _ (combineUVHomeo hk hI g ((combineUVHomeo hk hI g).symm w)) = p.1
    rw [(combineUVHomeo hk hI g).apply_symm_apply, hw]⟩

private noncomputable def invNatSeq (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)

private lemma invNatSeq_ne_zero (n : ℕ) : invNatSeq n ≠ 0 := by
  dsimp only [invNatSeq]
  exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero (by positivity))

private lemma tendsto_invNatSeq : Filter.Tendsto invNatSeq Filter.atTop (𝓝 0) := by
  rw [← Complex.ofReal_zero]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Contraction of each single-center isolating chart neighborhood**
(`\label{thm:wond-center-neighborhood-homotopy}`(i)): for `k < m` and every coordinate subset
`I : Finset (Fin (m + 1))` of cardinality `m - k`, the complex analytification open subset over
`centerChartOpen ℂ m hk.le I` in `(permutohedralStage ℂ m k).scheme` is homotopy equivalent to
`((permutohedralStage ℂ k k).scheme).Analytification ℂ`. -/
@[no_expose]
noncomputable def centerChartOpenHomotopyEquiv {m k : ℕ} (hk : k < m)
    {I : Finset (Fin (m + 1))} (hI : I.card = m - k) :
    ContinuousMap.HomotopyEquiv
      {p : ((permutohedralStage ℂ m k).scheme).Analytification ℂ //
        p.toScheme ∈ centerChartOpen ℂ m hk.le I}
      (((permutohedralStage ℂ k k).scheme).Analytification ℂ) := by
  let _ : T2Space (((permutohedralStage ℂ m k).scheme).Analytification ℂ) :=
    t2Space_permutohedralStage_analytification m k
  let _ : T2Space (((permutohedralStage ℂ k k).scheme).Analytification ℂ) :=
    t2Space_permutohedralStage_analytification k k
  let V := {p : ((permutohedralStage ℂ m k).scheme).Analytification ℂ //
    p.toScheme ∈ centerChartOpen ℂ m hk.le I}
  let Z := ((permutohedralStage ℂ k k).scheme).Analytification ℂ
  let d := m - k - 1
  let TV (g : Fin (k + 1) ↪ Fin (k + 1)) :
      Set ((PermutohedralChartVar g → ℂ) × (Fin (d + 1) → ℂ)) :=
    affineTorus (PermutohedralChartVar g) ×ˢ affineTorus (Fin (d + 1))
  have hTV_open (g : Fin (k + 1) ↪ Fin (k + 1)) : IsOpen (TV g) :=
    (isOpen_affineTorus _).prod (isOpen_affineTorus _)
  have hTV_dense (g : Fin (k + 1) ↪ Fin (k + 1)) : Dense (TV g) :=
    (dense_affineTorus _).prod (dense_affineTorus _)
  have hoverlap_q : ∀ {g₁ g₂ : Fin (k + 1) ↪ Fin (k + 1)}
      {uv₁ : (PermutohedralChartVar g₁ → ℂ) × (Fin (d + 1) → ℂ)}
      {uv₂ : (PermutohedralChartVar g₂ → ℂ) × (Fin (d + 1) → ℂ)},
      centerChartEmbed hk hI g₁ uv₁ = centerChartEmbed hk hI g₂ uv₂ →
        stageChartEmbed le_rfl g₁ uv₁.1 = stageChartEmbed le_rfl g₂ uv₂.1 :=
    overlap_of_dense_open_overlap (isOpenEmbedding_centerChartEmbed hk hI) hTV_open hTV_dense
      (fun g ↦ (isOpenEmbedding_stageChartEmbed le_rfl g).continuous.comp continuous_fst)
      fun {g₁ g₂ uv₁ uv₂} h₁ _ heq ↦ by
        obtain ⟨c, hc0, hrel⟩ := (stageChartEmbed_eq_iff_of_homog_ne_zero hk.le
          (chartHomogCoords_combineUV_ne_zero hk hI g₁ h₁.1 h₁.2)).mp (congrArg Subtype.val heq)
        refine (stageChartEmbed_eq_iff_of_homog_ne_zero le_rfl
          (chartHomogCoords_ne_zero_of_affineTorus g₁ h₁.1)).mpr ⟨c, hc0, funext fun b ↦ ?_⟩
        simpa only [Pi.smul_apply, chartHomogCoords_combineUV_compl] using
          congrFun hrel (complEmb hk hI b)
  let qMap : C(V, Z) :=
    glueOpenEmbeddings (centerChartEmbed hk hI) (isOpenEmbedding_centerChartEmbed hk hI)
      (exists_centerChartEmbed hk hI)
      (fun g uv ↦ stageChartEmbed le_rfl g uv.1)
      (fun g ↦ (isOpenEmbedding_stageChartEmbed le_rfl g).continuous.comp continuous_fst)
      hoverlap_q
  have hoverlap_sec : ∀ {g₁ g₂ : Fin (k + 1) ↪ Fin (k + 1)}
      {u₁ : PermutohedralChartVar g₁ → ℂ} {u₂ : PermutohedralChartVar g₂ → ℂ},
      stageChartEmbed le_rfl g₁ u₁ = stageChartEmbed le_rfl g₂ u₂ →
        centerChartEmbed hk hI g₁ (u₁, 0) = centerChartEmbed hk hI g₂ (u₂, 0) :=
    overlap_of_dense_open_overlap (isOpenEmbedding_stageChartEmbed le_rfl)
      (fun _ ↦ isOpen_affineTorus _) (fun _ ↦ dense_affineTorus _)
      (fun g ↦ (isOpenEmbedding_centerChartEmbed hk hI g).continuous.comp
        (continuous_id.prodMk continuous_const))
      fun {g₁ g₂ u₁ u₂} hu₁ hu₂ heq ↦ by
        obtain ⟨c, hc0, hrel⟩ := (stageChartEmbed_eq_iff_of_homog_ne_zero le_rfl
          (chartHomogCoords_ne_zero_of_affineTorus g₁ hu₁)).mp heq
        let μ₁ := torusMonomial g₁ u₁
        let μ₂ := torusMonomial g₂ u₂
        have hμ₂ : μ₂ ≠ 0 := torusMonomial_ne_zero g₂ hu₂
        let α : ℂ := μ₁ / (c * μ₂)
        let f₁ : ℂ → V := fun t ↦ centerChartEmbed hk hI g₁ (u₁, fun _ ↦ t)
        let f₂ : ℂ → V := fun t ↦ centerChartEmbed hk hI g₂ (u₂, fun _ ↦ t * α)
        have hf₁_cont : Continuous f₁ :=
          (isOpenEmbedding_centerChartEmbed hk hI g₁).continuous.comp
            (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id))
        have hf₂_cont : Continuous f₂ :=
          (isOpenEmbedding_centerChartEmbed hk hI g₂).continuous.comp
            (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id.mul continuous_const))
        have hseq_eq (n : ℕ) : f₁ (invNatSeq n) = f₂ (invNatSeq n) := Subtype.ext <| by
          refine (stageChartEmbed_eq_iff_of_homog_ne_zero hk.le
            (chartHomogCoords_combineUV_ne_zero hk hI g₁ hu₁ fun _ ↦ invNatSeq_ne_zero n)).mpr
            ⟨c, hc0, ?_⟩
          refine homogCoords_eq_of_compl_and_subI hk hI (fun b ↦ ?_) fun q ↦ ?_
          · simpa only [Pi.smul_apply, chartHomogCoords_combineUV_compl] using congrFun hrel b
          · simp only [Pi.smul_apply, smul_eq_mul, chartHomogCoords_combineUV_subI]
            change μ₁ * invNatSeq n = c * (μ₂ * (invNatSeq n * (μ₁ / (c * μ₂))))
            calc μ₁ * invNatSeq n
              _ = (c * μ₂) * (μ₁ / (c * μ₂)) * invNatSeq n := by
                rw [mul_div_cancel₀ μ₁ (mul_ne_zero hc0 hμ₂)]
              _ = c * (μ₂ * (invNatSeq n * (μ₁ / (c * μ₂)))) := by ring
        have ht₁ : Filter.Tendsto (f₁ ∘ invNatSeq) Filter.atTop (𝓝 (f₁ 0)) :=
          hf₁_cont.continuousAt.tendsto.comp tendsto_invNatSeq
        have ht₂ : Filter.Tendsto (f₂ ∘ invNatSeq) Filter.atTop (𝓝 (f₂ 0)) :=
          hf₂_cont.continuousAt.tendsto.comp tendsto_invNatSeq
        have hf0 : f₁ 0 = f₂ 0 := tendsto_nhds_unique ht₁
          (by simpa [Function.comp_def, hseq_eq] using ht₂)
        have hf₁0 : f₁ 0 = centerChartEmbed hk hI g₁ (u₁, 0) := rfl
        have hf₂0 : f₂ 0 = centerChartEmbed hk hI g₂ (u₂, 0) := by
          dsimp only [f₂]
          congr 2
          ext
          exact zero_mul α
        exact hf₁0.symm.trans (hf0.trans hf₂0)
  let secMap : C(Z, V) :=
    glueOpenEmbeddings (stageChartEmbed le_rfl) (isOpenEmbedding_stageChartEmbed le_rfl)
      (exists_stageChartEmbed le_rfl)
      (fun g u ↦ centerChartEmbed hk hI g (u, 0))
      (fun g ↦ (isOpenEmbedding_centerChartEmbed hk hI g).continuous.comp
        (continuous_id.prodMk continuous_const))
      hoverlap_sec
  let eH (g : Fin (k + 1) ↪ Fin (k + 1)) :
      unitInterval × ((PermutohedralChartVar g → ℂ) × (Fin (d + 1) → ℂ)) → unitInterval × V :=
    Prod.map id (centerChartEmbed hk hI g)
  have heH (g : Fin (k + 1) ↪ Fin (k + 1)) : Topology.IsOpenEmbedding (eH g) :=
    (Homeomorph.refl unitInterval).isOpenEmbedding.prodMap
      (isOpenEmbedding_centerChartEmbed hk hI g)
  have hcoverH (tp : unitInterval × V) : ∃ g tuv, eH g tuv = tp := by
    obtain ⟨g, uv, huv⟩ := exists_centerChartEmbed hk hI tp.2
    exact ⟨g, (tp.1, uv), Prod.ext rfl huv⟩
  let locH (g : Fin (k + 1) ↪ Fin (k + 1))
      (tuv : unitInterval × ((PermutohedralChartVar g → ℂ) × (Fin (d + 1) → ℂ))) : V :=
    centerChartEmbed hk hI g (tuv.2.1, ((tuv.1 : ℝ) : ℂ) • tuv.2.2)
  have hlocH (g : Fin (k + 1) ↪ Fin (k + 1)) : Continuous (locH g) :=
    (isOpenEmbedding_centerChartEmbed hk hI g).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_snd.comp continuous_snd)))
  have hoverlap_H : ∀ {g₁ g₂ : Fin (k + 1) ↪ Fin (k + 1)} {tuv₁ tuv₂},
      eH g₁ tuv₁ = eH g₂ tuv₂ → locH g₁ tuv₁ = locH g₂ tuv₂ :=
    overlap_of_dense_open_overlap heH
      (fun g ↦ isOpen_unitInterval_ne_zero.prod (hTV_open g))
      (fun g ↦ dense_unitInterval_ne_zero.prod (hTV_dense g)) hlocH
      fun {g₁ g₂ tuv₁ tuv₂} h₁ _ heq ↦ by
        have ht_eq : tuv₁.1 = tuv₂.1 := congrArg Prod.fst heq
        have hτ : ((tuv₁.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁.1
        obtain ⟨c, hc0, hrel⟩ := (stageChartEmbed_eq_iff_of_homog_ne_zero hk.le
          (chartHomogCoords_combineUV_ne_zero hk hI g₁ h₁.2.1 h₁.2.2)).mp
            (congrArg Subtype.val (congrArg Prod.snd heq))
        refine Subtype.ext ((stageChartEmbed_eq_iff_of_homog_ne_zero hk.le
          (chartHomogCoords_combineUV_ne_zero hk hI g₁ h₁.2.1
            fun q ↦ mul_ne_zero hτ (h₁.2.2 q))).mpr ⟨c, hc0, ?_⟩)
        rw [← ht_eq]
        refine homogCoords_eq_of_compl_and_subI hk hI (fun b ↦ ?_) fun q ↦ ?_
        · simpa only [Pi.smul_apply, chartHomogCoords_combineUV_compl] using
            congrFun hrel (complEmb hk hI b)
        · have hq := congrFun hrel (subIEmb hk hI q)
          simp only [Pi.smul_apply, smul_eq_mul, chartHomogCoords_combineUV_subI] at hq ⊢
          calc torusMonomial g₁ tuv₁.2.1 * (((tuv₁.1 : ℝ) : ℂ) * tuv₁.2.2 q)
            _ = ((tuv₁.1 : ℝ) : ℂ) * (torusMonomial g₁ tuv₁.2.1 * tuv₁.2.2 q) := by ring
            _ = ((tuv₁.1 : ℝ) : ℂ) * (c * (torusMonomial g₂ tuv₂.2.1 * tuv₂.2.2 q)) := by rw [hq]
            _ = c * (torusMonomial g₂ tuv₂.2.1 * (((tuv₁.1 : ℝ) : ℂ) * tuv₂.2.2 q)) := by ring
  let HMap : C(unitInterval × V, V) :=
    glueOpenEmbeddings eH heH hcoverH locH hlocH hoverlap_H
  refine
    { toFun := qMap
      invFun := secMap
      left_inv := ⟨{
        toContinuousMap := HMap
        map_zero_left := fun p ↦ by
          obtain ⟨g, uv, rfl⟩ := exists_centerChartEmbed hk hI p
          change HMap (eH g (0, uv)) = secMap (qMap (centerChartEmbed hk hI g uv))
          rw [glueOpenEmbeddings_apply, glueOpenEmbeddings_apply, glueOpenEmbeddings_apply]
          simp [locH]
        map_one_left := fun p ↦ by
          obtain ⟨g, uv, rfl⟩ := exists_centerChartEmbed hk hI p
          change HMap (eH g (1, uv)) = centerChartEmbed hk hI g uv
          rw [glueOpenEmbeddings_apply]
          simp [locH] }⟩
      right_inv := ⟨{
        toContinuousMap := ContinuousMap.snd
        map_zero_left := fun z ↦ by
          obtain ⟨g, u, rfl⟩ := exists_stageChartEmbed le_rfl z
          change stageChartEmbed le_rfl g u = qMap (secMap (stageChartEmbed le_rfl g u))
          rw [glueOpenEmbeddings_apply, glueOpenEmbeddings_apply]
        map_one_left := fun _ ↦ rfl }⟩ }

private noncomputable def centerChartLift {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1)) :
    Spec (.of (MvPolynomial (PermutohedralChartVar (g.trans (complEmb hk hI))) ℂ)) ⟶
      (centerChartOpen ℂ m hk.le I).toScheme :=
  IsOpenImmersion.lift (centerChartOpen ℂ m hk.le I).ι
    (permutohedralChart ℂ m hk.le (g.trans (complEmb hk hI))) <| by
      rintro _ ⟨y, rfl⟩
      refine ⟨⟨_, ?_⟩, rfl⟩
      exact Opens.mem_iSup.mpr ⟨g.trans (complEmb hk hI),
        Opens.mem_iSup.mpr ⟨disjoint_trans_complEmb hk hI g, y, rfl⟩⟩

private lemma centerChartLift_comp_ι {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1)) :
    centerChartLift hk hI g ≫ (centerChartOpen ℂ m hk.le I).ι =
      permutohedralChart ℂ m hk.le (g.trans (complEmb hk hI)) :=
  IsOpenImmersion.lift_fac _ _ _

private instance instIsOpenImmersionCenterChartLift {m k : ℕ} (hk : k < m)
    {I : Finset (Fin (m + 1))} (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1)) :
    IsOpenImmersion (centerChartLift hk hI g) := by
  have : IsOpenImmersion (centerChartLift hk hI g ≫ (centerChartOpen ℂ m hk.le I).ι) := by
    rw [centerChartLift_comp_ι]
    exact instIsOpenImmersionPermutohedralChart ℂ m hk.le _
  exact IsOpenImmersion.of_comp (centerChartLift hk hI g) (centerChartOpen ℂ m hk.le I).ι

/-- Restriction of `(permutohedralStage ℂ m k).subspaceSheaf I` to the isolating open subscheme
`(centerChartOpen ℂ m hk.le I).toScheme` (`\label{thm:wond-center-neighborhood-homotopy}`). -/
noncomputable def centerBlowupSheaf {m k : ℕ} (hk : k < m) (I : Finset (Fin (m + 1))) :
    (centerChartOpen ℂ m hk.le I).toScheme.IdealSheafData :=
  ((permutohedralStage ℂ m k).subspaceSheaf I).comap (centerChartOpen ℂ m hk.le I).ι

private lemma comap_centerBlowupSheaf_lift {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1)) :
    (centerBlowupSheaf hk I).comap (centerChartLift hk hI g) =
      partialCoordIdealSheaf ℂ
        (Finset.univ.filter
          fun a : PermutohedralChartVar (g.trans (complEmb hk hI)) ↦ a.1 ∈ I) := by
  dsimp only [centerBlowupSheaf]
  rw [← Scheme.IdealSheafData.comap_comp, centerChartLift_comp_ι,
    comap_subspaceSheaf_permutohedralChart, ite_eq_left (disjoint_trans_complEmb hk hI g)]

private lemma mem_filter_subI_chartVar {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1)) (r₀ : Fin ((m - k - 1) + 1)) :
    splitChartVarEquiv hk hI g (Sum.inr r₀) ∈
      Finset.univ.filter
        fun a : PermutohedralChartVar (g.trans (complEmb hk hI)) ↦ a.1 ∈ I :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, subIEmb_mem hk hI r₀⟩

private noncomputable def centerBlowupChart {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1)) (r₀ : Fin ((m - k - 1) + 1)) :
    Spec (.of (MvPolynomial (PermutohedralChartVar (g.trans (complEmb hk hI))) ℂ)) ⟶
      (centerBlowupSheaf hk I).blowup :=
  let J := centerBlowupSheaf hk I
  let φ := centerChartLift hk hI g
  let Sg := Finset.univ.filter
    fun a : PermutohedralChartVar (g.trans (complEmb hk hI)) ↦ a.1 ∈ I
  let hblow : IsBlowupAlong (J.comap φ)
      (Proj.toSpecCoeff (reesAlgebra.grade (partialCoordIdeal ℂ Sg))) :=
    @IsBlowupAlong.of_eq _ _ _ _ _ _ (comap_centerBlowupSheaf_lift hk hI g).symm rfl
      (instIsBlowupAlongToSpecCoeffReesAlgebra (partialCoordIdeal ℂ Sg))
  partialBlowupChartι ℂ (mem_filter_subI_chartVar hk hI g r₀) ≫
    (@IsBlowupAlong.isoBlowup _ _ (J.comap φ) _ hblow).hom ≫ J.blowupMap φ

private instance instIsOpenImmersionCenterBlowupChart {m k : ℕ} (hk : k < m)
    {I : Finset (Fin (m + 1))} (hI : I.card = m - k)
    (g : Fin (k + 1) ↪ Fin (k + 1)) (r₀ : Fin ((m - k - 1) + 1)) :
    IsOpenImmersion (centerBlowupChart hk hI g r₀) := by
  let J := centerBlowupSheaf hk I
  let φ := centerChartLift hk hI g
  let Sg := Finset.univ.filter
    fun a : PermutohedralChartVar (g.trans (complEmb hk hI)) ↦ a.1 ∈ I
  let hblow : IsBlowupAlong (J.comap φ)
      (Proj.toSpecCoeff (reesAlgebra.grade (partialCoordIdeal ℂ Sg))) :=
    @IsBlowupAlong.of_eq _ _ _ _ _ _ (comap_centerBlowupSheaf_lift hk hI g).symm rfl
      (instIsBlowupAlongToSpecCoeffReesAlgebra (partialCoordIdeal ℂ Sg))
  let eLocal := @IsBlowupAlong.isoBlowup _ _ (J.comap φ) _ hblow
  have : IsOpenImmersion (eLocal.hom ≫ J.blowupMap φ) := IsOpenImmersion.comp _ _
  dsimp only [centerBlowupChart]
  exact IsOpenImmersion.comp _ _

private lemma centerBlowupChart_comp_blowupToBase {m k : ℕ} (hk : k < m)
    {I : Finset (Fin (m + 1))} (hI : I.card = m - k)
    (g : Fin (k + 1) ↪ Fin (k + 1)) (r₀ : Fin ((m - k - 1) + 1)) :
    centerBlowupChart hk hI g r₀ ≫ (centerBlowupSheaf hk I).blowupToBase =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (partialBlowupBaseSubst ℂ
          (Finset.univ.filter
            fun a : PermutohedralChartVar (g.trans (complEmb hk hI)) ↦ a.1 ∈ I)
          (splitChartVarEquiv hk hI g (Sum.inr r₀)))).toRingHom) ≫
        centerChartLift hk hI g := by
  let J := centerBlowupSheaf hk I
  let φ := centerChartLift hk hI g
  let Sg := Finset.univ.filter
    fun a : PermutohedralChartVar (g.trans (complEmb hk hI)) ↦ a.1 ∈ I
  let hblow : IsBlowupAlong (J.comap φ)
      (Proj.toSpecCoeff (reesAlgebra.grade (partialCoordIdeal ℂ Sg))) :=
    @IsBlowupAlong.of_eq _ _ _ _ _ _ (comap_centerBlowupSheaf_lift hk hI g).symm rfl
      (instIsBlowupAlongToSpecCoeffReesAlgebra (partialCoordIdeal ℂ Sg))
  have heLocal : (@IsBlowupAlong.isoBlowup _ _ (J.comap φ) _ hblow).hom ≫
      (J.comap φ).blowupToBase =
        Proj.toSpecCoeff (reesAlgebra.grade (partialCoordIdeal ℂ Sg)) :=
    @IsBlowupAlong.isoBlowup_hom_blowupToBase _ _ (J.comap φ) _ hblow
  dsimp only [centerBlowupChart]
  rw [Category.assoc, Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase,
    ← Category.assoc _ _ φ, heLocal, ← Category.assoc, partialBlowupChartι_toSpecCoeff]

private local instance instIsOverCenterBlowupChart {m k : ℕ} (hk : k < m)
    {I : Finset (Fin (m + 1))} (hI : I.card = m - k)
    (g : Fin (k + 1) ↪ Fin (k + 1)) (r₀ : Fin ((m - k - 1) + 1)) :
    (centerBlowupChart hk hI g r₀).IsOver (Spec (.of ℂ)) where
  comp_over := by
    let ψ := MvPolynomial.aeval (R := ℂ) (partialBlowupBaseSubst ℂ
      (Finset.univ.filter
        fun a : PermutohedralChartVar (g.trans (complEmb hk hI)) ↦ a.1 ∈ I)
      (splitChartVarEquiv hk hI g (Sum.inr r₀)))
    let _ := specMap_algHom_isOver ψ
    change centerBlowupChart hk hI g r₀ ≫
        ((centerBlowupSheaf hk I).blowupToBase ≫
          ((centerChartOpen ℂ m hk.le I).ι ≫
            ((permutohedralStage ℂ m k).scheme ↘ Spec (.of ℂ)))) = _
    rw [← Category.assoc (centerBlowupChart hk hI g r₀), centerBlowupChart_comp_blowupToBase,
      Category.assoc, ← Category.assoc (centerChartLift hk hI g), centerChartLift_comp_ι,
      HomIsOver.comp_over (f := permutohedralChart ℂ m hk.le (g.trans (complEmb hk hI)))
        (S := Spec (.of ℂ)),
      HomIsOver.comp_over (f := Spec.map (CommRingCat.ofHom ψ.toRingHom)) (S := Spec (.of ℂ))]

private lemma exists_centerBlowupChart_mem {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (z : (centerBlowupSheaf hk I).blowup) :
    ∃ (g : Fin (k + 1) ↪ Fin (k + 1)) (r₀ : Fin ((m - k - 1) + 1)),
      z ∈ (centerBlowupChart hk hI g r₀).opensRange := by
  let J := centerBlowupSheaf hk I
  let x : (permutohedralStage ℂ m k).scheme := (centerChartOpen ℂ m hk.le I).ι (J.blowupToBase z)
  have hx : x ∈ centerChartOpen ℂ m hk.le I := (J.blowupToBase z).2
  obtain ⟨f, hx_f1⟩ := Opens.mem_iSup.mp hx
  obtain ⟨hdisj, y, hy⟩ := Opens.mem_iSup.mp hx_f1
  obtain ⟨g, rfl⟩ := exists_eq_trans_complEmb hk hI hdisj
  let φ := centerChartLift hk hI g
  have hz_base : J.blowupToBase z ∈ φ.opensRange :=
    ⟨y, Subtype.ext <| by
      have hfac := Scheme.Hom.comp_apply φ (centerChartOpen ℂ m hk.le I).ι y
      rw [centerChartLift_comp_ι] at hfac
      exact hfac.symm.trans hy⟩
  have hz_map : z ∈ (J.blowupMap φ).opensRange := by
    rw [Scheme.IdealSheafData.opensRange_blowupMap]
    exact hz_base
  obtain ⟨w, hw⟩ := hz_map
  let Sg := Finset.univ.filter
    fun a : PermutohedralChartVar (g.trans (complEmb hk hI)) ↦ a.1 ∈ I
  let hblow : IsBlowupAlong (J.comap φ)
      (Proj.toSpecCoeff (reesAlgebra.grade (partialCoordIdeal ℂ Sg))) :=
    @IsBlowupAlong.of_eq _ _ _ _ _ _ (comap_centerBlowupSheaf_lift hk hI g).symm rfl
      (instIsBlowupAlongToSpecCoeffReesAlgebra (partialCoordIdeal ℂ Sg))
  let eLocal := @IsBlowupAlong.isoBlowup _ _ (J.comap φ) _ hblow
  have htop : eLocal.inv w ∈ (⊤ : (Proj (reesAlgebra.grade (partialCoordIdeal ℂ Sg))).Opens) :=
    trivial
  rw [← iSup_opensRange_partialBlowupChartι ℂ Sg, Opens.mem_iSup] at htop
  obtain ⟨⟨q, hq⟩, u, hu⟩ := htop
  have hqI : q.1 ∈ I := (Finset.mem_filter.mp hq).2
  let r₀ : Fin ((m - k - 1) + 1) := (subIEquiv hk hI).symm ⟨q.1, hqI⟩
  have hq_eq : splitChartVarEquiv hk hI g (Sum.inr r₀) = q :=
    Subtype.ext (subIEmb_symm_apply hk hI q.1 hqI)
  refine ⟨g, r₀, ?_⟩
  have hsub_eq :
      (⟨splitChartVarEquiv hk hI g (Sum.inr r₀), mem_filter_subI_chartVar hk hI g r₀⟩ :
        {x : PermutohedralChartVar (g.trans (complEmb hk hI)) // x ∈ Sg}) = ⟨q, hq⟩ :=
    Subtype.ext hq_eq
  have hcongr : (partialBlowupChartι ℂ (mem_filter_subI_chartVar hk hI g r₀)).opensRange =
      (partialBlowupChartι ℂ hq).opensRange :=
    congrArg (fun p : {x // x ∈ Sg} ↦ (partialBlowupChartι ℂ p.2).opensRange) hsub_eq
  have hu_mem : eLocal.inv w ∈
      (partialBlowupChartι ℂ (mem_filter_subI_chartVar hk hI g r₀)).opensRange := by
    rw [hcongr]
    exact ⟨u, hu⟩
  obtain ⟨u', hu'⟩ := hu_mem
  refine ⟨u', ?_⟩
  have hew : eLocal.hom (eLocal.inv w) = w :=
    (Scheme.Hom.comp_apply eLocal.inv eLocal.hom w).symm.trans (by
      rw [eLocal.inv_hom_id]
      rfl)
  dsimp only [centerBlowupChart]
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hu', hew, hw]

private noncomputable def blowupCoordHomeo {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1)) (r₀ : Fin ((m - k - 1) + 1)) :
    ((PermutohedralChartVar g → ℂ) × ℂ × (Fin (m - k - 1) → ℂ)) ≃ₜ
      (PermutohedralChartVar (g.trans (complEmb hk hI)) → ℂ) :=
  let eIns : (ℂ × (Fin (m - k - 1) → ℂ)) ≃ₜ (Fin ((m - k - 1) + 1) → ℂ) :=
    { toFun := fun ρw ↦ Fin.insertNth (α := fun _ ↦ ℂ) r₀ ρw.1 ρw.2
      invFun := fun v ↦ (v r₀, fun j ↦ v (r₀.succAbove j))
      left_inv := fun ρw ↦ Prod.ext (by simp) (funext fun j ↦ by simp)
      right_inv := fun v ↦ funext fun q ↦
        Fin.succAboveCases r₀ (by simp) (fun j ↦ by simp) q
      continuous_toFun := continuous_pi fun q ↦
        Fin.succAboveCases r₀
          (by
            have h : (fun ρw : ℂ × (Fin (m - k - 1) → ℂ) ↦
                Fin.insertNth (α := fun _ ↦ ℂ) r₀ ρw.1 ρw.2 r₀) = Prod.fst :=
              funext fun _ ↦ by simp
            rw [h]
            exact continuous_fst)
          (fun j ↦ by
            have h : (fun ρw : ℂ × (Fin (m - k - 1) → ℂ) ↦
                Fin.insertNth (α := fun _ ↦ ℂ) r₀ ρw.1 ρw.2 (r₀.succAbove j)) =
                  fun ρw ↦ ρw.2 j :=
              funext fun _ ↦ by simp
            rw [h]
            exact (continuous_apply j).comp continuous_snd)
          q
      continuous_invFun := (continuous_apply r₀).prodMk
        (continuous_pi fun j ↦ continuous_apply (r₀.succAbove j)) }
  ((Homeomorph.refl _).prodCongr eIns).trans (combineUVHomeo hk hI g)

private lemma blowupCoordHomeo_apply {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (g : Fin (k + 1) ↪ Fin (k + 1)) (r₀ : Fin ((m - k - 1) + 1))
    (u : PermutohedralChartVar g → ℂ) (ρ : ℂ) (w : Fin (m - k - 1) → ℂ) :
    blowupCoordHomeo hk hI g r₀ (u, ρ, w) =
      combineUV hk hI g (u, Fin.insertNth (α := fun _ ↦ ℂ) r₀ ρ w) :=
  rfl

private noncomputable def centerBlowupEmbed {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin ((m - k - 1) + 1))
    (uρw : (PermutohedralChartVar gr.1 → ℂ) × ℂ × (Fin (m - k - 1) → ℂ)) :
    (centerBlowupSheaf hk I).blowup.Analytification ℂ :=
  (centerBlowupChart hk hI gr.1 gr.2).analytificationMap
    ((mvPolyAnalytificationHomeo _).symm (blowupCoordHomeo hk hI gr.1 gr.2 uρw))

private lemma isOpenEmbedding_centerBlowupEmbed {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin ((m - k - 1) + 1)) :
    Topology.IsOpenEmbedding (centerBlowupEmbed hk hI gr) :=
  ((centerBlowupChart hk hI gr.1 gr.2).isOpenEmbedding_analytificationMap (K := ℂ)).comp
    ((mvPolyAnalytificationHomeo _).symm.isOpenEmbedding.comp
      (blowupCoordHomeo hk hI gr.1 gr.2).isOpenEmbedding)

private lemma exists_centerBlowupEmbed {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (p : (centerBlowupSheaf hk I).blowup.Analytification ℂ) :
    ∃ (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin ((m - k - 1) + 1))
      (uρw : (PermutohedralChartVar gr.1 → ℂ) × ℂ × (Fin (m - k - 1) → ℂ)),
      centerBlowupEmbed hk hI gr uρw = p := by
  obtain ⟨g, r₀, hp⟩ := exists_centerBlowupChart_mem hk hI p.toScheme
  have hmem : p ∈ Set.range ((centerBlowupChart hk hI g r₀).analytificationMap (K := ℂ)) := by
    rw [(centerBlowupChart hk hI g r₀).range_analytificationMap_of_isOpenImmersion]
    exact hp
  obtain ⟨q, rfl⟩ := hmem
  let w := mvPolyAnalytificationHomeo _ q
  refine ⟨(g, r₀), (blowupCoordHomeo hk hI g r₀).symm w, ?_⟩
  dsimp only [centerBlowupEmbed]
  rw [(blowupCoordHomeo hk hI g r₀).apply_symm_apply,
    (mvPolyAnalytificationHomeo _).symm_apply_apply]

private lemma blowupToBase_centerBlowupEmbed {m k : ℕ} (hk : k < m) {I : Finset (Fin (m + 1))}
    (hI : I.card = m - k) (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin ((m - k - 1) + 1))
    (uρw : (PermutohedralChartVar gr.1 → ℂ) × ℂ × (Fin (m - k - 1) → ℂ)) :
    opensAnalytificationHomeomorph (centerChartOpen ℂ m hk.le I)
        ((centerBlowupSheaf hk I).blowupToBase.analytificationMap
          (centerBlowupEmbed hk hI gr uρw)) =
      centerChartEmbed hk hI gr.1
        (uρw.1, uρw.2.1 • Fin.insertNth (α := fun _ ↦ ℂ) gr.2 1 uρw.2.2) := by
  rcases gr with ⟨g, r₀⟩
  rcases uρw with ⟨u, ρ, w⟩
  let _ := instIsOverCenterBlowupChart hk hI g r₀
  let Sg := Finset.univ.filter
    fun a : PermutohedralChartVar (g.trans (complEmb hk hI)) ↦ a.1 ∈ I
  let p₀ := splitChartVarEquiv hk hI g (Sum.inr r₀)
  let ψ := MvPolynomial.aeval (R := ℂ) (partialBlowupBaseSubst ℂ Sg p₀)
  let _ := specMap_algHom_isOver ψ
  apply Subtype.ext
  rw [opensAnalytificationHomeomorph_coe]
  dsimp only [centerBlowupEmbed]
  have hcomp :
      (centerChartOpen ℂ m hk.le I).ι.analytificationMap
        ((centerBlowupSheaf hk I).blowupToBase.analytificationMap
          ((centerBlowupChart hk hI g r₀).analytificationMap
            ((mvPolyAnalytificationHomeo _).symm (blowupCoordHomeo hk hI g r₀ (u, ρ, w))))) =
      (permutohedralChart ℂ m hk.le (g.trans (complEmb hk hI))).analytificationMap
        ((Spec.map (CommRingCat.ofHom ψ.toRingHom)).analytificationMap
          ((mvPolyAnalytificationHomeo _).symm (blowupCoordHomeo hk hI g r₀ (u, ρ, w)))) := by
    rw [← Scheme.Hom.analytificationMap_comp, ← Scheme.Hom.analytificationMap_comp,
      ← Scheme.Hom.analytificationMap_comp]
    refine Scheme.Analytification.ext (congrArg (_ ≫ ·) ?_)
    rw [← Category.assoc, centerBlowupChart_comp_blowupToBase, Category.assoc,
      centerChartLift_comp_ι]
  rw [hcomp, specMap_algHom_analytificationMap_symm]
  dsimp only [centerChartEmbed]
  rw [stageChartEmbed_apply]
  congr 2
  ext b
  obtain ⟨s, rfl⟩ := (splitChartVarEquiv hk hI g).surjective b
  rcases s with a | q
  · have ha_not : splitChartVarEquiv hk hI g (Sum.inl a) ∉ Sg := fun h ↦
      complEmb_mem_compl hk hI a.1 (Finset.mem_filter.mp h).2
    have ha_ne : splitChartVarEquiv hk hI g (Sum.inl a) ≠ p₀ := fun h ↦
      ha_not (h ▸ mem_filter_subI_chartVar hk hI g r₀)
    simp only [ψ, MvPolynomial.aeval_X, partialBlowupBaseSubst_apply, ha_ne, ha_not, ↓reduceIte,
      blowupCoordHomeo_apply, combineUV_inl]
  · refine Fin.succAboveCases r₀ ?_ (fun j ↦ ?_) q
    · change MvPolynomial.aeval _ (ψ (MvPolynomial.X p₀)) =
        combineUV hk hI g (u, ρ • Fin.insertNth (α := fun _ ↦ ℂ) r₀ 1 w) p₀
      simp only [ψ, MvPolynomial.aeval_X, partialBlowupBaseSubst_apply, ↓reduceIte,
        blowupCoordHomeo_apply, p₀, combineUV_inr, Pi.smul_apply, smul_eq_mul,
        Fin.insertNth_apply_same, mul_one]
    · have hj_mem : splitChartVarEquiv hk hI g (Sum.inr (r₀.succAbove j)) ∈ Sg :=
        mem_filter_subI_chartVar hk hI g (r₀.succAbove j)
      have hj_ne : splitChartVarEquiv hk hI g (Sum.inr (r₀.succAbove j)) ≠ p₀ := fun h ↦
        (r₀.succAbove_ne j) (Sum.inr.inj ((splitChartVarEquiv hk hI g).injective h))
      simp only [ψ, MvPolynomial.aeval_X, partialBlowupBaseSubst_apply, hj_ne, hj_mem, ↓reduceIte,
        map_mul, blowupCoordHomeo_apply, p₀, combineUV_inr, Pi.smul_apply, smul_eq_mul,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private lemma centerBlowupEmbed_eq_iff_on_torus {m k : ℕ} (hk : k < m)
    {I : Finset (Fin (m + 1))} (hI : I.card = m - k)
    {gr₁ gr₂ : (Fin (k + 1) ↪ Fin (k + 1)) × Fin ((m - k - 1) + 1)}
    {uρw₁ : (PermutohedralChartVar gr₁.1 → ℂ) × ℂ × (Fin (m - k - 1) → ℂ)}
    {uρw₂ : (PermutohedralChartVar gr₂.1 → ℂ) × ℂ × (Fin (m - k - 1) → ℂ)}
    (hu₁ : uρw₁.1 ∈ affineTorus _) (hρ₁ : uρw₁.2.1 ≠ 0) (hw₁ : uρw₁.2.2 ∈ affineTorus _) :
    centerBlowupEmbed hk hI gr₁ uρw₁ = centerBlowupEmbed hk hI gr₂ uρw₂ ↔
      ∃ c : ℂ, c ≠ 0 ∧
        chartHomogCoords gr₁.1 uρw₁.1 = c • chartHomogCoords gr₂.1 uρw₂.1 ∧
        (torusMonomial gr₁.1 uρw₁.1 * uρw₁.2.1) •
            Fin.insertNth (α := fun _ ↦ ℂ) gr₁.2 1 uρw₁.2.2 =
          (c * torusMonomial gr₂.1 uρw₂.1 * uρw₂.2.1) •
            Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 uρw₂.2.2 := by
  let J := centerBlowupSheaf hk I
  let wVec₁ : Fin ((m - k - 1) + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) gr₁.2 1 uρw₁.2.2
  let wVec₂ : Fin ((m - k - 1) + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 uρw₂.2.2
  let v₁ := uρw₁.2.1 • wVec₁
  let v₂ := uρw₂.2.1 • wVec₂
  have hv₁ : v₁ ∈ affineTorus _ := fun q ↦
    Fin.succAboveCases gr₁.2 (by simp [v₁, wVec₁, hρ₁]) (fun j ↦ by simp [v₁, wVec₁, hρ₁, hw₁ j]) q
  have hcompl_supp :
      J.blowupToBase (centerBlowupEmbed hk hI gr₁ uρw₁).toScheme ∈ J.support.compl := by
    intro hmemJ
    have hmem_base :
        ((centerChartOpen ℂ m hk.le I).ι.analytificationMap
          (J.blowupToBase.analytificationMap (centerBlowupEmbed hk hI gr₁ uρw₁))).toScheme ∈
          ((permutohedralStage ℂ m k).subspaceSheaf I).support := by
      rw [Scheme.Analytification.toScheme_analytificationMap,
        Scheme.Analytification.toScheme_analytificationMap]
      dsimp only [J, centerBlowupSheaf] at hmemJ
      rwa [Scheme.IdealSheafData.support_comap] at hmemJ
    have hcoe := congrArg Subtype.val (blowupToBase_centerBlowupEmbed hk hI gr₁ uρw₁)
    rw [opensAnalytificationHomeomorph_coe] at hcoe
    rw [hcoe] at hmem_base
    change ((permutohedralChart ℂ m hk.le (gr₁.1.trans (complEmb hk hI))).analytificationMap
        ((mvPolyAnalytificationHomeo _).symm (combineUV hk hI gr₁.1 (uρw₁.1, v₁)))).toScheme ∈
      _ at hmem_base
    rw [Scheme.Analytification.toScheme_analytificationMap] at hmem_base
    have hpre : ((mvPolyAnalytificationHomeo _).symm
        (combineUV hk hI gr₁.1 (uρw₁.1, v₁))).toScheme ∈
        (((permutohedralStage ℂ m k).subspaceSheaf I).comap
          (permutohedralChart ℂ m hk.le (gr₁.1.trans (complEmb hk hI)))).support :=
      (Scheme.IdealSheafData.support_comap _ _).symm ▸ hmem_base
    rw [comap_subspaceSheaf_permutohedralChart,
      ite_eq_left (disjoint_trans_complEmb hk hI gr₁.1)] at hpre
    exact notMem_support_partialCoordIdealSheaf
      (mem_filter_subI_chartVar hk hI gr₁.1 gr₁.2)
      (by
        rw [combineUV_inr]
        exact hv₁ gr₁.2) hpre
  have hinj_iff :
      centerBlowupEmbed hk hI gr₁ uρw₁ = centerBlowupEmbed hk hI gr₂ uρw₂ ↔
        centerChartEmbed hk hI gr₁.1 (uρw₁.1, v₁) = centerChartEmbed hk hI gr₂.1 (uρw₂.1, v₂) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congrArg (opensAnalytificationHomeomorph (centerChartOpen ℂ m hk.le I) ∘
        J.blowupToBase.analytificationMap) h
      simpa only [J, Function.comp_apply, blowupToBase_centerBlowupEmbed, v₁, v₂, wVec₁, wVec₂]
        using h1
    · have h1 : opensAnalytificationHomeomorph (centerChartOpen ℂ m hk.le I)
          (J.blowupToBase.analytificationMap (centerBlowupEmbed hk hI gr₁ uρw₁)) =
        opensAnalytificationHomeomorph (centerChartOpen ℂ m hk.le I)
          (J.blowupToBase.analytificationMap (centerBlowupEmbed hk hI gr₂ uρw₂)) := by
        simpa only [J, blowupToBase_centerBlowupEmbed, v₁, v₂, wVec₁, wVec₂] using h
      exact analytificationMap_injective_of_isIso_restrict J.blowupToBase J.support.compl
        J.isIso_blowupToBase_restrict_compl_support hcompl_supp
        ((opensAnalytificationHomeomorph _).injective h1)
  rw [hinj_iff, Subtype.ext_iff]
  change stageChartEmbed hk.le _ (combineUV hk hI gr₁.1 (uρw₁.1, v₁)) =
      stageChartEmbed hk.le _ (combineUV hk hI gr₂.1 (uρw₂.1, v₂)) ↔ _
  rw [stageChartEmbed_eq_iff_of_homog_ne_zero hk.le
    (chartHomogCoords_combineUV_ne_zero hk hI gr₁.1 hu₁ hv₁)]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦
    ⟨fun hrel ↦ ⟨funext fun b ↦ ?_, funext fun q ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ homogCoords_eq_of_compl_and_subI hk hI (fun b ↦ ?_) fun q ↦ ?_⟩
  · simpa only [Pi.smul_apply, chartHomogCoords_combineUV_compl] using
      congrFun hrel (complEmb hk hI b)
  · have hq := congrFun hrel (subIEmb hk hI q)
    change (torusMonomial gr₁.1 uρw₁.1 * uρw₁.2.1) * wVec₁ q =
      (c * torusMonomial gr₂.1 uρw₂.1 * uρw₂.2.1) * wVec₂ q
    simp only [Pi.smul_apply, smul_eq_mul, chartHomogCoords_combineUV_subI, v₁, v₂] at hq
    calc (torusMonomial gr₁.1 uρw₁.1 * uρw₁.2.1) * wVec₁ q
      _ = torusMonomial gr₁.1 uρw₁.1 * (uρw₁.2.1 * wVec₁ q) := by ring
      _ = c * (torusMonomial gr₂.1 uρw₂.1 * (uρw₂.2.1 * wVec₂ q)) := hq
      _ = (c * torusMonomial gr₂.1 uρw₂.1 * uρw₂.2.1) * wVec₂ q := by ring
  · simpa only [Pi.smul_apply, chartHomogCoords_combineUV_compl] using congrFun h1 b
  · have hq := congrFun h2 q
    change (torusMonomial gr₁.1 uρw₁.1 * uρw₁.2.1) * wVec₁ q =
      (c * torusMonomial gr₂.1 uρw₂.1 * uρw₂.2.1) * wVec₂ q at hq
    simp only [Pi.smul_apply, smul_eq_mul, chartHomogCoords_combineUV_subI, v₁, v₂]
    calc torusMonomial gr₁.1 uρw₁.1 * (uρw₁.2.1 * wVec₁ q)
      _ = (torusMonomial gr₁.1 uρw₁.1 * uρw₁.2.1) * wVec₁ q := by ring
      _ = (c * torusMonomial gr₂.1 uρw₂.1 * uρw₂.2.1) * wVec₂ q := hq
      _ = c * (torusMonomial gr₂.1 uρw₂.1 * (uρw₂.2.1 * wVec₂ q)) := by ring

private noncomputable def centerBlowupRawHomotopyEquiv {m k : ℕ} (hk : k < m)
    {I : Finset (Fin (m + 1))} (hI : I.card = m - k) :
    { eW' : ContinuousMap.HomotopyEquiv ((centerBlowupSheaf hk I).blowup.Analytification ℂ)
        ((((permutohedralStage ℂ k k).scheme).Analytification ℂ) ×
          TauCeti.ComplexProjectiveSpace (m - k - 1)) //
      ∀ z : (centerBlowupSheaf hk I).blowup.Analytification ℂ,
        (eW'.toFun z).1 =
          centerChartOpenHomotopyEquiv hk hI
            (opensAnalytificationHomeomorph (centerChartOpen ℂ m hk.le I)
              ((centerBlowupSheaf hk I).blowupToBase.analytificationMap z)) } := by
  let d := m - k - 1
  let Z := ((permutohedralStage ℂ k k).scheme).Analytification ℂ
  let P := (projectiveSpace ℂ d).Analytification ℂ
  let W' := (centerBlowupSheaf hk I).blowup.Analytification ℂ
  let _ : T2Space Z := t2Space_permutohedralStage_analytification k k
  let _ : T2Space W' := by
    have hsepW : IsSeparated ((centerChartOpen ℂ m hk.le I).toScheme ↘ Spec (.of ℂ)) :=
      MorphismProperty.comp_mem @IsSeparated (centerChartOpen ℂ m hk.le I).ι _
        inferInstance (isSeparated_permutohedralStage_over m k)
    exact t2Space_blowup_analytification hsepW (centerBlowupSheaf hk I)
  let TW' (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin (d + 1)) :
      Set ((PermutohedralChartVar gr.1 → ℂ) × ℂ × (Fin d → ℂ)) :=
    affineTorus (PermutohedralChartVar gr.1) ×ˢ (({0}ᶜ : Set ℂ) ×ˢ affineTorus (Fin d))
  have hTW'_open (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin (d + 1)) : IsOpen (TW' gr) :=
    (isOpen_affineTorus _).prod (isOpen_compl_singleton.prod (isOpen_affineTorus _))
  have hTW'_dense (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin (d + 1)) : Dense (TW' gr) :=
    (dense_affineTorus _).prod (dense_compl_zero_complex.prod (dense_affineTorus _))
  let locQ (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin (d + 1))
      (uρw : (PermutohedralChartVar gr.1 → ℂ) × ℂ × (Fin d → ℂ)) : Z × P :=
    (stageChartEmbed le_rfl gr.1 uρw.1, projChartEmbed d gr.2 uρw.2.2)
  have hlocQ (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin (d + 1)) : Continuous (locQ gr) :=
    ((isOpenEmbedding_stageChartEmbed le_rfl gr.1).continuous.comp continuous_fst).prodMk
      ((isOpenEmbedding_projChartEmbed d gr.2).continuous.comp
        (continuous_snd.comp continuous_snd))
  have hoverlap_Q : ∀ {gr₁ gr₂ uρw₁ uρw₂},
      centerBlowupEmbed hk hI gr₁ uρw₁ = centerBlowupEmbed hk hI gr₂ uρw₂ →
        locQ gr₁ uρw₁ = locQ gr₂ uρw₂ :=
    overlap_of_dense_open_overlap (isOpenEmbedding_centerBlowupEmbed hk hI)
      hTW'_open hTW'_dense hlocQ
      fun {gr₁ gr₂ uρw₁ uρw₂} h₁ h₂ heq ↦ by
        obtain ⟨c, hc0, hZ_rel, hP_rel⟩ := (centerBlowupEmbed_eq_iff_on_torus hk hI
          h₁.1 h₁.2.1 h₁.2.2).mp heq
        refine Prod.ext ?_ ?_
        · exact (stageChartEmbed_eq_iff_of_homog_ne_zero le_rfl
            (chartHomogCoords_ne_zero_of_affineTorus gr₁.1 h₁.1)).mpr ⟨c, hc0, hZ_rel⟩
        · let a₁ := torusMonomial gr₁.1 uρw₁.1 * uρw₁.2.1
          let a₂ := c * torusMonomial gr₂.1 uρw₂.1 * uρw₂.2.1
          have ha₁ : a₁ ≠ 0 := mul_ne_zero (torusMonomial_ne_zero gr₁.1 h₁.1) h₁.2.1
          have ha₂ : a₂ ≠ 0 := mul_ne_zero (mul_ne_zero hc0 (torusMonomial_ne_zero gr₂.1 h₂.1))
            h₂.2.1
          refine projStandardChart_analytificationMap_eq_iff.mpr
            ⟨a₂ / a₁, div_ne_zero ha₂ ha₁, funext fun q ↦ ?_⟩
          have hq := congrFun hP_rel q
          change a₁ * Fin.insertNth (α := fun _ ↦ ℂ) gr₁.2 1 uρw₁.2.2 q =
            a₂ * Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 uρw₂.2.2 q at hq
          simp only [Pi.smul_apply, smul_eq_mul]
          apply mul_left_cancel₀ ha₁
          calc a₁ * Fin.insertNth (α := fun _ ↦ ℂ) gr₁.2 1 uρw₁.2.2 q
            _ = a₂ * Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 uρw₂.2.2 q := hq
            _ = (a₁ * (a₂ / a₁)) * Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 uρw₂.2.2 q := by
              rw [mul_div_cancel₀ a₂ ha₁]
            _ = a₁ * (a₂ / a₁ * Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 uρw₂.2.2 q) := by ring
  let qMap : C(W', Z × P) :=
    glueOpenEmbeddings (centerBlowupEmbed hk hI) (isOpenEmbedding_centerBlowupEmbed hk hI)
      (exists_centerBlowupEmbed hk hI) locQ hlocQ hoverlap_Q
  let eZP (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin (d + 1)) :
      (PermutohedralChartVar gr.1 → ℂ) × (Fin d → ℂ) → Z × P :=
    Prod.map (stageChartEmbed le_rfl gr.1) (projChartEmbed d gr.2)
  have heZP (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin (d + 1)) :
      Topology.IsOpenEmbedding (eZP gr) :=
    (isOpenEmbedding_stageChartEmbed le_rfl gr.1).prodMap (isOpenEmbedding_projChartEmbed d gr.2)
  have hcoverZP (zp : Z × P) : ∃ gr uw, eZP gr uw = zp := by
    obtain ⟨g, u, hu⟩ := exists_stageChartEmbed le_rfl zp.1
    obtain ⟨r₀, w, hw⟩ := exists_projChartEmbed d zp.2
    exact ⟨(g, r₀), (u, w), Prod.ext hu hw⟩
  let locSec (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin (d + 1))
      (uw : (PermutohedralChartVar gr.1 → ℂ) × (Fin d → ℂ)) : W' :=
    centerBlowupEmbed hk hI gr (uw.1, 0, uw.2)
  have hlocSec (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin (d + 1)) : Continuous (locSec gr) :=
    (isOpenEmbedding_centerBlowupEmbed hk hI gr).continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hoverlap_Sec : ∀ {gr₁ gr₂ uw₁ uw₂},
      eZP gr₁ uw₁ = eZP gr₂ uw₂ → locSec gr₁ uw₁ = locSec gr₂ uw₂ :=
    overlap_of_dense_open_overlap heZP
      (fun _ ↦ (isOpen_affineTorus _).prod (isOpen_affineTorus _))
      (fun _ ↦ (dense_affineTorus _).prod (dense_affineTorus _)) hlocSec
      fun {gr₁ gr₂ uw₁ uw₂} h₁ h₂ heq ↦ by
        obtain ⟨c, hc0, hZ_rel⟩ := (stageChartEmbed_eq_iff_of_homog_ne_zero le_rfl
          (chartHomogCoords_ne_zero_of_affineTorus gr₁.1 h₁.1)).mp (congrArg Prod.fst heq)
        obtain ⟨cw, _, hP_rel⟩ :=
          projStandardChart_analytificationMap_eq_iff.mp (congrArg Prod.snd heq)
        let μ₁ := torusMonomial gr₁.1 uw₁.1
        let μ₂ := torusMonomial gr₂.1 uw₂.1
        have hμ₂ : μ₂ ≠ 0 := torusMonomial_ne_zero gr₂.1 h₂.1
        let α : ℂ := μ₁ * cw / (c * μ₂)
        let f₁ : ℂ → W' := fun t ↦ centerBlowupEmbed hk hI gr₁ (uw₁.1, t, uw₁.2)
        let f₂ : ℂ → W' := fun t ↦ centerBlowupEmbed hk hI gr₂ (uw₂.1, t * α, uw₂.2)
        have hf₁_cont : Continuous f₁ :=
          (isOpenEmbedding_centerBlowupEmbed hk hI gr₁).continuous.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        have hf₂_cont : Continuous f₂ :=
          (isOpenEmbedding_centerBlowupEmbed hk hI gr₂).continuous.comp
            (continuous_const.prodMk
              ((continuous_id.mul continuous_const).prodMk continuous_const))
        have hseq_eq (n : ℕ) : f₁ (invNatSeq n) = f₂ (invNatSeq n) :=
          (centerBlowupEmbed_eq_iff_on_torus hk hI
            (uρw₁ := (uw₁.1, invNatSeq n, uw₁.2))
            (uρw₂ := (uw₂.1, invNatSeq n * α, uw₂.2))
            h₁.1 (invNatSeq_ne_zero n) h₁.2).mpr ⟨c, hc0, hZ_rel, funext fun q ↦ by
              have hq := congrFun hP_rel q
              simp only [Pi.smul_apply, smul_eq_mul] at hq ⊢
              rw [hq]
              change μ₁ * invNatSeq n * (cw * Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 uw₂.2 q) =
                c * μ₂ * (invNatSeq n * (μ₁ * cw / (c * μ₂))) *
                  Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 uw₂.2 q
              have hcancel : (c * μ₂) * (μ₁ * cw / (c * μ₂)) = μ₁ * cw :=
                mul_div_cancel₀ (μ₁ * cw) (mul_ne_zero hc0 hμ₂)
              calc μ₁ * invNatSeq n * (cw * Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 uw₂.2 q)
                _ = (μ₁ * cw) * invNatSeq n * Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 uw₂.2 q := by
                  ring
                _ = ((c * μ₂) * (μ₁ * cw / (c * μ₂))) * invNatSeq n *
                    Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 uw₂.2 q := by rw [hcancel]
                _ = c * μ₂ * (invNatSeq n * (μ₁ * cw / (c * μ₂))) *
                    Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 uw₂.2 q := by ring⟩
        have ht₁ : Filter.Tendsto (f₁ ∘ invNatSeq) Filter.atTop (𝓝 (f₁ 0)) :=
          hf₁_cont.continuousAt.tendsto.comp tendsto_invNatSeq
        have ht₂ : Filter.Tendsto (f₂ ∘ invNatSeq) Filter.atTop (𝓝 (f₂ 0)) :=
          hf₂_cont.continuousAt.tendsto.comp tendsto_invNatSeq
        have hf0 : f₁ 0 = f₂ 0 := tendsto_nhds_unique ht₁
          (by simpa [Function.comp_def, hseq_eq] using ht₂)
        simpa [f₁, f₂, locSec] using hf0
  let secMap : C(Z × P, W') :=
    glueOpenEmbeddings eZP heZP hcoverZP locSec hlocSec hoverlap_Sec
  let eHW' (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin (d + 1)) :
      unitInterval × ((PermutohedralChartVar gr.1 → ℂ) × ℂ × (Fin d → ℂ)) → unitInterval × W' :=
    Prod.map id (centerBlowupEmbed hk hI gr)
  have heHW' (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin (d + 1)) :
      Topology.IsOpenEmbedding (eHW' gr) :=
    (Homeomorph.refl unitInterval).isOpenEmbedding.prodMap
      (isOpenEmbedding_centerBlowupEmbed hk hI gr)
  have hcoverHW' (tp : unitInterval × W') : ∃ gr tuρw, eHW' gr tuρw = tp := by
    obtain ⟨gr, uρw, huρw⟩ := exists_centerBlowupEmbed hk hI tp.2
    exact ⟨gr, (tp.1, uρw), Prod.ext rfl huρw⟩
  let locHW' (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin (d + 1))
      (tuρw : unitInterval × ((PermutohedralChartVar gr.1 → ℂ) × ℂ × (Fin d → ℂ))) : W' :=
    centerBlowupEmbed hk hI gr (tuρw.2.1, ((tuρw.1 : ℝ) : ℂ) * tuρw.2.2.1, tuρw.2.2.2)
  have hlocHW' (gr : (Fin (k + 1) ↪ Fin (k + 1)) × Fin (d + 1)) : Continuous (locHW' gr) :=
    (isOpenEmbedding_centerBlowupEmbed hk hI gr).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        (((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hoverlap_HW' : ∀ {gr₁ gr₂ tuρw₁ tuρw₂},
      eHW' gr₁ tuρw₁ = eHW' gr₂ tuρw₂ → locHW' gr₁ tuρw₁ = locHW' gr₂ tuρw₂ :=
    overlap_of_dense_open_overlap heHW'
      (fun gr ↦ isOpen_unitInterval_ne_zero.prod (hTW'_open gr))
      (fun gr ↦ dense_unitInterval_ne_zero.prod (hTW'_dense gr)) hlocHW'
      fun {gr₁ gr₂ tuρw₁ tuρw₂} h₁ _ heq ↦ by
        have ht_eq : tuρw₁.1 = tuρw₂.1 := congrArg Prod.fst heq
        have hτ : ((tuρw₁.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁.1
        obtain ⟨c, hc0, hZ_rel, hP_rel⟩ := (centerBlowupEmbed_eq_iff_on_torus hk hI
          h₁.2.1 h₁.2.2.1 h₁.2.2.2).mp (congrArg Prod.snd heq)
        refine (centerBlowupEmbed_eq_iff_on_torus hk hI
          (uρw₁ := (tuρw₁.2.1, ((tuρw₁.1 : ℝ) : ℂ) * tuρw₁.2.2.1, tuρw₁.2.2.2))
          (uρw₂ := (tuρw₂.2.1, ((tuρw₂.1 : ℝ) : ℂ) * tuρw₂.2.2.1, tuρw₂.2.2.2))
          h₁.2.1 (mul_ne_zero hτ h₁.2.2.1) h₁.2.2.2).mpr ⟨c, hc0, hZ_rel, ?_⟩
        rw [← ht_eq]
        ext q
        have hq := congrFun hP_rel q
        simp only [Pi.smul_apply, smul_eq_mul] at hq ⊢
        calc torusMonomial gr₁.1 tuρw₁.2.1 * (((tuρw₁.1 : ℝ) : ℂ) * tuρw₁.2.2.1) *
              Fin.insertNth (α := fun _ ↦ ℂ) gr₁.2 1 tuρw₁.2.2.2 q
          _ = ((tuρw₁.1 : ℝ) : ℂ) *
              (torusMonomial gr₁.1 tuρw₁.2.1 * tuρw₁.2.2.1 *
                Fin.insertNth (α := fun _ ↦ ℂ) gr₁.2 1 tuρw₁.2.2.2 q) := by ring
          _ = ((tuρw₁.1 : ℝ) : ℂ) *
              (c * torusMonomial gr₂.1 tuρw₂.2.1 * tuρw₂.2.2.1 *
                Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 tuρw₂.2.2.2 q) := by rw [hq]
          _ = c * torusMonomial gr₂.1 tuρw₂.2.1 * (((tuρw₁.1 : ℝ) : ℂ) * tuρw₂.2.2.1) *
              Fin.insertNth (α := fun _ ↦ ℂ) gr₂.2 1 tuρw₂.2.2.2 q := by ring
  let HW'Map : C(unitInterval × W', W') :=
    glueOpenEmbeddings eHW' heHW' hcoverHW' locHW' hlocHW' hoverlap_HW'
  let eRaw : ContinuousMap.HomotopyEquiv W' (Z × P) :=
    { toFun := qMap
      invFun := secMap
      left_inv := ⟨{
        toContinuousMap := HW'Map
        map_zero_left := fun z ↦ by
          obtain ⟨gr, uρw, rfl⟩ := exists_centerBlowupEmbed hk hI z
          change HW'Map (eHW' gr (0, uρw)) = secMap (qMap (centerBlowupEmbed hk hI gr uρw))
          rw [glueOpenEmbeddings_apply, glueOpenEmbeddings_apply]
          change _ = secMap (eZP gr (uρw.1, uρw.2.2))
          rw [glueOpenEmbeddings_apply]
          simp [locHW', locSec]
        map_one_left := fun z ↦ by
          obtain ⟨gr, uρw, rfl⟩ := exists_centerBlowupEmbed hk hI z
          change HW'Map (eHW' gr (1, uρw)) = centerBlowupEmbed hk hI gr uρw
          rw [glueOpenEmbeddings_apply]
          simp [locHW'] }⟩
      right_inv := ⟨{
        toContinuousMap := ContinuousMap.snd
        map_zero_left := fun zp ↦ by
          obtain ⟨gr, uw, rfl⟩ := hcoverZP zp
          change eZP gr uw = qMap (secMap (eZP gr uw))
          rw [glueOpenEmbeddings_apply, glueOpenEmbeddings_apply]
          rfl
        map_one_left := fun _ ↦ rfl }⟩ }
  let eProd := ((Homeomorph.refl Z).prodCongr
    (complexProjectiveSpaceAnalytificationHomeomorph d)).toHomotopyEquiv
  refine ⟨eRaw.trans eProd, fun z ↦ ?_⟩
  obtain ⟨gr, uρw, rfl⟩ := exists_centerBlowupEmbed hk hI z
  rw [blowupToBase_centerBlowupEmbed]
  change (qMap (centerBlowupEmbed hk hI gr uρw)).1 =
    centerChartOpenHomotopyEquiv hk hI (centerChartEmbed hk hI gr.1 _)
  rw [glueOpenEmbeddings_apply]
  dsimp only [centerChartOpenHomotopyEquiv]
  rw [glueOpenEmbeddings_apply]

private lemma isOver_isoBlowup_centerBlowupSheaf {m k : ℕ} (hk : k < m)
    (I : Finset (Fin (m + 1))) {B : Scheme.{0}} [B.Over (Spec (.of ℂ))]
    (π : B ⟶ (centerChartOpen ℂ m hk.le I).toScheme)
    [π.IsOver (Spec (.of ℂ))] [IsBlowupAlong (centerBlowupSheaf hk I) π] :
    ((IsBlowupAlong.isoBlowup (centerBlowupSheaf hk I) π).hom).IsOver (Spec (.of ℂ)) where
  comp_over := by
    change (IsBlowupAlong.isoBlowup (centerBlowupSheaf hk I) π).hom ≫
        ((centerBlowupSheaf hk I).blowupToBase ≫
          ((centerChartOpen ℂ m hk.le I).toScheme ↘ Spec (.of ℂ))) =
      B ↘ Spec (.of ℂ)
    rw [← Category.assoc, IsBlowupAlong.isoBlowup_hom_blowupToBase,
      HomIsOver.comp_over (f := π) (S := Spec (.of ℂ))]

/-- **Trivial complex projective bundle homotopy equivalence for blowups of `centerChartOpen`**
(`\label{thm:wond-center-neighborhood-homotopy}`(ii)): any `ℂ`-scheme `B` equipped with a blowup
morphism `π : B ⟶ (centerChartOpen ℂ m hk.le I).toScheme` along `centerBlowupSheaf hk I` (`k < m`,
`I.card = m - k`) has complex analytification homotopy equivalent to
`(((permutohedralStage ℂ k k).scheme).Analytification ℂ) ×`
`TauCeti.ComplexProjectiveSpace (m - k - 1)`. -/
@[no_expose]
noncomputable def centerBlowupHomotopyEquiv {m k : ℕ} (hk : k < m)
    {I : Finset (Fin (m + 1))} (hI : I.card = m - k)
    {B : Scheme.{0}} [B.Over (Spec (.of ℂ))]
    (π : B ⟶ (centerChartOpen ℂ m hk.le I).toScheme)
    [π.IsOver (Spec (.of ℂ))] [IsBlowupAlong (centerBlowupSheaf hk I) π] :
    ContinuousMap.HomotopyEquiv
      (B.Analytification ℂ)
      ((((permutohedralStage ℂ k k).scheme).Analytification ℂ) ×
        TauCeti.ComplexProjectiveSpace (m - k - 1)) :=
  let _ := isOver_isoBlowup_centerBlowupSheaf hk I π
  (Scheme.Iso.analytificationHomeomorph
    (IsBlowupAlong.isoBlowup (centerBlowupSheaf hk I) π)).toHomotopyEquiv.trans
    (centerBlowupRawHomotopyEquiv hk hI).1

/-- Compatibility of `centerBlowupHomotopyEquiv` with `centerChartOpenHomotopyEquiv` under `π`
(`\label{thm:wond-center-neighborhood-homotopy}`(ii)). -/
theorem centerBlowupHomotopyEquiv_fst {m k : ℕ} (hk : k < m)
    {I : Finset (Fin (m + 1))} (hI : I.card = m - k)
    {B : Scheme.{0}} [B.Over (Spec (.of ℂ))]
    (π : B ⟶ (centerChartOpen ℂ m hk.le I).toScheme)
    [π.IsOver (Spec (.of ℂ))] [IsBlowupAlong (centerBlowupSheaf hk I) π]
    (z : B.Analytification ℂ) :
    (centerBlowupHomotopyEquiv hk hI π z).1 =
      centerChartOpenHomotopyEquiv hk hI
        ⟨(centerChartOpen ℂ m hk.le I).ι.analytificationMap (π.analytificationMap z), by
          rw [Scheme.Analytification.toScheme_analytificationMap]
          exact (π.analytificationMap z).toScheme.2⟩ := by
  let _ := isOver_isoBlowup_centerBlowupSheaf hk I π
  let e := IsBlowupAlong.isoBlowup (centerBlowupSheaf hk I) π
  change ((centerBlowupRawHomotopyEquiv hk hI).1 (e.hom.analytificationMap z)).1 = _
  rw [(centerBlowupRawHomotopyEquiv hk hI).2 (e.hom.analytificationMap z)]
  congr 1
  apply Subtype.ext
  rw [opensAnalytificationHomeomorph_coe]
  congr 1
  rw [← Scheme.Hom.analytificationMap_comp]
  exact Scheme.Analytification.ext
    (congrArg (z.hom ≫ ·) (IsBlowupAlong.isoBlowup_hom_blowupToBase (centerBlowupSheaf hk I) π))

end CenterNeighborhoodHomotopy

/-- Definitional unfolding of `centerBlowupSheaf hk I`
(`\label{thm:wond-center-neighborhood-homotopy}`). -/
@[scoped simp]
theorem centerBlowupSheaf_def {m k : ℕ} (hk : k < m) (I : Finset (Fin (m + 1))) :
    centerBlowupSheaf hk I =
      ((permutohedralStage ℂ m k).subspaceSheaf I).comap (centerChartOpen ℂ m hk.le I).ι :=
  rfl

end AlgebraicGeometry

end
