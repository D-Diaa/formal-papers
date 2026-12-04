module

public import PaperLib.Topology.Circle.MapDegree
public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.PantsGraph
public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.Topology.Homotopy.AmbientIsotopyConj

import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone

/-!
# Bigon-Push Isotopies, Jordan Winding Number, and Local-Homeomorphism Injectivity

Shared (under standard Lean axioms) topological tools for curve taming and bigon elimination on
surfaces:

- `TopologicalSpace.extendAmbientIsotopy`: extends an ambient isotopy of a
  closed subset `K ⊆ X` fixing `frontier K` pointwise to an ambient isotopy of `X` fixing `Kᶜ`.
- `TopologicalSpace.pushAmbientIsotopy`: pushes an ambient isotopy of `ℂ`
  supported inside a compact `K ⊆ ℂ` along an open embedding `e : ℂ → X`.
- `TopologicalSpace.exists_ambientIsotopy_complex_semicircle`: explicit piecewise-linear ambient
  isotopy of `ℂ` supported inside `closedBall (0 : ℂ) r` (`1 < r`), fixing
  `(ball 0 r)ᶜ ∪ {-1, 1}` pointwise and carrying the upper unit semicircle onto the lower one.
- `TopologicalSpace.exists_ambientIsotopy_complex_bigon_push`: given a Jordan curve `α ∪ β` in
  open `U ⊆ ℂ` with `filledHull (α ∪ β) ⊆ U` and `α ∩ β = {p, q}` (`p ≠ q`), builds an
  ambient isotopy of `ℂ` supported inside compact `K ⊆ U` fixing `Kᶜ ∪ {p, q}` pointwise and
  carrying `α` onto `β`.
- `TopologicalSpace.circleDegree_eq_one_or_neg_one_of_isJordanCurve_zero_mem_inside`: every Jordan
  curve `C ⊆ ℂ \ {0}` enclosing `0` has radial winding degree `±1` around `0`.
- `TopologicalSpace.exists_open_nhd_injOn_of_isLocalHomeomorph_injOn_compact`: a local
  homeomorphism into a `T2Space` that is injective on a compact subset of a `T2Space` is injective
  on an open neighborhood of that compact subset.
-/

@[expose] public section

noncomputable section

open Complex Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### Section 1: Extending Ambient Isotopies Supported on Closed Sets -/

section ExtendIsotopy

/-- Extend an ambient isotopy `Φ` of a closed subset `K ⊆ X` that fixes `frontier K` pointwise
for all `t ∈ I` by the identity outside `K`. -/
def extendAmbientIsotopy {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsClosed K) (Φ : AmbientIsotopy K)
    (hfix : ∀ (t : I) (x : K), (x : X) ∈ frontier K → (Φ.toContinuousMap (t, x) : X) = x) :
    AmbientIsotopy X := by
  classical
  let f : I × X → X := fun p ↦
    if h : p.2 ∈ K then (Φ.toContinuousMap (p.1, ⟨p.2, h⟩) : X) else p.2
  let g : I × X → X := fun p ↦
    if h : p.2 ∈ K then ((Φ.symm).toContinuousMap (p.1, ⟨p.2, h⟩) : X) else p.2
  have hcont_aux : ∀ (Ψ : AmbientIsotopy K),
      (∀ (t : I) (x : K), (x : X) ∈ frontier K → (Ψ.toContinuousMap (t, x) : X) = x) →
      Continuous (fun p : I × X ↦
        if h : p.2 ∈ K then (Ψ.toContinuousMap (p.1, ⟨p.2, h⟩) : X) else p.2) := by
    intro Ψ hΨ
    let F : I × X → X := fun p ↦
      if h : p.2 ∈ K then (Ψ.toContinuousMap (p.1, ⟨p.2, h⟩) : X) else p.2
    let A : Set (I × X) := (Set.univ : Set I) ×ˢ K
    let B : Set (I × X) := (Set.univ : Set I) ×ˢ closure Kᶜ
    have hA : IsClosed A := isClosed_univ.prod hK
    have hB : IsClosed B := isClosed_univ.prod isClosed_closure
    have hAB : A ∪ B = Set.univ := by
      ext ⟨t, x⟩
      simp only [A, B, mem_union, mem_prod, mem_univ, true_and, iff_true]
      by_cases hx : x ∈ K
      · exact Or.inl hx
      · exact Or.inr (subset_closure hx)
    have hFA : ContinuousOn F A := by
      let eA : A → I × K := fun p ↦ (p.1.1, ⟨p.1.2, p.2.2⟩)
      have heA : Continuous eA :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.2)
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : A.domRestrict F = fun p : A ↦ (Ψ.toContinuousMap (eA p) : X) := by
        ext ⟨⟨t, x⟩, _, hx⟩
        change (if h : x ∈ K then (Ψ.toContinuousMap (t, ⟨x, h⟩) : X) else x) = _
        simp only [hx, ↓reduceDIte, eA]
      rw [hEq]
      exact continuous_subtype_val.comp (Ψ.toContinuousMap.continuous.comp heA)
    have hFB : ContinuousOn F B := by
      have hEq : Set.EqOn F Prod.snd B := by
        rintro ⟨t, x⟩ ⟨_, hx⟩
        dsimp only [F]
        by_cases hxK : x ∈ K
        · simp only [hxK, ↓reduceDIte]
          have hfr : x ∈ frontier K := by
            rw [frontier_eq_closure_inter_closure, hK.closure_eq]
            exact ⟨hxK, hx⟩
          exact hΨ t ⟨x, hxK⟩ hfr
        · simp only [hxK, ↓reduceDIte]
      exact continuous_snd.continuousOn.congr hEq
    exact continuousOn_univ.mp (hAB ▸ hFA.union_of_isClosed hFB hA hB)
  have hfix_symm : ∀ (t : I) (x : K), (x : X) ∈ frontier K →
      ((Φ.symm).toContinuousMap (t, x) : X) = x := by
    intro t x hx
    have h1 : Φ.toContinuousMap (t, x) = x := Subtype.ext (hfix t x hx)
    have h2 := Φ.symm_apply_apply_slice t x
    rw [h1] at h2
    exact congrArg Subtype.val h2
  have hf_cont : Continuous f := hcont_aux Φ hfix
  have hg_cont : Continuous g := hcont_aux Φ.symm hfix_symm
  let totF : I × X → I × X := fun p ↦ (p.1, f p)
  let totG : I × X → I × X := fun p ↦ (p.1, g p)
  have hfg : Function.LeftInverse totG totF := by
    rintro ⟨t, x⟩
    simp only [totF, totG, f, g, Prod.mk.injEq, true_and]
    by_cases hx : x ∈ K
    · simp only [hx, (Φ.toContinuousMap (t, ⟨x, hx⟩)).2, ↓reduceDIte, Subtype.coe_eta]
      exact congrArg Subtype.val (Φ.symm_apply_apply_slice t ⟨x, hx⟩)
    · simp only [hx, ↓reduceDIte]
  have hgf : Function.RightInverse totG totF := by
    rintro ⟨t, x⟩
    simp only [totF, totG, f, g, Prod.mk.injEq, true_and]
    by_cases hx : x ∈ K
    · simp only [hx, ((Φ.symm).toContinuousMap (t, ⟨x, hx⟩)).2, ↓reduceDIte,
        Subtype.coe_eta]
      exact congrArg Subtype.val (Φ.apply_symm_apply_slice t ⟨x, hx⟩)
    · simp only [hx, ↓reduceDIte]
  let H : (I × X) ≃ₜ (I × X) :=
    { toFun := totF
      invFun := totG
      left_inv := hfg
      right_inv := hgf
      continuous_toFun := continuous_fst.prodMk hf_cont
      continuous_invFun := continuous_fst.prodMk hg_cont }
  refine
    { toContinuousMap := ⟨f, hf_cont⟩
      isHomeomorph_total' := H.isHomeomorph
      map_zero_left' := fun x ↦ ?_ }
  dsimp only [f]
  by_cases hx : x ∈ K
  · simp only [hx, ↓reduceDIte, Φ.map_zero_left]
  · simp only [hx, ↓reduceDIte]

@[simp]
theorem extendAmbientIsotopy_apply_of_mem {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsClosed K) (Φ : AmbientIsotopy K)
    (hfix : ∀ (t : I) (x : K), (x : X) ∈ frontier K → (Φ.toContinuousMap (t, x) : X) = x)
    (t : I) {x : X} (hx : x ∈ K) :
    (extendAmbientIsotopy hK Φ hfix).toContinuousMap (t, x) =
      (Φ.toContinuousMap (t, ⟨x, hx⟩) : X) := by
  classical
  change (if h : x ∈ K then (Φ.toContinuousMap (t, ⟨x, h⟩) : X) else x) = _
  simp only [hx, ↓reduceDIte]

@[simp]
theorem extendAmbientIsotopy_apply_of_notMem {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsClosed K) (Φ : AmbientIsotopy K)
    (hfix : ∀ (t : I) (x : K), (x : X) ∈ frontier K → (Φ.toContinuousMap (t, x) : X) = x)
    (t : I) {x : X} (hx : x ∉ K) :
    (extendAmbientIsotopy hK Φ hfix).toContinuousMap (t, x) = x := by
  classical
  change (if h : x ∈ K then (Φ.toContinuousMap (t, ⟨x, h⟩) : X) else x) = _
  simp only [hx, ↓reduceDIte]

/-- Push an ambient isotopy of `ℂ` supported inside a compact closed subset `K ⊆ ℂ` along an
open embedding `e : ℂ → X` into an ambient isotopy of `X` fixing `(e '' K)ᶜ` pointwise. -/
def pushAmbientIsotopy {X : Type*} [TopologicalSpace X] [T2Space X]
    {e : ℂ → X} (he : Topology.IsOpenEmbedding e)
    {K : Set ℂ} (hK_comp : IsCompact K)
    (Φ : AmbientIsotopy ℂ)
    (hsupp : ∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z) :
    AmbientIsotopy X := by
  have hK_closed : IsClosed (e '' K) := (hK_comp.image he.continuous).isClosed
  have hinv_K : ∀ (t : I) (z : ℂ), z ∈ K → Φ.toContinuousMap (t, z) ∈ K := by
    intro t z hz
    by_contra hnot
    have h1 := hsupp t (Φ.toContinuousMap (t, z)) hnot
    have h2 : Φ.homeomorph t (Φ.toContinuousMap (t, z)) = Φ.homeomorph t z := by
      simp only [AmbientIsotopy.homeomorph_apply, h1]
    exact hnot (((Φ.homeomorph t).injective h2).symm ▸ hz)
  have hΦsymm_K : ∀ (t : I) (z : ℂ), z ∈ K → (Φ.symm).toContinuousMap (t, z) ∈ K := by
    intro t z hz
    by_contra hnot
    have h1 := hsupp t ((Φ.symm).toContinuousMap (t, z)) hnot
    have h2 := Φ.apply_symm_apply_slice t z
    rw [h1] at h2
    exact hnot (h2.symm ▸ hz)
  let eK : K ≃ₜ (e '' K) := he.isEmbedding.homeomorphImage K
  let ΦK : AmbientIsotopy K :=
    { toContinuousMap := ⟨fun p ↦ ⟨Φ.toContinuousMap (p.1, p.2.1), hinv_K p.1 p.2.1 p.2.2⟩,
        (Φ.toContinuousMap.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
      isHomeomorph_total' := by
        let H : (I × K) ≃ₜ (I × K) :=
          { toFun := fun p ↦ (p.1, ⟨Φ.toContinuousMap (p.1, p.2.1), hinv_K p.1 p.2.1 p.2.2⟩)
            invFun := fun p ↦ (p.1, ⟨(Φ.symm).toContinuousMap (p.1, p.2.1),
              hΦsymm_K p.1 p.2.1 p.2.2⟩)
            left_inv := fun ⟨t, z, _⟩ ↦
              Prod.ext rfl (Subtype.ext (Φ.symm_apply_apply_slice t z))
            right_inv := fun ⟨t, z, _⟩ ↦
              Prod.ext rfl (Subtype.ext (Φ.apply_symm_apply_slice t z))
            continuous_toFun := continuous_fst.prodMk <|
              (Φ.toContinuousMap.continuous.comp
                (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
            continuous_invFun := continuous_fst.prodMk <|
              ((Φ.symm).toContinuousMap.continuous.comp
                (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _ }
        exact H.isHomeomorph
      map_zero_left' := fun ⟨z, _⟩ ↦ Subtype.ext (Φ.map_zero_left z) }
  let ΦeK : AmbientIsotopy (e '' K) := ΦK.transport eK
  refine extendAmbientIsotopy hK_closed ΦeK ?_
  intro t ⟨x, hx⟩ hfr
  rcases hx with ⟨z, hzK, rfl⟩
  have hz_fr : z ∈ frontier K := by
    rw [frontier_eq_closure_inter_closure] at hfr ⊢
    refine ⟨subset_closure hzK, _root_.mem_closure_iff.mpr fun W hW hzW ↦ ?_⟩
    obtain ⟨y, ⟨w, hwW, rfl⟩, hy_not⟩ :=
      _root_.mem_closure_iff.mp hfr.2 (e '' W) (he.isOpenMap _ hW) ⟨z, hzW, rfl⟩
    exact ⟨w, hwW, fun hwK ↦ hy_not ⟨w, hwK, rfl⟩⟩
  have hΦz : Φ.toContinuousMap (t, z) = z := by
    have hcl : z ∈ closure Kᶜ := by
      rw [frontier_eq_closure_inter_closure] at hz_fr; exact hz_fr.2
    have hEq : Set.EqOn (fun w ↦ Φ.toContinuousMap (t, w)) id Kᶜ := fun w hw ↦ hsupp t w hw
    have hcont1 : Continuous (fun w ↦ Φ.toContinuousMap (t, w)) :=
      Φ.toContinuousMap.continuous.comp (continuous_const.prodMk continuous_id)
    exact hEq.closure hcont1 continuous_id hcl
  have hpre : eK.symm ⟨e z, ⟨z, hzK, rfl⟩⟩ = ⟨z, hzK⟩ := by
    apply eK.injective; rw [eK.apply_symm_apply]; rfl
  simp only [ΦeK, AmbientIsotopy.transport_apply, hpre]
  change e (Φ.toContinuousMap (t, z)) = e z
  rw [hΦz]

@[simp]
theorem pushAmbientIsotopy_apply_image {X : Type*} [TopologicalSpace X] [T2Space X]
    {e : ℂ → X} (he : Topology.IsOpenEmbedding e)
    {K : Set ℂ} (hK_comp : IsCompact K)
    (Φ : AmbientIsotopy ℂ)
    (hsupp : ∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z)
    (t : I) (z : ℂ) :
    (pushAmbientIsotopy he hK_comp Φ hsupp).toContinuousMap (t, e z) =
      e (Φ.toContinuousMap (t, z)) := by
  by_cases hz : z ∈ K
  · unfold pushAmbientIsotopy
    have hmem : e z ∈ e '' K := ⟨z, hz, rfl⟩
    rw [extendAmbientIsotopy_apply_of_mem _ _ _ t hmem]
    simp only [AmbientIsotopy.transport_apply]
    have hpre :
        (he.isEmbedding.homeomorphImage K).symm ⟨e z, hmem⟩ = ⟨z, hz⟩ := by
      apply (he.isEmbedding.homeomorphImage K).injective
      rw [Homeomorph.apply_symm_apply]; rfl
    rw [hpre]; rfl
  · have hnot : e z ∉ e '' K := fun ⟨w, hw, hew⟩ ↦ hz (he.injective hew ▸ hw)
    unfold pushAmbientIsotopy
    rw [extendAmbientIsotopy_apply_of_notMem _ _ _ t hnot, hsupp t z hz]

@[simp]
theorem pushAmbientIsotopy_apply_of_notMem {X : Type*} [TopologicalSpace X]
    [T2Space X] {e : ℂ → X} (he : Topology.IsOpenEmbedding e)
    {K : Set ℂ} (hK_comp : IsCompact K)
    (Φ : AmbientIsotopy ℂ)
    (hsupp : ∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z)
    (t : I) {x : X} (hx : x ∉ e '' K) :
    (pushAmbientIsotopy he hK_comp Φ hsupp).toContinuousMap (t, x) = x := by
  unfold pushAmbientIsotopy
  rw [extendAmbientIsotopy_apply_of_notMem _ _ _ t hx]

end ExtendIsotopy

/-! ### Section 2: Explicit Semicircle Bigon-Push Isotopy on `closedBall 0 r` -/

section SemicirclePush

private def plInterval (L a b y : ℝ) : ℝ :=
  if y ≤ a then -L + (y + L) * (b + L) / (a + L)
  else L - (L - y) * (L - b) / (L - a)

private lemma plInterval_at_a {L a b : ℝ} (ha1 : -L < a) :
    plInterval L a b a = b := by
  simp only [plInterval, le_rfl, ↓reduceIte]
  have h1 : a + L ≠ 0 := by linarith
  field_simp; ring

private lemma plInterval_of_ge {L a b y : ℝ} (ha1 : -L < a) (ha2 : a < L) (hy : a ≤ y) :
    plInterval L a b y = L - (L - y) * (L - b) / (L - a) := by
  by_cases h : y = a
  · subst h; rw [plInterval_at_a ha1]
    have h2 : L - y ≠ 0 := by linarith
    field_simp; ring
  · have hlt : ¬ y ≤ a := by push Not; exact lt_of_le_of_ne hy (Ne.symm h)
    simp only [plInterval, hlt, ↓reduceIte]

private lemma plInterval_same {L a y : ℝ} (ha1 : -L < a) (ha2 : a < L) :
    plInterval L a a y = y := by
  unfold plInterval; split_ifs
  · have h1 : a + L ≠ 0 := by linarith
    field_simp; ring
  · have h2 : L - a ≠ 0 := by linarith
    field_simp; ring

private lemma plInterval_neg_L {L a b : ℝ} (ha1 : -L < a) :
    plInterval L a b (-L) = -L := by
  have hle : -L ≤ a := ha1.le
  simp only [plInterval, hle, ↓reduceIte, neg_add_cancel, zero_mul, zero_div, add_zero]

private lemma plInterval_pos_L {L a b : ℝ} (ha1 : -L < a) (ha2 : a < L) :
    plInterval L a b L = L := by
  rw [plInterval_of_ge ha1 ha2 ha2.le]
  simp only [sub_self, zero_mul, zero_div, sub_zero]

private lemma plInterval_le_b_iff {L a b y : ℝ}
    (ha1 : -L < a) (ha2 : a < L) (hb1 : -L < b) (hb2 : b < L) :
    plInterval L a b y ≤ b ↔ y ≤ a := by
  have haL : 0 < a + L := by linarith
  have hLa : 0 < L - a := by linarith
  unfold plInterval; split_ifs with h
  · refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
    have h2 : (y + L) * (b + L) / (a + L) ≤ b + L := by
      rw [div_le_iff₀ haL]; nlinarith
    linarith
  · push Not at h
    refine ⟨fun hle ↦ ?_, fun hle ↦ by linarith⟩
    have h1 : L - b ≤ (L - y) * (L - b) / (L - a) := by linarith
    rw [le_div_iff₀ hLa] at h1; nlinarith

private lemma plInterval_inv {L a b y : ℝ}
    (ha1 : -L < a) (ha2 : a < L) (hb1 : -L < b) (hb2 : b < L) :
    plInterval L b a (plInterval L a b y) = y := by
  have haL : a + L ≠ 0 := by linarith
  have hLa : L - a ≠ 0 := by linarith
  have hbL : b + L ≠ 0 := by linarith
  have hLb : L - b ≠ 0 := by linarith
  let w := plInterval L a b y
  by_cases hy : y ≤ a
  · have hle : w ≤ b := (plInterval_le_b_iff ha1 ha2 hb1 hb2).mpr hy
    have h1 : plInterval L b a w = -L + (w + L) * (a + L) / (b + L) := by
      simp only [plInterval, hle, ↓reduceIte]
    rw [h1]; simp only [w, plInterval, hy, ↓reduceIte]; field_simp; ring
  · have hnot : ¬ w ≤ b := by rwa [plInterval_le_b_iff ha1 ha2 hb1 hb2]
    have h1 : plInterval L b a w = L - (L - w) * (L - a) / (L - b) := by
      simp only [plInterval, hnot, ↓reduceIte]
    rw [h1]; simp only [w, plInterval, hy, ↓reduceIte]; field_simp; ring

private lemma plInterval_mem_Icc {L a b y : ℝ}
    (ha1 : -L < a) (ha2 : a < L) (hb1 : -L < b) (hb2 : b < L)
    (hy1 : -L ≤ y) (hy2 : y ≤ L) :
    -L ≤ plInterval L a b y ∧ plInterval L a b y ≤ L := by
  have haL : 0 < a + L := by linarith
  have hLa : 0 < L - a := by linarith
  have hbL : 0 < b + L := by linarith
  have hLb : 0 < L - b := by linarith
  unfold plInterval; split_ifs with hy
  · refine ⟨?_, ?_⟩
    · linarith [div_nonneg (mul_nonneg (by linarith : 0 ≤ y + L) hbL.le) haL.le]
    · have : (y + L) * (b + L) / (a + L) ≤ b + L := by rw [div_le_iff₀ haL]; nlinarith
      linarith
  · push Not at hy
    refine ⟨?_, ?_⟩
    · have : (L - y) * (L - b) / (L - a) ≤ L - b := by rw [div_le_iff₀ hLa]; nlinarith
      linarith
    · linarith [div_nonneg (mul_nonneg (by linarith : 0 ≤ L - y) hLb.le) hLa.le]

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- Explicit ambient isotopy of `ℂ` supported inside `closedBall (0 : ℂ) r` (`1 < r`) fixing
`(ball 0 r)ᶜ ∪ {-1, 1}` pointwise for all `t ∈ I`, and sending the upper unit semicircle onto
the lower unit semicircle at `t = 1`. -/
theorem exists_ambientIsotopy_complex_semicircle {r : ℝ} (hr : 1 < r) :
    ∃ Φ : AmbientIsotopy ℂ,
      (∀ (t : I) (z : ℂ), r ≤ ‖z‖ → Φ.toContinuousMap (t, z) = z) ∧
      (∀ t : I, Φ.toContinuousMap (t, 1) = 1 ∧ Φ.toContinuousMap (t, -1) = -1) ∧
      Φ.finalHomeomorph '' {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} =
        {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0} ∧
      (∀ (t : I) (z : ℂ), (Φ.toContinuousMap (t, z)).re = z.re) := by
  let L : ℝ → ℝ := fun x ↦ √(r ^ 2 - x ^ 2)
  let c : ℝ → ℝ := fun x ↦ √(1 - x ^ 2)
  have hLc : ∀ x : ℝ, |x| ≤ 1 → c x < L x := fun x hx ↦
    Real.sqrt_lt_sqrt (by nlinarith [abs_le.mp hx]) (by nlinarith)
  have hc_nn : ∀ x : ℝ, 0 ≤ c x := fun x ↦ Real.sqrt_nonneg _
  let K : Set ℂ := closedBall (0 : ℂ) r
  have hK_closed : IsClosed K := isClosed_closedBall
  let strip : Set (I × K) := {p | |p.2.1.re| ≤ 1}
  let wings : Set (I × K) := {p | 1 ≤ |p.2.1.re|}
  let aVal : Bool → I → ℝ → ℝ :=
    fun inv t x ↦ if inv then (1 - 2 * (t : ℝ)) * c x else c x
  let bVal : Bool → I → ℝ → ℝ :=
    fun inv t x ↦ if inv then c x else (1 - 2 * (t : ℝ)) * c x
  let fFun : Bool → I × K → ℂ := fun inv p ↦
    if |p.2.1.re| ≤ 1 then ⟨p.2.1.re, plInterval (L p.2.1.re)
      (aVal inv p.1 p.2.1.re) (bVal inv p.1 p.2.1.re) p.2.1.im⟩ else p.2.1
  have hab_bounds : ∀ (inv : Bool) (t : I) (x : ℝ), |x| ≤ 1 →
      -L x < aVal inv t x ∧ aVal inv t x < L x ∧
      -L x < bVal inv t x ∧ bVal inv t x < L x := by
    intro inv t x hx
    have hlt := hLc x hx
    have hnn := hc_nn x
    have habs : |(1 - 2 * (t : ℝ))| ≤ 1 :=
      abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
    have hmul : |(1 - 2 * (t : ℝ)) * c x| ≤ c x := by
      rw [abs_mul, abs_of_nonneg hnn]; nlinarith [abs_le.mp habs]
    have h1 := abs_le.mp hmul
    cases inv <;> simp only [aVal, bVal, ↓reduceIte, Bool.false_eq_true] <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hf_mem : ∀ (inv : Bool) (p : I × K), fFun inv p ∈ K := by
    intro inv p
    dsimp only [fFun]
    by_cases hx : |p.2.1.re| ≤ 1
    · simp only [hx, ↓reduceIte]
      have hnorm : p.2.1.re ^ 2 + p.2.1.im ^ 2 ≤ r ^ 2 := by
        rw [← norm_sq_eq_re_sq_add_im_sq]
        have h := mem_closedBall_zero_iff.mp p.2.2
        nlinarith [norm_nonneg p.2.1]
      have hLsq : L p.2.1.re ^ 2 = r ^ 2 - p.2.1.re ^ 2 :=
        Real.sq_sqrt (by nlinarith [sq_nonneg p.2.1.im])
      have hLnn : 0 ≤ L p.2.1.re := Real.sqrt_nonneg _
      have hy_Icc : -L p.2.1.re ≤ p.2.1.im ∧ p.2.1.im ≤ L p.2.1.re :=
        ⟨by nlinarith, by nlinarith⟩
      obtain ⟨h1, h2, h3, h4⟩ := hab_bounds inv p.1 p.2.1.re hx
      have hmem := plInterval_mem_Icc h1 h2 h3 h4 hy_Icc.1 hy_Icc.2
      rw [mem_closedBall_zero_iff]
      let y' := plInterval (L p.2.1.re) (aVal inv p.1 p.2.1.re) (bVal inv p.1 p.2.1.re) p.2.1.im
      have hnsq : ‖(⟨p.2.1.re, y'⟩ : ℂ)‖ ^ 2 ≤ r ^ 2 := by
        rw [norm_sq_eq_re_sq_add_im_sq]; dsimp only [y']; nlinarith [hmem.1, hmem.2, hLsq]
      nlinarith [norm_nonneg (⟨p.2.1.re, y'⟩ : ℂ)]
    · simp only [hx, ↓reduceIte]; exact p.2.2
  have hf_cont : ∀ inv : Bool, Continuous (fFun inv) := by
    intro inv
    have hre_cont : Continuous (fun p : I × K ↦ p.2.1.re) :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
    have him_cont : Continuous (fun p : I × K ↦ p.2.1.im) :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
    have hstrip_cl : IsClosed strip := isClosed_le (continuous_abs.comp hre_cont) continuous_const
    have hwings_cl : IsClosed wings := isClosed_le continuous_const (continuous_abs.comp hre_cont)
    have hunion : strip ∪ wings = Set.univ := by
      ext p; simp only [strip, wings, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      exact le_total _ _
    have hcont_wings : ContinuousOn (fFun inv) wings := by
      have hEq : Set.EqOn (fFun inv) (fun p ↦ p.2.1) wings := by
        intro p hp; dsimp only [fFun]
        by_cases hx : |p.2.1.re| ≤ 1
        · simp only [hx, ↓reduceIte]
          have hc0 : c p.2.1.re = 0 := by
            have hsq : p.2.1.re ^ 2 = 1 := by rw [← sq_abs, le_antisymm hx hp, one_pow]
            simp [c, hsq]
          obtain ⟨h1, h2, _, _⟩ := hab_bounds inv p.1 p.2.1.re hx
          apply Complex.ext
          · rfl
          · have ha0 : aVal inv p.1 p.2.1.re = 0 := by cases inv <;> simp [aVal, hc0]
            have hb0 : bVal inv p.1 p.2.1.re = 0 := by cases inv <;> simp [bVal, hc0]
            rw [ha0, hb0]; exact plInterval_same (ha0 ▸ h1) (ha0 ▸ h2)
        · simp only [hx, ↓reduceIte]
      exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr hEq
    have hcont_strip : ContinuousOn (fFun inv) strip := by
      have hL_cont : Continuous (fun p : I × K ↦ L p.2.1.re) := by dsimp only [L]; fun_prop
      have hc_cont : Continuous (fun p : I × K ↦ c p.2.1.re) := by dsimp only [c]; fun_prop
      have ha_cont : Continuous (fun p : I × K ↦ aVal inv p.1 p.2.1.re) := by
        cases inv <;> simp only [aVal, ↓reduceIte, Bool.false_eq_true] <;> fun_prop
      have hb_cont : Continuous (fun p : I × K ↦ bVal inv p.1 p.2.1.re) := by
        cases inv <;> simp only [bVal, ↓reduceIte, Bool.false_eq_true] <;> fun_prop
      let S₁ : Set (I × K) := strip ∩ {p | p.2.1.im ≤ aVal inv p.1 p.2.1.re}
      let S₂ : Set (I × K) := strip ∩ {p | aVal inv p.1 p.2.1.re ≤ p.2.1.im}
      have hS₁ : IsClosed S₁ := hstrip_cl.inter (isClosed_le him_cont ha_cont)
      have hS₂ : IsClosed S₂ := hstrip_cl.inter (isClosed_le ha_cont him_cont)
      have hS₁₂ : S₁ ∪ S₂ = strip := by
        ext p; simp only [S₁, S₂, mem_union, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hp ↦
          (le_total p.2.1.im (aVal inv p.1 p.2.1.re)).imp (And.intro hp) (And.intro hp)⟩
      have him_S₁ : ContinuousOn (fun p ↦ (fFun inv p).im) S₁ := by
        have hEq : Set.EqOn (fun p ↦ (fFun inv p).im)
            (fun p ↦ -L p.2.1.re + (p.2.1.im + L p.2.1.re) *
              (bVal inv p.1 p.2.1.re + L p.2.1.re) /
              (aVal inv p.1 p.2.1.re + L p.2.1.re)) S₁ := by
          rintro p ⟨hp_st, hp_le⟩
          have hst : |p.2.1.re| ≤ 1 := hp_st
          have hle : p.2.1.im ≤ aVal inv p.1 p.2.1.re := hp_le
          simp only [fFun, hst, ↓reduceIte, plInterval, hle]
        refine ContinuousOn.congr ?_ hEq
        refine hL_cont.neg.continuousOn.add
          (((him_cont.add hL_cont).mul (hb_cont.add hL_cont)).continuousOn.div
            (ha_cont.add hL_cont).continuousOn fun p hp ↦ ?_)
        obtain ⟨h1, _, _, _⟩ := hab_bounds inv p.1 p.2.1.re hp.1
        linarith
      have him_S₂ : ContinuousOn (fun p ↦ (fFun inv p).im) S₂ := by
        have hEq : Set.EqOn (fun p ↦ (fFun inv p).im)
            (fun p ↦ L p.2.1.re - (L p.2.1.re - p.2.1.im) *
              (L p.2.1.re - bVal inv p.1 p.2.1.re) /
              (L p.2.1.re - aVal inv p.1 p.2.1.re)) S₂ := by
          rintro p ⟨hp_st, hp_ge⟩
          have hst : |p.2.1.re| ≤ 1 := hp_st
          simp only [fFun, hst, ↓reduceIte]
          obtain ⟨h1, h2, _, _⟩ := hab_bounds inv p.1 p.2.1.re hst
          exact plInterval_of_ge h1 h2 hp_ge
        refine ContinuousOn.congr ?_ hEq
        refine hL_cont.continuousOn.sub
          (((hL_cont.sub him_cont).mul (hL_cont.sub hb_cont)).continuousOn.div
            (hL_cont.sub ha_cont).continuousOn fun p hp ↦ ?_)
        obtain ⟨_, h2, _, _⟩ := hab_bounds inv p.1 p.2.1.re hp.1
        linarith
      have him_strip : ContinuousOn (fun p ↦ (fFun inv p).im) strip :=
        hS₁₂ ▸ him_S₁.union_of_isClosed him_S₂ hS₁ hS₂
      have hre_strip : ContinuousOn (fun p ↦ (fFun inv p).re) strip :=
        hre_cont.continuousOn.congr fun p hp ↦ by
          have hst : |p.2.1.re| ≤ 1 := hp
          simp only [fFun, hst, ↓reduceIte]
      have hmk : ContinuousOn
          (fun p ↦ ((fFun inv p).re : ℂ) + ((fFun inv p).im : ℂ) * Complex.I) strip :=
        (Complex.continuous_ofReal.continuousOn.comp hre_strip (mapsTo_univ _ _)).add
          ((Complex.continuous_ofReal.continuousOn.comp him_strip (mapsTo_univ _ _)).mul
            continuousOn_const)
      exact hmk.congr fun p _ ↦ (Complex.re_add_im (fFun inv p)).symm
    exact continuousOn_univ.mp
      (hunion ▸ hcont_strip.union_of_isClosed hcont_wings hstrip_cl hwings_cl)
  let totF : I × K → I × K := fun p ↦ (p.1, ⟨fFun false p, hf_mem false p⟩)
  let totG : I × K → I × K := fun p ↦ (p.1, ⟨fFun true p, hf_mem true p⟩)
  have hinv_pair : ∀ (inv : Bool) (t : I) (z : ℂ) (hz : z ∈ K),
      fFun (!inv) (t, ⟨fFun inv (t, ⟨z, hz⟩), hf_mem inv (t, ⟨z, hz⟩)⟩) = z := by
    intro inv t z hz
    dsimp only [fFun]
    by_cases hx : |z.re| ≤ 1
    · simp only [hx, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := hab_bounds inv t z.re hx
      apply Complex.ext
      · rfl
      · cases inv
        · exact plInterval_inv h1 h2 h3 h4
        · exact plInterval_inv h1 h2 h3 h4
    · simp only [hx, ↓reduceIte]
  let H : (I × K) ≃ₜ (I × K) :=
    { toFun := totF
      invFun := totG
      left_inv := fun ⟨t, z, hz⟩ ↦ Prod.ext rfl (Subtype.ext (hinv_pair false t z hz))
      right_inv := fun ⟨t, z, hz⟩ ↦ Prod.ext rfl (Subtype.ext (hinv_pair true t z hz))
      continuous_toFun := continuous_fst.prodMk ((hf_cont false).subtype_mk _)
      continuous_invFun := continuous_fst.prodMk ((hf_cont true).subtype_mk _) }
  let ΦK : AmbientIsotopy K :=
    { toContinuousMap :=
        ⟨fun p ↦ ⟨fFun false p, hf_mem false p⟩, (hf_cont false).subtype_mk _⟩
      isHomeomorph_total' := H.isHomeomorph
      map_zero_left' := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        dsimp only [fFun]
        by_cases hx : |z.re| ≤ 1
        · simp only [hx, ↓reduceIte]
          obtain ⟨h1, h2, _, _⟩ := hab_bounds false 0 z.re hx
          apply Complex.ext
          · rfl
          · simp only [aVal, bVal, ↓reduceIte, Bool.false_eq_true, Set.Icc.coe_zero, mul_zero,
              sub_zero, one_mul]
            exact plInterval_same h1 h2
        · simp only [hx, ↓reduceIte] }
  have hfix_sph :
      ∀ (t : I) (x : K), ‖(x : ℂ)‖ = r → (ΦK.toContinuousMap (t, x) : ℂ) = x := by
    intro t ⟨z, hz⟩ hzr
    change fFun false (t, ⟨z, hz⟩) = z
    dsimp only [fFun]
    by_cases hx : |z.re| ≤ 1
    · simp only [hx, ↓reduceIte]
      have hnorm : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
        rw [← norm_sq_eq_re_sq_add_im_sq, hzr]
      have hLsq : L z.re ^ 2 = z.im ^ 2 := by
        rw [Real.sq_sqrt (by nlinarith [sq_nonneg z.im])]; linarith
      obtain ⟨h1, h2, _, _⟩ := hab_bounds false t z.re hx
      apply Complex.ext
      · rfl
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hLsq.symm with him | him
        · rw [him, plInterval_pos_L h1 h2]
        · rw [him, plInterval_neg_L h1]
    · simp only [hx, ↓reduceIte]
  have hfix_fr : ∀ (t : I) (x : K), (x : ℂ) ∈ frontier K →
      (ΦK.toContinuousMap (t, x) : ℂ) = x := fun t x hx ↦
    hfix_sph t x (mem_sphere_zero_iff_norm.mp <| by
      rwa [frontier_closedBall (0 : ℂ) (by linarith : r ≠ 0)] at hx)
  let Φ : AmbientIsotopy ℂ := extendAmbientIsotopy hK_closed ΦK hfix_fr
  have hfinal_upper :
      ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → Φ.finalHomeomorph z = ⟨z.re, -z.im⟩ := by
    intro z hz1 hzim
    have hzK : z ∈ K := by rw [mem_closedBall_zero_iff, hz1]; exact hr.le
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by rw [← norm_sq_eq_re_sq_add_im_sq, hz1, one_pow]
    have hx : |z.re| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg z.im], by nlinarith [sq_nonneg z.im]⟩
    have hcz : z.im = c z.re := by
      dsimp only [c]; rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq hzim]
    obtain ⟨h1, _, _, _⟩ := hab_bounds false 1 z.re hx
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
      extendAmbientIsotopy_apply_of_mem hK_closed ΦK hfix_fr 1 hzK]
    change fFun false (1, ⟨z, hzK⟩) = _
    apply Complex.ext
    · simp only [fFun, hx, ↓reduceIte]
    · simp only [fFun, hx, ↓reduceIte, aVal, bVal, Bool.false_eq_true, Set.Icc.coe_one]
      rw [show (1 - 2 * (1 : ℝ)) * c z.re = -c z.re by ring, hcz,
        plInterval_at_a (by simpa [aVal] using h1)]
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro t z hzr
    by_cases hle : ‖z‖ ≤ r
    · have hzK : z ∈ K := mem_closedBall_zero_iff.mpr hle
      rw [extendAmbientIsotopy_apply_of_mem hK_closed ΦK hfix_fr t hzK]
      exact hfix_sph t ⟨z, hzK⟩ (le_antisymm hle hzr)
    · exact extendAmbientIsotopy_apply_of_notMem hK_closed ΦK hfix_fr t
        (by rw [mem_closedBall_zero_iff]; exact hle)
  · intro t
    have hfix_pm : ∀ s : ℝ, |s| = 1 → Φ.toContinuousMap (t, (s : ℂ)) = (s : ℂ) := by
      intro s hs
      have hsK : (s : ℂ) ∈ K := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, hs]; exact hr.le
      rw [extendAmbientIsotopy_apply_of_mem hK_closed ΦK hfix_fr t hsK]
      change fFun false (t, ⟨(s : ℂ), hsK⟩) = (s : ℂ)
      have hc0 : c s = 0 := by
        have : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
        simp [c, this]
      obtain ⟨h1, h2, _, _⟩ := hab_bounds false t s hs.le
      apply Complex.ext
      · simp [fFun, hs]
      · simp only [fFun, Complex.ofReal_re, hs, le_refl, ↓reduceIte, aVal, bVal,
          Bool.false_eq_true, hc0, mul_zero, Complex.ofReal_im]
        exact plInterval_same (by simpa [aVal, hc0] using h1) (by simpa [aVal, hc0] using h2)
    exact ⟨by simpa using hfix_pm 1 (by simp), by simpa using hfix_pm (-1) (by simp)⟩
  · ext w; constructor
    · rintro ⟨z, ⟨hz1, hzim⟩, rfl⟩
      rw [hfinal_upper z hz1 hzim]
      refine ⟨?_, by simpa using hzim⟩
      have h1 : ‖(⟨z.re, -z.im⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [norm_sq_eq_re_sq_add_im_sq]; dsimp only
        have := norm_sq_eq_re_sq_add_im_sq z; rw [hz1, one_pow] at this; linarith
      nlinarith [norm_nonneg (⟨z.re, -z.im⟩ : ℂ)]
    · rintro ⟨hw1, hwim⟩
      let z : ℂ := ⟨w.re, -w.im⟩
      have hz1 : ‖z‖ = 1 := by
        have h1 : ‖z‖ ^ 2 = 1 := by
          rw [norm_sq_eq_re_sq_add_im_sq]; dsimp only [z]
          have := norm_sq_eq_re_sq_add_im_sq w; rw [hw1, one_pow] at this; linarith
        nlinarith [norm_nonneg z]
      have hzim : 0 ≤ z.im := by simp [z]; linarith
      refine ⟨z, ⟨hz1, hzim⟩, ?_⟩
      rw [hfinal_upper z hz1 hzim]; exact Complex.ext rfl (by simp [z])
  · intro t z
    by_cases hzK : z ∈ K
    · rw [extendAmbientIsotopy_apply_of_mem hK_closed ΦK hfix_fr t hzK]
      change (fFun false (t, ⟨z, hzK⟩)).re = z.re
      dsimp only [fFun]; split_ifs <;> rfl
    · rw [extendAmbientIsotopy_apply_of_notMem hK_closed ΦK hfix_fr t hzK]

end SemicirclePush

/-! ### Section 3: Complex Bigon-Push Isotopy -/

section BigonPush

/-- Piecewise-linear homeomorphism of `sphere (0 : ℂ) 1` carrying `1` to `u`, `-1` to `v`, and
the upper semicircle onto `A` when `A, B ⊆ sphere 0 1` are closed connected arcs covering
`sphere 0 1` with `A ∩ B = {u, v}` (`u ≠ v`). -/
private theorem exists_sphere_homeomorph_semicircles {A B : Set ℂ} {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    (hAB_union : A ∪ B = sphere (0 : ℂ) 1) (hAB_inter : A ∩ B = {u, v})
    (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    (hA_conn : IsConnected A) (hB_conn : IsConnected B) :
    ∃ ψ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1,
      (ψ ⟨1, by simp⟩ : ℂ) = u ∧ (ψ ⟨-1, by simp⟩ : ℂ) = v ∧
      ((↑) : sphere (0 : ℂ) 1 → ℂ) ''
        (ψ '' {z : sphere (0 : ℂ) 1 | 0 ≤ (z : ℂ).im}) = A := by
  let uC : Circle := ⟨u, by simpa [Submonoid.unitSphere] using hu⟩
  let vC : Circle := ⟨v, by simpa [Submonoid.unitSphere] using hv⟩
  let wC : Circle := uC⁻¹ * vC
  have hw_ne : wC ≠ 1 := by
    intro h
    have hvu : vC = uC := by simpa [wC] using congrArg (uC * ·) h
    exact huv (congrArg Subtype.val hvu).symm
  have hsurj : Function.Surjective (fun t : Icc (0 : ℝ) (2 * π) ↦ Circle.exp t.1) := by
    intro z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    let k : ℤ := ⌊t / (2 * π)⌋
    let s : ℝ := t - k * (2 * π)
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    refine ⟨⟨s, by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * π)))],
      by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * π)))]⟩,
      Subtype.ext ?_⟩
    simp only [Circle.coe_exp, s]
    rw [show (((t - (k : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I) =
        (t : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨⟨θ, hθ0, hθ2le⟩, hθ_eq⟩ := hsurj wC
  dsimp only at hθ_eq
  have hθ_mem : θ ∈ Ioo (0 : ℝ) (2 * π) :=
    ⟨lt_of_le_of_ne hθ0 fun h0 ↦ hw_ne (by rw [← hθ_eq, ← h0, Circle.exp_zero]),
      lt_of_le_of_ne hθ2le fun h2 ↦ hw_ne (by rw [← hθ_eq, h2, Circle.exp_two_pi])⟩
  have hpi : 0 < π := Real.pi_pos
  have h1 : 0 < θ := hθ_mem.1
  have h2 : 0 < 2 * π - θ := by linarith [hθ_mem.2]
  -- Piecewise-linear bijection `pl02` on `[0, 2π]` sending `0 ↦ 0, a ↦ b, 2π ↦ 2π`.
  let pl02 : ℝ → ℝ → ℝ → ℝ := fun a b t ↦
    if t ≤ a then b / a * t else b + (2 * π - b) / (2 * π - a) * (t - a)
  have hpl_cont : ∀ {a b : ℝ}, 0 < a → a < 2 * π → Continuous (pl02 a b) := fun ha1 ha2 ↦
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ by
      rw [ht]; field_simp [ha1.ne']; ring
  have hpl_0 : ∀ {a b : ℝ}, 0 < a → pl02 a b 0 = 0 := fun ha ↦ by simp [pl02, ha.le]
  have hpl_a : ∀ {a b : ℝ}, 0 < a → pl02 a b a = b := fun ha ↦ by
    simp only [pl02, le_rfl, ↓reduceIte]; field_simp [ha.ne']
  have hpl_2pi : ∀ {a b : ℝ}, a < 2 * π → pl02 a b (2 * π) = 2 * π := by
    intro a b ha
    simp only [pl02, show ¬ 2 * π ≤ a by linarith, ↓reduceIte]
    have hne : 2 * π - a ≠ 0 := by linarith
    field_simp [hne]; ring
  have hpl_Icc : ∀ {a b t : ℝ}, 0 < a → a < 2 * π → 0 < b → b < 2 * π →
      t ∈ Icc 0 (2 * π) → pl02 a b t ∈ Icc 0 (2 * π) := by
    intro a b t ha1 ha2 hb1 hb2 ht
    by_cases h : t ≤ a
    · simp only [pl02, h, ↓reduceIte]
      refine ⟨mul_nonneg (div_nonneg hb1.le ha1.le) ht.1, ?_⟩
      have := mul_le_mul_of_nonneg_left h (div_nonneg hb1.le ha1.le)
      rw [div_mul_cancel₀ _ ha1.ne'] at this; linarith
    · simp only [pl02, h, ↓reduceIte]; push Not at h
      have h2a : 0 < 2 * π - a := by linarith
      have h2b : 0 < 2 * π - b := by linarith
      refine ⟨?_, ?_⟩
      · linarith [mul_nonneg (div_nonneg h2b.le h2a.le) (by linarith : 0 ≤ t - a)]
      · have := mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - a ≤ 2 * π - a)
          (div_nonneg h2b.le h2a.le)
        rw [div_mul_cancel₀ _ h2a.ne'] at this; linarith
  have hpl_inv : ∀ {a b t : ℝ}, 0 < a → a < 2 * π → 0 < b → b < 2 * π →
      pl02 b a (pl02 a b t) = t := by
    intro a b t ha1 ha2 hb1 hb2
    have h2a : 0 < 2 * π - a := by linarith
    have h2b : 0 < 2 * π - b := by linarith
    let w := pl02 a b t
    by_cases h : t ≤ a
    · have hle : w ≤ b := by
        simp only [w, pl02, h, ↓reduceIte]
        have := mul_le_mul_of_nonneg_left h (div_nonneg hb1.le ha1.le)
        rwa [div_mul_cancel₀ _ ha1.ne'] at this
      have h1' : pl02 b a w = a / b * w := by simp only [pl02, hle, ↓reduceIte]
      rw [h1']; simp only [w, pl02, h, ↓reduceIte]; field_simp [ha1.ne', hb1.ne']
    · push Not at h
      have hgt : ¬ w ≤ b := by
        simp only [w, pl02, show ¬ t ≤ a by linarith, ↓reduceIte]
        linarith [mul_pos (div_pos h2b h2a) (by linarith : 0 < t - a)]
      have h1' : pl02 b a w = a + (2 * π - a) / (2 * π - b) * (w - b) := by
        simp only [pl02, hgt, ↓reduceIte]
      rw [h1']; simp only [w, pl02, show ¬ t ≤ a by linarith, ↓reduceIte]
      field_simp [h2a.ne', h2b.ne']; ring
  have hexp_eq : ∀ {x y : ℝ}, x ∈ Icc 0 (2 * π) → y ∈ Icc 0 (2 * π) →
      Circle.exp x = Circle.exp y →
      x = y ∨ (x = 0 ∧ y = 2 * π) ∨ (x = 2 * π ∧ y = 0) := by
    intro x y hx hy heq
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Subtype.val heq)
    have hre : x = y + (n : ℝ) * (2 * π) := by
      have := congrArg Complex.im hn
      simp [mul_assoc] at this; linarith
    have h2pi : 0 < 2 * π := by positivity
    have hn_le : n ≤ 1 := by
      by_contra hgt; push Not at hgt
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
      nlinarith [hx.2, hy.1]
    have hn_ge : -1 ≤ n := by
      by_contra hlt; push Not at hlt
      have : (n : ℝ) ≤ -2 := by exact_mod_cast (by omega : n ≤ -2)
      nlinarith [hx.1, hy.2]
    interval_cases n
    · norm_num at hre
      exact Or.inr (Or.inl ⟨by linarith [hx.1, hy.2], by linarith [hx.1, hy.2]⟩)
    · norm_num at hre
      exact Or.inl (by linarith)
    · norm_num at hre
      exact Or.inr (Or.inr ⟨by linarith [hx.2, hy.1], by linarith [hx.2, hy.1]⟩)
  let q : Icc (0 : ℝ) (2 * π) → Circle := fun t ↦ Circle.exp t.1
  have hq_cont : Continuous q := Circle.exp.continuous.comp continuous_subtype_val
  have hq_quot : IsQuotientMap q := hq_cont.isClosedMap.isQuotientMap hq_cont hsurj
  let liftPl : ∀ a b : ℝ, Circle → Circle :=
    fun a b z ↦ Circle.exp (pl02 a b (hsurj z).choose.1)
  have hlift_q : ∀ {a b : ℝ}, 0 < a → a < 2 * π →
      ∀ t : Icc (0 : ℝ) (2 * π), liftPl a b (q t) = Circle.exp (pl02 a b t.1) := by
    intro a b ha1 ha2 t
    dsimp only [liftPl, q]
    set s := (hsurj (Circle.exp t.1)).choose
    have hs : Circle.exp s.1 = Circle.exp t.1 := (hsurj (Circle.exp t.1)).choose_spec
    rcases hexp_eq s.2 t.2 hs with heq | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [heq]
    · rw [h1', h2', hpl_0 ha1, hpl_2pi ha2, Circle.exp_zero, Circle.exp_two_pi]
    · rw [h1', h2', hpl_0 ha1, hpl_2pi ha2, Circle.exp_zero, Circle.exp_two_pi]
  have hlift_cont :
      ∀ {a b : ℝ}, 0 < a → a < 2 * π → Continuous (liftPl a b) := by
    intro a b ha1 ha2
    rw [hq_quot.continuous_iff]
    rw [show liftPl a b ∘ q = fun t ↦ Circle.exp (pl02 a b t.1) from funext (hlift_q ha1 ha2)]
    exact Circle.exp.continuous.comp ((hpl_cont ha1 ha2).comp continuous_subtype_val)
  have hpi2 : π < 2 * π := by linarith
  let τ₀ : Circle ≃ₜ Circle :=
    { toFun := fun z ↦ uC * liftPl π θ z
      invFun := fun z ↦ liftPl θ π (uC⁻¹ * z)
      left_inv := fun z ↦ by
        obtain ⟨t, rfl⟩ := hsurj z
        simp only [inv_mul_cancel_left]
        have hmem := hpl_Icc hpi hpi2 h1 hθ_mem.2 t.2
        rw [hlift_q hpi hpi2 t,
          show Circle.exp (pl02 π θ t.1) = q ⟨pl02 π θ t.1, hmem⟩ from rfl,
          hlift_q h1 hθ_mem.2, hpl_inv hpi hpi2 h1 hθ_mem.2]
      right_inv := fun z ↦ by
        obtain ⟨t, ht⟩ := hsurj (uC⁻¹ * z)
        have ht' : q t = uC⁻¹ * z := ht
        have hz : z = uC * q t := by rw [ht', mul_inv_cancel_left]
        have hmem := hpl_Icc h1 hθ_mem.2 hpi hpi2 t.2
        dsimp only
        rw [hz, inv_mul_cancel_left, hlift_q h1 hθ_mem.2 t,
          show Circle.exp (pl02 θ π t.1) = q ⟨pl02 θ π t.1, hmem⟩ from rfl,
          hlift_q hpi hpi2, hpl_inv h1 hθ_mem.2 hpi hpi2]
      continuous_toFun := continuous_const.mul (hlift_cont hpi hpi2)
      continuous_invFun := (hlift_cont h1 hθ_mem.2).comp (continuous_const.mul continuous_id) }
  have hτ₀_1 : τ₀ 1 = uC := by
    have h1' : (1 : Circle) = q ⟨0, le_rfl, by positivity⟩ := by simp [q]
    rw [h1']; change uC * liftPl π θ (q ⟨0, le_rfl, by positivity⟩) = uC
    rw [hlift_q hpi hpi2, hpl_0 hpi, Circle.exp_zero, mul_one]
  have hτ₀_neg1 : τ₀ (-1) = vC := by
    have hm1 : (-1 : Circle) = q ⟨π, hpi.le, hpi2.le⟩ := by
      apply Subtype.ext; simp [q, Circle.coe_exp, Complex.exp_pi_mul_I]
    rw [hm1]; change uC * liftPl π θ (q ⟨π, hpi.le, hpi2.le⟩) = vC
    rw [hlift_q hpi hpi2, hpl_a hpi, hθ_eq]; simp [wC]
  have hexp_im : ∀ t : ℝ, ((Circle.exp t : Circle) : ℂ).im = Real.sin t := fun t ↦ by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  let SposOpen : Set Circle := {z | 0 < (z : ℂ).im}
  let SnegOpen : Set Circle := {z | (z : ℂ).im < 0}
  have hSposOpen_conn : IsConnected (((↑) : Circle → ℂ) '' (τ₀ '' SposOpen)) := by
    have hEq : ((↑) : Circle → ℂ) '' (τ₀ '' SposOpen) =
        (fun s : ℝ ↦ ((uC * Circle.exp s : Circle) : ℂ)) '' Ioo 0 θ := by
      ext z; simp only [mem_image, SposOpen]; constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
        obtain ⟨⟨t, ht0, ht2⟩, rfl⟩ := hsurj c
        have hsin : 0 < Real.sin t := by simpa [hexp_im] using hc
        have ht_pos : 0 < t :=
          lt_of_le_of_ne ht0 fun h0 ↦ by rw [← h0, Real.sin_zero] at hsin; linarith
        have ht_lt : t < π := by
          by_contra hge; push Not at hge
          have hsin' : Real.sin t = -Real.sin (t - π) := by rw [Real.sin_sub_pi]; ring
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi
            (by linarith : 0 ≤ t - π) (by linarith : t - π ≤ π)]
        refine ⟨pl02 π θ t, ?_, ?_⟩
        · simp only [pl02, ht_lt.le, ↓reduceIte, mem_Ioo]
          exact ⟨mul_pos (div_pos h1 hpi) ht_pos, by
            have := mul_lt_mul_of_pos_left ht_lt (div_pos h1 hpi)
            rwa [div_mul_cancel₀ _ hpi.ne'] at this⟩
        · change ((uC * Circle.exp (pl02 π θ t) : Circle) : ℂ) =
            ((uC * liftPl π θ (q ⟨t, ht0, ht2⟩) : Circle) : ℂ)
          rw [hlift_q hpi hpi2]
      · rintro ⟨s, hs, rfl⟩
        let t := pl02 θ π s
        have ht_Ioo : t ∈ Ioo 0 π := by
          simp only [t, pl02, hs.2.le, ↓reduceIte, mem_Ioo]
          exact ⟨mul_pos (div_pos hpi h1) hs.1, by
            have := mul_lt_mul_of_pos_left hs.2 (div_pos hpi h1)
            rwa [div_mul_cancel₀ _ h1.ne'] at this⟩
        have ht_Icc : t ∈ Icc 0 (2 * π) := ⟨ht_Ioo.1.le, by linarith [ht_Ioo.2]⟩
        refine ⟨τ₀ (q ⟨t, ht_Icc⟩), ⟨q ⟨t, ht_Icc⟩, ?_, rfl⟩, ?_⟩
        · change 0 < ((Circle.exp t : Circle) : ℂ).im
          rw [hexp_im]
          exact Real.sin_pos_of_pos_of_lt_pi ht_Ioo.1 ht_Ioo.2
        · change ((uC * liftPl π θ (q ⟨t, ht_Icc⟩) : Circle) : ℂ) = _
          rw [hlift_q hpi hpi2, hpl_inv h1 hθ_mem.2 hpi hpi2]
    rw [hEq]; exact (isConnected_Ioo h1).image _ (by fun_prop)
  have hSnegOpen_conn : IsConnected (((↑) : Circle → ℂ) '' (τ₀ '' SnegOpen)) := by
    have hEq : ((↑) : Circle → ℂ) '' (τ₀ '' SnegOpen) =
        (fun s : ℝ ↦ ((uC * Circle.exp s : Circle) : ℂ)) '' Ioo θ (2 * π) := by
      ext z; simp only [mem_image, SnegOpen]; constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
        obtain ⟨⟨t, ht0, ht2⟩, rfl⟩ := hsurj c
        have hsin : Real.sin t < 0 := by simpa [hexp_im] using hc
        have ht_gt : π < t := by
          by_contra hle; push Not at hle
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi ht0 hle]
        have ht_lt : t < 2 * π := lt_of_le_of_ne ht2 fun h2' ↦ by
          rw [h2', Real.sin_two_pi] at hsin; linarith
        refine ⟨pl02 π θ t, ?_, ?_⟩
        · simp only [pl02, show ¬ t ≤ π by linarith, ↓reduceIte, mem_Ioo]
          have h2pi_sub : 2 * π - π = π := by ring
          rw [h2pi_sub]
          refine ⟨by linarith [mul_pos (div_pos h2 hpi) (by linarith : 0 < t - π)], ?_⟩
          have := mul_lt_mul_of_pos_left (by linarith : t - π < π) (div_pos h2 hpi)
          rw [div_mul_cancel₀ _ hpi.ne'] at this; linarith
        · change ((uC * Circle.exp (pl02 π θ t) : Circle) : ℂ) =
            ((uC * liftPl π θ (q ⟨t, ht0, ht2⟩) : Circle) : ℂ)
          rw [hlift_q hpi hpi2]
      · rintro ⟨s, hs, rfl⟩
        let t := pl02 θ π s
        have ht_Ioo : t ∈ Ioo π (2 * π) := by
          simp only [t, pl02, show ¬ s ≤ θ by linarith [hs.1], ↓reduceIte, mem_Ioo]
          have h2pi_sub : 2 * π - π = π := by ring
          rw [h2pi_sub]
          refine ⟨by linarith [mul_pos (div_pos hpi h2) (by linarith [hs.1] : 0 < s - θ)], ?_⟩
          have := mul_lt_mul_of_pos_left (by linarith [hs.2] : s - θ < 2 * π - θ)
            (div_pos hpi h2)
          rw [div_mul_cancel₀ _ h2.ne'] at this; linarith
        have ht_Icc : t ∈ Icc 0 (2 * π) := ⟨by linarith [ht_Ioo.1], ht_Ioo.2.le⟩
        refine ⟨τ₀ (q ⟨t, ht_Icc⟩), ⟨q ⟨t, ht_Icc⟩, ?_, rfl⟩, ?_⟩
        · change ((Circle.exp t : Circle) : ℂ).im < 0
          rw [hexp_im]
          have hsin : Real.sin t = -Real.sin (t - π) := by rw [Real.sin_sub_pi]; ring
          have hpos := Real.sin_pos_of_pos_of_lt_pi
            (by linarith [ht_Ioo.1] : 0 < t - π) (by linarith [ht_Ioo.2] : t - π < π)
          linarith
        · change ((uC * liftPl π θ (q ⟨t, ht_Icc⟩) : Circle) : ℂ) = _
          rw [hlift_q hpi hpi2, hpl_inv h1 hθ_mem.2 hpi hpi2]
    rw [hEq]; exact (isConnected_Ioo hθ_mem.2).image _ (by fun_prop)
  have hsub_of_open : ∀ S : Set Circle, IsConnected (((↑) : Circle → ℂ) '' (τ₀ '' S)) →
      (∀ z ∈ S, z ≠ 1 ∧ z ≠ -1) →
      ((↑) : Circle → ℂ) '' (τ₀ '' S) ⊆ A ∨
        ((↑) : Circle → ℂ) '' (τ₀ '' S) ⊆ B := by
    intro S hS_conn hSne
    set T : Set ℂ := ((↑) : Circle → ℂ) '' (τ₀ '' S)
    have hT_sub : T ⊆ A ∪ B := by
      rintro _ ⟨w, -, rfl⟩; rw [hAB_union, mem_sphere_zero_iff_norm]; exact Circle.norm_coe w
    have hT_inter : T ∩ (A ∩ B) = ∅ := by
      rw [hAB_inter, Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨_, ⟨z, hzS, rfl⟩, rfl⟩, hu_eq | hv_eq⟩
      · exact (hSne z hzS).1 (τ₀.injective (hτ₀_1.symm ▸ Subtype.ext hu_eq))
      · exact (hSne z hzS).2 (τ₀.injective (hτ₀_neg1.symm ▸ Subtype.ext hv_eq))
    exact isPreconnected_iff_subset_of_disjoint_closed.mp hS_conn.isPreconnected
      A B hA_closed hB_closed hT_sub hT_inter
  have hnot_pair : ∀ X : Set ℂ, IsConnected X → u ∈ X → v ∈ X → ¬ X ⊆ {u, v} := by
    intro X hXc huX hvX hsub
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hXc.isPreconnected
      {u} {v} isClosed_singleton isClosed_singleton hsub
      (by ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
          rintro ⟨_, rfl, h⟩; exact huv h) with h1' | h2'
    · exact huv (mem_singleton_iff.mp (h1' hvX)).symm
    · exact huv (mem_singleton_iff.mp (h2' huX))
  have hcircle_split : ∀ z : Circle, z ∈ SposOpen ∨ z ∈ SnegOpen ∨ z = 1 ∨ z = -1 := by
    intro z
    rcases lt_trichotomy (z : ℂ).im 0 with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · right; right
      have hsq : (z : ℂ).re ^ 2 = 1 := by
        have := norm_sq_eq_re_sq_add_im_sq (z : ℂ)
        rw [Circle.norm_coe z, one_pow, heq] at this; linarith
      rcases sq_eq_one_iff.mp hsq with h1' | hm1
      · exact Or.inl (Subtype.ext (Complex.ext h1' heq))
      · exact Or.inr (Subtype.ext (Complex.ext hm1 (by simpa using heq)))
    · exact Or.inl hgt
  have huA : u ∈ A := (hAB_inter ▸ mem_insert u {v} : u ∈ A ∩ B).1
  have hvA : v ∈ A := (hAB_inter ▸ mem_insert_of_mem u rfl : v ∈ A ∩ B).1
  have huB : u ∈ B := (hAB_inter ▸ mem_insert u {v} : u ∈ A ∩ B).2
  have hvB : v ∈ B := (hAB_inter ▸ mem_insert_of_mem u rfl : v ∈ A ∩ B).2
  have hcover_open : ∀ x : ℂ, x ∈ sphere (0 : ℂ) 1 → x ∉ ({u, v} : Set ℂ) →
      x ∈ ((↑) : Circle → ℂ) '' (τ₀ '' SposOpen) ∨
      x ∈ ((↑) : Circle → ℂ) '' (τ₀ '' SnegOpen) := by
    intro x hx hxuv
    let xC : Circle := ⟨x, by simpa [Submonoid.unitSphere] using mem_sphere_zero_iff_norm.mp hx⟩
    let c : Circle := τ₀.symm xC
    have hc : τ₀ c = xC := τ₀.apply_symm_apply xC
    rcases hcircle_split c with hpos | hneg | h1' | hm1
    · exact Or.inl ⟨τ₀ c, ⟨c, hpos, rfl⟩, congrArg Subtype.val hc⟩
    · exact Or.inr ⟨τ₀ c, ⟨c, hneg, rfl⟩, congrArg Subtype.val hc⟩
    · exfalso; rw [h1'] at hc
      exact hxuv (Or.inl (congrArg Subtype.val (hc.symm.trans hτ₀_1)))
    · exfalso; rw [hm1] at hc
      exact hxuv (Or.inr (congrArg Subtype.val (hc.symm.trans hτ₀_neg1)))
  let eS : Circle ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun z ↦ ⟨(z : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe z)⟩
      invFun := fun z ↦ ⟨(z : ℂ), by simp [Submonoid.unitSphere]⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk
        (fun z ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe z))
      continuous_invFun := continuous_subtype_val.subtype_mk
        (fun z ↦ by simp [Submonoid.unitSphere]) }
  have hfinish : ∀ (τ : Circle ≃ₜ Circle), τ 1 = uC → τ (-1) = vC →
      ((↑) : Circle → ℂ) '' (τ '' SposOpen) ⊆ A →
      ((↑) : Circle → ℂ) '' (τ '' SnegOpen) ⊆ B →
      ∃ ψ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1,
        (ψ ⟨1, by simp⟩ : ℂ) = u ∧ (ψ ⟨-1, by simp⟩ : ℂ) = v ∧
        ((↑) : sphere (0 : ℂ) 1 → ℂ) ''
          (ψ '' {z : sphere (0 : ℂ) 1 | 0 ≤ (z : ℂ).im}) = A := by
    intro τ hτ1 hτm1 hsubA hsubB
    let ψ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := (eS.symm.trans τ).trans eS
    have hψ_coe :
        ∀ z : sphere (0 : ℂ) 1, (ψ z : ℂ) = (τ (eS.symm z) : ℂ) := fun _ ↦ rfl
    refine ⟨ψ, ?_, ?_, ?_⟩
    · rw [hψ_coe]; exact congrArg Subtype.val hτ1
    · rw [hψ_coe]; exact congrArg Subtype.val hτm1
    · ext x; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rw [hψ_coe]
        set c := eS.symm z
        have hc_im : 0 ≤ (c : ℂ).im := hz
        rcases hcircle_split c with hpos | hneg | h1' | hm1
        · exact hsubA ⟨τ c, ⟨c, hpos, rfl⟩, rfl⟩
        · exact absurd hneg (not_lt_of_ge hc_im)
        · rw [h1', hτ1]; exact huA
        · rw [hm1, hτm1]; exact hvA
      · intro hxA
        have hxS : x ∈ sphere (0 : ℂ) 1 := hAB_union ▸ Or.inl hxA
        let z : sphere (0 : ℂ) 1 := ψ.symm ⟨x, hxS⟩
        have hz : ψ z = ⟨x, hxS⟩ := ψ.apply_symm_apply _
        refine ⟨ψ z, ⟨z, ?_, rfl⟩, congrArg Subtype.val hz⟩
        set c := eS.symm z
        have hc : τ c = eS.symm ⟨x, hxS⟩ := by
          apply eS.injective; exact hz
        rcases hcircle_split c with hpos | hneg | h1' | hm1
        · exact le_of_lt (show 0 < (c : ℂ).im from hpos)
        · exfalso
          have hxB : x ∈ B := hsubB ⟨τ c, ⟨c, hneg, rfl⟩, congrArg Subtype.val hc⟩
          have hxuv : x = u ∨ x = v := by
            have : x ∈ A ∩ B := ⟨hxA, hxB⟩
            rwa [hAB_inter, mem_insert_iff, mem_singleton_iff] at this
          rcases hxuv with rfl | rfl
          · have : c = 1 := τ.injective (hc.trans (Subtype.ext rfl : _ = uC) |>.trans hτ1.symm)
            rw [this] at hneg; simp [SnegOpen] at hneg
          · have : c = -1 := τ.injective (hc.trans (Subtype.ext rfl : _ = vC) |>.trans hτm1.symm)
            rw [this] at hneg; simp [SnegOpen] at hneg
        · change 0 ≤ (c : ℂ).im; rw [h1']; simp
        · change 0 ≤ (c : ℂ).im; rw [hm1]; simp
  let conjC : Circle ≃ₜ Circle :=
    { toFun := fun z ↦ ⟨starRingEnd ℂ (z : ℂ), by simp [Submonoid.unitSphere]⟩
      invFun := fun z ↦ ⟨starRingEnd ℂ (z : ℂ), by simp [Submonoid.unitSphere]⟩
      left_inv := fun z ↦ Subtype.ext (Complex.conj_conj (z : ℂ))
      right_inv := fun z ↦ Subtype.ext (Complex.conj_conj (z : ℂ))
      continuous_toFun := (Complex.conjCLE.continuous.comp continuous_subtype_val).subtype_mk
        (fun z ↦ by
          change starRingEnd ℂ (z : ℂ) ∈ Submonoid.unitSphere ℂ
          simpa [Submonoid.unitSphere] using Circle.norm_coe z)
      continuous_invFun := (Complex.conjCLE.continuous.comp continuous_subtype_val).subtype_mk
        (fun z ↦ by
          change starRingEnd ℂ (z : ℂ) ∈ Submonoid.unitSphere ℂ
          simpa [Submonoid.unitSphere] using Circle.norm_coe z) }
  have hconj_coe : ∀ z : Circle, (conjC z : ℂ) = starRingEnd ℂ (z : ℂ) := fun _ ↦ rfl
  have hconj1 : conjC 1 = 1 := Subtype.ext (by rw [hconj_coe]; simp)
  have hconjm1 : conjC (-1) = -1 := Subtype.ext (by rw [hconj_coe]; simp)
  have hpos_or := hsub_of_open SposOpen hSposOpen_conn fun z hz ↦
    ⟨by rintro rfl; simp [SposOpen] at hz, by rintro rfl; simp [SposOpen] at hz⟩
  have hneg_or := hsub_of_open SnegOpen hSnegOpen_conn fun z hz ↦
    ⟨by rintro rfl; simp [SnegOpen] at hz, by rintro rfl; simp [SnegOpen] at hz⟩
  rcases hpos_or with hpA | hpB <;> rcases hneg_or with hnA | hnB
  · exfalso
    obtain ⟨x, hxB, hxuv⟩ := Set.not_subset.mp (hnot_pair B hB_conn huB hvB)
    exact hxuv (hAB_inter ▸ ⟨(hcover_open x (hAB_union ▸ Or.inr hxB) hxuv).elim
      (fun h ↦ hpA h) (fun h ↦ hnA h), hxB⟩)
  · exact hfinish τ₀ hτ₀_1 hτ₀_neg1 hpA hnB
  · refine hfinish (conjC.trans τ₀)
      (by change τ₀ (conjC 1) = uC; rw [hconj1, hτ₀_1])
      (by change τ₀ (conjC (-1)) = vC; rw [hconjm1, hτ₀_neg1])
      (by rintro x ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          refine hnA ⟨τ₀ (conjC z), ⟨conjC z, ?_, rfl⟩, rfl⟩
          change (conjC z : ℂ).im < 0
          rw [hconj_coe]; simpa [SposOpen] using hz)
      (by rintro x ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          refine hpB ⟨τ₀ (conjC z), ⟨conjC z, ?_, rfl⟩, rfl⟩
          change 0 < (conjC z : ℂ).im
          rw [hconj_coe]; simpa [SnegOpen] using hz)
  · exfalso
    obtain ⟨x, hxA, hxuv⟩ := Set.not_subset.mp (hnot_pair A hA_conn huA hvA)
    exact hxuv (hAB_inter ▸ ⟨hxA, (hcover_open x (hAB_union ▸ Or.inl hxA) hxuv).elim
      (fun h ↦ hpB h) (fun h ↦ hnB h)⟩)

/-- Homeomorphism of `ℂ` carrying `closedBall 0 1` to `filledHull (α ∪ β)`, `1 ↦ p`, `-1 ↦ q`,
the upper unit semicircle onto `α`, and the lower unit semicircle onto `β`. -/
theorem exists_homeomorph_complex_bigon_semicircles {α β : Set ℂ} {p q : ℂ}
    (hJ : IsJordanCurve (α ∪ β)) (hpq : p ≠ q) (hinter : α ∩ β = {p, q})
    (hα_cl : IsClosed α) (hβ_cl : IsClosed β)
    (hα_conn : IsConnected α) (hβ_conn : IsConnected β) :
    ∃ e : ℂ ≃ₜ ℂ,
      e '' closedBall (0 : ℂ) 1 = filledHull (α ∪ β) ∧
      e 1 = p ∧ e (-1) = q ∧
      e '' {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} = α ∧
      e '' {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0} = β := by
  obtain ⟨e₀, he₀_sph, -, he₀_ball⟩ := hJ.exists_homeomorph_image_sphere
  let A : Set ℂ := e₀.symm '' α
  let B : Set ℂ := e₀.symm '' β
  let u : ℂ := e₀.symm p
  let v : ℂ := e₀.symm q
  have hAB_union : A ∪ B = sphere (0 : ℂ) 1 := by
    rw [← Set.image_union, ← he₀_sph]; exact e₀.toEquiv.symm_image_image _
  have hAB_inter : A ∩ B = {u, v} := by
    rw [← Set.image_inter e₀.symm.injective, hinter, Set.image_pair]
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp <| hAB_union ▸ Or.inl
    (hAB_inter ▸ mem_insert u {v} : u ∈ A ∩ B).1
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp <| hAB_union ▸ Or.inl
    (hAB_inter ▸ mem_insert_of_mem u rfl : v ∈ A ∩ B).1
  obtain ⟨ψ, hψ1, hψm1, hψA⟩ := exists_sphere_homeomorph_semicircles hu hv
    (e₀.symm.injective.ne hpq) hAB_union hAB_inter
    (e₀.symm.isClosed_image.mpr hα_cl) (e₀.symm.isClosed_image.mpr hβ_cl)
    (hα_conn.image _ e₀.symm.continuous.continuousOn)
    (hβ_conn.image _ e₀.symm.continuous.continuousOn)
  let e : ℂ ≃ₜ ℂ := ψ.sphereCone.trans e₀
  have he_img : ∀ S : Set ℂ, e '' S = e₀ '' (ψ.sphereCone '' S) := fun S ↦ by
    rw [← Set.image_comp]; rfl
  have he_ball : e '' closedBall (0 : ℂ) 1 = filledHull (α ∪ β) := by
    rw [he_img, (ψ.bijOn_sphereCone_closedBall 1).image_eq, he₀_ball]
  have he_1 : e 1 = p := by
    change e₀ (ψ.sphereCone 1) = p
    rw [ψ.sphereCone_apply_coe ⟨1, by simp⟩, hψ1]; exact e₀.apply_symm_apply p
  have he_m1 : e (-1) = q := by
    change e₀ (ψ.sphereCone (-1)) = q
    rw [ψ.sphereCone_apply_coe ⟨-1, by simp⟩, hψm1]; exact e₀.apply_symm_apply q
  have he_upper : e '' {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} = α := by
    have hcone : ψ.sphereCone '' {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im} = A := by
      rw [← hψA]; ext w; simp only [mem_image, mem_ofPred_eq, Subtype.exists]; constructor
      · rintro ⟨z, ⟨hz1, hzim⟩, rfl⟩
        have hzS : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hz1
        exact ⟨(ψ ⟨z, hzS⟩ : ℂ), (ψ ⟨z, hzS⟩).2, ⟨z, hzS, hzim, rfl⟩,
          (ψ.sphereCone_apply_coe ⟨z, hzS⟩).symm⟩
      · rintro ⟨w', hw', ⟨z, hzS, hzim, hψeq⟩, rfl⟩
        refine ⟨z, ⟨mem_sphere_zero_iff_norm.mp hzS, hzim⟩, ?_⟩
        rw [ψ.sphereCone_apply_coe ⟨z, hzS⟩, hψeq]
    rw [he_img, hcone]; exact e₀.toEquiv.image_symm_image α
  have he_lower : e '' {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0} = β := by
    have he_sph : e '' sphere (0 : ℂ) 1 = α ∪ β := by
      have hs : ψ.sphereCone '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 := by
        ext w; simp only [mem_image, mem_sphere_zero_iff_norm]
        exact ⟨fun ⟨z, hz, hw⟩ ↦ by rw [← hw]; simpa using hz,
          fun hw ↦ ⟨(ψ.symm ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩ : ℂ),
            mem_sphere_zero_iff_norm.mp (ψ.symm _).2, by rw [ψ.sphereCone_apply_coe]; simp⟩⟩
      rw [he_img, hs, he₀_sph]
    ext y; constructor
    · rintro ⟨z, ⟨hz1, hzim⟩, rfl⟩
      have hy : e z ∈ α ∪ β := he_sph ▸ ⟨z, mem_sphere_zero_iff_norm.mpr hz1, rfl⟩
      rcases hy with hyα | hyβ
      · rw [← he_upper] at hyα
        obtain ⟨w, ⟨_, hwim⟩, hweq⟩ := hyα
        have him0 : z.im = 0 := le_antisymm hzim ((e.injective hweq.symm) ▸ hwim)
        have hsq : z.re ^ 2 = 1 := by
          have := norm_sq_eq_re_sq_add_im_sq z; rw [hz1, one_pow, him0] at this; linarith
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · have hz1' : z = 1 := Complex.ext h1 (by simpa using him0)
          rw [hz1', he_1]; exact (hinter ▸ mem_insert p {q} : p ∈ α ∩ β).2
        · have hzm1 : z = -1 := Complex.ext hm1 (by simpa using him0)
          rw [hzm1, he_m1]; exact (hinter ▸ mem_insert_of_mem p rfl : q ∈ α ∩ β).2
      · exact hyβ
    · intro hyβ
      have hyS : e.symm y ∈ sphere (0 : ℂ) 1 := by
        rcases (he_sph.symm ▸ Or.inr hyβ : y ∈ e '' sphere (0 : ℂ) 1) with ⟨z, hz, rfl⟩
        simpa using hz
      refine ⟨e.symm y, ⟨mem_sphere_zero_iff_norm.mp hyS, ?_⟩, e.apply_symm_apply y⟩
      by_contra hgt; push Not at hgt
      have hyα : y ∈ α := he_upper ▸
        ⟨e.symm y, ⟨mem_sphere_zero_iff_norm.mp hyS, hgt.le⟩, e.apply_symm_apply y⟩
      rcases (hinter ▸ ⟨hyα, hyβ⟩ : y ∈ ({p, q} : Set ℂ)) with rfl | rfl
      · rw [e.symm_apply_eq.mpr he_1.symm] at hgt; simp at hgt
      · rw [e.symm_apply_eq.mpr he_m1.symm] at hgt; simp at hgt
  exact ⟨e, he_ball, he_1, he_m1, he_upper, he_lower⟩

private lemma closedBall_subset_thickening_unit {r ε : ℝ} (hε : 0 < ε) (hr : r - 1 < ε) :
    closedBall (0 : ℂ) r ⊆ Metric.thickening ε (closedBall (0 : ℂ) 1) := by
  intro z hz; rw [Metric.mem_thickening_iff]
  by_cases h1 : ‖z‖ ≤ 1
  · exact ⟨z, mem_closedBall_zero_iff.mpr h1, by simpa using hε⟩
  · push Not at h1
    let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hw : w ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by linarith)]
    refine ⟨w, hw, ?_⟩
    have hsub : z - w = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z := by dsimp only [w]; push_cast; ring
    rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [inv_le_one_of_one_le₀ h1.le]),
      sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
    have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
    linarith

/-- **Complex bigon-push isotopy**: given a Jordan curve `α ∪ β` in open `U ⊆ ℂ` with
`filledHull (α ∪ β) ⊆ U` and closed connected arcs `α, β` with `α ∩ β = {p, q}`
(`p ≠ q`), there exist compact `K ⊆ U` and an ambient isotopy `Φ : AmbientIsotopy ℂ`
fixing `Kᶜ ∪ {p, q}` pointwise for all `t ∈ I` such that `Φ.finalHomeomorph '' α = β`. -/
theorem exists_ambientIsotopy_complex_bigon_push {U α β : Set ℂ} {p q : ℂ}
    (hU : IsOpen U) (hJ : IsJordanCurve (α ∪ β)) (hfill : filledHull (α ∪ β) ⊆ U)
    (hpq : p ≠ q) (hinter : α ∩ β = {p, q})
    (hα_cl : IsClosed α) (hβ_cl : IsClosed β)
    (hα_conn : IsConnected α) (hβ_conn : IsConnected β) :
    ∃ (K : Set ℂ) (Φ : AmbientIsotopy ℂ),
      IsCompact K ∧ K ⊆ U ∧
      (∀ (t : I) (z : ℂ), z ∉ K → Φ.toContinuousMap (t, z) = z) ∧
      (∀ t : I, Φ.toContinuousMap (t, p) = p ∧ Φ.toContinuousMap (t, q) = q) ∧
      Φ.finalHomeomorph '' α = β := by
  obtain ⟨e, he_ball, he_1, he_m1, he_upper, he_lower⟩ :=
    exists_homeomorph_complex_bigon_semicircles hJ hpq hinter hα_cl hβ_cl hα_conn hβ_conn
  obtain ⟨ε, hε, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open (hU.preimage e.continuous)
      fun z hz ↦ hfill (he_ball ▸ ⟨z, hz, rfl⟩)
  let r : ℝ := 1 + ε / 2
  have hr : 1 < r := by dsimp only [r]; linarith
  have hball_sub : closedBall (0 : ℂ) r ⊆ e ⁻¹' U :=
    (closedBall_subset_thickening_unit hε (by dsimp [r]; linarith)).trans hthick
  obtain ⟨Φ₀, hΦ₀_out, hΦ₀_1m1, hΦ₀_semi, -⟩ := exists_ambientIsotopy_complex_semicircle hr
  refine ⟨e '' closedBall (0 : ℂ) r, Φ₀.conj e,
    (isCompact_closedBall (0 : ℂ) r).image e.continuous,
    Set.image_subset_iff.mpr hball_sub, ?_, ?_, ?_⟩
  · intro t z hz
    have hnot : r < ‖e.symm z‖ := by
      rw [← not_le, ← mem_closedBall_zero_iff]
      exact fun h ↦ hz ⟨e.symm z, h, e.apply_symm_apply z⟩
    rw [AmbientIsotopy.conj_apply, hΦ₀_out t (e.symm z) hnot.le, e.apply_symm_apply]
  · intro t
    refine ⟨?_, ?_⟩
    · rw [AmbientIsotopy.conj_apply, e.symm_apply_eq.mpr he_1.symm, (hΦ₀_1m1 t).1, he_1]
    · rw [AmbientIsotopy.conj_apply, e.symm_apply_eq.mpr he_m1.symm, (hΦ₀_1m1 t).2, he_m1]
  · rw [AmbientIsotopy.finalHomeomorph_conj, ← he_upper, ← he_lower]
    ext y; simp only [mem_image, Homeomorph.mul_apply, Homeomorph.inv_apply]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨Φ₀.finalHomeomorph z, hΦ₀_semi ▸ ⟨z, hz, rfl⟩, by simp⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hΦ₀_semi ▸ hw
      exact ⟨e z, ⟨z, hz, rfl⟩, by simp⟩

end BigonPush

/-! ### Section 4: Radial Winding Degree `±1` of a Jordan Curve Enclosing `0` -/

section JordanWindingDegree

/-- Radial normalization of any nonzero complex number lies on `Submonoid.unitSphere ℂ`. -/
theorem norm_div_norm_mem_unitSphere {z : ℂ} (hz : z ≠ 0) :
    z / (‖z‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
  have hnorm : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]
  simpa [Submonoid.unitSphere] using hnorm

/-- Every Jordan curve `C ⊆ ℂ \ {0}` enclosing `0` has radial winding degree `±1`: for any
homeomorphism `φ : Circle ≃ₜ C`, the radial projection `u ↦ φ u / ‖φ u‖` has
`circleDegree` equal to `1` or `-1`. -/
theorem circleDegree_eq_one_or_neg_one_of_isJordanCurve_zero_mem_inside {C : Set ℂ}
    (hC : IsJordanCurve C) (h0 : (0 : ℂ) ∈ jordanInside C)
    (φ : Circle ≃ₜ C) :
    let hne : ∀ u : Circle, (φ u : ℂ) ≠ 0 := fun u h ↦
      Set.disjoint_left.mp (disjoint_jordanInside_self C) h0 (h ▸ (φ u).2)
    let f : C(Circle, Circle) :=
      ⟨fun u ↦ ⟨(φ u : ℂ) / (‖(φ u : ℂ)‖ : ℂ),
          norm_div_norm_mem_unitSphere (hne u)⟩,
        Continuous.subtype_mk
          ((continuous_subtype_val.comp φ.continuous).div
            (Complex.continuous_ofReal.comp
              (continuous_norm.comp (continuous_subtype_val.comp φ.continuous))) fun u ↦ by
            dsimp only [Function.comp_def]
            exact_mod_cast norm_ne_zero_iff.mpr (hne u))
          (fun u ↦ norm_div_norm_mem_unitSphere (hne u))⟩
    f.circleDegree = 1 ∨ f.circleDegree = -1 := by
  intro hne f
  obtain ⟨e, he0, he_sph, -, -⟩ :=
    hC.exists_homeomorph_image_sphere_of_mem (mem_jordanInside_iff.mp h0)
  have he_ne0 : ∀ z : ℂ, z ≠ 0 → e z ≠ 0 := fun z hz hez ↦
    hz (e.injective (hez.trans he0.symm))
  have hesymm_ne0 : ∀ z : ℂ, z ≠ 0 → e.symm z ≠ 0 := fun z hz hez ↦
    hz ((e.apply_symm_apply z).symm.trans (by rw [hez, he0]))
  let g : C(Circle, Circle) :=
    ⟨fun u ↦ ⟨e u / (‖e u‖ : ℂ),
        norm_div_norm_mem_unitSphere (he_ne0 u (Circle.coe_ne_zero u))⟩,
      Continuous.subtype_mk
        ((e.continuous.comp continuous_subtype_val).div
          (Complex.continuous_ofReal.comp
            (continuous_norm.comp (e.continuous.comp continuous_subtype_val)))
          fun u ↦ by
            dsimp only [Function.comp_def]
            exact_mod_cast norm_ne_zero_iff.mpr (he_ne0 u (Circle.coe_ne_zero u)))
        (fun u ↦ norm_div_norm_mem_unitSphere (he_ne0 u (Circle.coe_ne_zero u)))⟩
  let gInv : C(Circle, Circle) :=
    ⟨fun u ↦ ⟨e.symm u / (‖e.symm u‖ : ℂ),
        norm_div_norm_mem_unitSphere (hesymm_ne0 u (Circle.coe_ne_zero u))⟩,
      Continuous.subtype_mk
        ((e.symm.continuous.comp continuous_subtype_val).div
          (Complex.continuous_ofReal.comp
            (continuous_norm.comp (e.symm.continuous.comp continuous_subtype_val)))
          fun u ↦ by
            dsimp only [Function.comp_def]
            exact_mod_cast norm_ne_zero_iff.mpr (hesymm_ne0 u (Circle.coe_ne_zero u)))
        (fun u ↦ norm_div_norm_mem_unitSphere (hesymm_ne0 u (Circle.coe_ne_zero u)))⟩
  have hhom : (gInv.comp g).Homotopic (ContinuousMap.id Circle) := by
    let rad : I × Circle → ℂ := fun p ↦
      ((1 - (p.1 : ℝ) + (p.1 : ℝ) * ‖e p.2‖ : ℝ) : ℂ) * (g p.2 : ℂ)
    have hrad_ne : ∀ p : I × Circle, rad p ≠ 0 := fun ⟨t, u⟩ ↦ by
      have hn : 0 < ‖e u‖ := norm_pos_iff.mpr (he_ne0 u (Circle.coe_ne_zero u))
      have hc : 0 < 1 - (t : ℝ) + (t : ℝ) * ‖e u‖ := by
        by_cases ht : (t : ℝ) = 0
        · simp [ht]
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
          nlinarith [t.2.2]
      exact mul_ne_zero (by exact_mod_cast hc.ne') (Circle.coe_ne_zero (g u))
    have hrad_cont : Continuous rad := by dsimp only [rad]; fun_prop
    refine ⟨{
      toContinuousMap :=
        ⟨fun p ↦ ⟨e.symm (rad p) / (‖e.symm (rad p)‖ : ℂ),
            norm_div_norm_mem_unitSphere (hesymm_ne0 (rad p) (hrad_ne p))⟩,
          Continuous.subtype_mk
            ((e.symm.continuous.comp hrad_cont).div
              (Complex.continuous_ofReal.comp
                (continuous_norm.comp (e.symm.continuous.comp hrad_cont)))
              fun p ↦ by
                dsimp only [Function.comp_def]
                exact_mod_cast norm_ne_zero_iff.mpr (hesymm_ne0 (rad p) (hrad_ne p)))
            (fun p ↦ norm_div_norm_mem_unitSphere (hesymm_ne0 (rad p) (hrad_ne p)))⟩
      map_zero_left := fun u ↦ Subtype.ext <| by
        have h0' : rad (0, u) = (g u : ℂ) := by simp [rad]
        change (e.symm (rad (0, u))) / (‖e.symm (rad (0, u))‖ : ℂ) =
          (e.symm (g u)) / (‖e.symm (g u)‖ : ℂ)
        rw [h0']
      map_one_left := fun u ↦ Subtype.ext <| by
        have h1' : rad (1, u) = e u := by
          have hne' : (‖e u‖ : ℂ) ≠ 0 := by
            exact_mod_cast norm_ne_zero_iff.mpr (he_ne0 u (Circle.coe_ne_zero u))
          change (((1 - (1 : ℝ) + (1 : ℝ) * ‖e u‖ : ℝ) : ℂ) *
            (e u / (‖e u‖ : ℂ))) = e u
          simp only [sub_self, zero_add, one_mul]
          exact mul_div_cancel₀ (e u) hne'
        change (e.symm (rad (1, u))) / (‖e.symm (rad (1, u))‖ : ℂ) = (u : ℂ)
        rw [h1', e.symm_apply_apply, Circle.norm_coe, Complex.ofReal_one, div_one] }⟩
  have hdeg_mul : gInv.circleDegree * g.circleDegree = 1 := by
    rw [← ContinuousMap.circleDegree_comp, ContinuousMap.circleDegree_eq_of_homotopic hhom,
      ContinuousMap.circleDegree_id]
  have hg_unit : g.circleDegree = 1 ∨ g.circleDegree = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdeg_mul with ⟨_, hg1⟩ | ⟨_, hg1⟩
    · exact Or.inl hg1
    · exact Or.inr hg1
  have hesymm_mem : ∀ u : Circle, e.symm (φ u : ℂ) ∈ Submonoid.unitSphere ℂ := fun u ↦ by
    have hmem : (φ u : ℂ) ∈ e '' sphere (0 : ℂ) 1 := he_sph.symm ▸ (φ u).2
    rcases hmem with ⟨w, hw, hweq⟩
    rw [← hweq, e.symm_apply_apply]
    simpa [Submonoid.unitSphere] using mem_sphere_zero_iff_norm.mp hw
  have he_mem : ∀ w : Circle, e (w : ℂ) ∈ C := fun w ↦
    he_sph ▸ ⟨w, mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w), rfl⟩
  let τ : Circle ≃ₜ Circle :=
    { toFun := fun u ↦ ⟨e.symm (φ u : ℂ), hesymm_mem u⟩
      invFun := fun w ↦ φ.symm ⟨e (w : ℂ), he_mem w⟩
      left_inv := fun u ↦ by
        apply φ.injective; apply Subtype.ext
        change (φ (φ.symm ⟨e (e.symm (φ u : ℂ)),
          he_mem ⟨e.symm (φ u : ℂ), hesymm_mem u⟩⟩) : ℂ) = (φ u : ℂ)
        rw [φ.apply_symm_apply]; exact e.apply_symm_apply (φ u : ℂ)
      right_inv := fun w ↦ Subtype.ext <| by
        change e.symm (φ (φ.symm ⟨e (w : ℂ), he_mem w⟩) : ℂ) = (w : ℂ)
        rw [φ.apply_symm_apply]; exact e.symm_apply_apply (w : ℂ)
      continuous_toFun :=
        (e.symm.continuous.comp (continuous_subtype_val.comp φ.continuous)).subtype_mk hesymm_mem
      continuous_invFun :=
        φ.symm.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk he_mem) }
  have hf_eq : f = g.comp (τ : C(Circle, Circle)) := by
    ext u
    change ((φ u : ℂ) / (‖(φ u : ℂ)‖ : ℂ)) =
      (e (e.symm (φ u : ℂ))) / (‖e (e.symm (φ u : ℂ))‖ : ℂ)
    rw [e.apply_symm_apply]
  rw [hf_eq, ContinuousMap.circleDegree_comp]
  rcases hg_unit with h1 | h1 <;> rcases τ.circleDegree_eq_one_or_neg_one with h2 | h2 <;>
    simp [h1, h2]

end JordanWindingDegree

/-! ### Section 5: Open Injectivity Neighborhood of a Compact Set for Local Homeomorphisms -/

section LocalHomeomorphInjective

/-- If `p : X → Y` is a local homeomorphism into a Hausdorff space and is injective on a compact
subset `K ⊆ X`, then `p` is injective on some open neighborhood `W` of `K`. -/
theorem exists_open_nhd_injOn_of_isLocalHomeomorph_injOn_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {p : X → Y} (hp : IsLocalHomeomorph p) {K : Set X} (hK : IsCompact K)
    (hinj : Set.InjOn p K) :
    ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧ Set.InjOn p W := by
  have hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Set.InjOn p U := by
    intro x
    obtain ⟨e, hx, he⟩ := hp x
    refine ⟨e.source, e.open_source, hx, fun a ha b hb hab ↦ ?_⟩
    have ha' := congrArg e.symm (by simpa [he] using hab : e a = e b)
    rwa [e.left_inv ha, e.left_inv hb] at ha'
  choose U hU_open hxU hU_inj using hloc
  let D : Set (X × X) := (⋃ z : X, U z ×ˢ U z) ∪ {q : X × X | p q.1 ≠ p q.2}
  have hD_open : IsOpen D :=
    (isOpen_iUnion fun z ↦ (hU_open z).prod (hU_open z)).union
      (isOpen_ne_fun (hp.continuous.comp continuous_fst) (hp.continuous.comp continuous_snd))
  have hKK_sub : K ×ˢ K ⊆ D := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxy : x = y
    · subst hxy; exact Or.inl (mem_iUnion.mpr ⟨x, hxU x, hxU x⟩)
    · exact Or.inr fun hpxy ↦ hxy (hinj hx hy hpxy)
  have hstep : ∀ x ∈ K, ∃ (Vx Wx : Set X), IsOpen Vx ∧ IsOpen Wx ∧
      x ∈ Vx ∧ K ⊆ Wx ∧ Vx ×ˢ Wx ⊆ D := by
    intro x hx
    have hpair : ∀ y ∈ K,
        ∃ (A B : Set X), IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧ A ×ˢ B ⊆ D :=
      fun y hy ↦ isOpen_prod_iff.mp hD_open x y (hKK_sub ⟨hx, hy⟩)
    choose A B hAo hBo hxA hyB hAB using hpair
    let B' : K → Set X := fun y ↦ B y.1 y.2
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover B' (fun y ↦ hBo y.1 y.2)
      fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hyB y hy⟩
    refine ⟨⋂ y ∈ s, A y.1 y.2, ⋃ y ∈ s, B' y,
      isOpen_biInter_finset fun y _ ↦ hAo y.1 y.2,
      isOpen_biUnion fun y _ ↦ hBo y.1 y.2,
      mem_biInter fun y _ ↦ hxA y.1 y.2, hs, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [mem_iUnion, exists_prop] at hb
    obtain ⟨y, hys, hby⟩ := hb
    exact hAB y.1 y.2 ⟨mem_iInter₂.mp ha y hys, hby⟩
  choose Vx Wx hVxo hWxo hxVx hKWx hVW using hstep
  let V' : K → Set X := fun x ↦ Vx x.1 x.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V' (fun x ↦ hVxo x.1 x.2)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxVx x hx⟩
  let W : Set X := (⋃ x ∈ t, V' x) ∩ (⋂ x ∈ t, Wx x.1 x.2)
  have hWD : W ×ˢ W ⊆ D := by
    rintro ⟨a, b⟩ ⟨⟨ha1, _⟩, ⟨_, hb2⟩⟩
    simp only [mem_iUnion, exists_prop] at ha1
    obtain ⟨x, hxt, hax⟩ := ha1
    exact hVW x.1 x.2 ⟨hax, mem_iInter₂.mp hb2 x hxt⟩
  refine ⟨W, (isOpen_biUnion fun x _ ↦ hVxo x.1 x.2).inter
      (isOpen_biInter_finset fun x _ ↦ hWxo x.1 x.2),
    subset_inter ht (subset_iInter₂ fun x _ ↦ hKWx x.1 x.2), fun a ha b hb hab ↦ ?_⟩
  rcases hWD (mk_mem_prod ha hb) with hU | hne
  · obtain ⟨z, haz, hbz⟩ := mem_iUnion.mp hU
    exact hU_inj z haz hbz hab
  · exact (hne hab).elim

end LocalHomeomorphInjective

end TopologicalSpace
