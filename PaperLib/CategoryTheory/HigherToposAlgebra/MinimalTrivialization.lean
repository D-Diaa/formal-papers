module

public import PaperLib.CategoryTheory.HigherToposAlgebra.CellPushout
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

/-!
# Local Triviality of Minimal Kan Fibrations over Finite Bases

This module proves that the geometric realization of any minimal Kan fibration `p : E ⟶ B` over a
finite simplicial set `B` with constant vertex fiber `F` is locally trivial as a fiber bundle with
fiber `|F|`.

## Main declarations

* `SSet.exists_open_homeo_of_finite_aux`: every point of `|B|` has an open neighborhood `U` over
  which `|p|⁻¹(U)` is homeomorphic to `U × |F|` compatibly with the projection.
* `SSet.trivializationOfOpenHomeo`: packages such an open homeomorphism as a
  `Bundle.Trivialization |F| (toTop.map p)`.
-/

public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory Convexity

open scoped SSet.modelCategoryQuillen Topology

universe u

namespace SSet

section FiniteLocalTriviality

private lemma toTopPullbackHomeo_symm_fst {E B X : SSet.{u}} (p : E ⟶ B) (f : X ⟶ B)
    [X.Finite] (z : { z : |E| × |X| // toTop.map p z.1 = toTop.map f z.2 }) :
    toTop.map (pullback.fst p f) ((toTopPullbackHomeo p f).symm z) = z.1.1 := by
  have h := congrArg Prod.fst (toTopPullbackHomeo_apply p f ((toTopPullbackHomeo p f).symm z))
  rw [Homeomorph.apply_symm_apply] at h; exact h.symm

private lemma toTopPullbackHomeo_symm_snd {E B X : SSet.{u}} (p : E ⟶ B) (f : X ⟶ B)
    [X.Finite] (z : { z : |E| × |X| // toTop.map p z.1 = toTop.map f z.2 }) :
    toTop.map (pullback.snd p f) ((toTopPullbackHomeo p f).symm z) = z.1.2 := by
  have h := congrArg Prod.snd (toTopPullbackHomeo_apply p f ((toTopPullbackHomeo p f).symm z))
  rw [Homeomorph.apply_symm_apply] at h; exact h.symm

private lemma toTopPreimageHomeo_symm_fst {E B : SSet.{u}} (p : E ⟶ B) (A : B.Subcomplex)
    [A.toSSet.Finite]
    (z : { z : |E| × |A| // toTop.map p z.1 = toTop.map A.ι z.2 }) :
    toTop.map (A.preimage p).ι ((toTopPreimageHomeo p A).symm z) = z.1.1 := by
  have h := congrArg Prod.fst (toTopPreimageHomeo_apply p A ((toTopPreimageHomeo p A).symm z))
  rw [Homeomorph.apply_symm_apply] at h; exact h.symm

private lemma toTopPreimageHomeo_symm_snd {E B : SSet.{u}} (p : E ⟶ B) (A : B.Subcomplex)
    [A.toSSet.Finite]
    (z : { z : |E| × |A| // toTop.map p z.1 = toTop.map A.ι z.2 }) :
    toTop.map (preimageProj p A) ((toTopPreimageHomeo p A).symm z) = z.1.2 := by
  have h := congrArg Prod.snd (toTopPreimageHomeo_apply p A ((toTopPreimageHomeo p A).symm z))
  rw [Homeomorph.apply_symm_apply] at h; exact h.symm

/-- The punctured outer collar `r > 1/2` in `|Δ[k + 1]|`. -/
private abbrev collarOpen (k : ℕ) : Set |(Δ[k + 1] : SSet.{u})| :=
  {z | (1 / 2 : ℝ) < ‖stdSimplexDiskMap.{u} k z‖}

private lemma isOpen_collarOpen (k : ℕ) : IsOpen (collarOpen.{u} k) :=
  isOpen_lt continuous_const (continuous_stdSimplexDiskMap k).norm

private lemma exists_radialProj (k : ℕ) (z : collarOpen.{u} k) :
    (toTopStdSimplexIsoDisk.{u} (k + 1)).inv
      (ULift.up ⟨(‖stdSimplexDiskMap.{u} k z.1‖)⁻¹ • stdSimplexDiskMap.{u} k z.1, by
        have hz : (1 / 2 : ℝ) < ‖stdSimplexDiskMap.{u} k z.1‖ := z.2
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos (by linarith : 0 < ‖stdSimplexDiskMap.{u} k z.1‖),
          inv_mul_cancel₀ (by linarith : ‖stdSimplexDiskMap.{u} k z.1‖ ≠ 0)]⟩) ∈
    Set.range (toTop.map (∂Δ[k + 1].ι : (∂Δ[k + 1] : SSet.{u}) ⟶ Δ[k + 1])) := by
  have hz : (1 / 2 : ℝ) < ‖stdSimplexDiskMap.{u} k z.1‖ := z.2
  rw [← norm_stdSimplexDiskMap_eq_one_iff, stdSimplexDiskMap_apply]
  have hinv : ∀ u : TopCat.disk.{u} (k + 1),
      (toTopStdSimplexIsoDisk.{u} (k + 1)).hom
        ((toTopStdSimplexIsoDisk.{u} (k + 1)).inv u) = u := fun u ↦ by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]; rfl
  let u : TopCat.disk.{u} (k + 1) :=
    ULift.up ⟨(‖stdSimplexDiskMap.{u} k z.1‖)⁻¹ • stdSimplexDiskMap.{u} k z.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos (by linarith : 0 < ‖stdSimplexDiskMap.{u} k z.1‖),
        inv_mul_cancel₀ (by linarith : ‖stdSimplexDiskMap.{u} k z.1‖ ≠ 0)]⟩
  change ‖((toTopStdSimplexIsoDisk.{u} (k + 1)).hom
      ((toTopStdSimplexIsoDisk.{u} (k + 1)).inv u)).down.1‖ = 1
  rw [hinv u]
  change ‖(‖stdSimplexDiskMap.{u} k z.1‖)⁻¹ • stdSimplexDiskMap.{u} k z.1‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (by linarith : 0 < ‖stdSimplexDiskMap.{u} k z.1‖),
    inv_mul_cancel₀ (by linarith : ‖stdSimplexDiskMap.{u} k z.1‖ ≠ 0)]

/-- Radial projection from the outer collar `collarOpen k ⊆ |Δ[k + 1]|` onto `|∂Δ[k + 1]|`. -/
private noncomputable def radialProj (k : ℕ) (z : collarOpen.{u} k) : |(∂Δ[k + 1] : SSet.{u})| :=
  (exists_radialProj.{u} k z).choose

private lemma radialProj_spec (k : ℕ) (z : collarOpen.{u} k) :
    toTop.map ∂Δ[k + 1].ι (radialProj.{u} k z) =
      (toTopStdSimplexIsoDisk.{u} (k + 1)).inv
        (ULift.up ⟨(‖stdSimplexDiskMap.{u} k z.1‖)⁻¹ • stdSimplexDiskMap.{u} k z.1, by
          have hz : (1 / 2 : ℝ) < ‖stdSimplexDiskMap.{u} k z.1‖ := z.2
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos (by linarith : 0 < ‖stdSimplexDiskMap.{u} k z.1‖),
            inv_mul_cancel₀ (by linarith : ‖stdSimplexDiskMap.{u} k z.1‖ ≠ 0)]⟩) :=
  (exists_radialProj.{u} k z).choose_spec

private lemma continuous_radialProj (k : ℕ) : Continuous (radialProj.{u} k) := by
  have hbd_emb : Topology.IsClosedEmbedding
      (toTop.map (∂Δ[k + 1].ι : (∂Δ[k + 1] : SSet.{u}) ⟶ Δ[k + 1])) :=
    isClosedEmbedding_toTop_map_of_mono ∂Δ[k + 1].ι
  rw [hbd_emb.isInducing.continuous_iff]
  have hcomp : toTop.map ∂Δ[k + 1].ι ∘ radialProj.{u} k = fun z : collarOpen.{u} k ↦
      (toTopStdSimplexIsoDisk.{u} (k + 1)).inv
        (ULift.up ⟨(‖stdSimplexDiskMap.{u} k z.1‖)⁻¹ • stdSimplexDiskMap.{u} k z.1, _⟩) :=
    funext (radialProj_spec.{u} k)
  rw [hcomp]
  refine (toTopStdSimplexIsoDisk.{u} (k + 1)).inv.hom.continuous.comp
    (continuous_uliftUp.comp (Continuous.subtype_mk ?_ _))
  exact (((continuous_stdSimplexDiskMap k).norm.comp continuous_subtype_val).inv₀ (fun z ↦ by
    have hz : (1 / 2 : ℝ) < ‖stdSimplexDiskMap.{u} k z.1‖ := z.2
    dsimp; linarith)).smul
    ((continuous_stdSimplexDiskMap k).comp continuous_subtype_val)

private lemma mem_collarOpen_of_boundary (k : ℕ) (w : |(∂Δ[k + 1] : SSet.{u})|) :
    toTop.map ∂Δ[k + 1].ι w ∈ collarOpen.{u} k := by
  have hr1 : ‖stdSimplexDiskMap.{u} k (toTop.map ∂Δ[k + 1].ι w)‖ = 1 :=
    (norm_stdSimplexDiskMap_eq_one_iff k _).2 ⟨w, rfl⟩
  change (1 / 2 : ℝ) < ‖stdSimplexDiskMap.{u} k (toTop.map ∂Δ[k + 1].ι w)‖
  linarith

private lemma radialProj_boundary (k : ℕ) (w : |(∂Δ[k + 1] : SSet.{u})|)
    (hw : toTop.map ∂Δ[k + 1].ι w ∈ collarOpen.{u} k) :
    radialProj.{u} k ⟨toTop.map ∂Δ[k + 1].ι w, hw⟩ = w := by
  have hbd_emb : Topology.IsClosedEmbedding
      (toTop.map (∂Δ[k + 1].ι : (∂Δ[k + 1] : SSet.{u}) ⟶ Δ[k + 1])) :=
    isClosedEmbedding_toTop_map_of_mono ∂Δ[k + 1].ι
  have hr1 : ‖stdSimplexDiskMap.{u} k (toTop.map ∂Δ[k + 1].ι w)‖ = 1 :=
    (norm_stdSimplexDiskMap_eq_one_iff k _).2 ⟨w, rfl⟩
  apply hbd_emb.injective
  rw [radialProj_spec]
  apply (TopCat.homeoOfIso (toTopStdSimplexIsoDisk.{u} (k + 1))).injective
  have hinv : ∀ u : TopCat.disk.{u} (k + 1),
      (TopCat.homeoOfIso (toTopStdSimplexIsoDisk.{u} (k + 1)))
        ((toTopStdSimplexIsoDisk.{u} (k + 1)).inv u) = u := fun u ↦ by
    change (toTopStdSimplexIsoDisk.{u} (k + 1)).hom
      ((toTopStdSimplexIsoDisk.{u} (k + 1)).inv u) = u
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]; rfl
  let u : TopCat.disk.{u} (k + 1) :=
    ULift.up ⟨(‖stdSimplexDiskMap.{u} k (toTop.map ∂Δ[k + 1].ι w)‖)⁻¹ •
      stdSimplexDiskMap.{u} k (toTop.map ∂Δ[k + 1].ι w), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos (by linarith : 0 < ‖stdSimplexDiskMap.{u} k (toTop.map ∂Δ[k + 1].ι w)‖),
        inv_mul_cancel₀ (by linarith : ‖stdSimplexDiskMap.{u} k (toTop.map ∂Δ[k + 1].ι w)‖ ≠ 0)]⟩
  change (TopCat.homeoOfIso (toTopStdSimplexIsoDisk.{u} (k + 1)))
      ((toTopStdSimplexIsoDisk.{u} (k + 1)).inv u) = _
  rw [hinv u]
  apply ULift.ext; apply Subtype.ext
  change (‖stdSimplexDiskMap.{u} k (toTop.map ∂Δ[k + 1].ι w)‖)⁻¹ •
      stdSimplexDiskMap.{u} k (toTop.map ∂Δ[k + 1].ι w) =
    ((toTopStdSimplexIsoDisk.{u} (k + 1)).hom (toTop.map ∂Δ[k + 1].ι w)).down.1
  rw [← stdSimplexDiskMap_apply, hr1, inv_one, one_smul]

/-- Case 1 of finite local triviality: `b` lies in the open top cell `|B| \ |A|`. -/
private lemma exists_open_homeo_openCell {E B F : SSet.{u}} (p : E ⟶ B) (n : ℕ)
    (A : B.Subcomplex) (φ_map : (Δ[n] : SSet.{u}) ⟶ B)
    (hqB : Topology.IsQuotientMap (Sum.elim (toTop.map A.ι) (toTop.map φ_map)))
    (Ψ : |(pullback p φ_map : SSet.{u})| ≃ₜ |(Δ[n] : SSet.{u})| × |F|)
    (hΨ_fst : ∀ e_d, (Ψ e_d).1 = toTop.map (pullback.snd p φ_map) e_d)
    (hΔ_bd_iff : ∀ z : |(Δ[n] : SSet.{u})|,
      toTop.map φ_map z ∈ Set.range (toTop.map A.ι) ↔ z ∈ Set.range (toTop.map ∂Δ[n].ι))
    (hφ_inj_int : ∀ z₁ z₂ : |(Δ[n] : SSet.{u})|,
      z₁ ∉ Set.range (toTop.map ∂Δ[n].ι) → toTop.map φ_map z₁ = toTop.map φ_map z₂ → z₁ = z₂)
    (b : |B|) (hb : b ∉ Set.range (toTop.map A.ι)) :
    ∃ (U : Set |B|), IsOpen U ∧ b ∈ U ∧
      ∃ φ : ((toTop.map p) ⁻¹' U : Set |E|) ≃ₜ (U × |F|),
        ∀ x, (φ x).1.1 = toTop.map p x.1 := by
  let E_Δ : SSet.{u} := pullback p φ_map
  let p_Δ : E_Δ ⟶ Δ[n] := pullback.snd p φ_map
  let π₁ : E_Δ ⟶ E := pullback.fst p φ_map
  have hpb_Δ : IsPullback π₁ p_Δ p φ_map := IsPullback.of_hasPullback p φ_map
  let hpbTop_Δ := toTopPullbackHomeo p φ_map
  let U : Set |B| := (Set.range (toTop.map A.ι))ᶜ
  have hU_open : IsOpen U :=
    (isClosedEmbedding_toTop_map_of_mono A.ι).isClosed_range.isOpen_compl
  have hU_preA : (toTop.map A.ι) ⁻¹' U = ∅ := by ext x; simp [U]
  have hU_preΔ : (toTop.map φ_map) ⁻¹' U = (Set.range (toTop.map ∂Δ[n].ι))ᶜ := by
    ext z; simp [U, hΔ_bd_iff]
  have hφ_surj_U : ∀ y : U, ∃ z : |(Δ[n] : SSet.{u})|, toTop.map φ_map z = y.1 := by
    intro ⟨y, hy⟩
    obtain ⟨a | z, rfl⟩ := hqB.surjective y
    · exact (hy ⟨a, rfl⟩).elim
    · exact ⟨z, rfl⟩
  let hφ_homeo : ((toTop.map φ_map) ⁻¹' U : Set |(Δ[n] : SSet.{u})|) ≃ₜ U :=
    let g : ((toTop.map φ_map) ⁻¹' U : Set |(Δ[n] : SSet.{u})|) → U :=
      fun z ↦ ⟨toTop.map φ_map z.1, z.2⟩
    let ginv : U → ((toTop.map φ_map) ⁻¹' U : Set |(Δ[n] : SSet.{u})|) := fun y ↦
      ⟨(hφ_surj_U y).choose, by rw [Set.mem_preimage, (hφ_surj_U y).choose_spec]; exact y.2⟩
    have hleft : Function.LeftInverse ginv g := by
      intro z
      apply Subtype.ext
      have hz : z.1 ∉ Set.range (toTop.map ∂Δ[n].ι) := by
        change z.1 ∈ (Set.range (toTop.map ∂Δ[n].ι))ᶜ
        rw [← hU_preΔ]; exact z.2
      exact (hφ_inj_int z.1 (ginv (g z)).1 hz (hφ_surj_U (g z)).choose_spec.symm).symm
    have hright : Function.RightInverse ginv g := fun y ↦ Subtype.ext (hφ_surj_U y).choose_spec
    have hginv_cont : Continuous ginv := by
      refine continuous_of_isQuotientMap_sumElim hqB hU_open ginv ?_ ?_
      · have : IsEmpty ((toTop.map A.ι) ⁻¹' U : Set |A|) := ⟨fun x ↦ by
          rw [hU_preA] at x; exact x.2⟩
        exact continuous_of_discreteTopology
      · refine continuous_id.congr fun z ↦ (hleft z).symm
    { toFun := g
      invFun := ginv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := by
        exact ((toTop.map φ_map).hom.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := hginv_cont }
  have hφ_homeo_apply : ∀ z : ((toTop.map φ_map) ⁻¹' U : Set |(Δ[n] : SSet.{u})|),
      (hφ_homeo z).1 = toTop.map φ_map z.1 := fun _ ↦ rfl
  let hπ₁_homeo :
      ((toTop.map p_Δ) ⁻¹' ((toTop.map φ_map) ⁻¹' U) : Set |E_Δ|) ≃ₜ
        ((toTop.map p) ⁻¹' U : Set |E|) :=
    have hpre_eq : (toTop.map π₁) ⁻¹' ((toTop.map p) ⁻¹' U) =
        (toTop.map p_Δ) ⁻¹' ((toTop.map φ_map) ⁻¹' U) := by
      ext e_d
      simp only [Set.mem_preimage, ← ConcreteCategory.comp_apply, ← toTop.map_comp, hpb_Δ.w]
    let g : ((toTop.map p_Δ) ⁻¹' ((toTop.map φ_map) ⁻¹' U) : Set |E_Δ|) →
        ((toTop.map p) ⁻¹' U : Set |E|) := fun e_d ↦ ⟨toTop.map π₁ e_d.1, by
      change e_d.1 ∈ (toTop.map π₁) ⁻¹' ((toTop.map p) ⁻¹' U)
      rw [hpre_eq]; exact e_d.2⟩
    let ginv : ((toTop.map p) ⁻¹' U : Set |E|) →
        ((toTop.map p_Δ) ⁻¹' ((toTop.map φ_map) ⁻¹' U) : Set |E_Δ|) := fun e ↦
      let z := (hφ_homeo.symm ⟨toTop.map p e.1, e.2⟩).1
      have hpz : toTop.map p e.1 = toTop.map φ_map z := by
        have := congrArg Subtype.val (hφ_homeo.apply_symm_apply ⟨toTop.map p e.1, e.2⟩)
        rw [hφ_homeo_apply] at this; exact this.symm
      ⟨hpbTop_Δ.symm ⟨(e.1, z), hpz⟩, by
        change toTop.map (pullback.snd p φ_map) ((toTopPullbackHomeo p φ_map).symm _) ∈
          (toTop.map φ_map) ⁻¹' U
        rw [toTopPullbackHomeo_symm_snd]
        exact (hφ_homeo.symm ⟨toTop.map p e.1, e.2⟩).2⟩
    have hleft : Function.LeftInverse ginv g := by
      intro e_d
      apply Subtype.ext; apply hpbTop_Δ.injective; apply Subtype.ext
      rw [Homeomorph.apply_symm_apply, toTopPullbackHomeo_apply]
      ext
      · rfl
      · have h1 : (⟨toTop.map p (toTop.map π₁ e_d.1), by
            change e_d.1 ∈ (toTop.map π₁) ⁻¹' ((toTop.map p) ⁻¹' U)
            rw [hpre_eq]; exact e_d.2⟩ : U) = hφ_homeo ⟨toTop.map p_Δ e_d.1, e_d.2⟩ := by
          apply Subtype.ext
          change toTop.map p (toTop.map π₁ e_d.1) = (hφ_homeo ⟨toTop.map p_Δ e_d.1, e_d.2⟩).1
          rw [hφ_homeo_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
            ← toTop.map_comp, ← toTop.map_comp, hpb_Δ.w]
        exact congrArg Subtype.val ((congrArg hφ_homeo.symm h1).trans
          (hφ_homeo.symm_apply_apply ⟨toTop.map p_Δ e_d.1, e_d.2⟩))
    have hright : Function.RightInverse ginv g := fun e ↦
      Subtype.ext (toTopPullbackHomeo_symm_fst p φ_map _)
    have hginv_cont : Continuous ginv := by
      refine (hpbTop_Δ.symm.continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.prodMk (continuous_subtype_val.comp
          (hφ_homeo.symm.continuous.comp
            (((toTop.map p).hom.continuous.comp continuous_subtype_val).subtype_mk _))))
        _)).subtype_mk _
    { toFun := g
      invFun := ginv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := by
        exact ((toTop.map π₁).hom.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := hginv_cont }
  have hπ₁_homeo_apply :
      ∀ e_d : ((toTop.map p_Δ) ⁻¹' ((toTop.map φ_map) ⁻¹' U) : Set |E_Δ|),
        (hπ₁_homeo e_d).1 = toTop.map π₁ e_d.1 := fun _ ↦ rfl
  let Ψ_U : ((toTop.map p_Δ) ⁻¹' ((toTop.map φ_map) ⁻¹' U) : Set |E_Δ|) ≃ₜ
      (((toTop.map φ_map) ⁻¹' U : Set |(Δ[n] : SSet.{u})|) × |F|) :=
    { toFun e_d := (⟨(Ψ e_d.1).1, by rw [hΨ_fst]; exact e_d.2⟩, (Ψ e_d.1).2)
      invFun q := ⟨Ψ.symm (q.1.1, q.2), by
        rw [Set.mem_preimage, ← hΨ_fst, Homeomorph.apply_symm_apply]; exact q.1.2⟩
      left_inv e_d := Subtype.ext (by simp)
      right_inv q := by simp
      continuous_toFun := by
        refine (Continuous.subtype_mk (continuous_fst.comp (Ψ.continuous.comp
          continuous_subtype_val)) _).prodMk
          (continuous_snd.comp (Ψ.continuous.comp continuous_subtype_val))
      continuous_invFun := by
        refine Continuous.subtype_mk (Ψ.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) _ }
  let φ_U : ((toTop.map p) ⁻¹' U : Set |E|) ≃ₜ (U × |F|) :=
    (hπ₁_homeo.symm.trans Ψ_U).trans (hφ_homeo.prodCongr (Homeomorph.refl |F|))
  refine ⟨U, hU_open, hb, φ_U, fun e ↦ ?_⟩
  change (hφ_homeo ⟨(Ψ (hπ₁_homeo.symm e).1).1, _⟩).1 = toTop.map p e.1
  rw [hφ_homeo_apply]
  change toTop.map φ_map (Ψ (hπ₁_homeo.symm e).1).1 = toTop.map p e.1
  rw [hΨ_fst]
  have h2 : toTop.map φ_map (toTop.map p_Δ (hπ₁_homeo.symm e).1) =
      toTop.map p (toTop.map π₁ (hπ₁_homeo.symm e).1) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← toTop.map_comp, ← toTop.map_comp, hpb_Δ.w]
  rw [h2, ← hπ₁_homeo_apply, hπ₁_homeo.apply_symm_apply]

/-- Pointwise application of `toTop.map` along a commuting square of simplicial sets. -/
private lemma toTop_map_comm_apply {X Y Z W : SSet.{u}}
    {f : X ⟶ Y} {g : Y ⟶ W} {h : X ⟶ Z} {k : Z ⟶ W}
    (hcomm : f ≫ g = h ≫ k) (x : |X|) :
    toTop.map g (toTop.map f x) = toTop.map k (toTop.map h x) := by
  rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, hcomm,
    toTop.map_comp, ConcreteCategory.comp_apply]

/-- Case 2 (`n = 0`) of finite local triviality: attaching a disjoint 0-cell needs no gluing. -/
private lemma exists_open_homeo_zeroCell {E B F : SSet.{u}} (p : E ⟶ B)
    (A : B.Subcomplex) [A.toSSet.Finite] (φ_map : (Δ[0] : SSet.{u}) ⟶ B)
    (hqB : Topology.IsQuotientMap (Sum.elim (toTop.map A.ι) (toTop.map φ_map)))
    (hqE : Topology.IsQuotientMap
      (Sum.elim (toTop.map (A.preimage p).ι) (toTop.map (pullback.fst p φ_map))))
    (hΔ_bd_iff : ∀ z : |(Δ[0] : SSet.{u})|,
      toTop.map φ_map z ∈ Set.range (toTop.map A.ι) ↔ z ∈ Set.range (toTop.map ∂Δ[0].ι))
    (a : |A|) (W_A : Set |A|) (hW_A_open : IsOpen W_A) (haW_A : a ∈ W_A)
    (φ_A : ((toTop.map (preimageProj p A)) ⁻¹' W_A : Set |(A.preimage p : SSet.{u})|) ≃ₜ
      (W_A × |F|))
    (hφ_A : ∀ x, (φ_A x).1.1 = toTop.map (preimageProj p A) x.1) :
    ∃ (U : Set |B|), IsOpen U ∧ toTop.map A.ι a ∈ U ∧
      ∃ φ : ((toTop.map p) ⁻¹' U : Set |E|) ≃ₜ (U × |F|),
        ∀ x, (φ x).1.1 = toTop.map p x.1 := by
  let E_A : E.Subcomplex := A.preimage p
  let p_A : (E_A : SSet.{u}) ⟶ A := preimageProj p A
  have hpb_A := isPullback_preimageProj p A
  let E_Δ : SSet.{u} := pullback p φ_map
  let p_Δ : E_Δ ⟶ Δ[0] := pullback.snd p φ_map
  let π₁ : E_Δ ⟶ E := pullback.fst p φ_map
  have hpb_Δ : IsPullback π₁ p_Δ p φ_map := IsPullback.of_hasPullback p φ_map
  let hpbTop_A := toTopPreimageHomeo p A
  have hA_emb : Topology.IsClosedEmbedding (toTop.map A.ι) :=
    isClosedEmbedding_toTop_map_of_mono A.ι
  have hEA_emb : Topology.IsClosedEmbedding (toTop.map E_A.ι) :=
    isClosedEmbedding_toTop_map_of_mono E_A.ι
  have hcomm_A := toTop_map_comm_apply hpb_A.w
  have hcomm_Δ := toTop_map_comm_apply hpb_Δ.w
  have hbd0_empty : ∀ z : |(Δ[0] : SSet.{u})|,
      toTop.map φ_map z ∉ Set.range (toTop.map A.ι) := by
    intro z hz
    obtain ⟨w, _⟩ := (hΔ_bd_iff z).1 hz
    obtain ⟨τ, _, _⟩ := exists_toTopObjMk_nonDegenerate (∂Δ[0] : SSet.{u}) w
    have hmem : τ.simplex.1 ∈ (⊥ : (Δ[0] : SSet.{u}).Subcomplex).obj (op ⦋τ.dim⦌) :=
      boundary_zero ▸ τ.simplex.2
    exact hmem
  let W_B : Set |B| := toTop.map A.ι '' W_A
  have hW_B_preA : (toTop.map A.ι) ⁻¹' W_B = W_A := Set.preimage_image_eq W_A hA_emb.injective
  have hW_B_preΔ : (toTop.map φ_map) ⁻¹' W_B = ∅ := by
    ext z; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, -, hx⟩; exact hbd0_empty z ⟨x, hx⟩
  have hW_B_open : IsOpen W_B := by
    rw [← hqB.isOpen_preimage, isOpen_sum_iff]
    change IsOpen ((toTop.map A.ι) ⁻¹' W_B) ∧ IsOpen ((toTop.map φ_map) ⁻¹' W_B)
    rw [hW_B_preA, hW_B_preΔ]
    exact ⟨hW_A_open, isOpen_empty⟩
  have hpreE_B : ∀ e : |E|, toTop.map p e ∈ W_B →
      ∃ e_a : |E_A|, toTop.map E_A.ι e_a = e ∧ toTop.map p_A e_a ∈ W_A := by
    rintro e ⟨x, hxW, hx⟩
    exact ⟨hpbTop_A.symm ⟨(e, x), hx.symm⟩, toTopPreimageHomeo_symm_fst p A _,
      by rw [show toTop.map p_A (hpbTop_A.symm ⟨(e, x), hx.symm⟩) = x from
        toTopPreimageHomeo_symm_snd p A _]; exact hxW⟩
  let f_fwd : ((toTop.map p) ⁻¹' W_B : Set |E|) → W_B × |F| := fun e ↦
    let e_a := (hpreE_B e.1 e.2).choose
    let he_a := (hpreE_B e.1 e.2).choose_spec
    (⟨toTop.map A.ι (toTop.map p_A e_a), ⟨_, he_a.2, rfl⟩⟩, (φ_A ⟨e_a, he_a.2⟩).2)
  let f_inv : W_B × |F| → ((toTop.map p) ⁻¹' W_B : Set |E|) := fun y ↦
    let x := y.1.2.choose
    let hx := y.1.2.choose_spec
    ⟨toTop.map E_A.ι (φ_A.symm (⟨x, hx.1⟩, y.2)).1, by
      rw [Set.mem_preimage, hcomm_A]
      have hpA : toTop.map p_A (φ_A.symm (⟨x, hx.1⟩, y.2)).1 = x := by
        have := hφ_A (φ_A.symm (⟨x, hx.1⟩, y.2))
        rw [Homeomorph.apply_symm_apply] at this; exact this.symm
      rw [hpA, hx.2]; exact y.1.2⟩
  have hf_fwd_eq : ∀ (e_a : |E_A|) (he : toTop.map p_A e_a ∈ W_A),
      f_fwd ⟨toTop.map E_A.ι e_a, by rw [Set.mem_preimage, hcomm_A]; exact ⟨_, he, rfl⟩⟩ =
        (⟨toTop.map A.ι (toTop.map p_A e_a), ⟨_, he, rfl⟩⟩, (φ_A ⟨e_a, he⟩).2) := by
    intro e_a he
    dsimp [f_fwd]
    have hmem : toTop.map p (toTop.map E_A.ι e_a) ∈ W_B := by
      rw [hcomm_A]; exact ⟨_, he, rfl⟩
    have huniq : (hpreE_B (toTop.map E_A.ι e_a) hmem).choose = e_a :=
      hEA_emb.injective (hpreE_B (toTop.map E_A.ι e_a) hmem).choose_spec.1
    simp_rw [huniq]
  have hf_inv_eq : ∀ (x : |A|) (hx : x ∈ W_A) (t : |F|),
      (f_inv (⟨toTop.map A.ι x, ⟨x, hx, rfl⟩⟩, t)).1 =
        toTop.map E_A.ι (φ_A.symm (⟨x, hx⟩, t)).1 := by
    intro x hx t
    dsimp [f_inv]
    have huniq : (⟨x, hx, rfl⟩ : toTop.map A.ι x ∈ W_B).choose = x :=
      hA_emb.injective (⟨x, hx, rfl⟩ : toTop.map A.ι x ∈ W_B).choose_spec.2
    simp_rw [huniq]
  have hf_left : Function.LeftInverse f_inv f_fwd := by
    intro e
    obtain ⟨e_a, he1, he2⟩ := hpreE_B e.1 e.2
    apply Subtype.ext
    have he_eq : e = ⟨toTop.map E_A.ι e_a, by
        rw [Set.mem_preimage, hcomm_A]; exact ⟨_, he2, rfl⟩⟩ := Subtype.ext he1.symm
    rw [he_eq, hf_fwd_eq e_a he2, hf_inv_eq _ he2]
    congr 1
    have hpair : (⟨toTop.map p_A e_a, he2⟩, (φ_A ⟨e_a, he2⟩).2) = φ_A ⟨e_a, he2⟩ :=
      Prod.ext (Subtype.ext (hφ_A ⟨e_a, he2⟩).symm) rfl
    rw [hpair, Homeomorph.symm_apply_apply]
  have hf_right : Function.RightInverse f_inv f_fwd := by
    rintro ⟨⟨y, ⟨x, hx, rfl⟩⟩, t⟩
    have hpA : toTop.map p_A (φ_A.symm (⟨x, hx⟩, t)).1 = x := by
      have := hφ_A (φ_A.symm (⟨x, hx⟩, t))
      rw [Homeomorph.apply_symm_apply] at this; exact this.symm
    have hmem : toTop.map p_A (φ_A.symm (⟨x, hx⟩, t)).1 ∈ W_A := by rw [hpA]; exact hx
    have h2 := hf_fwd_eq (φ_A.symm (⟨x, hx⟩, t)).1 hmem
    have h1 : f_inv (⟨toTop.map A.ι x, ⟨x, hx, rfl⟩⟩, t) =
        ⟨toTop.map E_A.ι (φ_A.symm (⟨x, hx⟩, t)).1, by
          rw [Set.mem_preimage, hcomm_A]; exact ⟨_, hmem, rfl⟩⟩ := Subtype.ext (hf_inv_eq x hx t)
    rw [h1, h2]
    apply Prod.ext
    · exact Subtype.ext (congrArg (toTop.map A.ι) hpA)
    · have : (⟨(φ_A.symm (⟨x, hx⟩, t)).1, hmem⟩ :
          ((toTop.map p_A) ⁻¹' W_A : Set |E_A|)) = φ_A.symm (⟨x, hx⟩, t) := rfl
      rw [this, Homeomorph.apply_symm_apply]
  have hf_fwd_cont : Continuous f_fwd := by
    have hopen : IsOpen ((toTop.map p) ⁻¹' W_B) :=
      hW_B_open.preimage (toTop.map p).hom.continuous
    refine continuous_of_isQuotientMap_sumElim hqE hopen f_fwd ?_ ?_
    · have hcont : Continuous (fun e_a : ((toTop.map E_A.ι) ⁻¹' ((toTop.map p) ⁻¹' W_B) :
          Set |E_A|) ↦ ((⟨toTop.map A.ι (toTop.map p_A e_a.1), by
            have h := e_a.2; rw [Set.mem_preimage, Set.mem_preimage, hcomm_A] at h; exact h⟩,
            (φ_A ⟨e_a.1, by
              have h := e_a.2
              rw [Set.mem_preimage, Set.mem_preimage, hcomm_A, ← Set.mem_preimage,
                hW_B_preA] at h; exact h⟩).2) : W_B × |F|)) := by
        refine Continuous.prodMk ?_ ?_
        · exact ((toTop.map A.ι).hom.continuous.comp
            ((toTop.map p_A).hom.continuous.comp continuous_subtype_val)).subtype_mk _
        · exact continuous_snd.comp (φ_A.continuous.comp (continuous_subtype_val.subtype_mk _))
      refine hcont.congr fun e_a ↦ ?_
      have he_a : toTop.map p_A e_a.1 ∈ W_A := by
        have h := e_a.2
        rw [Set.mem_preimage, Set.mem_preimage, hcomm_A, ← Set.mem_preimage, hW_B_preA] at h
        exact h
      exact (hf_fwd_eq e_a.1 he_a).symm
    · have hempty : IsEmpty ((toTop.map π₁) ⁻¹' ((toTop.map p) ⁻¹' W_B) : Set |E_Δ|) :=
        ⟨fun e_d ↦ by
          have h := e_d.2
          rw [Set.mem_preimage, Set.mem_preimage, hcomm_Δ, ← Set.mem_preimage, hW_B_preΔ] at h
          exact h⟩
      exact continuous_of_discreteTopology
  have hf_inv_cont : Continuous f_inv := by
    have : CompactSpace |A| := sf_compactSpace_toTop_fin A
    have : CompactSpace |(Δ[0] : SSet.{u})| := sf_compactSpace_toTop_fin Δ[0]
    refine continuous_prod_of_sumElim_compact_t2 (toTop.map A.ι).hom.continuous
      (toTop.map φ_map).hom.continuous hqB.surjective hW_B_open f_inv ?_ ?_
    · have hcont : Continuous (fun q : ((toTop.map A.ι) ⁻¹' W_B : Set |A|) × |F| ↦
          (⟨toTop.map E_A.ι (φ_A.symm (⟨q.1.1, by rw [← hW_B_preA]; exact q.1.2⟩, q.2)).1, by
            rw [Set.mem_preimage, hcomm_A]
            have hpA := hφ_A (φ_A.symm (⟨q.1.1, by rw [← hW_B_preA]; exact q.1.2⟩, q.2))
            rw [Homeomorph.apply_symm_apply] at hpA; rw [← hpA]; exact q.1.2⟩ :
              ((toTop.map p) ⁻¹' W_B : Set |E|))) :=
        ((toTop.map E_A.ι).hom.continuous.comp (continuous_subtype_val.comp
          (φ_A.symm.continuous.comp
            (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
              continuous_snd)))).subtype_mk _
      refine hcont.congr fun ⟨⟨x, hx⟩, t⟩ ↦ Subtype.ext ?_
      exact (hf_inv_eq x (by rw [← hW_B_preA]; exact hx) t).symm
    · have hempty : IsEmpty (((toTop.map φ_map) ⁻¹' W_B : Set |(Δ[0] : SSet.{u})|) × |F|) :=
        ⟨fun q ↦ by rw [hW_B_preΔ] at q; exact q.1.2⟩
      exact continuous_of_discreteTopology
  refine ⟨W_B, hW_B_open, ⟨a, haW_A, rfl⟩,
    ⟨⟨f_fwd, f_inv, hf_left, hf_right⟩, hf_fwd_cont, hf_inv_cont⟩, fun e ↦ ?_⟩
  obtain ⟨e_a, he1, he2⟩ := hpreE_B e.1 e.2
  have he_eq : e = ⟨toTop.map E_A.ι e_a, by
      rw [Set.mem_preimage, hcomm_A]; exact ⟨_, he2, rfl⟩⟩ := Subtype.ext he1.symm
  rw [he_eq]
  change (f_fwd _).1.1 = _
  rw [hf_fwd_eq e_a he2]
  exact (hcomm_A e_a).symm

/-- Transition functions on `((toTop.map φ_bd) ⁻¹' W_A) × |F|` comparing the trivializations `Ψ`
(over `Δ[k + 1]`) and `φ_A` (over `W_A ⊆ |A|`) along the attaching boundary `|∂Δ[k + 1]|`. -/
private lemma exists_collar_transition {E B F : SSet.{u}} (p : E ⟶ B) (k : ℕ)
    (A : B.Subcomplex) [A.toSSet.Finite]
    (φ_bd : (∂Δ[k + 1] : SSet.{u}) ⟶ A) (φ_map : (Δ[k + 1] : SSet.{u}) ⟶ B)
    (hφ_bd : ∂Δ[k + 1].ι ≫ φ_map = φ_bd ≫ A.ι)
    (Ψ : |(pullback p φ_map : SSet.{u})| ≃ₜ |(Δ[k + 1] : SSet.{u})| × |F|)
    (hΨ_fst : ∀ e_d, (Ψ e_d).1 = toTop.map (pullback.snd p φ_map) e_d)
    (W_A : Set |A|)
    (φ_A : ((toTop.map (preimageProj p A)) ⁻¹' W_A : Set |(A.preimage p : SSet.{u})|) ≃ₜ
      (W_A × |F|))
    (hφ_A : ∀ x, (φ_A x).1.1 = toTop.map (preimageProj p A) x.1) :
    ∃ (θ θ_inv : ((toTop.map φ_bd) ⁻¹' W_A : Set |(∂Δ[k + 1] : SSet.{u})|) × |F| → |F|),
      Continuous θ ∧ Continuous θ_inv ∧
      (∀ w t, θ_inv (w, θ (w, t)) = t) ∧
      (∀ w t', θ (w, θ_inv (w, t')) = t') ∧
      (∀ (w : ((toTop.map φ_bd) ⁻¹' W_A : Set |(∂Δ[k + 1] : SSet.{u})|))
          (e_a : |(A.preimage p : SSet.{u})|) (he_a : toTop.map (preimageProj p A) e_a ∈ W_A)
          (e_d : |(pullback p φ_map : SSet.{u})|),
          toTop.map (A.preimage p).ι e_a = toTop.map (pullback.fst p φ_map) e_d →
          toTop.map (pullback.snd p φ_map) e_d = toTop.map ∂Δ[k + 1].ι w.1 →
          toTop.map (preimageProj p A) e_a = toTop.map φ_bd w.1 →
          (φ_A ⟨e_a, he_a⟩).2 = θ (w, (Ψ e_d).2)) ∧
      (∀ (w : ((toTop.map φ_bd) ⁻¹' W_A : Set |(∂Δ[k + 1] : SSet.{u})|)) (t' : |F|),
          toTop.map (A.preimage p).ι (φ_A.symm (⟨toTop.map φ_bd w.1, w.2⟩, t')).1 =
            toTop.map (pullback.fst p φ_map)
              (Ψ.symm (toTop.map ∂Δ[k + 1].ι w.1, θ_inv (w, t')))) := by
  let E_A : E.Subcomplex := A.preimage p
  let p_A : (E_A : SSet.{u}) ⟶ A := preimageProj p A
  have hpb_A := isPullback_preimageProj p A
  let E_Δ : SSet.{u} := pullback p φ_map
  let p_Δ : E_Δ ⟶ Δ[k + 1] := pullback.snd p φ_map
  let π₁ : E_Δ ⟶ E := pullback.fst p φ_map
  have hpb_Δ : IsPullback π₁ p_Δ p φ_map := IsPullback.of_hasPullback p φ_map
  let hpbTop_Δ := toTopPullbackHomeo p φ_map
  let hpbTop_A := toTopPreimageHomeo p A
  have hcomm_A := toTop_map_comm_apply hpb_A.w
  have hcomm_Δ := toTop_map_comm_apply hpb_Δ.w
  have hcomm_bd := toTop_map_comm_apply hφ_bd
  let U_bd : Set |(∂Δ[k + 1] : SSet.{u})| := (toTop.map φ_bd) ⁻¹' W_A
  let liftToA : U_bd × |F| → ((toTop.map p_A) ⁻¹' W_A : Set |E_A|) := fun ⟨⟨w, hw⟩, t⟩ ↦
    let e_d := Ψ.symm (toTop.map ∂Δ[k + 1].ι w, t)
    have hp_ed : toTop.map p (toTop.map π₁ e_d) = toTop.map A.ι (toTop.map φ_bd w) := by
      rw [hcomm_Δ, ← hΨ_fst e_d, Homeomorph.apply_symm_apply, hcomm_bd]
    let e_a := hpbTop_A.symm ⟨(toTop.map π₁ e_d, toTop.map φ_bd w), hp_ed⟩
    ⟨e_a, by
      change toTop.map (preimageProj p A) ((toTopPreimageHomeo p A).symm _) ∈ W_A
      rw [toTopPreimageHomeo_symm_snd]; exact hw⟩
  let liftToΔ : U_bd × |F| → |E_Δ| := fun ⟨⟨w, hw⟩, t'⟩ ↦
    let e_a := (φ_A.symm (⟨toTop.map φ_bd w, hw⟩, t')).1
    have hp_ea : toTop.map p (toTop.map E_A.ι e_a) =
        toTop.map φ_map (toTop.map ∂Δ[k + 1].ι w) := by
      rw [hcomm_A]
      have hpa : toTop.map p_A e_a = toTop.map φ_bd w := by
        have := hφ_A (φ_A.symm (⟨toTop.map φ_bd w, hw⟩, t'))
        rw [Homeomorph.apply_symm_apply] at this; exact this.symm
      rw [hpa, hcomm_bd]
    hpbTop_Δ.symm ⟨(toTop.map E_A.ι e_a, toTop.map ∂Δ[k + 1].ι w), hp_ea⟩
  let θ : U_bd × |F| → |F| := fun q ↦ (φ_A (liftToA q)).2
  let θ_inv : U_bd × |F| → |F| := fun q ↦ (Ψ (liftToΔ q)).2
  have hθ_cont : Continuous θ := by
    refine continuous_snd.comp (φ_A.continuous.comp (Continuous.subtype_mk ?_ _))
    refine hpbTop_A.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    refine Continuous.prodMk ?_
      ((toTop.map φ_bd).hom.continuous.comp (continuous_subtype_val.comp continuous_fst))
    exact (toTop.map π₁).hom.continuous.comp (Ψ.symm.continuous.comp
      (((toTop.map ∂Δ[k + 1].ι).hom.continuous.comp
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
  have hθ_inv_cont : Continuous θ_inv := by
    refine continuous_snd.comp (Ψ.continuous.comp
      (hpbTop_Δ.symm.continuous.comp (Continuous.subtype_mk ?_ _)))
    refine Continuous.prodMk ?_
      ((toTop.map ∂Δ[k + 1].ι).hom.continuous.comp
        (continuous_subtype_val.comp continuous_fst))
    refine (toTop.map E_A.ι).hom.continuous.comp (continuous_subtype_val.comp
      (φ_A.symm.continuous.comp ?_))
    exact (((toTop.map φ_bd).hom.continuous.comp
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd
  have hθ_left : ∀ (w : U_bd) (t : |F|), θ_inv (w, θ (w, t)) = t := by
    intro ⟨w, hw⟩ t
    let e_d : |E_Δ| := Ψ.symm (toTop.map ∂Δ[k + 1].ι w, t)
    let e_a_sub : ((toTop.map p_A) ⁻¹' W_A : Set |E_A|) := liftToA (⟨w, hw⟩, t)
    have he_a_fst : toTop.map E_A.ι e_a_sub.1 = toTop.map π₁ e_d :=
      toTopPreimageHomeo_symm_fst p A _
    have he_a_snd : toTop.map p_A e_a_sub.1 = toTop.map φ_bd w :=
      toTopPreimageHomeo_symm_snd p A _
    have hpair : (⟨toTop.map φ_bd w, hw⟩, θ (⟨w, hw⟩, t)) = φ_A e_a_sub :=
      Prod.ext (Subtype.ext (he_a_snd.symm.trans (hφ_A e_a_sub).symm)) rfl
    have hsymm : (φ_A.symm (⟨toTop.map φ_bd w, hw⟩, θ (⟨w, hw⟩, t))).1 = e_a_sub.1 := by
      rw [hpair, Homeomorph.symm_apply_apply]
    have hed_eq : liftToΔ (⟨w, hw⟩, θ (⟨w, hw⟩, t)) = e_d := by
      apply hpbTop_Δ.injective; apply Subtype.ext
      rw [toTopPullbackHomeo_apply, toTopPullbackHomeo_apply]
      ext
      · change toTop.map (pullback.fst p φ_map) ((toTopPullbackHomeo p φ_map).symm _) = _
        rw [toTopPullbackHomeo_symm_fst]
        exact (congrArg (toTop.map E_A.ι) hsymm).trans he_a_fst
      · change toTop.map (pullback.snd p φ_map) ((toTopPullbackHomeo p φ_map).symm _) = _
        rw [toTopPullbackHomeo_symm_snd]
        change toTop.map ∂Δ[k + 1].ι w = toTop.map p_Δ e_d
        rw [← hΨ_fst e_d, Homeomorph.apply_symm_apply]
    change (Ψ (liftToΔ (⟨w, hw⟩, θ (⟨w, hw⟩, t)))).2 = t
    rw [hed_eq, Homeomorph.apply_symm_apply]
  have hθ_right : ∀ (w : U_bd) (t' : |F|), θ (w, θ_inv (w, t')) = t' := by
    intro ⟨w, hw⟩ t'
    let e_a_sub := φ_A.symm (⟨toTop.map φ_bd w, hw⟩, t')
    let e_d : |E_Δ| := liftToΔ (⟨w, hw⟩, t')
    have hed_fst : toTop.map π₁ e_d = toTop.map E_A.ι e_a_sub.1 :=
      toTopPullbackHomeo_symm_fst p φ_map _
    have hed_snd : toTop.map p_Δ e_d = toTop.map ∂Δ[k + 1].ι w :=
      toTopPullbackHomeo_symm_snd p φ_map _
    have hΨ_ed : Ψ.symm (toTop.map ∂Δ[k + 1].ι w, θ_inv (⟨w, hw⟩, t')) = e_d := by
      have : (toTop.map ∂Δ[k + 1].ι w, (Ψ e_d).2) = Ψ e_d :=
        Prod.ext (by rw [← hed_snd, hΨ_fst]) rfl
      exact (congrArg Ψ.symm this).trans (Homeomorph.symm_apply_apply Ψ e_d)
    have hea_eq : liftToA (⟨w, hw⟩, θ_inv (⟨w, hw⟩, t')) = e_a_sub := by
      apply Subtype.ext; apply hpbTop_A.injective; apply Subtype.ext
      rw [toTopPreimageHomeo_apply, toTopPreimageHomeo_apply]
      ext
      · change toTop.map (A.preimage p).ι ((toTopPreimageHomeo p A).symm _) = _
        rw [toTopPreimageHomeo_symm_fst]
        exact (congrArg (toTop.map π₁) hΨ_ed).trans hed_fst
      · change toTop.map (preimageProj p A) ((toTopPreimageHomeo p A).symm _) = _
        rw [toTopPreimageHomeo_symm_snd]
        have := hφ_A e_a_sub
        rw [Homeomorph.apply_symm_apply] at this; exact this
    change (φ_A (liftToA (⟨w, hw⟩, θ_inv (⟨w, hw⟩, t')))).2 = t'
    rw [hea_eq, Homeomorph.apply_symm_apply]
  have hθ_spec : ∀ (w : U_bd) (e_a : |E_A|) (he_a : toTop.map p_A e_a ∈ W_A) (e_d : |E_Δ|),
      toTop.map E_A.ι e_a = toTop.map π₁ e_d →
      toTop.map p_Δ e_d = toTop.map ∂Δ[k + 1].ι w.1 →
      toTop.map p_A e_a = toTop.map φ_bd w.1 →
      (φ_A ⟨e_a, he_a⟩).2 = θ (w, (Ψ e_d).2) := by
    intro ⟨w, hw⟩ e_a he_a e_d heq hpΔ hpA
    have hΨ_ed : Ψ.symm (toTop.map ∂Δ[k + 1].ι w, (Ψ e_d).2) = e_d := by
      have : (toTop.map ∂Δ[k + 1].ι w, (Ψ e_d).2) = Ψ e_d :=
        Prod.ext (by rw [← hpΔ, hΨ_fst]) rfl
      exact (congrArg Ψ.symm this).trans (Homeomorph.symm_apply_apply Ψ e_d)
    have hea_eq : liftToA (⟨w, hw⟩, (Ψ e_d).2) = ⟨e_a, he_a⟩ := by
      apply Subtype.ext; apply hpbTop_A.injective; apply Subtype.ext
      rw [toTopPreimageHomeo_apply, toTopPreimageHomeo_apply]
      ext
      · change toTop.map (A.preimage p).ι ((toTopPreimageHomeo p A).symm _) = _
        rw [toTopPreimageHomeo_symm_fst]
        exact (congrArg (toTop.map π₁) hΨ_ed).trans heq.symm
      · change toTop.map (preimageProj p A) ((toTopPreimageHomeo p A).symm _) = _
        rw [toTopPreimageHomeo_symm_snd]
        exact hpA.symm
    exact congrArg (fun x ↦ (φ_A x).2) hea_eq.symm
  have hθ_inv_spec : ∀ (w : U_bd) (t' : |F|),
      toTop.map E_A.ι (φ_A.symm (⟨toTop.map φ_bd w.1, w.2⟩, t')).1 =
        toTop.map π₁ (Ψ.symm (toTop.map ∂Δ[k + 1].ι w.1, θ_inv (w, t'))) := by
    intro ⟨w, hw⟩ t'
    let e_a_sub := φ_A.symm (⟨toTop.map φ_bd w, hw⟩, t')
    let e_d : |E_Δ| := liftToΔ (⟨w, hw⟩, t')
    have hed_fst : toTop.map π₁ e_d = toTop.map E_A.ι e_a_sub.1 :=
      toTopPullbackHomeo_symm_fst p φ_map _
    have hed_snd : toTop.map p_Δ e_d = toTop.map ∂Δ[k + 1].ι w :=
      toTopPullbackHomeo_symm_snd p φ_map _
    have hΨ_ed : Ψ.symm (toTop.map ∂Δ[k + 1].ι w, θ_inv (⟨w, hw⟩, t')) = e_d := by
      have : (toTop.map ∂Δ[k + 1].ι w, (Ψ e_d).2) = Ψ e_d :=
        Prod.ext (by rw [← hed_snd, hΨ_fst]) rfl
      exact (congrArg Ψ.symm this).trans (Homeomorph.symm_apply_apply Ψ e_d)
    rw [hΨ_ed, hed_fst]
  exact ⟨θ, θ_inv, hθ_cont, hθ_inv_cont, hθ_left, hθ_right, hθ_spec, hθ_inv_spec⟩

/-- Case 2 (`n = k + 1`) of finite local triviality: radial collar gluing along `|∂Δ[k + 1]|`. -/
private lemma exists_open_homeo_collar {E B F : SSet.{u}} (p : E ⟶ B) (k : ℕ)
    (A : B.Subcomplex) [A.toSSet.Finite]
    (φ_bd : (∂Δ[k + 1] : SSet.{u}) ⟶ A) (φ_map : (Δ[k + 1] : SSet.{u}) ⟶ B)
    (hφ_bd : ∂Δ[k + 1].ι ≫ φ_map = φ_bd ≫ A.ι)
    (hqB : Topology.IsQuotientMap (Sum.elim (toTop.map A.ι) (toTop.map φ_map)))
    (hqE : Topology.IsQuotientMap
      (Sum.elim (toTop.map (A.preimage p).ι) (toTop.map (pullback.fst p φ_map))))
    (Ψ : |(pullback p φ_map : SSet.{u})| ≃ₜ |(Δ[k + 1] : SSet.{u})| × |F|)
    (hΨ_fst : ∀ e_d, (Ψ e_d).1 = toTop.map (pullback.snd p φ_map) e_d)
    (hΔ_bd_iff : ∀ z : |(Δ[k + 1] : SSet.{u})|,
      toTop.map φ_map z ∈ Set.range (toTop.map A.ι) ↔ z ∈ Set.range (toTop.map ∂Δ[k + 1].ι))
    (hφ_inj_int : ∀ z₁ z₂ : |(Δ[k + 1] : SSet.{u})|,
      z₁ ∉ Set.range (toTop.map ∂Δ[k + 1].ι) →
        toTop.map φ_map z₁ = toTop.map φ_map z₂ → z₁ = z₂)
    (a : |A|) (W_A : Set |A|) (hW_A_open : IsOpen W_A) (haW_A : a ∈ W_A)
    (φ_A : ((toTop.map (preimageProj p A)) ⁻¹' W_A : Set |(A.preimage p : SSet.{u})|) ≃ₜ
      (W_A × |F|))
    (hφ_A : ∀ x, (φ_A x).1.1 = toTop.map (preimageProj p A) x.1) :
    ∃ (U : Set |B|), IsOpen U ∧ toTop.map A.ι a ∈ U ∧
      ∃ φ : ((toTop.map p) ⁻¹' U : Set |E|) ≃ₜ (U × |F|),
        ∀ x, (φ x).1.1 = toTop.map p x.1 := by
  classical
  let E_A : E.Subcomplex := A.preimage p
  let p_A : (E_A : SSet.{u}) ⟶ A := preimageProj p A
  have hpb_A := isPullback_preimageProj p A
  let E_Δ : SSet.{u} := pullback p φ_map
  let p_Δ : E_Δ ⟶ Δ[k + 1] := pullback.snd p φ_map
  let π₁ : E_Δ ⟶ E := pullback.fst p φ_map
  have hpb_Δ : IsPullback π₁ p_Δ p φ_map := IsPullback.of_hasPullback p φ_map
  let hpbTop_Δ := toTopPullbackHomeo p φ_map
  let hpbTop_A := toTopPreimageHomeo p A
  have hA_emb : Topology.IsClosedEmbedding (toTop.map A.ι) :=
    isClosedEmbedding_toTop_map_of_mono A.ι
  have hEA_emb : Topology.IsClosedEmbedding (toTop.map E_A.ι) :=
    isClosedEmbedding_toTop_map_of_mono E_A.ι
  have hcomm_A := toTop_map_comm_apply hpb_A.w
  have hcomm_Δ := toTop_map_comm_apply hpb_Δ.w
  have hcomm_bd := toTop_map_comm_apply hφ_bd
  obtain ⟨θ, θ_inv, hθ_cont, hθ_inv_cont, hθ_left, hθ_right, hθ_spec, hθ_inv_spec⟩ :=
    exists_collar_transition p k A φ_bd φ_map hφ_bd Ψ hΨ_fst W_A φ_A hφ_A
  let U_bd : Set |(∂Δ[k + 1] : SSet.{u})| := (toTop.map φ_bd) ⁻¹' W_A
  -- Collar `C ⊆ |Δ[k + 1]|` and saturated open neighborhood `W_B ⊆ |B|`.
  let C : Set |(Δ[k + 1] : SSet.{u})| :=
    {z | ∃ hz : z ∈ collarOpen.{u} k, toTop.map φ_bd (radialProj.{u} k ⟨z, hz⟩) ∈ W_A}
  have hC_open : IsOpen C := by
    have hsub : IsOpen ((fun z : collarOpen.{u} k ↦ toTop.map φ_bd (radialProj.{u} k z)) ⁻¹' W_A) :=
      hW_A_open.preimage ((toTop.map φ_bd).hom.continuous.comp (continuous_radialProj k))
    have hEq : C = Subtype.val ''
        ((fun z : collarOpen.{u} k ↦ toTop.map φ_bd (radialProj.{u} k z)) ⁻¹' W_A) := by
      ext z; simp [C]
    rw [hEq]; exact (isOpen_collarOpen k).isOpenMap_subtype_val _ hsub
  let W_B : Set |B| :=
    {y | (∀ x : |A|, toTop.map A.ι x = y → x ∈ W_A) ∧
         (∀ z : |(Δ[k + 1] : SSet.{u})|, toTop.map φ_map z = y → z ∈ C)}
  have hW_B_preA : (toTop.map A.ι) ⁻¹' W_B = W_A := by
    ext x
    constructor
    · intro hx; exact hx.1 x rfl
    · intro hx
      refine ⟨fun x' hx' ↦ by rwa [hA_emb.injective hx'], fun z hz ↦ ?_⟩
      obtain ⟨w, rfl⟩ := (hΔ_bd_iff z).1 ⟨x, hz.symm⟩
      have hφw : toTop.map φ_bd w = x := hA_emb.injective ((hcomm_bd w).symm.trans hz)
      have hwO := mem_collarOpen_of_boundary k w
      exact ⟨hwO, by rw [radialProj_boundary k w hwO, hφw]; exact hx⟩
  have hW_B_preΔ : (toTop.map φ_map) ⁻¹' W_B = C := by
    ext z
    constructor
    · intro hz; exact hz.2 z rfl
    · intro hz
      refine ⟨fun x hx ↦ ?_, fun z' hz' ↦ ?_⟩
      · obtain ⟨w, rfl⟩ := (hΔ_bd_iff z).1 ⟨x, hx⟩
        have hφw : toTop.map φ_bd w = x := hA_emb.injective ((hcomm_bd w).symm.trans hx.symm)
        rcases hz with ⟨hzO, hW⟩
        rw [radialProj_boundary k w hzO, hφw] at hW; exact hW
      · by_cases hz_bd : z ∈ Set.range (toTop.map ∂Δ[k + 1].ι)
        · obtain ⟨w, rfl⟩ := hz_bd
          have hφ_in_A : toTop.map φ_map z' ∈ Set.range (toTop.map A.ι) := by
            rw [hz']; exact (hΔ_bd_iff _).2 ⟨w, rfl⟩
          obtain ⟨w', rfl⟩ := (hΔ_bd_iff z').1 hφ_in_A
          have hφw_eq : toTop.map φ_bd w' = toTop.map φ_bd w :=
            hA_emb.injective (by rw [← hcomm_bd w', ← hcomm_bd w, hz'])
          have hw'O := mem_collarOpen_of_boundary k w'
          rcases hz with ⟨hzO, hW⟩
          rw [radialProj_boundary k w hzO] at hW
          exact ⟨hw'O, by rw [radialProj_boundary k w' hw'O, hφw_eq]; exact hW⟩
        · rw [← hφ_inj_int z z' hz_bd hz'.symm]; exact hz
  have hW_B_open : IsOpen W_B := by
    rw [← hqB.isOpen_preimage, isOpen_sum_iff]
    change IsOpen ((toTop.map A.ι) ⁻¹' W_B) ∧ IsOpen ((toTop.map φ_map) ⁻¹' W_B)
    rw [hW_B_preA, hW_B_preΔ]
    exact ⟨hW_A_open, hC_open⟩
  have hbW_B : toTop.map A.ι a ∈ W_B := by
    rw [← Set.mem_preimage, hW_B_preA]; exact haW_A
  have hE_decomp : ∀ e : |E|, toTop.map p e ∈ W_B →
      (∃ e_a : |E_A|, toTop.map E_A.ι e_a = e ∧ toTop.map p_A e_a ∈ W_A) ∨
      (∃ e_d : |E_Δ|, toTop.map π₁ e_d = e ∧ toTop.map p_Δ e_d ∈ C) := by
    intro e he
    obtain ⟨a_e | d_e, rfl⟩ := hqE.surjective e
    · exact Or.inl ⟨a_e, rfl, by
        rw [← hW_B_preA, Set.mem_preimage, ← hcomm_A]; exact he⟩
    · exact Or.inr ⟨d_e, rfl, by
        rw [← hW_B_preΔ, Set.mem_preimage, ← hcomm_Δ]; exact he⟩
  have hcompat_fwd : ∀ (e_a : |E_A|) (he_a : toTop.map p_A e_a ∈ W_A)
      (e_d : |E_Δ|) (he_d : toTop.map p_Δ e_d ∈ C),
      toTop.map E_A.ι e_a = toTop.map π₁ e_d →
      (φ_A ⟨e_a, he_a⟩).2 =
        θ (⟨radialProj.{u} k ⟨toTop.map p_Δ e_d, he_d.1⟩, he_d.2⟩, (Ψ e_d).2) := by
    intro e_a he_a e_d he_d heq
    have hp_eq : toTop.map φ_map (toTop.map p_Δ e_d) = toTop.map A.ι (toTop.map p_A e_a) := by
      rw [← hcomm_Δ, ← heq, hcomm_A]
    obtain ⟨w, hw⟩ := (hΔ_bd_iff (toTop.map p_Δ e_d)).1 ⟨toTop.map p_A e_a, hp_eq.symm⟩
    have hφw : toTop.map φ_bd w = toTop.map p_A e_a :=
      hA_emb.injective ((hcomm_bd w).symm.trans (by rw [hw, hp_eq]))
    have hw_mem : toTop.map φ_bd w ∈ W_A := by rw [hφw]; exact he_a
    have hwO := mem_collarOpen_of_boundary k w
    have hrad_eq : radialProj.{u} k ⟨toTop.map p_Δ e_d, he_d.1⟩ = w := by
      have : (⟨toTop.map p_Δ e_d, he_d.1⟩ : collarOpen.{u} k) =
          ⟨toTop.map ∂Δ[k + 1].ι w, hwO⟩ := Subtype.ext hw.symm
      rw [this, radialProj_boundary k w hwO]
    have hU_eq : (⟨radialProj.{u} k ⟨toTop.map p_Δ e_d, he_d.1⟩, he_d.2⟩ : U_bd) =
        ⟨w, hw_mem⟩ := Subtype.ext hrad_eq
    rw [hU_eq]
    exact hθ_spec ⟨w, hw_mem⟩ e_a he_a e_d heq hw.symm hφw.symm
  have hcompat_Δ : ∀ (e_d e_d' : |E_Δ|) (he_d : toTop.map p_Δ e_d ∈ C)
      (he_d' : toTop.map p_Δ e_d' ∈ C),
      toTop.map π₁ e_d = toTop.map π₁ e_d' →
      θ (⟨radialProj.{u} k ⟨toTop.map p_Δ e_d, he_d.1⟩, he_d.2⟩, (Ψ e_d).2) =
        θ (⟨radialProj.{u} k ⟨toTop.map p_Δ e_d', he_d'.1⟩, he_d'.2⟩, (Ψ e_d').2) := by
    intro e_d e_d' he_d he_d' heq
    have hp_eq : toTop.map φ_map (toTop.map p_Δ e_d) = toTop.map φ_map (toTop.map p_Δ e_d') := by
      rw [← hcomm_Δ, ← hcomm_Δ, heq]
    by_cases hbd : toTop.map p_Δ e_d ∈ Set.range (toTop.map ∂Δ[k + 1].ι)
    · obtain ⟨a_pt, ha_pt⟩ := (hΔ_bd_iff _).2 hbd
      have hp_e : toTop.map p (toTop.map π₁ e_d) = toTop.map A.ι a_pt := by
        rw [hcomm_Δ, ha_pt.symm]
      let e_a := hpbTop_A.symm ⟨(toTop.map π₁ e_d, a_pt), hp_e⟩
      have he_a_fst : toTop.map E_A.ι e_a = toTop.map π₁ e_d :=
        toTopPreimageHomeo_symm_fst p A _
      have he_a_snd : toTop.map p_A e_a = a_pt :=
        toTopPreimageHomeo_symm_snd p A _
      have he_a_W : toTop.map p_A e_a ∈ W_A := by
        rw [he_a_snd, ← hW_B_preA, Set.mem_preimage, ha_pt]
        rw [← hW_B_preΔ] at he_d; exact he_d
      have h1 := hcompat_fwd e_a he_a_W e_d he_d he_a_fst
      have h2 := hcompat_fwd e_a he_a_W e_d' he_d' (he_a_fst.trans heq)
      exact h1.symm.trans h2
    · have hz_eq : toTop.map p_Δ e_d = toTop.map p_Δ e_d' := hφ_inj_int _ _ hbd hp_eq
      have hed_eq : e_d = e_d' := by
        apply hpbTop_Δ.injective; apply Subtype.ext
        rw [toTopPullbackHomeo_apply, toTopPullbackHomeo_apply, heq, hz_eq]
      subst hed_eq; rfl
  let f_fwd : ((toTop.map p) ⁻¹' W_B : Set |E|) → W_B × |F| := fun e ↦
    (⟨toTop.map p e.1, e.2⟩,
      if hA : ∃ e_a : |E_A|, toTop.map E_A.ι e_a = e.1 ∧ toTop.map p_A e_a ∈ W_A then
        (φ_A ⟨hA.choose, hA.choose_spec.2⟩).2
      else
        let hD := (hE_decomp e.1 e.2).resolve_left hA
        θ (⟨radialProj.{u} k ⟨toTop.map p_Δ hD.choose, hD.choose_spec.2.1⟩,
          hD.choose_spec.2.2⟩, (Ψ hD.choose).2))
  have hf_fwd_A : ∀ (e_a : |E_A|) (he_a : toTop.map p_A e_a ∈ W_A),
      f_fwd ⟨toTop.map E_A.ι e_a, by
        rw [Set.mem_preimage, hcomm_A, ← Set.mem_preimage, hW_B_preA]; exact he_a⟩ =
        (⟨toTop.map A.ι (toTop.map p_A e_a), by
          rw [← Set.mem_preimage, hW_B_preA]; exact he_a⟩, (φ_A ⟨e_a, he_a⟩).2) := by
    intro e_a he_a
    apply Prod.ext
    · exact Subtype.ext (hcomm_A e_a)
    · dsimp [f_fwd]
      have hex : ∃ e_a' : |E_A|, toTop.map E_A.ι e_a' = toTop.map E_A.ι e_a ∧
          toTop.map p_A e_a' ∈ W_A := ⟨e_a, rfl, he_a⟩
      rw [dite_eq_left hex]
      have huniq : hex.choose = e_a := hEA_emb.injective hex.choose_spec.1
      exact congrArg (fun x ↦ (φ_A x).2) (Subtype.ext huniq)
  have hf_fwd_Δ : ∀ (e_d : |E_Δ|) (he_d : toTop.map p_Δ e_d ∈ C),
      f_fwd ⟨toTop.map π₁ e_d, by
        rw [Set.mem_preimage, hcomm_Δ, ← Set.mem_preimage, hW_B_preΔ]; exact he_d⟩ =
        (⟨toTop.map φ_map (toTop.map p_Δ e_d), by
          rw [← Set.mem_preimage, hW_B_preΔ]; exact he_d⟩,
          θ (⟨radialProj.{u} k ⟨toTop.map p_Δ e_d, he_d.1⟩, he_d.2⟩, (Ψ e_d).2)) := by
    intro e_d he_d
    apply Prod.ext
    · exact Subtype.ext (hcomm_Δ e_d)
    · dsimp [f_fwd]
      split_ifs with hA
      · exact hcompat_fwd hA.choose hA.choose_spec.2 e_d he_d hA.choose_spec.1
      · let hD := (hE_decomp (toTop.map π₁ e_d) (by
          rw [hcomm_Δ, ← Set.mem_preimage, hW_B_preΔ]; exact he_d)).resolve_left hA
        exact hcompat_Δ hD.choose e_d hD.choose_spec.2 he_d hD.choose_spec.1
  have hB_decomp : ∀ y : |B|, y ∈ W_B →
      (∃ x : |A|, toTop.map A.ι x = y ∧ x ∈ W_A) ∨
      (∃ z : |(Δ[k + 1] : SSet.{u})|, toTop.map φ_map z = y ∧ z ∈ C) := by
    intro y hy
    obtain ⟨x | z, rfl⟩ := hqB.surjective y
    · exact Or.inl ⟨x, rfl, by rwa [← hW_B_preA]⟩
    · exact Or.inr ⟨z, rfl, by rwa [← hW_B_preΔ]⟩
  have hcompat_inv : ∀ (x : |A|) (hx : x ∈ W_A) (z : |(Δ[k + 1] : SSet.{u})|) (hz : z ∈ C)
      (t' : |F|), toTop.map A.ι x = toTop.map φ_map z →
      toTop.map E_A.ι (φ_A.symm (⟨x, hx⟩, t')).1 =
        toTop.map π₁ (Ψ.symm (z, θ_inv (⟨radialProj.{u} k ⟨z, hz.1⟩, hz.2⟩, t'))) := by
    intro x hx z hz t' hxz
    obtain ⟨w, rfl⟩ := (hΔ_bd_iff z).1 ⟨x, hxz⟩
    have hφw : toTop.map φ_bd w = x := hA_emb.injective ((hcomm_bd w).symm.trans hxz.symm)
    have hw_mem : toTop.map φ_bd w ∈ W_A := by rw [hφw]; exact hx
    have hU_eq : (⟨radialProj.{u} k ⟨toTop.map ∂Δ[k + 1].ι w, hz.1⟩, hz.2⟩ : U_bd) =
        ⟨w, hw_mem⟩ := Subtype.ext (radialProj_boundary k w hz.1)
    rw [hU_eq]
    have hpair_eq : (⟨x, hx⟩ : W_A) = ⟨toTop.map φ_bd w, hw_mem⟩ := Subtype.ext hφw.symm
    rw [hpair_eq]
    exact hθ_inv_spec ⟨w, hw_mem⟩ t'
  have hcompat_inv_Δ : ∀ (z z' : |(Δ[k + 1] : SSet.{u})|) (hz : z ∈ C) (hz' : z' ∈ C)
      (t' : |F|), toTop.map φ_map z = toTop.map φ_map z' →
      toTop.map π₁ (Ψ.symm (z, θ_inv (⟨radialProj.{u} k ⟨z, hz.1⟩, hz.2⟩, t'))) =
        toTop.map π₁ (Ψ.symm (z', θ_inv (⟨radialProj.{u} k ⟨z', hz'.1⟩, hz'.2⟩, t'))) := by
    intro z z' hz hz' t' hzz'
    by_cases hbd : z ∈ Set.range (toTop.map ∂Δ[k + 1].ι)
    · obtain ⟨x, hx⟩ := (hΔ_bd_iff z).2 hbd
      have hxW : x ∈ W_A := by
        rw [← hW_B_preA, Set.mem_preimage, hx]
        rw [← hW_B_preΔ] at hz; exact hz
      have h1 := hcompat_inv x hxW z hz t' hx
      have h2 := hcompat_inv x hxW z' hz' t' (hx.trans hzz')
      exact h1.symm.trans h2
    · obtain rfl : z = z' := hφ_inj_int z z' hbd hzz'
      rfl
  let f_inv : W_B × |F| → ((toTop.map p) ⁻¹' W_B : Set |E|) := fun ⟨⟨y, hy⟩, t'⟩ ↦
    if hA : ∃ x : |A|, toTop.map A.ι x = y ∧ x ∈ W_A then
      ⟨toTop.map E_A.ι (φ_A.symm (⟨hA.choose, hA.choose_spec.2⟩, t')).1, by
        rw [Set.mem_preimage, hcomm_A]
        have hpA := hφ_A (φ_A.symm (⟨hA.choose, hA.choose_spec.2⟩, t'))
        rw [Homeomorph.apply_symm_apply] at hpA
        rw [← hpA, hA.choose_spec.1]; exact hy⟩
    else
      let hD := (hB_decomp y hy).resolve_left hA
      ⟨toTop.map π₁ (Ψ.symm (hD.choose,
          θ_inv (⟨radialProj.{u} k ⟨hD.choose, hD.choose_spec.2.1⟩, hD.choose_spec.2.2⟩, t'))), by
        rw [Set.mem_preimage, hcomm_Δ, ← hΨ_fst, Homeomorph.apply_symm_apply, hD.choose_spec.1]
        exact hy⟩
  have hf_inv_A : ∀ (x : |A|) (hx : x ∈ W_A) (t' : |F|),
      (f_inv (⟨toTop.map A.ι x, by rw [← Set.mem_preimage, hW_B_preA]; exact hx⟩, t')).1 =
        toTop.map E_A.ι (φ_A.symm (⟨x, hx⟩, t')).1 := by
    intro x hx t'
    dsimp [f_inv]
    have hex : ∃ x' : |A|, toTop.map A.ι x' = toTop.map A.ι x ∧ x' ∈ W_A := ⟨x, rfl, hx⟩
    rw [dite_eq_left hex]
    have huniq : hex.choose = x := hA_emb.injective hex.choose_spec.1
    have hpair : (⟨hex.choose, hex.choose_spec.2⟩ : W_A) = ⟨x, hx⟩ := Subtype.ext huniq
    exact congrArg (fun a' : W_A ↦ toTop.map E_A.ι (φ_A.symm (a', t')).1) hpair
  have hf_inv_Δ : ∀ (z : |(Δ[k + 1] : SSet.{u})|) (hz : z ∈ C) (t' : |F|),
      (f_inv (⟨toTop.map φ_map z, by rw [← Set.mem_preimage, hW_B_preΔ]; exact hz⟩, t')).1 =
        toTop.map π₁ (Ψ.symm (z, θ_inv (⟨radialProj.{u} k ⟨z, hz.1⟩, hz.2⟩, t'))) := by
    intro z hz t'
    dsimp [f_inv]
    split_ifs with hA
    · exact hcompat_inv hA.choose hA.choose_spec.2 z hz t' hA.choose_spec.1
    · let hD := (hB_decomp (toTop.map φ_map z) (by
        rw [← Set.mem_preimage, hW_B_preΔ]; exact hz)).resolve_left hA
      exact hcompat_inv_Δ hD.choose z hD.choose_spec.2 hz t' hD.choose_spec.1
  have hf_left : Function.LeftInverse f_inv f_fwd := by
    intro e
    rcases hE_decomp e.1 e.2 with ⟨e_a, he1, he2⟩ | ⟨e_d, he1, he2⟩
    · apply Subtype.ext
      have he_eq : e = ⟨toTop.map E_A.ι e_a, by
          rw [Set.mem_preimage, hcomm_A, ← Set.mem_preimage, hW_B_preA]; exact he2⟩ :=
        Subtype.ext he1.symm
      rw [he_eq, hf_fwd_A e_a he2, hf_inv_A _ he2]
      congr 1
      have hpair : (⟨toTop.map p_A e_a, he2⟩, (φ_A ⟨e_a, he2⟩).2) = φ_A ⟨e_a, he2⟩ :=
        Prod.ext (Subtype.ext (hφ_A ⟨e_a, he2⟩).symm) rfl
      rw [hpair, Homeomorph.symm_apply_apply]
    · apply Subtype.ext
      have he_eq : e = ⟨toTop.map π₁ e_d, by
          rw [Set.mem_preimage, hcomm_Δ, ← Set.mem_preimage, hW_B_preΔ]; exact he2⟩ :=
        Subtype.ext he1.symm
      rw [he_eq, hf_fwd_Δ e_d he2, hf_inv_Δ _ he2,
        hθ_left ⟨radialProj.{u} k ⟨toTop.map p_Δ e_d, he2.1⟩, he2.2⟩ (Ψ e_d).2]
      congr 1
      have hpair : (toTop.map p_Δ e_d, (Ψ e_d).2) = Ψ e_d :=
        Prod.ext (hΨ_fst e_d).symm rfl
      rw [hpair, Homeomorph.symm_apply_apply]
  have hf_right : Function.RightInverse f_inv f_fwd := by
    rintro ⟨⟨y, hy⟩, t'⟩
    rcases hB_decomp y hy with ⟨x, rfl, hx⟩ | ⟨z, rfl, hz⟩
    · have hpA : toTop.map p_A (φ_A.symm (⟨x, hx⟩, t')).1 = x := by
        have := hφ_A (φ_A.symm (⟨x, hx⟩, t'))
        rw [Homeomorph.apply_symm_apply] at this; exact this.symm
      have hmem : toTop.map p_A (φ_A.symm (⟨x, hx⟩, t')).1 ∈ W_A := by rw [hpA]; exact hx
      have h1 : f_inv (⟨toTop.map A.ι x, hy⟩, t') =
          ⟨toTop.map E_A.ι (φ_A.symm (⟨x, hx⟩, t')).1, by
            rw [Set.mem_preimage, hcomm_A, ← Set.mem_preimage, hW_B_preA]; exact hmem⟩ :=
        Subtype.ext (hf_inv_A x hx t')
      rw [h1, hf_fwd_A (φ_A.symm (⟨x, hx⟩, t')).1 hmem]
      apply Prod.ext
      · exact Subtype.ext (congrArg (toTop.map A.ι) hpA)
      · have : (⟨(φ_A.symm (⟨x, hx⟩, t')).1, hmem⟩ :
            ((toTop.map p_A) ⁻¹' W_A : Set |E_A|)) = φ_A.symm (⟨x, hx⟩, t') := rfl
        rw [this, Homeomorph.apply_symm_apply]
    · set e_d := Ψ.symm (z, θ_inv (⟨radialProj.{u} k ⟨z, hz.1⟩, hz.2⟩, t'))
      have hpΔ : toTop.map p_Δ e_d = z := by rw [← hΨ_fst e_d, Homeomorph.apply_symm_apply]
      have hmem : toTop.map p_Δ e_d ∈ C := by rw [hpΔ]; exact hz
      have h1 : f_inv (⟨toTop.map φ_map z, hy⟩, t') =
          ⟨toTop.map π₁ e_d, by
            rw [Set.mem_preimage, hcomm_Δ, ← Set.mem_preimage, hW_B_preΔ]; exact hmem⟩ :=
        Subtype.ext (hf_inv_Δ z hz t')
      rw [h1, hf_fwd_Δ e_d hmem]
      apply Prod.ext
      · exact Subtype.ext (congrArg (toTop.map φ_map) hpΔ)
      · have hU : (⟨radialProj.{u} k ⟨toTop.map p_Δ e_d, hmem.1⟩, hmem.2⟩ : U_bd) =
            ⟨radialProj.{u} k ⟨z, hz.1⟩, hz.2⟩ :=
          Subtype.ext (congrArg (radialProj.{u} k) (Subtype.ext hpΔ))
        rw [hU, Homeomorph.apply_symm_apply, hθ_right]
  have hf_fwd_cont : Continuous f_fwd := by
    have hopen : IsOpen ((toTop.map p) ⁻¹' W_B) :=
      hW_B_open.preimage (toTop.map p).hom.continuous
    refine continuous_of_isQuotientMap_sumElim hqE hopen f_fwd ?_ ?_
    · have hcont : Continuous (fun e_a : ((toTop.map E_A.ι) ⁻¹' ((toTop.map p) ⁻¹' W_B) :
          Set |E_A|) ↦ ((⟨toTop.map A.ι (toTop.map p_A e_a.1), by
            have h := e_a.2; rw [Set.mem_preimage, Set.mem_preimage, hcomm_A] at h; exact h⟩,
            (φ_A ⟨e_a.1, by
              have h := e_a.2
              rw [Set.mem_preimage, Set.mem_preimage, hcomm_A, ← Set.mem_preimage,
                hW_B_preA] at h; exact h⟩).2) : W_B × |F|)) := by
        refine Continuous.prodMk ?_ ?_
        · exact ((toTop.map A.ι).hom.continuous.comp
            ((toTop.map p_A).hom.continuous.comp continuous_subtype_val)).subtype_mk _
        · exact continuous_snd.comp (φ_A.continuous.comp (continuous_subtype_val.subtype_mk _))
      refine hcont.congr fun e_a ↦ ?_
      have he_a : toTop.map p_A e_a.1 ∈ W_A := by
        have h := e_a.2
        rw [Set.mem_preimage, Set.mem_preimage, hcomm_A, ← Set.mem_preimage, hW_B_preA] at h
        exact h
      exact (hf_fwd_A e_a.1 he_a).symm
    · have hcont : Continuous (fun e_d : ((toTop.map π₁) ⁻¹' ((toTop.map p) ⁻¹' W_B) :
          Set |E_Δ|) ↦ ((⟨toTop.map φ_map (toTop.map p_Δ e_d.1), by
            have h := e_d.2; rw [Set.mem_preimage, Set.mem_preimage, hcomm_Δ] at h; exact h⟩,
            θ (⟨radialProj.{u} k ⟨toTop.map p_Δ e_d.1, by
              have h := e_d.2
              rw [Set.mem_preimage, Set.mem_preimage, hcomm_Δ, ← Set.mem_preimage,
                hW_B_preΔ] at h; exact h.1⟩, by
              have h := e_d.2
              rw [Set.mem_preimage, Set.mem_preimage, hcomm_Δ, ← Set.mem_preimage,
                hW_B_preΔ] at h; exact h.2⟩,
              (Ψ e_d.1).2)) : W_B × |F|)) := by
        refine Continuous.prodMk ?_ ?_
        · exact ((toTop.map φ_map).hom.continuous.comp
            ((toTop.map p_Δ).hom.continuous.comp continuous_subtype_val)).subtype_mk _
        · refine hθ_cont.comp (Continuous.prodMk ?_
            (continuous_snd.comp (Ψ.continuous.comp continuous_subtype_val)))
          exact ((continuous_radialProj k).comp (((toTop.map p_Δ).hom.continuous.comp
            continuous_subtype_val).subtype_mk _)).subtype_mk _
      refine hcont.congr fun e_d ↦ ?_
      have he_d : toTop.map p_Δ e_d.1 ∈ C := by
        have h := e_d.2
        rw [Set.mem_preimage, Set.mem_preimage, hcomm_Δ, ← Set.mem_preimage, hW_B_preΔ] at h
        exact h
      exact (hf_fwd_Δ e_d.1 he_d).symm
  have hf_inv_cont : Continuous f_inv := by
    have : CompactSpace |A| := sf_compactSpace_toTop_fin A
    have : CompactSpace |(Δ[k + 1] : SSet.{u})| := sf_compactSpace_toTop_fin Δ[k + 1]
    refine continuous_prod_of_sumElim_compact_t2 (toTop.map A.ι).hom.continuous
      (toTop.map φ_map).hom.continuous hqB.surjective hW_B_open f_inv ?_ ?_
    · have hcont : Continuous (fun q : ((toTop.map A.ι) ⁻¹' W_B : Set |A|) × |F| ↦
          (⟨toTop.map E_A.ι (φ_A.symm (⟨q.1.1, by rw [← hW_B_preA]; exact q.1.2⟩, q.2)).1, by
            rw [Set.mem_preimage, hcomm_A]
            have hpA := hφ_A (φ_A.symm (⟨q.1.1, by rw [← hW_B_preA]; exact q.1.2⟩, q.2))
            rw [Homeomorph.apply_symm_apply] at hpA; rw [← hpA]; exact q.1.2⟩ :
              ((toTop.map p) ⁻¹' W_B : Set |E|))) :=
        ((toTop.map E_A.ι).hom.continuous.comp (continuous_subtype_val.comp
          (φ_A.symm.continuous.comp
            (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
              continuous_snd)))).subtype_mk _
      refine hcont.congr fun ⟨⟨x, hx⟩, t'⟩ ↦ Subtype.ext ?_
      exact (hf_inv_A x (by rw [← hW_B_preA]; exact hx) t').symm
    · have hcont : Continuous (fun q :
          ((toTop.map φ_map) ⁻¹' W_B : Set |(Δ[k + 1] : SSet.{u})|) × |F| ↦
          (⟨toTop.map π₁ (Ψ.symm (q.1.1,
            θ_inv (⟨radialProj.{u} k ⟨q.1.1, (by rw [← hW_B_preΔ]; exact q.1.2 : q.1.1 ∈ C).1⟩,
              (by rw [← hW_B_preΔ]; exact q.1.2 : q.1.1 ∈ C).2⟩, q.2))), by
            rw [Set.mem_preimage, hcomm_Δ, ← hΨ_fst, Homeomorph.apply_symm_apply]
            exact q.1.2⟩ : ((toTop.map p) ⁻¹' W_B : Set |E|))) := by
        refine ((toTop.map π₁).hom.continuous.comp (Ψ.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk ?_))).subtype_mk _
        refine hθ_inv_cont.comp (Continuous.prodMk ?_ continuous_snd)
        exact ((continuous_radialProj k).comp
          ((continuous_subtype_val.comp continuous_fst).subtype_mk _)).subtype_mk _
      refine hcont.congr fun ⟨⟨z, hz⟩, t'⟩ ↦ Subtype.ext ?_
      exact (hf_inv_Δ z (by rw [← hW_B_preΔ]; exact hz) t').symm
  exact ⟨W_B, hW_B_open, hbW_B,
    ⟨⟨f_fwd, f_inv, hf_left, hf_right⟩, hf_fwd_cont, hf_inv_cont⟩, fun _ ↦ rfl⟩

/-- Local triviality of `|p|` for a minimal Kan fibration `p : E ⟶ B` over a finite base `B`
whose fibers over all vertices are isomorphic to `F`. -/
lemma exists_open_homeo_of_finite_aux :
    ∀ (numCells : ℕ) {E B F : SSet.{u}} [B.Finite] (p : E ⟶ B) [IsMinimalFibration p],
      Nat.card B.N = numCells →
      (∀ v : B _⦋0⦌, Nonempty ((fiber p v : SSet.{u}) ≅ F)) →
      ∀ b : |B|, ∃ (U : Set |B|), IsOpen U ∧ b ∈ U ∧
        ∃ φ : ((toTop.map p) ⁻¹' U : Set |E|) ≃ₜ (U × |F|),
          ∀ x, (φ x).1.1 = toTop.map p x.1 := by
  intro numCells
  induction numCells with
  | zero =>
    intro E B F _ p _ hcard _ b
    exfalso
    obtain ⟨σ, _, _⟩ := exists_toTopObjMk_nonDegenerate B b
    have hpos : 0 < Nat.card B.N := Nat.card_pos_iff.2 ⟨⟨σ⟩, inferInstance⟩
    omega
  | succ numCells ih =>
    intro E B F _ p _ hcard hF b
    have hBN_ne : Nonempty B.N := by
      by_contra h
      have h0 : Nat.card B.N = 0 := Nat.card_eq_zero.2 (Or.inl (not_nonempty_iff.1 h))
      omega
    have : Fintype B.N := Fintype.ofFinite B.N
    obtain ⟨σ₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset B.N)
      (fun τ : B.N ↦ τ.dim) Finset.univ_nonempty
    cases σ₀ with | mk n sσ_sub =>
    cases sσ_sub with | mk sσ hndσ =>
    let σ : B.N := N.mk sσ hndσ
    let φ_map : (Δ[n] : SSet.{u}) ⟶ B := yonedaEquiv.symm sσ
    obtain ⟨A, φ_bd, hmemA, hφ_bd, hpoB⟩ :=
      exists_single_cell_pushout σ (fun τ ↦ hmax τ (by simp))
    let φ_bd' : (∂Δ[n] : SSet.{u}) ⟶ A := φ_bd
    have hφ_bd' : ∂Δ[n].ι ≫ φ_map = φ_bd' ≫ A.ι := hφ_bd.symm
    have : A.toSSet.Finite := finite_of_mono A.ι
    have hcardA : Nat.card A.toSSet.N = numCells := by
      classical
      let emb : A.toSSet.N ↪ {τ : B.N // τ ≠ σ} :=
        { toFun x := ⟨N.mk (A.ι.app _ x.simplex)
            ((A.mem_nonDegenerate_iff x.simplex).1 x.nonDegenerate), by
            have := (hmemA (A.ι.app _ x.simplex)).1 x.simplex.2
            intro hEq
            apply this
            rw [S.toN_eq_iff, ← hEq]; rfl⟩
          inj' x y hxy := by
            cases x with | mk dx ax =>
            cases y with | mk dy ay =>
            rcases ax with ⟨ax, hax⟩
            rcases ay with ⟨ay, hay⟩
            have hd : dx = dy := congrArg (fun τ : {τ : B.N // τ ≠ σ} ↦ τ.1.dim) hxy
            subst hd
            have h1 := (S.ext_iff' _ _).1 ((N.ext_iff _ _).1 (congrArg Subtype.val hxy))
            have haxay : ax = ay := Subtype.ext h1.2
            subst haxay; rfl }
      have hsurj : Function.Surjective emb := by
        rintro ⟨τ, hτσ⟩
        cases τ with | mk d s =>
        rcases s with ⟨s, hs⟩
        have hτA : s ∈ A.obj (op ⦋d⦌) := by
          rw [hmemA]
          intro hEq
          have hsub : σ.subcomplex = (N.mk s hs).subcomplex := by
            rw [← hEq, S.subcomplex_toN]; rfl
          exact hτσ (N.subcomplex_injective hsub.symm)
        refine ⟨N.mk ⟨s, hτA⟩ ((A.mem_nonDegenerate_iff ⟨s, hτA⟩).2 hs), ?_⟩
        apply Subtype.ext
        rw [N.ext_iff, S.ext_iff']
        exact ⟨rfl, rfl⟩
      have hequiv : A.toSSet.N ≃ {τ : B.N // τ ≠ σ} := Equiv.ofBijective emb ⟨emb.injective, hsurj⟩
      rw [Nat.card_congr hequiv]
      have h1 : Nat.card B.N = Nat.card {τ : B.N // τ ≠ σ} + 1 := by
        have hcompl := Fintype.card_subtype_compl (p := fun τ : B.N ↦ τ = σ)
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        simp only [ne_eq, Fintype.card_subtype_eq] at hcompl ⊢
        have hpos : 0 < Fintype.card B.N := Fintype.card_pos_iff.2 hBN_ne
        omega
      omega
    let E_A : E.Subcomplex := A.preimage p
    let p_A : (E_A : SSet.{u}) ⟶ A := preimageProj p A
    have hpb_A := isPullback_preimageProj p A
    have : IsMinimalFibration p_A := IsMinimalFibration.of_isPullback hpb_A
    let E_Δ : SSet.{u} := pullback p φ_map
    let p_Δ : E_Δ ⟶ Δ[n] := pullback.snd p φ_map
    let π₁ : E_Δ ⟶ E := pullback.fst p φ_map
    have hpb_Δ : IsPullback π₁ p_Δ p φ_map := IsPullback.of_hasPullback p φ_map
    have : IsMinimalFibration p_Δ := IsMinimalFibration.of_isPullback hpb_Δ
    let v₀ : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    obtain ⟨e_Δ0, he_Δ0⟩ := exists_iso_fiber_tensor_stdSimplex p_Δ
    have hfib_Δ : Nonempty ((fiber p_Δ v₀ : SSet.{u}) ≅ fiber p (φ_map.app (op ⦋0⦌) v₀)) := by
      have hpb1 := fiber.isPullback p_Δ v₀
      have hpb2 := fiber.isPullback p (φ_map.app (op ⦋0⦌) v₀)
      have hconst : (const (X := (Δ[0] : SSet.{u})) v₀) ≫ φ_map =
          const (X := (Δ[0] : SSet.{u})) (φ_map.app (op ⦋0⦌) v₀) := const_comp _ _
      have hpb_comp : IsPullback ((fiber p_Δ v₀).ι ≫ π₁)
          (stdSimplex.isTerminalObj₀.from _) p (const (φ_map.app (op ⦋0⦌) v₀)) := by
        rw [← hconst]; exact hpb1.paste_horiz hpb_Δ
      exact ⟨IsPullback.isoIsPullback _ _ hpb_comp hpb2⟩
    obtain ⟨e_fib1⟩ := hfib_Δ
    obtain ⟨e_fib2⟩ := hF (φ_map.app (op ⦋0⦌) v₀)
    let e_FΔ : F ⊗ (Δ[n] : SSet.{u}) ≅ E_Δ :=
      ((e_fib1.trans e_fib2).symm ⊗ᵢ Iso.refl (Δ[n] : SSet.{u})) ≪≫ e_Δ0
    have he_FΔ_p : e_FΔ.hom ≫ p_Δ = snd F Δ[n] := by
      dsimp [e_FΔ]
      rw [Category.assoc, he_Δ0, MonoidalCategory.tensorHom_id, whiskerRight_snd]
    let Ψ : |E_Δ| ≃ₜ |(Δ[n] : SSet.{u})| × |F| :=
      ((TopCat.homeoOfIso (toTop.mapIso e_FΔ.symm)).trans (toTopProdHomeo F Δ[n])).trans
        (Homeomorph.prodComm |F| |(Δ[n] : SSet.{u})|)
    have hΨ_fst : ∀ e_d : |E_Δ|, (Ψ e_d).1 = toTop.map p_Δ e_d := by
      intro e_d
      change (toTopProdHomeo F Δ[n] (toTop.map e_FΔ.inv e_d)).2 = toTop.map p_Δ e_d
      rw [toTopProdHomeo_apply]
      dsimp only
      rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, ← he_FΔ_p, Iso.inv_hom_id_assoc]
    have hpoB_top : IsPushout (toTop.map ∂Δ[n].ι) (toTop.map φ_bd') (toTop.map φ_map)
        (toTop.map A.ι) := hpoB.map toTop
    have hqB : Topology.IsQuotientMap (Sum.elim (toTop.map A.ι) (toTop.map φ_map)) :=
      isQuotientMap_sumElim_of_isPushout hpoB_top.flip
    have hpoE := isPushout_pullback_single_cell p hφ_bd hpoB
    have hpoE_top := hpoE.map toTop
    have hqE : Topology.IsQuotientMap (Sum.elim (toTop.map E_A.ι) (toTop.map π₁)) :=
      isQuotientMap_sumElim_of_isPushout hpoE_top.flip
    have hΔ_bd_iff : ∀ z : |(Δ[n] : SSet.{u})|,
        toTop.map φ_map z ∈ Set.range (toTop.map A.ι) ↔ z ∈ Set.range (toTop.map ∂Δ[n].ι) := by
      intro z
      constructor
      · intro hz
        obtain ⟨a, ha⟩ := hz
        obtain ⟨τ, w, hw, hτw, _⟩ := existsUnique_nonDegenerate_interior (Δ[n] : SSet.{u}) z
        cases τ with | mk d sτ_s =>
        rcases sτ_s with ⟨sτ, hndτ⟩
        dsimp only at hτw
        by_contra hnotbd
        have hτ_top : d = n := by
          by_contra hne
          have hlt : d < n := lt_of_le_of_ne (by
            have hmono : Mono (stdSimplex.objEquiv sτ) :=
              (stdSimplex.mem_nonDegenerate_iff_mono sτ).1 hndτ
            exact SimplexCategory.le_of_mono (stdSimplex.objEquiv sτ)) hne
          have hbd_τ : sτ ∈ (∂Δ[n]).obj (op ⦋d⦌) := by
            rw [mem_boundary_iff_notMem_range]
            have hnsurj : ¬ Function.Surjective (stdSimplex.objEquiv sτ).toOrderHom := by
              intro hsurj
              have := Fintype.card_le_of_surjective _ hsurj
              simp only [Fintype.card_fin] at this; omega
            simp only [Function.Surjective, not_forall] at hnsurj
            obtain ⟨j, hj⟩ := hnsurj
            exact ⟨j, by simpa [Set.mem_range] using hj⟩
          apply hnotbd
          refine ⟨toTopObjMk (⟨sτ, hbd_τ⟩ : (∂Δ[n] : SSet.{u}) _⦋d⦌) w, ?_⟩
          exact (toTop_map_toTopObjMk ∂Δ[n].ι (⟨sτ, hbd_τ⟩ : (∂Δ[n] : SSet.{u}) _⦋d⦌) w).trans hτw
        subst hτ_top
        have hτ_eq : sτ = stdSimplex.objEquiv.symm (𝟙 ⦋d⦌) := by
          have hmono : Mono (stdSimplex.objEquiv sτ) :=
            (stdSimplex.mem_nonDegenerate_iff_mono sτ).1 hndτ
          exact stdSimplex.objEquiv.injective (by
            rw [Equiv.apply_symm_apply]; exact SimplexCategory.eq_id_of_mono _)
        obtain ⟨ρ, v, hv, hρv, _⟩ := existsUnique_nonDegenerate_interior A a
        have hφ_z : toTopObjMk sσ w = toTop.map φ_map z := by
          rw [← hτw, toTop_map_toTopObjMk]
          change toTopObjMk sσ w = toTopObjMk (φ_map.app _ sτ) w
          rw [hτ_eq]; congr 1; simp [φ_map, yonedaEquiv_symm_app]
        have hA_a : toTopObjMk (A.ι.app _ ρ.simplex) v = toTop.map A.ι a := by
          rw [← hρv, toTop_map_toTopObjMk]
        have hρ_nd : A.ι.app _ ρ.simplex ∈ B.nonDegenerate ρ.dim :=
          (A.mem_nonDegenerate_iff ρ.simplex).1 ρ.nonDegenerate
        obtain ⟨σ', w', hw', hσ'w', huniq⟩ :=
          existsUnique_nonDegenerate_interior B (toTop.map A.ι a)
        have h1 := huniq σ w hw (hφ_z.trans ha.symm)
        have h2 := huniq (N.mk (A.ι.app _ ρ.simplex) hρ_nd) v hv hA_a
        have hσρ : N.mk (A.ι.app _ ρ.simplex) hρ_nd = σ := h2.1.trans h1.1.symm
        exact ((hmemA (A.ι.app _ ρ.simplex)).1 ρ.simplex.2) (by
          rw [S.toN_eq_iff, ← hσρ]; rfl)
      · rintro ⟨w, rfl⟩
        refine ⟨toTop.map φ_bd' w, ?_⟩
        rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, ← hφ_bd',
          toTop.map_comp, ConcreteCategory.comp_apply]
    have hφ_inj_int : ∀ z₁ z₂ : |(Δ[n] : SSet.{u})|,
        z₁ ∉ Set.range (toTop.map ∂Δ[n].ι) → toTop.map φ_map z₁ = toTop.map φ_map z₂ → z₁ = z₂ := by
      intro z₁ z₂ hz₁ heq
      have hz₂ : z₂ ∉ Set.range (toTop.map ∂Δ[n].ι) := fun h ↦ by
        apply hz₁; rw [← hΔ_bd_iff, heq, hΔ_bd_iff]; exact h
      have hcoord : ∀ z : |(Δ[n] : SSet.{u})|, z ∉ Set.range (toTop.map ∂Δ[n].ι) →
          ∃ w : StdSimplex ℝ (Fin (n + 1)), (∀ i, 0 < w.weights i) ∧
            z = ⦋n⦌.toTopHomeo.symm w ∧ toTop.map φ_map z = toTopObjMk sσ w := by
        intro z hz
        let w := ⦋n⦌.toTopHomeo z
        refine ⟨w, fun i ↦ lt_of_le_of_ne (w.weights_nonneg i) fun h0 ↦ hz ?_,
          (Homeomorph.symm_apply_apply _ z).symm, ?_⟩
        · have h1 := (mem_range_diskBoundaryInclusion_toTopStdSimplexIsoDisk_iff n w).2
            ⟨i, h0.symm⟩
          have hsq := (toTopBoundaryIsoDiskBoundary.{u} n).hom.w
          dsimp only [Arrow.mk_hom] at hsq
          have hright : (toTopBoundaryIsoDiskBoundary.{u} n).hom.right =
              (toTopStdSimplexIsoDisk.{u} n).hom :=
            congrArg Iso.hom (toTopBoundaryIsoDiskBoundary_right.{u} n)
          obtain ⟨s, hs⟩ := h1
          refine ⟨(toTopBoundaryIsoDiskBoundary.{u} n).inv.left s, ?_⟩
          apply (TopCat.homeoOfIso (toTopStdSimplexIsoDisk.{u} n)).injective
          change (toTopStdSimplexIsoDisk.{u} n).hom _ = _
          rw [← hright, ← ConcreteCategory.comp_apply, ← hsq, ConcreteCategory.comp_apply]
          have hli : (toTopBoundaryIsoDiskBoundary.{u} n).hom.left
              ((toTopBoundaryIsoDiskBoundary.{u} n).inv.left s) = s := by
            rw [← ConcreteCategory.comp_apply]
            have := congrArg Arrow.Hom.left (toTopBoundaryIsoDiskBoundary.{u} n).inv_hom_id
            rw [CategoryTheory.Arrow.comp_left] at this; rw [this]; rfl
          rw [hli, hs, Homeomorph.symm_apply_apply]; rfl
        · rw [← toTop_map_yonedaEquiv_symm sσ w, Homeomorph.symm_apply_apply]
      obtain ⟨w₁, hw₁, rfl, hφ₁⟩ := hcoord z₁ hz₁
      obtain ⟨w₂, hw₂, rfl, hφ₂⟩ := hcoord z₂ hz₂
      obtain ⟨σ', w', _, _, huniq⟩ := existsUnique_nonDegenerate_interior B (toTopObjMk sσ w₁)
      have h1 := huniq σ w₁ hw₁ rfl
      have h2 := huniq σ w₂ hw₂ (hφ₂.symm.trans (heq.symm.trans hφ₁))
      have hw_eq : w₁ = w₂ := by
        rcases h1 with ⟨rfl, rfl⟩
        rcases h2 with ⟨hσ_eq, hw2⟩
        cases hσ_eq; exact hw2.symm
      rw [hw_eq]
    by_cases hb : b ∈ Set.range (toTop.map A.ι)
    · obtain ⟨a, rfl⟩ := hb
      have hF_A : ∀ v : A _⦋0⦌, Nonempty ((fiber p_A v : SSet.{u}) ≅ F) := by
        intro v
        have hpb1 := fiber.isPullback p_A v
        have hpb2 := fiber.isPullback p (A.ι.app (op ⦋0⦌) v)
        have hconst : (const (X := (Δ[0] : SSet.{u})) v) ≫ A.ι =
            const (X := (Δ[0] : SSet.{u})) (A.ι.app (op ⦋0⦌) v) := const_comp _ _
        have hpb_comp : IsPullback ((fiber p_A v).ι ≫ E_A.ι)
            (stdSimplex.isTerminalObj₀.from _) p (const (A.ι.app (op ⦋0⦌) v)) := by
          rw [← hconst]; exact hpb1.paste_horiz hpb_A
        obtain ⟨e⟩ := hF (A.ι.app (op ⦋0⦌) v)
        exact ⟨(IsPullback.isoIsPullback _ _ hpb_comp hpb2).trans e⟩
      obtain ⟨W_A, hW_A_open, haW_A, φ_A, hφ_A⟩ := ih p_A hcardA hF_A a
      obtain _ | k := n
      · exact exists_open_homeo_zeroCell p A φ_map hqB hqE hΔ_bd_iff a W_A hW_A_open haW_A φ_A hφ_A
      · exact exists_open_homeo_collar p k A φ_bd' φ_map hφ_bd' hqB hqE Ψ hΨ_fst hΔ_bd_iff
          hφ_inj_int a W_A hW_A_open haW_A φ_A hφ_A
    · exact exists_open_homeo_openCell p n A φ_map hqB Ψ hΨ_fst hΔ_bd_iff hφ_inj_int b hb

/-- Convert a subtype local trivialization `(U, φ)` into a `Bundle.Trivialization |F| |p|`. -/
noncomputable def trivializationOfOpenHomeo {E B F : SSet.{u}} (p : E ⟶ B)
    (hF_emp : IsEmpty |F| → IsEmpty |E|)
    (U : Set |B|) (hU : IsOpen U) (b : |B|) (hb : b ∈ U)
    (φ : ((toTop.map p) ⁻¹' U : Set |E|) ≃ₜ (U × |F|))
    (hφ : ∀ x, (φ x).1.1 = toTop.map p x.1) :
    {e : Bundle.Trivialization |F| (toTop.map p) // b ∈ e.baseSet} := by
  classical
  by_cases hFne : Nonempty |F|
  · let f₀ : |F| := Classical.choice hFne
    let e₀ : |E| := (φ.symm (⟨b, hb⟩, f₀)).1
    let toF : |E| → |B| × |F| := fun x ↦
      if hx : x ∈ (toTop.map p) ⁻¹' U then ((φ ⟨x, hx⟩).1.1, (φ ⟨x, hx⟩).2) else (toTop.map p x, f₀)
    let invF : |B| × |F| → |E| := fun y ↦
      if hy : y.1 ∈ U then (φ.symm (⟨y.1, hy⟩, y.2)).1 else e₀
    have hopenS : IsOpen ((toTop.map p) ⁻¹' U) := hU.preimage (toTop.map p).hom.continuous
    have hopenT : IsOpen (U ×ˢ (Set.univ : Set |F|)) := hU.prod isOpen_univ
    refine ⟨{
      toFun := toF
      invFun := invF
      source := (toTop.map p) ⁻¹' U
      target := U ×ˢ Set.univ
      map_source' x hx := by
        simp only [toF, dite_eq_left hx, Set.mem_prod, Set.mem_univ, and_true]
        exact (φ ⟨x, hx⟩).1.2
      map_target' y hy := by
        simp only [Set.mem_prod, Set.mem_univ, and_true] at hy
        simp only [invF, dite_eq_left hy]
        exact (φ.symm (⟨y.1, hy⟩, y.2)).2
      left_inv' x hx := by
        simp only [toF, dite_eq_left hx, invF, dite_eq_left (φ ⟨x, hx⟩).1.2]
        have : (⟨(φ ⟨x, hx⟩).1.1, (φ ⟨x, hx⟩).1.2⟩, (φ ⟨x, hx⟩).2) = φ ⟨x, hx⟩ := rfl
        rw [this, Homeomorph.symm_apply_apply]
      right_inv' y hy := by
        simp only [Set.mem_prod, Set.mem_univ, and_true] at hy
        simp only [invF, dite_eq_left hy, toF, dite_eq_left (φ.symm (⟨y.1, hy⟩, y.2)).2]
        have : (⟨(φ.symm (⟨y.1, hy⟩, y.2)).1, (φ.symm (⟨y.1, hy⟩, y.2)).2⟩ :
            ((toTop.map p) ⁻¹' U : Set |E|)) = φ.symm (⟨y.1, hy⟩, y.2) := rfl
        rw [this, Homeomorph.apply_symm_apply]
      open_source := hopenS
      open_target := hopenT
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : Set.domRestrict ((toTop.map p) ⁻¹' U) toF =
            fun x : ((toTop.map p) ⁻¹' U : Set |E|) ↦ ((φ x).1.1, (φ x).2) := by
          funext x
          change toF x.1 = ((φ x).1.1, (φ x).2)
          simp only [toF, dite_eq_left x.2]
        rw [heq]
        exact (continuous_subtype_val.comp (continuous_fst.comp φ.continuous)).prodMk
          (continuous_snd.comp φ.continuous)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : Set.domRestrict (U ×ˢ Set.univ) invF =
            fun y : (U ×ˢ (Set.univ : Set |F|) : Set (|B| × |F|)) ↦
              (φ.symm (⟨y.1.1, y.2.1⟩, y.1.2)).1 := by
          funext y
          change invF y.1 = (φ.symm (⟨y.1.1, y.2.1⟩, y.1.2)).1
          simp only [invF, dite_eq_left y.2.1]
        rw [heq]
        exact continuous_subtype_val.comp (φ.symm.continuous.comp
          (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_snd.comp continuous_subtype_val)))
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun x hx := by
        change (toF x).1 = toTop.map p x
        simp only [toF, dite_eq_left hx]
        exact hφ ⟨x, hx⟩ }, hb⟩
  · have hEemp : IsEmpty |E| := hF_emp (not_nonempty_iff.1 hFne)
    have hFemp : IsEmpty |F| := not_nonempty_iff.1 hFne
    refine ⟨{
      toFun := fun x ↦ hEemp.elim x
      invFun := fun y ↦ hFemp.elim y.2
      source := (toTop.map p) ⁻¹' U
      target := U ×ˢ Set.univ
      map_source' x _ := hEemp.elim x
      map_target' y _ := hFemp.elim y.2
      left_inv' x _ := hEemp.elim x
      right_inv' y _ := hFemp.elim y.2
      open_source := hU.preimage (toTop.map p).hom.continuous
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := continuous_of_discreteTopology.continuousOn
      continuousOn_invFun := by
        have : IsEmpty (|B| × |F|) := ⟨fun y ↦ hFemp.false y.2⟩
        exact continuous_of_discreteTopology.continuousOn
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun x _ := hEemp.elim x }, hb⟩

end FiniteLocalTriviality

@[simp]
lemma trivializationOfOpenHomeo_baseSet {E B F : SSet.{u}} (p : E ⟶ B)
    (hF_emp : IsEmpty |F| → IsEmpty |E|)
    (U : Set |B|) (hU : IsOpen U) (b : |B|) (hb : b ∈ U)
    (φ : ((toTop.map p) ⁻¹' U : Set |E|) ≃ₜ (U × |F|))
    (hφ : ∀ x, (φ x).1.1 = toTop.map p x.1) :
    (trivializationOfOpenHomeo p hF_emp U hU b hb φ hφ).1.baseSet = U := by
  dsimp [trivializationOfOpenHomeo]
  split_ifs <;> rfl

end SSet
