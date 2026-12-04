module

public import PaperLib.Topology.SurfaceMappingClass.SeamStraightening
public import TauCeti.Topology.Homotopy.Isotopy.Alexander

import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Pair-of-Pants Equivariant Baer Theorem

This module proves the **Pair-of-Pants Equivariant Baer Theorem**
(`exists_equivariant_isotopy_of_two_seams_and_fundamental_disk`): given a discrete subgroup
`G ≤ PSL(2, ℝ)`, an extended `G`-invariant region `P_ext ⊇ P_cov` connected to `P_cov` by a
`G`-equivariant collar extension `H`, two disjoint `G`-orbits of orthogeodesic seams `m₁, m₂` in
`P_ext` whose stub boxes lie in `(interior P_cov)ᶜ`, and a compact fundamental disk `O_ext`
tiling `interior P_ext` with `frontier O_ext ⊆ (interior P_ext)ᶜ ∪ G • m̂₁ ∪ G • m̂₂`, every
`G`-equivariant homeomorphism `f : ℍ ≃ₜ ℍ` fixing `(interior P_cov)ᶜ` pointwise is
`G`-equivariantly ambient-isotopic to the identity fixing `(interior P_cov)ᶜ` pointwise.

## Proof Structure

1. **Interior-disjoint equivariant pasting (`locallyFiniteInteriorDisjointEquivariantIsotopy`)**:
   Pastes a single compact-disk isotopy fixing `(interior O_ext)ᶜ` pointwise across all
   `G`-translates `g • O_ext` when the interiors `g • interior O_ext` are pairwise disjoint.
2. **Step 1**: Straighten `m₁` via `exists_equivariant_isotopy_fixing_seam` while fixing
   `(interior P_ext)ᶜ` and shrunk stub boxes `M₂_stubs` of `m₂` pointwise.
3. **Step 2**: Straighten `m₂` via `exists_equivariant_isotopy_fixing_seam` while fixing
   `(interior P_ext)ᶜ` and `M₁ = ⋃ g : G, g • m̂₁` pointwise.
4. **Step 3–4**: The resulting map `f₂` fixes `frontier O_ext` pointwise; connectivity and
   `klein_smul_filledHull` force `f₂ '' O_ext = O_ext`.
5. **Step 5**: Apply `Homeomorph.alexanderIsotopyClosedBall` on `O_ext ≃ₜ closedBall (0 : ℂ) 1`
   and paste `G`-equivariantly over the tiling `⋃ g : G, g • O_ext` to isotope `f₂` to `id` rel
   `(interior P_ext)ᶜ`.
6. **Step 6**: Pull the isotopy back from `(interior P_ext)ᶜ` to `(interior P_cov)ᶜ` via
   `exists_equivariant_isotopy_rel_of_collarExtension`.
-/

public section

open scoped UpperHalfPlane MatrixGroups unitInterval Topology Pointwise
open Function Set Filter Metric

namespace TauCeti.UpperHalfPlane

section PantsBaer

/-! ### 1. Interior-Disjoint Equivariant Pasting Over a Fundamental Disk Tiling -/

/-- Piecewise formula pasting an isotopy `Φ` supported in `interior O` over all `G`-translates
`g • interior O`. -/
private noncomputable def pasteIntFun (G : Subgroup PSL(2, ℝ)) (O : Set ℍ)
    (Φ : TauCeti.AmbientIsotopy ℍ) (p : I × ℍ) : ℍ := by
  classical
  exact if h : ∃ g : G, p.2 ∈ g • interior O then
    let g := Classical.choose h
    g • Φ.toContinuousMap (p.1, g⁻¹ • p.2)
  else p.2

private lemma pasteIntFun_of_mem_int {G : Subgroup PSL(2, ℝ)} {O : Set ℍ}
    (hO_disj : ∀ g : G, g ≠ 1 → Disjoint (g • interior O) (interior O))
    (Φ : TauCeti.AmbientIsotopy ℍ) (t : I) {g : G} {z : ℍ} (hz : z ∈ g • interior O) :
    pasteIntFun G O Φ (t, z) = g • Φ.toContinuousMap (t, g⁻¹ • z) := by
  classical
  have hex : ∃ h : G, z ∈ h • interior O := ⟨g, hz⟩
  simp only [pasteIntFun, hex, ↓reduceDIte]
  set g' : G := Classical.choose hex
  have hg' : z ∈ g' • interior O := Classical.choose_spec hex
  have heq : g' = g := by
    by_contra hne
    have h1 : g⁻¹ • z ∈ (g⁻¹ * g') • interior O := by
      obtain ⟨u, hu, huEq⟩ := hg'
      exact ⟨u, hu, by dsimp only at huEq ⊢; rw [← huEq, mul_smul]⟩
    have h2 : g⁻¹ • z ∈ interior O := by
      obtain ⟨u, hu, huEq⟩ := hz
      dsimp only at huEq; rw [← huEq, inv_smul_smul]; exact hu
    exact Set.disjoint_left.mp
      (hO_disj (g⁻¹ * g') (fun h0 ↦ hne (inv_mul_eq_one.mp h0).symm)) h1 h2
  rw [heq]

private lemma pasteIntFun_of_not_mem_iUnion_int {G : Subgroup PSL(2, ℝ)} {O : Set ℍ}
    (Φ : TauCeti.AmbientIsotopy ℍ) (t : I) {z : ℍ} (hz : z ∉ ⋃ g : G, g • interior O) :
    pasteIntFun G O Φ (t, z) = z := by
  classical
  have hnot : ¬ ∃ g : G, z ∈ g • interior O := fun ⟨g, hg⟩ ↦ hz (mem_iUnion.mpr ⟨g, hg⟩)
  simp only [pasteIntFun, hnot, ↓reduceDIte]

private lemma not_mem_iUnion_int_of_mem_frontier {G : Subgroup PSL(2, ℝ)} {O : Set ℍ}
    (hO_cl_int : closure (interior O) = O)
    (hO_disj : ∀ g : G, g ≠ 1 → Disjoint (g • interior O) (interior O))
    {g : G} {z : ℍ} (hzO : z ∈ g • O) (hz_not : z ∉ g • interior O) :
    z ∉ ⋃ h : G, h • interior O := by
  rw [mem_iUnion]; rintro ⟨h, hzh⟩
  by_cases hhg : h = g
  · exact hz_not (hhg ▸ hzh)
  · have hopen : IsOpen (h • interior O) := (Homeomorph.smul h).isOpenMap _ isOpen_interior
    have hcl : z ∈ closure (g • interior O) := by
      have h1 : closure (g • interior O) = g • O := by
        have h2 := (Homeomorph.smul g).image_closure (interior O)
        simpa [Set.image_smul, hO_cl_int] using h2.symm
      exact h1.symm ▸ hzO
    obtain ⟨w, hwh, hwg⟩ := mem_closure_iff.mp hcl (h • interior O) hopen hzh
    have h1 : g⁻¹ • w ∈ (g⁻¹ * h) • interior O := by
      obtain ⟨u, hu, rfl⟩ := hwh; exact ⟨u, hu, by simp [mul_smul]⟩
    have h2 : g⁻¹ • w ∈ interior O := by
      obtain ⟨u, hu, rfl⟩ := hwg; simpa using hu
    exact Set.disjoint_left.mp (hO_disj (g⁻¹ * h) (fun h0 ↦ hhg (inv_mul_eq_one.mp h0).symm)) h1 h2

private lemma pasteIntFun_of_mem_O {G : Subgroup PSL(2, ℝ)} {O : Set ℍ}
    (hO_cl_int : closure (interior O) = O)
    (hO_disj : ∀ g : G, g ≠ 1 → Disjoint (g • interior O) (interior O))
    (Φ : TauCeti.AmbientIsotopy ℍ)
    (hΦ_fix : ∀ (t : I) (z : ℍ), z ∉ interior O → Φ.toContinuousMap (t, z) = z)
    (t : I) {g : G} {z : ℍ} (hz : z ∈ g • O) :
    pasteIntFun G O Φ (t, z) = g • Φ.toContinuousMap (t, g⁻¹ • z) := by
  by_cases hint : z ∈ g • interior O
  · exact pasteIntFun_of_mem_int hO_disj Φ t hint
  · rw [pasteIntFun_of_not_mem_iUnion_int Φ t
      (not_mem_iUnion_int_of_mem_frontier hO_cl_int hO_disj hz hint)]
    have hnot : g⁻¹ • z ∉ interior O := fun hmem ↦ hint ⟨g⁻¹ • z, hmem, smul_inv_smul g z⟩
    rw [hΦ_fix t (g⁻¹ • z) hnot, smul_inv_smul]

private lemma continuous_pasteIntFun {G : Subgroup PSL(2, ℝ)} [DiscreteTopology G] {O : Set ℍ}
    (hO_cpt : IsCompact O) (hO_cl_int : closure (interior O) = O)
    (hO_disj : ∀ g : G, g ≠ 1 → Disjoint (g • interior O) (interior O))
    (Φ : TauCeti.AmbientIsotopy ℍ)
    (hΦ_fix : ∀ (t : I) (z : ℍ), z ∉ interior O → Φ.toContinuousMap (t, z) = z) :
    Continuous (pasteIntFun G O Φ) := by
  classical
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, z₀⟩
  obtain ⟨V, hV_nhds, hV_fin⟩ := locallyFinite_smul_compact_seam G hO_cpt z₀
  set F_fin : Finset G := hV_fin.toFinset
  set C_out : Set (I × ℍ) := Set.univ ×ˢ (⋃ g : G, g • interior O)ᶜ
  have hC_out_cl : IsClosed C_out :=
    isClosed_univ.prod (isOpen_iUnion fun g : G ↦
      (Homeomorph.smul g).isOpenMap _ isOpen_interior).isClosed_compl
  have hC_out_cont : ContinuousOn (pasteIntFun G O Φ) C_out :=
    continuous_snd.continuousOn.congr fun p hp ↦ pasteIntFun_of_not_mem_iUnion_int Φ p.1 hp.2
  have hC_g_cl (g : G) : IsClosed ((Set.univ : Set I) ×ˢ (g • O)) :=
    isClosed_univ.prod (by
      rw [← Set.image_smul]; exact (hO_cpt.image (continuous_const_smul g)).isClosed)
  have hC_g_cont (g : G) : ContinuousOn (pasteIntFun G O Φ) (Set.univ ×ˢ (g • O)) := by
    have hcont : Continuous (fun p : I × ℍ ↦ g • Φ.toContinuousMap (p.1, g⁻¹ • p.2)) :=
      (continuous_const_smul g).comp (Φ.toContinuousMap.continuous.comp
        (continuous_fst.prodMk ((continuous_const_smul g⁻¹).comp continuous_snd)))
    exact hcont.continuousOn.congr fun p hp ↦
      pasteIntFun_of_mem_O hO_cl_int hO_disj Φ hΦ_fix p.1 hp.2
  have hunion_cont : ∀ S : Finset G,
      IsClosed (C_out ∪ ⋃ g ∈ S, (Set.univ ×ˢ (g • O))) ∧
      ContinuousOn (pasteIntFun G O Φ) (C_out ∪ ⋃ g ∈ S, (Set.univ ×ˢ (g • O))) := by
    intro S; induction S using Finset.induction_on with
    | empty => simpa using ⟨hC_out_cl, hC_out_cont⟩
    | @insert a S _ ih =>
      have hEq : C_out ∪ ⋃ g ∈ insert a S, (Set.univ ×ˢ (g • O)) =
          (C_out ∪ ⋃ g ∈ S, (Set.univ ×ˢ (g • O))) ∪ (Set.univ ×ˢ (a • O)) := by
        rw [Finset.set_biUnion_insert, Set.union_left_comm, Set.union_comm (Set.univ ×ˢ (a • O))]
      rw [hEq]
      exact ⟨ih.1.union (hC_g_cl a), ih.2.union_of_isClosed (hC_g_cont a) ih.1 (hC_g_cl a)⟩
  have hnhds : C_out ∪ ⋃ g ∈ F_fin, (Set.univ ×ˢ (g • O)) ∈ 𝓝 (t₀, z₀) := by
    refine Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem hV_nhds) ?_
    rintro ⟨t, z⟩ ⟨-, hzV⟩
    by_cases hmem : z ∈ ⋃ g : G, g • interior O
    · obtain ⟨g, hg⟩ := mem_iUnion.mp hmem
      have hgO : z ∈ g • O := smul_set_mono interior_subset hg
      have hgF : g ∈ F_fin := hV_fin.mem_toFinset.mpr ⟨z, hgO, hzV⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨g, hgF, trivial, hgO⟩)
    · exact Or.inl ⟨trivial, hmem⟩
  exact (hunion_cont F_fin).2.continuousAt hnhds

/-- Pastes an ambient isotopy `Φ` fixing `(interior O)ᶜ` pointwise over all `G`-translates of a
compact fundamental disk `O` whose `G`-translates have pairwise disjoint interiors. -/
private noncomputable def locallyFiniteInteriorDisjointEquivariantIsotopy
    (G : Subgroup PSL(2, ℝ)) [DiscreteTopology G] {O : Set ℍ}
    (hO_cpt : IsCompact O) (hO_cl_int : closure (interior O) = O)
    (hO_disj : ∀ g : G, g ≠ 1 → Disjoint (g • interior O) (interior O))
    (Φ : TauCeti.AmbientIsotopy ℍ)
    (hΦ_fix : ∀ (t : I) (z : ℍ), z ∉ interior O → Φ.toContinuousMap (t, z) = z) :
    TauCeti.AmbientIsotopy ℍ := by
  have hΦ_fix_symm : ∀ (t : I) (z : ℍ), z ∉ interior O → Φ.symm.toContinuousMap (t, z) = z := by
    intro t z hz
    conv_lhs => rw [← hΦ_fix t z hz]
    exact Φ.symm_apply_apply_slice t z
  have hΦ_mem_int (t : I) (z : ℍ) : Φ.toContinuousMap (t, z) ∈ interior O ↔ z ∈ interior O :=
    ⟨fun h ↦ by_contra fun hn ↦ by rw [hΦ_fix t z hn] at h; exact hn h,
     fun h ↦ by_contra fun hn ↦ by
       have := hΦ_fix_symm t (Φ.toContinuousMap (t, z)) hn
       rw [Φ.symm_apply_apply_slice] at this; exact hn (this ▸ h)⟩
  have hΦ_symm_mem_int (t : I) (z : ℍ) :
      Φ.symm.toContinuousMap (t, z) ∈ interior O ↔ z ∈ interior O := by
    conv_rhs => rw [← Φ.apply_symm_apply_slice t z]
    exact (hΦ_mem_int t _).symm
  have hcont_fwd := continuous_pasteIntFun hO_cpt hO_cl_int hO_disj Φ hΦ_fix
  have hcont_inv := continuous_pasteIntFun hO_cpt hO_cl_int hO_disj Φ.symm hΦ_fix_symm
  let totalH : (I × ℍ) ≃ₜ (I × ℍ) :=
    { toFun := fun p ↦ (p.1, pasteIntFun G O Φ p)
      invFun := fun p ↦ (p.1, pasteIntFun G O Φ.symm p)
      left_inv := fun ⟨t, z⟩ ↦ by
        refine Prod.ext rfl ?_; dsimp only
        by_cases hz : z ∈ ⋃ g : G, g • interior O
        · obtain ⟨g, hg⟩ := mem_iUnion.mp hz
          have hg' : g⁻¹ • z ∈ interior O := by obtain ⟨u, hu, rfl⟩ := hg; simpa using hu
          have him : g • Φ.toContinuousMap (t, g⁻¹ • z) ∈ g • interior O :=
            ⟨_, (hΦ_mem_int t _).mpr hg', rfl⟩
          rw [pasteIntFun_of_mem_int hO_disj Φ t hg, pasteIntFun_of_mem_int hO_disj Φ.symm t him,
            inv_smul_smul, Φ.symm_apply_apply_slice, smul_inv_smul]
        · rw [pasteIntFun_of_not_mem_iUnion_int Φ t hz,
            pasteIntFun_of_not_mem_iUnion_int Φ.symm t hz]
      right_inv := fun ⟨t, z⟩ ↦ by
        refine Prod.ext rfl ?_; dsimp only
        by_cases hz : z ∈ ⋃ g : G, g • interior O
        · obtain ⟨g, hg⟩ := mem_iUnion.mp hz
          have hg' : g⁻¹ • z ∈ interior O := by obtain ⟨u, hu, rfl⟩ := hg; simpa using hu
          have him : g • Φ.symm.toContinuousMap (t, g⁻¹ • z) ∈ g • interior O :=
            ⟨_, (hΦ_symm_mem_int t _).mpr hg', rfl⟩
          rw [pasteIntFun_of_mem_int hO_disj Φ.symm t hg, pasteIntFun_of_mem_int hO_disj Φ t him,
            inv_smul_smul, Φ.apply_symm_apply_slice, smul_inv_smul]
        · rw [pasteIntFun_of_not_mem_iUnion_int Φ.symm t hz,
            pasteIntFun_of_not_mem_iUnion_int Φ t hz]
      continuous_toFun := continuous_fst.prodMk hcont_fwd
      continuous_invFun := continuous_fst.prodMk hcont_inv }
  exact
    { toContinuousMap := ⟨pasteIntFun G O Φ, hcont_fwd⟩
      isHomeomorph_total' := totalH.isHomeomorph
      map_zero_left' := fun z ↦ by
        by_cases hz : z ∈ ⋃ g : G, g • interior O
        · obtain ⟨g, hg⟩ := mem_iUnion.mp hz
          rw [pasteIntFun_of_mem_int hO_disj Φ 0 hg, Φ.map_zero_left, smul_inv_smul]
        · exact pasteIntFun_of_not_mem_iUnion_int Φ 0 hz }

private lemma locallyFiniteInteriorDisjointEquivariantIsotopy_isEquivariant
    (G : Subgroup PSL(2, ℝ)) [DiscreteTopology G] {O : Set ℍ}
    (hO_cpt : IsCompact O) (hO_cl_int : closure (interior O) = O)
    (hO_disj : ∀ g : G, g ≠ 1 → Disjoint (g • interior O) (interior O))
    (Φ : TauCeti.AmbientIsotopy ℍ)
    (hΦ_fix : ∀ (t : I) (z : ℍ), z ∉ interior O → Φ.toContinuousMap (t, z) = z) :
    IsEquivariantAmbientIsotopy G
      (locallyFiniteInteriorDisjointEquivariantIsotopy G hO_cpt hO_cl_int hO_disj Φ hΦ_fix) := by
  rw [isEquivariantAmbientIsotopy_def]; intro t h z
  change pasteIntFun G O Φ (t, h • z) = h • pasteIntFun G O Φ (t, z)
  by_cases hz : z ∈ ⋃ g : G, g • interior O
  · obtain ⟨g, hg⟩ := mem_iUnion.mp hz
    have hhg : h • z ∈ (h * g) • interior O := by
      obtain ⟨u, hu, rfl⟩ := hg; exact ⟨u, hu, by simp [mul_smul]⟩
    rw [pasteIntFun_of_mem_int hO_disj Φ t hhg, pasteIntFun_of_mem_int hO_disj Φ t hg,
      mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]
  · have hhz : h • z ∉ ⋃ g : G, g • interior O := by
      rw [mem_iUnion]; rintro ⟨g, u, hu, huEq⟩
      exact hz (mem_iUnion.mpr ⟨h⁻¹ * g, u, hu, by
        dsimp only at huEq ⊢; rw [mul_smul, huEq, inv_smul_smul]⟩)
    rw [pasteIntFun_of_not_mem_iUnion_int Φ t hhz, pasteIntFun_of_not_mem_iUnion_int Φ t hz]

/-! ### 2. Pair-of-Pants Equivariant Baer Theorem -/

/-- **Pair-of-Pants Equivariant Baer Theorem**: given a discrete subgroup `G ≤ PSL(2, ℝ)`, a
collar extension `H` taking `(interior P_cov)ᶜ` into `(interior P_ext)ᶜ`, two `G`-disjoint
orthogeodesic seams `m₁, m₂` in `P_ext` whose stub boxes lie in `(interior P_cov)ᶜ`, and a compact
fundamental disk `O_ext` tiling `interior P_ext` with `frontier O_ext` contained in
`(interior P_ext)ᶜ ∪ G • m̂₁ ∪ G • m̂₂`, every `G`-equivariant homeomorphism `f : ℍ ≃ₜ ℍ` fixing
`(interior P_cov)ᶜ` pointwise is `G`-equivariantly ambient-isotopic to `id` fixing
`(interior P_cov)ᶜ` pointwise. -/
theorem exists_equivariant_isotopy_of_two_seams_and_fundamental_disk
    (G : Subgroup PSL(2, ℝ)) [DiscreteTopology G]
    {P_cov P_ext : Set ℍ} (hP_cov_sub : interior P_cov ⊆ interior P_ext)
    (hP_ext_inv : ∀ g : G, g • P_ext = P_ext)
    (hP_convex : Convex ℝ (kleinVal '' interior P_ext))
    (H : TauCeti.AmbientIsotopy ℍ)
    (hH_eq : IsEquivariantAmbientIsotopy G H)
    (hH_out : ∀ (s : I) (z : ℍ), z ∉ interior P_cov → H.toContinuousMap (s, z) ∉ interior P_cov)
    (hH_final : ∀ z : ℍ, z ∉ interior P_cov → H.finalHomeomorph z ∉ interior P_ext)
    (m₁ m₂ : PSL(2, ℝ)) {L₁ L₂ w₀ η ε₀ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hη : 0 < η) (hηw : η < w₀) (hε₀ : 0 < ε₀)
    (hm₁_in : geodesicLine m₁ '' Ioo (-w₀) (L₁ + w₀) ⊆ interior P_ext)
    (hm₁_ends : geodesicLine m₁ (-w₀) ∉ interior P_ext ∧ geodesicLine m₁ (L₁ + w₀) ∉ interior P_ext)
    (hm₁_line : Set.range (geodesicLine m₁) ∩ interior P_ext ⊆ seamArc m₁ (-w₀) (L₁ + w₀))
    (hm₁_disj : ∀ g : G, g ≠ 1 → Disjoint (g • seamArc m₁ (-w₀) (L₁ + w₀))
      (seamArc m₁ (-w₀) (L₁ + w₀)))
    (hm₁_stubs : fermiCoord m₁ '' ((Icc (-w₀) 0 ∪ Icc L₁ (L₁ + w₀)) ×ˢ Icc (-ε₀) ε₀) ⊆
      (interior P_cov)ᶜ)
    (hm₂_in : geodesicLine m₂ '' Ioo (-w₀) (L₂ + w₀) ⊆ interior P_ext)
    (hm₂_ends : geodesicLine m₂ (-w₀) ∉ interior P_ext ∧ geodesicLine m₂ (L₂ + w₀) ∉ interior P_ext)
    (hm₂_line : Set.range (geodesicLine m₂) ∩ interior P_ext ⊆ seamArc m₂ (-w₀) (L₂ + w₀))
    (hm₂_disj : ∀ g : G, g ≠ 1 → Disjoint (g • seamArc m₂ (-w₀) (L₂ + w₀))
      (seamArc m₂ (-w₀) (L₂ + w₀)))
    (hm₂_stubs : fermiCoord m₂ '' ((Icc (-w₀) 0 ∪ Icc L₂ (L₂ + w₀)) ×ˢ Icc (-ε₀) ε₀) ⊆
      (interior P_cov)ᶜ)
    (hm₁₂_disj : ∀ g : G, Disjoint (g • seamArc m₁ (-w₀) (L₁ + w₀))
      (seamArc m₂ (-w₀) (L₂ + w₀)))
    {O_ext : Set ℍ} (e : closedBall (0 : ℂ) 1 ≃ₜ O_ext)
    (he_fr : ∀ u : closedBall (0 : ℂ) 1, (u : ℂ) ∈ sphere (0 : ℂ) 1 ↔ (e u : ℍ) ∈ frontier O_ext)
    (hO_hull : kleinVal '' O_ext = TauCeti.filledHull (kleinVal '' frontier O_ext))
    (hO_intP : interior O_ext ⊆ interior P_ext)
    (hO_fr : frontier O_ext ⊆ (interior P_ext)ᶜ ∪
      (⋃ g : G, g • seamArc m₁ (-w₀) (L₁ + w₀)) ∪
      (⋃ g : G, g • seamArc m₂ (-w₀) (L₂ + w₀)))
    (hO_disj : ∀ g : G, g ≠ 1 → Disjoint (g • interior O_ext) (interior O_ext))
    (hO_tile : interior P_ext ⊆ ⋃ g : G, g • O_ext)
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (g : G) (z : ℍ), f (g • z) = g • f z)
    (hf_out : ∀ z : ℍ, z ∉ interior P_cov → f z = z) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy G Φ ∧
      (∀ (s : I) (z : ℍ), z ∉ interior P_cov → Φ.toContinuousMap (s, z) = z) ∧
      Φ.finalHomeomorph = f := by
  classical
  have hf_out_ext : ∀ z : ℍ, z ∉ interior P_ext → f z = z :=
    fun z hz ↦ hf_out z fun hc ↦ hz (hP_cov_sub hc)
  have hint_inv : ∀ g : G, g • interior P_ext = interior P_ext := fun g ↦ by
    simpa [Set.image_smul, hP_ext_inv g] using (Homeomorph.smul g).image_interior P_ext
  -- Step 1: Straighten `m₁` while fixing `(interior P_ext)ᶜ` and shrunk stub boxes `M₂_stubs`.
  set M₁ : Set ℍ := ⋃ g : G, g • seamArc m₁ (-w₀) (L₁ + w₀)
  have hm₁_cpt : IsCompact (seamArc m₁ (-w₀) (L₁ + w₀)) :=
    seamArc_def m₁ (-w₀) (L₁ + w₀) ▸ isCompact_Icc.image (isometry_geodesicLine m₁).continuous
  have hm₂_cpt : IsCompact (seamArc m₂ (-w₀) (L₂ + w₀)) :=
    seamArc_def m₂ (-w₀) (L₂ + w₀) ▸ isCompact_Icc.image (isometry_geodesicLine m₂).continuous
  have hM₁_closed : IsClosed M₁ :=
    (locallyFinite_smul_compact_seam G hm₁_cpt).isClosed_iUnion fun g ↦
      (hm₁_cpt.image (continuous_const_smul g)).isClosed
  have hM₁_inv : ∀ g : G, g • M₁ = M₁ := fun g ↦ by
    ext z; simp only [M₁, Set.mem_smul_set, mem_iUnion]; constructor
    · rintro ⟨_, ⟨h, u, hu, rfl⟩, rfl⟩; exact ⟨g * h, u, hu, by simp [mul_smul]⟩
    · rintro ⟨h, u, hu, rfl⟩
      exact ⟨(g⁻¹ * h) • u, ⟨g⁻¹ * h, u, hu, rfl⟩, by simp [mul_smul]⟩
  have hM₁_disj_m₂ : Disjoint M₁ (seamArc m₂ (-w₀) (L₂ + w₀)) := by
    rw [Set.disjoint_iUnion_left]; exact hm₁₂_disj
  obtain ⟨r₁₂, hr₁₂, hr₁₂_le⟩ :=
    exists_pos_le_dist_compact_closed hm₂_cpt hM₁_closed hM₁_disj_m₂.symm
  set ε₁ : ℝ := min ε₀ (r₁₂ / 2)
  have hε₁ : 0 < ε₁ := lt_min hε₀ (half_pos hr₁₂)
  set B₂ : Set ℍ := fermiCoord m₂ '' ((Icc (-w₀) 0 ∪ Icc L₂ (L₂ + w₀)) ×ˢ Icc (-ε₁) ε₁)
  have hB₂_cpt : IsCompact B₂ :=
    ((isCompact_Icc.union isCompact_Icc).prod isCompact_Icc).image (fermiCoord m₂).continuous
  set M₂_stubs : Set ℍ := ⋃ g : G, g • B₂
  have hM₂_closed : IsClosed M₂_stubs :=
    (locallyFinite_smul_compact_seam G hB₂_cpt).isClosed_iUnion fun g ↦
      (hB₂_cpt.image (continuous_const_smul g)).isClosed
  have hM₂_inv : ∀ g : G, g • M₂_stubs = M₂_stubs := fun g ↦ by
    ext z; simp only [M₂_stubs, Set.mem_smul_set, mem_iUnion]; constructor
    · rintro ⟨_, ⟨h, u, hu, rfl⟩, rfl⟩; exact ⟨g * h, u, hu, by simp [mul_smul]⟩
    · rintro ⟨h, u, hu, rfl⟩
      exact ⟨(g⁻¹ * h) • u, ⟨g⁻¹ * h, u, hu, rfl⟩, by simp [mul_smul]⟩
  have hM₂_escape : ∀ z ∈ M₂_stubs, ∃ C : Set ℍ, IsConnected C ∧ C ⊆ M₂_stubs ∧ z ∈ C ∧
      (C ∩ (interior P_ext)ᶜ).Nonempty := by
    intro z hz; obtain ⟨g, _, ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩, rfl⟩ := mem_iUnion.mp hz
    have hIr : IsConnected (Icc (-ε₁) ε₁) :=
      ⟨⟨0, ⟨by linarith, hε₁.le⟩⟩, isPreconnected_Icc⟩
    rcases ht with htL | htR
    · refine ⟨g • (fermiCoord m₂ '' (Icc (-w₀) 0 ×ˢ Icc (-ε₁) ε₁)), ?_, ?_, ?_, ?_⟩
      · have hIt : IsConnected (Icc (-w₀) 0) :=
          ⟨⟨-w₀, left_mem_Icc.mpr (by linarith)⟩, isPreconnected_Icc⟩
        rw [← Set.image_smul, ← Set.image_comp]
        exact (hIt.prod hIr).image _
          ((continuous_const_smul g).comp (fermiCoord m₂).continuous).continuousOn
      · rintro _ ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
        exact mem_iUnion.mpr ⟨g, _, ⟨p, ⟨Or.inl hp1, hp2⟩, rfl⟩, rfl⟩
      · exact ⟨_, ⟨(t, r), ⟨htL, hr⟩, rfl⟩, rfl⟩
      · refine ⟨g • geodesicLine m₂ (-w₀),
          ⟨geodesicLine m₂ (-w₀), ⟨(-w₀, 0), ⟨left_mem_Icc.mpr (by linarith),
            ⟨by linarith, hε₁.le⟩⟩, fermiCoord_zero_snd m₂ (-w₀)⟩, rfl⟩, ?_⟩
        intro hmem; rw [← hint_inv g] at hmem
        obtain ⟨y, hy, hyEq⟩ := hmem; exact hm₂_ends.1 (MulAction.injective g hyEq ▸ hy)
    · refine ⟨g • (fermiCoord m₂ '' (Icc L₂ (L₂ + w₀) ×ˢ Icc (-ε₁) ε₁)), ?_, ?_, ?_, ?_⟩
      · have hIt : IsConnected (Icc L₂ (L₂ + w₀)) :=
          ⟨⟨L₂, left_mem_Icc.mpr (by linarith)⟩, isPreconnected_Icc⟩
        rw [← Set.image_smul, ← Set.image_comp]
        exact (hIt.prod hIr).image _
          ((continuous_const_smul g).comp (fermiCoord m₂).continuous).continuousOn
      · rintro _ ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
        exact mem_iUnion.mpr ⟨g, _, ⟨p, ⟨Or.inr hp1, hp2⟩, rfl⟩, rfl⟩
      · exact ⟨_, ⟨(t, r), ⟨htR, hr⟩, rfl⟩, rfl⟩
      · refine ⟨g • geodesicLine m₂ (L₂ + w₀),
          ⟨geodesicLine m₂ (L₂ + w₀), ⟨(L₂ + w₀, 0), ⟨right_mem_Icc.mpr (by linarith),
            ⟨by linarith, hε₁.le⟩⟩, fermiCoord_zero_snd m₂ (L₂ + w₀)⟩, rfl⟩, ?_⟩
        intro hmem; rw [← hint_inv g] at hmem
        obtain ⟨y, hy, hyEq⟩ := hmem; exact hm₂_ends.2 (MulAction.injective g hyEq ▸ hy)
  have hM₂_disj_m₁ : Disjoint M₂_stubs (seamArc m₁ (-w₀) (L₁ + w₀)) := by
    rw [Set.disjoint_left]; intro z hzM hzm₁
    obtain ⟨g, _, ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩, hEq⟩ := mem_iUnion.mp hzM
    have ht_m₂ : t ∈ Icc (-w₀) (L₂ + w₀) := ht.elim
      (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩)
    have hinv_M₁ : fermiCoord m₂ (t, r) ∈ M₁ := by
      rw [← hM₁_inv g⁻¹]
      exact ⟨z, mem_iUnion.mpr ⟨1, by simpa using hzm₁⟩,
        by dsimp only at hEq ⊢; rw [← hEq, inv_smul_smul]⟩
    have hd := hr₁₂_le (geodesicLine m₂ t) (by rw [seamArc_def]; exact ⟨t, ht_m₂, rfl⟩)
      (fermiCoord m₂ (t, r)) hinv_M₁
    rw [dist_comm, dist_fermiCoord_geodesicLine_self] at hd
    have habs : |r| ≤ ε₁ := abs_le.mpr hr
    linarith [min_le_right ε₀ (r₁₂ / 2)]
  have hf_M₂ : ∀ z ∈ M₂_stubs, f z = z := by
    intro z hz; obtain ⟨g, u, hu, rfl⟩ := mem_iUnion.mp hz
    have hu_sub : u ∈ fermiCoord m₂ '' ((Icc (-w₀) 0 ∪ Icc L₂ (L₂ + w₀)) ×ˢ Icc (-ε₀) ε₀) := by
      obtain ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩ := hu
      have hle : ε₁ ≤ ε₀ := min_le_left _ _
      exact ⟨(t, r), ⟨ht, ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩, rfl⟩
    rw [hf_eq g u, hf_out u (hm₂_stubs hu_sub)]
  have hf_stubs₁ : ∀ t ∈ Icc (-w₀) 0 ∪ Icc L₁ (L₁ + w₀), ∀ r ∈ Icc (-ε₀) ε₀,
      f (fermiCoord m₁ (t, r)) = fermiCoord m₁ (t, r) := fun t ht r hr ↦
    hf_out _ (hm₁_stubs ⟨(t, r), ⟨ht, hr⟩, rfl⟩)
  obtain ⟨Φ₁, hΦ₁_eq, hΦ₁_out, hΦ₁_M₂, hΦ₁_m₁⟩ :=
    exists_equivariant_isotopy_fixing_seam G hP_ext_inv hP_convex hM₂_closed hM₂_inv hM₂_escape
      m₁ hL₁ hη hηw hε₀ hm₁_in hm₁_ends hm₁_line hm₁_disj hM₂_disj_m₁ f hf_eq hf_out_ext hf_M₂
      hf_stubs₁
  -- Step 2: Straighten `m₂` while fixing `(interior P_ext)ᶜ` and `M₁`.
  set f₁ : ℍ ≃ₜ ℍ := f.trans Φ₁.finalHomeomorph
  have hΦ₁_fin_eq (g : G) (z : ℍ) : Φ₁.finalHomeomorph (g • z) = g • Φ₁.finalHomeomorph z := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      (isEquivariantAmbientIsotopy_def G Φ₁).mp hΦ₁_eq 1 g z,
      ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
  have hf₁_eq (g : G) (z : ℍ) : f₁ (g • z) = g • f₁ z := by
    change Φ₁.finalHomeomorph (f (g • z)) = g • Φ₁.finalHomeomorph (f z)
    rw [hf_eq, hΦ₁_fin_eq]
  have hf₁_out (z : ℍ) (hz : z ∉ interior P_ext) : f₁ z = z := by
    change Φ₁.finalHomeomorph (f z) = z
    rw [hf_out_ext z hz, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply, hΦ₁_out 1 z hz]
  have hf₁_M₁ (z : ℍ) (hz : z ∈ M₁) : f₁ z = z := by
    obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.mp hz
    rw [seamArc_def] at hy; obtain ⟨t, ht, rfl⟩ := hy
    rw [hf₁_eq]; congr 1; exact hΦ₁_m₁ t ht
  have hf₁_stubs₂ : ∀ t ∈ Icc (-w₀) 0 ∪ Icc L₂ (L₂ + w₀), ∀ r ∈ Icc (-ε₁) ε₁,
      f₁ (fermiCoord m₂ (t, r)) = fermiCoord m₂ (t, r) := fun t ht r hr ↦ by
    have hmem : fermiCoord m₂ (t, r) ∈ M₂_stubs :=
      mem_iUnion.mpr ⟨1, _, ⟨(t, r), ⟨ht, hr⟩, rfl⟩, one_smul _ _⟩
    change Φ₁.finalHomeomorph (f (fermiCoord m₂ (t, r))) = fermiCoord m₂ (t, r)
    rw [hf_M₂ _ hmem, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply, hΦ₁_M₂ 1 _ hmem]
  have hM₁_escape : ∀ z ∈ M₁, ∃ C : Set ℍ, IsConnected C ∧ C ⊆ M₁ ∧ z ∈ C ∧
      (C ∩ (interior P_ext)ᶜ).Nonempty := by
    intro z hz; obtain ⟨g, u, hu, rfl⟩ := mem_iUnion.mp hz
    refine ⟨g • seamArc m₁ (-w₀) (L₁ + w₀), ?_, ?_, ⟨u, hu, rfl⟩, ?_⟩
    · have hIc : IsConnected (Icc (-w₀) (L₁ + w₀)) :=
        ⟨⟨-w₀, left_mem_Icc.mpr (by linarith)⟩, isPreconnected_Icc⟩
      rw [seamArc_def, ← Set.image_smul, ← Set.image_comp]
      exact hIc.image _
        ((continuous_const_smul g).comp (isometry_geodesicLine m₁).continuous).continuousOn
    · exact fun _ hw ↦ mem_iUnion.mpr ⟨g, hw⟩
    · refine ⟨g • geodesicLine m₁ (-w₀),
        ⟨geodesicLine m₁ (-w₀),
          by rw [seamArc_def]; exact ⟨-w₀, left_mem_Icc.mpr (by linarith), rfl⟩, rfl⟩, ?_⟩
      intro hmem; rw [← hint_inv g] at hmem
      obtain ⟨y, hy, hyEq⟩ := hmem; exact hm₁_ends.1 (MulAction.injective g hyEq ▸ hy)
  obtain ⟨Φ₂, hΦ₂_eq, hΦ₂_out, hΦ₂_M₁, hΦ₂_m₂⟩ :=
    exists_equivariant_isotopy_fixing_seam G hP_ext_inv hP_convex hM₁_closed hM₁_inv hM₁_escape
      m₂ hL₂ hη hηw hε₁ hm₂_in hm₂_ends hm₂_line hm₂_disj hM₁_disj_m₂ f₁ hf₁_eq hf₁_out hf₁_M₁
      hf₁_stubs₂
  -- Step 3: `f₂ = f₁.trans Φ₂.finalHomeomorph` fixes `(interior P_ext)ᶜ ∪ M₁ ∪ M₂` & `∂ O_ext`.
  set f₂ : ℍ ≃ₜ ℍ := f₁.trans Φ₂.finalHomeomorph
  have hΦ₂_fin_eq (g : G) (z : ℍ) : Φ₂.finalHomeomorph (g • z) = g • Φ₂.finalHomeomorph z := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      (isEquivariantAmbientIsotopy_def G Φ₂).mp hΦ₂_eq 1 g z,
      ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
  have hf₂_eq (g : G) (z : ℍ) : f₂ (g • z) = g • f₂ z := by
    change Φ₂.finalHomeomorph (f₁ (g • z)) = g • Φ₂.finalHomeomorph (f₁ z)
    rw [hf₁_eq, hΦ₂_fin_eq]
  have hf₂_out (z : ℍ) (hz : z ∉ interior P_ext) : f₂ z = z := by
    change Φ₂.finalHomeomorph (f₁ z) = z
    rw [hf₁_out z hz, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply, hΦ₂_out 1 z hz]
  have hf₂_M₁ (z : ℍ) (hz : z ∈ M₁) : f₂ z = z := by
    change Φ₂.finalHomeomorph (f₁ z) = z
    rw [hf₁_M₁ z hz, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply, hΦ₂_M₁ 1 z hz]
  have hf₂_M₂ (z : ℍ) (hz : z ∈ ⋃ g : G, g • seamArc m₂ (-w₀) (L₂ + w₀)) : f₂ z = z := by
    obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.mp hz
    rw [seamArc_def] at hy; obtain ⟨t, ht, rfl⟩ := hy
    rw [hf₂_eq]; congr 1; exact hΦ₂_m₂ t ht
  have hf₂_fr (z : ℍ) (hz : z ∈ frontier O_ext) : f₂ z = z := by
    rcases hO_fr hz with (hzOut | hzM₁) | hzM₂
    · exact hf₂_out z hzOut
    · exact hf₂_M₁ z hzM₁
    · exact hf₂_M₂ z hzM₂
  have hf₂_g_fr (g : G) (z : ℍ) (hz : z ∈ g • frontier O_ext) : f₂ z = z := by
    obtain ⟨u, hu, rfl⟩ := hz; rw [hf₂_eq, hf₂_fr u hu]
  -- Step 4: Topology of `O_ext` and proof that `f₂ '' O_ext = O_ext`.
  have hO_cpt : IsCompact O_ext := by
    have h1 : O_ext = Set.range (fun u : closedBall (0 : ℂ) 1 ↦ (e u : ℍ)) := by
      ext z; simp only [mem_range]; constructor
      · intro hz; exact ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)⟩
      · rintro ⟨u, rfl⟩; exact (e u).2
    rw [h1]; exact isCompact_range (continuous_subtype_val.comp e.continuous)
  have hO_cl : IsClosed O_ext := hO_cpt.isClosed
  have hO_int_iff (u : closedBall (0 : ℂ) 1) :
      (e u : ℍ) ∈ interior O_ext ↔ (u : ℂ) ∈ ball (0 : ℂ) 1 := by
    have hfr_eq : frontier O_ext = O_ext \ interior O_ext := by rw [frontier, hO_cl.closure_eq]
    rw [← not_iff_not]; constructor
    · intro hnot hball
      have hmem : (e u : ℍ) ∈ frontier O_ext := hfr_eq.symm ▸ ⟨(e u).2, hnot⟩
      have hsph := (he_fr u).mpr hmem
      rw [mem_sphere_zero_iff_norm] at hsph; rw [mem_ball_zero_iff] at hball; linarith
    · intro hnot hint
      have hsph : (u : ℂ) ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]; rw [mem_ball_zero_iff] at hnot
        exact le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hnot)
      exact (hfr_eq ▸ (he_fr u).mp hsph).2 hint
  have hO_int_eq : interior O_ext =
      (fun u : closedBall (0 : ℂ) 1 ↦ (e u : ℍ)) '' {u | (u : ℂ) ∈ ball (0 : ℂ) 1} := by
    ext z; simp only [mem_image, Set.mem_ofPred_eq]; constructor
    · intro hz
      refine ⟨e.symm ⟨z, interior_subset hz⟩, ?_,
        congrArg Subtype.val (e.apply_symm_apply ⟨z, interior_subset hz⟩)⟩
      exact (hO_int_iff _).mp (by simpa using hz)
    · rintro ⟨u, hu, rfl⟩; exact (hO_int_iff u).mpr hu
  have hO_int_conn : IsConnected (interior O_ext) := by
    rw [hO_int_eq]
    let incl : ℂ → closedBall (0 : ℂ) 1 := fun w ↦
      if hw : w ∈ closedBall (0 : ℂ) 1 then ⟨w, hw⟩ else ⟨0, mem_closedBall_self zero_le_one⟩
    have hEq : {u : closedBall (0 : ℂ) 1 | (u : ℂ) ∈ ball (0 : ℂ) 1} = incl '' ball (0 : ℂ) 1 := by
      ext u; simp only [Set.mem_ofPred_eq, mem_image, incl]; constructor
      · intro hu; exact ⟨u.1, hu, by simp [u.2]⟩
      · rintro ⟨w, hw, rfl⟩; simp [ball_subset_closedBall hw, hw]
    have hincl_cont : ContinuousOn incl (ball (0 : ℂ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : (ball (0 : ℂ) 1).domRestrict incl =
          fun w : ball (0 : ℂ) 1 ↦ (⟨(w : ℂ), ball_subset_closedBall w.2⟩ : closedBall (0 : ℂ) 1) :=
        funext fun w ↦ by
          change incl (w : ℂ) = _; dsimp only [incl]
          split_ifs with h
          · rfl
          · exact absurd (ball_subset_closedBall w.2) h
      rw [hfun]; exact continuous_subtype_val.subtype_mk _
    have hpre_conn : IsConnected {u : closedBall (0 : ℂ) 1 | (u : ℂ) ∈ ball (0 : ℂ) 1} := by
      rw [hEq]
      exact ⟨⟨incl 0, 0, mem_ball_self zero_lt_one, rfl⟩,
        (convex_ball (0 : ℂ) 1).isPreconnected.image incl hincl_cont⟩
    exact hpre_conn.image _ (continuous_subtype_val.comp e.continuous).continuousOn
  have hO_cl_int : closure (interior O_ext) = O_ext := by
    refine Subset.antisymm (closure_minimal interior_subset hO_cl) fun z hz ↦ ?_
    set u : closedBall (0 : ℂ) 1 := e.symm ⟨z, hz⟩
    have hu_eq : (e u : ℍ) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
    rw [← hu_eq, mem_closure_iff_seq_limit]
    let seq : ℕ → closedBall (0 : ℂ) 1 := fun n ↦
      ⟨((1 : ℝ) - 1 / ((n : ℝ) + 2)) • (u : ℂ), by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]
        have hle := mem_closedBall_zero_iff.mp u.2
        have hdiv0 : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
        nlinarith [norm_nonneg (u : ℂ)]⟩
    refine ⟨fun n ↦ (e (seq n) : ℍ), fun n ↦ (hO_int_iff (seq n)).mpr ?_, ?_⟩
    · have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
      have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have hnorm : ‖(u : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
      rw [mem_ball_zero_iff,
        show (seq n : ℂ) = ((1 : ℝ) - 1 / ((n : ℝ) + 2)) • (u : ℂ) from rfl,
        norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (u : ℂ)]
    · have htend_c : Tendsto (fun n : ℕ ↦ (seq n : ℂ)) atTop (𝓝 (u : ℂ)) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine this.congr fun n ↦ ?_
          dsimp only [Function.comp]; push_cast; ring_nf
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub h1
        have hsm := h0.smul_const (u : ℂ)
        simpa [seq] using hsm
      exact ((continuous_subtype_val.comp e.continuous).continuousAt.tendsto).comp
        (tendsto_subtype_rng.mpr htend_c)
  have hO_int_disj_fr (g : G) : Disjoint (interior O_ext) (g • frontier O_ext) := by
    rw [Set.disjoint_left]; intro z hzI hzf
    have hzfO : z ∈ g • O_ext :=
      smul_set_mono (by rw [frontier, hO_cl.closure_eq]; exact Set.sdiff_subset) hzf
    have hzf_not : z ∉ g • interior O_ext := by
      rintro ⟨u, huI, huEq⟩; obtain ⟨v, hvF, hvEq⟩ := hzf
      have h1 : u = v := MulAction.injective g (huEq.trans hvEq.symm)
      rw [frontier, hO_cl.closure_eq] at hvF; exact hvF.2 (h1 ▸ huI)
    exact not_mem_iUnion_int_of_mem_frontier hO_cl_int hO_disj hzfO hzf_not
      (mem_iUnion.mpr ⟨1, by simpa using hzI⟩)
  have hf₂_pres_O : f₂ '' O_ext = O_ext := by
    set w₀_pt : ℍ := (e ⟨0, mem_closedBall_self zero_le_one⟩ : ℍ)
    have hw₀_int : w₀_pt ∈ interior O_ext := (hO_int_iff _).mpr (mem_ball_self zero_lt_one)
    set x₀ : ℍ := f₂.symm w₀_pt
    have hx₀_intP : x₀ ∈ interior P_ext := by
      by_contra hnot
      have := hf₂_out x₀ hnot
      rw [show f₂ x₀ = w₀_pt from f₂.apply_symm_apply w₀_pt] at this
      exact hnot (this.symm ▸ hO_intP hw₀_int)
    obtain ⟨g, hx₀_gO⟩ := mem_iUnion.mp (hO_tile hx₀_intP)
    have hx₀_gInt : x₀ ∈ g • interior O_ext := by
      by_contra hnot
      have hfr : x₀ ∈ g • frontier O_ext := by
        obtain ⟨u, huO, huEq⟩ := hx₀_gO
        refine ⟨u, ?_, huEq⟩
        rw [frontier, hO_cl.closure_eq]
        exact ⟨huO, fun huI ↦ hnot ⟨u, huI, huEq⟩⟩
      have hfx : f₂ x₀ = x₀ := hf₂_g_fr g x₀ hfr
      rw [show f₂ x₀ = w₀_pt from f₂.apply_symm_apply w₀_pt] at hfx
      exact Set.disjoint_left.mp (hO_int_disj_fr g) hw₀_int (hfx ▸ hfr)
    have hdisj_fS : Disjoint (f₂ '' interior O_ext) (g⁻¹ • frontier O_ext) := by
      rw [Set.disjoint_left]; rintro _ ⟨y, hyI, rfl⟩ hfr
      have h1 : f₂ (f₂ y) = f₂ y := hf₂_g_fr g⁻¹ (f₂ y) hfr
      exact Set.disjoint_left.mp (hO_int_disj_fr g⁻¹) hyI (f₂.injective h1 ▸ hfr)
    have hy₀_mem : g⁻¹ • w₀_pt ∈ f₂ '' interior O_ext := by
      refine ⟨g⁻¹ • x₀, ?_, ?_⟩
      · obtain ⟨u, huI, huEq⟩ := hx₀_gInt
        dsimp only at huEq; rw [← huEq, inv_smul_smul]; exact huI
      · rw [hf₂_eq]; simp [x₀]
    have hS_sub : f₂ '' interior O_ext ⊆ g⁻¹ • interior O_ext := by
      have hconn : IsConnected (f₂ '' interior O_ext) :=
        hO_int_conn.image f₂ f₂.continuous.continuousOn
      have hopen₁ : IsOpen (g⁻¹ • interior O_ext) :=
        (Homeomorph.smul g⁻¹).isOpenMap _ isOpen_interior
      have hopen₂ : IsOpen (g⁻¹ • O_ext)ᶜ :=
        ((Homeomorph.smul g⁻¹).isClosedMap _ hO_cl).isOpen_compl
      have hcov : f₂ '' interior O_ext ⊆ (g⁻¹ • interior O_ext) ∪ (g⁻¹ • O_ext)ᶜ := fun z hz ↦ by
        by_cases h1 : z ∈ g⁻¹ • interior O_ext
        · exact Or.inl h1
        · right; intro hzO
          have hfr : z ∈ g⁻¹ • frontier O_ext := by
            obtain ⟨u, huO, rfl⟩ := hzO
            exact ⟨u, by
              rw [frontier, hO_cl.closure_eq]; exact ⟨huO, fun huI ↦ h1 ⟨u, huI, rfl⟩⟩, rfl⟩
          exact Set.disjoint_left.mp hdisj_fS hz hfr
      have hdisj12 : Disjoint (g⁻¹ • interior O_ext) (g⁻¹ • O_ext)ᶜ :=
        Set.disjoint_compl_right_iff_subset.mpr (smul_set_mono interior_subset)
      rcases hconn.isPreconnected.subset_or_subset hopen₁ hopen₂ hdisj12 hcov with hsub | hsub
      · exact hsub
      · exfalso; exact hsub hy₀_mem (smul_set_mono interior_subset ⟨w₀_pt, hw₀_int, rfl⟩)
    have hS_sup : g⁻¹ • interior O_ext ⊆ f₂ '' interior O_ext := by
      have hconn_g : IsConnected (g⁻¹ • interior O_ext) := by
        rw [← Set.image_smul]
        exact hO_int_conn.image _ (continuous_const_smul g⁻¹).continuousOn
      have hconn : IsConnected (f₂.symm '' (g⁻¹ • interior O_ext)) :=
        hconn_g.image f₂.symm f₂.symm.continuous.continuousOn
      have hdisj_sf : Disjoint (f₂.symm '' (g⁻¹ • interior O_ext)) (frontier O_ext) := by
        rw [Set.disjoint_left]; rintro _ ⟨y, hyI, rfl⟩ hfr
        have h1 : f₂ (f₂.symm y) = f₂.symm y := hf₂_fr (f₂.symm y) hfr
        rw [f₂.apply_symm_apply] at h1
        have hgy : g • y ∈ interior O_ext := by obtain ⟨u, hu, rfl⟩ := hyI; simpa using hu
        exact Set.disjoint_left.mp (hO_int_disj_fr g) hgy ⟨y, h1.symm ▸ hfr, rfl⟩
      have hcov : f₂.symm '' (g⁻¹ • interior O_ext) ⊆ interior O_ext ∪ O_extᶜ := fun z hz ↦ by
        by_cases h1 : z ∈ interior O_ext
        · exact Or.inl h1
        · right; intro hzO
          exact Set.disjoint_left.mp hdisj_sf hz
            (by rw [frontier, hO_cl.closure_eq]; exact ⟨hzO, h1⟩)
      have hsub_symm : f₂.symm '' (g⁻¹ • interior O_ext) ⊆ interior O_ext := by
        rcases hconn.isPreconnected.subset_or_subset isOpen_interior hO_cl.isOpen_compl
            (Set.disjoint_compl_right_iff_subset.mpr interior_subset) hcov with h | h
        · exact h
        · exfalso
          have hmem : g⁻¹ • x₀ ∈ f₂.symm '' (g⁻¹ • interior O_ext) := by
            refine ⟨g⁻¹ • w₀_pt, ⟨w₀_pt, hw₀_int, rfl⟩, ?_⟩
            apply f₂.injective; rw [f₂.apply_symm_apply, hf₂_eq, show f₂ x₀ = w₀_pt from
              f₂.apply_symm_apply w₀_pt]
          have hgx₀ : g⁻¹ • x₀ ∈ interior O_ext := by
            obtain ⟨u, hu, huEq⟩ := hx₀_gInt
            dsimp only at huEq; rw [← huEq, inv_smul_smul]; exact hu
          exact h hmem (interior_subset hgx₀)
      intro y hy; exact ⟨f₂.symm y, hsub_symm ⟨y, hy, rfl⟩, f₂.apply_symm_apply y⟩
    have hS_eq : f₂ '' interior O_ext = g⁻¹ • interior O_ext := Subset.antisymm hS_sub hS_sup
    have hf₂O_eq : f₂ '' O_ext = g⁻¹ • O_ext := by
      have h1 : closure (f₂ '' interior O_ext) = f₂ '' O_ext := by
        rw [← f₂.image_closure, hO_cl_int]
      have h2 : closure (g⁻¹ • interior O_ext) = g⁻¹ • O_ext := by
        have := (Homeomorph.smul g⁻¹).image_closure (interior O_ext)
        simpa [Set.image_smul, hO_cl_int] using this.symm
      rw [← h1, hS_eq, h2]
    have hg1 : g = 1 := by
      by_contra hne
      have hfr_eq : g⁻¹ • frontier O_ext = frontier O_ext := by
        have h1 : f₂ '' frontier O_ext = frontier O_ext := by
          ext z; simp only [mem_image]; constructor
          · rintro ⟨u, hu, rfl⟩; rwa [hf₂_fr u hu]
          · intro hz; exact ⟨z, hz, hf₂_fr z hz⟩
        have h2 : f₂ '' frontier O_ext = g⁻¹ • frontier O_ext := by
          rw [frontier, hO_cl.closure_eq, Set.image_sdiff f₂.injective, hf₂O_eq, hS_eq]
          ext z; simp only [Set.mem_smul_set, Set.mem_sdiff]; constructor
          · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
            exact ⟨u, ⟨hu, fun huI ↦ hnot ⟨u, huI, rfl⟩⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hnot⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, fun ⟨v, hvI, hvEq⟩ ↦
              hnot (MulAction.injective g⁻¹ hvEq ▸ hvI)⟩
        exact h2.symm.trans h1
      have hJ_O : TauCeti.IsJordanCurve (kleinVal '' frontier O_ext) := by
        let ψ : ℂ → ℂ := fun w ↦
          if hw : w ∈ closedBall (0 : ℂ) 1 then kleinVal (e ⟨w, hw⟩) else 0
        have hψ_cont : ContinuousOn ψ (sphere (0 : ℂ) 1) := by
          refine ContinuousOn.mono ?_ sphere_subset_closedBall
          rw [continuousOn_iff_continuous_domRestrict]
          exact ((continuous_subtype_val.comp kleinHomeomorph.continuous).comp
            (continuous_subtype_val.comp e.continuous)).congr fun w ↦ by
              change kleinVal (e w) = if hw : (w : ℂ) ∈ closedBall (0 : ℂ) 1 then
                kleinVal (e ⟨(w : ℂ), hw⟩) else 0
              simp [w.2]
        have hψ_inj : Set.InjOn ψ (sphere (0 : ℂ) 1) := fun x hx y hy hxy ↦ by
          simp only [ψ, sphere_subset_closedBall hx, sphere_subset_closedBall hy,
            ↓reduceDIte] at hxy
          exact congrArg Subtype.val (e.injective (Subtype.ext
            (kleinHomeomorph.injective (Subtype.ext hxy))))
        have hψ_im : ψ '' sphere (0 : ℂ) 1 = kleinVal '' frontier O_ext := by
          ext w; simp only [mem_image]; constructor
          · rintro ⟨u, hu, rfl⟩
            simp only [ψ, sphere_subset_closedBall hu, ↓reduceDIte]
            exact ⟨(e ⟨u, sphere_subset_closedBall hu⟩ : ℍ), (he_fr _).mp hu, rfl⟩
          · rintro ⟨z, hz, rfl⟩
            have hzO : z ∈ O_ext := by rw [frontier, hO_cl.closure_eq] at hz; exact hz.1
            set u := e.symm ⟨z, hzO⟩
            have hu_sph : (u : ℂ) ∈ sphere (0 : ℂ) 1 := (he_fr u).mpr (by simpa [u] using hz)
            refine ⟨(u : ℂ), hu_sph, ?_⟩
            simp only [ψ, u.2, ↓reduceDIte, Subtype.coe_eta]
            congr 1; exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hzO⟩)
        exact hψ_im ▸ (TauCeti.isJordanCurve_sphere (0 : ℂ) zero_lt_one).image hψ_cont hψ_inj
      have hJ_ball : kleinVal '' frontier O_ext ⊆ ball (0 : ℂ) 1 := by
        rintro _ ⟨z, -, rfl⟩; exact (kleinHomeomorph z).2
      obtain ⟨-, hD_iff, -⟩ := klein_smul_filledHull (g⁻¹ : PSL(2, ℝ)) hJ_O hJ_ball
      have hJ_inv : (fun z : ℍ ↦ kleinVal ((g⁻¹ : PSL(2, ℝ)) • z)) ''
          (kleinHomeomorph.symm '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹'
            (kleinVal '' frontier O_ext))) = kleinVal '' frontier O_ext := by
        ext w; simp only [mem_image, mem_preimage]; constructor
        · rintro ⟨_, ⟨u, ⟨z, hz, hzEq⟩, rfl⟩, rfl⟩
          have huz : kleinHomeomorph.symm u = z :=
            kleinHomeomorph.injective (Subtype.ext (by simp [← hzEq, kleinVal_def]))
          rw [huz]; exact ⟨g⁻¹ • z, hfr_eq ▸ ⟨z, hz, rfl⟩, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨y, hy, hyEq⟩ := hfr_eq.symm ▸ hz
          refine ⟨y, ⟨kleinHomeomorph y, ⟨y, hy, rfl⟩,
            kleinHomeomorph.symm_apply_apply y⟩, ?_⟩
          exact congrArg kleinVal hyEq
      have hgO_eq : g⁻¹ • O_ext = O_ext := by
        ext z; constructor
        · rintro ⟨y, hyO, rfl⟩
          have h1 : kleinVal ((g⁻¹ : PSL(2, ℝ)) • y) ∈
              TauCeti.filledHull (kleinVal '' frontier O_ext) := by
            rw [← hJ_inv]; exact (hD_iff y).mp (hO_hull ▸ ⟨y, hyO, rfl⟩)
          obtain ⟨u, huO, huEq⟩ := hO_hull.symm ▸ h1
          have heq : u = g⁻¹ • y := kleinHomeomorph.injective (Subtype.ext huEq)
          dsimp only; rw [← heq]; exact huO
        · intro hzO
          have h1 : kleinVal (g • z) ∈ kleinVal '' O_ext := by
            rw [hO_hull]
            exact (hD_iff (g • z)).mpr (by
              rw [hJ_inv, ← hO_hull]
              have : (g⁻¹ : PSL(2, ℝ)) • (g • z) = z := by
                change g⁻¹ • (g • z) = z; exact inv_smul_smul g z
              rw [this]; exact ⟨z, hzO, rfl⟩)
          obtain ⟨u, huO, huEq⟩ := h1
          have hgu : g • z = u := kleinHomeomorph.injective (Subtype.ext huEq.symm)
          exact ⟨u, huO, by dsimp only; rw [← hgu, inv_smul_smul]⟩
      have hgI_eq : g⁻¹ • interior O_ext = interior O_ext := by
        simpa [Set.image_smul, hgO_eq] using (Homeomorph.smul g⁻¹).image_interior O_ext
      exact Set.disjoint_left.mp (hO_disj g⁻¹ (inv_ne_one.mpr hne))
        (by rw [hgI_eq]; exact hw₀_int) hw₀_int
    rw [hg1, inv_one, one_smul] at hf₂O_eq; exact hf₂O_eq
  -- Step 5: Alexander trick on `O_ext`, extend to `ℍ`, and paste `G`-equivariantly.
  have hf₂_mem_O : ∀ z : ℍ, z ∈ O_ext → f₂ z ∈ O_ext := fun z hz ↦
    hf₂_pres_O ▸ ⟨z, hz, rfl⟩
  have hf₂s_pres_O : ∀ z : ℍ, z ∈ O_ext → f₂.symm z ∈ O_ext := fun z hz ↦ by
    obtain ⟨u, huO, huEq⟩ := hf₂_pres_O.symm ▸ hz
    exact (f₂.symm_apply_eq.mpr huEq.symm) ▸ huO
  let f₂_O : O_ext ≃ₜ O_ext :=
    { toFun := fun z ↦ ⟨f₂.symm z.1, hf₂s_pres_O z.1 z.2⟩
      invFun := fun z ↦ ⟨f₂ z.1, hf₂_mem_O z.1 z.2⟩
      left_inv := fun z ↦ Subtype.ext (f₂.apply_symm_apply z.1)
      right_inv := fun z ↦ Subtype.ext (f₂.symm_apply_apply z.1)
      continuous_toFun := (f₂.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (f₂.continuous.comp continuous_subtype_val).subtype_mk _ }
  let h_ball : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 := (e.trans f₂_O).trans e.symm
  have hh_fix : ∀ u : closedBall (0 : ℂ) 1, ‖(u : ℂ)‖ = 1 → h_ball u = u := fun u hu ↦ by
    have hfr : (e u : ℍ) ∈ frontier O_ext := (he_fr u).mp (mem_sphere_zero_iff_norm.mpr hu)
    apply e.injective; apply Subtype.ext
    change (e (e.symm (f₂_O (e u))) : ℍ) = (e u : ℍ)
    rw [e.apply_symm_apply]
    exact f₂.symm_apply_eq.mpr (hf₂_fr _ hfr).symm
  let Φ_ball : TauCeti.AmbientIsotopy (closedBall (0 : ℂ) 1) :=
    h_ball.alexanderIsotopyClosedBall hh_fix
  have hΦ_ball_fix : ∀ (t : I) (u : closedBall (0 : ℂ) 1),
      u ∈ (Subtype.val ⁻¹' sphere (0 : ℂ) 1 : Set (closedBall (0 : ℂ) 1)) →
      Φ_ball.toContinuousMap (t, u) = u := fun t u hu ↦
    h_ball.alexanderIsotopyClosedBall_apply_of_norm_eq_one hh_fix t u
      (mem_sphere_zero_iff_norm.mp hu)
  let ι_O : closedBall (0 : ℂ) 1 → ℍ := fun u ↦ (e u : ℍ)
  have hι_cont : Continuous ι_O := continuous_subtype_val.comp e.continuous
  have hι_inj : Injective ι_O := Subtype.val_injective.comp e.injective
  let B_sph : Set (closedBall (0 : ℂ) 1) := Subtype.val ⁻¹' sphere (0 : ℂ) 1
  have hι_open : IsOpen (ι_O '' B_sphᶜ) := by
    have h1 : ι_O '' B_sphᶜ = interior O_ext := by
      rw [hO_int_eq]; ext z
      simp only [mem_image, mem_compl_iff, B_sph, mem_preimage, Set.mem_ofPred_eq, ι_O]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2)
          (fun h1 ↦ hu (mem_sphere_zero_iff_norm.mpr h1))), rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, fun hsph ↦ (mem_ball_zero_iff.mp hu).ne
          (mem_sphere_zero_iff_norm.mp hsph), rfl⟩
    rw [h1]; exact isOpen_interior
  set Φ_O : TauCeti.AmbientIsotopy ℍ :=
    extendAmbientIsotopyFromCompact ι_O hι_cont hι_inj hι_open Φ_ball hΦ_ball_fix
  have hΦ_O_fix : ∀ (t : I) (z : ℍ), z ∉ interior O_ext → Φ_O.toContinuousMap (t, z) = z := by
    intro t z hz
    by_cases hzO : z ∈ O_ext
    · set u := e.symm ⟨z, hzO⟩
      have hu_eq : ι_O u = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzO⟩)
      have hu_sph : u ∈ B_sph := (he_fr u).mpr
        (by rw [frontier, hO_cl.closure_eq]; exact ⟨(e u).2, by simpa [ι_O, hu_eq] using hz⟩)
      rw [← hu_eq, extendAmbientIsotopyFromCompact_apply_in ι_O hι_cont hι_inj hι_open Φ_ball
        hΦ_ball_fix t u, hΦ_ball_fix t u hu_sph]
    · exact extendAmbientIsotopyFromCompact_apply_out ι_O hι_cont hι_inj hι_open Φ_ball
        hΦ_ball_fix t (by rintro ⟨u, rfl⟩; exact hzO (e u).2)
  set Φ₃ : TauCeti.AmbientIsotopy ℍ :=
    locallyFiniteInteriorDisjointEquivariantIsotopy G hO_cpt hO_cl_int hO_disj Φ_O hΦ_O_fix
  have hΦ₃_eq : IsEquivariantAmbientIsotopy G Φ₃ :=
    locallyFiniteInteriorDisjointEquivariantIsotopy_isEquivariant G hO_cpt hO_cl_int hO_disj
      Φ_O hΦ_O_fix
  have hΦ₃_out : ∀ (s : I) (z : ℍ), z ∉ interior P_ext → Φ₃.toContinuousMap (s, z) = z := by
    intro s z hz
    change pasteIntFun G O_ext Φ_O (s, z) = z
    refine pasteIntFun_of_not_mem_iUnion_int Φ_O s ?_
    rw [mem_iUnion]; rintro ⟨g, u, hu, rfl⟩
    exact hz (hint_inv g ▸ ⟨u, hO_intP hu, rfl⟩)
  have hΦ₃_final : Φ₃.finalHomeomorph = f₂.symm := Homeomorph.ext fun z ↦ by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    by_cases hz : z ∈ interior P_ext
    · obtain ⟨g, hgz⟩ := mem_iUnion.mp (hO_tile hz)
      change pasteIntFun G O_ext Φ_O (1, z) = f₂.symm z
      rw [pasteIntFun_of_mem_O hO_cl_int hO_disj Φ_O hΦ_O_fix 1 hgz]
      have hgzO : g⁻¹ • z ∈ O_ext := by obtain ⟨u, hu, rfl⟩ := hgz; simpa using hu
      set u := e.symm ⟨g⁻¹ • z, hgzO⟩
      have hu_eq : ι_O u = g⁻¹ • z :=
        congrArg Subtype.val (e.apply_symm_apply ⟨g⁻¹ • z, hgzO⟩)
      rw [← hu_eq, extendAmbientIsotopyFromCompact_apply_in ι_O hι_cont hι_inj hι_open Φ_ball
        hΦ_ball_fix 1 u, ← TauCeti.AmbientIsotopy.final_apply,
        h_ball.alexanderIsotopyClosedBall_final hh_fix u]
      have hval : ι_O (h_ball u) = f₂.symm (g⁻¹ • z) := by
        change (e (e.symm (f₂_O (e u))) : ℍ) = f₂.symm (g⁻¹ • z)
        rw [e.apply_symm_apply]; change f₂.symm (ι_O u) = f₂.symm (g⁻¹ • z); rw [hu_eq]
      rw [hval]
      apply f₂.injective
      rw [hf₂_eq, f₂.apply_symm_apply, smul_inv_smul, f₂.apply_symm_apply]
    · rw [hΦ₃_out 1 z hz]
      exact (f₂.symm_apply_eq.mpr (hf₂_out z hz).symm).symm
  -- Step 6: Combine `Φ₁, Φ₂, Φ₃` and pull back along the collar extension `H`.
  set Ψ_ext : TauCeti.AmbientIsotopy ℍ := (Φ₁.trans Φ₂).trans Φ₃
  have hΨ_eq : IsEquivariantAmbientIsotopy G Ψ_ext := (hΦ₁_eq.trans hΦ₂_eq).trans hΦ₃_eq
  have hΨ_out : ∀ (s : I) (z : ℍ), z ∉ interior P_ext → Ψ_ext.toContinuousMap (s, z) = z := by
    intro s z hz
    rw [TauCeti.AmbientIsotopy.trans_apply, TauCeti.AmbientIsotopy.trans_apply,
      hΦ₁_out s z hz, hΦ₂_out s z hz, hΦ₃_out s z hz]
  have hΨ_final : Ψ_ext.finalHomeomorph = f.symm := Homeomorph.ext fun z ↦ by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, TauCeti.AmbientIsotopy.finalHomeomorph_trans,
      hΦ₃_final]
    change f₂.symm (Φ₂.finalHomeomorph (Φ₁.finalHomeomorph z)) = f.symm z
    apply f₂.injective; rw [f₂.apply_symm_apply]
    change Φ₂.finalHomeomorph (Φ₁.finalHomeomorph z) =
      Φ₂.finalHomeomorph (Φ₁.finalHomeomorph (f (f.symm z)))
    rw [f.apply_symm_apply]
  set Φ_ext : TauCeti.AmbientIsotopy ℍ := Ψ_ext.symm
  have hΦ_ext_out : ∀ (s : I) (z : ℍ), z ∉ interior P_ext → Φ_ext.toContinuousMap (s, z) = z := by
    intro s z hz
    conv_lhs => rw [← hΨ_out s z hz]
    exact Ψ_ext.symm_apply_apply_slice s z
  have hΦ_ext_final : Φ_ext.finalHomeomorph = f := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_symm, hΨ_final, Homeomorph.symm_symm]
  exact exists_equivariant_isotopy_rel_of_collarExtension G H hH_eq hH_out hH_final f hf_eq
    hf_out Φ_ext hΨ_eq.symm hΦ_ext_out hΦ_ext_final

end PantsBaer

end TauCeti.UpperHalfPlane

end
