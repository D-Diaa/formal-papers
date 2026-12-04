/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Fuchsian.EndDecomposition.Separation
public import PaperLib.Analysis.Complex.Fuchsian.FiniteTypeEmbedding
public import Mathlib.GroupTheory.Finiteness

import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# Finite-Type Funnel–Cusp End Decomposition and Cofinite Holomorphic Embedding

This module assembles the regular level-set flow (`EndDecomposition.LevelSet`), finite orbit
classification and cyclic stabilizers (`EndDecomposition.Curves`), local two-sided core separation
(`EndDecomposition.CoreSeparation`), and the three-way Jordan classification of complementary
components (`EndDecomposition.CuspSeparation`, `EndDecomposition.Separation`) into the complete
existence theorem for finite-type end decompositions of finitely generated, discrete, torsion-free,
non-abelian Fuchsian groups `Γ ≤ PSL(2, ℝ)`, and composes it with the Poincaré–Koebe uniformization
machinery of `PaperLib.Analysis.Complex.Fuchsian.FiniteTypeEmbedding`.

Given a finitely generated, discrete, torsion-free, non-abelian subgroup `Γ ≤ PSL(2, ℝ)`:
1. `exists_invariant_regular_levelSet` and `exists_levelSet_global_flow` supply a smooth
   `Γ`-invariant function `F` with regular value `c ∈ (0, 1)`, cocompact connected core component
   `coreComponent F c`, and global `Γ`-equivariant tangent flow `flow`.
2. Deduplicating the finite set of `Γ`-orbit representatives of flow curves in
   `frontier (coreComponent F c)` partitions the complementary components `Ω` of
   `(closure (coreComponent F c))ᶜ` modulo `Γ` into finitely many bounded discs (`g = 1`),
   parabolic cusps (`g ≠ 1` parabolic), and hyperbolic funnels (`g ≠ 1` hyperbolic).
3. Absorbing the compact closures of bounded discs and the compact bands of cusps and funnels into
   `K_supp` produces a `FunnelCuspDecomposition Γ` whose funnel sectors are precisely invariant
   and pairwise disjoint modulo `Γ`.
4. Composing `exists_funnelCuspDecomposition` with `exists_uniformized_gluedSurface_embedding` and
   `exists_cofinite_holomorphic_embedding_of_decomposition` yields the full surface-level and
   universal-cover cofinite holomorphic embedding theorems without assuming an external
   decomposition.

## Main declarations

* `Fuchsian.exists_funnelCuspDecomposition` — every finitely generated, discrete, torsion-free,
  non-abelian Fuchsian group `Γ ≤ PSL(2, ℝ)` admits a `FunnelCuspDecomposition Γ`.
* `Fuchsian.exists_uniformized_gluedSurface_embedding_of_fg` — surface-level cofinite uniformization
  of a finitely generated, discrete, torsion-free, non-abelian Fuchsian group via its glued
  punctured-disc Riemann surface.
* `Fuchsian.exists_cofinite_holomorphic_embedding` — every finitely generated, discrete,
  torsion-free, non-abelian Fuchsian group `Γ ≤ PSL(2, ℝ)` admits an injective equivariant
  holomorphic embedding `f : ℍ → ℍ` into a cofinite Fuchsian group `Φ ≤ PSL(2, ℝ)` contracting all
  `Γ`-displacements.
-/

public section

noncomputable section

open Complex Filter Matrix.ProjectiveSpecialLinearGroup Metric MulAction Set Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Pointwise

namespace Fuchsian

/-! ### 1. Orbit Deduplication and Topological Equivariance Helpers -/

/-- Extract a maximal pairwise-unrelated subset `R ⊆ S` with respect to a reflexive, symmetric
relation `rel` on `α`, covering every element of `S` up to `rel`. -/
private lemma exists_subset_pairwise_not_rel {α : Type*} (rel : α → α → Prop)
    (hrefl : ∀ x, rel x x) (hsym : ∀ x y, rel x y → rel y x) (S : Finset α) :
    ∃ R : Finset α, R ⊆ S ∧
      (∀ x ∈ S, ∃ y ∈ R, rel x y) ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬ rel x y) := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert a S _ ih =>
    obtain ⟨R, hRS, hcov, hpair⟩ := ih
    by_cases hrel : ∃ y ∈ R, rel a y
    · refine ⟨R, hRS.trans (Finset.subset_insert a S), fun x hx ↦ ?_, hpair⟩
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hrel
      · exact hcov x hxS
    · push Not at hrel
      refine ⟨insert a R, Finset.insert_subset_insert a hRS, fun x hx ↦ ?_,
        fun x hx y hy hxy ↦ ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact ⟨x, Finset.mem_insert_self x R, hrefl x⟩
        · obtain ⟨y, hyR, hxy⟩ := hcov x hxS
          exact ⟨y, Finset.mem_insert_of_mem hyR, hxy⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxR <;>
          rcases Finset.mem_insert.mp hy with rfl | hyR
        · exact absurd rfl hxy
        · exact hrel y hyR
        · exact fun h ↦ hrel x hxR (hsym _ _ h)
        · exact hpair x hxR y hyR hxy

/-- The homeomorphism of `ℍ` induced by left multiplication by `h : Γ`. -/
private def smulHomeo {Γ : Subgroup PSL(2, ℝ)} (h : Γ) : ℍ ≃ₜ ℍ where
  toEquiv := MulAction.toPerm h
  continuous_toFun := continuous_const_smul h
  continuous_invFun := continuous_const_smul h⁻¹

private lemma smul_frontier_eq {Γ : Subgroup PSL(2, ℝ)} (h : Γ) (S : Set ℍ) :
    h • frontier S = frontier (h • S) :=
  (smulHomeo h).image_frontier S

private lemma smul_compl_closure_eq {Γ : Subgroup PSL(2, ℝ)} {S : Set ℍ} (h : Γ)
    (hS : h • S = S) : h • (closure S)ᶜ = (closure S)ᶜ := by
  have hcl : h • closure S = closure S := by
    have heq := (smulHomeo h).image_closure S
    change h • closure S = closure (h • S) at heq
    rwa [hS] at heq
  have hcompl := (smulHomeo h).toEquiv.image_compl (closure S)
  change h • (closure S)ᶜ = (h • closure S)ᶜ at hcompl
  rwa [hcl] at hcompl

private lemma smul_connectedComponentIn_compl_closure {Γ : Subgroup PSL(2, ℝ)} {S : Set ℍ}
    (h : Γ) (hS : h • S = S) {z₀ : ℍ} (hz₀ : z₀ ∈ (closure S)ᶜ) :
    h • connectedComponentIn (closure S)ᶜ z₀ = connectedComponentIn (closure S)ᶜ (h • z₀) := by
  have heq := (smulHomeo h).image_connectedComponentIn hz₀
  change h • connectedComponentIn (closure S)ᶜ z₀ =
    connectedComponentIn (h • (closure S)ᶜ) (h • z₀) at heq
  rwa [smul_compl_closure_eq h hS] at heq

/-- If `h : Γ` preserves `S` and `h • Ω₁` meets `Ω₂` for two connected components of `(closure S)ᶜ`,
then `h • Ω₁ = Ω₂`. -/
private lemma smul_compl_component_eq_of_nonempty_inter {Γ : Subgroup PSL(2, ℝ)} {S : Set ℍ}
    (h : Γ) (hS : h • S = S) {z₁ z₂ : ℍ} (hz₁ : z₁ ∈ (closure S)ᶜ)
    (hinter : (h • connectedComponentIn (closure S)ᶜ z₁ ∩
      connectedComponentIn (closure S)ᶜ z₂).Nonempty) :
    h • connectedComponentIn (closure S)ᶜ z₁ = connectedComponentIn (closure S)ᶜ z₂ := by
  rw [smul_connectedComponentIn_compl_closure h hS hz₁] at hinter ⊢
  obtain ⟨w, hw₁, hw₂⟩ := hinter
  exact (connectedComponentIn_eq hw₁).trans (connectedComponentIn_eq hw₂).symm

/-- Every connected component `Ω` of `(closure (coreComponent F c))ᶜ` has a nonempty frontier
contained in `frontier (coreComponent F c)`. -/
private lemma exists_mem_frontier_compl_component {F : ℂ → ℝ} {c : ℝ}
    (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}) (hI_core : c < F UpperHalfPlane.I)
    {z : ℍ} (hz : z ∈ (closure (coreComponent F c))ᶜ) :
    ∃ x ∈ frontier (connectedComponentIn (closure (coreComponent F c))ᶜ z),
      x ∈ frontier (coreComponent F c) := by
  let Ω : Set ℍ := connectedComponentIn (closure (coreComponent F c))ᶜ z
  have hC₀_open : IsOpen (coreComponent F c) := isOpen_coreComponent hF c
  have hΩ_open : IsOpen Ω := isClosed_closure.isOpen_compl.connectedComponentIn
  have hΩ_ne : Ω.Nonempty := ⟨z, mem_connectedComponentIn hz⟩
  have hI_not_Ω : UpperHalfPlane.I ∉ Ω := fun hI ↦
    connectedComponentIn_subset _ _ hI (subset_closure (mem_connectedComponentIn hI_core))
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra hempty
    have hfr_empty : closure Ω \ Ω = ∅ := by
      have h := Set.not_nonempty_iff_eq_empty.mp hempty
      rwa [frontier, hΩ_open.interior_eq] at h
    have hclopen : IsClopen Ω := ⟨closure_subset_iff_isClosed.mp (Set.sdiff_eq_empty.mp hfr_empty),
      hΩ_open⟩
    have : SimplyConnectedSpace ℍ := simplyConnectedSpace_upperHalfPlane
    have huniv : Ω = Set.univ := hclopen.eq_univ hΩ_ne
    exact hI_not_Ω (huniv ▸ Set.mem_univ _)
  obtain ⟨x, hx_fr⟩ := hfr_ne
  refine ⟨x, hx_fr, ?_, ?_⟩
  · by_contra hx_not_cl
    have hcomp_open : IsOpen (connectedComponentIn (closure (coreComponent F c))ᶜ x) :=
      isClosed_closure.isOpen_compl.connectedComponentIn
    obtain ⟨w, hw_x, hw_Ω⟩ :=
      mem_closure_iff.mp hx_fr.1 _ hcomp_open (mem_connectedComponentIn hx_not_cl)
    have heq : connectedComponentIn (closure (coreComponent F c))ᶜ x = Ω :=
      (connectedComponentIn_eq hw_x).trans (connectedComponentIn_eq hw_Ω).symm
    exact hx_fr.2 (hΩ_open.interior_eq.symm ▸ (heq ▸ mem_connectedComponentIn hx_not_cl))
  · rw [hC₀_open.interior_eq]
    intro hx_in
    have hsub : Ω ⊆ (coreComponent F c)ᶜ :=
      (connectedComponentIn_subset _ _).trans (compl_subset_compl.mpr subset_closure)
    exact closure_minimal hsub hC₀_open.isClosed_compl hx_fr.1 hx_in

/-- Given a finite `Γ`-orbit cover `S` of `{F = c}`, extract a deduplicated finite set `R ⊆ S`
of representatives in `frontier (coreComponent F c)` whose flow orbits cover
`frontier (coreComponent F c)` modulo `Γ` and lie in pairwise distinct `Γ`-orbits. -/
private lemma exists_dedup_frontier_representatives {Γ : Subgroup PSL(2, ℝ)}
    {F : ℂ → ℝ} {c : ℝ} (hF : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im})
    (hreg : ∀ z : ℍ, F z = c → fderiv ℝ F (z : ℂ) ≠ 0)
    (hcore_inv : ∀ h : Γ, h • coreComponent F c = coreComponent F c)
    (hfr_sub : frontier (coreComponent F c) ⊆ {z : ℍ | F z = c})
    {flow : {z : ℍ // F z = c} → ℝ → ℍ}
    (hflow0 : ∀ p, flow p 0 = p.1)
    (hflowF : ∀ p t, F (flow p t) = c)
    (hflowD : ∀ p t, HasDerivAt (fun s ↦ (flow p s : ℂ)) (levelFlowField F (flow p t)) t)
    (hflow_add : ∀ (p : {z : ℍ // F z = c}) (t₁ t₂ : ℝ) (hFc : F (flow p t₁) = c),
      flow ⟨flow p t₁, hFc⟩ t₂ = flow p (t₁ + t₂))
    {S : Finset {z : ℍ // F z = c}}
    (hS : ∀ z : ℍ, F z = c → ∃ p ∈ S, ∃ g : Γ, z ∈ g • Set.range (flow p)) :
    ∃ R : Finset {z : ℍ // F z = c},
      (∀ p ∈ R, p.1 ∈ frontier (coreComponent F c)) ∧
      (∀ z ∈ frontier (coreComponent F c), ∃ p ∈ R, ∃ g : Γ, g • z ∈ Set.range (flow p)) ∧
      (∀ p₁ ∈ R, ∀ p₂ ∈ R, p₁ ≠ p₂ → ∀ g : Γ, g • Set.range (flow p₁) ≠ Set.range (flow p₂)) := by
  classical
  let S_fr : Finset {z : ℍ // F z = c} := S.filter fun p ↦ p.1 ∈ frontier (coreComponent F c)
  let rel : {z : ℍ // F z = c} → {z : ℍ // F z = c} → Prop :=
    fun p q ↦ ∃ g : Γ, g • Set.range (flow p) = Set.range (flow q)
  obtain ⟨R, hRS, hcov, hpair⟩ := exists_subset_pairwise_not_rel rel
    (fun p ↦ ⟨1, one_smul _ _⟩)
    (fun p q ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩) S_fr
  refine ⟨R, fun p hp ↦ (Finset.mem_filter.mp (hRS hp)).2, fun z hz ↦ ?_,
    fun p₁ hp₁ p₂ hp₂ hne g hg ↦ hpair p₁ hp₁ p₂ hp₂ hne ⟨g, hg⟩⟩
  obtain ⟨q, hqS, g₁, hgz⟩ := hS z (hfr_sub hz)
  have hg₁_mem : g₁⁻¹ • z ∈ Set.range (flow q) := by
    obtain ⟨w, hw, rfl⟩ := hgz
    rwa [inv_smul_smul]
  obtain ⟨t, ht⟩ := hg₁_mem
  have hqt_fr : flow q t ∈ frontier (coreComponent F c) := by
    rw [ht, ← hcore_inv g₁⁻¹, ← smul_frontier_eq]
    exact ⟨z, hz, rfl⟩
  let qt : {z : ℍ // F z = c} := ⟨flow q t, hflowF q t⟩
  obtain ⟨z₀, hz₀, hqt_Ω⟩ :=
    exists_compl_component_of_mem_frontier_coreComponent hF hreg hflow0 hflowF hflowD qt hqt_fr
  obtain ⟨-, hqt_range_fr, -⟩ := range_levelFlow_subset_frontier_compl_component hF hreg hflow0
    hflowF hflowD hflow_add qt hqt_fr hz₀ hqt_Ω
  have hq_fr : q.1 ∈ frontier (coreComponent F c) := by
    refine hqt_range_fr ⟨-t, ?_⟩
    rw [hflow_add q t (-t) (hflowF q t), add_neg_cancel, hflow0]
  obtain ⟨p, hpR, g₂, hg₂⟩ := hcov q (Finset.mem_filter.mpr ⟨hqS, hq_fr⟩)
  refine ⟨p, hpR, g₂ * g₁⁻¹, ?_⟩
  rw [mul_smul, ← hg₂]
  exact ⟨g₁⁻¹ • z, ⟨t, ht⟩, rfl⟩

private lemma isMulTorsionFree_of_torsionFree (Γ : Subgroup PSL(2, ℝ))
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) : IsMulTorsionFree Γ :=
  ⟨fun n hn a b hab hpow ↦ by
    have hdiv : (a * b⁻¹) ^ n = 1 := by
      rw [hab.inv_right.mul_pow, inv_pow, hpow, mul_inv_cancel]
    have h1 : ((a * b⁻¹ : Γ) : PSL(2, ℝ)) ^ n = 1 := by
      simpa using congrArg Subtype.val hdiv
    exact mul_inv_eq_one.mp (Subtype.ext (htf _ (a * b⁻¹).2 n (Nat.pos_of_ne_zero hn) h1))⟩

/-! ### 2. Existence of Finite-Type Funnel–Cusp Decompositions -/

/-- **Existence of a finite-type funnel–cusp end decomposition.**
Every finitely generated, discrete, torsion-free, non-abelian Fuchsian group `Γ ≤ PSL(2, ℝ)` admits
a `FunnelCuspDecomposition Γ` into a compact core, finitely many cusp horodiscs, and finitely many
precisely-invariant, pairwise disjoint funnel sectors. -/
theorem exists_funnelCuspDecomposition
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hfg : Γ.FG)
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (hnonab : ∃ g₁ ∈ Γ, ∃ g₂ ∈ Γ, g₁ * g₂ ≠ g₂ * g₁) :
    Nonempty (FunnelCuspDecomposition Γ) := by
  classical
  have : IsMulTorsionFree Γ := isMulTorsionFree_of_torsionFree Γ htf
  have : Infinite Γ := infinite_of_torsionFree_nonabelian Γ htf hnonab
  obtain ⟨g₁, hg₁, g₂, hg₂, hcomm⟩ := hnonab
  have h_nonab : ∃ a b : Γ, ¬ Commute a b :=
    ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩, fun h ↦ hcomm (congrArg Subtype.val h)⟩
  -- Step 1: Smooth regular level set, global flow, and deduplicated frontier representatives.
  obtain ⟨K_conn, K_supp, F, c, -, -, hI_K, hX_path, hKs_cpt, -, hF_smooth, -, hF_inv, hF_ge1,
    hF_supp, hc_pos, hc_lt1, hreg⟩ := exists_invariant_regular_levelSet Γ hfg
  obtain ⟨flow, hflow0, hflowF, hflowD, hflow_add, hflow_smul⟩ :=
    exists_levelSet_global_flow hKs_cpt hF_smooth hF_inv hF_supp hc_pos hreg
  have hcore_inv : ∀ h : Γ, h • coreComponent F c = coreComponent F c :=
    smul_coreComponent hI_K hX_path hF_inv hF_ge1 hc_lt1
  have hI_core : c < F UpperHalfPlane.I :=
    connectedComponentIn_subset _ _ (iUnion_smul_subset_coreComponent hI_K hX_path hF_ge1 hc_lt1
      (mem_iUnion.mpr ⟨1, by simpa using hI_K⟩))
  obtain ⟨hfr_sub, hcl_sub⟩ := frontier_coreComponent_subset_levelSet hF_smooth hF_supp hc_pos
  obtain ⟨S, hS⟩ := exists_finset_levelFlow_orbits hKs_cpt hF_smooth hF_inv hF_supp hc_pos hreg
    hflow0 hflowF hflowD
  obtain ⟨R, hR_fr, hR_cov, hR_pair⟩ := exists_dedup_frontier_representatives hF_smooth hreg
    hcore_inv hfr_sub hflow0 hflowF hflowD hflow_add hS
  -- Step 2: Assign each representative `p ∈ R` its complementary component `Ω p` and return data.
  let Idx := {p : {z : ℍ // F z = c} // p ∈ R}
  choose z₀ hz₀ hp_Ω using fun p : Idx ↦
    exists_compl_component_of_mem_frontier_coreComponent hF_smooth hreg hflow0 hflowF hflowD
      p.1 (hR_fr p.1 p.2)
  let Ω : Idx → Set ℍ := fun p ↦ connectedComponentIn (closure (coreComponent F c))ᶜ (z₀ p)
  choose T g hT_pos _ hflow_zpow _ hperiod_inj hstab_range using fun p : Idx ↦
    exists_minimal_returnTime hKs_cpt hF_smooth hF_inv hF_supp hc_pos hreg hflow0 hflowF hflowD
      hflow_add hflow_smul p.1
  -- Step 3: Partition `Idx` into bounded discs, cusps, and funnels and extract geometric data.
  let DiscIdx := {p : Idx // g p = 1}
  let CuspIdx := {p : Idx // g p ≠ 1 ∧ IsParabolic ((g p : Γ) : PSL(2, ℝ))}
  let FunnelIdx := {p : Idx // g p ≠ 1 ∧ ¬ IsParabolic ((g p : Γ) : PSL(2, ℝ))}
  have hdisc_cpt : ∀ d : DiscIdx, IsCompact (closure (Ω d.1)) := fun d ↦ by
    have hd := compact_closure_of_return_eq_one hF_smooth hI_K hX_path hF_inv hF_ge1 hc_lt1 hreg
      hflow0 hflowF hflowD hflow_add d.1.1 (hR_fr d.1.1 d.1.2) (hT_pos d.1)
      (by simpa [d.2] using hflow_zpow d.1) (hperiod_inj d.1)
      (by simpa [d.2] using hstab_range d.1) (hz₀ d.1) (hp_Ω d.1)
    exact hd.2.2.2.2.2
  have hcusp_ex : ∀ i : CuspIdx, ∃ (g₀ : Γ) (s : PSL(2, ℝ)) (w H : ℝ) (K_band : Set ℍ),
      0 < w ∧ 0 < H ∧ IsCompact K_band ∧
      s * (g₀ : PSL(2, ℝ)) * s⁻¹ = upperRightHom w ∧
      ∀ z ∈ Ω i.1, H < (s • z).im ∨ ∃ n : ℤ, ((g i.1) ^ n) • z ∈ K_band := fun i ↦ by
    obtain ⟨g₀, s, w, -, hw, hconj, -, -, -, -, -, -, H, K_band, hH, hK, -, hcov⟩ :=
      cusp_region_of_isParabolic h_nonab hF_smooth hI_K hX_path hF_inv hF_ge1 hc_lt1 hreg hflow0
        hflowF hflowD hflow_add i.1.1 (hR_fr i.1.1 i.1.2) (hT_pos i.1) i.2.2 (hflow_zpow i.1)
        (hperiod_inj i.1) (hstab_range i.1) (hz₀ i.1) (hp_Ω i.1)
    exact ⟨g₀, s, w, H, K_band, hw, hH, hK, hconj, hcov⟩
  choose g₀_c s_c w_c H_c K_c hw_c hH_c hK_c hconj_c hcov_c using hcusp_ex
  have hfunnel_ex : ∀ j : FunnelIdx, ∃ (g₁ : Γ) (s : PSL(2, ℝ)) (ℓ θ₁ : ℝ) (K_band : Set ℍ),
      (g₁ = g j.1 ∨ g₁ = (g j.1)⁻¹) ∧ 0 < ℓ ∧ 0 < θ₁ ∧ θ₁ < Real.pi ∧ IsCompact K_band ∧
      s * (g₁ : PSL(2, ℝ)) * s⁻¹ = (Matrix.SpecialLinearGroup.dilation ℓ : PSL(2, ℝ)) ∧
      frontier (Ω j.1) = Set.range (flow j.1.1) ∧
      {h : Γ | h • Ω j.1 = Ω j.1} = (Subgroup.zpowers (g j.1) : Set Γ) ∧
      {z : ℍ | ((s • z : ℍ) : ℂ).arg < θ₁} ⊆ Ω j.1 ∧
      ∀ z ∈ Ω j.1, ((s • z : ℍ) : ℂ).arg < θ₁ ∨ ∃ n : ℤ, ((g j.1) ^ n) • z ∈ K_band := fun j ↦ by
    obtain ⟨s₀, ℓ, hℓ, hconj₀⟩ :=
      (isParabolic_or_exists_conj_dilation j.2.1).resolve_left j.2.2
    obtain ⟨g₁, s, hg₁, hconj, -, -, -, -, hfrΩ, hstabΩ, θ₁, K_band, hθ₁, hθ₁_pi, hK, hsec,
      hcov⟩ := funnel_region_of_conj_dilation h_nonab hF_smooth hI_K hX_path hF_inv hF_ge1 hc_lt1
      hreg hflow0 hflowF hflowD hflow_add j.1.1 (hR_fr j.1.1 j.1.2) (hT_pos j.1) hℓ hconj₀
      (hflow_zpow j.1) (hperiod_inj j.1) (hstab_range j.1) (hz₀ j.1) (hp_Ω j.1)
    exact ⟨g₁, s, ℓ, θ₁, K_band, hg₁, hℓ, hθ₁, hθ₁_pi, hK, hconj, hfrΩ, hstabΩ, hsec, hcov⟩
  choose g₁_f s_f ℓ_f θ_f K_f hg₁_f hℓ_f hθ_f hθ_pi_f hK_f hconj_f hfrΩ_f hstabΩ_f hsec_f
    hcov_f using hfunnel_ex
  -- Step 4: Assemble `FunnelCuspDecomposition Γ`.
  let eC : CuspIdx ≃ Fin (Fintype.card CuspIdx) := Fintype.equivFin CuspIdx
  let eF : FunnelIdx ≃ Fin (Fintype.card FunnelIdx) := Fintype.equivFin FunnelIdx
  let compactCore : Set ℍ :=
    K_supp ∪ (⋃ d : DiscIdx, closure (Ω d.1)) ∪ (⋃ i : CuspIdx, K_c i) ∪
      (⋃ j : FunnelIdx, K_f j)
  refine ⟨{
    compactCore := compactCore
    isCompact_compactCore :=
      ((hKs_cpt.union (isCompact_iUnion hdisc_cpt)).union (isCompact_iUnion hK_c)).union
        (isCompact_iUnion hK_f)
    numCusps := Fintype.card CuspIdx
    cuspScaling := fun i ↦ s_c (eC.symm i)
    cuspWidth := fun i ↦ w_c (eC.symm i)
    cuspWidth_pos := fun i ↦ hw_c (eC.symm i)
    cuspHeight := fun i ↦ H_c (eC.symm i)
    cuspHeight_pos := fun i ↦ hH_c (eC.symm i)
    cuspGen := fun i ↦ g₀_c (eC.symm i)
    cuspGen_conj := fun i z ↦ by
      rw [hconj_c (eC.symm i), TauCeti.UpperHalfPlane.upperRightHom_smul]
      apply UpperHalfPlane.ext
      simp [UpperHalfPlane.coe_vadd, add_comm]
    numFunnels := Fintype.card FunnelIdx
    funnelScaling := fun j ↦ s_f (eF.symm j)
    funnelScale := fun j ↦ Real.exp (ℓ_f (eF.symm j))
    one_lt_funnelScale := fun j ↦ Real.one_lt_exp_iff.mpr (hℓ_f (eF.symm j))
    funnelAngle := fun j ↦ θ_f (eF.symm j)
    funnelAngle_pos := fun j ↦ hθ_f (eF.symm j)
    funnelAngle_lt_pi := fun j ↦ hθ_pi_f (eF.symm j)
    funnelGen := fun j ↦ g₁_f (eF.symm j)
    funnelGen_conj := fun j z ↦ by
      rw [hconj_f (eF.symm j), UpperHalfPlane.pslMk_smul]
      exact UpperHalfPlane.ext (TauCeti.UpperHalfPlane.coe_dilation_smul (ℓ_f (eF.symm j)) z)
    funnel_preciselyInvariant := fun j h z hz hhz ↦ by
      set k := eF.symm j
      have hΩ_eq : h • Ω k.1 = Ω k.1 :=
        smul_compl_component_eq_of_nonempty_inter h (hcore_inv h) (hz₀ k.1)
          ⟨h • z, ⟨z, hsec_f k hz, rfl⟩, hsec_f k hhz⟩
      have hmem : h ∈ Subgroup.zpowers (g k.1) := by
        have : h ∈ {h' : Γ | h' • Ω k.1 = Ω k.1} := hΩ_eq
        rwa [hstabΩ_f k] at this
      rcases hg₁_f k with h1 | h1
      · rwa [h1]
      · rwa [h1, Subgroup.zpowers_inv]
    funnel_disjoint := fun j₁ j₂ hne h z hz₁ hhz₂ ↦ by
      set k₁ := eF.symm j₁
      set k₂ := eF.symm j₂
      have hΩ_eq : h • Ω k₁.1 = Ω k₂.1 :=
        smul_compl_component_eq_of_nonempty_inter h (hcore_inv h) (hz₀ k₁.1)
          ⟨h • z, ⟨z, hsec_f k₁ hz₁, rfl⟩, hsec_f k₂ hhz₂⟩
      have hrange_eq : h • Set.range (flow k₁.1.1) = Set.range (flow k₂.1.1) := by
        rw [← hfrΩ_f k₁, ← hfrΩ_f k₂, smul_frontier_eq, hΩ_eq]
      have hk_ne : k₁.1.1 ≠ k₂.1.1 := fun heq ↦
        hne (eF.symm.injective (Subtype.ext (Subtype.ext heq)))
      exact hR_pair k₁.1.1 k₁.1.2 k₂.1.1 k₂.1.2 hk_ne h hrange_eq
    cover := fun z ↦ by
      by_cases hz_cl : z ∈ closure (coreComponent F c)
      · obtain ⟨h, w, hw_K, hhw⟩ := mem_iUnion.mp (hcl_sub hz_cl)
        exact Or.inl ⟨h⁻¹, Or.inl (Or.inl (Or.inl (by rwa [← hhw, inv_smul_smul])))⟩
      · obtain ⟨x, hx_fr, hx_core⟩ := exists_mem_frontier_compl_component hF_smooth hI_core hz_cl
        obtain ⟨p, hpR, h, hhx⟩ := hR_cov x hx_core
        let idx : Idx := ⟨p, hpR⟩
        have hhz_compl : h • z ∈ (closure (coreComponent F c))ᶜ := by
          rw [← smul_compl_closure_eq h (hcore_inv h)]; exact ⟨z, hz_cl, rfl⟩
        have hhx_fr : h • x ∈ frontier (connectedComponentIn (closure (coreComponent F c))ᶜ
            (h • z)) := by
          rw [← smul_connectedComponentIn_compl_closure h (hcore_inv h) hz_cl, ← smul_frontier_eq]
          exact ⟨x, hx_fr, rfl⟩
        obtain ⟨-, -, huniq⟩ := range_levelFlow_subset_frontier_compl_component hF_smooth hreg
          hflow0 hflowF hflowD hflow_add idx.1 (hR_fr idx.1 idx.2) (hz₀ idx) (hp_Ω idx)
        have hcomp_eq :
            connectedComponentIn (closure (coreComponent F c))ᶜ (h • z) = Ω idx :=
          huniq (h • z) hhz_compl ⟨h • x, hhx, hhx_fr⟩
        have hhz_Ω : h • z ∈ Ω idx := hcomp_eq ▸ mem_connectedComponentIn hhz_compl
        by_cases hg1 : g idx = 1
        · exact Or.inl ⟨h, Or.inl (Or.inl (Or.inr
            (mem_iUnion.mpr ⟨⟨idx, hg1⟩, subset_closure hhz_Ω⟩)))⟩
        · by_cases hpar : IsParabolic ((g idx : Γ) : PSL(2, ℝ))
          · let i : CuspIdx := ⟨idx, hg1, hpar⟩
            rcases hcov_c i (h • z) hhz_Ω with hhoro | ⟨n, hn⟩
            · exact Or.inr (Or.inl ⟨eC i, h, by simpa using hhoro⟩)
            · exact Or.inl ⟨(g idx) ^ n * h, Or.inl (Or.inr
                (mem_iUnion.mpr ⟨i, by rwa [mul_smul]⟩))⟩
          · let j : FunnelIdx := ⟨idx, hg1, hpar⟩
            rcases hcov_f j (h • z) hhz_Ω with hsec | ⟨n, hn⟩
            · exact Or.inr (Or.inr ⟨eF j, h, by simpa using hsec⟩)
            · exact Or.inl ⟨(g idx) ^ n * h, Or.inr
                (mem_iUnion.mpr ⟨j, by rwa [mul_smul]⟩)⟩
  }⟩

/-! ### 3. Cofinite Holomorphic Embeddings for Finitely Generated Fuchsian Groups -/

/-- **Surface-level cofinite uniformization for finitely generated Fuchsian groups.**
Every finitely generated, discrete, torsion-free, non-abelian Fuchsian group `Γ ≤ PSL(2, ℝ)` admits
a `FunnelCuspDecomposition Γ` whose glued punctured-disc Riemann surface `GluedSurface Γ D` is
uniformized by a cofinite Fuchsian group `Φ ≤ PSL(2, ℝ)`, with an equivariant injective holomorphic
lift `f : ℍ → ℍ` contracting all `Γ`-displacements. -/
theorem exists_uniformized_gluedSurface_embedding_of_fg
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hfg : Γ.FG)
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (hnonab : ∃ g₁ ∈ Γ, ∃ g₂ ∈ Γ, g₁ * g₂ ≠ g₂ * g₁) :
    ∃ (D : FunnelCuspDecomposition Γ) (Φ : Subgroup PSL(2, ℝ)) (e : Γ ≃* Φ)
      (πCov : ℍ → GluedSurface Γ D) (f : ℍ → ℍ),
      Φ.IsCofinite ∧
      IsQuotientCoveringMap πCov Φ ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) πCov ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
      Function.Injective f ∧
      (∀ z : ℍ, πCov (f z) = gluedIncl D (Quotient.mk (orbitRel Γ ℍ) z)) ∧
      (∀ (g : Γ) (z : ℍ), f (g • z) = e g • f z) ∧
      (∀ (g : Γ) (z : ℍ), dist (e g • f z) (f z) ≤ dist (g • z) z) := by
  obtain ⟨D⟩ := exists_funnelCuspDecomposition Γ hfg htf hnonab
  obtain ⟨Φ, e, πCov, f, h⟩ := exists_uniformized_gluedSurface_embedding Γ htf hnonab D
  exact ⟨D, Φ, e, πCov, f, h⟩

/-- **Cofinite holomorphic embedding of finitely generated Fuchsian groups.**
Every finitely generated, discrete, torsion-free, non-abelian Fuchsian group `Γ ≤ PSL(2, ℝ)` admits
a cofinite Fuchsian group `Φ ≤ PSL(2, ℝ)`, a group isomorphism `e : Γ ≃* Φ`, and an injective
`e`-equivariant holomorphic map `f : ℍ → ℍ` contracting all `Γ`-displacements. -/
theorem exists_cofinite_holomorphic_embedding
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hfg : Γ.FG)
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (hnonab : ∃ g₁ ∈ Γ, ∃ g₂ ∈ Γ, g₁ * g₂ ≠ g₂ * g₁) :
    ∃ (Φ : Subgroup PSL(2, ℝ)) (e : Γ ≃* Φ) (f : ℍ → ℍ),
      Φ.IsCofinite ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ Function.Injective f ∧
        (∀ (g : Γ) (z : ℍ), f (g • z) = e g • f z) ∧
        (∀ (g : Γ) (z : ℍ), dist (e g • f z) (f z) ≤ dist (g • z) z) := by
  obtain ⟨D⟩ := exists_funnelCuspDecomposition Γ hfg htf hnonab
  exact exists_cofinite_holomorphic_embedding_of_decomposition Γ htf hnonab D

end Fuchsian

end
