/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Kazhdan.ZukSpectralCriterion.KazhdanCohomologyRigidity
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Garland Discrete Curvature, Żuk's Link Spectral Criterion, and Witnesses

This module develops discrete link-graph geometry, Garland's discrete curvature energy identities,
Żuk's sharp link spectral-gap criterion (`λ₁ > 1 / 2 ⟹ κ(G, S) ≥ √(2 (2 - 1 / λ₁)) > 0`),
and sharp positive and negative witnesses on `Multiplicative (ZMod 3)`,
`Multiplicative (ZMod 4)`, and `Multiplicative ℤ`. All constructions and proofs are carried out
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.GroupTheory.Kazhdan.linkGraph`: the link graph `L(S)` on a finite symmetric subset
  `S ⊆ G \ {1}`, with adjacency `s ~ t ↔ s⁻¹ * t ∈ S`.
* `PaperLib.GroupTheory.Kazhdan.linkDeg`: link vertex degree `d(s) = |{t ∈ S | s⁻¹ * t ∈ S}|`.
* `PaperLib.GroupTheory.Kazhdan.HasLinkSpectralGap`: normalized link-Laplacian spectral-gap
  predicate `λ₁(L(S)) ≥ λ` for `linkDeg`-mean-zero functions `φ : S → ℝ`.
* `PaperLib.GroupTheory.Kazhdan.linkTotalDeg`, `PaperLib.GroupTheory.Kazhdan.linkWeight`: total
  link degree `M = ∑ s ∈ S, d(s)` and normalized probability weights `μ(s) = d(s) / M`.
* `PaperLib.GroupTheory.Kazhdan.linkMarkovOp`, `PaperLib.GroupTheory.Kazhdan.linkLaplacianOp`:
  link-degree Markov averaging operator `P = ∑ s ∈ S, μ(s) π(s)` and discrete Laplacian
  `A = 1 - P` for a continuous representation `π`.
* `PaperLib.GroupTheory.Kazhdan.zmod3GenSet`, `PaperLib.GroupTheory.Kazhdan.zmod4GenSet`,
  `PaperLib.GroupTheory.Kazhdan.intGenSet`: canonical symmetric generating sets on `ℤ/3ℤ`,
  `ℤ/4ℤ`, and `ℤ`.

## Main results

* `PaperLib.GroupTheory.Kazhdan.linkDeg_inv`: inversion invariance `d(s⁻¹) = d(s)`.
* `PaperLib.GroupTheory.Kazhdan.HasLinkSpectralGap.sum_norm_sq_le`: Hilbert-space extension of
  the scalar link spectral-gap bound.
* `PaperLib.GroupTheory.Kazhdan.isSelfAdjoint_linkMarkovOp`,
  `PaperLib.GroupTheory.Kazhdan.isSelfAdjoint_linkLaplacianOp`: self-adjointness of `P` and `A`
  for finite symmetric `S` and unitary representations `π`.
* `PaperLib.GroupTheory.Kazhdan.garland_discreteCurvature_energy_identity`: Garland's exact energy
  identities relating `Re ⟪A w, w⟫`, single-step Dirichlet energy, link-edge energy, and
  `‖w‖² - ‖P w‖² = 2 Re ⟪A w, w⟫ - ‖A w‖²`.
* `PaperLib.GroupTheory.Kazhdan.zukCriterion_linkLambdaOne_gt_half_kazhdan`: Żuk's criterion
  showing `λ > 1 / 2` implies `IsKazhdanPair G S √(2 (2 - 1 / λ))`, `HasKazhdanPropertyT G`,
  and `√(2 (2 - 1 / λ)) ≤ κ(G, S)` for nonempty `S`.
* `PaperLib.GroupTheory.Kazhdan.zuk_witness_zmod3_sharp`,
  `PaperLib.GroupTheory.Kazhdan.zuk_witness_zmod4`,
  `PaperLib.GroupTheory.Kazhdan.zuk_negative_witness_int`: sharp positive witnesses on `ℤ/3ℤ`
  and `ℤ/4ℤ`, and failure of positive-degree spectral gap, Property `(T)`, and `H¹ = 0` on `ℤ`.

## References

* H. Garland, *p-adic curvature and the cohomology of discrete subgroups of p-adic groups*,
  Ann. of Math. **97** (1973), no. 3, 375–423.
* A. Żuk, *La propriété (T) de Kazhdan pour les groupes agissant sur les polyèdres*,
  C. R. Acad. Sci. Paris Sér. I Math. **323** (1996), no. 5, 453–458.
* A. Żuk, *Property (T) and Kazhdan constants for discrete groups*, Geom. Funct. Anal. **13**
  (2003), no. 3, 643–670.
* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)* (2008), New Mathematical
  Monographs 11, Cambridge University Press, Ch. 5, ISBN 978-0-521-88720-5.
* [J. B. Conway, *A course in functional analysis*][conway1990] (1990), Graduate Texts in
  Mathematics 96, Ch. II, ISBN 0-387-97245-5, Zbl 0706.46003.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173, Ch. 1,
  doi:10.1007/978-3-662-70107-2.

## Tags

Kazhdan Property (T), Zuk criterion, Garland discrete curvature, link graph, spectral gap
-/

public section

namespace PaperLib.GroupTheory.Kazhdan

open PaperLib.GroupTheory.WagnerKazhdanWreath (FirstCohomology HasKazhdanPropertyT IsKazhdanPair
  hasKazhdanPropertyT_finite isKazhdanPair_iff kazhdanConstant kazhdanConstant_eq
  kazhdanConstant_univ_finite_exact mem_oneCocycles_iff no_nontrivial_hom_to_int_of_kazhdanT
  subsingleton_firstCohomology_iff)
open ContRepresentation
open scoped InnerProductSpace

universe u

/-! ### Section 0: Link Graph, Vertex Degrees, and Spectral Gap -/

section LinkGraph

variable {G : Type*} [Group G]

/-- The **link graph** of a symmetric subset `S : Finset G` not containing `1`. -/
def linkGraph (S : Finset G) (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) : SimpleGraph S where
  Adj s t := s.1⁻¹ * t.1 ∈ S
  symm := ⟨fun _ _ h ↦ by have := hsym _ h; rwa [mul_inv_rev, inv_inv] at this⟩
  loopless := ⟨fun s h ↦ h1 (by simpa using h)⟩

/-- Adjacency characterization of `linkGraph`. -/
@[simp, grind =]
theorem linkGraph_adj_iff {S : Finset G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {s t : S} :
    (linkGraph S h1 hsym).Adj s t ↔ s.1⁻¹ * t.1 ∈ S := by
  rfl

/-- The vertex degree of `s : G` in the link graph of `S`. -/
noncomputable def linkDeg (S : Finset G) (s : G) : ℕ :=
  let _ := Classical.decEq G
  (S.filter fun t ↦ s⁻¹ * t ∈ S).card

/-- Definitional unfolding of `linkDeg` for any `DecidableEq G`. -/
theorem linkDeg_eq_card_filter [DecidableEq G] (S : Finset G) (s : G) :
    linkDeg S s = (S.filter fun t ↦ s⁻¹ * t ∈ S).card := by
  unfold linkDeg
  refine congrArg Finset.card ?_
  ext t
  simp

/-- The empty subset has link degree `0` at every element. -/
@[simp]
theorem linkDeg_empty (s : G) : linkDeg (∅ : Finset G) s = 0 := by
  classical
  simp [linkDeg_eq_card_filter]

/-- At the identity `1 : G`, the link degree of `S` equals `S.card`. -/
@[simp]
theorem linkDeg_one (S : Finset G) : linkDeg S (1 : G) = S.card := by
  classical
  simp [linkDeg_eq_card_filter]

/-- Every link degree in `S` is bounded above by `S.card`. -/
theorem linkDeg_le_card (S : Finset G) (s : G) : linkDeg S s ≤ S.card := by
  classical
  rw [linkDeg_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- When `1 ∉ S`, every `s ∈ S` has link degree strictly less than `S.card`. -/
theorem linkDeg_lt_card {S : Finset G} (h1 : (1 : G) ∉ S) {s : G} (hs : s ∈ S) :
    linkDeg S s < S.card := by
  classical
  rw [linkDeg_eq_card_filter]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq
  have hmem : s ∈ S.filter (fun t ↦ s⁻¹ * t ∈ S) := heq.symm ▸ hs
  exact h1 (by simpa using (Finset.mem_filter.mp hmem).2)

/-- Inversion invariance of link vertex degrees: `linkDeg S s⁻¹ = linkDeg S s`. -/
theorem linkDeg_inv (S : Finset G) (s : G) : linkDeg S s⁻¹ = linkDeg S s := by
  classical
  simp only [linkDeg_eq_card_filter]
  exact Finset.card_bij (fun t _ ↦ s * t)
    (fun _ h ↦ by
      rw [Finset.mem_filter] at h ⊢
      exact ⟨by simpa using h.2, by simpa using h.1⟩)
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun u h ↦ ⟨s⁻¹ * u, by
      rw [Finset.mem_filter] at h ⊢
      exact ⟨h.2, by simpa using h.1⟩, by simp⟩)

/-- The **normalized link Laplacian spectral gap predicate**. -/
def HasLinkSpectralGap (S : Finset G) (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (lam : ℝ) : Prop :=
  ∀ φ : S → ℝ, (∑ s : S, (linkDeg S s.1 : ℝ) * φ s = 0) →
    lam * ∑ s : S, (linkDeg S s.1 : ℝ) * (φ s) ^ 2 ≤ (1 / 2 : ℝ) * ∑ s : S, ∑ t : S,
      @ite ℝ ((linkGraph S h1 hsym).Adj s t) (Classical.propDecidable _) ((φ s - φ t) ^ 2) 0

/-- Characterization of `HasLinkSpectralGap`. -/
theorem hasLinkSpectralGap_iff {S : Finset G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {lam : ℝ} :
    HasLinkSpectralGap S h1 hsym lam ↔
      ∀ φ : S → ℝ, (∑ s : S, (linkDeg S s.1 : ℝ) * φ s = 0) →
        lam * ∑ s : S, (linkDeg S s.1 : ℝ) * (φ s) ^ 2 ≤ (1 / 2 : ℝ) * ∑ s : S, ∑ t : S,
          @ite ℝ ((linkGraph S h1 hsym).Adj s t) (Classical.propDecidable _) ((φ s - φ t) ^ 2) 0 :=
  Iff.rfl

/-- Applying `HasLinkSpectralGap` to a weighted mean-zero function `φ : S → ℝ`. -/
theorem HasLinkSpectralGap.rayleigh_le {S : Finset G} {h1 : (1 : G) ∉ S}
    {hsym : ∀ s ∈ S, s⁻¹ ∈ S} {lam : ℝ} (hgap : HasLinkSpectralGap S h1 hsym lam)
    {φ : S → ℝ} (hmean : ∑ s : S, (linkDeg S s.1 : ℝ) * φ s = 0) :
    lam * ∑ s : S, (linkDeg S s.1 : ℝ) * (φ s) ^ 2 ≤ (1 / 2 : ℝ) * ∑ s : S, ∑ t : S,
      @ite ℝ ((linkGraph S h1 hsym).Adj s t) (Classical.propDecidable _) ((φ s - φ t) ^ 2) 0 :=
  hgap φ hmean

/-- `HasLinkSpectralGap` is antitone in the lower spectral bound `lam`. -/
theorem HasLinkSpectralGap.mono {S : Finset G} {h1 : (1 : G) ∉ S} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    {μ lam : ℝ} (hgap : HasLinkSpectralGap S h1 hsym lam) (hμ : μ ≤ lam) :
    HasLinkSpectralGap S h1 hsym μ := fun φ hmean ↦
  (mul_le_mul_of_nonneg_right hμ
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans
    (hgap φ hmean)

/-- Every link graph satisfies `HasLinkSpectralGap` for any nonpositive threshold `lam ≤ 0`. -/
theorem hasLinkSpectralGap_of_nonpos {S : Finset G} {h1 : (1 : G) ∉ S}
    {hsym : ∀ s ∈ S, s⁻¹ ∈ S} {lam : ℝ} (hlam : lam ≤ 0) :
    HasLinkSpectralGap S h1 hsym lam := fun _ _ ↦
  (mul_nonpos_of_nonpos_of_nonneg hlam
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans
    (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))

/-- Every link graph satisfies `HasLinkSpectralGap S h1 hsym 0`. -/
@[simp]
theorem hasLinkSpectralGap_zero (S : Finset G) (h1 : (1 : G) ∉ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) : HasLinkSpectralGap S h1 hsym 0 :=
  hasLinkSpectralGap_of_nonpos le_rfl

/-- The empty link graph trivially satisfies `HasLinkSpectralGap` for every `lam : ℝ`. -/
theorem hasLinkSpectralGap_empty {h1 : (1 : G) ∉ (∅ : Finset G)}
    {hsym : ∀ s ∈ (∅ : Finset G), s⁻¹ ∈ (∅ : Finset G)} (lam : ℝ) :
    HasLinkSpectralGap (∅ : Finset G) h1 hsym lam := fun _ _ ↦ by
  simp

/-- Vector-valued extension of `HasLinkSpectralGap` to any `𝕜`-inner product space (`𝕜 = ℝ` or
`ℂ`), obtained by passing to the finite-dimensional real span of `Set.range f`. -/
theorem HasLinkSpectralGap.sum_norm_sq_le {S : Finset G} {h1 : (1 : G) ∉ S}
    {hsym : ∀ s ∈ S, s⁻¹ ∈ S} {lam : ℝ} (hgap : HasLinkSpectralGap S h1 hsym lam)
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (f : S → H) (hmean : ∑ s : S, (linkDeg S s.1 : 𝕜) • f s = 0) :
    lam * ∑ s : S, (linkDeg S s.1 : ℝ) * ‖f s‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ s : S, ∑ t : S, @ite ℝ ((linkGraph S h1 hsym).Adj s t)
        (Classical.propDecidable _) (‖f s - f t‖ ^ 2) 0 := by
  classical
  -- Step 1: Pass to an orthonormal basis `b` of the finite-dimensional real span `W` of `range f`.
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range f)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let b := stdOrthonormalBasis ℝ W
  let g : S → W := fun s ↦ ⟨f s, Submodule.subset_span ⟨s, rfl⟩⟩
  have hnorm_eq (v : W) : ‖(v : H)‖ ^ 2 = ∑ i, (b.repr v i) ^ 2 := by
    rw [show ‖(v : H)‖ ^ 2 = ‖v‖ ^ 2 from rfl, ← b.repr.norm_map v, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ sq_abs _
  have hsmul : ∀ s : S, (linkDeg S s.1 : ℝ) • f s = (linkDeg S s.1 : 𝕜) • f s := fun s ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.ofReal_natCast]
  have hg_mean : ∑ s : S, (linkDeg S s.1 : ℝ) • g s = 0 := Subtype.ext <| by
    simp only [g, Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero]
    simp_rw [hsmul]
    exact hmean
  -- Step 2: Apply the scalar Rayleigh bound `hgap` to each coordinate `s ↦ b.repr (g s) i`.
  have hpart (i : Fin (Module.finrank ℝ W)) :
      lam * ∑ s : S, (linkDeg S s.1 : ℝ) * (b.repr (g s) i) ^ 2 ≤ (1 / 2 : ℝ) * ∑ s : S, ∑ t : S,
        if (linkGraph S h1 hsym).Adj s t then (b.repr (g s) i - b.repr (g t) i) ^ 2 else 0 :=
    hgap (fun s ↦ b.repr (g s) i) (by
      simpa only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply]
        using congrArg (fun x : W ↦ b.repr x i) hg_mean)
  -- Step 3: Sum the coordinate inequalities over `i` and reassemble `‖·‖²`.
  calc lam * ∑ s : S, (linkDeg S s.1 : ℝ) * ‖f s‖ ^ 2
      = ∑ i, lam * ∑ s : S, (linkDeg S s.1 : ℝ) * (b.repr (g s) i) ^ 2 := by
        simp_rw [show ∀ s : S, ‖f s‖ ^ 2 = ∑ i, (b.repr (g s) i) ^ 2 from fun s ↦ hnorm_eq (g s),
          Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ∑ i, (1 / 2 : ℝ) * ∑ s : S, ∑ t : S, if (linkGraph S h1 hsym).Adj s t then
          (b.repr (g s) i - b.repr (g t) i) ^ 2 else 0 := Finset.sum_le_sum fun i _ ↦ hpart i
    _ = (1 / 2 : ℝ) * ∑ s : S, ∑ t : S,
          if (linkGraph S h1 hsym).Adj s t then ‖f s - f t‖ ^ 2 else 0 := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs
        · exact (Finset.sum_congr rfl fun i _ ↦ by simp [map_sub]).trans (hnorm_eq (g s - g t)).symm
        · simp

end LinkGraph

private lemma re_inner_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x : V) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x

/-! ### Section 1: Garland Discrete Curvature Energy Identity and Żuk's Spectral Criterion -/

section GarlandEnergy

variable {G : Type*} [Group G]

/-- Total link-graph vertex degree `M = ∑ s ∈ S, linkDeg S s`. -/
noncomputable def linkTotalDeg (S : Finset G) : ℝ :=
  ∑ s : S, (linkDeg S s.1 : ℝ)

/-- Total link degree of the empty set is `0`. -/
@[simp]
theorem linkTotalDeg_empty : linkTotalDeg (∅ : Finset G) = 0 := by
  simp [linkTotalDeg]

/-- Total link degree is always nonnegative. -/
theorem linkTotalDeg_nonneg (S : Finset G) : 0 ≤ linkTotalDeg S :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Total link degree is positive whenever `S` is nonempty and every vertex has positive link
degree. -/
theorem linkTotalDeg_pos {S : Finset G} (hS : S.Nonempty)
    (hdeg : ∀ s ∈ S, 0 < linkDeg S s) : 0 < linkTotalDeg S :=
  let ⟨s₀, hs₀⟩ := hS
  Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
    ⟨⟨s₀, hs₀⟩, Finset.mem_univ _, Nat.cast_pos.mpr (hdeg s₀ hs₀)⟩

/-- Total link degree vanishes if and only if every `s ∈ S` has link degree `0`. -/
theorem linkTotalDeg_eq_zero_iff (S : Finset G) :
    linkTotalDeg S = 0 ↔ ∀ s ∈ S, linkDeg S s = 0 := by
  rw [linkTotalDeg, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.cast_nonneg _]
  exact ⟨fun h s hs ↦ Nat.cast_eq_zero.mp (h ⟨s, hs⟩ (Finset.mem_univ _)),
    fun h s _ ↦ Nat.cast_eq_zero.mpr (h s.1 s.2)⟩

/-- Rewriting the `Finset.sum` over `S` of link degrees as `linkTotalDeg S`. -/
theorem sum_linkDeg_eq_linkTotalDeg (S : Finset G) :
    ∑ s ∈ S, (linkDeg S s : ℝ) = linkTotalDeg S :=
  (Finset.sum_attach S fun s ↦ (linkDeg S s : ℝ)).symm

/-- Normalized link-degree probability weight `μ(s) = linkDeg S s / linkTotalDeg S`. -/
noncomputable def linkWeight (S : Finset G) (s : S) : ℝ :=
  (linkDeg S s.1 : ℝ) / linkTotalDeg S

/-- Every normalized link weight is nonnegative. -/
theorem linkWeight_nonneg (S : Finset G) (s : S) : 0 ≤ linkWeight S s :=
  div_nonneg (Nat.cast_nonneg _) (linkTotalDeg_nonneg S)

/-- A vertex `s : S` with positive link degree has positive link weight. -/
theorem linkWeight_pos {S : Finset G} {s : S} (hs : 0 < linkDeg S s.1) :
    0 < linkWeight S s :=
  div_pos (Nat.cast_pos.mpr hs)
    (Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨s, Finset.mem_univ _, Nat.cast_pos.mpr hs⟩)

/-- Every normalized link weight is at most `1`. -/
theorem linkWeight_le_one (S : Finset G) (s : S) : linkWeight S s ≤ 1 := by
  by_cases hM : linkTotalDeg S = 0
  · simp [linkWeight, hM]
  · have hM_pos : 0 < linkTotalDeg S := lt_of_le_of_ne (linkTotalDeg_nonneg S) (Ne.symm hM)
    rw [linkWeight]
    exact (div_le_one hM_pos).mpr
      (Finset.single_le_sum (f := fun t : S ↦ (linkDeg S t.1 : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ s))

/-- A vertex with link degree `0` has link weight `0`. -/
theorem linkWeight_eq_zero_of_linkDeg_eq_zero {S : Finset G} {s : S} (hs : linkDeg S s.1 = 0) :
    linkWeight S s = 0 := by
  simp [linkWeight, hs]

/-- Inversion invariance of normalized link weights for symmetric `S`. -/
theorem linkWeight_inv {S : Finset G} (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (s : S) :
    linkWeight S ⟨s.1⁻¹, hsym _ s.2⟩ = linkWeight S s := by
  simp [linkWeight, linkDeg_inv]

/-- Clearing the denominator in `linkWeight`: `μ(s) * M = d(s)` whenever `M > 0`. -/
theorem linkWeight_mul_linkTotalDeg {S : Finset G} (hM : 0 < linkTotalDeg S) (s : S) :
    linkWeight S s * linkTotalDeg S = (linkDeg S s.1 : ℝ) :=
  div_mul_cancel₀ _ hM.ne'

/-- Normalized link weights sum to `1` whenever `linkTotalDeg S > 0`. -/
theorem sum_linkWeight {S : Finset G} (hM : 0 < linkTotalDeg S) :
    ∑ s : S, linkWeight S s = 1 := by
  simp only [linkWeight, ← Finset.sum_div]
  exact div_self hM.ne'

section Operators

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The link-degree Markov operator `P = ∑ s ∈ S, μ(s) π(s)`. -/
noncomputable def linkMarkovOp (S : Finset G) (π : ContRepresentation ℂ G H) : H →L[ℂ] H :=
  ∑ s : S, (linkWeight S s : ℂ) • π s.1

/-- Application formula for `linkMarkovOp`. -/
@[simp, grind =]
theorem linkMarkovOp_apply (S : Finset G) (π : ContRepresentation ℂ G H) (w : H) :
    linkMarkovOp S π w = ∑ s : S, (linkWeight S s : ℂ) • π s.1 w := by
  simp [linkMarkovOp]

/-- The discrete Laplacian operator `A = 1 - P` associated to `linkMarkovOp S π`. -/
noncomputable def linkLaplacianOp (S : Finset G) (π : ContRepresentation ℂ G H) : H →L[ℂ] H :=
  1 - linkMarkovOp S π

/-- Application formula for `linkLaplacianOp`. -/
@[simp, grind =]
theorem linkLaplacianOp_apply (S : Finset G) (π : ContRepresentation ℂ G H) (w : H) :
    linkLaplacianOp S π w = w - linkMarkovOp S π w := by
  simp [linkLaplacianOp]

/-- `linkMarkovOp` and `linkLaplacianOp` partition the identity operator: `P + A = 1`. -/
theorem linkMarkovOp_add_linkLaplacianOp (S : Finset G) (π : ContRepresentation ℂ G H) :
    linkMarkovOp S π + linkLaplacianOp S π = 1 := by
  simp [linkLaplacianOp]

/-- Any `G`-invariant vector is fixed by `linkMarkovOp S π` whenever `linkTotalDeg S > 0`. -/
theorem linkMarkovOp_apply_of_mem_invariants {S : Finset G} (hM : 0 < linkTotalDeg S)
    {π : ContRepresentation ℂ G H} {w : H} (hw : w ∈ π.invariants) :
    linkMarkovOp S π w = w := by
  rw [linkMarkovOp_apply]
  simp_rw [hw _, ← Finset.sum_smul, ← Complex.ofReal_sum, sum_linkWeight hM,
    Complex.ofReal_one, one_smul]

/-- Any `G`-invariant vector lies in the kernel of `linkLaplacianOp S π` whenever
`linkTotalDeg S > 0`. -/
theorem linkLaplacianOp_apply_of_mem_invariants {S : Finset G} (hM : 0 < linkTotalDeg S)
    {π : ContRepresentation ℂ G H} {w : H} (hw : w ∈ π.invariants) :
    linkLaplacianOp S π w = 0 := by
  rw [linkLaplacianOp_apply, linkMarkovOp_apply_of_mem_invariants hM hw, sub_self]

end Operators

private lemma re_inner_linkMarkovOp (S : Finset G) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) (w x : H) :
    (⟪linkMarkovOp S π w, x⟫_ℂ).re = ∑ s : S, linkWeight S s * (⟪π s.1 w, x⟫_ℂ).re := by
  simp only [linkMarkovOp_apply, sum_inner, inner_smul_left, Complex.conj_ofReal,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma double_sum_link_reindex {S : Finset G} {h1 : (1 : G) ∉ S}
    {hsym : ∀ s ∈ S, s⁻¹ ∈ S} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (hunit : π.IsUnitary) (w : H) :
    (∑ s : S, ∑ t : S, @ite ℝ ((linkGraph S h1 hsym).Adj s t) (Classical.propDecidable _)
      (‖π s.1 w - π t.1 w‖ ^ 2) 0) = ∑ u : S, (linkDeg S u.1 : ℝ) * ‖π u.1 w - w‖ ^ 2 := by
  classical
  -- Step 1: Rewrite both sums over the directed edge set `E ⊆ S × S`.
  let E : Finset (S × S) := Finset.univ.filter fun p ↦ (linkGraph S h1 hsym).Adj p.1 p.2
  rw [show (∑ s : S, ∑ t : S, if (linkGraph S h1 hsym).Adj s t then ‖π s.1 w - π t.1 w‖ ^ 2 else 0)
        = ∑ p ∈ E, ‖π p.1.1 w - π p.2.1 w‖ ^ 2 by rw [← Fintype.sum_prod_type', Finset.sum_filter],
    show (∑ u : S, (linkDeg S u.1 : ℝ) * ‖π u.1 w - w‖ ^ 2) = ∑ p ∈ E, ‖π p.1.1 w - w‖ ^ 2 by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_filter]
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul, linkDeg_eq_card_filter]
      congr 2
      exact Finset.card_bij (fun g hg ↦ ⟨g, (Finset.mem_filter.mp hg).1⟩)
        (fun _ hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun t ht ↦
          ⟨t.1, Finset.mem_filter.mpr ⟨t.2, (Finset.mem_filter.mp ht).2⟩, rfl⟩)]
  -- Step 2: Reindex `E` via the bijection `(s, t) ↦ (s⁻¹ * t, s⁻¹)` and apply unitarity.
  refine Finset.sum_bij (fun p hp ↦
    (⟨p.1.1⁻¹ * p.2.1, (Finset.mem_filter.mp hp).2⟩, ⟨p.1.1⁻¹, hsym _ p.1.2⟩))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [linkGraph_adj_iff, show (p.1.1⁻¹ * p.2.1)⁻¹ * p.1.1⁻¹ = p.2.1⁻¹ by group]
      exact hsym _ p.2.2⟩)
    (fun p₁ _ p₂ _ heq ↦ by
      have h1' : p₁.1.1⁻¹ = p₂.1.1⁻¹ := congrArg (fun q : S × S ↦ q.2.1) heq
      have h2' : p₁.1.1⁻¹ * p₁.2.1 = p₂.1.1⁻¹ * p₂.2.1 := congrArg (fun q : S × S ↦ q.1.1) heq
      exact Prod.ext (Subtype.ext (inv_injective h1'))
        (Subtype.ext (by rw [h1'] at h2'; exact mul_left_cancel h2')))
    (fun q hq ↦ by
      rw [Finset.mem_filter] at hq
      let s : S := ⟨q.2.1⁻¹, hsym _ q.2.2⟩
      let t : S := ⟨q.2.1⁻¹ * q.1.1, by
        have hinv := hsym _ (linkGraph_adj_iff.mp hq.2)
        rwa [mul_inv_rev, inv_inv] at hinv⟩
      exact ⟨(s, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [linkGraph_adj_iff]
        exact (show s.1⁻¹ * t.1 = q.1.1 by simp [s, t]).symm ▸ q.1.2⟩,
        Prod.ext (Subtype.ext (by simp [s, t])) (Subtype.ext (by simp [s]))⟩)
    (fun p _ ↦ congrArg (· ^ 2) ((norm_sub_rev _ _).trans (by
      rw [← show π p.1.1 (π (p.1.1⁻¹ * p.2.1) w - w) = π p.2.1 w - π p.1.1 w by
        rw [map_sub, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left], hunit.norm_map])))

/-- The link Markov operator `linkMarkovOp S π` is self-adjoint for symmetric `S` and unitary
`π`. -/
theorem isSelfAdjoint_linkMarkovOp (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hunit : π.IsUnitary) :
    IsSelfAdjoint (linkMarkovOp S π) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    change ⟪linkMarkovOp S π x, y⟫_ℂ = ⟪x, linkMarkovOp S π y⟫_ℂ
    simp only [linkMarkovOp_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    refine Finset.sum_bij (fun s _ ↦ ⟨s.1⁻¹, hsym _ s.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (inv_injective (congrArg Subtype.val h)))
      (fun s _ ↦ ⟨⟨s.1⁻¹, hsym _ s.2⟩, Finset.mem_univ _, Subtype.ext (inv_inv s.1)⟩) fun s _ ↦ by
      rw [linkWeight_inv hsym s, hunit.inner_map_left]

/-- The link Laplacian `linkLaplacianOp S π` is self-adjoint for symmetric `S` and unitary `π`. -/
theorem isSelfAdjoint_linkLaplacianOp (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hunit : π.IsUnitary) :
    IsSelfAdjoint (linkLaplacianOp S π) :=
  IsSelfAdjoint.sub (IsSelfAdjoint.one _) (isSelfAdjoint_linkMarkovOp S hsym π hunit)

/-- Quadratic-form Dirichlet identity for `linkLaplacianOp` whenever `linkTotalDeg S > 0`. -/
theorem re_inner_linkLaplacianOp_eq_half_sum {S : Finset G} (hM : 0 < linkTotalDeg S)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (hunit : π.IsUnitary) (w : H) :
    (⟪linkLaplacianOp S π w, w⟫_ℂ).re =
      (1 / 2 : ℝ) * ∑ s : S, linkWeight S s * ‖π s.1 w - w‖ ^ 2 := by
  have hμ_sum := sum_linkWeight hM
  simp_rw [show ∀ s : S, linkWeight S s * ‖π s.1 w - w‖ ^ 2 =
    linkWeight S s * (2 * ‖w‖ ^ 2) - 2 * (linkWeight S s * (⟪π s.1 w, w⟫_ℂ).re) from fun s ↦ by
    rw [norm_sub_sq (𝕜 := ℂ), hunit.norm_map, RCLike.re_to_complex]; ring,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hμ_sum, one_mul,
    ← re_inner_linkMarkovOp]
  rw [linkLaplacianOp_apply, inner_sub_left, Complex.sub_re, re_inner_self]
  linarith

/-- The link Laplacian quadratic form `Re ⟪A w, w⟫` is always nonnegative for unitary `π`. -/
theorem re_inner_linkLaplacianOp_nonneg (S : Finset G) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) (hunit : π.IsUnitary) (w : H) :
    0 ≤ (⟪linkLaplacianOp S π w, w⟫_ℂ).re := by
  by_cases hM : linkTotalDeg S = 0
  · have hP : linkMarkovOp S π w = 0 := by
      rw [linkMarkovOp_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hs0 : linkDeg S s.1 = 0 := (linkTotalDeg_eq_zero_iff S).mp hM s.1 s.2
      simp [linkWeight_eq_zero_of_linkDeg_eq_zero hs0]
    rw [linkLaplacianOp_apply, hP, sub_zero, re_inner_self]
    exact sq_nonneg _
  · have hM_pos : 0 < linkTotalDeg S := lt_of_le_of_ne (linkTotalDeg_nonneg S) (Ne.symm hM)
    rw [re_inner_linkLaplacianOp_eq_half_sum hM_pos π hunit w]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun s _ ↦ mul_nonneg (linkWeight_nonneg S s) (sq_nonneg _))

/-- **Garland Discrete Curvature Energy Identity**: exact energy identities relating
`Re ⟪A w, w⟫`, the single-step Dirichlet energy, the link-edge energy, and
`‖w‖² - ‖P w‖² = 2 Re ⟪A w, w⟫ - ‖A w‖²`. -/
theorem garland_discreteCurvature_energy_identity (S : Finset G) (hS : S.Nonempty)
    (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hdeg : ∀ s ∈ S, 0 < linkDeg S s)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (hunit : π.IsUnitary) (w : H) :
    (⟪linkLaplacianOp S π w, w⟫_ℂ).re =
        (1 / 2 : ℝ) * ∑ s : S, linkWeight S s * ‖π s.1 w - w‖ ^ 2 ∧
      (1 / 2 : ℝ) * (∑ s : S, ∑ t : S, @ite ℝ ((linkGraph S h1 hsym).Adj s t)
        (Classical.propDecidable _) (‖π s.1 w - π t.1 w‖ ^ 2) 0) =
        linkTotalDeg S * (⟪linkLaplacianOp S π w, w⟫_ℂ).re ∧
      ‖w‖ ^ 2 - ‖linkMarkovOp S π w‖ ^ 2 =
        2 * (⟪linkLaplacianOp S π w, w⟫_ℂ).re - ‖linkLaplacianOp S π w‖ ^ 2 := by
  have hM_pos := linkTotalDeg_pos hS hdeg
  have hquad := re_inner_linkLaplacianOp_eq_half_sum hM_pos π hunit w
  refine ⟨hquad, ?_, ?_⟩
  · rw [double_sum_link_reindex π hunit w, hquad]
    symm
    rw [← mul_assoc, mul_comm (linkTotalDeg S) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun u _ ↦ by
      rw [← mul_assoc, mul_comm (linkTotalDeg S), linkWeight_mul_linkTotalDeg hM_pos u])
  · rw [show linkMarkovOp S π w = w - linkLaplacianOp S π w by rw [linkLaplacianOp_apply]; abel,
      norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex,
      show (⟪w, linkLaplacianOp S π w⟫_ℂ).re = (⟪linkLaplacianOp S π w, w⟫_ℂ).re by
        rw [← inner_conj_symm, Complex.conj_re]]
    linarith

private lemma spectral_gap_amplification {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hsa : IsSelfAdjoint A)
    (hpos : ∀ v : H, 0 ≤ (⟪A v, v⟫_ℂ).re) (hker : ∀ v : H, A v = 0 → v = 0) {c : ℝ}
    (hc : 0 < c) (hquad : ∀ w : H, c * (⟪A w, w⟫_ℂ).re ≤ ‖A w‖ ^ 2) :
    ∀ v : H, c * ‖v‖ ^ 2 ≤ (⟪A v, v⟫_ℂ).re := by
  have hinner_sa (x y : H) : ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
    have hadj : ContinuousLinearMap.adjoint A = A :=
      (ContinuousLinearMap.star_eq_adjoint A).symm.trans hsa.star_eq
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  -- Step 1: Quadratic-form discriminant and spectral-gap amplification on `range A`.
  have hrange (u : H) : c * ‖A u‖ ^ 2 ≤ (⟪A (A u), A u⟫_ℂ).re := by
    set a₁ := (⟪A u, u⟫_ℂ).re
    set a₂ := ‖A u‖ ^ 2
    set a₃ := (⟪A (A u), A u⟫_ℂ).re
    have hpoly (t : ℝ) : 0 ≤ a₃ + 2 * t * a₂ + t ^ 2 * a₁ := by
      have h0 := hpos (A u + (t : ℂ) • u)
      rwa [show (⟪A (A u + (t : ℂ) • u), A u + (t : ℂ) • u⟫_ℂ).re = a₃ + 2 * t * a₂ + t ^ 2 * a₁ by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
          inner_smul_right, inner_smul_right, inner_smul_left, hinner_sa (A u) u]
        simp only [Complex.add_re, Complex.mul_re, Complex.conj_ofReal, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, re_inner_self, a₁, a₂, a₃]
        ring] at h0
    have hdisc : a₂ ^ 2 ≤ a₁ * a₃ := by
      by_cases h1 : a₁ = 0
      · have h2 : a₂ = 0 := by
          by_contra hne
          have hp := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
          have hneg := hpoly (-(a₃ + 1) / (2 * a₂))
          rw [h1, mul_zero, add_zero] at hneg
          rw [show 2 * (-(a₃ + 1) / (2 * a₂)) * a₂ = -(a₃ + 1) by field_simp [hp.ne']] at hneg
          linarith
        simp [h1, h2]
      · have hp := lt_of_le_of_ne (hpos u) (Ne.symm h1)
        have hm := hpoly (-a₂ / a₁)
        rw [show a₃ + 2 * (-a₂ / a₁) * a₂ + (-a₂ / a₁) ^ 2 * a₁ = a₃ - a₂ ^ 2 / a₁ by
          field_simp [hp.ne']; ring] at hm
        exact (div_le_iff₀ hp).mp (by linarith) |>.trans_eq (mul_comm _ _)
    by_cases h2 : a₂ = 0
    · rw [h2, mul_zero]; exact hpos (A u)
    · have hp : 0 < a₂ := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h2)
      nlinarith [mul_le_mul_of_nonneg_left hdisc hc.le,
        mul_le_mul_of_nonneg_right (hquad u) (hpos (A u))]
  -- Step 2: Trivial kernel and self-adjointness imply density of `range A` in `H`.
  have hdense : Dense (LinearMap.range A.toLinearMap : Set H) := fun v ↦ by
    have hKorth : (LinearMap.range A.toLinearMap)ᗮ = ⊥ := eq_bot_iff.mpr fun z hz ↦ by
      have h0 : ⟪A (A z), z⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hz _ ⟨A z, rfl⟩
      rw [hinner_sa (A z) z, inner_self_eq_zero] at h0
      exact hker z h0
    have hcl : (LinearMap.range A.toLinearMap).topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range A.toLinearMap).topologicalClosure,
        le_bot_iff.mp ((Submodule.orthogonal_le
          (LinearMap.range A.toLinearMap).le_topologicalClosure).trans hKorth.le),
        Submodule.bot_orthogonal_eq_top]
    change v ∈ ((LinearMap.range A.toLinearMap).topologicalClosure : Set H)
    rw [hcl]
    trivial
  -- Step 3: Extend `c * ‖v‖² ≤ Re ⟪A v, v⟫` from `range A` to `H` by continuity.
  intro v
  exact (closure_minimal (by rintro _ ⟨u, rfl⟩; exact hrange u)
    (isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (Complex.continuous_re.comp (A.continuous.inner continuous_id)))) (hdense v)

private lemma eq_zero_of_linkLaplacianOp_eq_zero {S : Finset G} (hS : S.Nonempty)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (hdeg : ∀ s ∈ S, 0 < linkDeg S s)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hunit : π.IsUnitary) (hinv_bot : π.invariants = ⊥)
    {w : H} (hAw : linkLaplacianOp S π w = 0) : w = 0 := by
  classical
  have hM_pos := linkTotalDeg_pos hS hdeg
  have hsum0 : ∑ s : S, linkWeight S s * ‖π s.1 w - w‖ ^ 2 = 0 := by
    have h0 := re_inner_linkLaplacianOp_eq_half_sum hM_pos π hunit w
    rw [hAw, inner_zero_left, Complex.zero_re] at h0
    linarith
  have hfixS (s : G) (hs : s ∈ S) : π s w = w := by
    have hterm : linkWeight S ⟨s, hs⟩ * ‖π s w - w‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
        mul_nonneg (linkWeight_nonneg S t) (sq_nonneg _)).mp hsum0 ⟨s, hs⟩ (Finset.mem_univ _)
    have hnorm : ‖π s w - w‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (linkWeight_pos (s := ⟨s, hs⟩) (hdeg s hs)).ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  have hw_inv : w ∈ π.invariants := by
    rw [ContRepresentation.mem_invariants]
    intro g
    have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; trivial
    exact Subgroup.closure_induction (fun s hs ↦ hfixS s hs)
      (by rw [map_one, one_apply_eq_self])
      (fun _ _ _ _ ha hb ↦ by rw [map_mul, mul_apply_eq_comp, hb, ha])
      (fun a _ ha ↦ by
        have h := congrArg (π a⁻¹) ha
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h
        exact h.symm) hg
  rwa [hinv_bot, Submodule.mem_bot] at hw_inv

private lemma zuk_linkLaplacian_quad_bound {S : Finset G} (hS : S.Nonempty) (h1 : (1 : G) ∉ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hdeg : ∀ s ∈ S, 0 < linkDeg S s) {lam : ℝ}
    (hgap : HasLinkSpectralGap S h1 hsym lam) (hlam : 0 < lam)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (hunit : π.IsUnitary) (w : H) :
    (2 - 1 / lam) * (⟪linkLaplacianOp S π w, w⟫_ℂ).re ≤ ‖linkLaplacianOp S π w‖ ^ 2 := by
  classical
  have hM_pos := linkTotalDeg_pos hS hdeg
  have hμ_sum := sum_linkWeight hM_pos
  have hE := garland_discreteCurvature_energy_identity S hS h1 hsym hdeg π hunit w
  -- Step 1: Center `s ↦ π(s) w` around `P w` so its `linkDeg`-weighted mean vanishes.
  let f : S → H := fun s ↦ π s.1 w - linkMarkovOp S π w
  have hf_mean : ∑ s : S, (linkDeg S s.1 : ℂ) • f s = 0 := by
    have hsum_pi : ∑ s : S, (linkDeg S s.1 : ℂ) • π s.1 w =
        (linkTotalDeg S : ℂ) • linkMarkovOp S π w := by
      rw [linkMarkovOp_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [smul_smul]
      congr 1
      rw [← Complex.ofReal_mul, mul_comm, linkWeight_mul_linkTotalDeg hM_pos s,
        Complex.ofReal_natCast]
    have hsum_markov : ∑ s : S, (linkDeg S s.1 : ℂ) • linkMarkovOp S π w =
        (linkTotalDeg S : ℂ) • linkMarkovOp S π w := by
      rw [← Finset.sum_smul]
      congr 1
      simp_rw [← Complex.ofReal_natCast, ← Complex.ofReal_sum]
      rfl
    simp only [f, smul_sub, Finset.sum_sub_distrib, hsum_pi, hsum_markov, sub_self]
  -- Step 2: Apply the Hilbert-space spectral gap to `f` and simplify both sides via Garland.
  have hvec := hgap.sum_norm_sq_le f hf_mean
  have hLHS : ∑ s : S, (linkDeg S s.1 : ℝ) * ‖f s‖ ^ 2 =
      linkTotalDeg S * (‖w‖ ^ 2 - ‖linkMarkovOp S π w‖ ^ 2) := by
    have hμ_f : ∑ s : S, linkWeight S s * ‖f s‖ ^ 2 = ‖w‖ ^ 2 - ‖linkMarkovOp S π w‖ ^ 2 := by
      simp_rw [show ∀ s : S, linkWeight S s * ‖f s‖ ^ 2 = linkWeight S s * ‖w‖ ^ 2 -
        2 * (linkWeight S s * (⟪π s.1 w, linkMarkovOp S π w⟫_ℂ).re) +
        linkWeight S s * ‖linkMarkovOp S π w‖ ^ 2 from fun s ↦ by
        rw [norm_sub_sq (𝕜 := ℂ), hunit.norm_map, RCLike.re_to_complex]; ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ_sum, one_mul,
        ← Finset.mul_sum, ← re_inner_linkMarkovOp, re_inner_self]
      ring
    rw [← hμ_f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [← mul_assoc, mul_comm (linkTotalDeg S), linkWeight_mul_linkTotalDeg hM_pos s]
  have hRHS : (1 / 2 : ℝ) * (∑ s : S, ∑ t : S, if (linkGraph S h1 hsym).Adj s t then
      ‖f s - f t‖ ^ 2 else 0) = linkTotalDeg S * (⟪linkLaplacianOp S π w, w⟫_ℂ).re := by
    simp_rw [show ∀ s t : S, f s - f t = π s.1 w - π t.1 w from fun _ _ ↦ by simp [f]]
    exact hE.2.1
  -- Step 3: Cancel `linkTotalDeg S` and use `‖w‖² - ‖P w‖² = 2 Re ⟪A w, w⟫ - ‖A w‖²`.
  rw [hLHS, hRHS] at hvec
  have hkey := le_of_mul_le_mul_left (by linarith :
    linkTotalDeg S * (lam * (‖w‖ ^ 2 - ‖linkMarkovOp S π w‖ ^ 2)) ≤
      linkTotalDeg S * (⟪linkLaplacianOp S π w, w⟫_ℂ).re) hM_pos
  rw [hE.2.2] at hkey
  have hdiv : 2 * (⟪linkLaplacianOp S π w, w⟫_ℂ).re - ‖linkLaplacianOp S π w‖ ^ 2 ≤
      (1 / lam) * (⟪linkLaplacianOp S π w, w⟫_ℂ).re := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlam]
    linarith
  linarith

end GarlandEnergy

/-- **Żuk's Sharp Spectral Criterion**: `λ₁ > 1 / 2 ⟹ IsKazhdanPair G S √(2 (2 - 1 / λ₁))`,
`HasKazhdanPropertyT G`, and `S.Nonempty → √(2 (2 - 1 / λ₁)) ≤ κ(G, S)`. -/
theorem zukCriterion_linkLambdaOne_gt_half_kazhdan {G : Type u} [Group G] (S : Finset G)
    (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hdeg : ∀ s ∈ S, 0 < linkDeg S s) {lam : ℝ} (hgap : HasLinkSpectralGap S h1 hsym lam)
    (hlam : (1 / 2 : ℝ) < lam) :
    IsKazhdanPair G S (Real.sqrt (2 * (2 - 1 / lam))) ∧ HasKazhdanPropertyT G ∧
      (S.Nonempty → Real.sqrt (2 * (2 - 1 / lam)) ≤ kazhdanConstant G (S : Set G)) := by
  classical
  have hlam_pos : 0 < lam := by linarith
  have hc_pos : 0 < 2 - 1 / lam := by
    linarith [(div_lt_iff₀ hlam_pos).mpr (by linarith : 1 < 2 * lam)]
  have hε_pos : 0 < Real.sqrt (2 * (2 - 1 / lam)) := Real.sqrt_pos.mpr (by positivity)
  have hkp : IsKazhdanPair G S (Real.sqrt (2 * (2 - 1 / lam))) := by
    refine isKazhdanPair_iff.mpr ⟨hε_pos, fun H _ _ _ π hunit ⟨ξ, hξ1, hξS⟩ ↦ ?_⟩
    by_cases hS : S.Nonempty
    · -- Step 1: Assume no nonzero invariant vector, so `linkLaplacianOp S π` has trivial kernel.
      by_contra hnoinv
      have hinv_bot : π.invariants = ⊥ := eq_bot_iff.mpr fun v hv ↦ by
        by_contra hv0
        exact hnoinv ⟨v, hv0, hv⟩
      have hM_pos := linkTotalDeg_pos hS hdeg
      -- Step 2: Amplify the quadratic bound `(2 - 1/λ) Re ⟪A w, w⟫ ≤ ‖A w‖²` to all of `H`.
      have hξ_gap := spectral_gap_amplification (linkLaplacianOp S π)
        (isSelfAdjoint_linkLaplacianOp S hsym π hunit)
        (re_inner_linkLaplacianOp_nonneg S π hunit)
        (fun w hw ↦ eq_zero_of_linkLaplacianOp_eq_zero hS hgen hdeg hunit hinv_bot hw)
        hc_pos (zuk_linkLaplacian_quad_bound hS h1 hsym hdeg hgap hlam_pos π hunit) ξ
      rw [hξ1, one_pow, mul_one, re_inner_linkLaplacianOp_eq_half_sum hM_pos π hunit ξ] at hξ_gap
      -- Step 3: Average the strict displacement hypothesis `‖π(s) ξ - ξ‖ < ε` against `linkWeight`.
      have hstrict : ∑ s : S, linkWeight S s * ‖π s.1 ξ - ξ‖ ^ 2 < 2 * (2 - 1 / lam) := by
        calc ∑ s : S, linkWeight S s * ‖π s.1 ξ - ξ‖ ^ 2
            < ∑ s : S, linkWeight S s * (2 * (2 - 1 / lam)) := Finset.sum_lt_sum_of_nonempty
                ⟨⟨hS.choose, hS.choose_spec⟩, Finset.mem_univ _⟩ fun s _ ↦
                mul_lt_mul_of_pos_left ((sq_lt_sq' (by linarith [norm_nonneg (π s.1 ξ - ξ)])
                  (hξS s.1 s.2)).trans_eq (Real.sq_sqrt (by positivity)))
                  (linkWeight_pos (hdeg s.1 s.2))
          _ = 2 * (2 - 1 / lam) := by rw [← Finset.sum_mul, sum_linkWeight hM_pos, one_mul]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      refine ⟨ξ, fun h0 ↦ by simp [h0] at hξ1, fun g ↦ ?_⟩
      have hg1 : g = 1 := by
        simpa using (show g ∈ Subgroup.closure ((∅ : Finset G) : Set G) from
          hgen.symm ▸ Subgroup.mem_top g)
      rw [hg1, map_one, one_apply_eq_self]
  refine ⟨hkp, hkp.2.relativePropertyT hkp.1, fun ⟨s₀, hs₀⟩ ↦ ?_⟩
  have : Nontrivial G := ⟨⟨s₀, 1, fun h ↦ h1 (h ▸ hs₀)⟩⟩
  exact Group.kazhdanConstant_ge_of_isKazhdanPair hkp.2

/-! ### Section 2: Sharp Positive and Negative Witnesses -/

section Witnesses

/-- The generating set `S = {1, 2}` of `Multiplicative (ZMod 3)`. -/
def zmod3GenSet : Finset (Multiplicative (ZMod 3)) := Finset.univ.erase 1

/-- Membership characterization of `zmod3GenSet`. -/
@[simp, grind =]
theorem mem_zmod3GenSet_iff {g : Multiplicative (ZMod 3)} :
    g ∈ zmod3GenSet ↔ g ≠ 1 := by
  simp [zmod3GenSet]

/-- `1` does not belong to `zmod3GenSet`. -/
theorem one_notMem_zmod3GenSet : (1 : Multiplicative (ZMod 3)) ∉ zmod3GenSet := by simp

/-- `zmod3GenSet` is closed under inversion. -/
theorem inv_mem_zmod3GenSet {s : Multiplicative (ZMod 3)} (hs : s ∈ zmod3GenSet) :
    s⁻¹ ∈ zmod3GenSet := by
  simpa using hs

/-- The symmetric generating set `S = {1, 2, 3}` of `Multiplicative (ZMod 4)`. -/
def zmod4GenSet : Finset (Multiplicative (ZMod 4)) := Finset.univ.erase 1

/-- Membership characterization of `zmod4GenSet`. -/
@[simp, grind =]
theorem mem_zmod4GenSet_iff {g : Multiplicative (ZMod 4)} :
    g ∈ zmod4GenSet ↔ g ≠ 1 := by
  simp [zmod4GenSet]

/-- `1` does not belong to `zmod4GenSet`. -/
theorem one_notMem_zmod4GenSet : (1 : Multiplicative (ZMod 4)) ∉ zmod4GenSet := by simp

/-- `zmod4GenSet` is closed under inversion. -/
theorem inv_mem_zmod4GenSet {s : Multiplicative (ZMod 4)} (hs : s ∈ zmod4GenSet) :
    s⁻¹ ∈ zmod4GenSet := by
  simpa using hs

/-- The standard symmetric generating set `{1, -1}` of `Multiplicative ℤ`. -/
def intGenSet : Finset (Multiplicative ℤ) :=
  {Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (-1 : ℤ)}

/-- Membership characterization of `intGenSet`. -/
@[simp, grind =]
theorem mem_intGenSet_iff {g : Multiplicative ℤ} :
    g ∈ intGenSet ↔ g = Multiplicative.ofAdd (1 : ℤ) ∨ g = Multiplicative.ofAdd (-1 : ℤ) := by
  simp [intGenSet]

/-- `1` does not belong to `intGenSet`. -/
theorem one_notMem_intGenSet : (1 : Multiplicative ℤ) ∉ intGenSet := by
  intro h
  simp only [mem_intGenSet_iff] at h
  rcases h with h | h <;> have h' := congrArg Multiplicative.toAdd h <;> simp at h'

/-- `intGenSet` is closed under inversion. -/
theorem inv_mem_intGenSet {s : Multiplicative ℤ} (hs : s ∈ intGenSet) : s⁻¹ ∈ intGenSet := by
  simp only [mem_intGenSet_iff] at hs ⊢
  rcases hs with rfl | rfl <;> simp

private lemma complete_link_witness {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (hcard : 3 ≤ Fintype.card G) {lam κ : ℝ}
    (hlam : ((Fintype.card G : ℝ) - 1) / ((Fintype.card G : ℝ) - 2) = lam)
    (hκ : Real.sqrt (2 * (Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)) = κ)
    (hκ_pos : 0 < κ) :
    let S : Finset G := Finset.univ.erase 1
    HasLinkSpectralGap S (Finset.notMem_erase 1 Finset.univ) (fun _ hs ↦ Finset.mem_erase.mpr
      ⟨inv_ne_one.mpr (Finset.mem_erase.mp hs).1, Finset.mem_univ _⟩) lam ∧
      IsKazhdanPair G S κ ∧ kazhdanConstant G (S : Set G) = κ := by
  classical
  intro S
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hScard : S.card = Fintype.card G - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  -- Step 1: The link graph of `S = G \ {1}` is the complete graph `K_{|G|-1}` of degree `|G| - 2`.
  have hdeg : ∀ s ∈ S, linkDeg S s = Fintype.card G - 2 := fun s hs ↦ by
    rw [linkDeg_eq_card_filter, show (S.filter fun t ↦ s⁻¹ * t ∈ S) = S.erase s by
      ext t
      simp only [Finset.mem_filter, Finset.mem_erase, S, Finset.mem_univ, and_true]
      exact ⟨fun ⟨ht1, hst⟩ ↦ ⟨fun hts ↦ hst (by simp [hts]), ht1⟩,
        fun ⟨hts, ht1⟩ ↦ ⟨ht1, fun h ↦ hts (inv_mul_eq_one.mp h).symm⟩⟩,
      Finset.card_erase_of_mem hs, hScard]
    omega
  -- Step 2: Establish the exact spectral gap `λ₁ = (|G| - 1) / (|G| - 2)` on `K_{|G|-1}`.
  have hgap : HasLinkSpectralGap S (Finset.notMem_erase 1 Finset.univ) (fun _ hs ↦
      Finset.mem_erase.mpr ⟨inv_ne_one.mpr (Finset.mem_erase.mp hs).1, Finset.mem_univ _⟩) lam := by
    rw [← hlam, hasLinkSpectralGap_iff]
    intro φ hmean
    have hd_pos : (0 : ℝ) < (Fintype.card G : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hcard
      linarith
    simp_rw [show ∀ s : S, (linkDeg S s.1 : ℝ) = (Fintype.card G : ℝ) - 2 from fun s ↦ by
      rw [hdeg s.1 s.2, Nat.cast_sub (by omega), Nat.cast_ofNat]] at hmean ⊢
    have hsum0 : ∑ s : S, φ s = 0 := by
      rw [← Finset.mul_sum] at hmean
      exact (mul_eq_zero.mp hmean).resolve_left hd_pos.ne'
    have hAdj (s t : S) : (linkGraph S (Finset.notMem_erase 1 Finset.univ) (fun _ hs ↦
        Finset.mem_erase.mpr ⟨inv_ne_one.mpr (Finset.mem_erase.mp hs).1,
          Finset.mem_univ _⟩)).Adj s t ↔ s ≠ t := by
      simp only [linkGraph_adj_iff, S, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
        Subtype.ext_iff]
      exact ⟨fun h hst ↦ h (by simp [hst]), fun hst h ↦ hst (inv_mul_eq_one.mp h)⟩
    rw [show (∑ s : S, ∑ t : S, if (linkGraph S _ _).Adj s t then (φ s - φ t) ^ 2 else 0) =
        ∑ s : S, ∑ t : S, (φ s - φ t) ^ 2 from Finset.sum_congr rfl fun s _ ↦
        Finset.sum_congr rfl fun t _ ↦ by
          rw [hAdj s t]
          split_ifs with h
          · rfl
          · push Not at h; rw [h, sub_self, zero_pow two_ne_zero],
      show (∑ s : S, ∑ t : S, (φ s - φ t) ^ 2) =
        2 * (Fintype.card S : ℝ) * (∑ s : S, (φ s) ^ 2) - 2 * (∑ s : S, φ s) ^ 2 by
        simp_rw [show ∀ s t : S, (φ s - φ t) ^ 2 = (φ s) ^ 2 - 2 * (φ s * φ t) + (φ t) ^ 2 from
          fun _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
        ring,
      show (Fintype.card S : ℝ) = (Fintype.card G : ℝ) - 1 by
        rw [Fintype.card_coe, hScard, Nat.cast_sub (by omega), Nat.cast_one],
      hsum0, ← Finset.mul_sum, ← mul_assoc, div_mul_cancel₀ _ hd_pos.ne']
    linarith
  -- Step 3: Evaluate `κ(G, S)` via `kazhdanConstant_insert_one` and
  -- `kazhdanConstant_univ_finite_exact`.
  have hval : kazhdanConstant G (S : Set G) = κ := by
    rw [kazhdanConstant_eq, ← Group.kazhdanConstant_insert_one, show insert (1 : G) (S : Set G) =
        Set.univ by ext g; simp [S],
      ← kazhdanConstant_eq, kazhdanConstant_univ_finite_exact, Nat.card_eq_fintype_card, hκ]
  exact ⟨hgap, ⟨hκ_pos, Group.isKazhdanPair_of_le_kazhdanConstant hκ_pos hval.ge⟩, hval⟩

/-- **Sharp positive witness on `ℤ/3ℤ`**: `S = {1, 2}` has `λ = 2`, Kazhdan pair `(S, √3)`,
and exact equality `κ(ℤ/3ℤ, S) = √3`. -/
theorem zuk_witness_zmod3_sharp :
    HasLinkSpectralGap zmod3GenSet (by simp) (fun _ h ↦ by simp_all) 2 ∧
      IsKazhdanPair (Multiplicative (ZMod 3)) zmod3GenSet (Real.sqrt 3) ∧
      kazhdanConstant (Multiplicative (ZMod 3)) (zmod3GenSet : Set (Multiplicative (ZMod 3))) =
        Real.sqrt 3 := by
  have hc : (Fintype.card (Multiplicative (ZMod 3)) : ℝ) = 3 := by
    exact_mod_cast (by decide : Fintype.card (Multiplicative (ZMod 3)) = 3)
  exact complete_link_witness (G := Multiplicative (ZMod 3)) (by decide)
    (by rw [hc]; norm_num) (by rw [hc]; norm_num) (Real.sqrt_pos.mpr (by norm_num))

/-- **Sharp positive witness on `ℤ/4ℤ`**: `S = {1, 2, 3}` has `λ = 3 / 2`, Property `(T)`,
and `κ(ℤ/4ℤ, S) = √(8 / 3)`. -/
theorem zuk_witness_zmod4 :
    HasLinkSpectralGap zmod4GenSet (by simp) (fun _ h ↦ by simp_all) (3 / 2 : ℝ) ∧
      IsKazhdanPair (Multiplicative (ZMod 4)) zmod4GenSet (Real.sqrt (8 / 3 : ℝ)) ∧
      HasKazhdanPropertyT (Multiplicative (ZMod 4)) ∧
      kazhdanConstant (Multiplicative (ZMod 4)) (zmod4GenSet : Set (Multiplicative (ZMod 4))) =
        Real.sqrt (8 / 3 : ℝ) := by
  have hc : (Fintype.card (Multiplicative (ZMod 4)) : ℝ) = 4 := by
    exact_mod_cast (by decide : Fintype.card (Multiplicative (ZMod 4)) = 4)
  have h := complete_link_witness (G := Multiplicative (ZMod 4)) (lam := (3 / 2 : ℝ))
    (κ := Real.sqrt (8 / 3 : ℝ)) (by decide) (by rw [hc]; norm_num) (by rw [hc]; norm_num)
    (Real.sqrt_pos.mpr (by norm_num))
  exact ⟨h.1, h.2.1, hasKazhdanPropertyT_finite _, h.2.2⟩

/-- **Negative witness on `ℤ`**: `S = {±1}` has link degree `0`; no symmetric generating set with
positive link degrees has `λ > 1 / 2`; `ℤ` fails Property `(T)`; and `H¹(ℤ, 1_ℝ) ≠ 0`. -/
theorem zuk_negative_witness_int : (∀ s ∈ intGenSet, linkDeg intGenSet s = 0) ∧
      (∀ (S : Finset (Multiplicative ℤ)) (h1 : (1 : Multiplicative ℤ) ∉ S)
        (hsym : ∀ s ∈ S, s⁻¹ ∈ S), Subgroup.closure (S : Set (Multiplicative ℤ)) = ⊤ →
        (∀ s ∈ S, 0 < linkDeg S s) → ∀ lam : ℝ, (1 / 2 : ℝ) < lam →
        ¬ HasLinkSpectralGap S h1 hsym lam) ∧
      ¬ HasKazhdanPropertyT (Multiplicative ℤ) ∧
      ¬ Subsingleton (FirstCohomology (1 : Multiplicative ℤ →* (ℝ ≃ₗᵢ[ℝ] ℝ))) := by
  have hnoT : ¬ HasKazhdanPropertyT (Multiplicative ℤ) := fun hT ↦
    one_ne_zero (Multiplicative.ofAdd.injective (congrArg
      (fun φ : Multiplicative ℤ →* Multiplicative ℤ ↦ φ (Multiplicative.ofAdd 1))
      (no_nontrivial_hom_to_int_of_kazhdanT hT (.id (Multiplicative ℤ)))))
  refine ⟨fun s hs ↦ by
      rw [linkDeg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht hst
      simp only [mem_intGenSet_iff] at hs ht hst
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hst with h | h <;>
        have h' := congrArg (Multiplicative.toAdd (α := ℤ)) h <;> simp at h',
    fun S h1 hsym hgen hdeg lam hlam hgap ↦
      hnoT (zukCriterion_linkLambdaOne_gt_half_kazhdan S h1 hsym hgen hdeg hgap hlam).2.1,
    hnoT, ?_⟩
  rw [subsingleton_firstCohomology_iff]
  push Not
  exact ⟨fun g ↦ ((Multiplicative.toAdd g : ℤ) : ℝ), mem_oneCocycles_iff.mpr fun g h ↦ by
      change ((Multiplicative.toAdd (g * h) : ℤ) : ℝ) =
        ((1 : ℝ ≃ₗᵢ[ℝ] ℝ) ((Multiplicative.toAdd h : ℤ) : ℝ)) + ((Multiplicative.toAdd g : ℤ) : ℝ)
      simp [add_comm], fun v ↦ ⟨Multiplicative.ofAdd (1 : ℤ), by simp⟩⟩

end Witnesses

end PaperLib.GroupTheory.Kazhdan
