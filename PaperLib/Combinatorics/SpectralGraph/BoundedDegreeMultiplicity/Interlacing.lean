module

public import PaperLib.Combinatorics.SpectralGraph.BoundedDegreeMultiplicity.MetricNets
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Cauchy Interlacing Multiplicity Bound and High-Ball Packing

This module proves the induced-subgraph Cauchy interlacing inequality for
`SimpleGraph.eigenvalueMultiplicity` and establishes Courant–Fischer packing bounds on
$(2r + 2)$-separated high spectral-radius balls under bounded maximum degree.

## Main results

- `PaperLib.SimpleGraph.eigenvalueMultiplicity_le_induce_add`.
- `PaperLib.SimpleGraph.card_separated_high_balls_lt`,
  `PaperLib.SimpleGraph.card_high_balls_le`.

## References

- M. Haiman, C. Schildkraut, S. Zhang, and Y. Zhao, "Graphs with high second eigenvalue
  multiplicity," *Bull. Lond. Math. Soc.* 54 (2022), no. 5, 1630–1652,
  `doi:10.1112/blms.12647`.
- A. Nilli, "On the second eigenvalue of a graph," *Discrete Math.* 91 (1991), no. 2, 207–210,
  `doi:10.1016/0012-365x(91)90112-f`.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
-/

public section

open Finset Fintype Matrix _root_.SimpleGraph
open scoped RealInnerProductSpace

namespace PaperLib.SimpleGraph

/-! ### 1. Cauchy Interlacing Multiplicity Bound -/

section CauchyInterlacing

/-- **Cauchy interlacing multiplicity bound**: for every finite graph `G`, vertex subset
`S : Finset V`, and `μ : ℝ`, deleting `univ \ S` changes the multiplicity of `μ` by at most
`#(univ \ S)`:
`G.eigenvalueMultiplicity μ ≤ (G.induce S).eigenvalueMultiplicity μ + #(univ \ S)`. -/
theorem eigenvalueMultiplicity_le_induce_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (μ : ℝ) :
    G.eigenvalueMultiplicity μ ≤
      (G.induce (S : Set V)).eigenvalueMultiplicity μ + #(univ \ S) := by
  classical
  set W : Set V := (S : Set V)
  let H : SimpleGraph W := G.induce W
  set n : ℕ := Fintype.card V
  set m : ℕ := Fintype.card W
  have hm_eq : m = #S := Fintype.card_coe S
  have hsdiff_eq : #(univ \ S) = n - m := by
    rw [hm_eq, Finset.card_sdiff_of_subset (subset_univ S), Finset.card_univ]
  rw [hsdiff_eq]
  let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmn : m ≤ n := Fintype.card_le_of_embedding emb
  have hsub_mat : (G.adjMatrix ℝ).submatrix emb emb = H.adjMatrix ℝ := by
    ext a b; rfl
  have hA := G.isHermitian_adjMatrix_real
  have hH_eigs : ∀ i : Fin m, H.adjEigenvalues i = (hA.submatrix emb).eigenvalues₀ i := by
    intro i
    rw [adjEigenvalues_def]
    have hmat_eq : H.adjMatrix ℝ = (G.adjMatrix ℝ).submatrix emb emb := hsub_mat.symm
    congr!
  have hinter_upper : ∀ i : Fin m, H.adjEigenvalues i ≤ G.adjEigenvalues (Fin.castLE hmn i) := by
    intro i
    rw [hH_eigs i, adjEigenvalues_def]
    exact hA.eigenvalues₀_submatrix_le emb i
  have hinter_lower : ∀ i : Fin m,
      G.adjEigenvalues (Fin.cast (Nat.add_sub_of_le hmn) (i.addNat (n - m))) ≤
        H.adjEigenvalues i := by
    intro i
    rw [hH_eigs i, adjEigenvalues_def]
    exact hA.eigenvalues₀_le_eigenvalues₀_submatrix emb i
  by_contra! hgt
  set IG : Finset (Fin n) := univ.filter fun k : Fin n ↦ G.adjEigenvalues k = μ
  set IH : Finset (Fin m) := univ.filter fun i : Fin m ↦ H.adjEigenvalues i = μ
  have hIG_card : #IG = G.eigenvalueMultiplicity μ := by
    rw [G.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues μ, Finset.filter_congr_decidable]
  have hIH_card : #IH = H.eigenvalueMultiplicity μ := by
    rw [H.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues μ, Finset.filter_congr_decidable]
  rw [← hIG_card, ← hIH_card] at hgt
  have hIG_ne : IG.Nonempty := Finset.card_pos.mp (by omega)
  let kmin : Fin n := IG.min' hIG_ne
  let kmax : Fin n := IG.max' hIG_ne
  have hkmin_eq : G.adjEigenvalues kmin = μ :=
    (Finset.mem_filter.mp (IG.min'_mem hIG_ne)).2
  have hkmax_eq : G.adjEigenvalues kmax = μ :=
    (Finset.mem_filter.mp (IG.max'_mem hIG_ne)).2
  have hIG_sub : IG ⊆ Finset.Icc kmin kmax := by
    intro k hk
    exact Finset.mem_Icc.mpr ⟨IG.min'_le k hk, IG.le_max' k hk⟩
  have hspan : #IG ≤ kmax.1 + 1 - kmin.1 := by
    have hcard_Icc : #(Finset.Icc kmin kmax) = kmax.1 + 1 - kmin.1 := by
      rw [Fin.card_Icc]
    exact (Finset.card_le_card hIG_sub).trans (le_of_eq hcard_Icc)
  have hkmax_lt : kmax.1 < n := kmax.2
  have hbound_m : kmin.1 + #IH < m := by omega
  let idx : Fin (#IH + 1) → Fin m := fun t ↦ ⟨kmin.1 + t.1, by omega⟩
  have hidx_inj : Function.Injective idx := by
    intro t₁ t₂ h
    ext
    have hval := congrArg Fin.val h
    dsimp [idx] at hval
    omega
  have hidx_mem : ∀ t : Fin (#IH + 1), idx t ∈ IH := by
    intro t
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, le_antisymm ?_ ?_⟩
    · have h1 := hinter_upper (idx t)
      have hle_kmin : kmin ≤ Fin.castLE hmn (idx t) := by
        change kmin.1 ≤ kmin.1 + t.1
        omega
      exact h1.trans ((G.adjEigenvalues_antitone hle_kmin).trans (le_of_eq hkmin_eq))
    · have h2 := hinter_lower (idx t)
      have hle_kmax : Fin.cast (Nat.add_sub_of_le hmn) ((idx t).addNat (n - m)) ≤ kmax := by
        change kmin.1 + t.1 + (n - m) ≤ kmax.1
        omega
      exact ((ge_of_eq hkmax_eq).trans (G.adjEigenvalues_antitone hle_kmax)).trans h2
  have himg_sub : univ.image idx ⊆ IH := by
    intro i hi
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
    exact hidx_mem t
  have hcard_contra : #IH + 1 ≤ #IH := by
    calc
      #IH + 1 = #(univ : Finset (Fin (#IH + 1))) := by simp
      _ = #(univ.image idx) := (Finset.card_image_of_injective univ hidx_inj).symm
      _ ≤ #IH := Finset.card_le_card himg_sub
  omega

end CauchyInterlacing

/-! ### 2. Bounded-Degree Spectral Radius and Separated High-Ball Packing -/

section BoundedDegreeHelpers

private lemma exists_supported_unit_rayleigh_gt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {lam : ℝ} {u : V}
    (hu : lam < (ballSubgraph G r u).adjSpectralRadius) :
    ∃ f : V → ℝ,
      (∀ z, 0 ≤ f z) ∧
      (∀ z, z ∉ G.metricBallFinset u r → f z = 0) ∧
      f ⬝ᵥ f = 1 ∧
      lam < f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) := by
  classical
  set B_u : Set V := (G.metricBallFinset u r : Set V)
  let H_u : SimpleGraph B_u := G.induce B_u
  have _ : Nonempty B_u := ⟨⟨u, G.self_mem_metricBallFinset u r⟩⟩
  obtain ⟨x, hx_nn, hx_unit, hx_eig⟩ := H_u.exists_unit_nonneg_eigenvector_adjSpectralRadius
  let f : V → ℝ := fun z ↦ if hz : z ∈ B_u then x ⟨z, hz⟩ else 0
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ by
    by_cases hz : z ∈ B_u
    · simp [f, hz, hx_nn ⟨z, hz⟩]
    · simp [f, hz]
  have hf_supp : ∀ z, z ∉ G.metricBallFinset u r → f z = 0 := fun z hz ↦ by
    have hz' : z ∉ B_u := hz
    simp [f, hz']
  have hf_unit : f ⬝ᵥ f = 1 := by
    have hsum : (∑ z : V, f z * f z) = ∑ a : B_u, x a * x a := by
      symm
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
      · intro z hz
        have hz' : z ∉ B_u := fun hB ↦ hz ⟨⟨z, hB⟩, rfl⟩
        simp [f, hz']
      · intro a; simp [f]
    simpa [dotProduct, hsum] using hx_unit
  have hrad_eq : H_u.adjSpectralRadius = (ballSubgraph G r u).adjSpectralRadius := by
    let iso : H_u ≃g ballSubgraph G r u :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := Iff.rfl }
    exact iso.adjSpectralRadius_eq
  have hH_quad : x ⬝ᵥ (H_u.adjMatrix ℝ *ᵥ x) = (ballSubgraph G r u).adjSpectralRadius := by
    rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_unit, mul_one, hrad_eq]
  have hquad_eq : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) = x ⬝ᵥ (H_u.adjMatrix ℝ *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    symm
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro z hz
      have hz' : z ∉ B_u := fun hB ↦ hz ⟨⟨z, hB⟩, rfl⟩
      simp [f, hz']
    · intro a
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
      · intro z' hz'
        have hz'' : z' ∉ B_u := fun hB ↦ hz' ⟨⟨z', hB⟩, rfl⟩
        simp [f, hz'']
      · intro b
        simp [f, adjMatrix_apply, H_u]
  refine ⟨f, hf_nn, hf_supp, hf_unit, ?_⟩
  rw [hquad_eq, hH_quad]
  exact hu

/-- **Separated high-spectral-radius balls bound**: if `1 ≤ j ≤ Fintype.card V`, every `u ∈ U₀`
satisfies `G.adjEigenvalues ⟨j - 1, _⟩ < (ballSubgraph G r u).adjSpectralRadius`, and distinct
vertices in `U₀` have extended graph distance at least `2 * r + 2`, then `#U₀ < j`. -/
theorem card_separated_high_balls_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {j : ℕ} (hj_pos : 1 ≤ j)
    (hj_le : j ≤ Fintype.card V) {r : ℕ} {U₀ : Finset V}
    (hhigh : ∀ u ∈ U₀,
      G.adjEigenvalues ⟨j - 1, by omega⟩ < (ballSubgraph G r u).adjSpectralRadius)
    (hsep : ∀ u ∈ U₀, ∀ v ∈ U₀, u ≠ v → ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.edist u v) :
    #U₀ < j := by
  by_contra! hge
  set lam : ℝ := G.adjEigenvalues ⟨j - 1, by omega⟩
  set W₀ : Set V := (U₀ : Set V)
  have hex_vec : ∀ u : W₀, ∃ f : V → ℝ,
      (∀ z, 0 ≤ f z) ∧
      (∀ z, z ∉ G.metricBallFinset u.1 r → f z = 0) ∧
      f ⬝ᵥ f = 1 ∧
      lam < f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) :=
    fun u ↦ exists_supported_unit_rayleigh_gt (hhigh u.1 u.2)
  choose f _hf_nn hf_supp hf_unit hf_gt using hex_vec
  have hball_disj : ∀ (u v : W₀), u ≠ v →
      ∀ z₁ ∈ G.metricBallFinset u.1 r, ∀ z₂ ∈ G.metricBallFinset v.1 r,
        z₁ ≠ z₂ ∧ ¬ G.Adj z₁ z₂ := by
    intro u v huv z₁ hz₁ z₂ hz₂
    have huv_val : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
    have hdist_uv := hsep u.1 u.2 v.1 v.2 huv_val
    rw [mem_metricBallFinset_iff] at hz₁ hz₂
    refine ⟨fun heq ↦ ?_, fun hadj ↦ ?_⟩
    · subst heq
      have htri : G.edist u.1 v.1 ≤ G.edist u.1 z₁ + G.edist z₁ v.1 := G.edist_triangle
      rw [_root_.SimpleGraph.edist_comm (u := z₁)] at htri
      have hle2r : G.edist u.1 v.1 ≤ ((2 * r : ℕ) : ℕ∞) := by
        calc
          G.edist u.1 v.1 ≤ (r : ℕ∞) + (r : ℕ∞) := htri.trans (add_le_add hz₁ hz₂)
          _ = ((2 * r : ℕ) : ℕ∞) := by norm_cast; omega
      have hcontra : (2 * r + 2 : ℕ) ≤ 2 * r := by exact_mod_cast hdist_uv.trans hle2r
      omega
    · have h1 : G.edist u.1 z₂ ≤ G.edist u.1 z₁ + G.edist z₁ z₂ := G.edist_triangle
      have h2 : G.edist u.1 v.1 ≤ G.edist u.1 z₂ + G.edist z₂ v.1 := G.edist_triangle
      rw [edist_eq_one_iff_adj.mpr hadj] at h1
      rw [_root_.SimpleGraph.edist_comm (u := z₂)] at h2
      have hle2r1 : G.edist u.1 v.1 ≤ ((2 * r + 1 : ℕ) : ℕ∞) := by
        calc
          G.edist u.1 v.1 ≤ ((r : ℕ∞) + 1) + (r : ℕ∞) :=
            h2.trans (add_le_add (h1.trans (add_le_add hz₁ le_rfl)) hz₂)
          _ = ((2 * r + 1 : ℕ) : ℕ∞) := by norm_cast; omega
      have hcontra : (2 * r + 2 : ℕ) ≤ 2 * r + 1 := by exact_mod_cast hdist_uv.trans hle2r1
      omega
  let w : W₀ → EuclideanSpace ℝ V := fun u ↦ WithLp.toLp 2 (f u)
  have hw_ortho : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    by_cases huv : u = v
    · subst huv
      simpa [w] using hf_unit u
    · simp only [huv, ↓reduceIte, w, dotProduct]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz₁ : z ∈ G.metricBallFinset u.1 r
      · have hz₂ : z ∉ G.metricBallFinset v.1 r := fun hz₂ ↦
          (hball_disj u v huv z hz₁ z hz₂).1 rfl
        rw [hf_supp v z hz₂, mul_zero]
      · rw [hf_supp u z hz₁, zero_mul]
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := (G.adjMatrix ℝ).toEuclideanLin
  have hT_cross : ∀ (u v : W₀), u ≠ v → ⟪T (w u), w v⟫ = 0 := by
    intro u v huv
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [T, Matrix.toLpLin_apply, w, WithLp.ofLp_toLp, dotProduct, Matrix.mulVec]
    refine Finset.sum_eq_zero fun z₂ _ ↦ ?_
    by_cases hz₂ : z₂ ∈ G.metricBallFinset v.1 r
    · have hsum0 : ∑ z₁ : V, G.adjMatrix ℝ z₂ z₁ * f u z₁ = 0 := by
        refine Finset.sum_eq_zero fun z₁ _ ↦ ?_
        by_cases hz₁ : z₁ ∈ G.metricBallFinset u.1 r
        · have hnadj : ¬ G.Adj z₂ z₁ := fun hadj ↦
            (hball_disj u v huv z₁ hz₁ z₂ hz₂).2 hadj.symm
          simp [adjMatrix_apply, hnadj]
        · rw [hf_supp u z₁ hz₁, mul_zero]
      rw [hsum0, mul_zero]
    · rw [hf_supp v z₂ hz₂, zero_mul]
  have hT_diag : ∀ u : W₀, lam < ⟪T (w u), w u⟫ := by
    intro u
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simpa [T, Matrix.toLpLin_apply, w, dotProduct_comm] using hf_gt u
  let Sub : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ (Set.range w)
  have hSub_dim : (j - 1) + 1 ≤ Module.finrank ℝ Sub := by
    rw [finrank_span_eq_card hw_ortho.linearIndependent]
    have hcard_W₀ : Fintype.card W₀ = #U₀ := Fintype.card_coe U₀
    omega
  have hA := G.isHermitian_adjMatrix_real
  have hT_symm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  obtain ⟨z, hz_mem, hz_norm, hz_le⟩ :=
    hT_symm.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
      finrank_euclideanSpace ⟨j - 1, by omega⟩ Sub hSub_dim
  have hz_le' : ⟪T z, z⟫ ≤ lam := by
    simpa [lam, adjEigenvalues_def, Matrix.IsHermitian.eigenvalues₀] using hz_le
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz_mem
  have hc_norm : ∑ u : W₀, c u ^ 2 = 1 := by
    have h1 : ⟪∑ u : W₀, c u • w u, ∑ v : W₀, c v • w v⟫ = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hz_norm, one_pow]
    rw [sum_inner] at h1
    have h2 : (∑ u : W₀, ⟪c u • w u, ∑ v : W₀, c v • w v⟫) = ∑ u : W₀, c u ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [inner_sum]
      have hinner : ∀ v : W₀, ⟪c u • w u, c v • w v⟫ = if u = v then c u ^ 2 else 0 := by
        intro v
        rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp hw_ortho u v]
        split_ifs with huv
        · subst huv; ring
        · ring
      simp [hinner]
    linarith
  have hTz_gt : lam < ⟪T (∑ u : W₀, c u • w u), ∑ v : W₀, c v • w v⟫ := by
    rw [map_sum, sum_inner]
    have h2 : (∑ u : W₀, ⟪T (c u • w u), ∑ v : W₀, c v • w v⟫) =
        ∑ u : W₀, c u ^ 2 * ⟪T (w u), w u⟫ := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_smul, inner_sum]
      have hterm : ∀ v : W₀,
          ⟪c u • T (w u), c v • w v⟫ = if u = v then c u ^ 2 * ⟪T (w u), w u⟫ else 0 := by
        intro v
        rw [real_inner_smul_left, real_inner_smul_right]
        split_ifs with huv
        · subst huv; ring
        · rw [hT_cross u v huv]; ring
      simp [hterm]
    rw [h2]
    have hex_nz : ∃ u₀ : W₀, c u₀ ^ 2 ≠ 0 := by
      by_contra! hall0
      have : (∑ u : W₀, c u ^ 2) = 0 := Finset.sum_eq_zero fun u _ ↦ hall0 u
      linarith
    obtain ⟨u₀, hu₀_nz⟩ := hex_nz
    have hu₀_pos : 0 < c u₀ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hu₀_nz)
    have hstrict : lam * ∑ u : W₀, c u ^ 2 < ∑ u : W₀, c u ^ 2 * ⟪T (w u), w u⟫ := by
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨u₀, mem_univ u₀, ?_⟩
      · have hle := (hT_diag u).le
        nlinarith [sq_nonneg (c u)]
      · have hlt := hT_diag u₀
        nlinarith
    rwa [hc_norm, mul_one] at hstrict
  linarith

/-- Greedy packing consequence: the set `U` of vertices `v` whose $r$-ball has spectral radius
strictly exceeding `G.adjEigenvalues ⟨j - 1, _⟩` has size at most `(j - 1) * (Δ + 1) ^ (2 * r + 1)`
whenever `G.maxDegree ≤ Δ`. -/
theorem card_high_balls_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ j : ℕ} (hΔ : G.maxDegree ≤ Δ)
    (hj_pos : 1 ≤ j) (hj_le : j ≤ Fintype.card V) (r : ℕ) :
    #(@Finset.filter V
        (fun v ↦ G.adjEigenvalues ⟨j - 1, by omega⟩ < (ballSubgraph G r v).adjSpectralRadius)
        (Classical.decPred _) Finset.univ) ≤
      (j - 1) * (Δ + 1) ^ (2 * r + 1) := by
  classical
  set lam : ℝ := G.adjEigenvalues ⟨j - 1, by omega⟩
  let U : Finset V := @Finset.filter V (fun v ↦ lam < (ballSubgraph G r v).adjSpectralRadius)
    (Classical.decPred _) Finset.univ
  change #U ≤ (j - 1) * (Δ + 1) ^ (2 * r + 1)
  let IsSep : Finset V → Prop := fun S ↦
    S ⊆ U ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ((2 * r + 2 : ℕ) : ℕ∞) ≤ G.edist u v
  let sepFam : Finset (Finset V) := U.powerset.filter IsSep
  have hempty_mem : ∅ ∈ sepFam := by
    simp [sepFam, IsSep]
  obtain ⟨U₀, hU₀_mem, hU₀_max⟩ :=
    Finset.exists_max_image sepFam Finset.card ⟨∅, hempty_mem⟩
  have hU₀_sep : IsSep U₀ := (Finset.mem_filter.mp hU₀_mem).2
  have hU₀_lt : #U₀ < j := by
    refine card_separated_high_balls_lt hj_pos hj_le (fun u hu ↦ ?_) hU₀_sep.2
    have huU : u ∈ U := hU₀_sep.1 hu
    exact (Finset.mem_filter.mp huU).2
  have hU_cov : U ⊆ U₀.biUnion (fun u ↦ G.metricBallFinset u (2 * r + 1)) := by
    intro w hw
    by_cases hw₀ : w ∈ U₀
    · exact mem_biUnion.mpr ⟨w, hw₀, G.self_mem_metricBallFinset w _⟩
    · by_contra hnot_cov
      have hins_sep : IsSep (insert w U₀) := by
        refine ⟨Finset.insert_subset_iff.mpr ⟨hw, hU₀_sep.1⟩, fun a ha b hb hab ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha₀ <;>
          rcases Finset.mem_insert.mp hb with rfl | hb₀
        · exact (hab rfl).elim
        · by_contra! hlt
          have hle : G.edist b a ≤ ((2 * r + 1 : ℕ) : ℕ∞) := by
            rw [_root_.SimpleGraph.edist_comm]
            have hne_top : G.edist a b ≠ ⊤ := ne_top_of_lt hlt
            obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne_top
            rw [← hd] at hlt ⊢
            have hd_lt : d < 2 * r + 2 := by exact_mod_cast hlt
            exact_mod_cast (by omega : d ≤ 2 * r + 1)
          exact hnot_cov (mem_biUnion.mpr ⟨b, hb₀, mem_metricBallFinset_iff.mpr hle⟩)
        · by_contra! hlt
          have hle : G.edist a b ≤ ((2 * r + 1 : ℕ) : ℕ∞) := by
            have hne_top : G.edist a b ≠ ⊤ := ne_top_of_lt hlt
            obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne_top
            rw [← hd] at hlt ⊢
            have hd_lt : d < 2 * r + 2 := by exact_mod_cast hlt
            exact_mod_cast (by omega : d ≤ 2 * r + 1)
          exact hnot_cov (mem_biUnion.mpr ⟨a, ha₀, mem_metricBallFinset_iff.mpr hle⟩)
        · exact hU₀_sep.2 a ha₀ b hb₀ hab
      have hins_mem : insert w U₀ ∈ sepFam :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sep.1, hins_sep⟩
      have hcard_le := hU₀_max (insert w U₀) hins_mem
      rw [Finset.card_insert_of_notMem hw₀] at hcard_le
      omega
  have hball_card : ∀ u : V, (G.metricBallFinset u (2 * r + 1)).card ≤ (Δ + 1) ^ (2 * r + 1) := by
    intro u
    rw [← Set.ncard_coe_finset, G.metricBallFinset_def]
    exact G.ncard_metricBall_le (fun w ↦ (G.degree_le_maxDegree w).trans hΔ) u (2 * r + 1)
  calc
    #U ≤ #(U₀.biUnion (fun u ↦ G.metricBallFinset u (2 * r + 1))) := Finset.card_le_card hU_cov
    _ ≤ ∑ u ∈ U₀, (G.metricBallFinset u (2 * r + 1)).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U₀, (Δ + 1) ^ (2 * r + 1) := Finset.sum_le_sum fun u _ ↦ hball_card u
    _ = #U₀ * (Δ + 1) ^ (2 * r + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (j - 1) * (Δ + 1) ^ (2 * r + 1) := Nat.mul_le_mul_right _ (by omega)

end BoundedDegreeHelpers

end PaperLib.SimpleGraph
