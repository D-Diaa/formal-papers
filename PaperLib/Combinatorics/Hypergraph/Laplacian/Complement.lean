/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Hypergraph.Kneser
public import PaperLib.Combinatorics.Hypergraph.Laplacian.Basic
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh

/-!
# Uniform Hypergraph Complements and Complement Laplacian Spectra

This module develops the `r`-uniform complement `Hypergraph.uniformCompl`, the Laplacian scaling
factor `Hypergraph.completeUniformLapScale` (`φ_r(n) = (n / (n - 1)) * C(n - 1, r - 1)`), and
Banerjee's complement Laplacian spectrum theory on top of `Hypergraph.Laplacian.Basic` and
`Matrix.centeringProj`:

1. **Complete `r`-uniform Laplacian**: for `2 ≤ r` and `2 ≤ |V|`, proves
   `(completeUniform V r).lapMatrix = completeUniformLapScale r |V| • Matrix.centeringProj V`,
   its characteristic polynomial `X * (X - C (φ_r(|V|))) ^ (|V| - 1)`, and its spectrum multiset
   `{0} + Multiset.replicate (|V| - 1) (φ_r(|V|))`.
2. **Complement Laplacian spectrum theorem**: for every `r`-uniform hypergraph `H` on `2 ≤ |V|`
   vertices with `2 ≤ r`, proves `L_{\overline{H}} = φ_r(|V|) • Matrix.centeringProj V - L_H`,
   the multiset formula `spec(L_{\overline{H}}) = {0} + (spec(L_H) - {0}).map (φ_r(|V|) - ·)`,
   `λ_0(\overline{H}) = 0`, and `λ_i(\overline{H}) = φ_r(|V|) - λ_{|V| - i}(H)` for `1 ≤ i < |V|`.
3. **Concrete spectral examples**: explicit spectra on `Fin 3` (`K_3^{(3)}` and edgeless
   `trivialOn Set.univ`) and `Fin 4` (single-edge `3`-uniform hypergraph and its complement).

## Main declarations

- `Hypergraph.uniformCompl`, `Hypergraph.completeUniformLapScale`,
  `Hypergraph.completeUniformLapScale_two`, `Hypergraph.lapMatrix_completeUniform`,
  `Hypergraph.lapMatrix_add_uniformCompl`, `Hypergraph.lapMatrix_uniformCompl`.
- `Matrix.charpoly_smul_centeringProj`, `Hypergraph.charpoly_lapMatrix_completeUniform`,
  `Hypergraph.lapSpectrum_completeUniform`.
- `Hypergraph.lapSpectrum_uniformCompl`, `Hypergraph.ascLapEigenvalue_uniformCompl_zero`,
  `Hypergraph.ascLapEigenvalue_uniformCompl_of_pos`.
- `Hypergraph.lapSpectrum_completeUniform_fin_three`, `Hypergraph.lapSpectrum_trivialOn_fin_three`,
  `Hypergraph.singleEdgeFinFour`, `Hypergraph.lapSpectrum_singleEdgeFinFour`,
  `Hypergraph.lapSpectrum_uniformCompl_singleEdgeFinFour`.
-/

open scoped Finset Matrix InnerProductSpace Polynomial

namespace Hypergraph

section UniformCompl

variable {V : Type*}

/-- The `r`-uniform complement `\overline{H}` of a hypergraph `H : Hypergraph V` on `Set.univ`,
whose hyperedges are all finite `r`-subsets of `V` not in `E(H)`. -/
@[expose] public def uniformCompl (H : Hypergraph V) (r : ℕ) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := E(completeUniform V r) \ E(H)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.uniformCompl`. -/
public lemma uniformCompl_def (H : Hypergraph V) (r : ℕ) :
    H.uniformCompl r =
      ⟨Set.univ, E(completeUniform V r) \ E(H), fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp]
public theorem uniformCompl_vertexSet (H : Hypergraph V) (r : ℕ) :
    V(H.uniformCompl r) = Set.univ := rfl

public theorem uniformCompl_edgeSet (H : Hypergraph V) (r : ℕ) :
    E(H.uniformCompl r) = E(completeUniform V r) \ E(H) := rfl

/-- Membership characterization for `E(H.uniformCompl r)`. -/
@[simp, grind =]
public theorem mem_uniformCompl_edgeSet_iff {H : Hypergraph V} {r : ℕ} {e : Set V} :
    e ∈ E(H.uniformCompl r) ↔ e.Finite ∧ e.ncard = r ∧ e ∉ E(H) := by
  simp [uniformCompl_edgeSet, and_assoc]

/-- The `r`-uniform complement `H.uniformCompl r` is always `r`-uniform. -/
public theorem isUniform_uniformCompl (H : Hypergraph V) (r : ℕ) :
    (H.uniformCompl r).IsUniform r :=
  fun _ he ↦ he.1

/-- Taking the `r`-uniform complement twice recovers `H` whenever `V(H) = Set.univ` and `H` is
`r`-uniform. -/
public theorem uniformCompl_uniformCompl {H : Hypergraph V} {r : ℕ} (hV : V(H) = Set.univ)
    (hU : H.IsUniform r) : (H.uniformCompl r).uniformCompl r = H := by
  ext x
  · simp [hV]
  · simp only [uniformCompl_edgeSet, Set.mem_sdiff, mem_completeUniform_edgeSet_iff]
    constructor
    · rintro ⟨hleft, hnot⟩
      by_contra hx
      exact hnot ⟨hleft, hx⟩
    · intro hx
      exact ⟨hU x hx, fun h ↦ h.2 hx⟩

/-- Scaling factor `φ_r(n) = (n / (n - 1)) * (n - 1).choose (r - 1)` appearing in the Laplacian
spectrum of the complete `r`-uniform hypergraph and `r`-uniform complements. -/
@[expose] public noncomputable def completeUniformLapScale (r n : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) - 1) * (((n - 1).choose (r - 1) : ℕ) : ℝ)

/-- Definitional unfolding of `Hypergraph.completeUniformLapScale`. -/
public lemma completeUniformLapScale_def (r n : ℕ) :
    completeUniformLapScale r n =
      (n : ℝ) / ((n : ℝ) - 1) * (((n - 1).choose (r - 1) : ℕ) : ℝ) := rfl

/-- Nonnegativity of `Hypergraph.completeUniformLapScale`. -/
public theorem completeUniformLapScale_nonneg (r n : ℕ) : 0 ≤ completeUniformLapScale r n := by
  rw [completeUniformLapScale_def]
  by_cases hn : n = 0
  · simp [hn]
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hsub : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity

/-- For `2 ≤ n` and `r = 2`, `completeUniformLapScale 2 n = n`. -/
public theorem completeUniformLapScale_two {n : ℕ} (hn : 2 ≤ n) :
    completeUniformLapScale 2 n = n := by
  rw [completeUniformLapScale_def]
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hch : (n - 1).choose (2 - 1) = n - 1 := Nat.choose_one_right (n - 1)
  rw [hch, Nat.cast_sub (by omega), Nat.cast_one, div_mul_cancel₀ _ hne]

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma card_powersetCard_erase_univ (v : V) (r : ℕ) (hr : 2 ≤ r) :
    (((completeUniform V r).incEdgeFinset v).filter fun e ↦ 2 ≤ #e).card =
      (Fintype.card V - 1).choose (r - 1) := by
  classical
  have hbij :
      (((completeUniform V r).incEdgeFinset v).filter fun e ↦ 2 ≤ #e).card =
        ((Finset.univ.erase v).powersetCard (r - 1)).card := by
    refine Finset.card_bij (fun e _ ↦ e.erase v) (fun e he ↦ ?_)
      (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · rw [Finset.mem_filter, mem_incEdgeFinset, mem_completeUniform_edgeSet_iff,
        Set.ncard_coe_finset] at he
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩, ?_⟩
      rw [Finset.card_erase_of_mem he.1.2, he.1.1.2]
    · rw [Finset.mem_filter, mem_incEdgeFinset] at he₁ he₂
      rw [← Finset.insert_erase he₁.1.2, ← Finset.insert_erase he₂.1.2, heq]
    · rw [Finset.mem_powersetCard] at hs
      have hv_not : v ∉ s := fun hvs ↦ (Finset.mem_erase.mp (hs.1 hvs)).1 rfl
      refine ⟨insert v s, Finset.mem_filter.mpr ⟨mem_incEdgeFinset.mpr
        ⟨mem_completeUniform_edgeSet_iff.mpr ⟨Finset.finite_toSet _, by
          rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hv_not, hs.2]
          omega⟩, Finset.mem_insert_self v s⟩, ?_⟩, Finset.erase_insert hv_not⟩
      rw [Finset.card_insert_of_notMem hv_not, hs.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

private lemma card_powersetCard_pair_univ {v u : V} (hvu : v ≠ u) (r : ℕ) (hr : 2 ≤ r) :
    (((completeUniform V r).incEdgeFinset v).filter fun e ↦ u ∈ e ∧ 2 ≤ #e).card =
      (Fintype.card V - 2).choose (r - 2) := by
  have hbij :
      (((completeUniform V r).incEdgeFinset v).filter fun e ↦ u ∈ e ∧ 2 ≤ #e).card =
        (((Finset.univ.erase v).erase u).powersetCard (r - 2)).card := by
    refine Finset.card_bij (fun e _ ↦ (e.erase v).erase u) (fun e he ↦ ?_)
      (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · rw [Finset.mem_filter, mem_incEdgeFinset, mem_completeUniform_edgeSet_iff,
        Set.ncard_coe_finset] at he
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rw [Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx.2).1, Finset.mem_univ _⟩⟩
      · have hu' : u ∈ e.erase v := Finset.mem_erase.mpr ⟨hvu.symm, he.2.1⟩
        rw [Finset.card_erase_of_mem hu', Finset.card_erase_of_mem he.1.2, he.1.1.2]
        omega
    · rw [Finset.mem_filter, mem_incEdgeFinset] at he₁ he₂
      have hu₁ : u ∈ e₁.erase v := Finset.mem_erase.mpr ⟨hvu.symm, he₁.2.1⟩
      have hu₂ : u ∈ e₂.erase v := Finset.mem_erase.mpr ⟨hvu.symm, he₂.2.1⟩
      have h1 : e₁ = insert v (insert u ((e₁.erase v).erase u)) := by
        rw [Finset.insert_erase hu₁, Finset.insert_erase he₁.1.2]
      have h2 : e₂ = insert v (insert u ((e₂.erase v).erase u)) := by
        rw [Finset.insert_erase hu₂, Finset.insert_erase he₂.1.2]
      rw [h1, h2, heq]
    · rw [Finset.mem_powersetCard] at hs
      have hu_not : u ∉ s := fun hus ↦ (Finset.mem_erase.mp (hs.1 hus)).1 rfl
      have hv_not : v ∉ insert u s := fun hvs ↦ by
        rcases Finset.mem_insert.mp hvs with rfl | hvs'
        · exact hvu rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hs.1 hvs')).2).1 rfl
      refine ⟨insert v (insert u s), Finset.mem_filter.mpr ⟨mem_incEdgeFinset.mpr
        ⟨mem_completeUniform_edgeSet_iff.mpr ⟨Finset.finite_toSet _, by
          rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hv_not,
            Finset.card_insert_of_notMem hu_not, hs.2]
          omega⟩, Finset.mem_insert_self v _⟩,
          Finset.mem_insert_of_mem (Finset.mem_insert_self u s), ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem hu_not, hs.2]
        omega
      · rw [Finset.erase_insert hv_not, Finset.erase_insert hu_not]
  rw [hbij, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu.symm, Finset.mem_univ u⟩),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Nat.sub_sub]

/-- The Laplacian matrix of the complete `r`-uniform hypergraph (`2 ≤ r`, `2 ≤ |V|`) equals
`completeUniformLapScale r |V| • Matrix.centeringProj V`. -/
public theorem lapMatrix_completeUniform {r : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ Fintype.card V) :
    (completeUniform V r).lapMatrix =
      completeUniformLapScale r (Fintype.card V) • Matrix.centeringProj V := by
  set n : ℕ := Fintype.card V
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  ext v u
  rw [Matrix.smul_apply, smul_eq_mul, completeUniformLapScale_def]
  by_cases hvu : v = u
  · subst hvu
    rw [lapMatrix_apply_self, card_powersetCard_erase_univ v r hr, Matrix.centeringProj_apply]
    simp only [↓reduceIte]
    change (((n - 1).choose (r - 1) : ℕ) : ℝ) =
      ((n : ℝ) / ((n : ℝ) - 1) * (((n - 1).choose (r - 1) : ℕ) : ℝ)) * (1 - (n : ℝ)⁻¹)
    field_simp [hn0, hn1]
  · rw [lapMatrix_apply_ne _ hvu, Matrix.centeringProj_apply]
    simp only [hvu, ↓reduceIte, zero_sub]
    have hconst :
        ∑ e ∈ ((completeUniform V r).incEdgeFinset v).filter (fun e ↦ u ∈ e ∧ 2 ≤ #e),
            ((#e : ℝ) - 1)⁻¹ =
          ((n - 2).choose (r - 2) : ℝ) * ((r : ℝ) - 1)⁻¹ := by
      have hterm :
          ∀ e ∈ ((completeUniform V r).incEdgeFinset v).filter (fun e ↦ u ∈ e ∧ 2 ≤ #e),
            ((#e : ℝ) - 1)⁻¹ = ((r : ℝ) - 1)⁻¹ := fun e he ↦ by
        have heE := (mem_incEdgeFinset.mp (Finset.mem_filter.mp he).1).1
        rw [mem_completeUniform_edgeSet_iff, Set.ncard_coe_finset] at heE
        rw [heE.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        card_powersetCard_pair_univ hvu r hr, nsmul_eq_mul]
    rw [hconst]
    have hchoose : (n - 1) * (n - 2).choose (r - 2) = (n - 1).choose (r - 1) * (r - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
      rwa [show n - 2 + 1 = n - 1 by omega, show r - 2 + 1 = r - 1 by omega] at h
    have hchooseR :
        ((n - 1 : ℕ) : ℝ) * (((n - 2).choose (r - 2) : ℕ) : ℝ) =
          (((n - 1).choose (r - 1) : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast hchoose
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_one] at hchooseR
    rw [show (Fintype.card V : ℝ) = (n : ℝ) from rfl]
    field_simp [hn0, hn1, hr1]
    linarith [hchooseR]

/-- For any `r`-uniform hypergraph `H`, `H.lapMatrix + (H.uniformCompl r).lapMatrix` equals
`(completeUniform V r).lapMatrix`. -/
public theorem lapMatrix_add_uniformCompl {H : Hypergraph V} {r : ℕ} (hU : H.IsUniform r) :
    H.lapMatrix + (H.uniformCompl r).lapMatrix = (completeUniform V r).lapMatrix := by
  refine (lapMatrix_eq_add_of_disjoint_edgeSet ?_ ?_).symm
  · ext e
    simp only [Set.mem_union, uniformCompl_edgeSet, Set.mem_sdiff, mem_completeUniform_edgeSet_iff]
    exact ⟨fun he ↦ by by_cases h : e ∈ E(H) <;> simp [he, h],
      by rintro (he | ⟨he, -⟩); exacts [hU e he, he]⟩
  · exact Set.disjoint_left.mpr fun _ he₁ he₂ ↦ he₂.2 he₁

/-- For an `r`-uniform hypergraph `H` (`2 ≤ r`, `2 ≤ |V|`),
`(H.uniformCompl r).lapMatrix = φ_r(|V|) • Matrix.centeringProj V - H.lapMatrix`. -/
public theorem lapMatrix_uniformCompl {H : Hypergraph V} {r : ℕ} (hU : H.IsUniform r)
    (hr : 2 ≤ r) (hn : 2 ≤ Fintype.card V) :
    (H.uniformCompl r).lapMatrix =
      completeUniformLapScale r (Fintype.card V) • Matrix.centeringProj V - H.lapMatrix := by
  have h := lapMatrix_add_uniformCompl hU
  rw [lapMatrix_completeUniform hr hn] at h
  exact eq_sub_of_add_eq' h

end UniformCompl

end Hypergraph

/-! ### Section 2: Centering-Projection Spectrum and Simultaneous Diagonalization -/

namespace Matrix

section CenteringProjSpec

private noncomputable def onesEuclidean (V : Type*) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))

private lemma onesEuclidean_ne_zero {V : Type*} [Nonempty V] : onesEuclidean V ≠ 0 := fun h0 ↦ by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hv := congrFun (congrArg WithLp.ofLp h0) v₀
  simp [onesEuclidean] at hv

variable {V : Type*} [Fintype V]

private lemma sum_eq_zero_of_mem_orthog_ones {w : EuclideanSpace ℝ V}
    (hw : w ∈ (ℝ ∙ onesEuclidean V)ᗮ) : ∑ v : V, w v = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, onesEuclidean] using hw

private lemma finrank_orthog_ones [Nonempty V] :
    Module.finrank ℝ (ℝ ∙ onesEuclidean V)ᗮ = Fintype.card V - 1 := by
  have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ onesEuclidean V)
  rw [finrank_span_singleton onesEuclidean_ne_zero, finrank_euclideanSpace] at hadd
  change 1 + Module.finrank ℝ (ℝ ∙ onesEuclidean V)ᗮ = Fintype.card V at hadd
  omega

private noncomputable def extendOrthogOrthonormalBasis [Nonempty V]
    (bW : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ (ℝ ∙ onesEuclidean V)ᗮ) :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  let n : ℕ := Fintype.card V
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) else c • onesEuclidean V
  have hones_sq : ⟪onesEuclidean V, onesEuclidean V⟫_ℝ = (n : ℝ) := by
    rw [PiLp.inner_apply]; simp [onesEuclidean, n]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [Bvec, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa [hij] using orthonormal_iff_ite.mp bW.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨i.val, hi⟩).2, mul_zero]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have horth : ⟪onesEuclidean V, (bW ⟨j.val, hj⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨j.val, hj⟩).2
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left, starRingEnd_apply,
        star_trivial, horth, mul_zero]
    · have heq : i = j := Fin.ext (by
        have hi' := i.isLt; have hj' := j.isLt; omega)
      simp only [Bvec, hj, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hones_sq, c]
      have hne0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp; rw [Real.sq_sqrt hn_pos.le]
  OrthonormalBasis.mk hB_orth
    (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge

private lemma extendOrthogOrthonormalBasis_lt [Nonempty V]
    (bW : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ (ℝ ∙ onesEuclidean V)ᗮ)
    {k : Fin (Fintype.card V)} (hk : k.val < Fintype.card V - 1) :
    extendOrthogOrthonormalBasis bW k = (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) := by
  dsimp [extendOrthogOrthonormalBasis]
  rw [OrthonormalBasis.coe_mk]
  simp [hk]

private lemma extendOrthogOrthonormalBasis_last [Nonempty V]
    (bW : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ (ℝ ∙ onesEuclidean V)ᗮ)
    {k : Fin (Fintype.card V)} (hk : ¬ k.val < Fintype.card V - 1) :
    extendOrthogOrthonormalBasis bW k =
      (1 / Real.sqrt (Fintype.card V : ℝ)) • onesEuclidean V := by
  dsimp [extendOrthogOrthonormalBasis]
  rw [OrthonormalBasis.coe_mk]
  simp [hk]

variable [DecidableEq V]

private lemma toEuclideanLin_centeringProj_ones :
    Matrix.toEuclideanLin (Matrix.centeringProj V) (onesEuclidean V) = 0 := by
  apply PiLp.ext; intro v
  simpa [Matrix.toLpLin_apply, onesEuclidean, Pi.one_def] using
    congrFun (Matrix.centeringProj_mulVec_one V) v

private lemma toEuclideanLin_centeringProj_of_mem_orthog {w : EuclideanSpace ℝ V}
    (hw : w ∈ (ℝ ∙ onesEuclidean V)ᗮ) :
    Matrix.toEuclideanLin (Matrix.centeringProj V) w = w := by
  apply PiLp.ext; intro v
  simpa [Matrix.toLpLin_apply] using
    congrFun (Matrix.centeringProj_mulVec_eq_self_of_sum_eq_zero V
      (sum_eq_zero_of_mem_orthog_ones hw)) v

private lemma charpoly_eq_prod_of_orthonormalBasis {A : Matrix V V ℝ}
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := by
      apply PiLp.ext; intro x
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      exact congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  rw [← hT_std, LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix (f := T) B'.toBasis,
    hT_B', Matrix.charpoly_diagonal]
  exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    hA.eigenvalues₀ = lam := by
  have hchar := charpoly_eq_prod_of_orthonormalBasis B lam hBeig
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

/-- Characteristic polynomial of `c • Matrix.centeringProj V` on any nonempty finite type `V`:
`(c • Matrix.centeringProj V).charpoly = X * (X - C c) ^ (|V| - 1)`. -/
public theorem charpoly_smul_centeringProj [Nonempty V] (c : ℝ) :
    (c • Matrix.centeringProj V).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C c) ^ (Fintype.card V - 1) := by
  let W := (ℝ ∙ onesEuclidean V)ᗮ
  have h0_symm : (0 : W →ₗ[ℝ] W).IsSymmetric := fun _ _ ↦ by simp
  let bW : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ W :=
    h0_symm.eigenvectorBasis finrank_orthog_ones
  let B := extendOrthogOrthonormalBasis bW
  let lam : Fin (Fintype.card V) → ℝ := fun k ↦ if k.val < Fintype.card V - 1 then c else 0
  have hBeig : ∀ k, (c • Matrix.centeringProj V) *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    by_cases hk : k.val < Fintype.card V - 1
    · have hBk : B k = (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) :=
        extendOrthogOrthonormalBasis_lt bW hk
      have hM : Matrix.toEuclideanLin (Matrix.centeringProj V) (B k) = B k := by
        rw [hBk]; exact toEuclideanLin_centeringProj_of_mem_orthog (bW ⟨k.val, hk⟩).2
      have hM' : Matrix.centeringProj V *ᵥ ⇑(B k) = ⇑(B k) := by
        simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hM
      simp only [lam, hk, ↓reduceIte, Matrix.smul_mulVec, hM']
    · have hBk : B k = (1 / Real.sqrt (Fintype.card V : ℝ)) • onesEuclidean V :=
        extendOrthogOrthonormalBasis_last bW hk
      have hM : Matrix.toEuclideanLin (Matrix.centeringProj V) (B k) = 0 := by
        rw [hBk, map_smul, toEuclideanLin_centeringProj_ones, smul_zero]
      have hM' : Matrix.centeringProj V *ᵥ ⇑(B k) = 0 := by
        simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hM
      simp only [lam, hk, ↓reduceIte, Matrix.smul_mulVec, hM', smul_zero, zero_smul]
  rw [charpoly_eq_prod_of_orthonormalBasis B lam hBeig]
  have hcard_eq : Fintype.card V = (Fintype.card V - 1) + 1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  let e_fin : Fin (Fintype.card V) ≃ Fin ((Fintype.card V - 1) + 1) :=
    (Fin.castOrderIso hcard_eq).toEquiv
  rw [Fintype.prod_equiv e_fin (fun i ↦ Polynomial.X - Polynomial.C (lam i))
    (fun j ↦ Polynomial.X - Polynomial.C (lam (e_fin.symm j))) (fun i ↦ by simp)]
  rw [Fin.prod_univ_castSucc]
  have hlast : lam (e_fin.symm (Fin.last (Fintype.card V - 1))) = 0 := by
    dsimp [lam, e_fin]
    simp
  have hcast : ∀ j : Fin (Fintype.card V - 1),
      lam (e_fin.symm j.castSucc) = c := fun j ↦ by
    dsimp [lam, e_fin]
    simp [j.isLt]
  simp only [hcast, hlast, map_zero, sub_zero, Finset.prod_const, Finset.card_fin]
  ring

end CenteringProjSpec

end Matrix

/-! ### Section 3: Complete-Uniform and Complement Laplacian Spectra -/

namespace Hypergraph

section CompleteAndComplSpec

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Laplacian characteristic polynomial of the complete `r`-uniform hypergraph (`2 ≤ r`, `2 ≤ |V|`).
-/
theorem charpoly_lapMatrix_completeUniform {r : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ Fintype.card V) :
    (completeUniform V r).lapMatrix.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (completeUniformLapScale r (Fintype.card V))) ^
        (Fintype.card V - 1) := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [lapMatrix_completeUniform hr hn, Matrix.charpoly_smul_centeringProj]

/-- Laplacian spectrum multiset of the complete `r`-uniform hypergraph (`2 ≤ r`, `2 ≤ |V|`):
`{0} + Multiset.replicate (|V| - 1) (completeUniformLapScale r |V|)`. -/
theorem lapSpectrum_completeUniform {r : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ Fintype.card V) :
    (completeUniform V r).lapSpectrum =
      {0} + Multiset.replicate (Fintype.card V - 1)
        (completeUniformLapScale r (Fintype.card V)) := by
  rw [lapSpectrum_def, charpoly_lapMatrix_completeUniform hr hn,
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_X, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton]

private lemma multiset_map_fin_split (n : ℕ) (hn : 1 ≤ n) (g : Fin n → ℝ)
    (hlast : g ⟨n - 1, by omega⟩ = 0) :
    Multiset.map g Finset.univ.val =
      {0} + Multiset.map (fun j : Fin (n - 1) ↦ g ⟨j.1, by omega⟩) Finset.univ.val := by
  let emb : Fin (n - 1) ↪ Fin n :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hnot : (⟨n - 1, by omega⟩ : Fin n) ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro j hj
    have hjval : j.1 = n - 1 := congrArg Fin.val hj
    have := j.isLt
    omega
  have huniv : (Finset.univ : Finset (Fin n)) =
      insert ⟨n - 1, by omega⟩ (Finset.univ.map emb) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
    by_cases hi : i.1 < n - 1
    · exact Or.inr ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
    · exact Or.inl (Fin.ext (by have := i.isLt; dsimp; omega))
  have hval : (Finset.univ : Finset (Fin n)).val =
      ⟨n - 1, by omega⟩ ::ₘ (Finset.univ.map emb).val := by
    rw [huniv, Finset.insert_val_of_notMem hnot]
  rw [hval, Multiset.map_cons, Finset.map_val, Multiset.map_map, hlast, Multiset.singleton_add]
  rfl

private theorem uniformCompl_eigenvalues₀_and_spectrum {H : Hypergraph V} {r : ℕ}
    (hU : H.IsUniform r) (hr : 2 ≤ r) (hn : 2 ≤ Fintype.card V) :
    let φ := completeUniformLapScale r (Fintype.card V)
    (H.uniformCompl r).lapSpectrum =
        {0} + (H.lapSpectrum - {0}).map (fun μ ↦ φ - μ) ∧
      (H.uniformCompl r).ascLapEigenvalue ⟨0, by omega⟩ = 0 ∧
      ∀ (i : Fin (Fintype.card V)) (hi : 1 ≤ i.1),
        (H.uniformCompl r).ascLapEigenvalue i =
          φ - H.ascLapEigenvalue ⟨Fintype.card V - i.1, by omega⟩ := by
  intro φ
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let n := Fintype.card V
  let W := (ℝ ∙ Matrix.onesEuclidean V)ᗮ
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin H.lapMatrix
  have hL_symm : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr H.isHermitian_lapMatrix
  have hL_ones : L (Matrix.onesEuclidean V) = 0 := PiLp.ext fun x ↦ by
    simpa [L, Matrix.toLpLin_apply, Matrix.onesEuclidean, Pi.one_def] using
      congrFun H.lapMatrix_mulVec_one x
  have hW_inv : ∀ w ∈ W, L w ∈ W := fun w hw ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw ⊢
    rw [hL_symm w (Matrix.onesEuclidean V), hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W :=
    hLW_symm.eigenvectorBasis Matrix.finrank_orthog_ones
  let lamW : Fin (n - 1) → ℝ := hLW_symm.eigenvalues Matrix.finrank_orthog_ones
  let B := Matrix.extendOrthogOrthonormalBasis bW
  let lamH : Fin n → ℝ := fun k ↦ if hk : k.1 < n - 1 then lamW ⟨k.1, hk⟩ else 0
  have hBeigH : ∀ k : Fin n, H.lapMatrix *ᵥ ⇑(B k) = lamH k • ⇑(B k) := fun k ↦ by
    by_cases hk : k.1 < n - 1
    · have hBk : B k = (bW ⟨k.1, hk⟩ : EuclideanSpace ℝ V) :=
        Matrix.extendOrthogOrthonormalBasis_lt bW hk
      simp only [lamH, hk, ↓reduceDIte]
      rw [hBk]
      exact congrArg WithLp.ofLp (congrArg Subtype.val
        (hLW_symm.apply_eigenvectorBasis Matrix.finrank_orthog_ones ⟨k.1, hk⟩))
    · have hBk : B k = (1 / Real.sqrt (n : ℝ)) • Matrix.onesEuclidean V :=
        Matrix.extendOrthogOrthonormalBasis_last bW hk
      simp only [lamH, hk, ↓reduceDIte, zero_smul, hBk]
      exact congrArg WithLp.ofLp (show L ((1 / Real.sqrt (n : ℝ)) • Matrix.onesEuclidean V) = 0 by
        rw [map_smul, hL_ones, smul_zero])
  have hlamW_nn : ∀ j : Fin (n - 1), 0 ≤ lamW j := fun j ↦ by
    let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have hpsd := H.posSemidef_lapMatrix.dotProduct_mulVec_nonneg u
    have heig : H.lapMatrix *ᵥ u = lamW j • u :=
      congrArg WithLp.ofLp (congrArg Subtype.val
        (hLW_symm.apply_eigenvectorBasis Matrix.finrank_orthog_ones j))
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    simpa only [star_trivial, heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] using hpsd
  have hlamH_anti : Antitone lamH := fun i j hij ↦ by
    by_cases hj : j.1 < n - 1
    · have hi : i.1 < n - 1 := lt_of_le_of_lt hij hj
      simp only [lamH, hi, hj, ↓reduceDIte]
      exact hLW_symm.eigenvalues_antitone Matrix.finrank_orthog_ones (by exact hij)
    · by_cases hi : i.1 < n - 1
      · simp only [lamH, hi, hj, ↓reduceDIte]; exact hlamW_nn ⟨i.1, hi⟩
      · simp only [lamH, hi, hj, ↓reduceDIte, le_rfl]
  have heigH : H.isHermitian_lapMatrix.eigenvalues₀ = lamH :=
    Matrix.eigenvalues₀_eq_of_orthonormalBasis_antitone H.isHermitian_lapMatrix B lamH
      hlamH_anti hBeigH
  have hLbar_eq : (H.uniformCompl r).lapMatrix = φ • Matrix.centeringProj V - H.lapMatrix :=
    lapMatrix_uniformCompl hU hr hn
  let Bperm : Fin n ≃ Fin n :=
    { toFun := fun k ↦ if hk : k.1 < n - 1 then ⟨n - 2 - k.1, by omega⟩ else k
      invFun := fun k ↦ if hk : k.1 < n - 1 then ⟨n - 2 - k.1, by omega⟩ else k
      left_inv := fun k ↦ by
        by_cases hk : k.1 < n - 1
        · have hk' : n - 2 - k.1 < n - 1 := by omega
          simp only [hk, ↓reduceDIte, hk']; ext; simp; omega
        · simp [hk]
      right_inv := fun k ↦ by
        by_cases hk : k.1 < n - 1
        · have hk' : n - 2 - k.1 < n - 1 := by omega
          simp only [hk, ↓reduceDIte, hk']; ext; simp; omega
        · simp [hk] }
  let Bbar : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) := B.reindex Bperm.symm
  let lamBar : Fin n → ℝ := fun k ↦
    if hk : k.1 < n - 1 then φ - lamW (⟨k.1, hk⟩ : Fin (n - 1)).rev else 0
  have hBeigBar : ∀ k : Fin n,
      (H.uniformCompl r).lapMatrix *ᵥ ⇑(Bbar k) = lamBar k • ⇑(Bbar k) := fun k ↦ by
    have hBbar_k : Bbar k = B (Bperm k) := by simp [Bbar]
    rw [hBbar_k, hLbar_eq, Matrix.sub_mulVec, Matrix.smul_mulVec]
    by_cases hk : k.1 < n - 1
    · have hk' : (Bperm k).1 < n - 1 := by simp [Bperm, hk]; omega
      have hB_mem : B (Bperm k) = (bW ⟨(Bperm k).1, hk'⟩ : EuclideanSpace ℝ V) :=
        Matrix.extendOrthogOrthonormalBasis_lt bW hk'
      have hM : Matrix.toEuclideanLin (Matrix.centeringProj V) (B (Bperm k)) = B (Bperm k) := by
        rw [hB_mem]; exact Matrix.toEuclideanLin_centeringProj_of_mem_orthog (bW _).2
      have hM' : Matrix.centeringProj V *ᵥ ⇑(B (Bperm k)) = ⇑(B (Bperm k)) := by
        simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hM
      have hLH := hBeigH (Bperm k)
      simp only [lamH, hk', ↓reduceDIte] at hLH
      have hrev_eq : (⟨(Bperm k).1, hk'⟩ : Fin (n - 1)) = (⟨k.1, hk⟩ : Fin (n - 1)).rev := by
        ext; simp [Bperm, hk, Fin.val_rev]; omega
      rw [hM', hLH, hrev_eq]
      simp only [lamBar, hk, ↓reduceDIte, sub_smul]
    · have hk' : ¬ (Bperm k).1 < n - 1 := by simp [Bperm, hk]
      have hB_mem : B (Bperm k) = (1 / Real.sqrt (n : ℝ)) • Matrix.onesEuclidean V :=
        Matrix.extendOrthogOrthonormalBasis_last bW hk'
      have hM : Matrix.toEuclideanLin (Matrix.centeringProj V) (B (Bperm k)) = 0 := by
        rw [hB_mem, map_smul, Matrix.toEuclideanLin_centeringProj_ones, smul_zero]
      have hM' : Matrix.centeringProj V *ᵥ ⇑(B (Bperm k)) = 0 := by
        simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hM
      have hLH := hBeigH (Bperm k)
      simp only [lamH, hk', ↓reduceDIte, zero_smul] at hLH
      rw [hM', hLH]
      simp [lamBar, hk]
  have hlamBar_nn : ∀ j : Fin (n - 1), 0 ≤ φ - lamW j := fun j ↦ by
    let k : Fin n := ⟨j.rev.1, by have := j.rev.isLt; omega⟩
    have hk : k.1 < n - 1 := j.rev.isLt
    have hlamk : lamBar k = φ - lamW j := by
      simp only [lamBar, hk, ↓reduceDIte]
      congr 2
      exact Fin.rev_rev j
    have hpsd := (H.uniformCompl r).posSemidef_lapMatrix.dotProduct_mulVec_nonneg ⇑(Bbar k)
    have hnorm : ⇑(Bbar k) ⬝ᵥ ⇑(Bbar k) = 1 := by
      have hn1 : ‖Bbar k‖ ^ 2 = 1 := by rw [Bbar.orthonormal.1 k, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn1
      simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hn1
    rw [star_trivial, hBeigBar k, hlamk, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hpsd
    exact hpsd
  have hlamBar_anti : Antitone lamBar := fun i j hij ↦ by
    by_cases hj : j.1 < n - 1
    · have hi : i.1 < n - 1 := lt_of_le_of_lt hij hj
      simp only [lamBar, hi, hj, ↓reduceDIte]
      have hrev : (⟨j.1, hj⟩ : Fin (n - 1)).rev ≤ (⟨i.1, hi⟩ : Fin (n - 1)).rev :=
        Fin.rev_le_rev.mpr hij
      linarith [hLW_symm.eigenvalues_antitone Matrix.finrank_orthog_ones hrev]
    · by_cases hi : i.1 < n - 1
      · simp only [lamBar, hi, hj, ↓reduceDIte]
        exact hlamBar_nn (⟨i.1, hi⟩ : Fin (n - 1)).rev
      · simp only [lamBar, hi, hj, ↓reduceDIte, le_rfl]
  have heigBar : (H.uniformCompl r).isHermitian_lapMatrix.eigenvalues₀ = lamBar :=
    Matrix.eigenvalues₀_eq_of_orthonormalBasis_antitone
      (H.uniformCompl r).isHermitian_lapMatrix Bbar lamBar hlamBar_anti hBeigBar
  refine ⟨?_, ?_, ?_⟩
  · have hroots_H : H.lapSpectrum = {0} + Multiset.map lamW Finset.univ.val := by
      rw [lapSpectrum_def, H.isHermitian_lapMatrix.roots_charpoly_eq_eigenvalues₀]
      simp only [RCLike.ofReal_real_eq_id, Function.id_comp, heigH]
      rw [multiset_map_fin_split n (by omega) lamH (by simp [lamH])]
      congr 1
      exact Multiset.map_congr rfl fun j _ ↦ by simp [lamH, j.isLt]
    have hroots_bar : (H.uniformCompl r).lapSpectrum =
        {0} + Multiset.map (fun j : Fin (n - 1) ↦ φ - lamW j.rev) Finset.univ.val := by
      rw [lapSpectrum_def,
        (H.uniformCompl r).isHermitian_lapMatrix.roots_charpoly_eq_eigenvalues₀]
      simp only [RCLike.ofReal_real_eq_id, Function.id_comp, heigBar]
      rw [multiset_map_fin_split n (by omega) lamBar (by simp [lamBar])]
      congr 1
      exact Multiset.map_congr rfl fun j _ ↦ by simp [lamBar, j.isLt]
    have hsub : H.lapSpectrum - {0} = Multiset.map lamW Finset.univ.val := by
      rw [hroots_H, add_tsub_cancel_left]
    rw [hroots_bar, hsub, Multiset.map_map]
    congr 1
    have hbi := Finset.map_univ_equiv (Fin.revPerm (n := n - 1))
    conv_lhs => rw [(congrArg Finset.val hbi).symm, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun j _ ↦ by simp
  · exact (H.uniformCompl r).ascLapEigenvalue_zero
  · intro i hi
    rw [ascLapEigenvalue_apply, ascLapEigenvalue_apply, heigBar, heigH]
    let i' : Fin n := ⟨n - i.1, by omega⟩
    have hrev1 : i.rev.1 < n - 1 := by simp [Fin.val_rev]; omega
    have hrev2 : i'.rev.1 < n - 1 := by simp [i', Fin.val_rev]; omega
    have hbar_val : lamBar i.rev = φ - lamW (⟨i.rev.1, hrev1⟩ : Fin (n - 1)).rev := by
      dsimp only [lamBar]
      split_ifs with h
      · rfl
      · exact absurd hrev1 h
    have hH_val : lamH i'.rev = lamW ⟨i'.rev.1, hrev2⟩ := by
      dsimp only [lamH]
      split_ifs
      rfl
    rw [hbar_val, hH_val]
    congr 1
    exact congrArg lamW (Fin.ext (by simp [i', Fin.val_rev]; omega))

/-- Complement Laplacian spectrum multiset law: for any `r`-uniform hypergraph `H` on `2 ≤ |V|`
vertices with `2 ≤ r`,
`(H.uniformCompl r).lapSpectrum = {0} + (H.lapSpectrum - {0}).map (fun μ ↦ φ_r(|V|) - μ)`. -/
theorem lapSpectrum_uniformCompl {H : Hypergraph V} {r : ℕ} (hU : H.IsUniform r)
    (hr : 2 ≤ r) (hn : 2 ≤ Fintype.card V) :
    (H.uniformCompl r).lapSpectrum =
      {0} + (H.lapSpectrum - {0}).map (fun μ ↦ completeUniformLapScale r (Fintype.card V) - μ) :=
  (uniformCompl_eigenvalues₀_and_spectrum hU hr hn).1

/-- The smallest ascending Laplacian eigenvalue of `H.uniformCompl r` is `0`. -/
theorem ascLapEigenvalue_uniformCompl_zero {H : Hypergraph V} {r : ℕ} (hU : H.IsUniform r)
    (hr : 2 ≤ r) (hn : 2 ≤ Fintype.card V) :
    (H.uniformCompl r).ascLapEigenvalue ⟨0, by omega⟩ = 0 :=
  (uniformCompl_eigenvalues₀_and_spectrum hU hr hn).2.1

/-- Ascending complement eigenvalue law: for `1 ≤ i < |V|`,
`(H.uniformCompl r).ascLapEigenvalue i = φ_r(|V|) - H.ascLapEigenvalue ⟨|V| - i, _⟩`. -/
theorem ascLapEigenvalue_uniformCompl_of_pos {H : Hypergraph V} {r : ℕ} (hU : H.IsUniform r)
    (hr : 2 ≤ r) (hn : 2 ≤ Fintype.card V) (i : Fin (Fintype.card V)) (hi : 1 ≤ i.1) :
    (H.uniformCompl r).ascLapEigenvalue i =
      completeUniformLapScale r (Fintype.card V) -
        H.ascLapEigenvalue ⟨Fintype.card V - i.1, by omega⟩ :=
  (uniformCompl_eigenvalues₀_and_spectrum hU hr hn).2.2 i hi

end CompleteAndComplSpec

/-! ### Section 4: Concrete `[Nontrivial]` Spectral Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` connected witness on `Fin 3`: the complete `3`-uniform hypergraph
`K_3^{(3)}` has Laplacian spectrum multiset `{0, 3 / 2, 3 / 2}` and strictly positive second
ascending eigenvalue `λ_1 > 0`. -/
theorem lapSpectrum_completeUniform_fin_three :
    (completeUniform (Fin 3) 3).lapSpectrum = {0, (3 / 2 : ℝ), 3 / 2} ∧
      0 < (completeUniform (Fin 3) 3).ascLapEigenvalue ⟨1, by decide⟩ := by
  have hspec : (completeUniform (Fin 3) 3).lapSpectrum = {0, (3 / 2 : ℝ), 3 / 2} := by
    rw [lapSpectrum_completeUniform (V := Fin 3) (by decide) (by simp)]
    have hscale : completeUniformLapScale 3 (Fintype.card (Fin 3)) = (3 / 2 : ℝ) := by
      rw [completeUniformLapScale_def, Fintype.card_fin]
      norm_num
    rw [hscale, Fintype.card_fin]
    rw [show (3 - 1 : ℕ) = 2 by rfl, Multiset.replicate_succ, Multiset.replicate_one,
      Multiset.singleton_add, Multiset.insert_eq_cons]
    rfl
  have hconn : (completeUniform (Fin 3) 3).IsConnected := by
    refine ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
    exact VertReachable.of_mem_edgeSet
      (e := Set.univ) (mem_completeUniform_edgeSet_iff.mpr ⟨Set.toFinite _, by simp⟩)
      (Set.mem_univ u) (Set.mem_univ v)
  exact ⟨hspec, hconn.ascLapEigenvalue_one_pos rfl⟩

/-- Concrete `[Nontrivial]` disconnected witness on `Fin 3`: the edgeless hypergraph
`trivialOn (Set.univ : Set (Fin 3))` has Laplacian spectrum `{0, 0, 0}` and `λ_1 = 0`. -/
theorem lapSpectrum_trivialOn_fin_three :
    (trivialOn (Set.univ : Set (Fin 3))).lapSpectrum = {(0 : ℝ), 0, 0} ∧
      (trivialOn (Set.univ : Set (Fin 3))).ascLapEigenvalue ⟨1, by decide⟩ = 0 := by
  have hspec : (trivialOn (Set.univ : Set (Fin 3))).lapSpectrum = {(0 : ℝ), 0, 0} := by
    rw [lapSpectrum_trivialOn, Fintype.card_fin,
      show (3 : ℕ) = 1 + 1 + 1 by rfl, Multiset.replicate_succ, Multiset.replicate_succ,
      Multiset.replicate_one]
    rfl
  have h1 : (trivialOn (Set.univ : Set (Fin 3))).ascLapEigenvalue ⟨1, by decide⟩ = 0 := by
    have hmem : (trivialOn (Set.univ : Set (Fin 3))).ascLapEigenvalue ⟨1, by decide⟩ ∈
        (trivialOn (Set.univ : Set (Fin 3))).lapSpectrum := by
      rw [lapSpectrum_eq_map_ascLapEigenvalue, Multiset.mem_map]
      exact ⟨⟨1, by decide⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [hspec] at hmem
    simpa using hmem
  exact ⟨hspec, h1⟩

/-- Single-edge `3`-uniform hypergraph on `Fin 4` with edge `{0, 1, 2}` and isolated vertex `3`. -/
def singleEdgeFinFour : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- `Hypergraph.singleEdgeFinFour` is `3`-uniform. -/
theorem isUniform_singleEdgeFinFour : singleEdgeFinFour.IsUniform 3 := by
  rintro e rfl
  refine ⟨Set.toFinite _, ?_⟩
  rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]

private noncomputable def completeThreeDisjUnitIsoSingleEdgeFinFour :
    ((completeUniform (Fin 3) 3).disjSum (trivialOn (Set.univ : Set Unit))).Iso
      singleEdgeFinFour := by
  have hV : V((completeUniform (Fin 3) 3).disjSum (trivialOn (Set.univ : Set Unit))) = Set.univ :=
    disjSum_vertexSet_eq_univ rfl rfl
  let f : Fin 3 ⊕ Unit ≃ Fin 4 :=
    { toFun := Sum.elim Fin.castSucc (fun _ ↦ 3)
      invFun := fun i ↦ if hi : i.1 < 3 then Sum.inl ⟨i.1, hi⟩ else Sum.inr ()
      left_inv := fun x ↦ by rcases x with i | ⟨⟩ <;> simp
      right_inv := fun i ↦ by
        by_cases hi : i.1 < 3
        · simp [hi]
        · have hi3 : i = 3 := Fin.ext (by have := i.isLt; omega)
          simp [hi3] }
  let toEq : V((completeUniform (Fin 3) 3).disjSum (trivialOn (Set.univ : Set Unit))) ≃
      V(singleEdgeFinFour) :=
    { toFun := fun x ↦ ⟨f x.1, Set.mem_univ _⟩
      invFun := fun y ↦ ⟨f.symm y.1, hV ▸ Set.mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1) }
  have hset : Hypergraph.mapSet toEq (Sum.inl '' Set.univ) = {0, 1, 2} := by
    ext x
    simp only [mem_mapSet_iff, Set.mem_image, Set.mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨y, rfl⟩, rfl⟩
      fin_cases y
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨Sum.inl 0, hV ▸ Set.mem_univ _⟩, ⟨0, rfl⟩, rfl⟩
      · exact ⟨⟨Sum.inl 1, hV ▸ Set.mem_univ _⟩, ⟨1, rfl⟩, rfl⟩
      · exact ⟨⟨Sum.inl 2, hV ▸ Set.mem_univ _⟩, ⟨2, rfl⟩, rfl⟩
  refine ⟨toEq, ?_⟩
  ext e
  have hE : E(singleEdgeFinFour) = {{0, 1, 2}} := rfl
  rw [hE]
  simp only [Set.mem_image, disjSum_edgeSet, trivialOn_edgeSet, Set.image_empty, Set.union_empty,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨e₁, he₁, rfl⟩, rfl⟩
    rw [mem_completeUniform_edgeSet_iff] at he₁
    have he₁_univ : e₁ = Set.univ := by
      have hcard : (Set.univ : Set (Fin 3)).ncard = 3 := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [hcard, he₁.2]) Set.finite_univ
    rw [he₁_univ, hset]
  · rintro rfl
    refine ⟨Sum.inl '' Set.univ,
      ⟨Set.univ, mem_completeUniform_edgeSet_iff.mpr ⟨Set.finite_univ, by simp⟩, rfl⟩, hset⟩

/-- The single-edge `3`-uniform hypergraph `singleEdgeFinFour` on `Fin 4` has Laplacian spectrum
multiset `{0, 0, 3 / 2, 3 / 2}`. -/
theorem lapSpectrum_singleEdgeFinFour :
    singleEdgeFinFour.lapSpectrum = {(0 : ℝ), 0, 3 / 2, 3 / 2} := by
  have hV : V((completeUniform (Fin 3) 3).disjSum (trivialOn (Set.univ : Set Unit))) = Set.univ :=
    disjSum_vertexSet_eq_univ rfl rfl
  rw [← completeThreeDisjUnitIsoSingleEdgeFinFour.lapSpectrum_eq hV rfl,
    lapSpectrum_disjSum_trivialOn_unit, lapSpectrum_completeUniform_fin_three.1]
  ext μ
  simp only [Multiset.count_add, Multiset.count_singleton, Multiset.insert_eq_cons,
    Multiset.count_cons]

/-- Concrete complement-spectrum witness on `Fin 4`: `singleEdgeFinFour.uniformCompl 3` has
Laplacian spectrum multiset `{0, 5 / 2, 5 / 2, 4}` (with `φ_3(4) = 4`). -/
theorem lapSpectrum_uniformCompl_singleEdgeFinFour :
    completeUniformLapScale 3 (Fintype.card (Fin 4)) = 4 ∧
      (singleEdgeFinFour.uniformCompl 3).lapSpectrum = {(0 : ℝ), 5 / 2, 5 / 2, 4} := by
  have hscale : completeUniformLapScale 3 (Fintype.card (Fin 4)) = 4 := by
    rw [completeUniformLapScale_def, Fintype.card_fin]
    norm_num
  refine ⟨hscale, ?_⟩
  rw [lapSpectrum_uniformCompl isUniform_singleEdgeFinFour (by decide) (by simp), hscale,
    lapSpectrum_singleEdgeFinFour]
  have hsub : ({(0 : ℝ), 0, 3 / 2, 3 / 2} : Multiset ℝ) - {0} = {0, 3 / 2, 3 / 2} := by
    rw [show ({(0 : ℝ), 0, 3 / 2, 3 / 2} : Multiset ℝ) = {0} + {0, 3 / 2, 3 / 2} by rfl,
      add_tsub_cancel_left]
  rw [hsub]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.singleton_add]
  rw [show (4 : ℝ) - 0 = 4 by norm_num, show (4 : ℝ) - 3 / 2 = 5 / 2 by norm_num]
  ext μ
  simp only [Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> linarith

end Witnesses

end Hypergraph
