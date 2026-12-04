/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DivisibleDesignGraph.HoffmanCoclique

/-!
# Haemers–Higman / van Dam Spectrum of the Complement of a Hoffman Coclique

This module proves the exact Haemers–Higman / van Dam adjacency spectrum and connectedness
theorems for the induced subgraph `G.induce (Cᶜ : Set V)` on the complement of a Hoffman
coclique `C` in a primitive strongly regular graph `G`, together with a sharpness witness on
the Petersen graph `KG(5, 2)`.

## Main results

- `PaperLib.SimpleGraph.card_lt_eigenvalueMultiplicity_pos_of_isHoffmanCoclique`,
  `PaperLib.SimpleGraph.card_le_eigenvalueMultiplicity_pos_of_isHoffmanCoclique`,
  `PaperLib.SimpleGraph.card_le_eigenvalueMultiplicity_neg_of_isHoffmanCoclique`.
- `PaperLib.SimpleGraph.induce_compl_spectrumMultiset_of_isHoffmanCoclique`:
  exact spectrum multiset `{(k : ℝ) + s} + replicate (f - c + 1) r + replicate (c - 1) (r + s) +
  replicate (g - c) s`.
- `PaperLib.SimpleGraph.srgEigPos_lt_add_srgEigNeg_of_ne`,
  `PaperLib.SimpleGraph.srgEigPos_lt_add_srgEigNeg_of_lt`,
  `PaperLib.SimpleGraph.induce_compl_connected_of_ne`,
  `PaperLib.SimpleGraph.induce_compl_connected_of_lt`,
  `PaperLib.SimpleGraph.induce_compl_four_eigs_of_lt`.
- Sharpness witness:
  `PaperLib.SimpleGraph.not_connected_induce_compl_kneserGraph_fin_five_two`.

## References

- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012.
  DOI: 10.1007/978-1-4614-1939-6.
- A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press, 2022.
  DOI: 10.1017/9781009057226.
- W. H. Haemers and D. G. Higman, *Strongly regular graphs with strongly regular decomposition*,
  Linear Algebra Appl. 114–115 (1989), 379–398. DOI: 10.1016/0024-3795(89)90471-0.
- W. H. Haemers, *Interlacing eigenvalues and graphs*, Linear Algebra Appl. 226–228 (1995),
  593–616. DOI: 10.1016/0024-3795(95)00199-2.
- E. R. van Dam, *Regular graphs with four eigenvalues*, Linear Algebra Appl. 226–228 (1995),
  139–162. DOI: 10.1016/0024-3795(94)00346-F.
- E. R. van Dam, *Three-class association schemes*, J. Algebraic Combin. 10 (1999), no. 1, 69–107.
  DOI: 10.1023/A:1018628204156.
-/

public section

open scoped Matrix Polynomial

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Multiplicity Bounds and Exact Coclique-Complement Spectrum -/

section ComplementSpectrum

/-- For a primitive strongly regular graph with a Hoffman coclique `C`, the cardinality of `C` is
strictly less than the multiplicity of the larger non-principal eigenvalue `srgEigPos k ℓ μ`. -/
theorem card_lt_eigenvalueMultiplicity_pos_of_isHoffmanCoclique {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}
    (hG : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C) :
    C.card < G.eigenvalueMultiplicity (srgEigPos k ℓ μ) := by
  obtain ⟨sNat, hs2, hs⟩ := exists_nat_srgEigNeg_of_isHoffmanCoclique hG hC
  obtain ⟨rNat, hr1, hr⟩ := exists_nat_srgEigPos_of_isHoffmanCoclique hG hC
  have hΔ := (hG.isSRGWith.srgDiscriminant_pos hG.μ_pos hG.k_add_one_lt_v).le
  have hsum := srgEigPos_add_srgEigNeg k ℓ μ
  have hmul := srgEigPos_mul_srgEigNeg hΔ
  have hpar := hG.isSRGWith.param_eq_real hG.μ_pos hG.k_add_one_lt_v
  have hf := hG.isSRGWith.eigenvalueMultiplicity_srgEigPos_eq_div hG.μ_pos hG.k_add_one_lt_v
  have hc := ((isHoffmanCoclique_iff_isPrimitiveSRG hG C).mp hC).2
  let r : ℝ := (rNat : ℝ)
  let a : ℝ := ((rNat - 1 : ℕ) : ℝ)
  let b : ℝ := ((sNat - 2 : ℕ) : ℝ)
  let m : ℝ := ((μ - 1 : ℕ) : ℝ)
  have ha_nn : 0 ≤ a := Nat.cast_nonneg _
  have hb_nn : 0 ≤ b := Nat.cast_nonneg _
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  have hr_abm : r = a + 1 := by
    dsimp only [r, a]; exact_mod_cast (by omega : rNat = rNat - 1 + 1)
  have hs_abm : (sNat : ℝ) = b + 2 := by
    dsimp only [b]; exact_mod_cast (by omega : sNat = sNat - 2 + 2)
  have hμ_abm : (μ : ℝ) = m + 1 := by
    have hμ_pos := hG.μ_pos; dsimp only [m]; exact_mod_cast (by omega : μ = μ - 1 + 1)
  rw [hr, hs] at hsum hmul
  rw [hs] at hc
  have hk_eq : (k : ℝ) = r * (sNat : ℝ) + (μ : ℝ) := by linarith
  have hℓ_eq : (ℓ : ℝ) = r - (sNat : ℝ) + (μ : ℝ) := by linarith
  have hvμ_eq : (v : ℝ) * (μ : ℝ) = ((k : ℝ) - r) * ((k : ℝ) + (sNat : ℝ)) := by
    rw [hℓ_eq] at hpar; linear_combination -hpar - hk_eq
  have hks_pos : (0 : ℝ) < (k : ℝ) + (sNat : ℝ) := by positivity
  have hc' : (C.card : ℝ) * ((k : ℝ) + (sNat : ℝ)) = (v : ℝ) * (sNat : ℝ) := by
    rw [hc]
    have hden : -(sNat : ℝ) - (k : ℝ) ≠ 0 := by linarith
    field_simp [hden]
    ring
  have hcμ : (C.card : ℝ) * (μ : ℝ) = ((k : ℝ) - r) * (sNat : ℝ) := by
    refine mul_right_cancel₀ hks_pos.ne' ?_
    calc (C.card : ℝ) * (μ : ℝ) * ((k : ℝ) + (sNat : ℝ))
        = ((C.card : ℝ) * ((k : ℝ) + (sNat : ℝ))) * (μ : ℝ) := by ring
      _ = (v : ℝ) * (μ : ℝ) * (sNat : ℝ) := by rw [hc']; ring
      _ = ((k : ℝ) - r) * (sNat : ℝ) * ((k : ℝ) + (sNat : ℝ)) := by rw [hvμ_eq]; ring
  have hf' : (G.eigenvalueMultiplicity (srgEigPos k ℓ μ) : ℝ) * (r + (sNat : ℝ)) =
      ((v : ℝ) - 1) * (sNat : ℝ) - (k : ℝ) := by
    rw [hf, hr, hs]
    have hden : (rNat : ℝ) - -(sNat : ℝ) ≠ 0 := by linarith
    dsimp only [r]; field_simp [hden]; ring
  have hdiff_id : (μ : ℝ) * (r + (sNat : ℝ)) *
      ((G.eigenvalueMultiplicity (srgEigPos k ℓ μ) : ℝ) - (C.card : ℝ)) =
      3 + 2 * m + m ^ 2 + 10 * b + 6 * m * b + m ^ 2 * b + 6 * b ^ 2 + 2 * m * b ^ 2 + b ^ 3 +
        6 * a + 2 * m * a + 15 * a * b + 5 * m * a * b + 10 * a * b ^ 2 + 2 * m * a * b ^ 2 +
        2 * a * b ^ 3 + 2 * a ^ 2 + 5 * a ^ 2 * b + 4 * a ^ 2 * b ^ 2 + a ^ 2 * b ^ 3 := by
    calc (μ : ℝ) * (r + (sNat : ℝ)) *
          ((G.eigenvalueMultiplicity (srgEigPos k ℓ μ) : ℝ) - (C.card : ℝ))
        = (μ : ℝ) * ((G.eigenvalueMultiplicity (srgEigPos k ℓ μ) : ℝ) * (r + (sNat : ℝ))) -
            ((C.card : ℝ) * (μ : ℝ)) * (r + (sNat : ℝ)) := by ring
      _ = ((v : ℝ) * (μ : ℝ) - (μ : ℝ)) * (sNat : ℝ) - (μ : ℝ) * (k : ℝ) -
            ((k : ℝ) - r) * (sNat : ℝ) * (r + (sNat : ℝ)) := by rw [hf', hcμ]; ring
      _ = _ := by rw [hvμ_eq, hk_eq, hr_abm, hs_abm, hμ_abm]; ring
  have hpos_rhs : 0 < (μ : ℝ) * (r + (sNat : ℝ)) *
      ((G.eigenvalueMultiplicity (srgEigPos k ℓ μ) : ℝ) - (C.card : ℝ)) := by
    rw [hdiff_id]; positivity
  have hfac_pos : 0 < (μ : ℝ) * (r + (sNat : ℝ)) := by
    have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr hG.μ_pos; positivity
  exact_mod_cast (by linarith [pos_of_mul_pos_right hpos_rhs hfac_pos.le] :
    (C.card : ℝ) < (G.eigenvalueMultiplicity (srgEigPos k ℓ μ) : ℝ))

/-- For a primitive strongly regular graph with a Hoffman coclique `C`, the cardinality of `C` is
at most the multiplicity of the larger non-principal eigenvalue `srgEigPos k ℓ μ`. -/
theorem card_le_eigenvalueMultiplicity_pos_of_isHoffmanCoclique {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}
    (hG : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C) :
    C.card ≤ G.eigenvalueMultiplicity (srgEigPos k ℓ μ) :=
  (card_lt_eigenvalueMultiplicity_pos_of_isHoffmanCoclique hG hC).le

private noncomputable def crossAdjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) : Matrix ↥(C : Set V) ↥(Cᶜ : Set V) ℝ :=
  Matrix.of fun u w ↦ if G.Adj u.1 w.1 then 1 else 0

private def joinVec {V : Type*} [DecidableEq V] (C : Finset V) (u : ↥(C : Set V) → ℝ)
    (z : ↥(Cᶜ : Set V) → ℝ) : V → ℝ :=
  fun x ↦ if hx : x ∈ C then u ⟨x, hx⟩ else z ⟨x, Finset.mem_coe.not.mpr hx⟩

private lemma joinVec_add {V : Type*} [DecidableEq V] (C : Finset V)
    (u₁ u₂ : ↥(C : Set V) → ℝ) (z₁ z₂ : ↥(Cᶜ : Set V) → ℝ) :
    joinVec C (u₁ + u₂) (z₁ + z₂) = joinVec C u₁ z₁ + joinVec C u₂ z₂ := by
  ext x; by_cases hx : x ∈ C <;> simp [joinVec, hx]

private lemma joinVec_smul {V : Type*} [DecidableEq V] (C : Finset V) (a : ℝ)
    (u : ↥(C : Set V) → ℝ) (z : ↥(Cᶜ : Set V) → ℝ) :
    joinVec C (a • u) (a • z) = a • joinVec C u z := by
  ext x; by_cases hx : x ∈ C <;> simp [joinVec, hx]

private lemma joinVec_apply_mem {V : Type*} [DecidableEq V] (C : Finset V)
    (u : ↥(C : Set V) → ℝ) (z : ↥(Cᶜ : Set V) → ℝ) (a : ↥(C : Set V)) :
    joinVec C u z a.1 = u a := by simp [joinVec, Finset.mem_coe.mp a.2]

private lemma joinVec_apply_compl {V : Type*} [DecidableEq V] (C : Finset V)
    (u : ↥(C : Set V) → ℝ) (z : ↥(Cᶜ : Set V) → ℝ) (b : ↥(Cᶜ : Set V)) :
    joinVec C u z b.1 = z b := by
  have hb : b.1 ∉ C := Finset.mem_coe.not.mp b.2; simp [joinVec, hb]

private def complSetEquiv {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V) :
    ↥Cᶜ ≃ ↥(Cᶜ : Set V) where
  toFun x := ⟨x.1, Finset.mem_coe.not.mpr (Finset.mem_compl.mp x.2)⟩
  invFun x := ⟨x.1, Finset.mem_compl.mpr (Finset.mem_coe.not.mp x.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private lemma sum_joinVec {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V)
    (u : ↥(C : Set V) → ℝ) (z : ↥(Cᶜ : Set V) → ℝ) :
    ∑ x : V, joinVec C u z x = (∑ a : ↥(C : Set V), u a) + ∑ b : ↥(Cᶜ : Set V), z b := by
  rw [← Finset.sum_add_sum_compl C (joinVec C u z)]
  congr 1
  · rw [← Finset.sum_coe_sort C]
    exact Finset.sum_congr rfl fun a _ ↦ joinVec_apply_mem C u z a
  · rw [← Finset.sum_coe_sort Cᶜ]
    exact Fintype.sum_equiv (complSetEquiv C)
      (fun x ↦ joinVec C u z x.1) (fun y ↦ z y) fun x ↦ by
        simp [complSetEquiv, joinVec, Finset.mem_compl.mp x.2]

private lemma adjMatrix_mulVec_joinVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} (hS : G.IsIndepSet (C : Set V))
    (u : ↥(C : Set V) → ℝ) (z : ↥(Cᶜ : Set V) → ℝ) :
    G.adjMatrix ℝ *ᵥ joinVec C u z =
      joinVec C (crossAdjMatrix G C *ᵥ z)
        ((crossAdjMatrix G C)ᵀ *ᵥ u + (G.induce (Cᶜ : Set V)).adjMatrix ℝ *ᵥ z) := by
  ext x
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_sum_compl C]
  by_cases hx : x ∈ C
  · rw [joinVec]
    simp only [hx, ↓reduceDIte]
    have hzero : ∑ y ∈ C, G.adjMatrix ℝ x y * joinVec C u z y = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hnadj : ¬ G.Adj x y := if hxy : x = y then hxy ▸ G.loopless.irrefl x else hS hx hy hxy
      simp [adjMatrix_apply, hnadj]
    rw [hzero, zero_add, ← Finset.sum_coe_sort Cᶜ]
    refine Fintype.sum_equiv (complSetEquiv C)
      (fun y : ↥Cᶜ ↦ G.adjMatrix ℝ x y.1 * joinVec C u z y.1)
      (fun b ↦ crossAdjMatrix G C ⟨x, hx⟩ b * z b) fun b ↦ ?_
    have hb : b.1 ∉ C := Finset.mem_compl.mp b.2
    simp [complSetEquiv, adjMatrix_apply, crossAdjMatrix, joinVec, hb]
  · have hx' : x ∈ (Cᶜ : Set V) := Finset.mem_coe.not.mpr hx
    simp only [joinVec, hx, ↓reduceDIte, Pi.add_apply]
    congr 1
    · rw [← Finset.sum_coe_sort C]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [adjMatrix_apply, crossAdjMatrix, adj_comm]
    · rw [← Finset.sum_coe_sort Cᶜ]
      refine Fintype.sum_equiv (complSetEquiv C) _ _ fun b ↦ ?_
      have hb : b.1 ∉ C := Finset.mem_compl.mp b.2
      simp [complSetEquiv, adjMatrix_apply, hb]

private lemma crossAdjMatrix_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {C : Finset V} (hS : G.IsIndepSet (C : Set V)) :
    crossAdjMatrix G C *ᵥ (fun _ ↦ (1 : ℝ)) = (k : ℝ) • (fun _ ↦ (1 : ℝ)) := by
  ext a
  simp only [Matrix.mulVec, dotProduct, crossAdjMatrix, Matrix.of_apply, mul_one, Pi.smul_apply,
    smul_eq_mul]
  trans ∑ y ∈ Cᶜ, (if G.Adj a.1 y then (1 : ℝ) else 0)
  · rw [← Finset.sum_coe_sort Cᶜ]
    exact (Fintype.sum_equiv (complSetEquiv C)
      (fun y : ↥Cᶜ ↦ if G.Adj a.1 y.1 then (1 : ℝ) else 0)
      (fun y : ↥(Cᶜ : Set V) ↦ if G.Adj a.1 y.1 then (1 : ℝ) else 0)
      fun _ ↦ rfl).symm
  · have hsub : G.neighborFinset a.1 ⊆ Cᶜ := fun y hy ↦ by
      rw [Finset.mem_compl]
      intro hyC
      have hadj := (G.mem_neighborFinset a.1 y).mp hy
      exact hS (Finset.mem_coe.mp a.2) hyC hadj.ne hadj
    have hsum : (∑ y ∈ Cᶜ, if G.Adj a.1 y then (1 : ℝ) else 0) =
        ((Cᶜ.filter (fun y ↦ G.Adj a.1 y)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, show Cᶜ.filter (fun y ↦ G.Adj a.1 y) = G.neighborFinset a.1 by
      ext y; simp only [Finset.mem_filter, mem_neighborFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub ((G.mem_neighborFinset a.1 y).mpr h), h⟩⟩,
      G.card_neighborFinset_eq_degree, hreg a.1]

private lemma transpose_crossAdjMatrix_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hC : IsHoffmanCoclique G C) :
    (crossAdjMatrix G C)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) =
      (-G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) •
        (fun _ ↦ (1 : ℝ)) := by
  ext b
  have hb_not : b.1 ∉ C := Finset.mem_coe.not.mp b.2
  have hinter := hC.card_neighborFinset_inter_eq hb_not
  rw [← hinter]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, crossAdjMatrix, Matrix.of_apply,
    mul_one, Pi.smul_apply, smul_eq_mul]
  trans ∑ y ∈ C, (if G.Adj y b.1 then (1 : ℝ) else 0)
  · rw [← Finset.sum_coe_sort C]; rfl
  · have hsum : (∑ y ∈ C, if G.Adj y b.1 then (1 : ℝ) else 0) =
        ((C.filter (fun y ↦ G.Adj y b.1)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, show C.filter (fun y ↦ G.Adj y b.1) = G.neighborFinset b.1 ∩ C by
      ext y; simp [mem_neighborFinset, adj_comm, and_comm]]

private lemma srg_quad_mulVec_joinVec_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ)
    (y : V → ℝ) (hy : ∑ x : V, y x = 0) :
    (G.adjMatrix ℝ) ^ 2 *ᵥ y + ((μ : ℝ) - (ℓ : ℝ)) • (G.adjMatrix ℝ *ᵥ y) +
      ((μ : ℝ) - (k : ℝ)) • y = 0 := by
  have hmat := congrArg (· *ᵥ y) (hG.isSRGWith.adjMatrix_sq_add_smul_adjMatrix ℝ)
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmat
  have hJ : (Matrix.of fun (_ _ : V) ↦ (1 : ℝ)) *ᵥ y = 0 := by
    ext x
    simp [Matrix.mulVec, dotProduct, hy]
  rw [hJ, smul_zero] at hmat
  exact hmat

private lemma dotProduct_crossAdjMatrix_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : Finset V) (u : ↥(C : Set V) → ℝ)
    (z : ↥(Cᶜ : Set V) → ℝ) :
    ((crossAdjMatrix G C)ᵀ *ᵥ u) ⬝ᵥ z = u ⬝ᵥ (crossAdjMatrix G C *ᵥ z) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_eq_zero_of_mem_ker_crossAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}
    (hG : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C)
    {z : ↥(Cᶜ : Set V) → ℝ} (hz : crossAdjMatrix G C *ᵥ z = 0) :
    ∑ b : ↥(Cᶜ : Set V), z b = 0 := by
  have ht := transpose_crossAdjMatrix_mulVec_one hC
  rw [hG.adjEigenvalues_last] at ht
  have hdot := dotProduct_crossAdjMatrix_transpose (G := G) C (fun _ ↦ (1 : ℝ)) z
  rw [ht, hz, dotProduct_zero, smul_dotProduct, smul_eq_mul] at hdot
  have h1z : (fun _ : ↥(Cᶜ : Set V) ↦ (1 : ℝ)) ⬝ᵥ z = 0 :=
    (mul_eq_zero.mp hdot).resolve_left (by linarith [hG.srgEigNeg_lt_neg_one])
  simpa [dotProduct] using h1z

private lemma dotProduct_adjMatrix_comm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℝ) :
    (G.adjMatrix ℝ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
  rw [dotProduct_comm, ← (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, dotProduct_comm]

private def sumCMap {V : Type*} (C : Finset V) : (↥(C : Set V) → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ a : ↥(C : Set V), u a
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

private def onesCPerpSub {V : Type*} (C : Finset V) :
    Submodule ℝ (↥(C : Set V) → ℝ) :=
  LinearMap.ker (sumCMap C)

private noncomputable def kerCrossAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    Submodule ℝ (↥(Cᶜ : Set V) → ℝ) :=
  LinearMap.ker (crossAdjMatrix G C).mulVecLin

private lemma card_compl_set_eq {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V) :
    Fintype.card ↥(Cᶜ : Set V) = Fintype.card V - C.card := by
  rw [Fintype.card_congr (complSetEquiv C).symm, Fintype.card_coe, Finset.card_compl]

private lemma finrank_onesCPerpSub {V : Type*} {C : Finset V} (hc : 0 < C.card) :
    Module.finrank ℝ (onesCPerpSub C) = C.card - 1 := by
  have hcardVC : Fintype.card ↥(C : Set V) = C.card := Fintype.card_coe C
  have hrange : LinearMap.range (sumCMap C) = ⊤ := by
    rw [eq_top_iff]; intro t _
    refine ⟨(t / (C.card : ℝ)) • (fun _ ↦ 1), ?_⟩
    have hc_ne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    simp [sumCMap]; field_simp [hc_ne]
  have hdim := LinearMap.finrank_range_add_finrank_ker (sumCMap C)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, hcardVC] at hdim
  change 1 + Module.finrank ℝ (onesCPerpSub C) = C.card at hdim; omega

private lemma mulVec_transpose_mem_onesCPerpSub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ)
    {C : Finset V} (hS : G.IsIndepSet (C : Set V)) {u : ↥(C : Set V) → ℝ}
    (hu : u ∈ onesCPerpSub C) :
    crossAdjMatrix G C *ᵥ ((crossAdjMatrix G C)ᵀ *ᵥ u) = ((k : ℝ) - (μ : ℝ)) • u ∧
      (G.induce (Cᶜ : Set V)).adjMatrix ℝ *ᵥ ((crossAdjMatrix G C)ᵀ *ᵥ u) =
        (srgEigPos k ℓ μ + srgEigNeg k ℓ μ) • ((crossAdjMatrix G C)ᵀ *ᵥ u) := by
  have hsum_join : ∑ x : V, joinVec C u 0 x = 0 := by
    rw [sum_joinVec, show ∑ a : ↥(C : Set V), u a = 0 from LinearMap.mem_ker.mp hu, zero_add]
    exact Finset.sum_eq_zero fun _ _ ↦ rfl
  have hquad := srg_quad_mulVec_joinVec_zero hG (joinVec C u 0) hsum_join
  have hA1 : G.adjMatrix ℝ *ᵥ joinVec C u 0 = joinVec C 0 ((crossAdjMatrix G C)ᵀ *ᵥ u) := by
    rw [adjMatrix_mulVec_joinVec hS, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hA2 : (G.adjMatrix ℝ) ^ 2 *ᵥ joinVec C u 0 =
      joinVec C (crossAdjMatrix G C *ᵥ ((crossAdjMatrix G C)ᵀ *ᵥ u))
        ((G.induce (Cᶜ : Set V)).adjMatrix ℝ *ᵥ ((crossAdjMatrix G C)ᵀ *ᵥ u)) := by
    rw [sq, ← Matrix.mulVec_mulVec, hA1, adjMatrix_mulVec_joinVec hS, Matrix.mulVec_zero, zero_add]
  rw [hA1, hA2] at hquad
  refine ⟨?_, ?_⟩
  · ext a; have ha := congrFun hquad a.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, joinVec_apply_mem] at ha
    exact (by linarith :
      (crossAdjMatrix G C *ᵥ ((crossAdjMatrix G C)ᵀ *ᵥ u)) a = ((k : ℝ) - (μ : ℝ)) * u a)
  · ext b; have hb := congrFun hquad b.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, joinVec_apply_compl] at hb
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (μ : ℝ) - (ℓ : ℝ) = -(srgEigPos k ℓ μ + srgEigNeg k ℓ μ) by
      linarith [srgEigPos_add_srgEigNeg k ℓ μ]] at hb
    linarith

private lemma injective_transpose_crossAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}
    (hG : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C) :
    Function.Injective (crossAdjMatrix G C)ᵀ.mulVecLin := by
  have hS : G.IsIndepSet (C : Set V) := ((isHoffmanCoclique_iff G C).mp hC).1
  have hc2 : 2 ≤ C.card := two_le_card_of_isHoffmanCoclique hG hC
  have hcardVC : Fintype.card ↥(C : Set V) = C.card := Fintype.card_coe C
  have hcardVD : Fintype.card ↥(Cᶜ : Set V) = v - C.card := by
    rw [card_compl_set_eq, hG.isSRGWith.card]
  have hc_lt_v : C.card < v := by
    rw [← hG.isSRGWith.card]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hC.ne_univ)
  have hN_ones : crossAdjMatrix G C *ᵥ (fun _ ↦ (1 : ℝ)) = (k : ℝ) • (fun _ ↦ (1 : ℝ)) :=
    crossAdjMatrix_mulVec_one hG.isSRGWith.regular hS
  have hNT_ones : (crossAdjMatrix G C)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) =
      (-srgEigNeg k ℓ μ) • (fun _ ↦ (1 : ℝ)) := by
    have h := transpose_crossAdjMatrix_mulVec_one hC
    rwa [hG.adjEigenvalues_last] at h
  have hkμ_pos : (0 : ℝ) < (k : ℝ) - (μ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hG.μ_lt_k)
  rw [injective_iff_map_eq_zero]
  intro u hu
  change (crossAdjMatrix G C)ᵀ *ᵥ u = 0 at hu
  let onesC : ↥(C : Set V) → ℝ := fun _ ↦ 1
  let onesD : ↥(Cᶜ : Set V) → ℝ := fun _ ↦ 1
  let α : ℝ := (∑ a : ↥(C : Set V), u a) / (C.card : ℝ)
  let u₀ : ↥(C : Set V) → ℝ := u - α • onesC
  have hu₀_mem : u₀ ∈ onesCPerpSub C := by
    rw [onesCPerpSub, LinearMap.mem_ker]
    have hc_ne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change (∑ a : ↥(C : Set V), u₀ a) = 0
    simp_rw [u₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesC, mul_one]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcardVC, nsmul_eq_mul]
    dsimp only [α]
    field_simp [hc_ne]
    ring
  have hu₀_eq : u = u₀ + α • onesC := by ext a; simp [u₀]
  have hNT_split : (crossAdjMatrix G C)ᵀ *ᵥ u₀ + (α * (-srgEigNeg k ℓ μ)) • onesD = 0 := by
    rw [← smul_smul, ← hNT_ones, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← hu₀_eq, hu]
  have hdot_onesD : onesD ⬝ᵥ ((crossAdjMatrix G C)ᵀ *ᵥ u₀) = 0 := by
    rw [dotProduct_comm, dotProduct_crossAdjMatrix_transpose, hN_ones, dotProduct_smul, smul_eq_mul]
    have h0 : ∑ a : ↥(C : Set V), u₀ a = 0 := LinearMap.mem_ker.mp hu₀_mem
    have hu₀_sum : u₀ ⬝ᵥ onesC = 0 := by simpa [onesC, dotProduct] using h0
    rw [hu₀_sum, mul_zero]
  have hdot := congrArg (onesD ⬝ᵥ ·) hNT_split
  rw [dotProduct_add, hdot_onesD, zero_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hdot
  have h1D_pos : 0 < onesD ⬝ᵥ onesD := by
    simp only [onesD, dotProduct, mul_one, Finset.sum_const, Finset.card_univ, hcardVD,
      nsmul_eq_mul]
    exact_mod_cast (by omega : 0 < v - C.card)
  have hα : α = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_right h1D_pos.ne')).resolve_right
      (by linarith [hG.srgEigNeg_lt_neg_one])
  have hNNT := (mulVec_transpose_mem_onesCPerpSub hG hS (by simpa [hu₀_eq, hα] using hu₀_mem)).1
  have hu₀_eq' : u₀ = u := by simpa [hα] using hu₀_eq.symm
  rw [hu₀_eq', hu, Matrix.mulVec_zero] at hNNT; ext a
  have ha := congrFun hNNT a; simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at ha
  exact (mul_eq_zero.mp ha.symm).resolve_left hkμ_pos.ne'

private lemma mem_eigenspace_sub_of_quad {W : Type*} [Fintype W] [DecidableEq W]
    {Δ : SimpleGraph W} [DecidableRel Δ.Adj] {z : W → ℝ} {θ θ' : ℝ}
    (hquad : Δ.adjMatrix ℝ *ᵥ (Δ.adjMatrix ℝ *ᵥ z) -
      (θ + θ') • (Δ.adjMatrix ℝ *ᵥ z) + (θ * θ') • z = 0) :
    Δ.adjMatrix ℝ *ᵥ z - θ' • z ∈ Δ.eigenspace θ := by
  rw [Δ.mem_eigenspace_iff]
  ext b
  have hb := congrFun hquad b
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hb ⊢
  linarith

private lemma kerCrossAdj_decomp_and_finrank {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}
    (hG : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C) :
    let Δ := G.induce (Cᶜ : Set V)
    let Kr := kerCrossAdj G C ⊓ Δ.eigenspace (srgEigPos k ℓ μ)
    let Ks := kerCrossAdj G C ⊓ Δ.eigenspace (srgEigNeg k ℓ μ)
    2 * C.card ≤ v ∧
      Module.finrank ℝ Kr + Module.finrank ℝ Ks = v - 2 * C.card := by
  intro Δ Kr Ks
  have hS : G.IsIndepSet (C : Set V) := ((isHoffmanCoclique_iff G C).mp hC).1
  have hNT_inj := injective_transpose_crossAdjMatrix hG hC
  have hN_surj : Function.Surjective (crossAdjMatrix G C).mulVecLin := by
    have hNNT_inj : Function.Injective (crossAdjMatrix G C * (crossAdjMatrix G C)ᵀ).mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      change (crossAdjMatrix G C * (crossAdjMatrix G C)ᵀ) *ᵥ u = 0 at hu
      have hdot : ((crossAdjMatrix G C)ᵀ *ᵥ u) ⬝ᵥ ((crossAdjMatrix G C)ᵀ *ᵥ u) = 0 := by
        rw [dotProduct_crossAdjMatrix_transpose, Matrix.mulVec_mulVec, hu, dotProduct_zero]
      have h0 : (crossAdjMatrix G C)ᵀ *ᵥ u = 0 := dotProduct_self_eq_zero.mp hdot
      exact hNT_inj (by
        change (crossAdjMatrix G C)ᵀ *ᵥ u = (crossAdjMatrix G C)ᵀ *ᵥ 0
        rw [h0, Matrix.mulVec_zero])
    intro w
    obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hNNT_inj w
    refine ⟨(crossAdjMatrix G C)ᵀ *ᵥ u, ?_⟩
    change (crossAdjMatrix G C * (crossAdjMatrix G C)ᵀ) *ᵥ u = w at hu
    change crossAdjMatrix G C *ᵥ ((crossAdjMatrix G C)ᵀ *ᵥ u) = w
    rw [Matrix.mulVec_mulVec]; exact hu
  have hcardVC : Fintype.card ↥(C : Set V) = C.card := Fintype.card_coe C
  have hdim := LinearMap.finrank_range_add_finrank_ker (crossAdjMatrix G C).mulVecLin
  rw [LinearMap.range_eq_top.mpr hN_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, hcardVC, card_compl_set_eq,
    hG.isSRGWith.card] at hdim
  change C.card + Module.finrank ℝ (kerCrossAdj G C) = v - C.card at hdim
  have h2c : 2 * C.card ≤ v := by omega
  have hfin_kerN : Module.finrank ℝ (kerCrossAdj G C) = v - 2 * C.card := by omega
  have hΔ_pos := (hG.isSRGWith.srgDiscriminant_pos hG.μ_pos hG.k_add_one_lt_v).le
  have hrs_add := srgEigPos_add_srgEigNeg k ℓ μ
  have hrs_mul := srgEigPos_mul_srgEigNeg hΔ_pos
  have hrs_ne : srgEigPos k ℓ μ - srgEigNeg k ℓ μ ≠ 0 :=
    sub_ne_zero.mpr (hG.isSRGWith.srgEigNeg_lt_srgEigPos hG.μ_pos hG.k_add_one_lt_v).ne'
  have hkerN_pres : ∀ z ∈ kerCrossAdj G C, Δ.adjMatrix ℝ *ᵥ z ∈ kerCrossAdj G C ∧
      Δ.adjMatrix ℝ *ᵥ (Δ.adjMatrix ℝ *ᵥ z) -
        (srgEigPos k ℓ μ + srgEigNeg k ℓ μ) • (Δ.adjMatrix ℝ *ᵥ z) +
        (srgEigPos k ℓ μ * srgEigNeg k ℓ μ) • z = 0 := by
    intro z hz
    have hNz : crossAdjMatrix G C *ᵥ z = 0 := LinearMap.mem_ker.mp hz
    have hsum_join : ∑ x : V, joinVec C 0 z x = 0 := by
      rw [sum_joinVec, sum_eq_zero_of_mem_ker_crossAdjMatrix hG hC hNz]; simp
    have hquad := srg_quad_mulVec_joinVec_zero hG (joinVec C 0 z) hsum_join
    have hA1 : G.adjMatrix ℝ *ᵥ joinVec C 0 z = joinVec C 0 (Δ.adjMatrix ℝ *ᵥ z) := by
      rw [adjMatrix_mulVec_joinVec hS, hNz, Matrix.mulVec_zero, zero_add]
    have hA2 : (G.adjMatrix ℝ) ^ 2 *ᵥ joinVec C 0 z =
        joinVec C (crossAdjMatrix G C *ᵥ (Δ.adjMatrix ℝ *ᵥ z))
          (Δ.adjMatrix ℝ *ᵥ (Δ.adjMatrix ℝ *ᵥ z)) := by
      rw [sq, ← Matrix.mulVec_mulVec, hA1, adjMatrix_mulVec_joinVec hS, Matrix.mulVec_zero,
        zero_add]
    rw [hA1, hA2] at hquad
    refine ⟨?_, ?_⟩
    · rw [kerCrossAdj, LinearMap.mem_ker]; ext a
      have ha := congrFun hquad a.1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, joinVec_apply_mem] at ha
      simpa using ha
    · ext b
      have hb := congrFun hquad b.1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, joinVec_apply_compl] at hb
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [show (μ : ℝ) - (ℓ : ℝ) = -(srgEigPos k ℓ μ + srgEigNeg k ℓ μ) by linarith [hrs_add],
        show (μ : ℝ) - (k : ℝ) = srgEigPos k ℓ μ * srgEigNeg k ℓ μ by linarith [hrs_mul]] at hb
      linarith
  have hkerN_sup : Kr ⊔ Ks = kerCrossAdj G C := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun z hz ↦ ?_
    obtain ⟨hBz_ker, hBz_quad⟩ := hkerN_pres z hz
    have hzr : Δ.adjMatrix ℝ *ᵥ z - srgEigNeg k ℓ μ • z ∈ Kr :=
      ⟨Submodule.sub_mem _ hBz_ker (Submodule.smul_mem _ _ hz), mem_eigenspace_sub_of_quad hBz_quad⟩
    have hzs : Δ.adjMatrix ℝ *ᵥ z - srgEigPos k ℓ μ • z ∈ Ks :=
      ⟨Submodule.sub_mem _ hBz_ker (Submodule.smul_mem _ _ hz),
        mem_eigenspace_sub_of_quad (by simpa [add_comm, mul_comm] using hBz_quad)⟩
    have hz_eq : z = (srgEigPos k ℓ μ - srgEigNeg k ℓ μ)⁻¹ •
        (Δ.adjMatrix ℝ *ᵥ z - srgEigNeg k ℓ μ • z) - (srgEigPos k ℓ μ - srgEigNeg k ℓ μ)⁻¹ •
        (Δ.adjMatrix ℝ *ᵥ z - srgEigPos k ℓ μ • z) := by
      ext b; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hrs_ne]; ring
    rw [hz_eq]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left hzr))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right hzs))
  have hKr_Ks_inf : Kr ⊓ Ks = ⊥ := by
    rw [eq_bot_iff]; rintro z ⟨⟨_, hzr⟩, ⟨_, hzs⟩⟩
    simp only [SetLike.mem_coe, Δ.mem_eigenspace_iff] at hzr hzs
    rw [Submodule.mem_bot]; ext b
    have hb := congrFun (hzr.symm.trans hzs) b
    simp only [Pi.smul_apply, smul_eq_mul] at hb
    exact (mul_eq_zero.mp (by linarith :
      (srgEigPos k ℓ μ - srgEigNeg k ℓ μ) * z b = 0)).resolve_left hrs_ne
  have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq Kr Ks
  rw [hkerN_sup, hKr_Ks_inf, finrank_bot, add_zero, hfin_kerN] at hdim_sup
  exact ⟨h2c, hdim_sup.symm⟩

private noncomputable def liftEigVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ)
    {C : Finset V} (hS : G.IsIndepSet (C : Set V)) {θ θ' : ℝ}
    (hsum : θ + θ' = srgEigPos k ℓ μ + srgEigNeg k ℓ μ) (hmul : θ * θ' = (μ : ℝ) - (k : ℝ)) :
    onesCPerpSub C →ₗ[ℝ] G.eigenspace θ where
  toFun u := ⟨joinVec C (θ' • u.1) (-((crossAdjMatrix G C)ᵀ *ᵥ u.1)), by
    have hperp := mulVec_transpose_mem_onesCPerpSub hG hS u.2
    rw [G.mem_eigenspace_iff, adjMatrix_mulVec_joinVec hS, Matrix.mulVec_neg,
      hperp.1, Matrix.mulVec_smul, Matrix.mulVec_neg, hperp.2]
    ext x
    by_cases hx : x ∈ C
    · simp only [joinVec, hx, ↓reduceDIte, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      have : (k : ℝ) - (μ : ℝ) = -(θ * θ') := by linarith [hmul]
      rw [this]; ring
    · simp only [joinVec, hx, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul]
      linear_combination
        ((crossAdjMatrix G C)ᵀ *ᵥ u.1) ⟨x, Finset.mem_coe.not.mpr hx⟩ * hsum⟩
  map_add' u₁ u₂ := Subtype.ext <| by
    ext x
    by_cases hx : x ∈ C
    · simp only [joinVec, hx, ↓reduceDIte, Submodule.coe_add, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    · simp only [joinVec, hx, ↓reduceDIte, Submodule.coe_add, Pi.add_apply, Pi.neg_apply,
        Matrix.mulVec_add]
      ring
  map_smul' a u := Subtype.ext <| by
    ext x
    by_cases hx : x ∈ C
    · simp only [joinVec, hx, ↓reduceDIte, Submodule.coe_smul_of_tower, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [joinVec, hx, ↓reduceDIte, Submodule.coe_smul_of_tower, Pi.smul_apply,
        Pi.neg_apply, Matrix.mulVec_smul, smul_eq_mul, RingHom.id_apply]
      ring

private noncomputable def extEigVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} (hS : G.IsIndepSet (C : Set V))
    (θ : ℝ) :
    ↥(kerCrossAdj G C ⊓ (G.induce (Cᶜ : Set V)).eigenspace θ) →ₗ[ℝ] G.eigenspace θ where
  toFun z := ⟨joinVec C 0 z.1, by
    have hNz : crossAdjMatrix G C *ᵥ z.1 = 0 := LinearMap.mem_ker.mp z.2.1
    rw [G.mem_eigenspace_iff, adjMatrix_mulVec_joinVec hS, hNz, Matrix.mulVec_zero, zero_add,
      ((G.induce (Cᶜ : Set V)).mem_eigenspace_iff θ z.1).mp z.2.2, ← joinVec_smul, smul_zero]⟩
  map_add' z₁ z₂ := Subtype.ext <| by simpa using joinVec_add C 0 0 z₁.1 z₂.1
  map_smul' a z := Subtype.ext <| by simpa using joinVec_smul C a 0 z.1

private lemma finrank_sup_range_lift_ext {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ)
    {C : Finset V} (hS : G.IsIndepSet (C : Set V)) {θ θ' : ℝ}
    (hsum : θ + θ' = srgEigPos k ℓ μ + srgEigNeg k ℓ μ) (hmul : θ * θ' = (μ : ℝ) - (k : ℝ))
    (hθ' : θ' ≠ 0) :
    let lift := liftEigVec hG hS hsum hmul
    let ext := extEigVec hS θ
    Function.Injective lift ∧ Function.Injective ext ∧
      Disjoint (LinearMap.range lift) (LinearMap.range ext) ∧
      Module.finrank ℝ ↥(LinearMap.range lift ⊔ LinearMap.range ext) =
        Module.finrank ℝ (onesCPerpSub C) +
          Module.finrank ℝ ↥(kerCrossAdj G C ⊓ (G.induce (Cᶜ : Set V)).eigenspace θ) := by
  intro lift ext
  have hlift : Function.Injective lift := fun u₁ u₂ h ↦ by
    apply Subtype.ext; ext a
    have ha := congrFun (congrArg Subtype.val h) a.1
    simp only [lift, liftEigVec, LinearMap.coe_mk, AddHom.coe_mk, joinVec_apply_mem] at ha
    exact mul_left_cancel₀ hθ' ha
  have hext : Function.Injective ext := fun z₁ z₂ h ↦ by
    apply Subtype.ext; ext b
    have hb := congrFun (congrArg Subtype.val h) b.1
    simp only [ext, extEigVec, LinearMap.coe_mk, AddHom.coe_mk, joinVec_apply_compl] at hb
    exact hb
  have hdisj : Disjoint (LinearMap.range lift) (LinearMap.range ext) := by
    rw [Submodule.disjoint_def]
    rintro y ⟨u, hu⟩ ⟨z, hz⟩
    have hu0 : u = 0 := by
      apply Subtype.ext; ext a
      have ha := congrFun (congrArg Subtype.val (hu.trans hz.symm)) a.1
      simp only [lift, liftEigVec, ext, extEigVec, LinearMap.coe_mk, AddHom.coe_mk,
        joinVec_apply_mem, Pi.zero_apply] at ha
      simpa [hθ'] using ha
    rw [← hu, hu0, map_zero]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range lift) (LinearMap.range ext)
  rw [hdisj.eq_bot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hlift,
    LinearMap.finrank_range_of_inj hext] at hsup
  exact ⟨hlift, hext, hdisj, hsup⟩

private lemma finrank_ker_eigenspace_bounds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ)
    {C : Finset V} (hC : IsHoffmanCoclique G C) :
    let Δ := G.induce (Cᶜ : Set V)
    let Kr := kerCrossAdj G C ⊓ Δ.eigenspace (srgEigPos k ℓ μ)
    let Ks := kerCrossAdj G C ⊓ Δ.eigenspace (srgEigNeg k ℓ μ)
    (C.card - 1) + Module.finrank ℝ Kr ≤ G.eigenvalueMultiplicity (srgEigPos k ℓ μ) ∧
      C.card + Module.finrank ℝ Ks ≤ G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) := by
  intro Δ Kr Ks
  let r : ℝ := srgEigPos k ℓ μ
  let s : ℝ := srgEigNeg k ℓ μ
  have hS : G.IsIndepSet (C : Set V) := ((isHoffmanCoclique_iff G C).mp hC).1
  have hc2 : 2 ≤ C.card := two_le_card_of_isHoffmanCoclique hG hC
  have hfin_perp : Module.finrank ℝ (onesCPerpSub C) = C.card - 1 :=
    finrank_onesCPerpSub (by omega)
  have hΔ_pos := (hG.isSRGWith.srgDiscriminant_pos hG.μ_pos hG.k_add_one_lt_v).le
  have hrs_mul : r * s = (μ : ℝ) - (k : ℝ) := srgEigPos_mul_srgEigNeg hΔ_pos
  have hr_pos : 0 < r := hG.srgEigPos_pos
  have hs_lt : s < -1 := hG.srgEigNeg_lt_neg_one
  have hc_lt_v : C.card < v := by
    rw [← hG.isSRGWith.card]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hC.ne_univ)
  obtain ⟨_, _, _, hsupR⟩ := finrank_sup_range_lift_ext hG hS (θ := r) (θ' := s)
    rfl hrs_mul (by linarith)
  have hfin_r_le : (C.card - 1) + Module.finrank ℝ Kr ≤ G.eigenvalueMultiplicity r := by
    have hsum_le : Module.finrank ℝ ↥(LinearMap.range (liftEigVec hG hS rfl hrs_mul) ⊔
        LinearMap.range (extEigVec hS r)) ≤ Module.finrank ℝ (G.eigenspace r) :=
      Submodule.finrank_le _
    dsimp only [Kr]
    rw [hsupR, hfin_perp, G.finrank_eigenspace_eq_eigenvalueMultiplicity r] at hsum_le
    exact hsum_le
  let liftS := liftEigVec hG hS (θ := s) (θ' := r) (add_comm s r) (mul_comm s r ▸ hrs_mul)
  let extS := extEigVec hS s
  obtain ⟨_, _, _, hsupS⟩ := finrank_sup_range_lift_ext hG hS (θ := s) (θ' := r)
    (add_comm s r) (mul_comm s r ▸ hrs_mul) hr_pos.ne'
  have hHoff_mem := hC.centeredIndicator_mem_adjEuclideanEigenspace.2
  rw [hG.adjEigenvalues_last] at hHoff_mem
  let hVec : G.eigenspace s :=
    ⟨fun x ↦ (if x ∈ C then (1 : ℝ) else 0) - (C.card : ℝ) / Fintype.card V, by
      rw [G.mem_eigenspace_iff]
      exact (G.mem_adjEuclideanEigenspace_iff s _).mp hHoff_mem⟩
  have hhVec_ne : hVec ≠ 0 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    intro h0
    have hval := congrFun (congrArg Subtype.val h0) a
    simp only [hVec, ha, ↓reduceIte, hG.isSRGWith.card] at hval
    change 1 - (C.card : ℝ) / (v : ℝ) = 0 at hval
    have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
    have hlt_one : (C.card : ℝ) / (v : ℝ) < 1 := (div_lt_one hv_pos).mpr (Nat.cast_lt.mpr hc_lt_v)
    linarith
  let spanH : Submodule ℝ (G.eigenspace s) := Submodule.span ℝ {hVec}
  let supLS : Submodule ℝ (G.eigenspace s) := LinearMap.range liftS ⊔ LinearMap.range extS
  have hdisj_h_sup : Disjoint spanH supLS := by
    rw [Submodule.disjoint_def]
    rintro y hy1 hy2
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hy1
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨z, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hy2
    have hsum_val : ∀ a : ↥(C : Set V), α * (1 - (C.card : ℝ) / (v : ℝ)) = r * u.1 a := fun a ↦ by
      have ha := congrFun (congrArg Subtype.val hsum) a.1
      simp only [hVec, hG.isSRGWith.card, liftS, liftEigVec, extS, extEigVec] at ha
      have ha' : (if a.1 ∈ C then (1 : ℝ) else 0) = 1 := by simp [Finset.mem_coe.mp a.2]
      symm; simpa [joinVec_apply_mem, ha'] using ha
    have hsum_C := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) ↦ hsum_val a
    have hu_sum : ∑ a : ↥(C : Set V), u.1 a = 0 := LinearMap.mem_ker.mp u.2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hu_sum,
      mul_zero] at hsum_C
    have hcardC : (Fintype.card ↥(C : Set V) : ℝ) = (C.card : ℝ) := by
      congr 1; exact Fintype.card_coe C
    rw [hcardC] at hsum_C
    have hc_ne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1sub : 1 - (C.card : ℝ) / (v : ℝ) ≠ 0 :=
      sub_ne_zero.mpr ((div_lt_one (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < v)).mpr
        (Nat.cast_lt.mpr hc_lt_v)).ne'
    have hα0 : α = 0 := (mul_eq_zero.mp hsum_C).elim (absurd · hc_ne)
      fun h ↦ (mul_eq_zero.mp h).resolve_right h1sub
    simp [hα0]
  have hfin_s_le : C.card + Module.finrank ℝ Ks ≤ G.eigenvalueMultiplicity s := by
    have hsum_le : Module.finrank ℝ ↥(spanH ⊔ supLS) ≤ Module.finrank ℝ (G.eigenspace s) :=
      Submodule.finrank_le _
    have hsup1 := Submodule.finrank_sup_add_finrank_inf_eq spanH supLS
    have hsupLS : Module.finrank ℝ supLS = C.card - 1 + Module.finrank ℝ Ks := by
      dsimp only [supLS, Ks]; rw [hsupS, hfin_perp]
    rw [hdisj_h_sup.eq_bot, finrank_bot, add_zero, finrank_span_singleton hhVec_ne, hsupLS] at hsup1
    rw [hsup1, G.finrank_eigenspace_eq_eigenvalueMultiplicity s] at hsum_le
    omega
  exact ⟨hfin_r_le, hfin_s_le⟩

private lemma mem_eigenspace_compl_of_exists_basis {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}
    (hG : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C) :
    C.card ≤ G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) ∧
      (G.induce (Cᶜ : Set V)).spectrumMultiset =
        {(k : ℝ) + srgEigNeg k ℓ μ} +
          Multiset.replicate (G.eigenvalueMultiplicity (srgEigPos k ℓ μ) - C.card + 1)
            (srgEigPos k ℓ μ) +
          Multiset.replicate (C.card - 1) (srgEigPos k ℓ μ + srgEigNeg k ℓ μ) +
          Multiset.replicate (G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) - C.card)
            (srgEigNeg k ℓ μ) := by
  let VC := ↥(C : Set V)
  let VD := ↥(Cᶜ : Set V)
  let Δ := G.induce (Cᶜ : Set V)
  let N := crossAdjMatrix G C
  let r : ℝ := srgEigPos k ℓ μ
  let s : ℝ := srgEigNeg k ℓ μ
  let f : ℕ := G.eigenvalueMultiplicity r
  let g : ℕ := G.eigenvalueMultiplicity s
  let c : ℕ := C.card
  have hS : G.IsIndepSet (C : Set V) := ((isHoffmanCoclique_iff G C).mp hC).1
  have hc2 : 2 ≤ c := two_le_card_of_isHoffmanCoclique hG hC
  have hc_lt_f : c < f := card_lt_eigenvalueMultiplicity_pos_of_isHoffmanCoclique hG hC
  obtain ⟨sNat, _, hs_eq⟩ := exists_nat_srgEigNeg_of_isHoffmanCoclique hG hC
  have hsNat_lt : sNat < k := nat_srgEigNeg_lt_k_of_isHoffmanCoclique hG hC hs_eq
  have hΔ_reg : Δ.IsRegularOfDegree (k - sNat) :=
    induce_compl_isRegularOfDegree_of_isHoffmanCoclique hG hC hs_eq
  have hΔ_deg_eq : ((k - sNat : ℕ) : ℝ) = (k : ℝ) + s := by
    rw [Nat.cast_sub hsNat_lt.le]; linarith [hs_eq]
  have hrs_lt : s < r := hG.isSRGWith.srgEigNeg_lt_srgEigPos hG.μ_pos hG.k_add_one_lt_v
  have hrs_ne : r - s ≠ 0 := sub_ne_zero.mpr hrs_lt.ne'
  let onesC : VC → ℝ := fun _ ↦ 1
  let onesD : VD → ℝ := fun _ ↦ 1
  have hN_ones : N *ᵥ onesD = (k : ℝ) • onesC :=
    crossAdjMatrix_mulVec_one hG.isSRGWith.regular hS
  have hB_ones : Δ.adjMatrix ℝ *ᵥ onesD = ((k : ℝ) + s) • onesD := by
    ext b
    simpa [onesD, hΔ_deg_eq] using
      Δ.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hΔ_reg (v := b)
  have hcardVD : Fintype.card VD = v - c := by rw [card_compl_set_eq, hG.isSRGWith.card]
  have hfin_onesCPerp : Module.finrank ℝ (onesCPerpSub C) = c - 1 := finrank_onesCPerpSub (by omega)
  let S₀ : Submodule ℝ (VD → ℝ) := Submodule.span ℝ {onesD}
  let S₁ : Submodule ℝ (VD → ℝ) := (onesCPerpSub C).map Nᵀ.mulVecLin
  let Kr : Submodule ℝ (VD → ℝ) := kerCrossAdj G C ⊓ Δ.eigenspace r
  let Ks : Submodule ℝ (VD → ℝ) := kerCrossAdj G C ⊓ Δ.eigenspace s
  have honesD_ne : onesD ≠ 0 := by
    obtain ⟨x, hx⟩ := hC.nonempty_compl
    exact fun h0 ↦ one_ne_zero (congrFun h0 ⟨x, Finset.mem_coe.not.mpr (Finset.mem_compl.mp hx)⟩)
  have hfin_S₀ : Module.finrank ℝ S₀ = 1 := finrank_span_singleton honesD_ne
  have hNT_inj := injective_transpose_crossAdjMatrix hG hC
  have hfin_S₁ : Module.finrank ℝ S₁ = c - 1 := by
    have hrange : S₁ = LinearMap.range (Nᵀ.mulVecLin.comp (onesCPerpSub C).subtype) := by
      ext y; simp [S₁]
    rw [hrange, LinearMap.finrank_range_of_inj (fun x y h ↦ Subtype.ext (hNT_inj h)),
      hfin_onesCPerp]
  obtain ⟨h2c_le_v, hfin_Kr_Ks⟩ := kerCrossAdj_decomp_and_finrank hG hC
  obtain ⟨hfin_r_le, hfin_s_le⟩ := finrank_ker_eigenspace_bounds hG hC
  have hkr_ks_eq : Module.finrank ℝ Kr + Module.finrank ℝ Ks = v - 2 * c := hfin_Kr_Ks
  have hkr_le : (c - 1) + Module.finrank ℝ Kr ≤ f := hfin_r_le
  have hks_le : c + Module.finrank ℝ Ks ≤ g := hfin_s_le
  have hfg_eq : 1 + f + g = v := hG.isSRGWith.sum_eigenvalueMultiplicity hG.μ_pos hG.k_add_one_lt_v
  have hKr_eq : Module.finrank ℝ Kr = f - c + 1 := by omega
  have hKs_eq : Module.finrank ℝ Ks = g - c := by omega
  have hc_le_g : c ≤ g := by omega
  have horth_S₀_S₁ : ∀ y₀ ∈ S₀, ∀ y₁ ∈ S₁, y₀ ⬝ᵥ y₁ = 0 := by
    rintro y₀ hy₀ y₁ hy₁
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hy₀
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy₁
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
    change α * (((crossAdjMatrix G C)ᵀ *ᵥ u) ⬝ᵥ onesD) = 0
    rw [dotProduct_crossAdjMatrix_transpose, hN_ones, dotProduct_smul, smul_eq_mul]
    have hu0 : ∑ a : VC, u a = 0 := LinearMap.mem_ker.mp hu
    have hsum_u : onesC ⬝ᵥ u = 0 := by simpa [onesC, dotProduct] using hu0
    rw [dotProduct_comm, hsum_u, mul_zero, mul_zero]
  have horth_S₀_kerN : ∀ y₀ ∈ S₀, ∀ z ∈ kerCrossAdj G C, y₀ ⬝ᵥ z = 0 := by
    rintro y₀ hy₀ z hz
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hy₀
    have h1z : onesD ⬝ᵥ z = 0 := by
      simpa [onesD, dotProduct] using sum_eq_zero_of_mem_ker_crossAdjMatrix hG hC
        (LinearMap.mem_ker.mp hz)
    rw [smul_dotProduct, smul_eq_mul, h1z, mul_zero]
  have horth_S₁_kerN : ∀ y₁ ∈ S₁, ∀ z ∈ kerCrossAdj G C, y₁ ⬝ᵥ z = 0 := by
    rintro y₁ hy₁ z hz
    obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hy₁
    have hNz : crossAdjMatrix G C *ᵥ z = 0 := LinearMap.mem_ker.mp hz
    change ((crossAdjMatrix G C)ᵀ *ᵥ u) ⬝ᵥ z = 0
    rw [dotProduct_crossAdjMatrix_transpose, hNz, dotProduct_zero]
  have horth_Kr_Ks : ∀ z₁ ∈ Kr, ∀ z₂ ∈ Ks, z₁ ⬝ᵥ z₂ = 0 := by
    intro z₁ hz₁ z₂ hz₂; have hcomm := dotProduct_adjMatrix_comm Δ z₁ z₂
    rw [(Δ.mem_eigenspace_iff r z₁).mp hz₁.2, (Δ.mem_eigenspace_iff s z₂).mp hz₂.2,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hcomm
    exact (mul_eq_zero.mp (by linarith : (r - s) * (z₁ ⬝ᵥ z₂) = 0)).resolve_left hrs_ne
  let b₀ := Module.finBasisOfFinrankEq ℝ S₀ hfin_S₀
  let b₁ := Module.finBasisOfFinrankEq ℝ S₁ hfin_S₁
  let b₂ := Module.finBasisOfFinrankEq ℝ Kr hKr_eq
  let b₃ := Module.finBasisOfFinrankEq ℝ Ks hKs_eq
  let ι := Fin 1 ⊕ Fin (c - 1) ⊕ Fin (f - c + 1) ⊕ Fin (g - c)
  let vec : ι → (VD → ℝ) := fun
    | .inl i => (b₀ i).1 | .inr (.inl i) => (b₁ i).1
    | .inr (.inr (.inl i)) => (b₂ i).1 | .inr (.inr (.inr i)) => (b₃ i).1
  let eig : ι → ℝ := fun
    | .inl _ => (k : ℝ) + s | .inr (.inl _) => r + s
    | .inr (.inr (.inl _)) => r | .inr (.inr (.inr _)) => s
  have hvec_eig : ∀ i : ι, Δ.adjMatrix ℝ *ᵥ vec i = eig i • vec i := by
    rintro (i | i | i | i)
    · obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (b₀ i).2
      change Δ.adjMatrix ℝ *ᵥ (b₀ i).1 = ((k : ℝ) + s) • (b₀ i).1
      rw [← hα, Matrix.mulVec_smul, hB_ones, smul_comm]
    · obtain ⟨u, hu, hu_eq⟩ := Submodule.mem_map.mp (b₁ i).2
      change Δ.adjMatrix ℝ *ᵥ (b₁ i).1 = (r + s) • (b₁ i).1
      rw [← hu_eq]; exact (mulVec_transpose_mem_onesCPerpSub hG hS hu).2
    · exact (Δ.mem_eigenspace_iff r (b₂ i).1).mp (b₂ i).2.2
    · exact (Δ.mem_eigenspace_iff s (b₃ i).1).mp (b₃ i).2.2
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]; intro α hsum
    let w₀ : VD → ℝ := ∑ i : Fin 1, α (.inl i) • (b₀ i).1
    let w₁ : VD → ℝ := ∑ i : Fin (c - 1), α (.inr (.inl i)) • (b₁ i).1
    let w₂ : VD → ℝ := ∑ i : Fin (f - c + 1), α (.inr (.inr (.inl i))) • (b₂ i).1
    let w₃ : VD → ℝ := ∑ i : Fin (g - c), α (.inr (.inr (.inr i))) • (b₃ i).1
    have hw₀_mem : w₀ ∈ S₀ := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₀ i).2
    have hw₁_mem : w₁ ∈ S₁ := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₁ i).2
    have hw₂_mem : w₂ ∈ Kr := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₂ i).2
    have hw₃_mem : w₃ ∈ Ks := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₃ i).2
    have hw_sum : w₀ + w₁ + w₂ + w₃ = 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
      simpa only [vec, add_assoc, w₀, w₁, w₂, w₃] using hsum
    have hw₀ : w₀ = 0 := dotProduct_self_eq_zero.mp <| by
      have h0 : w₀ ⬝ᵥ (w₀ + w₁ + w₂ + w₃) = 0 := by rw [hw_sum, dotProduct_zero]
      rwa [dotProduct_add, dotProduct_add, dotProduct_add, horth_S₀_S₁ w₀ hw₀_mem w₁ hw₁_mem,
        horth_S₀_kerN w₀ hw₀_mem w₂ hw₂_mem.1, horth_S₀_kerN w₀ hw₀_mem w₃ hw₃_mem.1,
        add_zero, add_zero, add_zero] at h0
    have hw₁ : w₁ = 0 := dotProduct_self_eq_zero.mp <| by
      have h1 : w₁ ⬝ᵥ (w₀ + w₁ + w₂ + w₃) = 0 := by rw [hw_sum, dotProduct_zero]
      rwa [dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_comm w₁ w₀,
        horth_S₀_S₁ w₀ hw₀_mem w₁ hw₁_mem, horth_S₁_kerN w₁ hw₁_mem w₂ hw₂_mem.1,
        horth_S₁_kerN w₁ hw₁_mem w₃ hw₃_mem.1, zero_add, add_zero, add_zero] at h1
    have hw₂ : w₂ = 0 := dotProduct_self_eq_zero.mp <| by
      have h2 : w₂ ⬝ᵥ (w₀ + w₁ + w₂ + w₃) = 0 := by rw [hw_sum, dotProduct_zero]
      rwa [dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_comm w₂ w₀,
        horth_S₀_kerN w₀ hw₀_mem w₂ hw₂_mem.1, dotProduct_comm w₂ w₁,
        horth_S₁_kerN w₁ hw₁_mem w₂ hw₂_mem.1, horth_Kr_Ks w₂ hw₂_mem w₃ hw₃_mem,
        zero_add, zero_add, add_zero] at h2
    have hw₃ : w₃ = 0 := by rwa [hw₀, hw₁, hw₂, zero_add, zero_add, zero_add] at hw_sum
    rintro (i | i | i | i)
    · exact (Fintype.linearIndependent_iff.mp b₀.linearIndependent) (fun j ↦ α (.inl j))
        (Subtype.ext (by simpa [w₀] using hw₀)) i
    · exact (Fintype.linearIndependent_iff.mp b₁.linearIndependent) (fun j ↦ α (.inr (.inl j)))
        (Subtype.ext (by simpa [w₁] using hw₁)) i
    · exact (Fintype.linearIndependent_iff.mp b₂.linearIndependent)
        (fun j ↦ α (.inr (.inr (.inl j)))) (Subtype.ext (by simpa [w₂] using hw₂)) i
    · exact (Fintype.linearIndependent_iff.mp b₃.linearIndependent)
        (fun j ↦ α (.inr (.inr (.inr j)))) (Subtype.ext (by simpa [w₃] using hw₃)) i
  have hcard_eq : Fintype.card ι = Module.finrank ℝ (VD → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, hcardVD]
    simp only [ι, Fintype.card_sum, Fintype.card_fin]; omega
  let b := basisOfLinearIndependentOfCardEqFinrank' vec hli hcard_eq
  have hmat : LinearMap.toMatrix b b (Δ.adjMatrix ℝ).mulVecLin = Matrix.diagonal eig := by
    ext i j; rw [LinearMap.toMatrix_apply]
    have hTj : (Δ.adjMatrix ℝ).mulVecLin (b j) = eig j • b j := by
      simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank', Matrix.mulVecLin_apply]
      exact hvec_eig j
    rw [hTj, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hchar : (Δ.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((k : ℝ) + s)) *
        (Polynomial.X - Polynomial.C (r + s)) ^ (c - 1) *
        (Polynomial.X - Polynomial.C r) ^ (f - c + 1) *
        (Polynomial.X - Polynomial.C s) ^ (g - c) := by
    rw [← Matrix.charpoly_mulVecLin, ← LinearMap.charpoly_toMatrix (b := b), hmat,
      Matrix.charpoly_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_sum_type]
    simp only [eig, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]; ring
  have hroots : Δ.spectrumMultiset =
      {(k : ℝ) + s} + Multiset.replicate (f - c + 1) r + Multiset.replicate (c - 1) (r + s) +
        Multiset.replicate (g - c) s := by
    rw [spectrumMultiset_def, hchar]
    have hne : ∀ (a : ℝ) (n : ℕ), (Polynomial.X - Polynomial.C a) ^ n ≠ 0 := fun _ _ ↦
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    have hne1 : Polynomial.X - Polynomial.C ((k : ℝ) + s) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 (hne _ _)) (hne _ _))
        (hne _ _)),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 (hne _ _)) (hne _ _)),
      Polynomial.roots_mul (mul_ne_zero hne1 (hne _ _)), Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
    simp only [Multiset.nsmul_singleton]; ac_rfl
  exact ⟨hc_le_g, hroots⟩

/-- For a primitive strongly regular graph with a Hoffman coclique `C`, the cardinality of `C` is
at most the multiplicity of the smaller non-principal eigenvalue `srgEigNeg k ℓ μ`. -/
theorem card_le_eigenvalueMultiplicity_neg_of_isHoffmanCoclique {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}
    (hG : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C) :
    C.card ≤ G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) :=
  (mem_eigenspace_compl_of_exists_basis hG hC).1

/-- **Haemers–Higman / van Dam spectrum of the coclique complement**: for a primitive strongly
regular graph `G` with parameters `(v, k, ℓ, μ)`, eigenvalues `k > r > s` of multiplicities
`1, f, g`, and a Hoffman coclique `C` of size `c`, the spectrum multiset of `G.induce (Cᶜ : Set V)`
is `{(k : ℝ) + s} + replicate (f - c + 1) r + replicate (c - 1) (r + s) + replicate (g - c) s`.
-/
theorem induce_compl_spectrumMultiset_of_isHoffmanCoclique {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}
    (hG : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C) :
    (G.induce (Cᶜ : Set V)).spectrumMultiset =
      {(k : ℝ) + srgEigNeg k ℓ μ} +
        Multiset.replicate
          (G.eigenvalueMultiplicity (srgEigPos k ℓ μ) - C.card + 1) (srgEigPos k ℓ μ) +
        Multiset.replicate (C.card - 1) (srgEigPos k ℓ μ + srgEigNeg k ℓ μ) +
        Multiset.replicate
          (G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) - C.card) (srgEigNeg k ℓ μ) :=
  (mem_eigenspace_compl_of_exists_basis hG hC).2

end ComplementSpectrum

/-! ### 2. Connectedness and Four Distinct Eigenvalues of the Coclique Complement -/

section ConnectednessAndFourEigs

/-- Whenever `(v, k, ℓ, μ) ≠ (10, 3, 0, 1)` in a primitive strongly regular graph containing a
Hoffman coclique, the induced regularity `k + s` strictly exceeds `r = srgEigPos k ℓ μ`. -/
theorem srgEigPos_lt_add_srgEigNeg_of_ne {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ)
    {C : Finset V} (hC : IsHoffmanCoclique G C) (hne : (v, k, ℓ, μ) ≠ (10, 3, 0, 1)) :
    srgEigPos k ℓ μ < (k : ℝ) + srgEigNeg k ℓ μ := by
  obtain ⟨sNat, hs2, hs⟩ := exists_nat_srgEigNeg_of_isHoffmanCoclique hG hC
  obtain ⟨rNat, hr1, hr⟩ := exists_nat_srgEigPos_of_isHoffmanCoclique hG hC
  have hΔ := (hG.isSRGWith.srgDiscriminant_pos hG.μ_pos hG.k_add_one_lt_v).le
  have hsum := srgEigPos_add_srgEigNeg k ℓ μ
  have hmul := srgEigPos_mul_srgEigNeg hΔ
  have hpar := hG.isSRGWith.param_eq_real hG.μ_pos hG.k_add_one_lt_v
  rw [hr, hs] at hsum hmul ⊢
  have hk_eq : k = rNat * sNat + μ := by
    exact_mod_cast (by linarith : (k : ℝ) = (rNat : ℝ) * (sNat : ℝ) + (μ : ℝ))
  have hℓ_eq : rNat + μ = sNat + ℓ := by
    exact_mod_cast (by linarith : (rNat : ℝ) + (μ : ℝ) = (sNat : ℝ) + (ℓ : ℝ))
  have hμ_pos := hG.μ_pos
  have hle : rNat + sNat ≤ k := by nlinarith
  refine lt_of_le_of_ne (by
    have hle_real : (rNat : ℝ) + (sNat : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    linarith) fun heq ↦ hne ?_
  have hrs_eq : rNat + sNat = k := by
    exact_mod_cast (by linarith : (rNat : ℝ) + (sNat : ℝ) = (k : ℝ))
  have hr1' : rNat = 1 := by nlinarith
  have hμ1' : μ = 1 := by nlinarith
  have hℓ0 : ℓ = 0 := by omega
  have hs2' : sNat = 2 := by omega
  have hk3 : k = 3 := by omega
  have hv10 : v = 10 := by
    rw [hk3, hℓ0, hμ1'] at hpar; norm_num at hpar
    exact_mod_cast (by linarith : (v : ℝ) = 10)
  subst hv10 hk3 hℓ0 hμ1'; rfl

private lemma srgEig_three_zero_one :
    srgEigPos 3 0 1 = 1 ∧ srgEigNeg 3 0 1 = -2 := by
  have hdisc : srgDiscriminant 3 0 1 = 9 := by rw [srgDiscriminant_def]; norm_num
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨by rw [srgEigPos_def, hdisc, hsqrt9]; norm_num,
    by rw [srgEigNeg_def, hdisc, hsqrt9]; norm_num⟩

private lemma petersen_card_and_mult_eq_four {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsPrimitiveSRG G 10 3 0 1)
    {C : Finset V} (hC : IsHoffmanCoclique G C) :
    C.card = 4 ∧ G.eigenvalueMultiplicity (srgEigNeg 3 0 1) = 4 := by
  obtain ⟨hr_val, hs_val⟩ := srgEig_three_zero_one
  have hc_val : C.card = 4 := by
    have h := ((isHoffmanCoclique_iff_isPrimitiveSRG hG C).mp hC).2
    rw [hs_val] at h; norm_num at h; exact_mod_cast h
  have hg_val : G.eigenvalueMultiplicity (srgEigNeg 3 0 1) = 4 := by
    have h := hG.isSRGWith.eigenvalueMultiplicity_srgEigNeg_eq_div hG.μ_pos hG.k_add_one_lt_v
    rw [hr_val, hs_val] at h
    have h4 : (G.eigenvalueMultiplicity (-2) : ℝ) = 4 := by
      have hnum : (((10 : ℕ) : ℝ) - 1) * 1 + (3 : ℕ) = 12 := by norm_num
      linarith
    rw [← hs_val] at h4
    exact Nat.cast_injective (R := ℝ) (by simpa using h4)
  exact ⟨hc_val, hg_val⟩

/-- If `C.card < G.eigenvalueMultiplicity (srgEigNeg k ℓ μ)` for a Hoffman coclique `C` in a
primitive strongly regular graph, then `srgEigPos k ℓ μ < (k : ℝ) + srgEigNeg k ℓ μ`. -/
theorem srgEigPos_lt_add_srgEigNeg_of_lt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ)
    {C : Finset V} (hC : IsHoffmanCoclique G C)
    (hlt : C.card < G.eigenvalueMultiplicity (srgEigNeg k ℓ μ)) :
    srgEigPos k ℓ μ < (k : ℝ) + srgEigNeg k ℓ μ := by
  refine srgEigPos_lt_add_srgEigNeg_of_ne hG hC fun hparam ↦ ?_
  rcases hparam with ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hc_val, hg_val⟩ := petersen_card_and_mult_eq_four hG hC
  omega

private lemma indicator_mem_eigenspace_of_closed {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {d : ℕ} (hreg : H.IsRegularOfDegree d) (S : Set W)
    [DecidablePred (· ∈ S)] (hclosed : ∀ a b, H.Adj a b → (a ∈ S ↔ b ∈ S)) :
    (fun w ↦ if w ∈ S then (1 : ℝ) else 0) ∈ H.eigenspace (d : ℝ) := by
  rw [H.mem_eigenspace_iff_sum_neighborFinset]
  intro a
  by_cases ha : a ∈ S
  · have hcongr : ∀ b ∈ H.neighborFinset a, (if b ∈ S then (1 : ℝ) else 0) = 1 := fun b hb ↦ by
      simp [(hclosed a b ((H.mem_neighborFinset a b).mp hb)).mp ha]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, H.card_neighborFinset_eq_degree,
      hreg a, nsmul_eq_mul, mul_one]
    simp [ha]
  · have hcongr : ∀ b ∈ H.neighborFinset a, (if b ∈ S then (1 : ℝ) else 0) = 0 := fun b hb ↦ by
      simp [mt (hclosed a b ((H.mem_neighborFinset a b).mp hb)).mpr ha]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const_zero]
    simp [ha]

private lemma connected_of_isRegularOfDegree_of_eigenvalueMultiplicity_eq_one
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {d : ℕ} (hreg : H.IsRegularOfDegree d)
    (hm : H.eigenvalueMultiplicity (d : ℝ) = 1) :
    H.Connected := by
  classical
  by_contra hnc
  obtain ⟨w₀⟩ := ‹Nonempty W›
  let U : Set W := {w | H.Reachable w₀ w}
  have hw₀ : w₀ ∈ U := Reachable.refl w₀
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : W, w₁ ∉ U := by
    by_contra hall; push Not at hall
    exact hnc ⟨fun a b ↦ (hall a).symm.trans (hall b)⟩
  have hU_closed : ∀ a b, H.Adj a b → (a ∈ U ↔ b ∈ U) := fun a b hab ↦
    ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.symm.reachable⟩
  let χ₁ : W → ℝ := fun w ↦ if w ∈ U then 1 else 0
  let χ₂ : W → ℝ := fun w ↦ if w ∈ Uᶜ then 1 else 0
  have hχ₁ := indicator_mem_eigenspace_of_closed hreg U hU_closed
  have hχ₂ := indicator_mem_eigenspace_of_closed hreg Uᶜ fun a b hab ↦
    not_congr (hU_closed a b hab)
  let f : Fin 2 → H.eigenspace (d : ℝ) := ![⟨χ₁, hχ₁⟩, ⟨χ₂, hχ₂⟩]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum
    have h0 := congrFun (congrArg Subtype.val hsum) w₀
    have h1 := congrFun (congrArg Subtype.val hsum) w₁
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, f, χ₁, χ₂, hw₀,
      hw₁, Set.mem_compl_iff, not_true_eq_false, not_false_eq_true, ↓reduceIte, mul_one,
      mul_zero, add_zero, zero_add] at h0 h1
    intro i; fin_cases i <;> assumption
  have h2_le := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, H.finrank_eigenspace_eq_eigenvalueMultiplicity, hm] at h2_le
  omega

/-- Whenever `(v, k, ℓ, μ) ≠ (10, 3, 0, 1)`, the coclique complement `G.induce (Cᶜ : Set V)` is
connected. -/
theorem induce_compl_connected_of_ne {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ)
    {C : Finset V} (hC : IsHoffmanCoclique G C) (hne : (v, k, ℓ, μ) ≠ (10, 3, 0, 1)) :
    (G.induce (Cᶜ : Set V)).Connected := by
  obtain ⟨sNat, _, hs⟩ := exists_nat_srgEigNeg_of_isHoffmanCoclique hG hC
  have hsNat_lt : sNat < k := nat_srgEigNeg_lt_k_of_isHoffmanCoclique hG hC hs
  have hreg := induce_compl_isRegularOfDegree_of_isHoffmanCoclique hG hC hs
  have hspec := induce_compl_spectrumMultiset_of_isHoffmanCoclique hG hC
  have hr_lt := srgEigPos_lt_add_srgEigNeg_of_ne hG hC hne
  have hne_compl : Nonempty ↥(Cᶜ : Set V) :=
    let ⟨x, hx⟩ := hC.nonempty_compl; ⟨⟨x, Finset.mem_coe.not.mpr (Finset.mem_compl.mp hx)⟩⟩
  have hdeg_real : ((k - sNat : ℕ) : ℝ) = (k : ℝ) + srgEigNeg k ℓ μ := by
    rw [Nat.cast_sub hsNat_lt.le]; linarith [hs]
  have hmult : (G.induce (Cᶜ : Set V)).eigenvalueMultiplicity ((k - sNat : ℕ) : ℝ) = 1 := by
    rw [eigenvalueMultiplicity_def, hspec, hdeg_real]
    simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate]
    have h1 : srgEigPos k ℓ μ ≠ (k : ℝ) + srgEigNeg k ℓ μ := hr_lt.ne
    have h2 : (ℓ : ℝ) - (μ : ℝ) ≠ (k : ℝ) + srgEigNeg k ℓ μ := by
      rw [← srgEigPos_add_srgEigNeg k ℓ μ]; linarith [hG.hasThreeEigenvalues.lt_right]
    simp [h1, h2, hG.k_pos.ne']
  exact connected_of_isRegularOfDegree_of_eigenvalueMultiplicity_eq_one hreg hmult

/-- Whenever `C.card < G.eigenvalueMultiplicity (srgEigNeg k ℓ μ)`, the coclique complement
`G.induce (Cᶜ : Set V)` is connected. -/
theorem induce_compl_connected_of_lt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ)
    {C : Finset V} (hC : IsHoffmanCoclique G C)
    (hlt : C.card < G.eigenvalueMultiplicity (srgEigNeg k ℓ μ)) :
    (G.induce (Cᶜ : Set V)).Connected := by
  refine induce_compl_connected_of_ne hG hC fun hparam ↦ ?_
  have hr_lt := srgEigPos_lt_add_srgEigNeg_of_lt hG hC hlt
  rcases hparam with ⟨rfl, rfl, rfl, rfl⟩
  rw [srgEig_three_zero_one.1, srgEig_three_zero_one.2] at hr_lt; norm_num at hr_lt

/-- Whenever `C.card < G.eigenvalueMultiplicity (srgEigNeg k ℓ μ)`, the coclique complement
`G.induce (Cᶜ : Set V)` has precisely four distinct adjacency eigenvalues
`k + s > r > r + s > s`. -/
theorem induce_compl_four_eigs_of_lt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ)
    {C : Finset V} (hC : IsHoffmanCoclique G C)
    (hlt : C.card < G.eigenvalueMultiplicity (srgEigNeg k ℓ μ)) :
    (G.induce (Cᶜ : Set V)).spectrumMultiset.toFinset =
        {(k : ℝ) + srgEigNeg k ℓ μ, srgEigPos k ℓ μ,
          srgEigPos k ℓ μ + srgEigNeg k ℓ μ, srgEigNeg k ℓ μ} ∧
      (G.induce (Cᶜ : Set V)).spectrumMultiset.toFinset.card = 4 := by
  have hspec := induce_compl_spectrumMultiset_of_isHoffmanCoclique hG hC
  have hc2 := two_le_card_of_isHoffmanCoclique hG hC
  have hr_lt := srgEigPos_lt_add_srgEigNeg_of_lt hG hC hlt
  have hr_pos := hG.srgEigPos_pos; have hs_lt := hG.srgEigNeg_lt_neg_one
  have hsum := srgEigPos_add_srgEigNeg k ℓ μ
  have hfin : (G.induce (Cᶜ : Set V)).spectrumMultiset.toFinset =
      {(k : ℝ) + srgEigNeg k ℓ μ, srgEigPos k ℓ μ,
        srgEigPos k ℓ μ + srgEigNeg k ℓ μ, srgEigNeg k ℓ μ} := by
    rw [hspec]; ext θ
    simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_singleton,
      Multiset.mem_replicate, Finset.mem_insert, Finset.mem_singleton]
    have hmc : C.card - 1 ≠ 0 := by omega
    have hmg : G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) - C.card ≠ 0 := by omega
    simp [hmc, hmg, or_assoc]
  refine ⟨hfin, ?_⟩
  rw [hfin]
  have hne1 : (k : ℝ) + srgEigNeg k ℓ μ ∉
      ({srgEigPos k ℓ μ, srgEigPos k ℓ μ + srgEigNeg k ℓ μ, srgEigNeg k ℓ μ} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith [hsum], by linarith⟩
  have hne2 : srgEigPos k ℓ μ ∉
      ({srgEigPos k ℓ μ + srgEigNeg k ℓ μ, srgEigNeg k ℓ μ} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith [hsum], by linarith⟩
  have hne3 : srgEigPos k ℓ μ + srgEigNeg k ℓ μ ∉ ({srgEigNeg k ℓ μ} : Finset ℝ) := by
    simp only [Finset.mem_singleton]; linarith [hsum]
  rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
    Finset.card_insert_of_notMem hne3, Finset.card_singleton]

end ConnectednessAndFourEigs

/-! ### 3. Spectral and Connectedness Witnesses on `K_3 □ K_3` and `KG(5, 2)` -/

section SpectralWitnesses

private theorem induce_compl_top_fin_three_boxProd_witness :
    let G : SimpleGraph (Fin 3 × Fin 3) := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))
    let C : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
    C.card = 3 ∧ G.eigenvalueMultiplicity (srgEigNeg 4 1 2) = 4 ∧
      (G.induce (Cᶜ : Set (Fin 3 × Fin 3))).Connected ∧
      (G.induce (Cᶜ : Set (Fin 3 × Fin 3))).spectrumMultiset.toFinset = {2, 1, -1, -2} ∧
      (G.induce (Cᶜ : Set (Fin 3 × Fin 3))).spectrumMultiset.toFinset.card = 4 := by
  intro G C
  have hP := isPrimitiveSRG_top_fin_three_boxProd
  have hC := isHoffmanCoclique_top_fin_three_boxProd
  have hdisc : srgDiscriminant 4 1 2 = 9 := by rw [srgDiscriminant_def]; norm_num
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr_val : srgEigPos 4 1 2 = 1 := by rw [srgEigPos_def, hdisc, hsqrt9]; norm_num
  have hs_val : srgEigNeg 4 1 2 = -2 := by rw [srgEigNeg_def, hdisc, hsqrt9]; norm_num
  have hg_val : G.eigenvalueMultiplicity (srgEigNeg 4 1 2) = 4 := by
    have h := hP.isSRGWith.eigenvalueMultiplicity_srgEigNeg_eq_div hP.μ_pos hP.k_add_one_lt_v
    rw [hr_val, hs_val] at h
    have hrhs : (((9 : ℕ) : ℝ) - 1) * 1 + (4 : ℕ) = 12 := by norm_num
    have hden : (1 : ℝ) - (-2 : ℝ) = 3 := by norm_num
    have h4 : (G.eigenvalueMultiplicity (-2) : ℝ) = 4 := by linarith
    rw [← hs_val] at h4; exact Nat.cast_injective (R := ℝ) (by simpa using h4)
  have hlt : C.card < G.eigenvalueMultiplicity (srgEigNeg 4 1 2) := by
    rw [hg_val, show C.card = 3 by decide]; omega
  obtain ⟨hfin, hcard⟩ := induce_compl_four_eigs_of_lt hP hC hlt
  rw [hr_val, hs_val] at hfin; norm_num at hfin
  exact ⟨by decide, hg_val, induce_compl_connected_of_lt hP hC hlt, hfin, hcard⟩

/-- Sharpness witness on the Petersen graph `kneserGraph (Fin 5) 2`: for the `4`-star Hoffman
coclique `C` (`c = 4 = g`), the induced complement `(kneserGraph (Fin 5) 2).induce (Cᶜ : Set _)`
is disconnected. -/
theorem not_connected_induce_compl_kneserGraph_fin_five_two :
    let G := kneserGraph (Fin 5) 2
    let C : Finset {s : Finset (Fin 5) // s.card = 2} :=
      Finset.univ.filter fun s ↦ (0 : Fin 5) ∈ s.1
    C.card = 4 ∧ G.eigenvalueMultiplicity (srgEigNeg 3 0 1) = 4 ∧
      ¬ (G.induce (Cᶜ : Set {s : Finset (Fin 5) // s.card = 2})).Connected := by
  intro G C
  let _hne : Nonempty {s : Finset (Fin 5) // s.card = 2} := ⟨⟨{0, 1}, by decide⟩⟩
  have hP := isPrimitiveSRG_kneserGraph_fin_five_two
  have hC := isHoffmanCoclique_kneserGraph_fin_five_two
  obtain ⟨hc_val, hg_val⟩ := petersen_card_and_mult_eq_four hP hC
  refine ⟨hc_val, hg_val, fun hconn ↦ ?_⟩
  let u₀ : ↥(Cᶜ : Set {s : Finset (Fin 5) // s.card = 2}) :=
    ⟨⟨{1, 2}, by decide⟩, Finset.mem_coe.not.mpr (by simp [C])⟩
  let u₁ : ↥(Cᶜ : Set {s : Finset (Fin 5) // s.card = 2}) :=
    ⟨⟨{3, 4}, by decide⟩, Finset.mem_coe.not.mpr (by simp [C])⟩
  let w₀ : ↥(Cᶜ : Set {s : Finset (Fin 5) // s.card = 2}) :=
    ⟨⟨{1, 3}, by decide⟩, Finset.mem_coe.not.mpr (by simp [C])⟩
  have hstep : ∀ {a b : ↥(Cᶜ : Set {s : Finset (Fin 5) // s.card = 2})},
      (G.induce (Cᶜ : Set _)).Adj a b → (a = u₀ ∨ a = u₁) → (b = u₀ ∨ b = u₁) := by
    intro a b hadj ha
    rw [induce_adj, kneserGraph_adj_iff_disjoint (by omega)] at hadj
    have hb0 : (0 : Fin 5) ∉ b.1.1 := by simpa [C] using Finset.mem_coe.not.mp b.2
    rcases ha with rfl | rfl
    · refine Or.inr (Subtype.ext <| Subtype.ext <| Finset.eq_of_subset_of_card_le
        (fun x hx ↦ ?_) (by rw [b.1.2]; decide))
      have hx0 : x ≠ 0 := fun h ↦ hb0 (h ▸ hx)
      have hx12 : x ≠ 1 ∧ x ≠ 2 := ⟨fun h ↦ Finset.disjoint_left.mp hadj (by simp [u₀]) (h ▸ hx),
        fun h ↦ Finset.disjoint_left.mp hadj (by simp [u₀]) (h ▸ hx)⟩
      fin_cases x <;> simp_all [u₁]
    · refine Or.inl (Subtype.ext <| Subtype.ext <| Finset.eq_of_subset_of_card_le
        (fun x hx ↦ ?_) (by rw [b.1.2]; decide))
      have hx0 : x ≠ 0 := fun h ↦ hb0 (h ▸ hx)
      have hx34 : x ≠ 3 ∧ x ≠ 4 := ⟨fun h ↦ Finset.disjoint_left.mp hadj (by simp [u₁]) (h ▸ hx),
        fun h ↦ Finset.disjoint_left.mp hadj (by simp [u₁]) (h ▸ hx)⟩
      fin_cases x <;> simp_all [u₀]
  have hwalk : ∀ {a b : ↥(Cᶜ : Set {s : Finset (Fin 5) // s.card = 2})},
      (G.induce (Cᶜ : Set _)).Walk a b → (a = u₀ ∨ a = u₁) → (b = u₀ ∨ b = u₁) := by
    intro a b p hp; induction p with | nil => exact hp | cons hadj _ ih => exact ih (hstep hadj hp)
  obtain ⟨p⟩ := hconn u₀ w₀
  rcases hwalk p (Or.inl rfl) with h | h <;> exact absurd (congrArg (fun z ↦ z.1.1) h) (by decide)
end SpectralWitnesses
end PaperLib.SimpleGraph
