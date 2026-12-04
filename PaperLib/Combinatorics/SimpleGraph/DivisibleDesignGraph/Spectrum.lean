/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DivisibleDesignGraph.Defs
public import PaperLib.Combinatorics.SimpleGraph.DivisibleDesignGraph.HoffmanSpectrum

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import PaperLib.Combinatorics.SimpleGraph.DivisibleDesignGraph.Deza

/-!
# Divisible Design Graph Spectra, Brouwer–Haemers Theorem, and Hoffman Coclique Bounds

This module develops the adjacency eigenvalue spectrum and quotient matrix bounds for divisible
design graphs, Brouwer–Haemers's spectral characterization of strongly regular graphs among regular
graphs with three distinct eigenvalues, the characterization of connected strongly regular proper
divisible design graphs as complete multipartite graphs, the strict multiplicity bound `c < g` for
primitive strongly regular graphs decomposing into a Hoffman coclique and a proper divisible design
graph, and concrete positive and negative spectral examples.

## Main results

- **DDG eigenvalue bounds, spectrum, and quotient matrix**
  (`PaperLib.SimpleGraph.IsDivisibleDesignGraphWith`):
  - `IsDivisibleDesignGraphWith.lam₁_le_K`,
    `IsDivisibleDesignGraphWith.lam₂_mul_card_le_K_sq`,
    `IsDivisibleDesignGraphWith.exists_spectrumMultiset_and_ddgQuotientMatrix_roots`,
    `IsDivisibleDesignGraphWith.exists_spectrumMultiset_eq`,
    `IsDivisibleDesignGraphWith.ddgQuotientMatrix_eq_div_smul_allOnes_of_sq_eq`,
    `IsDivisibleDesignGraphWith.ddgQuotientMatrix_eq_nat_div_smul_allOnes_of_sq_eq`.
- **Brouwer–Haemers theorem (`PaperLib.SimpleGraph`)**:
  - `PaperLib.SimpleGraph.HasThreeEigenvalues.isSRGWith_of_isRegularOfDegree`,
    `PaperLib.SimpleGraph.isSRGWith_iff_exists_hasThreeEigenvalues_of_connected`.
- **Connected SRG proper DDGs and `c < g` (`PaperLib.SimpleGraph`)**:
  - `PaperLib.SimpleGraph.IsProperDDG.eq_completeMultipartite_of_isSRGWith`,
    `PaperLib.SimpleGraph.charpoly_adjMatrix_completeMultipartite`,
    `PaperLib.SimpleGraph.mem_spectrumMultiset_completeMultipartite`,
    `PaperLib.SimpleGraph.card_lt_eigenvalueMultiplicity_neg_of_isHoffmanCoclique_of_isProperDDG`,
    `PaperLib.SimpleGraph.induce_compl_connected_of_isProperDDG`,
    `PaperLib.SimpleGraph.induce_compl_four_eigs_of_isProperDDG`.
- **Concrete spectral examples (`PaperLib.SimpleGraph`)**:
  - `PaperLib.SimpleGraph.ddgQuotientMatrix_cycleGraph_six`,
    `PaperLib.SimpleGraph.not_hasThreeEigenvalues_cycleGraph_six`,
    `PaperLib.SimpleGraph.not_isProperDDG_induce_compl_kneserGraph_fin_five_two`.

## References

- W. H. Haemers, H. Kharaghani, and M. A. Meulenberg, *Divisible design graphs*,
  J. Combin. Theory Ser. A 118 (2011), no. 3, 978–992. DOI: 10.1016/j.jcta.2010.10.003.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012.
  DOI: 10.1007/978-1-4614-1939-6.
- A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press, 2022.
  DOI: 10.1017/9781009057226.
- A. L. Gavrilyuk and V. V. Kabanov, *Strongly regular graphs decomposable into a divisible design
  graph and a Hoffman coclique*, Des. Codes Cryptogr. 92 (2024), no. 5, 1379–1391.
  DOI: 10.1007/s10623-023-01348-9.
-/

public section

open scoped Matrix Polynomial

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Section 1: Divisible Design Graph Eigenvalue Spectrum and Quotient Bounds -/

section DDGSpectrum

private lemma dotProduct_adjMatrix_mulVec_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℝ) :
    (G.adjMatrix ℝ *ᵥ v) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = v ⬝ᵥ ((G.adjMatrix ℝ) ^ 2 *ᵥ v) :=
  calc (G.adjMatrix ℝ *ᵥ v) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)
      = ((G.adjMatrix ℝ *ᵥ v) ᵥ* G.adjMatrix ℝ) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = ((G.adjMatrix ℝ *ᵥ v) ᵥ* (G.adjMatrix ℝ)ᵀ) ⬝ᵥ v := by rw [transpose_adjMatrix]
    _ = (G.adjMatrix ℝ *ᵥ (G.adjMatrix ℝ *ᵥ v)) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ ((G.adjMatrix ℝ) ^ 2 *ᵥ v) := by rw [dotProduct_comm, sq, Matrix.mulVec_mulVec]

private lemma sum_univ_eq_zero_imp_allOnes_mulVec {V : Type*} [Fintype V] {v : V → ℝ}
    (hv : ∑ x : V, v x = 0) :
    AssociationScheme.allOnes V ℝ *ᵥ v = 0 := by
  ext x; simp [Matrix.mulVec, dotProduct, hv]

private lemma sum_filter_eq_zero_imp_groupBlockMatrix_mulVec {V ι : Type*} [Fintype V]
    [DecidableEq ι] {g : V → ι} {v : V → ℝ}
    (hv : ∀ i : ι, ∑ x ∈ Finset.univ.filter (fun x : V ↦ g x = i), v x = 0) :
    Matrix.groupBlockMatrix g ℝ *ᵥ v = 0 := by
  ext x; rw [Matrix.groupBlockMatrix_mulVec]; exact hv (g x)

private lemma groupBlockMatrix_mulVec_eq_zero_iff {V ι : Type*} [Fintype V] [DecidableEq ι]
    {g : V → ι} (hsurj : Function.Surjective g) (v : V → ℝ) :
    Matrix.groupBlockMatrix g ℝ *ᵥ v = 0 ↔
      ∀ i : ι, ∑ x ∈ Finset.univ.filter (fun x : V ↦ g x = i), v x = 0 := by
  refine ⟨fun h0 i ↦ ?_, sum_filter_eq_zero_imp_groupBlockMatrix_mulVec⟩
  obtain ⟨x, rfl⟩ := hsurj i
  simpa [Matrix.groupBlockMatrix_mulVec] using congrFun h0 x

private lemma sum_comp_eq_zero_of_sum_eq_zero {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {g : V → ι} {n : ℕ}
    (hfib : ∀ i : ι, (Finset.univ.filter fun v : V ↦ g v = i).card = n)
    {u : ι → ℝ} (hu : ∑ i : ι, u i = 0) :
    ∑ x : V, (u ∘ g) x = 0 := by
  rw [← Finset.sum_fiberwise Finset.univ g (fun x ↦ (u ∘ g) x)]
  have hpart : ∀ i : ι, ∑ x ∈ Finset.univ.filter (fun y : V ↦ g y = i), (u ∘ g) x =
      (n : ℝ) * u i := fun i ↦ by
    have hcongr : ∑ x ∈ Finset.univ.filter (fun y : V ↦ g y = i), (u ∘ g) x =
        ∑ _x ∈ Finset.univ.filter (fun y : V ↦ g y = i), u i :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, hfib i, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hpart i, ← Finset.mul_sum, hu, mul_zero]

private lemma groupBlockMatrix_mulVec_comp {V ι : Type*} [Fintype V] [DecidableEq ι]
    {g : V → ι} {n : ℕ} (hfib : ∀ i : ι, (Finset.univ.filter fun v : V ↦ g v = i).card = n)
    (u : ι → ℝ) :
    Matrix.groupBlockMatrix g ℝ *ᵥ (u ∘ g) = (n : ℝ) • (u ∘ g) := by
  ext x; rw [Matrix.groupBlockMatrix_mulVec]
  have hcongr : ∑ y ∈ Finset.univ.filter (fun y : V ↦ g y = g x), (u ∘ g) y =
      ∑ _y ∈ Finset.univ.filter (fun y : V ↦ g y = g x), u (g x) :=
    Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.mem_filter.mp hy).2]
  rw [hcongr, Finset.sum_const, hfib (g x), nsmul_eq_mul]; rfl

private lemma IsDivisibleDesignGraphWith.surjective {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι}
    {nVerts K lam₁ lam₂ m n : ℕ}
    (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) :
    Function.Surjective g := fun i ↦ by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (by rw [h.card_fiber i]; exact h.n_pos : 0 < (Finset.univ.filter fun v : V ↦ g v = i).card)
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

private lemma IsDivisibleDesignGraphWith.real_param_diff_eq {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι}
    {nVerts K lam₁ lam₂ m n : ℕ}
    (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) :
    ((K : ℝ) - (lam₁ : ℝ)) + ((lam₁ : ℝ) - (lam₂ : ℝ)) * (n : ℝ) =
      (K : ℝ) ^ 2 - (lam₂ : ℝ) * (nVerts : ℝ) := by
  have hm1 := h.m_pos; have hn1 := h.n_pos; have hK1 := h.K_pos
  have hKK : K * K = K + (n - 1) * lam₁ + n * (m - 1) * lam₂ := by
    calc K * K = K * (1 + (K - 1)) := by rw [Nat.add_sub_of_le hK1]
      _ = K + K * (K - 1) := by ring
      _ = K + (n - 1) * lam₁ + n * (m - 1) * lam₂ := by rw [h.param_eq hm1 hn1]; ring
  have hcast : ((K * K : ℕ) : ℝ) = ((K + (n - 1) * lam₁ + n * (m - 1) * lam₂ : ℕ) : ℝ) :=
    congrArg Nat.cast hKK
  push_cast at hcast
  rw [Nat.cast_sub hn1, Nat.cast_sub hm1, Nat.cast_one] at hcast
  have hv : (nVerts : ℝ) = (m : ℝ) * (n : ℝ) := by exact_mod_cast h.card_eq_mul
  rw [hv]; linarith

namespace IsDivisibleDesignGraphWith

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι}
variable {nVerts K lam₁ lam₂ m n : ℕ}

/-- In a divisible design graph with group size `2 ≤ n`, the intra-group common-neighbor
parameter satisfies `lam₁ ≤ K`. -/
theorem lam₁_le_K (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) (hn : 2 ≤ n) :
    lam₁ ≤ K := by
  classical
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (h.card_groups.symm ▸ h.m_pos : 0 < Fintype.card ι)
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp
    (by rw [h.card_fiber]; exact hn : 1 < (Finset.univ.filter fun v : V ↦ g v = i₀).card)
  have hgu : g u = i₀ := (Finset.mem_filter.mp hu).2
  have hgw : g w = i₀ := (Finset.mem_filter.mp hw).2
  let v : V → ℝ := Pi.single u 1 - Pi.single w 1
  have hv_sum : ∑ x : V, v x = 0 := by simp [v, Finset.sum_sub_distrib]
  have hv_fib : ∀ i : ι, ∑ x ∈ Finset.univ.filter (fun x : V ↦ g x = i), v x = 0 := fun i ↦ by
    simp only [v, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq',
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i = i₀
    · simp [hgu, hgw, hi]
    · simp [show g u ≠ i from fun hEq ↦ hi (hgu ▸ hEq).symm,
        show g w ≠ i from fun hEq ↦ hi (hgw ▸ hEq).symm]
  have hA2 : (G.adjMatrix ℝ) ^ 2 *ᵥ v = ((K : ℝ) - lam₁) • v := by
    rw [h.adjMatrix_sq_eq (R := ℝ), Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sum_filter_eq_zero_imp_groupBlockMatrix_mulVec hv_fib,
      sum_univ_eq_zero_imp_allOnes_mulVec hv_sum, smul_zero, smul_zero, add_zero, add_zero]
  have hnn : 0 ≤ ((K : ℝ) - lam₁) * (v ⬝ᵥ v) := by
    have hdot : 0 ≤ (G.adjMatrix ℝ *ᵥ v) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rwa [dotProduct_adjMatrix_mulVec_self, hA2, dotProduct_smul, smul_eq_mul] at hdot
  have hvv : v ⬝ᵥ v = 2 := by
    simp [v, dotProduct_sub, dotProduct_single, huw, huw.symm]; norm_num
  rw [hvv] at hnn
  exact_mod_cast (by linarith : (lam₁ : ℝ) ≤ (K : ℝ))

/-- In a divisible design graph with `2 ≤ m` groups, the inter-group common-neighbor parameter
satisfies `lam₂ * nVerts ≤ K ^ 2`. -/
theorem lam₂_mul_card_le_K_sq (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n)
    (hm : 2 ≤ m) :
    lam₂ * nVerts ≤ K ^ 2 := by
  classical
  obtain ⟨i₁, i₂, hi₁₂⟩ :=
    Fintype.one_lt_card_iff.mp (h.card_groups.symm ▸ hm : 1 < Fintype.card ι)
  let u₀ : ι → ℝ := fun i ↦ if i = i₁ then 1 else if i = i₂ then -1 else 0
  let v : V → ℝ := u₀ ∘ g
  have hu₀_sum : ∑ i : ι, u₀ i = 0 := by
    have hcongr : ∑ i : ι, u₀ i =
        (∑ i : ι, if i = i₁ then (1 : ℝ) else 0) +
          ∑ i : ι, if i = i₂ then (-1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : i = i₁ <;> by_cases h2 : i = i₂ <;> simp [u₀, h1, h2, hi₁₂, hi₁₂.symm]
    rw [hcongr]; simp
  have hv_sum : ∑ x : V, v x = 0 := sum_comp_eq_zero_of_sum_eq_zero h.card_fiber hu₀_sum
  have hv_H : Matrix.groupBlockMatrix g ℝ *ᵥ v = (n : ℝ) • v :=
    groupBlockMatrix_mulVec_comp h.card_fiber u₀
  have hA2 : (G.adjMatrix ℝ) ^ 2 *ᵥ v = ((K : ℝ) ^ 2 - (lam₂ : ℝ) * (nVerts : ℝ)) • v := by
    rw [h.adjMatrix_sq_eq (R := ℝ), Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_H,
      sum_univ_eq_zero_imp_allOnes_mulVec hv_sum, smul_zero, add_zero, smul_smul, ← add_smul,
      h.real_param_diff_eq]
  have hvv : v ⬝ᵥ v = 2 * (n : ℝ) := by
    rw [dotProduct, ← Finset.sum_fiberwise Finset.univ g (fun x ↦ v x * v x)]
    have hfib : ∀ i : ι, ∑ x ∈ Finset.univ.filter (fun y : V ↦ g y = i), v x * v x =
        (n : ℝ) * (u₀ i * u₀ i) := fun i ↦ by
      have hcongr : ∑ x ∈ Finset.univ.filter (fun y : V ↦ g y = i), v x * v x =
          ∑ _x ∈ Finset.univ.filter (fun y : V ↦ g y = i), u₀ i * u₀ i :=
        Finset.sum_congr rfl fun x hx ↦ by simp [v, (Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.sum_const, h.card_fiber i, nsmul_eq_mul]
    have hu₀_sq : ∑ i : ι, u₀ i * u₀ i = 2 := by
      have hcongr : ∑ i : ι, u₀ i * u₀ i =
          (∑ i : ι, if i = i₁ then (1 : ℝ) else 0) +
            ∑ i : ι, if i = i₂ then (1 : ℝ) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h1 : i = i₁ <;> by_cases h2 : i = i₂ <;> simp [u₀, h1, h2, hi₁₂, hi₁₂.symm]
      rw [hcongr]; norm_num
    rw [Finset.sum_congr rfl fun i _ ↦ hfib i, ← Finset.mul_sum, hu₀_sq]; ring
  have hnn : 0 ≤ ((K : ℝ) ^ 2 - (lam₂ : ℝ) * (nVerts : ℝ)) * (2 * (n : ℝ)) := by
    have hdot : 0 ≤ (G.adjMatrix ℝ *ᵥ v) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rwa [dotProduct_adjMatrix_mulVec_self, hA2, dotProduct_smul, smul_eq_mul, hvv] at hdot
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h.n_pos; linarith
  exact_mod_cast (by nlinarith [nonneg_of_mul_nonneg_left hnn hn_pos] :
    (lam₂ : ℝ) * (nVerts : ℝ) ≤ (K : ℝ) ^ 2)

end IsDivisibleDesignGraphWith

private lemma multiset_eq_replicate_add_replicate (s : Multiset ℝ) (r : ℝ)
    (hmem : ∀ θ ∈ s, θ = r ∨ θ = -r) :
    ∃ a b : ℕ, a + b = s.card ∧ s = Multiset.replicate a r + Multiset.replicate b (-r) := by
  by_cases hr0 : r = -r
  · refine ⟨s.card, 0, add_zero _, ?_⟩
    rw [Multiset.replicate_zero, add_zero, Multiset.eq_replicate_card]
    intro θ hθ; rcases hmem θ hθ with rfl | rfl <;> [rfl; exact hr0.symm]
  · have hspec : s = Multiset.replicate (s.count r) r + Multiset.replicate (s.count (-r)) (-r) := by
      ext θ; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases h1 : r = θ
      · subst h1; simp [ne_comm.mpr hr0]
      · by_cases h2 : -r = θ
        · subst h2; simp [hr0]
        · have hnot : θ ∉ s := fun hθ ↦
            (hmem θ hθ).elim (fun heq ↦ h1 heq.symm) (fun heq ↦ h2 heq.symm)
          simp [Multiset.count_eq_zero.mpr hnot, h1, h2]
    have hcard := congrArg Multiset.card hspec
    simp only [Multiset.card_add, Multiset.card_replicate] at hcard
    exact ⟨s.count r, s.count (-r), hcard.symm, hspec⟩

private lemma roots_charpoly_of_sq_eq_smul_one {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {T : Module.End ℝ W} {c : ℝ}
    (hT2 : T ^ 2 = c • (1 : Module.End ℝ W)) (hsplit : T.charpoly.Splits) :
    ∃ a b : ℕ, a + b = Module.finrank ℝ W ∧
      T.charpoly.roots =
        Multiset.replicate a (Real.sqrt c) + Multiset.replicate b (-Real.sqrt c) := by
  have hcard : T.charpoly.roots.card = Module.finrank ℝ W := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, LinearMap.charpoly_natDegree]
  have hmem : ∀ θ ∈ T.charpoly.roots, θ = Real.sqrt c ∨ θ = -Real.sqrt c := fun θ hθ ↦ by
    have hroot : T.charpoly.IsRoot θ := (Polynomial.mem_roots T.charpoly_monic.ne_zero).mp hθ
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      ((Module.End.mem_spectrum_iff_isRoot_charpoly T θ).mpr hroot)).exists_hasEigenvector
    have hsq_v : (θ ^ 2) • v = c • v := by
      calc (θ ^ 2) • v = θ • (θ • v) := by rw [sq, mul_smul]
        _ = θ • T v := by rw [hv.apply_eq_smul]
        _ = T (θ • v) := (T.map_smul θ v).symm
        _ = T (T v) := by rw [hv.apply_eq_smul]
        _ = (T ^ 2) v := rfl
        _ = c • v := by rw [hT2]; rfl
    have hsq : θ ^ 2 = c := smul_left_injective ℝ hv.2 hsq_v
    have hfac : (θ - Real.sqrt c) * (θ + Real.sqrt c) = 0 := by
      calc (θ - Real.sqrt c) * (θ + Real.sqrt c)
          = θ ^ 2 - (Real.sqrt c) ^ 2 := by ring
        _ = 0 := by rw [hsq, Real.sq_sqrt (hsq ▸ sq_nonneg θ), sub_self]
    exact (mul_eq_zero.mp hfac).elim (fun h1 ↦ Or.inl (sub_eq_zero.mp h1))
      (fun h2 ↦ Or.inr (eq_neg_of_add_eq_zero_left h2))
  obtain ⟨a, b, hab, hroots⟩ :=
    multiset_eq_replicate_add_replicate T.charpoly.roots (Real.sqrt c) hmem
  exact ⟨a, b, hab.trans hcard, hroots⟩

private lemma sq_restrict_mulVecLin {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    {S : Submodule ℝ (α → ℝ)} (hinv : ∀ v ∈ S, M.mulVecLin v ∈ S) {c : ℝ}
    (hc : ∀ v ∈ S, M ^ 2 *ᵥ v = c • v) :
    (M.mulVecLin.restrict hinv) ^ 2 = c • (1 : Module.End ℝ S) := by
  ext ⟨v, hv⟩ x
  rw [sq, mul_apply_eq_comp]
  have hpow : (((M.mulVecLin.restrict hinv) ((M.mulVecLin.restrict hinv) ⟨v, hv⟩) : S) :
      α → ℝ) = M ^ 2 *ᵥ v := by
    rw [sq, ← Matrix.mulVec_mulVec]; rfl
  exact congrFun (hpow.trans (hc v hv)) x

private def zeroSumSubmodule (α : Type*) [Fintype α] : Submodule ℝ (α → ℝ) where
  carrier := {u : α → ℝ | ∑ i : α, u i = 0}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv ↦ by
    change ∑ i : α, (u i + v i) = 0; rw [Finset.sum_add_distrib, hu, hv, add_zero]
  smul_mem' := fun c {u} hu ↦ by
    change ∑ i : α, c * u i = 0; rw [← Finset.mul_sum, hu, mul_zero]

private lemma zeroSumSubmodule_invariant {α : Type*} [Fintype α] {M : Matrix α α ℝ}
    (hSymm : M.IsSymm) {K : ℝ} (hRow : ∀ i : α, ∑ j : α, M i j = K)
    {u : α → ℝ} (hu : u ∈ zeroSumSubmodule α) :
    M.mulVecLin u ∈ zeroSumSubmodule α := by
  change ∑ i : α, (M *ᵥ u) i = 0
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  have hcol : ∀ j : α, ∑ i : α, M i j = K := fun j ↦ by
    simp_rw [fun i ↦ (hSymm.apply i j).symm]; exact hRow j
  have hcongr : ∑ j : α, ∑ i : α, M i j * u j = ∑ j : α, K * u j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hcol j]
  have hu0 : ∑ j : α, u j = 0 := hu
  rw [hcongr, ← Finset.mul_sum, hu0, mul_zero]

private lemma charpoly_eq_X_sub_mul_restrict_zeroSumSubmodule {α : Type*} [Fintype α]
    [DecidableEq α] (hpos : 0 < Fintype.card α) {M : Matrix α α ℝ} (hSymm : M.IsSymm)
    {K : ℝ} (hRow : ∀ i : α, ∑ j : α, M i j = K) :
    M.charpoly =
        (Polynomial.X - Polynomial.C K) *
          (M.mulVecLin.restrict (fun _ hu ↦ zeroSumSubmodule_invariant hSymm hRow hu)).charpoly ∧
      (M.mulVecLin.restrict
        (fun _ hu ↦ zeroSumSubmodule_invariant hSymm hRow hu)).charpoly.Splits ∧
      Module.finrank ℝ (zeroSumSubmodule α) = Fintype.card α - 1 := by
  let S₀ : Submodule ℝ (α → ℝ) := Submodule.span ℝ ({fun _ : α ↦ (1 : ℝ)} : Set (α → ℝ))
  let S₁ : Submodule ℝ (α → ℝ) := zeroSumSubmodule α
  have hm_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hS₀_mem : ∀ u : α → ℝ, u ∈ S₀ ↔ ∃ c : ℝ, u = fun _ ↦ c := fun u ↦ by
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, h⟩ ↦ ⟨c, h ▸ by ext; simp⟩, fun ⟨c, h⟩ ↦ ⟨c, by ext; simp [h]⟩⟩
  have hcompl : IsCompl S₀ S₁ := by
    rw [isCompl_iff]
    refine ⟨Submodule.disjoint_def.mpr fun u hu₀ hu₁ ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · obtain ⟨c, rfl⟩ := (hS₀_mem u).mp hu₀
      have hsum : ∑ _i : α, c = 0 := hu₁
      have hmc : (Fintype.card α : ℝ) * c = 0 := by simpa using hsum
      ext i; exact (mul_eq_zero.mp hmc).resolve_left hm_ne
    · intro u _
      let avg : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ i : α, u i
      rw [show u = (fun _ : α ↦ avg) + (u - fun _ : α ↦ avg) by simp]
      refine Submodule.add_mem_sup ((hS₀_mem _).mpr ⟨avg, rfl⟩) ?_
      change ∑ i : α, (u i - avg) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [avg, mul_inv_cancel_left₀ hm_ne]
  have hne : (fun _ : α ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
    exact fun h ↦ one_ne_zero (congrFun h i₀)
  have hdim₀ : Module.finrank ℝ S₀ = 1 := finrank_span_singleton hne
  have hdim₁ : Module.finrank ℝ S₁ = Fintype.card α - 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_pi, hdim₀] at hsum; omega
  have hS₀_act : ∀ u ∈ S₀, M.mulVecLin u = K • u := fun u hu ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu; ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_mul, hRow i]
  have hS₀_inv : ∀ u ∈ S₀, M.mulVecLin u ∈ S₀ := fun u hu ↦ hS₀_act u hu ▸ S₀.smul_mem _ hu
  have hS₁_inv : ∀ u ∈ S₁, M.mulVecLin u ∈ S₁ := fun _ hu ↦
    zeroSumSubmodule_invariant hSymm hRow hu
  have hres₀ : M.mulVecLin.restrict hS₀_inv = K • (1 : Module.End ℝ S₀) := by
    ext ⟨u, hu⟩; exact congrFun (hS₀_act u hu) _
  have hchar : M.charpoly =
      (Polynomial.X - Polynomial.C K) * (M.mulVecLin.restrict hS₁_inv).charpoly := by
    rw [← Matrix.charpoly_mulVecLin M,
      LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin hcompl hS₀_inv hS₁_inv,
      hres₀, LinearMap.charpoly_smul_one, hdim₀, pow_one]
  have hM_splits : M.charpoly.Splits := (Matrix.isHermitian_iff_isSymm.mpr hSymm).splits_charpoly
  have hS₁_splits : (M.mulVecLin.restrict hS₁_inv).charpoly.Splits :=
    Polynomial.Splits.of_dvd hM_splits M.charpoly_monic.ne_zero
      ⟨Polynomial.X - Polynomial.C K, by rw [hchar, mul_comm]⟩
  exact ⟨hchar, hS₁_splits, hdim₁⟩

private lemma IsDivisibleDesignGraphWith.quotient_charpoly_roots {V ι : Type*} [Fintype V]
    [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι}
    {nVerts K lam₁ lam₂ m n : ℕ}
    (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) (hlam : lam₁ ≠ lam₂) :
    ∃ g₁ g₂ : ℕ, g₁ + g₂ = m - 1 ∧
      (ddgQuotientMatrix G g n).charpoly.roots =
        {(K : ℝ)} +
          Multiset.replicate g₁ (Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts)) +
          Multiset.replicate g₂ (-Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts)) := by
  classical
  let Q : Matrix ι ι ℝ := ddgQuotientMatrix G g n
  have hm_pos : 0 < Fintype.card ι := h.card_groups.symm ▸ h.m_pos
  have hQ_symm : Q.IsSymm := isSymm_ddgQuotientMatrix G g n
  have hQ_row : ∀ i : ι, ∑ j : ι, Q i j = (K : ℝ) := h.sum_row_ddgQuotientMatrix h.n_pos
  obtain ⟨hQ_char, hS₁Q_splits, hdim₁⟩ :=
    charpoly_eq_X_sub_mul_restrict_zeroSumSubmodule hm_pos hQ_symm hQ_row
  have hEq := h.isEquitablePartition_ddgQuotientMatrix hlam h.n_pos
  have hS₁Q_sq : (Q.mulVecLin.restrict
      (fun _ hu ↦ zeroSumSubmodule_invariant hQ_symm hQ_row hu)) ^ 2 =
      ((K : ℝ) ^ 2 - (lam₂ : ℝ) * (nVerts : ℝ)) • (1 : Module.End ℝ (zeroSumSubmodule ι)) := by
    refine sq_restrict_mulVecLin _ fun u hu ↦ ?_
    have hcomp2 : (G.adjMatrix ℝ) ^ 2 *ᵥ (u ∘ g) = (Q ^ 2 *ᵥ u) ∘ g := by
      rw [sq, sq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hEq.mulVec_comp u,
        hEq.mulVec_comp]
    have hA2 : (G.adjMatrix ℝ) ^ 2 *ᵥ (u ∘ g) =
        ((K : ℝ) ^ 2 - (lam₂ : ℝ) * (nVerts : ℝ)) • (u ∘ g) := by
      rw [h.adjMatrix_sq_eq (R := ℝ), Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        groupBlockMatrix_mulVec_comp h.card_fiber u,
        sum_univ_eq_zero_imp_allOnes_mulVec (sum_comp_eq_zero_of_sum_eq_zero h.card_fiber hu),
        smul_zero, add_zero, smul_smul, ← add_smul, h.real_param_diff_eq]
    ext i
    obtain ⟨x, rfl⟩ := h.surjective i
    simpa [Function.comp_apply] using congrFun (hcomp2.symm.trans hA2) x
  obtain ⟨g₁, g₂, hg₁₂, hS₁Q_roots⟩ := roots_charpoly_of_sq_eq_smul_one hS₁Q_sq hS₁Q_splits
  refine ⟨g₁, g₂, hg₁₂.trans (by rw [hdim₁, h.card_groups]), ?_⟩
  have hmul_ne : (Polynomial.X - Polynomial.C (K : ℝ)) *
      (Q.mulVecLin.restrict
        (fun _ hu ↦ zeroSumSubmodule_invariant hQ_symm hQ_row hu)).charpoly ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (LinearMap.charpoly_monic _).ne_zero
  rw [hQ_char, Polynomial.roots_mul hmul_ne, Polynomial.roots_X_sub_C, hS₁Q_roots, ← add_assoc]

namespace IsDivisibleDesignGraphWith

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι}
variable {nVerts K lam₁ lam₂ m n : ℕ}

/-- **Spectral and quotient-matrix theorem for DDGs (`lam₁ ≠ lam₂`)**: produces multiplicities
`f₁ + f₂ = m * (n - 1)` and `g₁ + g₂ = m - 1` simultaneously witnessing `G.spectrumMultiset`, the
root multiset of `ddgQuotientMatrix G g n`, its exact trace formula, and the bounds
`0 ≤ tr(Q) ≤ m * (n - 1)`. -/
theorem exists_spectrumMultiset_and_ddgQuotientMatrix_roots [DecidableEq V]
    (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) (hlam : lam₁ ≠ lam₂) :
    ∃ f₁ f₂ g₁ g₂ : ℕ,
      f₁ + f₂ = m * (n - 1) ∧ g₁ + g₂ = m - 1 ∧
      G.spectrumMultiset =
        {(K : ℝ)} + Multiset.replicate f₁ (Real.sqrt ((K : ℝ) - lam₁)) +
          Multiset.replicate f₂ (-Real.sqrt ((K : ℝ) - lam₁)) +
          Multiset.replicate g₁ (Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts)) +
          Multiset.replicate g₂ (-Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts)) ∧
      (ddgQuotientMatrix G g n).charpoly.roots =
        {(K : ℝ)} + Multiset.replicate g₁ (Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts)) +
          Multiset.replicate g₂ (-Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts)) ∧
      Matrix.trace (ddgQuotientMatrix G g n) =
        (K : ℝ) + ((g₁ : ℝ) - g₂) * Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts) ∧
      0 ≤ (K : ℝ) + ((g₁ : ℝ) - g₂) * Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts) ∧
      (K : ℝ) + ((g₁ : ℝ) - g₂) * Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts) ≤
        (m * (n - 1) : ℝ) := by
  let Q : Matrix ι ι ℝ := ddgQuotientMatrix G g n
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hsurj : Function.Surjective g := h.surjective
  let pull : (ι → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun u x ↦ u (g x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hpull_inj : Function.Injective pull := fun u v huv ↦ by
    ext i; obtain ⟨x, rfl⟩ := hsurj i; exact congrFun huv x
  let S₁₂ : Submodule ℝ (V → ℝ) := LinearMap.range pull
  let S₂ : Submodule ℝ (V → ℝ) :=
    { carrier := {v : V → ℝ | ∀ i : ι, ∑ x ∈ Finset.univ.filter (fun x : V ↦ g x = i), v x = 0}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun {v w} hv hw i ↦ by
        change ∑ x ∈ Finset.univ.filter (fun x : V ↦ g x = i), (v x + w x) = 0
        rw [Finset.sum_add_distrib, hv i, hw i, add_zero]
      smul_mem' := fun r {v} hv i ↦ by
        change ∑ x ∈ Finset.univ.filter (fun x : V ↦ g x = i), r * v x = 0
        rw [← Finset.mul_sum, hv i, mul_zero] }
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.n_pos.ne'
  have hsum_fiber : ∀ (u : ι → ℝ) (i : ι),
      ∑ x ∈ Finset.univ.filter (fun x : V ↦ g x = i), pull u x = (n : ℝ) * u i := fun u i ↦ by
    have hcongr : ∑ x ∈ Finset.univ.filter (fun x : V ↦ g x = i), pull u x =
        ∑ _x ∈ Finset.univ.filter (fun x : V ↦ g x = i), u i :=
      Finset.sum_congr rfl fun x hx ↦ by simp [pull, (Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, h.card_fiber i, nsmul_eq_mul]
  have hcompl : IsCompl S₁₂ S₂ := by
    rw [isCompl_iff]
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · rintro _ ⟨u, rfl⟩ hv₂
      have hu : u = 0 := by
        ext i; have hsum := hv₂ i; rw [hsum_fiber u i] at hsum
        exact (mul_eq_zero.mp hsum).resolve_left hn_ne
      simp [hu]
    · intro v _
      let u : ι → ℝ := fun i ↦ (n : ℝ)⁻¹ * ∑ x ∈ Finset.univ.filter (fun x : V ↦ g x = i), v x
      rw [show v = pull u + (v - pull u) by simp]
      refine Submodule.add_mem_sup ⟨u, rfl⟩ fun i ↦ ?_
      change ∑ x ∈ Finset.univ.filter (fun x : V ↦ g x = i), (v x - pull u x) = 0
      rw [Finset.sum_sub_distrib, hsum_fiber u i]; simp [u, mul_inv_cancel_left₀ hn_ne]
  have hEq := h.isEquitablePartition_ddgQuotientMatrix hlam h.n_pos
  have hS₁₂_inv : ∀ v ∈ S₁₂, A.mulVecLin v ∈ S₁₂ := by
    rintro _ ⟨u, rfl⟩; exact ⟨Q *ᵥ u, (hEq.mulVec_comp u).symm⟩
  have hS₂_mem : ∀ w : V → ℝ, w ∈ S₂ ↔ Matrix.groupBlockMatrix g ℝ *ᵥ w = 0 := fun w ↦
    (groupBlockMatrix_mulVec_eq_zero_iff hsurj w).symm
  have hS₂_inv : ∀ v ∈ S₂, A.mulVecLin v ∈ S₂ := fun v hv ↦ by
    rw [hS₂_mem] at hv ⊢
    change Matrix.groupBlockMatrix g ℝ *ᵥ (A *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, ← h.adjMatrix_mul_groupBlockMatrix hlam, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero]
  let e : (ι → ℝ) ≃ₗ[ℝ] S₁₂ := LinearEquiv.ofInjective pull hpull_inj
  have hconj : e.conj Q.mulVecLin = A.mulVecLin.restrict hS₁₂_inv := by
    apply LinearMap.ext; rintro ⟨_, ⟨u, rfl⟩⟩; apply Subtype.ext
    have hesymm : e.symm ⟨pull u, ⟨u, rfl⟩⟩ = u := e.injective (by rw [e.apply_symm_apply]; rfl)
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hesymm,
      Matrix.mulVecLin_apply, LinearMap.restrict_apply]
    exact (hEq.mulVec_comp u).symm
  have hA_char : A.charpoly = Q.charpoly * (A.mulVecLin.restrict hS₂_inv).charpoly := by
    rw [← Matrix.charpoly_mulVecLin A,
      LinearMap.charpoly_eq_mul_of_isCompl_invariant A.mulVecLin hcompl hS₁₂_inv hS₂_inv,
      ← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin Q]
  have hS₂_sq : (A.mulVecLin.restrict hS₂_inv) ^ 2 =
      ((K : ℝ) - (lam₁ : ℝ)) • (1 : Module.End ℝ S₂) := by
    refine sq_restrict_mulVecLin _ fun v hv ↦ ?_
    have hv_J : AssociationScheme.allOnes V ℝ *ᵥ v = 0 := by
      refine sum_univ_eq_zero_imp_allOnes_mulVec ?_
      rw [← Finset.sum_fiberwise Finset.univ g v]
      exact Finset.sum_eq_zero fun i _ ↦ hv i
    dsimp only [A]
    rw [h.adjMatrix_sq_eq (R := ℝ), Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sum_filter_eq_zero_imp_groupBlockMatrix_mulVec hv, hv_J, smul_zero, smul_zero, add_zero,
      add_zero]
  have hS₂_splits : (A.mulVecLin.restrict hS₂_inv).charpoly.Splits :=
    Polynomial.Splits.of_dvd G.isHermitian_adjMatrix_real.splits_charpoly
      A.charpoly_monic.ne_zero ⟨Q.charpoly, by rw [hA_char, mul_comm]⟩
  obtain ⟨f₁, f₂, hf₁₂, hS₂_roots⟩ := roots_charpoly_of_sq_eq_smul_one hS₂_sq hS₂_splits
  have hdim₂ : Module.finrank ℝ S₂ = m * (n - 1) := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    have hdim₁₂ : Module.finrank ℝ S₁₂ = m := by
      rw [← e.finrank_eq, Module.finrank_pi, h.card_groups]
    rw [Module.finrank_pi, h.card, h.card_eq_mul, hdim₁₂] at hsum
    have hmul : m * n = m + m * (n - 1) := by
      calc m * n = m * (1 + (n - 1)) := by rw [Nat.add_sub_of_le h.n_pos]
        _ = m + m * (n - 1) := by ring
    omega
  obtain ⟨g₁, g₂, hg₁₂, hQ_roots⟩ := h.quotient_charpoly_roots hlam
  have hmul_ne : Q.charpoly * (A.mulVecLin.restrict hS₂_inv).charpoly ≠ 0 :=
    mul_ne_zero Q.charpoly_monic.ne_zero (LinearMap.charpoly_monic _).ne_zero
  have hspec : G.spectrumMultiset =
      {(K : ℝ)} + Multiset.replicate f₁ (Real.sqrt ((K : ℝ) - lam₁)) +
        Multiset.replicate f₂ (-Real.sqrt ((K : ℝ) - lam₁)) +
        Multiset.replicate g₁ (Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts)) +
        Multiset.replicate g₂ (-Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts)) := by
    rw [spectrumMultiset_def]
    change A.charpoly.roots = _
    rw [hA_char, Polynomial.roots_mul hmul_ne, hQ_roots, hS₂_roots]
    ac_rfl
  have htr : Matrix.trace Q =
      (K : ℝ) + ((g₁ : ℝ) - g₂) * Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts) := by
    let hHQ := Matrix.isHermitian_iff_isSymm.mpr (isSymm_ddgQuotientMatrix G g n)
    have hsum_roots : Matrix.trace Q = Q.charpoly.roots.sum := by
      rw [hHQ.trace_eq_sum_eigenvalues, hHQ.roots_charpoly_eq_eigenvalues]
      simp only [RCLike.ofReal_real_eq_id, Function.id_comp]; rfl
    rw [hsum_roots, hQ_roots]
    simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, nsmul_eq_mul]
    ring
  exact ⟨f₁, f₂, g₁, g₂, hf₁₂.trans hdim₂, hg₁₂, hspec, hQ_roots, htr,
    htr ▸ trace_ddgQuotientMatrix_nonneg G g n, htr ▸ h.trace_ddgQuotientMatrix_le h.n_pos⟩

/-- **Eigenvalue spectrum of any divisible design graph**: for every DDG with parameters
`(nVerts, K, lam₁, lam₂; m, n)` (including `lam₁ = lam₂` and `n = 1` or `m = 1` boundary cases),
there exist `f₁ + f₂ = m * (n - 1)` and `g₁ + g₂ = m - 1` giving `G.spectrumMultiset`. -/
theorem exists_spectrumMultiset_eq [DecidableEq V]
    (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) :
    ∃ f₁ f₂ g₁ g₂ : ℕ,
      f₁ + f₂ = m * (n - 1) ∧ g₁ + g₂ = m - 1 ∧
      G.spectrumMultiset =
        {(K : ℝ)} + Multiset.replicate f₁ (Real.sqrt ((K : ℝ) - lam₁)) +
          Multiset.replicate f₂ (-Real.sqrt ((K : ℝ) - lam₁)) +
          Multiset.replicate g₁ (Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts)) +
          Multiset.replicate g₂ (-Real.sqrt ((K : ℝ) ^ 2 - lam₂ * nVerts)) := by
  by_cases hlam : lam₁ = lam₂
  · let A : Matrix V V ℝ := G.adjMatrix ℝ
    have hV_pos : 0 < Fintype.card V := by
      rw [h.card, h.card_eq_mul]; exact Nat.mul_pos h.m_pos h.n_pos
    have hA_symm : A.IsSymm := G.isSymm_adjMatrix (α := ℝ)
    have hA_row : ∀ x : V, ∑ y : V, A x y = (K : ℝ) := fun x ↦ by
      have hsum : ∑ y : V, A x y = ((G.neighborFinset x).card : ℝ) := by
        simp [A, adjMatrix_apply, neighborFinset_eq_filter]
      rw [hsum, card_neighborFinset_eq_degree, h.regular x]
    obtain ⟨hA_char, hSperp_splits, hdim₁⟩ :=
      charpoly_eq_X_sub_mul_restrict_zeroSumSubmodule hV_pos hA_symm hA_row
    have hmul_ne : (Polynomial.X - Polynomial.C (K : ℝ)) *
        (A.mulVecLin.restrict
          (fun _ hu ↦ zeroSumSubmodule_invariant hA_symm hA_row hu)).charpoly ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (LinearMap.charpoly_monic _).ne_zero
    by_cases hn1 : n = 1
    · have hH_eq_one : Matrix.groupBlockMatrix g ℝ = 1 := by
        ext u w
        by_cases huw : u = w
        · subst huw; simp
        · have hgne : g u ≠ g w := fun hguw ↦ by
            have hsub : ({u, w} : Finset V) ⊆ Finset.univ.filter (fun x : V ↦ g x = g u) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              · rw [Finset.mem_singleton.mp hz]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hguw.symm⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair huw, h.card_fiber (g u), hn1] at hle; omega
          simp [Matrix.groupBlockMatrix_apply, huw, hgne]
      have hSperp_sq : (A.mulVecLin.restrict
          (fun _ hu ↦ zeroSumSubmodule_invariant hA_symm hA_row hu)) ^ 2 =
          ((K : ℝ) ^ 2 - (lam₂ : ℝ) * (nVerts : ℝ)) •
            (1 : Module.End ℝ (zeroSumSubmodule V)) := by
        refine sq_restrict_mulVecLin _ fun v hv ↦ ?_
        dsimp only [A]
        rw [h.adjMatrix_sq_eq (R := ℝ), hH_eq_one, Matrix.add_mulVec, Matrix.add_mulVec,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          sum_univ_eq_zero_imp_allOnes_mulVec hv, smul_zero, add_zero, ← add_smul]
        have hpar := h.real_param_diff_eq
        rw [hn1, Nat.cast_one, mul_one] at hpar; rw [hpar]
      obtain ⟨g₁, g₂, hg₁₂, hroots⟩ := roots_charpoly_of_sq_eq_smul_one hSperp_sq hSperp_splits
      refine ⟨0, 0, g₁, g₂, by simp [hn1],
        hg₁₂.trans (by rw [hdim₁, h.card, h.card_eq_mul, hn1, mul_one]), ?_⟩
      rw [spectrumMultiset_def]
      change A.charpoly.roots = _
      rw [hA_char, Polynomial.roots_mul hmul_ne, Polynomial.roots_X_sub_C, hroots]; simp
    · have hn2 : 2 ≤ n := by have := h.n_pos; omega
      have hSperp_sq : (A.mulVecLin.restrict
          (fun _ hu ↦ zeroSumSubmodule_invariant hA_symm hA_row hu)) ^ 2 =
          ((K : ℝ) - (lam₁ : ℝ)) • (1 : Module.End ℝ (zeroSumSubmodule V)) := by
        refine sq_restrict_mulVecLin _ fun v hv ↦ ?_
        dsimp only [A]
        rw [h.adjMatrix_sq_eq (R := ℝ), hlam, sub_self, zero_smul, add_zero, Matrix.add_mulVec,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          sum_univ_eq_zero_imp_allOnes_mulVec hv, smul_zero, add_zero]
      obtain ⟨a, b, hab, hroots⟩ := roots_charpoly_of_sq_eq_smul_one hSperp_sq hSperp_splits
      have hparam_eq : (K : ℝ) ^ 2 - (lam₂ : ℝ) * (nVerts : ℝ) = (K : ℝ) - (lam₁ : ℝ) := by
        have hdiff := h.real_param_diff_eq
        rw [hlam, sub_self, zero_mul, add_zero] at hdiff; rw [← hdiff, hlam]
      have hm_pos := h.m_pos
      have hdim_split : Module.finrank ℝ (zeroSumSubmodule V) = m * (n - 1) + (m - 1) := by
        rw [hdim₁, h.card, h.card_eq_mul]
        have hmul : m * n = m * (n - 1) + m := by
          calc m * n = m * ((n - 1) + 1) := by rw [Nat.sub_add_cancel h.n_pos]
            _ = m * (n - 1) + m := by ring
        omega
      have hab' : a + b = m * (n - 1) + (m - 1) := hab.trans hdim_split
      let f₁ := min a (m * (n - 1)); let f₂ := m * (n - 1) - f₁
      let g₁ := a - f₁; let g₂ := b - f₂
      have hf₁_le_a : f₁ ≤ a := min_le_left _ _
      have hf₁_le_mn : f₁ ≤ m * (n - 1) := min_le_right _ _
      have hf₂_le_b : f₂ ≤ b := by dsimp [f₂, f₁]; omega
      refine ⟨f₁, f₂, g₁, g₂, by omega, by omega, ?_⟩
      rw [spectrumMultiset_def]
      change A.charpoly.roots = _
      rw [hA_char, Polynomial.roots_mul hmul_ne, Polynomial.roots_X_sub_C, hroots, hparam_eq,
        ← show f₁ + g₁ = a by omega, ← show f₂ + g₂ = b by omega,
        Multiset.replicate_add, Multiset.replicate_add]
      ac_rfl
  · obtain ⟨f₁, f₂, g₁, g₂, hf, hg, hspec, _⟩ :=
      h.exists_spectrumMultiset_and_ddgQuotientMatrix_roots hlam
    exact ⟨f₁, f₂, g₁, g₂, hf, hg, hspec⟩

/-- When `lam₁ ≠ lam₂` and `(K : ℝ) ^ 2 = lam₂ * nVerts`, the canonical DDG quotient matrix is
constant: `ddgQuotientMatrix G g n = ((K : ℝ) / (m : ℝ)) • AssociationScheme.allOnes ι ℝ`. -/
theorem ddgQuotientMatrix_eq_div_smul_allOnes_of_sq_eq
    (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) (hlam : lam₁ ≠ lam₂)
    (hdisc : (K : ℝ) ^ 2 = (lam₂ : ℝ) * (nVerts : ℝ)) :
    ddgQuotientMatrix G g n = ((K : ℝ) / (m : ℝ)) • AssociationScheme.allOnes ι ℝ := by
  let Q : Matrix ι ι ℝ := ddgQuotientMatrix G g n
  let q : ℝ := (K : ℝ) / (m : ℝ)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.m_pos.ne'
  have htr2 : Matrix.trace (Q ^ 2) = (K : ℝ) ^ 2 := by
    dsimp only [Q]; rw [h.trace_ddgQuotientMatrix_sq hlam h.m_pos h.n_pos, mul_assoc, ← hdisc]; ring
  have hsum_sq : ∑ i : ι, ∑ j : ι, (Q i j) ^ 2 = (K : ℝ) ^ 2 := by
    rw [sum_sq_ddgQuotientMatrix_eq_trace_sq G g n, htr2]
  have hsum_tot : ∑ i : ι, ∑ j : ι, Q i j = (m : ℝ) * (K : ℝ) := by
    dsimp only [Q]
    simp_rw [h.sum_row_ddgQuotientMatrix h.n_pos, Finset.sum_const, Finset.card_univ,
      h.card_groups, nsmul_eq_mul]
  have hdiff_sq : ∑ i : ι, ∑ j : ι, (Q i j - q) ^ 2 = 0 := by
    have hexp : ∑ i : ι, ∑ j : ι, (Q i j - q) ^ 2 =
        (∑ i : ι, ∑ j : ι, (Q i j) ^ 2) - 2 * q * (∑ i : ι, ∑ j : ι, Q i j) +
          (m : ℝ) * (m : ℝ) * q ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, h.card_groups, nsmul_eq_mul]
      have hmul : ∑ i : ι, ∑ j : ι, 2 * Q i j * q = 2 * q * ∑ i : ι, ∑ j : ι, Q i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul]; ring
    rw [hexp, hsum_sq, hsum_tot]; dsimp only [q]; field_simp [hm_ne]; ring
  have hrow0 : ∀ i ∈ (Finset.univ : Finset ι), ∑ j : ι, (Q i j - q) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp hdiff_sq
  ext i j
  have hij0 : (Q i j - q) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hrow0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have hij : Q i j = q := sub_eq_zero.mp (sq_eq_zero_iff.mp hij0)
  dsimp only [Q, q] at hij
  rw [hij, Matrix.smul_apply, AssociationScheme.allOnes_apply, smul_eq_mul, mul_one]

/-- Divisibility specialization of `ddgQuotientMatrix_eq_div_smul_allOnes_of_sq_eq` when `m ∣ K`:
`ddgQuotientMatrix G g n = ((K / m : ℕ) : ℝ) • AssociationScheme.allOnes ι ℝ`. -/
theorem ddgQuotientMatrix_eq_nat_div_smul_allOnes_of_sq_eq
    (h : IsDivisibleDesignGraphWith G g nVerts K lam₁ lam₂ m n) (hlam : lam₁ ≠ lam₂)
    (hdisc : (K : ℝ) ^ 2 = (lam₂ : ℝ) * (nVerts : ℝ)) (hdvd : m ∣ K) :
    ddgQuotientMatrix G g n = ((K / m : ℕ) : ℝ) • AssociationScheme.allOnes ι ℝ := by
  rw [h.ddgQuotientMatrix_eq_div_smul_allOnes_of_sq_eq hlam hdisc,
    Nat.cast_div hdvd (Nat.cast_ne_zero.mpr h.m_pos.ne')]

end IsDivisibleDesignGraphWith

end DDGSpectrum

/-! ### Section 2: Brouwer–Haemers Theorem (Regular Graphs with Three Eigenvalues) -/

section BrouwerHaemers

private lemma exists_nonadj_of_ne_top {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h; push Not at h
  exact hG (by ext u v; exact ⟨fun hadj ↦ hadj.ne, h u v⟩)

private lemma exists_induced_path_three_of_walk {V : Type*} {G : SimpleGraph V} :
    ∀ {n : ℕ} {a b : V} (p : G.Walk a b), p.length = n → a ≠ b → ¬ G.Adj a b →
      ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b p hlen hab hnab
    cases p with
    | nil => exact absurd rfl hab
    | cons h1 q =>
      rename_i v
      cases q with
      | nil => exact absurd h1 hnab
      | cons h2 r =>
        rename_i c
        by_cases hac : a = c
        · subst hac; exact ih r.length (by simp [← hlen]) r rfl hab hnab
        · by_cases hadj : G.Adj a c
          · exact ih (r.length + 1) (by simp [← hlen]) (.cons hadj r) rfl hab hnab
          · exact ⟨a, v, c, h1.ne, h2.ne, hac, h1, h2, hadj⟩

private lemma ne_top_of_hasThreeEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ}
    (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) : G ≠ ⊤ := by
  intro htop; subst htop
  have hne : ∀ θ ∈ (⊤ : SimpleGraph V).spectrumMultiset,
      θ = (Fintype.card V : ℝ) - 1 ∨ θ = -1 := fun θ hθ ↦ by
    obtain ⟨v, hv_ne, hv_mem⟩ :=
      ((⊤ : SimpleGraph V).mem_spectrumMultiset_iff_exists_eigenvector θ).mp hθ
    have htopA : (⊤ : SimpleGraph V).adjMatrix ℝ = AssociationScheme.allOnes V ℝ - 1 := by
      ext x y; by_cases hxy : x = y <;> simp [adjMatrix_apply, hxy]
    have hrow : ∀ x : V, (∑ y : V, v y) - v x = θ * v x := fun x ↦ by
      have hx := congrFun (((⊤ : SimpleGraph V).mem_eigenspace_iff θ v).mp hv_mem) x
      rw [htopA, Matrix.sub_mulVec, Matrix.one_mulVec] at hx
      simpa [Matrix.mulVec, dotProduct] using hx
    by_cases hsum : ∑ y : V, v y = 0
    · obtain ⟨x, hx⟩ := Function.ne_iff.mp hv_ne
      exact Or.inr (mul_right_cancel₀ hx (by linarith [hrow x]))
    · have htot := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ hrow x
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum] at htot
      exact Or.inl (mul_right_cancel₀ hsum (by linarith))
  rcases hne θ₀ h.mem_θ₀ with h0 | h0 <;> rcases hne θ₁ h.mem_θ₁ with h1 | h1 <;>
    rcases hne θ₂ h.mem_θ₂ with h2 | h2 <;> linarith [h.lt_left, h.lt_right]

private lemma adjMatrix_sq_apply_eq_card_commonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) :
    ((G.adjMatrix ℝ) ^ 2) u w = (Fintype.card (G.commonNeighbors u w) : ℝ) := by
  rw [sq, Matrix.mul_apply, ← Set.toFinset_card]
  have heq : (G.commonNeighbors u w).toFinset =
      Finset.univ.filter (fun x : V ↦ G.Adj u x ∧ G.Adj w x) := by
    ext x; simp [mem_commonNeighbors]
  rw [heq, Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hux : G.Adj u x <;> by_cases hwx : G.Adj w x <;>
    simp [adjMatrix_apply, hux, hwx, adj_comm]

/-- **Brouwer–Haemers Theorem (forward direction)**: every `K`-regular connected graph with three
distinct adjacency eigenvalues `θ₀ > θ₁ > θ₂` is strongly regular with parameters
`(Fintype.card V, K, ℓ, μ)` and eigenvalues `θ₀ = K`, `θ₁ = srgEigPos K ℓ μ`, and
`θ₂ = srgEigNeg K ℓ μ`. -/
theorem HasThreeEigenvalues.isSRGWith_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {θ₀ θ₁ θ₂ : ℝ} {K : ℕ}
    (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) (hreg : G.IsRegularOfDegree K) :
    ∃ ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) K ℓ μ ∧
      θ₀ = K ∧ θ₁ = srgEigPos K ℓ μ ∧ θ₂ = srgEigNeg K ℓ μ := by
  obtain ⟨⟨α, hα_pos, hα_eig, hrank, hα_deg⟩, _, _⟩ := h.exists_perron_rank_one
  have hc_eq : ∀ x : V, (α x) ^ 2 = (K : ℝ) + θ₁ * θ₂ := fun x ↦ by rw [hα_deg x, hreg x]
  let c : ℝ := (K : ℝ) + θ₁ * θ₂
  have hα_const : ∀ x : V, α x = Real.sqrt c := fun x ↦ by
    rw [← Real.sqrt_sq (hα_pos x).le, hc_eq x]
  obtain ⟨x₀⟩ := h.connected.nonempty
  have hc_nn : 0 ≤ c := by dsimp only [c]; rw [← hc_eq x₀]; exact sq_nonneg (α x₀)
  have hθ₀ : θ₀ = (K : ℝ) := by
    have h1 := congrFun hα_eig x₀
    rw [show α = Function.const V (Real.sqrt c) from funext hα_const,
      G.adjMatrix_mulVec_const_apply_of_regular hreg] at h1
    simp only [Function.const_apply, Pi.smul_apply, smul_eq_mul] at h1
    exact mul_right_cancel₀ (hα_const x₀ ▸ hα_pos x₀).ne' (by linarith)
  have hvec : Matrix.vecMulVec α α = c • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) := by
    ext u w; simp [Matrix.vecMulVec_apply, hα_const u, hα_const w, Real.mul_self_sqrt hc_nn]
  rw [hvec] at hrank
  obtain ⟨u₀, w₀, huw₀, hnuw₀⟩ := exists_nonadj_of_ne_top (ne_top_of_hasThreeEigenvalues h)
  let μ : ℕ := Fintype.card (G.commonNeighbors u₀ w₀)
  have hnonadj_eq : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
      (Fintype.card (G.commonNeighbors u w) : ℝ) = c := fun u w huw hnuw ↦ by
    have hM := congrArg (fun M : Matrix V V ℝ ↦ M u w) hrank
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one, Matrix.one_apply_ne huw, mul_zero, add_zero, adjMatrix_apply, hnuw,
      ↓reduceIte, sub_zero, adjMatrix_sq_apply_eq_card_commonNeighbors] at hM
    exact hM
  have hμ_real : (μ : ℝ) = c := hnonadj_eq u₀ w₀ huw₀ hnuw₀
  have h3_card : 3 ≤ Fintype.card V := by
    have := h.sum_eigenvalueMultiplicity
    have := h.eigenvalueMultiplicity_θ₁_pos; have := h.eigenvalueMultiplicity_θ₂_pos; omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y₀, hy₀⟩ := exists_ne x₀
  obtain ⟨p⟩ := h.connected x₀ y₀
  obtain ⟨u₁, w₁, huw₁⟩ : ∃ u₁ w₁ : V, G.Adj u₁ w₁ := by
    cases p with | nil => exact absurd rfl hy₀.symm | cons hadj _ => exact ⟨_, _, hadj⟩
  let ℓ : ℕ := Fintype.card (G.commonNeighbors u₁ w₁)
  have hadj_eq : ∀ u w : V, G.Adj u w →
      (Fintype.card (G.commonNeighbors u w) : ℝ) = (μ : ℝ) + θ₁ + θ₂ := fun u w hadj ↦ by
    have hM := congrArg (fun M : Matrix V V ℝ ↦ M u w) hrank
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one, Matrix.one_apply_ne hadj.ne, mul_zero, add_zero, adjMatrix_apply, hadj,
      ↓reduceIte, adjMatrix_sq_apply_eq_card_commonNeighbors] at hM
    linarith [hμ_real]
  have hℓ_real : (ℓ : ℝ) = (μ : ℝ) + θ₁ + θ₂ := hadj_eq u₁ w₁ huw₁
  have hsum : θ₁ + θ₂ = (ℓ : ℝ) - (μ : ℝ) := by linarith
  have hmul : θ₁ * θ₂ = (μ : ℝ) - (K : ℝ) := by dsimp only [c] at hμ_real; linarith
  have hdiff_sq : (θ₁ - θ₂) ^ 2 = srgDiscriminant K ℓ μ := by
    rw [srgDiscriminant_def]
    linear_combination (θ₁ + θ₂ + ((ℓ : ℝ) - (μ : ℝ))) * hsum - 4 * hmul
  have hdiff : θ₁ - θ₂ = Real.sqrt (srgDiscriminant K ℓ μ) := by
    rw [← Real.sqrt_sq (sub_nonneg.mpr h.lt_left.le), hdiff_sq]
  refine ⟨ℓ, μ, ⟨rfl, hreg,
      fun u w hadj ↦ Nat.cast_injective ((hadj_eq u w hadj).trans hℓ_real.symm),
      fun u w huw hnuw ↦ Nat.cast_injective ((hnonadj_eq u w huw hnuw).trans hμ_real.symm)⟩,
    hθ₀, ?_, ?_⟩
  · rw [srgEigPos_def]; linarith
  · rw [srgEigNeg_def]; linarith

/-- **Brouwer–Haemers Theorem (iff characterization)**: a connected non-complete `K`-regular finite
simple graph is strongly regular for some `(ℓ, μ)` if and only if it has three distinct adjacency
eigenvalues. -/
theorem isSRGWith_iff_exists_hasThreeEigenvalues_of_connected {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ} (hconn : G.Connected)
    (hntop : G ≠ ⊤) (hreg : G.IsRegularOfDegree K) :
    (∃ ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) K ℓ μ) ↔
      ∃ θ₀ θ₁ θ₂ : ℝ, G.HasThreeEigenvalues θ₀ θ₁ θ₂ := by
  constructor
  · rintro ⟨ℓ, μ, hSRG⟩
    obtain ⟨a, b, hab, hnab⟩ := exists_nonadj_of_ne_top hntop
    obtain ⟨p⟩ := hconn a b
    obtain ⟨u, w, x, _, _, hux, huw, hwx, hnux⟩ :=
      exists_induced_path_three_of_walk p rfl hab hnab
    have hμ : 0 < μ := by
      have hpos : 0 < Fintype.card (G.commonNeighbors u x) :=
        Fintype.card_pos_iff.mpr ⟨⟨w, huw, hwx.symm⟩⟩
      rwa [hSRG.of_not_adj hux hnux] at hpos
    have hkn : K + 1 < Fintype.card V := by
      have hsub : G.neighborFinset a ⊆ Finset.univ \ {a, b} := fun z hz ↦ by
        rw [mem_neighborFinset] at hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun hza ↦ G.ne_of_adj hz hza.symm, fun hzb ↦ hnab (hzb ▸ hz)⟩
      have hcard_le : (G.neighborFinset a).card ≤ Fintype.card V - 2 := by
        have hs := Finset.card_le_card hsub
        rwa [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair hab] at hs
      have htwo_le : 2 ≤ Fintype.card V := by
        calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
          _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card V := Finset.card_univ
      rw [card_neighborFinset_eq_degree, hreg a] at hcard_le; omega
    exact ⟨K, srgEigPos K ℓ μ, srgEigNeg K ℓ μ, hSRG.hasThreeEigenvalues hμ hkn⟩
  · rintro ⟨θ₀, θ₁, θ₂, hthree⟩
    obtain ⟨ℓ, μ, hSRG, _⟩ := HasThreeEigenvalues.isSRGWith_of_isRegularOfDegree hthree hreg
    exact ⟨ℓ, μ, hSRG⟩

end BrouwerHaemers

/-! ### Section 3: Connected Strongly Regular Proper DDGs and Strictness `c < g` -/

section ConnectedSRGProperDDG

/-- Every connected proper divisible design graph that is also strongly regular with parameters
`(nVerts, K, ℓ, μ)` equals the complete multipartite graph `SimpleGraph.completeMultipartite g`,
with `lam₁ = K`, `μ = K`, and `lam₂ = ℓ`. -/
theorem IsProperDDG.eq_completeMultipartite_of_isSRGWith {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → ι}
    {nVerts K lam₁ lam₂ m n ℓ μ : ℕ}
    (hP : IsProperDDG G g nVerts K lam₁ lam₂ m n) (hconn : G.Connected)
    (hSRG : G.IsSRGWith nVerts K ℓ μ) :
    G = completeMultipartite g ∧ lam₁ = K ∧ μ = K ∧ lam₂ = ℓ := by
  classical
  rcases isProperDDG_iff.mp hP with ⟨hDDG, hm, hn, hlam⟩
  obtain ⟨i₀⟩ :=
    Fintype.card_pos_iff.mp (hDDG.card_groups.symm ▸ hDDG.m_pos : 0 < Fintype.card ι)
  obtain ⟨u₀, hu₀, w₀, hw₀, huw₀⟩ := Finset.one_lt_card.mp
    (by rw [hDDG.card_fiber i₀]; exact hn : 1 < (Finset.univ.filter fun v : V ↦ g v = i₀).card)
  have hgu₀ : g u₀ = i₀ := (Finset.mem_filter.mp hu₀).2
  have hgw₀ : g w₀ = i₀ := (Finset.mem_filter.mp hw₀).2
  have hlam₁_cases : lam₁ = ℓ ∨ lam₁ = μ := by
    rw [← hDDG.same_group u₀ w₀ huw₀ (hgu₀.trans hgw₀.symm)]
    by_cases hadj : G.Adj u₀ w₀
    · exact Or.inl (hSRG.of_adj u₀ w₀ hadj)
    · exact Or.inr (hSRG.of_not_adj huw₀ hadj)
  obtain ⟨i₁, i₂, hi₁₂⟩ :=
    Fintype.one_lt_card_iff.mp (hDDG.card_groups.symm ▸ hm : 1 < Fintype.card ι)
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp
    (by rw [hDDG.card_fiber i₁]; exact hDDG.n_pos :
      0 < (Finset.univ.filter fun v : V ↦ g v = i₁).card)
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp
    (by rw [hDDG.card_fiber i₂]; exact hDDG.n_pos :
      0 < (Finset.univ.filter fun v : V ↦ g v = i₂).card)
  have hgne₁ : g u₁ ≠ g w₁ := by
    rw [(Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hw₁).2]; exact hi₁₂
  have hlam₂_cases : lam₂ = ℓ ∨ lam₂ = μ := by
    rw [← hDDG.diff_group u₁ w₁ hgne₁]
    by_cases hadj : G.Adj u₁ w₁
    · exact Or.inl (hSRG.of_adj u₁ w₁ hadj)
    · exact Or.inr (hSRG.of_not_adj (fun hEq ↦ hgne₁ (congrArg g hEq)) hadj)
  have hℓμ : ℓ ≠ μ := fun hEq ↦ by
    rcases hlam₁_cases with h1 | h1 <;> rcases hlam₂_cases with h2 | h2 <;>
      exact hlam (by simp [h1, h2, hEq])
  have hpair : lam₁ = μ ∧ lam₂ = ℓ := by
    rcases hlam₁_cases with h1 | h1 <;> rcases hlam₂_cases with h2 | h2
    · exact absurd (h1.trans h2.symm) hlam
    · exfalso
      have hadj_same : ∀ x y : V, G.Adj x y → g x = g y := fun x y hxy ↦ by
        by_contra hgne
        exact hℓμ (((hDDG.diff_group x y hgne).symm.trans (hSRG.of_adj x y hxy)).symm.trans h2)
      have hreach_same : ∀ {x y : V}, G.Walk x y → g x = g y := fun p ↦ by
        induction p with | nil => rfl | cons hadj _ ih => exact (hadj_same _ _ hadj).trans ih
      obtain ⟨p⟩ := hconn u₁ w₁
      exact hgne₁ (hreach_same p)
    · exact ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hlam
  have hG_eq : G = completeMultipartite g := by
    ext u w; rw [completeMultipartite_adj]
    refine ⟨fun hadj hg ↦ hℓμ
        (((hDDG.same_group u w (G.ne_of_adj hadj) hg).symm.trans
          (hSRG.of_adj u w hadj)).symm.trans hpair.1),
      fun hg ↦ ?_⟩
    by_contra hnadj
    exact hℓμ (hpair.2.symm.trans
      ((hDDG.diff_group u w hg).symm.trans
        (hSRG.of_not_adj (fun hEq ↦ hg (congrArg g hEq)) hnadj)))
  have hcn_eq : G.commonNeighbors u₀ w₀ = G.neighborSet u₀ := by
    ext x
    simp only [mem_commonNeighbors, mem_neighborSet, hG_eq, completeMultipartite_adj,
      hgu₀.trans hgw₀.symm, and_self]
  have hequiv : G.commonNeighbors u₀ w₀ ≃ G.neighborSet u₀ :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hcn_eq ▸ hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, hcn_eq.symm ▸ hx⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hlam₁_eq : lam₁ = K := by
    rw [← hDDG.same_group u₀ w₀ huw₀ (hgu₀.trans hgw₀.symm), Fintype.card_congr hequiv,
      card_neighborSet_eq_degree, hDDG.regular u₀]
  exact ⟨hG_eq, hlam₁_eq, hpair.1.symm.trans hlam₁_eq, hpair.2⟩

/-- Characteristic polynomial of the complete multipartite graph
`SimpleGraph.completeMultipartite g` over any field `F` in which `m, n ≠ 0`. -/
theorem charpoly_adjMatrix_completeMultipartite {V ι F : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [Field F] {g : V → ι}
    [DecidableRel (completeMultipartite g).Adj] {m n : ℕ} (hm : Fintype.card ι = m)
    (hfib : ∀ i : ι, (Finset.univ.filter fun v : V ↦ g v = i).card = n)
    (hmF : (m : F) ≠ 0) (hnF : (n : F) ≠ 0) :
    ((completeMultipartite g).adjMatrix F).charpoly =
      (Polynomial.X - Polynomial.C (((m : F) - 1) * n)) *
        (Polynomial.X - Polynomial.C (-(n : F))) ^ (m - 1) *
        (Polynomial.X - Polynomial.C (0 : F)) ^ (m * (n - 1)) := by
  have hadj : (completeMultipartite g).adjMatrix F =
      (0 : F) • (1 : Matrix V V F) + (-1 : F) • Matrix.groupBlockMatrix g F +
        (1 : F) • AssociationScheme.allOnes V F := by
    rw [adjMatrix_completeMultipartite g F]; ext u w
    simp [Matrix.sub_apply, Matrix.add_apply]; ring
  rw [hadj, Matrix.charpoly_linearComb_one_groupBlockMatrix_allOnes hm hfib hmF hnF 0 (-1) 1,
    show (0 : F) + (n : F) * (-1) + (m : F) * (n : F) * 1 = ((m : F) - 1) * n by ring,
    show (0 : F) + (n : F) * (-1) = -(n : F) by ring]

/-- Every real adjacency eigenvalue of `SimpleGraph.completeMultipartite g` (`m ≠ 0`, `n ≠ 0`) lies
in `{((m : ℝ) - 1) * n, -(n : ℝ), 0}`. -/
theorem mem_spectrumMultiset_completeMultipartite {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {g : V → ι} [DecidableRel (completeMultipartite g).Adj]
    {m n : ℕ} (hm : Fintype.card ι = m)
    (hfib : ∀ i : ι, (Finset.univ.filter fun v : V ↦ g v = i).card = n)
    (hm0 : m ≠ 0) (hn0 : n ≠ 0) {θ : ℝ}
    (hθ : θ ∈ (completeMultipartite g).spectrumMultiset) :
    θ = ((m : ℝ) - 1) * n ∨ θ = -(n : ℝ) ∨ θ = 0 := by
  have heval := (mem_spectrumMultiset_iff_eval_charpoly_eq_zero _ θ).mp hθ
  rw [charpoly_adjMatrix_completeMultipartite hm hfib (Nat.cast_ne_zero.mpr hm0)
    (Nat.cast_ne_zero.mpr hn0)] at heval
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff', sub_eq_zero] at heval
  rcases heval with (h1 | ⟨h2, _⟩) | ⟨h3, _⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

private lemma srgEigNeg_three_zero_one_eq : srgEigNeg 3 0 1 = -((2 : ℕ) : ℝ) := by
  have hdisc : srgDiscriminant 3 0 1 = 9 := by rw [srgDiscriminant_def]; norm_num
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [srgEigNeg_def, hdisc, hsqrt9]; norm_num

/-- **Strictness `c < g` for primitive SRGs with a Hoffman coclique whose complement induces a
proper DDG**: `C.card < G.eigenvalueMultiplicity (srgEigNeg k ℓ μ)`. -/
theorem card_lt_eigenvalueMultiplicity_neg_of_isHoffmanCoclique_of_isProperDDG {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}
    (hP : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C)
    {g : ↥(Cᶜ : Set V) → ι} {nVerts K lam₁ lam₂ m n : ℕ}
    (hΔ : IsProperDDG (G.induce (Cᶜ : Set V)) g nVerts K lam₁ lam₂ m n) :
    C.card < G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) := by
  rcases (isProperDDG_iff.mp hΔ) with ⟨hDDG, hm, hn, hlam⟩
  by_cases hpet : (v, k, ℓ, μ) = (10, 3, 0, 1)
  · rcases hpet with ⟨rfl, rfl, rfl, rfl⟩
    have hreg :=
      induce_compl_isRegularOfDegree_of_isHoffmanCoclique hP hC srgEigNeg_three_zero_one_eq
    obtain ⟨x₀, hx₀⟩ := hC.nonempty_compl
    let x : ↥(Cᶜ : Set V) := ⟨x₀, Finset.mem_coe.not.mpr (Finset.mem_compl.mp hx₀)⟩
    have hK1 : K = 1 := (hDDG.regular x).symm.trans (hreg x)
    have hcn0 : ∀ u w : ↥(Cᶜ : Set V), u ≠ w →
        Fintype.card ((G.induce (Cᶜ : Set V)).commonNeighbors u w) = 0 := fun u w huw ↦ by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨z, hz⟩ ↦ ?_⟩
      rw [mem_commonNeighbors] at hz
      have hsub : ({u, w} : Finset ↥(Cᶜ : Set V)) ⊆
          (G.induce (Cᶜ : Set V)).neighborFinset z := fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (mem_neighborFinset _ _ _).mpr hz.1.symm
        · rw [Finset.mem_singleton.mp hy]; exact (mem_neighborFinset _ _ _).mpr hz.2.symm
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair huw, card_neighborFinset_eq_degree, hDDG.regular z, hK1] at hle; omega
    obtain ⟨i₀⟩ :=
      Fintype.card_pos_iff.mp (hDDG.card_groups.symm ▸ hDDG.m_pos : 0 < Fintype.card ι)
    obtain ⟨u₀, hu₀, w₀, hw₀, huw₀⟩ := Finset.one_lt_card.mp
      (by rw [hDDG.card_fiber i₀]; exact hn : 1 < (Finset.univ.filter fun y ↦ g y = i₀).card)
    have hlam₁ : lam₁ = 0 := by
      rw [← hDDG.same_group u₀ w₀ huw₀
        ((Finset.mem_filter.mp hu₀).2.trans (Finset.mem_filter.mp hw₀).2.symm)]
      exact hcn0 u₀ w₀ huw₀
    obtain ⟨i₁, i₂, hi₁₂⟩ :=
      Fintype.one_lt_card_iff.mp (hDDG.card_groups.symm ▸ hm : 1 < Fintype.card ι)
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp
      (by rw [hDDG.card_fiber i₁]; exact hDDG.n_pos :
        0 < (Finset.univ.filter fun y ↦ g y = i₁).card)
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp
      (by rw [hDDG.card_fiber i₂]; exact hDDG.n_pos :
        0 < (Finset.univ.filter fun y ↦ g y = i₂).card)
    have hgne : g u₁ ≠ g w₁ := by
      rw [(Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hw₁).2]; exact hi₁₂
    have hlam₂ : lam₂ = 0 := by
      rw [← hDDG.diff_group u₁ w₁ hgne]; exact hcn0 u₁ w₁ (fun hEq ↦ hgne (congrArg g hEq))
    exact absurd (hlam₁.trans hlam₂.symm) hlam
  · refine lt_of_le_of_ne (card_le_eigenvalueMultiplicity_neg_of_isHoffmanCoclique hP hC)
        fun hcg ↦ ?_
    let Δ := G.induce (Cᶜ : Set V)
    let r : ℝ := srgEigPos k ℓ μ
    let s : ℝ := srgEigNeg k ℓ μ
    have hconnΔ : Δ.Connected := induce_compl_connected_of_ne hP hC hpet
    have hr_lt : r < (k : ℝ) + s := srgEigPos_lt_add_srgEigNeg_of_ne hP hC hpet
    have hr_pos : 0 < r := hP.srgEigPos_pos
    have hs_lt : s < -1 := hP.srgEigNeg_lt_neg_one
    have hspec := induce_compl_spectrumMultiset_of_isHoffmanCoclique hP hC
    rw [← hcg, Nat.sub_self, Multiset.replicate_zero, add_zero] at hspec
    have hc_le_f := card_le_eigenvalueMultiplicity_pos_of_isHoffmanCoclique hP hC
    have hc2 := two_le_card_of_isHoffmanCoclique hP hC
    have hthree : Δ.HasThreeEigenvalues ((k : ℝ) + s) r (r + s) := by
      refine ⟨hconnΔ, by linarith, hr_lt, ?_, ?_, ?_, ?_⟩
      · intro θ hθ
        change θ ∈ (G.induce (Cᶜ : Set V)).spectrumMultiset at hθ
        rw [hspec] at hθ
        rcases Multiset.mem_add.mp hθ with h12 | h3
        · rcases Multiset.mem_add.mp h12 with h1 | h2
          · rw [Multiset.mem_singleton] at h1; exact Or.inl h1
          · exact Or.inr (Or.inl (Multiset.mem_replicate.mp h2).2)
        · exact Or.inr (Or.inr (Multiset.mem_replicate.mp h3).2)
      · change (k : ℝ) + s ∈ (G.induce (Cᶜ : Set V)).spectrumMultiset
        rw [hspec]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_singleton_self _))))
      · change r ∈ (G.induce (Cᶜ : Set V)).spectrumMultiset
        rw [hspec]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
      · change r + s ∈ (G.induce (Cᶜ : Set V)).spectrumMultiset
        rw [hspec]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    obtain ⟨ℓ', μ', hSRG, _⟩ :=
      HasThreeEigenvalues.isSRGWith_of_isRegularOfDegree hthree hDDG.regular
    rw [hDDG.card] at hSRG
    obtain ⟨hΔ_eq, -⟩ := hΔ.eq_completeMultipartite_of_isSRGWith hconnΔ hSRG
    obtain ⟨sNat, _, hs_eq⟩ := exists_nat_srgEigNeg_of_isHoffmanCoclique hP hC
    have hsNat_lt : sNat < k := nat_srgEigNeg_lt_k_of_isHoffmanCoclique hP hC hs_eq
    have hreg_sNat := induce_compl_isRegularOfDegree_of_isHoffmanCoclique hP hC hs_eq
    obtain ⟨x₀, hx₀⟩ := hC.nonempty_compl
    let x : ↥(Cᶜ : Set V) := ⟨x₀, Finset.mem_coe.not.mpr (Finset.mem_compl.mp hx₀)⟩
    have hK_eq : (K : ℝ) = (k : ℝ) + s := by
      have hnat : K = k - sNat := (hDDG.regular x).symm.trans (hreg_sNat x)
      rw [hnat, Nat.cast_sub hsNat_lt.le]; linarith [hs_eq]
    have hdeg_cm : Δ.degree x = (completeMultipartite g).degree x := by
      rw [← Δ.card_neighborFinset_eq_degree,
        ← (completeMultipartite g).card_neighborFinset_eq_degree]
      congr 1; ext y; simp only [mem_neighborFinset]
      change (G.induce (Cᶜ : Set V)).Adj x y ↔ (completeMultipartite g).Adj x y; rw [hΔ_eq]
    have hK_cm : K = (m - 1) * n := by
      have hdeg := degree_completeMultipartite (g := g) (x := x) (hDDG.card_fiber (g x))
      have hcardV : Fintype.card ↥(Cᶜ : Set V) = m * n := by rw [hDDG.card, hDDG.card_eq_mul]
      rw [← hdeg_cm, hDDG.regular x, hcardV] at hdeg
      calc K = m * n - n := hdeg
        _ = (m - 1) * n := by rw [Nat.sub_mul, one_mul]
    have hK_real : (K : ℝ) = ((m : ℝ) - 1) * n := by
      rw [hK_cm, Nat.cast_mul, Nat.cast_sub hDDG.m_pos, Nat.cast_one]
    have hadj_mat : Δ.adjMatrix ℝ = (completeMultipartite g).adjMatrix ℝ := by
      ext u w
      have hiff : Δ.Adj u w ↔ (completeMultipartite g).Adj u w := by
        change (G.induce (Cᶜ : Set V)).Adj u w ↔ (completeMultipartite g).Adj u w; rw [hΔ_eq]
      simp only [adjMatrix_apply, hiff]
    have hr_mem : r ∈ (completeMultipartite g).spectrumMultiset := by
      have hr0 : r ∈ Δ.spectrumMultiset := hthree.mem_θ₁
      rwa [spectrumMultiset_def, hadj_mat, ← spectrumMultiset_def] at hr0
    rcases mem_spectrumMultiset_completeMultipartite hDDG.card_groups hDDG.card_fiber
        hDDG.m_pos.ne' hDDG.n_pos.ne' hr_mem with h1 | h2 | h3
    · linarith
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hDDG.n_pos; linarith
    · linarith

/-- Whenever the complement of a Hoffman coclique `C` in a primitive strongly regular graph `G`
induces a proper divisible design graph, `G.induce (Cᶜ : Set V)` is connected. -/
theorem induce_compl_connected_of_isProperDDG {V ι : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k ℓ μ : ℕ} (hP : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C)
    {g : ↥(Cᶜ : Set V) → ι} {nVerts K lam₁ lam₂ m n : ℕ}
    (hΔ : IsProperDDG (G.induce (Cᶜ : Set V)) g nVerts K lam₁ lam₂ m n) :
    (G.induce (Cᶜ : Set V)).Connected :=
  induce_compl_connected_of_lt hP hC
    (card_lt_eigenvalueMultiplicity_neg_of_isHoffmanCoclique_of_isProperDDG hP hC hΔ)

/-- Whenever the complement of a Hoffman coclique `C` in a primitive strongly regular graph `G`
induces a proper divisible design graph, `G.induce (Cᶜ : Set V)` has precisely four distinct
adjacency eigenvalues `k + s > r > r + s > s`. -/
theorem induce_compl_four_eigs_of_isProperDDG {V ι : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k ℓ μ : ℕ} (hP : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C)
    {g : ↥(Cᶜ : Set V) → ι} {nVerts K lam₁ lam₂ m n : ℕ}
    (hΔ : IsProperDDG (G.induce (Cᶜ : Set V)) g nVerts K lam₁ lam₂ m n) :
    (G.induce (Cᶜ : Set V)).spectrumMultiset.toFinset =
        {(k : ℝ) + srgEigNeg k ℓ μ, srgEigPos k ℓ μ,
          srgEigPos k ℓ μ + srgEigNeg k ℓ μ, srgEigNeg k ℓ μ} ∧
      (G.induce (Cᶜ : Set V)).spectrumMultiset.toFinset.card = 4 :=
  induce_compl_four_eigs_of_lt hP hC
    (card_lt_eigenvalueMultiplicity_neg_of_isHoffmanCoclique_of_isProperDDG hP hC hΔ)

end ConnectedSRGProperDDG

/-! ### Section 4: Concrete `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

private lemma ddgQuotientMatrix_cycleGraph_six_eq :
    let g : Fin 6 → Fin 2 := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
    ddgQuotientMatrix (cycleGraph 6) g 3 = Matrix.of ![![(0 : ℝ), 2], ![2, 0]] := by
  intro g
  have hsum : ∀ i j : Fin 2,
      (∑ x ∈ Finset.univ.filter (fun v : Fin 6 ↦ g v = i),
        ∑ y ∈ Finset.univ.filter (fun v : Fin 6 ↦ g v = j),
          if (cycleGraph 6).Adj x y then (1 : ℕ) else 0) = if i = j then 0 else 6 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  ext i j
  rw [ddgQuotientMatrix_apply]
  have hcast :
      (∑ x ∈ Finset.univ.filter (fun v : Fin 6 ↦ g v = i),
        ∑ y ∈ Finset.univ.filter (fun v : Fin 6 ↦ g v = j),
          (cycleGraph 6).adjMatrix ℝ x y) = ((if i = j then 0 else 6 : ℕ) : ℝ) := by
    rw [← hsum i j]; push_cast; simp [adjMatrix_apply]
  rw [hcast]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Positive spectral and quotient-matrix example on `cycleGraph 6` (`(6, 2, 1, 0; 2, 3)`):
the canonical quotient matrix is `Matrix.of ![![0, 2], ![2, 0]]` with roots `{2, -2}`, and
`(cycleGraph 6).spectrumMultiset` has `f₁ = 2, f₂ = 2, g₁ = 0, g₂ = 1`. -/
theorem ddgQuotientMatrix_cycleGraph_six :
    let g : Fin 6 → Fin 2 := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
    ddgQuotientMatrix (cycleGraph 6) g 3 = Matrix.of ![![(0 : ℝ), 2], ![2, 0]] ∧
      (ddgQuotientMatrix (cycleGraph 6) g 3).charpoly.roots = {2, -2} ∧
      (cycleGraph 6).spectrumMultiset =
        {(2 : ℝ)} + Multiset.replicate 2 (1 : ℝ) + Multiset.replicate 2 (-1 : ℝ) +
          Multiset.replicate 1 (-2 : ℝ) := by
  intro g
  have hddg := isDivisibleDesignGraphWith_cycleGraph_six
  have hQ : ddgQuotientMatrix (cycleGraph 6) g 3 = Matrix.of ![![(0 : ℝ), 2], ![2, 0]] :=
    ddgQuotientMatrix_cycleGraph_six_eq
  have hQ_char : (ddgQuotientMatrix (cycleGraph 6) g 3).charpoly =
      (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C (-2 : ℝ)) := by
    have h4 : Polynomial.C (2 : ℝ) * Polynomial.C (2 : ℝ) = Polynomial.C (4 : ℝ) := by
      rw [← map_mul]; norm_num
    have hmul : (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C (-2 : ℝ)) =
        Polynomial.X ^ 2 - Polynomial.C (4 : ℝ) := by
      rw [map_neg, sub_neg_eq_add]; linear_combination -h4
    rw [hmul, hQ, Matrix.charpoly_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.trace_fin_two,
      Matrix.det_fin_two, add_zero, zero_mul, sub_zero, map_zero]
    rw [show (0 : ℝ) - 2 * 2 = -4 by norm_num, map_neg, sub_eq_add_neg]
  have hQ_roots : (ddgQuotientMatrix (cycleGraph 6) g 3).charpoly.roots = {2, -2} := by
    rw [hQ_char, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  obtain ⟨f₁, f₂, g₁, g₂, hf, hg, hspec, hQr, -⟩ :=
    hddg.exists_spectrumMultiset_and_ddgQuotientMatrix_roots (by decide : 1 ≠ 0)
  have hsqrt1 : Real.sqrt (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 1 := by norm_num
  have hsqrt4 : Real.sqrt (((2 : ℕ) : ℝ) ^ 2 - ((0 : ℕ) : ℝ) * ((6 : ℕ) : ℝ)) = 2 := by
    rw [show ((2 : ℕ) : ℝ) ^ 2 - ((0 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt1, hsqrt4] at hspec
  rw [hsqrt4, hQ_roots] at hQr
  have hg1 : g₁ = 0 := by
    have hcnt := congrArg (Multiset.count (2 : ℝ)) hQr
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_add,
      Multiset.count_singleton, Multiset.count_replicate, Nat.cast_ofNat,
      show (2 : ℝ) ≠ -2 by norm_num, show (-2 : ℝ) ≠ 2 by norm_num, ↓reduceIte] at hcnt
    omega
  have hg2 : g₂ = 1 := by omega
  rw [hg1, hg2, Multiset.replicate_zero, add_zero] at hspec
  have hsum0 : (cycleGraph 6).spectrumMultiset.sum = 0 := by
    rw [spectrumMultiset_eq_map_adjEigenvalues]
    exact (cycleGraph 6).sum_adjEigenvalues_eq_zero
  rw [hspec] at hsum0
  simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate,
    nsmul_eq_mul] at hsum0
  norm_num at hsum0
  have hf12 : f₁ = 2 ∧ f₂ = 2 := by
    have hnat : f₁ = f₂ := Nat.cast_injective (by linarith : (f₁ : ℝ) = f₂)
    omega
  rw [hf12.1, hf12.2] at hspec
  exact ⟨hQ, hQ_roots, hspec⟩

/-- Negative example: `cycleGraph 6` has four distinct adjacency eigenvalues `{2, 1, -1, -2}` and
therefore does not have three distinct eigenvalues. -/
theorem not_hasThreeEigenvalues_cycleGraph_six (θ₀ θ₁ θ₂ : ℝ) :
    ¬ (cycleGraph 6).HasThreeEigenvalues θ₀ θ₁ θ₂ := by
  intro h
  have hspec := ddgQuotientMatrix_cycleGraph_six.2.2
  have hmem : ∀ θ ∈ ({2, 1, -1, -2} : Finset ℝ), θ ∈ (cycleGraph 6).spectrumMultiset := by
    intro θ hθ
    rw [hspec]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl | rfl | rfl
    · simp
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
        (Or.inr (Multiset.mem_replicate.mpr ⟨by decide, rfl⟩))))))
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_replicate.mpr ⟨by decide, rfl⟩))))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by decide, rfl⟩))
  rcases h.mem_spectrum_imp 2 (hmem 2 (by simp)) with h0 | h0 | h0 <;>
    rcases h.mem_spectrum_imp 1 (hmem 1 (by simp)) with h1 | h1 | h1 <;>
    rcases h.mem_spectrum_imp (-1) (hmem (-1) (by simp)) with h2 | h2 | h2 <;>
    rcases h.mem_spectrum_imp (-2) (hmem (-2) (by simp)) with h3 | h3 | h3 <;>
    linarith [h.lt_left, h.lt_right]

private theorem cycleGraph_four_properDDG_completeMultipartite_witness :
    let g : Fin 4 → Fin 2 := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
    IsProperDDG (cycleGraph 4) g 4 2 2 0 2 2 ∧
      cycleGraph 4 = completeMultipartite g ∧
      (cycleGraph 4).IsSRGWith 4 2 0 2 ∧
      (cycleGraph 4).spectrumMultiset = {2, 0, 0, -2} := by
  intro g
  have hP : IsProperDDG (cycleGraph 4) g 4 2 2 0 2 2 :=
    ⟨isDivisibleDesignGraphWith_cycleGraph_four, by decide⟩
  have hSRG : (cycleGraph 4).IsSRGWith 4 2 0 2 := isSRGWith_cycleGraph_four
  have hconn : (cycleGraph 4).Connected := hSRG.connected (by decide) (by decide)
  obtain ⟨hcm, _⟩ := hP.eq_completeMultipartite_of_isSRGWith hconn hSRG
  have hchar : ((cycleGraph 4).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X + Polynomial.C (2 : ℝ)) *
        Polynomial.X ^ 2 := by
    have hadj : (cycleGraph 4).adjMatrix ℝ = (completeMultipartite g).adjMatrix ℝ := by
      ext u w
      have hiff : (cycleGraph 4).Adj u w ↔ (completeMultipartite g).Adj u w := by rw [hcm]
      simp only [adjMatrix_apply, hiff]
    rw [hadj]
    have hpoly := charpoly_adjMatrix_completeMultipartite (V := Fin 4) (ι := Fin 2) (F := ℝ)
      (g := g) (Fintype.card_fin 2) hP.1.card_fiber (by norm_num) (by norm_num)
    norm_num at hpoly; exact hpoly
  have hspec : (cycleGraph 4).spectrumMultiset = {2, 0, 0, -2} := by
    rw [spectrumMultiset_def, hchar]
    have hne1 : Polynomial.X - Polynomial.C (2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hne2 : Polynomial.X + Polynomial.C (2 : ℝ) ≠ 0 := Polynomial.X_add_C_ne_zero _
    have hne3 : (Polynomial.X : ℝ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
      Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
      Polynomial.roots_X_add_C, Polynomial.roots_pow, Polynomial.roots_X]
    simp only [Multiset.nsmul_singleton, Multiset.replicate_succ, Multiset.replicate_zero,
      add_zero, ← Multiset.singleton_add, Multiset.insert_eq_cons]
    ac_rfl
  exact ⟨hP, hcm, hSRG, hspec⟩

private def cycleSixIsoRookCompl :
    cycleGraph 6 ≃g
      ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).induce
        (({(0, 0), (1, 1), (2, 2)} : Finset (Fin 3 × Fin 3))ᶜ : Set (Fin 3 × Fin 3)) where
  toFun i :=
    let pts : Fin 6 → Fin 3 × Fin 3 := ![(0, 1), (2, 1), (2, 0), (1, 0), (1, 2), (0, 2)]
    ⟨pts i, by fin_cases i <;> decide⟩
  invFun p :=
    match p.1 with
    | (0, 1) => 0
    | (2, 1) => 1
    | (2, 0) => 2
    | (1, 0) => 3
    | (1, 2) => 4
    | (0, 2) => 5
    | (0, 0) | (1, 1) | (2, 2) => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hp⟩
    fin_cases a <;> fin_cases b
    · exact absurd (by decide) hp
    · rfl
    · rfl
    · rfl
    · exact absurd (by decide) hp
    · rfl
    · rfl
    · rfl
    · exact absurd (by decide) hp
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

private theorem induce_compl_top_fin_three_boxProd_isProperDDG_witness :
    let G : SimpleGraph (Fin 3 × Fin 3) := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))
    let C : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
    let g : ↥(Cᶜ : Set (Fin 3 × Fin 3)) → Fin 2 :=
      fun p ↦ if (p.1.1.1 + 1) % 3 = p.1.2.1 then 0 else 1
    Nonempty (cycleGraph 6 ≃g G.induce (Cᶜ : Set (Fin 3 × Fin 3))) ∧
      IsProperDDG (G.induce (Cᶜ : Set (Fin 3 × Fin 3))) g 6 2 1 0 2 3 ∧
      C.card < G.eigenvalueMultiplicity (srgEigNeg 4 1 2) := by
  intro G C g
  have hcomp : (g ∘ cycleSixIsoRookCompl) =
      (fun i : Fin 6 ↦ (⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) := by
    ext i; fin_cases i <;> decide
  have hΔ : IsProperDDG (G.induce (Cᶜ : Set (Fin 3 × Fin 3))) g 6 2 1 0 2 3 := by
    refine (PaperLib.SimpleGraph.Iso.isProperDDG_iff cycleSixIsoRookCompl g).mp ?_
    rw [hcomp]; exact isProperDDG_cycleGraph_six
  exact ⟨⟨cycleSixIsoRookCompl⟩, hΔ,
    card_lt_eigenvalueMultiplicity_neg_of_isHoffmanCoclique_of_isProperDDG
      isPrimitiveSRG_top_fin_three_boxProd isHoffmanCoclique_top_fin_three_boxProd hΔ⟩

/-- Sharpness example on the Petersen graph `kneserGraph (Fin 5) 2`: the `4`-star Hoffman
coclique `C` has `c = 4 = g`, so its induced complement cannot be a proper DDG for any group
partition and parameters. -/
theorem not_isProperDDG_induce_compl_kneserGraph_fin_five_two :
    let G := kneserGraph (Fin 5) 2
    let C : Finset {s : Finset (Fin 5) // s.card = 2} :=
      Finset.univ.filter fun s ↦ (0 : Fin 5) ∈ s.1
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (g : ↥(Cᶜ : Set {s : Finset (Fin 5) // s.card = 2}) → ι)
      (nVerts K lam₁ lam₂ m n : ℕ),
      ¬ IsProperDDG (G.induce (Cᶜ : Set {s : Finset (Fin 5) // s.card = 2}))
        g nVerts K lam₁ lam₂ m n := by
  intro G C ι _ _ g nVerts K lam₁ lam₂ m n hΔ
  let _hne : Nonempty {s : Finset (Fin 5) // s.card = 2} := ⟨⟨{0, 1}, by decide⟩⟩
  have hw := not_connected_induce_compl_kneserGraph_fin_five_two
  have hlt := card_lt_eigenvalueMultiplicity_neg_of_isHoffmanCoclique_of_isProperDDG
    isPrimitiveSRG_kneserGraph_fin_five_two isHoffmanCoclique_kneserGraph_fin_five_two hΔ
  omega

end Witnesses

end PaperLib.SimpleGraph
