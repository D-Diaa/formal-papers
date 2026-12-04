/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.TwoWeightGraph

/-!
# Converse Calderbank–Kantor Theorem and Concrete Two-Weight Code Graph Witnesses

Develops the converse of Calderbank and Kantor's correspondence between projective two-weight
linear codes over finite fields and strongly regular Cayley-type difference graphs, together with
concrete positive and negative witnesses, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Converse Calderbank–Kantor theorem (`Matrix.isSRGWith_codeGraph_mu_pos`,
   `Matrix.exists_two_weight_of_isSRGWith_codeGraph`)**:
   whenever `G.codeGraph` is strongly regular with parameters `(N, K, λ, μ)` satisfying `0 < K`
   and `K + 1 < N` (for a projective code with full-row-rank generator matrix `G`), proves `0 < μ`
   and recovers two distinct nonzero weights `0 < w₁ < w₂` both attained in `C`.
2. **Concrete `[Nontrivial]` witnesses**:
   - Positive: the `[4, 3, 2]_2` single-parity-check (even-weight) binary code yields
     `SRG(8, 4, 0, 4)`, connected and explicitly isomorphic to `K_{4, 4}`.
   - Negative / sharpness: the `[3, 3, 1]_2` full binary code (`G = I₃`) has three nonzero weights
     `{1, 2, 3}`, and `G.codeGraph` is the `3`-regular `3`-cube `Q₃`, which is not strongly regular
     for any parameters.

## Main definitions

* `Matrix.evenWeightFourGenMatrix`: systematic generator matrix of the `[4, 3, 2]_2` even-weight
  binary linear code `TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)`.

## Main results

* `Matrix.isSRGWith_codeGraph_mu_pos`, `Matrix.exists_two_weight_of_isSRGWith_codeGraph`:
  positivity of `μ` and recovery of the two nonzero codeword weights `0 < w₁ < w₂` for a
  non-complete positive-degree strongly regular code graph of a projective linear code.
* `Matrix.evenWeightFourGenMatrix_def`, `Matrix.isGeneratorMatrix_evenWeightFourGenMatrix`,
  `Matrix.linearIndependent_row_evenWeightFourGenMatrix`,
  `Matrix.isProjective_singleParityCheckCode_fin_four`,
  `Matrix.two_weight_singleParityCheckCode_fin_four`,
  `Matrix.isSRGWith_codeGraph_evenWeightFourGenMatrix`,
  `Matrix.connected_codeGraph_evenWeightFourGenMatrix`,
  `Matrix.codeGraph_evenWeightFourGenMatrix_iso_completeBipartite`: positive witness properties
  identifying the `[4, 3, 2]_2` code graph as `SRG(8, 4, 0, 4) ≃g K_{4, 4}`.
* `Matrix.isGeneratorMatrix_one_fin_three`, `Matrix.linearIndependent_row_one_fin_three`,
  `Matrix.exists_weights_one_two_three_top_fin_three`,
  `Matrix.codeGraph_one_fin_three_adj_iff_hammingDist_eq_one`,
  `Matrix.isRegularOfDegree_codeGraph_one_fin_three`,
  `Matrix.not_isSRGWith_codeGraph_one_fin_three`: negative / sharpness witness showing that the
  `[3, 3, 1]_2` full binary code yields the `3`-cube `Q₃`, which is not strongly regular.

## References

* R. Calderbank and W. M. Kantor, *The geometry of two-weight codes* (1986), Bulletin of the London
  Mathematical Society 18(2), 97–122, doi:10.1112/blms/18.2.97.
* A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs* (1989), Ergebnisse der
  Mathematik und ihrer Grenzgebiete 3. Folge 18, Springer, doi:10.1007/978-3-642-74341-2.
* C. Godsil and G. Royle, *Algebraic Graph Theory* (2001), Graduate Texts in Mathematics 207,
  Chapter 10 (Strongly Regular Graphs), doi:10.1007/978-1-4613-0163-9, ISBN 978-0-387-95220-8.

## Tags

coding theory, two-weight code, strongly regular graph, Calderbank-Kantor theorem, Fourier character
-/

public section

open Finset Function Matrix
open TauCeti (LinearCode)

namespace Matrix

/-! ### 1. Converse Calderbank–Kantor Theorem -/

section ConverseCalderbankKantor

private lemma codeGraph_adjMatrix_mulVec_codeGraphChar_real {F ι κ : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {C : LinearCode F ι} {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj]
    (hG : C.IsGeneratorMatrix G) (hproj : C.IsProjective) (a : κ → F) :
    G.codeGraph.adjMatrix ℂ *ᵥ codeGraphChar F a =
      ((((Fintype.card ι * (Fintype.card F - 1) : ℕ) : ℝ) -
        (Fintype.card F : ℝ) * (hammingNorm (a ᵥ* G) : ℝ) : ℝ) : ℂ) •
        codeGraphChar F a := by
  rw [codeGraph_adjMatrix_mulVec_codeGraphChar hG hproj a]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]

private lemma sum_codeGraph_eig_eq_zero {F ι κ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Fintype κ] [DecidableEq κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G)
    (hproj : C.IsProjective) :
    ∑ a : κ → F, (((Fintype.card ι * (Fintype.card F - 1) : ℕ) : ℝ) -
      (Fintype.card F : ℝ) * (hammingNorm (a ᵥ* G) : ℝ)) = 0 := by
  classical
  let N : ℕ := Fintype.card F ^ Fintype.card κ
  have hvec : (N : ℂ) • (Pi.single (0 : κ → F) (1 : ℂ) : (κ → F) → ℂ) =
      ∑ a : κ → F, codeGraphChar F a := by
    ext x
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hsum := sum_codeGraphChar_star_mul_eq_ite (0 : κ → F) x
    simp only [codeGraphChar_apply_zero, star_one, one_mul] at hsum
    rw [hsum]
    by_cases hx : x = 0 <;> simp [N, hx, eq_comm]
  have hact := congrArg (fun f ↦ (G.codeGraph.adjMatrix ℂ *ᵥ f) 0) hvec
  have hL : (G.codeGraph.adjMatrix ℂ *ᵥ
      ((N : ℂ) • (Pi.single (0 : κ → F) (1 : ℂ) : (κ → F) → ℂ))) 0 = 0 := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have h00 : (G.codeGraph.adjMatrix ℂ *ᵥ (Pi.single (0 : κ → F) (1 : ℂ))) 0 = 0 := by
      simp [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.single_apply]
    rw [h00, mul_zero]
  rw [hL, Matrix.mulVec_sum, Finset.sum_apply] at hact
  have hR : ∀ a : κ → F, (G.codeGraph.adjMatrix ℂ *ᵥ codeGraphChar F a) 0 =
      ((((Fintype.card ι * (Fintype.card F - 1) : ℕ) : ℝ) -
        (Fintype.card F : ℝ) * (hammingNorm (a ᵥ* G) : ℝ) : ℝ) : ℂ) := fun a ↦ by
    rw [codeGraph_adjMatrix_mulVec_codeGraphChar_real hG hproj a, Pi.smul_apply, smul_eq_mul,
      codeGraphChar_apply_zero, mul_one]
  simp_rw [hR, ← Complex.ofReal_sum] at hact
  exact Complex.ofReal_eq_zero.mp hact.symm

private lemma codeGraph_eig_quad_eq_zero {F ι κ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Fintype κ] [DecidableEq κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj] (hG : C.IsGeneratorMatrix G)
    (hproj : C.IsProjective) {lam μ : ℕ}
    (hsrg : G.codeGraph.IsSRGWith (Fintype.card F ^ Fintype.card κ)
      (Fintype.card ι * (Fintype.card F - 1)) lam μ)
    {a : κ → F} (ha : a ≠ 0) :
    let K : ℕ := Fintype.card ι * (Fintype.card F - 1)
    let ρ_a : ℝ := (K : ℝ) - (Fintype.card F : ℝ) * (hammingNorm (a ᵥ* G) : ℝ)
    ρ_a ^ 2 + ((μ : ℝ) - (lam : ℝ)) * ρ_a + ((μ : ℝ) - (K : ℝ)) = 0 := by
  classical
  let K : ℕ := Fintype.card ι * (Fintype.card F - 1)
  let ρ_a : ℝ := (K : ℝ) - (Fintype.card F : ℝ) * (hammingNorm (a ᵥ* G) : ℝ)
  have hmat := hsrg.adjMatrix_sq_add_smul_adjMatrix ℂ
  have hJ : (Matrix.of (fun _ _ ↦ (1 : ℂ)) : Matrix (κ → F) (κ → F) ℂ) *ᵥ codeGraphChar F a =
      0 := by
    ext u
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Pi.zero_apply]
    have hsum := sum_codeGraphChar_mul_star_eq_ite a (0 : κ → F)
    simpa [ha] using hsum
  have hA : G.codeGraph.adjMatrix ℂ *ᵥ codeGraphChar F a = (ρ_a : ℂ) • codeGraphChar F a := by
    simpa only [ρ_a, K] using codeGraph_adjMatrix_mulVec_codeGraphChar_real hG hproj a
  have hact := congrArg (fun M : Matrix (κ → F) (κ → F) ℂ ↦ (M *ᵥ codeGraphChar F a) 0) hmat
  rw [Matrix.add_mulVec, Matrix.add_mulVec, sq, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hJ, smul_zero, hA,
    Matrix.mulVec_smul, hA, smul_smul, smul_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    codeGraphChar_apply_zero, mul_one, mul_one, mul_one, Pi.zero_apply] at hact
  exact Complex.ofReal_eq_zero.mp (by push_cast; simpa [sq, ρ_a, K] using hact)

/-- In a non-complete positive-degree strongly regular code graph `G.codeGraph` of a projective
code with full-row-rank generator matrix `G`, the non-adjacency common-neighbor parameter `μ` is
strictly positive. -/
theorem isSRGWith_codeGraph_mu_pos {F ι κ : Type*} [Field F] [Fintype F]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj] (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) (hproj : C.IsProjective) {lam μ : ℕ}
    (hK : 0 < Fintype.card ι * (Fintype.card F - 1))
    (hKN : Fintype.card ι * (Fintype.card F - 1) + 1 < Fintype.card F ^ Fintype.card κ)
    (hsrg : G.codeGraph.IsSRGWith (Fintype.card F ^ Fintype.card κ)
      (Fintype.card ι * (Fintype.card F - 1)) lam μ) :
    0 < μ := by
  classical
  -- Step 1: assume `μ = 0` and deduce `lam = K - 1` from parameter divisibility and degree.
  by_contra hμ0
  have hμ : μ = 0 := Nat.eq_zero_of_not_pos hμ0
  subst hμ
  let K : ℕ := Fintype.card ι * (Fintype.card F - 1)
  let N : ℕ := Fintype.card F ^ Fintype.card κ
  have hpar := SimpleGraph.IsSRGWith.param_eq G.codeGraph hsrg (Nat.zero_lt_of_lt hKN)
  rw [mul_zero] at hpar
  have hKsub : K - lam - 1 = 0 := (Nat.mul_eq_zero.mp hpar).resolve_left hK.ne'
  have hdeg0 : 0 < G.codeGraph.degree (0 : κ → F) := by rw [hsrg.regular 0]; exact hK
  rw [← G.codeGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg0
  obtain ⟨u, hu⟩ := hdeg0
  have hadj0 : G.codeGraph.Adj 0 u := (G.codeGraph.mem_neighborFinset 0 u).mp hu
  have hlam_le : lam ≤ K - 1 := by
    rw [← hsrg.of_adj 0 u hadj0]
    have hsub : (G.codeGraph.commonNeighbors 0 u).toFinset ⊆
        (G.codeGraph.neighborFinset 0).erase u := fun w hw ↦ by
      rw [Set.mem_toFinset] at hw
      rw [Finset.mem_erase, G.codeGraph.mem_neighborFinset]
      exact ⟨fun heq ↦ G.codeGraph.irrefl (heq ▸ hw.2), hw.1⟩
    calc Fintype.card (G.codeGraph.commonNeighbors 0 u)
        = (G.codeGraph.commonNeighbors 0 u).toFinset.card := (Set.toFinset_card _).symm
      _ ≤ ((G.codeGraph.neighborFinset 0).erase u).card := Finset.card_le_card hsub
      _ = (G.codeGraph.neighborFinset 0).card - 1 := Finset.card_erase_of_mem hu
      _ = G.codeGraph.degree 0 - 1 := by rw [G.codeGraph.card_neighborFinset_eq_degree]
      _ = K - 1 := by rw [hsrg.regular 0]
  have hlam_eq : lam = K - 1 := by omega
  -- Step 2: use the quadratic SRG eigenvalue identity to force `ρ_a = -1` for all `a ≠ 0`.
  have hlam_real : (lam : ℝ) = (K : ℝ) - 1 := by
    rw [hlam_eq, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  have hρ_neg_one : ∀ a : κ → F, a ≠ 0 →
      (K : ℝ) - (Fintype.card F : ℝ) * (hammingNorm (a ᵥ* G) : ℝ) = -1 := fun a ha ↦ by
    let ρ_a : ℝ := (K : ℝ) - (Fintype.card F : ℝ) * (hammingNorm (a ᵥ* G) : ℝ)
    have hq : ρ_a ^ 2 + ((0 : ℕ) - (lam : ℝ)) * ρ_a + ((0 : ℕ) - (K : ℝ)) = 0 :=
      codeGraph_eig_quad_eq_zero hG hproj hsrg ha
    rw [hlam_real] at hq
    simp only [Nat.cast_zero, zero_sub] at hq
    have hfac : (ρ_a - (K : ℝ)) * (ρ_a + 1) = 0 := by linear_combination hq
    have hwt_pos : (1 : ℝ) ≤ (hammingNorm (a ᵥ* G) : ℝ) := by
      exact_mod_cast hammingNorm_pos_iff.mpr (vecMul_ne_zero_of_linearIndependent_row hli ha)
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hltK : ρ_a < (K : ℝ) := by dsimp [ρ_a]; nlinarith
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hltK.ne))
  -- Step 3: sum all character eigenvalues over `F^κ` to contradict `K + 1 < N`.
  have hsum := sum_codeGraph_eig_eq_zero hG hproj
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : κ → F))] at hsum
  have hsum0 : (K : ℝ) - (Fintype.card F : ℝ) * (hammingNorm ((0 : κ → F) ᵥ* G) : ℝ) =
      (K : ℝ) := by simp [Matrix.zero_vecMul, hammingNorm_zero]
  have hsum_rest :
      ∑ a ∈ Finset.univ.erase (0 : κ → F),
          ((K : ℝ) - (Fintype.card F : ℝ) * (hammingNorm (a ᵥ* G) : ℝ)) =
        -((N : ℝ) - 1) := by
    rw [Finset.sum_congr rfl fun a ha ↦ hρ_neg_one a (Finset.mem_erase.mp ha).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    ring
  rw [hsum0, hsum_rest] at hsum
  have hKN_r : (K : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hKN
  linarith

private lemma exists_ne_zero_codeGraph_eig_eq {F ι κ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Fintype κ] [DecidableEq κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj] (hG : C.IsGeneratorMatrix G)
    (hproj : C.IsProjective) {θ : ℝ}
    (hθ_lt : θ < (Fintype.card ι * (Fintype.card F - 1) : ℝ))
    (hθ_mem : θ ∈ G.codeGraph.spectrumMultiset) :
    ∃ a : κ → F, a ≠ 0 ∧
      θ = (Fintype.card ι * (Fintype.card F - 1) : ℝ) -
        (Fintype.card F : ℝ) * (hammingNorm (a ᵥ* G) : ℝ) := by
  classical
  -- Step 1: pick a nonzero real `θ`-eigenvector `v` and find a nonzero Fourier coefficient `d a`.
  obtain ⟨v, hv_ne, hv_mem⟩ := (G.codeGraph.mem_spectrumMultiset_iff_exists_eigenvector θ).mp hθ_mem
  have hv_eig : G.codeGraph.adjMatrix ℝ *ᵥ v = θ • v :=
    (G.codeGraph.mem_eigenspace_iff θ v).mp hv_mem
  let K : ℕ := Fintype.card ι * (Fintype.card F - 1)
  let N : ℕ := Fintype.card F ^ Fintype.card κ
  let vC : (κ → F) → ℂ := fun x ↦ (v x : ℂ)
  let d : (κ → F) → ℂ := fun a ↦ ∑ x : κ → F, vC x * star (codeGraphChar F a x)
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv_ne
  have hinv : ∑ a : κ → F, d a * codeGraphChar F a x₀ = (N : ℂ) * vC x₀ := by
    simp only [d, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ x : κ → F,
        ∑ a : κ → F, vC x * star (codeGraphChar F a x) * codeGraphChar F a x₀ =
          if x = x₀ then (N : ℂ) * vC x else 0 := fun x ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_codeGraphChar_star_mul_eq_ite x x₀]
      split_ifs <;> simp [N, mul_comm]
    simp_rw [hinner]; simp
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos Fintype.card_pos _).ne'
  have hsum_ne : ∑ a : κ → F, d a * codeGraphChar F a x₀ ≠ 0 := by
    rw [hinv]; exact mul_ne_zero hN_ne (Complex.ofReal_ne_zero.mpr hx₀)
  obtain ⟨a, _, ha_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hda : d a ≠ 0 := left_ne_zero_of_mul ha_term
  -- Step 2: compute `⟨A v, χ_a⟩ = ⟨v, A χ_a⟩` using symmetry of `A` to force `θ = ρ_a`.
  have hA_vC : G.codeGraph.adjMatrix ℂ *ᵥ vC = (θ : ℂ) • vC := by
    ext x
    have hx_c := congrArg Complex.ofReal (congrFun hv_eig x)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul] at hx_c ⊢
    rw [← hx_c]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp [vC]
  let ρ_a : ℝ := (K : ℝ) - (Fintype.card F : ℝ) * (hammingNorm (a ᵥ* G) : ℝ)
  have hA_char : G.codeGraph.adjMatrix ℂ *ᵥ codeGraphChar F a = (ρ_a : ℂ) • codeGraphChar F a := by
    simpa only [ρ_a, K] using codeGraph_adjMatrix_mulVec_codeGraphChar_real hG hproj a
  have hleft : (θ : ℂ) * d a =
      ∑ x : κ → F, (G.codeGraph.adjMatrix ℂ *ᵥ vC) x * star (codeGraphChar F a x) := by
    rw [hA_vC]; simp [d, Finset.mul_sum, mul_assoc]
  have hright : ∑ x : κ → F, (G.codeGraph.adjMatrix ℂ *ᵥ vC) x * star (codeGraphChar F a x) =
      (ρ_a : ℂ) * d a := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsymm : ∀ y : κ → F,
        ∑ x : κ → F, G.codeGraph.adjMatrix ℂ x y * vC y * star (codeGraphChar F a x) =
          vC y * star ((G.codeGraph.adjMatrix ℂ *ᵥ codeGraphChar F a) y) := fun y ↦ by
      rw [Matrix.mulVec, dotProduct, star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hxy : star (G.codeGraph.adjMatrix ℂ y x) = G.codeGraph.adjMatrix ℂ x y := by
        rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
        by_cases h : G.codeGraph.Adj y x
        · have h' : G.codeGraph.Adj x y := (G.codeGraph.adj_comm y x).mp h
          simp only [h, h', ↓reduceIte, star_one]
        · have h' : ¬G.codeGraph.Adj x y := fun hxy ↦ h ((G.codeGraph.adj_comm x y).mp hxy)
          simp only [h, h', ↓reduceIte, star_zero]
      rw [star_mul, hxy]; ring
    simp_rw [hsymm, hA_char, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    calc ∑ x, vC x * ((starRingEnd ℂ) (codeGraphChar F a x) * ↑ρ_a)
        = ∑ x, ↑ρ_a * (vC x * (starRingEnd ℂ) (codeGraphChar F a x)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ↑ρ_a * d a := by rw [← Finset.mul_sum]; rfl
  have hθ_real : θ = ρ_a :=
    Complex.ofReal_injective (mul_right_cancel₀ hda (by linear_combination hleft.trans hright))
  -- Step 3: exclude `a = 0` since `θ < K = ρ_0`.
  refine ⟨a, fun ha0 ↦ ?_, ?_⟩
  · subst ha0
    simp only [ρ_a, Matrix.zero_vecMul, hammingNorm_zero, Nat.cast_zero, mul_zero,
      sub_zero] at hθ_real
    have hK_eq : (K : ℝ) = (Fintype.card ι * (Fintype.card F - 1) : ℝ) := by
      simp [K, Nat.cast_sub Fintype.card_pos]
    linarith [hθ_real, hθ_lt]
  · simp only [ρ_a, K, Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hθ_real
    exact hθ_real

/-- **Converse Calderbank–Kantor Theorem**:
if `G` is a full-row-rank generator matrix of a projective code `C` and `G.codeGraph` is a
non-complete strongly regular graph of positive degree (`0 < K` and `K + 1 < N`), then `C` is a
two-weight code with two distinct nonzero weights `0 < w₁ < w₂`, both attained by codewords of `C`.
-/
theorem exists_two_weight_of_isSRGWith_codeGraph {F ι κ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Fintype κ] [DecidableEq κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj] {lam μ : ℕ}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (hproj : C.IsProjective)
    (hK : 0 < Fintype.card ι * (Fintype.card F - 1))
    (hKN : Fintype.card ι * (Fintype.card F - 1) + 1 < Fintype.card F ^ Fintype.card κ)
    (hsrg : G.codeGraph.IsSRGWith (Fintype.card F ^ Fintype.card κ)
      (Fintype.card ι * (Fintype.card F - 1)) lam μ) :
    ∃ w₁ w₂ : ℕ, 0 < w₁ ∧ w₁ < w₂ ∧
      (∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂) ∧
      (∃ c₁ ∈ C, hammingNorm c₁ = w₁) ∧
      (∃ c₂ ∈ C, hammingNorm c₂ = w₂) := by
  classical
  -- Step 1: deduce `0 < μ` and obtain the two distinct non-trivial eigenvalues `s < r < K`.
  have hμ := isSRGWith_codeGraph_mu_pos hG hli hproj hK hKN hsrg
  have hthree := hsrg.hasThreeEigenvalues hμ hKN
  set K : ℕ := Fintype.card ι * (Fintype.card F - 1)
  set r : ℝ := SimpleGraph.srgEigPos K lam μ
  set s : ℝ := SimpleGraph.srgEigNeg K lam μ
  have hK_eq : (K : ℝ) = (Fintype.card ι * (Fintype.card F - 1) : ℝ) := by
    simp [K, Nat.cast_mul, Nat.cast_sub Fintype.card_pos]
  -- Step 2: realize `r` and `s` as Fourier eigenvalues `ρ_{a₁}` and `ρ_{a₂}` (`0 < w₁ < w₂`).
  obtain ⟨a₁, ha₁_ne, hr_eq⟩ := exists_ne_zero_codeGraph_eig_eq hG hproj
    (by simpa [hK_eq] using hthree.lt_right) hthree.mem_θ₁
  obtain ⟨a₂, _, hs_eq⟩ := exists_ne_zero_codeGraph_eig_eq hG hproj
    (by simpa [hK_eq] using hthree.lt_left.trans hthree.lt_right) hthree.mem_θ₂
  set c₁ := a₁ ᵥ* G
  set c₂ := a₂ ᵥ* G
  set w₁ := hammingNorm c₁
  set w₂ := hammingNorm c₂
  have hw₁_pos : 0 < w₁ :=
    hammingNorm_pos_iff.mpr (vecMul_ne_zero_of_linearIndependent_row hli ha₁_ne)
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw_lt : w₁ < w₂ := by
    have hsr : s < r := hthree.lt_left
    rw [hs_eq, hr_eq] at hsr
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_left (by linarith) hq_pos.le)
  have hsum_rs : r + s = (lam : ℝ) - (μ : ℝ) := SimpleGraph.srgEigPos_add_srgEigNeg K lam μ
  have hmul_rs : r * s = (μ : ℝ) - (K : ℝ) :=
    SimpleGraph.srgEigPos_mul_srgEigNeg (hsrg.srgDiscriminant_pos hμ hKN).le
  refine ⟨w₁, w₂, hw₁_pos, hw_lt, ?_,
    ⟨c₁, vecMul_mem_of_isGeneratorMatrix hG a₁, rfl⟩,
    ⟨c₂, vecMul_mem_of_isGeneratorMatrix hG a₂, rfl⟩⟩
  -- Step 3: show every nonzero codeword `a ᵥ* G` has `ρ_a ∈ {r, s}` and hence weight in `{w₁, w₂}`.
  intro c hc hc0
  obtain ⟨a, rfl⟩ := (TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mp hG).1 c hc
  have ha0 : a ≠ 0 := by rintro rfl; exact hc0 (Matrix.zero_vecMul G)
  have hquad := codeGraph_eig_quad_eq_zero hG hproj hsrg ha0
  dsimp only at hquad
  let ρ_a : ℝ := (K : ℝ) - (Fintype.card F : ℝ) * (hammingNorm (a ᵥ* G) : ℝ)
  have hfac : (ρ_a - r) * (ρ_a - s) = 0 := by
    have hq' : ρ_a ^ 2 + ((μ : ℝ) - (lam : ℝ)) * ρ_a + ((μ : ℝ) - (K : ℝ)) = 0 := hquad
    linear_combination hq' - ρ_a * hsum_rs + hmul_rs
  have hρ_a_eq : ρ_a = (Fintype.card ι * (Fintype.card F - 1) : ℝ) -
      (Fintype.card F : ℝ) * (hammingNorm (a ᵥ* G) : ℝ) := by simp [ρ_a, hK_eq]
  have hwt_of_eig {θ : ℝ} {a' : κ → F}
      (hθ : θ = (Fintype.card ι * (Fintype.card F - 1) : ℝ) -
        (Fintype.card F : ℝ) * (hammingNorm (a' ᵥ* G) : ℝ))
      (heq : ρ_a = θ) :
      hammingNorm (a ᵥ* G) = hammingNorm (a' ᵥ* G) := by
    rw [hρ_a_eq, hθ] at heq
    exact Nat.cast_injective (mul_left_cancel₀ hq_pos.ne' (by linarith))
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (hwt_of_eig hr_eq (sub_eq_zero.mp h1))
  · exact Or.inr (hwt_of_eig hs_eq (sub_eq_zero.mp h2))

end ConverseCalderbankKantor

/-! ### 2. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section ConcreteWitnesses

/-- Systematic generator matrix of the `[4, 3, 2]_2` even-weight binary code
(`singleParityCheckCode (ZMod 2) (Fin 4)`). -/
@[expose] def evenWeightFourGenMatrix : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.1 = j.1 ∨ j.1 = 3 then (1 : ZMod 2) else 0

/-- Definitional expansion of `Matrix.evenWeightFourGenMatrix`. -/
theorem evenWeightFourGenMatrix_def :
    evenWeightFourGenMatrix =
      Matrix.of fun (i : Fin 3) (j : Fin 4) ↦ if i.1 = j.1 ∨ j.1 = 3 then (1 : ZMod 2) else 0 :=
  rfl

/-- `evenWeightFourGenMatrix` is a generator matrix for `singleParityCheckCode (ZMod 2) (Fin 4)`. -/
theorem isGeneratorMatrix_evenWeightFourGenMatrix :
    TauCeti.LinearCode.IsGeneratorMatrix (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4))
      evenWeightFourGenMatrix := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
  refine ⟨fun x hx ↦ ?_, fun a ↦ ?_⟩
  · rw [TauCeti.mem_singleParityCheckCode] at hx
    refine ⟨fun i : Fin 3 ↦ x ⟨i.1, by omega⟩, ?_⟩
    revert x
    decide
  · rw [TauCeti.mem_singleParityCheckCode]
    simp only [evenWeightFourGenMatrix, Matrix.vecMul, dotProduct, Matrix.of_apply,
      Fin.sum_univ_three, Fin.sum_univ_four]
    generalize a 0 = a0; generalize a 1 = a1; generalize a 2 = a2
    revert a0 a1 a2
    decide

/-- The rows of `evenWeightFourGenMatrix` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_row_evenWeightFourGenMatrix :
    LinearIndependent (ZMod 2) evenWeightFourGenMatrix.row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h := congrFun ha ⟨i.1, by omega⟩
  fin_cases i <;> simpa [evenWeightFourGenMatrix, Fin.sum_univ_three] using h

/-- `singleParityCheckCode (ZMod 2) (Fin 4)` is a projective binary linear code. -/
theorem isProjective_singleParityCheckCode_fin_four :
    TauCeti.LinearCode.IsProjective (TauCeti.singleParityCheckCode (ZMod 2) (Fin 4)) := by
  rw [TauCeti.LinearCode.IsGeneratorMatrix.isProjective_iff_cols
    isGeneratorMatrix_evenWeightFourGenMatrix]
  refine ⟨fun j h0 ↦ ?_, fun i j hij ⟨a, ha⟩ ↦ ?_⟩
  · revert j h0; decide
  · revert i j hij a ha; decide

/-- Every nonzero codeword of `singleParityCheckCode (ZMod 2) (Fin 4)` has Hamming weight `2` or
`4`. -/
theorem two_weight_singleParityCheckCode_fin_four :
    ∀ c ∈ TauCeti.singleParityCheckCode (ZMod 2) (Fin 4), c ≠ 0 →
      hammingNorm c = 2 ∨ hammingNorm c = 4 := by
  intro c hc hc0
  rw [TauCeti.mem_singleParityCheckCode] at hc
  have hbit (x : ZMod 2) : x = if x ≠ 0 then (1 : ZMod 2) else 0 := by fin_cases x <;> rfl
  have hsum : ∑ i : Fin 4, c i = (hammingNorm c : ZMod 2) := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hbit (c i)
  rw [hsum, ZMod.natCast_eq_zero_iff_even] at hc
  have hpos := hammingNorm_pos_iff.mpr hc0
  have hle : hammingNorm c ≤ 4 := by simpa using hammingNorm_le_card_fintype (x := c)
  obtain ⟨m, hm⟩ := hc
  omega

/-- Positive witness: by the forward Calderbank–Kantor theorem, `evenWeightFourGenMatrix.codeGraph`
is strongly regular with parameters `(8, 4, 0, 4)`. -/
theorem isSRGWith_codeGraph_evenWeightFourGenMatrix :
    evenWeightFourGenMatrix.codeGraph.IsSRGWith 8 4 0 4 := by
  have hsrg := isSRGWith_codeGraph isGeneratorMatrix_evenWeightFourGenMatrix
    linearIndependent_row_evenWeightFourGenMatrix isProjective_singleParityCheckCode_fin_four
    two_weight_singleParityCheckCode_fin_four
  have hcard : Fintype.card (ZMod 2) ^ Fintype.card (Fin 3) = 8 := by decide
  have hdeg : Fintype.card (Fin 4) * (Fintype.card (ZMod 2) - 1) = 4 := by decide
  have hlam : calderbankKantorLambda (Fintype.card (ZMod 2)) (Fintype.card (Fin 4)) 2 4 = 0 := by
    rw [calderbankKantorLambda_def, calderbankKantorLambdaInt_def, ZMod.card, Fintype.card_fin]
    decide
  have hμ : calderbankKantorMu (Fintype.card (ZMod 2)) (Fintype.card (Fin 4)) 2 4 = 4 := by
    rw [calderbankKantorMu_def, calderbankKantorMuInt_def, ZMod.card, Fintype.card_fin]
    decide
  rwa [hcard, hdeg, hlam, hμ] at hsrg

/-- Positive witness: `evenWeightFourGenMatrix.codeGraph` is connected. -/
theorem connected_codeGraph_evenWeightFourGenMatrix :
    evenWeightFourGenMatrix.codeGraph.Connected :=
  isSRGWith_codeGraph_evenWeightFourGenMatrix.connected (by decide) (by decide)

private def finThreeZModTwoToBipartite (u : Fin 3 → ZMod 2) : Fin 4 ⊕ Fin 4 :=
  if u 0 + u 1 + u 2 = 0 then
    Sum.inl (if u 0 = 0 then (if u 1 = 0 then 0 else 1) else (if u 1 = 0 then 2 else 3))
  else
    Sum.inr (if u 0 = 0 then (if u 1 = 0 then 0 else 1) else (if u 1 = 0 then 2 else 3))

private def bipartiteToFinThreeZModTwo : Fin 4 ⊕ Fin 4 → (Fin 3 → ZMod 2)
  | Sum.inl 0 => ![0, 0, 0]
  | Sum.inl 1 => ![0, 1, 1]
  | Sum.inl 2 => ![1, 0, 1]
  | Sum.inl 3 => ![1, 1, 0]
  | Sum.inr 0 => ![0, 0, 1]
  | Sum.inr 1 => ![0, 1, 0]
  | Sum.inr 2 => ![1, 0, 0]
  | Sum.inr 3 => ![1, 1, 1]

/-- Positive witness identification: `evenWeightFourGenMatrix.codeGraph` is isomorphic to the
complete bipartite graph `K_{4, 4}`. -/
theorem codeGraph_evenWeightFourGenMatrix_iso_completeBipartite :
    Nonempty (evenWeightFourGenMatrix.codeGraph ≃g completeBipartiteGraph (Fin 4) (Fin 4)) := by
  have hl : Function.LeftInverse bipartiteToFinThreeZModTwo finThreeZModTwoToBipartite := by decide
  have hr : Function.RightInverse bipartiteToFinThreeZModTwo finThreeZModTwoToBipartite := by
    decide
  have hadj : ∀ u v : Fin 3 → ZMod 2,
      (completeBipartiteGraph (Fin 4) (Fin 4)).Adj
        (finThreeZModTwoToBipartite u) (finThreeZModTwoToBipartite v) ↔
      evenWeightFourGenMatrix.codeGraph.Adj u v := by
    intro u v
    simp only [Matrix.codeGraph_adj_iff, Matrix.mem_projectiveColCone_iff, completeBipartiteGraph]
    revert u v
    decide
  exact ⟨{ toFun := finThreeZModTwoToBipartite
           invFun := bipartiteToFinThreeZModTwo
           left_inv := hl
           right_inv := hr
           map_rel_iff' := hadj _ _ }⟩

/-- `1 : Matrix (Fin 3) (Fin 3) (ZMod 2)` is a generator matrix for the `[3, 3, 1]_2` full binary
code `⊤`. -/
theorem isGeneratorMatrix_one_fin_three :
    TauCeti.LinearCode.IsGeneratorMatrix (⊤ : LinearCode (ZMod 2) (Fin 3))
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
  exact ⟨fun x _ ↦ ⟨x, Matrix.vecMul_one x⟩, fun _ ↦ Submodule.mem_top⟩

/-- The rows of `1 : Matrix (Fin 3) (Fin 3) (ZMod 2)` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_row_one_fin_three :
    LinearIndependent (ZMod 2) (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  simpa [Matrix.one_apply] using congrFun ha i

/-- The `[3, 3, 1]_2` full binary code attains three distinct nonzero Hamming weights `1, 2, 3`. -/
theorem exists_weights_one_two_three_top_fin_three :
    (∃ c₁ ∈ (⊤ : LinearCode (ZMod 2) (Fin 3)), hammingNorm c₁ = 1) ∧
    (∃ c₂ ∈ (⊤ : LinearCode (ZMod 2) (Fin 3)), hammingNorm c₂ = 2) ∧
    (∃ c₃ ∈ (⊤ : LinearCode (ZMod 2) (Fin 3)), hammingNorm c₃ = 3) :=
  ⟨⟨![1, 0, 0], Submodule.mem_top, by decide⟩,
    ⟨![1, 1, 0], Submodule.mem_top, by decide⟩,
    ⟨![1, 1, 1], Submodule.mem_top, by decide⟩⟩

/-- Negative / sharpness witness (`Q₃`): adjacency in
`(1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).codeGraph` is Hamming distance `1`, i.e., the
`3`-dimensional hypercube graph `Q₃`. -/
theorem codeGraph_one_fin_three_adj_iff_hammingDist_eq_one (u v : Fin 3 → ZMod 2) :
    (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).codeGraph.Adj u v ↔ hammingDist u v = 1 := by
  revert u v; decide

/-- The hypercube code graph `(1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).codeGraph` is `3`-regular. -/
theorem isRegularOfDegree_codeGraph_one_fin_three :
    (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).codeGraph.IsRegularOfDegree 3 := by
  simpa using isRegularOfDegree_codeGraph isGeneratorMatrix_one_fin_three
    TauCeti.LinearCode.isProjective_top

/-- Negative / sharpness witness: `(1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).codeGraph` (the `3`-cube
`Q₃`) is NOT strongly regular for any parameters `(n, k, lam, μ)`. -/
theorem not_isSRGWith_codeGraph_one_fin_three (n k lam μ : ℕ) :
    ¬ (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).codeGraph.IsSRGWith n k lam μ := by
  intro hsrg
  let u0 : Fin 3 → ZMod 2 := ![0, 0, 0]
  let v2 : Fin 3 → ZMod 2 := ![1, 1, 0]
  let v3 : Fin 3 → ZMod 2 := ![1, 1, 1]
  have h2 := hsrg.of_not_adj (by decide : u0 ≠ v2) (by decide)
  have h3 := hsrg.of_not_adj (by decide : u0 ≠ v3) (by decide)
  have hcard2 :
      Fintype.card ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).codeGraph.commonNeighbors u0 v2) = 2 := by
    decide
  have hcard3 :
      Fintype.card ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).codeGraph.commonNeighbors u0 v3) = 0 := by
    decide
  omega

end ConcreteWitnesses

end Matrix
