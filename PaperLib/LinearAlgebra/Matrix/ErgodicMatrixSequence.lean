/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.AbsoluteProbability

/-!
# Quantitative Ergodicity, Support Propagation, and Push-Sum Bounds for Matrix Sequences

This module develops quantitative extensions of the inhomogeneous stochastic-chain theory from
`PaperLib.LinearAlgebra.Matrix.StochasticChain.Ergodic` and
`PaperLib.LinearAlgebra.Matrix.AbsoluteProbability`:

1. Projector intertwining along any Kolmogorov–Blackwell absolute probability sequence
   `PaperLib.Matrix.IsAbsProbSeq A π` of row-stochastic matrices.
2. Uniform positive lower bounds `η ^ m` on backward products (`m ≥ card ι - 1`) of nonnegative
   matrices supported on a strongly connected digraph with self-loops.
3. Quantitative Dobrushin coefficient bounds, column-span contraction, explicit geometric
   ergodicity rates under uniform block positivity, and lifted `PiLp 2` Kronecker contraction
   bounds on real inner product spaces.
4. The push-sum row-stochastic similarity transform `Matrix.pushSumMatrix` induced by a
   column-stochastic matrix sequence, its diagonal factorization, row-stochasticity, and absolute
   probability sequence property.
5. Euclidean `L²` Kronecker operator-norm bounds for row-stochastic, column-stochastic, and
   diagonal matrices.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Matrix.pushSumMatrix`: the row-stochastic similarity matrix `C k i j * v k j / v (k + 1) i`
  associated to a column-stochastic sequence `C` and state trajectory `v`.

## Main results

* `Matrix.IsAbsProbSeq.one_sub_vecMulVec_mul_backwardProd`: projector intertwining identity
  `(1 - 1 (π t)ᵀ) * backwardProd A t k = (backwardProd A t k - 1 (π k)ᵀ) * (1 - 1 (π k)ᵀ)`.
* `Matrix.pow_le_backwardProd_of_stronglyConnected`: uniform lower bound `η ^ m` on entries of
  `backwardProd A (k + m) k` over a strongly connected support digraph for `m ≥ card ι - 1`.
* `Matrix.dobrushinCoeff_le_one_sub_of_entry_ge`, `Matrix.spanSeminorm_col_backwardProd_le`,
  `Matrix.exists_unique_ergodic_of_block_pos`: Dobrushin bound, column-span contraction, and
  unique ergodic limit with explicit geometric rate `(1 - c) ^ ((t - k) / B)`.
* `Matrix.norm_kronIdMap_sub_vecMulVec_le`,
  `Matrix.norm_kronIdMap_disagreement_backwardProd_le`: lifted `PiLp 2` disagreement contraction.
* `Matrix.mul_le_pushSumMatrix_apply`, `Matrix.pushSumMatrix_eq_diagonal_mul`,
  `Matrix.pushSumMatrix_mem_rowStochastic`, `Matrix.isAbsProbSeq_pushSumMatrix`: algebraic and
  stochastic properties of the push-sum transformation.
* `Matrix.norm_kronIdMap_le_sqrt_card_of_mem_rowStochastic`,
  `Matrix.norm_kronIdMap_le_sqrt_card_of_mem_colStochastic`,
  `Matrix.norm_kronIdMap_diagonal_le`: Euclidean `L²` Kronecker operator-norm bounds.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, New York, 1981
  (revised printing 2006), `doi:10.1007/0-387-32792-4`.
* A. Nedić and A. Ozdaglar, *Distributed Subgradient Methods for Multi-Agent Optimization*,
  IEEE Trans. Automat. Control **54** (2009), no. 1, 48–61, `doi:10.1109/TAC.2008.2009515`.
* P. Rezaeinia, B. Gharesifard, T. Linder, and B. Touri, *Push-sum on random graphs*,
  IEEE Trans. Automat. Control **65** (2020), no. 3, 1295–1302,
  `doi:10.1109/TAC.2019.2929206`.
-/

public section

open Filter Topology
open scoped Matrix

namespace Matrix

open PaperLib.Matrix

private lemma norm_kronIdMap_sq_le_sum_sq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Matrix ι ι ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap M x‖ ^ 2 ≤ (∑ i : ι, ∑ j : ι, M i j ^ 2) * ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : ‖kronIdMap M x i‖ ≤ ∑ j, |M i j| * ‖x j‖ := by
    simpa [kronIdMap_apply, norm_smul] using norm_sum_le Finset.univ fun j ↦ M i j • x j
  calc ‖kronIdMap M x i‖ ^ 2
      ≤ (∑ j, |M i j| * ‖x j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ (∑ j, |M i j| ^ 2) * (∑ j, ‖x j‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (∑ j, M i j ^ 2) * ‖x‖ ^ 2 := by
        rw [← PiLp.norm_sq_eq_of_L2]
        simp [sq_abs]

private lemma norm_kronIdMap_le_of_sum_sq_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Matrix ι ι ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hsum : ∑ i : ι, ∑ j : ι, M i j ^ 2 ≤ B ^ 2) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap M x‖ ≤ B * ‖x‖ := by
  have hsq : ‖kronIdMap M x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
    rw [mul_pow]
    exact (norm_kronIdMap_sq_le_sum_sq M x).trans
      (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
  exact le_of_sq_le_sq hsq (mul_nonneg hB (norm_nonneg _))

/-! ### 1. Projector Intertwining for Absolute Probability Sequences -/

section ProjectorIntertwining

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Projector intertwining identity: for an absolute probability sequence `π` (`IsAbsProbSeq A π`)
of row-stochastic matrices `A`,
`(1 - 1 (π t)ᵀ) * backwardProd A t k = (backwardProd A t k - 1 (π k)ᵀ) * (1 - 1 (π k)ᵀ)`. -/
theorem IsAbsProbSeq.one_sub_vecMulVec_mul_backwardProd {A : ℕ → Matrix ι ι ℝ}
    {π : ℕ → ι → ℝ} (hA : ∀ n, A n ∈ rowStochastic ℝ ι) (hπ : IsAbsProbSeq A π)
    {k t : ℕ} (hkt : k ≤ t) :
    ((1 : Matrix ι ι ℝ) - vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π t)) * backwardProd A t k =
      (backwardProd A t k - vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π k)) *
        ((1 : Matrix ι ι ℝ) - vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π k)) := by
  have hP := backwardProd_mem_rowStochastic hA t k
  have hP1 : backwardProd A t k * vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π k) =
      vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π k) := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, ← Finset.sum_mul,
      sum_row_of_mem_rowStochastic hP i, one_mul]
  have hπP : vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π t) * backwardProd A t k =
      vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π k) := by
    ext i j
    have h := congrFun (hπ.vecMul_backwardProd hkt) j
    simpa only [Matrix.mul_apply, vecMulVec_apply, one_mul, vecMul, dotProduct] using h
  have hππ : vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π k) * vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π k) =
      vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π k) := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, one_mul, ← Finset.sum_mul,
      (hπ.isProbDist k).sum_eq_one]
  rw [sub_mul, Matrix.one_mul, hπP]
  symm
  rw [mul_sub, Matrix.mul_one, sub_mul, hP1, hππ, sub_self, sub_zero]

end ProjectorIntertwining

/-! ### 2. Strongly Connected Support Propagation -/

section SupportPropagation

variable {ι : Type*} [Fintype ι]

/-- Reachability in a digraph on a finite vertex set `ι` is realized by a walk of length
`≤ card ι - 1` (using a shortest walk via `Nat.find` on `Fin (r + 1) → ι`). -/
private lemma exists_walk_le_card_sub_one {D : Digraph ι} (hconn : D.IsStronglyConnected)
    (u v : ι) :
    ∃ (r : ℕ) (w : Fin (r + 1) → ι),
      r ≤ Fintype.card ι - 1 ∧ w 0 = u ∧ w (Fin.last r) = v ∧
        ∀ s : Fin r, D.Adj (w s.castSucc) (w s.succ) := by
  -- Step 1: Convert `ReflTransGen` reachability into an arbitrary finite walk.
  have hreach : Relation.ReflTransGen D.Adj u v := hconn u v
  have hex : ∃ r : ℕ, ∃ w : Fin (r + 1) → ι,
      w 0 = u ∧ w (Fin.last r) = v ∧ ∀ s : Fin r, D.Adj (w s.castSucc) (w s.succ) := by
    induction hreach with
    | refl => exact ⟨0, fun _ ↦ u, rfl, rfl, fun s ↦ Fin.elim0 s⟩
    | @tail b c _ hbc ih =>
      obtain ⟨r, w, h0, hlast, hadj⟩ := ih
      refine ⟨r + 1, Fin.snoc w c, ?_, ?_, fun s ↦ ?_⟩
      · simpa using h0
      · simp
      · refine Fin.lastCases ?_ (fun s' ↦ ?_) s
        · rw [Fin.snoc_castSucc, hlast]
          simpa using hbc
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hadj s'
  -- Step 2: Choose a shortest walk and show it visits no vertex twice (by excising cycles).
  classical
  have hmin_ex : ∃ r : ℕ,
      (∃ w : Fin (r + 1) → ι,
        w 0 = u ∧ w (Fin.last r) = v ∧ ∀ s : Fin r, D.Adj (w s.castSucc) (w s.succ)) ∧
      ∀ r' < r, ¬ ∃ w : Fin (r' + 1) → ι,
        w 0 = u ∧ w (Fin.last r') = v ∧ ∀ s : Fin r', D.Adj (w s.castSucc) (w s.succ) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ hr' ↦ Nat.find_min hex hr'⟩
  obtain ⟨r, ⟨w, h0, hlast, hadj⟩, hmin⟩ := hmin_ex
  have hlt_ne : ∀ a b : Fin (r + 1), a.val < b.val → w a ≠ w b := by
    intro a b hlt hab
    let r' : ℕ := r - (b.val - a.val)
    have hr'_lt : r' < r := by omega
    let w' : Fin (r' + 1) → ι := fun k ↦
      if hk : k.val ≤ a.val then w ⟨k.val, by omega⟩
      else w ⟨k.val + (b.val - a.val), by omega⟩
    have hw'0 : w' 0 = u := by simp [w', h0]
    have hw'last : w' (Fin.last r') = v := by
      dsimp only [w', Fin.last]
      split_ifs with h
      · have ha_eq : r' = a.val := by omega
        have hb_eq : b.val = r := by omega
        have haa : w ⟨r', by omega⟩ = w a := congrArg w (Fin.ext ha_eq)
        have hba : w b = v := by
          rw [← hlast]
          exact congrArg w (Fin.ext hb_eq)
        rw [haa, hab, hba]
      · rw [← hlast]
        exact congrArg w (Fin.ext (by dsimp [r']; omega))
    have hw'adj : ∀ s : Fin r', D.Adj (w' s.castSucc) (w' s.succ) := by
      intro s
      dsimp only [w']
      by_cases h1 : s.val < a.val
      · have hle1 : s.val ≤ a.val := by omega
        have hle2 : s.val + 1 ≤ a.val := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hle1, hle2, ↓reduceDIte]
        exact hadj ⟨s.val, by omega⟩
      · by_cases h2 : s.val = a.val
        · have hle1 : s.val ≤ a.val := by omega
          have hnot2 : ¬ s.val + 1 ≤ a.val := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hle1, hnot2, ↓reduceDIte]
          have hwa : w ⟨s.val, by omega⟩ = w a := congrArg w (Fin.ext h2)
          rw [hwa, hab]
          have hbn : b.val < r := by omega
          have hsucc : (⟨s.val + 1 + (b.val - a.val), by omega⟩ : Fin (r + 1)) =
              (⟨b.val, hbn⟩ : Fin r).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
          rw [hsucc]
          exact hadj ⟨b.val, hbn⟩
        · have hnot1 : ¬ s.val ≤ a.val := by omega
          have hnot2 : ¬ s.val + 1 ≤ a.val := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hnot1, hnot2, ↓reduceDIte]
          have hidx : s.val + (b.val - a.val) < r := by omega
          have hsucc : (⟨s.val + 1 + (b.val - a.val), by omega⟩ : Fin (r + 1)) =
              (⟨s.val + (b.val - a.val), hidx⟩ : Fin r).succ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rw [hsucc]
          exact hadj ⟨s.val + (b.val - a.val), hidx⟩
    exact hmin r' hr'_lt ⟨w', hw'0, hw'last, hw'adj⟩
  -- Step 3: Deduce `r ≤ card ι - 1` from injectivity of `w`.
  have hinj : Function.Injective w := fun a b hab ↦ by
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact (hlt_ne a b hlt hab).elim
    · exact Fin.ext heq
    · exact (hlt_ne b a hgt hab.symm).elim
  have hcard : r + 1 ≤ Fintype.card ι := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective w hinj
  exact ⟨r, w, by omega, h0, hlast, hadj⟩

variable [DecidableEq ι]

/-- **Strongly connected support propagation** (Nedić–Ozdaglar):
if `D : Digraph ι` is strongly connected on a finite type `ι`, and each matrix `A n`
is entrywise nonnegative with `A n i i ≥ η` and `A n i j ≥ η` whenever `D.Adj j i`
(arc `j → i`), then every entry of `backwardProd A (k + m) k` for `m ≥ card ι - 1` is at least
`η ^ m`. -/
theorem pow_le_backwardProd_of_stronglyConnected {D : Digraph ι} (hconn : D.IsStronglyConnected)
    {A : ℕ → Matrix ι ι ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hnn : ∀ n i j, 0 ≤ A n i j)
    (hdiag : ∀ n i, η ≤ A n i i)
    (hadj : ∀ n i j, D.Adj j i → η ≤ A n i j)
    (k m : ℕ) (hm : Fintype.card ι - 1 ≤ m) (i j : ι) :
    η ^ m ≤ backwardProd A (k + m) k i j := by
  have hwalk : ∀ (t : ℕ) (w : Fin (t + 1) → ι),
      (∀ s : Fin t, w s.castSucc = w s.succ ∨ D.Adj (w s.castSucc) (w s.succ)) →
      η ^ t ≤ backwardProd A (k + t) k (w (Fin.last t)) (w 0) := by
    intro t
    induction t with
    | zero =>
      intro w _
      simp
    | succ t ih =>
      intro w hw
      have hprev := ih (fun x : Fin (t + 1) ↦ w x.castSucc) fun s ↦ hw s.castSucc
      have hlast_step := hw (Fin.last t)
      have hentry : η ≤ A (k + t) (w (Fin.last (t + 1))) (w (Fin.last t).castSucc) := by
        rcases hlast_step with heq | ha
        · rw [heq]; exact hdiag (k + t) _
        · exact hadj (k + t) _ _ ha
      rw [show k + (t + 1) = (k + t) + 1 by omega, backwardProd_succ_left (by omega),
        Matrix.mul_apply, pow_succ']
      calc η * η ^ t
          ≤ A (k + t) (w (Fin.last (t + 1))) (w (Fin.last t).castSucc) *
              backwardProd A (k + t) k (w (Fin.last t).castSucc) (w 0) :=
            mul_le_mul hentry hprev (pow_nonneg hη t) (hnn (k + t) _ _)
        _ ≤ ∑ l : ι, A (k + t) (w (Fin.last (t + 1))) l * backwardProd A (k + t) k l (w 0) :=
            Finset.single_le_sum (fun l _ ↦ mul_nonneg (hnn (k + t) _ l)
              (backwardProd_nonneg hnn (k + t) k l _)) (Finset.mem_univ _)
  obtain ⟨r, w, hrle, hw0, hwlast, hwadj⟩ := exists_walk_le_card_sub_one hconn j i
  have hrm : r ≤ m := le_trans hrle hm
  -- Pad `w` after index `r` with constant `i` up to length `m`.
  let wPad : Fin (m + 1) → ι := fun s ↦ if hs : s.val ≤ r then w ⟨s.val, by omega⟩ else i
  have hpad0 : wPad 0 = j := by simp [wPad, hw0]
  have hpadlast : wPad (Fin.last m) = i := by
    dsimp only [wPad, Fin.last]
    split_ifs with h
    · have hmr : m = r := by omega
      rw [← hwlast]
      exact congrArg w (Fin.ext hmr)
    · rfl
  have hpad_step : ∀ s : Fin m,
      wPad s.castSucc = wPad s.succ ∨ D.Adj (wPad s.castSucc) (wPad s.succ) := by
    intro s
    dsimp only [wPad]
    by_cases h1 : s.val < r
    · have hle1 : s.val ≤ r := by omega
      have hle2 : s.val + 1 ≤ r := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, hle1, hle2, ↓reduceDIte]
      exact Or.inr (hwadj ⟨s.val, h1⟩)
    · by_cases h2 : s.val = r
      · have hle1 : s.val ≤ r := by omega
        have hnot2 : ¬ s.val + 1 ≤ r := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hle1, hnot2, ↓reduceDIte]
        left
        rw [← hwlast]
        exact congrArg w (Fin.ext h2)
      · have hnot1 : ¬ s.val ≤ r := by omega
        have hnot2 : ¬ s.val + 1 ≤ r := by omega
        simp [hnot1, hnot2]
  have hres := hwalk m wPad hpad_step
  rwa [hpad0, hpadlast] at hres

end SupportPropagation

/-! ### 3. Uniform Positive Lower Bounds, Dobrushin Contraction, and Quantitative Ergodicity -/

section UniformErgodicity

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- If every entry of a matrix `P` is at least `c` (`0 ≤ c`), then its Dobrushin ergodicity
coefficient satisfies `dobrushinCoeff P ≤ 1 - c`. -/
theorem dobrushinCoeff_le_one_sub_of_entry_ge {P : Matrix ι ι ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hle : ∀ i j, c ≤ P i j) :
    dobrushinCoeff P ≤ 1 - c := by
  rw [dobrushinCoeff_def]
  have hinf : c ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun xy : ι × ι ↦ ∑ z : ι, min (P xy.1 z) (P xy.2 z)) := by
    rw [Finset.le_inf'_iff]
    intro xy _
    obtain ⟨z₀⟩ := ‹Nonempty ι›
    calc c ≤ min (P xy.1 z₀) (P xy.2 z₀) := le_min (hle xy.1 z₀) (hle xy.2 z₀)
      _ ≤ ∑ z : ι, min (P xy.1 z) (P xy.2 z) :=
          Finset.single_le_sum (fun z _ ↦ le_min (hc.trans (hle xy.1 z)) (hc.trans (hle xy.2 z)))
            (Finset.mem_univ z₀)
  linarith

variable [DecidableEq ι]

/-- Column-span contraction along any backward product of row-stochastic matrices whose `B`-step
blocks have all entries at least `c ∈ [0, 1]`. -/
theorem spanSeminorm_col_backwardProd_le {A : ℕ → Matrix ι ι ℝ}
    (hA : ∀ n, A n ∈ rowStochastic ℝ ι) {B : ℕ} (hB : 0 < B) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hblock : ∀ k i j, c ≤ backwardProd A (k + B) k i j) (t k : ℕ) (j : ι) :
    spanSeminorm (fun i ↦ backwardProd A t k i j) ≤ (1 - c) ^ ((t - k) / B) := by
  have h1c_nn : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hspan_le_one : ∀ (M : Matrix ι ι ℝ), M ∈ rowStochastic ℝ ι →
      spanSeminorm (fun i ↦ M i j) ≤ 1 := fun M hM ↦ by
    rw [spanSeminorm_le_iff]
    intro i₁ i₂
    have h1 : M i₁ j ≤ 1 := by
      rw [← sum_row_of_mem_rowStochastic hM i₁]
      exact Finset.single_le_sum (f := fun l ↦ M i₁ l)
        (fun l _ ↦ nonneg_of_mem_rowStochastic hM) (Finset.mem_univ j)
    have h2 : 0 ≤ M i₂ j := nonneg_of_mem_rowStochastic hM
    linarith
  suffices hgen : ∀ q : ℕ, ∀ t k : ℕ, q * B ≤ t - k →
      spanSeminorm (fun i ↦ backwardProd A t k i j) ≤ (1 - c) ^ q by
    exact hgen ((t - k) / B) t k (Nat.div_mul_le_self (t - k) B)
  intro q
  induction q with
  | zero =>
    intro t k _
    rw [pow_zero]
    exact hspan_le_one _ (backwardProd_mem_rowStochastic hA t k)
  | succ q ih =>
    intro t k hle
    have hktB : k + B ≤ t := by
      have : (q + 1) * B = q * B + B := Nat.succ_mul q B
      omega
    have hsplit : backwardProd A t k =
        backwardProd A t (t - B) * backwardProd A (t - B) k := by
      have h1 : k ≤ t - B := by omega
      have h2 : t - B ≤ t := Nat.sub_le t B
      exact (backwardProd_mul_backwardProd h1 h2).symm
    have hmul : (fun i ↦ backwardProd A t k i j) =
        backwardProd A t (t - B) *ᵥ (fun l ↦ backwardProd A (t - B) k l j) := by
      ext i
      rw [hsplit, Matrix.mul_apply]; rfl
    rw [hmul]
    have hblk_eq : t - B + B = t := by omega
    have hblk_stoch := backwardProd_mem_rowStochastic hA t (t - B)
    have hdob : dobrushinCoeff (backwardProd A t (t - B)) ≤ 1 - c := by
      have h := dobrushinCoeff_le_one_sub_of_entry_ge hc0 (hblock (t - B))
      rwa [hblk_eq] at h
    have hq_le : q * B ≤ (t - B) - k := by
      have : (q + 1) * B = q * B + B := Nat.succ_mul q B
      omega
    calc spanSeminorm (backwardProd A t (t - B) *ᵥ fun l ↦ backwardProd A (t - B) k l j)
        ≤ dobrushinCoeff (backwardProd A t (t - B)) *
            spanSeminorm (fun l ↦ backwardProd A (t - B) k l j) :=
          spanSeminorm_mulVec_le_dobrushinCoeff_mul hblk_stoch _
      _ ≤ (1 - c) * (1 - c) ^ q :=
          mul_le_mul hdob (ih (t - B) k hq_le) (spanSeminorm_nonneg _) h1c_nn
      _ = (1 - c) ^ (q + 1) := (pow_succ' (1 - c) q).symm

private lemma backwardProd_col_nested {A : ℕ → Matrix ι ι ℝ}
    (hA : ∀ n, A n ∈ rowStochastic ℝ ι) {k t s : ℕ} (hkt : k ≤ t) (hts : t ≤ s) (j : ι) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ backwardProd A t k i j) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ backwardProd A s k i j) ∧
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ backwardProd A s k i j) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ backwardProd A t k i j) := by
  have hP := backwardProd_mem_rowStochastic hA s t
  have hsplit := (backwardProd_mul_backwardProd hkt hts (Q := A)).symm
  let col : ι → ℝ := fun l ↦ backwardProd A t k l j
  have hrow_bounds : ∀ i : ι,
      Finset.univ.inf' Finset.univ_nonempty col ≤ backwardProd A s k i j ∧
      backwardProd A s k i j ≤ Finset.univ.sup' Finset.univ_nonempty col := by
    intro i
    rw [hsplit, Matrix.mul_apply]
    set m := Finset.univ.inf' Finset.univ_nonempty col
    set M := Finset.univ.sup' Finset.univ_nonempty col
    constructor
    · calc m = ∑ l, backwardProd A s t i l * m := by
            rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP i, one_mul]
        _ ≤ ∑ l, backwardProd A s t i l * col l :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
              (Finset.inf'_le col (Finset.mem_univ l)) (nonneg_of_mem_rowStochastic hP)
    · calc ∑ l, backwardProd A s t i l * col l
          ≤ ∑ l, backwardProd A s t i l * M :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' col (Finset.mem_univ l)) (nonneg_of_mem_rowStochastic hP)
        _ = M := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP i, one_mul]
  exact ⟨(Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ (hrow_bounds i).1,
    (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ (hrow_bounds i).2⟩

/-- **Quantitative ergodicity under uniform block positivity** (Seneta; Nedić–Ozdaglar):
if `A : ℕ → Matrix ι ι ℝ` is row-stochastic and every `B`-step backward product
(`B > 0`) has all entries bounded below by `c ∈ (0, 1]`, then `A` is ergodic with a unique
limiting probability sequence `π : ℕ → ι → ℝ` (`IsErgodicSeqWith A π`, hence the unique
`IsAbsProbSeq` of `A`), and for all `k ≤ t` and `i, j : ι`,
`|backwardProd A t k i j - π k j| ≤ (1 - c) ^ ((t - k) / B)`. -/
theorem exists_unique_ergodic_of_block_pos {A : ℕ → Matrix ι ι ℝ}
    (hA : ∀ n, A n ∈ rowStochastic ℝ ι) {B : ℕ} (hB : 0 < B) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hblock : ∀ k i j, c ≤ backwardProd A (k + B) k i j) :
    ∃! π : ℕ → ι → ℝ, IsErgodicSeqWith A π ∧
      ∀ k t : ℕ, k ≤ t → ∀ i j : ι,
        |backwardProd A t k i j - π k j| ≤ (1 - c) ^ ((t - k) / B) := by
  -- Step 1: Establish geometric decay `(1 - c) ^ (t / B) → 0`.
  have h1c_nn : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have h1c_lt : 1 - c < 1 := sub_lt_self 1 hc0
  have hpow_zero : Tendsto (fun t : ℕ ↦ (1 - c) ^ (t / B)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun q : ℕ ↦ (1 - c) ^ q) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h1c_nn h1c_lt
    have hdiv : Tendsto (fun t : ℕ ↦ t / B) atTop atTop :=
      tendsto_atTop_atTop.mpr fun q ↦ ⟨q * B, fun t ht ↦ (Nat.le_div_iff_mul_le hB).mpr ht⟩
    exact hbase.comp hdiv
  -- Step 2: Sandwich each column between monotone infima and antitone suprema to extract `π k j`.
  have hex_lim : ∀ k j, ∃ L : ℝ, ∀ t ≥ k, ∀ i : ι,
      |backwardProd A t k i j - L| ≤ (1 - c) ^ ((t - k) / B) := by
    intro k j
    let col : ℕ → ι → ℝ := fun n i ↦ backwardProd A (k + n) k i j
    let m : ℕ → ℝ := fun n ↦ Finset.univ.inf' Finset.univ_nonempty (col n)
    let M : ℕ → ℝ := fun n ↦ Finset.univ.sup' Finset.univ_nonempty (col n)
    have hm_mono : Monotone m := fun a b hab ↦
      (backwardProd_col_nested hA (Nat.le_add_right k a) (Nat.add_le_add_left hab k) j).1
    have hM_anti : Antitone M := fun a b hab ↦
      (backwardProd_col_nested hA (Nat.le_add_right k a) (Nat.add_le_add_left hab k) j).2
    have hm_le_M : ∀ n, m n ≤ M n := fun n ↦ by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact (Finset.inf'_le (col n) (Finset.mem_univ i₀)).trans
        (Finset.le_sup' (col n) (Finset.mem_univ i₀))
    have hm_bdd : BddAbove (Set.range m) :=
      ⟨M 0, by rintro _ ⟨n, rfl⟩; exact (hm_le_M n).trans (hM_anti (Nat.zero_le n))⟩
    set L := ⨆ n, m n
    have hm_le_L : ∀ n, m n ≤ L := fun n ↦ le_ciSup hm_bdd n
    have hL_le_M : ∀ n, L ≤ M n := fun n ↦
      ciSup_le fun r ↦ by
        rcases le_total r n with hrn | hnr
        · exact (hm_mono hrn).trans (hm_le_M n)
        · exact (hm_le_M r).trans (hM_anti hnr)
    refine ⟨L, fun t ht i ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    have h1 : m n ≤ col n i := Finset.inf'_le (col n) (Finset.mem_univ i)
    have h2 : col n i ≤ M n := Finset.le_sup' (col n) (Finset.mem_univ i)
    have h3 : m n ≤ L := hm_le_L n
    have h4 : L ≤ M n := hL_le_M n
    have hspan : M n - m n ≤ (1 - c) ^ ((k + n - k) / B) :=
      spanSeminorm_col_backwardProd_le hA hB hc0.le hc1 hblock (k + n) k j
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  choose π hπ_bd using hex_lim
  -- Step 3: Deduce matrix convergence `backwardProd A t k → 1 (π k)ᵀ` and `IsProbVec (π k)`.
  have hlim_mat : ∀ k : ℕ, Tendsto (fun t ↦ backwardProd A t k) atTop
      (𝓝 (Matrix.of fun _ j ↦ π k j)) := by
    intro k
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hshift : Tendsto (fun t : ℕ ↦ (1 - c) ^ ((t - k) / B)) atTop (𝓝 0) :=
      hpow_zero.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N + k, fun t ht ↦ by omega⟩)
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hshift) ε hε
    refine ⟨max k T, fun t ht ↦ ?_⟩
    have hkt : k ≤ t := le_trans (le_max_left _ _) ht
    have hTt : T ≤ t := le_trans (le_max_right _ _) ht
    have hdist := hT t hTt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg h1c_nn _)] at hdist
    rw [Real.dist_eq, Matrix.of_apply]
    exact (hπ_bd k j t hkt i).trans_lt hdist
  have hπ_nn : ∀ k j, 0 ≤ π k j := by
    intro k j
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hi := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp (hlim_mat k)) i₀)) j
    rw [Matrix.of_apply] at hi
    exact ge_of_tendsto' hi fun t ↦
      nonneg_of_mem_rowStochastic (backwardProd_mem_rowStochastic hA t k)
  have hπ_sum : ∀ k, ∑ j, π k j = 1 := by
    intro k
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hsum_lim : Tendsto (fun t ↦ ∑ j, backwardProd A t k i₀ j) atTop
        (𝓝 (∑ j, π k j)) :=
      tendsto_finsetSum _ fun j _ ↦ by
        simpa [Matrix.of_apply] using (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp (hlim_mat k)) i₀)) j
    have hconst : (fun t ↦ ∑ j, backwardProd A t k i₀ j) = fun _ ↦ 1 :=
      funext fun t ↦ sum_row_of_mem_rowStochastic (backwardProd_mem_rowStochastic hA t k) i₀
    rw [hconst] at hsum_lim
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  -- Step 4: Conclude existence and uniqueness of the ergodic limit sequence `π`.
  have herg : IsErgodicSeqWith A π :=
    isErgodicSeqWith_iff.mpr ⟨hA, fun k ↦ isProbVec_iff.mpr ⟨hπ_nn k, hπ_sum k⟩, hlim_mat⟩
  refine ⟨π, ⟨herg, fun k t hkt i j ↦ hπ_bd k j t hkt i⟩, ?_⟩
  rintro π' ⟨herg', _⟩
  exact herg'.eq herg

end UniformErgodicity

section KroneckerDisagreement

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Quantitative Kronecker contraction bound** for `backwardProd A t k - 1 (π k)ᵀ`:
if `|backwardProd A t k i j - π k j| ≤ C` entrywise (`0 ≤ C`), then for any real inner product
space `E` and `x : PiLp 2 (ι → E)`,
`‖kronIdMap (backwardProd A t k - vecMulVec 1 (π k)) x‖ ≤ card ι * C * ‖x‖`. -/
theorem norm_kronIdMap_sub_vecMulVec_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : ℕ → Matrix ι ι ℝ} {π : ℕ → ι → ℝ} {C : ℝ} (hC : 0 ≤ C) {t k : ℕ}
    (hbd : ∀ i j : ι, |backwardProd A t k i j - π k j| ≤ C) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap (backwardProd A t k - vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π k)) x‖ ≤
      (Fintype.card ι : ℝ) * C * ‖x‖ := by
  let M : Matrix ι ι ℝ := backwardProd A t k - vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π k)
  have hsum : ∑ i : ι, ∑ j : ι, M i j ^ 2 ≤ ((Fintype.card ι : ℝ) * C) ^ 2 := by
    calc ∑ i : ι, ∑ j : ι, M i j ^ 2
        ≤ ∑ _ : ι, ∑ _ : ι, C ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs (M i j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [M, vecMulVec_apply] using hbd i j) 2
      _ = ((Fintype.card ι : ℝ) * C) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  exact norm_kronIdMap_le_of_sum_sq_le (mul_nonneg (Nat.cast_nonneg _) hC) hsum x

/-- **Lifted disagreement contraction for an absolute probability sequence**: combining the
projector intertwining identity with `norm_kronIdMap_sub_vecMulVec_le` gives
`‖kronIdMap (1 - 1 (π t)ᵀ) (kronIdMap (backwardProd A t k) x)‖ ≤
  card ι * C * ‖kronIdMap (1 - 1 (π k)ᵀ) x‖`. -/
theorem norm_kronIdMap_disagreement_backwardProd_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : ℕ → Matrix ι ι ℝ} {π : ℕ → ι → ℝ}
    (hA : ∀ n, A n ∈ rowStochastic ℝ ι) (hπ : IsAbsProbSeq A π) {C : ℝ} (hC : 0 ≤ C)
    {k t : ℕ} (hkt : k ≤ t) (hbd : ∀ i j : ι, |backwardProd A t k i j - π k j| ≤ C)
    (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap ((1 : Matrix ι ι ℝ) - vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π t))
        (kronIdMap (backwardProd A t k) x)‖ ≤
      (Fintype.card ι : ℝ) * C *
        ‖kronIdMap ((1 : Matrix ι ι ℝ) - vecMulVec (fun _ : ι ↦ (1 : ℝ)) (π k)) x‖ := by
  have hinter := Matrix.IsAbsProbSeq.one_sub_vecMulVec_mul_backwardProd hA hπ hkt
  rw [← LinearMap.comp_apply, ← kronIdMap_mul, hinter, kronIdMap_mul, LinearMap.comp_apply]
  exact norm_kronIdMap_sub_vecMulVec_le hC hbd _

end KroneckerDisagreement

/-! ### 4. Push-Sum Row-Stochastic Similarity Transformation -/

section PushSumTransform

variable {ι : Type*}

/-- Given a column-stochastic matrix sequence `C : ℕ → Matrix ι ι ℝ` and the induced state
sequence `v : ℕ → ι → ℝ` satisfying `v (k + 1) = C k *ᵥ v k`, the push-sum similarity matrix
`pushSumMatrix C v k` has entries `C k i j * v k j / v (k + 1) i`
(i.e. `(diag (v (k + 1)))⁻¹ * C k * diagonal (v k)`). -/
@[expose] noncomputable def pushSumMatrix (C : ℕ → Matrix ι ι ℝ) (v : ℕ → ι → ℝ) (k : ℕ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ C k i j * v k j / v (k + 1) i

/-- Definitional unfolding of `pushSumMatrix`. -/
theorem pushSumMatrix_def (C : ℕ → Matrix ι ι ℝ) (v : ℕ → ι → ℝ) (k : ℕ) :
    pushSumMatrix C v k = Matrix.of fun i j ↦ C k i j * v k j / v (k + 1) i := rfl

/-- Entry evaluation formula for `pushSumMatrix`. -/
@[simp, grind =]
theorem pushSumMatrix_apply (C : ℕ → Matrix ι ι ℝ) (v : ℕ → ι → ℝ) (k : ℕ) (i j : ι) :
    pushSumMatrix C v k i j = C k i j * v k j / v (k + 1) i := rfl

/-- Entrywise lower bound for `pushSumMatrix C v k`: if `0 ≤ C k i j`, `0 ≤ v k j`, and
`0 < v (k + 1) i ≤ 1`, then `C k i j * v k j ≤ pushSumMatrix C v k i j`. -/
theorem mul_le_pushSumMatrix_apply {C : ℕ → Matrix ι ι ℝ} {v : ℕ → ι → ℝ} {k : ℕ} {i j : ι}
    (hCij : 0 ≤ C k i j) (hvj : 0 ≤ v k j)
    (hvi_pos : 0 < v (k + 1) i) (hvi_le : v (k + 1) i ≤ 1) :
    C k i j * v k j ≤ pushSumMatrix C v k i j := by
  rw [pushSumMatrix_apply, le_div_iff₀ hvi_pos]
  exact mul_le_of_le_one_right (mul_nonneg hCij hvj) hvi_le

variable [Fintype ι] [DecidableEq ι]

/-- Diagonal similarity factorization:
`pushSumMatrix C v k = diagonal (fun i ↦ (v (k + 1) i)⁻¹) * C k * diagonal (v k)`. -/
theorem pushSumMatrix_eq_diagonal_mul (C : ℕ → Matrix ι ι ℝ) (v : ℕ → ι → ℝ) (k : ℕ) :
    pushSumMatrix C v k =
      diagonal (fun i ↦ (v (k + 1) i)⁻¹) * C k * diagonal (v k) := by
  ext i j
  simp only [pushSumMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_inv_mul,
    mul_assoc]

/-- Whenever `C k` is nonnegative, `v k` and `v (k + 1)` are strictly positive, and
`v (k + 1) = C k *ᵥ v k`, `pushSumMatrix C v k` is row-stochastic. -/
theorem pushSumMatrix_mem_rowStochastic {C : ℕ → Matrix ι ι ℝ} {v : ℕ → ι → ℝ} {k : ℕ}
    (hCnn : ∀ i j, 0 ≤ C k i j) (hv : ∀ i, 0 < v k i) (hv1 : ∀ i, 0 < v (k + 1) i)
    (hrec : v (k + 1) = C k *ᵥ v k) :
    pushSumMatrix C v k ∈ rowStochastic ℝ ι := by
  refine ⟨fun i j ↦ div_nonneg (mul_nonneg (hCnn i j) (hv j).le) (hv1 i).le, ?_⟩
  ext i
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, pushSumMatrix_apply, ← Finset.sum_div]
  have hsum : ∑ j, C k i j * v k j = v (k + 1) i := (congrFun hrec i).symm
  rw [hsum, div_self (hv1 i).ne']

/-- Whenever `C` is column-stochastic and `v` is strictly positive with `∑ i, v k i = 1`, the
vector sequence `v` is an absolute probability sequence (`IsAbsProbSeq`) for `pushSumMatrix C v`. -/
theorem isAbsProbSeq_pushSumMatrix {C : ℕ → Matrix ι ι ℝ} {v : ℕ → ι → ℝ}
    (hC : ∀ k, C k ∈ colStochastic ℝ ι) (hv : ∀ k i, 0 < v k i)
    (hv_sum : ∀ k, ∑ i, v k i = 1) :
    IsAbsProbSeq (pushSumMatrix C v) v := by
  refine ⟨fun k ↦ ⟨fun i ↦ (hv k i).le, hv_sum k⟩, fun k ↦ ?_⟩
  ext j
  simp only [vecMul, dotProduct, pushSumMatrix_apply]
  have hcancel : ∀ i, v (k + 1) i * (C k i j * v k j / v (k + 1) i) = C k i j * v k j :=
    fun i ↦ mul_div_cancel₀ _ (hv (k + 1) i).ne'
  simp_rw [hcancel, ← Finset.sum_mul, sum_col_of_mem_colStochastic (hC k) j, one_mul]

end PushSumTransform

/-! ### 5. Euclidean Kronecker Bounds for Stochastic and Diagonal Matrices -/

section KroneckerStochasticBounds

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]

/-- Euclidean `L²` operator-norm bound for the Kronecker lift of a row-stochastic matrix:
if `A ∈ rowStochastic ℝ ι`, then `‖kronIdMap A x‖ ≤ √(card ι) * ‖x‖`. -/
theorem norm_kronIdMap_le_sqrt_card_of_mem_rowStochastic {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap A x‖ ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  have hsum : ∑ i : ι, ∑ j : ι, A i j ^ 2 ≤ Real.sqrt (Fintype.card ι) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : ι, ∑ j : ι, A i j ^ 2
        ≤ ∑ i : ι, ∑ j : ι, A i j :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [sq]
            exact mul_le_of_le_one_right (nonneg_of_mem_rowStochastic hA)
              (le_one_of_mem_rowStochastic hA)
      _ = Fintype.card ι := by simp [sum_row_of_mem_rowStochastic hA]
  exact norm_kronIdMap_le_of_sum_sq_le (Real.sqrt_nonneg _) hsum x

/-- Euclidean `L²` operator-norm bound for the Kronecker lift of a column-stochastic matrix:
if `B ∈ colStochastic ℝ ι`, then `‖kronIdMap B x‖ ≤ √(card ι) * ‖x‖`. -/
theorem norm_kronIdMap_le_sqrt_card_of_mem_colStochastic {B : Matrix ι ι ℝ}
    (hB : B ∈ colStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap B x‖ ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  have hsum : ∑ i : ι, ∑ j : ι, B i j ^ 2 ≤ Real.sqrt (Fintype.card ι) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : ι, ∑ j : ι, B i j ^ 2
        ≤ ∑ i : ι, ∑ j : ι, B i j :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [sq]
            exact mul_le_of_le_one_right (nonneg_of_mem_colStochastic hB)
              (le_one_of_mem_colStochastic hB)
      _ = ∑ j : ι, ∑ i : ι, B i j := Finset.sum_comm
      _ = Fintype.card ι := by simp [sum_col_of_mem_colStochastic hB]
  exact norm_kronIdMap_le_of_sum_sq_le (Real.sqrt_nonneg _) hsum x

/-- Euclidean `L²` operator-norm bound for the Kronecker lift of a diagonal matrix:
if `0 ≤ C` and `|v i| ≤ C` for all `i`, then `‖kronIdMap (diagonal v) x‖ ≤ C * ‖x‖`. -/
theorem norm_kronIdMap_diagonal_le {v : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, |v i| ≤ C) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap (diagonal v) x‖ ≤ C * ‖x‖ := by
  have hsq : ‖kronIdMap (diagonal v) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiag : kronIdMap (diagonal v) x i = v i • x i := by
      simp [kronIdMap_apply, diagonal_apply]
    rw [hdiag, norm_smul, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hv i) 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg _))

end KroneckerStochasticBounds

end Matrix
