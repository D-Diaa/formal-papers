module

public import PaperLib.Analysis.Matrix.SparseOperatorNorm
public import PaperLib.Probability.GaussianTail.ChiSquaredTail
public import PaperLib.Probability.LogSobolev.Gaussian
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.SymmetricOpNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Non-Asymptotic Entrywise and Sparse Operator-Norm Tails for Wishart Matrices

Non-asymptotic entrywise deviation and sparse $k$-restricted Euclidean operator-norm upper-tail
bounds for the normalized Wishart Gram matrix $n^{-1} G^\top G$
($G \sim \mathrm{stdGaussianMatrix}(n, d)$) under standard Lean axioms: entrywise deviation via
Laurent–Massart and polarization, submatrix spectral-norm concentration via Gaussian expectation
and Gaussian LSI, sparse $k$-operator norm union bounds, high-probability sample-complexity
theorems, `HasLaw` wrappers, and concrete witnesses.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Combinatorial and Measurability Helpers -/

section Helpers

/-- Elementary binomial upper bound: `(Nat.choose d k : ℝ) ≤ (Real.exp 1 * d / k) ^ k`. -/
theorem natChoose_le_exp_mul_div_pow {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    (Nat.choose d k : ℝ) ≤ (Real.exp 1 * (d : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (hk.trans hkd)
  set x : ℝ := (k : ℝ) / (d : ℝ)
  have hx_pos : 0 < x := by positivity
  have hsingle : x ^ k * (Nat.choose d k : ℝ) ≤ (1 + x) ^ d := by
    rw [add_comm, add_pow x 1 d]
    simpa only [one_pow, mul_one] using Finset.single_le_sum
      (f := fun m ↦ x ^ m * (1 : ℝ) ^ (d - m) * (Nat.choose d m : ℝ))
      (fun m _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd))
  have hexp : (1 + x) ^ d ≤ (Real.exp 1) ^ k := by
    calc (1 + x) ^ d ≤ (Real.exp x) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) d
      _ = Real.exp ((d : ℝ) * x) := (Real.exp_nat_mul x d).symm
      _ = Real.exp ((k : ℝ) * 1) := by congr 1; dsimp only [x]; field_simp [hd_pos.ne']
      _ = (Real.exp 1) ^ k := Real.exp_nat_mul 1 k
  have hxpow_pos : 0 < x ^ k := pow_pos hx_pos k
  calc (Nat.choose d k : ℝ)
      = (x ^ k * (Nat.choose d k : ℝ)) / x ^ k := by field_simp [hxpow_pos.ne']
    _ ≤ (Real.exp 1) ^ k / x ^ k := div_le_div_of_nonneg_right (hsingle.trans hexp) hxpow_pos.le
    _ = (Real.exp 1 * (d : ℝ) / (k : ℝ)) ^ k := by
          dsimp only [x]; rw [← div_pow]; congr 1; field_simp [hk_pos.ne', hd_pos.ne']

private lemma measurable_spectralNorm_matrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] : Measurable (Matrix.spectralNorm : Matrix m n ℝ → ℝ) := by
  rw [show (Matrix.spectralNorm : Matrix m n ℝ → ℝ) = fun M ↦ ‖M‖ from
    funext Matrix.spectralNorm_eq_l2OpNorm]
  exact continuous_norm.measurable

private lemma measurable_wishartGram_entry {n d : ℕ} (i j : Fin d) :
    Measurable (fun G : Matrix (Fin n) (Fin d) ℝ ↦ ((n : ℝ)⁻¹ • (Gᵀ * G)) i j) := by
  rw [show (fun G : Matrix (Fin n) (Fin d) ℝ ↦ ((n : ℝ)⁻¹ • (Gᵀ * G)) i j) =
      fun G ↦ (n : ℝ)⁻¹ * ∑ r : Fin n, G r i * G r j from
    funext fun G ↦ by simp [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]]
  exact (Finset.measurable_sum Finset.univ fun r _ ↦
    Matrix.measurable_apply.mul Matrix.measurable_apply).const_mul _

private lemma measurable_submatrix_wishartGram {n d : ℕ} {κ : Type*} (f : κ → Fin d) :
    Measurable (fun G : Matrix (Fin n) (Fin d) ℝ ↦ ((n : ℝ)⁻¹ • (Gᵀ * G)).submatrix f f) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_wishartGram_entry (f i) (f j)

private lemma measurable_finset_sup' {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Measurable (f b)) :
    Measurable (fun a ↦ s.sup' hs (fun b ↦ f b a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | insert b t hb ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · change Measurable fun a ↦ ({b} : Finset β).sup' hs (fun c ↦ f c a)
      rw [show (fun a ↦ ({b} : Finset β).sup' hs (fun c ↦ f c a)) = f b from
        funext fun a ↦ Finset.sup'_singleton (fun c ↦ f c a)]
      exact hf b (Finset.mem_singleton_self b)
    · rw [show (fun a ↦ (insert b t).sup' hs (fun c ↦ f c a)) =
          fun a ↦ max (f b a) (t.sup' ht (fun c ↦ f c a)) from
        funext fun a ↦ Finset.sup'_insert ht (fun c ↦ f c a)]
      exact (hf b (Finset.mem_insert_self b t)).max
        (ih ht fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma measurable_wishartGram_sparseOpNorm (n d k : ℕ) :
    Measurable (fun G : Matrix (Fin n) (Fin d) ℝ ↦
      Matrix.sparseOpNorm ((n : ℝ)⁻¹ • (Gᵀ * G)) k) := by
  rw [show (fun G : Matrix (Fin n) (Fin d) ℝ ↦
      Matrix.sparseOpNorm ((n : ℝ)⁻¹ • (Gᵀ * G)) k) =
      fun G ↦ ((Finset.univ : Finset (Finset (Fin d))).filter (fun S ↦ S.card ≤ k)).sup'
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        (fun S ↦ Matrix.spectralNorm
          (((n : ℝ)⁻¹ • (Gᵀ * G)).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))) from
    funext fun G ↦ Matrix.sparseOpNorm_def _ k]
  exact measurable_finset_sup' _ _ _ fun S _ ↦
    measurable_spectralNorm_matrix.comp (measurable_submatrix_wishartGram _)

private lemma measurableSet_wishartGram_entrywise_gt (n d : ℕ) (ε : ℝ) :
    MeasurableSet {G : Matrix (Fin n) (Fin d) ℝ |
      ∃ i j : Fin d, ε < |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)|} := by
  rw [show {G : Matrix (Fin n) (Fin d) ℝ |
      ∃ i j : Fin d, ε < |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)|} =
      ⋃ p : Fin d × Fin d, {G : Matrix (Fin n) (Fin d) ℝ |
        ε < |((n : ℝ)⁻¹ • (Gᵀ * G)) p.1 p.2 - (if p.1 = p.2 then 1 else 0)|} from by
    ext G; simp [Prod.exists]]
  exact MeasurableSet.iUnion fun p ↦ measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_wishartGram_entry p.1 p.2).sub_const _))

private lemma measurableSet_wishartGram_entrywise_le (n d : ℕ) (ε : ℝ) :
    MeasurableSet {G : Matrix (Fin n) (Fin d) ℝ |
      ∀ i j : Fin d, |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)| ≤ ε} := by
  rw [show {G : Matrix (Fin n) (Fin d) ℝ |
      ∀ i j : Fin d, |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)| ≤ ε} =
      ⋂ p : Fin d × Fin d, {G : Matrix (Fin n) (Fin d) ℝ |
        |((n : ℝ)⁻¹ • (Gᵀ * G)) p.1 p.2 - (if p.1 = p.2 then 1 else 0)| ≤ ε} from by
    ext G; simp [Prod.forall]]
  exact MeasurableSet.iInter fun p ↦ measurableSet_le
    (continuous_abs.measurable.comp ((measurable_wishartGram_entry p.1 p.2).sub_const _))
    measurable_const

private lemma measurableSet_wishartGram_sparseOpNorm_gt (n d k : ℕ) (τ : ℝ) :
    MeasurableSet {G : Matrix (Fin n) (Fin d) ℝ |
      τ < Matrix.sparseOpNorm ((n : ℝ)⁻¹ • (Gᵀ * G)) k} :=
  measurableSet_lt measurable_const (measurable_wishartGram_sparseOpNorm n d k)

private lemma measurableSet_wishartGram_entrywise_and_sparseOpNorm_le (n d k : ℕ) (ε : ℝ) :
    MeasurableSet {G : Matrix (Fin n) (Fin d) ℝ |
      (∀ i j : Fin d, |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)| ≤ ε) ∧
      Matrix.sparseOpNorm ((n : ℝ)⁻¹ • (Gᵀ * G)) k ≤ 1 + ε} :=
  (measurableSet_wishartGram_entrywise_le n d ε).inter
    (measurableSet_le (measurable_wishartGram_sparseOpNorm n d k) measurable_const)

end Helpers

/-! ### 2. Entrywise Concentration via Laurent–Massart and Polarization -/

section EntrywiseConcentration

private lemma measureReal_wishartGram_unit_vec_gt_le {n d : ℕ} (hn : 1 ≤ n)
    {w : Fin d → ℝ} (hw : ∑ a : Fin d, w a ^ 2 = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ |
          ε < |(n : ℝ)⁻¹ * (∑ r : Fin n, (∑ a : Fin d, G r a * w a) ^ 2) - 1|} ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / 16) := by
  let Q : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun a _ ↦ w a
  have hQ : Qᵀ * Q = 1 := by
    ext a b; fin_cases a; fin_cases b; simpa [Q, Matrix.mul_apply, sq] using hw
  let U : Matrix (Fin n) (Fin d) ℝ → EuclideanSpace ℝ (Fin n × Fin 1) :=
    fun G ↦ WithLp.toLp 2 fun p : Fin n × Fin 1 ↦ (G * Q) p.1 p.2
  have hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n × Fin 1))) (stdGaussianMatrix n d) :=
    ((measurePreserving_toEuclidean_stdGaussianMatrix n 1).comp
      (measurePreserving_mul_right_stdGaussianMatrix hQ)).hasLaw
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n × Fin 1)) = n := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_one]
  have hdim_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n × Fin 1)) := by
    rw [hdim]; exact hn
  have hnorm_sq (G : Matrix (Fin n) (Fin d) ℝ) :
      ‖U G‖ ^ 2 = ∑ r : Fin n, (∑ a : Fin d, G r a * w a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [U, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, Fin.sum_univ_one,
      Matrix.mul_apply, Q, Matrix.of_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set x : ℝ := (n : ℝ) * ε ^ 2 / 16
  have hsqrt_nx : Real.sqrt ((n : ℝ) * x) = (n : ℝ) * ε / 4 := by
    rw [show (n : ℝ) * x = ((n : ℝ) * ε / 4) ^ 2 by dsimp only [x]; ring,
      Real.sqrt_sq (by positivity)]
  have hup_thresh : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) * x) + 2 * x ≤ (n : ℝ) * (1 + ε) := by
    rw [hsqrt_nx]; have hε_sq : ε ^ 2 ≤ ε / 2 := by nlinarith
    dsimp only [x]; nlinarith
  have hlo_thresh : (n : ℝ) * (1 - ε) ≤ (n : ℝ) - 2 * Real.sqrt ((n : ℝ) * x) := by
    rw [hsqrt_nx]; nlinarith
  let A : Set (Matrix (Fin n) (Fin d) ℝ) :=
    {G | (Module.finrank ℝ (EuclideanSpace ℝ (Fin n × Fin 1)) : ℝ) +
      2 * Real.sqrt ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n × Fin 1)) : ℝ) * x) + 2 * x ≤
      ‖U G‖ ^ 2}
  let B : Set (Matrix (Fin n) (Fin d) ℝ) :=
    {G | ‖U G‖ ^ 2 ≤ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n × Fin 1)) : ℝ) -
      2 * Real.sqrt ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n × Fin 1)) : ℝ) * x)}
  have hsub : {G : Matrix (Fin n) (Fin d) ℝ |
      ε < |(n : ℝ)⁻¹ * (∑ r : Fin n, (∑ a : Fin d, G r a * w a) ^ 2) - 1|} ⊆ A ∪ B := by
    intro G hG
    simp only [Set.mem_ofPred_eq, Set.mem_union, A, B, hdim, hnorm_sq] at hG ⊢
    rcases lt_abs.mp hG with hpos | hneg
    · left; exact hup_thresh.trans ((lt_inv_mul_iff₀ hn_pos).mp (by linarith)).le
    · right; exact ((inv_mul_lt_iff₀ hn_pos).mp (by linarith)).le.trans hlo_thresh
  have hA_le := hU.measureReal_norm_sq_ge_laurent_massart (x := x) (by positivity)
  have hB_le := hU.measureReal_norm_sq_le_laurent_massart hdim_pos (x := x) (by positivity)
  rw [show -x = -(n : ℝ) * ε ^ 2 / 16 by dsimp only [x]; ring] at hA_le hB_le
  refine (measureReal_mono hsub).trans ((measureReal_union_le A B).trans (by linarith))

/-- Diagonal entrywise concentration for normalized Wishart matrices. -/
theorem measureReal_wishartGram_diag_gt_le {n d : ℕ} (hn : 1 ≤ n) (i : Fin d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ | ε < |((n : ℝ)⁻¹ • (Gᵀ * G)) i i - 1|} ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / 16) := by
  let w : Fin d → ℝ := fun a ↦ if a = i then 1 else 0
  have hw : ∑ a : Fin d, w a ^ 2 = 1 := by simp [w]
  have hset : {G : Matrix (Fin n) (Fin d) ℝ | ε < |((n : ℝ)⁻¹ • (Gᵀ * G)) i i - 1|} =
      {G : Matrix (Fin n) (Fin d) ℝ |
        ε < |(n : ℝ)⁻¹ * (∑ r : Fin n, (∑ a : Fin d, G r a * w a) ^ 2) - 1|} := by
    ext G
    simp only [Set.mem_ofPred_eq, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    have hsum : (∑ r : Fin n, G r i * G r i) =
        ∑ r : Fin n, (∑ a : Fin d, G r a * w a) ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by simp [w, sq]
    rw [hsum]
  rw [hset]
  exact measureReal_wishartGram_unit_vec_gt_le hn hw hε0 hε1

private lemma sum_eq_add_of_ne {ι : Type*} [Fintype ι]
    {i j : ι} (hij : i ≠ j) (f : ι → ℝ) (hf : ∀ a, a ≠ i → a ≠ j → f a = 0) :
    ∑ a : ι, f a = f i + f j := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {i, j})
    (fun a _ ha ↦ hf a (fun h ↦ ha (by simp [h])) (fun h ↦ ha (by simp [h]))),
    Finset.sum_pair hij]

/-- Off-diagonal entrywise concentration for normalized Wishart matrices via polarization. -/
theorem measureReal_wishartGram_offDiag_gt_le {n d : ℕ} (hn : 1 ≤ n)
    {i j : Fin d} (hij : i ≠ j) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ | ε < |((n : ℝ)⁻¹ • (Gᵀ * G)) i j|} ≤
      4 * Real.exp (-(n : ℝ) * ε ^ 2 / 16) := by
  set c : ℝ := (Real.sqrt 2)⁻¹
  have hc_sq : c ^ 2 = 1 / 2 := by dsimp only [c]; rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  let w₁ : Fin d → ℝ := fun a ↦ (if a = i then c else 0) + (if a = j then c else 0)
  let w₂ : Fin d → ℝ := fun a ↦ (if a = i then c else 0) - (if a = j then c else 0)
  have hw₁ : ∑ a : Fin d, w₁ a ^ 2 = 1 := by
    rw [sum_eq_add_of_ne hij _ fun a hai haj ↦ by simp [w₁, hai, haj]]
    simp only [w₁, ↓reduceIte, hij, hij.symm, add_zero, zero_add, hc_sq]; norm_num
  have hw₂ : ∑ a : Fin d, w₂ a ^ 2 = 1 := by
    rw [sum_eq_add_of_ne hij _ fun a hai haj ↦ by simp [w₂, hai, haj]]
    simp only [w₂, ↓reduceIte, hij, hij.symm, sub_zero, zero_sub, neg_sq, hc_sq]; norm_num
  have hlin₁ (G : Matrix (Fin n) (Fin d) ℝ) (r : Fin n) :
      ∑ a : Fin d, G r a * w₁ a = (G r i + G r j) * c := by
    rw [sum_eq_add_of_ne hij _ fun a hai haj ↦ by simp [w₁, hai, haj]]
    simp only [w₁, ↓reduceIte, hij, hij.symm, add_zero, zero_add]; ring
  have hlin₂ (G : Matrix (Fin n) (Fin d) ℝ) (r : Fin n) :
      ∑ a : Fin d, G r a * w₂ a = (G r i - G r j) * c := by
    rw [sum_eq_add_of_ne hij _ fun a hai haj ↦ by simp [w₂, hai, haj]]
    simp only [w₂, ↓reduceIte, hij, hij.symm, sub_zero, zero_sub]; ring
  let E₁ : Set (Matrix (Fin n) (Fin d) ℝ) :=
    {G | ε < |(n : ℝ)⁻¹ * (∑ r : Fin n, (∑ a : Fin d, G r a * w₁ a) ^ 2) - 1|}
  let E₂ : Set (Matrix (Fin n) (Fin d) ℝ) :=
    {G | ε < |(n : ℝ)⁻¹ * (∑ r : Fin n, (∑ a : Fin d, G r a * w₂ a) ^ 2) - 1|}
  have hsub : {G : Matrix (Fin n) (Fin d) ℝ | ε < |((n : ℝ)⁻¹ • (Gᵀ * G)) i j|} ⊆ E₁ ∪ E₂ := by
    intro G hG
    simp only [Set.mem_ofPred_eq, Set.mem_union, E₁, E₂, hlin₁, hlin₂] at hG ⊢
    set S₁ : ℝ := (n : ℝ)⁻¹ * ∑ r : Fin n, ((G r i + G r j) * c) ^ 2
    set S₂ : ℝ := (n : ℝ)⁻¹ * ∑ r : Fin n, ((G r i - G r j) * c) ^ 2
    have hpol : ((n : ℝ)⁻¹ • (Gᵀ * G)) i j = (1 / 2 : ℝ) * (S₁ - 1) - (1 / 2 : ℝ) * (S₂ - 1) := by
      simp only [S₁, S₂, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
      have hterm (r : Fin n) :
          (1 / 2 : ℝ) * ((G r i + G r j) * c) ^ 2 - (1 / 2 : ℝ) * ((G r i - G r j) * c) ^ 2 =
            G r i * G r j := by linear_combination 2 * (G r i * G r j) * hc_sq
      rw [Finset.sum_congr rfl fun r _ ↦ (hterm r).symm, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have habs : |((n : ℝ)⁻¹ • (Gᵀ * G)) i j| ≤ (1 / 2 : ℝ) * |S₁ - 1| + (1 / 2 : ℝ) * |S₂ - 1| := by
      rw [hpol, sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num)])
    by_contra hnot; push Not at hnot; linarith
  have hE₁ := measureReal_wishartGram_unit_vec_gt_le hn hw₁ hε0 hε1
  have hE₂ := measureReal_wishartGram_unit_vec_gt_le hn hw₂ hε0 hε1
  refine (measureReal_mono hsub).trans ((measureReal_union_le E₁ E₂).trans (by linarith))

/-- Single-entry deviation bound for normalized Wishart matrices. -/
theorem measureReal_wishartGram_entry_gt_le {n d : ℕ} (hn : 1 ≤ n) (i j : Fin d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ |
          ε < |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)|} ≤
      4 * Real.exp (-(n : ℝ) * ε ^ 2 / 16) := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    linarith [measureReal_wishartGram_diag_gt_le hn i hε0 hε1,
      (Real.exp_pos (-(n : ℝ) * ε ^ 2 / 16)).le]
  · simp only [hij, ↓reduceIte, sub_zero]
    exact measureReal_wishartGram_offDiag_gt_le hn hij hε0 hε1

/-- Uniform entrywise deviation bound for normalized Wishart matrices. -/
theorem measureReal_wishartGram_entrywise_gt_le {n d : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ |
          ∃ i j : Fin d, ε < |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)|} ≤
      4 * (d : ℝ) ^ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / 16) := by
  rw [show {G : Matrix (Fin n) (Fin d) ℝ |
      ∃ i j : Fin d, ε < |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)|} =
      ⋃ p ∈ (Finset.univ : Finset (Fin d × Fin d)), {G : Matrix (Fin n) (Fin d) ℝ |
        ε < |((n : ℝ)⁻¹ • (Gᵀ * G)) p.1 p.2 - (if p.1 = p.2 then 1 else 0)|} from by
    ext G; simp [Prod.exists]]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun p _ ↦
    measureReal_wishartGram_entry_gt_le hn p.1 p.2 hε0 hε1).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]; ring

end EntrywiseConcentration

/-! ### 3. Submatrix Spectral-Norm Concentration via Expectation and Gaussian LSI -/

section SubmatrixSpectralConcentration

/-- Expected spectral norm bound for standard Gaussian matrices. -/
theorem integral_spectralNorm_stdGaussianMatrix_le (n k : ℕ) :
    ∫ A, Matrix.spectralNorm A ∂(stdGaussianMatrix n k) ≤
      Real.sqrt (n : ℝ) + Real.sqrt (k : ℝ) := by
  let Iₙ : Matrix (Fin n) (Fin n) ℝ := 1
  let Iₖ : Matrix (Fin k) (Fin k) ℝ := 1
  have hchevet := integral_opNorm_mul_mul_stdGaussianMatrix_le Iₙ Iₖ
  have hnorm_eq (A : Matrix (Fin n) (Fin k) ℝ) :
      ‖(Iₙ * A * Iₖ).toEuclideanLin.toContinuousLinearMap‖ = Matrix.spectralNorm A := by
    dsimp only [Iₙ, Iₖ]; rw [Matrix.one_mul, Matrix.mul_one, Matrix.spectralNorm_def]
  simp_rw [hnorm_eq] at hchevet
  have hI_norm (m : ℕ) :
      ‖(1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    rw [← Matrix.spectralNorm_def, Matrix.spectralNorm_eq_l2OpNorm]; exact Matrix.l2_opNorm_one_le
  rw [show (Iₙᵀ * Iₙ).trace = (n : ℝ) by simp [Iₙ, Matrix.trace_one],
    show (Iₖᵀ * Iₖ).trace = (k : ℝ) by simp [Iₖ, Matrix.trace_one]] at hchevet
  have h1 := mul_le_mul_of_nonneg_right (hI_norm n) (Real.sqrt_nonneg (k : ℝ))
  have h2 := mul_le_mul_of_nonneg_left (hI_norm k) (Real.sqrt_nonneg (n : ℝ))
  linarith

private lemma lipschitzWith_spectralNorm_euclidean (n k : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n × Fin k) ↦
      Matrix.spectralNorm (Matrix.of fun i j ↦ x.ofLp (i, j))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let A : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ x.ofLp (i, j)
  let B : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ y.ofLp (i, j)
  have hsub1 : Matrix.spectralNorm A - Matrix.spectralNorm B ≤ Matrix.spectralNorm (A - B) :=
    sub_le_iff_le_add.mpr (by simpa [sub_add_cancel] using Matrix.spectralNorm_add_le (A - B) B)
  have hsub2 : Matrix.spectralNorm B - Matrix.spectralNorm A ≤ Matrix.spectralNorm (A - B) :=
    sub_le_iff_le_add.mpr (by
      simpa [sub_add_cancel, Matrix.spectralNorm_sub_rev B A] using
        Matrix.spectralNorm_add_le (B - A) A)
  have habs : dist (Matrix.spectralNorm A) (Matrix.spectralNorm B) ≤
      Matrix.spectralNorm (A - B) := (Real.dist_eq _ _).symm ▸ abs_sub_le_iff.mpr ⟨hsub1, hsub2⟩
  open scoped Matrix.Norms.Frobenius in
  have hfrob : Matrix.spectralNorm (A - B) ≤ ‖A - B‖ :=
    Matrix.spectralNorm_le_frobenius_norm (A - B)
  open scoped Matrix.Norms.Frobenius in
  have hnorm_eq : ‖A - B‖ = ‖x - y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin n, ∑ j : Fin k, ‖(A - B) i j‖ ^ (2 : ℝ)) =
        ∑ p : Fin n × Fin k, ‖(x - y) p‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [A, B, Real.norm_eq_abs]
    rw [hsum, ← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    norm_num
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  exact habs.trans (hfrob.trans_eq hnorm_eq)

/-- Non-strict spectral-norm upper tail for standard Gaussian matrices. -/
theorem measureReal_spectralNorm_stdGaussianMatrix_ge_le (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix n k).real
        {A : Matrix (Fin n) (Fin k) ℝ |
          Real.sqrt (n : ℝ) + Real.sqrt (k : ℝ) + t ≤ Matrix.spectralNorm A} ≤
      Real.exp (-t ^ 2 / 2) := by
  let μ : Measure (Fin n × Fin k → ℝ) := Measure.pi fun _ : Fin n × Fin k ↦ gaussianReal 0 1
  let φ : (Fin n × Fin k → ℝ) → Matrix (Fin n) (Fin k) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ x (i, j)
  have hmp : MeasurePreserving φ μ (stdGaussianMatrix n k) :=
    measurePreserving_of_pi_stdGaussianMatrix n k
  let f : (Fin n × Fin k → ℝ) → ℝ := fun x ↦ Matrix.spectralNorm (φ x)
  have hf_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n × Fin k) ↦ f x.ofLp) :=
    lipschitzWith_spectralNorm_euclidean n k
  have hmean : ∫ x, f x ∂μ ≤ Real.sqrt (n : ℝ) + Real.sqrt (k : ℝ) := by
    rw [← integral_map (μ := μ) hmp.measurable.aemeasurable
      measurable_spectralNorm_matrix.aestronglyMeasurable, hmp.map_eq]
    exact integral_spectralNorm_stdGaussianMatrix_le n k
  have hpi_tail := measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith hf_lip ht
  simp only [NNReal.coe_one, one_pow, mul_one] at hpi_tail
  have hsub : {x : Fin n × Fin k → ℝ |
      Real.sqrt (n : ℝ) + Real.sqrt (k : ℝ) + t ≤ f x} ⊆
      {x : Fin n × Fin k → ℝ | t ≤ f x - ∫ y, f y ∂μ} :=
    fun x hx ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; linarith
  have hmeas_set : MeasurableSet {A : Matrix (Fin n) (Fin k) ℝ |
      Real.sqrt (n : ℝ) + Real.sqrt (k : ℝ) + t ≤ Matrix.spectralNorm A} :=
    measurableSet_le measurable_const measurable_spectralNorm_matrix
  rw [← hmp.measureReal_preimage hmeas_set.nullMeasurableSet]
  exact (measureReal_mono hsub).trans hpi_tail

/-- Strict spectral-norm upper tail for standard Gaussian matrices. -/
theorem measureReal_spectralNorm_stdGaussianMatrix_gt_le (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix n k).real
        {A : Matrix (Fin n) (Fin k) ℝ |
          Real.sqrt (n : ℝ) + Real.sqrt (k : ℝ) + t < Matrix.spectralNorm A} ≤
      Real.exp (-t ^ 2 / 2) := by
  refine (measureReal_mono ?_).trans (measureReal_spectralNorm_stdGaussianMatrix_ge_le n k ht)
  intro A (hA : Real.sqrt (n : ℝ) + Real.sqrt (k : ℝ) + t < Matrix.spectralNorm A)
  exact hA.le

/-- Principal submatrix spectral norm of a normalized Wishart matrix. -/
theorem spectralNorm_submatrix_wishartGram {n d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) (Fin d) ℝ) (f : κ → Fin d) :
    Matrix.spectralNorm (((n : ℝ)⁻¹ • (Gᵀ * G)).submatrix f f) =
      (n : ℝ)⁻¹ * Matrix.spectralNorm (G.submatrix id f) ^ 2 := by
  rw [show ((n : ℝ)⁻¹ • (Gᵀ * G)).submatrix f f =
      (n : ℝ)⁻¹ • ((G.submatrix id f)ᵀ * (G.submatrix id f)) from by
    ext i j; simp [Matrix.mul_apply],
    Matrix.spectralNorm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
    Matrix.spectralNorm_transpose_mul_self]

/-- Single-submatrix Wishart spectral-norm upper tail. -/
theorem measureReal_wishartGram_submatrix_gt_le {n d : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ |
          (1 + Real.sqrt ((S.card : ℝ) / (n : ℝ)) + t / Real.sqrt (n : ℝ)) ^ 2 <
            Matrix.spectralNorm
              (((n : ℝ)⁻¹ • (Gᵀ * G)).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))} ≤
      Real.exp (-t ^ 2 / 2) := by
  let k : ℕ := S.card
  let e : S ≃ Fin k := S.equivFin
  let ι : Fin k → Fin d := fun j ↦ (e.symm j).1
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp e.symm.injective
  let Q : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun a j ↦ if a = ι j then 1 else 0
  have hQ : Qᵀ * Q = 1 := by
    ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
    by_cases hj : j₁ = j₂
    · subst hj; simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (ι j₁) (fun a _ ha ↦ by simp [ha])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun a _ ↦ by
        by_cases ha : a = ι j₁
        · subst ha; have hne : ι j₁ ≠ ι j₂ := fun h ↦ hj (hι_inj h); simp [hne]
        · simp [ha]
  have hmp : MeasurePreserving (fun G : Matrix (Fin n) (Fin d) ℝ ↦ G * Q)
      (stdGaussianMatrix n d) (stdGaussianMatrix n k) :=
    measurePreserving_mul_right_stdGaussianMatrix hQ
  have hmul_eq (G : Matrix (Fin n) (Fin d) ℝ) : G * Q = G.submatrix id ι := by
    ext r j; rw [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    simp only [Q, Matrix.of_apply]
    rw [Finset.sum_eq_single (ι j) (fun a _ ha ↦ by simp [ha])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hnorm_eq (G : Matrix (Fin n) (Fin d) ℝ) :
      Matrix.spectralNorm
          (((n : ℝ)⁻¹ • (Gᵀ * G)).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)) =
        (n : ℝ)⁻¹ * Matrix.spectralNorm (G * Q) ^ 2 := by
    rw [spectralNorm_submatrix_wishartGram G (fun i : S ↦ i.1), hmul_eq]; congr 2
    rw [show G.submatrix id (fun i : S ↦ i.1) =
        (G.submatrix id ι).submatrix (Equiv.refl (Fin n)) e from by ext r i; simp [ι],
      Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_eq_l2OpNorm,
      Matrix.l2_opNorm_submatrix_equiv]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hthresh_eq :
      (1 + Real.sqrt ((S.card : ℝ) / (n : ℝ)) + t / Real.sqrt (n : ℝ)) ^ 2 =
        (n : ℝ)⁻¹ * (Real.sqrt (n : ℝ) + Real.sqrt (k : ℝ) + t) ^ 2 := by
    have h1 : 1 + Real.sqrt ((S.card : ℝ) / (n : ℝ)) + t / Real.sqrt (n : ℝ) =
        (Real.sqrt (n : ℝ) + Real.sqrt (k : ℝ) + t) / Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_div (Nat.cast_nonneg S.card)]
      change (1 : ℝ) + Real.sqrt (k : ℝ) / Real.sqrt (n : ℝ) + t / Real.sqrt (n : ℝ) =
        (Real.sqrt (n : ℝ) + Real.sqrt (k : ℝ) + t) / Real.sqrt (n : ℝ)
      field_simp [hsqrt_n_pos.ne']
    rw [h1, div_pow, Real.sq_sqrt hn_pos.le, div_eq_inv_mul]
  have hpre : {G : Matrix (Fin n) (Fin d) ℝ |
      (1 + Real.sqrt ((S.card : ℝ) / (n : ℝ)) + t / Real.sqrt (n : ℝ)) ^ 2 <
        Matrix.spectralNorm
          (((n : ℝ)⁻¹ • (Gᵀ * G)).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))} =
      (fun G : Matrix (Fin n) (Fin d) ℝ ↦ G * Q) ⁻¹'
        {A : Matrix (Fin n) (Fin k) ℝ |
          Real.sqrt (n : ℝ) + Real.sqrt (k : ℝ) + t < Matrix.spectralNorm A} := by
    ext G; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hnorm_eq, hthresh_eq]
    rw [mul_lt_mul_iff_right₀ (inv_pos.mpr hn_pos)]
    exact sq_lt_sq₀ (by positivity) (Matrix.spectralNorm_nonneg _)
  have hmeas_A : MeasurableSet {A : Matrix (Fin n) (Fin k) ℝ |
      Real.sqrt (n : ℝ) + Real.sqrt (k : ℝ) + t < Matrix.spectralNorm A} :=
    measurableSet_lt measurable_const measurable_spectralNorm_matrix
  rw [hpre, hmp.measureReal_preimage hmeas_A.nullMeasurableSet]
  exact measureReal_spectralNorm_stdGaussianMatrix_gt_le n k ht

end SubmatrixSpectralConcentration

/-! ### 4. Sparse `k`-Operator Norm Upper Tail Bound -/

section SparseOperatorNormTail

/-- Sparse `k`-operator norm upper tail for normalized Wishart matrices. -/
theorem measureReal_wishartGram_sparseOpNorm_gt_le {n d k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkd : k ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ |
          (1 + Real.sqrt ((k : ℝ) / (n : ℝ)) + t / Real.sqrt (n : ℝ)) ^ 2 <
            Matrix.sparseOpNorm ((n : ℝ)⁻¹ • (Gᵀ * G)) k} ≤
      (Real.exp 1 * (d : ℝ) / (k : ℝ)) ^ k * Real.exp (-t ^ 2 / 2) := by
  let T : Finset (Finset (Fin d)) := (Finset.univ : Finset (Fin d)).powersetCard k
  have hT_ne : T.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hkd)
  set τ : ℝ := (1 + Real.sqrt ((k : ℝ) / (n : ℝ)) + t / Real.sqrt (n : ℝ)) ^ 2
  rw [show {G : Matrix (Fin n) (Fin d) ℝ | τ < Matrix.sparseOpNorm ((n : ℝ)⁻¹ • (Gᵀ * G)) k} =
      ⋃ S ∈ T, {G : Matrix (Fin n) (Fin d) ℝ |
        τ < Matrix.spectralNorm
          (((n : ℝ)⁻¹ • (Gᵀ * G)).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))} from by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [Matrix.sparseOpNorm_eq_sup'_powersetCard ((n : ℝ)⁻¹ • (Gᵀ * G)) (by simpa using hkd)]
    exact Finset.lt_sup'_iff hT_ne]
  have hterm : ∀ S ∈ T,
      (stdGaussianMatrix n d).real
          {G : Matrix (Fin n) (Fin d) ℝ |
            τ < Matrix.spectralNorm
              (((n : ℝ)⁻¹ • (Gᵀ * G)).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))} ≤
        Real.exp (-t ^ 2 / 2) := fun S hS ↦ by
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    simpa only [τ, hcard] using measureReal_wishartGram_submatrix_gt_le hn S ht
  refine (measureReal_biUnion_finset_le T _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, show (T.card : ℝ) = (Nat.choose d k : ℝ) by simp [T]]
  exact mul_le_mul_of_nonneg_right (natChoose_le_exp_mul_div_pow hk hkd) (Real.exp_pos _).le

end SparseOperatorNormTail

/-! ### 5. High-Probability Sample-Complexity Theorems and `HasLaw` Wrappers -/

section HighProbabilityBounds

private lemma exp_neg_wishart_le_of_log_le {n : ℕ} {B δ ε : ℝ}
    (hB : 1 ≤ B) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε)
    (hn_bound : 144 * Real.log (B / δ) / ε ^ 2 ≤ (n : ℝ)) :
    4 * B ^ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / 16) ≤ δ / 2 := by
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hinv_gt_two : (2 : ℝ) < δ⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hδ0]; norm_num; exact hδ1
  have hratio_ge_two : (2 : ℝ) ≤ B / δ := by rw [div_eq_mul_inv]; nlinarith
  set L : ℝ := Real.log (B / δ)
  have hL_nn : 0 ≤ L := (Real.log_pos (by linarith)).le
  have hlog_B : Real.log B ≤ L := Real.log_le_log hB_pos (by rw [div_eq_mul_inv]; nlinarith)
  have hlog_8 : Real.log 8 ≤ 4 * L := by
    have h16 : (16 : ℝ) ≤ (B / δ) ^ 4 :=
      (by norm_num : (16 : ℝ) = (2 : ℝ) ^ 4).trans_le (pow_le_pow_left₀ zero_le_two hratio_ge_two 4)
    exact (Real.log_le_log (by norm_num) (by linarith)).trans_eq (Real.log_pow (B / δ) 4)
  have hlog_prod : Real.log (8 * B ^ 2 / δ) ≤ 6 * L := by
    rw [show 8 * B ^ 2 / δ = 8 * B * (B / δ) by field_simp [hδ0.ne'],
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hB_pos.ne']
    linarith
  have hn_eps : 144 * L ≤ (n : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hn_bound
  have hexp_ge : 8 * B ^ 2 / δ ≤ Real.exp ((n : ℝ) * ε ^ 2 / 16) := by
    have h := Real.exp_le_exp.mpr (by linarith : Real.log (8 * B ^ 2 / δ) ≤ (n : ℝ) * ε ^ 2 / 16)
    rwa [Real.exp_log (by positivity)] at h
  have hexp_neg : Real.exp (-(n : ℝ) * ε ^ 2 / 16) ≤ δ / (8 * B ^ 2) := by
    rw [show -(n : ℝ) * ε ^ 2 / 16 = -((n : ℝ) * ε ^ 2 / 16) by ring, Real.exp_neg,
      ← show (8 * B ^ 2 / δ)⁻¹ = δ / (8 * B ^ 2) by field_simp [hδ0.ne', hB_pos.ne']]
    exact inv_anti₀ (by positivity) hexp_ge
  refine (mul_le_mul_of_nonneg_left hexp_neg (by positivity)).trans_eq ?_
  field_simp [hB_pos.ne']; ring

private lemma wishartGram_submatrix_thresh_le {n k : ℕ} (hn : 1 ≤ n)
    {M δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hkM : (k : ℝ) ≤ M) (hlogM : Real.log (1 / δ) ≤ M)
    (hn_bound : 144 * M / ε ^ 2 ≤ (n : ℝ)) :
    let t := Real.sqrt (2 * (M + Real.log 2))
    0 ≤ t ∧
      (1 + Real.sqrt ((k : ℝ) / (n : ℝ)) + t / Real.sqrt (n : ℝ)) ^ 2 ≤ 1 + ε ∧
      Real.exp (-t ^ 2 / 2) ≤ Real.exp (-(M - Real.log (1 / δ))) * (δ / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hinv_gt_two : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_M : Real.log 2 ≤ M :=
    (Real.log_le_log zero_lt_two hinv_gt_two.le).trans hlogM
  set t : ℝ := Real.sqrt (2 * (M + Real.log 2))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = 2 * (M + Real.log 2) := Real.sq_sqrt (by linarith)
  have hn_eps : 144 * M ≤ (n : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hn_bound
  have hk_bound : Real.sqrt ((k : ℝ) / (n : ℝ)) ≤ ε / 6 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hn_pos).mpr (by linarith)⟩
  have ht_bound : t / Real.sqrt (n : ℝ) ≤ ε / 6 := (div_le_iff₀ hsqrt_n_pos).mpr
    ((sq_le_sq₀ ht (by positivity)).mp (by rw [mul_pow, Real.sq_sqrt hn_pos.le]; linarith))
  have hthresh : (1 + Real.sqrt ((k : ℝ) / (n : ℝ)) + t / Real.sqrt (n : ℝ)) ^ 2 ≤ 1 + ε := by
    have h2 : (1 + Real.sqrt ((k : ℝ) / (n : ℝ)) + t / Real.sqrt (n : ℝ)) ^ 2 ≤
        (1 + ε / 3) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact h2.trans (by nlinarith)
  refine ⟨ht, hthresh, ?_⟩
  rw [show -t ^ 2 / 2 = -(M - Real.log (1 / δ)) + (-Real.log (1 / δ) + -Real.log 2) by
      rw [ht_sq]; ring,
    Real.exp_add, Real.exp_add, Real.exp_neg (Real.log (1 / δ)), Real.exp_log (by positivity),
    Real.exp_neg (Real.log 2), Real.exp_log zero_lt_two,
    show (1 / δ)⁻¹ * 2⁻¹ = δ / 2 by field_simp [hδ0.ne']]

private lemma measureReal_wishartGram_entrywise_compl_le_half {n d : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hn_entry : 144 * Real.log ((d : ℝ) / δ) / ε ^ 2 ≤ (n : ℝ)) :
    (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ |
          ∃ i j : Fin d, ε < |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)|} ≤
      δ / 2 :=
  (measureReal_wishartGram_entrywise_gt_le hn hε0 hε1).trans
    (exp_neg_wishart_le_of_log_le (Nat.one_le_cast.mpr hd) hδ0 hδ1 hε0 hn_entry)

private lemma measureReal_wishartGram_sparseOpNorm_compl_le_half {n d k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkd : k ≤ d) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hn_sparse : 144 * ((k : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ)) +
      Real.log (1 / δ)) / ε ^ 2 ≤ (n : ℝ)) :
    (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ |
          1 + ε < Matrix.sparseOpNorm ((n : ℝ)⁻¹ • (Gᵀ * G)) k} ≤
      δ / 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkd_real : (1 : ℝ) ≤ (d : ℝ) / (k : ℝ) :=
    (one_le_div hk_pos).mpr (Nat.cast_le.mpr hkd)
  set a : ℝ := Real.exp 1 * (d : ℝ) / (k : ℝ)
  have ha_ge_exp : Real.exp 1 ≤ a := by
    dsimp only [a]; rw [mul_div_assoc]; exact le_mul_of_one_le_right (Real.exp_pos 1).le hkd_real
  have ha_pos : 0 < a := (Real.exp_pos 1).trans_le ha_ge_exp
  have hlog_a_ge_one : 1 ≤ Real.log a :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) ha_ge_exp)
  have hlog_inv_nn : 0 ≤ Real.log (1 / δ) := (Real.log_pos one_lt_two).le.trans
    (Real.log_le_log zero_lt_two (by rw [lt_div_iff₀ hδ0]; linarith : (2 : ℝ) < 1 / δ).le)
  set M : ℝ := (k : ℝ) * Real.log a + Real.log (1 / δ)
  have hk_le_ka : (k : ℝ) ≤ (k : ℝ) * Real.log a := le_mul_of_one_le_right hk_pos.le hlog_a_ge_one
  have hka_nn : 0 ≤ (k : ℝ) * Real.log a := mul_nonneg hk_pos.le (by linarith)
  obtain ⟨ht, hthresh, hexp⟩ := wishartGram_submatrix_thresh_le hn hδ0 hδ1 hε0 hε1
    (by linarith) (by linarith) hn_sparse
  set t : ℝ := Real.sqrt (2 * (M + Real.log 2))
  have hsub : {G : Matrix (Fin n) (Fin d) ℝ |
      1 + ε < Matrix.sparseOpNorm ((n : ℝ)⁻¹ • (Gᵀ * G)) k} ⊆
      {G : Matrix (Fin n) (Fin d) ℝ |
        (1 + Real.sqrt ((k : ℝ) / (n : ℝ)) + t / Real.sqrt (n : ℝ)) ^ 2 <
          Matrix.sparseOpNorm ((n : ℝ)⁻¹ • (Gᵀ * G)) k} :=
    fun G hG ↦ by simp only [Set.mem_ofPred_eq] at hG ⊢; exact hthresh.trans_lt hG
  refine (measureReal_mono hsub).trans
    ((measureReal_wishartGram_sparseOpNorm_gt_le hn hk hkd ht).trans ?_)
  have hak : a ^ k = Real.exp (M - Real.log (1 / δ)) := by
    have h1 : a ^ k = Real.exp ((k : ℝ) * Real.log a) := by
      conv_lhs => rw [← Real.exp_log ha_pos]
      exact (Real.exp_nat_mul (Real.log a) k).symm
    rw [h1]; congr 1; dsimp only [M]; ring
  rw [hak]
  refine (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma one_sub_le_measureReal_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S E : Set Ω}
    (hS : MeasurableSet S) (hSE : Sᶜ ⊆ E) {δ : ℝ} (hE : μ.real E ≤ δ) : 1 - δ ≤ μ.real S := by
  have hcompl : μ.real Sᶜ ≤ δ := (measureReal_mono hSE).trans hE
  rw [probReal_compl_eq_one_sub hS] at hcompl; linarith

/-- High-probability single-entry deviation bound for normalized Wishart matrices. -/
theorem exists_const_wishartGram_single_entry_high_prob :
    ∃ C > 0, ∀ (n d : ℕ), 1 ≤ n → ∀ (i j : Fin d) {δ ε : ℝ},
      0 < δ → δ < 1 / 2 → 0 < ε → ε < 1 / 2 →
      C * Real.log (1 / δ) / ε ^ 2 ≤ (n : ℝ) →
      1 - δ ≤ (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ |
          |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)| ≤ ε} := by
  refine ⟨144, by norm_num, fun n d hn i j δ ε hδ0 hδ1 hε0 hε1 hn_entry ↦ ?_⟩
  have htail : (stdGaussianMatrix n d).real
      {G : Matrix (Fin n) (Fin d) ℝ |
        ε < |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)|} ≤ δ := by
    have h2 := exp_neg_wishart_le_of_log_le (B := 1) le_rfl hδ0 hδ1 hε0
      (by simpa only [one_div] using hn_entry)
    simp only [one_pow, mul_one] at h2
    linarith [measureReal_wishartGram_entry_gt_le hn i j hε0 hε1]
  have hmeas : MeasurableSet {G : Matrix (Fin n) (Fin d) ℝ |
      |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)| ≤ ε} :=
    measurableSet_le
      (continuous_abs.measurable.comp ((measurable_wishartGram_entry i j).sub_const _))
      measurable_const
  exact one_sub_le_measureReal_of_compl_le (stdGaussianMatrix n d) hmeas
    (fun G hG ↦ by simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using hG) htail

/-- High-probability uniform entrywise deviation bound for normalized Wishart matrices. -/
theorem exists_const_wishartGram_entrywise_high_prob :
    ∃ C > 0, ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → ∀ {δ ε : ℝ},
      0 < δ → δ < 1 / 2 → 0 < ε → ε < 1 / 2 →
      C * Real.log ((d : ℝ) / δ) / ε ^ 2 ≤ (n : ℝ) →
      1 - δ ≤ (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ |
          ∀ i j : Fin d, |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)| ≤ ε} := by
  refine ⟨144, by norm_num, fun n d hn hd δ ε hδ0 hδ1 hε0 hε1 hn_entry ↦ ?_⟩
  exact one_sub_le_measureReal_of_compl_le (stdGaussianMatrix n d)
    (measurableSet_wishartGram_entrywise_le n d ε) (fun G hG ↦ by
      simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] using hG)
    ((measureReal_wishartGram_entrywise_compl_le_half hn hd hδ0 hδ1 hε0 hε1
      hn_entry).trans (half_le_self hδ0.le))

/-- High-probability single-submatrix spectral-norm bound for normalized Wishart matrices. -/
theorem exists_const_wishartGram_submatrix_high_prob :
    ∃ C > 0, ∀ (n d k : ℕ), 1 ≤ n → 1 ≤ k → k ≤ d →
      ∀ (S : Finset (Fin d)), S.card = k → ∀ {δ ε : ℝ},
      0 < δ → δ < 1 / 2 → 0 < ε → ε < 1 / 2 →
      C * ((k : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ (n : ℝ) →
      1 - δ ≤ (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ |
          Matrix.spectralNorm
            (((n : ℝ)⁻¹ • (Gᵀ * G)).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)) ≤ 1 + ε} := by
  refine ⟨144, by norm_num, fun n d k hn _hk _hkd S hS δ ε hδ0 hδ1 hε0 hε1 hn_sub ↦ ?_⟩
  rw [← hS] at hn_sub
  set M : ℝ := (S.card : ℝ) + Real.log (1 / δ)
  have hcard_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hinv_gt_two : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    (Real.log_pos one_lt_two).le.trans (Real.log_le_log zero_lt_two hinv_gt_two.le)
  obtain ⟨ht, hthresh, hexp⟩ := wishartGram_submatrix_thresh_le hn hδ0 hδ1 hε0 hε1
    (by linarith) (by linarith) hn_sub
  set t : ℝ := Real.sqrt (2 * (M + Real.log 2))
  have hsub : {G : Matrix (Fin n) (Fin d) ℝ |
      1 + ε < Matrix.spectralNorm
        (((n : ℝ)⁻¹ • (Gᵀ * G)).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))} ⊆
      {G : Matrix (Fin n) (Fin d) ℝ |
        (1 + Real.sqrt ((S.card : ℝ) / (n : ℝ)) + t / Real.sqrt (n : ℝ)) ^ 2 <
          Matrix.spectralNorm
            (((n : ℝ)⁻¹ • (Gᵀ * G)).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1))} :=
    fun G hG ↦ by simp only [Set.mem_ofPred_eq] at hG ⊢; exact hthresh.trans_lt hG
  have hexp_le : Real.exp (-t ^ 2 / 2) ≤ δ :=
    hexp.trans ((mul_le_of_le_one_left (by positivity)
      (Real.exp_le_one_iff.mpr (by dsimp only [M]; linarith))).trans (half_le_self hδ0.le))
  have htail := (measureReal_mono hsub).trans
    ((measureReal_wishartGram_submatrix_gt_le hn S ht).trans hexp_le)
  have hmeas : MeasurableSet {G : Matrix (Fin n) (Fin d) ℝ |
      Matrix.spectralNorm
        (((n : ℝ)⁻¹ • (Gᵀ * G)).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)) ≤ 1 + ε} :=
    measurableSet_le
      (measurable_spectralNorm_matrix.comp (measurable_submatrix_wishartGram _)) measurable_const
  exact one_sub_le_measureReal_of_compl_le (stdGaussianMatrix n d) hmeas
    (fun G hG ↦ by simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using hG) htail

/-- High-probability sparse `k`-operator norm bound for normalized Wishart matrices. -/
theorem exists_const_wishartGram_sparseOpNorm_high_prob :
    ∃ C > 0, ∀ (n d k : ℕ), 1 ≤ n → 1 ≤ d → 1 ≤ k → k ≤ d → ∀ {δ ε : ℝ},
      0 < δ → δ < 1 / 2 → 0 < ε → ε < 1 / 2 →
      C * ((k : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ)) + Real.log (1 / δ)) / ε ^ 2 ≤
        (n : ℝ) →
      1 - δ ≤ (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ |
          Matrix.sparseOpNorm ((n : ℝ)⁻¹ • (Gᵀ * G)) k ≤ 1 + ε} := by
  refine ⟨144, by norm_num, fun n d k hn _hd hk hkd δ ε hδ0 hδ1 hε0 hε1 hn_sparse ↦ ?_⟩
  exact one_sub_le_measureReal_of_compl_le (stdGaussianMatrix n d)
    (measurableSet_le (measurable_wishartGram_sparseOpNorm n d k) measurable_const)
    (fun G hG ↦ by simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using hG)
    ((measureReal_wishartGram_sparseOpNorm_compl_le_half hn hk hkd hδ0 hδ1 hε0 hε1
      hn_sparse).trans (half_le_self hδ0.le))

/-- Combined high-probability entrywise and sparse `k`-operator norm concentration for normalized
Wishart matrices. -/
theorem exists_const_wishartGram_entrywise_and_sparseOpNorm_high_prob :
    ∃ C > 0, ∀ (n d k : ℕ), 1 ≤ n → 1 ≤ d → 1 ≤ k → k ≤ d → ∀ {δ ε : ℝ},
      0 < δ → δ < 1 / 2 → 0 < ε → ε < 1 / 2 →
      (C * Real.log ((d : ℝ) / δ) / ε ^ 2 ≤ (n : ℝ)) →
      (C * ((k : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ)) + Real.log (1 / δ)) / ε ^ 2 ≤
        (n : ℝ)) →
      1 - δ ≤ (stdGaussianMatrix n d).real
        {G : Matrix (Fin n) (Fin d) ℝ |
          (∀ i j : Fin d,
            |((n : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)| ≤ ε) ∧
          Matrix.sparseOpNorm ((n : ℝ)⁻¹ • (Gᵀ * G)) k ≤ 1 + ε} := by
  refine ⟨144, by norm_num, fun n d k hn hd hk hkd δ ε hδ0 hδ1 hε0 hε1 hn_entry hn_sparse ↦ ?_⟩
  exact one_sub_le_measureReal_of_compl_le (stdGaussianMatrix n d)
    (measurableSet_wishartGram_entrywise_and_sparseOpNorm_le n d k ε) (fun G hG ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hG
      exact hG)
    ((measureReal_union_le _ _).trans ((add_le_add
      (measureReal_wishartGram_entrywise_compl_le_half hn hd hδ0 hδ1 hε0 hε1 hn_entry)
      (measureReal_wishartGram_sparseOpNorm_compl_le_half hn hk hkd hδ0 hδ1 hε0 hε1
        hn_sparse)).trans_eq (by ring)))

private lemma measureReal_eq_stdGaussianMatrix_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} {G : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hG : HasLaw G (stdGaussianMatrix n d) P) {p : Matrix (Fin n) (Fin d) ℝ → Prop}
    (hp : MeasurableSet {M | p M}) :
    P.real {ω | p (G ω)} = (stdGaussianMatrix n d).real {M | p M} := by
  rw [Measure.real, Measure.real, ← hG.map_eq,
    Measure.map_apply_of_aemeasurable hG.aemeasurable hp]; rfl

/-- `HasLaw` wrapper for uniform entrywise Wishart deviation. -/
theorem HasLaw.measureReal_wishartGram_entrywise_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {G : Ω → Matrix (Fin n) (Fin d) ℝ} (hG : HasLaw G (stdGaussianMatrix n d) P)
    (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    P.real {ω | ∃ i j : Fin d,
        ε < |((n : ℝ)⁻¹ • ((G ω)ᵀ * G ω)) i j - (if i = j then 1 else 0)|} ≤
      4 * (d : ℝ) ^ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / 16) := by
  rw [measureReal_eq_stdGaussianMatrix_of_hasLaw hG (measurableSet_wishartGram_entrywise_gt n d ε)]
  exact ProbabilityTheory.measureReal_wishartGram_entrywise_gt_le hn hε0 hε1

/-- `HasLaw` wrapper for sparse `k`-operator norm Wishart upper tail. -/
theorem HasLaw.measureReal_wishartGram_sparseOpNorm_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d k : ℕ}
    {G : Ω → Matrix (Fin n) (Fin d) ℝ} (hG : HasLaw G (stdGaussianMatrix n d) P)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkd : k ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (1 + Real.sqrt ((k : ℝ) / (n : ℝ)) + t / Real.sqrt (n : ℝ)) ^ 2 <
        Matrix.sparseOpNorm ((n : ℝ)⁻¹ • ((G ω)ᵀ * G ω)) k} ≤
      (Real.exp 1 * (d : ℝ) / (k : ℝ)) ^ k * Real.exp (-t ^ 2 / 2) := by
  rw [measureReal_eq_stdGaussianMatrix_of_hasLaw hG
    (measurableSet_wishartGram_sparseOpNorm_gt n d k _)]
  exact ProbabilityTheory.measureReal_wishartGram_sparseOpNorm_gt_le hn hk hkd ht

/-- `HasLaw` wrapper for combined high-probability Wishart concentration. -/
theorem HasLaw.exists_const_wishartGram_entrywise_and_sparseOpNorm_high_prob
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d k : ℕ}
    {G : Ω → Matrix (Fin n) (Fin d) ℝ} (hG : HasLaw G (stdGaussianMatrix n d) P)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) :
    ∃ C > 0, ∀ {δ ε : ℝ}, 0 < δ → δ < 1 / 2 → 0 < ε → ε < 1 / 2 →
      (C * Real.log ((d : ℝ) / δ) / ε ^ 2 ≤ (n : ℝ)) →
      (C * ((k : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ)) + Real.log (1 / δ)) / ε ^ 2 ≤
        (n : ℝ)) →
      1 - δ ≤ P.real {ω |
        (∀ i j : Fin d,
          |((n : ℝ)⁻¹ • ((G ω)ᵀ * G ω)) i j - (if i = j then 1 else 0)| ≤ ε) ∧
        Matrix.sparseOpNorm ((n : ℝ)⁻¹ • ((G ω)ᵀ * G ω)) k ≤ 1 + ε} := by
  obtain ⟨C, hC_pos, hmain⟩ :=
    ProbabilityTheory.exists_const_wishartGram_entrywise_and_sparseOpNorm_high_prob
  exact ⟨C, hC_pos, fun {δ ε} hδ0 hδ1 hε0 hε1 hn_entry hn_sparse ↦ by
    rw [measureReal_eq_stdGaussianMatrix_of_hasLaw hG
      (measurableSet_wishartGram_entrywise_and_sparseOpNorm_le n d k ε)]
    exact hmain n d k hn hd hk hkd hδ0 hδ1 hε0 hε1 hn_entry hn_sparse⟩

end HighProbabilityBounds

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness (`n = 1, d = 1`) for entrywise Wishart deviation. -/
theorem wishartGram_entrywise_witness_fin_one :
    (stdGaussianMatrix 1 1).real
        {G : Matrix (Fin 1) (Fin 1) ℝ |
          ∃ i j : Fin 1,
            (1 / 4 : ℝ) < |(((1 : ℕ) : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)|} ≤
      4 * ((1 : ℕ) : ℝ) ^ 2 * Real.exp (-((1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2 / 16) ∧
      0 < 4 * ((1 : ℕ) : ℝ) ^ 2 * Real.exp (-((1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2 / 16) :=
  ⟨measureReal_wishartGram_entrywise_gt_le (n := 1) (d := 1) le_rfl
    (by norm_num) (by norm_num), by positivity⟩

/-- Non-vacuity witness (`k = 1, d = 2`) for sparse `k`-operator norm Wishart tail. -/
theorem wishartGram_sparseOpNorm_witness_fin_two :
    (stdGaussianMatrix 4 2).real
        {G : Matrix (Fin 4) (Fin 2) ℝ |
          (1 + Real.sqrt ((1 : ℝ) / 4) + 1 / Real.sqrt 4) ^ 2 <
            Matrix.sparseOpNorm (((4 : ℕ) : ℝ)⁻¹ • (Gᵀ * G)) 1} ≤
      (Real.exp 1 * 2 / 1) ^ 1 * Real.exp (-(1 : ℝ) ^ 2 / 2) ∧
      0 < (Real.exp 1 * 2 / 1) ^ 1 * Real.exp (-(1 : ℝ) ^ 2 / 2) := by
  refine ⟨?_, by positivity⟩
  simpa using measureReal_wishartGram_sparseOpNorm_gt_le (n := 4) (d := 2) (k := 1)
    (by decide) le_rfl (by decide) zero_le_one

/-- Joint high-probability non-vacuity witness (`k = 1, d = 2`). -/
theorem wishartGram_high_prob_witness_fin_two :
    1 - (1 / 4 : ℝ) ≤ (stdGaussianMatrix 15000 2).real
      {G : Matrix (Fin 15000) (Fin 2) ℝ |
        (∀ i j : Fin 2,
          |(((15000 : ℕ) : ℝ)⁻¹ • (Gᵀ * G)) i j - (if i = j then 1 else 0)| ≤ 1 / 4) ∧
        Matrix.sparseOpNorm (((15000 : ℕ) : ℝ)⁻¹ • (Gᵀ * G)) 1 ≤ 1 + 1 / 4} := by
  have hexp_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_gt : (2 : ℝ) < Real.exp 1 :=
    (by norm_num : (2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have h8_lt_exp3 : (8 : ℝ) < Real.exp 3 :=
    (by norm_num : (8 : ℝ) = (2 : ℝ) ^ 3).trans_lt ((pow_lt_pow_left₀ hexp_gt zero_le_two
      (by decide)).trans_eq (by rw [← Real.exp_nat_mul]; norm_num))
  have hlog8 : Real.log ((2 : ℝ) / (1 / 4)) < 3 := by
    rw [show (2 : ℝ) / (1 / 4) = 8 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
    exact h8_lt_exp3
  have hlog_ed : Real.log (Real.exp 1 * 2) < 3 :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr (by linarith)
  have hlog4 : Real.log (1 / (1 / 4 : ℝ)) < 3 := by
    rw [show (1 / (1 / 4 : ℝ)) = 4 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]; linarith
  have hE₁ := measureReal_wishartGram_entrywise_compl_le_half (n := 15000) (d := 2)
    (δ := 1 / 4) (ε := 1 / 4) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith)
  have hE₂ := measureReal_wishartGram_sparseOpNorm_compl_le_half (n := 15000) (d := 2) (k := 1)
    (δ := 1 / 4) (ε := 1 / 4) (by decide) le_rfl (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith)
  exact one_sub_le_measureReal_of_compl_le (stdGaussianMatrix 15000 2)
    (measurableSet_wishartGram_entrywise_and_sparseOpNorm_le 15000 2 1 (1 / 4)) (fun G hG ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hG
      exact hG)
    ((measureReal_union_le _ _).trans ((add_le_add hE₁ hE₂).trans_eq (by ring)))

end Witnesses

end ProbabilityTheory
