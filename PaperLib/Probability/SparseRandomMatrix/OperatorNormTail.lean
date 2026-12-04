module

public import PaperLib.Probability.SparseRandomMatrix.LazyWalk
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.SparseRandomMatrix.SparseMatrixDiscrepancy
import Mathlib.Probability.Independence.Integration

/-!
# Operator-Norm Upper Tails for Sparse Centered Random Matrices

High-probability upper tail estimates for the $\ell^2$ operator norm $\|M\|$ of $n \times n$
centered random matrices $M$ with mutually independent entries satisfying $|M_{i, j}| \le 1$ almost
surely, $\mathbb{E}[M_{i, j}] = 0$, $\mathbb{E}[|M_{i, j}|] \le \mu$, and
$\mathbb{E}[M_{i, j}^2] \le \mu$ in the sparse regime $\mu \ge 2 \log n / n$:

1. **Kahn--Szemer\'edi dyadic bucketing**: decomposing coordinates of unit-ball net vectors above
   $\sqrt{\mu / n}$ into dyadic shells and bounding heavy-rectangle sums under row/column $\ell^1$
   and `NoHeavyBlock` regularity.
2. **Main upper-tail theorems**: `exists_const_measureReal_l2_opNorm_ge_le` and its specialization
   `IsLazyMatrix.exists_const_measureReal_l2_opNorm_ge_le` to independent $\mu$-lazy matrices.
3. **Non-vacuity and sharpness witnesses**: concrete `[Nontrivial]` positive and negative
   witnesses on `Fin 2 × Fin 2`.

## Main declarations

* `ProbabilityTheory.exists_const_measureReal_l2_opNorm_ge_le`: exponential upper tail
  $\mathbb{P}(C \sqrt{n \mu} \le \|M\|) \le \exp(-c n \mu)$ for centered sparse independent
  random matrices with bounded entries.
* `ProbabilityTheory.IsLazyMatrix.exists_const_measureReal_l2_opNorm_ge_le`: specialization to
  independent $\mu$-lazy random matrices.
* `ProbabilityTheory.exists_nontrivial_l2_opNorm_tail_witness`,
  `ProbabilityTheory.not_isLazyMatrix_allOnes_fin_two`: concrete `[Nontrivial]` positive and
  negative witnesses on `Fin 2 × Fin 2`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Real Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal ProbabilityTheory RealInnerProductSpace
  Topology

namespace ProbabilityTheory

/-! ### 1. Deterministic Kahn--Szemerédi dyadic bucketing -/

section KahnSzemerediDeterministic

private lemma two_le_exp_one : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]

private lemma exp_one_le_four : exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ exp (-(1 / 2 : ℝ)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
  rw [exp_neg, le_inv_comm₀ (by positivity) (exp_pos _)] at hhalf
  have h1 : exp 1 = exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) := by rw [← exp_add]; norm_num
  nlinarith [exp_pos (1 / 2 : ℝ)]

private lemma sum_image_le {α β : Type*} (S : Finset α) (T : Finset β)
    (φ : α → β) (f : β → ℝ) (hf : ∀ b ∈ T, 0 ≤ f b)
    (hinj : ∀ a₁ ∈ S, ∀ a₂ ∈ S, φ a₁ = φ a₂ → a₁ = a₂) (hmap : ∀ a ∈ S, φ a ∈ T) :
    ∑ a ∈ S, f (φ a) ≤ ∑ b ∈ T, f b := by
  classical
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun b hb ↦ by
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩; exact hmap a ha) fun b hb _ ↦ hf b hb

private lemma disjoint_dyadic_bucket {ι : Type*} [Fintype ι] (f : ι → ℝ) {j₁ j₂ : ℕ}
    (hne : j₁ ≠ j₂) :
    Disjoint (Finset.univ.filter fun x ↦ (2 : ℝ)⁻¹ ^ (j₁ + 1) < f x ∧ f x ≤ (2 : ℝ)⁻¹ ^ j₁)
      (Finset.univ.filter fun x ↦ (2 : ℝ)⁻¹ ^ (j₂ + 1) < f x ∧ f x ≤ (2 : ℝ)⁻¹ ^ j₂) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  rcases (Finset.mem_filter.mp hx₁).2 with ⟨hl₁, hh₁⟩
  rcases (Finset.mem_filter.mp hx₂).2 with ⟨hl₂, hh₂⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      (by omega : j₁ + 1 ≤ j₂); linarith
  · have := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      (by omega : j₂ + 1 ≤ j₁); linarith

private lemma sum_sq_le_one {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) :
    ∑ i : Fin n, v.ofLp i ^ 2 ≤ 1 := by
  simpa [Real.norm_eq_abs] using
    (EuclideanSpace.norm_sq_eq v).symm.trans_le (by nlinarith [norm_nonneg v])

private lemma abs_ofLp_le_one {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) (i : Fin n) :
    |v.ofLp i| ≤ 1 := by
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v i).trans hv

private def dyadicShell {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    (2 : ℝ)⁻¹ ^ (r + 1) < |v.ofLp i| ∧ |v.ofLp i| ≤ (2 : ℝ)⁻¹ ^ r

private lemma dyadicShell_disjoint {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) : Disjoint (dyadicShell v r₁) (dyadicShell v r₂) :=
  disjoint_dyadic_bucket (fun i : Fin n ↦ |v.ofLp i|) hne

private lemma card_dyadicShell_le {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) (r : ℕ) :
    ((dyadicShell v r).card : ℝ) ≤ 4 * (4 : ℝ) ^ r := by
  have hcard_mul : ((dyadicShell v r).card : ℝ) * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ 2 ≤ 1 :=
    (by rw [Finset.sum_const, nsmul_eq_mul] :
      ((dyadicShell v r).card : ℝ) * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ 2 =
        ∑ _i ∈ dyadicShell v r, ((2 : ℝ)⁻¹ ^ (r + 1)) ^ 2).trans_le
      ((Finset.sum_le_sum fun i hi ↦ by
        simpa [sq_abs] using pow_le_pow_left₀ (by positivity)
          (Finset.mem_filter.mp hi).2.1.le 2).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans (sum_sq_le_one hv)))
  have hinv : ((2 : ℝ)⁻¹ ^ (r + 1)) ^ 2 * (4 * (4 : ℝ) ^ r) = 1 := by
    rw [pow_succ (2 : ℝ)⁻¹ r, mul_pow, inv_pow, inv_pow, ← pow_mul, mul_comm r 2, pow_mul]
    norm_num; field_simp
  exact (by rw [mul_assoc, hinv, mul_one] :
    ((dyadicShell v r).card : ℝ) =
      (((dyadicShell v r).card : ℝ) * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ 2) * (4 * (4 : ℝ) ^ r)).trans_le
    ((mul_le_mul_of_nonneg_right hcard_mul (by positivity)).trans_eq (one_mul _))

private lemma sum_dyadicShell_sq_bound {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1)
    (R : ℕ) : ∑ r ∈ Finset.range R, (2 : ℝ)⁻¹ ^ (2 * r) * ((dyadicShell v r).card : ℝ) ≤ 4 := by
  have hshell : ∀ r ∈ Finset.range R,
      (2 : ℝ)⁻¹ ^ (2 * r) * ((dyadicShell v r).card : ℝ) ≤
        4 * ∑ i ∈ dyadicShell v r, v.ofLp i ^ 2 := fun r _ ↦ by
    have hpow_eq : (2 : ℝ)⁻¹ ^ (2 * r) = 4 * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ 2 := by
      rw [pow_succ (2 : ℝ)⁻¹ r, mul_pow, two_mul, pow_add]; ring
    exact (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm] :
      (2 : ℝ)⁻¹ ^ (2 * r) * ((dyadicShell v r).card : ℝ) =
        ∑ _i ∈ dyadicShell v r, (2 : ℝ)⁻¹ ^ (2 * r)).trans_le
      ((Finset.sum_le_sum (g := fun i ↦ 4 * v.ofLp i ^ 2) fun i hi ↦ by
          have hsq : ((2 : ℝ)⁻¹ ^ (r + 1)) ^ 2 ≤ v.ofLp i ^ 2 := by
            simpa [sq_abs] using pow_le_pow_left₀ (by positivity)
              (Finset.mem_filter.mp hi).2.1.le 2
          linarith).trans_eq (by rw [← Finset.mul_sum]))
  exact ((Finset.sum_le_sum hshell).trans_eq (by
    rw [← Finset.mul_sum, Finset.sum_biUnion fun _ _ _ _ hne ↦ dyadicShell_disjoint v hne])).trans
    ((mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦
      sq_nonneg _).trans (sum_sq_le_one hv)) zero_le_four).trans_eq (mul_one 4))

private lemma exists_dyadicShell_of_gt_sqrt {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hn : 1 ≤ n) {i : Fin n}
    (hi : sqrt (μ / (n : ℝ)) < |v.ofLp i|) :
    ∃ r ∈ Finset.range (Nat.ceil ((n : ℝ) / μ) + 2), i ∈ dyadicShell v r := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let R : ℕ := Nat.ceil ((n : ℝ) / μ) + 1
  have hR_bound : (2 : ℝ)⁻¹ ^ R ≤ sqrt (μ / (n : ℝ)) := by
    have hdiv_le1 : μ / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hμ1.trans (by exact_mod_cast hn))
    have h2R : (n : ℝ) / μ ≤ (2 : ℝ) ^ R := by
      have h2r : (Nat.ceil ((n : ℝ) / μ) : ℝ) ≤ (2 : ℝ) ^ R := by
        exact_mod_cast le_trans (Nat.le_succ _) (Nat.le_of_lt Nat.lt_two_pow_self)
      linarith [Nat.le_ceil ((n : ℝ) / μ)]
    have hinv_le : (2 : ℝ)⁻¹ ^ R ≤ μ / (n : ℝ) := by
      rw [inv_pow, inv_le_comm₀ (by positivity) (div_pos hμ0 hn_pos), inv_div]; exact h2R
    exact hinv_le.trans ((sqrt_sq (div_nonneg hμ0.le hn_pos.le)).symm.trans_le
      (sqrt_le_sqrt (by nlinarith [div_nonneg hμ0.le hn_pos.le])))
  have hR1 : (2 : ℝ)⁻¹ ^ (R + 1) < |v.ofLp i| := lt_of_le_of_lt
    ((pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ R)).trans hR_bound) hi
  have hex : ∃ r : ℕ, (2 : ℝ)⁻¹ ^ (r + 1) < |v.ofLp i| := ⟨R, hR1⟩; let r := Nat.find hex
  have hr_upper : |v.ofLp i| ≤ (2 : ℝ)⁻¹ ^ r := by
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · rw [hr0]; simpa using abs_ofLp_le_one hv i
    · by_contra hgt; push Not at hgt
      have hmin := Nat.find_min hex (show r - 1 < Nat.find hex by dsimp only [r] at hr_ne ⊢; omega)
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr_ne)] at hmin; exact hmin hgt
  exact ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' hex hR1)),
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.find_spec hex, hr_upper⟩⟩

private lemma sum_geom_half_le_two (R : ℕ) : ∑ r ∈ Finset.range R, (2 : ℝ)⁻¹ ^ r ≤ 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ', pow_zero,
      show ∑ k ∈ Finset.range R, (2 : ℝ)⁻¹ ^ (k + 1) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range R, (2 : ℝ)⁻¹ ^ k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring]
    linarith

private lemma sum_geom_half_ge_le {K : ℝ} (hK : 0 < K) (R : ℕ) :
    ∑ r ∈ (Finset.range R).filter (fun r ↦ K ≤ (2 : ℝ) ^ r), (2 : ℝ)⁻¹ ^ r ≤ 2 / K := by
  set F := (Finset.range R).filter (fun r ↦ K ≤ (2 : ℝ) ^ r)
  by_cases hF : F.Nonempty
  · let r₀ := F.min' hF
    have hpow₀ : (2 : ℝ)⁻¹ ^ r₀ ≤ 1 / K := by
      rw [inv_pow, one_div, inv_le_inv₀ (by positivity) hK]
      exact (Finset.mem_filter.mp (Finset.min'_mem F hF)).2
    have hsum_le : ∑ r ∈ F, (2 : ℝ)⁻¹ ^ r ≤
        (2 : ℝ)⁻¹ ^ r₀ * ∑ k ∈ Finset.range R, (2 : ℝ)⁻¹ ^ k := by
      calc ∑ r ∈ F, (2 : ℝ)⁻¹ ^ r
          = (2 : ℝ)⁻¹ ^ r₀ * ∑ k ∈ F.image (fun r ↦ r - r₀), (2 : ℝ)⁻¹ ^ k := by
              rw [Finset.sum_image (fun a ha b hb hab ↦ by
                have ha0 := Finset.min'_le F a ha; have hb0 := Finset.min'_le F b hb
                dsimp only [r₀] at ha0 hb0 hab ⊢; omega), Finset.mul_sum]
              exact Finset.sum_congr rfl fun r hr ↦ by
                rw [← pow_add, Nat.add_sub_of_le (Finset.min'_le F r hr)]
        _ ≤ (2 : ℝ)⁻¹ ^ r₀ * ∑ k ∈ Finset.range R, (2 : ℝ)⁻¹ ^ k :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
                rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
                have hrR := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
                dsimp only [r₀]; exact Finset.mem_range.mpr (by omega))
                fun _ _ _ ↦ by positivity) (by positivity)
    exact hsum_le.trans
      ((mul_le_mul hpow₀ (sum_geom_half_le_two R) (by positivity) (by positivity)).trans_eq
        (by ring))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]; positivity

end KahnSzemerediDeterministic

/-! ### 2. Assembly of the operator-norm upper tail and concrete witnesses -/

section OperatorNormTail

private lemma inner_toEuclideanCLM_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) : ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ =
    ∑ p : Fin n × Fin n, (y.ofLp p.1 * x.ofLp p.2) * A p.1 p.2 := by
  have hx_eq : x = WithLp.toLp 2 x.ofLp := rfl; rw [hx_eq, Matrix.toEuclideanCLM_toLp]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private def heavyRects (n : ℕ) (μ : ℝ) (y x : EuclideanSpace ℝ (Fin n)) : Finset (ℕ × ℕ) :=
  let R := Nat.ceil ((n : ℝ) / μ) + 2
  ((Finset.range R) ×ˢ (Finset.range R)).filter fun q ↦
    (dyadicShell y q.1).Nonempty ∧ (dyadicShell x q.2).Nonempty ∧
      (2 : ℝ) ^ q.1 * (2 : ℝ) ^ q.2 ≤ sqrt ((n : ℝ) / μ)

private lemma abs_inner_toEuclideanCLM_le_light_plus_heavy {n : ℕ} (hn : 1 ≤ n)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (A : Matrix (Fin n) (Fin n) ℝ)
    {y x : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    |⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫| ≤
    |∑ p ∈ sparseLightPairs μ y x, (y.ofLp p.1 * x.ofLp p.2) * A p.1 p.2| +
      ∑ q ∈ heavyRects n μ y x,
        (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 *
          sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let heavyPairs := Finset.univ.filter fun p : Fin n × Fin n ↦
    ¬(|y.ofLp p.1 * x.ofLp p.2| ≤ sqrt (μ / n))
  have hsplit : ∑ p : Fin n × Fin n, (y.ofLp p.1 * x.ofLp p.2) * A p.1 p.2 =
      (∑ p ∈ sparseLightPairs μ y x, (y.ofLp p.1 * x.ofLp p.2) * A p.1 p.2) +
        ∑ p ∈ heavyPairs, (y.ofLp p.1 * x.ofLp p.2) * A p.1 p.2 := by
    rw [sparseLightPairs_def]
    simpa [heavyPairs] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin n × Fin n ↦ |y.ofLp p.1 * x.ofLp p.2| ≤ sqrt (μ / n))
        (fun p : Fin n × Fin n ↦ (y.ofLp p.1 * x.ofLp p.2) * A p.1 p.2)).symm
  let rect : ℕ × ℕ → Finset (Fin n × Fin n) := fun q ↦ dyadicShell y q.1 ×ˢ dyadicShell x q.2
  have hcov : heavyPairs ⊆ (heavyRects n μ y x).biUnion rect := fun p hp ↦ by
    have hgt : sqrt (μ / (n : ℝ)) < |y.ofLp p.1 * x.ofLp p.2| :=
      lt_of_not_ge (Finset.mem_filter.mp hp).2
    rw [abs_mul] at hgt
    have hy_gt : sqrt (μ / (n : ℝ)) < |y.ofLp p.1| := by
      by_contra hle; push Not at hle
      have := mul_le_mul hle (abs_ofLp_le_one hx p.2) (abs_nonneg _) (by positivity); linarith
    have hx_gt : sqrt (μ / (n : ℝ)) < |x.ofLp p.2| := by
      by_contra hle; push Not at hle
      have := mul_le_mul (abs_ofLp_le_one hy p.1) hle (abs_nonneg _) zero_le_one; linarith
    obtain ⟨r, hrR, hir⟩ := exists_dyadicShell_of_gt_sqrt hy hμ0 hμ1 hn hy_gt
    obtain ⟨s, hsR, hjs⟩ := exists_dyadicShell_of_gt_sqrt hx hμ0 hμ1 hn hx_gt
    have hinv_prod : sqrt (μ / (n : ℝ)) ≤ (2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ s :=
      hgt.le.trans (mul_le_mul (Finset.mem_filter.mp hir).2.2 (Finset.mem_filter.mp hjs).2.2
        (abs_nonneg _) (by positivity))
    have hprod_le : (2 : ℝ) ^ r * (2 : ℝ) ^ s ≤ sqrt ((n : ℝ) / μ) := by
      have hinv_le := inv_anti₀ (sqrt_pos.mpr (div_pos hμ0 hn_pos)) hinv_prod
      simp only [mul_inv, ← inv_pow, inv_inv, ← sqrt_inv, inv_div] at hinv_le; exact hinv_le
    refine Finset.mem_biUnion.mpr ⟨(r, s), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hrR, hsR⟩, ⟨p.1, hir⟩, ⟨p.2, hjs⟩, hprod_le⟩,
      Finset.mem_product.mpr ⟨hir, hjs⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(heavyRects n μ y x) : Set (ℕ × ℕ)) rect := by
    intro q₁ _ q₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    rcases Finset.mem_product.mp hp₁ with ⟨hi₁, hj₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hi₂, hj₂⟩
    by_cases hr : q₁.1 = q₂.1
    · exact Finset.disjoint_left.mp (dyadicShell_disjoint x fun h ↦ hne (Prod.ext hr h)) hj₁ hj₂
    · exact Finset.disjoint_left.mp (dyadicShell_disjoint y hr) hi₁ hi₂
  have hheavy_le : |∑ p ∈ heavyPairs, (y.ofLp p.1 * x.ofLp p.2) * A p.1 p.2| ≤
      ∑ q ∈ heavyRects n μ y x,
        (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 *
          sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (((Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ abs_nonneg _).trans_eq
        (Finset.sum_biUnion hdisj)).trans
      (Finset.sum_le_sum fun q _ ↦ by
        dsimp only [rect]; rw [sparseBlockAbsSum_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rcases Finset.mem_product.mp hp with ⟨hi, hj⟩; rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (Finset.mem_filter.mp hi).2.2
          (Finset.mem_filter.mp hj).2.2 (abs_nonneg _) (by positivity)) (abs_nonneg _)))
  rw [inner_toEuclideanCLM_eq_sum, hsplit]
  exact (abs_add_le _ _).trans (add_le_add_right hheavy_le _)

private lemma pow_two_mul_inv_pow_self (r : ℕ) : (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ r = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

private lemma inv_pow_two_mul_pow_two (r : ℕ) :
    (2 : ℝ)⁻¹ ^ (2 * r) * (2 : ℝ) ^ r = (2 : ℝ)⁻¹ ^ r := by
  rw [two_mul, pow_add, mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ r) ((2 : ℝ) ^ r),
    pow_two_mul_inv_pow_self, mul_one]

private lemma pow_two_mul_inv_pow_sub {a b : ℕ} (hab : a ≤ b) :
    (2 : ℝ) ^ a * (2 : ℝ)⁻¹ ^ b = (2 : ℝ)⁻¹ ^ (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by omega]
  rw [pow_add, ← mul_assoc, pow_two_mul_inv_pow_self, one_mul]

private lemma shell_inv_pow_card_le {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1)
    (r : ℕ) : (2 : ℝ)⁻¹ ^ r * ((dyadicShell v r).card : ℝ) ≤ 4 * (2 : ℝ) ^ r := by
  have hpow : (2 : ℝ)⁻¹ ^ r * (4 * (4 : ℝ) ^ r) = 4 * (2 : ℝ) ^ r := by
    calc (2 : ℝ)⁻¹ ^ r * (4 * (4 : ℝ) ^ r)
        = 4 * (((2 : ℝ)⁻¹ * 2) ^ r * (2 : ℝ) ^ r) := by
            rw [show (4 : ℝ) ^ r = ((2 : ℝ) ^ 2) ^ r by norm_num, ← pow_mul, mul_comm 2 r,
              pow_mul, sq, mul_pow]; ring
      _ = 4 * (2 : ℝ) ^ r := by norm_num
  exact (mul_le_mul_of_nonneg_left (card_dyadicShell_le hv r) (by positivity)).trans_eq hpow

private lemma sum_geom_pow_two_le {B : ℝ} (hB : 0 < B) (R : ℕ) :
    ∑ r ∈ (Finset.range R).filter (fun r ↦ (2 : ℝ) ^ r ≤ B), (2 : ℝ) ^ r ≤ 2 * B := by
  set F := (Finset.range R).filter (fun r ↦ (2 : ℝ) ^ r ≤ B)
  by_cases hF : F.Nonempty
  · let r₀ := F.max' hF
    have hgeom : ∑ r ∈ Finset.range (r₀ + 1), (2 : ℝ) ^ r ≤ 2 * (2 : ℝ) ^ r₀ := by
      induction r₀ with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' F r hr)))
      fun _ _ _ ↦ by positivity).trans (hgeom.trans (mul_le_mul_of_nonneg_left
      (Finset.mem_filter.mp (Finset.max'_mem F hF)).2 zero_le_two))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]; positivity

private lemma sum_half_div_two_le_four (K : ℕ) :
    ∑ t ∈ Finset.range (2 * K), (2 : ℝ)⁻¹ ^ (t / 2) ≤ 4 := by
  let E := (Finset.range K).image (2 * ·); let O := (Finset.range K).image (fun u ↦ 2 * u + 1)
  have hcov : Finset.range (2 * K) ⊆ E ∪ O := fun t ht ↦ by
    have htK := Finset.mem_range.mp ht; simp only [E, O, Finset.mem_union, Finset.mem_image]
    rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact Or.inl ⟨u, Finset.mem_range.mpr (by omega), by omega⟩
    · exact Or.inr ⟨u, Finset.mem_range.mpr (by omega), rfl⟩
  have h1 : ∑ t ∈ E, (2 : ℝ)⁻¹ ^ (t / 2) ≤ 2 := by
    dsimp only [E]; rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    simpa [Nat.mul_div_right _ zero_lt_two] using sum_geom_half_le_two K
  have h2 : ∑ t ∈ O, (2 : ℝ)⁻¹ ^ (t / 2) ≤ 2 := by
    dsimp only [O]; rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    have heq : ∀ u : ℕ, (2 * u + 1) / 2 = u := fun u ↦ by omega
    simp only [heq]; exact sum_geom_half_le_two K
  have hui := Finset.sum_union_inter (s₁ := E) (s₂ := O) (f := fun t ↦ (2 : ℝ)⁻¹ ^ (t / 2))
  have hinter : 0 ≤ ∑ t ∈ E ∩ O, (2 : ℝ)⁻¹ ^ (t / 2) := Finset.sum_nonneg fun _ _ ↦ by positivity
  exact (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity).trans (by linarith)

private lemma sum_prod_fib_le {A : Finset ℕ} (P : ℕ → ℕ → Prop) [∀ r, DecidablePred (P r)]
    {R : ℕ} {F : Finset (ℕ × ℕ)} (hF : ∀ q ∈ F, q.1 ∈ A ∧ q.2 ∈ Finset.range R ∧ P q.1 q.2)
    {g : ℕ × ℕ → ℝ} (hg : ∀ q, 0 ≤ g q) :
    ∑ q ∈ F, g q ≤ ∑ r ∈ A, ∑ s ∈ (Finset.range R).filter (fun s ↦ P r s), g (r, s) := by
  let fib : ℕ → Finset (ℕ × ℕ) := fun r ↦
    ((Finset.range R).filter (fun s ↦ P r s)).image fun s ↦ (r, s)
  have hsub : F ⊆ A.biUnion fib := fun q hq ↦ by
    rcases hF q hq with ⟨hr, hs, hp⟩; exact Finset.mem_biUnion.mpr ⟨q.1, hr,
      Finset.mem_image.mpr ⟨q.2, Finset.mem_filter.mpr ⟨hs, hp⟩, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑A : Set ℕ) fib := by
    intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro q hq₁ hq₂
    rcases Finset.mem_image.mp hq₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨_, _, h2⟩; exact hne (congrArg Prod.fst h2).symm
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ hg q).trans_eq
    ((Finset.sum_biUnion hdisj).trans (Finset.sum_congr rfl fun r _ ↦ ?_))
  rw [Finset.sum_image]; intro _ _ _ _ h; exact congrArg Prod.snd h

private lemma sum_swap_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (F : Finset (α × β))
    (f : α × β → ℝ) : ∑ q ∈ F, f q = ∑ p ∈ F.image Prod.swap, f p.swap := by
  rw [Finset.sum_image fun _ _ _ _ h ↦ Prod.swap_injective h]
  exact Finset.sum_congr rfl fun q _ ↦ by simp

private lemma sum_sub_geom_half_le_two (R r : ℕ) [DecidablePred (fun s ↦ r ≤ s)] :
    ∑ s ∈ (Finset.range R).filter (fun s ↦ r ≤ s), (2 : ℝ)⁻¹ ^ (s - r) ≤ 2 :=
  (sum_image_le _ (Finset.range R) (· - r) (fun t ↦ (2 : ℝ)⁻¹ ^ t) (fun _ _ ↦ by positivity)
    (fun a ha b hb h ↦ by
      have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega)
    fun s hs ↦ Finset.mem_range.mpr (by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hs).1; omega)).trans
    (sum_geom_half_le_two R)

private lemma sum_sub_geom_half_ge_le {K : ℝ} (hK : 0 < K) (R r : ℕ)
    [DecidablePred (fun s ↦ r ≤ s ∧ K ≤ (2 : ℝ) ^ (s - r))] :
    ∑ s ∈ (Finset.range R).filter (fun s ↦ r ≤ s ∧ K ≤ (2 : ℝ) ^ (s - r)),
    (2 : ℝ)⁻¹ ^ (s - r) ≤ 2 / K :=
  (sum_image_le _ ((Finset.range R).filter fun t ↦ K ≤ (2 : ℝ) ^ t) (· - r)
    (fun t ↦ (2 : ℝ)⁻¹ ^ t) (fun _ _ ↦ by positivity)
    (fun a ha b hb h ↦ by
      have ha' := (Finset.mem_filter.mp ha).2.1; have hb' := (Finset.mem_filter.mp hb).2.1; omega)
    fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hsR, _, hL⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by have := Finset.mem_range.mp hsR; omega), hL⟩).trans (sum_geom_half_ge_le hK R)

private lemma sum_sub_geom_pow_two_le {K : ℝ} (hK : 0 < K) (R s : ℕ) (hsR : s < R)
    [DecidablePred (fun r ↦ r ≤ s ∧ (2 : ℝ) ^ (s - r) ≤ K)] :
    ∑ r ∈ (Finset.range R).filter (fun r ↦ r ≤ s ∧ (2 : ℝ) ^ (s - r) ≤ K),
    (2 : ℝ) ^ (s - r) ≤ 2 * K :=
  (sum_image_le _ ((Finset.range R).filter fun t ↦ (2 : ℝ) ^ t ≤ K) (s - ·)
    (fun t ↦ (2 : ℝ) ^ t) (fun _ _ ↦ by positivity)
    (fun a ha b hb h ↦ by
      have ha' := (Finset.mem_filter.mp ha).2.1; have hb' := (Finset.mem_filter.mp hb).2.1; omega)
    fun r hr ↦ by
      rcases Finset.mem_filter.mp hr with ⟨_, hrs, hL⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hL⟩).trans
    (sum_geom_pow_two_le hK R)

private lemma sum_rect_prod_le {R : ℕ} {a b : ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (ha : ∀ r, 0 ≤ a r) (hb : ∀ s, 0 ≤ b s) (hb_le : ∀ s, b s ≤ 4 * (2 : ℝ) ^ s)
    (ha_sq : ∑ r ∈ Finset.range R, (2 : ℝ)⁻¹ ^ r * a r ≤ 4) {F : Finset (ℕ × ℕ)}
    (hF : ∀ q ∈ F, q.1 ∈ Finset.range R ∧ q.2 ∈ Finset.range R ∧
    (2 : ℝ) ^ q.1 * (2 : ℝ) ^ q.2 ≤ B) : ∑ q ∈ F, a q.1 * b q.2 ≤ 32 * B := by
  classical
  have hF' : ∀ q ∈ F, q.1 ∈ Finset.range R ∧ q.2 ∈ Finset.range R ∧
      (2 : ℝ) ^ q.2 ≤ B * (2 : ℝ)⁻¹ ^ q.1 := fun q hq ↦ by
    rcases hF q hq with ⟨hrR, hsR, hprod⟩; refine ⟨hrR, hsR, ?_⟩
    exact (by rw [mul_comm ((2 : ℝ) ^ q.1), mul_assoc, pow_two_mul_inv_pow_self, mul_one] :
      (2 : ℝ) ^ q.2 = ((2 : ℝ) ^ q.1 * (2 : ℝ) ^ q.2) * (2 : ℝ)⁻¹ ^ q.1).trans_le
      (mul_le_mul_of_nonneg_right hprod (by positivity))
  have hr_le : ∀ r ∈ Finset.range R,
      ∑ s ∈ (Finset.range R).filter (fun s ↦ (2 : ℝ) ^ s ≤ B * (2 : ℝ)⁻¹ ^ r), a r * b s ≤
        a r * (8 * B * (2 : ℝ)⁻¹ ^ r) := fun r _ ↦ by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (((Finset.sum_le_sum (g := fun s ↦ 4 * (2 : ℝ) ^ s)
      fun s _ ↦ hb_le s).trans_eq (by rw [← Finset.mul_sum])).trans
      ((mul_le_mul_of_nonneg_left (sum_geom_pow_two_le (by positivity) R) zero_le_four).trans_eq
        (by ring))) (ha r)
  exact (sum_prod_fib_le (fun r s ↦ (2 : ℝ) ^ s ≤ B * (2 : ℝ)⁻¹ ^ r) hF'
    fun q ↦ mul_nonneg (ha q.1) (hb q.2)).trans
    ((Finset.sum_le_sum hr_le).trans
    ((by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring :
        ∑ r ∈ Finset.range R, a r * (8 * B * (2 : ℝ)⁻¹ ^ r) =
          8 * B * ∑ r ∈ Finset.range R, (2 : ℝ)⁻¹ ^ r * a r).trans_le
      ((mul_le_mul_of_nonneg_left ha_sq (by positivity)).trans_eq (by ring))))

private lemma dyadic_level_jk_sum_le {R : ℕ} {L : ℝ} (hL : 0 < L)
    {c d : ℕ → ℝ} (hc_nn : ∀ r, 0 ≤ c r) (hd_nn : ∀ s, 0 ≤ d s)
    {W : ℕ × ℕ → ℝ} {j k : ℕ} (hjk : j ≤ k) {A B : Finset ℕ}
    (hA_card : (A.card : ℝ) ≤ (2 : ℝ) ^ (j + 1) * ∑ r ∈ A, 4⁻¹ * c r)
    (hA_hi : ∀ r ∈ A, 4⁻¹ * c r ≤ (2 : ℝ)⁻¹ ^ j)
    (hB_sub : B ⊆ Finset.range R) (hB_hi : ∀ s ∈ B, 4⁻¹ * d s ≤ (2 : ℝ)⁻¹ ^ k)
    {F : Finset (ℕ × ℕ)} (hF_AB : ∀ q ∈ F, q.1 ∈ A ∧ q.2 ∈ B)
    (hW1 : ∀ q ∈ F, W q ≤ 64 * L ^ 2 * (2 : ℝ)⁻¹ ^ (q.1 + q.2))
    (hW2 : ∀ q ∈ F, W q ≤ (2 : ℝ) ^ (q.1 + q.2) * c q.1 * d q.2) :
    ∑ q ∈ F, W q ≤ 320 * L * (2 : ℝ)⁻¹ ^ ((k - j) / 2) * (∑ r ∈ A, 4⁻¹ * c r) := by
  classical
  let m := (j + k) / 2
  let P_lo : ℕ × ℕ → Prop := fun q ↦ (2 : ℝ) ^ (q.1 + q.2) ≤ L * (2 : ℝ) ^ m
  have h2j : (2 : ℝ) ^ (j + 1) * (2 : ℝ)⁻¹ ^ j = 2 := by
    rw [pow_succ', mul_assoc, pow_two_mul_inv_pow_self, mul_one]
  have hS_nn : 0 ≤ ∑ r ∈ A, 4⁻¹ * c r :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (by positivity) (hc_nn r)
  have hlo : ∑ q ∈ F.filter P_lo, W q ≤
      64 * L * (2 : ℝ)⁻¹ ^ ((k - j) / 2) * (∑ r ∈ A, 4⁻¹ * c r) := by
    have hpt : ∀ q ∈ F.filter P_lo, W q ≤
        16 * (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ (q.1 + q.2) := fun q hq ↦ by
      have hqF := (Finset.mem_filter.mp hq).1; rcases hF_AB q hqF with ⟨hrA, hsB⟩
      have hcr_nn : 0 ≤ 4⁻¹ * c q.1 := mul_nonneg (by positivity) (hc_nn _)
      have hds_nn : 0 ≤ 4⁻¹ * d q.2 := mul_nonneg (by positivity) (hd_nn _)
      have hcr_le := hA_hi q.1 hrA; have hds_le := hB_hi q.2 hsB
      exact (hW2 q hqF).trans ((by ring : (2 : ℝ) ^ (q.1 + q.2) * c q.1 * d q.2 =
        16 * (4⁻¹ * c q.1) * (4⁻¹ * d q.2) * (2 : ℝ) ^ (q.1 + q.2)).trans_le (by gcongr))
    have hfib : ∑ r ∈ A, ∑ s ∈ (Finset.range R).filter
          (fun s ↦ (2 : ℝ) ^ (r + s) ≤ L * (2 : ℝ) ^ m),
          16 * (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ (r + s) ≤
        (A.card : ℝ) * (32 * L * (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ k) := by
      refine (Finset.sum_le_sum fun r _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      rw [← Finset.mul_sum]
      have hsub_s : (Finset.range R).filter (fun s ↦ (2 : ℝ) ^ (r + s) ≤ L * (2 : ℝ) ^ m) ⊆
          (Finset.range R).filter (fun s ↦ (2 : ℝ) ^ s ≤ L * (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ r) :=
        fun s hs ↦ by
          rcases Finset.mem_filter.mp hs with ⟨hsR, hle⟩
          refine Finset.mem_filter.mpr ⟨hsR, ?_⟩
          exact (by rw [mul_comm ((2 : ℝ) ^ r), mul_assoc, pow_two_mul_inv_pow_self, mul_one] :
            (2 : ℝ) ^ s = ((2 : ℝ) ^ r * (2 : ℝ) ^ s) * (2 : ℝ)⁻¹ ^ r).trans_le
            (by rw [← pow_add]; exact mul_le_mul_of_nonneg_right hle (by positivity))
      have hs_sum : ∑ s ∈ (Finset.range R).filter
          (fun s ↦ (2 : ℝ) ^ (r + s) ≤ L * (2 : ℝ) ^ m), (2 : ℝ) ^ (r + s) ≤
          2 * L * (2 : ℝ) ^ m := by
        rw [show ∑ s ∈ (Finset.range R).filter (fun s ↦ (2 : ℝ) ^ (r + s) ≤ L * (2 : ℝ) ^ m),
          (2 : ℝ) ^ (r + s) = (2 : ℝ) ^ r * ∑ s ∈ (Finset.range R).filter
            (fun s ↦ (2 : ℝ) ^ (r + s) ≤ L * (2 : ℝ) ^ m), (2 : ℝ) ^ s by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ pow_add _ _ _]
        exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub_s
          fun _ _ _ ↦ by positivity).trans (sum_geom_pow_two_le (by positivity) R))
          (by positivity)).trans_eq (by
            have h1 := pow_two_mul_inv_pow_self r; linear_combination (2 * L * (2 : ℝ) ^ m) * h1)
      exact (mul_le_mul_of_nonneg_left hs_sum (by positivity)).trans_eq (by ring)
    have hmk : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ ((k - j) / 2) := by
      rw [pow_two_mul_inv_pow_sub (by dsimp only [m]; omega)]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by dsimp only [m]; omega)
    exact ((Finset.sum_le_sum hpt).trans ((sum_prod_fib_le (fun r s ↦ (2 : ℝ) ^ (r + s) ≤
        L * (2 : ℝ) ^ m) (fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨hqF, hplo⟩
          rcases hF_AB q hqF with ⟨hrA, hsB⟩; exact ⟨hrA, hB_sub hsB, hplo⟩)
        fun _ ↦ by positivity).trans hfib)).trans
      ((mul_le_mul_of_nonneg_right hA_card (by positivity)).trans
      ((by ring : ((2 : ℝ) ^ (j + 1) * ∑ r ∈ A, 4⁻¹ * c r) *
          (32 * L * (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ ^ k) =
        (32 * L * ((2 : ℝ) ^ (j + 1) * (2 : ℝ)⁻¹ ^ j)) * ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ k) *
          (∑ r ∈ A, 4⁻¹ * c r)).trans_le (by
            rw [h2j]; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmk
              (by positivity)) hS_nn).trans_eq (by ring))))
  have hhi : ∑ q ∈ F.filter (fun q ↦ ¬P_lo q), W q ≤
      256 * L * (2 : ℝ)⁻¹ ^ ((k - j) / 2) * (∑ r ∈ A, 4⁻¹ * c r) := by
    have hfib : ∑ r ∈ A, ∑ s ∈ (Finset.range R).filter
        (fun s ↦ ¬((2 : ℝ) ^ (r + s) ≤ L * (2 : ℝ) ^ m)), 64 * L ^ 2 * (2 : ℝ)⁻¹ ^ (r + s) ≤
        (A.card : ℝ) * (128 * L * (2 : ℝ)⁻¹ ^ m) := by
      refine (Finset.sum_le_sum fun r _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      rw [← Finset.mul_sum]
      have hsub_s : (Finset.range R).filter (fun s ↦ ¬((2 : ℝ) ^ (r + s) ≤ L * (2 : ℝ) ^ m)) ⊆
          (Finset.range R).filter (fun s ↦ L * (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ r ≤ (2 : ℝ) ^ s) :=
        fun s hs ↦ by
          rcases Finset.mem_filter.mp hs with ⟨hsR, hgt⟩
          refine Finset.mem_filter.mpr ⟨hsR, ?_⟩
          exact (mul_le_mul_of_nonneg_right (lt_of_not_ge hgt).le (by positivity)).trans_eq (by
            rw [pow_add, mul_comm ((2 : ℝ) ^ r), mul_assoc, pow_two_mul_inv_pow_self, mul_one])
      have hs_sum : ∑ s ∈ (Finset.range R).filter
          (fun s ↦ ¬((2 : ℝ) ^ (r + s) ≤ L * (2 : ℝ) ^ m)), (2 : ℝ)⁻¹ ^ (r + s) ≤
          2 / (L * (2 : ℝ) ^ m) := by
        rw [show ∑ s ∈ (Finset.range R).filter (fun s ↦ ¬((2 : ℝ) ^ (r + s) ≤ L * (2 : ℝ) ^ m)),
          (2 : ℝ)⁻¹ ^ (r + s) = (2 : ℝ)⁻¹ ^ r * ∑ s ∈ (Finset.range R).filter
            (fun s ↦ ¬((2 : ℝ) ^ (r + s) ≤ L * (2 : ℝ) ^ m)), (2 : ℝ)⁻¹ ^ s by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ pow_add _ _ _]
        exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub_s
          fun _ _ _ ↦ by positivity).trans (sum_geom_half_ge_le (by positivity) R))
          (by positivity)).trans_eq (by
            have h2r : (2 : ℝ)⁻¹ ^ r ≠ 0 := by positivity
            field_simp [h2r, hL.ne'])
      exact (mul_le_mul_of_nonneg_left hs_sum (by positivity)).trans_eq (by
        rw [div_eq_mul_inv, mul_inv, ← inv_pow, sq]; field_simp [hL.ne']; ring)
    have hjm : (2 : ℝ) ^ (j + 1) * (2 : ℝ)⁻¹ ^ m ≤ 2 * (2 : ℝ)⁻¹ ^ ((k - j) / 2) := by
      rw [pow_succ', mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [pow_two_mul_inv_pow_sub (by dsimp only [m]; omega)]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by dsimp only [m]; omega)
    exact ((Finset.sum_le_sum fun q hq ↦ hW1 q (Finset.mem_filter.mp hq).1).trans
      ((sum_prod_fib_le (fun r s ↦ ¬((2 : ℝ) ^ (r + s) ≤ L * (2 : ℝ) ^ m)) (fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqF, hphi⟩
        rcases hF_AB q hqF with ⟨hrA, hsB⟩; exact ⟨hrA, hB_sub hsB, hphi⟩)
        fun _ ↦ by positivity).trans hfib)).trans
      ((mul_le_mul_of_nonneg_right hA_card (by positivity)).trans
      ((by ring : ((2 : ℝ) ^ (j + 1) * ∑ r ∈ A, 4⁻¹ * c r) * (128 * L * (2 : ℝ)⁻¹ ^ m) =
        (128 * L) * ((2 : ℝ) ^ (j + 1) * (2 : ℝ)⁻¹ ^ m) * (∑ r ∈ A, 4⁻¹ * c r)).trans_le
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjm (by positivity))
          hS_nn).trans_eq (by ring))))
  rw [← Finset.sum_filter_add_sum_filter_not F P_lo W]
  exact (add_le_add hlo hhi).trans_eq (by ring)

private lemma dyadic_level_half_sum_le {R : ℕ} {L : ℝ} (hL : 0 < L)
    {c d : ℕ → ℝ} (hc_nn : ∀ r, 0 ≤ c r) (hd_nn : ∀ s, 0 ≤ d s)
    (hc_sum : ∑ r ∈ Finset.range R, c r ≤ 4)
    (hc_lb : ∀ r ∈ Finset.range R, 0 < c r → (2 : ℝ)⁻¹ ^ (2 * (R + 1)) < 4⁻¹ * c r)
    (hd_lb : ∀ s ∈ Finset.range R, 0 < d s → (2 : ℝ)⁻¹ ^ (2 * (R + 1)) < 4⁻¹ * d s)
    {W : ℕ × ℕ → ℝ} (hW_nn : ∀ q, 0 ≤ W q) {F : Finset (ℕ × ℕ)}
    (hF : ∀ q ∈ F, q.1 ∈ Finset.range R ∧ q.2 ∈ Finset.range R ∧ 0 < c q.1 ∧ 0 < d q.2 ∧
    W q ≤ 64 * L ^ 2 * (2 : ℝ)⁻¹ ^ (q.1 + q.2) ∧ W q ≤ (2 : ℝ) ^ (q.1 + q.2) * c q.1 * d q.2 ∧
    ∃ j k, j ≤ k ∧ (2 : ℝ)⁻¹ ^ (j + 1) < 4⁻¹ * c q.1 ∧ 4⁻¹ * c q.1 ≤ (2 : ℝ)⁻¹ ^ j ∧
    (2 : ℝ)⁻¹ ^ (k + 1) < 4⁻¹ * d q.2 ∧ 4⁻¹ * d q.2 ≤ (2 : ℝ)⁻¹ ^ k) :
    ∑ q ∈ F, W q ≤ 1280 * L := by
  classical
  let R' := R + 1; let A : ℕ → Finset ℕ := fun j ↦
    (Finset.range R).filter fun r ↦ (2 : ℝ)⁻¹ ^ (j + 1) < 4⁻¹ * c r ∧ 4⁻¹ * c r ≤ (2 : ℝ)⁻¹ ^ j
  let B : ℕ → Finset ℕ := fun k ↦
    (Finset.range R).filter fun s ↦ (2 : ℝ)⁻¹ ^ (k + 1) < 4⁻¹ * d s ∧ 4⁻¹ * d s ≤ (2 : ℝ)⁻¹ ^ k
  have hdisj_bkt : ∀ {f : ℕ → ℝ}, Set.PairwiseDisjoint (↑(Finset.range (2 * R')) : Set ℕ)
      (fun j ↦ (Finset.range R).filter fun x ↦
        (2 : ℝ)⁻¹ ^ (j + 1) < 4⁻¹ * f x ∧ 4⁻¹ * f x ≤ (2 : ℝ)⁻¹ ^ j) := by
    intro f j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
    rcases (Finset.mem_filter.mp hx₁).2 with ⟨hl₁, hh₁⟩
    rcases (Finset.mem_filter.mp hx₂).2 with ⟨hl₂, hh₂⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
        (by omega : j₁ + 1 ≤ j₂); linarith
    · have := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
        (by omega : j₂ + 1 ≤ j₁); linarith
  have hA_card : ∀ j : ℕ, ((A j).card : ℝ) ≤ (2 : ℝ) ^ (j + 1) * ∑ r ∈ A j, 4⁻¹ * c r :=
    fun j ↦ by
      have hge := Finset.sum_le_sum fun r (hr : r ∈ A j) ↦ (Finset.mem_filter.mp hr).2.1.le
      rw [Finset.sum_const, nsmul_eq_mul] at hge
      exact (by rw [mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ _), pow_two_mul_inv_pow_self, mul_one] :
        ((A j).card : ℝ) = (((A j).card : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1)) * (2 : ℝ) ^ (j + 1)).trans_le
        ((mul_le_mul_of_nonneg_right hge (by positivity)).trans_eq (mul_comm _ _))
  have hS_sum : ∑ j ∈ Finset.range (2 * R'), ∑ r ∈ A j, 4⁻¹ * c r ≤ 1 := by
    rw [← Finset.sum_biUnion hdisj_bkt]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun _ _ ↦
      Finset.filter_subset _ _) fun r _ _ ↦ mul_nonneg (by positivity) (hc_nn r)).trans
      (by rw [← Finset.mul_sum]; linarith)
  let pairs := ((Finset.range (2 * R')) ×ˢ (Finset.range (2 * R'))).filter fun p ↦ p.1 ≤ p.2
  let F_jk : ℕ × ℕ → Finset (ℕ × ℕ) := fun p ↦ (A p.1 ×ˢ B p.2).filter (fun q ↦ q ∈ F)
  have hbkt_lt : ∀ {f : ℕ → ℝ} {x j : ℕ}, x ∈ Finset.range R → 0 < f x →
      (∀ y ∈ Finset.range R, 0 < f y → (2 : ℝ)⁻¹ ^ (2 * R') < 4⁻¹ * f y) →
      4⁻¹ * f x ≤ (2 : ℝ)⁻¹ ^ j → j < 2 * R' := by
    intro f x j hxR hfx hlb hle; by_contra hge; push Not at hge
    have h1 := lt_of_lt_of_le (hlb x hxR hfx) hle
    have h2 := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hge; linarith
  have hcov_F : F ⊆ pairs.biUnion F_jk := fun q hqF ↦ by
    rcases hF q hqF with ⟨hrR, hsR, hcr, hds, _, _, j, k, hjk, hj1, hj2, hk1, hk2⟩
    exact Finset.mem_biUnion.mpr ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hbkt_lt hrR hcr hc_lb hj2),
       Finset.mem_range.mpr (hbkt_lt hsR hds hd_lb hk2)⟩, hjk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hrR, hj1, hj2⟩,
        Finset.mem_filter.mpr ⟨hsR, hk1, hk2⟩⟩, hqF⟩⟩
  have hdisj_F : Set.PairwiseDisjoint (↑pairs : Set (ℕ × ℕ)) F_jk := by
    intro p₁ hp₁ p₂ hp₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro q hq₁ hq₂
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1 with ⟨hr₁, hs₁⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1 with ⟨hr₂, hs₂⟩
    have hp₁' := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1
    have hp₂' := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1
    by_cases hj : p₁.1 = p₂.1
    · exact Finset.disjoint_left.mp (hdisj_bkt (Finset.mem_coe.mpr hp₁'.2)
        (Finset.mem_coe.mpr hp₂'.2) fun h ↦ hne (Prod.ext hj h)) hs₁ hs₂
    · exact Finset.disjoint_left.mp (hdisj_bkt (Finset.mem_coe.mpr hp₁'.1)
        (Finset.mem_coe.mpr hp₂'.1) hj) hr₁ hr₂
  have hsum_j : ∀ j ∈ Finset.range (2 * R'),
      ∑ k ∈ (Finset.range (2 * R')).filter (fun k ↦ j ≤ k),
        320 * L * (2 : ℝ)⁻¹ ^ ((k - j) / 2) * (∑ r ∈ A j, 4⁻¹ * c r) ≤
        1280 * L * (∑ r ∈ A j, 4⁻¹ * c r) := fun j _ ↦ by
    have hsum_k : ∑ k ∈ (Finset.range (2 * R')).filter (fun k ↦ j ≤ k),
        (2 : ℝ)⁻¹ ^ ((k - j) / 2) ≤ 4 := by
      have himg : ∑ t ∈ ((Finset.range (2 * R')).filter (fun k ↦ j ≤ k)).image (fun k ↦ k - j),
          (2 : ℝ)⁻¹ ^ (t / 2) =
          ∑ k ∈ (Finset.range (2 * R')).filter (fun k ↦ j ≤ k), (2 : ℝ)⁻¹ ^ ((k - j) / 2) :=
        Finset.sum_image fun a ha b hb hab ↦ by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
      rw [← himg]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
        have hkR := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        exact Finset.mem_range.mpr (by omega)) fun _ _ _ ↦ by positivity).trans
        (sum_half_div_two_le_four R')
    have hpref_nn : 0 ≤ 320 * L * ∑ r ∈ A j, 4⁻¹ * c r := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hc_nn _))
    exact (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring :
      ∑ k ∈ (Finset.range (2 * R')).filter (fun k ↦ j ≤ k),
        320 * L * (2 : ℝ)⁻¹ ^ ((k - j) / 2) * (∑ r ∈ A j, 4⁻¹ * c r) =
        320 * L * (∑ r ∈ A j, 4⁻¹ * c r) *
          ∑ k ∈ (Finset.range (2 * R')).filter (fun k ↦ j ≤ k), (2 : ℝ)⁻¹ ^ ((k - j) / 2)).trans_le
      ((mul_le_mul_of_nonneg_left hsum_k hpref_nn).trans_eq (by ring))
  exact ((Finset.sum_le_sum_of_subset_of_nonneg hcov_F fun _ _ _ ↦ hW_nn _).trans_eq
    (Finset.sum_biUnion hdisj_F)).trans
    ((Finset.sum_le_sum fun p hp ↦ dyadic_level_jk_sum_le hL hc_nn hd_nn
      (Finset.mem_filter.mp hp).2 (hA_card p.1) (fun _ hr ↦ (Finset.mem_filter.mp hr).2.2)
      (Finset.filter_subset _ _) (fun _ hs ↦ (Finset.mem_filter.mp hs).2.2)
      (fun _ hq ↦ Finset.mem_product.mp (Finset.mem_filter.mp hq).1)
      (fun q hq ↦ (hF q (Finset.mem_filter.mp hq).2).2.2.2.2.1)
      (fun q hq ↦ (hF q (Finset.mem_filter.mp hq).2).2.2.2.2.2.1)).trans
    ((sum_prod_fib_le (fun j k ↦ j ≤ k) (fun p hp ↦ by
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hjR, hkR⟩
        exact ⟨hjR, hkR, (Finset.mem_filter.mp hp).2⟩)
      fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by positivity) (hc_nn _))).trans
    ((Finset.sum_le_sum hsum_j).trans (by
      rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hS_sum (by positivity)).trans_eq
        (mul_one _)))))

private lemma dyadic_level_sum_le {R : ℕ} {L : ℝ} (hL : 0 < L)
    {c d : ℕ → ℝ} (hc_nn : ∀ r, 0 ≤ c r) (hd_nn : ∀ s, 0 ≤ d s)
    (hc_sum : ∑ r ∈ Finset.range R, c r ≤ 4) (hd_sum : ∑ s ∈ Finset.range R, d s ≤ 4)
    (hc_lb : ∀ r ∈ Finset.range R, 0 < c r → (2 : ℝ)⁻¹ ^ (2 * (R + 1)) < 4⁻¹ * c r)
    (hd_lb : ∀ s ∈ Finset.range R, 0 < d s → (2 : ℝ)⁻¹ ^ (2 * (R + 1)) < 4⁻¹ * d s)
    {W : ℕ × ℕ → ℝ} (hW_nn : ∀ q, 0 ≤ W q) {F : Finset (ℕ × ℕ)}
    (hF : ∀ q ∈ F, q.1 ∈ Finset.range R ∧ q.2 ∈ Finset.range R ∧ 0 < c q.1 ∧ 0 < d q.2 ∧
    W q ≤ 64 * L ^ 2 * (2 : ℝ)⁻¹ ^ (q.1 + q.2) ∧ W q ≤ (2 : ℝ) ^ (q.1 + q.2) * c q.1 * d q.2) :
    ∑ q ∈ F, W q ≤ 2560 * L := by
  classical
  let P_le : ℕ × ℕ → Prop := fun q ↦ ∃ j k, j ≤ k ∧
    (2 : ℝ)⁻¹ ^ (j + 1) < 4⁻¹ * c q.1 ∧ 4⁻¹ * c q.1 ≤ (2 : ℝ)⁻¹ ^ j ∧
    (2 : ℝ)⁻¹ ^ (k + 1) < 4⁻¹ * d q.2 ∧ 4⁻¹ * d q.2 ≤ (2 : ℝ)⁻¹ ^ k
  have h1 : ∑ q ∈ F.filter P_le, W q ≤ 1280 * L :=
    dyadic_level_half_sum_le hL hc_nn hd_nn hc_sum hc_lb hd_lb hW_nn fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqF, hP⟩
      rcases hF q hqF with ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6, hP⟩
  have hex_bkt : ∀ {f : ℕ → ℝ}, (∀ x, 0 ≤ f x) → (∑ x ∈ Finset.range R, f x ≤ 4) →
      (∀ x ∈ Finset.range R, 0 < f x → (2 : ℝ)⁻¹ ^ (2 * (R + 1)) < 4⁻¹ * f x) →
      ∀ x ∈ Finset.range R, 0 < f x →
        ∃ j, (2 : ℝ)⁻¹ ^ (j + 1) < 4⁻¹ * f x ∧ 4⁻¹ * f x ≤ (2 : ℝ)⁻¹ ^ j := by
    intro f hf_nn hf_sum hf_lb x hxR hfx
    have h2R : (2 : ℝ)⁻¹ ^ (2 * R + 1 + 1) < 4⁻¹ * f x := by
      rw [show 2 * R + 1 + 1 = 2 * (R + 1) by omega]; exact hf_lb x hxR hfx
    have hex : ∃ j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) < 4⁻¹ * f x := ⟨2 * R + 1, h2R⟩
    let j := Nat.find hex; refine ⟨j, Nat.find_spec hex, ?_⟩
    rcases eq_or_ne j 0 with hj0 | hj_ne
    · rw [hj0, pow_zero]
      have hle4 : f x ≤ 4 := (Finset.single_le_sum (fun y _ ↦ hf_nn y) hxR).trans hf_sum; linarith
    · by_contra hgt; push Not at hgt
      have hm := Nat.find_min hex (show j - 1 < Nat.find hex by dsimp only [j] at *; omega)
      rw [Nat.sub_add_cancel (by omega)] at hm; exact hm hgt
  have h2 : ∑ q ∈ F.filter (fun q ↦ ¬P_le q), W q ≤ 1280 * L := by
    rw [sum_swap_eq]
    refine dyadic_level_half_sum_le hL hd_nn hc_nn hd_sum hd_lb hc_lb (fun p ↦ hW_nn p.swap)
      fun p hp ↦ ?_
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨hqF, hnot⟩
    rcases hF q hqF with ⟨hrR, hsR, hcr, hds, hW1, hW2⟩
    obtain ⟨j, hj1, hj2⟩ := hex_bkt hc_nn hc_sum hc_lb q.1 hrR hcr
    obtain ⟨k, hk1, hk2⟩ := hex_bkt hd_nn hd_sum hd_lb q.2 hsR hds
    have hkj : k ≤ j := by
      by_contra hgt; push Not at hgt; exact hnot ⟨j, k, by omega, hj1, hj2, hk1, hk2⟩
    refine ⟨hsR, hrR, hds, hcr, ?_, ?_, k, j, hkj, hk1, hk2, hj1, hj2⟩
    · simpa only [Prod.swap_swap, Prod.fst_swap, Prod.snd_swap, add_comm] using hW1
    · simpa only [Prod.swap_swap, Prod.fst_swap, Prod.snd_swap, add_comm,
        mul_comm, mul_left_comm, mul_assoc] using hW2
  rw [← Finset.sum_filter_add_sum_filter_not F P_le W]; exact (add_le_add h1 h2).trans_eq (by ring)

private lemma sum_sqrt_ratio_le_four (R : ℕ) (a : ℝ) (ha : 0 < a) (B : ℝ) :
    ∑ s ∈ (Finset.range R).filter (fun s ↦ a * (2 : ℝ) ^ s ≤ B),
    sqrt (a * (2 : ℝ) ^ s / B) ≤ 4 := by
  set G := (Finset.range R).filter (fun s ↦ a * (2 : ℝ) ^ s ≤ B)
  by_cases hG : G.Nonempty
  · let s₀ := G.max' hG
    have hs₀_le : a * (2 : ℝ) ^ s₀ ≤ B := (Finset.mem_filter.mp (Finset.max'_mem G hG)).2
    have hterm : ∀ s ∈ G, sqrt (a * (2 : ℝ) ^ s / B) ≤ (2 : ℝ)⁻¹ ^ ((s₀ - s) / 2) := fun s hs ↦ by
      have hss₀ : s ≤ s₀ := Finset.le_max' G s hs
      have hratio : a * (2 : ℝ) ^ s / B ≤ (2 : ℝ)⁻¹ ^ (2 * ((s₀ - s) / 2)) :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hs₀_le).trans
          ((by rw [mul_div_mul_left _ _ ha.ne', div_eq_mul_inv, ← inv_pow,
            pow_two_mul_inv_pow_sub hss₀] :
              (a * (2 : ℝ) ^ s) / (a * (2 : ℝ) ^ s₀) = (2 : ℝ)⁻¹ ^ (s₀ - s)).trans_le
            (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)))
      exact (sqrt_le_sqrt hratio).trans_eq (by rw [mul_comm 2, pow_mul, sqrt_sq (by positivity)])
    exact (Finset.sum_le_sum hterm).trans ((by rw [Finset.sum_image (fun u hu v hv huv ↦ by
        have hu0 := Finset.le_max' G u hu; have hv0 := Finset.le_max' G v hv
        dsimp only [s₀] at hu0 hv0 huv ⊢; omega)] :
      ∑ s ∈ G, (2 : ℝ)⁻¹ ^ ((s₀ - s) / 2) =
        ∑ t ∈ G.image (fun s ↦ s₀ - s), (2 : ℝ)⁻¹ ^ (t / 2)).trans_le
      ((Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨s, _, rfl⟩
        have hs₀R := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem G hG)).1
        dsimp only [s₀]; exact Finset.mem_range.mpr (by omega)) fun _ _ _ ↦ by positivity).trans
        (sum_half_div_two_le_four R)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hG, Finset.sum_empty]; norm_num

private lemma heavy_small_min_pt_le {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ0 : 0 < μ)
    {y x : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ} (hdisc : NoHeavyBlock μ A)
    {R : ℕ} {q : ℕ × ℕ} (hrR : q.1 ∈ Finset.range R) (hsR : q.2 ∈ Finset.range R)
    (hS : (dyadicShell y q.1).Nonempty) (hT : (dyadicShell x q.2).Nonempty)
    (h2048 : 2048 * (max (dyadicShell y q.1).card (dyadicShell x q.2).card : ℝ) <
    sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2))
    (hexp3 : exp 3 * (((dyadicShell y q.1).card * (dyadicShell x q.2).card : ℕ) : ℝ) * μ <
    sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2)) (hL_lt : (sqrt ((n : ℝ) * μ)) ^ 2 <
    (max (dyadicShell y q.1).card (dyadicShell x q.2).card : ℝ) *
    log (exp 1 * (n : ℝ) / (max (dyadicShell y q.1).card (dyadicShell x q.2).card : ℝ)))
    (hc_sum : ∑ r ∈ Finset.range R, (2 : ℝ)⁻¹ ^ (2 * r) * ((dyadicShell y r).card : ℝ) ≤ 4)
    (hd_sum : ∑ s ∈ Finset.range R, (2 : ℝ)⁻¹ ^ (2 * s) * ((dyadicShell x s).card : ℝ) ≤ 4) :
    (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 *
      sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2) ≤
    16 * sqrt ((n : ℝ) * μ) * ((2 : ℝ)⁻¹ ^ (2 * q.1) * ((dyadicShell y q.1).card : ℝ)) *
    sqrt ((2 : ℝ) ^ (q.1 + q.2) / sqrt ((n : ℝ) / μ)) +
    16 * sqrt ((n : ℝ) * μ) * ((2 : ℝ)⁻¹ ^ (2 * q.2) * ((dyadicShell x q.2).card : ℝ)) *
    sqrt ((2 : ℝ) ^ (q.1 + q.2) / sqrt ((n : ℝ) / μ)) := by
  let L := sqrt ((n : ℝ) * μ); let B := sqrt ((n : ℝ) / μ)
  let c : ℕ → ℝ := fun r ↦ (2 : ℝ)⁻¹ ^ (2 * r) * ((dyadicShell y r).card : ℝ)
  let d : ℕ → ℝ := fun s ↦ (2 : ℝ)⁻¹ ^ (2 * s) * ((dyadicShell x s).card : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := sqrt_pos.mpr (mul_pos hn_pos hμ0)
  have hB_pos : 0 < B := sqrt_pos.mpr (div_pos hn_pos hμ0)
  have hL_sq : L ^ 2 = (n : ℝ) * μ := sq_sqrt (by positivity)
  have hB_sq : B ^ 2 = (n : ℝ) / μ := sq_sqrt (by positivity)
  have h2e := two_le_exp_one; have he4 := exp_one_le_four
  let S := dyadicShell y q.1; let T := dyadicShell x q.2
  let e := sparseBlockAbsSum A S T; let ν := ((S.card * T.card : ℕ) : ℝ) * μ
  let m := max S.card T.card; let s_min := min S.card T.card
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Finset.card_pos.mpr hS) (le_max_left _ _))
  have hm_le : (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast
      max_le (by simpa using Finset.card_le_univ S) (by simpa using Finset.card_le_univ T)
  have hms_eq : (m : ℝ) * (s_min : ℝ) = (S.card : ℝ) * (T.card : ℝ) := by
    have hnat : m * s_min = S.card * T.card := by
      rcases le_total S.card T.card with h | h <;> simp [m, s_min, h, Nat.mul_comm]
    exact_mod_cast hnat
  have hν_eq : ν = (m : ℝ) * ((s_min : ℝ) * μ) := by
    dsimp only [ν]; rw [Nat.cast_mul, ← hms_eq]; ring
  have hν_pos : 0 < ν := by rw [hν_eq]; exact mul_pos hm_pos (mul_pos (Nat.cast_pos.mpr
      (lt_min (Finset.card_pos.mpr hS) (Finset.card_pos.mpr hT))) hμ0)
  have he_pos : 0 < e := by dsimp only [e]; exact lt_trans (by positivity) hexp3
  have hdisc_q : e * log (e / (exp 1 * ν)) ≤ 128 * (m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ)) := by
    have hnot := (noHeavyBlock_iff μ A).mp hdisc S T hS hT; push Not at hnot
    have he2 : exp 2 * ν < e := by
      have h23 : exp 2 * ν ≤ exp 3 * ν :=
        mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 3)) hν_pos.le
      dsimp only [e, ν] at h23 ⊢; linarith [hexp3]
    have hT_eq : sparseHeavyThreshold n μ S T = (m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ)) := by
      rw [sparseHeavyThreshold_def, ← hL_sq]
      exact max_eq_left (by simpa only [Nat.cast_max] using hL_lt.le)
    linarith [hnot he2]
  have hlog_ge2 : 2 ≤ log (e / (exp 1 * ν)) := by
    have hdiv2 : exp 2 ≤ e / (exp 1 * ν) := (le_div_iff₀ (by positivity)).mpr
      (by rw [show exp 2 * (exp 1 * ν) = exp 3 * ν by
            rw [show exp 3 = exp (2 + 1) by norm_num, exp_add]; ring]
          dsimp only [e, ν, S, T] at hexp3 ⊢; linarith [hexp3])
    simpa [log_exp] using log_le_log (exp_pos 2) hdiv2
  have he16 : e ^ 16 ≤ 4 ^ 17 * ((n : ℝ) / (m : ℝ)) * ν ^ 16 := by
    have h16log : 16 * log (e / (exp 1 * ν)) ≤ log (exp 1 * (n : ℝ) / (m : ℝ)) := by
      have h2048' : 2048 * (m : ℝ) ≤ e := by
        dsimp only [e, m]; simpa only [Nat.cast_max] using h2048.le
      have h1 : (128 * (m : ℝ)) * (16 * log (e / (exp 1 * ν))) ≤
          (128 * (m : ℝ)) * log (exp 1 * (n : ℝ) / (m : ℝ)) :=
        (by ring : (128 * (m : ℝ)) * (16 * log (e / (exp 1 * ν))) =
          2048 * (m : ℝ) * log (e / (exp 1 * ν))).trans_le
          ((mul_le_mul_of_nonneg_right h2048' (by linarith)).trans hdisc_q)
      exact le_of_mul_le_mul_left h1 (by positivity)
    have hexp_le := exp_le_exp.mpr h16log
    rw [show (16 : ℝ) * log (e / (exp 1 * ν)) = ((16 : ℕ) : ℝ) * log (e / (exp 1 * ν))
      by norm_num,
      exp_nat_mul, exp_log (by positivity), exp_log (by positivity),
      div_pow, mul_pow, div_le_iff₀ (by positivity)] at hexp_le
    have he17 : (exp 1) ^ 17 ≤ (4 : ℝ) ^ 17 := pow_le_pow_left₀ (exp_pos 1).le he4 17
    exact hexp_le.trans ((by ring : (exp 1 * (n : ℝ) / (m : ℝ)) * ((exp 1) ^ 16 * ν ^ 16) =
      (exp 1) ^ 17 * ((n : ℝ) / (m : ℝ)) * ν ^ 16).trans_le (by gcongr))
  have hsmin4 : ((s_min : ℝ) * μ) ^ 4 ≤ 4 ^ 11 * ((n : ℝ) / (m : ℝ)) := by
    have h8e3 : (8 : ℝ) ≤ exp 3 := ((by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans
      (pow_le_pow_left₀ zero_le_two h2e 3)).trans_eq (by rw [← exp_nat_mul]; norm_num)
    have he8 : 8 * ν < e := by nlinarith
    have hsm_log : (s_min : ℝ) * μ ≤ 8 * log (exp 1 * (n : ℝ) / (m : ℝ)) := by
      nlinarith [show 16 * ν = 16 * (m : ℝ) * ((s_min : ℝ) * μ) by rw [hν_eq]; ring]
    set X := exp 1 * (n : ℝ) / (m : ℝ); set u := sqrt (sqrt X)
    have hu4 : u ^ 4 = X := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, sq_sqrt (sqrt_nonneg _), sq_sqrt (by positivity)]
    have hlogX : log X ≤ 4 * u := by
      rw [← hu4, log_pow]; push_cast
      linarith [log_le_sub_one_of_pos (sqrt_pos.mpr (sqrt_pos.mpr (by positivity)) : 0 < u)]
    exact (pow_le_pow_left₀ (by positivity) (by linarith) 4).trans
      ((by rw [mul_pow, hu4]; dsimp only [X]; ring :
        (32 * u) ^ 4 = 32 ^ 4 * exp 1 * ((n : ℝ) / (m : ℝ))).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)))
  have hcard_prod :
      (S.card : ℝ) * (T.card : ℝ) = (2 : ℝ) ^ (2 * (q.1 + q.2)) * (c q.1 * d q.2) := by
    dsimp only [c, d]
    have h1 : (2 : ℝ) ^ (2 * q.1) * ((2 : ℝ)⁻¹ ^ (2 * q.1) * (S.card : ℝ)) = (S.card : ℝ) := by
      rw [← mul_assoc, pow_two_mul_inv_pow_self, one_mul]
    have h2 : (2 : ℝ) ^ (2 * q.2) * ((2 : ℝ)⁻¹ ^ (2 * q.2) * (T.card : ℝ)) = (T.card : ℝ) := by
      rw [← mul_assoc, pow_two_mul_inv_pow_self, one_mul]
    conv_lhs => rw [← h1, ← h2]
    rw [two_mul (q.1 + q.2), pow_add]; ring
  have hW16 : ((2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 * e) ^ 16 ≤
      (64 * L * (4⁻¹ * c q.1 + 4⁻¹ * d q.2) * sqrt ((2 : ℝ) ^ (q.1 + q.2) / B)) ^ 16 := by
    have hpow_cancel : ((2 : ℝ)⁻¹ ^ (q.1 + q.2)) ^ 16 * ((2 : ℝ) ^ (2 * (q.1 + q.2))) ^ 12 =
        (2 : ℝ) ^ (8 * (q.1 + q.2)) := by
      rw [← pow_mul, ← pow_mul, show 2 * (q.1 + q.2) * 12 =
        8 * (q.1 + q.2) + (q.1 + q.2) * 16 by ring, pow_add, mul_comm ((2 : ℝ) ^ (8 * _)),
        ← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ _), pow_two_mul_inv_pow_self, one_mul]
    have h2_8 : (2 : ℝ) ^ (8 * (q.1 + q.2)) =
        (sqrt ((2 : ℝ) ^ (q.1 + q.2) / B)) ^ 16 * ((n : ℝ) / μ) ^ 4 := by
      have hsq16 : (sqrt ((2 : ℝ) ^ (q.1 + q.2) / B)) ^ 16 = ((2 : ℝ) ^ (q.1 + q.2) / B) ^ 8 := by
        rw [show (16 : ℕ) = 2 * 8 by norm_num, pow_mul, sq_sqrt (by positivity)]
      have hB8 : B ^ 8 = ((n : ℝ) / μ) ^ 4 := by
        rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, hB_sq]
      rw [hsq16, div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity), hB8, ← pow_mul]; ring
    set u₀ := 4⁻¹ * c q.1; set v₀ := 4⁻¹ * d q.2
    have hu₀_le : u₀ ≤ 1 := by
      have : c q.1 ≤ 4 := (Finset.single_le_sum (fun r _ ↦ by positivity) hrR).trans hc_sum
      dsimp only [u₀]; linarith
    have hv₀_le : v₀ ≤ 1 := by
      have : d q.2 ≤ 4 := (Finset.single_le_sum (fun s _ ↦ by positivity) hsR).trans hd_sum
      dsimp only [v₀]; linarith
    have huv_bound : 4 ^ 28 * (c q.1 * d q.2) ^ 12 ≤ (64 * (u₀ + v₀)) ^ 16 := by
      have havg_le1 : (u₀ + v₀) / 2 ≤ 1 := by linarith
      have hamgm : u₀ * v₀ ≤ ((u₀ + v₀) / 2) ^ 2 := sub_nonneg.mp (by
        rw [show ((u₀ + v₀) / 2) ^ 2 - u₀ * v₀ = ((u₀ - v₀) / 2) ^ 2 by ring]; exact sq_nonneg _)
      have hpow24 : (u₀ * v₀) ^ 12 ≤ ((u₀ + v₀) / 2) ^ 16 :=
        (pow_le_pow_left₀ (by positivity) hamgm 12).trans
          ((by rw [← pow_mul] : (((u₀ + v₀) / 2) ^ 2) ^ 12 = ((u₀ + v₀) / 2) ^ 24).trans_le
            (pow_le_pow_of_le_one (by positivity) havg_le1 (by norm_num)))
      have h4_52 : (4 : ℝ) ^ 52 * (1 / 2 : ℝ) ^ 16 ≤ 64 ^ 16 := by
        have h16 : (4 : ℝ) ^ 8 * (1 / 2 : ℝ) ^ 16 = 1 := by norm_num
        calc (4 : ℝ) ^ 52 * (1 / 2 : ℝ) ^ 16
            = (4 : ℝ) ^ 44 * ((4 : ℝ) ^ 8 * (1 / 2 : ℝ) ^ 16) := by rw [← mul_assoc, ← pow_add]
          _ ≤ (4 : ℝ) ^ 48 := by rw [h16, mul_one]; exact pow_le_pow_right₀ (by norm_num) (by
            norm_num)
          _ = 64 ^ 16 := by rw [show (48 : ℕ) = 3 * 16 by norm_num, pow_mul]; norm_num
      calc 4 ^ 28 * (c q.1 * d q.2) ^ 12 = 4 ^ 52 * (u₀ * v₀) ^ 12 := by dsimp only [u₀, v₀]; ring
        _ ≤ 4 ^ 52 * ((u₀ + v₀) / 2) ^ 16 := by gcongr
        _ = (4 ^ 52 * (1 / 2 : ℝ) ^ 16) * (u₀ + v₀) ^ 16 := by ring
        _ ≤ (64 * (u₀ + v₀)) ^ 16 := by rw [mul_pow]; gcongr
    have hnμ8 : (n : ℝ) ^ 4 * ((n : ℝ) / μ) ^ 4 * μ ^ 12 = L ^ 16 := by
      rw [show (16 : ℕ) = 2 * 8 by norm_num, pow_mul, hL_sq]; field_simp [hμ0.ne']
    calc ((2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 * e) ^ 16
        = ((2 : ℝ)⁻¹ ^ (q.1 + q.2)) ^ 16 * e ^ 16 := by rw [pow_add, mul_pow]
      _ ≤ ((2 : ℝ)⁻¹ ^ (q.1 + q.2)) ^ 16 * (4 ^ 17 * ((n : ℝ) / (m : ℝ)) *
            ((m : ℝ) ^ 16 * ((s_min : ℝ) * μ) ^ 4 * ((s_min : ℝ) * μ) ^ 12)) := by
          rw [show (m : ℝ) ^ 16 * ((s_min : ℝ) * μ) ^ 4 * ((s_min : ℝ) * μ) ^ 12 = ν ^ 16 by
            rw [hν_eq]; ring]
          gcongr
      _ ≤ ((2 : ℝ)⁻¹ ^ (q.1 + q.2)) ^ 16 * (4 ^ 17 * ((n : ℝ) / (m : ℝ)) *
            ((m : ℝ) ^ 16 * (4 ^ 11 * ((n : ℝ) / (m : ℝ))) * ((s_min : ℝ) * μ) ^ 12))
              := by gcongr
      _ = 4 ^ 28 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 *
            (((2 : ℝ)⁻¹ ^ (q.1 + q.2)) ^ 16 * ((m : ℝ) * (s_min : ℝ)) ^ 12) * μ ^ 12 := by
          field_simp [hm_pos.ne']
      _ = 4 ^ 28 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 *
            (2 : ℝ) ^ (8 * (q.1 + q.2)) * (c q.1 * d q.2) ^ 12 * μ ^ 12 := by
          rw [hms_eq, hcard_prod, mul_pow]
          linear_combination 4 ^ 28 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 *
            (c q.1 * d q.2) ^ 12 * μ ^ 12 * hpow_cancel
      _ ≤ 4 ^ 28 * (n : ℝ) ^ 2 * (n : ℝ) ^ 2 *
            ((sqrt ((2 : ℝ) ^ (q.1 + q.2) / B)) ^ 16 * ((n : ℝ) / μ) ^ 4) *
            (c q.1 * d q.2) ^ 12 * μ ^ 12 := by rw [h2_8]; gcongr
      _ = (4 ^ 28 * (c q.1 * d q.2) ^ 12) * ((n : ℝ) ^ 4 * ((n : ℝ) / μ) ^ 4 * μ ^ 12) *
            (sqrt ((2 : ℝ) ^ (q.1 + q.2) / B)) ^ 16 := by ring
      _ ≤ (64 * (u₀ + v₀)) ^ 16 * L ^ 16 * (sqrt ((2 : ℝ) ^ (q.1 + q.2) / B)) ^ 16 := by
          rw [hnμ8]; gcongr
      _ = (64 * L * (u₀ + v₀) * sqrt ((2 : ℝ) ^ (q.1 + q.2) / B)) ^ 16 := by ring
  have hW_le := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 16 ≠ 0)).mp
    hW16
  exact hW_le.trans_eq (by dsimp only [L, B, c, d, e]; ring)

private lemma heavy_small_min_sum_le {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ0 : 0 < μ)
    {y x : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hdisc : NoHeavyBlock μ A) :
    let L := sqrt ((n : ℝ) * μ)
    let W : ℕ × ℕ → ℝ := fun q ↦
      (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 *
        sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2)
    ∑ q ∈ (heavyRects n μ y x).filter (fun q ↦
      let S := dyadicShell y q.1; let T := dyadicShell x q.2
      let ν := ((S.card * T.card : ℕ) : ℝ) * μ; let m := max S.card T.card
      2048 * (m : ℝ) < sparseBlockAbsSum A S T ∧ exp 3 * ν < sparseBlockAbsSum A S T ∧
      L ^ 2 < (m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ))), W q ≤ 512 * L := by
  classical
  intro L W; let R := Nat.ceil ((n : ℝ) / μ) + 2; let B := sqrt ((n : ℝ) / μ)
  let c : ℕ → ℝ := fun r ↦ (2 : ℝ)⁻¹ ^ (2 * r) * ((dyadicShell y r).card : ℝ)
  let d : ℕ → ℝ := fun s ↦ (2 : ℝ)⁻¹ ^ (2 * s) * ((dyadicShell x s).card : ℝ)
  have hc_sum : ∑ r ∈ Finset.range R, c r ≤ 4 := sum_dyadicShell_sq_bound hy R
  have hd_sum : ∑ s ∈ Finset.range R, d s ≤ 4 := sum_dyadicShell_sq_bound hx R
  let F := (heavyRects n μ y x).filter fun q ↦
    let S := dyadicShell y q.1; let T := dyadicShell x q.2
    let ν := ((S.card * T.card : ℕ) : ℝ) * μ; let m := max S.card T.card
    2048 * (m : ℝ) < sparseBlockAbsSum A S T ∧ exp 3 * ν < sparseBlockAbsSum A S T ∧
      L ^ 2 < (m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ))
  have hW_pt : ∀ q ∈ F, W q ≤
      16 * L * c q.1 * sqrt ((2 : ℝ) ^ (q.1 + q.2) / B) +
        16 * L * d q.2 * sqrt ((2 : ℝ) ^ (q.1 + q.2) / B) := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqH, h2048, hexp3, hL_lt⟩
    rcases Finset.mem_filter.mp hqH with ⟨hqR, hS, hT, _⟩
    rcases Finset.mem_product.mp hqR with ⟨hrR, hsR⟩
    exact heavy_small_min_pt_le hn hμ0 hdisc hrR hsR hS hT
      (by simpa only [Nat.cast_max] using h2048) (by simpa only [mul_assoc] using hexp3)
      (by simpa only [Nat.cast_max] using hL_lt) hc_sum hd_sum
  have hF_mem : ∀ q ∈ F, q.1 ∈ Finset.range R ∧ q.2 ∈ Finset.range R ∧
      (2 : ℝ) ^ q.1 * (2 : ℝ) ^ q.2 ≤ B := fun q hq ↦ by
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hq).1 with ⟨hqR, _, _, hprod⟩
    rcases Finset.mem_product.mp hqR with ⟨hrR, hsR⟩; exact ⟨hrR, hsR, hprod⟩
  have hside : ∀ {G : Finset (ℕ × ℕ)} {f : ℕ → ℝ}, (∀ r, 0 ≤ f r) →
      (∑ r ∈ Finset.range R, f r ≤ 4) →
      (∀ q ∈ G, q.1 ∈ Finset.range R ∧ q.2 ∈ Finset.range R ∧ (2 : ℝ) ^ q.1 * (2 : ℝ) ^ q.2 ≤ B) →
      ∑ q ∈ G, 16 * L * f q.1 * sqrt ((2 : ℝ) ^ (q.1 + q.2) / B) ≤ 256 * L := by
    intro G f hf_nn hf_sum hG_mem
    have hr_le : ∀ r ∈ Finset.range R,
        ∑ s ∈ (Finset.range R).filter (fun s ↦ (2 : ℝ) ^ r * (2 : ℝ) ^ s ≤ B),
          16 * L * f r * sqrt ((2 : ℝ) ^ (r + s) / B) ≤ 64 * L * f r := fun r _ ↦ by
      rw [← Finset.mul_sum]
      have h4 : ∑ s ∈ (Finset.range R).filter (fun s ↦ (2 : ℝ) ^ r * (2 : ℝ) ^ s ≤ B),
          sqrt ((2 : ℝ) ^ (r + s) / B) ≤ 4 := by
        simpa only [pow_add] using sum_sqrt_ratio_le_four R ((2 : ℝ) ^ r) (by positivity) B
      exact (mul_le_mul_of_nonneg_left h4
        (mul_nonneg (by positivity) (hf_nn r))).trans_eq (by ring)
    exact (sum_prod_fib_le (fun r s ↦ (2 : ℝ) ^ r * (2 : ℝ) ^ s ≤ B) hG_mem
      fun q ↦ mul_nonneg (mul_nonneg (by positivity) (hf_nn q.1)) (sqrt_nonneg _)).trans
      ((Finset.sum_le_sum hr_le).trans
      (by rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left hf_sum
            (mul_nonneg (by positivity) (sqrt_nonneg _))).trans_eq (by ring)))
  have hsum1 := hside (fun _ ↦ by positivity) hc_sum hF_mem
  have hsum2 : ∑ q ∈ F, 16 * L * d q.2 * sqrt ((2 : ℝ) ^ (q.1 + q.2) / B) ≤ 256 * L := by
    rw [sum_swap_eq]
    have hF'_mem : ∀ p ∈ F.image Prod.swap, p.1 ∈ Finset.range R ∧ p.2 ∈ Finset.range R ∧
        (2 : ℝ) ^ p.1 * (2 : ℝ) ^ p.2 ≤ B := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rcases hF_mem q hq with ⟨hrR, hsR, hprod⟩
      exact ⟨hsR, hrR, by simpa only [Prod.fst_swap, Prod.snd_swap, mul_comm] using hprod⟩
    simpa only [Prod.fst_swap, Prod.snd_swap, add_comm] using
      hside (fun _ ↦ by positivity) hd_sum hF'_mem
  exact (Finset.sum_le_sum hW_pt).trans ((Finset.sum_add_distrib).trans_le (by linarith))

private lemma exp_nat_le_four_pow (k : ℕ) : exp (k : ℝ) ≤ (4 : ℝ) ^ k := by
  rw [← mul_one (k : ℝ), exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos 1).le exp_one_le_four k

private lemma sparseBlockAbsSum_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S T : Finset (Fin n)) : sparseBlockAbsSum Aᵀ S T = sparseBlockAbsSum A T S := by
  rw [sparseBlockAbsSum_def, sparseBlockAbsSum_def, Finset.sum_product, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma sum_upper_half_geom_le {R : ℕ} {a : ℕ → ℝ} (ha : ∀ r, 0 ≤ a r)
    {F : Finset (ℕ × ℕ)} (hF : ∀ q ∈ F, q.1 ∈ Finset.range R ∧ q.2 ∈ Finset.range R ∧ q.1 ≤ q.2) :
    ∑ q ∈ F, a q.1 * (2 : ℝ)⁻¹ ^ (q.2 - q.1) ≤ 2 * ∑ r ∈ Finset.range R, a r := by
  have hr_le : ∀ r ∈ Finset.range R,
      ∑ s ∈ (Finset.range R).filter (fun s ↦ r ≤ s), a r * (2 : ℝ)⁻¹ ^ (s - r) ≤ 2 * a r :=
    fun r _ ↦ by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_sub_geom_half_le_two R r) (ha r)).trans_eq
        (mul_comm _ _)
  exact (sum_prod_fib_le (fun r s ↦ r ≤ s) hF fun q ↦ mul_nonneg (ha q.1) (by positivity)).trans
    ((Finset.sum_le_sum hr_le).trans_eq (by rw [Finset.mul_sum]))

private lemma heavyRects_mul_nu_sum_le {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ0 : 0 < μ)
    {y x : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {F : Finset (ℕ × ℕ)} (hF_sub : F ⊆ heavyRects n μ y x)
    (hF_le : ∀ q ∈ F, sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2) ≤
    C₀ * (((dyadicShell y q.1).card * (dyadicShell x q.2).card : ℕ) : ℝ) * μ) :
    ∑ q ∈ F, (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 *
    sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2) ≤ 32 * C₀ * sqrt ((n : ℝ) * μ) := by
  let R := Nat.ceil ((n : ℝ) / μ) + 2
  let c : ℕ → ℝ := fun r ↦ (2 : ℝ)⁻¹ ^ (2 * r) * ((dyadicShell y r).card : ℝ)
  let d : ℕ → ℝ := fun s ↦ (2 : ℝ)⁻¹ ^ (2 * s) * ((dyadicShell x s).card : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ q ∈ F, (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 *
      sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2) ≤
      (C₀ * μ) * (((2 : ℝ) ^ q.1 * c q.1) * ((2 : ℝ) ^ q.2 * d q.2)) := fun q hq ↦
    (mul_le_mul_of_nonneg_left (hF_le q hq) (by positivity)).trans_eq (by
      dsimp only [c, d]; rw [Nat.cast_mul]
      calc (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 *
            (C₀ * (((dyadicShell y q.1).card : ℝ) * ((dyadicShell x q.2).card : ℝ)) * μ)
          = (C₀ * μ) * (((2 : ℝ)⁻¹ ^ q.1 * ((dyadicShell y q.1).card : ℝ)) *
              ((2 : ℝ)⁻¹ ^ q.2 * ((dyadicShell x q.2).card : ℝ))) := by ring
        _ = (C₀ * μ) * (((2 : ℝ) ^ q.1 * ((2 : ℝ)⁻¹ ^ (2 * q.1) * ((dyadicShell y q.1).card : ℝ))) *
              ((2 : ℝ) ^ q.2 * ((2 : ℝ)⁻¹ ^ (2 * q.2) * ((dyadicShell x q.2).card : ℝ)))) := by
            rw [← mul_assoc ((2 : ℝ) ^ q.1), mul_comm ((2 : ℝ) ^ q.1), inv_pow_two_mul_pow_two,
              ← mul_assoc ((2 : ℝ) ^ q.2), mul_comm ((2 : ℝ) ^ q.2), inv_pow_two_mul_pow_two])
  have hrect := sum_rect_prod_le (R := R) (a := fun r ↦ (2 : ℝ) ^ r * c r)
    (sqrt_pos.mpr (div_pos hn_pos hμ0)) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun s ↦ (by dsimp only [d]; rw [← mul_assoc, mul_comm ((2 : ℝ) ^ s), inv_pow_two_mul_pow_two] :
      (2 : ℝ) ^ s * d s = (2 : ℝ)⁻¹ ^ s * ((dyadicShell x s).card : ℝ)).trans_le
      (shell_inv_pow_card_le hx s))
    (by
      have hfun : (fun r ↦ (2 : ℝ)⁻¹ ^ r * ((2 : ℝ) ^ r * c r)) = c := by
        ext r; rw [← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ r), pow_two_mul_inv_pow_self, one_mul]
      rw [hfun]; exact sum_dyadicShell_sq_bound hy R)
    fun q hq ↦ by
      rcases Finset.mem_filter.mp (hF_sub hq) with ⟨hqR, _, _, hprod⟩
      rcases Finset.mem_product.mp hqR with ⟨hrR, hsR⟩; exact ⟨hrR, hsR, hprod⟩
  exact (Finset.sum_le_sum hpt).trans ((by rw [Finset.mul_sum] :
    ∑ q ∈ F, (C₀ * μ) * (((2 : ℝ) ^ q.1 * c q.1) * ((2 : ℝ) ^ q.2 * d q.2)) =
      C₀ * μ * ∑ q ∈ F, ((2 : ℝ) ^ q.1 * c q.1) * ((2 : ℝ) ^ q.2 * d q.2)).trans_le
    ((mul_le_mul_of_nonneg_left hrect (by positivity)).trans_eq (by
      rw [show C₀ * μ * (32 * sqrt ((n : ℝ) / μ)) =
        32 * C₀ * (sqrt (μ ^ 2) * sqrt ((n : ℝ) / μ)) by rw [sqrt_sq hμ0.le]; ring,
        ← sqrt_mul (sq_nonneg μ)]
      congr 2; field_simp [hμ0.ne'])))

private lemma heavyRects_upper_sum_le {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ_lb : 2 * log (n : ℝ) / (n : ℝ) ≤ μ)
    {y x : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA_bound : ∀ i j, |A i j| ≤ 1)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ 5 * (n : ℝ) * μ) (hdisc : NoHeavyBlock μ A) :
    ∑ q ∈ (heavyRects n μ y x).filter (fun q ↦ q.1 ≤ q.2 ∧
    exp 2 * (((dyadicShell y q.1).card * (dyadicShell x q.2).card : ℕ) : ℝ) * μ <
    sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2)),
      (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 *
        sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2) ≤
      40496 * sqrt ((n : ℝ) * μ) := by
  classical
  let R := Nat.ceil ((n : ℝ) / μ) + 2; let L := sqrt ((n : ℝ) * μ)
  let c : ℕ → ℝ := fun r ↦ (2 : ℝ)⁻¹ ^ (2 * r) * ((dyadicShell y r).card : ℝ)
  let d : ℕ → ℝ := fun s ↦ (2 : ℝ)⁻¹ ^ (2 * s) * ((dyadicShell x s).card : ℝ)
  let W : ℕ × ℕ → ℝ := fun q ↦
    (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 * sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := sqrt_pos.mpr (mul_pos hn_pos hμ0)
  have hL_sq : L ^ 2 = (n : ℝ) * μ := sq_sqrt (by positivity)
  have hL_ge1 : 1 ≤ L := by
    have hlog2 : 1 / 2 ≤ log 2 := by
      have h1 : (1 : ℝ) ≤ log 4 := by
        simpa [log_exp] using log_le_log (exp_pos 1) exp_one_le_four
      have h4 : log 4 = 2 * log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, log_pow]; norm_num
      linarith
    have hlog_n : log 2 ≤ log (n : ℝ) := log_le_log zero_lt_two (by exact_mod_cast hn)
    have hnμ : 1 ≤ (n : ℝ) * μ := by
      have h2 := ((div_le_iff₀ hn_pos).mp hμ_lb).trans_eq (mul_comm _ _); linarith
    exact sqrt_one.symm.trans_le (sqrt_le_sqrt hnμ)
  have hc_sum : ∑ r ∈ Finset.range R, c r ≤ 4 := sum_dyadicShell_sq_bound hy R
  have hd_sum : ∑ s ∈ Finset.range R, d s ≤ 4 := sum_dyadicShell_sq_bound hx R
  have he_row : ∀ r s, sparseBlockAbsSum A (dyadicShell y r) (dyadicShell x s) ≤
      ((dyadicShell y r).card : ℝ) * (5 * L ^ 2) := fun r s ↦ by
    rw [sparseBlockAbsSum_def, Finset.sum_product, hL_sq]
    exact (Finset.sum_le_sum fun i _ ↦
      (Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg (A i j)).trans (hrow i)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hW_from_S : ∀ q, q.1 ≤ q.2 → W q ≤ 5 * L ^ 2 * c q.1 * (2 : ℝ)⁻¹ ^ (q.2 - q.1) :=
    fun q h12 ↦ (mul_le_mul_of_nonneg_left (he_row q.1 q.2) (by positivity)).trans_eq (by
      dsimp only [c]; rw [← pow_two_mul_inv_pow_sub h12, ← inv_pow_two_mul_pow_two q.1]; ring)
  let F0 := (heavyRects n μ y x).filter fun q ↦ q.1 ≤ q.2 ∧
    exp 2 * (((dyadicShell y q.1).card * (dyadicShell x q.2).card : ℕ) : ℝ) * μ <
      sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2)
  let P1 : ℕ × ℕ → Prop := fun q ↦ L ≤ (2 : ℝ) ^ (q.2 - q.1)
  have hU1 : ∑ q ∈ F0.filter P1, W q ≤ 40 * L := by
    have hr1 : ∀ r ∈ Finset.range R,
        ∑ s ∈ (Finset.range R).filter (fun s ↦ r ≤ s ∧ L ≤ (2 : ℝ) ^ (s - r)),
          5 * L ^ 2 * c r * (2 : ℝ)⁻¹ ^ (s - r) ≤ 10 * L * c r := fun r _ ↦ by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_sub_geom_half_ge_le hL_pos R r)
        (by positivity)).trans_eq (by field_simp [hL_pos.ne']; ring)
    exact (Finset.sum_le_sum fun q hq ↦
      hW_from_S q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1).trans
      ((sum_prod_fib_le (fun r s ↦ r ≤ s ∧ L ≤ (2 : ℝ) ^ (s - r)) (fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨hq0, hP1⟩
          rcases Finset.mem_filter.mp hq0 with ⟨hqH, h12, _⟩
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hqH).1 with ⟨hrR, hsR⟩
          exact ⟨hrR, hsR, h12, hP1⟩) fun _ ↦ by positivity).trans
      ((Finset.sum_le_sum hr1).trans
      (by rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left hc_sum
            (mul_nonneg (by positivity) (sqrt_nonneg _))).trans_eq (by ring))))
  let F1 := F0.filter fun q ↦ ¬P1 q; let P2 : ℕ × ℕ → Prop := fun q ↦
    sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2) ≤ L * ((dyadicShell y q.1).card : ℝ)
  have hU2 : ∑ q ∈ F1.filter P2, W q ≤ 8 * L :=
    (Finset.sum_le_sum fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hq1, hP2⟩
        have h12 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2.1
        exact (mul_le_mul_of_nonneg_left hP2 (by positivity)).trans_eq (by
          dsimp only [c]
          rw [← pow_two_mul_inv_pow_sub h12, ← inv_pow_two_mul_pow_two q.1]; ring)).trans
    ((sum_upper_half_geom_le (a := fun r ↦ L * c r)
        (fun _ ↦ mul_nonneg hL_pos.le (by positivity)) fun q hq ↦ by
          have hq0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
          rcases Finset.mem_filter.mp hq0 with ⟨hqH, h12, _⟩
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hqH).1 with ⟨hrR, hsR⟩
          exact ⟨hrR, hsR, h12⟩).trans
    (by rw [← Finset.mul_sum, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_left hc_sum (by positivity)).trans_eq (by ring)))
  let F2 := F1.filter fun q ↦ ¬P2 q; let P3 : ℕ × ℕ → Prop := fun q ↦
    sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2) ≤
      2048 * (max (dyadicShell y q.1).card (dyadicShell x q.2).card : ℝ)
  have hU3 : ∑ q ∈ F2.filter P3, W q ≤ 32768 * L := by
    have hpt3 : ∀ q ∈ F2.filter P3, W q ≤
        (2048 * c q.1) * (2 : ℝ)⁻¹ ^ (q.2 - q.1) + 2048 * d q.2 * (2 : ℝ) ^ (q.2 - q.1) := by
      intro q hq; rcases Finset.mem_filter.mp hq with ⟨hq2, hP3⟩; dsimp only [P3] at hP3
      have h12 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        hq2).1).1).2.1
      have hmax_le : (max (dyadicShell y q.1).card (dyadicShell x q.2).card : ℝ) ≤
          ((dyadicShell y q.1).card : ℝ) + ((dyadicShell x q.2).card : ℝ) := by
        exact_mod_cast max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      have h2sub : (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ) ^ q.2 = (2 : ℝ) ^ (q.2 - q.1) := by
        rw [mul_comm]; conv_lhs => rw [show q.2 = (q.2 - q.1) + q.1 by omega]
        rw [pow_add, mul_assoc, pow_two_mul_inv_pow_self, mul_one]
      exact (mul_le_mul_of_nonneg_left
        (hP3.trans (mul_le_mul_of_nonneg_left hmax_le (by norm_num))) (by positivity)).trans_eq (by
        dsimp only [c, d]; rw [← pow_two_mul_inv_pow_sub h12, ← h2sub,
          ← inv_pow_two_mul_pow_two q.1, ← inv_pow_two_mul_pow_two q.2]; ring)
    have hF3_mem : ∀ q ∈ F2.filter P3, q.1 ∈ Finset.range R ∧ q.2 ∈ Finset.range R ∧
        q.1 ≤ q.2 ∧ (2 : ℝ) ^ (q.2 - q.1) ≤ L := fun q hq ↦ by
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, _⟩
      rcases Finset.mem_filter.mp hq1 with ⟨hq0, hnotP1⟩
      rcases Finset.mem_filter.mp hq0 with ⟨hqH, h12, _⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hqH).1 with ⟨hrR, hsR⟩
      exact ⟨hrR, hsR, h12, (not_le.mp hnotP1).le⟩
    have hsum3a : ∑ q ∈ F2.filter P3, (2048 * c q.1) * (2 : ℝ)⁻¹ ^ (q.2 - q.1) ≤ 16384 * L := by
      have h1 := sum_upper_half_geom_le (a := fun r ↦ 2048 * c r) (fun _ ↦ by positivity)
        (fun q hq ↦ by rcases hF3_mem q hq with ⟨hrR, hsR, h12, _⟩; exact ⟨hrR, hsR, h12⟩)
      rw [← Finset.mul_sum] at h1; nlinarith [hc_sum, hL_ge1]
    have hsum3b : ∑ q ∈ F2.filter P3, 2048 * d q.2 * (2 : ℝ) ^ (q.2 - q.1) ≤ 16384 * L := by
      have hs3 : ∀ s ∈ Finset.range R,
          ∑ r ∈ (Finset.range R).filter (fun r ↦ r ≤ s ∧ (2 : ℝ) ^ (s - r) ≤ L),
            2048 * d s * (2 : ℝ) ^ (s - r) ≤ 4096 * L * d s := fun s hs ↦ by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left
          (sum_sub_geom_pow_two_le hL_pos R s (Finset.mem_range.mp hs))
          (by positivity)).trans_eq (by ring)
      rw [sum_swap_eq]
      exact (sum_prod_fib_le (fun s r ↦ r ≤ s ∧ (2 : ℝ) ^ (s - r) ≤ L) (fun p hp ↦ by
          rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          rcases hF3_mem q hq with ⟨hrR, hsR, h12, hL⟩
          simpa only [Prod.fst_swap, Prod.snd_swap] using ⟨hsR, hrR, h12, hL⟩)
        fun _ ↦ by positivity).trans
        ((Finset.sum_le_sum hs3).trans
        (by rw [← Finset.mul_sum]
            exact (mul_le_mul_of_nonneg_left hd_sum
              (mul_nonneg (by positivity) (sqrt_nonneg _))).trans_eq (by ring)))
    exact (Finset.sum_le_sum hpt3).trans ((Finset.sum_add_distrib).trans_le (by linarith))
  let F3 := F2.filter fun q ↦ ¬P3 q; let P4 : ℕ × ℕ → Prop := fun q ↦
    sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2) ≤
      exp 3 * (((dyadicShell y q.1).card * (dyadicShell x q.2).card : ℕ) : ℝ) * μ
  have hU4 : ∑ q ∈ F3.filter P4, W q ≤ 2048 * L := by
    have he3_le : exp 3 ≤ 64 :=
      (by simpa using exp_nat_le_four_pow 3 : exp 3 ≤ (4 : ℝ) ^ 3).trans_eq (by norm_num)
    refine (heavyRects_mul_nu_sum_le (C₀ := 64) hn hμ0 hy hx (by norm_num)
      (fun q hq ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1)
      fun q hq ↦ ((Finset.mem_filter.mp hq).2).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right he3_le (Nat.cast_nonneg _)) hμ0.le)).trans_eq (by ring)
  let F4 := F3.filter fun q ↦ ¬P4 q; let P5 : ℕ × ℕ → Prop := fun q ↦
    let m := max (dyadicShell y q.1).card (dyadicShell x q.2).card
    (m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ)) ≤ L ^ 2
  have hU5b : ∑ q ∈ F4.filter P5, W q ≤ 5120 * L := by
    have hlb_fn : ∀ {v : EuclideanSpace ℝ (Fin n)} {r : ℕ},
        r ∈ Finset.range R → 0 < (2 : ℝ)⁻¹ ^ (2 * r) * ((dyadicShell v r).card : ℝ) →
        (2 : ℝ)⁻¹ ^ (2 * (R + 1)) < 4⁻¹ * ((2 : ℝ)⁻¹ ^ (2 * r) * ((dyadicShell v r).card : ℝ)) := by
      intro v r hrR hpos
      have hcard1 : (1 : ℝ) ≤ ((dyadicShell v r).card : ℝ) := by
        have : 0 < (dyadicShell v r).card := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
        exact_mod_cast this
      have hr_lt := Finset.mem_range.mp hrR
      have hpow_lt : (2 : ℝ)⁻¹ ^ (2 * (R + 1)) < (2 : ℝ)⁻¹ ^ (2 * r + 2) := by
        rw [inv_pow, inv_pow]; exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
          (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega))
      exact hpow_lt.trans_le ((by rw [show 2 * r + 2 = 2 + 2 * r by omega, pow_add]; norm_num :
        (2 : ℝ)⁻¹ ^ (2 * r + 2) = 4⁻¹ * ((2 : ℝ)⁻¹ ^ (2 * r) * 1)).trans_le (by gcongr))
    suffices h2560 : ∑ q ∈ F4.filter P5, W q ≤ 2560 * L by linarith
    refine dyadic_level_sum_le (W := W) hL_pos (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      hc_sum hd_sum (fun r hrR hc ↦ hlb_fn hrR hc) (fun s hsR hd ↦ hlb_fn hsR hd)
      (fun _ ↦ mul_nonneg (by positivity)
        (by rw [sparseBlockAbsSum_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      fun q hq ↦ ?_
    rcases Finset.mem_filter.mp hq with ⟨hq4, hP5⟩
    rcases Finset.mem_filter.mp hq4 with ⟨hq3, hnotP4⟩
    have hq0 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq3).1).1).1
    rcases Finset.mem_filter.mp hq0 with ⟨hqH, _, he2⟩
    rcases Finset.mem_filter.mp hqH with ⟨hqR, hS, hT, _⟩
    rcases Finset.mem_product.mp hqR with ⟨hrR, hsR⟩
    set S := dyadicShell y q.1; set T := dyadicShell x q.2
    set e := sparseBlockAbsSum A S T; set ν := ((S.card * T.card : ℕ) : ℝ) * μ
    have hcr : 0 < c q.1 := mul_pos (by positivity) (Nat.cast_pos.mpr (Finset.card_pos.mpr hS))
    have hds : 0 < d q.2 := mul_pos (by positivity) (Nat.cast_pos.mpr (Finset.card_pos.mpr hT))
    have hW1 : W q ≤ 64 * L ^ 2 * (2 : ℝ)⁻¹ ^ (q.1 + q.2) := by
      have hexp3_lt : exp 3 * ν < e :=
        not_le.mp (by simpa only [P4, e, ν, S, T, mul_assoc] using hnotP4)
      have hν_pos : 0 < ν := mul_pos (Nat.cast_pos.mpr (Nat.mul_pos
        (Finset.card_pos.mpr hS) (Finset.card_pos.mpr hT))) hμ0
      have hdiv : exp 2 ≤ e / (exp 1 * ν) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [show exp 2 * (exp 1 * ν) = exp 3 * ν by
          rw [show exp 3 = exp (2 + 1) by norm_num, exp_add]; ring]
      have hlog2 : 2 ≤ log (e / (exp 1 * ν)) := by
        simpa [log_exp] using log_le_log (exp_pos 2) hdiv
      have hnot_imp : e * log (e / (exp 1 * ν)) ≤ 128 * sparseHeavyThreshold n μ S T := by
        have h1 := not_and.mp ((noHeavyBlock_iff μ A).mp hdisc S T hS hT)
          (by simpa only [e, S, T, mul_assoc] using he2)
        simpa only [e, ν, S, T] using not_lt.mp h1
      have hT_eq : sparseHeavyThreshold n μ S T = L ^ 2 := by
        rw [sparseHeavyThreshold_def, ← hL_sq]; exact max_eq_right hP5
      have he_le : e ≤ 64 * L ^ 2 := by
        have he_nn : 0 ≤ e := by
          dsimp only [e]; rw [sparseBlockAbsSum_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have h1 : e * 2 ≤ (64 * L ^ 2) * 2 :=
          (mul_le_mul_of_nonneg_left hlog2 he_nn).trans (hnot_imp.trans (by rw [hT_eq]; linarith))
        exact le_of_mul_le_mul_right h1 zero_lt_two
      exact (by dsimp only [W]; rw [pow_add] : W q = (2 : ℝ)⁻¹ ^ (q.1 + q.2) * e).trans_le
        ((mul_le_mul_of_nonneg_left he_le (pow_nonneg (by norm_num) _)).trans_eq (mul_comm _ _))
    have hW2 : W q ≤ (2 : ℝ) ^ (q.1 + q.2) * c q.1 * d q.2 := by
      have he_card : e ≤ (S.card : ℝ) * (T.card : ℝ) := by
        dsimp only [e]; rw [sparseBlockAbsSum_def]
        exact (Finset.sum_le_sum fun p _ ↦ hA_bound p.1 p.2).trans_eq
          (by rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, mul_one])
      exact (by dsimp only [W]; rw [pow_add] : W q = (2 : ℝ)⁻¹ ^ (q.1 + q.2) * e).trans_le
        ((mul_le_mul_of_nonneg_left he_card (by positivity)).trans_eq (by
          dsimp only [c, d, S, T]; rw [pow_add (2 : ℝ) q.1 q.2, pow_add (2 : ℝ)⁻¹ q.1 q.2]
          calc (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 *
                (((dyadicShell y q.1).card : ℝ) * ((dyadicShell x q.2).card : ℝ))
              = ((2 : ℝ) ^ q.1 * ((2 : ℝ)⁻¹ ^ (2 * q.1) * ((dyadicShell y q.1).card : ℝ))) *
                  ((2 : ℝ) ^ q.2 * ((2 : ℝ)⁻¹ ^ (2 * q.2) * ((dyadicShell x q.2).card : ℝ))) := by
                rw [← mul_assoc ((2 : ℝ) ^ q.1), mul_comm ((2 : ℝ) ^ q.1),
                  inv_pow_two_mul_pow_two, ← mul_assoc ((2 : ℝ) ^ q.2),
                  mul_comm ((2 : ℝ) ^ q.2), inv_pow_two_mul_pow_two]; ring
            _ = (2 : ℝ) ^ q.1 * (2 : ℝ) ^ q.2 *
                  ((2 : ℝ)⁻¹ ^ (2 * q.1) * ((dyadicShell y q.1).card : ℝ)) *
                  ((2 : ℝ)⁻¹ ^ (2 * q.2) * ((dyadicShell x q.2).card : ℝ)) := by ring))
    exact ⟨hrR, hsR, hcr, hds, hW1, hW2⟩
  have hU5c : ∑ q ∈ F4.filter (fun q ↦ ¬P5 q), W q ≤ 512 * L := by
    have hsub5 : F4.filter (fun q ↦ ¬P5 q) ⊆ (heavyRects n μ y x).filter fun q ↦
        let S := dyadicShell y q.1; let T := dyadicShell x q.2
        let ν := ((S.card * T.card : ℕ) : ℝ) * μ; let m := max S.card T.card
        2048 * (m : ℝ) < sparseBlockAbsSum A S T ∧ exp 3 * ν < sparseBlockAbsSum A S T ∧
          L ^ 2 < (m : ℝ) * log (exp 1 * (n : ℝ) / (m : ℝ)) := by
      intro q hq; rcases Finset.mem_filter.mp hq with ⟨hq4, hnotP5⟩
      rcases Finset.mem_filter.mp hq4 with ⟨hq3, hnotP4⟩
      rcases Finset.mem_filter.mp hq3 with ⟨hq2, hnotP3⟩
      have hq0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).1
      dsimp only [P3, P4, P5] at hnotP3 hnotP4 hnotP5
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq0).1,
        by simpa only [Nat.cast_max] using not_le.mp hnotP3,
        by simpa only [mul_assoc] using not_le.mp hnotP4, not_le.mp hnotP5⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub5 fun _ _ _ ↦ mul_nonneg (by positivity)
      (by rw [sparseBlockAbsSum_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
      (heavy_small_min_sum_le hn hμ0 hy hx hdisc)
  rw [← Finset.sum_filter_add_sum_filter_not F0 P1 W,
    ← Finset.sum_filter_add_sum_filter_not F1 P2 W,
    ← Finset.sum_filter_add_sum_filter_not F2 P3 W,
    ← Finset.sum_filter_add_sum_filter_not F3 P4 W,
    ← Finset.sum_filter_add_sum_filter_not F4 P5 W]
  exact (add_le_add hU1 (add_le_add hU2 (add_le_add hU3 (add_le_add hU4
    (add_le_add hU5b hU5c))))).trans_eq (by ring)

private lemma heavyRects_sum_le {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ_lb : 2 * log (n : ℝ) / (n : ℝ) ≤ μ)
    {y x : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA_bound : ∀ i j, |A i j| ≤ 1)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ 5 * (n : ℝ) * μ)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, |A i j| ≤ 5 * (n : ℝ) * μ) (hdisc : NoHeavyBlock μ A) :
    ∑ q ∈ heavyRects n μ y x, (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 *
    sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2) ≤ 81504 * sqrt ((n : ℝ) * μ) := by
  classical
  let L := sqrt ((n : ℝ) * μ); let W : ℕ × ℕ → ℝ := fun q ↦
    (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2 * sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2)
  let P_typ : ℕ × ℕ → Prop := fun q ↦
    sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2) ≤
      exp 2 * (((dyadicShell y q.1).card * (dyadicShell x q.2).card : ℕ) : ℝ) * μ
  have htyp : ∑ q ∈ (heavyRects n μ y x).filter P_typ, W q ≤ 512 * L := by
    have he2_le : exp 2 ≤ 16 :=
      (by simpa using exp_nat_le_four_pow 2 : exp 2 ≤ (4 : ℝ) ^ 2).trans_eq (by norm_num)
    refine (heavyRects_mul_nu_sum_le (C₀ := 16) hn hμ0 hy hx (by norm_num)
      (Finset.filter_subset _ _) fun q hq ↦
        ((Finset.mem_filter.mp hq).2).trans (by gcongr)).trans_eq (by ring)
  let F_ex := (heavyRects n μ y x).filter fun q ↦ ¬P_typ q
  have hup := heavyRects_upper_sum_le hn hμ0 hμ_lb hy hx hA_bound hrow hdisc
  have hlo : ∑ q ∈ F_ex.filter (fun q ↦ ¬(q.1 ≤ q.2)), W q ≤ 40496 * L := by
    let F_sw := (F_ex.filter (fun q ↦ ¬(q.1 ≤ q.2))).image Prod.swap
    have hsub_sw : F_sw ⊆ (heavyRects n μ x y).filter fun q ↦ q.1 ≤ q.2 ∧
        exp 2 * (((dyadicShell x q.1).card * (dyadicShell y q.2).card : ℕ) : ℝ) * μ <
          sparseBlockAbsSum Aᵀ (dyadicShell x q.1) (dyadicShell y q.2) := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hqEx, hnot12⟩
      rcases Finset.mem_filter.mp hqEx with ⟨hqH, hnotTyp⟩
      rcases Finset.mem_filter.mp hqH with ⟨hqR, hS, hT, hprod⟩
      rcases Finset.mem_product.mp hqR with ⟨hrR, hsR⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsR, hrR⟩,
        hT, hS, by simp only [Prod.fst_swap, Prod.snd_swap]; exact hprod.trans_eq' (mul_comm _ _)⟩,
        by simp only [Prod.fst_swap, Prod.snd_swap]; omega, ?_⟩
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [sparseBlockAbsSum_transpose, Nat.mul_comm (dyadicShell x q.2).card]
      exact not_le.mp hnotTyp
    have hdisc_T : NoHeavyBlock μ Aᵀ := (noHeavyBlock_iff μ Aᵀ).mpr fun S T hS hT hbad ↦ by
      rw [sparseBlockAbsSum_transpose, show sparseHeavyThreshold n μ S T =
          sparseHeavyThreshold n μ T S by
        rw [sparseHeavyThreshold_def, sparseHeavyThreshold_def, max_comm S.card T.card],
        Nat.mul_comm S.card T.card] at hbad
      exact (noHeavyBlock_iff μ A).mp hdisc T S hT hS hbad
    rw [sum_swap_eq]
    have hsw_eq : ∑ p ∈ F_sw, W p.swap = ∑ p ∈ F_sw, (2 : ℝ)⁻¹ ^ p.1 * (2 : ℝ)⁻¹ ^ p.2 *
        sparseBlockAbsSum Aᵀ (dyadicShell x p.1) (dyadicShell y p.2) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [W]; simp only [Prod.fst_swap, Prod.snd_swap]
      rw [sparseBlockAbsSum_transpose]; ring
    rw [hsw_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_sw fun _ _ _ ↦ mul_nonneg (by positivity)
      (by rw [sparseBlockAbsSum_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
      (heavyRects_upper_sum_le hn hμ0 hμ_lb hx hy (A := Aᵀ)
        (fun i j ↦ hA_bound j i) hcol hdisc_T)
  have hup_eq : F_ex.filter (fun q ↦ q.1 ≤ q.2) =
      (heavyRects n μ y x).filter fun q ↦ q.1 ≤ q.2 ∧
        exp 2 * (((dyadicShell y q.1).card * (dyadicShell x q.2).card : ℕ) : ℝ) * μ <
          sparseBlockAbsSum A (dyadicShell y q.1) (dyadicShell x q.2) := by
    ext q; simp only [F_ex, P_typ, Finset.mem_filter, not_le]; tauto
  rw [← Finset.sum_filter_add_sum_filter_not (heavyRects n μ y x) P_typ W,
    ← Finset.sum_filter_add_sum_filter_not F_ex (fun q ↦ q.1 ≤ q.2) W, hup_eq]
  exact (add_le_add htyp (add_le_add hup hlo)).trans_eq (by ring)

/-- **Operator-norm upper tail for sparse centered independent random matrices**: there exist
universal constants $C, c > 0$ such that for every $n \ge 2$, every sparsity parameter $\mu \in
(0, 1]$ with $\mu \ge 2 \log n / n$, and every $n \times n$ random matrix $M$ with mutually
independent entries satisfying $|M_{i, j}| \le 1$ almost surely, $\mathbb{E}[M_{i, j}] = 0$,
$\mathbb{E}[|M_{i, j}|] \le \mu$, and $\mathbb{E}[M_{i, j}^2] \le \mu$,
$$\mathbb{P}\bigl(C \sqrt{n \mu} \le \|M\|\bigr) \le \exp(-c n \mu).$$ -/
theorem exists_const_measureReal_l2_opNorm_ge_le :
    ∃ C > 0, ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ}, 2 ≤ n →
    ∀ {μ : ℝ}, 0 < μ → μ ≤ 1 → 2 * log (n : ℝ) / (n : ℝ) ≤ μ →
    ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, (∀ i j, Measurable fun ω ↦ M ω i j) →
    iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ M ω p.1 p.2) P →
    (∀ i j, ∀ᵐ ω ∂P, |M ω i j| ≤ 1) → (∀ i j, ∫ ω, M ω i j ∂P = 0) →
    (∀ i j, ∫ ω, |M ω i j| ∂P ≤ μ) → (∀ i j, ∫ ω, (M ω i j) ^ 2 ∂P ≤ μ) →
    P.real {ω | C * sqrt ((n : ℝ) * μ) ≤ ‖M ω‖} ≤ exp (-c * (n : ℝ) * μ) := by
  refine ⟨163041, by norm_num, 1 / 8, by norm_num,
    fun {Ω} _ {P} _ {n} hn {μ} hμ0 hμ1 hμ_lb {M} hM_meas hM_indep hM_bound hM_mean
      hM_abs hM_sq ↦ ?_⟩
  obtain ⟨N, hN_card, hN_ball, hN_cov⟩ := exists_sparse_quarter_net_closedBall n
  let L := sqrt ((n : ℝ) * μ); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := sqrt_pos.mpr (mul_pos hn_pos hμ0)
  let B₁ : Set Ω := {ω | ∃ y ∈ N, ∃ x ∈ N, 16 * L <
    |∑ p ∈ sparseLightPairs μ y x, (y.ofLp p.1 * x.ofLp p.2) * M ω p.1 p.2|}
  let B₂ : Set Ω := {ω | (∃ i : Fin n, 5 * (n : ℝ) * μ < ∑ j : Fin n, |M ω i j|) ∨
    (∃ j : Fin n, 5 * (n : ℝ) * μ < ∑ i : Fin n, |M ω i j|)}
  let B₃ : Set Ω := {ω | ¬NoHeavyBlock μ (M ω)}; let B₄ : Set Ω := {ω | ¬∀ i j, |M ω i j| ≤ 1}
  have hB₄_zero : P.real B₄ = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hM_bound i j)
  have hsub : {ω | (163041 : ℝ) * L ≤ ‖M ω‖} ⊆ B₁ ∪ B₂ ∪ B₃ ∪ B₄ := by
    intro ω hω; by_contra hnot; simp only [mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩
    have hbound : ∀ i j, |M ω i j| ≤ 1 := by by_contra hnb; exact hn4 hnb
    have hrow : ∀ i : Fin n, ∑ j : Fin n, |M ω i j| ≤ 5 * (n : ℝ) * μ := fun i ↦ by
      by_contra hgt; push Not at hgt; exact hn2 (Or.inl ⟨i, hgt⟩)
    have hcol : ∀ j : Fin n, ∑ i : Fin n, |M ω i j| ≤ 5 * (n : ℝ) * μ := fun j ↦ by
      by_contra hgt; push Not at hgt; exact hn2 (Or.inr ⟨j, hgt⟩)
    have hdisc : NoHeavyBlock μ (M ω) := by by_contra hnd; exact hn3 hnd
    have hnet : ∀ y ∈ N, ∀ x ∈ N, |⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) (M ω) x⟫| ≤ 81520 * L := by
      intro y hy x hx
      have hlight : |∑ p ∈ sparseLightPairs μ y x,
          (y.ofLp p.1 * x.ofLp p.2) * M ω p.1 p.2| ≤ 16 * L := by
        by_contra hgt; push Not at hgt; exact hn1 ⟨y, hy, x, hx, hgt⟩
      have hheavy := heavyRects_sum_le hn hμ0 hμ_lb (hN_ball y hy) (hN_ball x hx)
        hbound hrow hcol hdisc
      have htot := abs_inner_toEuclideanCLM_le_light_plus_heavy (by omega) hμ0 hμ1 (M ω)
        (hN_ball y hy) (hN_ball x hx)
      linarith
    have hnorm := l2_opNorm_le_two_mul_sup_net (M ω) hN_ball hN_cov (by positivity) hnet
    have hmem : (163041 : ℝ) * L ≤ ‖M ω‖ := hω; linarith
  have h1 := measureReal_sparse_net_light_pairs_le (by omega) hμ0 hμ1 hM_meas hM_indep hM_bound
    hM_mean hM_sq hN_card hN_ball
  have h2 := measureReal_sparse_row_col_l1_le hn hμ_lb hM_meas hM_indep hM_bound hM_abs
  have h3 := measureReal_sparse_heavy_block_le hn hμ0 hμ_lb hM_meas hM_indep hM_bound hM_abs
  have h3exp : 3 * exp (-(n : ℝ) * μ) ≤ exp (-(1 / 8 : ℝ) * (n : ℝ) * μ) := by
    have hnμ_ge : 2 * log 2 ≤ (n : ℝ) * μ := by
      have hlog_n : log 2 ≤ log (n : ℝ) := log_le_log zero_lt_two (by exact_mod_cast hn)
      have h2 := ((div_le_iff₀ hn_pos).mp hμ_lb).trans_eq (mul_comm _ _); linarith
    have hpref4 : (3 * exp (-(7 / 8 : ℝ) * ((n : ℝ) * μ))) ^ 4 ≤ 1 ^ 4 := by
      have hexp_le : exp (-(7 / 2 : ℝ) * ((n : ℝ) * μ)) ≤ exp (-7 * log 2) :=
        exp_le_exp.mpr (by linarith)
      have hexp_log2 : exp (-7 * log 2) = (128 : ℝ)⁻¹ := by
        rw [show (-7 : ℝ) * log 2 = -((7 : ℕ) * log 2) by push_cast; ring,
          exp_neg, exp_nat_mul, exp_log zero_lt_two]; norm_num
      calc (3 * exp (-(7 / 8 : ℝ) * ((n : ℝ) * μ))) ^ 4
          = 81 * exp (-(7 / 2 : ℝ) * ((n : ℝ) * μ)) := by
            rw [mul_pow, ← exp_nat_mul]; congr 1
            · norm_num
            · congr 1; push_cast; ring
        _ ≤ 81 * (128 : ℝ)⁻¹ := by rw [← hexp_log2]; gcongr
        _ ≤ 1 ^ 4 := by norm_num
    have hpref : 3 * exp (-(7 / 8 : ℝ) * ((n : ℝ) * μ)) ≤ 1 :=
      (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by norm_num : 4 ≠ 0)).mp hpref4
    calc 3 * exp (-(n : ℝ) * μ)
        = (3 * exp (-(7 / 8 : ℝ) * ((n : ℝ) * μ))) * exp (-(1 / 8 : ℝ) * (n : ℝ) * μ) := by
          rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ 1 * exp (-(1 / 8 : ℝ) * (n : ℝ) * μ) := mul_le_mul_of_nonneg_right hpref (exp_pos _).le
      _ = exp (-(1 / 8 : ℝ) * (n : ℝ) * μ) := one_mul _
  calc P.real {ω | (163041 : ℝ) * L ≤ ‖M ω‖}
      ≤ P.real (B₁ ∪ B₂ ∪ B₃) + P.real B₄ :=
        (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    _ ≤ P.real B₁ + P.real B₂ + P.real B₃ + P.real B₄ := by
        gcongr; exact (measureReal_union_le (B₁ ∪ B₂) B₃).trans
          (add_le_add_left (measureReal_union_le B₁ B₂) (P.real B₃))
    _ ≤ exp (-(1 / 8 : ℝ) * (n : ℝ) * μ) := by linarith

/-- **Operator-norm upper tail for independent `μ`-lazy random matrices**: specialization of
`ProbabilityTheory.exists_const_measureReal_l2_opNorm_ge_le` to `IsLazyMatrix M P μ`. -/
theorem IsLazyMatrix.exists_const_measureReal_l2_opNorm_ge_le :
    ∃ C > 0, ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ}, 2 ≤ n → ∀ {μ : ℝ}, 0 < μ → 2 * log (n : ℝ) / (n : ℝ) ≤ μ →
    ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsLazyMatrix M P μ →
    P.real {ω | C * sqrt ((n : ℝ) * μ) ≤ ‖M ω‖} ≤ exp (-c * (n : ℝ) * μ) := by
  obtain ⟨C, hC, c, hc, hmain⟩ := _root_.ProbabilityTheory.exists_const_measureReal_l2_opNorm_ge_le
  refine ⟨C, hC, c, hc, fun {Ω} _ {P} {n} hn {μ} hμ0 hμ_lb {M} hM ↦ ?_⟩
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  refine hmain hn hμ0 hM.le_one hμ_lb hM.measurable_entry hM.iIndepFun
    (fun i j ↦ (hM.entry_isLazyRV i j).abs_le_one_ae)
    (fun i j ↦ (hM.entry_isLazyRV i j).integral_eq_zero)
    (fun i j ↦ ?_) (fun i j ↦ (hM.entry_isLazyRV i j).integral_sq_eq.le)
  have hae_sq : (fun ω ↦ |M ω i j|) =ᵐ[P] fun ω ↦ M ω i j ^ 2 := by
    filter_upwards [(hM.entry_isLazyRV i j).ae_mem] with ω hω
    rcases hω with hval | hval | hval <;> (rw [hval]; norm_num)
  rw [integral_congr_ae hae_sq]; exact (hM.entry_isLazyRV i j).integral_sq_eq.le

/-- **Positive `[Nontrivial]` witness on `Fin 2 × Fin 2`** confirming that
`ProbabilityTheory.IsLazyMatrix.exists_const_measureReal_l2_opNorm_ge_le` is inhabited on
nontrivial matrices in the sparse regime `μ = 1`. -/
theorem exists_nontrivial_l2_opNorm_tail_witness : ∃ (C c : ℝ) (P : Measure (Fin 2 × Fin 2 → ℝ))
    (M : (Fin 2 × Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ), 0 < C ∧ 0 < c ∧
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧ IsLazyMatrix M P 1 ∧
    P.real {ω | C * sqrt ((2 : ℕ) * (1 : ℝ)) ≤ ‖M ω‖} ≤ exp (-c * (2 : ℕ) * (1 : ℝ)) := by
  obtain ⟨C, hC, c, hc, htail⟩ := IsLazyMatrix.exists_const_measureReal_l2_opNorm_ge_le
  let P : Measure (Fin 2 × Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 × Fin 2 ↦ lazyMeasure 1
  let M : (Fin 2 × Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ Matrix.of fun i j ↦ ω (i, j)
  have hM : IsLazyMatrix M P 1 := isLazyMatrix_pi 2 2 zero_le_one le_rfl
  have hμ_lb : 2 * log ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ≤ (1 : ℝ) := by
    have hlog2 : log 2 ≤ 1 := (log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    norm_num at hlog2 ⊢; linarith
  exact ⟨C, c, P, M, hC, hc, inferInstance, hM, htail le_rfl zero_lt_one hμ_lb hM⟩

/-- **Negative witness on `Fin 2 × Fin 2`**: the deterministic all-ones matrix fails
`IsLazyMatrix` at `μ = 1` (its entries are non-centered with `∫ ω, M ω 0 0 ∂P = 1 ≠ 0`). -/
theorem not_isLazyMatrix_allOnes_fin_two :
    ¬ IsLazyMatrix (fun _ : Fin 2 × Fin 2 → ℝ ↦ (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)))
    (Measure.pi fun _ : Fin 2 × Fin 2 ↦ lazyMeasure 1) 1 := by
  intro h; have hm := (h.entry_isLazyRV 0 0).integral_eq_zero; simp at hm

end OperatorNormTail

end ProbabilityTheory
