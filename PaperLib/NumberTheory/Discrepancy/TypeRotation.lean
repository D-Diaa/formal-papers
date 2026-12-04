module

public import PaperLib.NumberTheory.DiophantineApproximation.IrrationalityType
public import PaperLib.NumberTheory.Discrepancy.Sequence

import PaperLib.NumberTheory.Analytic.ErdosTuran
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.DiophantineApproximation.IrrationalityWindow
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Discrepancy of Affine Kronecker Rotations for Irrationals of Finite Type

This module establishes the Kuipers–Niederreiter discrepancy theorem for one-dimensional affine
Kronecker sequences $m \mapsto (\{m \alpha + \beta\})$ when $\alpha \in \mathbb{R}$ is an
irrational of finite type $t \ge 1$, uniformly in the shift $\beta \in \mathbb{R}$:

- a pigeonhole reciprocal-distance bound
  $\sum_{k=1}^{n} \|k\alpha\|_{\mathbb{Z}}^{-1} \le 2 (1 + \log \max(n, 1)) / \eta$ under a
  uniform spacing lower bound $\eta > 0$;
- an Abel-summation weighted bound
  $\sum_{k=1}^{K} (k \|k\alpha\|_{\mathbb{Z}})^{-1} \le C K^{t - 1 + \delta} (1 + \log K)^2$
  for every $\delta > 0$;
- the uniform extreme-discrepancy estimates $D_M(\{j\alpha + \beta\}) \le C M^{-1/t + \varepsilon}$
  for all $M \ge 1$ and $D_M(\{j\alpha + \beta\}) \le M^{-1/t + \varepsilon}$ for all
  $M \ge M_0$ (uniformly in $\beta \in \mathbb{R}$), via the one-dimensional Erdős–Turán
  inequality;
- the concrete example $\alpha = \sqrt{2}$.

## Main declarations

- `NumberTheory.Discrepancy.sum_fin_inv_distInt_le_of_sep`: pigeonhole reciprocal nearest-integer
  distance sum bound for an arbitrary finite family of real numbers under spacing $\eta > 0$.
- `NumberTheory.Discrepancy.sum_Icc_inv_distInt_mul_le_of_sep`: pigeonhole reciprocal
  nearest-integer distance sum bound under spacing $\eta > 0$.
- `NumberTheory.Discrepancy.sum_Icc_inv_distInt_mul_le`: pigeonhole reciprocal nearest-integer
  distance sum bound for multiples $k\alpha$ ($1 \le k \le n$) under spacing $\eta > 0$.
- `NumberTheory.Discrepancy.sum_Icc_inv_mul_inv_distInt_le_of_isIrrationalOfType`: weighted
  reciprocal nearest-integer distance sum bound for irrationals of finite type $t \ge 1$.
- `NumberTheory.Discrepancy.exists_seqExtremeDiscrepancy_affine_le_of_isIrrationalOfType`:
  uniform $O_{\alpha, t, \varepsilon}(M^{-1/t + \varepsilon})$ extreme discrepancy bound for
  affine Kronecker rotations $j \mapsto (\{j\alpha + \beta\})$.
- `NumberTheory.Discrepancy.exists_seqExtremeDiscrepancy_affine_le_rpow_of_isIrrationalOfType`:
  eventually unit-constant $M^{-1/t + \varepsilon}$ extreme discrepancy bound uniformly in $\beta$.
- `NumberTheory.Discrepancy.exists_seqExtremeDiscrepancy_affine_sqrt_two`: uniform extreme
  discrepancy bound at $\alpha = \sqrt{2}$.
-/

public section

open MeasureTheory

namespace NumberTheory.Discrepancy

/-! ### 1. Pigeonhole Reciprocal Nearest-Integer Distance Bound -/

private lemma sum_range_two_mul_div_two (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range (2 * n), f (m / 2) = 2 * ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ,
      show (2 * n + 1) / 2 = n by omega, show (2 * n) / 2 = n by omega]
    ring

private lemma sum_Icc_inv_le_one_add_log (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  have heq : ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ = (harmonic n : ℝ) := by
    simp [harmonic_eq_sum_Icc]
  rw [heq]
  exact harmonic_le_one_add_log n

/-- Pigeonhole reciprocal nearest-integer distance sum bound: if $\|k\alpha\|_{\mathbb{Z}} \ge \eta$
for all $1 \le k \le n$ and $\|(k_1 - k_2)\alpha\|_{\mathbb{Z}} \ge \eta$ for all distinct
$k_1, k_2 \in \{1, \dots, n\}$, then
$\sum_{k=1}^{n} \|k\alpha\|_{\mathbb{Z}}^{-1} \le 2 (1 + \log \max(n, 1)) / \eta$. -/
theorem sum_Icc_inv_distInt_mul_le_of_sep {α η : ℝ} (hη : 0 < η) (n : ℕ)
    (hself : ∀ k ∈ Finset.Icc 1 n, η ≤ Real.distInt ((k : ℝ) * α))
    (hdiff : ∀ k₁ ∈ Finset.Icc 1 n, ∀ k₂ ∈ Finset.Icc 1 n, k₁ ≠ k₂ →
      η ≤ Real.distInt (((k₁ : ℝ) - (k₂ : ℝ)) * α)) :
    ∑ k ∈ Finset.Icc 1 n, (Real.distInt ((k : ℝ) * α))⁻¹ ≤
      2 * (1 + Real.log (max n 1)) / η := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, Nat.cast_zero,
      max_eq_right zero_le_one, Real.log_one, add_zero, mul_one]
    positivity
  have hmax : max (n : ℝ) 1 = (n : ℝ) := max_eq_left (by exact_mod_cast hn_pos)
  rw [hmax]
  let d : ℕ → ℝ := fun k ↦ Real.distInt ((k : ℝ) * α)
  let u : ℕ → ℝ := fun k ↦ Int.fract ((k : ℝ) * α + 1 / 2) - 1 / 2
  have hd_eq : ∀ k : ℕ, d k = |u k| := fun k ↦
    Real.distInt_eq_abs_fract_add_half_sub_half ((k : ℝ) * α)
  have hu_diff : ∀ k₁ k₂ : ℕ,
      Real.distInt (((k₁ : ℝ) - (k₂ : ℝ)) * α) = Real.distInt (u k₁ - u k₂) := by
    intro k₁ k₂
    let m₁ : ℤ := ⌊(k₁ : ℝ) * α + 1 / 2⌋
    let m₂ : ℤ := ⌊(k₂ : ℝ) * α + 1 / 2⌋
    have hu₁ : u k₁ = (k₁ : ℝ) * α - (m₁ : ℝ) := by
      dsimp [u, m₁]; linarith [Int.fract_add_floor ((k₁ : ℝ) * α + 1 / 2)]
    have hu₂ : u k₂ = (k₂ : ℝ) * α - (m₂ : ℝ) := by
      dsimp [u, m₂]; linarith [Int.fract_add_floor ((k₂ : ℝ) * α + 1 / 2)]
    rw [hu₁, hu₂, show ((k₁ : ℝ) * α - (m₁ : ℝ)) - ((k₂ : ℝ) * α - (m₂ : ℝ)) =
      ((k₁ : ℝ) - (k₂ : ℝ)) * α - ((m₁ - m₂ : ℤ) : ℝ) by push_cast; ring,
      Real.distInt_sub_intCast]
  let g : Fin n → ℝ := fun i ↦ d (i.val + 1)
  let σ : Equiv.Perm (Fin n) := Tuple.sort g
  have hmono : Monotone (g ∘ σ) := Tuple.monotone_sort g
  have hlow : ∀ m : Fin n, ((m.val / 2 + 1 : ℕ) : ℝ) * η ≤ g (σ m) := by
    intro m
    by_contra! hlt
    let r : ℕ := m.val / 2
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i ≤ m
    let B : Finset (ℕ × Bool) := (Finset.Icc 1 r) ×ˢ (Finset.univ : Finset Bool)
    let φ : Fin n → ℕ × Bool := fun i ↦ (⌊g (σ i) / η⌋₊, decide (0 ≤ u ((σ i).val + 1)))
    have hmap : ∀ i ∈ A, φ i ∈ B := by
      intro i hi
      have him : i ≤ m := (Finset.mem_filter.mp hi).2
      have hmem_k : (σ i).val + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hge : η ≤ g (σ i) := hself _ hmem_k
      have hdiv_ge : 1 ≤ g (σ i) / η := (one_le_div hη).mpr hge
      have hdiv_lt : g (σ i) / η < ((r + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hη]
        exact (hmono him).trans_lt hlt
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.floor_pos.mpr hdiv_ge, ?_⟩,
        Finset.mem_univ _⟩
      have hfl_lt : ⌊g (σ i) / η⌋₊ < r + 1 :=
        (Nat.floor_lt (div_nonneg (hη.le.trans hge) hη.le)).mpr hdiv_lt
      dsimp only [φ]
      omega
    have hinj : Set.InjOn φ (A : Set (Fin n)) := by
      intro i₁ _ i₂ _ hφ
      by_contra hne
      have hσ_ne : σ i₁ ≠ σ i₂ := fun h ↦ hne (σ.injective h)
      let k₁ : ℕ := (σ i₁).val + 1
      let k₂ : ℕ := (σ i₂).val + 1
      have hk₁_mem : k₁ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hk₂_mem : k₂ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hk_ne : k₁ ≠ k₂ := fun h ↦ hσ_ne (Fin.ext (by omega))
      have hb_eq : ⌊g (σ i₁) / η⌋₊ = ⌊g (σ i₂) / η⌋₊ := congrArg Prod.fst hφ
      have hs_eq : decide (0 ≤ u k₁) = decide (0 ≤ u k₂) := congrArg Prod.snd hφ
      let b : ℕ := ⌊g (σ i₁) / η⌋₊
      have hb₁_lo : (b : ℝ) * η ≤ |u k₁| := by
        have hfl := Nat.floor_le (div_nonneg (Real.distInt_nonneg _) hη.le) (a := g (σ i₁) / η)
        have h1 := (le_div_iff₀ hη).mp hfl
        simpa [b, g, hd_eq, k₁] using h1
      have hb₁_hi : |u k₁| < ((b : ℝ) + 1) * η := by
        have hfl := Nat.lt_floor_add_one (g (σ i₁) / η)
        have h1 := (div_lt_iff₀ hη).mp hfl
        simpa [b, g, hd_eq, k₁] using h1
      have hb₂_lo : (b : ℝ) * η ≤ |u k₂| := by
        have hfl := Nat.floor_le (div_nonneg (Real.distInt_nonneg _) hη.le) (a := g (σ i₂) / η)
        have h1 := (le_div_iff₀ hη).mp hfl
        simpa [b, hb_eq, g, hd_eq, k₂] using h1
      have hb₂_hi : |u k₂| < ((b : ℝ) + 1) * η := by
        have hfl := Nat.lt_floor_add_one (g (σ i₂) / η)
        have h1 := (div_lt_iff₀ hη).mp hfl
        simpa [b, hb_eq, g, hd_eq, k₂] using h1
      have habs_lt : |u k₁ - u k₂| < η := by
        by_cases hu₁ : 0 ≤ u k₁
        · have hu₂ : 0 ≤ u k₂ := by simpa [hu₁] using hs_eq.symm
          rw [abs_of_nonneg hu₁] at hb₁_lo hb₁_hi
          rw [abs_of_nonneg hu₂] at hb₂_lo hb₂_hi
          rw [abs_lt]
          exact ⟨by linarith, by linarith⟩
        · have hu₂ : ¬ 0 ≤ u k₂ := by simpa [hu₁] using hs_eq.symm
          push Not at hu₁ hu₂
          rw [abs_of_neg hu₁] at hb₁_lo hb₁_hi
          rw [abs_of_neg hu₂] at hb₂_lo hb₂_hi
          rw [abs_lt]
          exact ⟨by linarith, by linarith⟩
      have hdist_lt : Real.distInt (((k₁ : ℝ) - (k₂ : ℝ)) * α) < η := by
        rw [hu_diff k₁ k₂]
        exact (Real.distInt_le_abs_sub_int (u k₁ - u k₂) 0).trans_lt (by simpa using habs_lt)
      linarith [hdiff k₁ hk₁_mem k₂ hk₂_mem hk_ne]
    have hA_card : A.card = m.val + 1 := by
      rw [← Finset.card_range (m.val + 1)]
      refine Finset.card_bij (fun (i : Fin n) _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) m.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hj)⟩,
          rfl⟩)
    have hB_card : B.card = 2 * r := by
      simp [B, Finset.card_product, Nat.card_Icc, mul_comm]
    have hle_card := Finset.card_le_card_of_injOn φ hmap hinj
    rw [hA_card, hB_card] at hle_card
    omega
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n, (Real.distInt ((k : ℝ) * α))⁻¹ =
      ∑ m : Fin n, (g (σ m))⁻¹ := by
    rw [Equiv.sum_comp σ (fun i ↦ (g i)⁻¹)]
    symm
    refine Finset.sum_bij (fun (i : Fin n) _ ↦ i.val + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
        by dsimp only; have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq]
  calc ∑ m : Fin n, (g (σ m))⁻¹
      ≤ ∑ m : Fin n, (((m.val / 2 + 1 : ℕ) : ℝ) * η)⁻¹ := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hpos : (0 : ℝ) < ((m.val / 2 + 1 : ℕ) : ℝ) * η := by positivity
        exact inv_anti₀ hpos (hlow m)
    _ = (∑ m : Fin n, ((m.val / 2 + 1 : ℕ) : ℝ)⁻¹) / η := by
        simp_rw [mul_inv, ← div_eq_mul_inv, Finset.sum_div]
    _ = (∑ m ∈ Finset.range n, ((m / 2 + 1 : ℕ) : ℝ)⁻¹) / η := by
        rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ ((m / 2 + 1 : ℕ) : ℝ)⁻¹) n]
    _ ≤ (∑ m ∈ Finset.range (2 * n), ((m / 2 + 1 : ℕ) : ℝ)⁻¹) / η := by
        refine div_le_div_of_nonneg_right ?_ hη.le
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : n ≤ 2 * n)) (fun _ _ _ ↦ by positivity)
    _ = (2 * ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ)⁻¹) / η := by
        rw [sum_range_two_mul_div_two n (fun j ↦ ((j + 1 : ℕ) : ℝ)⁻¹)]
    _ = (2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹) / η := by
        congr 2
        refine Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
            by have := Finset.mem_Icc.mp hk; omega⟩)
          (fun _ _ ↦ rfl)
    _ ≤ 2 * (1 + Real.log (n : ℝ)) / η := by
        refine div_le_div_of_nonneg_right ?_ hη.le
        exact mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log n) zero_le_two

/-! ### 2. Weighted Reciprocal Distance Sum via Abel Summation -/

private lemma abel_sum_Icc_div_nat (a : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, a k / (k : ℝ) =
      (∑ k ∈ Finset.Icc 1 K, a k) / (K : ℝ) +
        ∑ n ∈ Finset.Ico 1 K,
          (∑ k ∈ Finset.Icc 1 n, a k) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 1 + m := Nat.le_add_right 1 m
    have hIcc : ∀ r : ℕ, 1 ≤ r → Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      intro r hr; ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : ∀ r : ℕ, r + 1 ∉ Finset.Icc 1 r := by
      intro r; simp only [Finset.mem_Icc]; omega
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, hIcc (1 + m) h1,
      Finset.sum_insert (hnotmem (1 + m)), Finset.sum_insert (hnotmem (1 + m)), ih h1,
      Finset.sum_Ico_succ_top h1]
    ring

/-- Weighted reciprocal nearest-integer distance sum bound for irrationals of finite type
$t \ge 1$: for every $\delta > 0$, there exists $C > 0$ such that for all integers $K \ge 1$,
$\sum_{k=1}^{K} (k \|k\alpha\|_{\mathbb{Z}})^{-1} \le C K^{t - 1 + \delta} (1 + \log K)^2$. -/
theorem sum_Icc_inv_mul_inv_distInt_le_of_isIrrationalOfType {α t δ : ℝ}
    (hα : Real.IsIrrationalOfType α t) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K →
      ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) * Real.distInt ((k : ℝ) * α))⁻¹ ≤
        C * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ)) ^ 2 := by
  have ht : 1 ≤ t := hα.one_le
  have htd_pos : 0 < t + δ := by linarith
  have ht1d_nonneg : 0 ≤ t - 1 + δ := by linarith
  obtain ⟨c, hc_pos, hdist⟩ :=
    Real.exists_pos_mul_rpow_le_distInt_of_isIrrationalOfType hα hδ
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, (Real.distInt ((k : ℝ) * α))⁻¹
  have hS_bound : ∀ n : ℕ, 1 ≤ n →
      S n ≤ (2 / c) * (n : ℝ) ^ (t + δ) * (1 + Real.log (n : ℝ)) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    let η : ℝ := c * (n : ℝ) ^ (-(t + δ))
    have hη_pos : 0 < η := mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)
    have hsep_m : ∀ m : ℕ, 1 ≤ m → m ≤ n → η ≤ Real.distInt ((m : ℝ) * α) := by
      intro m hm1 hmn
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hpow_le : (n : ℝ) ^ (-(t + δ)) ≤ (m : ℝ) ^ (-(t + δ)) :=
        Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hmn) (by linarith)
      exact (mul_le_mul_of_nonneg_left hpow_le hc_pos.le).trans (hdist m hm1)
    have hself : ∀ k ∈ Finset.Icc 1 n, η ≤ Real.distInt ((k : ℝ) * α) := fun k hk ↦
      hsep_m k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    have hdiff : ∀ k₁ ∈ Finset.Icc 1 n, ∀ k₂ ∈ Finset.Icc 1 n, k₁ ≠ k₂ →
        η ≤ Real.distInt (((k₁ : ℝ) - (k₂ : ℝ)) * α) := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Finset.mem_Icc] at hk₁ hk₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hrew : Real.distInt (((k₁ : ℝ) - (k₂ : ℝ)) * α) =
            Real.distInt (((k₂ - k₁ : ℕ) : ℝ) * α) := by
          rw [Nat.cast_sub hlt.le, show ((k₂ : ℝ) - (k₁ : ℝ)) * α =
            -(((k₁ : ℝ) - (k₂ : ℝ)) * α) by ring, Real.distInt_neg]
        rw [hrew]
        exact hsep_m (k₂ - k₁) (by omega) (by omega)
      · have hrew : Real.distInt (((k₁ : ℝ) - (k₂ : ℝ)) * α) =
            Real.distInt (((k₁ - k₂ : ℕ) : ℝ) * α) := by
          rw [Nat.cast_sub hgt.le]
        rw [hrew]
        exact hsep_m (k₁ - k₂) (by omega) (by omega)
    have hmain := sum_Icc_inv_distInt_mul_le_of_sep hη_pos n hself hdiff
    have hmax : max (n : ℝ) 1 = (n : ℝ) := max_eq_left (by exact_mod_cast hn1)
    rw [hmax] at hmain
    have hrhs : 2 * (1 + Real.log (n : ℝ)) / η =
        (2 / c) * (n : ℝ) ^ (t + δ) * (1 + Real.log (n : ℝ)) := by
      dsimp [η]
      rw [Real.rpow_neg hn_pos.le]
      field_simp [hc_pos.ne', (Real.rpow_pos_of_pos hn_pos (t + δ)).ne']
    exact hmain.trans_eq hrhs
  refine ⟨4 / c, by positivity, fun K hK1 ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hlogK_nonneg : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
  have h1logK_ge : 1 ≤ 1 + Real.log (K : ℝ) := by linarith
  have hsum_rew : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) * Real.distInt ((k : ℝ) * α))⁻¹ =
      ∑ k ∈ Finset.Icc 1 K, (Real.distInt ((k : ℝ) * α))⁻¹ / (k : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [mul_inv, div_eq_mul_inv, mul_comm]
  rw [hsum_rew, abel_sum_Icc_div_nat (fun k ↦ (Real.distInt ((k : ℝ) * α))⁻¹) hK1]
  have hterm1 : S K / (K : ℝ) ≤
      (2 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ)) ^ 2 := by
    have h1 := div_le_div_of_nonneg_right (hS_bound K hK1) hK_pos.le
    have hpow : (K : ℝ) ^ (t + δ) / (K : ℝ) = (K : ℝ) ^ (t - 1 + δ) := by
      rw [show t + δ = (t - 1 + δ) + 1 by ring, Real.rpow_add_one hK_pos.ne',
        mul_div_cancel_right₀ _ hK_pos.ne']
    have hsq : 1 + Real.log (K : ℝ) ≤ (1 + Real.log (K : ℝ)) ^ 2 := by nlinarith
    calc S K / (K : ℝ)
        ≤ (2 / c) * (K : ℝ) ^ (t + δ) * (1 + Real.log (K : ℝ)) / (K : ℝ) := h1
      _ = (2 / c) * ((K : ℝ) ^ (t + δ) / (K : ℝ)) * (1 + Real.log (K : ℝ)) := by ring
      _ = (2 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ)) := by rw [hpow]
      _ ≤ (2 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ)) ^ 2 := by
          gcongr
  have hterm2 : ∑ n ∈ Finset.Ico 1 K,
        S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
      (2 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ)) ^ 2 := by
    have hle_each : ∀ n ∈ Finset.Ico 1 K,
        S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
          ((2 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ))) * (n : ℝ)⁻¹ := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1
      have hnK : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hn.2.le
      have hdiff_nonneg : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le hn_pos (by exact_mod_cast Nat.le_succ n)
      have hdiff_le : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((n : ℝ) * (n : ℝ)) := by
        have heq : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
            1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
          push_cast
          field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
          ring
        rw [heq]
        exact one_div_le_one_div_of_le (mul_pos hn_pos hn_pos) (by nlinarith)
      have hSn_nonneg : 0 ≤ S n :=
        Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (Real.distInt_nonneg _)
      have hlog_le : 1 + Real.log (n : ℝ) ≤ 1 + Real.log (K : ℝ) :=
        add_le_add_right (Real.log_le_log hn_pos hnK) 1
      have hlog_nn : 0 ≤ 1 + Real.log (n : ℝ) := by
        linarith [Real.log_nonneg (by exact_mod_cast hn.1 : (1 : ℝ) ≤ (n : ℝ))]
      have hpow_split : (n : ℝ) ^ (t + δ) * (1 / ((n : ℝ) * (n : ℝ))) =
          (n : ℝ) ^ (t - 1 + δ) * (n : ℝ)⁻¹ := by
        have h1 : (n : ℝ) ^ (t + δ) = (n : ℝ) ^ (t - 1 + δ) * (n : ℝ) := by
          rw [show t + δ = (t - 1 + δ) + 1 by ring, Real.rpow_add_one hn_pos.ne']
        rw [h1]
        field_simp [hn_pos.ne']
      have hpow_le : (n : ℝ) ^ (t - 1 + δ) ≤ (K : ℝ) ^ (t - 1 + δ) :=
        Real.rpow_le_rpow hn_pos.le hnK ht1d_nonneg
      calc S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
          ≤ ((2 / c) * (n : ℝ) ^ (t + δ) * (1 + Real.log (n : ℝ))) *
              (1 / ((n : ℝ) * (n : ℝ))) :=
            mul_le_mul (hS_bound n hn.1) hdiff_le hdiff_nonneg (by positivity)
        _ = (2 / c) * ((n : ℝ) ^ (t + δ) * (1 / ((n : ℝ) * (n : ℝ)))) *
              (1 + Real.log (n : ℝ)) := by ring
        _ = (2 / c) * ((n : ℝ) ^ (t - 1 + δ) * (n : ℝ)⁻¹) * (1 + Real.log (n : ℝ)) := by
            rw [hpow_split]
        _ = ((2 / c) * (n : ℝ) ^ (t - 1 + δ) * (1 + Real.log (n : ℝ))) * (n : ℝ)⁻¹ := by ring
        _ ≤ ((2 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ))) * (n : ℝ)⁻¹ := by
            gcongr
    calc ∑ n ∈ Finset.Ico 1 K, S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
        ≤ ∑ n ∈ Finset.Ico 1 K,
            ((2 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ))) * (n : ℝ)⁻¹ :=
          Finset.sum_le_sum hle_each
      _ = ((2 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ))) *
            ∑ n ∈ Finset.Ico 1 K, (n : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ))) *
            ∑ n ∈ Finset.Icc 1 K, (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
              (fun _ _ _ ↦ by positivity)) (by positivity)
      _ ≤ ((2 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ))) *
            (1 + Real.log (K : ℝ)) := by
          gcongr
          exact sum_Icc_inv_le_one_add_log K
      _ = (2 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ)) ^ 2 := by ring
  dsimp only [S] at hterm1 hterm2
  calc (∑ k ∈ Finset.Icc 1 K, (Real.distInt ((k : ℝ) * α))⁻¹) / (K : ℝ) +
          ∑ n ∈ Finset.Ico 1 K,
            (∑ k ∈ Finset.Icc 1 n, (Real.distInt ((k : ℝ) * α))⁻¹) *
              (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
      ≤ (2 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ)) ^ 2 +
          (2 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ)) ^ 2 :=
        add_le_add hterm1 hterm2
    _ = (4 / c) * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ)) ^ 2 := by ring

/-! ### 3. Uniform Affine Kronecker Discrepancy for Irrationals of Finite Type -/

private lemma norm_sum_Icc_stdExp_affine_le {α : ℝ} (hα : Irrational α) (β : ℝ) (M : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖∑ j ∈ Finset.Icc 1 M, CircleMethod.stdExp ((k : ℝ) * ((j : ℝ) * α + β))‖ ≤
      (Real.distInt ((k : ℝ) * α))⁻¹ := by
  have hfac : ∑ j ∈ Finset.Icc 1 M, CircleMethod.stdExp ((k : ℝ) * ((j : ℝ) * α + β)) =
      CircleMethod.stdExp ((k : ℝ) * β) *
        ∑ j ∈ Finset.Icc 1 M, CircleMethod.stdExp ((j : ℝ) * ((k : ℝ) * α)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← CircleMethod.stdExp_add]
    congr 1
    ring
  have hbij : ∑ j ∈ Finset.Icc 1 M, CircleMethod.stdExp ((j : ℝ) * ((k : ℝ) * α)) =
      ∑ z ∈ Finset.Ioc (0 : ℤ) (M : ℤ), CircleMethod.stdExp ((z : ℝ) * ((k : ℝ) * α)) := by
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ioc]; omega
    · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
    · intro z hz
      rw [Set.mem_image]
      rw [Finset.mem_coe, Finset.mem_Ioc] at hz
      exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
    · intro j _; simp
  have hdist_pos : 0 < Real.distInt ((k : ℝ) * α) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    refine lt_of_le_of_ne (Real.distInt_nonneg _) fun h0 ↦ ?_
    obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0.symm
    exact hα.ne_rat ((m : ℚ) / (k : ℚ)) <| by
      push_cast
      exact (eq_div_iff hk_pos.ne').mpr (by linarith)
  rw [hfac, norm_mul, CircleMethod.norm_stdExp, one_mul, hbij]
  exact (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (Int.natCast_nonneg M) ((k : ℝ) * α)).trans
    (Real.expSumCap_le_inv_distInt hdist_pos)

/-- **Kuipers–Niederreiter affine rotation discrepancy theorem**: if $\alpha \in \mathbb{R}$ is an
irrational number of finite type $t \ge 1$, then for every $\varepsilon > 0$ there exists a
constant $C > 0$ (independent of $\beta$ and $M$) such that for every shift $\beta \in \mathbb{R}$
and every integer $M \ge 1$,
$D_M(\{j\alpha + \beta\}) \le C M^{-1/t + \varepsilon}$. -/
theorem exists_seqExtremeDiscrepancy_affine_le_of_isIrrationalOfType {α t ε : ℝ}
    (hα : Real.IsIrrationalOfType α t) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (M : ℕ), 1 ≤ M →
      seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * α + β)) M ≤
        C * (M : ℝ) ^ (-(1 / t) + ε) := by
  classical
  have ht : 1 ≤ t := hα.one_le
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  let δ : ℝ := t ^ 2 * ε / 2
  have hδ_pos : 0 < δ := by positivity
  have htd_pos : 0 < t + δ := by linarith
  have htd_ge_one : 1 ≤ t + δ := by linarith
  have hexp_cmp : -(1 / (t + δ)) + ε / 2 ≤ -(1 / t) + ε := by
    have hsub : 1 / t - 1 / (t + δ) ≤ ε / 2 := by
      have heq : 1 / t - 1 / (t + δ) = δ / (t * (t + δ)) := by
        field_simp [ht_pos.ne', htd_pos.ne']
        ring
      have hle : δ / (t * (t + δ)) ≤ δ / (t * t) :=
        div_le_div_of_nonneg_left hδ_pos.le (mul_pos ht_pos ht_pos) (by nlinarith)
      have hval : δ / (t * t) = ε / 2 := by
        dsimp [δ]
        field_simp [ht_pos.ne']
      linarith
    linarith
  obtain ⟨C₁, hC₁_pos, hsum⟩ :=
    sum_Icc_inv_mul_inv_distInt_le_of_isIrrationalOfType hα hδ_pos
  let γ : ℝ := ε / 4
  have hγ_pos : 0 < γ := by positivity
  let A : ℝ := (1 + 1 / γ) ^ 2
  have hA_pos : 0 < A := by positivity
  have hlog_sq : ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ 2 ≤ A * x ^ (ε / 2) := by
    intro x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hlog_le : Real.log x ≤ x ^ γ / γ := Real.log_le_rpow_div hx_pos.le hγ_pos
    have hone_le : 1 ≤ x ^ γ := Real.one_le_rpow hx hγ_pos.le
    have h1 : 1 + Real.log x ≤ (1 + 1 / γ) * x ^ γ := by
      have : x ^ γ / γ = (1 / γ) * x ^ γ := by ring
      linarith
    have h1_nn : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
    have hsq := pow_le_pow_left₀ h1_nn h1 2
    rw [mul_pow, ← Real.rpow_natCast (x ^ γ) 2, ← Real.rpow_mul hx_pos.le, Nat.cast_ofNat,
      show γ * (2 : ℝ) = ε / 2 by dsimp [γ]; ring] at hsq
    exact hsq
  refine ⟨3 * (1 + C₁ * A), by positivity, fun β M hM1 ↦ ?_⟩
  let ω : ℕ → Fin 1 → ℝ := fun j _ ↦ Int.fract ((j : ℝ) * α + β)
  have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans_le hM_ge_one
  let xM : ℝ := (M : ℝ) ^ (1 / (t + δ))
  have hxM_ge_one : 1 ≤ xM := Real.one_le_rpow hM_ge_one (by positivity)
  have hxM_le_M : xM ≤ (M : ℝ) := by
    have hle1 : 1 / (t + δ) ≤ 1 := (div_le_one htd_pos).mpr htd_ge_one
    calc xM ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_ge_one hle1
      _ = (M : ℝ) := Real.rpow_one _
  have hxM_pos : 0 < xM := zero_lt_one.trans_le hxM_ge_one
  let K : ℕ := ⌊xM⌋₊
  have hK1 : 1 ≤ K := Nat.floor_pos.mpr hxM_ge_one
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_le_xM : (K : ℝ) ≤ xM := Nat.floor_le hxM_pos.le
  have hxM_lt_K1 : xM < (K : ℝ) + 1 := Nat.lt_floor_add_one xM
  have hbox_bound : ∀ x ∈ Set.Icc (0 : Fin 1 → ℝ) 1, ∀ y ∈ Set.Icc (0 : Fin 1 → ℝ) 1,
      (∀ i, x i ≤ y i) →
      |localDiscrepancy (seqPrefix ω M) (axisBox x y)| ≤
        (M : ℝ) * (3 * (1 + C₁ * A) * (M : ℝ) ^ (-(1 / t) + ε)) := by
    intro x hx y hy hxy
    have hcnt : pointCount (seqPrefix ω M) (axisBox x y) =
        ((Finset.Icc 1 M).filter fun j : ℕ ↦
          Int.fract ((j : ℝ) * α + β) ∈ Set.Ico (x 0) (y 0)).card := by
      rw [pointCount_seqPrefix_eq_card_Icc]
      congr 1
      ext j
      simp only [Finset.mem_filter, ω, mem_axisBox]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ h 0, fun h i ↦ ?_⟩
      simpa [Subsingleton.elim i 0] using h
    have hvol : volume.real (axisBox x y) = y 0 - x 0 := by
      rw [volume_real_axisBox hxy]
      simp
    have hcard_Icc : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by
      simp
    have het := CircleMethod.abs_card_filter_fract_mem_le_erdos_turan (Finset.Icc 1 M)
      (fun j : ℕ ↦ (j : ℝ) * α + β) (hx.1 0) (hxy 0) (hy.2 0) (Set.Ico (x 0) (y 0))
      Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self K
    rw [hcard_Icc] at het
    have hloc_eq : |localDiscrepancy (seqPrefix ω M) (axisBox x y)| =
        |((((Finset.Icc 1 M).filter fun j : ℕ ↦
          Int.fract ((j : ℝ) * α + β) ∈ Set.Ico (x 0) (y 0)).card : ℝ) -
          (y 0 - x 0) * (M : ℝ))| := by
      rw [localDiscrepancy_def, hcnt, hvol, mul_comm (M : ℝ)]
    have hsum_le : ∑ k ∈ Finset.Icc 1 K,
          (1 / (k : ℝ)) *
            ‖∑ j ∈ Finset.Icc 1 M, CircleMethod.stdExp ((k : ℝ) * ((j : ℝ) * α + β))‖ ≤
        C₁ * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ)) ^ 2 := by
      calc ∑ k ∈ Finset.Icc 1 K,
            (1 / (k : ℝ)) *
              ‖∑ j ∈ Finset.Icc 1 M, CircleMethod.stdExp ((k : ℝ) * ((j : ℝ) * α + β))‖
          ≤ ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) * Real.distInt ((k : ℝ) * α))⁻¹ := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [mul_inv, ← one_div]
            exact mul_le_mul_of_nonneg_left
              (norm_sum_Icc_stdExp_affine_le hα.irrational β M hk1) (by positivity)
        _ ≤ C₁ * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ)) ^ 2 := hsum K hK1
    have hterm1 : (M : ℝ) / ((K : ℝ) + 1) ≤ (M : ℝ) * (M : ℝ) ^ (-(1 / t) + ε) := by
      have h1 : 1 / ((K : ℝ) + 1) ≤ (M : ℝ) ^ (-(1 / (t + δ))) := by
        rw [Real.rpow_neg hM_pos.le, ← one_div]
        exact one_div_le_one_div_of_le hxM_pos hxM_lt_K1.le
      have h2 : (M : ℝ) ^ (-(1 / (t + δ))) ≤ (M : ℝ) ^ (-(1 / t) + ε) :=
        Real.rpow_le_rpow_of_exponent_le hM_ge_one (by linarith)
      calc (M : ℝ) / ((K : ℝ) + 1)
          = (M : ℝ) * (1 / ((K : ℝ) + 1)) := by ring
        _ ≤ (M : ℝ) * (M : ℝ) ^ (-(1 / t) + ε) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hM_pos.le
    have hterm2 : C₁ * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ)) ^ 2 ≤
        (M : ℝ) * (C₁ * A * (M : ℝ) ^ (-(1 / t) + ε)) := by
      have hK_pow : (K : ℝ) ^ (t - 1 + δ) ≤ (M : ℝ) ^ ((t - 1 + δ) / (t + δ)) := by
        calc (K : ℝ) ^ (t - 1 + δ)
            ≤ xM ^ (t - 1 + δ) := Real.rpow_le_rpow hK_pos.le hK_le_xM (by linarith)
          _ = (M : ℝ) ^ (1 / (t + δ) * (t - 1 + δ)) := (Real.rpow_mul hM_pos.le _ _).symm
          _ = (M : ℝ) ^ ((t - 1 + δ) / (t + δ)) := by congr 1; ring
      have hK_log : (1 + Real.log (K : ℝ)) ^ 2 ≤ A * (M : ℝ) ^ (ε / 2) := by
        have hlog_nn : 0 ≤ 1 + Real.log (K : ℝ) := by
          linarith [Real.log_nonneg (by exact_mod_cast hK1 : (1 : ℝ) ≤ (K : ℝ))]
        have hlog_le : 1 + Real.log (K : ℝ) ≤ 1 + Real.log (M : ℝ) :=
          add_le_add_right (Real.log_le_log hK_pos (hK_le_xM.trans hxM_le_M)) 1
        exact (pow_le_pow_left₀ hlog_nn hlog_le 2).trans (hlog_sq (M : ℝ) hM_ge_one)
      have hpow_comb : (M : ℝ) ^ ((t - 1 + δ) / (t + δ)) * (M : ℝ) ^ (ε / 2) =
          (M : ℝ) * (M : ℝ) ^ (-(1 / (t + δ)) + ε / 2) := by
        rw [← Real.rpow_add hM_pos, ← Real.rpow_one_add' hM_pos.le]
        · congr 1
          field_simp [htd_pos.ne']
          ring
        · have hne : (1 : ℝ) + (-(1 / (t + δ)) + ε / 2) ≠ 0 := by
            have h1 : 1 / (t + δ) ≤ 1 := (div_le_one htd_pos).mpr htd_ge_one
            linarith
          exact hne
      have hpow_le : (M : ℝ) ^ (-(1 / (t + δ)) + ε / 2) ≤ (M : ℝ) ^ (-(1 / t) + ε) :=
        Real.rpow_le_rpow_of_exponent_le hM_ge_one hexp_cmp
      calc C₁ * (K : ℝ) ^ (t - 1 + δ) * (1 + Real.log (K : ℝ)) ^ 2
          ≤ C₁ * (M : ℝ) ^ ((t - 1 + δ) / (t + δ)) * (A * (M : ℝ) ^ (ε / 2)) := by gcongr
        _ = C₁ * A * ((M : ℝ) ^ ((t - 1 + δ) / (t + δ)) * (M : ℝ) ^ (ε / 2)) := by ring
        _ = C₁ * A * ((M : ℝ) * (M : ℝ) ^ (-(1 / (t + δ)) + ε / 2)) := by rw [hpow_comb]
        _ ≤ C₁ * A * ((M : ℝ) * (M : ℝ) ^ (-(1 / t) + ε)) := by gcongr
        _ = (M : ℝ) * (C₁ * A * (M : ℝ) ^ (-(1 / t) + ε)) := by ring
    rw [hloc_eq]
    calc |((((Finset.Icc 1 M).filter fun j : ℕ ↦
            Int.fract ((j : ℝ) * α + β) ∈ Set.Ico (x 0) (y 0)).card : ℝ) -
            (y 0 - x 0) * (M : ℝ))|
        ≤ 3 * ((M : ℝ) / ((K : ℝ) + 1) +
            ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) *
              ‖∑ j ∈ Finset.Icc 1 M, CircleMethod.stdExp ((k : ℝ) * ((j : ℝ) * α + β))‖) := het
      _ ≤ 3 * ((M : ℝ) * (M : ℝ) ^ (-(1 / t) + ε) +
            (M : ℝ) * (C₁ * A * (M : ℝ) ^ (-(1 / t) + ε))) := by
          gcongr
          exact hsum_le.trans hterm2
      _ = (M : ℝ) * (3 * (1 + C₁ * A) * (M : ℝ) ^ (-(1 / t) + ε)) := by ring
  rw [seqExtremeDiscrepancy_def]
  refine (div_le_iff₀ hM_pos).mpr ?_
  rw [linfExtremeDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy (seqPrefix ω M) (axisBox 0 0)|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  exact (hbox_bound x hx y hy hxy).trans_eq (mul_comm _ _)

/-- Eventually unit-constant affine rotation discrepancy bound for irrationals of finite type
$t \ge 1$: for every $\varepsilon > 0$, there exists $M_0 \ge 1$ such that for all
$\beta \in \mathbb{R}$ and all $M \ge M_0$,
$D_M(\{j\alpha + \beta\}) \le M^{-1/t + \varepsilon}$. -/
theorem exists_seqExtremeDiscrepancy_affine_le_rpow_of_isIrrationalOfType {α t ε : ℝ}
    (hα : Real.IsIrrationalOfType α t) (hε : 0 < ε) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ (β : ℝ) (M : ℕ), M₀ ≤ M →
      seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * α + β)) M ≤
        (M : ℝ) ^ (-(1 / t) + ε) := by
  obtain ⟨C, hC_pos, hbound⟩ :=
    exists_seqExtremeDiscrepancy_affine_le_of_isIrrationalOfType hα (half_pos hε)
  let M₀ : ℕ := max 1 ⌈C ^ (2 / ε)⌉₊
  refine ⟨M₀, le_max_left _ _, fun β M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hC_pow_le : C ^ (2 / ε) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hM)
  have hC_le : C ≤ (M : ℝ) ^ (ε / 2) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hC_pos.le _) hC_pow_le (half_pos hε).le
    rw [← Real.rpow_mul hC_pos.le, show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'],
      Real.rpow_one] at h1
    exact h1
  calc seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * α + β)) M
      ≤ C * (M : ℝ) ^ (-(1 / t) + ε / 2) := hbound β M hM1
    _ ≤ (M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (-(1 / t) + ε / 2) :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hM_pos.le _)
    _ = (M : ℝ) ^ (-(1 / t) + ε) := by
        rw [← Real.rpow_add hM_pos]
        congr 1
        ring

/-! ### 4. Concrete Non-Vacuity Witness -/

/-- Concrete positive witness: for every $\varepsilon > 0$, the affine Kronecker sequence
$j \mapsto (\{j\sqrt{2} + \beta\})$ has extreme discrepancy
$D_M \le C M^{-1 + \varepsilon}$ uniformly in $\beta \in \mathbb{R}$. -/
theorem exists_seqExtremeDiscrepancy_affine_sqrt_two {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (M : ℕ), 1 ≤ M →
      seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) * √2 + β)) M ≤
        C * (M : ℝ) ^ (-1 + ε) := by
  simpa [div_one] using
    exists_seqExtremeDiscrepancy_affine_le_of_isIrrationalOfType
      Real.isIrrationalOfType_sqrt_two hε

end NumberTheory.Discrepancy
