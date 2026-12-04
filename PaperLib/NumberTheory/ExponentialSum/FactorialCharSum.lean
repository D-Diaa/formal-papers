module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier
public import PaperLib.NumberTheory.ExponentialSum.PerelmuterSum
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Incomplete Factorial Multiplicative Character Sums and Seven-Factorial Products

Pure-formalization under standard Lean axioms of the Garaev--Luca--Shparlinski (2004) incomplete
multiplicative character
sum bound for factorials modulo a prime $p$ and its seven-factorial multiplicative representation
criterion over $\mathbb{Z}/p\mathbb{Z}$, built directly on the Weil--Perelmuter mixed character
sum bound (`PerelmuterSum`) and the prime-modulus progression Fourier $L^1$ estimate
(`ProgressionFourier`).

## Main declarations

- `ZMod.norm_sum_Icc_mulChar_prod_shift_le`: incomplete multiplicative character sum bound over any
  finite arithmetic progression $I \subseteq \mathbb{Z}/p\mathbb{Z}$ for consecutive shift
  products $\prod_{i = k_1 + 1}^{k_2} (x + i)$.
- `ZMod.norm_sum_Icc_mulChar_factorial_le`: Garaev--Luca--Shparlinski incomplete factorial
  multiplicative character sum bound
  $\|\sum_{n=1}^{N} \chi(n!)\| \le 6 N^{3/4} p^{1/8} (\log p)^{1/4}$ for nontrivial $\chi$ and
  $1 \le N < p$.
- `ZMod.exists_fin_seven_factorial_prod_eq_of_lt_card_mul`: seven-factorial representation criterion
  for nonzero residues in $\mathbb{Z}/p\mathbb{Z}$ via multiplicative character orthogonality and
  Parseval's identity on $A \cdot A$.
- `ZMod.nonvacuity_incomplete_shift_char_sum_mod_five`,
  `ZMod.nonvacuity_factorial_char_sum_mod_five`,
  `ZMod.exists_fin_seven_factorial_prod_mod_five`: concrete nontrivial witnesses at $p = 5$.
-/

@[expose] public section

open Finset
open scoped BigOperators Nat Pointwise

namespace ZMod

variable {p : ℕ} [Fact p.Prime]

/-! ### 1. Elementary helpers for `MulChar` and finite-interval factorials -/

private lemma norm_mulChar_eq_one_of_ne_zero (χ : MulChar (ZMod p) ℂ) {x : ZMod p}
    (hx : x ≠ 0) : ‖χ x‖ = 1 := by
  have hu : IsUnit x := isUnit_iff_ne_zero.mpr hx
  have h1 := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity hu.unit)
  simpa [MulChar.coe_equivToUnitHom, hu.unit_spec] using h1

private lemma norm_mulChar_le_one (χ : MulChar (ZMod p) ℂ) (x : ZMod p) : ‖χ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero, norm_zero]; exact zero_le_one
  · exact (norm_mulChar_eq_one_of_ne_zero χ hx).le

private lemma mulChar_mul_conj_eq_one_of_ne_zero (χ : MulChar (ZMod p) ℂ) {x : ZMod p}
    (hx : x ≠ 0) : χ x * starRingEnd ℂ (χ x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mulChar_eq_one_of_ne_zero χ hx]; simp

private lemma three_le_of_mulChar_ne_one {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) : 3 ≤ p := by
  have hp : p.Prime := Fact.out
  by_contra hlt
  have hp2 : p = 2 := by have := hp.two_le; omega
  subst hp2
  apply hχ; ext u
  have hv : (u : ZMod 2).val = 1 := by
    have hlt2 := (u : ZMod 2).val_lt
    have hne0 := (ZMod.val_ne_zero (u : ZMod 2)).mpr (Units.ne_zero u)
    omega
  have hu : (u : ZMod 2) = 1 := by rw [← ZMod.natCast_zmod_val (u : ZMod 2), hv]; rfl
  rw [hu, map_one, MulChar.one_apply isUnit_one]

omit [Fact p.Prime] in
private lemma one_le_log_of_three_le (hp3 : 3 ≤ p) : (1 : ℝ) ≤ Real.log p := by
  rw [← Real.log_exp 1]
  have h3p : (3 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp3
  exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))

private lemma factorial_cast_ne_zero {n : ℕ} (hn : n < p) : ((n ! : ℕ) : ZMod p) ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_ne_zero (fun h0 ↦ ?_) (ih (by omega))
    have := Nat.le_of_dvd (Nat.succ_pos k) ((ZMod.natCast_eq_zero_iff (k + 1) p).mp h0)
    omega

private lemma factorial_add_eq_mul_prod (n k : ℕ) :
    (n + k)! = n ! * ∏ i ∈ Icc 1 k, (n + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ, ih,
      Finset.prod_Icc_succ_top (Nat.succ_pos k)]; ring

private lemma three_mul_sum_abs_diff_le_cube (K : ℕ) :
    3 * ∑ k₁ ∈ Icc 1 K, ∑ k₂ ∈ Icc 1 K, (if k₁ < k₂ then k₂ - k₁ else k₁ - k₂) ≤ K ^ 3 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hstep :
        ∑ k₁ ∈ Icc 1 (K + 1), ∑ k₂ ∈ Icc 1 (K + 1), (if k₁ < k₂ then k₂ - k₁ else k₁ - k₂) =
          (∑ k₁ ∈ Icc 1 K, ∑ k₂ ∈ Icc 1 K, (if k₁ < k₂ then k₂ - k₁ else k₁ - k₂)) +
            2 * ∑ j ∈ Icc 1 K, (K + 1 - j) := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos K)]
      have hinner : ∀ k₁ ∈ Icc 1 K,
          (∑ k₂ ∈ Icc 1 (K + 1), (if k₁ < k₂ then k₂ - k₁ else k₁ - k₂)) =
            (∑ k₂ ∈ Icc 1 K, (if k₁ < k₂ then k₂ - k₁ else k₁ - k₂)) + (K + 1 - k₁) := fun k₁ hk₁ ↦
        by rw [Finset.sum_Icc_succ_top (Nat.succ_pos K)]
           have := (mem_Icc.mp hk₁).2; simp [show k₁ < K + 1 by omega]
      have hlast : ∑ k₂ ∈ Icc 1 K, (if K + 1 < k₂ then k₂ - (K + 1) else K + 1 - k₂) =
          ∑ k₂ ∈ Icc 1 K, (K + 1 - k₂) :=
        Finset.sum_congr rfl fun k₂ hk₂ ↦ by
          have := (mem_Icc.mp hk₂).2; simp [show ¬ K + 1 < k₂ by omega]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib,
        Finset.sum_Icc_succ_top (Nat.succ_pos K), hlast]
      simp; ring
    have htri : 2 * ∑ j ∈ Icc 1 K, (K + 1 - j) = K * (K + 1) := by
      have hrev : ∑ j ∈ Icc 1 K, (K + 1 - j) = ∑ j ∈ Icc 1 K, j :=
        Finset.sum_nbij (fun j ↦ K + 1 - j)
          (fun j hj ↦ by simp only [mem_Icc] at hj ⊢; omega)
          (fun j₁ h₁ j₂ h₂ h ↦ by simp only [mem_coe, mem_Icc] at h₁ h₂; dsimp at h; omega)
          (fun j hj ↦ ⟨K + 1 - j, by simp only [mem_coe, mem_Icc] at hj ⊢; omega, by
            simp only [mem_coe, mem_Icc] at hj; dsimp; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hrev]; clear hstep ih hrev
      induction K with
      | zero => simp
      | succ m ihm => rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), mul_add, ihm]; ring
    rw [hstep, htri, mul_add]
    have hcub : K ^ 3 + 3 * (K * (K + 1)) ≤ (K + 1) ^ 3 := by nlinarith
    omega

private lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y), ?_⟩
  have hsq : (Real.sqrt x + Real.sqrt y) ^ 2 = x + y + 2 * (Real.sqrt x * Real.sqrt y) := by
    rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]; ring
  rw [hsq]; nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-! ### 2. Incomplete consecutive-shift character sum bound -/

private lemma fourier_sum_subset_eq {f : ZMod p → ℂ} (I : Finset (ZMod p)) :
    (p : ℂ) * ∑ x ∈ I, f x =
      ∑ ξ : ZMod p, indicatorFourierSum I (-ξ) *
        ∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ) := by
  have h1d : ∀ x : ZMod p,
      (∑ ξ : ZMod p, indicatorFourierSum I (-ξ) * (stdAddChar (ξ * x) : ℂ)) =
        if x ∈ I then (p : ℂ) else 0 := fun x ↦ by
    simp_rw [indicatorFourierSum_def, Finset.sum_mul]; rw [Finset.sum_comm]
    have hinner : ∀ u ∈ I,
        (∑ ξ : ZMod p, (stdAddChar (-ξ * u) : ℂ) * (stdAddChar (ξ * x) : ℂ)) =
          if u = x then (p : ℂ) else 0 := fun u _ ↦ by
      have hchar : ∀ ξ : ZMod p,
          (stdAddChar (-ξ * u) : ℂ) * (stdAddChar (ξ * x) : ℂ) =
            (stdAddChar (ξ * (x - u)) : ℂ) := fun ξ ↦ by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      simp_rw [hchar, sum_stdAddChar_mul_right, sub_eq_zero, eq_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  calc (p : ℂ) * ∑ x ∈ I, f x
      = ∑ x ∈ I, (p : ℂ) * f x := Finset.mul_sum _ _ _
    _ = ∑ x : ZMod p, (if x ∈ I then (p : ℂ) else 0) * f x := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ x : ZMod p,
          (∑ ξ : ZMod p, indicatorFourierSum I (-ξ) * (stdAddChar (ξ * x) : ℂ)) * f x :=
          Finset.sum_congr rfl fun x _ ↦ by rw [h1d x]
    _ = ∑ ξ : ZMod p, indicatorFourierSum I (-ξ) *
          ∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- **Incomplete Consecutive-Shift Character Sum Bound**: for any prime $p$, nontrivial
multiplicative character $\chi$ on $\mathbb{Z}/p\mathbb{Z}$, finite arithmetic progression
$I \subseteq \mathbb{Z}/p\mathbb{Z}$, and integers $k_1 < k_2$ with $k_2 - k_1 \le p$,
$\bigl\|\sum_{x \in I} \chi\bigl(\prod_{i = k_1 + 1}^{k_2} (x + i)\bigr)\bigr\|
\le 3 (k_2 - k_1) \sqrt{p} \log p$. -/
theorem norm_sum_Icc_mulChar_prod_shift_le {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {I : Finset (ZMod p)} (hI : I.IsArithProgression)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (hle : k₂ - k₁ ≤ p) :
    ‖∑ x ∈ I, χ (∏ i ∈ Finset.Icc (k₁ + 1) k₂, (x + (i : ZMod p)))‖ ≤
      3 * ((k₂ - k₁ : ℕ) : ℝ) * Real.sqrt p * Real.log p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let f : ZMod p → ℂ := fun x ↦ χ (∏ i ∈ Finset.Icc (k₁ + 1) k₂, (x + (i : ZMod p)))
  have hmul : (p : ℝ) * ‖∑ x ∈ I, f x‖ ≤
      (3 * (p : ℝ) * Real.log p) * (((k₂ - k₁ : ℕ) : ℝ) * Real.sqrt p) := by
    have hnorm_eq : (p : ℝ) * ‖∑ x ∈ I, f x‖ = ‖(p : ℂ) * ∑ x ∈ I, f x‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [hnorm_eq, fourier_sum_subset_eq I]
    calc ‖∑ ξ : ZMod p, indicatorFourierSum I (-ξ) *
            ∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ)‖
        ≤ ∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖ *
            ‖∑ x : ZMod p, f x * (stdAddChar (ξ * x) : ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖ *
            (((k₂ - k₁ : ℕ) : ℝ) * Real.sqrt p) :=
          Finset.sum_le_sum fun ξ _ ↦
            mul_le_mul_of_nonneg_left
              (norm_sum_mulChar_Icc_shift_mul_stdAddChar_le hχ ξ hlt hle) (norm_nonneg _)
      _ = (∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖) *
            (((k₂ - k₁ : ℕ) : ℝ) * Real.sqrt p) := (Finset.sum_mul _ _ _).symm
      _ ≤ (3 * (p : ℝ) * Real.log p) * (((k₂ - k₁ : ℕ) : ℝ) * Real.sqrt p) := by
          have hl1 : ∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖ ≤ 3 * (p : ℝ) * Real.log p :=
            (Equiv.sum_comp (Equiv.neg (ZMod p)) (fun ξ ↦ ‖indicatorFourierSum I ξ‖)).trans_le
              (sum_norm_indicatorFourierSum_le hI)
          exact mul_le_mul_of_nonneg_right hl1 (by positivity)
  have hdiv : (p : ℝ) * ‖∑ x ∈ I, f x‖ ≤
      (p : ℝ) * (3 * ((k₂ - k₁ : ℕ) : ℝ) * Real.sqrt p * Real.log p) := by linarith
  exact le_of_mul_le_mul_left hdiv hp_pos

/-! ### 3. Garaev--Luca--Shparlinski incomplete factorial character sum bound -/

private lemma shift_second_moment_le {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {M K : ℕ} (hMKp : M + K < p) :
    ∑ n ∈ Finset.Icc 1 M,
      ‖∑ k ∈ Finset.Icc 1 K, χ (∏ i ∈ Finset.Icc 1 k, ((n : ZMod p) + (i : ZMod p)))‖ ^ 2 ≤
      (K : ℝ) * M + (K : ℝ) ^ 3 * Real.sqrt p * Real.log p := by
  let f : ℕ → ℕ → ℂ := fun n k ↦ χ (∏ i ∈ Finset.Icc 1 k, ((n : ZMod p) + (i : ZMod p)))
  have hinj_M : Set.InjOn (fun n : ℕ ↦ (n : ZMod p)) (Finset.Icc 1 M) := fun n₁ h₁ n₂ h₂ heq ↦ by
    simp only [mem_coe, mem_Icc] at h₁ h₂
    dsimp at heq
    rw [← ZMod.val_natCast_of_lt (by omega : n₁ < p),
      ← ZMod.val_natCast_of_lt (by omega : n₂ < p), heq]
  set I_M : Finset (ZMod p) := (Finset.Icc 1 M).image (fun n : ℕ ↦ (n : ZMod p))
  have hI_M_ap : I_M.IsArithProgression := by
    have hIM_eq : I_M = (Finset.range M).image (fun j : ℕ ↦ (1 : ZMod p) + j • (1 : ZMod p)) := by
      ext x; simp only [I_M, mem_image, mem_Icc, mem_range, nsmul_eq_mul, mul_one]
      refine ⟨fun ⟨n, ⟨hn1, hnM⟩, hx⟩ ↦ ⟨n - 1, by omega, ?_⟩,
        fun ⟨j, hj, hx⟩ ↦ ⟨j + 1, by omega, ?_⟩⟩
      · rw [← hx, ← Nat.cast_one, ← Nat.cast_add, show 1 + (n - 1) = n by omega]
      · rw [← hx, Nat.cast_add, Nat.cast_one, add_comm]
    rw [hIM_eq]; exact Finset.isArithProgression_image_range 1 1 M
  have hpair_lt : ∀ {k₁ k₂ : ℕ}, k₁ ∈ Finset.Icc 1 K → k₂ ∈ Finset.Icc 1 K → k₁ < k₂ →
      ‖∑ n ∈ Finset.Icc 1 M, f n k₁ * starRingEnd ℂ (f n k₂)‖ ≤
        3 * ((k₂ - k₁ : ℕ) : ℝ) * Real.sqrt p * Real.log p := by
    intro k₁ k₂ hk₁ hk₂ hlt
    rcases mem_Icc.mp hk₁ with ⟨_, hk₁K⟩; rcases mem_Icc.mp hk₂ with ⟨_, hk₂K⟩
    have hterm : ∀ n ∈ Finset.Icc 1 M,
        f n k₁ * starRingEnd ℂ (f n k₂) =
          starRingEnd ℂ (χ (∏ i ∈ Finset.Icc (k₁ + 1) k₂, ((n : ZMod p) + (i : ZMod p)))) := by
      intro n hn
      rcases mem_Icc.mp hn with ⟨hn1, hnM⟩
      have hsplit : Finset.Icc 1 k₂ = Finset.Icc 1 k₁ ∪ Finset.Icc (k₁ + 1) k₂ := by
        ext i; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 k₁) (Finset.Icc (k₁ + 1) k₂) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [mem_Icc] at h1 h2; omega
      set P₁ : ZMod p := ∏ i ∈ Finset.Icc 1 k₁, ((n : ZMod p) + (i : ZMod p))
      have hP₁_ne : P₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi h0 ↦ by
        rcases mem_Icc.mp hi with ⟨hi1, hik₁⟩
        rw [← Nat.cast_add] at h0
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (n + i) p).mp h0); omega
      have hf2 : f n k₂ = χ P₁ * χ (∏ i ∈ Finset.Icc (k₁ + 1) k₂, ((n : ZMod p) + (i : ZMod p))) :=
        by dsimp only [f]; rw [hsplit, Finset.prod_union hdisj, map_mul]
      rw [hf2, map_mul, ← mul_assoc, show f n k₁ = χ P₁ from rfl,
        mulChar_mul_conj_eq_one_of_ne_zero χ hP₁_ne, one_mul]
    rw [Finset.sum_congr rfl hterm, ← map_sum, Complex.norm_conj]
    have hsum_eq : ∑ n ∈ Finset.Icc 1 M,
        χ (∏ i ∈ Finset.Icc (k₁ + 1) k₂, ((n : ZMod p) + (i : ZMod p))) =
        ∑ x ∈ I_M, χ (∏ i ∈ Finset.Icc (k₁ + 1) k₂, (x + (i : ZMod p))) :=
      (Finset.sum_image (f := fun x : ZMod p ↦
        χ (∏ i ∈ Finset.Icc (k₁ + 1) k₂, (x + (i : ZMod p)))) hinj_M).symm
    rw [hsum_eq]
    exact norm_sum_Icc_mulChar_prod_shift_le hχ hI_M_ap hlt (by omega)
  have hpair_bound : ∀ k₁ ∈ Finset.Icc 1 K, ∀ k₂ ∈ Finset.Icc 1 K,
      ‖∑ n ∈ Finset.Icc 1 M, f n k₁ * starRingEnd ℂ (f n k₂)‖ ≤
        (if k₁ = k₂ then (M : ℝ) else 0) +
          3 * (((if k₁ < k₂ then k₂ - k₁ else k₁ - k₂ : ℕ) : ℝ)) * Real.sqrt p * Real.log p := by
    intro k₁ hk₁ k₂ hk₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · simp only [ne_of_lt hlt, ↓reduceIte, hlt, zero_add]; exact hpair_lt hk₁ hk₂ hlt
    · simp only [↓reduceIte, lt_self_iff_false, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul,
        add_zero]
      calc ‖∑ n ∈ Finset.Icc 1 M, f n k₁ * starRingEnd ℂ (f n k₁)‖
          ≤ ∑ n ∈ Finset.Icc 1 M, ‖f n k₁ * starRingEnd ℂ (f n k₁)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, Complex.norm_conj]
            have h1 := norm_mulChar_le_one χ (∏ i ∈ Finset.Icc 1 k₁, ((n : ZMod p) + (i : ZMod p)))
            nlinarith [norm_nonneg (f n k₁)]
        _ = (M : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp
    · simp only [ne_of_gt hgt, ↓reduceIte, not_lt.mpr hgt.le, zero_add]
      have hconj : ∑ n ∈ Finset.Icc 1 M, f n k₁ * starRingEnd ℂ (f n k₂) =
          starRingEnd ℂ (∑ n ∈ Finset.Icc 1 M, f n k₂ * starRingEnd ℂ (f n k₁)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [map_mul, Complex.conj_conj, mul_comm]
      rw [hconj, Complex.norm_conj]; exact hpair_lt hk₂ hk₁ hgt
  have hcast_eq :
      ((∑ n ∈ Finset.Icc 1 M, ‖∑ k ∈ Finset.Icc 1 K, f n k‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
          ∑ n ∈ Finset.Icc 1 M, f n k₁ * starRingEnd ℂ (f n k₂) := by
    push_cast
    have hterm : ∀ n ∈ Finset.Icc 1 M, ((‖∑ k ∈ Finset.Icc 1 K, f n k‖ : ℂ) ^ 2) =
        ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K, f n k₁ * starRingEnd ℂ (f n k₂) := by
      intro n _
      rw [show ((‖∑ k ∈ Finset.Icc 1 K, f n k‖ : ℂ) ^ 2) =
          (∑ k ∈ Finset.Icc 1 K, f n k) * starRingEnd ℂ (∑ k ∈ Finset.Icc 1 K, f n k) by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hnorm_sum : ∑ n ∈ Finset.Icc 1 M, ‖∑ k ∈ Finset.Icc 1 K, f n k‖ ^ 2 ≤
      ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
        ‖∑ n ∈ Finset.Icc 1 M, f n k₁ * starRingEnd ℂ (f n k₂)‖ := by
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 M, ‖∑ k ∈ Finset.Icc 1 K, f n k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ∑ n ∈ Finset.Icc 1 M, ‖∑ k ∈ Finset.Icc 1 K, f n k‖ ^ 2
        = ‖((∑ n ∈ Finset.Icc 1 M, ‖∑ k ∈ Finset.Icc 1 K, f n k‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
            ∑ n ∈ Finset.Icc 1 M, f n k₁ * starRingEnd ℂ (f n k₂)‖ := by rw [hcast_eq]
      _ ≤ ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
            ‖∑ n ∈ Finset.Icc 1 M, f n k₁ * starRingEnd ℂ (f n k₂)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
  have hdiag : ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
      (if k₁ = k₂ then (M : ℝ) else 0) = (K : ℝ) * M := by
    rw [Finset.sum_congr rfl fun k₁ hk₁ ↦ by rw [Finset.sum_ite_eq, ite_eq_left hk₁],
      Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]
  have hoff : ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
      3 * (((if k₁ < k₂ then k₂ - k₁ else k₁ - k₂ : ℕ) : ℝ)) * Real.sqrt p * Real.log p ≤
        (K : ℝ) ^ 3 * Real.sqrt p * Real.log p := by
    have hfactor : ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
        3 * (((if k₁ < k₂ then k₂ - k₁ else k₁ - k₂ : ℕ) : ℝ)) * Real.sqrt p * Real.log p =
        ((3 * ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
            (if k₁ < k₂ then k₂ - k₁ else k₁ - k₂) : ℕ) : ℝ) * (Real.sqrt p * Real.log p) := by
      push_cast; simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor]
    have hnat : ((3 * ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
        (if k₁ < k₂ then k₂ - k₁ else k₁ - k₂) : ℕ) : ℝ) ≤ (K : ℝ) ^ 3 := by
      exact_mod_cast three_mul_sum_abs_diff_le_cube K
    have hlog_nn : 0 ≤ Real.log p :=
      Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
    exact (mul_le_mul_of_nonneg_right hnat (mul_nonneg (Real.sqrt_nonneg p) hlog_nn)).trans_eq
      (by ring)
  calc ∑ n ∈ Finset.Icc 1 M, ‖∑ k ∈ Finset.Icc 1 K, f n k‖ ^ 2
      ≤ ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
          ((if k₁ = k₂ then (M : ℝ) else 0) +
            3 * (((if k₁ < k₂ then k₂ - k₁ else k₁ - k₂ : ℕ) : ℝ)) *
              Real.sqrt p * Real.log p) :=
        hnorm_sum.trans (Finset.sum_le_sum fun k₁ hk₁ ↦
          Finset.sum_le_sum fun k₂ hk₂ ↦ hpair_bound k₁ hk₁ k₂ hk₂)
    _ = (∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K, (if k₁ = k₂ then (M : ℝ) else 0)) +
        (∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
          3 * (((if k₁ < k₂ then k₂ - k₁ else k₁ - k₂ : ℕ) : ℝ)) *
            Real.sqrt p * Real.log p) := by simp_rw [Finset.sum_add_distrib]
    _ ≤ (K : ℝ) * M + (K : ℝ) ^ 3 * Real.sqrt p * Real.log p := by linarith

private lemma norm_sum_Icc_mulChar_factorial_le_of_param {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {N K : ℕ} (hNp : N < p) (hK1 : 1 ≤ K) (hKN : K ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 N, χ (n ! : ZMod p)‖ ≤
      (N : ℝ) / Real.sqrt K + Real.sqrt ((K : ℝ) * N * Real.sqrt p * Real.log p) + (K : ℝ) := by
  set M := N - K
  set S : ℂ := ∑ n ∈ Finset.Icc 1 N, χ (n ! : ZMod p)
  let f : ℕ → ℕ → ℂ := fun n k ↦ χ (∏ i ∈ Finset.Icc 1 k, ((n : ZMod p) + (i : ZMod p)))
  have hshift_one : ∀ k ∈ Finset.Icc 1 K,
      ‖S - ∑ n ∈ Finset.Icc 1 M, χ ((n + k)! : ZMod p)‖ ≤ (K : ℝ) := fun k hk ↦ by
    rcases mem_Icc.mp hk with ⟨hk1, hkK⟩
    set Ak : Finset ℕ := Finset.Icc (k + 1) (M + k)
    have hsub : Ak ⊆ Finset.Icc 1 N := fun m hm ↦ by simp only [Ak, mem_Icc] at hm ⊢; omega
    have hAk_sum : ∑ m ∈ Ak, χ (m ! : ZMod p) = ∑ n ∈ Finset.Icc 1 M, χ ((n + k)! : ZMod p) :=
      (Finset.sum_nbij (· + k) (fun n hn ↦ by simp only [Ak, mem_Icc] at hn ⊢; omega)
        (fun _ _ _ _ h ↦ by dsimp at h; omega)
        (fun m hm ↦ ⟨m - k, by simp only [Ak, mem_coe, mem_Icc] at hm ⊢; omega, by
          simp only [Ak, mem_coe, mem_Icc] at hm; dsimp; omega⟩)
        (fun _ _ ↦ rfl)).symm
    have hdiff : S - ∑ n ∈ Finset.Icc 1 M, χ ((n + k)! : ZMod p) =
        ∑ m ∈ Finset.Icc 1 N \ Ak, χ (m ! : ZMod p) := by
      rw [← hAk_sum, sub_eq_iff_eq_add]
      exact (Finset.sum_sdiff (f := fun m ↦ χ (m ! : ZMod p)) hsub).symm
    have hcard : (Finset.Icc 1 N \ Ak).card = K := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Icc]; omega
    rw [hdiff]
    calc ‖∑ m ∈ Finset.Icc 1 N \ Ak, χ (m ! : ZMod p)‖
        ≤ ∑ m ∈ Finset.Icc 1 N \ Ak, ‖χ (m ! : ZMod p)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 N \ Ak, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ norm_mulChar_le_one χ _
      _ = (K : ℝ) := by simp [hcard]
  have hK_mul_S : (K : ℝ) * ‖S‖ ≤
      (∑ n ∈ Finset.Icc 1 M, ‖∑ k ∈ Finset.Icc 1 K, f n k‖) + (K : ℝ) ^ 2 := by
    have hcomb : (K : ℂ) * S - ∑ n ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 K, χ ((n + k)! : ZMod p) =
        ∑ k ∈ Finset.Icc 1 K, (S - ∑ n ∈ Finset.Icc 1 M, χ ((n + k)! : ZMod p)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show K + 1 - 1 = K by omega, nsmul_eq_mul, Finset.sum_comm]
    have hnorm_diff :
        ‖(K : ℂ) * S - ∑ n ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 K, χ ((n + k)! : ZMod p)‖ ≤
          (K : ℝ) ^ 2 := by
      rw [hcomb]
      calc ‖∑ k ∈ Finset.Icc 1 K, (S - ∑ n ∈ Finset.Icc 1 M, χ ((n + k)! : ZMod p))‖
          ≤ ∑ _k ∈ Finset.Icc 1 K, (K : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum hshift_one)
        _ = (K : ℝ) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul, sq]
    have hfact : ∀ n ∈ Finset.Icc 1 M,
        ‖∑ k ∈ Finset.Icc 1 K, χ ((n + k)! : ZMod p)‖ ≤ ‖∑ k ∈ Finset.Icc 1 K, f n k‖ := by
      intro n _
      have heq : ∑ k ∈ Finset.Icc 1 K, χ ((n + k)! : ZMod p) =
          χ (n ! : ZMod p) * ∑ k ∈ Finset.Icc 1 K, f n k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [factorial_add_eq_mul_prod n k, Nat.cast_mul, map_mul, Nat.cast_prod]
        congr 2; exact Finset.prod_congr rfl fun i _ ↦ Nat.cast_add n i
      rw [heq, norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_mulChar_le_one χ _) (norm_nonneg _)).trans_eq
        (one_mul _)
    have h1 := norm_add_le
      ((K : ℂ) * S - ∑ n ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 K, χ ((n + k)! : ZMod p))
      (∑ n ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 K, χ ((n + k)! : ZMod p))
    rw [sub_add_cancel, norm_mul, Complex.norm_natCast] at h1
    have h2 := (norm_sum_le _ _).trans (Finset.sum_le_sum hfact)
    linarith
  have hsecond := shift_second_moment_le hχ (show M + K < p by omega)
  have hcs : (∑ n ∈ Finset.Icc 1 M, ‖∑ k ∈ Finset.Icc 1 K, f n k‖) ^ 2 ≤
      (M : ℝ) * ((K : ℝ) * M + (K : ℝ) ^ 3 * Real.sqrt p * Real.log p) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M) (fun _ ↦ (1 : ℝ))
      (fun n ↦ ‖∑ k ∈ Finset.Icc 1 K, f n k‖)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc,
      show M + 1 - 1 = M by omega, nsmul_eq_mul, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg M))
  have hMN : (M : ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le N K)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hlog_nn : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hcs_N : (∑ n ∈ Finset.Icc 1 M, ‖∑ k ∈ Finset.Icc 1 K, f n k‖) ^ 2 ≤
      (K : ℝ) * (N : ℝ) ^ 2 + (K : ℝ) ^ 3 * (N : ℝ) * Real.sqrt p * Real.log p := by
    have h2 : (M : ℝ) * ((K : ℝ) * M + (K : ℝ) ^ 3 * Real.sqrt p * Real.log p) ≤
        (N : ℝ) * ((K : ℝ) * N + (K : ℝ) ^ 3 * Real.sqrt p * Real.log p) :=
      mul_le_mul hMN (by nlinarith) (by positivity) (Nat.cast_nonneg N)
    linarith [hcs.trans h2]
  have hsum_bound : ∑ n ∈ Finset.Icc 1 M, ‖∑ k ∈ Finset.Icc 1 K, f n k‖ ≤
      (N : ℝ) * Real.sqrt K + (K : ℝ) * Real.sqrt ((K : ℝ) * N * Real.sqrt p * Real.log p) := by
    have hsplit := (Real.le_sqrt_of_sq_le hcs_N).trans (sqrt_add_le_sqrt_add_sqrt
      (show 0 ≤ (K : ℝ) * (N : ℝ) ^ 2 by positivity)
      (show 0 ≤ (K : ℝ) ^ 3 * (N : ℝ) * Real.sqrt p * Real.log p by positivity))
    have hs1 : Real.sqrt ((K : ℝ) * (N : ℝ) ^ 2) = (N : ℝ) * Real.sqrt K := by
      rw [Real.sqrt_mul (Nat.cast_nonneg K), Real.sqrt_sq (Nat.cast_nonneg N), mul_comm]
    have hs2 : Real.sqrt ((K : ℝ) ^ 3 * (N : ℝ) * Real.sqrt p * Real.log p) =
        (K : ℝ) * Real.sqrt ((K : ℝ) * N * Real.sqrt p * Real.log p) := by
      rw [show (K : ℝ) ^ 3 * (N : ℝ) * Real.sqrt p * Real.log p =
          (K : ℝ) ^ 2 * ((K : ℝ) * N * Real.sqrt p * Real.log p) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg K)]
    linarith
  have hdiv_sqrt : (K : ℝ) * ((N : ℝ) / Real.sqrt K) = (N : ℝ) * Real.sqrt K := by
    have hne : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
    rw [mul_div_assoc', div_eq_iff hne, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg K), mul_comm]
  have hKS_final : (K : ℝ) * ‖S‖ ≤
      (K : ℝ) * ((N : ℝ) / Real.sqrt K +
        Real.sqrt ((K : ℝ) * N * Real.sqrt p * Real.log p) + (K : ℝ)) := by
    rw [mul_add, mul_add, hdiv_sqrt]; nlinarith
  exact le_of_mul_le_mul_left hKS_final hK_pos

/-- **Garaev--Luca--Shparlinski Incomplete Factorial Character Sum Bound**: for any prime $p$,
nontrivial multiplicative character $\chi$ on $\mathbb{Z}/p\mathbb{Z}$, and $1 \le N < p$,
$\bigl\|\sum_{n=1}^{N} \chi(n!)\bigr\| \le 6 N^{3/4} p^{1/8} (\log p)^{1/4}$. -/
theorem norm_sum_Icc_mulChar_factorial_le {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {N : ℕ} (hN1 : 1 ≤ N) (hNp : N < p) :
    ‖∑ n ∈ Finset.Icc 1 N, χ (n ! : ZMod p)‖ ≤
      6 * (N : ℝ) ^ ((3 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 8) * (Real.log p) ^ ((1 : ℝ) / 4) := by
  have hp3 : 3 ≤ p := three_le_of_mulChar_ne_one hχ
  have hlog1 : (1 : ℝ) ≤ Real.log p := one_le_log_of_three_le hp3
  have hlog_pos : (0 : ℝ) < Real.log p := by linarith
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1_r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  set X : ℝ := (N : ℝ) ^ ((3 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 8) * (Real.log p) ^ ((1 : ℝ) / 4)
  set T : ℝ := (N : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ (-(1 : ℝ) / 4) * (Real.log p) ^ (-(1 : ℝ) / 2)
  have hX_pos : 0 < X := by positivity
  have hT_pos : 0 < T := by positivity
  have hXT : (N : ℝ) = X * Real.sqrt T := by
    rw [Real.sqrt_eq_rpow]; dsimp only [X, T]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hlog_pos.le]
    have e1 : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2 * ((1 : ℝ) / 2)) = N := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have e2 : (p : ℝ) ^ ((1 : ℝ) / 8) * (p : ℝ) ^ (-(1 : ℝ) / 4 * ((1 : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add hp_pos]; norm_num
    have e3 : (Real.log p) ^ ((1 : ℝ) / 4) * (Real.log p) ^ (-(1 : ℝ) / 2 * ((1 : ℝ) / 2)) = 1 :=
      by rw [← Real.rpow_add hlog_pos]; norm_num
    have hprod : ((N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2 * ((1 : ℝ) / 2))) *
        ((p : ℝ) ^ ((1 : ℝ) / 8) * (p : ℝ) ^ (-(1 : ℝ) / 4 * ((1 : ℝ) / 2))) *
        ((Real.log p) ^ ((1 : ℝ) / 4) * (Real.log p) ^ (-(1 : ℝ) / 2 * ((1 : ℝ) / 2))) = N := by
      rw [e1, e2, e3]; ring
    exact hprod.symm.trans (by ring)
  by_cases hT : T < 1
  · have htriv : ‖∑ n ∈ Finset.Icc 1 N, χ (n ! : ZMod p)‖ ≤ (N : ℝ) :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_mulChar_le_one χ _)).trans_eq
        (by rw [Finset.sum_const, Nat.card_Icc]; simp)
    have hsqrt_le : Real.sqrt T ≤ 1 := by rw [Real.sqrt_le_one]; exact hT.le
    nlinarith
  · push Not at hT
    set K : ℕ := Nat.floor T
    have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have := Nat.floor_eq_zero.mp h0; linarith
    have hK_le_T : (K : ℝ) ≤ T := Nat.floor_le hT_pos.le
    have hT_le_N : T ≤ (N : ℝ) := by
      have h1 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)).trans_eq (Real.rpow_one _)
      have h2 : (p : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
      have h3 : (Real.log p) ^ (-(1 : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlog1 (by norm_num)
      have h23 : (p : ℝ) ^ (-(1 : ℝ) / 4) * (Real.log p) ^ (-(1 : ℝ) / 2) ≤ 1 := by
        nlinarith [Real.rpow_nonneg hp_pos.le (-(1 : ℝ) / 4),
          Real.rpow_nonneg hlog_pos.le (-(1 : ℝ) / 2)]
      calc T = (N : ℝ) ^ ((1 : ℝ) / 2) *
              ((p : ℝ) ^ (-(1 : ℝ) / 4) * (Real.log p) ^ (-(1 : ℝ) / 2)) := by dsimp [T]; ring
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left h23 (by positivity)
        _ ≤ (N : ℝ) := by linarith
    have hKN : K ≤ N := by exact_mod_cast hK_le_T.trans hT_le_N
    have hT_lt_2K : T / 2 ≤ (K : ℝ) := by
      have := Nat.lt_floor_add_one T; have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1; linarith
    have hmain := norm_sum_Icc_mulChar_factorial_le_of_param hχ hNp hK1 hKN
    have hsqrt_T_id : (N : ℝ) / Real.sqrt T = X :=
      (div_eq_iff (Real.sqrt_pos.mpr hT_pos).ne').mpr hXT
    have hsqrt_TN_id : Real.sqrt (T * (N : ℝ) * Real.sqrt p * Real.log p) = X := by
      have hsq_eq : T * (N : ℝ) * Real.sqrt p * Real.log p = X ^ 2 := by
        dsimp only [X, T]; rw [Real.sqrt_eq_rpow]
        have e1 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) = ((N : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le,
            show (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ (1 : ℝ)
              by rw [Real.rpow_one], ← Real.rpow_add hN_pos]; norm_num
        have e2 : (p : ℝ) ^ (-(1 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 2) =
            ((p : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le,
            ← Real.rpow_add hp_pos]; norm_num
        have e3 : (Real.log p) ^ (-(1 : ℝ) / 2) * Real.log p =
            ((Real.log p) ^ ((1 : ℝ) / 4)) ^ 2 := by
          rw [← Real.rpow_natCast ((Real.log p) ^ _), ← Real.rpow_mul hlog_pos.le,
            show (Real.log p) ^ (-(1 : ℝ) / 2) * Real.log p =
              (Real.log p) ^ (-(1 : ℝ) / 2) * (Real.log p) ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hlog_pos]; norm_num
        calc (N : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ (-(1 : ℝ) / 4) * (Real.log p) ^ (-(1 : ℝ) / 2) *
              (N : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 2) * Real.log p
            = ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ)) *
              ((p : ℝ) ^ (-(1 : ℝ) / 4) * (p : ℝ) ^ ((1 : ℝ) / 2)) *
              ((Real.log p) ^ (-(1 : ℝ) / 2) * Real.log p) := by ring
          _ = _ := by rw [e1, e2, e3]; ring
      rw [hsq_eq, Real.sqrt_sq hX_pos.le]
    have hb1 : (N : ℝ) / Real.sqrt K ≤ 2 * X := by
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc (N : ℝ) / Real.sqrt K
          ≤ (N : ℝ) / Real.sqrt (T / 2) :=
            div_le_div_of_nonneg_left hN_pos.le (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt hT_lt_2K)
        _ = Real.sqrt 2 * ((N : ℝ) / Real.sqrt T) := by
            rw [Real.sqrt_div hT_pos.le 2]
            field_simp [(Real.sqrt_pos.mpr hT_pos).ne', (Real.sqrt_pos.mpr two_pos).ne']
        _ = Real.sqrt 2 * X := by rw [hsqrt_T_id]
        _ ≤ 2 * X := mul_le_mul_of_nonneg_right hsqrt2_le hX_pos.le
    have hb2 : Real.sqrt ((K : ℝ) * N * Real.sqrt p * Real.log p) ≤ X := by
      rw [← hsqrt_TN_id]; refine Real.sqrt_le_sqrt ?_
      have hfac : 0 ≤ (N : ℝ) * Real.sqrt p * Real.log p := by positivity
      calc (K : ℝ) * N * Real.sqrt p * Real.log p = (K : ℝ) * ((N : ℝ) * Real.sqrt p * Real.log p)
            := by ring
        _ ≤ T * ((N : ℝ) * Real.sqrt p * Real.log p) := mul_le_mul_of_nonneg_right hK_le_T hfac
        _ = T * (N : ℝ) * Real.sqrt p * Real.log p := by ring
    have hb3 : (K : ℝ) ≤ X := hK_le_T.trans <| by
      dsimp only [T, X]
      exact mul_le_mul (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num))
        (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)) (by positivity) (by positivity))
        (Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)) (by positivity) (by positivity)
    linarith

/-! ### 4. Multiplicative Parseval identity and seven-factorial criterion -/

private lemma sum_mulChar_norm_sq_eq (S : Finset (ZMod p)) (hS : ∀ s ∈ S, s ≠ 0) :
    ∑ χ : DirichletCharacter ℂ p, ‖∑ s ∈ S, χ s‖ ^ 2 = ((p : ℝ) - 1) * (S.card : ℝ) := by
  have _ : NeZero (Monoid.exponent (ZMod p)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod p)ˣ) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  have hcast :
      Complex.ofReal (∑ χ : DirichletCharacter ℂ p, ‖∑ s ∈ S, χ s‖ ^ 2) =
        Complex.ofReal (((p : ℝ) - 1) * (S.card : ℝ)) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_one]
    have hexpand : ∀ χ : DirichletCharacter ℂ p,
        ((‖∑ s ∈ S, χ s‖ : ℂ) ^ 2) = ∑ s₁ ∈ S, ∑ s₂ ∈ S, χ s₂⁻¹ * χ s₁ := fun χ ↦ by
      rw [show ((‖∑ s ∈ S, χ s‖ : ℂ) ^ 2) =
          (∑ s ∈ S, χ s) * starRingEnd ℂ (∑ s ∈ S, χ s) by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
      have hconj : starRingEnd ℂ (χ s₂) = χ s₂⁻¹ := by
        have h1 : starRingEnd ℂ (χ s₂) = (χ s₂)⁻¹ := by
          have h := MulChar.star_apply' χ s₂
          rw [RCLike.star_def, MulChar.inv_apply_eq_inv'] at h; exact h
        have h2 : χ s₂⁻¹ * χ s₂ = 1 := by rw [← map_mul, inv_mul_cancel₀ (hS s₂ hs₂), map_one]
        exact h1.trans (eq_inv_of_mul_eq_one_left h2).symm
      rw [hconj, mul_comm]
    rw [Finset.sum_congr rfl fun χ _ ↦ hexpand χ, Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    have horth : ∀ s₁ ∈ S,
        (∑ s₂ ∈ S, ∑ χ : DirichletCharacter ℂ p, χ s₂⁻¹ * χ s₁) = (p : ℂ) - 1 := fun s₁ hs₁ ↦ by
      have hinner : ∀ s₂ ∈ S, (∑ χ : DirichletCharacter ℂ p, χ s₂⁻¹ * χ s₁) =
            if s₂ = s₁ then ((p.totient : ℕ) : ℂ) else 0 := fun s₂ hs₂ ↦
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr (hS s₂ hs₂)) s₁
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left hs₁,
        Nat.totient_prime (Fact.out : p.Prime), Nat.cast_sub (Fact.out : p.Prime).one_le,
        Nat.cast_one]
    rw [Finset.sum_congr rfl horth, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact Complex.ofReal_injective hcast

/-- **Seven-Factorial Multiplicative Representation Criterion**: for any prime $p$, $1 \le N < p$,
and $a \in (\mathbb{Z}/p\mathbb{Z})^\times$, letting $A = \{n! \bmod p : 1 \le n \le N\}$ and
$S = A \cdot A$, if
$216 p^{3/8} (p - 1) (\log p)^{3/4} < N^{3/4} |S|$,
then $a$ is a product of seven factorials $n_1! \cdots n_7! \bmod p$ with $1 \le n_i \le N$. -/
theorem exists_fin_seven_factorial_prod_eq_of_lt_card_mul {N : ℕ} (hN1 : 1 ≤ N) (hNp : N < p)
    {a : ZMod p} (ha : a ≠ 0)
    (hcard :
      let A : Finset (ZMod p) := (Finset.Icc 1 N).image (fun n ↦ (n ! : ZMod p))
      let S : Finset (ZMod p) := A * A
      216 * (p : ℝ) ^ ((3 : ℝ) / 8) * ((p : ℝ) - 1) * (Real.log p) ^ ((3 : ℝ) / 4) <
        (N : ℝ) ^ ((3 : ℝ) / 4) * (S.card : ℝ)) :
    ∃ n : Fin 7 → ℕ, (∀ i : Fin 7, 1 ≤ n i ∧ n i ≤ N) ∧
      ∏ i : Fin 7, ((n i)! : ZMod p) = a := by
  classical
  have _ : NeZero (Monoid.exponent (ZMod p)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod p)ˣ) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  set I : Finset ℕ := Finset.Icc 1 N
  set A : Finset (ZMod p) := I.image (fun n ↦ (n ! : ZMod p))
  set S : Finset (ZMod p) := A * A
  have hA_ne : ∀ x ∈ A, x ≠ 0 := fun x hx ↦ by
    rcases mem_image.mp hx with ⟨n, hn, rfl⟩
    exact factorial_cast_ne_zero (lt_of_le_of_lt (mem_Icc.mp hn).2 hNp)
  have hS_ne : ∀ s ∈ S, s ≠ 0 := fun s hs ↦ by
    rcases Finset.mem_mul.mp hs with ⟨x, hx, y, hy, rfl⟩
    exact mul_ne_zero (hA_ne x hx) (hA_ne y hy)
  have hS_pos : (0 : ℝ) < S.card := by
    have h1A : ((1 ! : ℕ) : ZMod p) ∈ A := mem_image_of_mem _ (mem_Icc.mpr ⟨le_rfl, hN1⟩)
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, Finset.mul_mem_mul h1A h1A⟩)
  set Dom := I ×ˢ (I ×ˢ (I ×ˢ (S ×ˢ S)))
  let prod5 : ℕ × (ℕ × (ℕ × (ZMod p × ZMod p))) → ZMod p :=
    fun t ↦ (t.1 ! : ZMod p) * (t.2.1 ! : ZMod p) * (t.2.2.1 ! : ZMod p) * t.2.2.2.1 * t.2.2.2.2
  set Sol := Dom.filter (fun t ↦ prod5 t = a)
  have horth_count :
      (((p - 1 : ℕ) : ℂ) * (Sol.card : ℂ)) =
        ∑ χ : DirichletCharacter ℂ p,
          χ a⁻¹ * (∑ n ∈ I, χ (n ! : ZMod p)) ^ 3 * (∑ s ∈ S, χ s) ^ 2 := by
    have hsum_dom : (∑ t ∈ Dom, ∑ χ : DirichletCharacter ℂ p, χ a⁻¹ * χ (prod5 t)) =
        ((p - 1 : ℕ) : ℂ) * (Sol.card : ℂ) := by
      have hinner : ∀ t ∈ Dom, (∑ χ : DirichletCharacter ℂ p, χ a⁻¹ * χ (prod5 t)) =
          if prod5 t = a then ((p - 1 : ℕ) : ℂ) else 0 := fun t _ ↦ by
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr ha) (prod5 t),
          Nat.totient_prime (Fact.out : p.Prime)]
        by_cases h : prod5 t = a
        · simp [h]
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
    rw [← hsum_dom, Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hfact : ∑ t ∈ Dom, χ a⁻¹ * χ (prod5 t) =
        χ a⁻¹ * ((∑ n ∈ I, χ (n ! : ZMod p)) * ((∑ n ∈ I, χ (n ! : ZMod p)) *
          ((∑ n ∈ I, χ (n ! : ZMod p)) * ((∑ s ∈ S, χ s) * (∑ s ∈ S, χ s))))) := by
      simp only [Dom, prod5, Finset.sum_product, map_mul]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfact]; ring
  set E : ℂ := ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ p)).erase 1,
    χ a⁻¹ * (∑ n ∈ I, χ (n ! : ZMod p)) ^ 3 * (∑ s ∈ S, χ s) ^ 2
  have hmain_eq : (((p - 1 : ℕ) : ℂ) * (Sol.card : ℂ)) = (N : ℂ) ^ 3 * (S.card : ℂ) ^ 2 + E := by
    rw [horth_count, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ p))]
    congr 1
    have h1a : (1 : DirichletCharacter ℂ p) a⁻¹ = 1 :=
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (inv_ne_zero ha))
    have h1I : ∑ n ∈ I, (1 : DirichletCharacter ℂ p) (n ! : ZMod p) = (N : ℂ) := by
      rw [Finset.sum_congr rfl fun n hn ↦ MulChar.one_apply (isUnit_iff_ne_zero.mpr
        (factorial_cast_ne_zero (lt_of_le_of_lt (mem_Icc.mp hn).2 hNp)))]
      simp
    have h1S : ∑ s ∈ S, (1 : DirichletCharacter ℂ p) s = (S.card : ℂ) := by
      rw [Finset.sum_congr rfl fun s hs ↦ MulChar.one_apply (isUnit_iff_ne_zero.mpr (hS_ne s hs))]
      simp
    rw [h1a, h1I, h1S, one_mul]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
  set B3 : ℝ :=
    216 * (N : ℝ) ^ ((9 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 8) * (Real.log p) ^ ((3 : ℝ) / 4)
  have hE_bound : ‖E‖ ≤ B3 * (((p : ℝ) - 1) * (S.card : ℝ)) := by
    have hterm_le : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ p)).erase 1,
        ‖χ a⁻¹ * (∑ n ∈ I, χ (n ! : ZMod p)) ^ 3 * (∑ s ∈ S, χ s) ^ 2‖ ≤
          B3 * ‖∑ s ∈ S, χ s‖ ^ 2 := fun χ hχ_mem ↦ by
      have hχ : (χ : MulChar (ZMod p) ℂ) ≠ 1 := Finset.ne_of_mem_erase hχ_mem
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have hcub : ‖∑ n ∈ I, χ (n ! : ZMod p)‖ ^ 3 ≤ B3 := by
        refine (pow_le_pow_left₀ (norm_nonneg _)
          (norm_sum_Icc_mulChar_factorial_le hχ hN1 hNp) 3).trans_eq ?_
        dsimp only [B3]
        rw [mul_pow, mul_pow, mul_pow,
          ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le,
          ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le,
          ← Real.rpow_natCast ((Real.log p) ^ _), ← Real.rpow_mul hlog_nn]
        norm_num
      have h12 : ‖χ a⁻¹‖ * ‖∑ n ∈ I, χ (n ! : ZMod p)‖ ^ 3 ≤ B3 :=
        (mul_le_mul (norm_mulChar_le_one χ a⁻¹) hcub (by positivity) zero_le_one).trans_eq
          (one_mul B3)
      exact mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
    calc ‖E‖
        ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ p)).erase 1,
            B3 * ‖∑ s ∈ S, χ s‖ ^ 2 := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
      _ = B3 * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ p)).erase 1,
            ‖∑ s ∈ S, χ s‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ B3 * ∑ χ : DirichletCharacter ℂ p, ‖∑ s ∈ S, χ s‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
              sq_nonneg _) (by positivity)
      _ = B3 * (((p : ℝ) - 1) * (S.card : ℝ)) := by rw [sum_mulChar_norm_sq_eq S hS_ne]
  have hE_lt : ‖E‖ < (N : ℝ) ^ 3 * (S.card : ℝ) ^ 2 := by
    have hmul_lt := mul_lt_mul_of_pos_right hcard (show 0 < (N : ℝ) ^ ((9 : ℝ) / 4) * (S.card : ℝ)
      by positivity)
    have hN3 : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((9 : ℝ) / 4) = (N : ℝ) ^ 3 := by
      rw [← Real.rpow_add hN_pos, show ((3 : ℝ) / 4 + (9 : ℝ) / 4) = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
    have hlhs : (216 * (p : ℝ) ^ ((3 : ℝ) / 8) * ((p : ℝ) - 1) * (Real.log p) ^ ((3 : ℝ) / 4)) *
        ((N : ℝ) ^ ((9 : ℝ) / 4) * (S.card : ℝ)) = B3 * (((p : ℝ) - 1) * (S.card : ℝ)) := by
      dsimp only [B3]; ring
    have hrhs : ((N : ℝ) ^ ((3 : ℝ) / 4) * (S.card : ℝ)) *
        ((N : ℝ) ^ ((9 : ℝ) / 4) * (S.card : ℝ)) = (N : ℝ) ^ 3 * (S.card : ℝ) ^ 2 := by
      rw [show ((N : ℝ) ^ ((3 : ℝ) / 4) * (S.card : ℝ)) *
          ((N : ℝ) ^ ((9 : ℝ) / 4) * (S.card : ℝ)) =
        ((N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((9 : ℝ) / 4)) * (S.card : ℝ) ^ 2 by ring, hN3]
    rw [hlhs, hrhs] at hmul_lt; exact hE_bound.trans_lt hmul_lt
  have hSol_ne : Sol.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hmain_eq
    have hE_norm : ‖E‖ = (N : ℝ) ^ 3 * (S.card : ℝ) ^ 2 := by
      rw [eq_neg_of_add_eq_zero_right hmain_eq.symm, norm_neg, norm_mul, norm_pow, norm_pow,
        Complex.norm_natCast, Complex.norm_natCast]
    linarith
  obtain ⟨⟨n₁, n₂, n₃, s₁, s₂⟩, ht⟩ := hSol_ne
  rcases mem_filter.mp ht with ⟨htDom, htProd⟩
  simp only [Dom, mem_product] at htDom
  rcases htDom with ⟨hn₁, hn₂, hn₃, hs₁, hs₂⟩
  rcases Finset.mem_mul.mp hs₁ with ⟨a₄, ha₄, a₅, ha₅, hs₁_eq⟩
  rcases Finset.mem_mul.mp hs₂ with ⟨a₆, ha₆, a₇, ha₇, hs₂_eq⟩
  rcases mem_image.mp ha₄ with ⟨n₄, hn₄, rfl⟩
  rcases mem_image.mp ha₅ with ⟨n₅, hn₅, rfl⟩
  rcases mem_image.mp ha₆ with ⟨n₆, hn₆, rfl⟩
  rcases mem_image.mp ha₇ with ⟨n₇, hn₇, rfl⟩
  refine ⟨![n₁, n₂, n₃, n₄, n₅, n₆, n₇], fun i ↦ ?_, ?_⟩
  · fin_cases i <;> exact mem_Icc.mp ‹_›
  · simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    dsimp only [prod5] at htProd; rw [← htProd, ← hs₁_eq, ← hs₂_eq]; ring

/-! ### 5. Concrete non-vacuity witnesses at `p = 5` -/

/-- **Non-vacuity witness (`p = 5`) for `norm_sum_Icc_mulChar_prod_shift_le`**: exhibits a
nontrivial multiplicative character $\chi$ on $\mathbb{Z}/5\mathbb{Z}$ and a nontrivial arithmetic
progression $I = \{0, 1, 2\} \subseteq \mathbb{Z}/5\mathbb{Z}$ satisfying all hypotheses and the
stated incomplete character sum bound. -/
theorem nonvacuity_incomplete_shift_char_sum_mod_five :
    ∃ (χ : MulChar (ZMod 5) ℂ) (I : Finset (ZMod 5)),
      χ ≠ 1 ∧ I.IsArithProgression ∧ I.card = 3 ∧
      ‖∑ x ∈ I, χ (∏ i ∈ Finset.Icc (0 + 1 : ℕ) 2, (x + (i : ZMod 5)))‖ ≤
        3 * ((2 - 0 : ℕ) : ℝ) * Real.sqrt 5 * Real.log 5 := by
  have hcard : ((Finset.range 3).image (fun k : ℕ ↦ (0 : ZMod 5) + k • (1 : ZMod 5))).card = 3 := by
    decide
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨χ, hχ, _, _⟩ := nonvacuity_witness_mod_five
  refine ⟨χ, (Finset.range 3).image (fun k : ℕ ↦ (0 : ZMod 5) + k • (1 : ZMod 5)), hχ,
    Finset.isArithProgression_image_range 0 1 3, hcard,
    norm_sum_Icc_mulChar_prod_shift_le hχ (Finset.isArithProgression_image_range 0 1 3)
      (by omega) (by omega)⟩

/-- **Non-vacuity witness (`p = 5`, `N = 3`) for `norm_sum_Icc_mulChar_factorial_le`**: exhibits a
nontrivial multiplicative character $\chi$ on $\mathbb{Z}/5\mathbb{Z}$ verifying all hypotheses and
the Garaev--Luca--Shparlinski incomplete factorial character sum bound at $N = 3$. -/
theorem nonvacuity_factorial_char_sum_mod_five :
    ∃ χ : MulChar (ZMod 5) ℂ, χ ≠ 1 ∧
      ‖∑ n ∈ Finset.Icc 1 3, χ (n ! : ZMod 5)‖ ≤
        6 * (3 : ℝ) ^ ((3 : ℝ) / 4) * (5 : ℝ) ^ ((1 : ℝ) / 8) *
          (Real.log 5) ^ ((1 : ℝ) / 4) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨χ, hχ, _, _⟩ := nonvacuity_witness_mod_five
  exact ⟨χ, hχ, norm_sum_Icc_mulChar_factorial_le hχ (by omega) (by omega)⟩

/-- **Concrete seven-factorial witness (`p = 5`, `N = 3`)**: every nonzero residue modulo $5$ is a
product of seven factorials $n_1! \cdots n_7!$ with $1 \le n_i \le 3$. -/
theorem exists_fin_seven_factorial_prod_mod_five {a : ZMod 5} (ha : a ≠ 0) :
    ∃ n : Fin 7 → ℕ, (∀ i : Fin 7, 1 ≤ n i ∧ n i ≤ 3) ∧
      ∏ i : Fin 7, ((n i)! : ZMod 5) = a := by
  fin_cases a
  · exact absurd rfl ha
  · refine ⟨![1, 1, 1, 1, 1, 1, 1], fun i ↦ by fin_cases i <;> simp, ?_⟩
    simp [Fin.prod_univ_succ]; rfl
  · refine ⟨![2, 1, 1, 1, 1, 1, 1], fun i ↦ by fin_cases i <;> simp, ?_⟩
    simp [Fin.prod_univ_succ]; rfl
  · refine ⟨![2, 2, 2, 1, 1, 1, 1], fun i ↦ by fin_cases i <;> simp, ?_⟩
    simp [Fin.prod_univ_succ]; rfl
  · refine ⟨![2, 2, 1, 1, 1, 1, 1], fun i ↦ by fin_cases i <;> simp, ?_⟩
    simp [Fin.prod_univ_succ]; rfl

end ZMod
