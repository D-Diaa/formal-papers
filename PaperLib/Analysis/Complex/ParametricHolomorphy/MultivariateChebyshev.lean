module

public import PaperLib.Analysis.Complex.ParametricHolomorphy.Basic
public import PaperLib.NumericalAnalysis.Approximation.VectorBernsteinEllipse
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
import Mathlib.Analysis.Calculus.ParametricCircleIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Stechkin Inequalities and Multivariate Banach-Valued Chebyshev Expansions

This module develops the finite-dimensional and multi-index analytic building blocks for
infinite-dimensional parametric holomorphy on `Analysis.paramCube`:

1. **Non-sorting and monotone lower-set Stechkin tail inequalities**
   (`Analysis.exists_finset_card_le_tsum_compl_le`,
   `Analysis.exists_lowerSet_card_le_tsum_compl_le`): direct threshold-based finite index selection
   bounding $\ell^1$ tails by $\ell^p$ norms ($0 < p < 1$) without rearrangements, automatically
   yielding downward-closed index sets with total degree $< n$ for antitone majorants on
   $\mathbb{N}^J$.
2. **Multivariate Banach-valued Chebyshev expansions and Cauchy poly-ellipse decay**
   (`Analysis.multiChebyshevCoeff`, `Analysis.norm_multiChebyshevCoeff_le_and_hasSum`): iterated
   coordinate Chebyshev coefficients on $[-1, 1]^m$, exponential decay
   $\|c_\nu(g)\| \le M \cdot 2^{\|\nu\|_0} \prod_j r_j^{-\nu_j}$ for holomorphic extensions on
   open poly-Bernstein ellipses, and absolute series convergence on `Analysis.truncParamCube m`.
3. **Poly-ellipse embedding helpers** (`Analysis.embedPoly`, `Analysis.continuous_embedPoly`,
   `Analysis.embedPoly_mapsTo_closed`, `Analysis.embedPoly_mapsTo_open`,
   `Analysis.embedPoly_update_differentiableAt`, `Analysis.embedPoly_ofReal_eq_paramZeroPad`) for
   restricting $(b, p, \varepsilon)$-holomorphic maps on $\mathbb{C}^{\mathbb{N}}$ to finite
   poly-ellipses.

## Main declarations

* `Analysis.exists_finset_card_le_tsum_compl_le`
* `Analysis.exists_lowerSet_card_le_tsum_compl_le`
* `Analysis.multiChebyshevCoeff`
* `Analysis.norm_multiChebyshevCoeff_le_and_hasSum`
* `Analysis.embedPoly`
-/

public section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace Analysis

/-! ### Non-sorting and monotone lower-set Stechkin tail inequalities -/

/-- **Non-sorting Stechkin inequality**: on any index type $\iota$, if $0 < p < 1$, $a_i \ge 0$,
and $\sum_i a_i^p < \infty$, then $a$ is summable and for every $L \in \mathbb{N}$ there exists a
finite subset $\Lambda \subseteq \iota$ with $|\Lambda| \le L$ and
$\sum_{i \notin \Lambda} a_i \le (\sum_i a_i^p)^{1/p} (L + 1)^{-(1/p - 1)}$. -/
theorem exists_finset_card_le_tsum_compl_le {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable (fun i ↦ (a i) ^ p)) (L : ℕ) :
    ∃ Λ : Finset ι, Λ.card ≤ L ∧ Summable a ∧
      (∑' i : {i // i ∉ Λ}, a i) ≤
        (∑' i, (a i) ^ p) ^ (1 / p) * ((L : ℝ) + 1) ^ (-(1 / p - 1)) := by
  classical
  set S : ℝ := ∑' i, (a i) ^ p
  have hpow_nn : ∀ i, 0 ≤ (a i) ^ p := fun i ↦ Real.rpow_nonneg (ha i) p
  have hS_nn : 0 ≤ S := tsum_nonneg hpow_nn
  set N : ℝ := (L : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have ha0 : ∀ i, a i = 0 := fun i ↦ by
      have hi0 : (a i) ^ p = 0 := le_antisymm
        (by simpa [S, ← hS0] using hs.sum_le_tsum {i} fun j _ ↦ hpow_nn j) (hpow_nn i)
      rcases (ha i).eq_or_lt with h0 | hpos
      · exact h0.symm
      · exact absurd hi0 (Real.rpow_pos_of_pos hpos p).ne'
    refine ⟨∅, Nat.zero_le L, ?_, ?_⟩
    · simp [funext ha0]
    · simp only [ha0, tsum_zero]
      exact mul_nonneg (Real.rpow_nonneg hS_nn _) (Real.rpow_nonneg hN_pos.le _)
  · set τ : ℝ := (S / N) ^ (1 / p)
    have hSN_pos : 0 < S / N := div_pos hS_pos hN_pos
    have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hSN_pos (1 / p)
    have hτ_pow : τ ^ p = S / N := by
      dsimp [τ]; rw [← Real.rpow_mul hSN_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    let A : Set ι := {i : ι | τ < a i}
    have hcard_le : ∀ F : Finset ι, (F : Set ι) ⊆ A → F.card ≤ L := fun F hFA ↦ by
      rcases F.eq_empty_or_nonempty with rfl | hFne
      · exact Nat.zero_le L
      · have hlt : (F.card : ℝ) * τ ^ p < N * τ ^ p := by
          calc (F.card : ℝ) * τ ^ p = ∑ _i ∈ F, τ ^ p := by simp
            _ < ∑ i ∈ F, (a i) ^ p :=
                Finset.sum_lt_sum_of_nonempty hFne fun i hi ↦
                  Real.rpow_lt_rpow hτ_pos.le (hFA hi) hp0
            _ ≤ S := hs.sum_le_tsum F fun j _ ↦ hpow_nn j
            _ = N * τ ^ p := by rw [hτ_pow, mul_div_cancel₀ S hN_pos.ne']
        have hlt_N : (F.card : ℝ) < (L : ℝ) + 1 :=
          lt_of_mul_lt_mul_right hlt (Real.rpow_pos_of_pos hτ_pos p).le
        have hnat : F.card < L + 1 := by exact_mod_cast hlt_N
        omega
    have hA_fin : A.Finite := by
      by_contra hA_inf; rw [Set.not_finite] at hA_inf
      obtain ⟨F, hFA, hFc⟩ := hA_inf.exists_subset_card_eq (L + 1)
      have := hcard_le F hFA; omega
    let Λ : Finset ι := hA_fin.toFinset
    have hpt : ∀ i : {i // i ∉ Λ}, a i.1 ≤ τ ^ (1 - p) * (a i.1) ^ p := fun i ↦ by
      have hai_τ : a i.1 ≤ τ := by
        have hi := i.2
        simp only [Λ, Set.Finite.mem_toFinset, A, Set.mem_ofPred_eq, not_lt] at hi; exact hi
      rcases (ha i.1).eq_or_lt with h0 | hpos
      · simp [← h0, Real.zero_rpow hp0.ne']
      · calc a i.1 = (a i.1) ^ (1 - p) * (a i.1) ^ p := by
              rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
          _ ≤ τ ^ (1 - p) * (a i.1) ^ p :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hpos.le hai_τ (sub_nonneg.mpr hp1.le)) (hpow_nn i.1)
    have hs_compl : Summable (fun i : {i // i ∉ Λ} ↦ (a i.1) ^ p) := hs.subtype _
    have ha_compl : Summable (fun i : {i // i ∉ Λ} ↦ a i.1) :=
      Summable.of_nonneg_of_le (fun i ↦ ha i.1) hpt (hs_compl.mul_left (τ ^ (1 - p)))
    have ha_sum : Summable a := (Finset.summable_compl_iff Λ).mp ha_compl
    have hsub_le_S : (∑' i : {i // i ∉ Λ}, (a i.1) ^ p) ≤ S :=
      hs_compl.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun j _ ↦ hpow_nn j) (fun _ ↦ le_rfl) hs
    have hexp_alg : τ ^ (1 - p) * S = S ^ (1 / p) * N ^ (-(1 / p - 1)) := by
      dsimp [τ]
      rw [← Real.rpow_mul hSN_pos.le, show (1 / p) * (1 - p) = 1 / p - 1 by field_simp [hp0.ne'],
        div_eq_mul_inv, Real.mul_rpow hS_nn (inv_nonneg.mpr hN_pos.le),
        Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le, mul_right_comm,
        ← Real.rpow_add_one hS_pos.ne', sub_add_cancel]
    refine ⟨Λ, hcard_le Λ (by simp [Λ]), ha_sum, ?_⟩
    calc (∑' i : {i // i ∉ Λ}, a i.1)
        ≤ ∑' i : {i // i ∉ Λ}, τ ^ (1 - p) * (a i.1) ^ p :=
          Summable.tsum_le_tsum hpt ha_compl (hs_compl.mul_left _)
      _ = τ ^ (1 - p) * ∑' i : {i // i ∉ Λ}, (a i.1) ^ p := tsum_mul_left
      _ ≤ τ ^ (1 - p) * S :=
          mul_le_mul_of_nonneg_left hsub_le_S (Real.rpow_nonneg hτ_pos.le _)
      _ = S ^ (1 / p) * N ^ (-(1 / p - 1)) := hexp_alg

private lemma one_add_sum_le_prod_add_one :
    ∀ {J : ℕ} (ν : Fin J → ℕ), 1 + ∑ j : Fin J, ν j ≤ ∏ j : Fin J, (ν j + 1)
  | 0, _ => by simp
  | J + 1, ν => by
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have ih := one_add_sum_le_prod_add_one (Fin.init ν)
    have h1 : 1 ≤ ∏ i : Fin J, (Fin.init ν i + 1) :=
      Finset.prod_pos fun i _ ↦ Nat.succ_pos _
    change 1 + (∑ i : Fin J, Fin.init ν i + ν (Fin.last J)) ≤
      (∏ i : Fin J, (Fin.init ν i + 1)) * (ν (Fin.last J) + 1)
    nlinarith [ih, h1]

/-- **Monotone lower-set Stechkin inequality on $\mathbb{N}^J$**: if $0 < q < 1$ and
$B \colon \mathbb{N}^J \to [0, \infty)$ is antitone with $\sum_\nu B(\nu)^q < \infty$, then for
every integer $n \ge 1$ there exists a finite lower set $\Lambda \subseteq \mathbb{N}^J$ with
$|\Lambda| \le n$, total degree $\sum_j \nu_j < n$ on $\Lambda$, and
$\sum_{\nu \notin \Lambda} B(\nu) \le (\sum_\nu B(\nu)^q)^{1/q} (n + 1)^{-(1/q - 1)}$. -/
theorem exists_lowerSet_card_le_tsum_compl_le {J : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {B : (Fin J → ℕ) → ℝ} (hB_nn : ∀ ν, 0 ≤ B ν) (hB_anti : Antitone B)
    (hs : Summable (fun ν ↦ (B ν) ^ q)) {n : ℕ} (hn : 1 ≤ n) :
    ∃ Λ : Finset (Fin J → ℕ), Λ.card ≤ n ∧ IsLowerSet (Λ : Set (Fin J → ℕ)) ∧
      (∀ ν ∈ Λ, ∑ j, ν j < n) ∧ Summable B ∧
      (∑' ν : {ν // ν ∉ Λ}, B ν) ≤
        (∑' ν, (B ν) ^ q) ^ (1 / q) * ((n : ℝ) + 1) ^ (-(1 / q - 1)) := by
  classical
  set S : ℝ := ∑' ν, (B ν) ^ q
  have hpow_nn : ∀ ν, 0 ≤ (B ν) ^ q := fun ν ↦ Real.rpow_nonneg (hB_nn ν) q
  have hS_nn : 0 ≤ S := tsum_nonneg hpow_nn
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hB0 : ∀ ν, B ν = 0 := fun ν ↦ by
      have h0p : (B ν) ^ q = 0 := le_antisymm
        (by simpa [S, ← hS0] using hs.sum_le_tsum {ν} fun μ _ ↦ hpow_nn μ) (hpow_nn ν)
      rcases (hB_nn ν).eq_or_lt with h0 | hpos
      · exact h0.symm
      · exact absurd h0p (Real.rpow_pos_of_pos hpos q).ne'
    refine ⟨∅, Nat.zero_le n, by simp [isLowerSet_empty], by simp, ?_, ?_⟩
    · simp [funext hB0]
    · simp only [hB0, tsum_zero]
      exact mul_nonneg (Real.rpow_nonneg hS_nn _) (Real.rpow_nonneg hN_pos.le _)
  · set τ : ℝ := (S / N) ^ (1 / q)
    have hSN_pos : 0 < S / N := div_pos hS_pos hN_pos
    have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hSN_pos (1 / q)
    have hτ_pow : τ ^ q = S / N := by
      dsimp [τ]; rw [← Real.rpow_mul hSN_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    let A : Set (Fin J → ℕ) := {ν | τ < B ν}
    have hcard_le : ∀ F : Finset (Fin J → ℕ), (F : Set (Fin J → ℕ)) ⊆ A → F.card ≤ n :=
      fun F hFA ↦ by
        rcases F.eq_empty_or_nonempty with rfl | hFne
        · exact Nat.zero_le n
        · have hlt : (F.card : ℝ) * τ ^ q < N * τ ^ q := by
            calc (F.card : ℝ) * τ ^ q = ∑ _ν ∈ F, τ ^ q := by simp
              _ < ∑ ν ∈ F, (B ν) ^ q :=
                  Finset.sum_lt_sum_of_nonempty hFne fun ν hν ↦
                    Real.rpow_lt_rpow hτ_pos.le (hFA hν) hq0
              _ ≤ S := hs.sum_le_tsum F fun μ _ ↦ hpow_nn μ
              _ = N * τ ^ q := by rw [hτ_pow, mul_div_cancel₀ S hN_pos.ne']
          have hlt_N : (F.card : ℝ) < (n : ℝ) + 1 :=
            lt_of_mul_lt_mul_right hlt (Real.rpow_pos_of_pos hτ_pos q).le
          have hnat : F.card < n + 1 := by exact_mod_cast hlt_N
          omega
    have hA_fin : A.Finite := by
      by_contra hA_inf; rw [Set.not_finite] at hA_inf
      obtain ⟨F, hFA, hFc⟩ := hA_inf.exists_subset_card_eq (n + 1)
      have := hcard_le F hFA; omega
    let Λ : Finset (Fin J → ℕ) := hA_fin.toFinset
    have hΛ_card : Λ.card ≤ n := hcard_le Λ (by simp [Λ])
    have hΛ_lower : IsLowerSet (Λ : Set (Fin J → ℕ)) := fun ν μ hμν hν ↦ by
      simp only [Λ, Set.Finite.coe_toFinset, A, Set.mem_ofPred_eq] at hν ⊢
      exact hν.trans_le (hB_anti hμν)
    have hΛ_deg : ∀ ν ∈ Λ, ∑ j, ν j < n := fun ν hν ↦ by
      let box : Finset (Fin J → ℕ) := Fintype.piFinset fun j : Fin J ↦ Finset.range (ν j + 1)
      have hsub : box ⊆ Λ := fun μ hμ ↦
        hΛ_lower (fun j ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hμ) j)))
          hν
      have hbox_card : box.card = ∏ j : Fin J, (ν j + 1) := by simp [box, Fintype.card_piFinset]
      have h1 := one_add_sum_le_prod_add_one ν
      have h2 : box.card ≤ n := (Finset.card_le_card hsub).trans hΛ_card
      have _ := hn; omega
    have hpt : ∀ ν : {ν // ν ∉ Λ}, B ν.1 ≤ τ ^ (1 - q) * (B ν.1) ^ q := fun ν ↦ by
      have hBν_τ : B ν.1 ≤ τ := by
        have hν := ν.2
        simp only [Λ, Set.Finite.mem_toFinset, A, Set.mem_ofPred_eq, not_lt] at hν; exact hν
      rcases (hB_nn ν.1).eq_or_lt with h0 | hpos
      · simp [← h0, Real.zero_rpow hq0.ne']
      · calc B ν.1 = (B ν.1) ^ (1 - q) * (B ν.1) ^ q := by
              rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
          _ ≤ τ ^ (1 - q) * (B ν.1) ^ q :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hpos.le hBν_τ (sub_nonneg.mpr hq1.le)) (hpow_nn ν.1)
    have hs_compl : Summable (fun ν : {ν // ν ∉ Λ} ↦ (B ν.1) ^ q) := hs.subtype _
    have hB_compl : Summable (fun ν : {ν // ν ∉ Λ} ↦ B ν.1) :=
      Summable.of_nonneg_of_le (fun ν ↦ hB_nn ν.1) hpt (hs_compl.mul_left (τ ^ (1 - q)))
    have hB_sum : Summable B := (Finset.summable_compl_iff Λ).mp hB_compl
    have hsub_le_S : (∑' ν : {ν // ν ∉ Λ}, (B ν.1) ^ q) ≤ S :=
      hs_compl.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun μ _ ↦ hpow_nn μ) (fun _ ↦ le_rfl) hs
    have hexp_alg : τ ^ (1 - q) * S = S ^ (1 / q) * N ^ (-(1 / q - 1)) := by
      dsimp [τ]
      rw [← Real.rpow_mul hSN_pos.le, show (1 / q) * (1 - q) = 1 / q - 1 by field_simp [hq0.ne'],
        div_eq_mul_inv, Real.mul_rpow hS_nn (inv_nonneg.mpr hN_pos.le),
        Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le, mul_right_comm,
        ← Real.rpow_add_one hS_pos.ne', sub_add_cancel]
    refine ⟨Λ, hΛ_card, hΛ_lower, hΛ_deg, hB_sum, ?_⟩
    calc (∑' ν : {ν // ν ∉ Λ}, B ν.1)
        ≤ ∑' ν : {ν // ν ∉ Λ}, τ ^ (1 - q) * (B ν.1) ^ q :=
          Summable.tsum_le_tsum hpt hB_compl (hs_compl.mul_left _)
      _ = τ ^ (1 - q) * ∑' ν : {ν // ν ∉ Λ}, (B ν.1) ^ q := tsum_mul_left
      _ ≤ τ ^ (1 - q) * S :=
          mul_le_mul_of_nonneg_left hsub_le_S (Real.rpow_nonneg hτ_pos.le _)
      _ = S ^ (1 / q) * N ^ (-(1 / q - 1)) := hexp_alg

/-! ### Multivariate Banach-valued Chebyshev expansion and Cauchy poly-ellipse decay -/

/-- Iterated $m$-variate Banach-valued Chebyshev coefficients on $\mathbb{R}^m$. -/
@[expose] noncomputable def multiChebyshevCoeff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    (m : ℕ) → ((Fin m → ℝ) → X) → (Fin m → ℕ) → X
  | 0, g, _ => g Fin.elim0
  | m + 1, g, ν =>
    multiChebyshevCoeff m
      (fun y : Fin m → ℝ ↦
        Polynomial.Chebyshev.vectorChebyshevCoeff
          (fun w : ℂ ↦ g (Fin.snoc y w.re)) (ν (Fin.last m)))
      (Fin.init ν)

@[simp, grind =]
theorem multiChebyshevCoeff_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : (Fin 0 → ℝ) → X) (ν : Fin 0 → ℕ) :
    multiChebyshevCoeff 0 g ν = g Fin.elim0 := rfl

theorem multiChebyshevCoeff_succ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m : ℕ) (g : (Fin (m + 1) → ℝ) → X) (ν : Fin (m + 1) → ℕ) :
    multiChebyshevCoeff (m + 1) g ν =
      multiChebyshevCoeff m
        (fun y : Fin m → ℝ ↦
          Polynomial.Chebyshev.vectorChebyshevCoeff
            (fun w : ℂ ↦ g (Fin.snoc y w.re)) (ν (Fin.last m)))
        (Fin.init ν) := rfl

private lemma joukowsky_sphere_one_eq_re {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    Complex.joukowsky ζ = (ζ.re : ℂ) ∧ ζ.re ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hnsq : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  refine ⟨?_, abs_le.mp (hnorm ▸ Complex.abs_re_le_norm ζ)⟩
  rw [Complex.joukowsky_def]; apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im, hnsq]

private lemma snoc_mem_truncParamCube {m : ℕ} {y : Fin m → ℝ} {t : ℝ}
    (hy : y ∈ truncParamCube m) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Fin.snoc y t ∈ truncParamCube (m + 1) :=
  mem_truncParamCube.mpr fun j ↦
    j.lastCases (by simpa using ht) fun i ↦ by simpa using mem_truncParamCube.mp hy i

theorem multiChebyshevCoeff_congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ∀ {m : ℕ} {g₁ g₂ : (Fin m → ℝ) → X}, Set.EqOn g₁ g₂ (truncParamCube m) →
      ∀ ν : Fin m → ℕ, multiChebyshevCoeff m g₁ ν = multiChebyshevCoeff m g₂ ν
  | 0, g₁, g₂, h, _ => h (mem_truncParamCube.mpr fun i ↦ i.elim0)
  | m + 1, g₁, g₂, h, ν => by
    rw [multiChebyshevCoeff_succ, multiChebyshevCoeff_succ]
    refine multiChebyshevCoeff_congr (fun y hy ↦ ?_) (Fin.init ν)
    have heq_sph : Set.EqOn
        (fun ζ : ℂ ↦ g₁ (Fin.snoc y (Complex.joukowsky ζ).re))
        (fun ζ : ℂ ↦ g₂ (Fin.snoc y (Complex.joukowsky ζ).re)) (sphere (0 : ℂ) 1) := fun ζ hζ ↦ by
      obtain ⟨hjouk, hre⟩ := joukowsky_sphere_one_eq_re hζ
      dsimp only; rw [hjouk, Complex.ofReal_re]; exact h (snoc_mem_truncParamCube hy hre)
    rw [Polynomial.Chebyshev.vectorChebyshevCoeff_def,
      Polynomial.Chebyshev.vectorChebyshevCoeff_def]
    split_ifs
    · exact TauCeti.circleLaurentCoeff_congr (by norm_num) heq_sph 0
    · congr 1
      exact TauCeti.circleLaurentCoeff_congr (by norm_num) heq_sph (ν (Fin.last m))

private lemma vectorChebyshevCoeff_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (v : X) :
    Polynomial.Chebyshev.vectorChebyshevCoeff (fun _ : ℂ ↦ v) 0 = v := by
  rw [Polynomial.Chebyshev.vectorChebyshevCoeff_zero, TauCeti.circleLaurentCoeff_def]
  simp only [neg_zero, zero_sub, sub_zero, zpow_neg_one]
  have heq : (∮ z in C(0, 1), z⁻¹ • ((fun _ ↦ v) ∘ Complex.joukowsky) z) =
      ∮ z in C(0, 1), (z - 0)⁻¹ • v :=
    circleIntegral.integral_congr (by positivity) fun z _ ↦ by simp
  rw [heq, circleIntegral.integral_smul_const,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self zero_lt_one), smul_smul,
    inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero), one_smul]

theorem multiChebyshevCoeff_snoc_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {m : ℕ} {g : (Fin (m + 1) → ℝ) → X}
    (hg : ∀ y ∈ truncParamCube m, ∀ t ∈ Set.Icc (-1 : ℝ) 1, g (Fin.snoc y t) = g (Fin.snoc y 0))
    (ν : Fin m → ℕ) :
    multiChebyshevCoeff (m + 1) g (Fin.snoc ν 0) =
      multiChebyshevCoeff m (fun y ↦ g (Fin.snoc y 0)) ν := by
  rw [multiChebyshevCoeff_succ, Fin.snoc_last, Fin.init_snoc]
  refine multiChebyshevCoeff_congr (fun y hy ↦ ?_) ν
  have heq_sph : Set.EqOn
      (fun ζ : ℂ ↦ g (Fin.snoc y (Complex.joukowsky ζ).re))
      (fun _ : ℂ ↦ g (Fin.snoc y 0)) (sphere (0 : ℂ) 1) := fun ζ hζ ↦ by
    obtain ⟨hjouk, hre⟩ := joukowsky_sphere_one_eq_re hζ
    dsimp only; rw [hjouk, Complex.ofReal_re]; exact hg y hy ζ.re hre
  rw [Polynomial.Chebyshev.vectorChebyshevCoeff_zero]
  change TauCeti.circleLaurentCoeff (fun ζ ↦ g (Fin.snoc y (Complex.joukowsky ζ).re)) 0 1 0 = _
  rw [TauCeti.circleLaurentCoeff_congr (by norm_num) heq_sph 0]
  have hconst : TauCeti.circleLaurentCoeff (fun _ : ℂ ↦ g (Fin.snoc y 0)) 0 1 0 =
      Polynomial.Chebyshev.vectorChebyshevCoeff (fun _ : ℂ ↦ g (Fin.snoc y 0)) 0 := rfl
  rw [hconst, vectorChebyshevCoeff_const]

private lemma vectorChebyshevCoeff_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f₁ f₂ : ℂ → X}
    (hf₁ : ContinuousOn (fun ζ ↦ f₁ (Complex.joukowsky ζ)) (sphere (0 : ℂ) 1))
    (hf₂ : ContinuousOn (fun ζ ↦ f₂ (Complex.joukowsky ζ)) (sphere (0 : ℂ) 1)) (k : ℕ) :
    Polynomial.Chebyshev.vectorChebyshevCoeff (fun w ↦ f₁ w - f₂ w) k =
      Polynomial.Chebyshev.vectorChebyshevCoeff f₁ k -
        Polynomial.Chebyshev.vectorChebyshevCoeff f₂ k := by
  have hi₁ := hf₁.circleIntegrable (by norm_num : (0 : ℝ) ≤ 1)
  have hi₂ := hf₂.circleIntegrable (by norm_num : (0 : ℝ) ≤ 1)
  have hsub_laur : ∀ n : ℤ,
      TauCeti.circleLaurentCoeff (fun ζ ↦ f₁ (Complex.joukowsky ζ) - f₂ (Complex.joukowsky ζ))
        0 1 n =
      TauCeti.circleLaurentCoeff (fun ζ ↦ f₁ (Complex.joukowsky ζ)) 0 1 n -
        TauCeti.circleLaurentCoeff (fun ζ ↦ f₂ (Complex.joukowsky ζ)) 0 1 n := fun n ↦ by
    have hneg : (fun ζ ↦ f₁ (Complex.joukowsky ζ) - f₂ (Complex.joukowsky ζ)) =
        fun ζ ↦ f₁ (Complex.joukowsky ζ) + (-1 : ℂ) • f₂ (Complex.joukowsky ζ) := by
      ext ζ; simp [sub_eq_add_neg]
    have hi₂_neg : CircleIntegrable (fun ζ ↦ (-1 : ℂ) • f₂ (Complex.joukowsky ζ)) 0 1 := by
      rw [CircleIntegrable]
      have hi₂' : IntervalIntegrable (fun θ : ℝ ↦ f₂ (Complex.joukowsky (circleMap 0 1 θ)))
          MeasureTheory.volume 0 (2 * Real.pi) := hi₂
      exact hi₂'.smul (-1 : ℂ)
    have hadd := TauCeti.circleLaurentCoeff_add hi₁ hi₂_neg n
    have hsmul := TauCeti.circleLaurentCoeff_smul (-1 : ℂ) (fun ζ ↦ f₂ (Complex.joukowsky ζ)) 0 1 n
    have hadd' : TauCeti.circleLaurentCoeff
        (fun ζ ↦ f₁ (Complex.joukowsky ζ) + (-1 : ℂ) • f₂ (Complex.joukowsky ζ)) 0 1 n =
        TauCeti.circleLaurentCoeff (fun ζ ↦ f₁ (Complex.joukowsky ζ)) 0 1 n +
          TauCeti.circleLaurentCoeff (fun ζ ↦ (-1 : ℂ) • f₂ (Complex.joukowsky ζ)) 0 1 n := hadd
    rw [hneg, hadd', hsmul, neg_one_smul, sub_eq_add_neg]
  rw [Polynomial.Chebyshev.vectorChebyshevCoeff_def, Polynomial.Chebyshev.vectorChebyshevCoeff_def,
    Polynomial.Chebyshev.vectorChebyshevCoeff_def]
  split_ifs
  · exact hsub_laur 0
  · simp only [Function.comp_def]
    rw [hsub_laur k, smul_sub]

private lemma norm_vectorChebyshevCoeff_le_of_sphere {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {f : ℂ → X} {M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖f (Complex.joukowsky ζ)‖ ≤ M) (k : ℕ) :
    ‖Polynomial.Chebyshev.vectorChebyshevCoeff f k‖ ≤
      M * (if k = 0 then (1 : ℝ) else 2) := by
  by_cases hk : k = 0
  · subst hk; rw [Polynomial.Chebyshev.vectorChebyshevCoeff_zero, ite_eq_left rfl, mul_one]
    change ‖TauCeti.circleLaurentCoeff (fun ζ ↦ f (Complex.joukowsky ζ)) 0 1 0‖ ≤ M
    simpa using TauCeti.norm_circleLaurentCoeff_le (by norm_num : (0 : ℝ) ≤ 1) hf 0
  · rw [Polynomial.Chebyshev.vectorChebyshevCoeff_def, ite_eq_right hk, ite_eq_right hk,
      norm_smul, Complex.norm_ofNat, mul_comm M 2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    change ‖TauCeti.circleLaurentCoeff (fun ζ ↦ f (Complex.joukowsky ζ)) 0 1 k‖ ≤ M
    simpa using TauCeti.norm_circleLaurentCoeff_le (by norm_num : (0 : ℝ) ≤ 1) hf k

private lemma continuousOn_vectorChebyshevCoeff_of_compact {α X : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup X] [NormedSpace ℂ X] {K : Set α} (hK : IsCompact K)
    {F : α → ℂ → X}
    (hF : ContinuousOn (fun p : α × ℂ ↦ F p.1 (Complex.joukowsky p.2))
      (K ×ˢ sphere (0 : ℂ) 1))
    (k : ℕ) :
    ContinuousOn (fun a : α ↦ Polynomial.Chebyshev.vectorChebyshevCoeff (F a) k) K := by
  have huc : UniformContinuousOn (fun p : α × ℂ ↦ F p.1 (Complex.joukowsky p.2))
      (K ×ˢ sphere (0 : ℂ) 1) :=
    (hK.prod (isCompact_sphere (0 : ℂ) 1)).uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro a₀ ha₀ ε hε
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by positivity)
  refine ⟨δ, hδ, fun a ha hdist ↦ ?_⟩
  have hca := hF.comp (continuous_const.prodMk continuous_id).continuousOn
    fun ζ (hζ : ζ ∈ sphere (0 : ℂ) 1) ↦ ⟨ha, hζ⟩
  have hca₀ := hF.comp (continuous_const.prodMk continuous_id).continuousOn
    fun ζ (hζ : ζ ∈ sphere (0 : ℂ) 1) ↦ ⟨ha₀, hζ⟩
  rw [dist_eq_norm, ← vectorChebyshevCoeff_sub hca hca₀ k]
  have hle : ‖Polynomial.Chebyshev.vectorChebyshevCoeff (fun w ↦ F a w - F a₀ w) k‖ ≤
      (ε / 4) * (if k = 0 then (1 : ℝ) else 2) := by
    refine norm_vectorChebyshevCoeff_le_of_sphere (by positivity) (fun ζ hζ ↦ ?_) k
    have hd : dist (a, ζ) (a₀, ζ) < δ := by simpa [Prod.dist_eq, dist_self] using hdist
    have hlt := huc_δ (a, ζ) ⟨ha, hζ⟩ (a₀, ζ) ⟨ha₀, hζ⟩ hd
    simpa [dist_eq_norm] using hlt.le
  have htwo : (if k = 0 then (1 : ℝ) else 2) ≤ 2 := by split_ifs <;> norm_num
  have hle2 : (ε / 4) * (if k = 0 then (1 : ℝ) else 2) ≤ (ε / 4) * 2 :=
    mul_le_mul_of_nonneg_left htwo (by positivity)
  linarith

private lemma multiChebyshevCoeff_sub_cube {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ∀ {m : ℕ} {g₁ g₂ : (Fin m → ℝ) → X},
      ContinuousOn g₁ (truncParamCube m) → ContinuousOn g₂ (truncParamCube m) →
      ∀ ν : Fin m → ℕ,
        multiChebyshevCoeff m (fun y ↦ g₁ y - g₂ y) ν =
          multiChebyshevCoeff m g₁ ν - multiChebyshevCoeff m g₂ ν
  | 0, _, _, _, _, _ => rfl
  | m + 1, g₁, g₂, hc₁, hc₂, ν => by
    rw [multiChebyshevCoeff_succ, multiChebyshevCoeff_succ, multiChebyshevCoeff_succ]
    have hmap : MapsTo (fun p : (Fin m → ℝ) × ℂ ↦
        Fin.snoc (α := fun _ ↦ ℝ) p.1 (Complex.joukowsky p.2).re)
        (truncParamCube m ×ˢ sphere (0 : ℂ) 1) (truncParamCube (m + 1)) := by
      rintro ⟨y, ζ⟩ ⟨hy, hζ⟩
      obtain ⟨hjouk, hre⟩ := joukowsky_sphere_one_eq_re hζ
      dsimp only; rw [hjouk, Complex.ofReal_re]; exact snoc_mem_truncParamCube hy hre
    have hprod_contOn : ContinuousOn (fun p : (Fin m → ℝ) × ℂ ↦
        Fin.snoc (α := fun _ ↦ ℝ) p.1 (Complex.joukowsky p.2).re)
        (truncParamCube m ×ˢ sphere (0 : ℂ) 1) := by
      refine continuousOn_pi.mpr fun j ↦ j.lastCases ?_ fun i ↦ ?_
      · simp only [Fin.snoc_last]
        refine Complex.continuous_re.comp_continuousOn <|
          (Complex.differentiableOn_joukowsky (s := sphere (0 : ℂ) 1)
            (fun h0 ↦ by simp at h0)).continuousOn.comp
            continuous_snd.continuousOn fun _ hp ↦ hp.2
      · simp only [Fin.snoc_castSucc]; exact ((continuous_apply i).comp continuous_fst).continuousOn
    have hF₁ := hc₁.comp hprod_contOn hmap
    have hF₂ := hc₂.comp hprod_contOn hmap
    have hF₁' : ContinuousOn (fun p : (Fin m → ℝ) × ℂ ↦
        g₁ (Fin.snoc p.1 (Complex.joukowsky p.2).re)) (truncParamCube m ×ˢ sphere (0 : ℂ) 1) :=
      hF₁
    have hF₂' : ContinuousOn (fun p : (Fin m → ℝ) × ℂ ↦
        g₂ (Fin.snoc p.1 (Complex.joukowsky p.2).re)) (truncParamCube m ×ˢ sphere (0 : ℂ) 1) :=
      hF₂
    have hk₁ := continuousOn_vectorChebyshevCoeff_of_compact (isCompact_truncParamCube m)
      (F := fun y : Fin m → ℝ ↦ fun w : ℂ ↦ g₁ (Fin.snoc y w.re)) hF₁' (ν (Fin.last m))
    have hk₂ := continuousOn_vectorChebyshevCoeff_of_compact (isCompact_truncParamCube m)
      (F := fun y : Fin m → ℝ ↦ fun w : ℂ ↦ g₂ (Fin.snoc y w.re)) hF₂' (ν (Fin.last m))
    have hcongr : Set.EqOn
        (fun y : Fin m → ℝ ↦ Polynomial.Chebyshev.vectorChebyshevCoeff
          (fun w : ℂ ↦ g₁ (Fin.snoc y w.re) - g₂ (Fin.snoc y w.re)) (ν (Fin.last m)))
        (fun y : Fin m → ℝ ↦
          Polynomial.Chebyshev.vectorChebyshevCoeff (fun w : ℂ ↦ g₁ (Fin.snoc y w.re))
            (ν (Fin.last m)) -
          Polynomial.Chebyshev.vectorChebyshevCoeff (fun w : ℂ ↦ g₂ (Fin.snoc y w.re))
            (ν (Fin.last m)))
        (truncParamCube m) := fun y hy ↦ vectorChebyshevCoeff_sub
      (hF₁'.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hζ ↦ ⟨hy, hζ⟩)
      (hF₂'.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hζ ↦ ⟨hy, hζ⟩) _
    rw [multiChebyshevCoeff_congr hcongr, multiChebyshevCoeff_sub_cube hk₁ hk₂]

private lemma norm_multiChebyshevCoeff_le_sup_cube {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    ∀ {m : ℕ} {g : (Fin m → ℝ) → X} {M : ℝ}, 0 ≤ M →
      (∀ y ∈ truncParamCube m, ‖g y‖ ≤ M) →
      ∀ ν : Fin m → ℕ,
        ‖multiChebyshevCoeff m g ν‖ ≤ M * 2 ^ ({j : Fin m | ν j ≠ 0}.toFinset.card)
  | 0, g, M, _, hM, _ => by simpa using hM Fin.elim0 (mem_truncParamCube.mpr fun i ↦ i.elim0)
  | m + 1, g, M, hM0, hM, ν => by
    rw [multiChebyshevCoeff_succ]
    set k : ℕ := ν (Fin.last m)
    set c_k : ℝ := if k = 0 then (1 : ℝ) else 2
    have hck_nn : 0 ≤ c_k := by dsimp [c_k]; split_ifs <;> positivity
    have hgk_le : ∀ y ∈ truncParamCube m,
        ‖Polynomial.Chebyshev.vectorChebyshevCoeff (fun w : ℂ ↦ g (Fin.snoc y w.re)) k‖ ≤
          M * c_k := fun y hy ↦ by
      refine norm_vectorChebyshevCoeff_le_of_sphere hM0 (fun ζ hζ ↦ ?_) k
      obtain ⟨hjouk, hre⟩ := joukowsky_sphere_one_eq_re hζ
      rw [hjouk, Complex.ofReal_re]; exact hM _ (snoc_mem_truncParamCube hy hre)
    have ih := norm_multiChebyshevCoeff_le_sup_cube (mul_nonneg hM0 hck_nn) hgk_le (Fin.init ν)
    refine ih.trans_eq ?_
    have hcard : ({j : Fin (m + 1) | ν j ≠ 0}.toFinset.card) =
        ({i : Fin m | Fin.init ν i ≠ 0}.toFinset.card) + (if k = 0 then 0 else 1) := by
      let S₁ : Finset (Fin (m + 1)) := {j : Fin (m + 1) | ν j ≠ 0}.toFinset
      let S₀ : Finset (Fin m) := {i : Fin m | Fin.init ν i ≠ 0}.toFinset
      by_cases hk0 : k = 0
      · have hbij : S₁ = S₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
          ext j; refine j.lastCases (by simp [S₁, k, hk0]) fun i ↦ by
            simp only [S₁, S₀, Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_map,
              Function.Embedding.coeFn_mk, Fin.castSucc_inj, exists_eq_right]
            rfl
        simp [S₁, S₀, hk0, hbij]
      · have hbij : S₁ = insert (Fin.last m)
            (S₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
          ext j; refine j.lastCases (by simp [S₁, k, hk0]) fun i ↦ by
            simp only [S₁, S₀, Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
              Finset.mem_map, Function.Embedding.coeFn_mk, Fin.castSucc_inj, exists_eq_right,
              Fin.castSucc_ne_last, false_or]
            rfl
        simp [S₁, S₀, hk0, hbij]
    rw [hcard, pow_add]; dsimp [c_k]; split_ifs <;> ring

theorem summable_prod_inv_pow :
    ∀ {m : ℕ} (r : Fin m → ℝ), (∀ i, 1 < r i) →
      Summable (fun μ : Fin m → ℕ ↦ ∏ i : Fin m, ((r i)⁻¹) ^ (μ i))
  | 0, _, _ => (hasSum_fintype _).summable
  | m + 1, r, hr => by
    have ih := summable_prod_inv_pow (fun i : Fin m ↦ r (Fin.castSucc i))
      fun i ↦ hr (Fin.castSucc i)
    have hlast : Summable (fun k : ℕ ↦ ((r (Fin.last m))⁻¹) ^ k) :=
      summable_geometric_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans (hr (Fin.last m))).le)
        (inv_lt_one_of_one_lt₀ (hr (Fin.last m)))
    let e : (Fin (m + 1) → ℕ) ≃ (Fin m → ℕ) × ℕ :=
      { toFun := fun μ ↦ (Fin.init μ, μ (Fin.last m))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := Fin.snoc_init_self
        right_inv := fun p ↦ by cases p; simp [Fin.init_snoc, Fin.snoc_last] }
    have hprod := ih.mul_of_nonneg hlast
      (fun μ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg
        (inv_nonneg.mpr (zero_lt_one.trans (hr (Fin.castSucc i))).le) _)
      (fun k ↦ pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans (hr (Fin.last m))).le) _)
    have hprod_e : Summable (fun μ : Fin (m + 1) → ℕ ↦
        (∏ i : Fin m, ((r (Fin.castSucc i))⁻¹) ^ (Fin.init μ i)) *
          ((r (Fin.last m))⁻¹) ^ (μ (Fin.last m))) := by
      rw [← e.symm.summable_iff]
      refine hprod.congr fun p ↦ ?_
      cases p; simp [e, Fin.init_snoc, Fin.snoc_last]
    refine hprod_e.congr fun μ ↦ ?_
    rw [Fin.prod_univ_castSucc]; rfl

private lemma differentiableAt_circleLaurentCoeff_param {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {ξ₀ : ℂ} {δ M : ℝ} (hδ : 0 < δ) (_hM : 0 ≤ M)
    {H : ℂ → ℂ → X}
    (hcont_θ : ∀ ξ ∈ ball ξ₀ δ, Continuous (fun θ : ℝ ↦ H ξ (circleMap 0 1 θ)))
    (hdiff : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ ξ ∈ closedBall ξ₀ (2 * δ),
      DifferentiableAt ℂ (fun w ↦ H w ζ) ξ)
    (hbnd : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ ξ ∈ closedBall ξ₀ (2 * δ), ‖H ξ ζ‖ ≤ M)
    (n : ℤ) :
    DifferentiableAt ℂ (fun ξ ↦ TauCeti.circleLaurentCoeff (H ξ) 0 1 n) ξ₀ := by
  let F : ℂ → ℂ → X := fun ξ ζ ↦ (ζ - 0) ^ (-n - 1) • H ξ ζ
  let F' : ℂ → ℂ → X := fun ξ ζ ↦ (ζ - 0) ^ (-n - 1) • deriv (fun w ↦ H w ζ) ξ
  have h_zpow_cont : Continuous (fun θ : ℝ ↦ (circleMap 0 1 θ - 0) ^ (-n - 1)) := by
    refine Continuous.zpow₀ (by fun_prop) (-n - 1) fun θ ↦ Or.inl ?_
    rw [sub_zero]; exact circleMap_ne_center one_ne_zero
  have hF_meas : ∀ᶠ ξ in 𝓝 ξ₀, AEStronglyMeasurable (fun θ : ℝ ↦ F ξ (circleMap 0 1 θ))
      (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    filter_upwards [ball_mem_nhds ξ₀ hδ] with ξ hξ
    exact (h_zpow_cont.smul (hcont_θ ξ hξ)).aestronglyMeasurable
  have hF_int : CircleIntegrable (F ξ₀) 0 1 := by
    rw [circleIntegrable_iff]
    have hd : Continuous (deriv (circleMap 0 1)) := by
      have hdv : deriv (circleMap 0 1) = fun θ ↦ circleMap 0 1 θ * Complex.I := by
        ext θ; exact deriv_circleMap 0 1 θ
      rw [hdv]; fun_prop
    exact (hd.smul (h_zpow_cont.smul (hcont_θ ξ₀ (mem_ball_self hδ)))).intervalIntegrable 0
      (2 * Real.pi)
  let h_seq : ℕ → ℂ := fun j ↦ (((δ / 2) / ((j : ℝ) + 1) : ℝ) : ℂ)
  have hh_tend : Tendsto h_seq atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun j ↦ ?_⟩
    · have h0 : Tendsto (fun j : ℕ ↦ (δ / 2) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp h0
      exact h1.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans (by simp)
    · exact Complex.ofReal_ne_zero.mpr (div_ne_zero (half_pos hδ).ne' (by positivity))
  have h_deriv_lim : ∀ θ : ℝ,
      Tendsto (fun j : ℕ ↦ (h_seq j)⁻¹ • (H (ξ₀ + h_seq j) (circleMap 0 1 θ) -
        H ξ₀ (circleMap 0 1 θ))) atTop (𝓝 (deriv (fun w ↦ H w (circleMap 0 1 θ)) ξ₀)) :=
    fun θ ↦ ((hdiff (circleMap 0 1 θ) (circleMap_mem_sphere 0 (by norm_num) θ) ξ₀
      (mem_closedBall_self (by positivity))).hasDerivAt.tendsto_slope_zero).comp hh_tend
  have hF'_meas : AEStronglyMeasurable (fun θ : ℝ ↦ F' ξ₀ (circleMap 0 1 θ))
      (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    refine h_zpow_cont.aestronglyMeasurable.smul ?_
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun j ↦ ?_) (Eventually.of_forall h_deriv_lim)
    have hmem : ξ₀ + h_seq j ∈ ball ξ₀ δ := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (half_pos hδ).le (by positivity))]
      have hpos1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
      calc (δ / 2) / ((j : ℝ) + 1) ≤ (δ / 2) / 1 := by gcongr
        _ < δ := by linarith
    exact (continuous_const.smul ((hcont_θ (ξ₀ + h_seq j) hmem).sub
      (hcont_θ ξ₀ (mem_ball_self hδ)))).aestronglyMeasurable
  have h_bound : ∀ ζ ∈ sphere (0 : ℂ) |1|, ∀ ξ ∈ closedBall ξ₀ δ, ‖F' ξ ζ‖ ≤ M / δ :=
    fun ζ hζ ξ hξ ↦ by
      have hζ1 : ζ ∈ sphere (0 : ℂ) 1 := by simpa using hζ
      have hnorm_zpow : ‖(ζ - 0) ^ (-n - 1)‖ = 1 := by
        rw [norm_zpow, sub_zero, mem_sphere_zero_iff_norm.mp hζ1, one_zpow]
      have hd_on : DifferentiableOn ℂ (fun w ↦ H w ζ) (ball ξ δ) := fun w hw ↦
        (hdiff ζ hζ1 w (by
          rw [mem_closedBall]; rw [mem_ball] at hw
          calc dist w ξ₀ ≤ dist w ξ + dist ξ ξ₀ := dist_triangle _ _ _
            _ ≤ δ + δ := add_le_add hw.le (mem_closedBall.mp hξ)
            _ = 2 * δ := by ring)).differentiableWithinAt
      have hdiff_cl : DiffContOnCl ℂ (fun w ↦ H w ζ) (ball ξ δ) :=
        ⟨hd_on, fun w hw ↦ (hdiff ζ hζ1 w (by
          rw [closure_ball _ hδ.ne', mem_closedBall] at hw
          calc dist w ξ₀ ≤ dist w ξ + dist ξ ξ₀ := dist_triangle _ _ _
            _ ≤ δ + δ := add_le_add hw (mem_closedBall.mp hξ)
            _ = 2 * δ := by ring)).continuousAt.continuousWithinAt⟩
      have h_cauchy : ‖deriv (fun w ↦ H w ζ) ξ‖ ≤ M / δ :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdiff_cl fun w hw ↦
          hbnd ζ hζ1 w (by
            rw [mem_closedBall]
            calc dist w ξ₀ ≤ dist w ξ + dist ξ ξ₀ := dist_triangle _ _ _
              _ ≤ δ + δ := add_le_add (mem_sphere.mp hw).le (mem_closedBall.mp hξ)
              _ = 2 * δ := by ring)
      calc ‖F' ξ ζ‖ = ‖(ζ - 0) ^ (-n - 1)‖ * ‖deriv (fun w ↦ H w ζ) ξ‖ := norm_smul _ _
        _ = ‖deriv (fun w ↦ H w ζ) ξ‖ := by rw [hnorm_zpow, one_mul]
        _ ≤ M / δ := h_cauchy
  have h_diff_F : ∀ ζ ∈ sphere (0 : ℂ) |1|, ∀ ξ ∈ closedBall ξ₀ δ,
      HasDerivAt (fun x ↦ F x ζ) (F' ξ ζ) ξ := fun ζ hζ ξ hξ ↦
    (hdiff ζ (by simpa using hζ) ξ
      (closedBall_subset_closedBall (by linarith) hξ)).hasDerivAt.const_smul
      ((ζ - 0) ^ (-n - 1))
  have h_par := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le (c := (0 : ℂ)) (R := 1)
    (bound := fun _ ↦ M / δ) (closedBall_mem_nhds ξ₀ hδ) hF_meas hF_int hF'_meas
    h_bound (circleIntegrable_const _ 0 1) h_diff_F
  have h_eq : (fun ξ ↦ TauCeti.circleLaurentCoeff (H ξ) 0 1 n) =
      fun ξ ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, 1), F ξ z := by
    ext ξ; simp [TauCeti.circleLaurentCoeff_def, F]
  rw [h_eq]
  exact (h_par.2.const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).differentiableAt

private lemma hasSum_prod_of_fibers {α β X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [T2Space X] {c : β → ℝ} {a : β → α → X} {b : β → X} {s : X}
    (h_fib : ∀ k : β, HasSum (a k) (b k))
    (h_outer : HasSum (fun k : β ↦ c k • b k) s)
    (h_summ : Summable (fun p : α × β ↦ c p.2 • a p.2 p.1)) :
    HasSum (fun p : α × β ↦ c p.2 • a p.2 p.1) s := by
  have h_swap : Summable (fun p : β × α ↦ c p.1 • a p.1 p.2) :=
    (Equiv.prodComm β α).summable_iff.mpr h_summ
  have h_fib_hasSum : ∀ k : β, HasSum (fun μ : α ↦ c k • a k μ) (c k • b k) :=
    fun k ↦ (h_fib k).const_smul (c k)
  have h_swap_hasSum : HasSum (fun p : β × α ↦ c p.1 • a p.1 p.2) s := by
    refine h_swap.hasSum_iff.mpr ?_
    rw [h_swap.tsum_prod' fun k ↦ (h_fib_hasSum k).summable]
    have hts : (fun k : β ↦ ∑' μ : α, c k • a k μ) = fun k : β ↦ c k • b k :=
      funext fun k ↦ (h_fib_hasSum k).tsum_eq
    rw [hts]
    exact h_outer.tsum_eq
  exact (Equiv.prodComm β α).hasSum_iff.mp h_swap_hasSum

/-- **Multivariate Banach-valued Chebyshev expansion and Cauchy poly-ellipse decay**:
if $G \colon \mathbb{C}^m \to X$ is bounded by $M \ge 0$ on $\prod_j \mathcal{E}_{r_j}$ ($r_j > 1$),
continuous on $\prod_j \overline{\mathcal{E}}_{r_j}$, and coordinatewise holomorphic on
$\prod_j \mathcal{E}_{r_j}$, then for $g(y) = G((y_j : \mathbb{C}))$:
1. $\|c_\nu(g)\| \le M \cdot 2^{|\{j : \nu_j \ne 0\}|} \prod_j r_j^{-\nu_j}$;
2. $\sum_\nu (\prod_j T_{\nu_j}(y_j)) \, c_\nu(g)$ converges unconditionally and absolutely to
   $g(y)$ for every $y \in [-1, 1]^m$. -/
theorem norm_multiChebyshevCoeff_le_and_hasSum {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] :
    ∀ (m : ℕ) (r : Fin m → ℝ) (_ : ∀ j, 1 < r j) (G : (Fin m → ℂ) → X) (M : ℝ) (_ : 0 ≤ M),
      ContinuousOn G (Set.pi Set.univ fun j ↦ Complex.closedBernsteinEllipse (r j)) →
      (∀ z ∈ Set.pi Set.univ fun j ↦ Complex.bernsteinEllipse (r j),
        ∀ j : Fin m, DifferentiableAt ℂ (fun ζ : ℂ ↦ G (Function.update z j ζ)) (z j)) →
      (∀ z ∈ Set.pi Set.univ fun j ↦ Complex.bernsteinEllipse (r j), ‖G z‖ ≤ M) →
      (∀ ν : Fin m → ℕ,
        ‖multiChebyshevCoeff m (fun y : Fin m → ℝ ↦ G (fun j ↦ (y j : ℂ))) ν‖ ≤
          M * (2 : ℝ) ^ ({j : Fin m | ν j ≠ 0}.toFinset.card) *
            ∏ j : Fin m, (r j) ^ (-(ν j : ℤ))) ∧
      (∀ y ∈ truncParamCube m,
        Summable (fun ν : Fin m → ℕ ↦
          ‖(∏ j : Fin m, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j)) •
            multiChebyshevCoeff m (fun y : Fin m → ℝ ↦ G (fun j ↦ (y j : ℂ))) ν‖) ∧
        HasSum (fun ν : Fin m → ℕ ↦
          (∏ j : Fin m, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j)) •
            multiChebyshevCoeff m (fun y : Fin m → ℝ ↦ G (fun j ↦ (y j : ℂ))) ν)
          (G (fun j ↦ (y j : ℂ))))
  | 0, r, _, G, M, _, _, _, hM => by
    refine ⟨fun ν ↦ ?_, fun y _ ↦ ?_⟩
    · have h1 := hM (fun i ↦ i.elim0) (by simp)
      have hcard0 : ({j : Fin 0 | ν j ≠ 0}.toFinset) = ∅ := by ext j; exact j.elim0
      have h_eq : multiChebyshevCoeff 0 (fun y : Fin 0 → ℝ ↦ G (fun j ↦ (y j : ℂ))) ν =
          G (fun i ↦ i.elim0) := by
        rw [multiChebyshevCoeff_zero]; congr 1; ext i; exact i.elim0
      rw [h_eq, hcard0, Finset.card_empty, pow_zero, mul_one, Fin.prod_univ_zero, mul_one]
      exact h1
    · refine ⟨(hasSum_fintype _).summable, ?_⟩
      convert hasSum_fintype (fun ν : Fin 0 → ℕ ↦
        (∏ j : Fin 0, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j)) •
          multiChebyshevCoeff 0 (fun y : Fin 0 → ℝ ↦ G (fun j ↦ (y j : ℂ))) ν)
      simp only [Finset.univ_unique, Finset.sum_singleton, multiChebyshevCoeff_zero]
      rw [Fin.prod_univ_zero, one_smul]
      congr 1; ext i; exact i.elim0
  | m + 1, r, hr, G, M, hM0, hcont, hdiff, hM => by
    classical
    let E_r : Set (Fin (m + 1) → ℂ) := Set.pi Set.univ fun j ↦ Complex.bernsteinEllipse (r j)
    let K_r : Set (Fin (m + 1) → ℂ) :=
      Set.pi Set.univ fun j ↦ Complex.closedBernsteinEllipse (r j)
    let E_init : Set (Fin m → ℂ) :=
      Set.pi Set.univ fun i : Fin m ↦ Complex.bernsteinEllipse (r (Fin.castSucc i))
    let K_init : Set (Fin m → ℂ) :=
      Set.pi Set.univ fun i : Fin m ↦ Complex.closedBernsteinEllipse (r (Fin.castSucc i))
    let rm : ℝ := r (Fin.last m)
    have hrm : 1 < rm := hr (Fin.last m)
    have hsnoc_E : ∀ z ∈ E_init, ∀ w ∈ Complex.bernsteinEllipse rm, Fin.snoc z w ∈ E_r := by
      intro z hz w hw j
      exact j.lastCases (by simpa [rm] using hw) fun i ↦ by simpa using hz i (Set.mem_univ i)
    have hsnoc_K : ∀ z ∈ K_init, ∀ w ∈ Complex.closedBernsteinEllipse rm, Fin.snoc z w ∈ K_r := by
      intro z hz w hw j
      exact j.lastCases (by simpa [rm] using hw) fun i ↦ by simpa using hz i (Set.mem_univ i)
    have hdiff_w : ∀ z ∈ E_init,
        DifferentiableOn ℂ (fun w : ℂ ↦ G (Fin.snoc z w)) (Complex.bernsteinEllipse rm) := by
      intro z hz w hw
      have hupd : (fun ζ : ℂ ↦ G (Fin.snoc z ζ)) =
          fun ζ : ℂ ↦ G (Function.update (Fin.snoc z w) (Fin.last m) ζ) := by
        ext ζ; congr 1; ext j; refine j.lastCases (by simp) (fun i ↦ by simp)
      rw [hupd]
      have hda := hdiff (Fin.snoc z w) (hsnoc_E z hz w hw) (Fin.last m)
      rw [Fin.snoc_last] at hda
      exact hda.differentiableWithinAt
    have hcoeff_bound : ∀ k : ℕ, ∀ z ∈ E_init,
        ‖Polynomial.Chebyshev.vectorChebyshevCoeff (fun w : ℂ ↦ G (Fin.snoc z w)) k‖ ≤
          M * (if k = 0 then (1 : ℝ) else 2) * rm ^ (-(k : ℤ)) := fun k z hz ↦ by
      by_cases hk : k = 0
      · subst hk; rw [ite_eq_left rfl, mul_one, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
        exact Polynomial.Chebyshev.norm_vectorChebyshevCoeff_zero_le hrm (hdiff_w z hz)
          fun w hw ↦ hM _ (hsnoc_E z hz w hw)
      · rw [ite_eq_right hk]
        calc ‖Polynomial.Chebyshev.vectorChebyshevCoeff (fun w : ℂ ↦ G (Fin.snoc z w)) k‖
            ≤ 2 * M * rm ^ (-(k : ℤ)) :=
              Polynomial.Chebyshev.norm_vectorChebyshevCoeff_le hrm (hdiff_w z hz)
                (fun w hw ↦ hM _ (hsnoc_E z hz w hw)) (Nat.pos_of_ne_zero hk)
          _ = M * 2 * rm ^ (-(k : ℤ)) := by ring
    let Hk : ℕ → (Fin m → ℂ) → X := fun k z ↦
      Polynomial.Chebyshev.vectorChebyshevCoeff (fun w : ℂ ↦ G (Fin.snoc z w)) k
    have hcont_Hk : ∀ k : ℕ, ContinuousOn (Hk k) K_init := fun k ↦ by
      have hK_comp : IsCompact K_init :=
        isCompact_univ_pi fun i ↦ Complex.isCompact_closedBernsteinEllipse (r (Fin.castSucc i))
      have hmap_snoc : MapsTo (fun p : (Fin m → ℂ) × ℂ ↦
          Fin.snoc (α := fun _ ↦ ℂ) p.1 (Complex.joukowsky p.2))
          (K_init ×ˢ sphere (0 : ℂ) 1) K_r := by
        rintro ⟨z, ζ⟩ ⟨hz, hζ⟩
        have hζ_mem : Complex.joukowsky ζ ∈ Complex.closedBernsteinEllipse rm := by
          rw [Complex.closedBernsteinEllipse_eq_image_joukowsky]
          exact ⟨ζ, ⟨(mem_sphere_zero_iff_norm.mp hζ).ge,
            (mem_sphere_zero_iff_norm.mp hζ).le.trans hrm.le⟩, rfl⟩
        exact hsnoc_K z hz _ hζ_mem
      have hcont_snoc : ContinuousOn (fun p : (Fin m → ℂ) × ℂ ↦
          Fin.snoc (α := fun _ ↦ ℂ) p.1 (Complex.joukowsky p.2))
          (K_init ×ˢ sphere (0 : ℂ) 1) := by
        refine continuousOn_pi.mpr fun j ↦ j.lastCases ?_ fun i ↦ ?_
        · simp only [Fin.snoc_last]
          refine (Complex.differentiableOn_joukowsky (s := sphere (0 : ℂ) 1)
            (fun h0 ↦ by simp at h0)).continuousOn.comp
            continuous_snd.continuousOn fun _ hp ↦ hp.2
        · simp only [Fin.snoc_castSucc]
          exact ((continuous_apply i).comp continuous_fst).continuousOn
      have hcomp_snoc : ContinuousOn (fun p : (Fin m → ℂ) × ℂ ↦
          G (Fin.snoc p.1 (Complex.joukowsky p.2))) (K_init ×ˢ sphere (0 : ℂ) 1) :=
        hcont.comp hcont_snoc hmap_snoc
      exact continuousOn_vectorChebyshevCoeff_of_compact hK_comp
        (F := fun z : Fin m → ℂ ↦ fun w : ℂ ↦ G (Fin.snoc z w)) hcomp_snoc k
    have hdiff_Hk : ∀ k : ℕ, ∀ z ∈ E_init, ∀ i : Fin m,
        DifferentiableAt ℂ (fun ξ : ℂ ↦ Hk k (Function.update z i ξ)) (z i) := by
      intro k z hz i
      have hopen : IsOpen (Complex.bernsteinEllipse (r (Fin.castSucc i))) :=
        Complex.isOpen_bernsteinEllipse (hr (Fin.castSucc i))
      obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hopen (z i) (hz i (Set.mem_univ i))
      set δ₀ : ℝ := δ / 4
      have hδ₀ : 0 < δ₀ := by positivity
      have hcb_sub : closedBall (z i) (2 * δ₀) ⊆ Complex.bernsteinEllipse (r (Fin.castSucc i)) :=
        fun ξ hξ ↦ hball_sub (by
          rw [mem_ball]; rw [mem_closedBall] at hξ
          have : 2 * δ₀ < δ := by dsimp [δ₀]; linarith
          exact hξ.trans_lt this)
      have hupd_E : ∀ ξ ∈ closedBall (z i) (2 * δ₀), Function.update z i ξ ∈ E_init := by
        intro ξ hξ j
        rcases eq_or_ne j i with rfl | hji
        · simpa using hcb_sub hξ
        · simpa [Function.update_of_ne hji] using hz j (Set.mem_univ j)
      have hupd_K : ∀ ξ ∈ ball (z i) δ₀, Function.update z i ξ ∈ K_init := fun ξ hξ j _ ↦ by
        change Function.update z i ξ j ∈ Complex.closedBernsteinEllipse (r (Fin.castSucc j))
        rw [Complex.closedBernsteinEllipse_eq_closure_bernsteinEllipse (hr (Fin.castSucc j))]
        exact subset_closure (hupd_E ξ (ball_subset_closedBall.trans (closedBall_subset_closedBall
          (by linarith)) hξ) j (Set.mem_univ j))
      let H_loc : ℂ → ℂ → X := fun ξ w ↦ G (Fin.snoc (Function.update z i ξ) w)
      have hcont_θ : ∀ ξ ∈ ball (z i) δ₀,
          Continuous (fun θ : ℝ ↦ H_loc ξ (Complex.joukowsky (circleMap 0 1 θ))) := by
        intro ξ hξ
        have hmap_θ : MapsTo (fun θ : ℝ ↦ Fin.snoc (α := fun _ ↦ ℂ) (Function.update z i ξ)
            (Complex.joukowsky (circleMap 0 1 θ))) Set.univ K_r := by
          intro θ _
          refine hsnoc_K _ (hupd_K ξ hξ) _ ?_
          rw [Complex.closedBernsteinEllipse_eq_image_joukowsky]
          refine ⟨circleMap 0 1 θ, ⟨?_, ?_⟩, rfl⟩ <;> simp [norm_circleMap_zero, hrm.le]
        have hc_θ : Continuous (fun θ : ℝ ↦ Fin.snoc (α := fun _ ↦ ℂ) (Function.update z i ξ)
            (Complex.joukowsky (circleMap 0 1 θ))) := by
          refine continuous_pi fun j ↦ j.lastCases ?_ fun i' ↦ ?_
          · simp only [Fin.snoc_last]
            exact (Complex.differentiableOn_joukowsky (s := sphere (0 : ℂ) 1)
              (fun h0 ↦ by simp at h0)).continuousOn.comp_continuous
              (continuous_circleMap 0 1) fun θ ↦ circleMap_mem_sphere 0 (by norm_num) θ
          · simp only [Fin.snoc_castSucc]; exact continuous_const
        exact hcont.comp_continuous hc_θ fun θ ↦ hmap_θ (Set.mem_univ θ)
      have hdiff_loc : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ ξ ∈ closedBall (z i) (2 * δ₀),
          DifferentiableAt ℂ (fun ξ' ↦ H_loc ξ' (Complex.joukowsky ζ)) ξ := by
        intro ζ hζ ξ hξ
        have hζ_mem : Complex.joukowsky ζ ∈ Complex.bernsteinEllipse rm := by
          rw [Complex.bernsteinEllipse_def]
          exact ⟨ζ, ⟨by rw [mem_sphere_zero_iff_norm.mp hζ]; exact inv_lt_one_of_one_lt₀ hrm,
            by rw [mem_sphere_zero_iff_norm.mp hζ]; exact hrm⟩, rfl⟩
        let z' := Fin.snoc (α := fun _ ↦ ℂ) (Function.update z i ξ) (Complex.joukowsky ζ)
        have heq_fn : (fun ξ' ↦ H_loc ξ' (Complex.joukowsky ζ)) =
            fun ξ' ↦ G (Function.update z' (Fin.castSucc i) ξ') := by
          funext ξ'; exact congrArg G (by
            ext j; refine j.lastCases ?_ fun i' ↦ ?_
            · rw [Function.update_of_ne (Fin.castSucc_ne_last i).symm]
              have h1 :=
                Fin.snoc_last (α := fun _ ↦ ℂ) (Complex.joukowsky ζ) (Function.update z i ξ')
              have h2 :=
                Fin.snoc_last (α := fun _ ↦ ℂ) (Complex.joukowsky ζ) (Function.update z i ξ)
              exact h1.trans h2.symm
            · by_cases h : i' = i <;> simp [z', h])
        rw [heq_fn]
        have hda := hdiff z' (hsnoc_E _ (hupd_E ξ hξ) _ hζ_mem) (Fin.castSucc i)
        simpa [z'] using hda
      have hbnd_loc : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ ξ ∈ closedBall (z i) (2 * δ₀),
          ‖H_loc ξ (Complex.joukowsky ζ)‖ ≤ M := fun ζ hζ ξ hξ ↦ by
        have hζ_mem : Complex.joukowsky ζ ∈ Complex.bernsteinEllipse rm := by
          rw [Complex.bernsteinEllipse_def]
          exact ⟨ζ, ⟨by rw [mem_sphere_zero_iff_norm.mp hζ]; exact inv_lt_one_of_one_lt₀ hrm,
            by rw [mem_sphere_zero_iff_norm.mp hζ]; exact hrm⟩, rfl⟩
        exact hM _ (hsnoc_E _ (hupd_E ξ hξ) _ hζ_mem)
      have hdl := differentiableAt_circleLaurentCoeff_param hδ₀ hM0 hcont_θ hdiff_loc hbnd_loc
        (k : ℤ)
      have hdl0 := differentiableAt_circleLaurentCoeff_param hδ₀ hM0 hcont_θ hdiff_loc hbnd_loc 0
      dsimp only [Hk]
      simp_rw [Polynomial.Chebyshev.vectorChebyshevCoeff_def]
      split_ifs
      · exact hdl0
      · exact hdl.const_smul (2 : ℂ)
    have hcoeff_compat : ∀ y : Fin m → ℝ, ∀ k : ℕ,
        Hk k (fun i ↦ (y i : ℂ)) =
          Polynomial.Chebyshev.vectorChebyshevCoeff
            (fun w : ℂ ↦ G (Fin.snoc (fun i ↦ (y i : ℂ)) (w.re : ℂ))) k := fun y k ↦ by
      have hsph_eq : Set.EqOn
          (fun ζ : ℂ ↦ G (Fin.snoc (fun i ↦ (y i : ℂ)) (Complex.joukowsky ζ)))
          (fun ζ : ℂ ↦ G (Fin.snoc (fun i ↦ (y i : ℂ)) ((Complex.joukowsky ζ).re : ℂ)))
          (sphere (0 : ℂ) 1) := fun ζ hζ ↦ by
        obtain ⟨hjouk, _⟩ := joukowsky_sphere_one_eq_re hζ
        dsimp only; rw [hjouk, Complex.ofReal_re]
      dsimp only [Hk]
      rw [Polynomial.Chebyshev.vectorChebyshevCoeff_def,
        Polynomial.Chebyshev.vectorChebyshevCoeff_def]
      split_ifs
      · exact TauCeti.circleLaurentCoeff_congr (by norm_num) hsph_eq 0
      · congr 1
        exact TauCeti.circleLaurentCoeff_congr (by norm_num) hsph_eq (k : ℤ)
    have hreal_compat : ∀ (y : Fin m → ℝ) (w : ℂ),
        (fun j : Fin (m + 1) ↦ ((Fin.snoc (α := fun _ ↦ ℝ) y w.re j : ℝ) : ℂ)) =
          Fin.snoc (α := fun _ ↦ ℂ) (fun i ↦ (y i : ℂ)) (w.re : ℂ) := fun y w ↦ by
      ext j; refine j.lastCases (by simp) (fun i ↦ by simp)
    refine ⟨fun ν ↦ ?_, fun y hy ↦ ?_⟩
    · set k : ℕ := ν (Fin.last m)
      set c_k : ℝ := if k = 0 then (1 : ℝ) else 2
      have hck_nn : 0 ≤ c_k := by dsimp [c_k]; split_ifs <;> positivity
      have ih := norm_multiChebyshevCoeff_le_and_hasSum m (fun i ↦ r (Fin.castSucc i))
        (fun i ↦ hr (Fin.castSucc i)) (Hk k) (M * c_k * rm ^ (-(k : ℤ)))
        (mul_nonneg (mul_nonneg hM0 hck_nn) (zpow_nonneg (zero_lt_one.trans hrm).le _))
        (hcont_Hk k) (hdiff_Hk k) (hcoeff_bound k)
      have hcongr_c :
          multiChebyshevCoeff (m + 1) (fun y : Fin (m + 1) → ℝ ↦ G (fun j ↦ (y j : ℂ))) ν =
            multiChebyshevCoeff m (fun y : Fin m → ℝ ↦ Hk k (fun i ↦ (y i : ℂ)))
              (Fin.init ν) := by
        rw [multiChebyshevCoeff_succ]
        refine multiChebyshevCoeff_congr (fun y _ ↦ ?_) (Fin.init ν)
        rw [hcoeff_compat y k]; congr 1; ext w; simp_rw [hreal_compat y w]
      rw [hcongr_c]
      have hbnd_init := ih.1 (Fin.init ν)
      refine hbnd_init.trans_eq ?_
      have hcard : ({j : Fin (m + 1) | ν j ≠ 0}.toFinset.card) =
          ({i : Fin m | Fin.init ν i ≠ 0}.toFinset.card) + (if k = 0 then 0 else 1) := by
        let S₁ : Finset (Fin (m + 1)) := {j : Fin (m + 1) | ν j ≠ 0}.toFinset
        let S₀ : Finset (Fin m) := {i : Fin m | Fin.init ν i ≠ 0}.toFinset
        by_cases hk0 : k = 0
        · have hbij : S₁ = S₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
            ext j; refine j.lastCases (by simp [S₁, k, hk0]) fun i ↦ by
              simp only [S₁, S₀, Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_map,
                Function.Embedding.coeFn_mk, Fin.castSucc_inj, exists_eq_right]
              rfl
          simp [S₁, S₀, hk0, hbij]
        · have hbij : S₁ = insert (Fin.last m)
              (S₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
            ext j; refine j.lastCases (by simp [S₁, k, hk0]) fun i ↦ by
              simp only [S₁, S₀, Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
                Finset.mem_map, Function.Embedding.coeFn_mk, Fin.castSucc_inj, exists_eq_right,
                Fin.castSucc_ne_last, false_or]
              rfl
          simp [S₁, S₀, hk0, hbij]
      rw [hcard, pow_add, Fin.prod_univ_castSucc]
      have hprod_eq : (∏ i : Fin m, r i.castSucc ^ (-(Fin.init ν i : ℤ))) =
          ∏ i : Fin m, r i.castSucc ^ (-(ν i.castSucc : ℤ)) :=
        Finset.prod_congr rfl fun i _ ↦ rfl
      rw [hprod_eq]
      dsimp [c_k, rm, k]; split_ifs <;> ring
    · set y_init : Fin m → ℝ := Fin.init y
      have hy_init : y_init ∈ truncParamCube m := mem_truncParamCube.mpr fun i ↦ by
        exact mem_truncParamCube.mp hy (Fin.castSucc i)
      have hy_last : y (Fin.last m) ∈ Set.Icc (-1 : ℝ) 1 := mem_truncParamCube.mp hy (Fin.last m)
      have h_ih : ∀ k : ℕ,
          Summable (fun μ : Fin m → ℕ ↦
            ‖(∏ i : Fin m, (Polynomial.Chebyshev.T ℝ (μ i)).eval (y_init i)) •
              multiChebyshevCoeff m (fun y' : Fin m → ℝ ↦ Hk k (fun i ↦ (y' i : ℂ))) μ‖) ∧
          HasSum (fun μ : Fin m → ℕ ↦
            (∏ i : Fin m, (Polynomial.Chebyshev.T ℝ (μ i)).eval (y_init i)) •
              multiChebyshevCoeff m (fun y' : Fin m → ℝ ↦ Hk k (fun i ↦ (y' i : ℂ))) μ)
            (Hk k (fun i ↦ (y_init i : ℂ))) := fun k ↦
        (norm_multiChebyshevCoeff_le_and_hasSum m (fun i ↦ r (Fin.castSucc i))
          (fun i ↦ hr (Fin.castSucc i)) (Hk k) (M * (if k = 0 then (1 : ℝ) else 2) *
            rm ^ (-(k : ℤ)))
          (mul_nonneg (mul_nonneg hM0 (by split_ifs <;> positivity))
            (zpow_nonneg (zero_lt_one.trans hrm).le _))
          (hcont_Hk k) (hdiff_Hk k) (hcoeff_bound k)).2 y_init hy_init
      let e_split : (Fin (m + 1) → ℕ) ≃ (Fin m → ℕ) × ℕ :=
        { toFun := fun ν ↦ (Fin.init ν, ν (Fin.last m))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun ν ↦ Fin.snoc_init_self ν
          right_inv := fun p ↦ by cases p; simp [Fin.init_snoc, Fin.snoc_last] }
      have hterm_prod : ∀ p : (Fin m → ℕ) × ℕ,
          (∏ j : Fin (m + 1),
              (Polynomial.Chebyshev.T ℝ (Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2 j)).eval (y j)) •
            multiChebyshevCoeff (m + 1) (fun y : Fin (m + 1) → ℝ ↦ G (fun j ↦ (y j : ℂ)))
              (Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2) =
          ((Polynomial.Chebyshev.T ℝ p.2).eval (y (Fin.last m))) •
            ((∏ i : Fin m, (Polynomial.Chebyshev.T ℝ (p.1 i)).eval (y_init i)) •
              multiChebyshevCoeff m (fun y' : Fin m → ℝ ↦ Hk p.2 (fun i ↦ (y' i : ℂ))) p.1) := by
        rintro ⟨μ, k⟩
        have hcongr_c :
            multiChebyshevCoeff (m + 1) (fun y : Fin (m + 1) → ℝ ↦ G (fun j ↦ (y j : ℂ)))
              (Fin.snoc (α := fun _ ↦ ℕ) μ k) =
              multiChebyshevCoeff m (fun y' : Fin m → ℝ ↦ Hk k (fun i ↦ (y' i : ℂ))) μ := by
          rw [multiChebyshevCoeff_succ, Fin.snoc_last, Fin.init_snoc]
          refine multiChebyshevCoeff_congr (fun y' _ ↦ ?_) μ
          rw [hcoeff_compat y' k]; congr 1; ext w; simp_rw [hreal_compat y' w]
        rw [hcongr_c, Fin.prod_univ_castSucc, Fin.snoc_last]
        simp_rw [Fin.snoc_castSucc, y_init, Fin.init]
        rw [mul_comm, ← mul_smul]
      have h_maj : ∀ p : (Fin m → ℕ) × ℕ,
          ‖((Polynomial.Chebyshev.T ℝ p.2).eval (y (Fin.last m))) •
            ((∏ i : Fin m, (Polynomial.Chebyshev.T ℝ (p.1 i)).eval (y_init i)) •
              multiChebyshevCoeff m (fun y' : Fin m → ℝ ↦ Hk p.2 (fun i ↦ (y' i : ℂ))) p.1)‖ ≤
          (M * (2 : ℝ) * (rm⁻¹) ^ p.2) *
            ((2 : ℝ) ^ m * ∏ i : Fin m, ((r (Fin.castSucc i))⁻¹) ^ (p.1 i)) := by
        rintro ⟨μ, k⟩
        have hT_last : |(Polynomial.Chebyshev.T ℝ k).eval (y (Fin.last m))| ≤ 1 :=
          Polynomial.Chebyshev.abs_eval_T_real_le_one k (abs_le.mpr hy_last)
        have hT_init : ∏ i : Fin m, |(Polynomial.Chebyshev.T ℝ (μ i)).eval (y_init i)| ≤ 1 :=
          Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦
            Polynomial.Chebyshev.abs_eval_T_real_le_one (μ i)
              (abs_le.mpr (mem_truncParamCube.mp hy_init i))
        have hnorm_c : ‖multiChebyshevCoeff m (fun y' : Fin m → ℝ ↦ Hk k (fun i ↦ (y' i : ℂ))) μ‖ ≤
            (M * (2 : ℝ) * (rm⁻¹) ^ k) *
              ((2 : ℝ) ^ m * ∏ i : Fin m, ((r (Fin.castSucc i))⁻¹) ^ (μ i)) := by
          have hb_c := (norm_multiChebyshevCoeff_le_and_hasSum m (fun i ↦ r (Fin.castSucc i))
            (fun i ↦ hr (Fin.castSucc i)) (Hk k)
            (M * (if k = 0 then (1 : ℝ) else 2) * rm ^ (-(k : ℤ)))
            (mul_nonneg (mul_nonneg hM0 (by split_ifs <;> positivity))
              (zpow_nonneg (zero_lt_one.trans hrm).le _))
            (hcont_Hk k) (hdiff_Hk k) (hcoeff_bound k)).1 μ
          have hck_le : (if k = 0 then (1 : ℝ) else 2) ≤ 2 := by split_ifs <;> norm_num
          have h2_le : (2 : ℝ) ^ ({i : Fin m | μ i ≠ 0}.toFinset.card) ≤ (2 : ℝ) ^ m := by
            refine pow_le_pow_right₀ (by norm_num) ?_
            calc ({i : Fin m | μ i ≠ 0}.toFinset.card) ≤ (Finset.univ : Finset (Fin m)).card :=
                  Finset.card_le_univ _
              _ = m := Fintype.card_fin m
          have hrm_eq : rm ^ (-(k : ℤ)) = (rm⁻¹) ^ k := by rw [zpow_neg, zpow_natCast, inv_pow]
          have hprod_eq : (∏ i : Fin m, (r (Fin.castSucc i)) ^ (-(μ i : ℤ))) =
              ∏ i : Fin m, ((r (Fin.castSucc i))⁻¹) ^ (μ i) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [zpow_neg, zpow_natCast, inv_pow]
          refine hb_c.trans ?_
          rw [hrm_eq, hprod_eq]
          have h_term1 : M * (if k = 0 then (1 : ℝ) else 2) * (rm⁻¹) ^ k ≤ M * 2 * (rm⁻¹) ^ k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hck_le hM0)
              (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hrm).le) _)
          have h_term2 : M * (if k = 0 then (1 : ℝ) else 2) * (rm⁻¹) ^ k *
                (2 : ℝ) ^ ({i : Fin m | μ i ≠ 0}.toFinset.card) ≤
              M * 2 * (rm⁻¹) ^ k * (2 : ℝ) ^ m :=
            mul_le_mul h_term1 h2_le (by positivity) (mul_nonneg (mul_nonneg hM0 (by norm_num))
              (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hrm).le) _))
          have h_term3 : M * (if k = 0 then (1 : ℝ) else 2) * (rm⁻¹) ^ k *
                (2 : ℝ) ^ ({i : Fin m | μ i ≠ 0}.toFinset.card) *
                ∏ i : Fin m, ((r (Fin.castSucc i))⁻¹) ^ (μ i) ≤
              M * 2 * (rm⁻¹) ^ k * (2 : ℝ) ^ m *
                ∏ i : Fin m, ((r (Fin.castSucc i))⁻¹) ^ (μ i) :=
            mul_le_mul_of_nonneg_right h_term2 (Finset.prod_nonneg fun i _ ↦
              pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans (hr (Fin.castSucc i))).le) _)
          exact h_term3.trans_eq (by ring)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod]
        dsimp only
        calc |(Polynomial.Chebyshev.T ℝ k).eval (y (Fin.last m))| *
              ((∏ i : Fin m, |(Polynomial.Chebyshev.T ℝ (μ i)).eval (y_init i)|) *
                ‖multiChebyshevCoeff m (fun y' : Fin m → ℝ ↦ Hk k (fun i ↦ (y' i : ℂ))) μ‖)
            ≤ 1 * (1 *
                ‖multiChebyshevCoeff m (fun y' : Fin m → ℝ ↦ Hk k (fun i ↦ (y' i : ℂ))) μ‖) :=
              mul_le_mul hT_last (mul_le_mul hT_init le_rfl (norm_nonneg _) zero_le_one)
                (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _))
                zero_le_one
          _ ≤ (M * 2 * (rm⁻¹) ^ k) *
                ((2 : ℝ) ^ m * ∏ i : Fin m, ((r (Fin.castSucc i))⁻¹) ^ (μ i)) := by
              simpa using hnorm_c
      have hgeom_m : Summable (fun μ : Fin m → ℕ ↦
          (2 : ℝ) ^ m * ∏ i : Fin m, ((r (Fin.castSucc i))⁻¹) ^ (μ i)) :=
        (summable_prod_inv_pow (fun i ↦ r (Fin.castSucc i))
          fun i ↦ hr (Fin.castSucc i)).mul_left ((2 : ℝ) ^ m)
      have hgeom_k : Summable (fun k : ℕ ↦ M * 2 * (rm⁻¹) ^ k) :=
        (summable_geometric_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hrm).le)
          (inv_lt_one_of_one_lt₀ hrm)).mul_left (M * 2)
      have h_prod_maj : Summable (fun p : (Fin m → ℕ) × ℕ ↦
          (M * 2 * (rm⁻¹) ^ p.2) *
            ((2 : ℝ) ^ m * ∏ i : Fin m, ((r (Fin.castSucc i))⁻¹) ^ (p.1 i))) := by
        have h_mul := hgeom_k.mul_of_nonneg hgeom_m
          (fun _ ↦ mul_nonneg (mul_nonneg hM0 (by positivity))
            (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hrm).le) _))
          (fun _ ↦ mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦
            pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans (hr (Fin.castSucc i))).le) _))
        exact h_mul.comp_injective Prod.swap_injective
      have h_summ_norm_prod : Summable (fun p : (Fin m → ℕ) × ℕ ↦
          ‖((Polynomial.Chebyshev.T ℝ p.2).eval (y (Fin.last m))) •
            ((∏ i : Fin m, (Polynomial.Chebyshev.T ℝ (p.1 i)).eval (y_init i)) •
              multiChebyshevCoeff m (fun y' : Fin m → ℝ ↦ Hk p.2 (fun i ↦ (y' i : ℂ))) p.1)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_maj h_prod_maj
      have h_summ_norm : Summable (fun ν : Fin (m + 1) → ℕ ↦
          ‖(∏ j : Fin (m + 1), (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j)) •
            multiChebyshevCoeff (m + 1) (fun y : Fin (m + 1) → ℝ ↦ G (fun j ↦ (y j : ℂ))) ν‖) := by
        rw [← e_split.symm.summable_iff]
        refine h_summ_norm_prod.congr fun p ↦ ?_
        change ‖((Polynomial.Chebyshev.T ℝ p.2).eval (y (Fin.last m))) •
            ((∏ i : Fin m, (Polynomial.Chebyshev.T ℝ (p.1 i)).eval (y_init i)) •
              multiChebyshevCoeff m (fun y' : Fin m → ℝ ↦ Hk p.2 (fun i ↦ (y' i : ℂ))) p.1)‖ =
          ‖(∏ j : Fin (m + 1),
              (Polynomial.Chebyshev.T ℝ (Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2 j)).eval (y j)) •
            multiChebyshevCoeff (m + 1) (fun y : Fin (m + 1) → ℝ ↦ G (fun j ↦ (y j : ℂ)))
              (Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2)‖
        exact congrArg norm (hterm_prod p).symm
      refine ⟨h_summ_norm, ?_⟩
      have h_summ_vec_prod : Summable (fun p : (Fin m → ℕ) × ℕ ↦
          ((Polynomial.Chebyshev.T ℝ p.2).eval (y (Fin.last m))) •
            ((∏ i : Fin m, (Polynomial.Chebyshev.T ℝ (p.1 i)).eval (y_init i)) •
              multiChebyshevCoeff m (fun y' : Fin m → ℝ ↦ Hk p.2 (fun i ↦ (y' i : ℂ))) p.1)) :=
        Summable.of_norm h_summ_norm_prod
      have hy_init_E : (fun i : Fin m ↦ (y_init i : ℂ)) ∈ E_init := fun i _ ↦
        Complex.ofReal_Icc_subset_bernsteinEllipse (hr (Fin.castSucc i))
          (Set.mem_image_of_mem _ (mem_truncParamCube.mp hy_init i))
      have h_1d : HasSum (fun k : ℕ ↦
          ((Polynomial.Chebyshev.T ℂ k).eval (y (Fin.last m) : ℂ)) •
            Hk k (fun i ↦ (y_init i : ℂ)))
          (G (Fin.snoc (fun i ↦ (y_init i : ℂ)) (y (Fin.last m) : ℂ))) :=
        Polynomial.Chebyshev.hasSum_vectorChebyshevCoeff hrm (hdiff_w _ hy_init_E)
          (Complex.ofReal_Icc_subset_bernsteinEllipse hrm (Set.mem_image_of_mem _ hy_last))
      have h_1d_real : HasSum (fun k : ℕ ↦
          ((Polynomial.Chebyshev.T ℝ k).eval (y (Fin.last m))) • Hk k (fun i ↦ (y_init i : ℂ)))
          (G (fun j ↦ (y j : ℂ))) := by
        have hsnoc_y : Fin.snoc (fun i ↦ (y_init i : ℂ)) (y (Fin.last m) : ℂ) =
            fun j ↦ (y j : ℂ) := by
          ext j; refine j.lastCases (by simp) (fun i ↦ by simp [y_init, Fin.init])
        rw [← hsnoc_y]
        refine h_1d.congr_fun fun k ↦ ?_
        rw [← Polynomial.Chebyshev.complex_ofReal_eval_T, Complex.coe_smul]
      have h_prod_hasSum : HasSum (fun p : (Fin m → ℕ) × ℕ ↦
          ((Polynomial.Chebyshev.T ℝ p.2).eval (y (Fin.last m))) •
            ((∏ i : Fin m, (Polynomial.Chebyshev.T ℝ (p.1 i)).eval (y_init i)) •
              multiChebyshevCoeff m (fun y' : Fin m → ℝ ↦ Hk p.2 (fun i ↦ (y' i : ℂ))) p.1))
          (G (fun j ↦ (y j : ℂ))) :=
        hasSum_prod_of_fibers
          (c := fun k : ℕ ↦ (Polynomial.Chebyshev.T ℝ k).eval (y (Fin.last m)))
          (a := fun k : ℕ ↦ fun μ : Fin m → ℕ ↦
            (∏ i : Fin m, (Polynomial.Chebyshev.T ℝ (μ i)).eval (y_init i)) •
              multiChebyshevCoeff m (fun y' : Fin m → ℝ ↦ Hk k (fun i ↦ (y' i : ℂ))) μ)
          (b := fun k : ℕ ↦ Hk k (fun i ↦ (y_init i : ℂ)))
          (fun k ↦ (h_ih k).2) h_1d_real h_summ_vec_prod
      rw [← e_split.symm.hasSum_iff]
      exact h_prod_hasSum.congr_fun fun p ↦ hterm_prod p


/-- Zero-padding embedding of `Fin m → ℂ` into `ℕ → ℂ`. -/
@[expose] def embedPoly (m : ℕ) (z : Fin m → ℂ) (k : ℕ) : ℂ :=
  if hk : k < m then z ⟨k, hk⟩ else 0

theorem embedPoly_def (m : ℕ) (z : Fin m → ℂ) :
    embedPoly m z = fun k ↦ if hk : k < m then z ⟨k, hk⟩ else 0 := rfl

@[simp, grind =]
theorem embedPoly_apply_of_lt {m : ℕ} (z : Fin m → ℂ) {k : ℕ} (hk : k < m) :
    embedPoly m z k = z ⟨k, hk⟩ := by simp [embedPoly, hk]

@[simp, grind =]
theorem embedPoly_apply_of_ge {m : ℕ} (z : Fin m → ℂ) {k : ℕ} (hk : m ≤ k) :
    embedPoly m z k = 0 := by simp [embedPoly, Nat.not_lt.mpr hk]

theorem continuous_embedPoly (m : ℕ) : Continuous (embedPoly m) :=
  continuous_pi fun k ↦ by
    by_cases hk : k < m
    · simpa [embedPoly, hk] using continuous_apply (⟨k, hk⟩ : Fin m)
    · simpa [embedPoly, hk] using continuous_const

theorem embedPoly_mapsTo_closed {m : ℕ} {ρ : ℕ → ℝ} {r : Fin m → ℝ}
    (hρ : ∀ k, 1 < ρ k) (hrρ : ∀ j : Fin m, r j ≤ ρ j.1) :
    Set.MapsTo (embedPoly m)
      (Set.pi Set.univ fun j : Fin m ↦ Complex.closedBernsteinEllipse (r j))
      (Complex.polyBernsteinEllipse ρ) := by
  intro z hz k _
  by_cases hk : k < m
  · simpa [embedPoly, hk] using
      Complex.closedBernsteinEllipse_mono (hrρ ⟨k, hk⟩) (hz ⟨k, hk⟩ (Set.mem_univ _))
  · simpa [embedPoly, hk] using Complex.zero_mem_closedBernsteinEllipse (hρ k).le

theorem embedPoly_mapsTo_open {m : ℕ} {ρ : ℕ → ℝ} {r : Fin m → ℝ}
    (hρ : ∀ k, 1 < ρ k) (hr1 : ∀ j : Fin m, 1 < r j) (hrρ : ∀ j : Fin m, r j ≤ ρ j.1) :
    Set.MapsTo (embedPoly m)
      (Set.pi Set.univ fun j : Fin m ↦ Complex.bernsteinEllipse (r j))
      (Complex.polyBernsteinEllipse ρ) := fun z hz ↦
  embedPoly_mapsTo_closed hρ hrρ fun j hj ↦ by
    have hsub : Complex.bernsteinEllipse (r j) ⊆ Complex.closedBernsteinEllipse (r j) := by
      rw [Complex.closedBernsteinEllipse_eq_closure_bernsteinEllipse (hr1 j)]
      exact subset_closure
    exact hsub (hz j hj)

theorem embedPoly_update_differentiableAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {ρ : ℕ → ℝ} {r : Fin m → ℝ} (hρ : ∀ k, 1 < ρ k) (hr1 : ∀ j : Fin m, 1 < r j)
    (hrρ : ∀ j : Fin m, r j ≤ ρ j.1) {uExt : (ℕ → ℂ) → X}
    (hdiff : ∀ z ∈ Complex.polyTubeNhd ρ, ∀ j : ℕ,
      DifferentiableAt ℂ (fun ζ : ℂ ↦ uExt (Function.update z j ζ)) (z j))
    {z : Fin m → ℂ} (hz : z ∈ Set.pi Set.univ fun j : Fin m ↦ Complex.bernsteinEllipse (r j))
    (j : Fin m) :
    DifferentiableAt ℂ (fun ζ ↦ uExt (embedPoly m (Function.update z j ζ))) (z j) := by
  have hupd : (fun ζ : ℂ ↦ uExt (embedPoly m (Function.update z j ζ))) =
      fun ζ : ℂ ↦ uExt (Function.update (embedPoly m z) j.1 ζ) := by
    funext ζ
    refine congrArg uExt ?_
    funext k
    by_cases hk : k < m
    · rcases eq_or_ne (⟨k, hk⟩ : Fin m) j with hkj | hkj
      · have hkeq : k = j.1 := congrArg Fin.val hkj
        subst hkeq; simp [embedPoly, hk]
      · have hkne : k ≠ j.1 := fun heq ↦ hkj (Fin.ext heq)
        simp [embedPoly, hk, hkj, hkne]
    · have hkne : k ≠ j.1 := fun heq ↦ hk (heq ▸ j.2)
      simp [embedPoly, hk, hkne]
  rw [hupd]
  have hmem := Complex.polyBernsteinEllipse_subset_polyTubeNhd hρ
    (embedPoly_mapsTo_open hρ hr1 hrρ hz)
  have hda := hdiff (embedPoly m z) hmem j.1
  simpa [embedPoly, j.2] using hda

theorem embedPoly_ofReal_eq_paramZeroPad (m : ℕ) (y : Fin m → ℝ) :
    embedPoly m (fun j ↦ (y j : ℂ)) = fun k ↦ (paramZeroPad m y k : ℂ) := by
  ext k
  by_cases hk : k < m
  · simp [embedPoly, hk]
  · simp [embedPoly, hk, Nat.not_lt.mp hk]


end Analysis
