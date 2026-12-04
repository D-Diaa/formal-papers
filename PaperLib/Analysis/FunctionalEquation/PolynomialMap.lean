module

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic

import PaperLib.NumericalAnalysis.FiniteDifference.SimplexDividedDiff
import PaperLib.Analysis.FunctionalEquation.AdditiveSubgradient
import Mathlib.LinearAlgebra.Lagrange

/-!
# Fréchet–Djoković–Ger Polynomial Functional Equations on Rational Vector Spaces and Intervals

Algebraic and real-analytic theory of **polynomial functional equations** (`Δ_h^n f = 0`) and their
representation as finite sums of diagonals of symmetric multi-additive maps
(`MultilinearMap.IsSymmetric` from `PaperLib.Algebra.Group.SymmetricMultilinear`):

1. **Polynomial-sum annihilation**: annihilation of generalized polynomial sums
   `A₀ + ∑ k ∈ Finset.Ico 1 n, A k (fun _ ↦ y)` by mixed forward differences of length `≥ n`
   (`MultilinearMap.fwdDiffList_polySum_eq_zero`) and constant-step `n`-th forward differences
   (`MultilinearMap.fwdDiff_iter_polySum_eq_zero`).
2. **Global Fréchet–Djoković–Mazur–Orlicz characterization on `ℚ`-vector spaces**: equivalence
   between vanishing constant-step `n`-th differences `(fwdDiff h)^[n] f x = 0`, vanishing mixed
   `n`-increment differences `TauCeti.fwdDiffList (List.ofFn h) f x = 0`, and representation as
   `A₀ + ∑ k ∈ Finset.Ico 1 n, A k (fun _ ↦ x)` with symmetric `ℤ`-multilinear `A k`, together
   with translation invariance (`MultilinearMap.exists_isSymm_polySum_shift`).
3. **Interval Fréchet–Djoković–Ger characterization on convex subsets `I ⊆ ℝ`**: extension of
   vanishing forward differences on an arbitrary convex set `I : Set ℝ` (open, half-open, closed,
   or degenerate) to a global representation on `I` as `A₀ + ∑ k ∈ Finset.Ico 1 n, A k (fun _ ↦ x)`
   with symmetric `ℤ`-multilinear `A k : (Fin k → ℝ) →ₘₗ[ℤ] ℝ`, and equivalence with mixed
   positive-increment differences on `I`.
4. **Non-vacuity and sharpness witnesses**: discontinuous `n`-polynomial functions on every
   nontrivial convex subset `I ⊆ ℝ` for `2 ≤ n`, and an everywhere nonnegative (bounded-below)
   discontinuous solution of `(fwdDiff h)^[3] f x = 0` on `ℝ`.

## Main declarations

- `MultilinearMap.fwdDiffList_polySum_eq_zero`, `MultilinearMap.fwdDiff_iter_polySum_eq_zero`:
  annihilation of finite polynomial sums by mixed and constant-step forward differences.
- `MultilinearMap.forall_fwdDiff_iter_eq_zero_iff_fwdDiffList`,
  `MultilinearMap.forall_fwdDiff_iter_eq_zero_iff_exists_isSymm_polySum`,
  `MultilinearMap.exists_isSymm_polySum_shift`:
  global Fréchet–Djoković–Mazur–Orlicz characterization and shift closure on `ℚ`-vector spaces.
- `Real.fwdDiff_iter_eq_zero_on_convex_iff`, `Real.fwdDiffList_eq_zero_on_convex_iff`:
  Fréchet–Djoković–Ger representation on arbitrary convex subsets of `ℝ`.
- `Real.exists_fwdDiff_iter_eq_zero_on_convex_not_continuousOn`,
  `Real.exists_fwdDiff_iter_three_eq_zero_nonneg_not_continuous`:
  discontinuous polynomial-equation and nonnegative cubic-difference-free witnesses on `ℝ`.
-/

namespace MultilinearMap

section PolynomialAnnihilation

open Finset

private lemma fwdDiffList_const_of_pos_length {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    {l : List M} (hl : 1 ≤ l.length) (c : G) : TauCeti.fwdDiffList l (fun _ : M ↦ c) = 0 := by
  cases l with
  | nil => simp at hl
  | cons a tl =>
    induction tl generalizing a with
    | nil => ext y; simp [TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_nil, fwdDiff]
    | cons b tl ih => rw [TauCeti.fwdDiffList_cons, ih b (by simp)]; ext y; simp [fwdDiff]

private lemma fwdDiffList_sum {M G ι : Type*} [AddCommMonoid M] [AddCommGroup G]
    (l : List M) (s : Finset ι) (F : ι → M → G) :
    TauCeti.fwdDiffList l (fun y ↦ ∑ k ∈ s, F k y) =
      fun y ↦ ∑ k ∈ s, TauCeti.fwdDiffList l (F k) y := by
  induction l with
  | nil => ext y; simp [TauCeti.fwdDiffList_nil]
  | cons a tl ih =>
    rw [TauCeti.fwdDiffList_cons, ih]; ext y
    simp [fwdDiff, sum_sub_distrib, TauCeti.fwdDiffList_cons]

/-- Any mixed forward difference of length `l.length ≥ n` (`1 ≤ n`) annihilates every finite
polynomial sum `y ↦ A₀ + ∑ k ∈ Finset.Ico 1 n, A k (fun _ ↦ y)`. -/
public theorem fwdDiffList_polySum_eq_zero {R G H : Type*} [Semiring R] [AddCommMonoid G]
    [AddCommGroup H] [Module R G] [Module R H] {n : ℕ} (hn : 1 ≤ n)
    (A₀ : H) (A : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ G) H)
    {l : List G} (hl : n ≤ l.length) (x : G) :
    TauCeti.fwdDiffList l (fun y ↦ A₀ + ∑ k ∈ Ico 1 n, A k (fun _ ↦ y)) x = 0 := by
  have hadd := congrFun (TauCeti.fwdDiffList_add l (fun _ ↦ A₀)
    (fun y ↦ ∑ k ∈ Ico 1 n, A k (fun _ ↦ y))) x
  have h0 := congrFun (fwdDiffList_const_of_pos_length (hn.trans hl) A₀) x
  have hsum : TauCeti.fwdDiffList l (fun y ↦ ∑ k ∈ Ico 1 n, A k (fun _ ↦ y)) x = 0 := by
    rw [fwdDiffList_sum]
    refine sum_eq_zero fun k hk ↦ ?_
    rw [← List.ofFn_get l]
    exact (A k).fwdDiffList_ofFn_evalDiag_eq_zero_of_lt
      (by simpa using lt_of_lt_of_le (mem_Ico.mp hk).2 hl) _ x
  rw [hadd, h0, Pi.zero_apply, hsum, zero_add]

/-- Any `n`-th constant-step iterated forward difference (`1 ≤ n`) annihilates every finite
polynomial sum `y ↦ A₀ + ∑ k ∈ Finset.Ico 1 n, A k (fun _ ↦ y)`. -/
public theorem fwdDiff_iter_polySum_eq_zero {R G H : Type*} [Semiring R] [AddCommMonoid G]
    [AddCommGroup H] [Module R G] [Module R H] {n : ℕ} (hn : 1 ≤ n)
    (A₀ : H) (A : (k : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ G) H) (h x : G) :
    (fwdDiff h)^[n] (fun y ↦ A₀ + ∑ k ∈ Ico 1 n, A k (fun _ ↦ y)) x = 0 := by
  rw [← TauCeti.fwdDiffList_replicate]; exact fwdDiffList_polySum_eq_zero hn A₀ A (by simp) x

end PolynomialAnnihilation

section GlobalCharacterization

open Finset

private lemma fwdDiff_iter_zero_fun {M W : Type*} [AddCommMonoid M] [AddCommGroup W]
    (h : M) (n : ℕ) : (fwdDiff h)^[n] (0 : M → W) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; ext y; simp [fwdDiff]

private lemma fwdDiff_iter_zero_step {M W : Type*} [AddCommMonoid M] [AddCommGroup W]
    {n : ℕ} (hn : 1 ≤ n) (φ : M → W) (x : M) : (fwdDiff (0 : M))^[n] φ x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply', show fwdDiff (0 : M) ((fwdDiff (0 : M))^[m] φ) = 0 from by
    ext y; simp [fwdDiff], Pi.zero_apply]

private lemma fwdDiff_iter_sub_fun {M W : Type*} [AddCommMonoid M] [AddCommGroup W]
    (h : M) (n : ℕ) (f g : M → W) :
    (fwdDiff h)^[n] (f - g) = (fwdDiff h)^[n] f - (fwdDiff h)^[n] g := by
  have heq : f - g = f + (-1 : ℤ) • g := by ext y; simp [sub_eq_add_neg]
  rw [heq, fwdDiff_iter_add, fwdDiff_iter_const_smul]; ext y; simp [sub_eq_add_neg]

private lemma fwdDiff_iter_smul_const {R M W : Type*} [Ring R] [AddCommMonoid M]
    [AddCommGroup W] [Module R W] (r : M) (φ : M → R) (w : W) (n : ℕ) :
    (fwdDiff r)^[n] (fun t ↦ φ t • w) = fun t ↦ ((fwdDiff r)^[n] φ t) • w := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    have h1 : fwdDiff r (fun t ↦ φ t • w) = fun t ↦ (fwdDiff r φ t) • w := by
      ext t; simp [fwdDiff, sub_smul]
    rw [Function.iterate_succ_apply, h1, ih, Function.iterate_succ_apply]

private lemma fwdDiff_iter_comp_neg {M W : Type*} [AddCommGroup M] [AddCommGroup W]
    (r : M) (φ : M → W) (n : ℕ) (t : M) :
    (fwdDiff r)^[n] (fun u ↦ φ (-u)) t = (-1 : ℤ) ^ n • (fwdDiff r)^[n] φ (-t - n • r) := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, smul_sum, ← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Nat.sub_sub_self hkn, Nat.choose_symm hkn, smul_smul]
  have hsign : (-1 : ℤ) ^ k = (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - k) := by
    rw [← pow_add, show n + (n - k) = 2 * (n - k) + k by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul]
  have hsmul : (n - k) • r + k • r = n • r := by rw [← add_smul, Nat.sub_add_cancel hkn]
  have harg : -(t + (n - k) • r) = -t - n • r + k • r := by rw [← hsmul]; abel
  rw [hsign, harg, mul_assoc]

private lemma fwdDiff_iter_neg_step {M W : Type*} [AddCommGroup M] [AddCommGroup W]
    (a : M) (φ : M → W) (n : ℕ) (z : M) :
    (fwdDiff (-a))^[n] φ z = (-1 : ℤ) ^ n • (fwdDiff a)^[n] φ (z - n • a) := by
  have hcomp : (fwdDiff (-a))^[n] φ z = (fwdDiff a)^[n] (fun u ↦ φ (-u)) (-z) := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    exact sum_congr rfl fun k _ ↦ by congr 2; rw [smul_neg]; abel
  rw [hcomp, fwdDiff_iter_comp_neg, neg_neg]

private lemma fwdDiff_iter_line_eq_zero {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] {n : ℕ} {g : V → W} (hg : ∀ x u : V, (fwdDiff u)^[n] g x = 0)
    (x u : V) (δ s : ℚ) : (fwdDiff δ)^[n] (fun t : ℚ ↦ g (x + t • u)) s = 0 := by
  have harg : ∀ j : ℕ, x + (s + j • δ) • u = (x + s • u) + j • (δ • u) := fun j ↦ by
    rw [nsmul_eq_mul, add_smul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, add_assoc]
  rw [fwdDiff_iter_eq_sum_shift]; simp_rw [harg]
  rw [← fwdDiff_iter_eq_sum_shift (δ • u) g n (x + s • u), hg]

private lemma fwdDiff_iter_poly_eval_eq_zero {n : ℕ} (P : Polynomial ℚ) (hP : P.natDegree < n)
    (r y : ℚ) : (fwdDiff r)^[n] (fun t ↦ P.eval t) y = 0 := by
  let Q : Polynomial ℚ := P.comp (Polynomial.C y + Polynomial.C r * Polynomial.X)
  have hlin : (Polynomial.C y + Polynomial.C r * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  have hQdeg : Q.natDegree < n :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hlin)).trans_lt (by simpa using hP)
  have hstep : ∀ k : ℕ, P.eval (y + k • r) = Q.eval (0 + k • (1 : ℚ)) := fun k ↦ by
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, nsmul_eq_mul, zero_add, mul_one]; congr 1; ring
  rw [fwdDiff_iter_eq_sum_shift]; simp_rw [hstep]
  rw [← fwdDiff_iter_eq_sum_shift (1 : ℚ) Q.eval n 0,
    Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQdeg, Pi.zero_apply]

private lemma fwdDiff_iter_lagrange_eq_zero {W : Type*} [AddCommGroup W] [Module ℚ W]
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℚ} (hx : Function.Injective x) (w : Fin n → W)
    (r y : ℚ) :
    (fwdDiff r)^[n] (fun t ↦ ∑ i : Fin n, (Lagrange.basis univ x i).eval t • w i) y = 0 := by
  have hsum : (fun t ↦ ∑ i : Fin n, (Lagrange.basis univ x i).eval t • w i) =
      ∑ i : Fin n, fun t ↦ (Lagrange.basis univ x i).eval t • w i := by ext t; simp
  rw [hsum, fwdDiff_iter_finsetSum, Finset.sum_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [fwdDiff_iter_smul_const]; dsimp only
  have hdeg : (Lagrange.basis univ x i).natDegree < n := by
    rw [Lagrange.natDegree_basis hx.injOn (mem_univ i), card_univ, Fintype.card_fin]; omega
  rw [fwdDiff_iter_poly_eval_eq_zero _ hdeg r y, zero_smul]

private lemma X_pow_eq_lagrange_interpolate {n : ℕ} (x : Fin n → ℚ) (hx : Function.Injective x)
    (d : Fin n) : (Polynomial.X : Polynomial ℚ) ^ (d : ℕ) =
      Lagrange.interpolate univ x fun i ↦ ((Polynomial.X : Polynomial ℚ) ^ (d : ℕ)).eval (x i) :=
  Lagrange.eq_interpolate hx.injOn (by
    rw [Polynomial.degree_X_pow, card_univ, Fintype.card_fin]; exact_mod_cast d.isLt)

private lemma poly_eq_lagrange_of_eval_eq {W : Type*} [AddCommGroup W] [Module ℚ W]
    {n : ℕ} (x : Fin n → ℚ) (hx : Function.Injective x) (c : Fin n → W) (t : ℚ) :
    (∑ d : Fin n, t ^ (d : ℕ) • c d) =
      ∑ i : Fin n, (Lagrange.basis univ x i).eval t • (∑ d : Fin n, (x i) ^ (d : ℕ) • c d) := by
  have hpow : ∀ d : Fin n,
      t ^ (d : ℕ) = ∑ i : Fin n, (x i) ^ (d : ℕ) * (Lagrange.basis univ x i).eval t := fun d ↦ by
    calc t ^ (d : ℕ) = ((Polynomial.X : Polynomial ℚ) ^ (d : ℕ)).eval t := by simp
      _ = (Lagrange.interpolate univ x
            fun i ↦ ((Polynomial.X : Polynomial ℚ) ^ (d : ℕ)).eval (x i)).eval t := by
          rw [← X_pow_eq_lagrange_interpolate x hx d]
      _ = ∑ i : Fin n, (x i) ^ (d : ℕ) * (Lagrange.basis univ x i).eval t := by
          simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp_rw [smul_sum, smul_smul]; rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← sum_smul]; congr 1; rw [hpow d]; exact sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma coeff_eq_sum_lagrange_weight {W : Type*} [AddCommGroup W] [Module ℚ W]
    {n : ℕ} (x : Fin n → ℚ) (hx : Function.Injective x) (c : Fin n → W) (d₀ : Fin n) :
    c d₀ = ∑ i : Fin n, (Lagrange.basis univ x i).coeff (d₀ : ℕ) •
      (∑ d : Fin n, (x i) ^ (d : ℕ) • c d) := by
  have hcoeff : ∀ d : Fin n, (if d = d₀ then (1 : ℚ) else 0) =
      ∑ i : Fin n, (Lagrange.basis univ x i).coeff (d₀ : ℕ) * (x i) ^ (d : ℕ) := fun d ↦ by
    calc (if d = d₀ then (1 : ℚ) else 0)
        = ((Polynomial.X : Polynomial ℚ) ^ (d : ℕ)).coeff (d₀ : ℕ) := by
          simp [Polynomial.coeff_X_pow, Fin.ext_iff, eq_comm]
      _ = (Lagrange.interpolate univ x
            fun i ↦ ((Polynomial.X : Polynomial ℚ) ^ (d : ℕ)).eval (x i)).coeff (d₀ : ℕ) := by
          rw [← X_pow_eq_lagrange_interpolate x hx d]
      _ = ∑ i : Fin n, (Lagrange.basis univ x i).coeff (d₀ : ℕ) * (x i) ^ (d : ℕ) := by
          simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
            Polynomial.eval_pow, Polynomial.eval_X]
          exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [smul_sum, smul_smul]; rw [sum_comm]
  have hrew : (∑ d : Fin n, ∑ i : Fin n,
        ((Lagrange.basis univ x i).coeff (d₀ : ℕ) * x i ^ (d : ℕ)) • c d) =
      ∑ d : Fin n, (if d = d₀ then (1 : ℚ) else 0) • c d :=
    sum_congr rfl fun d _ ↦ by rw [← sum_smul, hcoeff d]
  rw [hrew, sum_eq_single d₀]
  · simp
  · intro d _ hne; simp [hne]
  · intro hm; exact absurd (mem_univ d₀) hm

private lemma lagrange_sum_eq_poly_coeffs {W : Type*} [AddCommGroup W] [Module ℚ W]
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℚ) (hx : Function.Injective x) (w : Fin n → W) :
    ∃ c : Fin n → W, ∀ t : ℚ,
      (∑ i : Fin n, (Lagrange.basis univ x i).eval t • w i) = ∑ d : Fin n, t ^ (d : ℕ) • c d := by
  refine ⟨fun d ↦ ∑ i : Fin n, (Lagrange.basis univ x i).coeff (d : ℕ) • w i, fun t ↦ ?_⟩
  have hdeg : ∀ i : Fin n, (Lagrange.basis univ x i).natDegree < n := fun i ↦ by
    rw [Lagrange.natDegree_basis hx.injOn (mem_univ i), card_univ, Fintype.card_fin]; omega
  have heval : ∀ i : Fin n, (Lagrange.basis univ x i).eval t =
      ∑ d : Fin n, (Lagrange.basis univ x i).coeff (d : ℕ) * t ^ (d : ℕ) := fun i ↦ by
    rw [Polynomial.eval_eq_sum_range' (hdeg i),
      ← Fin.sum_univ_eq_sum_range (fun d ↦ (Lagrange.basis univ x i).coeff d * t ^ d)]
  simp_rw [heval, sum_smul, mul_smul]; rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_; rw [smul_sum]; exact sum_congr rfl fun i _ ↦ smul_comm _ _ _

private lemma fwdDiff_iter_zero_prop_forward {W : Type*} [AddCommGroup W]
    {n : ℕ} (r : ℚ) {ψ : ℚ → W} (y : ℚ) (m : ℕ)
    (hinit : ∀ j : ℕ, j < n → ψ (y + (j : ℚ) * r) = 0)
    (hstep : ∀ k : ℕ, k + n ≤ m → (fwdDiff r)^[n] ψ (y + (k : ℚ) * r) = 0) :
    ∀ k : ℕ, k ≤ m → ψ (y + (k : ℚ) * r) = 0 := by
  intro k hk; induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hkn : k < n
    · exact hinit k hkn
    · obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hkn)
      have hfd := hstep k₀ (by omega); rw [fwdDiff_iter_eq_sum_shift, sum_range_succ] at hfd
      have hvan : ∑ j ∈ Finset.range n,
          ((-1 : ℤ) ^ (n - j) * ↑(n.choose j)) • ψ (y + (k₀ : ℚ) * r + j • r) = 0 :=
        sum_eq_zero fun j hj ↦ by
          have hlt : j < n := mem_range.mp hj
          have harg : y + (k₀ : ℚ) * r + j • r = y + ((j + k₀ : ℕ) : ℚ) * r := by
            rw [nsmul_eq_mul]; push_cast; ring
          rw [harg, ih (j + k₀) (by omega) (by omega), smul_zero]
      rw [hvan, zero_add, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
        one_zsmul, nsmul_eq_mul] at hfd
      rwa [show y + ((n + k₀ : ℕ) : ℚ) * r = y + (k₀ : ℚ) * r + (n : ℚ) * r by push_cast; ring]

private lemma fwdDiff_iter_zero_prop_backward {W : Type*} [AddCommGroup W]
    {n' : ℕ} (r : ℚ) {ψ : ℚ → W} (m : ℕ)
    (hinit : ∀ j : ℕ, j < n' + 1 → ψ ((j : ℚ) * r) = 0)
    (hstep : ∀ i : ℕ, i < m → (fwdDiff r)^[n' + 1] ψ (-((i + 1 : ℕ) : ℚ) * r) = 0) :
    ∀ i : ℕ, i ≤ m → ψ (-(i : ℚ) * r) = 0 := by
  intro i hi; let y₀ : ℚ := -(n' : ℚ) * r
  have hfwd := fwdDiff_iter_zero_prop_forward (n := n' + 1) r (ψ := fun u ↦ ψ (-u)) y₀ (m + n')
    (fun j hj ↦ by
      have harg : -(y₀ + (j : ℚ) * r) = ((n' - j : ℕ) : ℚ) * r := by
        dsimp only [y₀]; rw [Nat.cast_sub (by omega)]; ring
      have hj' : n' - j < n' + 1 := by omega
      rw [harg]; exact hinit (n' - j) hj')
    (fun k hk ↦ by
      have harg : -(y₀ + (k : ℚ) * r) - (n' + 1) • r = -((k + 1 : ℕ) : ℚ) * r := by
        dsimp only [y₀]; rw [nsmul_eq_mul]; push_cast; ring
      rw [fwdDiff_iter_comp_neg, harg, hstep k (by omega), smul_zero]) (i + n') (by omega)
  have harg : -(y₀ + ((i + n' : ℕ) : ℚ) * r) = -(i : ℚ) * r := by dsimp only [y₀]; push_cast; ring
  rwa [← harg]

private lemma exists_nat_mul_div_lt (n : ℕ) {q ε : ℚ} (hε : 0 < ε) :
    ∃ m : ℕ, n ≤ m ∧ 0 < m ∧ (n : ℚ) * q / (m : ℚ) < ε := by
  let m : ℕ := max n (Nat.ceil ((n : ℚ) * q / ε) + 1)
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  have hceil : (n : ℚ) * q / ε < (m : ℚ) := (Nat.le_ceil _).trans_lt (by
    have h1 : (Nat.ceil ((n : ℚ) * q / ε) : ℚ) <
        ((Nat.ceil ((n : ℚ) * q / ε) + 1 : ℕ) : ℚ) := by push_cast; linarith
    exact h1.trans_le (by exact_mod_cast le_max_right n _))
  exact ⟨m, le_max_left _ _, hm_pos,
    (div_lt_iff₀ hmQ).mpr (by rw [mul_comm ε]; exact (div_lt_iff₀ hε).mp hceil)⟩

private lemma rat_poly_coeffs_unique_Ico {W : Type*} [AddCommGroup W] [Module ℚ W]
    {n : ℕ} {a b : ℚ} (hab : a < b) {c₁ c₂ : Fin n → W}
    (heq : ∀ q : ℚ, a ≤ q → q < b →
      ∑ d : Fin n, q ^ (d : ℕ) • c₁ d = ∑ d : Fin n, q ^ (d : ℕ) • c₂ d) : c₁ = c₂ := by
  obtain ⟨N, -, hN_nz, hnN⟩ := exists_nat_mul_div_lt n (q := (1 : ℚ)) (sub_pos.mpr hab)
  simp only [mul_one] at hnN; have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN_nz
  let nodes : Fin n → ℚ := fun i ↦ a + (i : ℚ) / (N : ℚ)
  have hnodes_inj : Function.Injective nodes := fun i j hij ↦ by
    have hij' : (i : ℚ) / (N : ℚ) = (j : ℚ) / (N : ℚ) := add_left_cancel hij
    rw [div_eq_mul_inv, div_eq_mul_inv] at hij'
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (inv_ne_zero hN_pos.ne') hij'))
  ext d₀; apply sub_eq_zero.mp
  rw [coeff_eq_sum_lagrange_weight nodes hnodes_inj (fun d ↦ c₁ d - c₂ d) d₀]
  refine sum_eq_zero fun i _ ↦ ?_
  have hlt : (i : ℚ) / (N : ℚ) < b - a :=
    (div_lt_div_of_pos_right (by exact_mod_cast i.isLt) hN_pos).trans hnN
  have hi := heq (nodes i) (le_add_of_nonneg_right (by positivity))
    (by dsimp only [nodes]; linarith)
  have hdiff : ∑ d : Fin n, nodes i ^ (d : ℕ) • (c₁ d - c₂ d) = 0 := by
    simp_rw [smul_sub, sum_sub_distrib, hi, sub_self]
  rw [hdiff, smul_zero]

private lemma rat_ball_eq_lagrange {W : Type*} [AddCommGroup W] [Module ℚ W]
    {n' N₀ : ℕ} {ε : ℚ} (hN₀_nz : 0 < N₀) (hnN₀ : ((n' + 1 : ℕ) : ℚ) / (N₀ : ℚ) < ε)
    {φ : ℚ → W}
    (hφ : ∀ r : ℚ, 0 < r → ∀ q : ℚ, |q| < ε → |q + ((n' + 1 : ℕ) : ℚ) * r| < ε →
      (fwdDiff r)^[n' + 1] φ q = 0) :
    ∀ t : ℚ, |t| < ε →
      φ t - ∑ i : Fin (n' + 1),
        (Lagrange.basis univ (fun j : Fin (n' + 1) ↦ (j : ℚ) / (N₀ : ℚ)) i).eval t •
          φ ((i : ℚ) / (N₀ : ℚ)) = 0 := by
  intro t ht
  have hN₀_pos : (0 : ℚ) < (N₀ : ℚ) := Nat.cast_pos.mpr hN₀_nz
  let nodes : Fin (n' + 1) → ℚ := fun i ↦ (i : ℚ) / (N₀ : ℚ)
  have hnodes_inj : Function.Injective nodes := fun i j hij ↦ by
    dsimp only [nodes] at hij; rw [div_eq_mul_inv, div_eq_mul_inv] at hij
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (inv_ne_zero hN₀_pos.ne') hij))
  have hnodes_lt : ∀ i : Fin (n' + 1), nodes i < ε := fun i ↦
    (div_lt_div_of_pos_right (by exact_mod_cast i.isLt) hN₀_pos).trans hnN₀
  let P : ℚ → W := fun u ↦ ∑ i, (Lagrange.basis univ nodes i).eval u • φ (nodes i)
  let M : ℕ := N₀ * t.den
  have hM_pos : (0 : ℚ) < (M : ℚ) := by have : 0 < t.den := t.pos; positivity
  let r : ℚ := 1 / (M : ℚ); have hr_pos : 0 < r := by positivity
  let grid : Fin (n' + 1) → ℚ := fun j ↦ (j : ℚ) * r
  have hgrid_inj : Function.Injective grid := fun j₁ j₂ hij ↦
    Fin.ext (Nat.cast_injective (mul_right_cancel₀ hr_pos.ne' hij))
  let Q : ℚ → W := fun u ↦ ∑ j, (Lagrange.basis univ grid j).eval u • φ (grid j)
  have hQ_init : ∀ j < n' + 1, φ ((j : ℚ) * r) - Q ((j : ℚ) * r) = 0 := fun j hj ↦ by
    simp only [sub_eq_zero]; let j' : Fin (n' + 1) := ⟨j, hj⟩; change φ (grid j') = Q (grid j')
    dsimp only [Q]; rw [sum_eq_single j']
    · rw [Lagrange.eval_basis_self hgrid_inj.injOn (mem_univ j'), one_smul]
    · intro l _ hl; rw [Lagrange.eval_basis_of_ne hl (mem_univ j'), zero_smul]
    · intro hm; exact absurd (mem_univ j') hm
  have hQ_step : ∀ q : ℚ, |q| < ε → |q + ((n' + 1 : ℕ) : ℚ) * r| < ε →
      (fwdDiff r)^[n' + 1] (φ - Q) q = 0 := fun q hq1 hq2 ↦ by
    rw [fwdDiff_iter_sub_fun, Pi.sub_apply, sub_eq_zero, hφ r hr_pos q hq1 hq2,
      fwdDiff_iter_lagrange_eq_zero (Nat.succ_pos n') hgrid_inj]
  have hQ_fwd : ∀ k : ℕ, (k : ℚ) * r < ε → φ ((k : ℚ) * r) - Q ((k : ℚ) * r) = 0 := fun k hk ↦ by
    simpa only [zero_add] using fwdDiff_iter_zero_prop_forward r (ψ := fun u ↦ φ u - Q u) 0 k
      (fun j hj ↦ by simpa using hQ_init j hj) (fun i hi ↦ by
        rw [zero_add]
        exact hQ_step ((i : ℚ) * r) (by
          rw [abs_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i ≤ k))
            hr_pos.le).trans_lt hk) (by
          rw [abs_of_nonneg (by positivity)]
          calc (i : ℚ) * r + ((n' + 1 : ℕ) : ℚ) * r = ((i + (n' + 1) : ℕ) : ℚ) * r := by
                push_cast; ring
            _ ≤ (k : ℚ) * r := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hr_pos.le
            _ < ε := hk)) k le_rfl
  have hQ_bwd : ∀ k : ℕ, (k : ℚ) * r < ε → φ (-(k : ℚ) * r) - Q (-(k : ℚ) * r) = 0 :=
    fun k hk ↦ by
      simpa [neg_mul] using fwdDiff_iter_zero_prop_backward r (ψ := fun u ↦ φ u - Q u) k hQ_init
        (fun i hi ↦ hQ_step _ (by
          rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hr_pos.le).trans_lt hk) (by
          rw [abs_lt]; constructor
          · have := (mul_le_mul_of_nonneg_right (by exact_mod_cast hi :
              ((i + 1 : ℕ) : ℚ) ≤ k) hr_pos.le).trans_lt hk
            linarith [mul_nonneg (by positivity : (0 : ℚ) ≤ (n' + 1 : ℕ)) hr_pos.le]
          · have : -((i + 1 : ℕ) : ℚ) * r ≤ 0 := by nlinarith [hr_pos]
            have hM_ge : (N₀ : ℚ) ≤ (M : ℚ) := by
              calc (N₀ : ℚ) = (N₀ : ℚ) * 1 := (mul_one _).symm
                _ ≤ (N₀ : ℚ) * (t.den : ℚ) :=
                    mul_le_mul_of_nonneg_left (by exact_mod_cast t.pos) hN₀_pos.le
                _ = (M : ℚ) := by push_cast [M]; rfl
            have hnr' : ((n' + 1 : ℕ) : ℚ) * r < ε := by
              calc ((n' + 1 : ℕ) : ℚ) * r = ((n' + 1 : ℕ) : ℚ) / (M : ℚ) := by
                    simp [r, div_eq_mul_inv]
                _ ≤ ((n' + 1 : ℕ) : ℚ) / (N₀ : ℚ) :=
                    div_le_div_of_nonneg_left (by positivity) hN₀_pos hM_ge
                _ < ε := hnN₀
            linarith)) k le_rfl
  obtain ⟨cQ, hQ_poly⟩ :=
    lagrange_sum_eq_poly_coeffs (Nat.succ_pos n') grid hgrid_inj (fun j ↦ φ (grid j))
  have hPQ : ∀ u : ℚ, Q u = P u := fun u ↦ by
    change (∑ j, (Lagrange.basis univ grid j).eval u • φ (grid j)) = _
    rw [hQ_poly u, poly_eq_lagrange_of_eval_eq nodes hnodes_inj cQ u]
    refine sum_congr rfl fun i _ ↦ ?_; congr 1; rw [← hQ_poly (nodes i)]
    have hni : nodes i = ((i * t.den : ℕ) : ℚ) * r := by
      simp only [nodes, r, M]; push_cast; field_simp
    exact (sub_eq_zero.mp (by rw [hni]; exact hQ_fwd (i * t.den) (hni ▸ hnodes_lt i))).symm
  have ht_eq : t = ((t.num * (N₀ : ℤ)) : ℚ) * r := by
    have ht_nd : t = (t.num : ℚ) / (t.den : ℚ) := (Rat.num_div_den t).symm
    conv_lhs => rw [ht_nd]
    simp only [r, M]; push_cast
    have hden0 : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
    field_simp [hN₀_pos.ne', hden0]
  change φ t - P t = 0; rw [ht_eq, ← hPQ]
  rcases le_or_gt 0 t.num with hnum | hnum
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hnum
    have hlt : ((a * N₀ : ℕ) : ℚ) * r < ε := by
      have : ((a * N₀ : ℕ) : ℚ) * r = t := by rw [ht_eq, ha]; push_cast; ring
      rw [this]; exact (abs_lt.mp ht).2
    simpa [ha] using hQ_fwd (a * N₀) hlt
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hnum.le)
    have ha' : t.num = -(a : ℤ) := by omega
    have hlt : ((a * N₀ : ℕ) : ℚ) * r < ε := by
      have : -((a * N₀ : ℕ) : ℚ) * r = t := by rw [ht_eq, ha']; push_cast; ring
      linarith [(abs_lt.mp ht).1]
    simpa [ha', neg_mul] using hQ_bwd (a * N₀) hlt

private lemma rat_interval_poly_coeffs {W : Type*} [AddCommGroup W] [Module ℚ W]
    {n : ℕ} (hn : 1 ≤ n) {S : Set ℚ} {ε : ℚ} (hε : 0 < ε)
    (hS_ball : ∀ t : ℚ, |t| < ε → t ∈ S)
    (hS_ord : ∀ ⦃u v w : ℚ⦄, u ∈ S → v ∈ S → u ≤ w → w ≤ v → w ∈ S)
    {φ : ℚ → W}
    (hφ : ∀ r : ℚ, 0 < r → ∀ q ∈ S, q + (n : ℚ) * r ∈ S → (fwdDiff r)^[n] φ q = 0) :
    ∃ c : Fin n → W, ∀ q ∈ S, φ q = ∑ d : Fin n, q ^ (d : ℕ) • c d := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨N₀, -, hN₀_nz, hnN₀⟩ := exists_nat_mul_div_lt (n' + 1) (q := (1 : ℚ)) hε
  simp only [mul_one] at hnN₀; have hN₀_pos : (0 : ℚ) < (N₀ : ℚ) := Nat.cast_pos.mpr hN₀_nz
  let nodes : Fin (n' + 1) → ℚ := fun i ↦ (i : ℚ) / (N₀ : ℚ)
  have hnodes_inj : Function.Injective nodes := fun i j hij ↦ by
    dsimp only [nodes] at hij; rw [div_eq_mul_inv, div_eq_mul_inv] at hij
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (inv_ne_zero hN₀_pos.ne') hij))
  let P : ℚ → W := fun t ↦ ∑ i, (Lagrange.basis univ nodes i).eval t • φ (nodes i)
  obtain ⟨c, hP_poly⟩ := lagrange_sum_eq_poly_coeffs hn nodes hnodes_inj (fun i ↦ φ (nodes i))
  have hball : ∀ t : ℚ, |t| < ε → φ t - P t = 0 :=
    rat_ball_eq_lagrange hN₀_nz hnN₀ (fun r hr q hq1 hq2 ↦ hφ r hr q (hS_ball q hq1)
      (hS_ball _ hq2))
  refine ⟨c, fun q hq ↦ ?_⟩; rw [← hP_poly q]; apply sub_eq_zero.mp
  by_cases hq_ball : |q| < ε
  · exact hball q hq_ball
  · have h0_mem : (0 : ℚ) ∈ S := hS_ball 0 (by simpa using hε)
    rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
    · obtain ⟨m, _, hm_nz, hnr_raw⟩ := exists_nat_mul_div_lt (n' + 1) (q := -q) hε
      have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_nz
      let r : ℚ := (-q) / (m : ℚ); have hr_pos : 0 < r := div_pos (neg_pos.mpr hq_neg) hm_pos
      have hnr : ((n' + 1 : ℕ) : ℚ) * r < ε := by simpa [r, div_eq_mul_inv, mul_assoc] using hnr_raw
      have hright_mem : (n' : ℚ) * r ∈ S := hS_ball _ (by
        have hlt : (n' : ℚ) * r < ε := by push_cast at hnr; nlinarith [hr_pos]
        rw [abs_of_nonneg (by positivity)]; exact hlt)
      have hq_mr : -(m : ℚ) * r = q := by
        dsimp only [r]; rw [neg_mul, mul_div_cancel₀ (-q) hm_pos.ne', neg_neg]
      have hres := fwdDiff_iter_zero_prop_backward r (ψ := fun u ↦ φ u - P u) m
        (fun j hj ↦ hball _ (by
          rw [abs_of_nonneg (by positivity)]
          exact (mul_lt_mul_of_pos_right (by exact_mod_cast hj :
            (j : ℚ) < ((n' + 1 : ℕ) : ℚ)) hr_pos).trans hnr))
        (fun i hi ↦ by
          rw [show (fun u ↦ φ u - P u) = φ - P from rfl, fwdDiff_iter_sub_fun, Pi.sub_apply,
            sub_eq_zero]
          have h1 : -((i + 1 : ℕ) : ℚ) * r ∈ S := hS_ord hq h0_mem (by
            have : ((i + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hi
            calc q = -(m : ℚ) * r := hq_mr.symm
              _ ≤ -((i + 1 : ℕ) : ℚ) * r := by nlinarith [hr_pos]) (by nlinarith [hr_pos])
          have h2 : -((i + 1 : ℕ) : ℚ) * r + ((n' + 1 : ℕ) : ℚ) * r ∈ S :=
            hS_ord hq hright_mem (by
              have : ((i + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hi
              calc q = -(m : ℚ) * r := hq_mr.symm
                _ ≤ -((i + 1 : ℕ) : ℚ) * r := by nlinarith [hr_pos]
                _ ≤ -((i + 1 : ℕ) : ℚ) * r + ((n' + 1 : ℕ) : ℚ) * r := by nlinarith [hr_pos])
              (by
                have h1i : (1 : ℚ) ≤ ((i + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos i
                push_cast; nlinarith [hr_pos])
          rw [hφ r hr_pos _ h1 h2, fwdDiff_iter_lagrange_eq_zero hn hnodes_inj]) m le_rfl
      rwa [hq_mr] at hres
    · exact hball 0 (by simpa using hε)
    · obtain ⟨m, _, hm_nz, hnr_raw⟩ := exists_nat_mul_div_lt (n' + 1) (q := q) hε
      have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_nz
      let r : ℚ := q / (m : ℚ); have hr_pos : 0 < r := div_pos hq_pos hm_pos
      have hnr : ((n' + 1 : ℕ) : ℚ) * r < ε := by simpa [r, div_eq_mul_inv, mul_assoc] using hnr_raw
      have hres := fwdDiff_iter_zero_prop_forward r (ψ := fun u ↦ φ u - P u) 0 m
        (fun j hj ↦ by
          rw [zero_add]; exact hball _ (by
            rw [abs_of_nonneg (by positivity)]
            exact (mul_lt_mul_of_pos_right (by exact_mod_cast hj :
              (j : ℚ) < ((n' + 1 : ℕ) : ℚ)) hr_pos).trans hnr))
        (fun k hk ↦ by
          rw [zero_add, show (fun u ↦ φ u - P u) = φ - P from rfl, fwdDiff_iter_sub_fun,
            Pi.sub_apply, sub_eq_zero]
          have h1 : (k : ℚ) * r ∈ S := hS_ord h0_mem hq (by positivity) (by
            calc (k : ℚ) * r ≤ (m : ℚ) * r :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ m)) hr_pos.le
              _ = q := by dsimp only [r]; exact mul_div_cancel₀ q hm_pos.ne')
          have h2 : (k : ℚ) * r + ((n' + 1 : ℕ) : ℚ) * r ∈ S := hS_ord h0_mem hq (by positivity) (by
            calc (k : ℚ) * r + ((n' + 1 : ℕ) : ℚ) * r = ((k + (n' + 1) : ℕ) : ℚ) * r := by
                  push_cast; ring
              _ ≤ (m : ℚ) * r := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hr_pos.le
              _ = q := by dsimp only [r]; exact mul_div_cancel₀ q hm_pos.ne')
          rw [hφ r hr_pos _ h1 h2, fwdDiff_iter_lagrange_eq_zero hn hnodes_inj]) m le_rfl
      rw [zero_add, show (m : ℚ) * r = q from mul_div_cancel₀ q hm_pos.ne'] at hres; exact hres

private lemma rat_univ_lagrange {W : Type*} [AddCommGroup W] [Module ℚ W]
    {n : ℕ} (hn : 1 ≤ n) {φ : ℚ → W} (hφ : ∀ r q : ℚ, (fwdDiff r)^[n] φ q = 0) :
    ∃ c : Fin n → W, ∀ q : ℚ, φ q = ∑ d : Fin n, q ^ (d : ℕ) • c d := by
  obtain ⟨c, hc⟩ := rat_interval_poly_coeffs hn zero_lt_one (fun _ _ ↦ Set.mem_univ _)
    (fun _ _ _ _ _ _ _ ↦ Set.mem_univ _) (fun r _ q _ _ ↦ hφ r q)
  exact ⟨c, fun q ↦ hc q (Set.mem_univ q)⟩

private lemma two_var_poly_deg_lt_vanish {W : Type*} [AddCommGroup W] [Module ℚ W]
    {k : ℕ} (c : Fin k → Fin k → W)
    (hvan : ∀ r : ℚ, (fwdDiff (1 : ℚ))^[k]
      (fun t : ℚ ↦ ∑ i : Fin k, ∑ j : Fin k, ((r * t) ^ (i : ℕ) * t ^ (j : ℕ)) • c i j) = 0) :
    ∀ i j : Fin k, k ≤ (i : ℕ) + (j : ℕ) → c i j = 0 := by
  let nodes : Fin k → ℚ := fun i ↦ (i : ℚ)
  have hnodes_inj : Function.Injective nodes := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  suffices h : ∀ d : ℕ, d ≤ 2 * k → ∀ i j : Fin k,
      k ≤ (i : ℕ) + (j : ℕ) → 2 * k - d ≤ (i : ℕ) + (j : ℕ) → c i j = 0 from
    fun i j hij ↦ h (2 * k) le_rfl i j hij (by omega)
  intro d; induction d with
  | zero => intro _ i j _ hge; omega
  | succ d ih =>
    intro hd i₀ j₀ hij hge
    by_cases hprev : 2 * k - d ≤ (i₀ : ℕ) + (j₀ : ℕ)
    · exact ih (Nat.le_of_succ_le hd) i₀ j₀ hij hprev
    · let M : ℕ := (i₀ : ℕ) + (j₀ : ℕ)
      have hM_eq : M = 2 * k - (d + 1) := by dsimp only [M]; omega
      have hvan_r : ∀ r : ℚ, ∑ i : Fin k, r ^ (i : ℕ) •
          (∑ j : Fin k, if (i : ℕ) + (j : ℕ) = M then c i j else 0) = 0 := by
        intro r
        have h1d : (fwdDiff (1 : ℚ))^[M] (fun t : ℚ ↦
            ∑ i : Fin k, ∑ j : Fin k, ((r * t) ^ (i : ℕ) * t ^ (j : ℕ)) • c i j) 0 = 0 := by
          have hMk : M = (M - k) + k := (Nat.sub_add_cancel hij).symm
          rw [hMk, Function.iterate_add_apply, hvan r, fwdDiff_iter_zero_fun, Pi.zero_apply]
        have hpoly_eq : (fun t : ℚ ↦
            ∑ i : Fin k, ∑ j : Fin k, ((r * t) ^ (i : ℕ) * t ^ (j : ℕ)) • c i j) =
            ∑ i : Fin k, ∑ j : Fin k,
              fun t : ℚ ↦ t ^ ((i : ℕ) + (j : ℕ)) • (r ^ (i : ℕ) • c i j) := by
          ext t; simp only [Finset.sum_apply]
          refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, pow_add, smul_smul]; congr 1; ring
        rw [hpoly_eq, fwdDiff_iter_finsetSum, Finset.sum_apply] at h1d
        have hterm : ∑ i : Fin k, (fwdDiff (1 : ℚ))^[M] (∑ j : Fin k,
            fun t : ℚ ↦ t ^ ((i : ℕ) + (j : ℕ)) • (r ^ (i : ℕ) • c i j)) 0 =
            (M.factorial : ℚ) • ∑ i : Fin k, r ^ (i : ℕ) •
              (∑ j : Fin k, if (i : ℕ) + (j : ℕ) = M then c i j else 0) := by
          rw [smul_sum]; refine sum_congr rfl fun i _ ↦ ?_
          rw [fwdDiff_iter_finsetSum, Finset.sum_apply, smul_comm, smul_sum, smul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [fwdDiff_iter_smul_const]; dsimp only
          rcases lt_trichotomy ((i : ℕ) + (j : ℕ)) M with hlt | heq | hgt
          · rw [fwdDiff_iter_pow_eq_zero_of_lt hlt, Pi.zero_apply, zero_smul]
            simp [show (i : ℕ) + (j : ℕ) ≠ M by omega]
          · rw [heq, fwdDiff_iter_eq_factorial, Pi.natCast_apply]
            simp only [↓reduceIte]; exact smul_comm _ _ _
          · have hc0 : c i j = 0 := ih (Nat.le_of_succ_le hd) i j (by omega) (by omega)
            rw [hc0, smul_zero, smul_zero]; simp [show (i : ℕ) + (j : ℕ) ≠ M by omega]
        rw [hterm] at h1d
        have hfac : (M.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        simpa [inv_smul_smul₀ hfac] using congrArg ((M.factorial : ℚ)⁻¹ • ·) h1d
      let w : Fin k → W := fun i ↦ ∑ j : Fin k, if (i : ℕ) + (j : ℕ) = M then c i j else 0
      have hw0 : w i₀ = 0 := by
        rw [coeff_eq_sum_lagrange_weight nodes hnodes_inj w i₀]
        exact sum_eq_zero fun i _ ↦ by
          rw [show ∑ d : Fin k, nodes i ^ (d : ℕ) • w d = ∑ d : Fin k, nodes i ^ (d : ℕ) •
              (∑ j : Fin k, if (d : ℕ) + (j : ℕ) = M then c d j else 0) from rfl,
            hvan_r (nodes i), smul_zero]
      have hsingle : w i₀ = c i₀ j₀ := by
        dsimp only [w]; rw [sum_eq_single j₀]
        · simp [M]
        · intro j _ hj; simp [M, Fin.ext_iff.symm, hj]
        · intro hm; exact absurd (mem_univ j₀) hm
      rwa [← hsingle]

private lemma fwdDiff_fwdDiff_iter_eq_zero_of_fwdDiff_iter_eq_zero {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] :
    ∀ {m : ℕ} {g : V → W}, (∀ x u : V, (fwdDiff u)^[m + 1] g x = 0) →
      ∀ x v h : V, fwdDiff v ((fwdDiff h)^[m] g) x = 0
  | 0, g, hg, x, v, _ => hg x v
  | m + 1, g, hg, x, v, h => by
    let k : ℕ := m + 2; have hk : 1 ≤ k := by omega
    let G : ℚ → ℚ → W := fun s t ↦ g (x + s • v + t • h)
    have hG_t : ∀ s δ t : ℚ, (fwdDiff δ)^[k] (G s) t = 0 := fun s δ t ↦
      fwdDiff_iter_line_eq_zero hg (x + s • v) h δ t
    have hG_s : ∀ t δ s : ℚ, (fwdDiff δ)^[k] (fun s' ↦ G s' t) s = 0 := fun t δ s ↦ by
      have hcomm : (fun s' : ℚ ↦ G s' t) = fun s' ↦ g ((x + t • h) + s' • v) := by
        ext s'; dsimp only [G]; rw [add_right_comm]
      rw [hcomm]; exact fwdDiff_iter_line_eq_zero hg (x + t • h) v δ s
    let nodes : Fin k → ℚ := fun i ↦ (i : ℚ)
    have hnodes_inj : Function.Injective nodes := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
    let a : ℚ → Fin k → W := fun s j ↦
      ∑ i : Fin k, (Lagrange.basis univ nodes i).coeff (j : ℕ) • G s (i : ℚ)
    have ha_eq : ∀ s t : ℚ, G s t = ∑ j : Fin k, t ^ (j : ℕ) • a s j := fun s t ↦ by
      obtain ⟨b, hb⟩ := rat_univ_lagrange hk (hG_t s)
      rw [hb t]; refine sum_congr rfl fun j _ ↦ ?_
      congr 1; rw [coeff_eq_sum_lagrange_weight nodes hnodes_inj b j]
      exact sum_congr rfl fun i _ ↦ by rw [hb (nodes i)]
    have ha_fd : ∀ j : Fin k, ∀ δ s : ℚ, (fwdDiff δ)^[k] (fun s' ↦ a s' j) s = 0 := by
      intro j δ s
      have hfun : (fun s' ↦ a s' j) =
          ∑ i : Fin k, ((Lagrange.basis univ nodes i).coeff (j : ℕ)) • (fun s' ↦ G s' (i : ℚ)) := by
        ext s'; simp [a]
      rw [hfun, fwdDiff_iter_finsetSum, Finset.sum_apply]
      exact sum_eq_zero fun i _ ↦ by
        rw [fwdDiff_iter_const_smul, Pi.smul_apply, hG_s (i : ℚ) δ s, smul_zero]
    choose cj hcj using fun j ↦ rat_univ_lagrange hk (ha_fd j)
    let c : Fin k → Fin k → W := fun i j ↦ cj j i
    have hG_poly : ∀ s t : ℚ, G s t =
        ∑ i : Fin k, ∑ j : Fin k, (s ^ (i : ℕ) * t ^ (j : ℕ)) • c i j := fun s t ↦ by
      rw [ha_eq s t]; simp_rw [hcj, smul_sum, smul_smul, mul_comm (t ^ (_ : ℕ))]; exact sum_comm
    have hc_high : ∀ i j : Fin k, k ≤ (i : ℕ) + (j : ℕ) → c i j = 0 :=
      two_var_poly_deg_lt_vanish c fun r ↦ by
        ext s
        have hrew : (fun t : ℚ ↦
            ∑ i : Fin k, ∑ j : Fin k, ((r * t) ^ (i : ℕ) * t ^ (j : ℕ)) • c i j) =
            fun t ↦ g (x + t • (r • v + h)) := by
          ext t; rw [← hG_poly (r * t) t]; dsimp only [G]; rw [smul_add, mul_smul, smul_comm r t v,
            add_assoc]
        rw [hrew]; exact fwdDiff_iter_line_eq_zero hg x (r • v + h) 1 s
    have hdiff_eq : fwdDiff v ((fwdDiff h)^[m + 1] g) x =
        (fwdDiff (1 : ℚ))^[m + 1] (fun t ↦ G 1 t - G 0 t) 0 := by
      rw [fwdDiff, fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift,
        ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      have harg1 : x + v + j • h = x + (1 : ℚ) • v + (0 + j • (1 : ℚ)) • h := by
        rw [one_smul, zero_add, nsmul_eq_mul, mul_one, ← Nat.cast_smul_eq_nsmul ℚ]
      have harg0 : x + j • h = x + (0 : ℚ) • v + (0 + j • (1 : ℚ)) • h := by
        rw [zero_smul, add_zero, zero_add, nsmul_eq_mul, mul_one, ← Nat.cast_smul_eq_nsmul ℚ]
      simp only [G, harg1, harg0, smul_sub]
    rw [hdiff_eq]
    have hfun : (fun t : ℚ ↦ G 1 t - G 0 t) = ∑ i : Fin k, ∑ j : Fin k,
        fun t : ℚ ↦ (((1 : ℚ) ^ (i : ℕ) - (0 : ℚ) ^ (i : ℕ)) * t ^ (j : ℕ)) • c i j := by
      ext t; rw [hG_poly 1 t, hG_poly 0 t, ← sum_sub_distrib]; simp only [Finset.sum_apply]
      refine sum_congr rfl fun i _ ↦ ?_; rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ by rw [← sub_smul]; congr 1; ring
    rw [hfun, fwdDiff_iter_finsetSum, Finset.sum_apply]; refine sum_eq_zero fun i _ ↦ ?_
    rw [fwdDiff_iter_finsetSum, Finset.sum_apply]; refine sum_eq_zero fun j _ ↦ ?_
    by_cases hi0 : (i : ℕ) = 0
    · have hzero : (fun t : ℚ ↦ (((1 : ℚ) ^ (i : ℕ) - (0 : ℚ) ^ (i : ℕ)) * t ^ (j : ℕ)) • c i j) =
          0 := by ext t; simp [hi0]
      rw [hzero, fwdDiff_iter_zero_fun, Pi.zero_apply]
    · by_cases hjtop : (j : ℕ) = m + 1
      · have hc0 := hc_high i j (by omega)
        have hzero : (fun t : ℚ ↦ (((1 : ℚ) ^ (i : ℕ) - (0 : ℚ) ^ (i : ℕ)) * t ^ (j : ℕ)) • c i j) =
            0 := by ext t; rw [hc0, smul_zero, Pi.zero_apply]
        rw [hzero, fwdDiff_iter_zero_fun, Pi.zero_apply]
      · have hjlt : (j : ℕ) < m + 1 := by omega
        have hrew : (fun t : ℚ ↦ (((1 : ℚ) ^ (i : ℕ) - (0 : ℚ) ^ (i : ℕ)) * t ^ (j : ℕ)) • c i j) =
            fun t : ℚ ↦ (Polynomial.C ((1 : ℚ) ^ (i : ℕ) - (0 : ℚ) ^ (i : ℕ)) *
              Polynomial.X ^ (j : ℕ)).eval t • c i j := by ext t; simp
        rw [hrew, fwdDiff_iter_smul_const]
        have hdeg : (Polynomial.C ((1 : ℚ) ^ (i : ℕ) - (0 : ℚ) ^ (i : ℕ)) *
            Polynomial.X ^ (j : ℕ)).natDegree < m + 1 :=
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt hjlt
        dsimp only; rw [fwdDiff_iter_poly_eval_eq_zero _ hdeg 1 0, zero_smul]

/-- **Global Fréchet–Djoković equivalence between constant-step and mixed forward differences** on
`ℚ`-vector spaces (`1 ≤ n`): `(fwdDiff h)^[n] f x = 0` for all `x, h : V` if and only if
`TauCeti.fwdDiffList (List.ofFn h) f x = 0` for all `x : V` and `h : Fin n → V`. -/
public theorem forall_fwdDiff_iter_eq_zero_iff_fwdDiffList {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {n : ℕ} (_hn : 1 ≤ n) (f : V → W) :
    (∀ x h : V, (fwdDiff h)^[n] f x = 0) ↔
      (∀ (x : V) (h : Fin n → V), TauCeti.fwdDiffList (List.ofFn h) f x = 0) := by
  constructor
  · intro hf x h
    suffices hstep : ∀ (r : ℕ), r ≤ n → ∀ l : List V, l.length = r →
        ∀ y u : V, (fwdDiff u)^[n - r] (TauCeti.fwdDiffList l f) y = 0 by
      simpa using hstep n le_rfl (List.ofFn h) List.length_ofFn x 0
    intro r hr; induction r with
    | zero =>
      intro l hl y u; obtain rfl := List.eq_nil_of_length_eq_zero hl
      simpa [TauCeti.fwdDiffList_nil] using hf y u
    | succ r ih =>
      intro l hl y u; cases l with
      | nil => simp at hl
      | cons v tl =>
        have hg := ih (Nat.le_of_succ_le hr) tl (Nat.succ.inj hl)
        have hsub : n - r = (n - (r + 1)) + 1 := by omega
        have hstep1 := fwdDiff_fwdDiff_iter_eq_zero_of_fwdDiff_iter_eq_zero (hsub ▸ hg) y v u
        have hcomm : ∀ (m : ℕ) (ψ : V → W) (z : V),
            (fwdDiff u)^[m] (fwdDiff v ψ) z = fwdDiff v ((fwdDiff u)^[m] ψ) z := fun m ψ z ↦ by
          induction m generalizing ψ z with
          | zero => rfl
          | succ m ihm =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            simp only [fwdDiff, ihm]; rw [add_right_comm z v u]; abel
        rw [TauCeti.fwdDiffList_cons, hcomm, hstep1]
  · intro hf x h; rw [← TauCeti.fwdDiffList_replicate, ← List.ofFn_const]; exact hf x (fun _ ↦ h)

/-- **Global Fréchet–Djoković–Mazur–Orlicz characterization on `ℚ`-vector spaces** (`1 ≤ n`):
`(fwdDiff h)^[n] f x = 0` for all `x, h : V` if and only if
`f x = A₀ + ∑ k ∈ Finset.Ico 1 n, A k (fun _ ↦ x)` for some constant `A₀ : W` and symmetric
`ℤ`-multilinear maps `A k : (Fin k → V) →ₘₗ[ℤ] W`. -/
public theorem forall_fwdDiff_iter_eq_zero_iff_exists_isSymm_polySum {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {n : ℕ} (hn : 1 ≤ n) (f : V → W) :
    (∀ x h : V, (fwdDiff h)^[n] f x = 0) ↔
      ∃ (A₀ : W) (A : (k : ℕ) → MultilinearMap (RingHom.id ℤ) (fun _ : Fin k ↦ V) W),
        (∀ k ∈ Ico 1 n, (A k).IsSymmetric) ∧
          ∀ x : V, f x = A₀ + ∑ k ∈ Ico 1 n, A k (fun _ ↦ x) := by
  constructor
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
    induction m generalizing f with
    | zero =>
      intro hf; refine ⟨f 0, fun _ ↦ 0, fun k hk ↦ by simp at hk, fun x ↦ ?_⟩
      have h0 := hf 0 x
      simp only [Function.iterate_one, fwdDiff, zero_add, Ico_self, sum_empty, add_zero] at h0 ⊢
      exact eq_of_sub_eq_zero h0
    | succ m ih =>
      intro hf
      have hlist := (forall_fwdDiff_iter_eq_zero_iff_fwdDiffList (Nat.succ_pos (m + 1)) f).mp hf
      let D : (Fin (m + 1) → V) → V → W := fun h x ↦ TauCeti.fwdDiffList (List.ofFn h) f x
      have hconst : ∀ (h : Fin (m + 1) → V) (x : V), D h x = D h 0 := fun h x ↦ by
        have h0 := hlist 0 (Fin.cons x h)
        have htail : (fun i : Fin (m + 1) ↦ Fin.cons (α := fun _ ↦ V) x h i.succ) = h :=
          funext fun i ↦ by simp
        dsimp only [D] at h0 ⊢
        rw [List.ofFn_succ, Fin.cons_zero, htail, TauCeti.fwdDiffList_cons, fwdDiff, zero_add] at h0
        exact sub_eq_zero.mp h0
      have hperm : ∀ (σ : Equiv.Perm (Fin (m + 1))) (h : Fin (m + 1) → V), D (h ∘ σ) 0 = D h 0 :=
        fun σ h ↦ congrFun (FiniteDifference.fwdDiffList_ofFn_comp_perm σ h f) 0
      have hadd : ∀ (v : Fin (m + 1) → V) (i : Fin (m + 1)) (u₁ u₂ : V),
          D (Function.update v i (u₁ + u₂)) 0 =
            D (Function.update v i u₁) 0 + D (Function.update v i u₂) 0 := by
        intro v i u₁ u₂; let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i
        let g : V → W := TauCeti.fwdDiffList (List.ofFn fun j : Fin m ↦ (v ∘ σ) j.succ) f
        have hrew : ∀ u : V, D (Function.update v i u) 0 = g u - g 0 := fun u ↦ by
          have hcomp : Function.update v i u ∘ σ = Fin.cons u (fun j : Fin m ↦ (v ∘ σ) j.succ) := by
            ext k; refine Fin.cases (by simp [σ]) (fun j ↦ ?_) k
            have hne : σ j.succ ≠ i := fun heq ↦ Fin.succ_ne_zero j
              (σ.injective (heq.trans (Equiv.swap_apply_left 0 i).symm))
            simp [Function.update_of_ne hne]
          rw [← hperm σ (Function.update v i u), hcomp]
          dsimp only [D, g]; rw [List.ofFn_succ, TauCeti.fwdDiffList_cons, fwdDiff, zero_add]; rfl
        have hshift : g (u₁ + u₂) - g u₁ = g u₂ - g 0 := by
          have hstep := hconst (Fin.cons (α := fun _ ↦ V) u₂ (fun j : Fin m ↦ (v ∘ σ) j.succ)) u₁
          have htail : (fun j : Fin m ↦
              Fin.cons (α := fun _ ↦ V) u₂ (fun k : Fin m ↦ (v ∘ σ) k.succ) j.succ) =
              fun k : Fin m ↦ (v ∘ σ) k.succ := funext fun k ↦ by simp
          dsimp only [D] at hstep
          rw [List.ofFn_succ, Fin.cons_zero, htail, TauCeti.fwdDiffList_cons] at hstep
          simpa [fwdDiff, zero_add, add_comm u₁ u₂, g] using hstep
        rw [hrew (u₁ + u₂), hrew u₁, hrew u₂, ← sub_add_sub_cancel (g (u₁ + u₂)) (g u₁) (g 0),
          hshift, add_comm (g u₂ - g 0)]
      let M₀ : MultilinearMap (RingHom.id ℤ) (fun _ : Fin (m + 1) ↦ V) W :=
        { toFun := fun h ↦ D h 0
          map_update_add' := fun {dec} v i x y ↦ by
            have hdec : dec = instDecidableEqFin (m + 1) := Subsingleton.elim _ _
            subst hdec; exact hadd v i x y
          map_update_smul' := fun {dec} v i n x ↦ by
            have hdec : dec = instDecidableEqFin (m + 1) := Subsingleton.elim _ _
            subst hdec
            simpa using map_zsmul
              (AddMonoidHom.mk' (fun u ↦ D (Function.update v i u) 0) (hadd v i)) n x }
      let B : MultilinearMap (RingHom.id ℤ) (fun _ : Fin (m + 1) ↦ V) W :=
        (((m + 1).factorial : ℚ)⁻¹) • M₀
      have hB_symm : B.IsSymmetric := IsSymmetric.smul _ (isSymmetric_iff.mpr fun σ v ↦ hperm σ v)
      let f' : V → W := fun y ↦ f y - B (fun _ ↦ y)
      have hf'_diff : ∀ x u : V, (fwdDiff u)^[m + 1] f' x = 0 := fun x u ↦ by
        let h : Fin (m + 1) → V := fun _ ↦ u
        have hB_diff : TauCeti.fwdDiffList (List.ofFn h) (fun y ↦ B (fun _ ↦ y)) x = D h 0 := by
          have hfac : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have heval : (fun y ↦ B (fun _ ↦ y)) = B.evalDiag := rfl
          rw [heval, hB_symm.fwdDiffList_ofFn_evalDiag h x]
          simp [B, M₀, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hfac]
        have hsub : TauCeti.fwdDiffList (List.ofFn h) f' x =
            TauCeti.fwdDiffList (List.ofFn h) f x -
              TauCeti.fwdDiffList (List.ofFn h) (fun y ↦ B (fun _ ↦ y)) x := by
          have hfn : f' = fun y ↦ f y + -(B (fun _ ↦ y)) := funext fun y ↦ sub_eq_add_neg _ _
          rw [hfn]
          have h1 := congrFun (TauCeti.fwdDiffList_add (List.ofFn h) f
            (fun y ↦ -(B (fun _ ↦ y)))) x
          have h2 := congrFun (TauCeti.fwdDiffList_neg (List.ofFn h) (fun y ↦ B (fun _ ↦ y))) x
          rw [h1, h2, sub_eq_add_neg]
        rw [← TauCeti.fwdDiffList_replicate, ← List.ofFn_const (m + 1) u]
        change TauCeti.fwdDiffList (List.ofFn h) f' x = 0
        rw [hsub, hB_diff, show TauCeti.fwdDiffList (List.ofFn h) f x = D h x from rfl, hconst h x,
          sub_self]
      obtain ⟨A₀, A, hA_symm, hf'⟩ := ih f' hf'_diff
      let A' : (k : ℕ) → MultilinearMap (RingHom.id ℤ) (fun _ : Fin k ↦ V) W :=
        fun k ↦ if hk : k = m + 1 then hk ▸ B else A k
      refine ⟨A₀, A', fun k hk ↦ ?_, fun x ↦ ?_⟩
      · rcases mem_Ico.mp hk with ⟨hk1, hk2⟩
        by_cases hkm : k = m + 1
        · subst hkm; simpa [A'] using hB_symm
        · simp only [A', hkm, ↓reduceDIte]; exact hA_symm k (mem_Ico.mpr ⟨hk1, by omega⟩)
      · have hIco : Ico 1 (m + 2) = insert (m + 1) (Ico 1 (m + 1)) := by
          ext k; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, sum_insert (by simp)]
        have hsum_tail : ∑ k ∈ Ico 1 (m + 1), A' k (fun _ ↦ x) =
            ∑ k ∈ Ico 1 (m + 1), A k (fun _ ↦ x) :=
          sum_congr rfl fun k hk ↦ by simp [A', (mem_Ico.mp hk).2.ne]
        rw [show A' (m + 1) (fun _ ↦ x) = B (fun _ ↦ x) by simp [A'], hsum_tail,
          show f x = f' x + B (fun _ ↦ x) by simp [f'], hf' x]; abel
  · rintro ⟨A₀, A, _, hfeq⟩ x h
    rw [(funext hfeq : f = fun y ↦ A₀ + ∑ k ∈ Ico 1 n, A k (fun _ ↦ y))]
    exact fwdDiff_iter_polySum_eq_zero hn A₀ A h x

/-- **Shift closure** for generalized polynomial representations over `ℚ`-vector spaces (`1 ≤ n`):
translating `x ↦ x + c` yields another symmetric multilinear polynomial sum of the same order.
-/
public theorem exists_isSymm_polySum_shift {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {n : ℕ} (hn : 1 ≤ n) (A₀ : W)
    (A : (k : ℕ) → MultilinearMap (RingHom.id ℤ) (fun _ : Fin k ↦ V) W) (c : V) :
    ∃ (B₀ : W) (B : (k : ℕ) → MultilinearMap (RingHom.id ℤ) (fun _ : Fin k ↦ V) W),
      (∀ k ∈ Ico 1 n, (B k).IsSymmetric) ∧
        ∀ x : V, A₀ + ∑ k ∈ Ico 1 n, A k (fun _ ↦ x + c) =
          B₀ + ∑ k ∈ Ico 1 n, B k (fun _ ↦ x) := by
  let F : V → W := fun z ↦ A₀ + ∑ k ∈ Ico 1 n, A k (fun _ ↦ z)
  refine (forall_fwdDiff_iter_eq_zero_iff_exists_isSymm_polySum hn (fun x ↦ F (x + c))).mp ?_
  intro x h; rw [fwdDiff_iter_comp_add]; exact fwdDiff_iter_polySum_eq_zero hn A₀ A h (x + c)

end GlobalCharacterization

end MultilinearMap

public section

namespace Real

section ConvexDomain

open Finset

private lemma fwdDiff_iter_poly_on_convex {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hI : Convex ℝ I)
    {f : ℝ → ℝ} (A₀ : ℝ) (A : (k : ℕ) → MultilinearMap (RingHom.id ℤ) (fun _ : Fin k ↦ ℝ) ℝ)
    (hf : ∀ x ∈ I, f x = A₀ + ∑ k ∈ Ico 1 n, A k (fun _ ↦ x))
    {h : ℝ} (hh : 0 < h) {x : ℝ} (hx : x ∈ I) (hxnh : x + (n : ℝ) * h ∈ I) :
    (fwdDiff h)^[n] f x = 0 := by
  have hmem : ∀ j : ℕ, j ≤ n → x + j • h ∈ I := fun j hj ↦ hI.ordConnected.out hx hxnh
    ⟨by rw [nsmul_eq_mul]; nlinarith,
      by rw [nsmul_eq_mul]; nlinarith [show (j : ℝ) ≤ n from by exact_mod_cast hj]⟩
  rw [fwdDiff_iter_eq_sum_shift]
  have hsum :
      ∑ j ∈ range (n + 1), ((-1 : ℤ) ^ (n - j) * ↑(n.choose j)) • f (x + j • h) =
        ∑ j ∈ range (n + 1), ((-1 : ℤ) ^ (n - j) * ↑(n.choose j)) •
          (A₀ + ∑ k ∈ Ico 1 n, A k (fun _ ↦ x + j • h)) :=
    sum_congr rfl fun j hj ↦ by rw [hf _ (hmem j (Nat.lt_succ_iff.mp (mem_range.mp hj)))]
  rw [hsum, ← fwdDiff_iter_eq_sum_shift h (fun y ↦ A₀ + ∑ k ∈ Ico 1 n, A k (fun _ ↦ y)) n x]
  exact MultilinearMap.fwdDiff_iter_polySum_eq_zero hn A₀ A h x

private lemma ray_poly_of_convex_ball {n : ℕ} (hn : 1 ≤ n) {I₀ : Set ℝ} (hI₀ : Convex ℝ I₀)
    {δ : ℝ} (hδ : 0 < δ) (hball₀ : ∀ y : ℝ, |y| < δ → y ∈ I₀) {g : ℝ → ℝ}
    (hg : ∀ h > 0, ∀ y ∈ I₀, y + (n : ℝ) * h ∈ I₀ → (fwdDiff h)^[n] g y = 0) :
    ∃ c : ℝ → Fin n → ℝ,
      (∀ (y : ℝ) (q : ℚ), (q : ℝ) * y ∈ I₀ →
        g ((q : ℝ) * y) = ∑ d : Fin n, (q : ℝ) ^ (d : ℕ) * c y d) ∧
      (∀ (y : ℝ) (q : ℚ),
        (∑ d : Fin n, c ((q : ℝ) * y) d) = ∑ d : Fin n, (q : ℝ) ^ (d : ℕ) * c y d) := by
  have hray : ∀ y : ℝ, ∃ c : Fin n → ℝ, ∀ q : ℚ,
      (q : ℝ) * y ∈ I₀ → g ((q : ℝ) * y) = ∑ d : Fin n, (q : ℝ) ^ (d : ℕ) * c d := by
    intro y; let S : Set ℚ := {q : ℚ | (q : ℝ) * y ∈ I₀}
    obtain ⟨ε, hε0, hεu⟩ := exists_rat_btwn (div_pos hδ (by positivity : 0 < |y| + 1))
    have hε : (0 : ℚ) < ε := by exact_mod_cast hε0
    have hS_ball : ∀ t : ℚ, |t| < ε → t ∈ S := fun t ht ↦ hball₀ _ (by
      have htR : |(t : ℝ)| < (ε : ℝ) := by exact_mod_cast ht
      rw [abs_mul]
      calc |(t : ℝ)| * |y| ≤ |(t : ℝ)| * (|y| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε : ℝ) * (|y| + 1) := mul_lt_mul_of_pos_right htR (by positivity)
        _ < δ := (lt_div_iff₀ (by positivity)).mp hεu)
    have hS_ord : ∀ ⦃u v w : ℚ⦄, u ∈ S → v ∈ S → u ≤ w → w ≤ v → w ∈ S := fun u v w hu hv huw hwv ↦
      by
        have huR : (u : ℝ) ≤ (w : ℝ) := by exact_mod_cast huw
        have hwR : (w : ℝ) ≤ (v : ℝ) := by exact_mod_cast hwv
        rcases le_total 0 y with hy | hy
        · exact hI₀.ordConnected.out hu hv ⟨mul_le_mul_of_nonneg_right huR hy,
            mul_le_mul_of_nonneg_right hwR hy⟩
        · exact hI₀.ordConnected.out hv hu ⟨mul_le_mul_of_nonpos_right hwR hy,
            mul_le_mul_of_nonpos_right huR hy⟩
    have hφ : ∀ r : ℚ, 0 < r → ∀ q ∈ S, q + (n : ℚ) * r ∈ S →
        (fwdDiff r)^[n] (fun t : ℚ ↦ g ((t : ℝ) * y)) q = 0 := by
      intro r hr q hq hqr; have hrR : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
      rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
      · have hr' : 0 < -(r : ℝ) * y := by nlinarith
        have hqnh' : ((q + (n : ℚ) * r : ℚ) : ℝ) * y + (n : ℝ) * (-(r : ℝ) * y) ∈ I₀ := by
          have : ((q + (n : ℚ) * r : ℚ) : ℝ) * y + (n : ℝ) * (-(r : ℝ) * y) = (q : ℝ) * y := by
            push_cast; ring
          rwa [this]
        have hcomp : (fwdDiff r)^[n] (fun t : ℚ ↦ g ((t : ℝ) * y)) q = (-1 : ℤ) ^ n •
            (fwdDiff (-(r : ℝ) * y))^[n] g (((q + (n : ℚ) * r : ℚ) : ℝ) * y) := by
          rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, smul_sum, ← sum_range_reflect]
          simp only [Nat.add_sub_cancel]; refine sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          rw [Nat.sub_sub_self hkn, Nat.choose_symm hkn, smul_smul]
          have hsign : (-1 : ℤ) ^ k = (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - k) := by
            rw [← pow_add, show n + (n - k) = 2 * (n - k) + k by omega, pow_add, pow_mul,
              neg_one_sq, one_pow, one_mul]
          have harg : ((q + (n - k) • r : ℚ) : ℝ) * y =
              ((q + (n : ℚ) * r : ℚ) : ℝ) * y + k • (-(r : ℝ) * y) := by
            rw [nsmul_eq_mul, nsmul_eq_mul]; push_cast [Nat.cast_sub hkn]; ring
          rw [hsign, harg, mul_assoc]
        rw [hcomp, hg _ hr' _ hqr hqnh', smul_zero]
      · simp only [mul_zero]; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [Function.iterate_succ_apply, fwdDiff_const]
        exact congrFun (MultilinearMap.fwdDiff_iter_zero_fun r m) q
      · have hr' : 0 < (r : ℝ) * y := mul_pos hrR hy_pos
        have hqnh' : (q : ℝ) * y + (n : ℝ) * ((r : ℝ) * y) ∈ I₀ := by
          have hmem : ((q + (n : ℚ) * r : ℚ) : ℝ) * y ∈ I₀ := hqr
          simpa [add_mul, mul_assoc] using hmem
        have harg : ∀ k : ℕ, ((q + k • r : ℚ) : ℝ) * y = (q : ℝ) * y + k • ((r : ℝ) * y) :=
          fun k ↦ by rw [nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
        rw [fwdDiff_iter_eq_sum_shift]; simp_rw [harg]
        rw [← fwdDiff_iter_eq_sum_shift ((r : ℝ) * y) g n ((q : ℝ) * y)]; exact hg _ hr' _ hq hqnh'
    obtain ⟨c, hc⟩ := MultilinearMap.rat_interval_poly_coeffs hn hε hS_ball hS_ord hφ
    exact ⟨c, fun q hq ↦ by simpa [Rat.smul_def] using hc q hq⟩
  choose c hc using hray; refine ⟨c, hc, fun y q ↦ ?_⟩
  obtain ⟨ε₁, hε₁0, _⟩ := exists_rat_btwn (div_pos hδ (by positivity : 0 < |y| + 1))
  obtain ⟨ε₂, hε₂0, hε₂u⟩ := exists_rat_btwn (div_pos hδ (by positivity : 0 < |(q : ℝ) * y| + 1))
  have hε₁ : (0 : ℚ) < ε₁ := by exact_mod_cast hε₁0
  have hε₂ : (0 : ℚ) < ε₂ := by exact_mod_cast hε₂0
  let ε' : ℚ := min ε₁ (ε₂ / (|q| + 1))
  have hε' : 0 < ε' := lt_min hε₁ (div_pos hε₂ (by positivity))
  have hagree : ∀ t : ℚ, 0 ≤ t → t < ε' →
      ∑ d : Fin n, (t : ℝ) ^ (d : ℕ) * c ((q : ℝ) * y) d =
        ∑ d : Fin n, (t : ℝ) ^ (d : ℕ) * ((q : ℝ) ^ (d : ℕ) * c y d) := fun t ht0 ht ↦ by
    have ht₂ : |(t : ℝ)| < (ε₂ : ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast ht0)]
      exact_mod_cast (ht.trans_le (min_le_right _ _)).trans_le
        (div_le_self hε₂.le (by linarith [abs_nonneg q]))
    have hm₂ : (t : ℝ) * ((q : ℝ) * y) ∈ I₀ := hball₀ _ (by
      rw [abs_mul]
      calc |(t : ℝ)| * |(q : ℝ) * y| ≤ |(t : ℝ)| * (|(q : ℝ) * y| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε₂ : ℝ) * (|(q : ℝ) * y| + 1) := mul_lt_mul_of_pos_right ht₂ (by positivity)
        _ < δ := (lt_div_iff₀ (by positivity)).mp hε₂u)
    have hm₁ : ((t * q : ℚ) : ℝ) * y ∈ I₀ := by simpa [mul_assoc] using hm₂
    have h1 := hc ((q : ℝ) * y) t hm₂; have h2 := hc y (t * q) hm₁
    simp only [Rat.cast_mul, mul_pow, mul_assoc] at h2; rw [← h1, h2]
  have huniq := MultilinearMap.rat_poly_coeffs_unique_Ico (W := ℝ) (a := 0) (b := ε') hε'
    (c₁ := c ((q : ℝ) * y)) (c₂ := fun d : Fin n ↦ (q : ℝ) ^ (d : ℕ) * c y d)
    (fun t ht0 ht ↦ by simpa [Rat.smul_def] using hagree t ht0 ht)
  exact congrArg (fun v : Fin n → ℝ ↦ ∑ d : Fin n, v d) huniq

private lemma ray_extension_fwdDiff_iter_eq_zero {n : ℕ} (hn : 1 ≤ n) {I₀ : Set ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hball₀ : ∀ y : ℝ, |y| < δ → y ∈ I₀) {g : ℝ → ℝ}
    (hg : ∀ h > 0, ∀ y ∈ I₀, y + (n : ℝ) * h ∈ I₀ → (fwdDiff h)^[n] g y = 0)
    (c : ℝ → Fin n → ℝ)
    (hc : ∀ (y : ℝ) (q : ℚ), (q : ℝ) * y ∈ I₀ →
      g ((q : ℝ) * y) = ∑ d : Fin n, (q : ℝ) ^ (d : ℕ) * c y d)
    (hscale : ∀ (y : ℝ) (q : ℚ),
      (∑ d : Fin n, c ((q : ℝ) * y) d) = ∑ d : Fin n, (q : ℝ) ^ (d : ℕ) * c y d)
    (x h : ℝ) : (fwdDiff h)^[n] (fun y ↦ ∑ d : Fin n, c y d) x = 0 := by
  let M : ℕ := Nat.ceil ((|x| + (n : ℝ) * |h|) / δ) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let u : Fin n → ℚ := fun j ↦ (j : ℚ) / (n : ℚ)
  have hu_inj : Function.Injective u := fun j₁ j₂ hij ↦ by
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    dsimp only [u] at hij; rw [div_eq_mul_inv, div_eq_mul_inv] at hij
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (inv_ne_zero hn0) hij))
  let qM : ℚ := M; let w : Fin n → ℝ := fun j ↦ Rat.cast ((Lagrange.basis univ u j).eval qM)
  have hy_ball : ∀ k ≤ n, |(x + (k : ℝ) * h) / (M : ℝ)| < δ := fun k hk ↦ by
    have hM_gt : (|x| + (n : ℝ) * |h|) / δ < (M : ℝ) :=
      (Nat.le_ceil _).trans_lt (by push_cast [M]; linarith)
    rw [abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos]
    have hle : |x + (k : ℝ) * h| ≤ |x| + (n : ℝ) * |h| := by
      calc |x + (k : ℝ) * h| ≤ |x| + |(k : ℝ) * h| := abs_add_le _ _
        _ = |x| + (k : ℝ) * |h| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        _ ≤ |x| + (n : ℝ) * |h| := by gcongr
    linarith [(div_lt_iff₀ hδ).mp hM_gt]
  have hu_mem : ∀ k ≤ n, ∀ j : Fin n,
      (u j : ℝ) / (M : ℝ) * x + (k : ℝ) * ((u j : ℝ) / (M : ℝ) * h) ∈ I₀ := fun k hk j ↦ by
    let yk : ℝ := (x + (k : ℝ) * h) / (M : ℝ)
    have harg : (u j : ℝ) / (M : ℝ) * x + (k : ℝ) * ((u j : ℝ) / (M : ℝ) * h) = (u j : ℝ) * yk := by
      dsimp only [yk]; ring
    rw [harg]; refine hball₀ _ ?_
    have hu1 : (u j : ℝ) < 1 := by
      have : (j : ℚ) < (n : ℚ) := by exact_mod_cast j.isLt
      exact_mod_cast (div_lt_one (by positivity : (0 : ℚ) < n)).mpr this
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u j : ℝ))]
    calc (u j : ℝ) * |yk| ≤ 1 * |yk| := mul_le_mul_of_nonneg_right hu1.le (abs_nonneg _)
      _ = |yk| := one_mul _
      _ < δ := hy_ball k hk
  have hPk : ∀ k ≤ n, (∑ d : Fin n, c (x + (k : ℝ) * h) d) =
      ∑ j : Fin n, w j * g ((u j : ℝ) / (M : ℝ) * x + (k : ℝ) * ((u j : ℝ) / (M : ℝ) * h)) :=
    fun k hk ↦ by
      let yk : ℝ := (x + (k : ℝ) * h) / (M : ℝ)
      have hyk_eq : x + (k : ℝ) * h = (qM : ℝ) * yk := by
        simp only [yk, qM]; push_cast; field_simp [hM_pos.ne']
      rw [hyk_eq, hscale yk qM]
      have hpoly := MultilinearMap.poly_eq_lagrange_of_eval_eq (W := ℝ) u hu_inj
        (fun d : Fin n ↦ c yk d) qM
      simp only [Rat.smul_def, Rat.cast_pow] at hpoly; rw [hpoly]
      refine sum_congr rfl fun j _ ↦ ?_
      have harg : (u j : ℝ) * yk = (u j : ℝ) / (M : ℝ) * x + (k : ℝ) * ((u j : ℝ) / (M : ℝ) * h) :=
        by dsimp only [yk]; ring
      rw [← hc yk (u j) (by rw [harg]; exact hu_mem k hk j), harg]
  rw [fwdDiff_iter_eq_sum_shift]
  have hsum_k :
      ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ (n - k) * ↑(n.choose k)) • (∑ d : Fin n, c (x + k • h) d) =
        ∑ j : Fin n, w j * (fwdDiff ((u j : ℝ) / (M : ℝ) * h))^[n] g ((u j : ℝ) / (M : ℝ) * x) := by
    have hrew : ∀ k ∈ range (n + 1),
        ((-1 : ℤ) ^ (n - k) * ↑(n.choose k)) • (∑ d : Fin n, c (x + k • h) d) =
          ∑ j : Fin n, w j * (((-1 : ℤ) ^ (n - k) * ↑(n.choose k)) •
            g ((u j : ℝ) / (M : ℝ) * x + k • ((u j : ℝ) / (M : ℝ) * h))) := fun k hk ↦ by
      rw [nsmul_eq_mul, zsmul_eq_mul, hPk k (Nat.lt_succ_iff.mp (mem_range.mp hk)), mul_sum]
      exact sum_congr rfl fun j _ ↦ by simp only [zsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
    rw [sum_congr rfl hrew, sum_comm]
    exact sum_congr rfl fun j _ ↦ by rw [← mul_sum, ← fwdDiff_iter_eq_sum_shift]
  rw [hsum_k]; refine sum_eq_zero fun j _ ↦ ?_
  let xj : ℝ := (u j : ℝ) / (M : ℝ) * x; let hj : ℝ := (u j : ℝ) / (M : ℝ) * h
  have hstep_j : (fwdDiff hj)^[n] g xj = 0 := by
    rcases lt_trichotomy hj 0 with hneg | hzero | hpos
    · have hpos' : 0 < -hj := neg_pos.mpr hneg
      have hxj0 : xj ∈ I₀ := by simpa [xj] using hu_mem 0 (Nat.zero_le n) j
      rw [show hj = -(-hj) by ring, MultilinearMap.fwdDiff_iter_neg_step,
        show xj - n • (-hj) = (u j : ℝ) / (M : ℝ) * x + (n : ℝ) * ((u j : ℝ) / (M : ℝ) * h)
          by dsimp only [xj, hj]; rw [nsmul_eq_mul]; ring]
      have hmem_l := hu_mem n le_rfl j
      have hmem_r : ((u j : ℝ) / (M : ℝ) * x + (n : ℝ) * ((u j : ℝ) / (M : ℝ) * h)) +
          (n : ℝ) * (-hj) ∈ I₀ := by simpa [xj, hj, add_assoc] using hxj0
      rw [hg (-hj) hpos' _ hmem_l hmem_r, smul_zero]
    · rw [hzero]; exact MultilinearMap.fwdDiff_iter_zero_step hn g xj
    · exact hg hj hpos xj (by simpa [xj] using hu_mem 0 (Nat.zero_le n) j)
        (by simpa [xj, hj] using hu_mem n le_rfl j)
  rw [hstep_j, mul_zero]

/-- **Fréchet–Djoković–Ger characterization on arbitrary convex subsets `I ⊆ ℝ`** (`1 ≤ n`):
a function `f : ℝ → ℝ` has vanishing `n`-th forward differences `(fwdDiff h)^[n] f x = 0` on
`I` (for all `h > 0` with `x, x + n * h ∈ I`) if and only if there exist `A₀ : ℝ` and symmetric
`ℤ`-multilinear maps `A k : (Fin k → ℝ) →ₘₗ[ℤ] ℝ` (`1 ≤ k < n`) such that
`f x = A₀ + ∑ k ∈ Finset.Ico 1 n, A k (fun _ ↦ x)` for all `x ∈ I`. -/
theorem fwdDiff_iter_eq_zero_on_convex_iff {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ}
    (hI : Convex ℝ I) (f : ℝ → ℝ) :
    (∀ h > 0, ∀ x ∈ I, x + (n : ℝ) * h ∈ I → (fwdDiff h)^[n] f x = 0) ↔
      ∃ (A₀ : ℝ) (A : (k : ℕ) → MultilinearMap (RingHom.id ℤ) (fun _ : Fin k ↦ ℝ) ℝ),
        (∀ k ∈ Ico 1 n, (A k).IsSymmetric) ∧
          ∀ x ∈ I, f x = A₀ + ∑ k ∈ Ico 1 n, A k (fun _ ↦ x) := by
  constructor
  · intro hf
    by_cases hsub : ∀ x ∈ I, ∀ y ∈ I, x = y
    · obtain rfl | ⟨x₀, hx₀⟩ := I.eq_empty_or_nonempty
      · exact ⟨0, fun _ ↦ 0, fun _ _ ↦ MultilinearMap.IsSymmetric.zero, fun _ hx ↦ hx.elim⟩
      · exact ⟨f x₀, fun _ ↦ 0, fun _ _ ↦ MultilinearMap.IsSymmetric.zero,
          fun x hx ↦ by simp [hsub x hx x₀ hx₀]⟩
    · push Not at hsub; obtain ⟨a, ha, b, hb, hab⟩ := hsub
      have hex_ord : ∃ a' ∈ I, ∃ b' ∈ I, a' < b' := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨a, ha, b, hb, hlt⟩
        · exact ⟨b, hb, a, ha, hgt⟩
      obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := hex_ord
      let x₀ : ℝ := (a₀ + b₀) / 2; let δ : ℝ := (b₀ - a₀) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      let I₀ : Set ℝ := (fun y ↦ x₀ + y) ⁻¹' I
      have hI₀ : Convex ℝ I₀ := hI.translate_preimage_right x₀
      have hball₀ : ∀ y : ℝ, |y| < δ → y ∈ I₀ := fun y hy ↦ by
        have hy' := abs_lt.mp hy
        exact hI.ordConnected.out ha₀ hb₀
          ⟨by dsimp only [x₀, δ] at hy' ⊢; linarith, by dsimp only [x₀, δ] at hy' ⊢; linarith⟩
      let g : ℝ → ℝ := fun y ↦ f (x₀ + y)
      have hg : ∀ h > 0, ∀ y ∈ I₀, y + (n : ℝ) * h ∈ I₀ → (fwdDiff h)^[n] g y = 0 := by
        intro h hh y hy hynh
        have harg : ∀ k : ℕ, x₀ + (y + k • h) = (x₀ + y) + k • h := fun k ↦ by ring
        rw [fwdDiff_iter_eq_sum_shift]; simp_rw [g, harg]
        rw [← fwdDiff_iter_eq_sum_shift h f n (x₀ + y)]
        exact hf h hh (x₀ + y) hy (by simpa [I₀, add_assoc] using hynh)
      obtain ⟨c, hc, hscale⟩ := ray_poly_of_convex_ball hn hI₀ hδ hball₀ hg
      let P : ℝ → ℝ := fun y ↦ ∑ d : Fin n, c y d
      have hP_I₀ : ∀ y ∈ I₀, P y = g y := fun y hy ↦ by
        have h1 := hscale y 1; have hc1 := hc y 1 (by simpa using hy)
        simpa [P, one_pow, one_mul] using h1.trans hc1.symm
      have hP_fd : ∀ x h : ℝ, (fwdDiff h)^[n] P x = 0 :=
        ray_extension_fwdDiff_iter_eq_zero hn hδ hball₀ hg c hc hscale
      obtain ⟨A₀, A, _, hP_repr⟩ :=
        (MultilinearMap.forall_fwdDiff_iter_eq_zero_iff_exists_isSymm_polySum hn P).mp hP_fd
      obtain ⟨B₀, B, hB_symm, hB_repr⟩ :=
        MultilinearMap.exists_isSymm_polySum_shift hn A₀ A (-x₀)
      refine ⟨B₀, B, hB_symm, fun x hx ↦ ?_⟩
      have hx₀ : x - x₀ ∈ I₀ := by change x₀ + (x - x₀) ∈ I; simpa using hx
      have hfx : f x = P (x - x₀) := by rw [hP_I₀ (x - x₀) hx₀]; simp [g]
      rw [hfx, hP_repr (x - x₀), ← hB_repr x]; rfl
  · rintro ⟨A₀, A, _, hfeq⟩ h hh x hx hxnh
    exact fwdDiff_iter_poly_on_convex hn hI A₀ A hfeq hh hx hxnh

/-- **Mixed-difference characterization on arbitrary convex subsets `I ⊆ ℝ`** (`1 ≤ n`):
vanishing of constant-step `n`-th differences `(fwdDiff h)^[n] f x = 0` for `h > 0` on `I` is
equivalent to vanishing of all mixed positive-increment differences
`TauCeti.fwdDiffList (List.ofFn h) f x = 0` on `I`. -/
theorem fwdDiffList_eq_zero_on_convex_iff {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ}
    (hI : Convex ℝ I) (f : ℝ → ℝ) :
    (∀ h > 0, ∀ x ∈ I, x + (n : ℝ) * h ∈ I → (fwdDiff h)^[n] f x = 0) ↔
      (∀ (h : Fin n → ℝ), (∀ i, 0 < h i) → ∀ x ∈ I, x + ∑ i, h i ∈ I →
        TauCeti.fwdDiffList (List.ofFn h) f x = 0) := by
  constructor
  · intro hf h hh x hx hxh
    obtain ⟨A₀, A, _, hfeq⟩ := (fwdDiff_iter_eq_zero_on_convex_iff hn hI f).mp hf
    have hs_mem : ∀ s : Finset (Fin n), x + ∑ i ∈ s, h i ∈ I := fun s ↦ hI.ordConnected.out hx hxh
      ⟨le_add_of_nonneg_right (sum_nonneg fun i _ ↦ (hh i).le),
        add_le_add_right (sum_le_univ_sum_of_nonneg fun i ↦ (hh i).le) x⟩
    rw [FiniteDifference.fwdDiffList_ofFn_eq_sum_powerset]
    have hcongr : ∑ s ∈ (univ : Finset (Fin n)).powerset,
          (-1 : ℤ) ^ (n - s.card) • f (x + ∑ i ∈ s, h i) =
        ∑ s ∈ (univ : Finset (Fin n)).powerset, (-1 : ℤ) ^ (n - s.card) •
          (A₀ + ∑ k ∈ Ico 1 n, A k (fun _ ↦ x + ∑ i ∈ s, h i)) :=
      sum_congr rfl fun s _ ↦ by rw [hfeq _ (hs_mem s)]
    rw [hcongr, ← FiniteDifference.fwdDiffList_ofFn_eq_sum_powerset h
      (fun y ↦ A₀ + ∑ k ∈ Ico 1 n, A k (fun _ ↦ y)) x]
    exact MultilinearMap.fwdDiffList_polySum_eq_zero hn A₀ A (by simp) x
  · intro hf h hh x hx hxnh
    rw [← TauCeti.fwdDiffList_replicate, ← List.ofFn_const]
    exact hf (fun _ ↦ h) (fun _ ↦ hh) x hx (by simpa [nsmul_eq_mul] using hxnh)

end ConvexDomain

section Witnesses

/-- **Discontinuous polynomial-equation witness** on every nontrivial convex subset `I ⊆ ℝ`:
for every `2 ≤ n`, there exists a function `f : ℝ → ℝ` satisfying
`(fwdDiff h)^[n] f x = 0` for all `h > 0` with `x, x + n * h ∈ I` that fails to be continuous
on `I`. -/
theorem exists_fwdDiff_iter_eq_zero_on_convex_not_continuousOn {n : ℕ} (hn : 2 ≤ n)
    {I : Set ℝ} (hI : Convex ℝ I) (hne : I.Nontrivial) :
    ∃ f : ℝ → ℝ,
      (∀ h > 0, ∀ x ∈ I, x + (n : ℝ) * h ∈ I → (fwdDiff h)^[n] f x = 0) ∧
        ¬ ContinuousOn f I := by
  obtain ⟨A, _, _, hnot⟩ := exists_addMonoidHom_not_continuous
  refine ⟨A, ?_, ?_⟩
  · intro h _ x _ _
    have h1 : fwdDiff h (A : ℝ → ℝ) = fun _ ↦ A h := by ext y; simp [fwdDiff, map_add]
    have hfun0 : (fwdDiff h)^[2] (A : ℝ → ℝ) = 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_one, h1]; ext y; simp [fwdDiff]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n - 1 by omega)
    rw [show n = m + 2 by omega, Function.iterate_add_apply, hfun0,
      MultilinearMap.fwdDiff_iter_zero_fun, Pi.zero_apply]
  · intro hcont; obtain ⟨a, ha, b, hb, hab⟩ := hne
    have hord : ∃ a' ∈ I, ∃ b' ∈ I, a' < b' := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, ha, b, hb, hlt⟩
      · exact ⟨b, hb, a, ha, hgt⟩
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := hord; let p : ℝ := (a₀ + b₀) / 2
    have hsub : Set.Ioo a₀ b₀ ⊆ I := fun z hz ↦ hI.ordConnected.out ha₀ hb₀ ⟨hz.1.le, hz.2.le⟩
    have hp_mem : p ∈ Set.Ioo a₀ b₀ := ⟨by dsimp only [p]; linarith, by dsimp only [p]; linarith⟩
    have hcont_at : ContinuousAt A p := (hcont.mono hsub).continuousAt (isOpen_Ioo.mem_nhds hp_mem)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_at 1 zero_lt_one
    apply hnot
    refine A.continuous_of_bddAbove_on_open (U := Metric.ball p δ) Metric.isOpen_ball
      (Metric.nonempty_ball.mpr hδ) ⟨A p + 1, fun y hy ↦ ?_⟩
    have hdist : |A y - A p| < 1 := by simpa [Real.dist_eq] using hball hy
    linarith [(le_abs_self (A y - A p)).trans hdist.le]

/-- **Everywhere nonnegative discontinuous witness** for `(fwdDiff h)^[3] f x = 0`:
using a discontinuous additive map `A : ℝ →+ ℝ`, the nonnegative quadratic form
`f x = (A x) ^ 2` (induced by the symmetric biadditive map `(u, v) ↦ A u * A v`) satisfies
`(fwdDiff h)^[3] f x = 0` for all `x, h : ℝ` and `0 ≤ f x` for all `x : ℝ`, yet `¬ Continuous f`.
-/
theorem exists_fwdDiff_iter_three_eq_zero_nonneg_not_continuous :
    ∃ f : ℝ → ℝ,
      (∀ x h : ℝ, (fwdDiff h)^[3] f x = 0) ∧ (∀ x : ℝ, 0 ≤ f x) ∧ ¬ Continuous f := by
  obtain ⟨A, _, _, hnot⟩ := exists_addMonoidHom_not_continuous
  let B : MultilinearMap (RingHom.id ℤ) (fun _ : Fin 2 ↦ ℝ) ℝ :=
    { toFun := fun u ↦ A (u 0) * A (u 1)
      map_update_add' := fun {dec} v i x y ↦ by
        have hdec : dec = instDecidableEqFin 2 := Subsingleton.elim _ _; subst hdec
        fin_cases i <;> simp [map_add, add_mul, mul_add]
      map_update_smul' := fun {dec} v i n x ↦ by
        have hdec : dec = instDecidableEqFin 2 := Subsingleton.elim _ _; subst hdec
        fin_cases i <;> dsimp only <;>
          simp only [Fin.zero_eta, Fin.mk_one, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), RingHom.id_apply] <;>
          rw [map_zsmul] <;> simp [zsmul_eq_mul] <;> ring }
  let f : ℝ → ℝ := B.evalDiag
  refine ⟨f, ?_, fun x ↦ mul_self_nonneg (A x), ?_⟩
  · intro x h; rw [← TauCeti.fwdDiffList_replicate, ← List.ofFn_const]
    exact B.fwdDiffList_ofFn_evalDiag_eq_zero_of_lt (by simp) _ x
  · intro hcont
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) 1 zero_lt_one
    apply hnot
    refine A.continuous_of_bddAbove_on_open (U := Metric.ball 0 δ) Metric.isOpen_ball
      (Metric.nonempty_ball.mpr hδ) ⟨1, fun y hy ↦ ?_⟩
    have hf0 : f 0 = 0 := by simp [f, B, map_zero]
    have hlt : |f y - f 0| < 1 := by simpa [Real.dist_eq] using hball hy
    rw [hf0, sub_zero] at hlt
    have hsq : A y * A y < 1 := by
      have h1 : f y < 1 := (le_abs_self (f y)).trans_lt hlt; simpa [f, B] using h1
    nlinarith

end Witnesses

end Real
