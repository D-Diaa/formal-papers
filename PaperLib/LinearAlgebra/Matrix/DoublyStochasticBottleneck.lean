module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import PaperLib.Combinatorics.Hall.Permutation
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Quantitative Bottleneck Assignments for Doubly Stochastic Matrices

Every $N \times N$ doubly stochastic matrix ($N \ge 1$) lies in the convex hull of the $N!$
permutation matrices (Birkhoff–von Neumann theorem), yielding an elementary pigeonhole diagonal
threshold of $1 / N!$. Because the doubly stochastic polytope lies in an affine subspace of
dimension $(N - 1)^2$, Carathéodory's theorem reduces the convex support to at most
$(N - 1)^2 + 1$ permutation matrices and raises the uniform threshold to $1 / ((N - 1)^2 + 1)$.

Using Hall's marriage theorem for permutations, this module establishes the exact optimal
bottleneck threshold
$$2 \alpha(N) = \frac{1}{(\lfloor N / 2 \rfloor + 1)(N - \lfloor N / 2 \rfloor)}, \qquad
\alpha(N) = \frac{1}{2 (\lfloor N / 2 \rfloor + 1)(N - \lfloor N / 2 \rfloor)},$$
proving that every doubly stochastic matrix $B$ on a nonempty finite type `n` of cardinality $N$
admits a permutation $\pi \in \mathrm{Equiv.Perm}\,n$ with $2 \alpha(N) \le B_{i, \pi(i)}$ for
all $i : n$, and applying this to the empirical frequency matrix of any nonempty finite
permutation family. For every $N \ge 1$, an explicit family of
$(\lfloor N / 2 \rfloor + 1)(N - \lfloor N / 2 \rfloor)$ permutations on `Fin N` realizes a
$2 \times 2$ block doubly stochastic matrix showing optimality of $2 \alpha(N)$.

## Main declarations

- `Matrix.bistochasticAlpha`, `Matrix.pigeonholeAlpha`, `Matrix.caratheodoryAlpha`:
  sharp Hall, pigeonhole, and Carathéodory bottleneck constants and their ordering.
- `Matrix.exists_finset_card_le_convex_permMatrix_of_mem_doublyStochastic`,
  `Matrix.exists_perm_one_div_one_add_sq_sub_one_le`,
  `Matrix.exists_perm_two_mul_caratheodoryAlpha_le`:
  Birkhoff–Carathéodory convex-support bound and $1 / ((N - 1)^2 + 1)$ diagonal threshold.
- `Matrix.exists_perm_two_mul_bistochasticAlpha_le`,
  `Matrix.exists_permMatrix_two_mul_bistochasticAlpha_le`,
  `Matrix.not_forall_exists_perm_two_mul_bistochasticAlpha_lt`:
  sharp Hall–marriage bottleneck theorem and strict-inequality counterexample on `Fin 2`.
- `Matrix.permFreqMatrix`, `Matrix.permMatchCount`,
  `Matrix.exists_perm_two_mul_card_mul_bistochasticAlpha_le_permMatchCount`,
  `Matrix.exists_perm_card_filter_ne_le`:
  empirical frequency matrix and coordinatewise matching theorem for finite permutation families.
- `Matrix.extremalDoublyStochastic`, `Matrix.extremalPermFamily`,
  `Matrix.permFreqMatrix_extremalPermFamily`,
  `Matrix.extremalDoublyStochastic_mem_doublyStochastic`,
  `Matrix.exists_extremalDoublyStochastic_eq`,
  `Matrix.exists_permMatchCount_extremalPermFamily_eq`,
  `Matrix.exists_permMatchCount_extremalPermFamily_eq_bound`,
  `Matrix.extremalDoublyStochastic_fin3_bottleneck_witness`:
  block-extremal doubly stochastic matrices, explicit realizing permutation families for all
  $N \ge 1$, and concrete sharpness witness on `Fin 3`.
-/

public section

open Finset

namespace Matrix

/-! ### Bottleneck threshold constants -/

section Constants

/-- Half of the sharp bottleneck threshold for $N \times N$ doubly stochastic matrices:
$\alpha(N) = \frac{1}{2 (\lfloor N / 2 \rfloor + 1)(N - \lfloor N / 2 \rfloor)}$. -/
noncomputable def bistochasticAlpha (N : ℕ) : ℝ :=
  1 / (2 * (((N / 2 + 1) * (N - N / 2) : ℕ) : ℝ))

theorem bistochasticAlpha_def (N : ℕ) :
    bistochasticAlpha N = 1 / (2 * (((N / 2 + 1) * (N - N / 2) : ℕ) : ℝ)) := by rfl

private lemma bistochasticDenom_pos {N : ℕ} (hN : 0 < N) : 0 < (N / 2 + 1) * (N - N / 2) :=
  Nat.mul_pos (Nat.succ_pos _) (by omega)

/-- For $N \ge 1$, the sharp bottleneck constant $\alpha(N)$ is strictly positive. -/
theorem bistochasticAlpha_pos {N : ℕ} (hN : 0 < N) : 0 < bistochasticAlpha N := by
  rw [bistochasticAlpha_def]
  have hpos : (0 : ℝ) < (((N / 2 + 1) * (N - N / 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (bistochasticDenom_pos hN)
  positivity

/-- Closed form of `bistochasticAlpha` at an even dimension $N = 2 m$. -/
theorem bistochasticAlpha_of_even (m : ℕ) :
    bistochasticAlpha (2 * m) = 1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
  rw [bistochasticAlpha_def, show (2 * m) / 2 = m by omega, show 2 * m - m = m by omega]
  push_cast; ring

/-- Closed form of `bistochasticAlpha` at an odd dimension $N = 2 m + 1$. -/
theorem bistochasticAlpha_of_odd (m : ℕ) :
    bistochasticAlpha (2 * m + 1) = 1 / (2 * ((m : ℝ) + 1) ^ 2) := by
  rw [bistochasticAlpha_def, show (2 * m + 1) / 2 = m by omega,
    show 2 * m + 1 - m = m + 1 by omega]
  push_cast; ring

/-- Twice the sharp bottleneck constant equals the reciprocal of
$(\lfloor N / 2 \rfloor + 1)(N - \lfloor N / 2 \rfloor)$. -/
theorem two_mul_bistochasticAlpha_eq_inv (N : ℕ) :
    2 * bistochasticAlpha N = (((N / 2 + 1) * (N - N / 2) : ℕ) : ℝ)⁻¹ := by
  rw [bistochasticAlpha_def]; ring

/-- For $N \ge 1$, the bottleneck threshold $2 \alpha(N)$ is strictly positive. -/
theorem two_mul_bistochasticAlpha_pos {N : ℕ} (hN : 0 < N) : 0 < 2 * bistochasticAlpha N :=
  mul_pos two_pos (bistochasticAlpha_pos hN)

/-- The bottleneck threshold $2 \alpha(N)$ never exceeds $1$. -/
theorem two_mul_bistochasticAlpha_le_one (N : ℕ) : 2 * bistochasticAlpha N ≤ 1 := by
  rw [two_mul_bistochasticAlpha_eq_inv]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast bistochasticDenom_pos hN)

/-- Half of the elementary Birkhoff–pigeonhole bottleneck threshold:
$\alpha_{\mathrm{pig}}(N) = \frac{1}{2 N!}$. -/
noncomputable def pigeonholeAlpha (N : ℕ) : ℝ := 1 / (2 * (N.factorial : ℝ))

theorem pigeonholeAlpha_def (N : ℕ) : pigeonholeAlpha N = 1 / (2 * (N.factorial : ℝ)) := by rfl

/-- The pigeonhole bottleneck constant is strictly positive for every $N \in \mathbb{N}$. -/
theorem pigeonholeAlpha_pos (N : ℕ) : 0 < pigeonholeAlpha N := by
  rw [pigeonholeAlpha_def]
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  positivity

private lemma sq_le_factorial_of_four_le {N : ℕ} (hN : 4 ≤ N) : N * N ≤ N.factorial := by
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    exact (Nat.mul_le_mul_left (k + 1) (by nlinarith)).trans (Nat.mul_le_mul_left (k + 1) ih)

private lemma bistochasticDenom_le_factorial {N : ℕ} (hN : 0 < N) :
    (N / 2 + 1) * (N - N / 2) ≤ N.factorial := by
  by_cases h4 : 4 ≤ N
  · exact (Nat.mul_le_mul (by omega) (Nat.sub_le N (N / 2))).trans (sq_le_factorial_of_four_le h4)
  · interval_cases N <;> decide

/-- For $N \ge 1$, the Hall threshold dominates the pigeonhole threshold:
$\alpha_{\mathrm{pig}}(N) \le \alpha(N)$. -/
theorem pigeonholeAlpha_le_bistochasticAlpha {N : ℕ} (hN : 0 < N) :
    pigeonholeAlpha N ≤ bistochasticAlpha N := by
  rw [pigeonholeAlpha_def, bistochasticAlpha_def]
  have hpos : (0 : ℝ) < (((N / 2 + 1) * (N - N / 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (bistochasticDenom_pos hN)
  have hnat : (((N / 2 + 1) * (N - N / 2) : ℕ) : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast bistochasticDenom_le_factorial hN
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Half of the Birkhoff–Carathéodory bottleneck threshold:
$\alpha_{\mathrm{Car}}(N) = \frac{1}{2 ((N - 1)^2 + 1)}$. -/
noncomputable def caratheodoryAlpha (N : ℕ) : ℝ := 1 / (2 * ((((N - 1) ^ 2 + 1 : ℕ) : ℝ)))

theorem caratheodoryAlpha_def (N : ℕ) :
    caratheodoryAlpha N = 1 / (2 * ((((N - 1) ^ 2 + 1 : ℕ) : ℝ))) := by rfl

/-- The Carathéodory bottleneck constant is strictly positive for every $N \in \mathbb{N}$. -/
theorem caratheodoryAlpha_pos (N : ℕ) : 0 < caratheodoryAlpha N := by
  rw [caratheodoryAlpha_def]
  have hpos : (0 : ℝ) < ((((N - 1) ^ 2 + 1 : ℕ) : ℝ)) := Nat.cast_pos.mpr (Nat.succ_pos _)
  positivity

/-- Twice the Carathéodory constant equals $1 / ((N - 1)^2 + 1)$. -/
theorem two_mul_caratheodoryAlpha_eq_div (N : ℕ) :
    2 * caratheodoryAlpha N = 1 / ((((N - 1) ^ 2 + 1 : ℕ) : ℝ)) := by
  rw [caratheodoryAlpha_def]; ring

private lemma bistochasticDenom_le_caratheodoryDenom {N : ℕ} (hN : 0 < N) :
    (N / 2 + 1) * (N - N / 2) ≤ (N - 1) ^ 2 + 1 := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · have h2m : 1 ≤ 2 * m := by omega
    rw [show (2 * m) / 2 = m by omega, show 2 * m - m = m by omega]
    zify [h2m]; nlinarith
  · rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 - m = m + 1 by omega,
      show 2 * m + 1 - 1 = 2 * m by omega]
    nlinarith

/-- For $N \ge 1$, the Hall threshold dominates the Carathéodory threshold:
$\alpha_{\mathrm{Car}}(N) \le \alpha(N)$. -/
theorem caratheodoryAlpha_le_bistochasticAlpha {N : ℕ} (hN : 0 < N) :
    caratheodoryAlpha N ≤ bistochasticAlpha N := by
  rw [caratheodoryAlpha_def, bistochasticAlpha_def]
  have hpos : (0 : ℝ) < (((N / 2 + 1) * (N - N / 2) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (bistochasticDenom_pos hN)
  have hnat : (((N / 2 + 1) * (N - N / 2) : ℕ) : ℝ) ≤ ((((N - 1) ^ 2 + 1 : ℕ) : ℝ)) := by
    exact_mod_cast bistochasticDenom_le_caratheodoryDenom hN
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

end Constants

/-! ### Birkhoff–Carathéodory convex-support bound -/

section BirkhoffCaratheodory

private def zeroMarginSubmodule (n : Type*) [Fintype n] : Submodule ℝ (Matrix n n ℝ) where
  carrier := {A | (∀ i, ∑ j, A i j = 0) ∧ (∀ j, ∑ i, A i j = 0)}
  add_mem' {A B} hA hB :=
    ⟨fun i ↦ by simp [Finset.sum_add_distrib, hA.1 i, hB.1 i],
      fun j ↦ by simp [Finset.sum_add_distrib, hA.2 j, hB.2 j]⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' c {A} hA :=
    ⟨fun i ↦ by simp [← Finset.mul_sum, hA.1 i], fun j ↦ by simp [← Finset.mul_sum, hA.2 j]⟩

private lemma finrank_zeroMarginSubmodule_le {n : Type*} [Fintype n] [Nonempty n] :
    Module.finrank ℝ (zeroMarginSubmodule n) ≤ (Fintype.card n - 1) ^ 2 := by
  classical
  let i₀ : n := Classical.arbitrary n
  let proj : zeroMarginSubmodule n →ₗ[ℝ] ({i : n // i ≠ i₀} × {j : n // j ≠ i₀} → ℝ) :=
    { toFun := fun A p ↦ A.1 p.1.1 p.2.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hproj_inj : Function.Injective proj := by
    intro A B hAB
    ext i j
    have hD : A.1 - B.1 ∈ zeroMarginSubmodule n := Submodule.sub_mem _ A.2 B.2
    have hDoff : ∀ a : n, a ≠ i₀ → ∀ b : n, b ≠ i₀ → (A.1 - B.1) a b = 0 :=
      fun a ha b hb ↦ sub_eq_zero.mpr (congr_fun hAB (⟨a, ha⟩, ⟨b, hb⟩))
    have hDcol : ∀ a : n, a ≠ i₀ → (A.1 - B.1) a i₀ = 0 := fun a ha ↦ by
      have hrow := hD.1 a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        Finset.sum_eq_zero fun b hb ↦ hDoff a ha b (Finset.ne_of_mem_erase hb)] at hrow
      linarith
    have hDrow : ∀ b : n, b ≠ i₀ → (A.1 - B.1) i₀ b = 0 := fun b hb ↦ by
      have hcol := hD.2 b
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        Finset.sum_eq_zero fun a ha ↦ hDoff a (Finset.ne_of_mem_erase ha) b hb] at hcol
      linarith
    have hD00 : (A.1 - B.1) i₀ i₀ = 0 := by
      have hrow := hD.1 i₀
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        Finset.sum_eq_zero fun b hb ↦ hDrow b (Finset.ne_of_mem_erase hb)] at hrow
      linarith
    refine sub_eq_zero.mp ?_
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · subst hi hj; exact hD00
    · subst hi; exact hDrow j hj
    · subst hj; exact hDcol i hi
    · exact hDoff i hi j hj
  have hle := LinearMap.finrank_le_finrank_of_injective hproj_inj
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, ← sq] at hle
  exact hle

/-- **Birkhoff–Carathéodory theorem**: every doubly stochastic matrix on a nonempty finite index
type `n` of cardinality $N$ is a strictly positive convex combination of at most
$(N - 1)^2 + 1$ permutation matrices. -/
theorem exists_finset_card_le_convex_permMatrix_of_mem_doublyStochastic {n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] {B : Matrix n n ℝ}
    (hB : B ∈ doublyStochastic ℝ n) :
    ∃ (s : Finset (Equiv.Perm n)) (w : Equiv.Perm n → ℝ),
      s.card ≤ (Fintype.card n - 1) ^ 2 + 1 ∧
      (∀ σ ∈ s, 0 < w σ) ∧
      ∑ σ ∈ s, w σ = 1 ∧
      ∑ σ ∈ s, w σ • σ.permMatrix ℝ = B := by
  classical
  have hBhull : B ∈ convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm n} := by
    rw [← doublyStochastic_eq_convexHull_permMatrix]; exact hB
  obtain ⟨ι, _, z, u, hz_range, hz_ind, hu_pos, hu_sum, hu_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hBhull
  have hvec_le : vectorSpan ℝ (Set.range z) ≤ zeroMarginSubmodule n := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨σ, rfl⟩ := hz_range hx
    obtain ⟨τ, rfl⟩ := hz_range hy
    have hσ : σ.permMatrix ℝ ∈ doublyStochastic ℝ n := permMatrix_mem_doublyStochastic
    have hτ : τ.permMatrix ℝ ∈ doublyStochastic ℝ n := permMatrix_mem_doublyStochastic
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [vsub_eq_sub, Matrix.sub_apply, Finset.sum_sub_distrib,
        sum_row_of_mem_doublyStochastic hσ, sum_row_of_mem_doublyStochastic hτ, sub_self]
    · simp only [vsub_eq_sub, Matrix.sub_apply, Finset.sum_sub_distrib,
        sum_col_of_mem_doublyStochastic hσ, sum_col_of_mem_doublyStochastic hτ, sub_self]
  have hcard_le : Fintype.card ι ≤ (Fintype.card n - 1) ^ 2 + 1 :=
    (hz_ind.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_mono hvec_le) 1)).trans
      (Nat.add_le_add_right finrank_zeroMarginSubmodule_le 1)
  choose p hp using fun a : ι ↦ hz_range ⟨a, rfl⟩
  have hp_inj : Function.Injective p := fun a b hab ↦
    hz_ind.injective (by rw [← hp a, ← hp b, hab])
  let s : Finset (Equiv.Perm n) := Finset.univ.image p
  let w : Equiv.Perm n → ℝ := fun σ ↦ if h : ∃ a : ι, p a = σ then u h.choose else 0
  have hw_apply : ∀ a : ι, w (p a) = u a := fun a ↦ by
    have hex : ∃ b : ι, p b = p a := ⟨a, rfl⟩
    simp only [w, hex, ↓reduceDIte, hp_inj hex.choose_spec]
  refine ⟨s, w, ?_, ?_, ?_, ?_⟩
  · simpa only [s, Finset.card_image_of_injective _ hp_inj, Finset.card_univ] using hcard_le
  · intro σ hσ
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hσ
    rw [hw_apply a]; exact hu_pos a
  · rw [Finset.sum_image (fun a _ b _ hab ↦ hp_inj hab)]; simpa only [hw_apply] using hu_sum
  · rw [Finset.sum_image (fun a _ b _ hab ↦ hp_inj hab)]; simpa only [hw_apply, hp] using hu_comb

/-- **Carathéodory bottleneck bound**: every doubly stochastic matrix on a nonempty finite index
type `n` of cardinality $N$ admits a permutation diagonal with all entries at least
$1 / ((N - 1)^2 + 1)$. -/
theorem exists_perm_one_div_one_add_sq_sub_one_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {B : Matrix n n ℝ} (hB : B ∈ doublyStochastic ℝ n) :
    ∃ π : Equiv.Perm n,
      ∀ i : n, (1 : ℝ) / (((Fintype.card n - 1) ^ 2 + 1 : ℕ) : ℝ) ≤ B i (π i) := by
  obtain ⟨s, w, hscard, hwpos, hwsum, hwcomb⟩ :=
    exists_finset_card_le_convex_permMatrix_of_mem_doublyStochastic hB
  have hsne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hwsum
    exact zero_ne_one hwsum
  obtain ⟨π, hπs, hπmax⟩ := s.exists_max_image w hsne
  refine ⟨π, fun i ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (s.card : ℝ) * w π :=
    calc
      (1 : ℝ) = ∑ σ ∈ s, w σ := hwsum.symm
      _ ≤ ∑ _σ ∈ s, w π := Finset.sum_le_sum fun σ hσ ↦ hπmax σ hσ
      _ = (s.card : ℝ) * w π := by simp
  have h2 : (1 : ℝ) ≤ (((Fintype.card n - 1) ^ 2 + 1 : ℕ) : ℝ) * w π :=
    h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hscard) (hwpos π hπs).le)
  have hw_lb : (1 : ℝ) / (((Fintype.card n - 1) ^ 2 + 1 : ℕ) : ℝ) ≤ w π := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]; linarith
  rw [← hwcomb]
  exact hw_lb.trans (weight_le_sum_permMatrix s w (fun τ hτ ↦ (hwpos τ hτ).le) hπs i)

/-- Carathéodory bottleneck bound expressed in terms of `caratheodoryAlpha`. -/
theorem exists_perm_two_mul_caratheodoryAlpha_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {B : Matrix n n ℝ} (hB : B ∈ doublyStochastic ℝ n) :
    ∃ π : Equiv.Perm n, ∀ i : n, 2 * caratheodoryAlpha (Fintype.card n) ≤ B i (π i) := by
  simpa only [two_mul_caratheodoryAlpha_eq_div] using exists_perm_one_div_one_add_sq_sub_one_le hB

end BirkhoffCaratheodory

/-! ### Sharp Hall–marriage doubly stochastic bottleneck theorem -/

section HallBottleneck

private lemma mul_sub_add_one_le_bistochasticDenom {N s : ℕ} (hsN : s ≤ N) :
    s * (N - s + 1) ≤ (N / 2 + 1) * (N - N / 2) := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · rw [show (2 * m) / 2 = m by omega, show 2 * m - m = m by omega]
    by_cases hsm : s ≤ m <;> (zify [hsN]; nlinarith)
  · rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 - m = m + 1 by omega]
    zify [hsN]
    nlinarith [sq_nonneg ((s : ℤ) - (m : ℤ) - 1)]

private lemma mul_sub_le_mul_bistochasticDenom {N s r : ℕ} (hrs : r < s) (hsN : s ≤ N) :
    s * (N - r) ≤ (s - r) * ((N / 2 + 1) * (N - N / 2)) := by
  have hsplit : N - r = (s - r) + (N - s) := by omega
  calc
    s * (N - r) = s * (s - r) + s * (N - s) := by rw [hsplit, Nat.mul_add]
    _ ≤ (s - r) * s + (s - r) * (s * (N - s)) := by
      have h1 : s * (s - r) = (s - r) * s := Nat.mul_comm _ _
      have h2 : s * (N - s) ≤ (s - r) * (s * (N - s)) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    _ = (s - r) * (s * (N - s + 1)) := by ring
    _ ≤ (s - r) * ((N / 2 + 1) * (N - N / 2)) :=
      Nat.mul_le_mul_left (s - r) (mul_sub_add_one_le_bistochasticDenom hsN)

/-- **Sharp Hall–marriage bottleneck theorem for doubly stochastic matrices**: every doubly
stochastic matrix $B$ on a nonempty finite index type `n` of cardinality $N$ admits a permutation
$\pi \in \mathrm{Equiv.Perm}\,n$ such that $2 \alpha(N) \le B_{i, \pi(i)}$ for every $i : n$. -/
theorem exists_perm_two_mul_bistochasticAlpha_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {B : Matrix n n ℝ} (hB : B ∈ doublyStochastic ℝ n) :
    ∃ π : Equiv.Perm n, ∀ i : n, 2 * bistochasticAlpha (Fintype.card n) ≤ B i (π i) := by
  classical
  set N := Fintype.card n
  set t := 2 * bistochasticAlpha N
  have hNpos : 0 < N := Fintype.card_pos
  refine (Equiv.Perm.all_card_le_filter_card_iff_exists (fun i j : n ↦ t ≤ B i j)).mp ?_
  intro S
  set T : Finset n := Finset.univ.filter fun j ↦ ∃ i ∈ S, t ≤ B i j
  by_contra hlt
  push Not at hlt
  set s := S.card
  set r := T.card
  have hsN : s ≤ N := Finset.card_le_univ S
  have hTc_card : (Finset.univ \ T).card = N - r := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hsum_row : ∑ i ∈ S, ∑ j : n, B i j = (s : ℝ) := by
    simp [sum_row_of_mem_doublyStochastic hB, s]
  have hsum_ST : ∑ i ∈ S, ∑ j ∈ T, B i j ≤ (r : ℝ) :=
    calc
      ∑ i ∈ S, ∑ j ∈ T, B i j = ∑ j ∈ T, ∑ i ∈ S, B i j := Finset.sum_comm
      _ ≤ ∑ j ∈ T, ∑ i : n, B i j :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun i _ _ ↦ nonneg_of_mem_doublyStochastic hB
      _ = (r : ℝ) := by simp [sum_col_of_mem_doublyStochastic hB, r]
  have hsum_split :
      ∑ i ∈ S, ∑ j : n, B i j =
        (∑ i ∈ S, ∑ j ∈ T, B i j) + ∑ i ∈ S, ∑ j ∈ Finset.univ \ T, B i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ T)]; ring
  have hub : ∑ i ∈ S, ∑ j ∈ Finset.univ \ T, B i j < (s : ℝ) * ((N - r : ℕ) : ℝ) * t := by
    have hlt_inner : ∀ i ∈ S, ∑ j ∈ Finset.univ \ T, B i j < ((N - r : ℕ) : ℝ) * t := fun i hi ↦ by
      have hstrict : ∑ j ∈ Finset.univ \ T, B i j < ∑ _j ∈ Finset.univ \ T, t := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun j hj ↦ ?_
        have hjT : j ∉ T := (Finset.mem_sdiff.mp hj).2
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
          not_le] at hjT
        exact hjT i hi
      simpa only [Finset.sum_const, nsmul_eq_mul, hTc_card] using hstrict
    calc
      ∑ i ∈ S, ∑ j ∈ Finset.univ \ T, B i j < ∑ _i ∈ S, ((N - r : ℕ) : ℝ) * t :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hlt_inner
      _ = (s : ℝ) * ((N - r : ℕ) : ℝ) * t := by simp [s, mul_assoc]
  have hnat_bound :
      ((s : ℝ) * ((N - r : ℕ) : ℝ)) ≤
        (((s - r : ℕ) : ℝ) * (((N / 2 + 1) * (N - N / 2) : ℕ) : ℝ)) := by
    exact_mod_cast mul_sub_le_mul_bistochasticDenom hlt hsN
  have hupper : (s : ℝ) * ((N - r : ℕ) : ℝ) * t ≤ (s : ℝ) - (r : ℝ) := by
    rw [show t = (((N / 2 + 1) * (N - N / 2) : ℕ) : ℝ)⁻¹ from two_mul_bistochasticAlpha_eq_inv N,
      ← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr (bistochasticDenom_pos hNpos))]
    simpa only [Nat.cast_sub hlt.le] using hnat_bound
  linarith

/-- Entrywise dominance form of `Matrix.exists_perm_two_mul_bistochasticAlpha_le`: every doubly
stochastic matrix $B$ on a nonempty finite type `n` satisfies
$((2 \alpha(|n|)) \cdot P_\pi)_{i, j} \le B_{i, j}$ for all $i, j : n$ and some
$\pi \in \mathrm{Equiv.Perm}\,n$. -/
theorem exists_permMatrix_two_mul_bistochasticAlpha_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {B : Matrix n n ℝ} (hB : B ∈ doublyStochastic ℝ n) :
    ∃ π : Equiv.Perm n, ∀ i j : n,
      ((2 * bistochasticAlpha (Fintype.card n)) • π.permMatrix ℝ) i j ≤ B i j := by
  obtain ⟨π, hπ⟩ := exists_perm_two_mul_bistochasticAlpha_le hB
  refine ⟨π, fun i j ↦ ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_toPEquiv_apply]
  by_cases hij : π i = j
  · subst hij; simpa only [Pi.single_eq_same, mul_one] using hπ i
  · rw [Pi.single_eq_of_ne' hij, mul_zero]; exact nonneg_of_mem_doublyStochastic hB

/-- Sharpness of the non-strict inequality in `Matrix.exists_perm_two_mul_bistochasticAlpha_le`:
for the uniform $2 \times 2$ doubly stochastic matrix with all entries $1 / 2 = 2 \alpha(2)$,
no permutation achieves strict inequality $2 \alpha(2) < B_{i, \pi(i)}$ for all $i$. -/
theorem not_forall_exists_perm_two_mul_bistochasticAlpha_lt :
    ¬ ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B ∈ doublyStochastic ℝ (Fin 2) →
      ∃ π : Equiv.Perm (Fin 2), ∀ i : Fin 2, 2 * bistochasticAlpha 2 < B i (π i) := by
  intro hall
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  have hB : B ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ ↦ by norm_num [B], fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [B]
  obtain ⟨π, hπ⟩ := hall B hB
  have h0 := hπ 0
  rw [show 2 * bistochasticAlpha 2 = (1 / 2 : ℝ) by
    rw [two_mul_bistochasticAlpha_eq_inv]; norm_num] at h0
  exact lt_irrefl (1 / 2 : ℝ) h0

end HallBottleneck

/-! ### Finite permutation-family matching theorem -/

section PermutationFamily

/-- The empirical frequency matrix of a finite family of permutations $\sigma : \iota \to S_n$,
defined by $|\iota|^{-1} \sum_{\omega \in \iota} P_{\sigma(\omega)}$. -/
noncomputable def permFreqMatrix {ι n : Type*} [Fintype ι] [DecidableEq n]
    (σ : ι → Equiv.Perm n) : Matrix n n ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) • ∑ ω : ι, (σ ω).permMatrix ℝ

theorem permFreqMatrix_def {ι n : Type*} [Fintype ι] [DecidableEq n] (σ : ι → Equiv.Perm n) :
    permFreqMatrix σ = ((Fintype.card ι : ℝ)⁻¹) • ∑ ω : ι, (σ ω).permMatrix ℝ := by rfl

@[simp, grind =]
theorem permFreqMatrix_apply {ι n : Type*} [Fintype ι] [DecidableEq n]
    (σ : ι → Equiv.Perm n) (i j : n) :
    permFreqMatrix σ i j =
      ((Finset.univ.filter fun ω : ι ↦ σ ω i = j).card : ℝ) / (Fintype.card ι : ℝ) := by
  rw [permFreqMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, inv_mul_eq_div]
  congr 1
  have hterm : ∀ ω : ι, (σ ω).permMatrix ℝ i j = if σ ω i = j then (1 : ℝ) else 0 := fun ω ↦ by
    simp only [PEquiv.toMatrix_toPEquiv_apply]
    by_cases h : σ ω i = j
    · subst h; simp
    · simp [h]
  simp only [hterm, Finset.sum_boole]

/-- For any nonempty finite index type `ι`, the empirical frequency matrix of a permutation family
is doubly stochastic. -/
theorem permFreqMatrix_mem_doublyStochastic {ι n : Type*} [Fintype ι] [Nonempty ι]
    [Fintype n] [DecidableEq n] (σ : ι → Equiv.Perm n) :
    permFreqMatrix σ ∈ doublyStochastic ℝ n := by
  rw [mem_doublyStochastic_iff_sum]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun i j ↦ by rw [permFreqMatrix_apply]; positivity, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [permFreqMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [sum_row_of_mem_doublyStochastic (permMatrix_mem_doublyStochastic (R := ℝ)),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard]
  · simp only [permFreqMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [sum_col_of_mem_doublyStochastic (permMatrix_mem_doublyStochastic (R := ℝ)),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard]

/-- The number of indices $\omega \in \iota$ where the permutation $\sigma_\omega$ agrees with
$\pi$ at coordinate $j$. -/
def permMatchCount {ι n : Type*} [Fintype ι] [DecidableEq n]
    (σ : ι → Equiv.Perm n) (π : Equiv.Perm n) (j : n) : ℕ :=
  (Finset.univ.filter fun ω : ι ↦ σ ω j = π j).card

theorem permMatchCount_def {ι n : Type*} [Fintype ι] [DecidableEq n]
    (σ : ι → Equiv.Perm n) (π : Equiv.Perm n) :
    permMatchCount σ π = fun j ↦ (Finset.univ.filter fun ω : ι ↦ σ ω j = π j).card := by rfl

@[simp, grind =]
theorem permMatchCount_apply {ι n : Type*} [Fintype ι] [DecidableEq n]
    (σ : ι → Equiv.Perm n) (π : Equiv.Perm n) (j : n) :
    permMatchCount σ π j = (Finset.univ.filter fun ω : ι ↦ σ ω j = π j).card := by rfl

theorem permFreqMatrix_apply_eq_permMatchCount_div {ι n : Type*} [Fintype ι] [DecidableEq n]
    (σ : ι → Equiv.Perm n) (π : Equiv.Perm n) (j : n) :
    permFreqMatrix σ j (π j) = (permMatchCount σ π j : ℝ) / (Fintype.card ι : ℝ) := by
  simp only [permFreqMatrix_apply, permMatchCount_apply]

/-- **Permutation-family matching theorem**: for every nonempty finite family of permutations
$(\sigma_\omega)_{\omega \in \iota}$ on a nonempty finite type `n`, there exists a permutation
$\pi \in \mathrm{Equiv.Perm}\,n$ agreeing with at least $2 |\iota| \alpha(|n|)$ members of the
family at every coordinate $j : n$. -/
theorem exists_perm_two_mul_card_mul_bistochasticAlpha_le_permMatchCount {ι n : Type*}
    [Fintype ι] [Nonempty ι] [Fintype n] [DecidableEq n] [Nonempty n]
    (σ : ι → Equiv.Perm n) :
    ∃ π : Equiv.Perm n, ∀ j : n,
      2 * (Fintype.card ι : ℝ) * bistochasticAlpha (Fintype.card n) ≤
        (permMatchCount σ π j : ℝ) := by
  obtain ⟨π, hπ⟩ := exists_perm_two_mul_bistochasticAlpha_le (permFreqMatrix_mem_doublyStochastic σ)
  refine ⟨π, fun j ↦ ?_⟩
  have hj := hπ j
  rw [permFreqMatrix_apply_eq_permMatchCount_div] at hj
  have hmul := (le_div_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)))).mp hj
  linarith

/-- Mismatch upper-bound form of
`Matrix.exists_perm_two_mul_card_mul_bistochasticAlpha_le_permMatchCount`: there exists
$\pi \in \mathrm{Equiv.Perm}\,n$ disagreeing with at most $|\iota| (1 - 2 \alpha(|n|))$ members
of the family at every coordinate $j : n$. -/
theorem exists_perm_card_filter_ne_le {ι n : Type*} [Fintype ι] [Nonempty ι]
    [Fintype n] [DecidableEq n] [Nonempty n] (σ : ι → Equiv.Perm n) :
    ∃ π : Equiv.Perm n, ∀ j : n,
      ((Finset.univ.filter fun ω : ι ↦ σ ω j ≠ π j).card : ℝ) ≤
        (Fintype.card ι : ℝ) * (1 - 2 * bistochasticAlpha (Fintype.card n)) := by
  obtain ⟨π, hπ⟩ := exists_perm_two_mul_card_mul_bistochasticAlpha_le_permMatchCount σ
  refine ⟨π, fun j ↦ ?_⟩
  have hpart :
      (permMatchCount σ π j : ℝ) +
        ((Finset.univ.filter fun ω : ι ↦ σ ω j ≠ π j).card : ℝ) = (Fintype.card ι : ℝ) := by
    rw [permMatchCount_apply]
    exact_mod_cast (by
      simpa only [Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
          (fun ω : ι ↦ σ ω j = π j) :
      (Finset.univ.filter fun ω : ι ↦ σ ω j = π j).card +
        (Finset.univ.filter fun ω : ι ↦ σ ω j ≠ π j).card = Fintype.card ι)
  have hj := hπ j
  linarith

end PermutationFamily

/-! ### Block-extremal doubly stochastic matrices and explicit sharpness families -/

section ExtremalSharpness

/-- The $2 \times 2$ block extremal doubly stochastic matrix of order $N$, with blocks
$R_1 = \{i < s\}$, $R_2 = \{i \ge s\}$ and $C_1 = \{j < s - 1\}$, $C_2 = \{j \ge s - 1\}$ where
$s = N - \lfloor N / 2 \rfloor$ and $q = \lfloor N / 2 \rfloor + 1$, having entries $1 / s$ on
$R_1 \times C_1$, $1 / (s q) = 2 \alpha(N)$ on $R_1 \times C_2$, $0$ on $R_2 \times C_1$, and
$1 / q$ on $R_2 \times C_2$. -/
noncomputable def extremalDoublyStochastic (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < N - N / 2 then
      if j.1 < N - N / 2 - 1 then ((N - N / 2 : ℕ) : ℝ)⁻¹
      else (((N - N / 2) * (N / 2 + 1) : ℕ) : ℝ)⁻¹
    else if j.1 < N - N / 2 - 1 then 0 else ((N / 2 + 1 : ℕ) : ℝ)⁻¹

theorem extremalDoublyStochastic_def (N : ℕ) :
    extremalDoublyStochastic N =
      Matrix.of fun i j ↦
        if i.1 < N - N / 2 then
          if j.1 < N - N / 2 - 1 then ((N - N / 2 : ℕ) : ℝ)⁻¹
          else (((N - N / 2) * (N / 2 + 1) : ℕ) : ℝ)⁻¹
        else if j.1 < N - N / 2 - 1 then 0 else ((N / 2 + 1 : ℕ) : ℝ)⁻¹ := by rfl

@[simp, grind =]
theorem extremalDoublyStochastic_apply (N : ℕ) (i j : Fin N) :
    extremalDoublyStochastic N i j =
      if i.1 < N - N / 2 then
        if j.1 < N - N / 2 - 1 then ((N - N / 2 : ℕ) : ℝ)⁻¹
        else (((N - N / 2) * (N / 2 + 1) : ℕ) : ℝ)⁻¹
      else if j.1 < N - N / 2 - 1 then 0 else ((N / 2 + 1 : ℕ) : ℝ)⁻¹ := by rfl

private lemma mod_shift_lt {m x y : ℕ} (hx : x < m) (hy : y < m) (hxy : x ≠ y) :
    (x + (m - 1 - y)) % m < m - 1 := by
  by_cases hlt : x + (m - 1 - y) < m
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma mod_unshift_ne {m x y : ℕ} (hx : x < m - 1) (hy : y < m) :
    (x + (y + 1)) % m ≠ y := by
  by_cases hlt : x + (y + 1) < m
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma mod_shift_cancel {m x y : ℕ} (hx : x < m) (hy : y < m) :
    ((x + (m - 1 - y)) % m + (y + 1)) % m = x := by
  rw [Nat.mod_add_mod, show x + (m - 1 - y) + (y + 1) = x + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private lemma mod_unshift_cancel {m x y : ℕ} (hx : x < m) (hy : y < m) :
    ((x + (y + 1)) % m + (m - 1 - y)) % m = x := by
  rw [Nat.mod_add_mod, show x + (y + 1) + (m - 1 - y) = x + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private lemma mod_unshift_eq_iff {m t b k : ℕ} (ht : t < m) (hb : b < m) (hk : k < m) :
    (t + (b + 1)) % m = k ↔ b = (k + (m - 1 - t)) % m := by
  constructor
  · intro h
    rw [← mod_unshift_cancel hb ht, ← show t + (b + 1) = b + (t + 1) by omega, h]
  · intro h
    rw [h, show t + ((k + (m - 1 - t)) % m + 1) = (k + (m - 1 - t)) % m + (t + 1) by omega]
    exact mod_shift_cancel hk ht

private lemma mod_shift_eq_iff {m x y z : ℕ} (hx : x < m) (hy : y < m) (hz : z < m) :
    (x + (m - 1 - y)) % m = z ↔ y = (x + (m - 1 - z)) % m := by
  constructor
  · intro h
    have h1 := mod_shift_cancel hx hy
    rw [h] at h1
    exact (mod_unshift_eq_iff hz hy hx).mp h1
  · intro h
    have h1 := (mod_unshift_eq_iff hz hy hx).mpr h
    rw [← mod_unshift_cancel hz hy, h1]

/-- Explicit family of $(N - \lfloor N / 2 \rfloor)(\lfloor N / 2 \rfloor + 1)$ permutations of
`Fin N` whose empirical frequency matrix equals `extremalDoublyStochastic N`. For
$\omega = (a, b) \in \mathrm{Fin}\,s \times \mathrm{Fin}\,q$ ($s = N - \lfloor N / 2 \rfloor$,
$q = \lfloor N / 2 \rfloor + 1$), the permutation maps $a \mapsto (s - 1) + b$, shifts the
remaining $s - 1$ elements of $\{0, \dots, s - 1\}$ cyclically onto $\{0, \dots, s - 2\}$, and
shifts $\{s, \dots, N - 1\}$ cyclically onto $\{s - 1, \dots, N - 1\} \setminus \{(s - 1) + b\}$. -/
def extremalPermFamily (N : ℕ) [NeZero N]
    (ω : Fin (N - N / 2) × Fin (N / 2 + 1)) : Equiv.Perm (Fin N) :=
  let s := N - N / 2
  let q := N / 2 + 1
  have hN : 0 < N := NeZero.pos N
  have hs1 : 1 ≤ s := by omega
  have hsqN : s - 1 + q = N := by omega
  have ha : ω.1.1 < s := ω.1.2
  have hb : ω.2.1 < q := ω.2.2
  { toFun := fun i ↦
      if hi : i.1 < s then
        if hia : i.1 = ω.1.1 then ⟨s - 1 + ω.2.1, by omega⟩
        else ⟨(i.1 + (s - 1 - ω.1.1)) % s, (mod_shift_lt hi ha hia).trans_le (by omega)⟩
      else
        ⟨s - 1 + (i.1 - s + (ω.2.1 + 1)) % q,
          Nat.add_lt_of_lt_sub' ((Nat.mod_lt _ (by omega)).trans_le (by omega))⟩
    invFun := fun j ↦
      if hj : j.1 < s - 1 then
        ⟨(j.1 + (ω.1.1 + 1)) % s, (Nat.mod_lt _ (by omega)).trans_le (by omega)⟩
      else if hjb : j.1 = s - 1 + ω.2.1 then ⟨ω.1.1, by omega⟩
      else
        ⟨s + ((j.1 - (s - 1)) + (q - 1 - ω.2.1)) % q, by
          have hlt := mod_shift_lt (m := q) (x := j.1 - (s - 1)) (by omega) hb (by omega)
          omega⟩
    left_inv := fun i ↦ by
      ext; dsimp only
      by_cases hi : i.1 < s
      · simp only [hi, ↓reduceDIte]
        by_cases hia : i.1 = ω.1.1
        · simp [hia, show ¬ (s - 1 + ω.2.1 < s - 1) by omega]
        · simp only [hia, ↓reduceDIte, mod_shift_lt hi ha hia]
          exact mod_shift_cancel hi ha
      · simp only [hi, ↓reduceDIte]
        have hnotlt : ¬ (s - 1 + (i.1 - s + (ω.2.1 + 1)) % q < s - 1) := by omega
        have hne : (i.1 - s + (ω.2.1 + 1)) % q ≠ ω.2.1 := mod_unshift_ne (by omega) hb
        have hnotb : s - 1 + (i.1 - s + (ω.2.1 + 1)) % q ≠ s - 1 + ω.2.1 := by omega
        simp only [hnotlt, ↓reduceDIte, hnotb, Nat.add_sub_cancel_left]
        rw [mod_unshift_cancel (by omega) hb]; omega
    right_inv := fun j ↦ by
      ext; dsimp only
      by_cases hj : j.1 < s - 1
      · simp only [hj, ↓reduceDIte]
        have hlt_s : (j.1 + (ω.1.1 + 1)) % s < s := Nat.mod_lt _ (by omega)
        have hne_a : (j.1 + (ω.1.1 + 1)) % s ≠ ω.1.1 := mod_unshift_ne hj ha
        simp only [hlt_s, ↓reduceDIte, hne_a]
        exact mod_unshift_cancel (by omega) ha
      · simp only [hj, ↓reduceDIte]
        by_cases hjb : j.1 = s - 1 + ω.2.1
        · simp only [hjb, ↓reduceDIte, ha]
        · simp only [hjb, ↓reduceDIte]
          have hnotlt : ¬ (s + (j.1 - (s - 1) + (q - 1 - ω.2.1)) % q < s) := by omega
          simp only [hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left]
          rw [mod_shift_cancel (by omega) hb]; omega }

theorem extremalPermFamily_apply_val (N : ℕ) [NeZero N]
    (ω : Fin (N - N / 2) × Fin (N / 2 + 1)) (i : Fin N) :
    (extremalPermFamily N ω i).1 =
      if i.1 < N - N / 2 then
        if i.1 = ω.1.1 then N - N / 2 - 1 + ω.2.1
        else (i.1 + (N - N / 2 - 1 - ω.1.1)) % (N - N / 2)
      else N - N / 2 - 1 + (i.1 - (N - N / 2) + (ω.2.1 + 1)) % (N / 2 + 1) := by
  dsimp only [extremalPermFamily, Equiv.coe_fn_mk]
  split_ifs <;> rfl

theorem extremalPermFamily_symm_apply_val (N : ℕ) [NeZero N]
    (ω : Fin (N - N / 2) × Fin (N / 2 + 1)) (j : Fin N) :
    ((extremalPermFamily N ω).symm j).1 =
      if j.1 < N - N / 2 - 1 then (j.1 + (ω.1.1 + 1)) % (N - N / 2)
      else if j.1 = N - N / 2 - 1 + ω.2.1 then ω.1.1
      else N - N / 2 + ((j.1 - (N - N / 2 - 1)) + (N / 2 - ω.2.1)) % (N / 2 + 1) := by
  dsimp only [extremalPermFamily, Equiv.coe_fn_symm_mk]
  split_ifs <;> rfl

/-- The empirical frequency matrix of `extremalPermFamily N` equals
`extremalDoublyStochastic N`. -/
theorem permFreqMatrix_extremalPermFamily (N : ℕ) [NeZero N] :
    permFreqMatrix (extremalPermFamily N) = extremalDoublyStochastic N := by
  have hN : 0 < N := NeZero.pos N
  have hs_pos : 0 < N - N / 2 := by omega
  have hq_pos : 0 < N / 2 + 1 := by omega
  have hs_ne : ((N - N / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : ((N / 2 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j
  rw [permFreqMatrix_apply, extremalDoublyStochastic_apply, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  by_cases hi : i.1 < N - N / 2 <;> by_cases hj : j.1 < N - N / 2 - 1
  · simp only [hi, hj, ↓reduceIte]
    let a₀ : Fin (N - N / 2) := ⟨(i.1 + (N - N / 2 - 1 - j.1)) % (N - N / 2), Nat.mod_lt _ hs_pos⟩
    have hfilt :
        (Finset.univ.filter fun ω : Fin (N - N / 2) × Fin (N / 2 + 1) ↦
            extremalPermFamily N ω i = j) =
          ({a₀} : Finset (Fin (N - N / 2))) ×ˢ (Finset.univ : Finset (Fin (N / 2 + 1))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, and_true, Fin.ext_iff, extremalPermFamily_apply_val, hi, ↓reduceIte,
        a₀]
      constructor
      · intro h
        by_cases hia : i.1 = a.1
        · simp only [hia, ↓reduceIte] at h; omega
        · simp only [hia, ↓reduceIte] at h
          exact (mod_shift_eq_iff hi a.2 (by omega)).mp h
      · intro ha0
        have hia : i.1 ≠ a.1 := by
          rw [ha0]
          intro heq
          have hshift := (mod_shift_eq_iff (m := N - N / 2) (y := j.1) hi (by omega) hi).mp heq.symm
          have hself : (i.1 + (N - N / 2 - 1 - i.1)) % (N - N / 2) = N - N / 2 - 1 := by
            rw [show i.1 + (N - N / 2 - 1 - i.1) = N - N / 2 - 1 by omega,
              Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [hia, ↓reduceIte]
        exact (mod_shift_eq_iff hi a.2 (by omega)).mpr ha0
    rw [hfilt, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
      Fintype.card_fin]
    push_cast; field_simp
  · simp only [hi, hj, ↓reduceIte]
    let ω₀ : Fin (N - N / 2) × Fin (N / 2 + 1) := (⟨i.1, hi⟩, ⟨j.1 - (N - N / 2 - 1), by omega⟩)
    have hfilt :
        (Finset.univ.filter fun ω : Fin (N - N / 2) × Fin (N / 2 + 1) ↦
            extremalPermFamily N ω i = j) = {ω₀} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff,
        Fin.ext_iff, extremalPermFamily_apply_val, hi, ↓reduceIte, ω₀]
      constructor
      · intro h
        by_cases hia : i.1 = a.1
        · simp only [hia, ↓reduceIte] at h; exact ⟨hia.symm, by omega⟩
        · simp only [hia, ↓reduceIte] at h; have hlt := mod_shift_lt hi a.2 hia; omega
      · rintro ⟨ha, hb⟩; simp only [ha, ↓reduceIte]; omega
    rw [hfilt, Finset.card_singleton]; simp [one_div]
  · simp only [hi, hj, ↓reduceIte]
    have hfilt :
        (Finset.univ.filter fun ω : Fin (N - N / 2) × Fin (N / 2 + 1) ↦
            extremalPermFamily N ω i = j) = ∅ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        Fin.ext_iff, extremalPermFamily_apply_val, hi, ↓reduceIte]
      omega
    rw [hfilt, Finset.card_empty]; simp
  · simp only [hi, hj, ↓reduceIte]
    let b₀ : Fin (N / 2 + 1) :=
      ⟨(j.1 - (N - N / 2 - 1) + (N / 2 - (i.1 - (N - N / 2)))) % (N / 2 + 1), Nat.mod_lt _ hq_pos⟩
    have hfilt :
        (Finset.univ.filter fun ω : Fin (N - N / 2) × Fin (N / 2 + 1) ↦
            extremalPermFamily N ω i = j) =
          (Finset.univ : Finset (Fin (N - N / 2))) ×ˢ ({b₀} : Finset (Fin (N / 2 + 1))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, Fin.ext_iff, extremalPermFamily_apply_val, hi, ↓reduceIte, b₀]
      have ht : i.1 - (N - N / 2) < N / 2 + 1 := by omega
      have hk : j.1 - (N - N / 2 - 1) < N / 2 + 1 := by omega
      constructor
      · intro h; exact (mod_unshift_eq_iff ht b.2 hk).mp (by omega)
      · intro hb0; have hmod := (mod_unshift_eq_iff ht b.2 hk).mpr hb0; omega
    rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_singleton,
      mul_one]
    push_cast; field_simp

/-- For every $N \ge 1$, the block extremal matrix `extremalDoublyStochastic N` is doubly
stochastic. -/
theorem extremalDoublyStochastic_mem_doublyStochastic (N : ℕ) [NeZero N] :
    extremalDoublyStochastic N ∈ doublyStochastic ℝ (Fin N) := by
  have hN : 0 < N := NeZero.pos N
  have : Nonempty (Fin (N - N / 2) × Fin (N / 2 + 1)) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  rw [← permFreqMatrix_extremalPermFamily N]
  exact permFreqMatrix_mem_doublyStochastic (extremalPermFamily N)

private lemma card_filter_val_lt {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.1 < k).card = k := by
  have hbij :
      (Finset.univ.filter fun i : Fin N ↦ i.1 < k) =
        Finset.univ.map ⟨fun m : Fin k ↦ ⟨m.1, m.2.trans_le hk⟩,
          fun a b h ↦ by simpa [Fin.ext_iff] using h⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.2⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **Extremal sharpness for doubly stochastic matrices**: for every $N \ge 1$ and every
permutation $\pi \in \mathrm{Equiv.Perm}\,(\mathrm{Fin}\,N)$, some diagonal entry of
`extremalDoublyStochastic N` along $\pi$ equals $2 \alpha(N)$. -/
theorem exists_extremalDoublyStochastic_eq (N : ℕ) [NeZero N] (π : Equiv.Perm (Fin N)) :
    ∃ i : Fin N, extremalDoublyStochastic N i (π i) = 2 * bistochasticAlpha N := by
  have hN : 0 < N := NeZero.pos N
  let R₁ : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 < N - N / 2
  let C₁ : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.1 < N - N / 2 - 1
  have hR₁_card : R₁.card = N - N / 2 := card_filter_val_lt (by omega)
  have hC₁_card : C₁.card = N - N / 2 - 1 := card_filter_val_lt (by omega)
  have hex : ∃ i ∈ R₁, π i ∉ C₁ := by
    by_contra hall
    push Not at hall
    have hsub : R₁.image π ⊆ C₁ := fun j hj ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hall i hi
    have hle := (Finset.card_image_of_injective R₁ π.injective).symm.trans_le
      (Finset.card_le_card hsub)
    omega
  obtain ⟨i, hiR, hiC⟩ := hex
  simp only [R₁, C₁, Finset.mem_filter, Finset.mem_univ, true_and] at hiR hiC
  refine ⟨i, ?_⟩
  rw [extremalDoublyStochastic_apply, two_mul_bistochasticAlpha_eq_inv]
  simp only [hiR, hiC, ↓reduceIte, mul_comm (N - N / 2) (N / 2 + 1)]

/-- **Extremal sharpness for permutation families**: for every $N \ge 1$ and every permutation
$\pi \in \mathrm{Equiv.Perm}\,(\mathrm{Fin}\,N)$, the explicit family `extremalPermFamily N`
matches $\pi$ only once at some coordinate $j : \mathrm{Fin}\,N$. -/
theorem exists_permMatchCount_extremalPermFamily_eq (N : ℕ) [NeZero N]
    (π : Equiv.Perm (Fin N)) :
    ∃ j : Fin N, permMatchCount (extremalPermFamily N) π j = 1 := by
  obtain ⟨j, hj⟩ := exists_extremalDoublyStochastic_eq N π
  refine ⟨j, ?_⟩
  rw [← permFreqMatrix_extremalPermFamily N, permFreqMatrix_apply_eq_permMatchCount_div,
    two_mul_bistochasticAlpha_eq_inv] at hj
  have hcard : Fintype.card (Fin (N - N / 2) × Fin (N / 2 + 1)) = (N / 2 + 1) * (N - N / 2) := by
    simp [Fintype.card_prod, mul_comm]
  have hden_ne : (((N / 2 + 1) * (N - N / 2) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (bistochasticDenom_pos (NeZero.pos N)).ne'
  rw [hcard, div_eq_iff hden_ne, inv_mul_cancel₀ hden_ne] at hj
  exact_mod_cast hj

/-- Real-valued sharpness form of `Matrix.exists_permMatchCount_extremalPermFamily_eq`,
showing equality with the lower bound $2 |\iota| \alpha(N)$ of
`Matrix.exists_perm_two_mul_card_mul_bistochasticAlpha_le_permMatchCount`. -/
theorem exists_permMatchCount_extremalPermFamily_eq_bound (N : ℕ) [NeZero N]
    (π : Equiv.Perm (Fin N)) :
    ∃ j : Fin N,
      (permMatchCount (extremalPermFamily N) π j : ℝ) =
        2 * (Fintype.card (Fin (N - N / 2) × Fin (N / 2 + 1)) : ℝ) * bistochasticAlpha N := by
  obtain ⟨j, hj⟩ := exists_permMatchCount_extremalPermFamily_eq N π
  refine ⟨j, ?_⟩
  have hcard : Fintype.card (Fin (N - N / 2) × Fin (N / 2 + 1)) = (N / 2 + 1) * (N - N / 2) := by
    simp [Fintype.card_prod, mul_comm]
  have hden_ne : (((N / 2 + 1) * (N - N / 2) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (bistochasticDenom_pos (NeZero.pos N)).ne'
  rw [hj, hcard, Nat.cast_one, mul_right_comm, two_mul_bistochasticAlpha_eq_inv,
    inv_mul_cancel₀ hden_ne]

/-- Concrete non-vacuity and sharpness witness on the nontrivial type `Fin 3`:
`extremalDoublyStochastic 3` is doubly stochastic, admits a permutation diagonal with all entries
at least $1 / 4 = 2 \alpha(3)$, and every permutation diagonal hits an entry equal to $1 / 4$. -/
theorem extremalDoublyStochastic_fin3_bottleneck_witness :
    extremalDoublyStochastic 3 ∈ doublyStochastic ℝ (Fin 3) ∧
    (∃ π : Equiv.Perm (Fin 3), ∀ i : Fin 3, (1 / 4 : ℝ) ≤ extremalDoublyStochastic 3 i (π i)) ∧
    (∀ π : Equiv.Perm (Fin 3), ∃ i : Fin 3, extremalDoublyStochastic 3 i (π i) = (1 / 4 : ℝ)) := by
  have hB := extremalDoublyStochastic_mem_doublyStochastic 3
  have hval : 2 * bistochasticAlpha 3 = (1 / 4 : ℝ) := by
    rw [two_mul_bistochasticAlpha_eq_inv]; norm_num
  refine ⟨hB, ?_, ?_⟩
  · simpa only [Fintype.card_fin, hval] using exists_perm_two_mul_bistochasticAlpha_le hB
  · intro π; simpa only [hval] using exists_extremalDoublyStochastic_eq 3 π

end ExtremalSharpness

end Matrix
