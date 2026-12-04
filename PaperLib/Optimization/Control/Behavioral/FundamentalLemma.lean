/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Willems' Fundamental Lemma for Discrete-Time LTI Hankel Matrices

This module develops the block Hankel matrix formulation of Willems' fundamental lemma for
discrete-time linear time-invariant (LTI) control systems $x(t + 1) = A x(t) + B u(t)$ with
linear output $y(t) = C x(t)$. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.seqBlockHankel`, `Matrix.blockHankelRow`: depth-$L$ block Hankel matrix $H_L(x)$ and its
  individual block rows $H_{L,k}(x)$ for a vector sequence $x : \mathbb{N} \to R^d$ on horizon $N$.
* `Matrix.IsSeqPersistentlyExciting`: persistence of excitation of order $K$ on horizon $N$,
  defined as surjectivity of column-space multiplication by $H_K(u)$.
* `Matrix.IsCleanLTITrajectory`: clean discrete-time LTI state-input trajectory on horizon $N$.
* `Matrix.shiftStateMat`, `Matrix.shiftInputMat`, `Matrix.impulseControl`: two-state shift system
  and impulse control over $\mathbb{Q}$ used for non-vacuity and sharpness witnesses.

## Main results

* `Matrix.vecMul_blockHankel_apply`, `Matrix.surjective_mulVec_iff_injective_vecMul`,
  `Matrix.surjective_mulVec_iff_forall_vecMul_eq_zero`: block Hankel row multiplication expansion
  and row-rank/left-nullspace duality over a field.
* `Matrix.isPersistentlyExciting_iff_forall_vecMul_eq_zero`: trivial left-nullspace
  characterization of persistence of excitation over a field.
* `Matrix.isCleanLTITrajectory_controlTrajectory`,
  `Matrix.IsCleanLTITrajectory.eq_controlTrajectory`,
  `Matrix.IsCleanLTITrajectory.eq_pow_add_sum_shift`: recursive realization and shifted
  variation-of-constants expansion along clean LTI trajectories.
* `Matrix.surjective_blockHankel_input_init_of_isControllable`: Willems' fundamental lemma (rank
  form), proving full row rank of the stacked input and initial-state Hankel matrix under
  controllability and persistence of excitation of order $L + |n|$.
* `Matrix.isCleanLTITrajectory_iff_exists_blockHankel_mulVec`: Willems' fundamental lemma
  (input-state form), characterizing length-$L$ LTI trajectories as column-space combinations of
  the data Hankel matrices.
* `Matrix.isCleanLTIOutputTrajectory_iff_exists_blockHankel_mulVec`: Willems' fundamental lemma
  (input-output behavioral form) for linear observations $y(t) = C x(t)$.
* `Matrix.surjective_blockHankel_input_init_shift_witness`,
  `Matrix.not_surjective_blockHankel_input_init_of_not_isControllable`,
  `Matrix.not_surjective_blockHankel_input_init_of_not_isPersistentlyExciting`: concrete
  non-vacuity and hypothesis-necessity witnesses over $\mathbb{Q}$.

## References

* J. C. Willems, P. Rapisarda, I. Markovsky, and B. L. M. De Moor, *A note on persistency of
  excitation*, Systems & Control Letters **54** (2005), 325–329,
  `doi:10.1016/j.sysconle.2004.09.003`.
* C. De Persis and P. Tesi, *Formulas for Data-Driven Control: Stabilization, Optimality, and
  Robustness*, IEEE Transactions on Automatic Control **65** (2020), 909–924,
  `doi:10.1109/tac.2019.2959924`.
* H. J. van Waarde, C. De Persis, M. K. Camlibel, and P. Tesi, *Willems' Fundamental Lemma for
  State-Space Systems and Its Extension to Multiple Datasets*, IEEE Control Systems Letters
  (2020), `doi:10.1109/lcsys.2020.2986991`.
* T. Kailath, *Linear Systems*, Prentice-Hall, 1980.
* S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, `doi:10.1137/1.9781611970777`.
-/

public section

namespace Matrix

/-! ### Block Hankel matrices and row-rank duality -/

section BlockHankel

/-- The block Hankel matrix $H_L(x) \in M_{(L \times d) \times (N - L + 1)}(R)$ of depth $L$
associated with a sequence $x : \mathbb{N} \to R^d$ on a finite window of length $N$, with entry
$(H_L(x))_{(k, i), j} = x(j + k)_i$. -/
@[expose] def seqBlockHankel {R : Type*} {d : Type*} (L N : ℕ) (x : ℕ → d → R) :
    Matrix (Fin L × d) (Fin (N - L + 1)) R :=
  Matrix.of fun p j ↦ x (j.1 + p.1.1) p.2

/-- Defining entry formula for `Matrix.seqBlockHankel`. -/
theorem seqBlockHankel_def {R : Type*} {d : Type*} (L N : ℕ) (x : ℕ → d → R) :
    seqBlockHankel L N x = Matrix.of fun p j ↦ x (j.1 + p.1.1) p.2 := rfl

/-- Entry evaluation of `Matrix.seqBlockHankel L N x` at row `(k, i)` and column `j`. -/
@[simp, grind =]
lemma seqBlockHankel_apply {R : Type*} {d : Type*} (L N : ℕ) (x : ℕ → d → R)
    (k : Fin L) (i : d) (j : Fin (N - L + 1)) :
    seqBlockHankel L N x (k, i) j = x (j.1 + k.1) i := rfl

/-- The $k$-th block row $H_{L,k}(x) \in M_{d \times (N - L + 1)}(R)$ of the block Hankel matrix
$H_L(x)$, with $(i, j)$-entry $x(j + k)_i$. -/
@[expose] def blockHankelRow {R : Type*} {d : Type*} (L N : ℕ) (x : ℕ → d → R) (k : Fin L) :
    Matrix d (Fin (N - L + 1)) R :=
  Matrix.of fun i j ↦ x (j.1 + k.1) i

/-- Defining entry formula for `Matrix.blockHankelRow`. -/
theorem blockHankelRow_def {R : Type*} {d : Type*} (L N : ℕ) (x : ℕ → d → R) (k : Fin L) :
    blockHankelRow L N x k = Matrix.of fun i j ↦ x (j.1 + k.1) i := rfl

/-- Entry evaluation of `Matrix.blockHankelRow L N x k` at row `i` and column `j`. -/
@[simp, grind =]
lemma blockHankelRow_apply {R : Type*} {d : Type*} (L N : ℕ) (x : ℕ → d → R) (k : Fin L)
    (i : d) (j : Fin (N - L + 1)) :
    blockHankelRow L N x k i j = x (j.1 + k.1) i := rfl

/-- Left multiplication of `Matrix.seqBlockHankel L N x` by a block-indexed row vector decomposes
into block-wise dot products with the sequence $x$. -/
theorem vecMul_blockHankel_apply {R : Type*} [CommSemiring R] {d : Type*} [Fintype d]
    (L N : ℕ) (x : ℕ → d → R) (η : Fin L × d → R) (j : Fin (N - L + 1)) :
    (η ᵥ* seqBlockHankel L N x) j = ∑ k : Fin L, Function.curry η k ⬝ᵥ x (j.1 + k.1) := by
  simp only [vecMul, dotProduct, Fintype.sum_prod_type, seqBlockHankel_apply, Function.curry_apply]

/-- Over a field $K$, the column-space multiplication map `M.mulVec` is surjective if and only
if the row-space multiplication map `M.vecMul` is injective. -/
theorem surjective_mulVec_iff_injective_vecMul {K r c : Type*} [Field K] [Fintype r] [Fintype c]
    (M : Matrix r c K) :
    Function.Surjective M.mulVec ↔ Function.Injective M.vecMul := by
  classical
  refine ⟨fun hsurj η₁ η₂ hη ↦ ?_, fun hinj y ↦ ?_⟩
  · ext i
    obtain ⟨α, hα⟩ := hsurj (Pi.single i 1)
    have h₁ : η₁ i = (η₁ ᵥ* M) ⬝ᵥ α := by
      rw [← Matrix.dotProduct_mulVec, hα, dotProduct_single, mul_one]
    have h₂ : η₂ i = (η₂ ᵥ* M) ⬝ᵥ α := by
      rw [← Matrix.dotProduct_mulVec, hα, dotProduct_single, mul_one]
    have hη' : η₁ ᵥ* M = η₂ ᵥ* M := hη
    rw [h₁, hη', h₂]
  · by_contra hy
    change y ∉ LinearMap.range M.mulVecLin at hy
    obtain ⟨φ, hφy, hφp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
    let η : r → K := fun i ↦ φ (Pi.single i 1)
    have hφ_eq : ∀ v : r → K, φ v = η ⬝ᵥ v := fun v ↦ by
      conv_lhs => rw [show v = ∑ i : r, v i • Pi.single i 1 by ext i; simp [Pi.single_apply]]
      simp [map_sum, dotProduct, η, mul_comm]
    have hηM : η ᵥ* M = 0 := by
      ext j
      have hmem : M *ᵥ Pi.single j 1 ∈ LinearMap.range M.mulVecLin := ⟨Pi.single j 1, rfl⟩
      have hzero : φ (M *ᵥ Pi.single j 1) = 0 := by
        have hmem' : φ (M *ᵥ Pi.single j 1) ∈ (LinearMap.range M.mulVecLin).map φ :=
          Submodule.mem_map_of_mem hmem
        rwa [hφp, Submodule.mem_bot] at hmem'
      rw [Pi.zero_apply, ← mul_one ((η ᵥ* M) j), ← dotProduct_single,
        ← Matrix.dotProduct_mulVec, ← hφ_eq, hzero]
    have hη0 : η = 0 := hinj (hηM.trans (zero_vecMul M).symm)
    exact hφy (by rw [hφ_eq, hη0, zero_dotProduct])

/-- Over a field $K$, `M.mulVec` is surjective if and only if $M$ has trivial left nullspace. -/
theorem surjective_mulVec_iff_forall_vecMul_eq_zero {K r c : Type*} [Field K] [Fintype r]
    [Fintype c] (M : Matrix r c K) :
    Function.Surjective M.mulVec ↔ ∀ η : r → K, η ᵥ* M = 0 → η = 0 := by
  rw [surjective_mulVec_iff_injective_vecMul]
  exact injective_iff_map_eq_zero M.vecMulLinear

end BlockHankel

/-! ### Persistence of excitation and clean LTI trajectories -/

section PersistenceAndTrajectory

/-- An input sequence $u : \mathbb{N} \to R^m$ on horizon $N$ is *persistently exciting of
order $K$* if the multiplication map $\alpha \mapsto H_K(u)\alpha$ of its block Hankel matrix
$H_K(u)$ is surjective. -/
@[expose] def IsSeqPersistentlyExciting {R : Type*} [Semiring R] {m : Type*}
    (K N : ℕ) (u : ℕ → m → R) : Prop :=
  Function.Surjective (seqBlockHankel K N u).mulVec

/-- Defining proposition for `Matrix.IsSeqPersistentlyExciting`. -/
theorem isSeqPersistentlyExciting_def {R : Type*} [Semiring R] {m : Type*}
    (K N : ℕ) (u : ℕ → m → R) :
    IsSeqPersistentlyExciting K N u = Function.Surjective (seqBlockHankel K N u).mulVec := rfl

/-- Characterization of `Matrix.IsSeqPersistentlyExciting` via surjectivity of
`(seqBlockHankel K N u).mulVec`. -/
@[simp, grind =]
lemma isSeqPersistentlyExciting_iff {R : Type*} [Semiring R] {m : Type*}
    {K N : ℕ} {u : ℕ → m → R} :
    IsSeqPersistentlyExciting K N u ↔ Function.Surjective (seqBlockHankel K N u).mulVec := Iff.rfl

/-- Over a field, persistence of excitation of order $L$ is equivalent to trivial left nullspace
of $H_L(u)$. -/
theorem isPersistentlyExciting_iff_forall_vecMul_eq_zero {K : Type*} [Field K]
    {m : Type*} [Fintype m] {L N : ℕ} {u : ℕ → m → K} :
    IsSeqPersistentlyExciting L N u ↔ ∀ η : Fin L × m → K, η ᵥ* seqBlockHankel L N u = 0 → η = 0 :=
  surjective_mulVec_iff_forall_vecMul_eq_zero (seqBlockHankel L N u)

/-- A state-input pair $(u, x)$ on horizon $N$ is a *clean discrete-time LTI trajectory* of
$(A, B)$ if $x(t + 1) = A x(t) + B u(t)$ holds for all $t \in \mathbb{N}$ with $t + 1 < N$. -/
@[expose] def IsCleanLTITrajectory {R : Type*} [Semiring R] {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) (u : ℕ → m → R) (x : ℕ → n → R) : Prop :=
  ∀ t : ℕ, t + 1 < N → x (t + 1) = A *ᵥ x t + B *ᵥ u t

/-- Defining proposition for `Matrix.IsCleanLTITrajectory`. -/
theorem isCleanLTITrajectory_def {R : Type*} [Semiring R] {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) (u : ℕ → m → R) (x : ℕ → n → R) :
    IsCleanLTITrajectory A B N u x =
      (∀ t : ℕ, t + 1 < N → x (t + 1) = A *ᵥ x t + B *ᵥ u t) := rfl

/-- Pointwise step characterization of `Matrix.IsCleanLTITrajectory`. -/
@[simp, grind =]
lemma isCleanLTITrajectory_iff {R : Type*} [Semiring R] {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n R} {B : Matrix n m R} {N : ℕ} {u : ℕ → m → R} {x : ℕ → n → R} :
    IsCleanLTITrajectory A B N u x ↔
      ∀ t : ℕ, t + 1 < N → x (t + 1) = A *ᵥ x t + B *ᵥ u t := Iff.rfl

/-- Every recursive trajectory `Matrix.controlTrajectory A B x₀ u` is a clean LTI trajectory on
every horizon $N$. -/
theorem isCleanLTITrajectory_controlTrajectory {R : Type*} [CommRing R] {n m : Type*}
    [Fintype n] [Fintype m] (A : Matrix n n R) (B : Matrix n m R) (N : ℕ)
    (x₀ : n → R) (u : ℕ → m → R) :
    IsCleanLTITrajectory A B N u (controlTrajectory A B x₀ u) :=
  fun t _ ↦ controlTrajectory_succ A B x₀ u t

/-- A clean LTI trajectory agrees with `Matrix.controlTrajectory A B (x 0) u` at every time
step $t < N$. -/
theorem IsCleanLTITrajectory.eq_controlTrajectory {R : Type*} [CommRing R] {n m : Type*}
    [Fintype n] [Fintype m] {A : Matrix n n R} {B : Matrix n m R} {N : ℕ}
    {u : ℕ → m → R} {x : ℕ → n → R} (htraj : IsCleanLTITrajectory A B N u x)
    {t : ℕ} (ht : t < N) :
    x t = controlTrajectory A B (x 0) u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [htraj t ht, controlTrajectory_succ, ih (Nat.lt_of_succ_lt ht)]

/-- Shifted variation-of-constants formula along a clean LTI trajectory: for $j + r < N$,
$x(j + r) = A^r x(j) + \sum_{s=0}^{r-1} A^{r - 1 - s} B u(j + s)$. -/
theorem IsCleanLTITrajectory.eq_pow_add_sum_shift {R : Type*} [CommRing R] {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] {A : Matrix n n R} {B : Matrix n m R} {N : ℕ}
    {u : ℕ → m → R} {x : ℕ → n → R} (htraj : IsCleanLTITrajectory A B N u x)
    {j r : ℕ} (hjr : j + r < N) :
    x (j + r) =
      (A ^ r) *ᵥ x j + ∑ s ∈ Finset.range r, (A ^ (r - 1 - s) * B) *ᵥ u (j + s) := by
  have hshift : IsCleanLTITrajectory A B (N - j) (fun s ↦ u (j + s)) (fun s ↦ x (j + s)) := by
    intro s hs
    dsimp only
    rw [show j + (s + 1) = (j + s) + 1 by omega]
    exact htraj (j + s) (by omega)
  simpa [controlTrajectory_eq_pow_add_sum] using
    hshift.eq_controlTrajectory (t := r) (by omega)

end PersistenceAndTrajectory

/-! ### Willems' fundamental lemma -/

section FundamentalLemma

private noncomputable def charpolyHankelDual {K n m : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (B : Matrix n m K) (L : ℕ) (η : Fin L × m → K) (ξ : n → K) :
    Fin (L + Fintype.card n) × m → K :=
  fun p ↦
    (∑ r ∈ Finset.range (Fintype.card n + 1),
      if h : r ≤ p.1.1 ∧ p.1.1 - r < L then
        A.charpoly.coeff r * η (⟨p.1.1 - r, h.2⟩, p.2)
      else 0) +
    ∑ r ∈ Finset.range (Fintype.card n + 1),
      if p.1.1 < r then
        A.charpoly.coeff r * ((A ^ (r - 1 - p.1.1) * B)ᵀ *ᵥ ξ) p.2
      else 0

private lemma charpoly_sum_dotProduct_shift_eq_forced {K n m : Type*} [Field K] [Fintype n]
    [DecidableEq n] [Fintype m] {A : Matrix n n K} {B : Matrix n m K} {N j : ℕ}
    {u : ℕ → m → K} {x : ℕ → n → K} (htraj : IsCleanLTITrajectory A B N u x)
    (hj : j + Fintype.card n < N) (ξ : n → K) :
    ∑ r ∈ Finset.range (Fintype.card n + 1), A.charpoly.coeff r * (ξ ⬝ᵥ x (j + r)) =
    ∑ r ∈ Finset.range (Fintype.card n + 1), A.charpoly.coeff r *
      ∑ s ∈ Finset.range r, ((A ^ (r - 1 - s) * B)ᵀ *ᵥ ξ) ⬝ᵥ u (j + s) := by
  let d : ℕ := Fintype.card n
  -- Step 1: Annihilate the free-response term via Cayley–Hamilton.
  have hch : ∑ r ∈ Finset.range (d + 1), A.charpoly.coeff r • A ^ r = 0 := by
    have heval := Matrix.aeval_self_charpoly A
    rwa [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim] at heval
  have hstate :
      ∑ r ∈ Finset.range (d + 1), A.charpoly.coeff r * (ξ ⬝ᵥ ((A ^ r) *ᵥ x j)) = 0 := by
    have hlin :
        ∑ r ∈ Finset.range (d + 1), A.charpoly.coeff r * (ξ ⬝ᵥ ((A ^ r) *ᵥ x j)) =
        ξ ⬝ᵥ ((∑ r ∈ Finset.range (d + 1), A.charpoly.coeff r • A ^ r) *ᵥ x j) := by
      simp_rw [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hlin, hch, zero_mulVec, dotProduct_zero]
  -- Step 2: Expand each shifted state via variation of constants and transpose onto `ξ`.
  rw [← zero_add (∑ r ∈ Finset.range (d + 1), A.charpoly.coeff r *
      ∑ s ∈ Finset.range r, ((A ^ (r - 1 - s) * B)ᵀ *ᵥ ξ) ⬝ᵥ u (j + s)),
    ← hstate, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [htraj.eq_pow_add_sum_shift (j := j) (r := r) (by omega), dotProduct_add, mul_add]
  congr 2
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma charpolyHankelDual_part1_sum {K n m : Type*} [Field K] [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n K) (L j : ℕ) (u : ℕ → m → K) (η : Fin L × m → K) :
    ∑ t : Fin (L + Fintype.card n),
      (fun i ↦ ∑ r ∈ Finset.range (Fintype.card n + 1),
        if h : r ≤ t.1 ∧ t.1 - r < L then
          A.charpoly.coeff r * η (⟨t.1 - r, h.2⟩, i)
        else 0) ⬝ᵥ u (j + t.1) =
    ∑ r ∈ Finset.range (Fintype.card n + 1),
      A.charpoly.coeff r * ∑ k : Fin L, Function.curry η k ⬝ᵥ u ((j + r) + k.1) := by
  let d : ℕ := Fintype.card n
  simp_rw [dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2
    ext r
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  simp_rw [dite_mul, zero_mul]
  rw [← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.filter fun t : Fin (L + d) ↦ r ≤ t.1 ∧ t.1 - r < L))]
  swap
  · intro t _ ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact dite_eq_right ht
  symm
  refine Finset.sum_bij (fun (k : Fin L) _ ↦ (⟨r + k.1, by omega⟩ : Fin (L + d)))
    (fun k _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.le_add_right r k.1, by dsimp; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
    (fun t ht ↦ by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp ht
      refine ⟨⟨t.1 - r, h2⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; omega)
    (fun k _ ↦ by
      have hcond : r ≤ (r + k.1) ∧ (r + k.1) - r < L := ⟨Nat.le_add_right r k.1, by omega⟩
      split_ifs with h'
      · have hidx : (⟨(r + k.1) - r, h'.2⟩ : Fin L) = k := by ext; simp
        rw [hidx, Function.curry_apply, Nat.add_assoc, mul_assoc]
      · exact absurd hcond h')

private lemma charpolyHankelDual_part2_sum {K n m : Type*} [Field K] [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n K) (B : Matrix n m K) (L j : ℕ) (u : ℕ → m → K) (ξ : n → K) :
    ∑ t : Fin (L + Fintype.card n),
      (fun i ↦ ∑ r ∈ Finset.range (Fintype.card n + 1),
        if t.1 < r then
          A.charpoly.coeff r * ((A ^ (r - 1 - t.1) * B)ᵀ *ᵥ ξ) i
        else 0) ⬝ᵥ u (j + t.1) =
    ∑ r ∈ Finset.range (Fintype.card n + 1), A.charpoly.coeff r *
      ∑ s ∈ Finset.range r, ((A ^ (r - 1 - s) * B)ᵀ *ᵥ ξ) ⬝ᵥ u (j + s) := by
  let d : ℕ := Fintype.card n
  simp_rw [dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2
    ext r
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Fin.sum_univ_eq_sum_range (fun x ↦
    (if x < r then A.charpoly.coeff r * ((A ^ (r - 1 - x) * B)ᵀ *ᵥ ξ) i else 0) *
      u (j + x) i)]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (s : ℕ) _ ↦ s)
    (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
    (fun _ _ _ _ h ↦ h)
    (fun s hs ↦ ⟨s, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega),
        Finset.mem_range.mp hs⟩, rfl⟩)
    (fun _ _ ↦ by simp only [mul_assoc])

private lemma charpolyHankelDual_vecMul_eq_zero {K n m : Type*} [Field K] [Fintype n]
    [DecidableEq n] [Fintype m] {A : Matrix n n K} {B : Matrix n m K} {L N : ℕ}
    {u : ℕ → m → K} {x : ℕ → n → K} (htraj : IsCleanLTITrajectory A B N u x)
    (hL : 1 ≤ L) (hN : L + Fintype.card n ≤ N) {η : Fin L × m → K} {ξ : n → K}
    (hηξ : ∀ j ≤ N - L, (∑ k : Fin L, Function.curry η k ⬝ᵥ u (j + k.1)) + ξ ⬝ᵥ x j = 0) :
    charpolyHankelDual A B L η ξ ᵥ* seqBlockHankel (L + Fintype.card n) N u = 0 := by
  let d : ℕ := Fintype.card n
  ext j
  rw [Pi.zero_apply, vecMul_blockHankel_apply]
  -- Step 1: Split the dot-product sum along the two summands of `charpolyHankelDual`.
  have hdecomp :
      ∑ t : Fin (L + d), Function.curry (charpolyHankelDual A B L η ξ) t ⬝ᵥ u (j.1 + t.1) =
      (∑ t : Fin (L + d),
        (fun i ↦ ∑ r ∈ Finset.range (d + 1),
          if h : r ≤ t.1 ∧ t.1 - r < L then
            A.charpoly.coeff r * η (⟨t.1 - r, h.2⟩, i)
          else 0) ⬝ᵥ u (j.1 + t.1)) +
      ∑ t : Fin (L + d),
        (fun i ↦ ∑ r ∈ Finset.range (d + 1),
          if t.1 < r then
            A.charpoly.coeff r * ((A ^ (r - 1 - t.1) * B)ᵀ *ᵥ ξ) i
          else 0) ⬝ᵥ u (j.1 + t.1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← add_dotProduct]
    rfl
  -- Step 2: Reindex both parts and substitute the Cayley–Hamilton shifted-state expansion.
  rw [hdecomp, charpolyHankelDual_part1_sum, charpolyHankelDual_part2_sum,
    ← charpoly_sum_dotProduct_shift_eq_forced htraj (j := j.1) (by omega) ξ,
    ← Finset.sum_add_distrib]
  -- Step 3: Each summand vanishes by the annihilator identity `hηξ` at `j + r`.
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr' : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [← mul_add, hηξ (j.1 + r) (by omega), mul_zero]

private lemma eq_zero_of_charpolyHankelDual_eq_zero {K n m : Type*} [Field K] [Fintype n]
    [DecidableEq n] [Fintype m] {A : Matrix n n K} {B : Matrix n m K} {L : ℕ}
    (hctrl : IsControllable A B) (hL : 1 ≤ L) {η : Fin L × m → K} {ξ : n → K}
    (hζ : charpolyHankelDual A B L η ξ = 0) :
    η = 0 ∧ ξ = 0 := by
  let d : ℕ := Fintype.card n
  have hlead : A.charpoly.coeff d = 1 := by
    dsimp [d]
    rw [← A.charpoly_natDegree_eq_dim]
    exact A.charpoly_monic.leadingCoeff
  -- Step 1: Show `η = 0` by downward strong induction on `k < L`.
  have hη : η = 0 := by
    ext ⟨k, i⟩
    rw [Pi.zero_apply]
    suffices hdown :
        ∀ m_idx : ℕ, ∀ k' : ℕ, (hk' : k' < L) → L - 1 - k' = m_idx → η (⟨k', hk'⟩, i) = 0 from
      hdown (L - 1 - k.1) k.1 k.2 rfl
    intro m_idx
    induction m_idx using Nat.strong_induction_on with
    | ind m_idx ih =>
      intro k' hk' hm
      have h0 := congr_fun hζ (⟨d + k', by omega⟩, i)
      simp only [charpolyHankelDual, Pi.zero_apply] at h0
      have hsec :
          ∑ r ∈ Finset.range (d + 1),
            (if d + k' < r then
              A.charpoly.coeff r * ((A ^ (r - 1 - (d + k')) * B)ᵀ *ᵥ ξ) i
            else 0) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hr' : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          simp [show ¬ d + k' < r by omega]
      have htail :
          ∑ r ∈ Finset.range d,
            (if h : r ≤ d + k' ∧ d + k' - r < L then
              A.charpoly.coeff r * η (⟨d + k' - r, h.2⟩, i)
            else 0) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hr' : r < d := Finset.mem_range.mp hr
          split_ifs with h
          · rw [ih (L - 1 - (d + k' - r)) (by omega) (d + k' - r) h.2 rfl, mul_zero]
          · rfl
      have hcond : d ≤ d + k' ∧ d + k' - d < L := ⟨Nat.le_add_right d k', by omega⟩
      rw [hsec, add_zero, Finset.sum_range_succ, htail, zero_add] at h0
      split_ifs at h0 with h'
      · have hidx : (⟨d + k' - d, h'.2⟩ : Fin L) = ⟨k', hk'⟩ := by ext; simp
        rw [hlead, one_mul, hidx] at h0
        exact h0
      · exact absurd hcond h'
  -- Step 2: With `η = 0`, extract `(A^q B)ᵀ ξ = 0` for all `q < d` by strong induction on `q`.
  have hξ : ξ = 0 := by
    have hpow : ∀ q < d, ∀ i : m, ((A ^ q * B)ᵀ *ᵥ ξ) i = 0 := by
      intro q
      induction q using Nat.strong_induction_on with
      | ind q ih =>
        intro hqd i
        let t_val : ℕ := d - 1 - q
        have h0 := congr_fun hζ (⟨t_val, by omega⟩, i)
        simp only [charpolyHankelDual, hη, Pi.zero_apply, mul_zero, dite_eq_ite, ite_self,
          Finset.sum_const_zero, zero_add] at h0
        have htail :
            ∑ r ∈ Finset.range d,
              (if t_val < r then
                A.charpoly.coeff r * ((A ^ (r - 1 - t_val) * B)ᵀ *ᵥ ξ) i
              else 0) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by
            have hr' : r < d := Finset.mem_range.mp hr
            split_ifs with hlt
            · rw [ih (r - 1 - t_val) (by omega) (by omega) i, mul_zero]
            · rfl
        rw [Finset.sum_range_succ, htail, zero_add,
          ite_eq_left_iff.mpr fun h' ↦ (h' (by omega)).elim] at h0
        rw [hlead, one_mul, show d - 1 - t_val = q by omega] at h0
        exact h0
    -- Step 3: Orthogonality to the full `d`-step reachable subspace forces `ξ = 0`.
    let S : Submodule K (n → K) :=
      { carrier := {y | ξ ⬝ᵥ y = 0}
        zero_mem' := dotProduct_zero ξ
        add_mem' := fun {a b} ha hb ↦ by
          change ξ ⬝ᵥ (a + b) = 0
          rw [dotProduct_add, ha, hb, add_zero]
        smul_mem' := fun c {a} ha ↦ by
          change ξ ⬝ᵥ (c • a) = 0
          rw [dotProduct_smul, ha, smul_zero] }
    have hle : reachableSubmoduleUpTo A B d ≤ S := by
      refine iSup₂_le fun q hq y hy ↦ ?_
      rcases hy with ⟨v, rfl⟩
      change ξ ⬝ᵥ ((A ^ q * B) *ᵥ v) = 0
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hpow q (Finset.mem_range.mp hq) i, zero_mul]
    have htop : reachableSubmoduleUpTo A B d = ⊤ :=
      isControllable_iff_reachableSubmoduleUpTo_card.mp hctrl
    ext j
    have hj : Pi.single j 1 ∈ S := hle (htop ▸ Submodule.mem_top)
    simpa [S, dotProduct_single] using hj
  exact ⟨hη, hξ⟩

/-- **Willems' Fundamental Lemma (rank form)**: over a field $K$, if $(A, B)$ is controllable,
$(u, x)$ is a clean LTI trajectory on horizon $N$ with $1 \le L$ and $L + |n| \le N$, and $u$ is
persistently exciting of order $L + |n|$, then the stacked Hankel matrix
$\begin{bmatrix} H_L(u) \\ H_{L,0}(x) \end{bmatrix}$ has surjective column-space multiplication
(full row rank). -/
theorem surjective_blockHankel_input_init_of_isControllable {K n m : Type*} [Field K]
    [Fintype n] [DecidableEq n] [Fintype m] {A : Matrix n n K} {B : Matrix n m K}
    {L N : ℕ} {u : ℕ → m → K} {x : ℕ → n → K}
    (hctrl : IsControllable A B) (htraj : IsCleanLTITrajectory A B N u x)
    (hL : 1 ≤ L) (hN : L + Fintype.card n ≤ N)
    (hpe : IsSeqPersistentlyExciting (L + Fintype.card n) N u) :
    Function.Surjective
      (Matrix.fromRows (seqBlockHankel L N u) (blockHankelRow L N x ⟨0, hL⟩)).mulVec := by
  rw [surjective_mulVec_iff_forall_vecMul_eq_zero]
  intro w hw
  let η : Fin L × m → K := w ∘ Sum.inl
  let ξ : n → K := w ∘ Sum.inr
  have hηξ : ∀ j ≤ N - L, (∑ k : Fin L, Function.curry η k ⬝ᵥ u (j + k.1)) + ξ ⬝ᵥ x j = 0 := by
    intro j hj
    have hwj := congr_fun hw ⟨j, Nat.lt_succ_of_le hj⟩
    rw [Pi.zero_apply, vecMul_fromRows, Pi.add_apply, vecMul_blockHankel_apply] at hwj
    have hrow : (ξ ᵥ* blockHankelRow L N x ⟨0, hL⟩) ⟨j, Nat.lt_succ_of_le hj⟩ = ξ ⬝ᵥ x j := by
      simp [vecMul, dotProduct, blockHankelRow_apply]
    rwa [hrow] at hwj
  have hζ_vec :
      charpolyHankelDual A B L η ξ ᵥ* seqBlockHankel (L + Fintype.card n) N u = 0 :=
    charpolyHankelDual_vecMul_eq_zero htraj hL hN hηξ
  have hζ : charpolyHankelDual A B L η ξ = 0 :=
    (isPersistentlyExciting_iff_forall_vecMul_eq_zero.mp hpe) _ hζ_vec
  obtain ⟨hη, hξ⟩ := eq_zero_of_charpolyHankelDual_eq_zero hctrl hL hζ
  ext idx
  rcases idx with p | i
  · exact congr_fun hη p
  · exact congr_fun hξ i

/-- **Willems' Fundamental Lemma (input-state trajectory form)**: under controllability of $(A, B)$
and persistence of excitation of order $L + |n|$ for a clean LTI trajectory $(u, x)$, a length-$L$
pair $(\hat u, \hat x)$ is a clean LTI trajectory of $(A, B)$ if and only if it lies in the
column space of $\begin{bmatrix} H_L(u) \\ H_L(x) \end{bmatrix}$. -/
theorem isCleanLTITrajectory_iff_exists_blockHankel_mulVec {K n m : Type*} [Field K]
    [Fintype n] [DecidableEq n] [Fintype m] {A : Matrix n n K} {B : Matrix n m K}
    {L N : ℕ} {u : ℕ → m → K} {x : ℕ → n → K}
    (hctrl : IsControllable A B) (htraj : IsCleanLTITrajectory A B N u x)
    (hL : 1 ≤ L) (hN : L + Fintype.card n ≤ N)
    (hpe : IsSeqPersistentlyExciting (L + Fintype.card n) N u)
    (u_hat : Fin L → m → K) (x_hat : Fin L → n → K) :
    (∀ k : Fin (L - 1),
      x_hat (k.succ.cast (Nat.sub_add_cancel hL)) =
        A *ᵥ x_hat (k.castSucc.cast (Nat.sub_add_cancel hL)) +
          B *ᵥ u_hat (k.castSucc.cast (Nat.sub_add_cancel hL))) ↔
    ∃ α : Fin (N - L + 1) → K,
      seqBlockHankel L N u *ᵥ α = Function.uncurry u_hat ∧
      seqBlockHankel L N x *ᵥ α = Function.uncurry x_hat := by
  have hlin : ∀ α : Fin (N - L + 1) → K, ∀ k : Fin (L - 1),
      (fun i ↦ (seqBlockHankel L N x *ᵥ α) (k.succ.cast (Nat.sub_add_cancel hL), i)) =
        A *ᵥ (fun i ↦ (seqBlockHankel L N x *ᵥ α) (k.castSucc.cast (Nat.sub_add_cancel hL), i)) +
          B *ᵥ (fun i ↦
            (seqBlockHankel L N u *ᵥ α) (k.castSucc.cast (Nat.sub_add_cancel hL), i)) := by
    intro α k
    ext i
    simp only [mulVec, dotProduct, seqBlockHankel_apply, Fin.val_cast, Fin.val_succ,
      Fin.val_castSucc, Pi.add_apply, Finset.mul_sum]
    conv_rhs =>
      arg 1
      rw [Finset.sum_comm]
    conv_rhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hstep := congr_fun (htraj (j.1 + k.1) (by omega)) i
    simp only [mulVec, dotProduct, Pi.add_apply] at hstep
    rw [show j.1 + (k.1 + 1) = j.1 + k.1 + 1 by omega, hstep, add_mul,
      Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨fun hhat ↦ ?_, ?_⟩
  · obtain ⟨α, hα⟩ := surjective_blockHankel_input_init_of_isControllable hctrl htraj hL hN hpe
      (Sum.elim (Function.uncurry u_hat) (x_hat ⟨0, hL⟩))
    have hu : seqBlockHankel L N u *ᵥ α = Function.uncurry u_hat := by
      ext ⟨k, i⟩; exact congr_fun hα (Sum.inl (k, i))
    have hx0 : (fun i ↦ (seqBlockHankel L N x *ᵥ α) (⟨0, hL⟩, i)) = x_hat ⟨0, hL⟩ := by
      ext i; exact congr_fun hα (Sum.inr i)
    refine ⟨α, hu, ?_⟩
    have hx_all : ∀ (t : ℕ) (ht : t < L),
        (fun i ↦ (seqBlockHankel L N x *ᵥ α) (⟨t, ht⟩, i)) = x_hat ⟨t, ht⟩ := by
      intro t
      induction t with
      | zero => intro _; exact hx0
      | succ t ih =>
        intro ht
        let k : Fin (L - 1) := ⟨t, by omega⟩
        have hstep1 := hlin α k
        have hstep2 := hhat k
        have hcast1 : k.succ.cast (Nat.sub_add_cancel hL) = ⟨t + 1, ht⟩ := by ext; rfl
        have hcast0 : k.castSucc.cast (Nat.sub_add_cancel hL) = ⟨t, Nat.lt_of_succ_lt ht⟩ := by
          ext; rfl
        rw [hcast1, hcast0] at hstep1 hstep2
        rw [hstep1, hstep2, ih (Nat.lt_of_succ_lt ht)]
        congr 2; ext i; exact congr_fun hu (⟨t, Nat.lt_of_succ_lt ht⟩, i)
    ext ⟨k, i⟩; exact congr_fun (hx_all k.1 k.2) i
  · rintro ⟨α, hu, hx⟩ k
    have hstep := hlin α k
    have hx_eq : ∀ q : Fin L, (fun i ↦ (seqBlockHankel L N x *ᵥ α) (q, i)) = x_hat q := fun q ↦ by
      ext i; exact congr_fun hx (q, i)
    have hu_eq : ∀ q : Fin L, (fun i ↦ (seqBlockHankel L N u *ᵥ α) (q, i)) = u_hat q := fun q ↦ by
      ext i; exact congr_fun hu (q, i)
    rwa [hx_eq, hx_eq, hu_eq] at hstep

/-- **Willems' Fundamental Lemma (input-output behavioral form)**: for a linear observation
$y(t) = C x(t)$ on $t < N$ under the controllability and persistence-of-excitation hypotheses,
a length-$L$ input-output pair $(\hat u, \hat y)$ is realizable by a clean LTI state trajectory of
$(A, B, C)$ if and only if it lies in the column space of
$\begin{bmatrix} H_L(u) \\ H_L(y) \end{bmatrix}$. -/
theorem isCleanLTIOutputTrajectory_iff_exists_blockHankel_mulVec {K n m p : Type*} [Field K]
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n K} {B : Matrix n m K} {C : Matrix p n K}
    {L N : ℕ} {u : ℕ → m → K} {x : ℕ → n → K} {y : ℕ → p → K}
    (hctrl : IsControllable A B) (htraj : IsCleanLTITrajectory A B N u x)
    (hy : ∀ t < N, y t = C *ᵥ x t)
    (hL : 1 ≤ L) (hN : L + Fintype.card n ≤ N)
    (hpe : IsSeqPersistentlyExciting (L + Fintype.card n) N u)
    (u_hat : Fin L → m → K) (y_hat : Fin L → p → K) :
    (∃ x_hat : Fin L → n → K,
      (∀ k : Fin (L - 1),
        x_hat (k.succ.cast (Nat.sub_add_cancel hL)) =
          A *ᵥ x_hat (k.castSucc.cast (Nat.sub_add_cancel hL)) +
            B *ᵥ u_hat (k.castSucc.cast (Nat.sub_add_cancel hL))) ∧
      ∀ k : Fin L, y_hat k = C *ᵥ x_hat k) ↔
    ∃ α : Fin (N - L + 1) → K,
      seqBlockHankel L N u *ᵥ α = Function.uncurry u_hat ∧
      seqBlockHankel L N y *ᵥ α = Function.uncurry y_hat := by
  have hout : ∀ α : Fin (N - L + 1) → K, ∀ k : Fin L,
      (fun i ↦ (seqBlockHankel L N y *ᵥ α) (k, i)) =
        C *ᵥ (fun r ↦ (seqBlockHankel L N x *ᵥ α) (k, r)) := by
    intro α k
    ext i
    simp only [mulVec, dotProduct, seqBlockHankel_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hy_jk := congr_fun (hy (j.1 + k.1) (by omega)) i
    simp only [mulVec, dotProduct] at hy_jk
    rw [hy_jk, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨?_, ?_⟩
  · rintro ⟨x_hat, hx_step, hy_hat⟩
    obtain ⟨α, hu, hx⟩ :=
      (isCleanLTITrajectory_iff_exists_blockHankel_mulVec hctrl htraj hL hN hpe u_hat x_hat).mp
        hx_step
    refine ⟨α, hu, ?_⟩
    ext ⟨k, i⟩
    have hx_k : (fun r ↦ (seqBlockHankel L N x *ᵥ α) (k, r)) = x_hat k := by
      ext r; exact congr_fun hx (k, r)
    rw [congr_fun (hout α k) i, hx_k, ← hy_hat k]
    rfl
  · rintro ⟨α, hu, hy_α⟩
    let x_hat : Fin L → n → K := fun k r ↦ (seqBlockHankel L N x *ᵥ α) (k, r)
    have hx : seqBlockHankel L N x *ᵥ α = Function.uncurry x_hat := by ext ⟨k, r⟩; rfl
    refine ⟨x_hat,
      (isCleanLTITrajectory_iff_exists_blockHankel_mulVec hctrl htraj hL hN hpe u_hat x_hat).mpr
        ⟨α, hu, hx⟩, fun k ↦ ?_⟩
    ext i
    exact (congr_fun hy_α (k, i)).symm.trans (congr_fun (hout α k) i)

end FundamentalLemma

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Two-state discrete-time shift matrix $\begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$
over $\mathbb{Q}$. -/
@[expose] def shiftStateMat : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![0, 0], ![1, 0]]

/-- Single-input injection matrix $\begin{bmatrix} 1 \\ 0 \end{bmatrix}$ over $\mathbb{Q}$. -/
@[expose] def shiftInputMat : Matrix (Fin 2) (Fin 1) ℚ :=
  Matrix.of ![![1], ![0]]

/-- Scalar impulse input sequence over $\mathbb{Q}$ supported at time step $t = 3$. -/
@[expose] def impulseControl : ℕ → Fin 1 → ℚ :=
  fun t _ ↦ if t = 3 then 1 else 0

private lemma isPersistentlyExciting_impulseControl :
    IsSeqPersistentlyExciting 4 7 impulseControl := by
  intro y
  refine ⟨fun j ↦ y (⟨3 - j.1, by omega⟩, 0), ?_⟩
  ext ⟨k, i⟩
  fin_cases i
  simp only [mulVec, dotProduct, seqBlockHankel_apply, impulseControl, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨3 - k.1, by omega⟩]
  · simp [show (3 - k.1) + k.1 = 3 by omega, show 3 - (3 - k.1) = k.1 by omega]
  · intro j _ hj
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hj
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma isControllable_shift : IsControllable shiftStateMat shiftInputMat := by
  rw [isControllable_iff, Submodule.eq_top_iff']
  intro v
  have hb0 : (shiftStateMat ^ 0 * shiftInputMat) *ᵥ ![1] = ![1, 0] := by
    ext i; fin_cases i <;> simp [shiftStateMat, shiftInputMat, mulVec, dotProduct]
  have hb1 : (shiftStateMat ^ 1 * shiftInputMat) *ᵥ ![1] = ![0, 1] := by
    ext i; fin_cases i <;> simp [shiftStateMat, shiftInputMat, mulVec, dotProduct]
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by ext i; fin_cases i <;> simp
  rw [hv]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ (v 0) (hb0 ▸ pow_mul_mulVec_mem_reachableSubmodule _ _ 0 ![1]))
    (Submodule.smul_mem _ (v 1) (hb1 ▸ pow_mul_mulVec_mem_reachableSubmodule _ _ 1 ![1]))

/-- **Non-vacuity witness**: on the controllable two-state shift system over $\mathbb{Q}$ driven
by an impulse input of persistent excitation order $4$ on horizon $N = 7$ with $L = 2$, the
stacked Hankel matrix $\begin{bmatrix} H_2(u) \\ H_{2,0}(x) \end{bmatrix}$ is surjective. -/
theorem surjective_blockHankel_input_init_shift_witness :
    Function.Surjective
      (Matrix.fromRows
        (seqBlockHankel 2 7 impulseControl)
        (blockHankelRow 2 7 (controlTrajectory shiftStateMat shiftInputMat 0 impulseControl)
          ⟨0, by decide⟩)).mulVec :=
  surjective_blockHankel_input_init_of_isControllable
    isControllable_shift
    (isCleanLTITrajectory_controlTrajectory shiftStateMat shiftInputMat 7 0 impulseControl)
    (by decide)
    (by decide)
    isPersistentlyExciting_impulseControl

/-- **Sharpness witness (controllability is essential)**: for the uncontrollable system
$(I_2, \begin{bmatrix} 1 \\ 0 \end{bmatrix})$ over $\mathbb{Q}$, the impulse input remains
persistently exciting of order $4$ on horizon $N = 7$, yet the stacked Hankel matrix
$\begin{bmatrix} H_2(u) \\ H_{2,0}(x) \end{bmatrix}$ fails to be surjective. -/
theorem not_surjective_blockHankel_input_init_of_not_isControllable :
    ¬ Function.Surjective
      (Matrix.fromRows
        (seqBlockHankel 2 7 impulseControl)
        (blockHankelRow 2 7
          (controlTrajectory (1 : Matrix (Fin 2) (Fin 2) ℚ) shiftInputMat 0 impulseControl)
          ⟨0, by decide⟩)).mulVec := by
  intro hsurj
  obtain ⟨α, hα⟩ := hsurj (Sum.elim (0 : Fin 2 × Fin 1 → ℚ) (![0, 1] : Fin 2 → ℚ))
  have hrow1 := congr_fun hα (Sum.inr 1)
  have hzero : ∀ t : ℕ,
      controlTrajectory (1 : Matrix (Fin 2) (Fin 2) ℚ) shiftInputMat 0 impulseControl t 1 = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [controlTrajectory_succ, Pi.add_apply, one_mulVec, ih, zero_add]
      simp [shiftInputMat, mulVec, dotProduct]
  simp only [mulVec, dotProduct, fromRows_apply_inr, blockHankelRow_apply,
    hzero, zero_mul, Finset.sum_const_zero, Sum.elim_inr,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hrow1
  exact zero_ne_one hrow1

/-- **Sharpness witness (persistence of excitation is essential)**: for the controllable
two-state shift system over $\mathbb{Q}$ with identically zero input $u = 0$ (which fails
persistence of excitation), the stacked Hankel matrix
$\begin{bmatrix} H_2(0) \\ H_{2,0}(0) \end{bmatrix}$ fails to be surjective. -/
theorem not_surjective_blockHankel_input_init_of_not_isPersistentlyExciting :
    ¬ Function.Surjective
      (Matrix.fromRows
        (seqBlockHankel 2 7 (0 : ℕ → Fin 1 → ℚ))
        (blockHankelRow 2 7 (0 : ℕ → Fin 2 → ℚ) ⟨0, by decide⟩)).mulVec := by
  intro hsurj
  obtain ⟨α, hα⟩ := hsurj (Sum.elim (0 : Fin 2 × Fin 1 → ℚ) (![1, 0] : Fin 2 → ℚ))
  have hrow0 := congr_fun hα (Sum.inr 0)
  simp [mulVec, dotProduct] at hrow0

end Witnesses

end Matrix
