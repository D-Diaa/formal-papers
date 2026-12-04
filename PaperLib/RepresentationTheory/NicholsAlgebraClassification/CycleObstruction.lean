module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.DiagonalBridge
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RackModule

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Diagonal Cycle and Star Obstructions for Braided Nichols Algebras

Under standard Lean axioms, infinite-dimensionality criteria for diagonal and braided Nichols
algebras built from
iterated braided commutators and skew-derivations, together with a finite-graph chordless cycle
extractor and a Schur-lemma real non-involution reduction for induced Yetter–Drinfeld modules.

## Main declarations

- **Master skew-derivation power obstruction**: `not_finite_diagonal_of_iteratedSkewDeriv_unit`
  deduces infinite-dimensionality of `NicholsAlgebra q` from a homogeneous element `u` annihilated
  by every skew-derivation in a list `L`, of unit total column-twist eigenvalue along `L ++ [i₀]`,
  and mapping to a nonzero scalar under `iteratedSkewDeriv q (L ++ [i₀])`.
- **Star-connected zero-self-braiding obstruction**:
  `not_finite_braidedNicholsAlgebra_of_star_prod_eq_one` proves infinite-dimensionality of
  `BraidedNicholsAlgebra K V` whenever `k ≥ 2` linearly independent vectors have diagonal braiding
  with total product `1` and nonzero mutual braiding between index `0` and every `r ≠ 0`.
- **Chordless $k$-cycle affine $A_{k-1}^{(1)}$ obstruction**:
  `not_finite_braidedNicholsAlgebra_of_cycle_braiding` proves infinite-dimensionality whenever
  `k ≥ 3` linearly independent vectors form a chordless $k$-cycle with uniform diagonal entry
  `ζ ∉ {0, 1}`, edge mutual braidings `ζ⁻¹`, and non-edge mutual braidings `1` (including `ζ = -1`).
- **Graph chordless cycle extractor**: `exists_chordless_cycle_of_two_le_deg` extracts a chordless
  cycle of length `k ≥ 3` from any nonempty finite simple graph of minimum degree at least `2`.
- **Real non-involution reduction**: `even_orderOf_ge_four_neg_id_of_real_ne_inv` shows that if a
  non-identity real element `g ≠ g⁻¹` of a finite group admits an irreducible centralizer
  representation with finite-dimensional induced Nichols algebra, then `orderOf g` is even and at
  least `4`, and `g` acts as `-id` on the fiber.
-/

@[expose] public section

open scoped TensorProduct

namespace NicholsAlgebra

/-! ### 1. Master Skew-Derivation Power Obstruction and Iterated Braided Commutators -/

section DiagonalCycleAndStar

variable {K : Type*} [Field K]

private lemma list_map_pow_prod {I : Type*} (L : List I) (α : I → K) (j : ℕ) :
    (L.map (fun m ↦ α m ^ j)).prod = (L.map α).prod ^ j := by
  induction L with
  | nil => simp
  | cons m L' ih => simp [ih, mul_pow]

private lemma prod_Icc_split_left (f : ℕ → K) (a b : ℕ) (h : a ≤ b) :
    (∏ j ∈ Finset.Icc a b, f j) = f a * ∏ j ∈ Finset.Icc (a + 1) b, f j := by
  have hset : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : a ∉ Finset.Icc (a + 1) b := by simp only [Finset.mem_Icc]; omega
  rw [hset, Finset.prod_insert hnot]

private lemma prod_Icc_split_right (f : ℕ → K) (a b : ℕ) (h : a ≤ b) :
    (∏ j ∈ Finset.Icc a (b + 1), f j) = (∏ j ∈ Finset.Icc a b, f j) * f (b + 1) := by
  have hset : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : b + 1 ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
  rw [hset, Finset.prod_insert hnot, mul_comm]

private lemma prod_Ico_split_left (f : ℕ → K) (a b : ℕ) (h : a < b) :
    (∏ j ∈ Finset.Ico a b, f j) = f a * ∏ j ∈ Finset.Ico (a + 1) b, f j := by
  have hset : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : a ∉ Finset.Ico (a + 1) b := by simp only [Finset.mem_Ico]; omega
  rw [hset, Finset.prod_insert hnot]

private lemma prod_Ico_split_right (f : ℕ → K) (a b : ℕ) (h : a < b) :
    (∏ j ∈ Finset.Ico a b, f j) = (∏ j ∈ Finset.Ico a (b - 1), f j) * f (b - 1) := by
  have hset : Finset.Ico a b = insert (b - 1) (Finset.Ico a (b - 1)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : b - 1 ∉ Finset.Ico a (b - 1) := by simp only [Finset.mem_Ico]; omega
  rw [hset, Finset.prod_insert hnot, mul_comm]

private lemma skewDeriv_pow_eq_zero {I : Type*} (q : Matrix I I K) (m : I)
    {u : FreeAlgebra K I} (hu : skewDeriv q m u = 0) (n : ℕ) :
    skewDeriv q m (u ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, skewDeriv_mul, ih, hu, zero_mul, mul_zero, add_zero]

private lemma skewDeriv_mul_three {I : Type*} (q : Matrix I I K) (m : I)
    {a x b : FreeAlgebra K I} {α : K}
    (ha0 : skewDeriv q m a = 0) (hb0 : skewDeriv q m b = 0) (hca : colTwist q m a = α • a) :
    skewDeriv q m (a * x * b) = α • (a * skewDeriv q m x * b) := by
  rw [mul_assoc, skewDeriv_mul, ha0, zero_mul, zero_add, hca, skewDeriv_mul, hb0, mul_zero,
    add_zero, Algebra.smul_mul_assoc, mul_assoc]

private lemma iteratedSkewDeriv_mul_three {I : Type*} (q : Matrix I I K) (L : List I)
    {a x b : FreeAlgebra K I} {α : I → K}
    (ha0 : ∀ m ∈ L, skewDeriv q m a = 0) (hb0 : ∀ m ∈ L, skewDeriv q m b = 0)
    (hca : ∀ m ∈ L, colTwist q m a = α m • a) :
    iteratedSkewDeriv q L (a * x * b) =
      (L.map α).prod • (a * iteratedSkewDeriv q L x * b) := by
  induction L with
  | nil => simp
  | cons m L' ih =>
    rw [iteratedSkewDeriv_cons_apply,
      ih (fun j hj ↦ ha0 j (List.mem_cons_of_mem m hj))
        (fun j hj ↦ hb0 j (List.mem_cons_of_mem m hj))
        (fun j hj ↦ hca j (List.mem_cons_of_mem m hj)),
      map_smul,
      skewDeriv_mul_three q m (ha0 m List.mem_cons_self) (hb0 m List.mem_cons_self)
        (hca m List.mem_cons_self),
      smul_smul, List.map_cons, List.prod_cons, mul_comm, iteratedSkewDeriv_cons_apply]

private lemma skewDeriv_pow_succ {I : Type*} (q : Matrix I I K) (i₀ : I)
    {u : FreeAlgebra K I} {α₀ : K} (hc : colTwist q i₀ u = α₀ • u) (n : ℕ) :
    skewDeriv q i₀ (u ^ (n + 1)) =
      ∑ j ∈ Finset.range (n + 1), α₀ ^ j • (u ^ j * skewDeriv q i₀ u * u ^ (n - j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' u (n + 1), skewDeriv_mul, hc, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_smul, one_mul, Nat.sub_zero]
    rw [add_comm (skewDeriv q i₀ u * u ^ (n + 1))]
    refine congrArg (· + skewDeriv q i₀ u * u ^ (n + 1)) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : n + 1 - (j + 1) = n - j := by omega
    rw [hsub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_succ', pow_succ' u j]
    simp only [mul_assoc]

private lemma colTwist_pow {I : Type*} (q : Matrix I I K) (m : I)
    {u : FreeAlgebra K I} {α : K} (h : colTwist q m u = α • u) (n : ℕ) :
    colTwist q m (u ^ n) = α ^ n • u ^ n := by
  rw [map_pow, h, smul_pow]

/-- Master skew-derivation power obstruction: in characteristic `0`, if a homogeneous element `u` of
positive degree `d` is annihilated by all skew-derivations in `L`, is an eigenvector of every
`colTwist q m` with total product `1` on `L ++ [i₀]`, and satisfies
`iteratedSkewDeriv q (L ++ [i₀]) u = c • 1` with `c ≠ 0`, then `NicholsAlgebra q` is
infinite-dimensional over `K`. -/
theorem not_finite_diagonal_of_iteratedSkewDeriv_unit [CharZero K] {I : Type*}
    {q : Matrix I I K} {d : ℕ} (hd : 0 < d) {u : FreeAlgebra K I}
    (hu_hom : u ∈ FreeAlgebra.homogeneousSubmodule K I d)
    (L : List I) (i₀ : I) {α : I → K} {c : K} (hc0 : c ≠ 0)
    (hcol : ∀ m, colTwist q m u = α m • u)
    (hL0 : ∀ m ∈ L, skewDeriv q m u = 0)
    (hprod : α i₀ * (L.map α).prod = 1)
    (heval : iteratedSkewDeriv q (L ++ [i₀]) u = c • (1 : FreeAlgebra K I)) :
    ¬ Module.Finite K (NicholsAlgebra q) := by
  have hstep : ∀ n : ℕ,
      iteratedSkewDeriv q (L ++ [i₀]) (u ^ (n + 1)) = (((n + 1 : ℕ) : K) * c) • u ^ n := by
    intro n
    rw [iteratedSkewDeriv_concat_apply, skewDeriv_pow_succ q i₀ (hcol i₀) n, map_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        iteratedSkewDeriv q L (α i₀ ^ j • (u ^ j * skewDeriv q i₀ u * u ^ (n - j))) =
          c • u ^ n := by
      intro j hj
      have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_smul,
        iteratedSkewDeriv_mul_three q L (α := fun m ↦ α m ^ j)
          (fun m hm ↦ skewDeriv_pow_eq_zero q m (hL0 m hm) j)
          (fun m hm ↦ skewDeriv_pow_eq_zero q m (hL0 m hm) (n - j))
          (fun m _ ↦ colTwist_pow q m (hcol m) j)]
      have hev' : iteratedSkewDeriv q L (skewDeriv q i₀ u) = c • (1 : FreeAlgebra K I) := by
        simpa [iteratedSkewDeriv_concat_apply] using heval
      rw [hev', Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, ← pow_add,
        Nat.add_sub_cancel' hle, smul_smul, smul_smul, list_map_pow_prod, ← mul_pow, hprod,
        one_pow, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul K, smul_smul]
  let word : ℕ → List I := Nat.rec [] fun _ prev ↦ prev ++ (L ++ [i₀])
  have hiter : ∀ n : ℕ,
      iteratedSkewDeriv q (word n) (u ^ n) =
        ((n.factorial : K) * c ^ n) • (1 : FreeAlgebra K I) := by
    intro n
    induction n with
    | zero => simp [word]
    | succ n ih =>
      change iteratedSkewDeriv q (word n ++ (L ++ [i₀])) (u ^ (n + 1)) = _
      rw [iteratedSkewDeriv_append, LinearMap.comp_apply, hstep n, map_smul, ih, smul_smul]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring
  have hpow_ne : ∀ n : ℕ, NicholsAlgebra.mk q u ^ n ≠ 0 := by
    intro n h0
    rw [← map_pow, NicholsAlgebra.mk_eq_zero_iff] at h0
    have hw0 := h0 (word n)
    rw [hiter n, map_smul, map_one, smul_eq_mul, mul_one] at hw0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (pow_ne_zero n hc0) hw0
  have hu_mk_hom : NicholsAlgebra.mk q u ∈ nicholsHomogeneousSubmodule q d :=
    mk_mem_nicholsHomogeneousSubmodule q hu_hom
  have hpow_hom : ∀ n : ℕ, NicholsAlgebra.mk q u ^ n ∈ nicholsHomogeneousSubmodule q (d * n) :=
    fun n ↦ by simpa [smul_eq_mul, mul_comm] using SetLike.pow_mem_graded n hu_mk_hom
  have hli : LinearIndependent K (fun n : ℕ ↦ NicholsAlgebra.mk q u ^ n) := by
    rw [linearIndependent_iff_injective_finsuppLinearCombination, injective_iff_map_eq_zero]
    intro l hl
    ext k
    classical
    have hp := congrArg (nicholsHomogeneousProj q (d * k)) hl
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_zero] at hp
    by_cases hk : k ∈ l.support
    · rw [Finset.sum_eq_single k (fun n _ hnk ↦ by
            have hne : d * n ≠ d * k := fun heq ↦ hnk (Nat.eq_of_mul_eq_mul_left hd heq)
            rw [nicholsHomogeneousProj_def, GradedAlgebra.proj_apply,
              DirectSum.decompose_of_mem_ne _ (hpow_hom n) hne, smul_zero])
          (fun h ↦ False.elim (h hk)),
        nicholsHomogeneousProj_def, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same _ (hpow_hom k)] at hp
      exact (smul_eq_zero.mp hp).resolve_right (hpow_ne k)
    · exact Finsupp.notMem_support_iff.mp hk
  exact fun _ ↦ Module.Finite.not_linearIndependent_of_infinite _ hli

private def iterComm {k : ℕ} (q : Matrix (Fin k) (Fin k) K) (s : ℕ) :
    (r : ℕ) → s + r < k → FreeAlgebra K (Fin k)
  | 0, h => FreeAlgebra.ι K ⟨s, h⟩
  | r + 1, h =>
      let prev := iterComm q s r (by omega)
      let idx : Fin k := ⟨s + (r + 1), h⟩
      let sc : K := ∏ j ∈ Finset.Icc s (s + r),
        if hj : j < k then q ⟨j, hj⟩ idx else 1
      prev * FreeAlgebra.ι K idx - sc • (FreeAlgebra.ι K idx * prev)

private lemma iterComm_hom {k : ℕ} (q : Matrix (Fin k) (Fin k) K) (s r : ℕ) (h : s + r < k) :
    iterComm q s r h ∈ FreeAlgebra.homogeneousSubmodule K (Fin k) (r + 1) := by
  induction r with
  | zero => exact FreeAlgebra.ι_mem_homogeneousSubmodule_one K (Fin k) ⟨s, h⟩
  | succ r ih =>
    simp only [iterComm]
    exact Submodule.sub_mem _
      (SetLike.mul_mem_graded (ih (by omega))
        (FreeAlgebra.ι_mem_homogeneousSubmodule_one K (Fin k) _))
      (Submodule.smul_mem _ _ (by
        have hmul := SetLike.mul_mem_graded
          (FreeAlgebra.ι_mem_homogeneousSubmodule_one K (Fin k) ⟨s + (r + 1), h⟩) (ih (by omega))
        rwa [add_comm] at hmul))

private lemma colTwist_iterComm {k : ℕ} (q : Matrix (Fin k) (Fin k) K) (s r : ℕ) (h : s + r < k)
    (m : Fin k) :
    colTwist q m (iterComm q s r h) =
      (∏ j ∈ Finset.Icc s (s + r), if hj : j < k then q ⟨j, hj⟩ m else 1) •
        iterComm q s r h := by
  induction r with
  | zero =>
    simp [iterComm, show s < k by omega]
  | succ r ih =>
    have hprod :
        (∏ j ∈ Finset.Icc s (s + (r + 1)), if hj : j < k then q ⟨j, hj⟩ m else 1) =
          (∏ j ∈ Finset.Icc s (s + r), if hj : j < k then q ⟨j, hj⟩ m else 1) *
            q ⟨s + (r + 1), h⟩ m := by
      let f : ℕ → K := fun j ↦ if hj : j < k then q ⟨j, hj⟩ m else 1
      change (∏ j ∈ Finset.Icc s ((s + r) + 1), f j) =
        (∏ j ∈ Finset.Icc s (s + r), f j) * q ⟨s + (r + 1), h⟩ m
      rw [prod_Icc_split_right f s (s + r) (by omega)]
      simp only [f, show s + r + 1 < k by omega, ↓reduceDIte]
      rfl
    simp only [iterComm, map_sub, map_smul, map_mul, ih (by omega), colTwist_ι,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hprod]
    rw [smul_sub, smul_smul]
    congr 1 <;> (congr 1; ring)

private lemma skewDeriv_iterComm_of_out {k : ℕ} (q : Matrix (Fin k) (Fin k) K) (s r : ℕ)
    (h : s + r < k) (m : Fin k) (hm : m.1 < s ∨ s + r < m.1) :
    skewDeriv q m (iterComm q s r h) = 0 := by
  induction r with
  | zero =>
    have hne : (⟨s, h⟩ : Fin k) ≠ m := fun heq ↦ by
      have : s = m.1 := congrArg Fin.val heq
      omega
    exact skewDeriv_ι_of_ne q hne
  | succ r ih =>
    have hm_prev : m.1 < s ∨ s + r < m.1 := by omega
    have hne : (⟨s + (r + 1), h⟩ : Fin k) ≠ m := fun heq ↦ by
      have : s + (r + 1) = m.1 := congrArg Fin.val heq
      omega
    simp only [iterComm, map_sub, map_smul, skewDeriv_mul, ih (by omega) hm_prev,
      skewDeriv_ι_of_ne q hne, zero_mul, mul_zero, add_zero, smul_zero, sub_self]

private lemma skewDeriv_iterComm_of_gt {k : ℕ} (q : Matrix (Fin k) (Fin k) K) (s r : ℕ)
    (h : s + r < k) (m : Fin k) (hm : s < m.1) :
    skewDeriv q m (iterComm q s r h) = 0 := by
  induction r with
  | zero =>
    exact skewDeriv_iterComm_of_out q s 0 h m (Or.inr (by omega))
  | succ r ih =>
    by_cases hgt : s + (r + 1) < m.1
    · exact skewDeriv_iterComm_of_out q s (r + 1) h m (Or.inr hgt)
    · by_cases heq : m.1 = s + (r + 1)
      · have hm_eq : m = ⟨s + (r + 1), h⟩ := Fin.ext heq
        subst hm_eq
        simp only [iterComm, map_sub, map_smul, skewDeriv_mul,
          skewDeriv_iterComm_of_out q s r (by omega) ⟨s + (r + 1), h⟩ (Or.inr (by omega)),
          zero_mul, zero_add, colTwist_iterComm, skewDeriv_ι_self, mul_one, one_mul, mul_zero,
          add_zero, sub_self]
      · have hne : (⟨s + (r + 1), h⟩ : Fin k) ≠ m := fun h' ↦ heq (congrArg Fin.val h').symm
        simp only [iterComm, map_sub, map_smul, skewDeriv_mul, ih (by omega),
          skewDeriv_ι_of_ne q hne, zero_mul, mul_zero, add_zero, smul_zero, sub_self]

private lemma skewDeriv_zero_iterComm_succ {k : ℕ} (q : Matrix (Fin k) (Fin k) K) (r : ℕ)
    (hr : r + 1 < k) :
    skewDeriv q ⟨0, by omega⟩ (iterComm q 0 (r + 1) (by omega)) =
      skewDeriv q ⟨0, by omega⟩ (iterComm q 0 r (by omega)) * FreeAlgebra.ι K ⟨r + 1, hr⟩ -
        ((∏ j ∈ Finset.Icc 0 r, if hj : j < k then q ⟨j, hj⟩ ⟨r + 1, hr⟩ else 1) *
          q ⟨r + 1, hr⟩ ⟨0, by omega⟩) •
          (FreeAlgebra.ι K ⟨r + 1, hr⟩ *
            skewDeriv q ⟨0, by omega⟩ (iterComm q 0 r (by omega))) := by
  have hne : (⟨r + 1, hr⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp only [iterComm, map_sub, map_smul, skewDeriv_mul,
    skewDeriv_ι_of_ne q hne, mul_zero, add_zero, zero_mul, zero_add, colTwist_ι,
    Algebra.smul_mul_assoc, smul_smul, mul_comm]

private lemma skewDeriv_of_gt_skewDeriv_zero_iterComm {k : ℕ} (q : Matrix (Fin k) (Fin k) K)
    (r : ℕ) (hr : r < k) (m : Fin k) (hm : r < m.1) :
    skewDeriv q m (skewDeriv q ⟨0, by omega⟩ (iterComm q 0 r (by omega))) = 0 := by
  induction r with
  | zero => simp [iterComm]
  | succ r ih =>
    have hne : (⟨r + 1, hr⟩ : Fin k) ≠ m := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [skewDeriv_zero_iterComm_succ q r hr]
    simp only [map_sub, map_smul, skewDeriv_mul, ih (by omega) (by omega),
      skewDeriv_ι_of_ne q hne, zero_mul, mul_zero, add_zero, smul_zero, sub_self]

private lemma colTwist_skewDeriv_zero_iterComm {k : ℕ} (q : Matrix (Fin k) (Fin k) K)
    (r : ℕ) (hr : r < k) (m : Fin k) :
    colTwist q m (skewDeriv q ⟨0, by omega⟩ (iterComm q 0 r (by omega))) =
      (∏ j ∈ Finset.Icc 1 r, if hj : j < k then q ⟨j, hj⟩ m else 1) •
        skewDeriv q ⟨0, by omega⟩ (iterComm q 0 r (by omega)) := by
  induction r with
  | zero => simp [iterComm]
  | succ r ih =>
    have hprod :
        (∏ j ∈ Finset.Icc 1 (r + 1), if hj : j < k then q ⟨j, hj⟩ m else 1) =
          (∏ j ∈ Finset.Icc 1 r, if hj : j < k then q ⟨j, hj⟩ m else 1) *
            q ⟨r + 1, hr⟩ m := by
      let f : ℕ → K := fun j ↦ if hj : j < k then q ⟨j, hj⟩ m else 1
      change (∏ j ∈ Finset.Icc 1 (r + 1), f j) = (∏ j ∈ Finset.Icc 1 r, f j) * q ⟨r + 1, hr⟩ m
      by_cases hr0 : r = 0
      · subst hr0; simp [f, hr]
      · rw [prod_Icc_split_right f 1 r (by omega)]
        simp only [f, hr, ↓reduceDIte]
    rw [skewDeriv_zero_iterComm_succ q r hr]
    simp only [map_sub, map_smul, map_mul, ih (by omega), colTwist_ι,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hprod]
    rw [smul_sub, smul_smul]
    congr 1 <;> (congr 1; ring)

private def rangeFin (k s : ℕ) : (len : ℕ) → s + len ≤ k → List (Fin k)
  | 0, _ => []
  | len + 1, h => rangeFin k s len (by omega) ++ [⟨s + len, by omega⟩]

private def descRangeFin (k s : ℕ) : (len : ℕ) → s + len ≤ k → List (Fin k)
  | 0, _ => []
  | len + 1, h => descRangeFin k (s + 1) len (by omega) ++ [⟨s, by omega⟩]

private lemma mem_rangeFin_iff {k s len : ℕ} (h : s + len ≤ k) (m : Fin k) :
    m ∈ rangeFin k s len h ↔ s ≤ m.1 ∧ m.1 < s + len := by
  induction len with
  | zero => simp [rangeFin]
  | succ len ih =>
    simp only [rangeFin, List.mem_append, List.mem_singleton, ih (by omega)]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      · omega
      · dsimp; omega
    · intro ⟨h1, h2⟩
      by_cases heq : m.1 = s + len
      · exact Or.inr (Fin.ext heq)
      · exact Or.inl ⟨h1, by omega⟩

private lemma mem_descRangeFin_iff {k s len : ℕ} (h : s + len ≤ k) (m : Fin k) :
    m ∈ descRangeFin k s len h ↔ s ≤ m.1 ∧ m.1 < s + len := by
  induction len generalizing s with
  | zero => simp [descRangeFin]
  | succ len ih =>
    simp only [descRangeFin, List.mem_append, List.mem_singleton, ih (s := s + 1) (by omega)]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      · omega
      · dsimp; omega
    · intro ⟨h1, h2⟩
      by_cases heq : m.1 = s
      · exact Or.inr (Fin.ext heq)
      · exact Or.inl ⟨by omega, by omega⟩

private lemma prod_map_rangeFin {k s len : ℕ} (h : s + len ≤ k) (f : Fin k → K) :
    ((rangeFin k s len h).map f).prod =
      ∏ j ∈ Finset.Ico s (s + len), if hj : j < k then f ⟨j, hj⟩ else 1 := by
  induction len with
  | zero => simp [rangeFin]
  | succ len ih =>
    simp only [rangeFin, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      ih (by omega)]
    rw [show s + (len + 1) = (s + len) + 1 by omega,
      Finset.prod_Ico_succ_top (by omega : s ≤ s + len)]
    simp [show s + len < k by omega]

private lemma prod_map_descRangeFin {k s len : ℕ} (h : s + len ≤ k) (f : Fin k → K) :
    ((descRangeFin k s len h).map f).prod =
      ∏ j ∈ Finset.Ico s (s + len), if hj : j < k then f ⟨j, hj⟩ else 1 := by
  induction len generalizing s with
  | zero => simp [descRangeFin]
  | succ len ih =>
    simp only [descRangeFin, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih (s := s + 1) (by omega)]
    let g : ℕ → K := fun j ↦ if hj : j < k then f ⟨j, hj⟩ else 1
    change (∏ j ∈ Finset.Ico (s + 1) (s + 1 + len), g j) * f ⟨s, by omega⟩ =
      ∏ j ∈ Finset.Ico s (s + (len + 1)), g j
    rw [prod_Ico_split_left g s (s + (len + 1)) (by omega), mul_comm,
      show s + 1 + len = s + (len + 1) by omega]
    simp only [g, show s < k by omega, ↓reduceDIte]

private lemma prod_Icc_zero_eq_fin {k : ℕ} (hk : 0 < k) (f : Fin k → K) :
    (∏ j ∈ Finset.Icc 0 (k - 1), if hj : j < k then f ⟨j, hj⟩ else 1) =
      ∏ j : Fin k, f j := by
  refine (Finset.prod_bij (fun (j : Fin k) _ ↦ j.1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    (fun a _ b _ hab ↦ Fin.ext hab)
    (fun n hn ↦ ⟨⟨n, by have := (Finset.mem_Icc.mp hn).2; omega⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ by simp [j.2])).symm

private lemma prod_Ico_one_eq_fin_div_zero {k : ℕ} (hk : 0 < k) (f : Fin k → K) :
    f ⟨0, hk⟩ * (∏ j ∈ Finset.Ico 1 k, if hj : j < k then f ⟨j, hj⟩ else 1) =
      ∏ j : Fin k, f j := by
  rw [← prod_Icc_zero_eq_fin hk f]
  let g : ℕ → K := fun j ↦ if hj : j < k then f ⟨j, hj⟩ else 1
  change f ⟨0, hk⟩ * (∏ j ∈ Finset.Ico 1 k, g j) = ∏ j ∈ Finset.Icc 0 (k - 1), g j
  rw [prod_Icc_split_left g 0 (k - 1) (Nat.zero_le _)]
  simp only [g, hk, ↓reduceDIte]
  congr 1

private theorem not_finite_of_diagonal_span_fin {V : Type*} [AddCommGroup V] [Module K V]
    [BraidedVectorSpace K V] {k : ℕ} {v : Fin k → V} (hli : LinearIndependent K v)
    (q : Matrix (Fin k) (Fin k) K) (hq : ∀ i j, q i j ≠ 0)
    (hbraid : ∀ i j, BraidedVectorSpace.braid (v i ⊗ₜ[K] v j) = q i j • (v j ⊗ₜ[K] v i))
    (hinf : ¬ Module.Finite K (NicholsAlgebra q)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K V) := by
  let S := Submodule.span K (Set.range v)
  let b : Module.Basis (Fin k) K S := Module.Basis.span hli
  let _ := BraidedVectorSpace.ofDiagonalSubmodule (V := V) S b q hq
  exact not_finite_of_injective_braided
    (isBraidedLinearMap_subtype_ofDiagonalSubmodule (V := V) S b q hq fun i j ↦ by
      rw [Module.Basis.coe_span_apply hli i, Module.Basis.coe_span_apply hli j]; exact hbraid i j)
    S.subtype_injective (by
      rw [finite_braidedNicholsAlgebra_iff_finite_diagonal b q
        (isDiagonalBraiding_ofDiagonalSubmodule (V := V) S b q hq)]
      exact hinf)

/-! ### 2. Star-Connected Zero-Self-Braiding Obstruction -/

private lemma star_iteratedSkewDeriv_eval {k : ℕ} (hk : 0 < k) (q : Matrix (Fin k) (Fin k) K)
    (hq0 : ∀ a b : Fin k, q a b ≠ 0)
    (hstar : ∀ r : Fin k, r.1 ≠ 0 → q ⟨0, hk⟩ r * q r ⟨0, hk⟩ ≠ 1) :
    ∀ (r : ℕ) (hr : r < k),
      ∃ c : K, c ≠ 0 ∧
        iteratedSkewDeriv q (rangeFin k 1 r (by omega))
          (skewDeriv q ⟨0, hk⟩ (iterComm q 0 r (by omega))) = c • (1 : FreeAlgebra K (Fin k)) := by
  intro r
  induction r with
  | zero =>
    intro hr
    refine ⟨1, one_ne_zero, ?_⟩
    simp [rangeFin, iterComm]
  | succ r ih =>
    intro hr
    obtain ⟨c₀, hc₀, hih⟩ := ih (by omega)
    let idx : Fin k := ⟨r + 1, hr⟩
    let sc : K := ∏ j ∈ Finset.Icc 0 r, if hj : j < k then q ⟨j, hj⟩ idx else 1
    let sc₁ : K := ∏ j ∈ Finset.Icc 1 r, if hj : j < k then q ⟨j, hj⟩ idx else 1
    have hsc_split : sc = q ⟨0, hk⟩ idx * sc₁ := by
      let f : ℕ → K := fun j ↦ if hj : j < k then q ⟨j, hj⟩ idx else 1
      change (∏ j ∈ Finset.Icc 0 r, f j) = q ⟨0, hk⟩ idx * (∏ j ∈ Finset.Icc 1 r, f j)
      rw [prod_Icc_split_left f 0 r (Nat.zero_le _)]
      simp only [f, hk, ↓reduceDIte]
    have hsc₁_ne : sc₁ ≠ 0 := by
      dsimp only [sc₁]
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      split_ifs with hj
      · exact hq0 ⟨j, hj⟩ idx
      · exact one_ne_zero
    have hfac_ne : 1 - q ⟨0, hk⟩ idx * q idx ⟨0, hk⟩ ≠ 0 :=
      sub_ne_zero.mpr (hstar idx (by simp [idx])).symm
    have hstep :
        skewDeriv q idx (skewDeriv q ⟨0, hk⟩ (iterComm q 0 (r + 1) (by omega))) =
          (sc₁ * (1 - q ⟨0, hk⟩ idx * q idx ⟨0, hk⟩)) •
            skewDeriv q ⟨0, hk⟩ (iterComm q 0 r (by omega)) := by
      rw [skewDeriv_zero_iterComm_succ q r hr]
      have hidx_eq : (⟨r + 1, hr⟩ : Fin k) = idx := rfl
      simp only [hidx_eq, map_sub, map_smul, skewDeriv_mul,
        skewDeriv_of_gt_skewDeriv_zero_iterComm q r (by omega) idx (by simp [idx]),
        zero_mul, zero_add, colTwist_skewDeriv_zero_iterComm q r (by omega) idx,
        skewDeriv_ι_self, mul_one, one_mul, mul_zero, add_zero]
      change sc₁ • skewDeriv q ⟨0, hk⟩ (iterComm q 0 r (by omega)) -
        (sc * q idx ⟨0, hk⟩) • skewDeriv q ⟨0, hk⟩ (iterComm q 0 r (by omega)) = _
      rw [hsc_split, ← sub_smul]
      congr 1
      ring
    refine ⟨sc₁ * (1 - q ⟨0, hk⟩ idx * q idx ⟨0, hk⟩) * c₀,
      mul_ne_zero (mul_ne_zero hsc₁_ne hfac_ne) hc₀, ?_⟩
    have hrf : rangeFin k 1 (r + 1) (by omega) = rangeFin k 1 r (by omega) ++ [idx] := by
      simp [rangeFin, idx, add_comm]
    rw [hrf, iteratedSkewDeriv_concat_apply, hstep, map_smul, hih, smul_smul]

/-- Star-connected zero-self-braiding obstruction for diagonal Nichols algebras: in char `0`, if
`k ≥ 2`, all entries of `q : Matrix (Fin k) (Fin k) K` are nonzero, the total product
`∏ a, ∏ b, q a b = 1`, and `q 0 r * q r 0 ≠ 1` for every `r ≠ 0`, then `NicholsAlgebra q` is
infinite-dimensional over `K`. -/
theorem not_finite_diagonal_of_star_prod_eq_one [CharZero K] {k : ℕ} (hk : 2 ≤ k)
    {q : Matrix (Fin k) (Fin k) K} (hq0 : ∀ a b, q a b ≠ 0)
    (htot : (∏ a : Fin k, ∏ b : Fin k, q a b) = 1)
    (hstar : ∀ r : Fin k, r.1 ≠ 0 → q ⟨0, by omega⟩ r * q r ⟨0, by omega⟩ ≠ 1) :
    ¬ Module.Finite K (NicholsAlgebra q) := by
  let u : FreeAlgebra K (Fin k) := iterComm q 0 (k - 1) (by omega)
  let L : List (Fin k) := rangeFin k 1 (k - 1) (by omega)
  let i₀ : Fin k := ⟨0, by omega⟩
  let α : Fin k → K := fun m ↦ ∏ j : Fin k, q j m
  obtain ⟨c, hc0, heval⟩ := star_iteratedSkewDeriv_eval (by omega) q hq0 hstar (k - 1) (by omega)
  have hu_hom : u ∈ FreeAlgebra.homogeneousSubmodule K (Fin k) k := by
    simpa [u, Nat.sub_add_cancel (by omega : 1 ≤ k)] using iterComm_hom q 0 (k - 1) (by omega)
  have hcol : ∀ m : Fin k, colTwist q m u = α m • u := fun m ↦ by
    simpa [u, α, prod_Icc_zero_eq_fin (by omega : 0 < k) (fun j ↦ q j m)] using
      colTwist_iterComm q 0 (k - 1) (by omega) m
  have hL0 : ∀ m ∈ L, skewDeriv q m u = 0 := fun m hm ↦ by
    have hm1 : 1 ≤ m.1 := ((mem_rangeFin_iff (by omega) m).mp hm).1
    exact skewDeriv_iterComm_of_gt q 0 (k - 1) (by omega) m (by omega)
  have hprod : α i₀ * (L.map α).prod = 1 := by
    dsimp only [L, i₀]
    rw [prod_map_rangeFin (by omega) α, show 1 + (k - 1) = k by omega,
      prod_Ico_one_eq_fin_div_zero (by omega : 0 < k) α]
    simpa [α, Finset.prod_comm] using htot
  exact not_finite_diagonal_of_iteratedSkewDeriv_unit (by omega : 0 < k) hu_hom L i₀ hc0 hcol hL0
    hprod (by simpa [iteratedSkewDeriv_concat_apply, L, i₀, u] using heval)

/-- Star-connected zero-self-braiding obstruction for general braided vector spaces. -/
theorem not_finite_braidedNicholsAlgebra_of_star_prod_eq_one [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V] [BraidedVectorSpace K V] {k : ℕ} (hk : 2 ≤ k) {v : Fin k → V}
    (hli : LinearIndependent K v) (q : Matrix (Fin k) (Fin k) K) (hq0 : ∀ a b, q a b ≠ 0)
    (hbraid : ∀ a b, BraidedVectorSpace.braid (v a ⊗ₜ[K] v b) = q a b • (v b ⊗ₜ[K] v a))
    (htot : (∏ a : Fin k, ∏ b : Fin k, q a b) = 1)
    (hstar : ∀ r : Fin k, r.1 ≠ 0 → q ⟨0, by omega⟩ r * q r ⟨0, by omega⟩ ≠ 1) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K V) :=
  not_finite_of_diagonal_span_fin hli q hq0 hbraid
    (not_finite_diagonal_of_star_prod_eq_one hk hq0 htot hstar)

/-! ### 3. Chordless $k$-Cycle Affine $A_{k-1}^{(1)}$ Obstruction -/

private lemma skewDeriv_start_iterComm_chain {k : ℕ} (q : Matrix (Fin k) (Fin k) K) (ζ : K)
    (s : ℕ) (r : ℕ) (hr : s + r < k) (hrpos : 1 ≤ r)
    (hadj : q ⟨s, by omega⟩ ⟨s + 1, by omega⟩ * q ⟨s + 1, by omega⟩ ⟨s, by omega⟩ = ζ⁻¹)
    (hnon : ∀ t : ℕ, 2 ≤ t → (ht : t ≤ r) →
      q ⟨s, by omega⟩ ⟨s + t, by omega⟩ * q ⟨s + t, by omega⟩ ⟨s, by omega⟩ = 1) :
    skewDeriv q ⟨s, by omega⟩ (iterComm q s r hr) =
      (1 - ζ⁻¹) • iterComm q (s + 1) (r - 1) (by omega) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r'
    · have hne : (⟨s + 1, hr⟩ : Fin k) ≠ ⟨s, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [iterComm, map_sub, map_smul, skewDeriv_mul, skewDeriv_ι_self,
        skewDeriv_ι_of_ne q hne, one_mul, mul_zero, add_zero, zero_mul, zero_add, colTwist_ι,
        mul_one, Finset.Icc_self, Finset.prod_singleton, show s < k by omega, ↓reduceDIte,
        smul_smul, hadj]
      have hbase : iterComm q (s + 1) (1 - 1) (by omega) = FreeAlgebra.ι K ⟨s + 1, hr⟩ := rfl
      rw [hbase, sub_smul, one_smul]
    · have ih' : skewDeriv q ⟨s, by omega⟩ (iterComm q s (r' + 1) (by omega)) =
          (1 - ζ⁻¹) • iterComm q (s + 1) r' (by omega) :=
        ih (by omega) (by omega) hadj (fun t ht1 ht2 ↦ hnon t ht1 (by omega))
      let idx : Fin k := ⟨s + (r' + 2), hr⟩
      have hne : idx ≠ ⟨s, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp [idx] at this
      have hsc_split :
          (∏ j ∈ Finset.Icc s (s + (r' + 1)), if hj : j < k then q ⟨j, hj⟩ idx else 1) *
            q idx ⟨s, by omega⟩ =
          (∏ j ∈ Finset.Icc (s + 1) (s + 1 + r'), if hj : j < k then q ⟨j, hj⟩ idx else 1) := by
        let f : ℕ → K := fun j ↦ if hj : j < k then q ⟨j, hj⟩ idx else 1
        change (∏ j ∈ Finset.Icc s (s + (r' + 1)), f j) * q idx ⟨s, by omega⟩ =
          ∏ j ∈ Finset.Icc (s + 1) (s + 1 + r'), f j
        rw [prod_Icc_split_left f s (s + (r' + 1)) (by omega)]
        simp only [f, show s < k by omega, ↓reduceDIte]
        rw [mul_right_comm, hnon (r' + 2) (by omega) le_rfl, one_mul,
          show s + (r' + 1) = s + 1 + r' by omega]
      have hstep :
          skewDeriv q ⟨s, by omega⟩ (iterComm q s (r' + 2) hr) =
            skewDeriv q ⟨s, by omega⟩ (iterComm q s (r' + 1) (by omega)) * FreeAlgebra.ι K idx -
              ((∏ j ∈ Finset.Icc s (s + (r' + 1)), if hj : j < k then q ⟨j, hj⟩ idx else 1) *
                q idx ⟨s, by omega⟩) •
                (FreeAlgebra.ι K idx *
                  skewDeriv q ⟨s, by omega⟩ (iterComm q s (r' + 1) (by omega))) := by
        simp only [iterComm, map_sub, map_smul, skewDeriv_mul, skewDeriv_ι_of_ne q hne,
          mul_zero, add_zero, zero_mul, zero_add, colTwist_ι, Algebra.smul_mul_assoc, smul_smul,
          mul_comm, idx]
      rw [hstep, ih', hsc_split]
      have hidx_eq : idx = ⟨(s + 1) + (r' + 1), by omega⟩ := Fin.ext (by simp [idx]; omega)
      have htarget :
          iterComm q (s + 1) (r' + 1) (by omega) =
            iterComm q (s + 1) r' (by omega) * FreeAlgebra.ι K idx -
              (∏ j ∈ Finset.Icc (s + 1) (s + 1 + r'), if hj : j < k then q ⟨j, hj⟩ idx else 1) •
                (FreeAlgebra.ι K idx * iterComm q (s + 1) r' (by omega)) := by
        simp only [iterComm, hidx_eq]
      change _ = (1 - ζ⁻¹) • iterComm q (s + 1) (r' + 1) (by omega)
      rw [htarget, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        mul_comm _ (1 - ζ⁻¹), ← smul_smul, smul_sub]

private lemma cycle_descRange_eval {k : ℕ} (q : Matrix (Fin k) (Fin k) K) (ζ : K)
    (hchain : ∀ (s t : ℕ) (hs : s < k) (ht : t < k), 1 ≤ s → s < t → t ≤ k - 2 →
      q ⟨s, hs⟩ ⟨t, ht⟩ * q ⟨t, ht⟩ ⟨s, hs⟩ = if t = s + 1 then ζ⁻¹ else 1) :
    ∀ (len : ℕ) (s : ℕ) (h : s + len ≤ k - 1) (hs1 : 1 ≤ s) (hlen : 1 ≤ len),
      iteratedSkewDeriv q (descRangeFin k s len (by omega))
        (iterComm q s (len - 1) (by omega)) =
        (1 - ζ⁻¹) ^ (len - 1) • (1 : FreeAlgebra K (Fin k)) := by
  intro len
  induction len with
  | zero => intro _ _ _ hlen; omega
  | succ len ih =>
    intro s h hs1 _
    rcases len with _ | len'
    · simp [descRangeFin, iterComm]
    · change iteratedSkewDeriv q (descRangeFin k (s + 1) (len' + 1) (by omega) ++ [⟨s, by omega⟩])
        (iterComm q s (len' + 1) (by omega)) =
          (1 - ζ⁻¹) ^ (len' + 1) • (1 : FreeAlgebra K (Fin k))
      rw [iteratedSkewDeriv_concat_apply]
      have h1 : skewDeriv q ⟨s, by omega⟩ (iterComm q s (len' + 1) (by omega)) =
          (1 - ζ⁻¹) • iterComm q (s + 1) len' (by omega) :=
        skewDeriv_start_iterComm_chain q ζ s (len' + 1) (by omega) (by omega)
          (by simpa using hchain s (s + 1) (by omega) (by omega) hs1 (by omega) (by omega))
          (fun t ht1 ht2 ↦ by
            have hne : t ≠ 1 := by omega
            simpa [hne] using hchain s (s + t) (by omega) (by omega) hs1 (by omega) (by omega))
      have ih' : iteratedSkewDeriv q (descRangeFin k (s + 1) (len' + 1) (by omega))
          (iterComm q (s + 1) len' (by omega)) =
            (1 - ζ⁻¹) ^ len' • (1 : FreeAlgebra K (Fin k)) :=
        ih (s + 1) (by omega) (by omega) (by omega)
      rw [h1, map_smul, ih', smul_smul, ← pow_succ']

private lemma cycle_total_prod_eq_one {k : ℕ} (hk : 3 ≤ k)
    {q : Matrix (Fin k) (Fin k) K} {ζ : K} (hζ0 : ζ ≠ 0)
    (hdiag : ∀ i : Fin k, q i i = ζ)
    (hmut : ∀ i j : Fin k, i < j →
      q i j * q j i = if (j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = k - 1)) then ζ⁻¹ else 1) :
    (∏ a : Fin k, ∏ b : Fin k, q a b) = 1 := by
  classical
  have hsplit : (∏ a : Fin k, ∏ b : Fin k, q a b) =
      (∏ i : Fin k, q i i) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2), q p.1 p.2 * q p.2 p.1 := by
    rw [← Fintype.prod_prod_type' (fun a b ↦ q a b)]
    let diagS : Finset (Fin k × Fin k) := Finset.univ.filter (fun p ↦ p.1 = p.2)
    let ltS : Finset (Fin k × Fin k) := Finset.univ.filter (fun p ↦ p.1 < p.2)
    let gtS : Finset (Fin k × Fin k) := Finset.univ.filter (fun p ↦ p.2 < p.1)
    have hdisj1 : Disjoint diagS ltS := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦
      ne_of_lt h2 h1
    have hdisj2 : Disjoint (diagS ∪ ltS) gtS := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      simp only [Finset.mem_union, diagS, ltS, gtS, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp1 hp2
      rcases hp1 with h | h <;> omega
    have hunion : (diagS ∪ ltS) ∪ gtS = Finset.univ := by
      ext p
      simp only [Finset.mem_union, diagS, ltS, gtS, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    conv_lhs => rw [← hunion, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
    have hdiag_prod : (∏ p ∈ diagS, q p.1 p.2) = ∏ i : Fin k, q i i :=
      Finset.prod_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb hab ↦ Prod.ext hab (by
          have ha' : a.1 = a.2 := (Finset.mem_filter.mp ha).2
          have hb' : b.1 = b.2 := (Finset.mem_filter.mp hb).2
          rw [← ha', ← hb', hab]))
        (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun p hp ↦ by have hp' : p.1 = p.2 := (Finset.mem_filter.mp hp).2; rw [hp'])
    have hgt_prod : (∏ p ∈ gtS, q p.1 p.2) = ∏ p ∈ ltS, q p.2 p.1 :=
      Finset.prod_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun a _ b _ hab ↦ Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab))
        (fun p hp ↦ ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hp).2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hdiag_prod, hgt_prod, mul_assoc, ← Finset.prod_mul_distrib]
  rw [hsplit]
  have hdiag_val : (∏ i : Fin k, q i i) = ζ ^ k := by simp [hdiag]
  let edgeS : Finset (Fin k × Fin k) :=
    (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)).filter
      (fun p ↦ p.2.1 = p.1.1 + 1 ∨ (p.1.1 = 0 ∧ p.2.1 = k - 1))
  have hmut_val :
      (∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2), q p.1 p.2 * q p.2 p.1) =
        (ζ⁻¹) ^ edgeS.card := by
    rw [Finset.prod_congr rfl (fun p hp ↦ hmut p.1 p.2 (Finset.mem_filter.mp hp).2),
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hedge_card : edgeS.card = k := by
    have hbij : edgeS.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij
        (fun p _ ↦ if p.2.1 = p.1.1 + 1 then p.1 else p.2)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro a ha b hb hab
        simp only [edgeS, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        split_ifs at hab with ha1 hb1 hb1
        · exact Prod.ext hab (Fin.ext (by rw [ha1, hb1, congrArg Fin.val hab]))
        · rcases hb.2 with h1 | ⟨_, hb_last⟩
          · exact absurd h1 hb1
          · have : a.1.1 = k - 1 := by rw [hab, hb_last]
            omega
        · rcases ha.2 with h1 | ⟨_, ha_last⟩
          · exact absurd h1 ha1
          · have : b.1.1 = k - 1 := by rw [← hab, ha_last]
            omega
        · rcases ha.2 with h1 | ⟨ha0, ha_last⟩
          · exact absurd h1 ha1
          · rcases hb.2 with h2 | ⟨hb0, hb_last⟩
            · exact absurd h2 hb1
            · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro i _
        by_cases hi : i.1 + 1 < k
        · refine ⟨(i, ⟨i.1 + 1, hi⟩), ?_, ?_⟩
          · simp only [edgeS, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
            exact ⟨by omega, Or.inl trivial⟩
          · simp
        · have hi_last : i.1 = k - 1 := by omega
          refine ⟨(⟨0, by omega⟩, i), ?_, ?_⟩
          · simp only [edgeS, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
            exact ⟨by omega, Or.inr hi_last⟩
          · have hne : ¬ i.1 = 0 + 1 := by omega
            simp [hne]
    simpa using hbij
  rw [hdiag_val, hmut_val, hedge_card, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow]

/-- Chordless $k$-cycle affine $A_{k-1}^{(1)}$ obstruction for diagonal Nichols algebras: in
characteristic `0`, if `k ≥ 3`, all entries of `q : Matrix (Fin k) (Fin k) K` are nonzero, all
diagonal entries equal `ζ ∉ {0, 1}`, adjacent cycle pairs have `q i j * q j i = ζ⁻¹`, and
non-adjacent distinct pairs have `q i j * q j i = 1`, then `NicholsAlgebra q` is
infinite-dimensional over `K`. -/
theorem not_finite_diagonal_of_cycle_braiding [CharZero K] {k : ℕ} (hk : 3 ≤ k)
    {q : Matrix (Fin k) (Fin k) K} {ζ : K} (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1)
    (hq0 : ∀ a b, q a b ≠ 0)
    (hdiag : ∀ i : Fin k, q i i = ζ)
    (hmut : ∀ i j : Fin k, i < j →
      q i j * q j i = if (j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = k - 1)) then ζ⁻¹ else 1) :
    ¬ Module.Finite K (NicholsAlgebra q) := by
  let u : FreeAlgebra K (Fin k) := iterComm q 0 (k - 1) (by omega)
  let last : Fin k := ⟨k - 1, by omega⟩
  let L : List (Fin k) := descRangeFin k 1 (k - 2) (by omega) ++ [last]
  let i₀ : Fin k := ⟨0, by omega⟩
  let α : Fin k → K := fun m ↦ ∏ j : Fin k, q j m
  have hu_hom : u ∈ FreeAlgebra.homogeneousSubmodule K (Fin k) k := by
    simpa [u, Nat.sub_add_cancel (by omega : 1 ≤ k)] using iterComm_hom q 0 (k - 1) (by omega)
  have hcol : ∀ m : Fin k, colTwist q m u = α m • u := fun m ↦ by
    simpa [u, α, prod_Icc_zero_eq_fin (by omega : 0 < k) (fun j ↦ q j m)] using
      colTwist_iterComm q 0 (k - 1) (by omega) m
  have hL0 : ∀ m ∈ L, skewDeriv q m u = 0 := fun m hm ↦ by
    simp only [L, List.mem_append, List.mem_singleton, mem_descRangeFin_iff] at hm
    have hm1 : 0 < m.1 := by
      rcases hm with ⟨h1, _⟩ | rfl
      · omega
      · dsimp [last]; omega
    exact skewDeriv_iterComm_of_gt q 0 (k - 1) (by omega) m hm1
  have hprod : α i₀ * (L.map α).prod = 1 := by
    dsimp only [L, i₀, last]
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      prod_map_descRangeFin (by omega) α, show 1 + (k - 2) = k - 1 by omega]
    have hcomb : (∏ j ∈ Finset.Ico 1 (k - 1), if hj : j < k then α ⟨j, hj⟩ else 1) *
        α ⟨k - 1, by omega⟩ =
        ∏ j ∈ Finset.Ico 1 k, if hj : j < k then α ⟨j, hj⟩ else 1 := by
      let g : ℕ → K := fun j ↦ if hj : j < k then α ⟨j, hj⟩ else 1
      change (∏ j ∈ Finset.Ico 1 (k - 1), g j) * α ⟨k - 1, by omega⟩ =
        ∏ j ∈ Finset.Ico 1 k, g j
      rw [prod_Ico_split_right g 1 k (by omega)]
      simp only [g, show k - 1 < k by omega, ↓reduceDIte]
    rw [hcomb, prod_Ico_one_eq_fin_div_zero (by omega : 0 < k) α]
    have htot := cycle_total_prod_eq_one hk hζ0 hdiag hmut
    simpa [α, Finset.prod_comm] using htot
  have hd0_prev : skewDeriv q i₀ (iterComm q 0 (k - 2) (by omega)) =
      (1 - ζ⁻¹) • iterComm q 1 (k - 3) (by omega) := by
    have h := skewDeriv_start_iterComm_chain q ζ 0 (k - 2) (by omega) (by omega)
      (by
        have hlt : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
        simpa using hmut ⟨0, by omega⟩ ⟨1, by omega⟩ hlt)
      (fun t ht1 ht2 ↦ by
        have hlt : (⟨0, by omega⟩ : Fin k) < ⟨t, by omega⟩ := by simp [Fin.lt_def]; omega
        have hne : ¬ (t = 1 ∨ t = k - 1) := by omega
        simpa [hne] using hmut ⟨0, by omega⟩ ⟨t, by omega⟩ hlt)
    simpa [i₀, show k - 2 - 1 = k - 3 by omega] using h
  let sc₁ : K := ∏ j ∈ Finset.Icc 1 (k - 2), if hj : j < k then q ⟨j, hj⟩ last else 1
  have hsc₁_ne : sc₁ ≠ 0 := by
    dsimp only [sc₁]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    split_ifs with hj
    · exact hq0 ⟨j, hj⟩ last
    · exact one_ne_zero
  have hsc_split :
      (∏ j ∈ Finset.Icc 0 (k - 2), if hj : j < k then q ⟨j, hj⟩ last else 1) =
        q i₀ last * sc₁ := by
    let f : ℕ → K := fun j ↦ if hj : j < k then q ⟨j, hj⟩ last else 1
    change (∏ j ∈ Finset.Icc 0 (k - 2), f j) = q i₀ last * (∏ j ∈ Finset.Icc 1 (k - 2), f j)
    rw [prod_Icc_split_left f 0 (k - 2) (Nat.zero_le _)]
    simp only [f, show (0 : ℕ) < k by omega, ↓reduceDIte, i₀]
  have hmut_last : q i₀ last * q last i₀ = ζ⁻¹ := by
    have hlt : i₀ < last := by simp [i₀, last, Fin.lt_def]; omega
    simpa [i₀, last] using hmut i₀ last hlt
  have hd_last : skewDeriv q last (skewDeriv q i₀ u) =
      (sc₁ * (1 - ζ⁻¹) * (1 - ζ⁻¹)) • iterComm q 1 (k - 3) (by omega) := by
    have hu_eq : u = iterComm q 0 ((k - 2) + 1) (by omega) := by
      simp only [u, show (k - 2) + 1 = k - 1 by omega]
    rw [hu_eq, skewDeriv_zero_iterComm_succ q (k - 2) (by omega)]
    have hlast_eq : (⟨(k - 2) + 1, by omega⟩ : Fin k) = last := Fin.ext (by simp [last]; omega)
    simp only [hlast_eq, map_sub, map_smul, skewDeriv_mul,
      skewDeriv_of_gt_skewDeriv_zero_iterComm q (k - 2) (by omega) last (by simp [last]; omega),
      zero_mul, zero_add, colTwist_skewDeriv_zero_iterComm q (k - 2) (by omega) last,
      skewDeriv_ι_self, mul_one, one_mul, mul_zero, add_zero]
    change sc₁ • skewDeriv q i₀ (iterComm q 0 (k - 2) (by omega)) -
      ((∏ j ∈ Finset.Icc 0 (k - 2), if hj : j < k then q ⟨j, hj⟩ last else 1) *
        q last i₀) • skewDeriv q i₀ (iterComm q 0 (k - 2) (by omega)) = _
    rw [hsc_split, show q i₀ last * sc₁ * q last i₀ = sc₁ * (q i₀ last * q last i₀) by ring,
      hmut_last, ← sub_smul, hd0_prev, smul_smul]
    congr 1
    ring
  have hchain_eval :
      iteratedSkewDeriv q (descRangeFin k 1 (k - 2) (by omega))
        (iterComm q 1 (k - 3) (by omega)) =
        (1 - ζ⁻¹) ^ (k - 3) • (1 : FreeAlgebra K (Fin k)) := by
    have h := cycle_descRange_eval q ζ (fun s t hs ht hs1 hst ht2 ↦ by
      have hlt : (⟨s, hs⟩ : Fin k) < ⟨t, ht⟩ := Fin.mk_lt_mk.mpr hst
      have hnot0 : ¬ (s = 0 ∧ t = k - 1) := by omega
      simpa [hnot0] using hmut ⟨s, hs⟩ ⟨t, ht⟩ hlt)
      (k - 2) 1 (by omega) le_rfl (by omega)
    simpa [show k - 2 - 1 = k - 3 by omega] using h
  have h1m_ne : 1 - ζ⁻¹ ≠ 0 := by
    intro h0
    have hinv : ζ⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    exact hζ1 (by rw [← inv_inv ζ, hinv, inv_one])
  let c : K := sc₁ * (1 - ζ⁻¹) * (1 - ζ⁻¹) * (1 - ζ⁻¹) ^ (k - 3)
  have hc0 : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hsc₁_ne h1m_ne) h1m_ne) (pow_ne_zero _ h1m_ne)
  have heval : iteratedSkewDeriv q (L ++ [i₀]) u = c • (1 : FreeAlgebra K (Fin k)) := by
    rw [iteratedSkewDeriv_concat_apply]
    dsimp only [L]
    rw [iteratedSkewDeriv_concat_apply, hd_last, map_smul, hchain_eval, smul_smul]
  exact not_finite_diagonal_of_iteratedSkewDeriv_unit (by omega : 0 < k) hu_hom L i₀ hc0 hcol hL0
    hprod heval

/-- Chordless $k$-cycle affine $A_{k-1}^{(1)}$ obstruction for general braided vector spaces. -/
theorem not_finite_braidedNicholsAlgebra_of_cycle_braiding [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V] [BraidedVectorSpace K V] {k : ℕ} (hk : 3 ≤ k) {v : Fin k → V}
    (hli : LinearIndependent K v) (q : Matrix (Fin k) (Fin k) K) {ζ : K} (hζ0 : ζ ≠ 0)
    (hζ1 : ζ ≠ 1) (hq0 : ∀ a b, q a b ≠ 0)
    (hbraid : ∀ a b, BraidedVectorSpace.braid (v a ⊗ₜ[K] v b) = q a b • (v b ⊗ₜ[K] v a))
    (hdiag : ∀ i : Fin k, q i i = ζ)
    (hmut : ∀ i j : Fin k, i < j →
      q i j * q j i = if (j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = k - 1)) then ζ⁻¹ else 1) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K V) :=
  not_finite_of_diagonal_span_fin hli q hq0 hbraid
    (not_finite_diagonal_of_cycle_braiding hk hζ0 hζ1 hq0 hdiag hmut)

end DiagonalCycleAndStar

/-! ### 4. Chordless Cycle Extraction in Finite Graphs of Minimum Degree at Least 2 -/

section GraphChordlessCycle

private def IsSimpleCycle {V : Type*} (adj : V → V → Prop) (k : ℕ) (f : Fin k → V) : Prop :=
  3 ≤ k ∧ Function.Injective f ∧
    (∀ i : Fin k, ∀ hi : i.1 + 1 < k, adj (f i) (f ⟨i.1 + 1, hi⟩)) ∧
    ∀ h0 : 0 < k, adj (f ⟨k - 1, by omega⟩) (f ⟨0, h0⟩)

private def IsSimplePath {V : Type*} (adj : V → V → Prop) (m : ℕ) (f : Fin m → V) : Prop :=
  Function.Injective f ∧ ∀ i : Fin m, ∀ hi : i.1 + 1 < m, adj (f i) (f ⟨i.1 + 1, hi⟩)

/-- Every nonempty finite simple graph in which every vertex has degree at least `2` contains a
chordless cycle of length `k ≥ 3`. -/
theorem exists_chordless_cycle_of_two_le_deg {V : Type*} [Fintype V] [Nonempty V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hirr : ∀ v : V, ¬ adj v v) (hsym : ∀ u v : V, adj u v → adj v u)
    (hdeg : ∀ v : V, 2 ≤ (Finset.univ.filter (adj v)).card) :
    ∃ (k : ℕ) (_ : 3 ≤ k) (f : Fin k ↪ V),
      ∀ i j : Fin k, i < j →
        (adj (f i) (f j) ↔ (j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = k - 1))) := by
  classical
  have hex_path : ∃ m : ℕ, 1 ≤ m ∧ ∃ f : Fin m → V, IsSimplePath adj m f := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨1, le_rfl, fun _ ↦ v₀, fun _ _ _ ↦ Subsingleton.elim _ _, fun i hi ↦ by omega⟩
  have hbound : ∀ m : ℕ, (∃ f : Fin m → V, IsSimplePath adj m f) → m ≤ Fintype.card V := by
    rintro m ⟨f, hinj, _⟩
    simpa using Fintype.card_le_of_injective f hinj
  let S_len : Set ℕ := {m | 1 ≤ m ∧ ∃ f : Fin m → V, IsSimplePath adj m f}
  have hS_ne : S_len.Nonempty := by
    obtain ⟨m, hm1, hf⟩ := hex_path; exact ⟨m, hm1, hf⟩
  have hS_bdd : BddAbove S_len := ⟨Fintype.card V, fun m hm ↦ hbound m hm.2⟩
  let m : ℕ := sSup S_len
  have hm_mem : m ∈ S_len := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨hm1, f, hf_inj, hf_adj⟩ := hm_mem
  have hm_max : ∀ n, n ∈ S_len → n ≤ m := fun n hn ↦ le_csSup hS_bdd hn
  have hnot_ext : ∀ w : V, adj (f ⟨m - 1, by omega⟩) w → ∃ i : Fin m, f i = w := by
    intro w hadj_w
    by_contra hnot
    push Not at hnot
    let g : Fin (m + 1) → V := fun i ↦ if hi : i.1 < m then f ⟨i.1, hi⟩ else w
    have hg_inj : Function.Injective g := by
      intro a b hab
      dsimp only [g] at hab
      split_ifs at hab with ha hb hb
      · have hval : a.1 = b.1 := congrArg (fun x : Fin m ↦ x.1) (hf_inj hab)
        exact Fin.ext hval
      · exact absurd hab (hnot ⟨a.1, ha⟩)
      · exact absurd hab.symm (hnot ⟨b.1, hb⟩)
      · exact Fin.ext (by omega)
    have hg_adj : ∀ i : Fin (m + 1), ∀ hi : i.1 + 1 < m + 1, adj (g i) (g ⟨i.1 + 1, hi⟩) := by
      intro i hi
      dsimp only [g]
      have hi1 : i.1 < m := by omega
      by_cases hi2 : i.1 + 1 < m
      · simp only [hi1, hi2, ↓reduceDIte]
        exact hf_adj ⟨i.1, hi1⟩ hi2
      · simp only [hi1, hi2, ↓reduceDIte]
        have heq : (⟨i.1, hi1⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [heq]
    have hmem_succ : m + 1 ∈ S_len := ⟨by omega, g, hg_inj, hg_adj⟩
    have := hm_max (m + 1) hmem_succ
    omega
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm_eq1 : m = 1 := by omega
    have hpos : 0 < (Finset.univ.filter (adj (f ⟨m - 1, by omega⟩))).card := by
      have := hdeg (f ⟨m - 1, by omega⟩); omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hadj_w : adj (f ⟨m - 1, by omega⟩) w := (Finset.mem_filter.mp hw).2
    obtain ⟨i, hi⟩ := hnot_ext w hadj_w
    have hi0 : i = ⟨m - 1, by omega⟩ := Fin.ext (by omega)
    rw [hi0] at hi
    rw [hi] at hadj_w
    exact hirr w hadj_w
  have hex_cycle : ∃ k : ℕ, ∃ c : Fin k → V, IsSimpleCycle adj k c := by
    let lastV : V := f ⟨m - 1, by omega⟩
    let prevV : V := f ⟨m - 2, by omega⟩
    let nbrs : Finset V := Finset.univ.filter (adj lastV)
    have hcard : 1 < nbrs.card := by dsimp only [nbrs]; have := hdeg lastV; omega
    obtain ⟨w, hw, hw_ne⟩ := Finset.exists_mem_ne hcard prevV
    have hadj_w : adj lastV w := (Finset.mem_filter.mp hw).2
    obtain ⟨r, hr⟩ := hnot_ext w hadj_w
    have hr_ne_last : r.1 ≠ m - 1 := fun heq ↦ by
      have hre : r = ⟨m - 1, by omega⟩ := Fin.ext heq
      rw [hre] at hr
      change adj (f ⟨m - 1, by omega⟩) w at hadj_w
      rw [hr] at hadj_w
      exact hirr w hadj_w
    have hr_ne_prev : r.1 ≠ m - 2 := fun heq ↦ by
      have hre : r = ⟨m - 2, by omega⟩ := Fin.ext heq
      rw [hre] at hr
      exact hw_ne hr.symm
    let k : ℕ := m - r.1
    have hk3 : 3 ≤ k := by omega
    let c : Fin k → V := fun i ↦ f ⟨r.1 + i.1, by omega⟩
    refine ⟨k, c, hk3, ?_, ?_, ?_⟩
    · intro a b hab
      have heq := congrArg Fin.val (hf_inj hab)
      exact Fin.ext (by dsimp at heq; omega)
    · intro i hi
      dsimp only [k] at hi
      exact hf_adj ⟨r.1 + i.1, by omega⟩ (by dsimp; omega)
    · intro h0
      have hlast : c ⟨k - 1, by omega⟩ = lastV := by
        dsimp only [c, lastV]; congr 1; exact Fin.ext (by dsimp [k]; omega)
      have hfirst : c ⟨0, h0⟩ = w := by
        dsimp only [c]; rw [← hr]; rfl
      rw [hlast, hfirst]
      exact hadj_w
  let k : ℕ := Nat.find hex_cycle
  obtain ⟨c, hk3, hc_inj, hc_adj, hc_close⟩ := Nat.find_spec hex_cycle
  have hmin : ∀ l < k, ¬ ∃ d : Fin l → V, IsSimpleCycle adj l d := fun l hl ↦
    Nat.find_min hex_cycle hl
  refine ⟨k, hk3, ⟨c, hc_inj⟩, fun i j hij ↦ ?_⟩
  constructor
  · intro hadj_ij
    by_contra hchord
    push Not at hchord
    have hlt_j : i.1 + 1 < j.1 := by
      have : i.1 < j.1 := hij
      have hne : j.1 ≠ i.1 + 1 := hchord.1
      omega
    have hlen_lt : j.1 - i.1 + 1 < k := by
      by_cases hi0 : i.1 = 0
      · have hj_ne : j.1 ≠ k - 1 := hchord.2 hi0
        omega
      · omega
    let l : ℕ := j.1 - i.1 + 1
    let d : Fin l → V := fun t ↦ c ⟨i.1 + t.1, by omega⟩
    refine hmin l hlen_lt ⟨d, by omega, ?_, ?_, ?_⟩
    · intro a b hab
      have heq := congrArg Fin.val (hc_inj hab)
      exact Fin.ext (by dsimp at heq; omega)
    · intro t ht
      dsimp only [l] at ht
      exact hc_adj ⟨i.1 + t.1, by omega⟩ (by dsimp; omega)
    · intro h0
      have hdl : d ⟨l - 1, by omega⟩ = c j := by
        dsimp only [d]; congr 1; exact Fin.ext (by dsimp [l]; omega)
      have hd0 : d ⟨0, h0⟩ = c i := by
        dsimp only [d]; rfl
      rw [hdl, hd0]
      exact hsym (c i) (c j) hadj_ij
  · rintro (hj | ⟨hi0, hj⟩)
    · have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hj
      rw [hj_eq]
      exact hc_adj i (by omega)
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext hj
      rw [hi_eq, hj_eq]
      exact hsym _ _ (hc_close (by omega))

end GraphChordlessCycle

/-! ### 5. Schur's Lemma and Real Non-Involution Reduction -/

section SchurAndRealReduction

universe u v

/-- Schur's lemma for central elements of a centralizer subgroup acting irreducibly on a
finite-dimensional vector space over an algebraically closed field. -/
theorem exists_scalar_of_isIrreducibleCentralizerRep_of_comm {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [Group G] {g : G}
    {W : Type u} [AddCommGroup W] [Module K W] [Module.Finite K W]
    {ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)}
    (hirr : IsIrreducibleCentralizerRep ρ)
    (z : Subgroup.centralizer ({g} : Set G))
    (hz : ∀ c : Subgroup.centralizer ({g} : Set G), z * c = c * z) :
    ∃ lam : K, ∀ w : W, ρ z w = lam • w := by
  have _ : Nontrivial W := hirr.1
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (ρ z).toLinearMap
  let E : Submodule K W := Module.End.eigenspace (ρ z).toLinearMap lam
  have hE_inv : ∀ c : Subgroup.centralizer ({g} : Set G), ∀ w ∈ E, ρ c w ∈ E := by
    intro c w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    change ρ z (ρ c w) = lam • ρ c w
    have hmul : ρ z (ρ c w) = ρ c (ρ z w) := by
      have h1 : (ρ (z * c)) w = (ρ (c * z)) w := by rw [hz c]
      simpa [map_mul] using h1
    rw [hmul, show ρ z w = lam • w from hw, map_smul]
  have hE_ne : E ≠ ⊥ := hlam
  rcases hirr.2 E hE_inv with hbot | htop
  · exact absurd hbot hE_ne
  · refine ⟨lam, fun w ↦ ?_⟩
    have hw : w ∈ E := htop ▸ Submodule.mem_top
    simpa [E, Module.End.mem_eigenspace_iff] using hw

/-- If `g ≠ 1` in a finite group `G` is real (`∃ t, conjAct t g = g⁻¹`) and not an involution
(`g ≠ g⁻¹`), and `M_G(g, ρ)` has finite-dimensional Nichols algebra for a finite-dimensional
irreducible representation `ρ` of `C_G(g)` over an algebraically closed char-`0` field `K`, then
`orderOf g` is even and at least `4`, and `g` acts by `-id_W` on `W`. -/
theorem even_orderOf_ge_four_neg_id_of_real_ne_inv {K : Type u} {G : Type v}
    [Field K] [CharZero K] [IsAlgClosed K] [Group G] [Finite G]
    {g : G} (hg1 : g ≠ 1) (hginv : g ≠ g⁻¹) (hreal : ∃ t : G, conjAct t g = g⁻¹)
    {W : Type u} [AddCommGroup W] [Module K W] [Module.Finite K W]
    {ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)}
    (hirr : IsIrreducibleCentralizerRep ρ)
    (hfin : Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G g ρ))) :
    Even (orderOf g) ∧ 4 ≤ orderOf g ∧
      ∀ w : W, ρ ⟨g, Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by subst h; rfl⟩ w = -w := by
  let gC : Subgroup.centralizer ({g} : Set G) :=
    ⟨g, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by subst hm; rfl⟩
  have hgC_comm : ∀ c : Subgroup.centralizer ({g} : Set G), gC * c = c * gC := fun c ↦
    Subtype.ext (Subgroup.mem_centralizer_iff.mp c.2 g rfl)
  obtain ⟨lam, hlam⟩ := exists_scalar_of_isIrreducibleCentralizerRep_of_comm hirr gC hgC_comm
  have _ : Nontrivial W := hirr.1
  obtain ⟨w, hw0⟩ := exists_ne (0 : W)
  have hpow : ∀ n : ℕ, ρ (gC ^ n) w = lam ^ n • w := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, hlam w, smul_smul, ← pow_succ]
  have hord_pos : 0 < orderOf g := orderOf_pos g
  have hlam_ord : lam ^ orderOf g = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
    rw [sub_smul, ← hpow, show gC ^ orderOf g = 1 from Subtype.ext (by simp [gC,
      pow_orderOf_eq_one]), map_one, one_smul]; exact sub_self w)).resolve_right hw0)
  have hlam0 : lam ≠ 0 := fun h0 ↦ zero_ne_one (by
    rwa [h0, zero_pow (Nat.ne_of_gt hord_pos)] at hlam_ord)
  let x₀ : conjClass G g := ⟨g, self_mem_conjClass g⟩
  let v₀ : InducedYDModule K G g ρ := InducedYDModule.single ρ x₀ w
  have hv₀_wt : v₀ ∈ TauCeti.Comodule.weightSpace K G _ g :=
    InducedYDModule.single_mem_weightSpace x₀ w
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
    hw0 (RackModuleBraidedSpace.lsingle_injective x₀ (h0.trans (map_zero _).symm))
  have hgv₀ : MonoidAlgebra.single g (1 : K) • v₀ = lam • v₀ := by
    rw [InducedYDModule.single_one_smul_single,
      show (⟨conjAct g x₀.1, _⟩ : conjClass G g) = x₀ from Subtype.ext (conjAct_self g),
      show conjActionCocycle g g x₀ = gC from Subtype.ext (by simp [x₀, gC]), hlam w]
    exact (InducedYDModule.lsingle ρ x₀).map_smul lam w
  have hlam_ne_one : lam ≠ 1 := fun hlam1 ↦
    not_finite_braidedNicholsAlgebra_of_braid_self_eq_self hv₀_ne (by
      rw [InducedYDModule.braid_eq_ydBraid, ydBraid_tmul_of_mem_weightSpace hv₀_wt, hgv₀,
        hlam1, one_smul]) hfin
  have hlam_sq : lam ^ 2 = 1 := by
    by_contra hsq_ne
    obtain ⟨t, ht⟩ := hreal
    let v₁ : InducedYDModule K G g ρ := MonoidAlgebra.single t (1 : K) • v₀
    have hv₁_wt : v₁ ∈ TauCeti.Comodule.weightSpace K G _ g⁻¹ := by
      have h := ydAct_mem_weightSpace t g hv₀_wt; rwa [ht] at h
    have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hv₀_ne ((ydActEquiv K G _ t).injective (by simpa using h0))
    have hproj0 : ∀ {a b : G} {u v : InducedYDModule K G g ρ} {r s : K}, a ≠ b →
        u ∈ TauCeti.Comodule.weightSpace K G _ a → v ∈ TauCeti.Comodule.weightSpace K G _ b →
        u ≠ 0 → r • u + s • v = 0 → r = 0 := fun {a _ _ _ _ _} hab hu hv hu0 hsum ↦ by
      have hp := congrArg (TauCeti.Comodule.weightProj K G _ a) hsum
      rw [map_add, map_smul, map_smul, map_zero, TauCeti.Comodule.weightProj_of_mem hu,
        TauCeti.Comodule.weightProj_of_mem_of_ne hab hv, smul_zero, add_zero] at hp
      exact (smul_eq_zero.mp hp).resolve_right hu0
    have hli : LinearIndependent K ![v₀, v₁] := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      rw [Fin.sum_univ_two] at hc; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      fin_cases i
      · exact hproj0 hginv hv₀_wt hv₁_wt hv₀_ne hc
      · exact hproj0 hginv.symm hv₁_wt hv₀_wt hv₁_ne (by rwa [add_comm])
    have hmul_smul : ∀ (a b : G) (v : InducedYDModule K G g ρ),
        MonoidAlgebra.single a (1 : K) • (MonoidAlgebra.single b (1 : K) • v) =
          MonoidAlgebra.single (a * b) (1 : K) • v := fun a b v ↦ by
      rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
    have hginv_v₀ : MonoidAlgebra.single g⁻¹ (1 : K) • v₀ = lam⁻¹ • v₀ :=
      (ydActEquiv K G _ g).injective (by
        rw [ydActEquiv_apply, ydActEquiv_apply, hmul_smul, mul_inv_cancel,
          single_one_one_smul, single_one_smul_smul, hgv₀, smul_smul, inv_mul_cancel₀ hlam0,
          one_smul])
    have hginv_t : g⁻¹ * t = t * g := by rw [← ht, conjAct_apply, inv_mul_cancel_right]
    have hg_t : g * t = t * g⁻¹ := by
      have h1 : t * (g⁻¹ * t⁻¹) = g := by
        simpa [conjAct_apply, mul_assoc] using congrArg Inv.inv ht
      calc g * t = (t * (g⁻¹ * t⁻¹)) * t := by rw [h1]
        _ = t * g⁻¹ := by group
    have hbr : ∀ {a : G} {u w' : InducedYDModule K G g ρ} {r : K},
        u ∈ TauCeti.Comodule.weightSpace K G _ a → MonoidAlgebra.single a (1 : K) • w' = r • w' →
        BraidedVectorSpace.braid (u ⊗ₜ[K] w') = r • (w' ⊗ₜ[K] u) := fun hu hw' ↦ by
      rw [InducedYDModule.braid_eq_ydBraid, ydBraid_tmul_of_mem_weightSpace hu, hw',
        TensorProduct.smul_tmul']
    exact not_finite_braidedNicholsAlgebra_of_cartanA11_ne_sq_one
      (q₀₀ := lam) (q₀₁ := lam⁻¹) (q₁₀ := lam⁻¹) hli hsq_ne (by field_simp [hlam0])
      (hbr hv₀_wt hgv₀)
      (hbr hv₁_wt (by
        rw [hmul_smul, hginv_t, ← hmul_smul, hgv₀, single_one_smul_smul]))
      (hbr hv₀_wt (by
        rw [hmul_smul, hg_t, ← hmul_smul, hginv_v₀, single_one_smul_smul]))
      (hbr hv₁_wt hginv_v₀) hfin
  have hlam_neg : lam = -1 :=
    (sq_eq_one_iff.mp hlam_sq).resolve_left hlam_ne_one
  have heven : Even (orderOf g) := by
    by_contra hne
    have hodd : Odd (orderOf g) := Nat.not_even_iff_odd.mp hne
    rw [hlam_neg, hodd.neg_one_pow] at hlam_ord
    have h2 : (2 : K) = 0 := by linear_combination -hlam_ord
    exact two_ne_zero h2
  have hord_ne1 : orderOf g ≠ 1 := fun h1 ↦ hg1 (orderOf_eq_one_iff.mp h1)
  have hord_ne2 : orderOf g ≠ 2 := fun h2 ↦ hginv (by
    have hsq : g ^ 2 = 1 := h2 ▸ pow_orderOf_eq_one g
    rw [sq] at hsq
    exact mul_eq_one_iff_eq_inv.mp hsq)
  have hge4 : 4 ≤ orderOf g := by
    rcases heven with ⟨k, hk⟩
    omega
  refine ⟨heven, hge4, fun u ↦ ?_⟩
  rw [hlam u, hlam_neg, neg_one_smul]

end SchurAndRealReduction

end NicholsAlgebra
