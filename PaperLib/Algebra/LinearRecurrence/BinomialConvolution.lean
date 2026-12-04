module

public import PaperLib.Algebra.LinearRecurrence.BinetOperator
public import PaperLib.Algebra.LinearRecurrence.Closure

import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial Convolution of Linear Recurrence Sequences

This module defines the binomial (Hurwitz) convolution
`(u ⋆_bin v) n = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * u k * v (n - k)`
of two sequences `u v : ℕ → R` over an arbitrary commutative semiring `R`, develops its
algebraic and Binet-sum properties, and proves quantitative closure of linear recurrence solutions
and C-finite sequences under binomial convolution over any commutative ring `R`.

Using the Pascal shift-derivation identity
`S (binomialConv u v) = binomialConv (S u) v + binomialConv u (S v)` and the Cayley–Hamilton
shift-module criterion (`LinearRecurrence.exists_isSolution_of_mem_span_of_shift_mem`), we show that
if `u` solves `E₁` of order `d₁` and `v` solves `E₂` of order `d₂`, then `binomialConv u v`
solves a linear recurrence of order at most `d₁ * d₂`, and the binomial self-convolution
`binomialConv u u` solves a linear recurrence of order at most `d₁ * (d₁ + 1) / 2`.

## Main declarations

* `LinearRecurrence.binomialConv`, `LinearRecurrence.binomialConv_def`,
  `LinearRecurrence.binomialConv_apply`: binomial convolution of two sequences `u, v : ℕ → R`.
* `LinearRecurrence.binomialConv_zero`, `LinearRecurrence.binomialConv_comm`,
  `LinearRecurrence.binomialConv_add`, `LinearRecurrence.add_binomialConv`,
  `LinearRecurrence.smul_binomialConv`, `LinearRecurrence.binomialConv_smul`,
  `LinearRecurrence.binomialConv_zero_left`, `LinearRecurrence.binomialConv_zero_right`,
  `LinearRecurrence.binomialConv_one_left`, `LinearRecurrence.binomialConv_one_right`: algebraic
  properties of binomial convolution over a commutative semiring.
* `LinearRecurrence.binomialConv_geom`, `LinearRecurrence.binomialConv_binetSeq`: binomial
  convolution of geometric sequences and Binet exponential sums.
* `LinearRecurrence.shift_binomialConv`: Pascal shift-derivation rule for `binomialConv`.
* `LinearRecurrence.exists_isSolution_binomialConv`, `LinearRecurrence.IsCFinite.binomialConv`,
  `LinearRecurrence.exists_isSolution_binomialConv_self`: quantitative C-finite closure under
  joint binomial convolution (order `≤ E₁.order * E₂.order`) and binomial self-convolution
  (order `≤ E.order * (E.order + 1) / 2`) over any commutative ring.
* `LinearRecurrence.exists_isCFinite_binomialConv_int`,
  `LinearRecurrence.exists_not_isCFinite_binomialConv_int`: positive and negative witnesses on `ℤ`.
-/

public section

open Finset

namespace LinearRecurrence

/-! ### 1. Definition and Algebraic Properties over Commutative Semirings -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The binomial (Hurwitz) convolution of two sequences `u v : ℕ → R`, defined at index `n` by
`∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * u k * v (n - k)`. -/
@[expose]
def binomialConv (u v : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * u k * v (n - k)

/-- Unfolding formula for `LinearRecurrence.binomialConv`. -/
theorem binomialConv_def (u v : ℕ → R) :
    binomialConv u v =
      fun n ↦ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * u k * v (n - k) :=
  rfl

/-- Evaluation of `LinearRecurrence.binomialConv` at index `n : ℕ`. -/
@[simp, grind =]
theorem binomialConv_apply (u v : ℕ → R) (n : ℕ) :
    binomialConv u v n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * u k * v (n - k) :=
  rfl

/-- At `n = 0`, `binomialConv u v 0 = u 0 * v 0`. -/
theorem binomialConv_zero (u v : ℕ → R) :
    binomialConv u v 0 = u 0 * v 0 := by
  simp [binomialConv_apply]

/-- Binomial convolution is commutative over any commutative semiring. -/
theorem binomialConv_comm (u v : ℕ → R) :
    binomialConv u v = binomialConv v u := by
  ext n
  simp only [binomialConv_apply]
  refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.mem_range] at hk₁ hk₂
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.choose_symm hle, Nat.sub_sub_self hle]
    ring

/-- Binomial convolution distributes over addition on the right. -/
theorem binomialConv_add (u v w : ℕ → R) :
    binomialConv u (v + w) = binomialConv u v + binomialConv u w := by
  ext n
  simp only [Pi.add_apply, binomialConv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Binomial convolution distributes over addition on the left. -/
theorem add_binomialConv (u v w : ℕ → R) :
    binomialConv (u + v) w = binomialConv u w + binomialConv v w := by
  rw [binomialConv_comm, binomialConv_add, binomialConv_comm w u, binomialConv_comm w v]

/-- Scalar multiplication pulls out of the left argument of `binomialConv`. -/
theorem smul_binomialConv (c : R) (u v : ℕ → R) :
    binomialConv (c • u) v = c • binomialConv u v := by
  ext n
  simp only [Pi.smul_apply, smul_eq_mul, binomialConv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Scalar multiplication pulls out of the right argument of `binomialConv`. -/
theorem binomialConv_smul (c : R) (u v : ℕ → R) :
    binomialConv u (c • v) = c • binomialConv u v := by
  rw [binomialConv_comm, smul_binomialConv, binomialConv_comm]

/-- Convolving on the left with the zero sequence yields the zero sequence. -/
@[simp]
theorem binomialConv_zero_left (u : ℕ → R) :
    binomialConv (0 : ℕ → R) u = 0 := by
  ext n
  simp [binomialConv_apply]

/-- Convolving on the right with the zero sequence yields the zero sequence. -/
@[simp]
theorem binomialConv_zero_right (u : ℕ → R) :
    binomialConv u (0 : ℕ → R) = 0 := by
  rw [binomialConv_comm, binomialConv_zero_left]

/-- Convolving on the right with the constant-one sequence `1` gives the binomial transform
`n ↦ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * u k`. -/
theorem binomialConv_one_right (u : ℕ → R) (n : ℕ) :
    binomialConv u (1 : ℕ → R) n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * u k := by
  simp [binomialConv_apply]

/-- Convolving on the left with the constant-one sequence `1` gives the binomial transform
`n ↦ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * u k`. -/
theorem binomialConv_one_left (u : ℕ → R) (n : ℕ) :
    binomialConv (1 : ℕ → R) u n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * u k := by
  rw [binomialConv_comm, binomialConv_one_right]

/-- **Binomial theorem for geometric sequences.** The binomial convolution of `n ↦ a ^ n` and
`n ↦ b ^ n` is `n ↦ (a + b) ^ n`. -/
theorem binomialConv_geom (a b : R) (n : ℕ) :
    binomialConv (fun k : ℕ ↦ a ^ k) (fun k : ℕ ↦ b ^ k) n = (a + b) ^ n := by
  rw [binomialConv_apply, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma sum_range_mul_sum_mul_sum {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (n : ℕ) (c : ℕ → R) (f : ι₁ → ℕ → R) (g : ι₂ → ℕ → R) :
    (∑ k ∈ Finset.range (n + 1), c k * (∑ i ∈ s₁, f i k) * (∑ j ∈ s₂, g j (n - k))) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ Finset.range (n + 1), c k * f i k * g j (n - k) := by
  calc
    (∑ k ∈ Finset.range (n + 1), c k * (∑ i ∈ s₁, f i k) * (∑ j ∈ s₂, g j (n - k)))
      = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ s₁, ∑ j ∈ s₂, c k * f i k * g j (n - k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
    _ = ∑ i ∈ s₁, ∑ k ∈ Finset.range (n + 1), ∑ j ∈ s₂, c k * f i k * g j (n - k) :=
        Finset.sum_comm
    _ = ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ Finset.range (n + 1), c k * f i k * g j (n - k) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- **Binet expansion of binomial convolution.** The binomial convolution of two Binet exponential
sums `binetSeq A α` and `binetSeq B β` is the Binet exponential sum indexed by `Fin (d₁ * d₂)`
with pairwise coefficients `A i * B j` and pairwise base sums `α i + β j`. -/
theorem binomialConv_binetSeq {d₁ d₂ : ℕ} (A α : Fin d₁ → R) (B β : Fin d₂ → R) (n : ℕ) :
    binomialConv (binetSeq A α) (binetSeq B β) n =
      binetSeq (fun k : Fin (d₁ * d₂) ↦ A (finProdFinEquiv.symm k).1 * B (finProdFinEquiv.symm k).2)
        (fun k : Fin (d₁ * d₂) ↦ α (finProdFinEquiv.symm k).1 + β (finProdFinEquiv.symm k).2)
        n := by
  rw [binomialConv_apply, binetSeq_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp_rw [finProdFinEquiv.symm_apply_apply, binetSeq_apply]
  rw [sum_range_mul_sum_mul_sum Finset.univ Finset.univ n (fun k ↦ (Nat.choose n k : R))
    (fun i k ↦ A i * α i ^ k) (fun j m ↦ B j * β j ^ m)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hgeom := binomialConv_geom (α i) (β j) n
  rw [binomialConv_apply] at hgeom
  rw [← hgeom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Pascal shift-derivation rule.** The forward shift of `binomialConv u v` equals the sum of
the binomial convolutions with each argument shifted once:
`S (binomialConv u v) = binomialConv (S u) v + binomialConv u (S v)`. -/
theorem shift_binomialConv (u v : ℕ → R) :
    (fun n ↦ binomialConv u v (n + 1)) =
      binomialConv (fun n ↦ u (n + 1)) v + binomialConv u (fun n ↦ v (n + 1)) := by
  ext n
  simp only [Pi.add_apply, binomialConv_apply]
  rw [Finset.sum_range_succ' (fun k ↦ (Nat.choose (n + 1) k : R) * u k * v (n + 1 - k)) (n + 1)]
  have hsplit :
      ∑ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (k + 1) : R) * u (k + 1) * v (n + 1 - (k + 1)) =
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * u (k + 1) * v (n - k)) +
          ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n (k + 1) : R) * u (k + 1) * v (n - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ n k, Nat.cast_add, Nat.add_sub_add_right]
    ring
  have htail :
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n (k + 1) : R) * u (k + 1) * v (n - k)) +
          (Nat.choose (n + 1) 0 : R) * u 0 * v (n + 1 - 0) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * u k * v (n - k + 1) := by
    rw [Finset.sum_range_succ (fun k ↦ (Nat.choose n (k + 1) : R) * u (k + 1) * v (n - k)) n]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right,
      Nat.cast_one, Nat.sub_zero]
    rw [Finset.sum_range_succ' (fun k ↦ (Nat.choose n k : R) * u k * v (n - k + 1)) n]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
    refine congrArg (· + 1 * u 0 * v (n + 1)) (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hk_lt : k < n := Finset.mem_range.mp hk
    congr 2
    omega
  rw [hsplit, add_assoc, htail]

end CommSemiring

/-! ### 2. Quantitative C-Finite Closure over Commutative Rings -/

section CommRing

variable {R : Type*} [CommRing R]

private lemma card_upperTriangular_prod (d : ℕ) :
    2 * (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≤ p.2)).card = d * (d + 1) := by
  let S : Finset (Fin d × Fin d) := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≤ p.2)
  let T : Finset (Fin d × Fin d) := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.2 < p.1)
  let D : Finset (Fin d × Fin d) := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2)
  have hST_union : S ∪ T = Finset.univ := by
    ext p
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt p.1 p.2
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hpS hpT
    exact not_lt.mpr hpS hpT
  have hcard_univ : S.card + T.card = d * d := by
    rw [← Finset.card_union_of_disjoint hST_disj, hST_union, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hTD_disj : Disjoint T D := by
    rw [Finset.disjoint_left]
    intro p hpT hpD
    simp only [T, D, Finset.mem_filter, Finset.mem_univ, true_and] at hpT hpD
    exact hpT.ne' hpD
  have hTD_union : T ∪ D = S.map (Equiv.prodComm (Fin d) (Fin d)).toEmbedding := by
    ext ⟨x, y⟩
    simp only [T, D, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.exists,
      Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨y, x, ?_, rfl, rfl⟩
      rcases h with hlt | heq
      · exact hlt.le
      · exact heq.ge
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact (lt_or_eq_of_le hab).imp_right Eq.symm
  have hcard_D : D.card = d := by
    have hD_eq : D = Finset.univ.image (fun i : Fin d ↦ (i, i)) := by
      ext ⟨x, y⟩
      simp [D, eq_comm]
    rw [hD_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have hcard_TD : T.card + d = S.card := by
    calc
      T.card + d = T.card + D.card := by rw [hcard_D]
      _ = (T ∪ D).card := (Finset.card_union_of_disjoint hTD_disj).symm
      _ = S.card := by rw [hTD_union, Finset.card_map]
  have hmul : d * (d + 1) = d * d + d := by ring
  change 2 * S.card = d * (d + 1)
  omega

/-- **Quantitative joint binomial convolution closure.** If `u` solves `E₁` and `v` solves `E₂`
over a commutative ring `R`, then `binomialConv u v` solves some linear recurrence `E` over `R`
of order at most `E₁.order * E₂.order`. -/
theorem exists_isSolution_binomialConv {E₁ E₂ : LinearRecurrence R} {u v : ℕ → R}
    (hu : E₁.IsSolution u) (hv : E₂.IsSolution v) :
    ∃ E : LinearRecurrence R, E.order ≤ E₁.order * E₂.order ∧ E.IsSolution (binomialConv u v) := by
  let w : Fin (E₁.order * E₂.order) → (ℕ → R) := fun k ↦
    binomialConv (E₁.basis (finProdFinEquiv.symm k).1 : ℕ → R)
      (E₂.basis (finProdFinEquiv.symm k).2 : ℕ → R)
  have hconv_mem {f g : ℕ → R} (hf : f ∈ E₁.solSpace) (hg : g ∈ E₂.solSpace) :
      binomialConv f g ∈ Submodule.span R (Set.range w) := by
    have hf_eq : f = ∑ i : Fin E₁.order,
        (E₁.basis.repr ⟨f, hf⟩ i) • (E₁.basis i : ℕ → R) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (E₁.basis.sum_repr ⟨f, hf⟩).symm
    have hg_eq : g = ∑ j : Fin E₂.order,
        (E₂.basis.repr ⟨g, hg⟩ j) • (E₂.basis j : ℕ → R) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (E₂.basis.sum_repr ⟨g, hg⟩).symm
    have hbilin :
        binomialConv (∑ i : Fin E₁.order, (E₁.basis.repr ⟨f, hf⟩ i) • (E₁.basis i : ℕ → R))
            (∑ j : Fin E₂.order, (E₂.basis.repr ⟨g, hg⟩ j) • (E₂.basis j : ℕ → R)) =
          ∑ i : Fin E₁.order, ∑ j : Fin E₂.order,
            (E₁.basis.repr ⟨f, hf⟩ i * E₂.basis.repr ⟨g, hg⟩ j) •
              w (finProdFinEquiv (i, j)) := by
      ext n
      simp only [binomialConv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w,
        finProdFinEquiv.symm_apply_apply]
      rw [sum_range_mul_sum_mul_sum Finset.univ Finset.univ n (fun k ↦ (Nat.choose n k : R))
        (fun i k ↦ (E₁.basis.repr ⟨f, hf⟩ i) * (E₁.basis i : ℕ → R) k)
        (fun j m ↦ (E₂.basis.repr ⟨g, hg⟩ j) * (E₂.basis j : ℕ → R) m)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hf_eq, hg_eq, hbilin]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨finProdFinEquiv (i, j), rfl⟩)
  have hw_shift (k : Fin (E₁.order * E₂.order)) :
      (fun n ↦ w k (n + 1)) ∈ Submodule.span R (Set.range w) := by
    dsimp only [w]
    rw [shift_binomialConv]
    exact Submodule.add_mem _
      (hconv_mem (shift_mem_solSpace (E₁.basis _).2 1) (E₂.basis _).2)
      (hconv_mem (E₁.basis _).2 (shift_mem_solSpace (E₂.basis _).2 1))
  obtain ⟨E, hord, hall⟩ := exists_isSolution_of_mem_span_of_shift_mem w hw_shift
  exact ⟨E, hord, hall (binomialConv u v)
    (hconv_mem ((E₁.is_sol_iff_mem_solSpace u).mp hu) ((E₂.is_sol_iff_mem_solSpace v).mp hv))⟩

/-- The binomial convolution of two C-finite sequences over a commutative ring is C-finite. -/
theorem IsCFinite.binomialConv {u v : ℕ → R} (hu : IsCFinite u) (hv : IsCFinite v) :
    IsCFinite (LinearRecurrence.binomialConv u v) := by
  obtain ⟨E₁, h₁⟩ := (isCFinite_iff u).mp hu
  obtain ⟨E₂, h₂⟩ := (isCFinite_iff v).mp hv
  obtain ⟨E, _, hE⟩ := exists_isSolution_binomialConv h₁ h₂
  exact hE.isCFinite

/-- **Quantitative binomial self-convolution closure.** If `u` solves `E` over a commutative ring
`R`, then `binomialConv u u` solves some linear recurrence `E'` over `R` of order at most
`E.order * (E.order + 1) / 2`. -/
theorem exists_isSolution_binomialConv_self {E : LinearRecurrence R} {u : ℕ → R}
    (hu : E.IsSolution u) :
    ∃ E' : LinearRecurrence R,
      E'.order ≤ E.order * (E.order + 1) / 2 ∧ E'.IsSolution (binomialConv u u) := by
  let S : Finset (Fin E.order × Fin E.order) :=
    Finset.univ.filter (fun p : Fin E.order × Fin E.order ↦ p.1 ≤ p.2)
  let e : Fin S.card ≃ S := S.equivFin.symm
  let w : Fin S.card → (ℕ → R) := fun k ↦
    binomialConv (E.basis (e k).1.1 : ℕ → R) (E.basis (e k).1.2 : ℕ → R)
  have hpair_mem (i j : Fin E.order) :
      binomialConv (E.basis i : ℕ → R) (E.basis j : ℕ → R) ∈ Submodule.span R (Set.range w) := by
    by_cases hij : i ≤ j
    · have hijS : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      refine Submodule.subset_span ⟨e.symm ⟨(i, j), hijS⟩, ?_⟩
      dsimp only [w, e]
      simp
    · have hji : j ≤ i := (not_le.mp hij).le
      have hjiS : (j, i) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩
      rw [binomialConv_comm]
      refine Submodule.subset_span ⟨e.symm ⟨(j, i), hjiS⟩, ?_⟩
      dsimp only [w, e]
      simp
  have hconv_mem {f g : ℕ → R} (hf : f ∈ E.solSpace) (hg : g ∈ E.solSpace) :
      binomialConv f g ∈ Submodule.span R (Set.range w) := by
    have hf_eq : f = ∑ i : Fin E.order,
        (E.basis.repr ⟨f, hf⟩ i) • (E.basis i : ℕ → R) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (E.basis.sum_repr ⟨f, hf⟩).symm
    have hg_eq : g = ∑ j : Fin E.order,
        (E.basis.repr ⟨g, hg⟩ j) • (E.basis j : ℕ → R) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (E.basis.sum_repr ⟨g, hg⟩).symm
    have hbilin :
        binomialConv (∑ i : Fin E.order, (E.basis.repr ⟨f, hf⟩ i) • (E.basis i : ℕ → R))
            (∑ j : Fin E.order, (E.basis.repr ⟨g, hg⟩ j) • (E.basis j : ℕ → R)) =
          ∑ i : Fin E.order, ∑ j : Fin E.order,
            (E.basis.repr ⟨f, hf⟩ i * E.basis.repr ⟨g, hg⟩ j) •
              binomialConv (E.basis i : ℕ → R) (E.basis j : ℕ → R) := by
      ext n
      simp only [binomialConv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_range_mul_sum_mul_sum Finset.univ Finset.univ n (fun k ↦ (Nat.choose n k : R))
        (fun i k ↦ (E.basis.repr ⟨f, hf⟩ i) * (E.basis i : ℕ → R) k)
        (fun j m ↦ (E.basis.repr ⟨g, hg⟩ j) * (E.basis j : ℕ → R) m)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hf_eq, hg_eq, hbilin]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (hpair_mem i j)
  have hw_shift (k : Fin S.card) :
      (fun n ↦ w k (n + 1)) ∈ Submodule.span R (Set.range w) := by
    dsimp only [w]
    rw [shift_binomialConv]
    exact Submodule.add_mem _
      (hconv_mem (shift_mem_solSpace (E.basis _).2 1) (E.basis _).2)
      (hconv_mem (E.basis _).2 (shift_mem_solSpace (E.basis _).2 1))
  obtain ⟨E', hord, hall⟩ := exists_isSolution_of_mem_span_of_shift_mem w hw_shift
  have hcard : S.card = E.order * (E.order + 1) / 2 := by
    have h2 := card_upperTriangular_prod E.order
    change 2 * S.card = E.order * (E.order + 1) at h2
    omega
  have hu_mem : u ∈ E.solSpace := (E.is_sol_iff_mem_solSpace u).mp hu
  exact ⟨E', hcard ▸ hord, hall (binomialConv u u) (hconv_mem hu_mem hu_mem)⟩

end CommRing

/-! ### 3. Positive and Negative Witnesses on `ℤ` -/

section Witnesses

/-- Positive witness on `ℤ`: the binomial convolution of `n ↦ (2 : ℤ) ^ n` and `n ↦ (3 : ℤ) ^ n`
is `n ↦ (5 : ℤ) ^ n`, which is C-finite. -/
theorem exists_isCFinite_binomialConv_int :
    ∃ u v : ℕ → ℤ, IsCFinite u ∧ IsCFinite v ∧ IsCFinite (binomialConv u v) ∧
      binomialConv u v = fun n : ℕ ↦ (5 : ℤ) ^ n := by
  refine ⟨fun n ↦ (2 : ℤ) ^ n, fun n ↦ (3 : ℤ) ^ n, ?_, ?_, ?_, ?_⟩
  · refine IsSolution.isCFinite (E := ⟨1, ![2]⟩) fun n ↦ ?_
    simp [pow_succ, mul_comm]
  · refine IsSolution.isCFinite (E := ⟨1, ![3]⟩) fun n ↦ ?_
    simp [pow_succ, mul_comm]
  · refine IsSolution.isCFinite (E := ⟨1, ![5]⟩) fun n ↦ ?_
    have heq : binomialConv (fun k : ℕ ↦ (2 : ℤ) ^ k) (fun k : ℕ ↦ (3 : ℤ) ^ k) =
        fun k : ℕ ↦ (5 : ℤ) ^ k := by
      ext k
      rw [binomialConv_geom]
      norm_num
    rw [heq]
    simp [pow_succ, mul_comm]
  · ext n
    rw [binomialConv_geom]
    norm_num

/-- Negative witness on `ℤ`: convolving the C-finite constant-one sequence with the
super-exponential sequence `n ↦ (2 : ℤ) ^ (n * n)` yields a non-C-finite sequence. -/
theorem exists_not_isCFinite_binomialConv_int :
    ∃ u v : ℕ → ℤ, IsCFinite u ∧ ¬ IsCFinite v ∧ ¬ IsCFinite (binomialConv u v) := by
  let u : ℕ → ℤ := 1
  let v : ℕ → ℤ := fun n ↦ (2 : ℤ) ^ (n * n)
  have hv_nonneg (k : ℕ) : 0 ≤ v k := pow_nonneg (by norm_num) _
  have hw_nonneg (m : ℕ) : 0 ≤ binomialConv u v m := by
    rw [binomialConv_apply]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hu1 : u k = 1 := rfl
    rw [hu1, mul_one]
    exact mul_nonneg (Nat.cast_nonneg _) (hv_nonneg (m - k))
  have hw_lower (m : ℕ) : (2 : ℤ) ^ (m * m) ≤ binomialConv u v m := by
    rw [binomialConv_apply]
    have hmem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ m)
    have hsingle : (Nat.choose m 0 : ℤ) * u 0 * v (m - 0) = (2 : ℤ) ^ (m * m) := by
      have hu0 : u 0 = 1 := rfl
      simp [hu0, v]
    calc
      (2 : ℤ) ^ (m * m) = (Nat.choose m 0 : ℤ) * u 0 * v (m - 0) := hsingle.symm
      _ ≤ ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℤ) * u k * v (m - k) := by
        refine Finset.single_le_sum (f := fun k ↦ (Nat.choose m k : ℤ) * u k * v (m - k))
          (fun k _ ↦ ?_) hmem
        have huk : u k = 1 := rfl
        rw [huk, mul_one]
        exact mul_nonneg (Nat.cast_nonneg _) (hv_nonneg (m - k))
  have hw_upper (m : ℕ) : binomialConv u v m ≤ (2 : ℤ) ^ (m * m + m) := by
    rw [binomialConv_apply]
    have hterm :
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℤ) * u k * v (m - k) ≤
          ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℤ) * (2 : ℤ) ^ (m * m) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have huk : u k = 1 := rfl
      rw [huk, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsq : (m - k) * (m - k) ≤ m * m := Nat.mul_le_mul (Nat.sub_le m k) (Nat.sub_le m k)
      exact pow_le_pow_right₀ (by norm_num) hsq
    have hchoose : (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℤ)) = (2 : ℤ) ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    calc
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℤ) * u k * v (m - k)
        ≤ ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℤ) * (2 : ℤ) ^ (m * m) := hterm
      _ = (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℤ)) * (2 : ℤ) ^ (m * m) := by
        rw [← Finset.sum_mul]
      _ = (2 : ℤ) ^ m * (2 : ℤ) ^ (m * m) := by rw [hchoose]
      _ = (2 : ℤ) ^ (m * m + m) := by rw [← pow_add, add_comm]
  have hnot_cfinite_of_bounds (f : ℕ → ℤ) (hf_nonneg : ∀ m, 0 ≤ f m)
      (hf_lower : ∀ m, (2 : ℤ) ^ (m * m) ≤ f m)
      (hf_upper : ∀ m, f m ≤ (2 : ℤ) ^ (m * m + m)) : ¬ IsCFinite f := by
    rw [isCFinite_iff]
    rintro ⟨E, hfE⟩
    rcases E with ⟨_ | d', c⟩
    · have h0 := hfE 0
      simp only [zero_add, Finset.univ_eq_empty, Finset.sum_empty] at h0
      have hpos : (1 : ℤ) ≤ f 0 := by
        calc
          (1 : ℤ) = (2 : ℤ) ^ (0 * 0) := by norm_num
          _ ≤ f 0 := hf_lower 0
      omega
    · let d := d' + 1
      let B : ℤ := ∑ i : Fin d, |c i|
      have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      let n : ℕ := B.toNat
      have hn_lt : B < (2 : ℤ) ^ (n + 1) := by
        have h1 : B < (n + 1 : ℤ) := by
          have : (n : ℤ) = B := Int.toNat_of_nonneg hB_nonneg
          omega
        have h2 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
        have h2z : ((n + 1 : ℕ) : ℤ) < (2 : ℤ) ^ (n + 1) := by exact_mod_cast h2
        push_cast at h2z
        exact h1.trans h2z
      set m : ℕ := n + d - 1
      have hm_succ : n + d = m + 1 := by omega
      have hrec : f (n + d) = ∑ i : Fin d, c i * f (n + i) := hfE n
      have hrhs_le : ∑ i : Fin d, c i * f (n + i) ≤ B * (2 : ℤ) ^ (m * m + m) := by
        calc
          ∑ i : Fin d, c i * f (n + i)
            ≤ ∑ i : Fin d, |c i| * f (n + i) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul_of_nonneg_right (le_abs_self _) (hf_nonneg _)
          _ ≤ ∑ i : Fin d, |c i| * (2 : ℤ) ^ (m * m + m) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hle_m : n + (i : ℕ) ≤ m := by
                have := i.isLt
                omega
              have hexp : (n + (i : ℕ)) * (n + (i : ℕ)) + (n + (i : ℕ)) ≤ m * m + m :=
                Nat.add_le_add (Nat.mul_le_mul hle_m hle_m) hle_m
              exact (hf_upper (n + i)).trans (pow_le_pow_right₀ (by norm_num) hexp)
          _ = B * (2 : ℤ) ^ (m * m + m) := by rw [← Finset.sum_mul]
      have hlhs_ge : (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (m * m + m) ≤ f (n + d) := by
        have hexp_eq : (m + 1) * (m + 1) = (m + 1) + (m * m + m) := by ring
        calc
          (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (m * m + m)
            = (2 : ℤ) ^ ((m + 1) * (m + 1)) := by rw [← pow_add, hexp_eq]
          _ = (2 : ℤ) ^ ((n + d) * (n + d)) := by rw [hm_succ]
          _ ≤ f (n + d) := hf_lower (n + d)
      have hstrict : B * (2 : ℤ) ^ (m * m + m) < (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (m * m + m) := by
        have hpow_le : (2 : ℤ) ^ (n + 1) ≤ (2 : ℤ) ^ (m + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (m * m + m) := pow_pos (by norm_num) _
        exact mul_lt_mul_of_pos_right (hn_lt.trans_le hpow_le) hpow_pos
      linarith
  refine ⟨u, v, IsCFinite.one, ?_, ?_⟩
  · exact hnot_cfinite_of_bounds v hv_nonneg (fun _ ↦ le_rfl) fun m ↦
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  · exact hnot_cfinite_of_bounds (binomialConv u v) hw_nonneg hw_lower hw_upper

end Witnesses

end LinearRecurrence
