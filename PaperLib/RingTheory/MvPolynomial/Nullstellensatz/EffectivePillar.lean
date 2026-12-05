/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import PaperLib.Meta.Megatheorem
public import PaperLib.RingTheory.MvPolynomial.Nullstellensatz.Effective

import PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz

/-!
# Kollár–Jelonek Effective Nullstellensatz Pillar

This module records the sharp effective Nullstellensatz exponent bound of Kollár (1988) and
Jelonek (2005) as a published `megatheorem` pillar, derives its uniform-exponent, finite-family,
doubly-exponential, and algebraically-closed zero-locus corollaries (`@[megatheorem_corollary]`),
and verifies the univariate (`k = 1`), affine-linear (`D ≤ 1`), and Kollár–Mayr–Meyer sharpness
(`D ≥ 3`) cases unconditionally under standard Lean axioms from
`PaperLib.RingTheory.MvPolynomial.Nullstellensatz.Effective`.

## Main declarations

* `PaperLib.RingTheory.Nullstellensatz.kollarJelonek_pow_mem_ideal_of_totalDegree_le`:
  published `megatheorem` recording the Kollár–Jelonek bound `p ^ (max 3 D ^ k) ∈ Ideal.span S`.
* `PaperLib.RingTheory.Nullstellensatz.exists_uniform_effectiveNullstellensatz_exponent`:
  uniform exponent `N` depending only on `k` and `D` with
  `1 ≤ N ≤ max 3 D ^ k ≤ (2 * max 1 D) ^ (2 ^ k)`.
* `PaperLib.RingTheory.Nullstellensatz.pow_two_mul_max_one_pow_two_pow_mem_ideal_span`:
  doubly-exponential effective radical membership for finite polynomial families.
* `PaperLib.RingTheory.Nullstellensatz.pow_mem_ideal_span_of_forall_aeval_eq_zero`:
  effective strong Nullstellensatz over any algebraically closed extension `L / K`.
* `PaperLib.RingTheory.Nullstellensatz.pow_max_three_mem_ideal_span_finset_fin_one`:
  standard-Lean-axiom verification of the `k = 1` base case.
* `PaperLib.RingTheory.Nullstellensatz.pow_max_three_mem_ideal_span_finset_of_totalDegree_le_one`:
  standard-Lean-axiom verification of the `D ≤ 1` base case.
* `PaperLib.RingTheory.Nullstellensatz.exists_kollarMayrMeyer_sharpness`:
  standard-Lean-axiom sharpness family showing `p ^ M ∉ I_{k, D}` for all `M < D ^ k` when
  `D ≥ 3` and `k ≥ 1`.

## References

* J. Kollár, *Sharp effective Nullstellensatz*, J. Amer. Math. Soc. **1** (1988), no. 4, 963–975,
  Theorem 1.5 & Corollary 1.7, DOI `10.1090/S0894-0347-1988-0944576-7`.
* Z. Jelonek, *On the effective Nullstellensatz*, Invent. Math. **162** (2005), no. 1, 1–17,
  Theorem 1.1, DOI `10.1007/s00222-004-0434-8`.
* E. W. Mayr and A. R. Meyer, *The complexity of the word problems for commutative semigroups and
  polynomial ideals*, Adv. in Math. **46** (1982), no. 3, 305–329,
  DOI `10.1016/0001-8708(82)90048-2`.
-/

public section

namespace PaperLib.RingTheory.Nullstellensatz

/-! ### 1. The Kollár–Jelonek Effective Nullstellensatz Pillar -/

/-- **Effective Nullstellensatz Exponent Bound**
(J. Kollár, *Sharp effective Nullstellensatz*, J. Amer. Math. Soc. **1** (1988), no. 4, 963–975,
Theorem 1.5 & Corollary 1.7, DOI `10.1090/S0894-0347-1988-0944576-7`;
Z. Jelonek, *On the effective Nullstellensatz*, Invent. Math. **162** (2005), no. 1, 1–17,
Theorem 1.1, DOI `10.1007/s00222-004-0434-8`):
for any field `K`, `k ≥ 1`, `D : ℕ`, and finite subset `S ⊆ K[X₀, ..., X_{k-1}]` whose elements
all have total degree at most `D`, every polynomial `p` in the radical of `Ideal.span S` satisfies
`p ^ (max 3 D ^ k) ∈ Ideal.span S`. -/
megatheorem kollarJelonek_pow_mem_ideal_of_totalDegree_le
    {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {D : ℕ}
    {S : Finset (MvPolynomial (Fin k) K)}
    (hdeg : ∀ f ∈ S, f.totalDegree ≤ D)
    {p : MvPolynomial (Fin k) K}
    (hp : p ∈ (Ideal.span (S : Set (MvPolynomial (Fin k) K))).radical) :
    p ^ (max 3 D ^ k) ∈ Ideal.span (S : Set (MvPolynomial (Fin k) K))

/-! ### 2. Uniform Exponent, Finite-Family, and Geometric Corollaries -/

private lemma max_three_le_sq_two_mul_max_one (D : ℕ) :
    max 3 D ≤ (2 * max 1 D) ^ 2 := by
  by_cases hD1 : D ≤ 1
  · have h1 : max 3 D = 3 := Nat.max_eq_left (by omega)
    have h2 : max 1 D = 1 := Nat.max_eq_left hD1
    rw [h1, h2]
    decide
  · have h2 : max 1 D = D := Nat.max_eq_right (by omega)
    rw [h2]
    by_cases hD3 : D ≤ 3
    · have h3 : max 3 D = 3 := Nat.max_eq_left hD3
      rw [h3]
      nlinarith
    · have h3 : max 3 D = D := Nat.max_eq_right (by omega)
      rw [h3]
      nlinarith

private lemma two_mul_le_two_pow {k : ℕ} (hk : 1 ≤ k) :
    2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    rw [pow_succ']
    omega

private lemma max_three_pow_le_doubly_exp {k : ℕ} (hk : 1 ≤ k) (D : ℕ) :
    max 3 D ^ k ≤ (2 * max 1 D) ^ (2 ^ k) := by
  have h1 : max 3 D ^ k ≤ ((2 * max 1 D) ^ 2) ^ k :=
    Nat.pow_le_pow_left (max_three_le_sq_two_mul_max_one D) k
  have h2 : ((2 * max 1 D) ^ 2) ^ k ≤ (2 * max 1 D) ^ (2 ^ k) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (two_mul_le_two_pow hk)
  exact h1.trans h2

@[megatheorem_corollary]
private lemma kollarJelonek_pow_mem_ideal_span_range
    {K ι : Type*} [Field K] [Finite ι] {k D : ℕ} (hk : 1 ≤ k)
    (f : ι → MvPolynomial (Fin k) K) (hdeg : ∀ i, (f i).totalDegree ≤ D)
    {p : MvPolynomial (Fin k) K} (hp : p ∈ (Ideal.span (Set.range f)).radical) :
    p ^ (max 3 D ^ k) ∈ Ideal.span (Set.range f) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let S : Finset (MvPolynomial (Fin k) K) := Finset.univ.image f
  have hS : (S : Set (MvPolynomial (Fin k) K)) = Set.range f := by
    ext g
    simp [S]
  have hSdeg : ∀ g ∈ S, g.totalDegree ≤ D := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
    exact hdeg i
  have hspan : Ideal.span (Set.range f) = Ideal.span (S : Set (MvPolynomial (Fin k) K)) :=
    congrArg Ideal.span hS.symm
  rw [hspan] at hp ⊢
  exact kollarJelonek_pow_mem_ideal_of_totalDegree_le hk hSdeg hp

/-- **Uniform effective Nullstellensatz exponent**: for every `k ≥ 1` and `D : ℕ`, there exists
`N : ℕ` depending only on `k` and `D`, with `1 ≤ N ≤ max 3 D ^ k ≤ (2 * max 1 D) ^ (2 ^ k)`,
such that for every field `K`, every finite family `(f i)` in `K[X₀, ..., X_{k-1}]` of total degree
at most `D`, and every `p ∈ (Ideal.span (Set.range f)).radical`, we have `p ^ N ∈ Ideal.span`. -/
@[megatheorem_corollary]
theorem exists_uniform_effectiveNullstellensatz_exponent.{u, v}
    {k : ℕ} (hk : 1 ≤ k) (D : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ max 3 D ^ k ∧ max 3 D ^ k ≤ (2 * max 1 D) ^ (2 ^ k) ∧
      ∀ (K : Type u) [Field K] (ι : Type v) [Finite ι]
        (f : ι → MvPolynomial (Fin k) K), (∀ i, (f i).totalDegree ≤ D) →
        ∀ p ∈ (Ideal.span (Set.range f)).radical, p ^ N ∈ Ideal.span (Set.range f) := by
  refine ⟨max 3 D ^ k, Nat.one_le_pow k (max 3 D) (by omega), le_rfl,
    max_three_pow_le_doubly_exp hk D, ?_⟩
  intro K _ ι _ f hdeg p hp
  exact kollarJelonek_pow_mem_ideal_span_range hk f hdeg hp

/-- **Doubly-exponential radical membership**: for every field `K`, finite family `(f i)` in
`K[X₀, ..., X_{k-1}]` (`k ≥ 1`) of total degree at most `D`, and
`p ∈ (Ideal.span (Set.range f)).radical`, one has
`p ^ ((2 * max 1 D) ^ (2 ^ k)) ∈ Ideal.span (Set.range f)`. -/
@[megatheorem_corollary]
theorem pow_two_mul_max_one_pow_two_pow_mem_ideal_span
    {K ι : Type*} [Field K] [Finite ι] {k D : ℕ} (hk : 1 ≤ k)
    (f : ι → MvPolynomial (Fin k) K) (hdeg : ∀ i, (f i).totalDegree ≤ D)
    {p : MvPolynomial (Fin k) K} (hp : p ∈ (Ideal.span (Set.range f)).radical) :
    p ^ ((2 * max 1 D) ^ (2 ^ k)) ∈ Ideal.span (Set.range f) := by
  have hpow := kollarJelonek_pow_mem_ideal_span_range hk f hdeg hp
  have hle : max 3 D ^ k ≤ (2 * max 1 D) ^ (2 ^ k) := max_three_pow_le_doubly_exp hk D
  rw [← Nat.add_sub_of_le hle, pow_add]
  exact Ideal.mul_mem_right _ _ hpow

/-- **Effective strong Nullstellensatz over algebraically closed extensions**: if `L / K` is a
field extension with `L` algebraically closed, `k ≥ 1`, and `p ∈ K[X₀, ..., X_{k-1}]` vanishes
on `MvPolynomial.zeroLocus L (Ideal.span (Set.range f))` where `(f i).totalDegree ≤ D` for all
`i` in a finite index type `ι`, then `p ^ (max 3 D ^ k) ∈ Ideal.span (Set.range f)` and
`p ^ ((2 * max 1 D) ^ (2 ^ k)) ∈ Ideal.span (Set.range f)`. -/
@[megatheorem_corollary]
theorem pow_mem_ideal_span_of_forall_aeval_eq_zero
    {K L ι : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L] [Finite ι]
    {k D : ℕ} (hk : 1 ≤ k) (f : ι → MvPolynomial (Fin k) K)
    (hdeg : ∀ i, (f i).totalDegree ≤ D) {p : MvPolynomial (Fin k) K}
    (hp : ∀ x ∈ MvPolynomial.zeroLocus L (Ideal.span (Set.range f)),
      MvPolynomial.aeval x p = 0) :
    p ^ (max 3 D ^ k) ∈ Ideal.span (Set.range f) ∧
      p ^ ((2 * max 1 D) ^ (2 ^ k)) ∈ Ideal.span (Set.range f) := by
  have hrad : p ∈ (Ideal.span (Set.range f)).radical :=
    (MvPolynomial.mem_radical_iff_forall_aeval_eq_zero (Ideal.span (Set.range f)) p).mpr hp
  exact ⟨kollarJelonek_pow_mem_ideal_span_range hk f hdeg hrad,
    pow_two_mul_max_one_pow_two_pow_mem_ideal_span hk f hdeg hrad⟩

/-! ### 3. Standard-Lean-Axiom Verification of Base Cases and Sharpness -/

/-- Unconditional standard-Lean-axiom verification of the univariate (`k = 1`) regime of
`kollarJelonek_pow_mem_ideal_of_totalDegree_le`. -/
theorem pow_max_three_mem_ideal_span_finset_fin_one
    {K : Type*} [Field K] {D : ℕ} {S : Finset (MvPolynomial (Fin 1) K)}
    (hdeg : ∀ f ∈ S, f.totalDegree ≤ D) {p : MvPolynomial (Fin 1) K}
    (hp : p ∈ (Ideal.span (S : Set (MvPolynomial (Fin 1) K))).radical) :
    p ^ (max 3 D ^ 1) ∈ Ideal.span (S : Set (MvPolynomial (Fin 1) K)) := by
  have hrange : Set.range (fun s : S ↦ (s : MvPolynomial (Fin 1) K)) =
      (S : Set (MvPolynomial (Fin 1) K)) := by
    ext x
    simp
  have hspan : Ideal.span (S : Set (MvPolynomial (Fin 1) K)) =
      Ideal.span (Set.range (fun s : S ↦ (s : MvPolynomial (Fin 1) K))) :=
    congrArg Ideal.span hrange.symm
  have hp' : p ∈ (Ideal.span (Set.range (fun s : S ↦ (s : MvPolynomial (Fin 1) K)))).radical := by
    rwa [← hspan]
  have hres := pow_max_three_mem_ideal_span_of_totalDegree_le_fin_one
    (f := fun s : S ↦ (s : MvPolynomial (Fin 1) K)) (fun s ↦ hdeg s.1 s.2) hp'
  rwa [hspan]

/-- Unconditional standard-Lean-axiom verification of the affine-linear (`D ≤ 1`) regime of
`kollarJelonek_pow_mem_ideal_of_totalDegree_le`. -/
theorem pow_max_three_mem_ideal_span_finset_of_totalDegree_le_one
    {K : Type*} [Field K] {k D : ℕ} (_hk : 1 ≤ k) (hD : D ≤ 1)
    {S : Finset (MvPolynomial (Fin k) K)} (hdeg : ∀ f ∈ S, f.totalDegree ≤ D)
    {p : MvPolynomial (Fin k) K}
    (hp : p ∈ (Ideal.span (S : Set (MvPolynomial (Fin k) K))).radical) :
    p ^ (max 3 D ^ k) ∈ Ideal.span (S : Set (MvPolynomial (Fin k) K)) := by
  have hrange : Set.range (fun s : S ↦ (s : MvPolynomial (Fin k) K)) =
      (S : Set (MvPolynomial (Fin k) K)) := by
    ext x
    simp
  have hspan : Ideal.span (S : Set (MvPolynomial (Fin k) K)) =
      Ideal.span (Set.range (fun s : S ↦ (s : MvPolynomial (Fin k) K))) :=
    congrArg Ideal.span hrange.symm
  have hp' : p ∈ (Ideal.span (Set.range (fun s : S ↦ (s : MvPolynomial (Fin k) K)))).radical := by
    rwa [← hspan]
  have hres := pow_max_three_mem_ideal_span_of_totalDegree_le_one
    (f := fun s : S ↦ (s : MvPolynomial (Fin k) K)) hD (fun s ↦ hdeg s.1 s.2) hp'
  rwa [hspan]

/-- Unconditional standard-Lean-axiom sharpness result: for every field `K`, `k ≥ 1`, and
`D ≥ 3`, the Kollár–Mayr–Meyer ideal is generated by `k` polynomials of total degree `D` and
contains `X_{k-1} ∈ √(I_{k, D})` with `X_{k-1} ^ M ∉ I_{k, D}` for all
`M < D ^ k = max 3 D ^ k`. -/
theorem exists_kollarMayrMeyer_sharpness
    (K : Type*) [Field K] {k D : ℕ} (hk : 1 ≤ k) (hD : 3 ≤ D) :
    ∃ (g : Fin k → MvPolynomial (Fin k) K) (p : MvPolynomial (Fin k) K),
      (∀ i, (g i).totalDegree = D) ∧
      p ∈ (Ideal.span (Set.range g)).radical ∧
      (∀ M < D ^ k, p ^ M ∉ Ideal.span (Set.range g)) ∧
      D ^ k = max 3 D ^ k := by
  refine ⟨kollarMayrMeyerGen K k D,
    MvPolynomial.X ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩,
    fun i ↦ totalDegree_kollarMayrMeyerGen_eq (by omega) i,
    lastVar_mem_radical_kollarMayrMeyerIdeal hk, ?_, ?_⟩
  · intro M hM hmem
    have hle : M ≤ D ^ k - 1 := Nat.le_pred_of_lt hM
    have hpow : (MvPolynomial.X ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :
        MvPolynomial (Fin k) K) ^ (D ^ k - 1) ∈ kollarMayrMeyerIdeal K k D := by
      rw [← Nat.add_sub_of_le hle, pow_add]
      exact Ideal.mul_mem_right _ _ hmem
    exact lastVar_pow_sub_one_notMem_kollarMayrMeyerIdeal hk (by omega) hpow
  · rw [Nat.max_eq_right (by omega)]

end PaperLib.RingTheory.Nullstellensatz
