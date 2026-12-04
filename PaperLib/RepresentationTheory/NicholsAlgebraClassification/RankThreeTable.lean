module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoTable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Rank-3 Uniform Cube-Root Classification (Heckenberger Table 2)

This file proves the (under standard Lean axioms) rank-3 uniform cube-root diagonal Nichols algebra
classification:
every connected `3 × 3` unit braiding matrix with uniform primitive cube-root diagonal `ζ` and
finite-dimensional Nichols algebra is a permuted Cartan $A_3$ chain.

The proof combines:
- `rankTwo_uniform_cubeRoot_classification` on each connected rank-2 subdiagram, restricting
  every edge product `q_{ij} q_{ji}` to `{1, ζ^2} ∪ {s | s^2 = -ζ}`;
- an infinite real-root orbit proof for the affine triangle `B-B-B` (`not_finite_tri_BBB`);
- a uniform primitive-12th-root reflection automaton (`step12`, `isPow12Invs_reflMatrixWord`)
  eliminating the remaining 8 connected non-$A_3$ configurations (4 dead words hitting `q_{ii} = 1`
  and 4 two-step words hitting a rank-2 Cartan-Cartan subdiagram with `m * n ≥ 4`).
-/

@[expose] public section

namespace NicholsAlgebra

section SubmatrixAndPerm

variable {K : Type*} [Field K]

/-- Pull back a unit braiding matrix along a coordinate permutation `σ`. -/
def permMatrix {I : Type*} (q : Matrix I I Kˣ) (σ : Equiv.Perm I) : Matrix I I Kˣ :=
  q.submatrix σ σ

@[simp] theorem permMatrix_apply {I : Type*} (q : Matrix I I Kˣ) (σ : Equiv.Perm I) (i j : I) :
    permMatrix q σ i j = q (σ i) (σ j) := rfl

theorem finite_nicholsAlgebra_permMatrix {I : Type*} (q : Matrix I I Kˣ) (σ : Equiv.Perm I)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) :
    Module.Finite K (NicholsAlgebra (valMatrix (permMatrix q σ))) := by
  have hsub : valMatrix (permMatrix q σ) = (valMatrix q).submatrix σ σ := by ext i j; rfl
  rw [hsub]
  exact finite_nicholsAlgebra_submatrix (valMatrix q) σ.injective hfin

/-- Extract the `2 × 2` principal submatrix at distinct indices `i, j : Fin 3`. -/
def rankTwoSubmatrix (q : Matrix (Fin 3) (Fin 3) Kˣ) (i j : Fin 3) :
    Matrix (Fin 2) (Fin 2) Kˣ :=
  q.submatrix ![i, j] ![i, j]

@[simp] theorem rankTwoSubmatrix_apply (q : Matrix (Fin 3) (Fin 3) Kˣ) (i j : Fin 3)
    (a b : Fin 2) :
    rankTwoSubmatrix q i j a b = q (![i, j] a) (![i, j] b) := rfl

theorem rankTwoTriple_rankTwoSubmatrix (q : Matrix (Fin 3) (Fin 3) Kˣ) (i j : Fin 3) :
    rankTwoTriple (rankTwoSubmatrix q i j) =
      ((q i i : K), (q j j : K), (q i j : K) * (q j i : K)) := rfl

theorem finite_nicholsAlgebra_rankTwoSubmatrix (q : Matrix (Fin 3) (Fin 3) Kˣ) {i j : Fin 3}
    (hij : i ≠ j) (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) :
    Module.Finite K (NicholsAlgebra (valMatrix (rankTwoSubmatrix q i j))) := by
  have hinj : Function.Injective (![i, j] : Fin 2 → Fin 3) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hij
    · exact absurd hab.symm hij
    · rfl
  have hsub : valMatrix (rankTwoSubmatrix q i j) = (valMatrix q).submatrix ![i, j] ![i, j] := by
    ext a b; rfl
  rw [hsub]
  exact finite_nicholsAlgebra_submatrix (valMatrix q) hinj hfin

end SubmatrixAndPerm

section AffineTriangleBBB

variable {K : Type*} [Field K]

private def IsTriBBB (ζ : K) (q : Matrix (Fin 3) (Fin 3) Kˣ) : Prop :=
  (∀ i : Fin 3, (q i i : K) = ζ) ∧
  (∀ i j : Fin 3, i ≠ j → (q i j : K) * (q j i : K) = ζ ^ 2)

private theorem rootStringLen_of_isTriBBB {ζ : K} (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsTriBBB ζ q) {i j : Fin 3} (hij : i ≠ j) :
    rootStringLen (valMatrix q) i j = 1 := by
  refine rootStringLen_eq_of_lt_ne hij (by rw [hq.1 i]; exact hζ_ne) (fun k hk ↦ ?_)
    (Or.inr ?_)
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [hq.1 i, hq.2 i j hij]
    exact ⟨by simpa using hζ_ne, by simpa using cubeRoot_sq_ne_one hζ hζ_ne⟩
  · rw [pow_one, hq.1 i, hq.2 i j hij]
    linear_combination hζ

private theorem isTriBBB_reflMatrix {ζ : K} (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsTriBBB ζ q) (i : Fin 3) :
    IsTriBBB ζ (reflMatrix q i) := by
  have hm : ∀ j : Fin 3, i ≠ j → rootStringLen (valMatrix q) i j = 1 :=
    fun j hij ↦ rootStringLen_of_isTriBBB hζ hζ_ne hq hij
  have hζ_ne0 : ζ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hζ, h0]; norm_num : (1 : K) = 0)
  have hζ_inv : ζ⁻¹ = ζ ^ 2 := inv_eq_of_mul_eq_one_right (by linear_combination hζ)
  refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [congrArg Units.val (reflMatrix_self_self q i), hq.1 i]
    · have h := congrArg Units.val (reflMatrix_of_ne_ne q hij hij)
      rw [hm j hij] at h
      simp only [Units.val_mul, pow_one] at h
      rw [h]
      have hrearr : (q i i : K) * (q i j : K) * ((q j i : K) * (q j j : K)) =
          (q i i : K) * (q j j : K) * ((q i j : K) * (q j i : K)) := by ring
      rw [hrearr, hq.1 i, hq.1 j, hq.2 i j hij]
      linear_combination ζ * hζ
  · by_cases hij : i = j
    · subst hij
      have hl := congrArg Units.val (reflMatrix_self_left_of_ne q hjk)
      have hr := congrArg Units.val (reflMatrix_self_right_of_ne q hjk)
      rw [hm k hjk] at hl hr
      simp only [Units.val_inv_eq_inv_val, Units.val_mul, pow_one] at hl hr
      rw [hl, hr, ← mul_inv]
      have hrearr : (q i i : K) * (q i k : K) * ((q i i : K) * (q k i : K)) =
          (q i i : K) ^ 2 * ((q i k : K) * (q k i : K)) := by ring
      rw [hrearr, hq.1 i, hq.2 i k hjk]
      have hpow : ζ ^ 2 * ζ ^ 2 = ζ := by linear_combination ζ * hζ
      rw [hpow, hζ_inv]
    · by_cases hik : i = k
      · subst hik
        have hl := congrArg Units.val (reflMatrix_self_left_of_ne q hij)
        have hr := congrArg Units.val (reflMatrix_self_right_of_ne q hij)
        rw [hm j hij] at hl hr
        simp only [Units.val_inv_eq_inv_val, Units.val_mul, pow_one] at hl hr
        rw [hl, hr, ← mul_inv]
        have hrearr : (q i i : K) * (q j i : K) * ((q i i : K) * (q i j : K)) =
            (q i i : K) ^ 2 * ((q i j : K) * (q j i : K)) := by ring
        rw [hrearr, hq.1 i, hq.2 i j hij]
        have hpow : ζ ^ 2 * ζ ^ 2 = ζ := by linear_combination ζ * hζ
        rw [hpow, hζ_inv]
      · have h1 := congrArg Units.val (reflMatrix_of_ne_ne q hij hik)
        have h2 := congrArg Units.val (reflMatrix_of_ne_ne q hik hij)
        rw [hm j hij, hm k hik] at h1 h2
        simp only [Units.val_mul, pow_one] at h1 h2
        rw [h1, h2]
        have hrearr :
            (q i i : K) * (q i k : K) * ((q j i : K) * (q j k : K)) *
              ((q i i : K) * (q i j : K) * ((q k i : K) * (q k j : K))) =
            (q i i : K) ^ 2 * ((q i j : K) * (q j i : K)) * ((q i k : K) * (q k i : K)) *
              ((q j k : K) * (q k j : K)) := by ring
        rw [hrearr, hq.1 i, hq.2 i j hij, hq.2 i k hik, hq.2 j k hjk]
        linear_combination (ζ ^ 5 + ζ ^ 2) * hζ

private theorem isTriBBB_reflMatrixWord {ζ : K} (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsTriBBB ζ q) (w : List (Fin 3)) :
    IsTriBBB ζ (reflMatrixWord q w) := by
  induction w generalizing q with
  | nil => exact hq
  | cons i w ih => exact ih (isTriBBB_reflMatrix hζ hζ_ne hq i)

private def cartanBBB (i : Fin 3) : Fin 3 → ℤ :=
  fun j ↦ if i = j then 2 else -1

private theorem braidedCartanMatrix_of_isTriBBB {ζ : K} (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsTriBBB ζ q) (i : Fin 3) :
    braidedCartanMatrix (valMatrix q) i = cartanBBB i := by
  funext j
  change braidedCartanInt (valMatrix q) i j = cartanBBB i j
  unfold cartanBBB
  by_cases hij : i = j
  · subst hij; simp [braidedCartanInt_self]
  · simp only [hij, ↓reduceIte, braidedCartanInt_of_ne _ hij,
      rootStringLen_of_isTriBBB hζ hζ_ne hq hij, Nat.cast_one]

private noncomputable def delta3 : Fin 3 →₀ ℤ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

private theorem reflectVec_cartanBBB_apply (i : Fin 3) (v : Fin 3 →₀ ℤ) (k : Fin 3) :
    reflectVec i (cartanBBB i) v k =
      v k - if i = k then (v 0 * cartanBBB i 0 + v 1 * cartanBBB i 1 + v 2 * cartanBBB i 2)
      else 0 := by
  rw [reflectVec_apply]
  congr 1
  split_ifs with h
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), Fin.sum_univ_three]
  · rfl

private theorem reflectVec_cartanBBB_delta3 (i : Fin 3) :
    reflectVec i (cartanBBB i) delta3 = delta3 := by
  ext k
  rw [reflectVec_cartanBBB_apply]
  fin_cases i <;> fin_cases k <;> simp [delta3, cartanBBB]

private def stepWordBBB : List (Fin 3) := [0, 1, 2, 0, 1, 2]

private def repWordBBB : ℕ → List (Fin 3)
  | 0 => []
  | n + 1 => stepWordBBB ++ repWordBBB n

private theorem reflectVecWord_stepWordBBB_delta3 {ζ : K} (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsTriBBB ζ q) :
    reflectVecWord q stepWordBBB delta3 = delta3 := by
  have h1 := isTriBBB_reflMatrix hζ hζ_ne hq 0
  have h2 := isTriBBB_reflMatrix hζ hζ_ne h1 1
  have h3 := isTriBBB_reflMatrix hζ hζ_ne h2 2
  have h4 := isTriBBB_reflMatrix hζ hζ_ne h3 0
  have h5 := isTriBBB_reflMatrix hζ hζ_ne h4 1
  simp only [stepWordBBB, reflectVecWord_cons, reflectVecWord_nil,
    braidedCartanMatrix_of_isTriBBB hζ hζ_ne hq,
    braidedCartanMatrix_of_isTriBBB hζ hζ_ne h1,
    braidedCartanMatrix_of_isTriBBB hζ hζ_ne h2,
    braidedCartanMatrix_of_isTriBBB hζ hζ_ne h3,
    braidedCartanMatrix_of_isTriBBB hζ hζ_ne h4,
    braidedCartanMatrix_of_isTriBBB hζ hζ_ne h5,
    reflectVec_cartanBBB_delta3]

private theorem reflectVecWord_stepWordBBB_single0 {ζ : K} (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsTriBBB ζ q) :
    reflectVecWord q stepWordBBB (Finsupp.single 0 1) =
      Finsupp.single 0 1 + (3 : ℤ) • delta3 := by
  have h1 := isTriBBB_reflMatrix hζ hζ_ne hq 0
  have h2 := isTriBBB_reflMatrix hζ hζ_ne h1 1
  have h3 := isTriBBB_reflMatrix hζ hζ_ne h2 2
  have h4 := isTriBBB_reflMatrix hζ hζ_ne h3 0
  have h5 := isTriBBB_reflMatrix hζ hζ_ne h4 1
  simp only [stepWordBBB, reflectVecWord_cons, reflectVecWord_nil,
    braidedCartanMatrix_of_isTriBBB hζ hζ_ne hq,
    braidedCartanMatrix_of_isTriBBB hζ hζ_ne h1,
    braidedCartanMatrix_of_isTriBBB hζ hζ_ne h2,
    braidedCartanMatrix_of_isTriBBB hζ hζ_ne h3,
    braidedCartanMatrix_of_isTriBBB hζ hζ_ne h4,
    braidedCartanMatrix_of_isTriBBB hζ hζ_ne h5]
  ext k
  fin_cases k <;> simp [reflectVec_cartanBBB_apply, cartanBBB, delta3]

/-- The affine triangle `B-B-B` (`q_{ii} = ζ`, `q_{ij} q_{ji} = ζ^2` for all `i ≠ j`) has
infinite-dimensional Nichols algebra. -/
theorem not_finite_tri_BBB {ζ : K} (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1)
    {q : Matrix (Fin 3) (Fin 3) Kˣ}
    (hd : ∀ i : Fin 3, (q i i : K) = ζ)
    (hr : ∀ i j : Fin 3, i ≠ j → (q i j : K) * (q j i : K) = ζ ^ 2) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) := by
  intro hfin
  have hq : IsTriBBB ζ q := ⟨hd, hr⟩
  have hrep : ∀ n (q' : Matrix (Fin 3) (Fin 3) Kˣ), IsTriBBB ζ q' →
      reflectVecWord q' (repWordBBB n) (Finsupp.single 0 1) =
        Finsupp.single 0 1 + (3 * (n : ℤ)) • delta3 := by
    intro n
    induction n with
    | zero => intro q' _; simp [repWordBBB]
    | succ n ih =>
      intro q' hq'
      rw [repWordBBB, reflectVecWord_append,
        ih _ (isTriBBB_reflMatrixWord hζ hζ_ne hq' stepWordBBB),
        reflectVecWord_add, reflectVecWord_smul,
        reflectVecWord_stepWordBBB_single0 hζ hζ_ne hq',
        reflectVecWord_stepWordBBB_delta3 hζ hζ_ne hq']
      ext k
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
  have hinj : Function.Injective (fun n : ℕ ↦
      reflectVecWord q (repWordBBB n) (Finsupp.single 0 1)) := by
    intro a b hab
    have h0 := congrArg (fun f : Fin 3 →₀ ℤ ↦ f 0) hab
    dsimp only at h0
    rw [hrep a q hq, hrep b q hq] at h0
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, ↓reduceIte,
      smul_eq_mul, delta3, Fin.reduceEq, add_zero] at h0
    omega
  have hsub : Set.range (fun n : ℕ ↦ reflectVecWord q (repWordBBB n) (Finsupp.single 0 1)) ⊆
      nicholsDiffSet (valMatrix q) := by
    rintro _ ⟨n, rfl⟩
    exact reflectVecWord_single_mem_nicholsDiffSet q (repWordBBB n) 0 hfin
  exact (Set.infinite_range_of_injective hinj).mono hsub (nicholsDiffSet_finite (valMatrix q) hfin)

end AffineTriangleBBB

section Primitive12thRootAutomaton

variable {K : Type*} [Field K] [CharZero K]

/-- Predicate asserting that `s : K` is a primitive 12th root of unity. -/
def IsPrim12thRoot (s : K) : Prop :=
  s ^ 12 = 1 ∧ ∀ k : ℕ, 1 ≤ k → k < 12 → s ^ k ≠ 1

private theorem isPrim12thRoot_of_sq_eq_neg_cubeRoot {ζ s : K}
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hs : s ^ 2 = -ζ) :
    IsPrim12thRoot s ∧ ζ = s ^ 8 ∧ ζ ^ 2 = s ^ 4 ∧ -s = s ^ 7 := by
  have hs4 : s ^ 4 = ζ ^ 2 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (-ζ) ^ 2 := by rw [hs]
      _ = ζ ^ 2 := by ring
  have hs6 : s ^ 6 = -1 := by
    calc s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ = (-ζ) ^ 3 := by rw [hs]
      _ = -(ζ ^ 3) := by ring
      _ = -1 := by rw [hζ]
  have hs7 : s ^ 7 = -s := by
    calc s ^ 7 = s ^ 6 * s := by ring
      _ = -s := by rw [hs6, neg_one_mul]
  have hs8 : s ^ 8 = ζ := by
    calc s ^ 8 = (s ^ 2) ^ 4 := by ring
      _ = (-ζ) ^ 4 := by rw [hs]
      _ = ζ ^ 3 * ζ := by ring
      _ = ζ := by rw [hζ, one_mul]
  have hs10 : s ^ 10 = -ζ ^ 2 := by
    calc s ^ 10 = s ^ 6 * s ^ 4 := by ring
      _ = -ζ ^ 2 := by rw [hs6, hs4, neg_one_mul]
  have hs12 : s ^ 12 = 1 := by
    calc s ^ 12 = (s ^ 6) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hs6]
      _ = 1 := by ring
  have hprim : ∀ k : ℕ, 1 ≤ k → k < 12 → s ^ k ≠ 1 := by
    have hlow : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → s ^ k ≠ 1 := by
      intro k hk1 hk6 hk
      interval_cases k
      · rw [pow_one] at hk
        rw [hk, one_pow] at hs
        exact cubeRoot_ne_neg_one hζ (by linear_combination hs)
      · rw [hk] at hs
        exact cubeRoot_ne_neg_one hζ (by linear_combination hs)
      · have h6 : s ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hk, one_pow]
        rw [hs6] at h6
        exact neg_one_ne_one_of_charZero h6
      · rw [hs4] at hk
        exact cubeRoot_sq_ne_one hζ hζ_ne hk
      · have h10 : s ^ 10 = 1 := by rw [show (10 : ℕ) = 5 * 2 by rfl, pow_mul, hk, one_pow]
        rw [hs10] at h10
        have hζ6 : (-ζ ^ 2) ^ 3 = 1 := by rw [h10, one_pow]
        have hneg1 : (-1 : K) = 1 := by
          calc (-1 : K) = -(ζ ^ 3) ^ 2 := by rw [hζ]; ring
            _ = (-ζ ^ 2) ^ 3 := by ring
            _ = 1 := hζ6
        exact neg_one_ne_one_of_charZero hneg1
      · rw [hs6] at hk
        exact neg_one_ne_one_of_charZero hk
    intro k hk1 hk12 hk
    by_cases hk6 : k ≤ 6
    · exact hlow k hk1 hk6 hk
    · have hcomp : s ^ (12 - k) = 1 := by
        have hmul : s ^ (12 - k) * s ^ k = 1 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega), hs12]
        rwa [hk, mul_one] at hmul
      exact hlow (12 - k) (by omega) (by omega) hcomp
  exact ⟨⟨hs12, hprim⟩, hs8.symm, hs4.symm, hs7.symm⟩

omit [CharZero K] in
private theorem pow_mod12 {s : K} (hs12 : s ^ 12 = 1) (n : ℕ) : s ^ (n % 12) = s ^ n := by
  have hdiv := Nat.div_add_mod n 12
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hs12, one_pow, one_mul]

omit [CharZero K] in
private theorem pow_eq_one_iff_mod12 {s : K} (hs : IsPrim12thRoot s) (n : ℕ) :
    s ^ n = 1 ↔ n % 12 = 0 := by
  rw [← pow_mod12 hs.1 n]
  constructor
  · intro h
    by_contra hne
    exact hs.2 (n % 12) (by omega) (Nat.mod_lt _ (by omega)) h
  · intro h; rw [h, pow_zero]

omit [CharZero K] in
private theorem inv_pow12 {s : K} (hs12 : s ^ 12 = 1) (n : ℕ) :
    (s ^ n)⁻¹ = s ^ ((12 - n % 12) % 12) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, ← pow_mod12 hs12]
  have hmod : (n + (12 - n % 12) % 12) % 12 = 0 := by omega
  rw [hmod, pow_zero]

/-- Root-string length `m ∈ [0..11]` for exponents `(d, r)` mod 12. -/
def rootLen12 (d r : ℕ) : ℕ :=
  ((List.range 12).find? fun m ↦ decide ((m + 1) * d % 12 = 0 ∨ (m * d + r) % 12 = 0)).getD 0

private theorem rootLen12_mod (d r : ℕ) : rootLen12 (d % 12) (r % 12) = rootLen12 d r := by
  unfold rootLen12
  congr 2
  funext m
  have h1 : (m + 1) * (d % 12) % 12 = (m + 1) * d % 12 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : (m * (d % 12) + r % 12) % 12 = (m * d + r) % 12 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [h1, h2]

private theorem rootLen12_spec_fin12 :
    ∀ d r : Fin 12,
      let m := rootLen12 d.1 r.1
      m < 12 ∧ ((m + 1) * d.1 % 12 = 0 ∨ (m * d.1 + r.1) % 12 = 0) ∧
      ∀ k : Fin 12, k.1 < m → (k.1 + 1) * d.1 % 12 ≠ 0 ∧ (k.1 * d.1 + r.1) % 12 ≠ 0 := by
  decide

private theorem rootLen12_spec (d r : ℕ) :
    let m := rootLen12 d r
    ((m + 1) * d % 12 = 0 ∨ (m * d + r) % 12 = 0) ∧
    ∀ k < m, (k + 1) * d % 12 ≠ 0 ∧ (k * d + r) % 12 ≠ 0 := by
  let df : Fin 12 := ⟨d % 12, Nat.mod_lt _ (by omega)⟩
  let rf : Fin 12 := ⟨r % 12, Nat.mod_lt _ (by omega)⟩
  have hspec := rootLen12_spec_fin12 df rf
  dsimp only [df, rf] at hspec
  rw [rootLen12_mod] at hspec
  have hmod1 : ∀ t, (t + 1) * (d % 12) % 12 = (t + 1) * d % 12 := fun t ↦ by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hmod2 : ∀ t, (t * (d % 12) + r % 12) % 12 = (t * d + r) % 12 := fun t ↦ by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · simpa [hmod1, hmod2] using hspec.2.1
  · have h := hspec.2.2 ⟨k, by omega⟩ hk
    simpa [hmod1, hmod2] using h

/-- Predicate asserting that the 6 twist invariants of a `3 × 3` unit braiding matrix are given
by powers of `s` with exponents `st = ((d0, d1, d2), (r01, r02, r12))`. -/
def IsPow12Invs (s : K) (q : Matrix (Fin 3) (Fin 3) Kˣ)
    (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Prop :=
  (q 0 0 : K) = s ^ st.1.1 ∧ (q 1 1 : K) = s ^ st.1.2.1 ∧ (q 2 2 : K) = s ^ st.1.2.2 ∧
  (q 0 1 : K) * (q 1 0 : K) = s ^ st.2.1 ∧
  (q 0 2 : K) * (q 2 0 : K) = s ^ st.2.2.1 ∧
  (q 1 2 : K) * (q 2 1 : K) = s ^ st.2.2.2

/-- Exact transition of the 6 exponents mod 12 under reflection `R_i` (`i : Fin 3`). -/
def step12 (i : Fin 3) (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  let ((d0, d1, d2), (r01, r02, r12)) := st
  match i with
  | ⟨0, _⟩ =>
    let m1 := rootLen12 d0 r01
    let m2 := rootLen12 d0 r02
    ((d0 % 12, (d1 + m1 * m1 * d0 + m1 * r01) % 12, (d2 + m2 * m2 * d0 + m2 * r02) % 12),
     ((12 - (2 * m1 * d0 + r01) % 12) % 12, (12 - (2 * m2 * d0 + r02) % 12) % 12,
      (r12 + m2 * r01 + m1 * r02 + 2 * m1 * m2 * d0) % 12))
  | ⟨1, _⟩ =>
    let m0 := rootLen12 d1 r01
    let m2 := rootLen12 d1 r12
    (((d0 + m0 * m0 * d1 + m0 * r01) % 12, d1 % 12, (d2 + m2 * m2 * d1 + m2 * r12) % 12),
     ((12 - (2 * m0 * d1 + r01) % 12) % 12,
      (r02 + m2 * r01 + m0 * r12 + 2 * m0 * m2 * d1) % 12,
      (12 - (2 * m2 * d1 + r12) % 12) % 12))
  | ⟨2, _⟩ =>
    let m0 := rootLen12 d2 r02
    let m1 := rootLen12 d2 r12
    (((d0 + m0 * m0 * d2 + m0 * r02) % 12, (d1 + m1 * m1 * d2 + m1 * r12) % 12, d2 % 12),
     ((r01 + m1 * r02 + m0 * r12 + 2 * m0 * m1 * d2) % 12,
      (12 - (2 * m0 * d2 + r02) % 12) % 12, (12 - (2 * m1 * d2 + r12) % 12) % 12))

/-- Fold `step12` along a reflection word `w : List (Fin 3)`. -/
def step12Word (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) (w : List (Fin 3)) :
    (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  w.foldl (fun acc i ↦ step12 i acc) st

private theorem rootStringLen_eq_rootLen12 {s : K} (hs : IsPrim12thRoot s)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} {i j : Fin 3} (hij : i ≠ j) {d r : ℕ}
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    (hd : (q i i : K) = s ^ d) (hr : (q i j : K) * (q j i : K) = s ^ r) :
    rootStringLen (valMatrix q) i j = rootLen12 d r := by
  have hsp := rootLen12_spec d r
  refine rootStringLen_eq_of_lt_ne hij (diag_ne_one_of_finite q i hfin) (fun k hk ↦ ?_) ?_
  · rw [hd, hr, ← pow_mul, mul_comm d (k + 1), ← pow_mul, mul_comm d k, ← pow_add,
      ne_eq, ne_eq, pow_eq_one_iff_mod12 hs, pow_eq_one_iff_mod12 hs]
    exact hsp.2 k hk
  · rw [hd, hr, ← pow_mul, mul_comm d _, ← pow_mul, mul_comm d _, ← pow_add,
      pow_eq_one_iff_mod12 hs, pow_eq_one_iff_mod12 hs]
    exact hsp.1

omit [CharZero K] in
private theorem reflMatrix_diag_pow12 {s : K} (hs12 : s ^ 12 = 1)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} {i j : Fin 3} (hij : i ≠ j) {di dj rij m : ℕ}
    (hdi : (q i i : K) = s ^ di) (hdj : (q j j : K) = s ^ dj)
    (hrij : (q i j : K) * (q j i : K) = s ^ rij)
    (hm : rootStringLen (valMatrix q) i j = m) :
    (reflMatrix q i j j : K) = s ^ ((dj + m * m * di + m * rij) % 12) := by
  have h := congrArg Units.val (reflMatrix_of_ne_ne q hij hij)
  rw [hm] at h
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h
  rw [h, pow_mod12 hs12]
  have hrearr : ((q i i : K) ^ m * (q i j : K)) ^ m * ((q j i : K) ^ m * (q j j : K)) =
      (q j j : K) * ((q i i : K) ^ m) ^ m * ((q i j : K) * (q j i : K)) ^ m := by ring
  rw [hrearr, hdi, hdj, hrij, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1; ring

omit [CharZero K] in
private theorem reflMatrix_adj_pow12 {s : K} (hs12 : s ^ 12 = 1)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} {i j : Fin 3} (hij : i ≠ j) {di rij m : ℕ}
    (hdi : (q i i : K) = s ^ di) (hrij : (q i j : K) * (q j i : K) = s ^ rij)
    (hm : rootStringLen (valMatrix q) i j = m) :
    (reflMatrix q i i j : K) * (reflMatrix q i j i : K) =
      s ^ ((12 - (2 * m * di + rij) % 12) % 12) := by
  have hl := congrArg Units.val (reflMatrix_self_left_of_ne q hij)
  have hr := congrArg Units.val (reflMatrix_self_right_of_ne q hij)
  rw [hm] at hl hr
  simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val] at hl hr
  rw [hl, hr, ← mul_inv]
  have hrearr : (q i i : K) ^ m * (q i j : K) * ((q i i : K) ^ m * (q j i : K)) =
      ((q i i : K) ^ m) ^ 2 * ((q i j : K) * (q j i : K)) := by ring
  rw [hrearr, hdi, hrij, ← pow_mul, ← pow_mul, ← pow_add,
    show di * (m * 2) + rij = 2 * m * di + rij by ring, inv_pow12 hs12]

omit [CharZero K] in
private theorem reflMatrix_opp_pow12 {s : K} (hs12 : s ^ 12 = 1)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    {di rij rik rjk mj mk : ℕ}
    (hdi : (q i i : K) = s ^ di)
    (hrij : (q i j : K) * (q j i : K) = s ^ rij)
    (hrik : (q i k : K) * (q k i : K) = s ^ rik)
    (hrjk : (q j k : K) * (q k j : K) = s ^ rjk)
    (hmj : rootStringLen (valMatrix q) i j = mj)
    (hmk : rootStringLen (valMatrix q) i k = mk) :
    (reflMatrix q i j k : K) * (reflMatrix q i k j : K) =
      s ^ ((rjk + mk * rij + mj * rik + 2 * mj * mk * di) % 12) := by
  have h1 := congrArg Units.val (reflMatrix_of_ne_ne q hij hik)
  have h2 := congrArg Units.val (reflMatrix_of_ne_ne q hik hij)
  rw [hmj, hmk] at h1 h2
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h1 h2
  rw [h1, h2, pow_mod12 hs12]
  have hrearr :
      ((q i i : K) ^ mk * (q i k : K)) ^ mj * ((q j i : K) ^ mk * (q j k : K)) *
        (((q i i : K) ^ mj * (q i j : K)) ^ mk * ((q k i : K) ^ mj * (q k j : K))) =
      ((q j k : K) * (q k j : K)) * ((q i j : K) * (q j i : K)) ^ mk *
        ((q i k : K) * (q k i : K)) ^ mj * (((q i i : K) ^ mj) ^ mk) ^ 2 := by ring
  rw [hrearr, hdi, hrij, hrik, hrjk, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add, ← pow_add]
  congr 1; ring

private theorem isPow12Invs_reflMatrix {s : K} (hs : IsPrim12thRoot s)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} {st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)}
    (hq : IsPow12Invs s q st) (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    (i : Fin 3) :
    IsPow12Invs s (reflMatrix q i) (step12 i st) := by
  rcases st with ⟨⟨d0, d1, d2⟩, ⟨r01, r02, r12⟩⟩
  rcases hq with ⟨hd0, hd1, hd2, hr01, hr02, hr12⟩
  have hr10 : (q 1 0 : K) * (q 0 1 : K) = s ^ r01 := by rw [mul_comm]; exact hr01
  have hr20 : (q 2 0 : K) * (q 0 2 : K) = s ^ r02 := by rw [mul_comm]; exact hr02
  have hr21 : (q 2 1 : K) * (q 1 2 : K) = s ^ r12 := by rw [mul_comm]; exact hr12
  fin_cases i
  · dsimp only
    have hm1 := rootStringLen_eq_rootLen12 hs (by decide : (0 : Fin 3) ≠ 1) hfin hd0 hr01
    have hm2 := rootStringLen_eq_rootLen12 hs (by decide : (0 : Fin 3) ≠ 2) hfin hd0 hr02
    refine ⟨?_, reflMatrix_diag_pow12 hs.1 (by decide) hd0 hd1 hr01 hm1,
      reflMatrix_diag_pow12 hs.1 (by decide) hd0 hd2 hr02 hm2,
      reflMatrix_adj_pow12 hs.1 (by decide) hd0 hr01 hm1,
      reflMatrix_adj_pow12 hs.1 (by decide) hd0 hr02 hm2,
      reflMatrix_opp_pow12 hs.1 (by decide) (by decide) hd0 hr01 hr02 hr12 hm1 hm2⟩
    change (reflMatrix q 0 0 0 : K) = s ^ (d0 % 12)
    rw [congrArg Units.val (reflMatrix_self_self q 0), hd0, pow_mod12 hs.1]
  · dsimp only
    have hm0 := rootStringLen_eq_rootLen12 hs (by decide : (1 : Fin 3) ≠ 0) hfin hd1 hr10
    have hm2 := rootStringLen_eq_rootLen12 hs (by decide : (1 : Fin 3) ≠ 2) hfin hd1 hr12
    refine ⟨reflMatrix_diag_pow12 hs.1 (by decide) hd1 hd0 hr10 hm0, ?_,
      reflMatrix_diag_pow12 hs.1 (by decide) hd1 hd2 hr12 hm2, ?_,
      reflMatrix_opp_pow12 hs.1 (by decide) (by decide) hd1 hr10 hr12 hr02 hm0 hm2,
      reflMatrix_adj_pow12 hs.1 (by decide) hd1 hr12 hm2⟩
    · change (reflMatrix q 1 1 1 : K) = s ^ (d1 % 12)
      rw [congrArg Units.val (reflMatrix_self_self q 1), hd1, pow_mod12 hs.1]
    · change (reflMatrix q 1 0 1 : K) * (reflMatrix q 1 1 0 : K) = _
      rw [mul_comm]
      exact reflMatrix_adj_pow12 hs.1 (by decide) hd1 hr10 hm0
  · dsimp only
    have hm0 := rootStringLen_eq_rootLen12 hs (by decide : (2 : Fin 3) ≠ 0) hfin hd2 hr20
    have hm1 := rootStringLen_eq_rootLen12 hs (by decide : (2 : Fin 3) ≠ 1) hfin hd2 hr21
    refine ⟨reflMatrix_diag_pow12 hs.1 (by decide) hd2 hd0 hr20 hm0,
      reflMatrix_diag_pow12 hs.1 (by decide) hd2 hd1 hr21 hm1, ?_,
      reflMatrix_opp_pow12 hs.1 (by decide) (by decide) hd2 hr20 hr21 hr01 hm0 hm1, ?_, ?_⟩
    · change (reflMatrix q 2 2 2 : K) = s ^ (d2 % 12)
      rw [congrArg Units.val (reflMatrix_self_self q 2), hd2, pow_mod12 hs.1]
    · change (reflMatrix q 2 0 2 : K) * (reflMatrix q 2 2 0 : K) = _
      rw [mul_comm]
      exact reflMatrix_adj_pow12 hs.1 (by decide) hd2 hr20 hm0
    · change (reflMatrix q 2 1 2 : K) * (reflMatrix q 2 2 1 : K) = _
      rw [mul_comm]
      exact reflMatrix_adj_pow12 hs.1 (by decide) hd2 hr21 hm1

private theorem isPow12Invs_reflMatrixWord {s : K} (hs : IsPrim12thRoot s)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} {st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)}
    (hq : IsPow12Invs s q st) (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    (w : List (Fin 3)) :
    IsPow12Invs s (reflMatrixWord q w) (step12Word st w) := by
  induction w generalizing q st with
  | nil => exact hq
  | cons i w ih =>
    exact ih (isPow12Invs_reflMatrix hs hq hfin i) (finite_nicholsAlgebra_reflMatrix q i hfin)

/-- Kill a `IsPow12Invs` configuration whose reflection word `w` hits a zero diagonal exponent. -/
private theorem not_finite_of_step12_diag_zero {s : K} (hs : IsPrim12thRoot s)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} {st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)}
    (hq : IsPow12Invs s q st) (w : List (Fin 3)) (j : Fin 3)
    (h0 : (match j with
      | ⟨0, _⟩ => (step12Word st w).1.1
      | ⟨1, _⟩ => (step12Word st w).1.2.1
      | ⟨2, _⟩ => (step12Word st w).1.2.2) = 0) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) := by
  intro hfin
  have hfin_w := finite_nicholsAlgebra_reflMatrixWord q w hfin
  have hinv := isPow12Invs_reflMatrixWord hs hq hfin w
  fin_cases j
  · dsimp only at h0
    exact diag_ne_one_of_finite _ 0 hfin_w (by rw [hinv.1, h0, pow_zero])
  · dsimp only at h0
    exact diag_ne_one_of_finite _ 1 hfin_w (by rw [hinv.2.1, h0, pow_zero])
  · dsimp only at h0
    exact diag_ne_one_of_finite _ 2 hfin_w (by rw [hinv.2.2.1, h0, pow_zero])

/-- Kill a `IsPow12Invs` configuration whose reflection word `w` hits a rank-2 Cartan-Cartan
subdiagram with `m * n ≥ 4` at pair `(i, j)`. -/
private theorem not_finite_of_step12_cartan_pair {s : K} (hs : IsPrim12thRoot s)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} {st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)}
    (hq : IsPow12Invs s q st) (w : List (Fin 3))
    {i j : Fin 3} (hij : i ≠ j) {da db rab m n : ℕ}
    (hda : (match i with
      | ⟨0, _⟩ => (step12Word st w).1.1
      | ⟨1, _⟩ => (step12Word st w).1.2.1
      | ⟨2, _⟩ => (step12Word st w).1.2.2) = da)
    (hdb : (match j with
      | ⟨0, _⟩ => (step12Word st w).1.1
      | ⟨1, _⟩ => (step12Word st w).1.2.1
      | ⟨2, _⟩ => (step12Word st w).1.2.2) = db)
    (hrab : (if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then (step12Word st w).2.1
      else if i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0 then (step12Word st w).2.2.1
      else (step12Word st w).2.2.2) = rab)
    (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hmn : 4 ≤ m * n)
    (hc0 : (m * da + rab) % 12 = 0) (hc1 : (n * db + rab) % 12 = 0)
    (hp0 : ∀ k, 1 ≤ k → k ≤ m → k * da % 12 ≠ 0)
    (hp1 : ∀ k, 1 ≤ k → k ≤ n → k * db % 12 ≠ 0) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) := by
  intro hfin
  have hfin_w := finite_nicholsAlgebra_reflMatrixWord q w hfin
  have hinv := isPow12Invs_reflMatrixWord hs hq hfin w
  have hsub_fin := finite_nicholsAlgebra_rankTwoSubmatrix (reflMatrixWord q w) hij hfin_w
  have hpt : rankTwoTriple (rankTwoSubmatrix (reflMatrixWord q w) i j) =
      (s ^ da, s ^ db, s ^ rab) := by
    rw [rankTwoTriple_rankTwoSubmatrix]
    rcases hinv with ⟨h0, h1, h2, h01, h02, h12⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact Prod.ext (h0.trans (congrArg (s ^ ·) hda))
        (Prod.ext (h1.trans (congrArg (s ^ ·) hdb)) (h01.trans (congrArg (s ^ ·) hrab)))
    · exact Prod.ext (h0.trans (congrArg (s ^ ·) hda))
        (Prod.ext (h2.trans (congrArg (s ^ ·) hdb)) (h02.trans (congrArg (s ^ ·) hrab)))
    · exact Prod.ext (h1.trans (congrArg (s ^ ·) hda))
        (Prod.ext (h0.trans (congrArg (s ^ ·) hdb))
          ((mul_comm _ _).trans (h01.trans (congrArg (s ^ ·) hrab))))
    · exact absurd rfl hij
    · exact Prod.ext (h1.trans (congrArg (s ^ ·) hda))
        (Prod.ext (h2.trans (congrArg (s ^ ·) hdb)) (h12.trans (congrArg (s ^ ·) hrab)))
    · exact Prod.ext (h2.trans (congrArg (s ^ ·) hda))
        (Prod.ext (h0.trans (congrArg (s ^ ·) hdb))
          ((mul_comm _ _).trans (h02.trans (congrArg (s ^ ·) hrab))))
    · exact Prod.ext (h2.trans (congrArg (s ^ ·) hda))
        (Prod.ext (h1.trans (congrArg (s ^ ·) hdb))
          ((mul_comm _ _).trans (h12.trans (congrArg (s ^ ·) hrab))))
    · exact absurd rfl hij
  refine not_finite_of_cartan_prod_ge_four hpt hm1 hn1 hmn ?_ ?_ ?_ ?_ hsub_fin
  · rw [← pow_mul, mul_comm da m, ← pow_add, pow_eq_one_iff_mod12 hs]; exact hc0
  · intro k hk1 hkm
    rw [← pow_mul, mul_comm da k, ne_eq, pow_eq_one_iff_mod12 hs]
    exact hp0 k hk1 hkm
  · rw [← pow_mul, mul_comm db n, ← pow_add, pow_eq_one_iff_mod12 hs]; exact hc1
  · intro k hk1 hkn
    rw [← pow_mul, mul_comm db k, ne_eq, pow_eq_one_iff_mod12 hs]
    exact hp1 k hk1 hkn

private theorem not_finite_chain_BR1 {s : K} (hs : IsPrim12thRoot s)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsPow12Invs s q ((8, 8, 8), (4, 0, 1))) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) :=
  not_finite_of_step12_diag_zero hs hq [1, 0] 2 (by decide)

private theorem not_finite_tri_BR1R1 {s : K} (hs : IsPrim12thRoot s)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsPow12Invs s q ((8, 8, 8), (4, 1, 1))) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) :=
  not_finite_of_step12_diag_zero hs hq [0, 1, 0] 2 (by decide)

private theorem not_finite_chain_R1R2 {s : K} (hs : IsPrim12thRoot s)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsPow12Invs s q ((8, 8, 8), (1, 0, 7))) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) :=
  not_finite_of_step12_diag_zero hs hq [0, 1, 2, 1, 2, 0, 2] 1 (by decide)

private theorem not_finite_chain_R1R1 {s : K} (hs : IsPrim12thRoot s)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsPow12Invs s q ((8, 8, 8), (1, 0, 1))) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) :=
  not_finite_of_step12_diag_zero hs hq [0, 1, 2, 1, 2, 1, 0, 1] 2 (by decide)

private theorem not_finite_tri_BBR1 {s : K} (hs : IsPrim12thRoot s)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsPow12Invs s q ((8, 8, 8), (4, 4, 1))) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) :=
  not_finite_of_step12_cartan_pair hs hq [1, 2] (i := 0) (j := 1) (by decide)
    (da := 11) (db := 5) (rab := 4) (m := 4) (n := 4)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun k hk1 hk4 ↦ by interval_cases k <;> omega)
    (fun k hk1 hk4 ↦ by interval_cases k <;> omega)

private theorem not_finite_tri_BR1R2 {s : K} (hs : IsPrim12thRoot s)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsPow12Invs s q ((8, 8, 8), (4, 1, 7))) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) :=
  not_finite_of_step12_cartan_pair hs hq [0, 2] (i := 0) (j := 1) (by decide)
    (da := 5) (db := 8) (rab := 4) (m := 4) (n := 1)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun k hk1 hk4 ↦ by interval_cases k <;> omega)
    (fun k hk1 hk1' ↦ by interval_cases k; omega)

private theorem not_finite_tri_R1R1R1 {s : K} (hs : IsPrim12thRoot s)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsPow12Invs s q ((8, 8, 8), (1, 1, 1))) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) :=
  not_finite_of_step12_cartan_pair hs hq [0, 1] (i := 0) (j := 2) (by decide)
    (da := 5) (db := 9) (rab := 3) (m := 9) (n := 1)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun k hk1 hk9 ↦ by interval_cases k <;> omega)
    (fun k hk1 hk1' ↦ by interval_cases k; omega)

private theorem not_finite_tri_R1R1R2 {s : K} (hs : IsPrim12thRoot s)
    {q : Matrix (Fin 3) (Fin 3) Kˣ} (hq : IsPow12Invs s q ((8, 8, 8), (1, 1, 7))) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) :=
  not_finite_of_step12_cartan_pair hs hq [1, 0] (i := 1) (j := 2) (by decide)
    (da := 5) (db := 9) (rab := 9) (m := 3) (n := 3)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun k hk1 hk3 ↦ by interval_cases k <;> omega)
    (fun k hk1 hk3 ↦ by interval_cases k <;> omega)

end Primitive12thRootAutomaton

section RankThreeClassification

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem eq_or_eq_neg_of_sq_eq {a b : K} (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := by
  have hfac : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

private theorem edge_classification {q : Matrix (Fin 3) (Fin 3) Kˣ} {ζ : K}
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hii : ∀ i : Fin 3, (q i i : K) = ζ)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) {i j : Fin 3} (hij : i ≠ j) :
    (q i j : K) * (q j i : K) = 1 ∨ (q i j : K) * (q j i : K) = ζ ^ 2 ∨
      ((q i j : K) * (q j i : K)) ^ 2 = -ζ := by
  by_cases h1 : (q i j : K) * (q j i : K) = 1
  · exact Or.inl h1
  · right
    have hpt : rankTwoTriple (rankTwoSubmatrix q i j) = (ζ, ζ, (q i j : K) * (q j i : K)) := by
      rw [rankTwoTriple_rankTwoSubmatrix, hii i, hii j]
    exact rankTwo_uniform_cubeRoot_classification hζ hζ_ne hpt h1
      (finite_nicholsAlgebra_rankTwoSubmatrix q hij hfin)

private theorem chain_is_A3 {q : Matrix (Fin 3) (Fin 3) Kˣ} {ζ : K}
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hii : ∀ i : Fin 3, (q i i : K) = ζ)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q)))
    (h02 : (q 0 2 : K) * (q 2 0 : K) = 1)
    (h01 : (q 0 1 : K) * (q 1 0 : K) = ζ ^ 2 ∨ ((q 0 1 : K) * (q 1 0 : K)) ^ 2 = -ζ)
    (h12 : (q 1 2 : K) * (q 2 1 : K) = ζ ^ 2 ∨ ((q 1 2 : K) * (q 2 1 : K)) ^ 2 = -ζ) :
    (q 0 1 : K) * (q 1 0 : K) = ζ ^ 2 ∧ (q 1 2 : K) * (q 2 1 : K) = ζ ^ 2 := by
  rcases h01 with h01B | h01R <;> rcases h12 with h12B | h12R
  · exact ⟨h01B, h12B⟩
  · exfalso
    set s : K := (q 1 2 : K) * (q 2 1 : K)
    obtain ⟨hs, hζ8, hζ4, _⟩ := isPrim12thRoot_of_sq_eq_neg_cubeRoot hζ hζ_ne h12R
    exact not_finite_chain_BR1 hs
      ⟨by rw [hii 0, hζ8], by rw [hii 1, hζ8], by rw [hii 2, hζ8],
       by rw [h01B, hζ4], by rw [h02, pow_zero], by rw [pow_one]⟩ hfin
  · exfalso
    set s : K := (q 0 1 : K) * (q 1 0 : K)
    obtain ⟨hs, hζ8, hζ4, _⟩ := isPrim12thRoot_of_sq_eq_neg_cubeRoot hζ hζ_ne h01R
    let q' := permMatrix q (Equiv.swap (0 : Fin 3) 2)
    have hfin' := finite_nicholsAlgebra_permMatrix q (Equiv.swap (0 : Fin 3) 2) hfin
    refine not_finite_chain_BR1 hs ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hfin'
    · rw [permMatrix_apply, hii, hζ8]
    · rw [permMatrix_apply, hii, hζ8]
    · rw [permMatrix_apply, hii, hζ8]
    · change (q 2 1 : K) * (q 1 2 : K) = s ^ 4; rw [mul_comm, h12B, hζ4]
    · change (q 2 0 : K) * (q 0 2 : K) = s ^ 0; rw [mul_comm, h02, pow_zero]
    · change (q 1 0 : K) * (q 0 1 : K) = s ^ 1; rw [mul_comm, pow_one]
  · exfalso
    set s : K := (q 0 1 : K) * (q 1 0 : K)
    obtain ⟨hs, hζ8, _, hs7⟩ := isPrim12thRoot_of_sq_eq_neg_cubeRoot hζ hζ_ne h01R
    rcases eq_or_eq_neg_of_sq_eq (h12R.trans h01R.symm) with hsame | hneg
    · exact not_finite_chain_R1R1 hs
        ⟨by rw [hii 0, hζ8], by rw [hii 1, hζ8], by rw [hii 2, hζ8],
         by rw [pow_one], by rw [h02, pow_zero], by rw [hsame, pow_one]⟩ hfin
    · exact not_finite_chain_R1R2 hs
        ⟨by rw [hii 0, hζ8], by rw [hii 1, hζ8], by rw [hii 2, hζ8],
         by rw [pow_one], by rw [h02, pow_zero], by rw [hneg, hs7]⟩ hfin

private theorem not_finite_triangle_of_edges {q : Matrix (Fin 3) (Fin 3) Kˣ} {ζ : K}
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hii : ∀ i : Fin 3, (q i i : K) = ζ)
    (h01 : (q 0 1 : K) * (q 1 0 : K) = ζ ^ 2 ∨ ((q 0 1 : K) * (q 1 0 : K)) ^ 2 = -ζ)
    (h02 : (q 0 2 : K) * (q 2 0 : K) = ζ ^ 2 ∨ ((q 0 2 : K) * (q 2 0 : K)) ^ 2 = -ζ)
    (h12 : (q 1 2 : K) * (q 2 1 : K) = ζ ^ 2 ∨ ((q 1 2 : K) * (q 2 1 : K)) ^ 2 = -ζ) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) := by
  intro hfin
  have hBBR1 : ∀ (q' : Matrix (Fin 3) (Fin 3) Kˣ),
      (∀ i, (q' i i : K) = ζ) →
      Module.Finite K (NicholsAlgebra (valMatrix q')) →
      (q' 0 1 : K) * (q' 1 0 : K) = ζ ^ 2 →
      (q' 0 2 : K) * (q' 2 0 : K) = ζ ^ 2 →
      ((q' 1 2 : K) * (q' 2 1 : K)) ^ 2 = -ζ → False := by
    intro q' hd' hf' e01 e02 e12
    set s : K := (q' 1 2 : K) * (q' 2 1 : K)
    obtain ⟨hs, hζ8, hζ4, _⟩ := isPrim12thRoot_of_sq_eq_neg_cubeRoot hζ hζ_ne e12
    exact not_finite_tri_BBR1 hs
      ⟨by rw [hd' 0, hζ8], by rw [hd' 1, hζ8], by rw [hd' 2, hζ8],
       by rw [e01, hζ4], by rw [e02, hζ4], by rw [pow_one]⟩ hf'
  have hBRR : ∀ (q' : Matrix (Fin 3) (Fin 3) Kˣ),
      (∀ i, (q' i i : K) = ζ) →
      Module.Finite K (NicholsAlgebra (valMatrix q')) →
      (q' 0 1 : K) * (q' 1 0 : K) = ζ ^ 2 →
      ((q' 0 2 : K) * (q' 2 0 : K)) ^ 2 = -ζ →
      ((q' 1 2 : K) * (q' 2 1 : K)) ^ 2 = -ζ → False := by
    intro q' hd' hf' e01 e02 e12
    set s : K := (q' 0 2 : K) * (q' 2 0 : K)
    obtain ⟨hs, hζ8, hζ4, hs7⟩ := isPrim12thRoot_of_sq_eq_neg_cubeRoot hζ hζ_ne e02
    rcases eq_or_eq_neg_of_sq_eq (e12.trans e02.symm) with hsame | hneg
    · exact not_finite_tri_BR1R1 hs
        ⟨by rw [hd' 0, hζ8], by rw [hd' 1, hζ8], by rw [hd' 2, hζ8],
         by rw [e01, hζ4], by rw [pow_one], by rw [hsame, pow_one]⟩ hf'
    · exact not_finite_tri_BR1R2 hs
        ⟨by rw [hd' 0, hζ8], by rw [hd' 1, hζ8], by rw [hd' 2, hζ8],
         by rw [e01, hζ4], by rw [pow_one], by rw [hneg, hs7]⟩ hf'
  have hR112 : ∀ (q' : Matrix (Fin 3) (Fin 3) Kˣ) (s : K),
      s ^ 2 = -ζ → (∀ i, (q' i i : K) = ζ) →
      Module.Finite K (NicholsAlgebra (valMatrix q')) →
      (q' 0 1 : K) * (q' 1 0 : K) = s →
      (q' 0 2 : K) * (q' 2 0 : K) = s →
      (q' 1 2 : K) * (q' 2 1 : K) = -s → False := by
    intro q' s hs2 hd' hf' e01 e02 e12
    obtain ⟨hs, hζ8, _, hs7⟩ := isPrim12thRoot_of_sq_eq_neg_cubeRoot hζ hζ_ne hs2
    exact not_finite_tri_R1R1R2 hs
      ⟨by rw [hd' 0, hζ8], by rw [hd' 1, hζ8], by rw [hd' 2, hζ8],
       by rw [e01, pow_one], by rw [e02, pow_one], by rw [e12, hs7]⟩ hf'
  rcases h01 with h01B | h01R <;> rcases h02 with h02B | h02R <;> rcases h12 with h12B | h12R
  · -- B-B-B
    refine not_finite_tri_BBB hζ hζ_ne hii (fun i j hij ↦ ?_) hfin
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01B
    · exact h02B
    · rw [mul_comm]; exact h01B
    · exact absurd rfl hij
    · exact h12B
    · rw [mul_comm]; exact h02B
    · rw [mul_comm]; exact h12B
    · exact absurd rfl hij
  · -- B-B-R1
    exact hBBR1 q hii hfin h01B h02B h12R
  · -- B-R1-B: swap 0 <-> 1
    exact hBBR1 (permMatrix q (Equiv.swap (0 : Fin 3) 1)) (fun i ↦ hii _)
      (finite_nicholsAlgebra_permMatrix q _ hfin)
      (by change (q 1 0 : K) * (q 0 1 : K) = _; rw [mul_comm]; exact h01B)
      (by change (q 1 2 : K) * (q 2 1 : K) = _; exact h12B)
      (by change ((q 0 2 : K) * (q 2 0 : K)) ^ 2 = _; exact h02R)
  · -- B-R1-R1/R2
    exact hBRR q hii hfin h01B h02R h12R
  · -- R1-B-B: swap 0 <-> 2
    exact hBBR1 (permMatrix q (Equiv.swap (0 : Fin 3) 2)) (fun i ↦ hii _)
      (finite_nicholsAlgebra_permMatrix q _ hfin)
      (by change (q 2 1 : K) * (q 1 2 : K) = _; rw [mul_comm]; exact h12B)
      (by change (q 2 0 : K) * (q 0 2 : K) = _; rw [mul_comm]; exact h02B)
      (by change ((q 1 0 : K) * (q 0 1 : K)) ^ 2 = _; rw [mul_comm]; exact h01R)
  · -- R1-B-R1/R2: swap 1 <-> 2
    exact hBRR (permMatrix q (Equiv.swap (1 : Fin 3) 2)) (fun i ↦ hii _)
      (finite_nicholsAlgebra_permMatrix q _ hfin)
      (by change (q 0 2 : K) * (q 2 0 : K) = _; exact h02B)
      (by change ((q 0 1 : K) * (q 1 0 : K)) ^ 2 = _; exact h01R)
      (by change ((q 2 1 : K) * (q 1 2 : K)) ^ 2 = _; rw [mul_comm]; exact h12R)
  · -- R1-R1/R2-B: swap 0 <-> 2
    exact hBRR (permMatrix q (Equiv.swap (0 : Fin 3) 2)) (fun i ↦ hii _)
      (finite_nicholsAlgebra_permMatrix q _ hfin)
      (by change (q 2 1 : K) * (q 1 2 : K) = _; rw [mul_comm]; exact h12B)
      (by change ((q 2 0 : K) * (q 0 2 : K)) ^ 2 = _; rw [mul_comm]; exact h02R)
      (by change ((q 1 0 : K) * (q 0 1 : K)) ^ 2 = _; rw [mul_comm]; exact h01R)
  · -- R-R-R
    set s : K := (q 0 1 : K) * (q 1 0 : K)
    obtain ⟨hs, hζ8, _, _⟩ := isPrim12thRoot_of_sq_eq_neg_cubeRoot hζ hζ_ne h01R
    rcases eq_or_eq_neg_of_sq_eq (h02R.trans h01R.symm) with h02p | h02n <;>
      rcases eq_or_eq_neg_of_sq_eq (h12R.trans h01R.symm) with h12p | h12n
    · exact not_finite_tri_R1R1R1 hs
        ⟨by rw [hii 0, hζ8], by rw [hii 1, hζ8], by rw [hii 2, hζ8],
         by rw [pow_one], by rw [h02p, pow_one], by rw [h12p, pow_one]⟩ hfin
    · exact hR112 q s h01R hii hfin rfl h02p h12n
    · exact hR112 (permMatrix q (Equiv.swap (0 : Fin 3) 1)) s h01R (fun i ↦ hii _)
        (finite_nicholsAlgebra_permMatrix q _ hfin)
        (by change (q 1 0 : K) * (q 0 1 : K) = _; rw [mul_comm])
        (by change (q 1 2 : K) * (q 2 1 : K) = _; exact h12p)
        (by change (q 0 2 : K) * (q 2 0 : K) = _; exact h02n)
    · exact hR112 (permMatrix q (Equiv.swap (0 : Fin 3) 2)) (-s)
        (by rw [neg_sq]; exact h01R) (fun i ↦ hii _)
        (finite_nicholsAlgebra_permMatrix q _ hfin)
        (by change (q 2 1 : K) * (q 1 2 : K) = _; rw [mul_comm]; exact h12n)
        (by change (q 2 0 : K) * (q 0 2 : K) = _; rw [mul_comm]; exact h02n)
        (by change (q 1 0 : K) * (q 0 1 : K) = _; rw [neg_neg, mul_comm])

/-- **Heckenberger's rank-3 uniform cube-root classification**: if `q` is a `3 × 3` unit braiding
matrix with uniform primitive cube-root diagonal `ζ`, no isolated vertex in its generalized Dynkin
diagram, and finite-dimensional Nichols algebra, then `q` is a permuted Cartan $A_3$ chain. -/
theorem rankThree_uniform_cubeRoot_classification {q : Matrix (Fin 3) (Fin 3) Kˣ} {ζ : K}
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hii : ∀ i : Fin 3, (q i i : K) = ζ)
    (hno0 : ¬ ((q 0 1 : K) * (q 1 0 : K) = 1 ∧ (q 0 2 : K) * (q 2 0 : K) = 1))
    (hno1 : ¬ ((q 0 1 : K) * (q 1 0 : K) = 1 ∧ (q 1 2 : K) * (q 2 1 : K) = 1))
    (hno2 : ¬ ((q 0 2 : K) * (q 2 0 : K) = 1 ∧ (q 1 2 : K) * (q 2 1 : K) = 1))
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) :
    ∃ σ : Equiv.Perm (Fin 3),
      (q (σ 0) (σ 1) : K) * (q (σ 1) (σ 0) : K) = ζ ^ 2 ∧
      (q (σ 1) (σ 2) : K) * (q (σ 2) (σ 1) : K) = ζ ^ 2 ∧
      (q (σ 0) (σ 2) : K) * (q (σ 2) (σ 0) : K) = 1 := by
  have h01 := edge_classification hζ hζ_ne hii hfin (by decide : (0 : Fin 3) ≠ 1)
  have h02 := edge_classification hζ hζ_ne hii hfin (by decide : (0 : Fin 3) ≠ 2)
  have h12 := edge_classification hζ hζ_ne hii hfin (by decide : (1 : Fin 3) ≠ 2)
  rcases h01 with h01_1 | h01_ne
  · rcases h02 with h02_1 | h02_ne
    · exact absurd ⟨h01_1, h02_1⟩ hno0
    · rcases h12 with h12_1 | h12_ne
      · exact absurd ⟨h01_1, h12_1⟩ hno1
      · -- Only (0, 1) = 1; put (0, 1) at (0, 2) via swap 1 <-> 2
        let σ := Equiv.swap (1 : Fin 3) 2
        have hch := chain_is_A3 hζ hζ_ne (fun i ↦ hii (σ i))
          (finite_nicholsAlgebra_permMatrix q σ hfin)
          (by change (q 0 1 : K) * (q 1 0 : K) = 1; exact h01_1)
          (by change (q 0 2 : K) * (q 2 0 : K) = _ ∨ _; exact h02_ne)
          (by
            change (q 2 1 : K) * (q 1 2 : K) = ζ ^ 2 ∨ ((q 2 1 : K) * (q 1 2 : K)) ^ 2 = -ζ
            rw [mul_comm (q 2 1 : K) (q 1 2 : K)]
            exact h12_ne)
        exact ⟨σ, hch.1, hch.2, h01_1⟩
  · rcases h02 with h02_1 | h02_ne
    · rcases h12 with h12_1 | h12_ne
      · exact absurd ⟨h02_1, h12_1⟩ hno2
      · -- Only (0, 2) = 1; identity permutation!
        have hch := chain_is_A3 hζ hζ_ne hii hfin h02_1 h01_ne h12_ne
        exact ⟨1, hch.1, hch.2, h02_1⟩
    · rcases h12 with h12_1 | h12_ne
      · -- Only (1, 2) = 1; put (1, 2) at (0, 2) via swap 0 <-> 1
        let σ := Equiv.swap (0 : Fin 3) 1
        have hch := chain_is_A3 hζ hζ_ne (fun i ↦ hii (σ i))
          (finite_nicholsAlgebra_permMatrix q σ hfin)
          (by change (q 1 2 : K) * (q 2 1 : K) = 1; exact h12_1)
          (by
            change (q 1 0 : K) * (q 0 1 : K) = ζ ^ 2 ∨ ((q 1 0 : K) * (q 0 1 : K)) ^ 2 = -ζ
            rw [mul_comm (q 1 0 : K) (q 0 1 : K)]
            exact h01_ne)
          (by change (q 0 2 : K) * (q 2 0 : K) = _ ∨ _; exact h02_ne)
        exact ⟨σ, hch.1, hch.2, h12_1⟩
      · exact absurd hfin (not_finite_triangle_of_edges hζ hζ_ne hii h01_ne h02_ne h12_ne)

end RankThreeClassification

end NicholsAlgebra
