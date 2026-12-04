module

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

/-!
# Order-One Quasi-Orthogonal Polynomials

This module develops the algebraic theory of order-one quasi-orthogonal polynomials with respect
to an `R`-linear functional on `R[X]`, together with Chihara's characterization over a field as
two-term linear combinations of consecutive polynomials in an orthogonal family.

## Main declarations

* `Polynomial.IsQuasiOrthogonalOne`, `Polynomial.isQuasiOrthogonalOne_def`,
  `Polynomial.isQuasiOrthogonalOne_iff`, `Polynomial.isQuasiOrthogonalOne_zero_right`,
  `Polynomial.isQuasiOrthogonalOne_zero_degree`, `Polynomial.isQuasiOrthogonalOne_one_degree`.
* `Polynomial.IsQuasiOrthogonalOne.natDegree_le`,
  `Polynomial.IsQuasiOrthogonalOne.apply_X_pow_mul_eq_zero`,
  `Polynomial.IsQuasiOrthogonalOne.apply_mul_eq_zero_of_degree_lt`,
  `Polynomial.IsQuasiOrthogonalOne.apply_mul_eq_zero_of_natDegree_lt`,
  `Polynomial.IsQuasiOrthogonalOne.add`, `Polynomial.IsQuasiOrthogonalOne.smul`.
* `Polynomial.IsQuasiOrthogonalOne.of_isOrthogonalFamily_self`,
  `Polynomial.IsQuasiOrthogonalOne.of_isOrthogonalFamily_pred`,
  `Polynomial.IsQuasiOrthogonalOne.of_C_mul_add`,
  `Polynomial.exists_sum_repr_of_natDegree_le`,
  `PaperLib.Polynomial.IsOrthogonalFamily.exists_sum_repr_of_natDegree_le`,
  `Polynomial.linearIndependent_pair_isOrthogonalFamily`.
* `Polynomial.isQuasiOrthogonalOne_iff_exists_C_mul_add`,
  `Polynomial.ne_zero_and_isQuasiOrthogonalOne_iff_exists`,
  `Polynomial.monic_and_natDegree_and_isQuasiOrthogonalOne_iff`,
  `Polynomial.natDegree_eq_and_isQuasiOrthogonalOne_iff`.
* `Polynomial.isQuasiOrthogonalOne_chebyshevU_two_add`,
  `Polynomial.isQuasiOrthogonalOne_monic_chebyshevU_witness`,
  `Polynomial.not_isQuasiOrthogonalOne_chebyshevU_one`.
-/

@[expose] public section

open PaperLib.Polynomial

namespace Polynomial

/-! ### 1. Definition and Basic API for Order-One Quasi-Orthogonality -/

section CommRing
variable {R : Type*} [CommRing R]

/-- A polynomial `p ∈ R[X]` is *quasi-orthogonal of order one* of degree bound `n` with respect to
an `R`-linear functional `L : R[X] →ₗ[R] R` if `p.natDegree ≤ n` and `L (X ^ k * p) = 0` for all
`k : ℕ` with `k + 1 < n`. -/
def IsQuasiOrthogonalOne (L : R[X] →ₗ[R] R) (n : ℕ) (p : R[X]) : Prop :=
  p.natDegree ≤ n ∧ ∀ k : ℕ, k + 1 < n → L (X ^ k * p) = 0

theorem isQuasiOrthogonalOne_def (L : R[X] →ₗ[R] R) (n : ℕ) (p : R[X]) :
    IsQuasiOrthogonalOne L n p =
      (p.natDegree ≤ n ∧ ∀ k : ℕ, k + 1 < n → L (X ^ k * p) = 0) :=
  rfl

@[simp 900, grind =]
theorem isQuasiOrthogonalOne_iff {L : R[X] →ₗ[R] R} {n : ℕ} {p : R[X]} :
    IsQuasiOrthogonalOne L n p ↔
      p.natDegree ≤ n ∧ ∀ k : ℕ, k + 1 < n → L (X ^ k * p) = 0 :=
  Iff.rfl

@[simp, grind .]
theorem isQuasiOrthogonalOne_zero_right (L : R[X] →ₗ[R] R) (n : ℕ) :
    IsQuasiOrthogonalOne L n 0 :=
  ⟨by simp, fun _ _ ↦ by simp⟩

@[simp]
theorem isQuasiOrthogonalOne_zero_degree {L : R[X] →ₗ[R] R} {p : R[X]} :
    IsQuasiOrthogonalOne L 0 p ↔ p.natDegree = 0 := by
  rw [isQuasiOrthogonalOne_def]
  simp

@[simp]
theorem isQuasiOrthogonalOne_one_degree {L : R[X] →ₗ[R] R} {p : R[X]} :
    IsQuasiOrthogonalOne L 1 p ↔ p.natDegree ≤ 1 := by
  rw [isQuasiOrthogonalOne_def]
  simp only [and_iff_left_iff_imp]
  intro _ k hk
  omega

/-- Degree bound extracted from `IsQuasiOrthogonalOne L n p`. -/
theorem IsQuasiOrthogonalOne.natDegree_le {L : R[X] →ₗ[R] R} {n : ℕ} {p : R[X]}
    (hp : IsQuasiOrthogonalOne L n p) : p.natDegree ≤ n :=
  hp.1

/-- Monomial orthogonality extracted from `IsQuasiOrthogonalOne L n p`. -/
theorem IsQuasiOrthogonalOne.apply_X_pow_mul_eq_zero {L : R[X] →ₗ[R] R} {n : ℕ} {p : R[X]}
    (hp : IsQuasiOrthogonalOne L n p) {k : ℕ} (hk : k + 1 < n) : L (X ^ k * p) = 0 :=
  hp.2 k hk

/-- An order-one quasi-orthogonal polynomial `p` of degree bound `n` is `L`-orthogonal to every
polynomial `q` with `q.degree < ((n - 1 : ℕ) : WithBot ℕ)` (including `q = 0`). -/
theorem IsQuasiOrthogonalOne.apply_mul_eq_zero_of_degree_lt {L : R[X] →ₗ[R] R} {n : ℕ}
    {p q : R[X]} (hp : IsQuasiOrthogonalOne L n p)
    (hq : q.degree < ((n - 1 : ℕ) : WithBot ℕ)) : L (q * p) = 0 := by
  rw [mul_comm]
  exact apply_mul_eq_zero_of_forall_lt_X_pow
    (fun j hj ↦ hp.apply_X_pow_mul_eq_zero (by omega)) hq

/-- An order-one quasi-orthogonal polynomial `p` of degree bound `n` is `L`-orthogonal to every
polynomial `q` satisfying `q.natDegree + 1 < n`. -/
theorem IsQuasiOrthogonalOne.apply_mul_eq_zero_of_natDegree_lt {L : R[X] →ₗ[R] R} {n : ℕ}
    {p q : R[X]} (hp : IsQuasiOrthogonalOne L n p) (hq : q.natDegree + 1 < n) : L (q * p) = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  · exact hp.apply_mul_eq_zero_of_degree_lt
      ((natDegree_lt_iff_degree_lt hq0).mp (by omega))

/-- Sums of order-one quasi-orthogonal polynomials of degree bound `n` remain quasi-orthogonal of
order one and degree bound `n`. -/
theorem IsQuasiOrthogonalOne.add {L : R[X] →ₗ[R] R} {n : ℕ} {p q : R[X]}
    (hp : IsQuasiOrthogonalOne L n p) (hq : IsQuasiOrthogonalOne L n q) :
    IsQuasiOrthogonalOne L n (p + q) := by
  refine ⟨natDegree_add_le_of_degree_le hp.natDegree_le hq.natDegree_le, fun k hk ↦ ?_⟩
  rw [mul_add, map_add, hp.apply_X_pow_mul_eq_zero hk, hq.apply_X_pow_mul_eq_zero hk, add_zero]

/-- Scalar multiples of an order-one quasi-orthogonal polynomial of degree bound `n` remain
quasi-orthogonal of order one and degree bound `n`. -/
theorem IsQuasiOrthogonalOne.smul {L : R[X] →ₗ[R] R} {n : ℕ} {p : R[X]}
    (hp : IsQuasiOrthogonalOne L n p) (c : R) : IsQuasiOrthogonalOne L n (c • p) := by
  refine ⟨(natDegree_smul_le c p).trans hp.natDegree_le, fun k hk ↦ ?_⟩
  rw [mul_smul_comm, map_smul, hp.apply_X_pow_mul_eq_zero hk, smul_zero]

/-- Constant-polynomial multiples of an order-one quasi-orthogonal polynomial of degree bound `n`
remain quasi-orthogonal of order one and degree bound `n`. -/
theorem IsQuasiOrthogonalOne.C_mul {L : R[X] →ₗ[R] R} {n : ℕ} {p : R[X]}
    (hp : IsQuasiOrthogonalOne L n p) (c : R) : IsQuasiOrthogonalOne L n (C c * p) := by
  rw [← smul_eq_C_mul]
  exact hp.smul c

end CommRing

/-! ### 2. Orthogonal Family Realizations and Chihara Characterization over a Field -/

section Field
variable {K : Type*} [Field K]

/-- Every member `P n` of a formal orthogonal family for `L` is quasi-orthogonal of order one of
degree bound `n`. -/
theorem IsQuasiOrthogonalOne.of_isOrthogonalFamily_self {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (n : ℕ) : IsQuasiOrthogonalOne L n (P n) :=
  ⟨(hO.natDegree_eq n).le, fun _ hk ↦ hO.apply_X_pow_mul_eq_zero_of_lt (by omega)⟩

/-- For `1 ≤ n`, the predecessor `P (n - 1)` in a formal orthogonal family for `L` is
quasi-orthogonal of order one of degree bound `n`. -/
theorem IsQuasiOrthogonalOne.of_isOrthogonalFamily_pred {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) {n : ℕ} (hn : 1 ≤ n) : IsQuasiOrthogonalOne L n (P (n - 1)) :=
  ⟨(hO.natDegree_eq (n - 1)).le.trans (Nat.sub_le n 1),
    fun _ hk ↦ hO.apply_X_pow_mul_eq_zero_of_lt (by omega)⟩

/-- For `1 ≤ n`, any `K`-linear combination `C a * P n + C b * P (n - 1)` of consecutive elements
of an orthogonal family `P` for `L` is quasi-orthogonal of order one of degree bound `n`. -/
theorem IsQuasiOrthogonalOne.of_C_mul_add {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) {n : ℕ} (hn : 1 ≤ n) (a b : K) :
    IsQuasiOrthogonalOne L n (C a * P n + C b * P (n - 1)) :=
  ((IsQuasiOrthogonalOne.of_isOrthogonalFamily_self hO n).C_mul a).add
    ((IsQuasiOrthogonalOne.of_isOrthogonalFamily_pred hO hn).C_mul b)

/-- Every polynomial `f ∈ K[X]` with `f.natDegree ≤ n` is a `K`-linear combination of any
degree-graded prefix `(P j)_{j ≤ n}` with `(P j).natDegree = j` and `P j ≠ 0`. -/
theorem exists_sum_repr_of_natDegree_le {n : ℕ} {P : ℕ → K[X]}
    (hdeg : ∀ j ≤ n, (P j).natDegree = j ∧ P j ≠ 0) {f : K[X]} (hf : f.natDegree ≤ n) :
    ∃ c : ℕ → K, f = ∑ j ∈ Finset.range (n + 1), C (c j) * P j := by
  classical
  let S : Polynomial.Sequence K :=
    { elems' := fun k ↦ if hk : k ≤ n then P k else X ^ k
      degree_eq' := fun k ↦ by
        split_ifs with hk
        · exact (degree_eq_natDegree (hdeg k hk).2).trans (congrArg Nat.cast (hdeg k hk).1)
        · exact degree_X_pow k }
  have hmem : f ∈ Submodule.span K (S '' Set.Iic n) := by
    rw [S.span_degreeLE fun j hj ↦ by
      have hPj : P j ≠ 0 := (hdeg j hj).2
      have hunit : IsUnit (S j).leadingCoeff := by
        simpa [S, hj] using (Polynomial.leadingCoeff_ne_zero.mpr hPj).isUnit
      exact hunit, mem_degreeLE]
    exact degree_le_natDegree.trans (Nat.cast_le.mpr hf)
  refine Submodule.span_induction (fun r hr ↦ ?_)
    ⟨0, by simp⟩
    (fun _ _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦
      ⟨fun j ↦ c₁ j + c₂ j, by simp [hc₁, hc₂, map_add, add_mul, Finset.sum_add_distrib]⟩)
    (fun a _ _ ⟨c, hc⟩ ↦ ⟨fun j ↦ a * c j, by
      rw [hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_eq_C_mul, C_mul, mul_assoc]⟩)
    hmem
  rcases hr with ⟨j, hj, rfl⟩
  have hjn : j ≤ n := Set.mem_Iic.mp hj
  refine ⟨fun i ↦ if i = j then 1 else 0, ?_⟩
  simp only [S, hjn, ↓reduceDIte]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hjr
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)) hjr

/-- Orthogonal-family specialization of `exists_sum_repr_of_natDegree_le`. -/
theorem IsOrthogonalFamily.exists_sum_repr_of_natDegree_le {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n) :
    ∃ c : ℕ → K, f = ∑ j ∈ Finset.range (n + 1), C (c j) * P j :=
  Polynomial.exists_sum_repr_of_natDegree_le (fun j _ ↦ hO.1 j) hf

/-- Linear independence of consecutive orthogonal polynomials `P n` and `P (n - 1)` for `1 ≤ n`. -/
theorem linearIndependent_pair_isOrthogonalFamily {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) {n : ℕ} (hn : 1 ≤ n) {a b : K} :
    C a * P n + C b * P (n - 1) = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  have hne : n ≠ n - 1 := by omega
  have ha0 : L (P n * (C a * P n + C b * P (n - 1))) = 0 := by rw [h, mul_zero, map_zero]
  have hb0 : L (P (n - 1) * (C a * P n + C b * P (n - 1))) = 0 := by rw [h, mul_zero, map_zero]
  have ha_eq : a * L (P n ^ 2) = 0 := by
    rwa [mul_add, map_add, ← smul_eq_C_mul, mul_smul_comm, map_smul, smul_eq_mul, ← sq,
      ← smul_eq_C_mul, mul_smul_comm, map_smul, smul_eq_mul, hO.apply_mul_eq_zero hne, mul_zero,
      add_zero] at ha0
  have hb_eq : b * L (P (n - 1) ^ 2) = 0 := by
    rwa [mul_add, map_add, ← smul_eq_C_mul, mul_smul_comm, map_smul, smul_eq_mul,
      hO.apply_mul_eq_zero hne.symm, mul_zero, zero_add, ← smul_eq_C_mul, mul_smul_comm,
      map_smul, smul_eq_mul, ← sq] at hb0
  exact ⟨(mul_eq_zero.mp ha_eq).resolve_right (hO.apply_sq_ne_zero n),
    (mul_eq_zero.mp hb_eq).resolve_right (hO.apply_sq_ne_zero (n - 1))⟩

/-- **Chihara Characterization (general form)**: for `1 ≤ n` and an orthogonal family `P` for `L`,
`p` is quasi-orthogonal of order one of degree bound `n` if and only if
`p = C a * P n + C b * P (n - 1)` for some `a, b : K`. -/
theorem isQuasiOrthogonalOne_iff_exists_C_mul_add {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) {n : ℕ} (hn : 1 ≤ n) {p : K[X]} :
    IsQuasiOrthogonalOne L n p ↔ ∃ a b : K, p = C a * P n + C b * P (n - 1) := by
  refine ⟨fun hp ↦ ?_, fun ⟨a, b, hp⟩ ↦ hp ▸ IsQuasiOrthogonalOne.of_C_mul_add hO hn a b⟩
  obtain ⟨c, hc⟩ := exists_sum_repr_of_natDegree_le (fun j _ ↦ hO.1 j) hp.natDegree_le
  have hcz : ∀ j : ℕ, j < n - 1 → c j = 0 := by
    intro j hj
    have hdeg_j : (P j).natDegree + 1 < n := by rw [hO.natDegree_eq j]; omega
    have hL : L (P j * p) = 0 := hp.apply_mul_eq_zero_of_natDegree_lt hdeg_j
    rw [hc, Finset.mul_sum, map_sum] at hL
    have hsum : ∑ i ∈ Finset.range (n + 1), L (P j * (C (c i) * P i)) = c j * L (P j ^ 2) := by
      rw [Finset.sum_eq_single j]
      · rw [← smul_eq_C_mul, mul_smul_comm, map_smul, smul_eq_mul, sq]
      · intro i _ hij
        rw [← smul_eq_C_mul, mul_smul_comm, map_smul, smul_eq_mul,
          hO.apply_mul_eq_zero hij.symm, mul_zero]
      · intro hjr
        exact absurd (Finset.mem_range.mpr (by omega)) hjr
    rw [hsum] at hL
    exact (mul_eq_zero.mp hL).resolve_right (hO.apply_sq_ne_zero j)
  refine ⟨c n, c (n - 1), ?_⟩
  rw [hc, Finset.sum_range_succ, show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range (n - 1), C (c j) * P j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hcz j (Finset.mem_range.mp hj), map_zero, zero_mul]
  rw [show n - 1 + 1 - 1 = n - 1 by omega, hzero, zero_add, add_comm]

/-- **Chihara Characterization (nonzero form)**: for `1 ≤ n` and an orthogonal family `P` for `L`,
`p ≠ 0 ∧ IsQuasiOrthogonalOne L n p` if and only if `p = C a * P n + C b * P (n - 1)` for some
`a, b : K` not both zero. -/
theorem ne_zero_and_isQuasiOrthogonalOne_iff_exists {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) {n : ℕ} (hn : 1 ≤ n) {p : K[X]} :
    p ≠ 0 ∧ IsQuasiOrthogonalOne L n p ↔
      ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ p = C a * P n + C b * P (n - 1) := by
  constructor
  · rintro ⟨hp0, hp⟩
    obtain ⟨a, b, rfl⟩ := (isQuasiOrthogonalOne_iff_exists_C_mul_add hO hn).mp hp
    refine ⟨a, b, ?_, rfl⟩
    by_contra hab
    push Not at hab
    exact hp0 ((linearIndependent_pair_isOrthogonalFamily hO hn).mpr hab)
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨fun h0 ↦ ?_, IsQuasiOrthogonalOne.of_C_mul_add hO hn a b⟩
    have hzero := (linearIndependent_pair_isOrthogonalFamily hO hn).mp h0
    rcases hab with ha | hb
    · exact ha hzero.1
    · exact hb hzero.2

/-- **Chihara Characterization (monic degree-`n` form)**: for `1 ≤ n` and a monic orthogonal
family `P` for `L`, `p` is monic of degree `n` and quasi-orthogonal of order one of degree bound
`n` if and only if `p = P n + C β * P (n - 1)` for some `β : K`. -/
theorem monic_and_natDegree_and_isQuasiOrthogonalOne_iff {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {n : ℕ} (hn : 1 ≤ n) {p : K[X]} :
    p.Monic ∧ p.natDegree = n ∧ IsQuasiOrthogonalOne L n p ↔
      ∃ β : K, p = P n + C β * P (n - 1) := by
  constructor
  · rintro ⟨hpmon, hpdeg, hp⟩
    obtain ⟨a, b, rfl⟩ := (isQuasiOrthogonalOne_iff_exists_C_mul_add hO hn).mp hp
    have hlt_n : (C b * P (n - 1)).natDegree < n :=
      (natDegree_C_mul_le b _).trans_lt (by rw [hO.natDegree_eq (n - 1)]; omega)
    have hPn : (P n).coeff n = 1 := by
      have h := (hmon n).leadingCoeff
      rwa [← coeff_natDegree, hO.natDegree_eq n] at h
    have hcoeff : (C a * P n + C b * P (n - 1)).coeff n = a := by
      rw [coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hlt_n, add_zero, hPn, mul_one]
    have hpcoeff : (C a * P n + C b * P (n - 1)).coeff n = 1 := by
      have h := hpmon.leadingCoeff
      rwa [← coeff_natDegree, hpdeg] at h
    have ha : a = 1 := by rw [← hcoeff, hpcoeff]
    exact ⟨b, by simp [ha]⟩
  · rintro ⟨β, rfl⟩
    have hdeg_lt : (C β * P (n - 1)).degree < (P n).degree := by
      rw [hO.degree_eq n]
      refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
      exact (natDegree_C_mul_le β _).trans_lt (by rw [hO.natDegree_eq (n - 1)]; omega)
    refine ⟨(hmon n).add_of_left hdeg_lt, ?_, ?_⟩
    · rw [natDegree_add_eq_left_of_degree_lt hdeg_lt, hO.natDegree_eq n]
    · simpa using IsQuasiOrthogonalOne.of_C_mul_add hO hn 1 β

/-- **Chihara Characterization (exact degree-`n` form)**: for `1 ≤ n` and an orthogonal family `P`
for `L`, `p` is nonzero of degree `n` and quasi-orthogonal of order one of degree bound `n` if and
only if `p = C a * P n + C b * P (n - 1)` for some `a, b : K` with `a ≠ 0`. -/
theorem natDegree_eq_and_isQuasiOrthogonalOne_iff {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) {n : ℕ} (hn : 1 ≤ n) {p : K[X]} :
    p.natDegree = n ∧ p ≠ 0 ∧ IsQuasiOrthogonalOne L n p ↔
      ∃ a b : K, a ≠ 0 ∧ p = C a * P n + C b * P (n - 1) := by
  constructor
  · rintro ⟨hpdeg, _, hp⟩
    obtain ⟨a, b, rfl⟩ := (isQuasiOrthogonalOne_iff_exists_C_mul_add hO hn).mp hp
    refine ⟨a, b, ?_, rfl⟩
    intro ha
    have hle : (C a * P n + C b * P (n - 1)).natDegree ≤ n - 1 := by
      simpa [ha, hO.natDegree_eq (n - 1)] using natDegree_C_mul_le b (P (n - 1))
    omega
  · rintro ⟨a, b, ha, rfl⟩
    have hlead : a * (P n).leadingCoeff ≠ 0 := mul_ne_zero ha (hO.leadingCoeff_ne_zero n)
    have hdeg_left : (C a * P n).degree = n := by
      rw [degree_C_mul_of_mul_ne_zero hlead, hO.degree_eq n]
    have hdeg_lt : (C b * P (n - 1)).degree < (C a * P n).degree := by
      rw [hdeg_left]
      refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
      exact (natDegree_C_mul_le b _).trans_lt (by rw [hO.natDegree_eq (n - 1)]; omega)
    have hp0 : C a * P n + C b * P (n - 1) ≠ 0 := by
      rw [← degree_ne_bot, degree_add_eq_left_of_degree_lt hdeg_lt, hdeg_left]
      exact WithBot.coe_ne_bot
    refine ⟨?_, hp0, IsQuasiOrthogonalOne.of_C_mul_add hO hn a b⟩
    rw [natDegree_add_eq_left_of_degree_lt hdeg_lt, natDegree_C_mul_of_mul_ne_zero hlead,
      hO.natDegree_eq n]

end Field

/-! ### 3. Non-Vacuity Witnesses over `ℚ` -/

section Witnesses

/-- Positive witness over `ℚ`: `Chebyshev.U ℚ 2 + C 3 * Chebyshev.U ℚ 1` is quasi-orthogonal of
order one of degree bound `2` with respect to `chebyshevUFunctional`. -/
theorem isQuasiOrthogonalOne_chebyshevU_two_add :
    IsQuasiOrthogonalOne chebyshevUFunctional 2 (Chebyshev.U ℚ 2 + C 3 * Chebyshev.U ℚ 1) := by
  simpa using IsQuasiOrthogonalOne.of_C_mul_add isOrthogonalFamily_chebyshevUFunctional
    (by decide : 1 ≤ 2) 1 3

/-- Negative witness over `ℚ`: `1` is not quasi-orthogonal of order one of degree bound `2` with
respect to `chebyshevUFunctional`. -/
theorem not_isQuasiOrthogonalOne_chebyshevU_one :
    ¬ IsQuasiOrthogonalOne chebyshevUFunctional 2 1 := by
  intro h
  have h0 := h.apply_X_pow_mul_eq_zero (k := 0) (by decide : 0 + 1 < 2)
  rw [pow_zero, one_mul] at h0
  have h1 := chebyshevUFunctional_U_mul_U 0 0
  simp [Chebyshev.U_zero, h0] at h1

private theorem monic_inv_two_pow_mul_chebyshevU (n : ℕ) :
    (C ((2⁻¹ : ℚ) ^ n) * Chebyshev.U ℚ n).Monic := by
  have hlead : ((2⁻¹ : ℚ) ^ n) * (Chebyshev.U ℚ n).leadingCoeff = 1 := by
    rw [Chebyshev.leadingCoeff_U_natCast, ← mul_pow]; norm_num
  rw [Monic, leadingCoeff_mul' (by rw [leadingCoeff_C, hlead]; exact one_ne_zero),
    leadingCoeff_C, hlead]

private theorem isOrthogonalFamily_monicChebyshevU :
    IsOrthogonalFamily chebyshevUFunctional (fun n : ℕ ↦ C ((2⁻¹ : ℚ) ^ n) * Chebyshev.U ℚ n) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hm := monic_inv_two_pow_mul_chebyshevU i
    refine ⟨?_, hm.ne_zero⟩
    have hlead : (2⁻¹ : ℚ) ^ i * (Chebyshev.U ℚ i).leadingCoeff ≠ 0 := by
      rw [Chebyshev.leadingCoeff_U_natCast]; positivity
    rw [natDegree_C_mul_of_mul_ne_zero hlead, Chebyshev.natDegree_U_natCast]
  · rw [show (C ((2⁻¹ : ℚ) ^ i) * Chebyshev.U ℚ i) * (C ((2⁻¹ : ℚ) ^ j) * Chebyshev.U ℚ j) =
        ((2⁻¹ : ℚ) ^ i * (2⁻¹ : ℚ) ^ j) • (Chebyshev.U ℚ i * Chebyshev.U ℚ j) by
      rw [smul_eq_C_mul, C_mul]; ring, map_smul, chebyshevUFunctional_U_mul_U, ite_eq_right hij,
      smul_zero]
  · rw [sq, show (C ((2⁻¹ : ℚ) ^ i) * Chebyshev.U ℚ i) * (C ((2⁻¹ : ℚ) ^ i) * Chebyshev.U ℚ i) =
        ((2⁻¹ : ℚ) ^ i * (2⁻¹ : ℚ) ^ i) • (Chebyshev.U ℚ i * Chebyshev.U ℚ i) by
      rw [smul_eq_C_mul, C_mul]; ring, map_smul, chebyshevUFunctional_U_mul_U, ite_eq_left rfl,
      smul_eq_mul, mul_one]
    positivity

/-- Monic Chihara witness over `ℚ`: using the monic rescaled Chebyshev family
`P n = C ((2⁻¹ : ℚ) ^ n) * Chebyshev.U ℚ n`, `P 2 + C 5 * P 1` is monic of degree `2` and
quasi-orthogonal of order one of degree bound `2` for `chebyshevUFunctional`. -/
theorem isQuasiOrthogonalOne_monic_chebyshevU_witness :
    let P : ℕ → ℚ[X] := fun n ↦ C ((2⁻¹ : ℚ) ^ n) * Chebyshev.U ℚ n
    (P 2 + C 5 * P 1).Monic ∧ (P 2 + C 5 * P 1).natDegree = 2 ∧
      IsQuasiOrthogonalOne chebyshevUFunctional 2 (P 2 + C 5 * P 1) :=
  (monic_and_natDegree_and_isQuasiOrthogonalOne_iff isOrthogonalFamily_monicChebyshevU
    monic_inv_two_pow_mul_chebyshevU (by decide : 1 ≤ 2)).mpr ⟨5, rfl⟩

end Witnesses

end Polynomial
