module

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.Defs

import Mathlib.Tactic.FinCases

/-!
# Nearest-Neighbor Recurrences for Multiple Orthogonal Polynomials

General nearest-neighbor recurrence relations and polynomial basis expansion for Type I and Type II
multiple orthogonal polynomials (`Polynomial.typeIIMOP`, `Polynomial.typeIMOP`) of an `r`-tuple of
Borel measures `μ : Fin r → Measure ℝ`:

1. **Pairing linearity & basis expansion (`Polynomial.typeIPairing_add_eval`,
   `Polynomial.exists_sum_typeIIMOP_eq_of_mem_degreeLT`)**: `ℝ`-bilinearity of
   `Polynomial.typeIPairing` on polynomials and expansion of polynomials of degree < `m` in any
   Type II chain along a monotone norm-`k` path.
2. **Nearest-neighbor recurrences (`Polynomial.nnCoeffA`, `Polynomial.nnCoeffB`,
   `Polynomial.nearest_neighbor_recurrence_typeII`,
   `Polynomial.nearest_neighbor_recurrence_typeI`)**:
   the `r`-component nearest-neighbor recurrence relations for `P_n` and `A_n`, nonvanishing of
   off-diagonal recurrence coefficients `a_{n, j}` under local normality, the Type I top-coefficient
   biorthogonal identity `(A_n i).coeff (n i - 1) * ∫ P_{n - e_i} x^{n_i - 1} = 1`, and the
   `r = 2` subtraction identities `P_{n+1,m} - P_{n,m+1}` and `A_{n-1,m} - A_{n,m-1}`.

## Main declarations

* `Polynomial.typeIPairing_add_eval`, `Polynomial.typeIPairing_sub_eval`,
  `Polynomial.typeIPairing_C_mul_eval`, `Polynomial.typeIPairing_sum_eval`,
  `Polynomial.typeIPairing_X_mul_eval`, `Polynomial.typeIPairing_right_add_eval`,
  `Polynomial.typeIPairing_right_sub_eval`, `Polynomial.typeIPairing_right_C_mul_eval`,
  `Polynomial.typeIPairing_right_sum_eval`.
* `Polynomial.exists_sum_typeIIMOP_eq_of_mem_degreeLT`.
* `Polynomial.nnCoeffA`, `Polynomial.nnCoeffA_def`, `Polynomial.nnCoeffA_ne_zero`,
  `Polynomial.nnCoeffB`, `Polynomial.nnCoeffB_def`.
* `Polynomial.integral_typeIIMOP_mul_pow_ne_zero`, `Polynomial.typeIMOP_coeff_mul_integral`,
  `Polynomial.nearest_neighbor_recurrence_typeII`, `Polynomial.nearest_neighbor_recurrence_typeI`,
  `Polynomial.typeIFunction_nearest_neighbor_recurrence`,
  `Polynomial.typeIIMOP_sub_step_two`, `Polynomial.typeIMOP_sub_step_two`,
  `Polynomial.typeIFunction_sub_step_two`.
-/

public section
noncomputable section

open Finset MeasureTheory

namespace Polynomial

/-! ### Bilinearity helpers for `typeIPairing` and basis expansion -/

private lemma integrable_eval_mul_pow_of_moments {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (P : ℝ[X]) (k : ℕ) : Integrable (fun x : ℝ ↦ P.eval x * x ^ k) μ := by
  simpa only [eval_X_pow] using integrable_mul_eval_of_hasFiniteMoments hμ P (X ^ k)

private lemma integrable_eval_mul_eval_of_moments {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (P Q : ℝ[X]) : Integrable (fun x : ℝ ↦ P.eval x * Q.eval x) μ := by
  simpa only [mul_comm] using integrable_mul_eval_of_hasFiniteMoments hμ Q P

/-- Left additivity of `typeIPairing` on polynomial vectors under finite moments. -/
lemma typeIPairing_add_eval {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) (A B : Fin r → ℝ[X]) (q : ℝ[X]) :
    typeIPairing μ (fun j ↦ A j + B j) q.eval =
      typeIPairing μ A q.eval + typeIPairing μ B q.eval := by
  simp only [typeIPairing_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun x : ℝ ↦ q.eval x * (A j + B j).eval x) =
      fun x : ℝ ↦ q.eval x * (A j).eval x + q.eval x * (B j).eval x := by
    ext x; simp [mul_add]
  rw [hfun, integral_add (integrable_eval_mul_eval_of_moments (hμ j) q (A j))
    (integrable_eval_mul_eval_of_moments (hμ j) q (B j))]

/-- Left subtraction on polynomial vectors for `typeIPairing` under finite moments. -/
lemma typeIPairing_sub_eval {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) (A B : Fin r → ℝ[X]) (q : ℝ[X]) :
    typeIPairing μ (fun j ↦ A j - B j) q.eval =
      typeIPairing μ A q.eval - typeIPairing μ B q.eval := by
  simp only [typeIPairing_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun x : ℝ ↦ q.eval x * (A j - B j).eval x) =
      fun x : ℝ ↦ q.eval x * (A j).eval x - q.eval x * (B j).eval x := by
    ext x; simp [mul_sub]
  rw [hfun, integral_sub (integrable_eval_mul_eval_of_moments (hμ j) q (A j))
    (integrable_eval_mul_eval_of_moments (hμ j) q (B j))]

/-- Left constant-polynomial scalar homogeneity of `typeIPairing`. -/
lemma typeIPairing_C_mul_eval {r : ℕ} {μ : Fin r → Measure ℝ} (c : ℝ)
    (A : Fin r → ℝ[X]) (q : ℝ[X]) :
    typeIPairing μ (fun j ↦ C c * A j) q.eval = c * typeIPairing μ A q.eval := by
  simp only [typeIPairing_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun x : ℝ ↦ q.eval x * (C c * A j).eval x) =
      fun x : ℝ ↦ c * (q.eval x * (A j).eval x) := by
    ext x; simp; ring
  rw [hfun, integral_const_mul]

/-- Left finite-sum linearity of `typeIPairing` on polynomial vectors under finite moments. -/
lemma typeIPairing_sum_eval {r : ℕ} {ι : Type*} {s : Finset ι}
    {μ : Fin r → Measure ℝ} (hμ : ∀ j, HasFiniteMoments (μ j))
    (A : ι → Fin r → ℝ[X]) (q : ℝ[X]) :
    typeIPairing μ (fun j ↦ ∑ i ∈ s, A i j) q.eval =
      ∑ i ∈ s, typeIPairing μ (A i) q.eval := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [typeIPairing_def]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [typeIPairing_add_eval hμ (A i) (fun j ↦ ∑ x ∈ s, A x j) q, ih]

/-- Adjointness of multiplication by `X` under `typeIPairing`. -/
lemma typeIPairing_X_mul_eval {r : ℕ} {μ : Fin r → Measure ℝ}
    (A : Fin r → ℝ[X]) (q : ℝ[X]) :
    typeIPairing μ (fun j ↦ X * A j) q.eval = typeIPairing μ A (X * q).eval := by
  simp only [typeIPairing_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; ext x; simp; ring

/-- Right additivity of `typeIPairing` on test polynomials under finite moments. -/
lemma typeIPairing_right_add_eval {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) (A : Fin r → ℝ[X]) (p q : ℝ[X]) :
    typeIPairing μ A (p + q).eval = typeIPairing μ A p.eval + typeIPairing μ A q.eval := by
  simp only [typeIPairing_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun x : ℝ ↦ (p + q).eval x * (A j).eval x) =
      fun x : ℝ ↦ p.eval x * (A j).eval x + q.eval x * (A j).eval x := by
    ext x; simp [add_mul]
  rw [hfun, integral_add (integrable_eval_mul_eval_of_moments (hμ j) p (A j))
    (integrable_eval_mul_eval_of_moments (hμ j) q (A j))]

/-- Right subtraction on test polynomials for `typeIPairing` under finite moments. -/
lemma typeIPairing_right_sub_eval {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) (A : Fin r → ℝ[X]) (p q : ℝ[X]) :
    typeIPairing μ A (p - q).eval = typeIPairing μ A p.eval - typeIPairing μ A q.eval := by
  simp only [typeIPairing_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun x : ℝ ↦ (p - q).eval x * (A j).eval x) =
      fun x : ℝ ↦ p.eval x * (A j).eval x - q.eval x * (A j).eval x := by
    ext x; simp [sub_mul]
  rw [hfun, integral_sub (integrable_eval_mul_eval_of_moments (hμ j) p (A j))
    (integrable_eval_mul_eval_of_moments (hμ j) q (A j))]

/-- Right constant-polynomial scalar homogeneity of `typeIPairing`. -/
lemma typeIPairing_right_C_mul_eval {r : ℕ} {μ : Fin r → Measure ℝ} (c : ℝ)
    (A : Fin r → ℝ[X]) (q : ℝ[X]) :
    typeIPairing μ A (C c * q).eval = c * typeIPairing μ A q.eval := by
  simp only [typeIPairing_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun x : ℝ ↦ (C c * q).eval x * (A j).eval x) =
      fun x : ℝ ↦ c * (q.eval x * (A j).eval x) := by
    ext x; simp; ring
  rw [hfun, integral_const_mul]

/-- Right finite-sum linearity of `typeIPairing` on test polynomials under finite moments. -/
lemma typeIPairing_right_sum_eval {r : ℕ} {ι : Type*} {s : Finset ι}
    {μ : Fin r → Measure ℝ} (hμ : ∀ j, HasFiniteMoments (μ j))
    (A : Fin r → ℝ[X]) (f : ι → ℝ[X]) :
    typeIPairing μ A (∑ i ∈ s, f i).eval = ∑ i ∈ s, typeIPairing μ A (f i).eval := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [typeIPairing_def]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [typeIPairing_right_add_eval hμ A (f i) (∑ x ∈ s, f x), ih]

private lemma exists_coeffs_eq_sum_of_mem_degreeLT (P : ℕ → ℝ[X])
    (hPm : ∀ k, (P k).Monic) (hPd : ∀ k, (P k).natDegree = k) :
    ∀ (m : ℕ) {f : ℝ[X]}, f ∈ Polynomial.degreeLT ℝ m →
      ∃ α : ℕ → ℝ, f = ∑ k ∈ Finset.range m, C (α k) * P k := by
  intro m
  induction m with
  | zero =>
      intro f hf
      rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf
      have hf0 : f = 0 := by
        by_contra hne
        rw [Polynomial.degree_eq_natDegree hne] at hf
        exact absurd hf (not_lt.mpr (by exact_mod_cast Nat.zero_le _))
      exact ⟨fun _ ↦ 0, by simp [hf0]⟩
  | succ m ih =>
      intro f hf
      let c := f.coeff m
      let g := f - C c * P m
      have hPm_deg : (C c * P m).degree ≤ (m : WithBot ℕ) :=
        (Polynomial.degree_mul_le _ _).trans (by
          have h1 : (C c).degree ≤ 0 := Polynomial.degree_C_le
          have h2 : (P m).degree ≤ (m : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree (hPm m).ne_zero, hPd m]
          simpa using add_le_add h1 h2)
      have hf_lt : f.degree < ((m + 1 : ℕ) : WithBot ℕ) := Polynomial.mem_degreeLT.mp hf
      have hg_lt : g ∈ Polynomial.degreeLT ℝ m := by
        rw [Polynomial.mem_degreeLT]
        by_cases hg0 : g = 0
        · simp [hg0]
        · have hg_le : g.degree ≤ (m : WithBot ℕ) :=
            (Polynomial.degree_sub_le _ _).trans (max_le (Order.le_of_lt_succ hf_lt) hPm_deg)
          have hPm_top : (P m).coeff m = 1 := by
            simpa [hPd m] using (hPm m).coeff_natDegree
          have hg_top : g.coeff m = 0 := by
            simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hPm_top, mul_one, c]
            exact sub_self _
          have hle : g.natDegree ≤ m := by
            rwa [Polynomial.degree_eq_natDegree hg0, Nat.cast_le] at hg_le
          have hne : g.natDegree ≠ m := fun heq ↦ by
            have hlc := Polynomial.leadingCoeff_ne_zero.mpr hg0
            rw [Polynomial.leadingCoeff, heq, hg_top] at hlc
            exact hlc rfl
          rw [Polynomial.degree_eq_natDegree hg0, Nat.cast_lt]
          exact lt_of_le_of_ne hle hne
      obtain ⟨α, hα⟩ := ih hg_lt
      refine ⟨fun k ↦ if k = m then c else α k, ?_⟩
      rw [Finset.sum_range_succ]
      dsimp only
      rw [ite_eq_left rfl]
      have hsum : ∑ k ∈ Finset.range m, C (if k = m then c else α k) * P k =
          ∑ k ∈ Finset.range m, C (α k) * P k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [(Finset.mem_range.mp hk).ne]
      rw [hsum, ← hα]
      simp [g, c]

/-- Any polynomial of degree strictly less than `m` expands as a linear combination of Type II
polynomials `typeIIMOP μ (path k)` for `k < m` along any chain `path : ℕ → Fin r → ℕ` with
`|path k| = k`. -/
theorem exists_sum_typeIIMOP_eq_of_mem_degreeLT {r : ℕ} (μ : Fin r → Measure ℝ)
    (path : ℕ → Fin r → ℕ) (hnorm : ∀ k, multiIndexNorm (path k) = k) {m : ℕ} {f : ℝ[X]}
    (hf : f ∈ Polynomial.degreeLT ℝ m) :
    ∃ α : ℕ → ℝ, f = ∑ k ∈ Finset.range m, C (α k) * typeIIMOP μ (path k) :=
  exists_coeffs_eq_sum_of_mem_degreeLT (fun k ↦ typeIIMOP μ (path k))
    (fun k ↦ monic_typeIIMOP μ _) (fun k ↦ by rw [natDegree_typeIIMOP, hnorm k]) m hf

/-! ### Nearest-neighbor recurrence coefficients and identities -/

section NearestNeighbor

private lemma sub_single_add_single {r : ℕ} {n : Fin r → ℕ} {j : Fin r} (hnj : 1 ≤ n j) :
    (n - Pi.single j 1) + Pi.single j 1 = n := by
  ext i
  by_cases hi : i = j
  · subst hi; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
  · simp [hi]

private lemma multiIndexNorm_sub_single {r : ℕ} {n : Fin r → ℕ} {j : Fin r} (hnj : 1 ≤ n j) :
    multiIndexNorm (n - Pi.single j 1) + 1 = multiIndexNorm n := by
  conv_rhs => rw [← sub_single_add_single hnj, multiIndexNorm_add, multiIndexNorm_single]

private lemma eq_zero_of_multiIndexNorm_eq_zero {r : ℕ} {m : Fin r → ℕ}
    (hm : multiIndexNorm m = 0) : m = 0 := by
  ext j
  have hle : m j ≤ multiIndexNorm m := by
    rw [multiIndexNorm_def]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  simp only [Pi.zero_apply]
  exact Nat.eq_zero_of_le_zero (hm ▸ hle)

private lemma C_mul_mem_degreeLT {m : ℕ} (c : ℝ) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLT ℝ m) : C c * p ∈ Polynomial.degreeLT ℝ m := by
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ c hp

/-- At a normal multi-index `n` whose step `n + e_j` is also normal, the `n_j`-th moment of
`P_n` under `μ j` is nonzero: `∫ P_n(x) x^{n_j} dμ_j ≠ 0`. -/
theorem integral_typeIIMOP_mul_pow_ne_zero {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ}
    {j : Fin r} (hn : IsNormalMultiIndex μ n) (hnj : IsNormalMultiIndex μ (n + Pi.single j 1)) :
    ∫ x : ℝ, (typeIIMOP μ n).eval x * x ^ n j ∂(μ j) ≠ 0 := by
  intro hzero
  have hμ := (isNormalMultiIndex_iff.mp hn).1
  have hP_orth := isTypeIIMOP_typeIIMOP hn
  have hP_nxt : IsTypeIIMOP μ (n + Pi.single j 1) (typeIIMOP μ n) := by
    rw [isTypeIIMOP_iff_of_hasFiniteMoments hμ]
    refine ⟨Polynomial.mem_degreeLE.mpr ?_, fun i k hk ↦ ?_⟩
    · rw [Polynomial.degree_eq_natDegree (ne_zero_typeIIMOP μ n), natDegree_typeIIMOP,
        multiIndexNorm_add, multiIndexNorm_single, Nat.cast_le]
      omega
    · by_cases hij : i = j
      · subst hij
        simp only [Pi.add_apply, Pi.single_eq_same] at hk
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact hP_orth.integral_mul_pow hlt
        · exact hzero
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at hk
        exact hP_orth.integral_mul_pow hk
  have hP_lt : typeIIMOP μ n ∈ Polynomial.degreeLT ℝ (multiIndexNorm (n + Pi.single j 1)) := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree (ne_zero_typeIIMOP μ n),
      natDegree_typeIIMOP, multiIndexNorm_add, multiIndexNorm_single, Nat.cast_lt]
    omega
  have h13 := (isNormalMultiIndex_tfae hμ (n + Pi.single j 1)).out 1 3
  exact ne_zero_typeIIMOP μ n (h13.mp (isNormalMultiIndex_iff.mp hnj).2 (typeIIMOP μ n)
    hP_nxt hP_lt)

/-- For `1 ≤ n i` with both `n - e_i` and `n` normal, the leading `(n i - 1)`-th coefficient of
the `i`-th Type I polynomial `(typeIMOP μ n) i` satisfies
`(A_n i).coeff (n i - 1) * ∫ P_{n - e_i}(x) x^{n i - 1} dμ_i = 1`. -/
theorem typeIMOP_coeff_mul_integral {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {i : Fin r}
    (hni : 1 ≤ n i) (hmi : IsNormalMultiIndex μ (n - Pi.single i 1))
    (hn : IsNormalMultiIndex μ n) :
    (typeIMOP μ n i).coeff (n i - 1) *
        ∫ x : ℝ, (typeIIMOP μ (n - Pi.single i 1)).eval x * x ^ (n i - 1) ∂(μ i) = 1 := by
  let m := n - Pi.single i 1
  have hμ := (isNormalMultiIndex_iff.mp hn).1
  have hm_norm : multiIndexNorm m + 1 = multiIndexNorm n := multiIndexNorm_sub_single hni
  have hpair := typeIPairing_typeIMOP_typeIIMOP_of_add_one_eq hn hm_norm
  rw [typeIPairing_def] at hpair
  have hzero_other : ∀ j : Fin r, j ≠ i →
      ∫ x : ℝ, (typeIIMOP μ m).eval x * (typeIMOP μ n j).eval x ∂(μ j) = 0 := by
    intro j hji
    have hdeg : typeIMOP μ n j ∈ Polynomial.degreeLT ℝ (m j) := by
      have hm_eq : m j = n j := by simp [m, hji]
      rw [hm_eq]
      exact typeIMOP_mem_degreeLT μ n j
    exact ((isTypeIIMOP_typeIIMOP hmi).integral_eval_mul_eq_zero_of_mem_degreeLT hdeg).2
  let rem : ℝ[X] := typeIMOP μ n i - C ((typeIMOP μ n i).coeff (n i - 1)) * X ^ (n i - 1)
  have hrem_mem : rem ∈ Polynomial.degreeLT ℝ (m i) := by
    have hmi_eq : m i = n i - 1 := by simp [m]
    rw [hmi_eq, Polynomial.mem_degreeLT]
    have hdeg_lt := Polynomial.mem_degreeLT.mp (typeIMOP_mem_degreeLT μ n i)
    have hcoeff_top : rem.coeff (n i - 1) = 0 := by simp [rem]
    by_cases hrem0 : rem = 0
    · simp [hrem0]
    · have hlt_ni : rem.degree < (n i : WithBot ℕ) :=
        (Polynomial.degree_sub_le _ _).trans_lt (max_lt hdeg_lt
          ((Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr (by omega))))
      have hnat_lt_ni : rem.natDegree < n i := by
        rwa [Polynomial.degree_eq_natDegree hrem0, Nat.cast_lt] at hlt_ni
      have hnat_ne : rem.natDegree ≠ n i - 1 := fun h ↦ by
        have hc := Polynomial.leadingCoeff_ne_zero.mpr hrem0
        rw [Polynomial.leadingCoeff, h, hcoeff_top] at hc
        exact hc rfl
      rw [Polynomial.degree_eq_natDegree hrem0, Nat.cast_lt]
      exact Nat.lt_of_le_of_ne (Nat.le_pred_of_lt hnat_lt_ni) hnat_ne
  have hrem_zero :=
    ((isTypeIIMOP_typeIIMOP hmi).integral_eval_mul_eq_zero_of_mem_degreeLT hrem_mem).2
  have hint_top : Integrable (fun x : ℝ ↦ (typeIMOP μ n i).coeff (n i - 1) *
      ((typeIIMOP μ m).eval x * x ^ (n i - 1))) (μ i) :=
    (integrable_eval_mul_pow_of_moments (hμ i) (typeIIMOP μ m) (n i - 1)).const_mul _
  have hint_rem : Integrable (fun x : ℝ ↦ (typeIIMOP μ m).eval x * rem.eval x) (μ i) :=
    ((isTypeIIMOP_typeIIMOP hmi).integral_eval_mul_eq_zero_of_mem_degreeLT hrem_mem).1
  have hi_eq : ∫ x : ℝ, (typeIIMOP μ m).eval x * (typeIMOP μ n i).eval x ∂(μ i) =
      (typeIMOP μ n i).coeff (n i - 1) *
        ∫ x : ℝ, (typeIIMOP μ m).eval x * x ^ (n i - 1) ∂(μ i) := by
    have hfun : (fun x : ℝ ↦ (typeIIMOP μ m).eval x * (typeIMOP μ n i).eval x) =
        fun x : ℝ ↦ (typeIMOP μ n i).coeff (n i - 1) *
          ((typeIIMOP μ m).eval x * x ^ (n i - 1)) +
          (typeIIMOP μ m).eval x * rem.eval x := by
      ext x; simp [rem]; ring
    rw [hfun, integral_add hint_top hint_rem, hrem_zero, add_zero, integral_const_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    Finset.sum_eq_zero (fun j hj ↦ hzero_other j (Finset.mem_erase.mp hj).1), add_zero, hi_eq]
    at hpair
  exact hpair

/-- Off-diagonal nearest-neighbor recurrence coefficient `a_{n, j}` defined by the moment ratio
`(∫ P_n(x) x^{n_j} dμ_j) / (∫ P_{n-e_j}(x) x^{n_j - 1} dμ_j)` when `1 ≤ n_j`, and `0` when
`n_j = 0`. -/
def nnCoeffA {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) (j : Fin r) : ℝ :=
  if 1 ≤ n j then
    (∫ x : ℝ, (typeIIMOP μ n).eval x * x ^ n j ∂(μ j)) /
      (∫ x : ℝ, (typeIIMOP μ (n - Pi.single j 1)).eval x * x ^ (n j - 1) ∂(μ j))
  else 0

/-- Definitional unfolding of `Polynomial.nnCoeffA`. -/
lemma nnCoeffA_def {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) (j : Fin r) :
    nnCoeffA μ n j =
      if 1 ≤ n j then
        (∫ x : ℝ, (typeIIMOP μ n).eval x * x ^ n j ∂(μ j)) /
          (∫ x : ℝ, (typeIIMOP μ (n - Pi.single j 1)).eval x * x ^ (n j - 1) ∂(μ j))
      else 0 := by
  rfl

@[simp, grind =]
lemma nnCoeffA_of_eq_zero {r : ℕ} (μ : Fin r → Measure ℝ) {n : Fin r → ℕ} {j : Fin r}
    (hnj : n j = 0) : nnCoeffA μ n j = 0 := by
  simp [nnCoeffA_def, hnj]

/-- Under local normality at `n - e_j`, `n`, and `n + e_j` (`1 ≤ n j`), `nnCoeffA μ n j ≠ 0`. -/
theorem nnCoeffA_ne_zero {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {j : Fin r}
    (hnj : 1 ≤ n j) (hmi : IsNormalMultiIndex μ (n - Pi.single j 1))
    (hn : IsNormalMultiIndex μ n) (hn_add : IsNormalMultiIndex μ (n + Pi.single j 1)) :
    nnCoeffA μ n j ≠ 0 := by
  rw [nnCoeffA_def, ite_eq_left hnj]
  have hnum : ∫ x : ℝ, (typeIIMOP μ n).eval x * x ^ n j ∂(μ j) ≠ 0 :=
    integral_typeIIMOP_mul_pow_ne_zero hn hn_add
  have hden : ∫ x : ℝ, (typeIIMOP μ (n - Pi.single j 1)).eval x * x ^ (n j - 1) ∂(μ j) ≠ 0 := by
    have hm_j : (n - Pi.single j 1 : Fin r → ℕ) j = n j - 1 := by simp
    rw [← hm_j]
    exact integral_typeIIMOP_mul_pow_ne_zero hmi (by rw [sub_single_add_single hnj]; exact hn)
  exact div_ne_zero hnum hden

/-- Diagonal nearest-neighbor recurrence coefficient `b_{n, k}`, equal to the coefficient of
`X ^ |n|` in `X * P_n - P_{n + e_k}`. -/
def nnCoeffB {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) (k : Fin r) : ℝ :=
  (X * typeIIMOP μ n - typeIIMOP μ (n + Pi.single k 1)).coeff (multiIndexNorm n)

/-- Definitional unfolding of `Polynomial.nnCoeffB`. -/
lemma nnCoeffB_def {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) (k : Fin r) :
    nnCoeffB μ n k =
      (X * typeIIMOP μ n - typeIIMOP μ (n + Pi.single k 1)).coeff (multiIndexNorm n) := by
  rfl

private lemma nnCoeffA_mul_integral {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {j : Fin r}
    (hnj : 1 ≤ n j) (hmi : IsNormalMultiIndex μ (n - Pi.single j 1))
    (hn : IsNormalMultiIndex μ n) :
    nnCoeffA μ n j *
        ∫ x : ℝ, (typeIIMOP μ (n - Pi.single j 1)).eval x * x ^ (n j - 1) ∂(μ j) =
      ∫ x : ℝ, (typeIIMOP μ n).eval x * x ^ n j ∂(μ j) := by
  have hden : ∫ x : ℝ, (typeIIMOP μ (n - Pi.single j 1)).eval x * x ^ (n j - 1) ∂(μ j) ≠ 0 := by
    have hm_j : (n - Pi.single j 1 : Fin r → ℕ) j = n j - 1 := by simp
    rw [← hm_j]
    exact integral_typeIIMOP_mul_pow_ne_zero hmi (by rw [sub_single_add_single hnj]; exact hn)
  rw [nnCoeffA_def, ite_eq_left hnj, div_mul_cancel₀ _ hden]

private lemma X_mul_typeIIMOP_sub_sub_mem_degreeLT {r : ℕ} (μ : Fin r → Measure ℝ)
    (n : Fin r → ℕ) (k : Fin r) :
    X * typeIIMOP μ n - typeIIMOP μ (n + Pi.single k 1) -
        C (nnCoeffB μ n k) * typeIIMOP μ n ∈
      Polynomial.degreeLT ℝ (multiIndexNorm n) := by
  have hP0_deg : (typeIIMOP μ n).natDegree = multiIndexNorm n := natDegree_typeIIMOP μ n
  have hP1_deg : (typeIIMOP μ (n + Pi.single k 1)).natDegree = multiIndexNorm n + 1 := by
    rw [natDegree_typeIIMOP, multiIndexNorm_add, multiIndexNorm_single]
  have hXP0_monic : (X * typeIIMOP μ n).Monic := Polynomial.monic_X.mul (monic_typeIIMOP μ n)
  have hP1_monic : (typeIIMOP μ (n + Pi.single k 1)).Monic := monic_typeIIMOP μ _
  let D := X * typeIIMOP μ n - typeIIMOP μ (n + Pi.single k 1)
  have hD_deg_le : D.degree ≤ (multiIndexNorm n : WithBot ℕ) := by
    by_cases hD0 : D = 0
    · simp [hD0]
    · have hXP0_deg : (X * typeIIMOP μ n).degree = ((multiIndexNorm n + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hXP0_monic.ne_zero,
          Polynomial.natDegree_X_mul (ne_zero_typeIIMOP μ n), hP0_deg]
      have hP1_d : (typeIIMOP μ (n + Pi.single k 1)).degree =
          ((multiIndexNorm n + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hP1_monic.ne_zero, hP1_deg]
      have hD_lt : D.degree < ((multiIndexNorm n + 1 : ℕ) : WithBot ℕ) := by
        rw [← hXP0_deg]
        exact Polynomial.degree_sub_lt_left (hXP0_deg.trans hP1_d.symm) hXP0_monic.ne_zero
          (by rw [hXP0_monic.leadingCoeff, hP1_monic.leadingCoeff])
      rw [Polynomial.degree_eq_natDegree hD0, Nat.cast_lt] at hD_lt
      rw [Polynomial.degree_eq_natDegree hD0, Nat.cast_le]
      omega
  let R := D - C (nnCoeffB μ n k) * typeIIMOP μ n
  rw [Polynomial.mem_degreeLT]
  by_cases hR0 : R = 0
  · change R.degree < _
    rw [hR0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · have hP0_le : (typeIIMOP μ n).degree ≤ (multiIndexNorm n : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree (ne_zero_typeIIMOP μ n), hP0_deg]
    have hc : (C (nnCoeffB μ n k) * typeIIMOP μ n).degree ≤ (multiIndexNorm n : WithBot ℕ) :=
      (Polynomial.degree_mul_le _ _).trans
        ((add_le_add Polynomial.degree_C_le hP0_le).trans_eq (zero_add _))
    have hR_le : R.degree ≤ (multiIndexNorm n : WithBot ℕ) :=
      (Polynomial.degree_sub_le _ _).trans (max_le hD_deg_le hc)
    have hcoeff_top : R.coeff (multiIndexNorm n) = 0 := by
      have hp0_top : (typeIIMOP μ n).coeff (multiIndexNorm n) = 1 := by
        simpa [hP0_deg] using (monic_typeIIMOP μ n).coeff_natDegree
      simp only [R, D, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hp0_top, mul_one,
        nnCoeffB_def]
      exact sub_self _
    have hle : R.natDegree ≤ multiIndexNorm n := by
      rwa [Polynomial.degree_eq_natDegree hR0, Nat.cast_le] at hR_le
    have hne : R.natDegree ≠ multiIndexNorm n := fun heq ↦ by
      have hc0 := Polynomial.leadingCoeff_ne_zero.mpr hR0
      rw [Polynomial.leadingCoeff, heq, hcoeff_top] at hc0
      exact hc0 rfl
    rw [Polynomial.degree_eq_natDegree hR0, Nat.cast_lt]
    exact lt_of_le_of_ne hle hne

/-- **Type II nearest-neighbor recurrence relation**: for any `k : Fin r`, under normality at `n`,
`n + e_k`, and every `n - e_j` (`1 ≤ n j`),
`X * P_n = P_{n + e_k} + b_{n,k} * P_n + ∑ j, a_{n,j} * P_{n - e_j}`. -/
theorem nearest_neighbor_recurrence_typeII {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ}
    (k : Fin r) (hn : IsNormalMultiIndex μ n)
    (hnk : IsNormalMultiIndex μ (n + Pi.single k 1))
    (hmi : ∀ j : Fin r, 1 ≤ n j → IsNormalMultiIndex μ (n - Pi.single j 1)) :
    X * typeIIMOP μ n =
      typeIIMOP μ (n + Pi.single k 1) + C (nnCoeffB μ n k) * typeIIMOP μ n +
        ∑ j : Fin r, C (nnCoeffA μ n j) * typeIIMOP μ (n - Pi.single j 1) := by
  have hμ := (isNormalMultiIndex_iff.mp hn).1
  let R : ℝ[X] :=
    X * typeIIMOP μ n - typeIIMOP μ (n + Pi.single k 1) - C (nnCoeffB μ n k) * typeIIMOP μ n -
      ∑ j : Fin r, C (nnCoeffA μ n j) * typeIIMOP μ (n - Pi.single j 1)
  have hR_lt : R ∈ Polynomial.degreeLT ℝ (multiIndexNorm n) := by
    refine Submodule.sub_mem _ (X_mul_typeIIMOP_sub_sub_mem_degreeLT μ n k) ?_
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hnj : 1 ≤ n j
    · refine C_mul_mem_degreeLT _ ?_
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree (ne_zero_typeIIMOP μ _),
        natDegree_typeIIMOP, Nat.cast_lt]
      have := multiIndexNorm_sub_single hnj
      omega
    · simp [nnCoeffA_of_eq_zero μ (by omega : n j = 0)]
  have hR_orth : IsTypeIIMOP μ n R := by
    rw [isTypeIIMOP_iff_of_hasFiniteMoments hμ]
    refine ⟨Polynomial.mem_degreeLE.mpr (Polynomial.mem_degreeLT.mp hR_lt).le, fun i t ht ↦ ?_⟩
    let fX : ℝ → ℝ := fun x ↦ (typeIIMOP μ n).eval x * x ^ (t + 1)
    let f1 : ℝ → ℝ := fun x ↦ (typeIIMOP μ (n + Pi.single k 1)).eval x * x ^ t
    let f0 : ℝ → ℝ := fun x ↦ nnCoeffB μ n k * ((typeIIMOP μ n).eval x * x ^ t)
    let fj : Fin r → ℝ → ℝ := fun j x ↦
      (C (nnCoeffA μ n j) * typeIIMOP μ (n - Pi.single j 1)).eval x * x ^ t
    have hintX : Integrable fX (μ i) := integrable_eval_mul_pow_of_moments (hμ i) _ _
    have hint1 : Integrable f1 (μ i) := integrable_eval_mul_pow_of_moments (hμ i) _ _
    have hint0 : Integrable f0 (μ i) := (integrable_eval_mul_pow_of_moments (hμ i) _ _).const_mul _
    have hint_j (j : Fin r) : Integrable (fj j) (μ i) :=
      integrable_eval_mul_pow_of_moments (hμ i) _ _
    have hint_sum : Integrable (fun x : ℝ ↦ ∑ j : Fin r, fj j x) (μ i) :=
      integrable_finsetSum _ fun j _ ↦ hint_j j
    have hfun : (fun x : ℝ ↦ R.eval x * x ^ t) =
        fun x : ℝ ↦ (fX x - f1 x - f0 x) - ∑ j : Fin r, fj j x := by
      ext x
      simp only [R, fX, f1, f0, fj, eval_sub, eval_mul, eval_X, eval_C, eval_finsetSum, pow_succ,
        sub_mul, Finset.sum_mul]
      ring
    have hsplit : ∫ x : ℝ, (fX x - f1 x - f0 x) - ∑ j : Fin r, fj j x ∂(μ i) =
        (∫ x : ℝ, fX x ∂(μ i) - ∫ x : ℝ, f1 x ∂(μ i) - ∫ x : ℝ, f0 x ∂(μ i)) -
          ∑ j : Fin r, ∫ x : ℝ, fj j x ∂(μ i) := by
      have h12 : ∫ x : ℝ, fX x - f1 x ∂(μ i) =
          ∫ x : ℝ, fX x ∂(μ i) - ∫ x : ℝ, f1 x ∂(μ i) := integral_sub hintX hint1
      have h123 : ∫ x : ℝ, fX x - f1 x - f0 x ∂(μ i) =
          ∫ x : ℝ, fX x - f1 x ∂(μ i) - ∫ x : ℝ, f0 x ∂(μ i) :=
        integral_sub (hintX.sub hint1) hint0
      have h1234 : ∫ x : ℝ, (fX x - f1 x - f0 x) - ∑ j : Fin r, fj j x ∂(μ i) =
          ∫ x : ℝ, fX x - f1 x - f0 x ∂(μ i) - ∫ x : ℝ, ∑ j : Fin r, fj j x ∂(μ i) :=
        integral_sub ((hintX.sub hint1).sub hint0) hint_sum
      rw [h1234, h123, h12, integral_finsetSum _ fun j _ ↦ hint_j j]
    rw [hfun, hsplit]
    have h1 : ∫ x : ℝ, f1 x ∂(μ i) = 0 :=
      (isTypeIIMOP_typeIIMOP hnk).integral_mul_pow (by
        by_cases hki : i = k
        · subst hki; simp; omega
        · simp [hki, ht])
    have h0 : ∫ x : ℝ, f0 x ∂(μ i) = 0 := by
      dsimp only [f0]
      rw [integral_const_mul, (isTypeIIMOP_typeIIMOP hn).integral_mul_pow ht, mul_zero]
    have hterm_j (j : Fin r) :
        ∫ x : ℝ, fj j x ∂(μ i) =
          nnCoeffA μ n j * ∫ x : ℝ, (typeIIMOP μ (n - Pi.single j 1)).eval x * x ^ t ∂(μ i) := by
      have hfj : fj j = fun x : ℝ ↦
          nnCoeffA μ n j * ((typeIIMOP μ (n - Pi.single j 1)).eval x * x ^ t) := by
        ext x; simp [fj]; ring
      rw [hfj, integral_const_mul]
    simp_rw [hterm_j]
    have hni : 1 ≤ n i := by omega
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt ht) with hlt | hlast
    · have hX : ∫ x : ℝ, fX x ∂(μ i) = 0 :=
        (isTypeIIMOP_typeIIMOP hn).integral_mul_pow (by omega)
      have hsum0 : ∑ j : Fin r, nnCoeffA μ n j *
          ∫ x : ℝ, (typeIIMOP μ (n - Pi.single j 1)).eval x * x ^ t ∂(μ i) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hnj : 1 ≤ n j
        · have hm_lt : t < (n - Pi.single j 1 : Fin r → ℕ) i := by
            by_cases hji : j = i
            · subst hji; simp; omega
            · simp [hji]; omega
          rw [(isTypeIIMOP_typeIIMOP (hmi j hnj)).integral_mul_pow hm_lt, mul_zero]
        · rw [nnCoeffA_of_eq_zero μ (by omega : n j = 0), zero_mul]
      rw [hX, h1, h0, hsum0]; ring
    · have ht_eq : t = n i - 1 := by omega
      have hsum_single : ∑ j : Fin r, nnCoeffA μ n j *
          ∫ x : ℝ, (typeIIMOP μ (n - Pi.single j 1)).eval x * x ^ t ∂(μ i) =
          nnCoeffA μ n i *
            ∫ x : ℝ, (typeIIMOP μ (n - Pi.single i 1)).eval x * x ^ (n i - 1) ∂(μ i) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          Finset.sum_eq_zero fun j hj ↦ ?_, add_zero, ht_eq]
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        by_cases hnj : 1 ≤ n j
        · have hm_lt : t < (n - Pi.single j 1 : Fin r → ℕ) i := by simp [hji]; omega
          rw [(isTypeIIMOP_typeIIMOP (hmi j hnj)).integral_mul_pow hm_lt, mul_zero]
        · rw [nnCoeffA_of_eq_zero μ (by omega : n j = 0), zero_mul]
      rw [hsum_single, nnCoeffA_mul_integral hni (hmi i hni) hn]
      have hX_eq : ∫ x : ℝ, fX x ∂(μ i) = ∫ x : ℝ, (typeIIMOP μ n).eval x * x ^ n i ∂(μ i) := by
        dsimp only [fX]; rw [ht_eq, Nat.sub_add_cancel hni]
      rw [hX_eq, h1, h0]
      ring
  have h13 := (isNormalMultiIndex_tfae hμ n).out 1 3
  have hR0 : R = 0 := h13.mp (isNormalMultiIndex_iff.mp hn).2 R hR_orth hR_lt
  exact sub_eq_zero.mp (by rw [← hR0]; simp only [R]; ring)

/-- **Type I nearest-neighbor recurrence relation**: for `1 ≤ n k`, under normality at `n`,
`n - e_k`, all `n + e_j`, and all `n - e_j` (`1 ≤ n j`),
`X * A_n = A_{n - e_k} + b_{n - e_k, k} * A_n + ∑ j, a_{n, j} * A_{n + e_j}` componentwise. -/
theorem nearest_neighbor_recurrence_typeI {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ}
    {k : Fin r} (hnk : 1 ≤ n k) (hn : IsNormalMultiIndex μ n)
    (hmk : IsNormalMultiIndex μ (n - Pi.single k 1))
    (hnj : ∀ j : Fin r, IsNormalMultiIndex μ (n + Pi.single j 1))
    (hmi : ∀ j : Fin r, 1 ≤ n j → IsNormalMultiIndex μ (n - Pi.single j 1)) :
    (fun i : Fin r ↦ X * typeIMOP μ n i) =
      fun i : Fin r ↦ typeIMOP μ (n - Pi.single k 1) i +
        C (nnCoeffB μ (n - Pi.single k 1) k) * typeIMOP μ n i +
        ∑ j : Fin r, C (nnCoeffA μ n j) * typeIMOP μ (n + Pi.single j 1) i := by
  let m := n - Pi.single k 1
  have hμ := (isNormalMultiIndex_iff.mp hn).1
  have hm_norm : multiIndexNorm m + 1 = multiIndexNorm n := multiIndexNorm_sub_single hnk
  have hn_pos : 1 ≤ multiIndexNorm n := by omega
  let E : Fin r → ℝ[X] := fun i ↦
    X * typeIMOP μ n i - typeIMOP μ m i - C (nnCoeffB μ m k) * typeIMOP μ n i -
      ∑ j : Fin r, C (nnCoeffA μ n j) * typeIMOP μ (n + Pi.single j 1) i
  have hE_deg : ∀ i : Fin r, E i ∈ Polynomial.degreeLT ℝ (n i) := by
    intro i
    have hAm_mem : typeIMOP μ m i ∈ Polynomial.degreeLT ℝ (n i) :=
      Polynomial.degreeLT_mono (by simp [m]) (typeIMOP_mem_degreeLT μ m i)
    have hAn_mem : C (nnCoeffB μ m k) * typeIMOP μ n i ∈ Polynomial.degreeLT ℝ (n i) :=
      C_mul_mem_degreeLT _ (typeIMOP_mem_degreeLT μ n i)
    have hsum_ne : ∑ j ∈ Finset.univ.erase i,
        C (nnCoeffA μ n j) * typeIMOP μ (n + Pi.single j 1) i ∈ Polynomial.degreeLT ℝ (n i) := by
      refine Submodule.sum_mem _ fun j hj ↦ C_mul_mem_degreeLT _ ?_
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact Polynomial.degreeLT_mono (by simp [hji]) (typeIMOP_mem_degreeLT μ (n + Pi.single j 1) i)
    have hpair_mem : X * typeIMOP μ n i -
        C (nnCoeffA μ n i) * typeIMOP μ (n + Pi.single i 1) i ∈ Polynomial.degreeLT ℝ (n i) := by
      by_cases hni : 1 ≤ n i
      · let A0 := typeIMOP μ n i
        let A1 := typeIMOP μ (n + Pi.single i 1) i
        have hA0_lt := Polynomial.mem_degreeLT.mp (typeIMOP_mem_degreeLT μ n i)
        have hA1_lt : A1.degree < ((n i + 1 : ℕ) : WithBot ℕ) := by
          have hmem := Polynomial.mem_degreeLT.mp (typeIMOP_mem_degreeLT μ (n + Pi.single i 1) i)
          have hni1 : (n + Pi.single i 1 : Fin r → ℕ) i = n i + 1 := by simp
          rwa [hni1] at hmem
        have hXA0_le : (X * A0).degree ≤ (n i : WithBot ℕ) := by
          by_cases hA0 : A0 = 0
          · simp [hA0]
          · have hnat : A0.natDegree < n i := by
              rwa [Polynomial.degree_eq_natDegree hA0, Nat.cast_lt] at hA0_lt
            refine (Polynomial.degree_mul_le _ _).trans ?_
            rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hA0]
            exact_mod_cast (by omega : 1 + A0.natDegree ≤ n i)
        have hA1_le : (C (nnCoeffA μ n i) * A1).degree ≤ (n i : WithBot ℕ) :=
          (Polynomial.degree_mul_le _ _).trans (by
            have h1 : (C (nnCoeffA μ n i)).degree ≤ 0 := Polynomial.degree_C_le
            have h2 : A1.degree ≤ (n i : WithBot ℕ) := Order.le_of_lt_succ hA1_lt
            simpa using add_le_add h1 h2)
        have hn_sub : n + Pi.single i 1 - Pi.single i 1 = n := by ext j; simp
        have hc1 := typeIMOP_coeff_mul_integral hni (hmi i hni) hn
        have hc2 := typeIMOP_coeff_mul_integral (n := n + Pi.single i 1) (i := i) (by simp)
          (by rw [hn_sub]; exact hn) (hnj i)
        simp only [hn_sub, Pi.add_apply, Pi.single_eq_same, Nat.add_sub_cancel] at hc2
        have hI0_ne : ∫ x : ℝ, (typeIIMOP μ (n - Pi.single i 1)).eval x * x ^ (n i - 1) ∂(μ i) ≠
            0 := by
          have hm_j : (n - Pi.single i 1 : Fin r → ℕ) i = n i - 1 := by simp
          rw [← hm_j]
          exact integral_typeIIMOP_mul_pow_ne_zero (hmi i hni)
            (by rw [sub_single_add_single hni]; exact hn)
        have htop_eq : A0.coeff (n i - 1) = nnCoeffA μ n i * A1.coeff (n i) := by
          rw [nnCoeffA_def, ite_eq_left hni, div_mul_eq_mul_div, eq_div_iff hI0_ne]
          calc
            A0.coeff (n i - 1) *
                ∫ x : ℝ, (typeIIMOP μ (n - Pi.single i 1)).eval x * x ^ (n i - 1) ∂(μ i)
                = 1 := hc1
            _ = (∫ x : ℝ, (typeIIMOP μ n).eval x * x ^ n i ∂(μ i)) * A1.coeff (n i) := by
              rw [mul_comm]; exact hc2.symm
        let D := X * A0 - C (nnCoeffA μ n i) * A1
        have hD_le : D.degree ≤ (n i : WithBot ℕ) :=
          (Polynomial.degree_sub_le _ _).trans (max_le hXA0_le hA1_le)
        have hD_coeff : D.coeff (n i) = 0 := by
          have hexp : n i = (n i - 1) + 1 := (Nat.sub_add_cancel hni).symm
          have hXA_coeff : (X * A0).coeff (n i) = A0.coeff (n i - 1) := by
            conv_lhs => rw [hexp, mul_comm X A0, Polynomial.coeff_mul_X]
          simp only [D, Polynomial.coeff_sub, hXA_coeff, Polynomial.coeff_C_mul, htop_eq]
          exact sub_self _
        rw [Polynomial.mem_degreeLT]
        by_cases hD0 : D = 0
        · rw [show X * A0 - C (nnCoeffA μ n i) * A1 = D from rfl, hD0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · have hle : D.natDegree ≤ n i := by
            rwa [Polynomial.degree_eq_natDegree hD0, Nat.cast_le] at hD_le
          have hne : D.natDegree ≠ n i := fun h ↦ by
            have hc := Polynomial.leadingCoeff_ne_zero.mpr hD0
            rw [Polynomial.leadingCoeff, h, hD_coeff] at hc
            exact hc rfl
          rw [Polynomial.degree_eq_natDegree hD0, Nat.cast_lt]
          exact lt_of_le_of_ne hle hne
      · have hni0 : n i = 0 := by omega
        have hA0 : typeIMOP μ n i = 0 := by
          have hlt := Polynomial.mem_degreeLT.mp (typeIMOP_mem_degreeLT μ n i)
          rw [hni0, Nat.cast_zero] at hlt
          by_contra hne
          rw [Polynomial.degree_eq_natDegree hne] at hlt
          exact absurd hlt (not_lt.mpr (by exact_mod_cast Nat.zero_le _))
        simp [hA0, nnCoeffA_of_eq_zero μ hni0]
    have hE_rew : E i =
        (X * typeIMOP μ n i - C (nnCoeffA μ n i) * typeIMOP μ (n + Pi.single i 1) i) -
        typeIMOP μ m i - C (nnCoeffB μ m k) * typeIMOP μ n i -
        ∑ j ∈ Finset.univ.erase i, C (nnCoeffA μ n j) * typeIMOP μ (n + Pi.single j 1) i := by
      simp only [E]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; ring
    rw [hE_rew]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ hpair_mem hAm_mem) hAn_mem)
      hsum_ne
  have hE_pair (q : ℝ[X]) :
      typeIPairing μ E q.eval =
        typeIPairing μ (typeIMOP μ n) (X * q).eval -
          typeIPairing μ (typeIMOP μ m) q.eval -
          nnCoeffB μ m k * typeIPairing μ (typeIMOP μ n) q.eval -
          ∑ j : Fin r, nnCoeffA μ n j * typeIPairing μ (typeIMOP μ (n + Pi.single j 1)) q.eval := by
    simp only [E]
    rw [typeIPairing_sub_eval hμ _ _ q, typeIPairing_sub_eval hμ _ _ q,
      typeIPairing_sub_eval hμ _ _ q, typeIPairing_X_mul_eval, typeIPairing_C_mul_eval,
      typeIPairing_sum_eval hμ]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦
      typeIPairing_C_mul_eval (nnCoeffA μ n j) (typeIMOP μ (n + Pi.single j 1)) q
  have hE_typeI : IsTypeIMOP μ n E := by
    rw [isTypeIMOP_iff_of_hasFiniteMoments hμ]
    refine ⟨hE_deg, fun t ht ↦ ?_⟩
    have hrew : ∑ j : Fin r, ∫ x : ℝ, (E j).eval x * x ^ t ∂(μ j) =
        typeIPairing μ E (X ^ t : ℝ[X]).eval := by
      rw [typeIPairing_def]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ext x; simp; ring
    rw [hrew, hE_pair (X ^ t)]
    have hn_t : typeIPairing μ (typeIMOP μ n) (X ^ t : ℝ[X]).eval = 0 :=
      (isTypeIMOP_typeIMOP hn hn_pos).typeIPairing_eval_eq_zero_of_mem_degreeLT (by
        rw [Polynomial.mem_degreeLT]
        exact (Polynomial.degree_X_pow_le t).trans_lt (Nat.cast_lt.mpr (by omega)))
    have hj_t (j : Fin r) : typeIPairing μ (typeIMOP μ (n + Pi.single j 1)) (X ^ t : ℝ[X]).eval =
        0 :=
      (isTypeIMOP_typeIMOP (hnj j) (by simp)).typeIPairing_eval_eq_zero_of_mem_degreeLT (by
        rw [Polynomial.mem_degreeLT, multiIndexNorm_add, multiIndexNorm_single]
        exact (Polynomial.degree_X_pow_le t).trans_lt (Nat.cast_lt.mpr (by omega)))
    have hdiff : typeIPairing μ (typeIMOP μ n) (X * X ^ t).eval -
        typeIPairing μ (typeIMOP μ m) (X ^ t : ℝ[X]).eval = 0 := by
      have hmn : multiIndexNorm (n - Pi.single k 1) + 1 = multiIndexNorm n := hm_norm
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt ht) with hlt | hlast
      · have h1 : typeIPairing μ (typeIMOP μ n) (X * X ^ t).eval = 0 :=
          (isTypeIMOP_typeIMOP hn hn_pos).typeIPairing_eval_eq_zero_of_mem_degreeLT (by
            rw [Polynomial.mem_degreeLT, ← pow_succ']
            exact (Polynomial.degree_X_pow_le _).trans_lt (Nat.cast_lt.mpr (by omega)))
        have h2 : typeIPairing μ (typeIMOP μ m) (X ^ t : ℝ[X]).eval = 0 := by
          rcases Nat.eq_zero_or_pos (multiIndexNorm m) with hm0 | hmpos
          · have hm_eq0 : m = 0 := eq_zero_of_multiIndexNorm_eq_zero hm0
            simp [hm_eq0]
          · exact (isTypeIMOP_typeIMOP hmk hmpos).typeIPairing_eval_eq_zero_of_mem_degreeLT (by
              rw [Polynomial.mem_degreeLT]
              exact (Polynomial.degree_X_pow_le t).trans_lt (Nat.cast_lt.mpr (by omega)))
        rw [h1, h2, sub_zero]
      · have hm_pos : 1 ≤ multiIndexNorm m := by omega
        have h1 : typeIPairing μ (typeIMOP μ n) (X * X ^ t).eval = 1 := by
          rw [← pow_succ']
          exact
            (isNormalizedTypeIMOP_typeIMOP hn hn_pos).typeIPairing_eval_eq_one_of_monic_natDegree
            (Polynomial.monic_X_pow (t + 1)) (by simp; omega)
        have h2 : typeIPairing μ (typeIMOP μ m) (X ^ t : ℝ[X]).eval = 1 :=
          (isNormalizedTypeIMOP_typeIMOP hmk hm_pos).typeIPairing_eval_eq_one_of_monic_natDegree
            (Polynomial.monic_X_pow t) (by simp; omega)
        rw [h1, h2, sub_self]
    simp_rw [hj_t, mul_zero, Finset.sum_const_zero, sub_zero, hn_t, mul_zero, sub_zero]
    exact hdiff
  have hE_top : typeIPairing μ E (fun x : ℝ ↦ x ^ (multiIndexNorm n - 1)) = 0 := by
    let Pm := typeIIMOP μ m
    let rem_sub := (Polynomial.monicEquivDegreeLT (multiIndexNorm m))
      ⟨Pm, monic_typeIIMOP μ m, natDegree_typeIIMOP μ m⟩
    have hPm_eq : X ^ multiIndexNorm m = Pm - rem_sub.1 := by
      have hinv := (Polynomial.monicEquivDegreeLT (multiIndexNorm m)).left_inv
        ⟨Pm, monic_typeIIMOP μ m, natDegree_typeIIMOP μ m⟩
      exact eq_sub_of_add_eq (congrArg Subtype.val hinv)
    have hexp : multiIndexNorm n - 1 = multiIndexNorm m := by omega
    have hrem_mem : rem_sub.1 ∈ Polynomial.degreeLT ℝ (multiIndexNorm n - 1) := by
      simpa only [hexp] using rem_sub.2
    have hrew : typeIPairing μ E (fun x : ℝ ↦ x ^ (multiIndexNorm n - 1)) =
        typeIPairing μ E (Pm - rem_sub.1).eval := by
      rw [← hPm_eq, ← hexp]; simp only [eval_X_pow]
    rw [hrew, typeIPairing_right_sub_eval hμ E Pm rem_sub.1,
      hE_typeI.typeIPairing_eval_eq_zero_of_mem_degreeLT hrem_mem, sub_zero, hE_pair Pm]
    have h1 : typeIPairing μ (typeIMOP μ n) (X * Pm).eval -
        nnCoeffB μ m k * typeIPairing μ (typeIMOP μ n) Pm.eval = 0 := by
      let D := X * Pm - typeIIMOP μ (m + Pi.single k 1) - C (nnCoeffB μ m k) * Pm
      have hm_add : m + Pi.single k 1 = n := sub_single_add_single hnk
      have hD_mem : D ∈ Polynomial.degreeLT ℝ (multiIndexNorm n - 1) := by
        simpa only [D, Pm, hexp] using X_mul_typeIIMOP_sub_sub_mem_degreeLT μ m k
      have hXPm_eq : X * Pm = typeIIMOP μ n + C (nnCoeffB μ m k) * Pm + D := by
        simp only [D, hm_add]; ring
      have hAn_Pn : typeIPairing μ (typeIMOP μ n) (typeIIMOP μ n).eval = 0 :=
        typeIPairing_typeIMOP_typeIIMOP_of_le hn (fun _ ↦ le_rfl)
      have hAn_D : typeIPairing μ (typeIMOP μ n) D.eval = 0 :=
        (isTypeIMOP_typeIMOP hn hn_pos).typeIPairing_eval_eq_zero_of_mem_degreeLT hD_mem
      rw [hXPm_eq, typeIPairing_right_add_eval hμ, typeIPairing_right_add_eval hμ,
        typeIPairing_right_C_mul_eval, hAn_Pn, hAn_D, zero_add, add_zero, sub_self]
    have hm_Pm : typeIPairing μ (typeIMOP μ m) Pm.eval = 0 := by
      rcases Nat.eq_zero_or_pos (multiIndexNorm m) with hm0 | hmpos
      · have hm_eq0 : m = 0 := eq_zero_of_multiIndexNorm_eq_zero hm0
        simp [hm_eq0]
      · exact typeIPairing_typeIMOP_typeIIMOP_of_le hmk (fun _ ↦ le_rfl)
    have hj_Pm (j : Fin r) :
        typeIPairing μ (typeIMOP μ (n + Pi.single j 1)) Pm.eval = 0 :=
      typeIPairing_typeIMOP_typeIIMOP_of_add_one_lt (hnj j) (by
        rw [multiIndexNorm_add, multiIndexNorm_single]; omega)
    simp_rw [hj_Pm, mul_zero, Finset.sum_const_zero, sub_zero, hm_Pm, sub_zero]
    exact h1
  have h13 := (isNormalMultiIndex_tfae_of_one_le hμ hn_pos).out 1 3
  have hE0 := h13.mp (isNormalMultiIndex_iff.mp hn).2 E hE_typeI hE_top
  funext i
  have hi : E i = 0 := congrFun hE0 i
  dsimp only [E] at hi
  linear_combination hi

/-- **Type I function nearest-neighbor recurrence**: for `Q_n = ∑ i, A_{n, i} w_i`, under the
hypotheses of `Polynomial.nearest_neighbor_recurrence_typeI`,
`x * Q_n(x) = Q_{n - e_k}(x) + b_{n - e_k, k} * Q_n(x) + ∑ j, a_{n, j} * Q_{n + e_j}(x)`. -/
theorem typeIFunction_nearest_neighbor_recurrence {r : ℕ} {μ : Fin r → Measure ℝ}
    (w : Fin r → ℝ → ℝ) {n : Fin r → ℕ} {k : Fin r} (hnk : 1 ≤ n k)
    (hn : IsNormalMultiIndex μ n) (hmk : IsNormalMultiIndex μ (n - Pi.single k 1))
    (hnj : ∀ j : Fin r, IsNormalMultiIndex μ (n + Pi.single j 1))
    (hmi : ∀ j : Fin r, 1 ≤ n j → IsNormalMultiIndex μ (n - Pi.single j 1)) (x : ℝ) :
    x * typeIFunction w (typeIMOP μ n) x =
      typeIFunction w (typeIMOP μ (n - Pi.single k 1)) x +
        nnCoeffB μ (n - Pi.single k 1) k * typeIFunction w (typeIMOP μ n) x +
        ∑ j : Fin r, nnCoeffA μ n j * typeIFunction w (typeIMOP μ (n + Pi.single j 1)) x := by
  have hvec := congrFun (nearest_neighbor_recurrence_typeI hnk hn hmk hnj hmi)
  simp only [typeIFunction_def, Finset.mul_sum]
  calc
    ∑ j : Fin r, x * ((typeIMOP μ n j).eval x * w j x)
        = ∑ i : Fin r, (X * typeIMOP μ n i).eval x * w i x :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [eval_mul, eval_X]; ring
    _ = ∑ i : Fin r, (typeIMOP μ (n - Pi.single k 1) i +
            C (nnCoeffB μ (n - Pi.single k 1) k) * typeIMOP μ n i +
            ∑ j : Fin r, C (nnCoeffA μ n j) * typeIMOP μ (n + Pi.single j 1) i).eval x *
          w i x := Finset.sum_congr rfl fun i _ ↦ by rw [hvec i]
    _ = _ := by
          simp only [eval_add, eval_mul, eval_C, eval_finsetSum, add_mul, Finset.sum_add_distrib,
            Finset.sum_mul]
          congr 1
          · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Two-measure Type II nearest-neighbor subtraction identity:
`P_{n+1, m} - P_{n, m+1} = (b_{(n,m), 1} - b_{(n,m), 0}) * P_{n, m}`. -/
theorem typeIIMOP_sub_step_two {μ : Fin 2 → Measure ℝ} (n m : ℕ)
    (hnm : IsNormalMultiIndex μ ![n, m])
    (hnm0 : IsNormalMultiIndex μ ![n + 1, m])
    (hnm1 : IsNormalMultiIndex μ ![n, m + 1]) :
    typeIIMOP μ ![n + 1, m] - typeIIMOP μ ![n, m + 1] =
      C (nnCoeffB μ ![n, m] 1 - nnCoeffB μ ![n, m] 0) * typeIIMOP μ ![n, m] := by
  have hμ := (isNormalMultiIndex_iff.mp hnm).1
  have hs0 : ![n, m] + Pi.single 0 1 = ![n + 1, m] := by ext j; fin_cases j <;> simp
  have hs1 : ![n, m] + Pi.single 1 1 = ![n, m + 1] := by ext j; fin_cases j <;> simp
  let R : ℝ[X] := typeIIMOP μ ![n + 1, m] - typeIIMOP μ ![n, m + 1] -
    C (nnCoeffB μ ![n, m] 1 - nnCoeffB μ ![n, m] 0) * typeIIMOP μ ![n, m]
  have hnorm : multiIndexNorm ![n, m] = n + m := by simp
  have hR_lt : R ∈ Polynomial.degreeLT ℝ (n + m) := by
    let P0 := typeIIMOP μ ![n, m]
    let D := typeIIMOP μ ![n + 1, m] - typeIIMOP μ ![n, m + 1]
    have hP0_d : P0.degree = ((n + m : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree (ne_zero_typeIIMOP μ _), natDegree_typeIIMOP, hnorm]
    have h1_m := monic_typeIIMOP μ ![n + 1, m]
    have h2_m := monic_typeIIMOP μ ![n, m + 1]
    have h1_d : (typeIIMOP μ ![n + 1, m]).degree = ((n + m + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree h1_m.ne_zero, natDegree_typeIIMOP, multiIndexNorm_fin_two,
        show ![n + 1, m] 0 + ![n + 1, m] 1 = n + m + 1 by simp; ring]
    have h2_d : (typeIIMOP μ ![n, m + 1]).degree = ((n + m + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree h2_m.ne_zero, natDegree_typeIIMOP, multiIndexNorm_fin_two,
        show ![n, m + 1] 0 + ![n, m + 1] 1 = n + m + 1 by simp; ring]
    have hD_le : D.degree ≤ ((n + m : ℕ) : WithBot ℕ) := by
      by_cases hD0 : D = 0
      · simp [hD0]
      · have hD_lt : D.degree < ((n + m + 1 : ℕ) : WithBot ℕ) := by
          rw [← h1_d]
          exact Polynomial.degree_sub_lt_left (h1_d.trans h2_d.symm) h1_m.ne_zero
            (by rw [h1_m.leadingCoeff, h2_m.leadingCoeff])
        rw [Polynomial.degree_eq_natDegree hD0, Nat.cast_lt] at hD_lt
        rw [Polynomial.degree_eq_natDegree hD0, Nat.cast_le]
        omega
    have hC_le : (C (nnCoeffB μ ![n, m] 1 - nnCoeffB μ ![n, m] 0) * P0).degree ≤
        ((n + m : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_mul_le _ _).trans
        ((add_le_add Polynomial.degree_C_le hP0_d.le).trans_eq (zero_add _))
    have hR_le : R.degree ≤ ((n + m : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_sub_le _ _).trans (max_le hD_le hC_le)
    have hp0_top : P0.coeff (n + m) = 1 := by
      simpa [natDegree_typeIIMOP, hnorm] using (monic_typeIIMOP μ ![n, m]).coeff_natDegree
    have hR_coeff : R.coeff (n + m) = 0 := by
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rw [hp0_top, mul_one, nnCoeffB_def, nnCoeffB_def, hs0, hs1, hnorm,
        Polynomial.coeff_sub, Polynomial.coeff_sub]
      ring
    rw [Polynomial.mem_degreeLT]
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hle : R.natDegree ≤ n + m := by
        rwa [Polynomial.degree_eq_natDegree hR0, Nat.cast_le] at hR_le
      have hne : R.natDegree ≠ n + m := fun heq ↦ by
        have hc := Polynomial.leadingCoeff_ne_zero.mpr hR0
        rw [Polynomial.leadingCoeff, heq, hR_coeff] at hc
        exact hc rfl
      rw [Polynomial.degree_eq_natDegree hR0, Nat.cast_lt]
      exact lt_of_le_of_ne hle hne
  have hR_orth : IsTypeIIMOP μ ![n, m] R := by
    rw [isTypeIIMOP_iff_of_hasFiniteMoments hμ]
    refine ⟨Polynomial.mem_degreeLE.mpr (by
      rw [hnorm]; exact (Polynomial.mem_degreeLT.mp hR_lt).le), fun j k hk ↦ ?_⟩
    have h0 := (isTypeIIMOP_typeIIMOP hnm0).integral_mul_pow
      (Nat.lt_of_lt_of_le hk (by rw [← hs0, Pi.add_apply]; exact Nat.le_add_right _ _))
    have h1 := (isTypeIIMOP_typeIIMOP hnm1).integral_mul_pow
      (Nat.lt_of_lt_of_le hk (by rw [← hs1, Pi.add_apply]; exact Nat.le_add_right _ _))
    have h2 := (isTypeIIMOP_typeIIMOP hnm).integral_mul_pow hk
    have hi0 := integrable_eval_mul_pow_of_moments (hμ j) (typeIIMOP μ ![n + 1, m]) k
    have hi1 := integrable_eval_mul_pow_of_moments (hμ j) (typeIIMOP μ ![n, m + 1]) k
    have hi2 := (integrable_eval_mul_pow_of_moments (hμ j) (typeIIMOP μ ![n, m]) k).const_mul
      (nnCoeffB μ ![n, m] 1 - nnCoeffB μ ![n, m] 0)
    have hfun : (fun x : ℝ ↦ R.eval x * x ^ k) = fun x : ℝ ↦
        (typeIIMOP μ ![n + 1, m]).eval x * x ^ k - (typeIIMOP μ ![n, m + 1]).eval x * x ^ k -
          (nnCoeffB μ ![n, m] 1 - nnCoeffB μ ![n, m] 0) *
            ((typeIIMOP μ ![n, m]).eval x * x ^ k) := by
      ext x; simp only [R, eval_sub, eval_mul, eval_C]; ring
    have h12 : ∫ x : ℝ, (typeIIMOP μ ![n + 1, m]).eval x * x ^ k -
        (typeIIMOP μ ![n, m + 1]).eval x * x ^ k ∂(μ j) =
        ∫ x : ℝ, (typeIIMOP μ ![n + 1, m]).eval x * x ^ k ∂(μ j) -
        ∫ x : ℝ, (typeIIMOP μ ![n, m + 1]).eval x * x ^ k ∂(μ j) := integral_sub hi0 hi1
    have h123 : ∫ x : ℝ, ((typeIIMOP μ ![n + 1, m]).eval x * x ^ k -
        (typeIIMOP μ ![n, m + 1]).eval x * x ^ k) -
        (nnCoeffB μ ![n, m] 1 - nnCoeffB μ ![n, m] 0) *
          ((typeIIMOP μ ![n, m]).eval x * x ^ k) ∂(μ j) =
        ∫ x : ℝ, (typeIIMOP μ ![n + 1, m]).eval x * x ^ k -
          (typeIIMOP μ ![n, m + 1]).eval x * x ^ k ∂(μ j) -
        ∫ x : ℝ, (nnCoeffB μ ![n, m] 1 - nnCoeffB μ ![n, m] 0) *
          ((typeIIMOP μ ![n, m]).eval x * x ^ k) ∂(μ j) :=
      integral_sub (hi0.sub hi1) hi2
    rw [hfun, h123, h12, integral_const_mul, h0, h1, h2]
    ring
  have h13 := (isNormalMultiIndex_tfae hμ ![n, m]).out 1 3
  have hR_lt' : R ∈ Polynomial.degreeLT ℝ (multiIndexNorm ![n, m]) := by rwa [hnorm]
  exact sub_eq_zero.mp (h13.mp (isNormalMultiIndex_iff.mp hnm).2 R hR_orth hR_lt')

/-- Two-measure Type I nearest-neighbor subtraction identity (`1 ≤ n`, `1 ≤ m`):
`A_{n-1, m} - A_{n, m-1} = (b_{(n, m-1), 1} - b_{(n-1, m), 0}) * A_{n, m}` componentwise. -/
theorem typeIMOP_sub_step_two {μ : Fin 2 → Measure ℝ} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : IsNormalMultiIndex μ ![n, m])
    (hm0 : IsNormalMultiIndex μ ![n - 1, m])
    (hm1 : IsNormalMultiIndex μ ![n, m - 1])
    (hp0 : IsNormalMultiIndex μ ![n + 1, m])
    (hp1 : IsNormalMultiIndex μ ![n, m + 1]) :
    (fun i : Fin 2 ↦ typeIMOP μ ![n - 1, m] i - typeIMOP μ ![n, m - 1] i) =
      fun i : Fin 2 ↦
        C (nnCoeffB μ ![n, m - 1] 1 - nnCoeffB μ ![n - 1, m] 0) * typeIMOP μ ![n, m] i := by
  have hs0_sub : ![n, m] - Pi.single 0 1 = ![n - 1, m] := by ext j; fin_cases j <;> simp
  have hs1_sub : ![n, m] - Pi.single 1 1 = ![n, m - 1] := by ext j; fin_cases j <;> simp
  have hs0_add : ![n, m] + Pi.single 0 1 = ![n + 1, m] := by ext j; fin_cases j <;> simp
  have hs1_add : ![n, m] + Pi.single 1 1 = ![n, m + 1] := by ext j; fin_cases j <;> simp
  have hnj : ∀ j : Fin 2, IsNormalMultiIndex μ (![n, m] + Pi.single j 1) := by
    intro j; fin_cases j
    · simpa [hs0_add] using hp0
    · simpa [hs1_add] using hp1
  have hmi : ∀ j : Fin 2, 1 ≤ ![n, m] j → IsNormalMultiIndex μ (![n, m] - Pi.single j 1) := by
    intro j _; fin_cases j
    · simpa [hs0_sub] using hm0
    · simpa [hs1_sub] using hm1
  have h0 := nearest_neighbor_recurrence_typeI (k := 0) (by simpa using hn) hnm
    (by simpa [hs0_sub] using hm0) hnj hmi
  have h1 := nearest_neighbor_recurrence_typeI (k := 1) (by simpa using hm) hnm
    (by simpa [hs1_sub] using hm1) hnj hmi
  rw [hs0_sub] at h0
  rw [hs1_sub] at h1
  funext i
  have hi0 := congrFun h0 i
  have hi1 := congrFun h1 i
  rw [map_sub]
  linear_combination hi1 - hi0

/-- Two-measure Type I function subtraction identity (`1 ≤ n`, `1 ≤ m`):
`Q_{n-1, m}(x) - Q_{n, m-1}(x) = (b_{(n, m-1), 1} - b_{(n-1, m), 0}) * Q_{n, m}(x)`. -/
theorem typeIFunction_sub_step_two {μ : Fin 2 → Measure ℝ} (w : Fin 2 → ℝ → ℝ)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : IsNormalMultiIndex μ ![n, m])
    (hm0 : IsNormalMultiIndex μ ![n - 1, m])
    (hm1 : IsNormalMultiIndex μ ![n, m - 1])
    (hp0 : IsNormalMultiIndex μ ![n + 1, m])
    (hp1 : IsNormalMultiIndex μ ![n, m + 1]) (x : ℝ) :
    typeIFunction w (typeIMOP μ ![n - 1, m]) x - typeIFunction w (typeIMOP μ ![n, m - 1]) x =
      (nnCoeffB μ ![n, m - 1] 1 - nnCoeffB μ ![n - 1, m] 0) *
        typeIFunction w (typeIMOP μ ![n, m]) x := by
  have hvec := congrFun (typeIMOP_sub_step_two hn hm hnm hm0 hm1 hp0 hp1)
  simp only [typeIFunction_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := hvec i
  calc
    (typeIMOP μ ![n - 1, m] i).eval x * w i x - (typeIMOP μ ![n, m - 1] i).eval x * w i x
        = (typeIMOP μ ![n - 1, m] i - typeIMOP μ ![n, m - 1] i).eval x * w i x := by simp [sub_mul]
    _ = (C (nnCoeffB μ ![n, m - 1] 1 - nnCoeffB μ ![n - 1, m] 0) *
          typeIMOP μ ![n, m] i).eval x * w i x := by rw [hi]
    _ = (nnCoeffB μ ![n, m - 1] 1 - nnCoeffB μ ![n - 1, m] 0) *
          ((typeIMOP μ ![n, m] i).eval x * w i x) := by simp; ring

end NearestNeighbor

end Polynomial
