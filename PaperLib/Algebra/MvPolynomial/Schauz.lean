module

public import PaperLib.RingTheory.MvPolynomial.CombinatorialNullstellensatz

/-!
# Schauz's Coefficient Formula and Diagonal Combinatorial Nonvanishing

This module derives Uwe Schauz's uniform-exponent multivariate Lagrange coefficient formula
(2008, Theorem 3.3(i)) and its diagonal grid nonvanishing corollaries from the canonical
Karasev–Petrov and Alon Combinatorial Nullstellensatz in
`PaperLib.RingTheory.MvPolynomial.CombinatorialNullstellensatz`:

1. **Univariate `k`-node specializations (`MvPolynomial.prod_sub_erase_ne_zero`,
   `MvPolynomial.sum_pow_div_prod_sub_erase`)**: for any field `F`, any finite set `B : Finset F` of
   cardinality `k ≥ 1`, and every exponent `n ≤ k - 1`,
   `∑ b ∈ B, b ^ n / ∏ a ∈ B.erase b, (b - a) = if n = k - 1 then 1 else 0`, deduced directly from
   `Lagrange.prod_erase_sub_ne_zero` and `Lagrange.sum_pow_div_prod_sub_eq`.
2. **Schauz's coefficient formula (`MvPolynomial.coeff_eq_sum_piFinset_div`,
   `MvPolynomial.coeff_eq_sum_piFinset_const_div`)**: for a finite index type `V`, `k ≥ 1`, any
   polynomial `P : MvPolynomial V F` with `P.totalDegree ≤ Fintype.card V * (k - 1)`, and any
   family of `k`-element sets `B : V → Finset F` (or a uniform `k`-element set `B : Finset F`),
   the coefficient of `∏ v, X v ^ (k - 1)` in `P` equals the weighted evaluation sum
   `∑ c ∈ Fintype.piFinset B, eval c P / ∏ v, ∏ a ∈ (B v).erase (c v), (c v - a)`, obtained by
   specializing `MvPolynomial.coeff_eq_sum_eval_div_prod` to `d = fun _ ↦ k - 1`.
3. **Schauz / Alon–Tarsi diagonal nonvanishing criterion
   (`MvPolynomial.exists_eval_ne_zero_of_coeff_sum_single_ne_zero`,
   `MvPolynomial.exists_eval_ne_zero_of_coeff_ne_zero_const`)**: over any integral domain `R`, if
   `P.totalDegree ≤ Fintype.card V * (k - 1)` (`1 ≤ k`) and the coefficient of
   `∏ v, X v ^ (k - 1)` in `P` is nonzero, then `P` takes a nonzero value on every product of
   `k`-element subsets `B : V → Finset R`, specializing canonical
   `MvPolynomial.exists_eval_ne_zero_of_coeff_ne_zero`.
4. **Concrete witnesses (`MvPolynomial.schauz_coeff_formula_fin_two_rat_witness`,
   `MvPolynomial.schauz_coeff_formula_degree_sharpness_witness`)**: a positive witness on
   `X 0 * X 1 : MvPolynomial (Fin 2) ℚ` with `k = 2` and `B _ = {0, 1}`, and a sharpness witness
   on `X 0 ^ 2 : MvPolynomial (Fin 1) ℚ` showing that the formula fails (`0 ≠ 1`) when the
   total-degree bound `P.totalDegree ≤ Fintype.card V * (k - 1)` is violated.

## Main declarations

* `MvPolynomial.prod_sub_erase_ne_zero`, `MvPolynomial.sum_pow_div_prod_sub_erase`: nonvanishing of
  nodal difference products and univariate `k`-node Lagrange power-sum identity.
* `MvPolynomial.coeff_eq_sum_piFinset_div`, `MvPolynomial.coeff_eq_sum_piFinset_const_div`: Schauz's
  coefficient formula for general coordinate boxes and uniform boxes.
* `MvPolynomial.exists_eval_ne_zero_of_coeff_sum_single_ne_zero`,
  `MvPolynomial.exists_eval_ne_zero_of_coeff_ne_zero_const`: nonvanishing of `P` on `k`-element
  grids over any integral domain when the diagonal `(k - 1)`-monomial coefficient is nonzero.
* `MvPolynomial.schauz_coeff_formula_fin_two_rat_witness`,
  `MvPolynomial.schauz_coeff_formula_degree_sharpness_witness`: positive and degree-sharpness
  witnesses over `ℚ`.
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Univariate Lagrange coefficient identity -/

section Univariate

/-- For any finite subset `B` of an integral domain `R` and any `b : R`, the product of differences
`∏ a ∈ B.erase b, (b - a)` is nonzero (specializing `Lagrange.prod_erase_sub_ne_zero`). -/
theorem prod_sub_erase_ne_zero {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    (B : Finset R) (b : R) :
    ∏ a ∈ B.erase b, (b - a) ≠ 0 :=
  Lagrange.prod_erase_sub_ne_zero

/-- **Univariate Lagrange coefficient identity**: over a field `F`, for a `k`-element set
`B : Finset F` with `1 ≤ k` and an exponent `n ≤ k - 1`, the Lagrange-weighted sum of `n`-th
powers equals `1` if `n = k - 1` and `0` otherwise. -/
theorem sum_pow_div_prod_sub_erase {F : Type*} [Field F] [DecidableEq F]
    {B : Finset F} {k : ℕ} (hk : 1 ≤ k) (hB : B.card = k) {n : ℕ} (hn : n ≤ k - 1) :
    ∑ b ∈ B, b ^ n / ∏ a ∈ B.erase b, (b - a) = if n = k - 1 then 1 else 0 :=
  Lagrange.sum_pow_div_prod_sub_eq (d := k - 1) (by omega) hn

end Univariate

/-! ### 2. Schauz's coefficient formula and diagonal nonvanishing corollary -/

section Multivariate

private lemma sum_single_eq_equivFunOnFinite_symm {V : Type*} [Fintype V] (m : ℕ) :
    (∑ v : V, Finsupp.single v m) = Finsupp.equivFunOnFinite.symm (fun _ : V ↦ m) := by
  classical
  ext v
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single v (fun b _ hb ↦ Finsupp.single_eq_of_ne hb.symm)
    (fun hv ↦ absurd (Finset.mem_univ v) hv), Finsupp.single_eq_same]
  rfl

/-- **Schauz's coefficient formula** (Theorem 3.3(i), 2008): over a field `F`, for a finite variable
type `V`, `k ≥ 1`, a polynomial `P : MvPolynomial V F` of total degree at most
`Fintype.card V * (k - 1)`, and any family of `k`-element subsets `B : V → Finset F`, the
coefficient of `∏ v, X v ^ (k - 1)` in `P` equals the Lagrange-weighted sum of evaluations over
`Fintype.piFinset B`. Deduced directly from `MvPolynomial.coeff_eq_sum_eval_div_prod`. -/
theorem coeff_eq_sum_piFinset_div {F V : Type*} [Field F] [DecidableEq F]
    [Fintype V] [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) {P : MvPolynomial V F}
    (hdeg : P.totalDegree ≤ Fintype.card V * (k - 1)) {B : V → Finset F}
    (hB : ∀ v, (B v).card = k) :
    P.coeff (∑ v : V, Finsupp.single v (k - 1)) =
      ∑ c ∈ Fintype.piFinset B,
        MvPolynomial.eval c P / ∏ v : V, ∏ a ∈ (B v).erase (c v), (c v - a) := by
  have hdeg' : P.totalDegree ≤ ∑ _v : V, (k - 1) := by
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul] using hdeg
  have hB' : ∀ v : V, (B v).card = (k - 1) + 1 := fun v ↦ by rw [hB v]; omega
  rw [sum_single_eq_equivFunOnFinite_symm, coeff_eq_sum_eval_div_prod hdeg' hB']

/-- Uniform-grid specialization of Schauz's coefficient formula `coeff_eq_sum_piFinset_div` where
every coordinate ranges over the same `k`-element set `B : Finset F`. -/
theorem coeff_eq_sum_piFinset_const_div {F V : Type*} [Field F] [DecidableEq F]
    [Fintype V] [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) {P : MvPolynomial V F}
    (hdeg : P.totalDegree ≤ Fintype.card V * (k - 1)) {B : Finset F} (hB : B.card = k) :
    P.coeff (∑ v : V, Finsupp.single v (k - 1)) =
      ∑ c ∈ Fintype.piFinset (fun _ : V ↦ B),
        MvPolynomial.eval c P / ∏ v : V, ∏ a ∈ B.erase (c v), (c v - a) :=
  coeff_eq_sum_piFinset_div hk hdeg (fun _ ↦ hB)

/-- **Schauz / Alon–Tarsi diagonal nonvanishing criterion**: over any integral domain `R` and finite
index type `V`, if `P.totalDegree ≤ Fintype.card V * (k - 1)` (with `1 ≤ k`) and the coefficient of
`∏ v, X v ^ (k - 1)` in `P` is nonzero, then for every family of `k`-element sets
`B : V → Finset R` there exists `c : V → R` with `c v ∈ B v` for all `v` and
`MvPolynomial.eval c P ≠ 0`. Specializes canonical
`MvPolynomial.exists_eval_ne_zero_of_coeff_ne_zero` to the constant multi-index `fun _ ↦ k - 1`. -/
theorem exists_eval_ne_zero_of_coeff_sum_single_ne_zero {R V : Type*} [CommRing R] [IsDomain R]
    [Fintype V] {k : ℕ} (hk : 1 ≤ k) {P : MvPolynomial V R}
    (hdeg : P.totalDegree ≤ Fintype.card V * (k - 1))
    (hcoeff : P.coeff (∑ v : V, Finsupp.single v (k - 1)) ≠ 0)
    {B : V → Finset R} (hB : ∀ v, (B v).card = k) :
    ∃ c : V → R, (∀ v, c v ∈ B v) ∧ MvPolynomial.eval c P ≠ 0 := by
  classical
  have hdeg' : P.totalDegree ≤ ∑ _v : V, (k - 1) := by
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul] using hdeg
  have hcoeff' : P.coeff (Finsupp.equivFunOnFinite.symm (fun _ : V ↦ k - 1)) ≠ 0 := by
    rwa [← sum_single_eq_equivFunOnFinite_symm]
  exact exists_eval_ne_zero_of_coeff_ne_zero hdeg' hcoeff' fun v ↦ by rw [hB v]; omega

/-- Uniform-grid specialization of `exists_eval_ne_zero_of_coeff_sum_single_ne_zero`: when
`P.totalDegree ≤ Fintype.card V * (k - 1)` (`1 ≤ k`) and the coefficient of
`∏ v, X v ^ (k - 1)` in `P` is nonzero, `P` takes a nonzero value on `V → B` for any `k`-element
set `B : Finset R` in an integral domain `R`. -/
theorem exists_eval_ne_zero_of_coeff_ne_zero_const {R V : Type*} [CommRing R] [IsDomain R]
    [Fintype V] {k : ℕ} (hk : 1 ≤ k) {P : MvPolynomial V R}
    (hdeg : P.totalDegree ≤ Fintype.card V * (k - 1))
    (hcoeff : P.coeff (∑ v : V, Finsupp.single v (k - 1)) ≠ 0)
    {B : Finset R} (hB : B.card = k) :
    ∃ c : V → R, (∀ v, c v ∈ B) ∧ MvPolynomial.eval c P ≠ 0 :=
  exists_eval_ne_zero_of_coeff_sum_single_ne_zero hk hdeg hcoeff (fun _ ↦ hB)

end Multivariate

/-! ### 3. Concrete positive and degree-sharpness witnesses -/

section Witnesses

/-- Positive witness for Schauz's coefficient formula on `P = X 0 * X 1 : MvPolynomial (Fin 2) ℚ`
with `k = 2` and `B _ = {0, 1}`: both the diagonal `(k - 1)`-coefficient and the Lagrange evaluation
sum equal `1`, and `c = fun _ ↦ 1` witnesses nonvanishing on `B`. -/
theorem schauz_coeff_formula_fin_two_rat_witness :
    let P : MvPolynomial (Fin 2) ℚ := X 0 * X 1
    let B : Fin 2 → Finset ℚ := fun _ ↦ {0, 1}
    P.totalDegree ≤ Fintype.card (Fin 2) * (2 - 1) ∧
      (∀ v, (B v).card = 2) ∧
      P.coeff (∑ v : Fin 2, Finsupp.single v (2 - 1)) = 1 ∧
      (∑ c ∈ Fintype.piFinset B,
        MvPolynomial.eval c P / ∏ v : Fin 2, ∏ a ∈ (B v).erase (c v), (c v - a)) = 1 ∧
      ∃ c : Fin 2 → ℚ, (∀ v, c v ∈ B v) ∧ MvPolynomial.eval c P ≠ 0 := by
  intro P B
  have hB : ∀ v, (B v).card = 2 := fun _ ↦ by norm_num [B]
  have hdeg : P.totalDegree ≤ Fintype.card (Fin 2) * (2 - 1) := by
    have hle : P.totalDegree ≤ (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).totalDegree +
        (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).totalDegree :=
      totalDegree_mul _ _
    have h0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).totalDegree = 1 := totalDegree_X 0
    have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).totalDegree = 1 := totalDegree_X 1
    rw [h0, h1] at hle
    simpa using hle
  have hcoeff : P.coeff (∑ v : Fin 2, Finsupp.single v (2 - 1)) = 1 := by
    have hexp : (∑ v : Fin 2, Finsupp.single v (2 - 1)) =
        Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp
    dsimp [P]
    rw [hexp, X, X, monomial_mul_monomial, one_mul, coeff_monomial]
    simp
  have hsum :
      (∑ c ∈ Fintype.piFinset B,
        MvPolynomial.eval c P / ∏ v : Fin 2, ∏ a ∈ (B v).erase (c v), (c v - a)) = 1 := by
    rw [← coeff_eq_sum_piFinset_div (k := 2) (by decide) hdeg hB, hcoeff]
  refine ⟨hdeg, hB, hcoeff, hsum, fun _ ↦ 1, fun _ ↦ by simp [B], ?_⟩
  simp [P]

/-- Degree-sharpness witness for Schauz's coefficient formula on
`P = (X 0 : MvPolynomial (Fin 1) ℚ) ^ 2` with `k = 2` and `B 0 = {0, 1}`: the total-degree bound
`P.totalDegree ≤ Fintype.card (Fin 1) * (2 - 1)` fails (`2 > 1`), the coefficient of `X 0` is `0`,
and the Lagrange evaluation sum evaluates to `1 ≠ 0`. -/
theorem schauz_coeff_formula_degree_sharpness_witness :
    let P : MvPolynomial (Fin 1) ℚ := X 0 ^ 2
    let B : Fin 1 → Finset ℚ := fun _ ↦ {0, 1}
    ¬ P.totalDegree ≤ Fintype.card (Fin 1) * (2 - 1) ∧
      (∀ v, (B v).card = 2) ∧
      P.coeff (∑ v : Fin 1, Finsupp.single v (2 - 1)) = 0 ∧
      (∑ c ∈ Fintype.piFinset B,
        MvPolynomial.eval c P / ∏ v : Fin 1, ∏ a ∈ (B v).erase (c v), (c v - a)) = 1 ∧
      (∑ c ∈ Fintype.piFinset B,
        MvPolynomial.eval c P / ∏ v : Fin 1, ∏ a ∈ (B v).erase (c v), (c v - a)) ≠
          P.coeff (∑ v : Fin 1, Finsupp.single v (2 - 1)) := by
  intro P B
  have hB : ∀ v, (B v).card = 2 := fun _ ↦ by norm_num [B]
  have hP_eq : P = monomial (Finsupp.single (0 : Fin 1) 2) (1 : ℚ) := by
    simp [P, X_pow_eq_monomial]
  have hnotdeg : ¬ P.totalDegree ≤ Fintype.card (Fin 1) * (2 - 1) := by
    have hdeg2 : P.totalDegree = 2 := by
      rw [hP_eq, totalDegree_monomial _ one_ne_zero, Finsupp.sum_single_index (by rfl)]
    rw [hdeg2]
    norm_num
  have hcoeff : P.coeff (∑ v : Fin 1, Finsupp.single v (2 - 1)) = 0 := by
    have h1 : (∑ v : Fin 1, Finsupp.single v (2 - 1)) = Finsupp.single 0 (2 - 1) := by
      refine Finsupp.ext fun i ↦ ?_; fin_cases i; simp
    rw [h1, hP_eq, coeff_monomial]
    have hne : Finsupp.single (0 : Fin 1) 2 ≠ Finsupp.single (0 : Fin 1) (2 - 1) := by
      intro h
      have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h
      simp at this
    simp [hne]
  have hsum :
      (∑ c ∈ Fintype.piFinset B,
        MvPolynomial.eval c P / ∏ v : Fin 1, ∏ a ∈ (B v).erase (c v), (c v - a)) = 1 := by
    let e : ℚ ≃ (Fin 1 → ℚ) :=
      { toFun := fun q _ ↦ q
        invFun := fun f ↦ f 0
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
    have hmap : Fintype.piFinset B = Finset.map e.toEmbedding {0, 1} := by
      ext c
      simp only [Fintype.mem_piFinset, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert,
        Finset.mem_singleton, e]
      constructor
      · intro hc
        refine ⟨c 0, ?_, funext fun i ↦ by fin_cases i; rfl⟩
        simpa [B] using hc 0
      · rintro ⟨q, hq, rfl⟩ v
        simpa [B] using hq
    have herase : ({0, 1} : Finset ℚ).erase 1 = {0} := by
      ext q
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hq1, hq01⟩ ↦ hq01.resolve_right hq1,
        fun hq0 ↦ ⟨hq0 ▸ zero_ne_one, Or.inl hq0⟩⟩
    rw [hmap, Finset.sum_map]
    simp [P, B, e, herase]
  refine ⟨hnotdeg, hB, hcoeff, hsum, ?_⟩
  rw [hsum, hcoeff]
  exact one_ne_zero

end Witnesses

end MvPolynomial
