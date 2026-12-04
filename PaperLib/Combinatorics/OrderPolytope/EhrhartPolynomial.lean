module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.Combinatorics.OrderPolytope.OrderPolynomial
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Ehrhart Polynomials, Dual Invariance, and Reverse Natural Labelings for Order Polytopes

This module develops the polynomial Ehrhart theory of the order polytope $\mathcal{O}(P)$ of a
finite partially ordered set $P$ under standard Lean axioms, connecting the formal power series
and Eulerian $h^*$-polynomial theory of `PaperLib.Combinatorics.OrderPolytope.Ehrhart`,
`PaperLib.Combinatorics.OrderPolytope.OrderPolynomial`, and
`PaperLib.Combinatorics.LatticePolytope.Ehrhart` to polynomial invariants in $\mathbb{R}[X]$
(Stanley, *Discrete Comput. Geom.* 1 (1986), 9–23; Beck and Robins, *Computing the Continuous
Discretely*, 2nd ed., 2015; Athanasiadis, *J. Reine Angew. Math.* 583 (2005), 163–174):

1. **Canonical Ehrhart polynomial, order-polynomial bridge, degree, volume, and positivity**:
   constructs `Order.orderPolytopeEhrhartPoly P : ℝ[X]` in the Hilbert-polynomial binomial basis,
   proves unique interpolation on $\mathbb{N}$ and the shift identity
   $L_{\mathcal{O}(P)}(X) = \Omega(P; X + 1)$ relating `Order.orderPolytopeEhrhartPoly` to
   `Order.orderPolynomial`, evaluates its constant term, binomial expansion via `Ring.choose` and
   rising-factorial products, exact degree $|P|$, Euclidean volume leading coefficient
   $e(P) / |P|!$, normalized lattice volume `Order.orderPolytopeNormVol P = e(P)` equal to
   $h^*(\mathcal{O}(P); 1)$, and defines the coefficient-nonnegativity predicate
   `Order.IsEhrhartPositive P`.
2. **Order-isomorphism invariance, order-dual symmetry, and reverse natural labelings**:
   establishes invariance of lattice counts, Ehrhart series, $h^*$-polynomials, Ehrhart
   polynomials, normalized volumes, and Ehrhart positivity under `OrderIso` and passage to the
   order dual $P^{\mathrm{op}}$, and expresses $h^*(\mathcal{O}(P); X)$ as the ascent-generating
   polynomial over linear extensions with respect to any reverse natural labeling
   (`Order.IsReverseNaturalLabeling`).
3. **Diamond poset benchmark**: evaluates $h^*(\mathcal{O}(P); X)$, $L_{\mathcal{O}(P)}(X)$, and
   Ehrhart positivity explicitly on $\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$.

## Main declarations

- `Order.orderPolytopeEhrhartPoly`, `Order.eval_nat_orderPolytopeEhrhartPoly`,
  `Order.eq_orderPolytopeEhrhartPoly_of_eval_nat`,
  `Order.orderPolytopeEhrhartPoly_eq_map_orderPolynomial_comp`,
  `Order.eval_orderPolytopeEhrhartPoly_eq_sum_choose`,
  `Order.eval_orderPolytopeEhrhartPoly_eq_sum_prod`: canonical Ehrhart polynomial of
  $\mathcal{O}(P)$, natural-number interpolation, uniqueness, shift bridge to
  `Order.orderPolynomial`, and binomial expansions.
- `Order.orderPolytopeNormVol`, `Order.orderPolytopeHStarPoly_eval_one`,
  `Order.degree_orderPolytopeEhrhartPoly`, `Order.natDegree_orderPolytopeEhrhartPoly`,
  `Order.leadingCoeff_orderPolytopeEhrhartPoly`,
  `Order.factorial_mul_leadingCoeff_orderPolytopeEhrhartPoly`, `Order.IsEhrhartPositive`:
  normalized volume, $h^*(1) = e(P)$, exact degree, leading-coefficient formulas, and Ehrhart
  positivity.
- `OrderIso.orderPolytopeHStarPoly_eq`, `OrderIso.orderPolytopeEhrhartPoly_eq`,
  `OrderIso.orderPolytopeNormVol_eq`, `OrderIso.isEhrhartPositive_iff`,
  `Order.orderPolytopeHStarPoly_orderDual`, `Order.orderPolytopeEhrhartPoly_orderDual`,
  `Order.isEhrhartPositive_orderDual_iff`: `OrderIso` and order-dual invariance.
- `Order.IsReverseNaturalLabeling`, `Order.linearExtensionAscentCount`,
  `Order.orderPolytopeHStarPoly_eq_posetEulerianPoly_orderDual`,
  `Order.orderPolytopeHStarPoly_eq_sum_linearExtension_of_isReverseNaturalLabeling`,
  `Order.coeff_orderPolytopeHStarPoly_of_isReverseNaturalLabeling`: reverse natural labelings and
  ascent-generating expansion of $h^*(\mathcal{O}(P); X)$ over linear extensions.
- `Order.orderPolytopeHStarPoly_fin_two_prod`, `Order.orderPolytopeEhrhartPoly_fin_two_prod`,
  `Order.isEhrhartPositive_fin_two_prod`: closed-form invariants and Ehrhart positivity on
  $\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$.
-/

public section

open scoped Polynomial

namespace Order

/-! ### Canonical Ehrhart polynomial, binomial expansion, degree, volume, and positivity -/

section EhrhartPoly

/-- The canonical Ehrhart polynomial $L_{\mathcal{O}(P)}(X) \in \mathbb{R}[X]$ of the order
polytope $\mathcal{O}(P)$ of a finite poset $P$, expressed in the Hilbert-polynomial binomial
basis $\sum_{i=0}^{|P|} h^*_i(\mathcal{O}(P)) \binom{X + |P| - i}{|P|}$. -/
@[expose]
noncomputable def orderPolytopeEhrhartPoly (P : Type*) [PartialOrder P] [Fintype P] : ℝ[X] :=
  ∑ i ∈ Finset.range (Fintype.card P + 1),
    Polynomial.C ((orderPolytopeHStarPoly P).coeff i) *
      Polynomial.preHilbertPoly ℝ (Fintype.card P) i

/-- Definitional expansion of `Order.orderPolytopeEhrhartPoly` in the `Polynomial.preHilbertPoly`
basis. -/
theorem orderPolytopeEhrhartPoly_def (P : Type*) [PartialOrder P] [Fintype P] :
    orderPolytopeEhrhartPoly P =
      ∑ i ∈ Finset.range (Fintype.card P + 1),
        Polynomial.C ((orderPolytopeHStarPoly P).coeff i) *
          Polynomial.preHilbertPoly ℝ (Fintype.card P) i := rfl

/-- Decomposition of `Order.orderPolytopeEhrhartPoly P` over the Jordan–Hölder set of any natural
labeling $\omega : P \simeq \mathrm{Fin}\, n$. -/
theorem orderPolytopeEhrhartPoly_eq_sum_jordanHolderSet_preHilbertPoly {P : Type*}
    [PartialOrder P] [Fintype P] {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) :
    orderPolytopeEhrhartPoly P =
      ∑ σ ∈ jordanHolderSet P ω,
        Polynomial.preHilbertPoly ℝ (Fintype.card P) σ.descentCount := by
  classical
  have hn : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
  rw [orderPolytopeEhrhartPoly_def, orderPolytopeHStarPoly_eq_posetEulerianPoly hω]
  simp_rw [coeff_posetEulerianPoly]
  have hmaps : ∀ σ ∈ jordanHolderSet P ω, σ.descentCount ∈ Finset.range (Fintype.card P + 1) :=
    fun σ _ ↦ Finset.mem_range.mpr (by
      have := σ.descentCount_le_pred
      omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∑ σ ∈ (jordanHolderSet P ω).filter (fun σ ↦ σ.descentCount = i),
      Polynomial.preHilbertPoly ℝ (Fintype.card P) σ.descentCount =
      ∑ _σ ∈ (jordanHolderSet P ω).filter (fun σ ↦ σ.descentCount = i),
        Polynomial.preHilbertPoly ℝ (Fintype.card P) i :=
    Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_eq_natCast]

/-- Evaluating `Order.orderPolytopeEhrhartPoly P` at any natural number $t \in \mathbb{N}$ yields
the integer dilation lattice-point count $|t \mathcal{O}(P) \cap \mathbb{Z}^P|$. -/
@[simp, grind =]
theorem eval_nat_orderPolytopeEhrhartPoly (P : Type*) [PartialOrder P] [Fintype P] (t : ℕ) :
    (orderPolytopeEhrhartPoly P).eval (t : ℝ) = (orderPolytopeLatticeCount P t : ℝ) := by
  have hω := isNaturalLabeling_naturalLabeling P
  rw [orderPolytopeEhrhartPoly_eq_sum_jordanHolderSet_preHilbertPoly hω,
    orderPolytopeLatticeCount_eq_sum_jordanHolderSet_choose hω, Polynomial.eval_finsetSum,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hle : σ.descentCount ≤ t + Fintype.card P :=
    (σ.descentCount_le_pred.trans (Nat.sub_le _ 1)).trans (Nat.le_add_left _ _)
  exact Polynomial.preHilbertPoly_eq_choose_add_sub ℝ (Fintype.card P) hle

/-- Evaluating `Order.orderPolytopeEhrhartPoly P` at $t \in \mathbb{N}$ agrees with
`LatticePolytope.ehrCount (Order.orderPolytope P) t`. -/
theorem eval_nat_orderPolytopeEhrhartPoly_eq_ehrCount (P : Type*) [PartialOrder P] [Fintype P]
    (t : ℕ) :
    (orderPolytopeEhrhartPoly P).eval (t : ℝ) =
      (LatticePolytope.ehrCount (orderPolytope P) t : ℝ) := by
  rw [eval_nat_orderPolytopeEhrhartPoly, LatticePolytope.ehrCount_orderPolytope]

/-- Uniqueness of the Ehrhart polynomial: any polynomial $q \in \mathbb{R}[X]$ whose evaluations
on $\mathbb{N}$ match `Order.orderPolytopeLatticeCount P` equals
`Order.orderPolytopeEhrhartPoly P`. -/
theorem eq_orderPolytopeEhrhartPoly_of_eval_nat {P : Type*} [PartialOrder P] [Fintype P]
    {q : ℝ[X]} (hq : ∀ t : ℕ, q.eval (t : ℝ) = (orderPolytopeLatticeCount P t : ℝ)) :
    q = orderPolytopeEhrhartPoly P := by
  refine Polynomial.eq_of_infinite_eval_eq q (orderPolytopeEhrhartPoly P)
    ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_)
  rintro _ ⟨t, rfl⟩
  change q.eval (t : ℝ) = (orderPolytopeEhrhartPoly P).eval (t : ℝ)
  rw [hq t, eval_nat_orderPolytopeEhrhartPoly]

/-- Shift identity bridging `Order.orderPolytopeEhrhartPoly` and Stanley's order polynomial
`Order.orderPolynomial`: $L_{\mathcal{O}(P)}(X) = \Omega(P; X + 1)$ in $\mathbb{R}[X]$. -/
theorem orderPolytopeEhrhartPoly_eq_map_orderPolynomial_comp (P : Type*) [PartialOrder P]
    [Fintype P] :
    orderPolytopeEhrhartPoly P =
      ((orderPolynomial P).map (algebraMap ℚ ℝ)).comp (Polynomial.X + 1) := by
  symm
  refine eq_orderPolytopeEhrhartPoly_of_eval_nat fun t ↦ ?_
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have ht : (t : ℝ) + 1 = algebraMap ℚ ℝ ((t + 1 : ℕ) : ℚ) := by simp
  rw [ht, Polynomial.eval_map_apply, eval_natCast_succ_orderPolynomial, map_natCast]

/-- The constant coefficient of `Order.orderPolytopeHStarPoly P` is $1$. -/
@[simp, grind =]
theorem coeff_zero_orderPolytopeHStarPoly (P : Type*) [LE P] [Fintype P] :
    (orderPolytopeHStarPoly P).coeff 0 = 1 := by
  rw [coeff_orderPolytopeHStarPoly_of_le P (Nat.zero_le _),
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_sub, map_one,
    PowerSeries.constantCoeff_X, sub_zero, one_pow, one_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_orderPolytopeEhrhartSeries,
    orderPolytopeLatticeCount_zero, Nat.cast_one]

/-- Evaluating `Order.orderPolytopeHStarPoly P` at $0$ yields $1$. -/
@[simp, grind =]
theorem eval_zero_orderPolytopeHStarPoly (P : Type*) [LE P] [Fintype P] :
    (orderPolytopeHStarPoly P).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_orderPolytopeHStarPoly]

/-- The Ehrhart polynomial of $\mathcal{O}(P)$ evaluates to $1$ at $0$. -/
@[simp, grind =]
theorem eval_zero_orderPolytopeEhrhartPoly (P : Type*) [PartialOrder P] [Fintype P] :
    (orderPolytopeEhrhartPoly P).eval 0 = 1 := by
  simpa only [Nat.cast_zero, orderPolytopeLatticeCount_zero, Nat.cast_one] using
    eval_nat_orderPolytopeEhrhartPoly P 0

/-- The constant coefficient of `Order.orderPolytopeEhrhartPoly P` is $1$. -/
@[simp, grind =]
theorem coeff_zero_orderPolytopeEhrhartPoly (P : Type*) [PartialOrder P] [Fintype P] :
    (orderPolytopeEhrhartPoly P).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_orderPolytopeEhrhartPoly]

/-- For every finite poset $P$, `Order.orderPolytopeEhrhartPoly P` is nonzero. -/
theorem orderPolytopeEhrhartPoly_ne_zero (P : Type*) [PartialOrder P] [Fintype P] :
    orderPolytopeEhrhartPoly P ≠ 0 := by
  intro h
  have h0 := coeff_zero_orderPolytopeEhrhartPoly P
  rw [h, Polynomial.coeff_zero] at h0
  exact zero_ne_one h0

private lemma ascPochhammer_eval_eq_prod_range (d : ℕ) (r : ℝ) :
    (ascPochhammer ℝ d).eval r = ∏ j ∈ Finset.range d, (r + (j : ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

private lemma preHilbertPoly_eval_eq_ringChoose {d i : ℕ} (hi : i ≤ d) (x : ℝ) :
    (Polynomial.preHilbertPoly ℝ d i).eval x = Ring.choose (x + (d - i : ℕ)) d := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, smul_eq_mul, Polynomial.preHilbertPoly,
    Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  have harg : x + ((d - i : ℕ) : ℝ) - (d : ℝ) + 1 = x - (i : ℝ) + 1 := by
    rw [Nat.cast_sub hi]; ring
  rw [harg]

private lemma preHilbertPoly_eval_eq_prod_div {d i : ℕ} (hi : i ≤ d) (x : ℝ) :
    (Polynomial.preHilbertPoly ℝ d i).eval x =
      (∏ j ∈ Finset.range d, (x + (d - i : ℕ) - (j : ℝ))) / (Nat.factorial d : ℝ) := by
  rw [Polynomial.preHilbertPoly, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one, ascPochhammer_eval_eq_prod_range, inv_mul_eq_div]
  congr 1
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjd : j < d := Finset.mem_range.mp hj
  have hsub1 : ((d - 1 - j : ℕ) : ℝ) = (d : ℝ) - 1 - (j : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub1, Nat.cast_sub hi]
  ring

/-- Binomial-basis expansion of `Order.orderPolytopeEhrhartPoly P` at any $x \in \mathbb{R}$:
$L_{\mathcal{O}(P)}(x) = \sum_{i=0}^{|P|} h^*_i(\mathcal{O}(P)) \binom{x + |P| - i}{|P|}$. -/
theorem eval_orderPolytopeEhrhartPoly_eq_sum_choose (P : Type*) [PartialOrder P] [Fintype P]
    (x : ℝ) :
    (orderPolytopeEhrhartPoly P).eval x =
      ∑ i ∈ Finset.range (Fintype.card P + 1),
        (orderPolytopeHStarPoly P).coeff i *
          Ring.choose (x + (Fintype.card P - i : ℕ)) (Fintype.card P) := by
  rw [orderPolytopeEhrhartPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C,
    preHilbertPoly_eval_eq_ringChoose (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

/-- Explicit product expansion of `Order.orderPolytopeEhrhartPoly P` at any $x \in \mathbb{R}$:
$L_{\mathcal{O}(P)}(x) = \sum_{i=0}^{|P|} h^*_i(\mathcal{O}(P))
\frac{\prod_{j=0}^{|P|-1} (x + |P| - i - j)}{|P|!}$. -/
theorem eval_orderPolytopeEhrhartPoly_eq_sum_prod (P : Type*) [PartialOrder P] [Fintype P]
    (x : ℝ) :
    (orderPolytopeEhrhartPoly P).eval x =
      ∑ i ∈ Finset.range (Fintype.card P + 1),
        (orderPolytopeHStarPoly P).coeff i *
          ((∏ j ∈ Finset.range (Fintype.card P), (x + (Fintype.card P - i : ℕ) - (j : ℝ))) /
            (Nat.factorial (Fintype.card P) : ℝ)) := by
  rw [orderPolytopeEhrhartPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C,
    preHilbertPoly_eval_eq_prod_div (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

/-- The normalized lattice volume $\mathrm{vol}(\mathcal{O}(P))$ of the order polytope of a
finite poset $P$, given by the number $e(P)$ of linear extensions of $P$. -/
@[expose]
noncomputable def orderPolytopeNormVol (P : Type*) [PartialOrder P] [Fintype P] : ℕ :=
  linearExtensionCount P

/-- Definitional equality `Order.orderPolytopeNormVol P = Order.linearExtensionCount P`. -/
theorem orderPolytopeNormVol_def (P : Type*) [PartialOrder P] [Fintype P] :
    orderPolytopeNormVol P = linearExtensionCount P := rfl

/-- The normalized volume of the order polytope of any finite poset is strictly positive. -/
theorem orderPolytopeNormVol_pos (P : Type*) [PartialOrder P] [Fintype P] :
    0 < orderPolytopeNormVol P :=
  linearExtensionCount_pos P

/-- For any bijection $\omega : P \simeq \mathrm{Fin}\, n$ on a finite poset $P$, the cardinality
of `Order.jordanHolderSet P ω` equals `Order.linearExtensionCount P`. -/
theorem card_jordanHolderSet_eq_linearExtensionCount {P : Type*} [PartialOrder P] [Finite P]
    {n : ℕ} (ω : P ≃ Fin n) :
    (jordanHolderSet P ω).card = linearExtensionCount P := by
  classical
  let _ : Fintype P := Fintype.ofEquiv (Fin n) ω.symm
  have hn : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
  let equivLE : jordanHolderSet P ω ≃ {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} :=
    { toFun := fun σ ↦
        ⟨(finCongr hn).trans (σ.1.trans ω.symm), by
          have hnat : IsNaturalLabeling (ω.trans σ.1.symm) :=
            mem_jordanHolderSet_iff_isNaturalLabeling.mp σ.2
          have hle : (σ.1.trans ω.symm).IsLinearExtension :=
            isNaturalLabeling_iff_isLinearExtension_symm.mp hnat
          exact fun _ _ hij ↦ hle hij⟩
      invFun := fun e ↦
        ⟨(finCongr hn.symm).trans (e.1.trans ω), by
          rw [mem_jordanHolderSet_iff_isNaturalLabeling,
            isNaturalLabeling_iff_isLinearExtension_symm]
          intro i j hij
          exact Fin.le_def.mpr (Fin.le_def.mp (e.2 (by simpa using hij)))⟩
      left_inv := fun σ ↦ by ext i; simp
      right_inv := fun e ↦ by ext i; simp }
  rw [linearExtensionCount_eq_natCard, ← Nat.card_congr equivLE, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Evaluating `Order.posetEulerianPoly P ω` at $1$ yields the linear extension count $e(P)$ for
any bijection $\omega : P \simeq \mathrm{Fin}\, n$. -/
@[simp, grind =]
theorem posetEulerianPoly_eval_one {P : Type*} [PartialOrder P] [Finite P] {n : ℕ}
    (ω : P ≃ Fin n) :
    (posetEulerianPoly P ω).eval 1 = (linearExtensionCount P : ℝ) := by
  rw [posetEulerianPoly_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, nsmul_eq_mul,
    mul_one, card_jordanHolderSet_eq_linearExtensionCount]

/-- Evaluating `Order.orderPolytopeHStarPoly P` at $1$ yields the linear extension count $e(P)$
(the normalized volume of $\mathcal{O}(P)$). -/
@[simp, grind =]
theorem orderPolytopeHStarPoly_eval_one (P : Type*) [PartialOrder P] [Fintype P] :
    (orderPolytopeHStarPoly P).eval 1 = (linearExtensionCount P : ℝ) := by
  rw [orderPolytopeHStarPoly_eq_posetEulerianPoly (isNaturalLabeling_naturalLabeling P),
    posetEulerianPoly_eval_one]

/-- The top coefficient of `Order.orderPolytopeEhrhartPoly P` at degree $|P|$ equals
$e(P) / |P|!$. -/
theorem coeff_card_orderPolytopeEhrhartPoly (P : Type*) [PartialOrder P] [Fintype P] :
    (orderPolytopeEhrhartPoly P).coeff (Fintype.card P) =
      (linearExtensionCount P : ℝ) / (Nat.factorial (Fintype.card P) : ℝ) := by
  set d := Fintype.card P
  rw [orderPolytopeEhrhartPoly_def, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      (Polynomial.C ((orderPolytopeHStarPoly P).coeff i) *
        Polynomial.preHilbertPoly ℝ d i).coeff d =
      (orderPolytopeHStarPoly P).coeff i * (Nat.factorial d : ℝ)⁻¹ := fun i _ ↦ by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_preHilbertPoly_self]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← div_eq_mul_inv]
  congr 1
  have heval := Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (natDegree_orderPolytopeHStarPoly_le P)) (1 : ℝ)
  simp only [one_pow, mul_one] at heval
  rw [← heval, orderPolytopeHStarPoly_eval_one]

/-- The polynomial degree of `Order.orderPolytopeEhrhartPoly P` equals $|P|$. -/
@[simp, grind =]
theorem degree_orderPolytopeEhrhartPoly (P : Type*) [PartialOrder P] [Fintype P] :
    (orderPolytopeEhrhartPoly P).degree = (Fintype.card P : WithBot ℕ) := by
  set d := Fintype.card P
  refine le_antisymm ?_ ?_
  · rw [orderPolytopeEhrhartPoly_def]
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    exact Polynomial.degree_le_natDegree.trans
      (WithBot.coe_le_coe.mpr
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_preHilbertPoly ℝ d i).le))
  · refine Polynomial.le_degree_of_ne_zero ?_
    rw [coeff_card_orderPolytopeEhrhartPoly]
    have hpos : (0 : ℝ) < (linearExtensionCount P : ℝ) / (Nat.factorial d : ℝ) :=
      div_pos (Nat.cast_pos.mpr (linearExtensionCount_pos P))
        (Nat.cast_pos.mpr (Nat.factorial_pos d))
    exact hpos.ne'

/-- The natural degree of `Order.orderPolytopeEhrhartPoly P` equals $|P|$. -/
@[simp, grind =]
theorem natDegree_orderPolytopeEhrhartPoly (P : Type*) [PartialOrder P] [Fintype P] :
    (orderPolytopeEhrhartPoly P).natDegree = Fintype.card P :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_orderPolytopeEhrhartPoly P)

/-- The leading coefficient of `Order.orderPolytopeEhrhartPoly P` equals the Euclidean volume
$e(P) / |P|!$ of $\mathcal{O}(P)$. -/
theorem leadingCoeff_orderPolytopeEhrhartPoly (P : Type*) [PartialOrder P] [Fintype P] :
    (orderPolytopeEhrhartPoly P).leadingCoeff =
      (linearExtensionCount P : ℝ) / (Nat.factorial (Fintype.card P) : ℝ) := by
  rw [Polynomial.leadingCoeff, natDegree_orderPolytopeEhrhartPoly,
    coeff_card_orderPolytopeEhrhartPoly]

/-- Multiplying the leading coefficient of `Order.orderPolytopeEhrhartPoly P` by $|P|!$ recovers
the normalized volume `Order.orderPolytopeNormVol P`. -/
theorem factorial_mul_leadingCoeff_orderPolytopeEhrhartPoly (P : Type*) [PartialOrder P]
    [Fintype P] :
    (Nat.factorial (Fintype.card P) : ℝ) * (orderPolytopeEhrhartPoly P).leadingCoeff =
      (orderPolytopeNormVol P : ℝ) := by
  have hfac : (Nat.factorial (Fintype.card P) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [leadingCoeff_orderPolytopeEhrhartPoly, orderPolytopeNormVol_def, mul_div_cancel₀ _ hfac]

/-- A finite poset $P$ is Ehrhart-positive if every coefficient of its Ehrhart polynomial
`Order.orderPolytopeEhrhartPoly P` in the standard monomial basis is nonnegative. -/
@[expose]
def IsEhrhartPositive (P : Type*) [PartialOrder P] [Fintype P] : Prop :=
  ∀ k : ℕ, 0 ≤ (orderPolytopeEhrhartPoly P).coeff k

/-- Definitional characterization of `Order.IsEhrhartPositive`. -/
theorem isEhrhartPositive_def (P : Type*) [PartialOrder P] [Fintype P] :
    IsEhrhartPositive P = ∀ k : ℕ, 0 ≤ (orderPolytopeEhrhartPoly P).coeff k := rfl

@[simp, grind =]
lemma isEhrhartPositive_iff {P : Type*} [PartialOrder P] [Fintype P] :
    IsEhrhartPositive P ↔ ∀ k : ℕ, 0 ≤ (orderPolytopeEhrhartPoly P).coeff k := Iff.rfl

end EhrhartPoly

end Order

/-! ### Order-isomorphism invariance of order-polytope Ehrhart invariants -/

namespace OrderIso

/-- An order isomorphism $e : P \simeq_{\mathrm{o}} Q$ preserves
`Order.orderPolytopeLatticeCount` at every dilation factor $t \in \mathbb{N}$. -/
theorem orderPolytopeLatticeCount_eq {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) (t : ℕ) :
    Order.orderPolytopeLatticeCount P t = Order.orderPolytopeLatticeCount Q t := by
  let equivSet : Order.orderPolytopeLatticeSet P t ≃ Order.orderPolytopeLatticeSet Q t :=
    { toFun := fun z ↦
        ⟨z.1 ∘ e.symm,
          Order.mem_orderPolytopeLatticeSet.mpr
            ⟨fun j ↦ (Order.mem_orderPolytopeLatticeSet.mp z.2).1 (e.symm j),
              fun _ _ hij ↦
                (Order.mem_orderPolytopeLatticeSet.mp z.2).2 (e.symm.le_iff_le.mpr hij)⟩⟩
      invFun := fun w ↦
        ⟨w.1 ∘ e,
          Order.mem_orderPolytopeLatticeSet.mpr
            ⟨fun i ↦ (Order.mem_orderPolytopeLatticeSet.mp w.2).1 (e i),
              fun _ _ hij ↦
                (Order.mem_orderPolytopeLatticeSet.mp w.2).2 (e.le_iff_le.mpr hij)⟩⟩
      left_inv := fun z ↦ by ext i; simp
      right_inv := fun w ↦ by ext j; simp }
  rw [Order.orderPolytopeLatticeCount_def, Order.orderPolytopeLatticeCount_def]
  exact Nat.card_congr equivSet

/-- An order isomorphism $e : P \simeq_{\mathrm{o}} Q$ preserves
`Order.orderPolytopeEhrhartSeries`. -/
theorem orderPolytopeEhrhartSeries_eq {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) :
    Order.orderPolytopeEhrhartSeries P = Order.orderPolytopeEhrhartSeries Q := by
  ext t
  rw [Order.coeff_orderPolytopeEhrhartSeries, Order.coeff_orderPolytopeEhrhartSeries,
    e.orderPolytopeLatticeCount_eq t]

/-- Order-isomorphic finite relational structures have equal $h^*$-polynomials. -/
theorem orderPolytopeHStarPoly_eq {P Q : Type*} [LE P] [LE Q] [Fintype P] [Fintype Q]
    (e : P ≃o Q) :
    Order.orderPolytopeHStarPoly P = Order.orderPolytopeHStarPoly Q := by
  rw [Order.orderPolytopeHStarPoly_def, Order.orderPolytopeHStarPoly_def,
    Fintype.card_congr e.toEquiv, e.orderPolytopeEhrhartSeries_eq]

/-- Order-isomorphic finite posets have equal Ehrhart polynomials. -/
theorem orderPolytopeEhrhartPoly_eq {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (e : P ≃o Q) :
    Order.orderPolytopeEhrhartPoly P = Order.orderPolytopeEhrhartPoly Q :=
  Order.eq_orderPolytopeEhrhartPoly_of_eval_nat fun t ↦ by
    rw [Order.eval_nat_orderPolytopeEhrhartPoly, e.orderPolytopeLatticeCount_eq t]

/-- Order-isomorphic finite posets have equal normalized order-polytope volumes. -/
theorem orderPolytopeNormVol_eq {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (e : P ≃o Q) :
    Order.orderPolytopeNormVol P = Order.orderPolytopeNormVol Q := by
  rw [Order.orderPolytopeNormVol_def, Order.orderPolytopeNormVol_def]
  exact e.linearExtensionCount_eq

/-- Order-isomorphic finite posets have equivalent Ehrhart positivity. -/
theorem isEhrhartPositive_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (e : P ≃o Q) :
    Order.IsEhrhartPositive P ↔ Order.IsEhrhartPositive Q := by
  rw [Order.isEhrhartPositive_def, Order.isEhrhartPositive_def, e.orderPolytopeEhrhartPoly_eq]

end OrderIso

namespace Order

/-! ### Order-dual symmetry and reverse natural labelings -/

section DualAndReverseLabeling

/-- Coordinate complementation $z \mapsto (a \mapsto t - z(a))$ establishes a canonical bijection
between the $t$-th dilation lattice points of $\mathcal{O}(P^{\mathrm{op}})$ and those of
$\mathcal{O}(P)$. -/
@[expose]
def orderPolytopeLatticeSetOrderDualEquiv (P : Type*) [LE P] (t : ℕ) :
    orderPolytopeLatticeSet Pᵒᵈ t ≃ orderPolytopeLatticeSet P t where
  toFun z :=
    ⟨fun a ↦ (t : ℤ) - z.1 (OrderDual.toDual a),
      mem_orderPolytopeLatticeSet.mpr ⟨fun a ↦ by
        have h := (mem_orderPolytopeLatticeSet.mp z.2).1 (OrderDual.toDual a)
        exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩,
      fun a b hab ↦ by
        have h := (mem_orderPolytopeLatticeSet.mp z.2).2 (OrderDual.toDual_le_toDual.mpr hab)
        exact sub_le_sub_left h _⟩⟩
  invFun w :=
    ⟨fun u ↦ (t : ℤ) - w.1 (OrderDual.ofDual u),
      mem_orderPolytopeLatticeSet.mpr ⟨fun u ↦ by
        have h := (mem_orderPolytopeLatticeSet.mp w.2).1 (OrderDual.ofDual u)
        exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩,
      fun u v huv ↦ by
        have h := (mem_orderPolytopeLatticeSet.mp w.2).2 (OrderDual.ofDual_le_ofDual.mpr huv)
        exact sub_le_sub_left h _⟩⟩
  left_inv z := by ext u; exact sub_sub_cancel _ _
  right_inv w := by ext a; exact sub_sub_cancel _ _

@[simp, grind =]
lemma orderPolytopeLatticeSetOrderDualEquiv_apply_coe (P : Type*) [LE P] (t : ℕ)
    (z : orderPolytopeLatticeSet Pᵒᵈ t) (a : P) :
    (orderPolytopeLatticeSetOrderDualEquiv P t z).1 a =
      (t : ℤ) - z.1 (OrderDual.toDual a) := rfl

@[simp, grind =]
lemma orderPolytopeLatticeSetOrderDualEquiv_symm_apply_coe (P : Type*) [LE P] (t : ℕ)
    (w : orderPolytopeLatticeSet P t) (u : Pᵒᵈ) :
    ((orderPolytopeLatticeSetOrderDualEquiv P t).symm w).1 u =
      (t : ℤ) - w.1 (OrderDual.ofDual u) := rfl

/-- Order-dual invariance of `Order.orderPolytopeLatticeCount`: $\mathcal{O}(P^{\mathrm{op}})$
and $\mathcal{O}(P)$ have the same number of integer lattice points in every dilation $t$. -/
@[simp]
theorem orderPolytopeLatticeCount_orderDual (P : Type*) [LE P] (t : ℕ) :
    orderPolytopeLatticeCount Pᵒᵈ t = orderPolytopeLatticeCount P t := by
  rw [orderPolytopeLatticeCount_def, orderPolytopeLatticeCount_def]
  exact Nat.card_congr (orderPolytopeLatticeSetOrderDualEquiv P t)

/-- Order-dual invariance of `Order.orderPolytopeEhrhartSeries`. -/
@[simp]
theorem orderPolytopeEhrhartSeries_orderDual (P : Type*) [LE P] :
    orderPolytopeEhrhartSeries Pᵒᵈ = orderPolytopeEhrhartSeries P := by
  ext t
  rw [coeff_orderPolytopeEhrhartSeries, coeff_orderPolytopeEhrhartSeries,
    orderPolytopeLatticeCount_orderDual]

/-- Order-dual invariance of `Order.orderPolytopeHStarPoly`:
$h^*(\mathcal{O}(P^{\mathrm{op}}); X) = h^*(\mathcal{O}(P); X)$. -/
@[simp]
theorem orderPolytopeHStarPoly_orderDual (P : Type*) [LE P] [Fintype P] :
    orderPolytopeHStarPoly Pᵒᵈ = orderPolytopeHStarPoly P := by
  rw [orderPolytopeHStarPoly_def, orderPolytopeHStarPoly_def, Fintype.card_orderDual,
    orderPolytopeEhrhartSeries_orderDual]

/-- Order-dual invariance of `Order.orderPolytopeEhrhartPoly`:
$L_{\mathcal{O}(P^{\mathrm{op}})}(X) = L_{\mathcal{O}(P)}(X)$. -/
@[simp]
theorem orderPolytopeEhrhartPoly_orderDual (P : Type*) [PartialOrder P] [Fintype P] :
    orderPolytopeEhrhartPoly Pᵒᵈ = orderPolytopeEhrhartPoly P :=
  eq_orderPolytopeEhrhartPoly_of_eval_nat fun t ↦ by
    rw [eval_nat_orderPolytopeEhrhartPoly, orderPolytopeLatticeCount_orderDual]

/-- Order-dual invariance of `Order.orderPolytopeNormVol`. -/
@[simp]
theorem orderPolytopeNormVol_orderDual (P : Type*) [PartialOrder P] [Fintype P] :
    orderPolytopeNormVol Pᵒᵈ = orderPolytopeNormVol P := by
  rw [orderPolytopeNormVol_def, orderPolytopeNormVol_def, linearExtensionCount_orderDual]

/-- A finite poset $P^{\mathrm{op}}$ is Ehrhart-positive if and only if $P$ is
Ehrhart-positive. -/
theorem isEhrhartPositive_orderDual_iff (P : Type*) [PartialOrder P] [Fintype P] :
    IsEhrhartPositive Pᵒᵈ ↔ IsEhrhartPositive P := by
  rw [isEhrhartPositive_def, isEhrhartPositive_def, orderPolytopeEhrhartPoly_orderDual]

/-- A bijection $\omega : P \simeq \mathrm{Fin}\, n$ is a reverse natural labeling of a type $P$
equipped with `<` if $i < j$ in $P$ implies $\omega(j) < \omega(i)$. -/
@[expose]
def IsReverseNaturalLabeling {P : Type*} [LT P] {n : ℕ} (ω : P ≃ Fin n) : Prop :=
  ∀ ⦃i j : P⦄, i < j → ω j < ω i

/-- Definitional characterization of `Order.IsReverseNaturalLabeling`. -/
theorem isReverseNaturalLabeling_def {P : Type*} [LT P] {n : ℕ} (ω : P ≃ Fin n) :
    IsReverseNaturalLabeling ω = ∀ ⦃i j : P⦄, i < j → ω j < ω i := rfl

@[simp, grind =]
lemma isReverseNaturalLabeling_iff {P : Type*} [LT P] {n : ℕ} {ω : P ≃ Fin n} :
    IsReverseNaturalLabeling ω ↔ ∀ ⦃i j : P⦄, i < j → ω j < ω i := Iff.rfl

/-- A labeling $\omega : P \simeq \mathrm{Fin}\, n$ is a reverse natural labeling of $P$ if and
only if `OrderDual.ofDual.trans ω` is a natural labeling of $P^{\mathrm{op}}$. -/
theorem isReverseNaturalLabeling_iff_isNaturalLabeling_orderDual {P : Type*} [LT P] {n : ℕ}
    {ω : P ≃ Fin n} :
    IsReverseNaturalLabeling ω ↔ IsNaturalLabeling (OrderDual.ofDual.trans ω) :=
  ⟨fun h _ _ huv ↦ h huv, fun h _ _ hij ↦ h hij⟩

/-- Number of label ascents of a bijection $e : \mathrm{Fin}\, n \simeq P$ with respect to a
labeling $\omega : P \simeq \mathrm{Fin}\, n$, counting indices $i$ with $i + 1 < n$ and
$\omega(e(i)) < \omega(e(i + 1))$. -/
@[expose]
def linearExtensionAscentCount {P : Type*} {n : ℕ} (ω : P ≃ Fin n) (e : Fin n ≃ P) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦
    ∃ h : (i : ℕ) + 1 < n, ω (e i) < ω (e ⟨(i : ℕ) + 1, h⟩)).card

/-- Definitional characterization of `Order.linearExtensionAscentCount`. -/
theorem linearExtensionAscentCount_def {P : Type*} {n : ℕ} (ω : P ≃ Fin n) (e : Fin n ≃ P) :
    linearExtensionAscentCount ω e =
      (Finset.univ.filter fun i : Fin n ↦
        ∃ h : (i : ℕ) + 1 < n, ω (e i) < ω (e ⟨(i : ℕ) + 1, h⟩)).card := rfl

@[simp, grind =]
lemma linearExtensionAscentCount_zero {P : Type*} (ω : P ≃ Fin 0) (e : Fin 0 ≃ P) :
    linearExtensionAscentCount ω e = 0 := by
  simp [linearExtensionAscentCount_def]

/-- On `Fin (m + 1)`, `Order.linearExtensionAscentCount ω e` counts indices `i : Fin m`
satisfying `ω (e i.castSucc) < ω (e i.succ)`. -/
theorem linearExtensionAscentCount_succ {P : Type*} {m : ℕ} (ω : P ≃ Fin (m + 1))
    (e : Fin (m + 1) ≃ P) :
    linearExtensionAscentCount ω e =
      (Finset.univ.filter fun i : Fin m ↦ ω (e i.castSucc) < ω (e i.succ)).card := by
  rw [linearExtensionAscentCount_def]
  have hmap : (Finset.univ.filter fun i : Fin (m + 1) ↦
      ∃ h : (i : ℕ) + 1 < m + 1, ω (e i) < ω (e ⟨(i : ℕ) + 1, h⟩)) =
      (Finset.univ.filter fun j : Fin m ↦ ω (e j.castSucc) < ω (e j.succ)).map
        Fin.castSuccEmb := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.val_last]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Finset.mem_map,
        Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
      exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨Nat.succ_lt_succ j.isLt, hlt⟩⟩
  rw [hmap, Finset.card_map]

/-- Every bijection $e : \mathrm{Fin}\, n \simeq P$ has at most $n - 1$ label ascents. -/
theorem linearExtensionAscentCount_le_pred {P : Type*} {n : ℕ} (ω : P ≃ Fin n) (e : Fin n ≃ P) :
    linearExtensionAscentCount ω e ≤ n - 1 := by
  rcases n with _ | m
  · simp
  · rw [linearExtensionAscentCount_succ, Nat.add_sub_cancel]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

private lemma descentCount_revPerm_trans_eq_linearExtensionAscentCount {P : Type*} {n : ℕ}
    (lbl : P ≃ Fin n) (e : Fin n ≃ P) :
    Equiv.Perm.descentCount (Fin.revPerm.trans (e.trans lbl)) =
      linearExtensionAscentCount lbl e := by
  rcases n with _ | m
  · simp
  · rw [Equiv.Perm.descentCount_succ_eq_card_filter, linearExtensionAscentCount_succ]
    let S := Finset.univ.filter fun j : Fin m ↦
      (Fin.revPerm.trans (e.trans lbl) : Equiv.Perm (Fin (m + 1))) j.succ <
        (Fin.revPerm.trans (e.trans lbl) : Equiv.Perm (Fin (m + 1))) j.castSucc
    let T := Finset.univ.filter fun r : Fin m ↦ lbl (e r.castSucc) < lbl (e r.succ)
    have hbij : S = T.map Fin.revPerm.toEmbedding := by
      ext j
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
        Fin.revPerm_apply, Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨fun hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩, ?_⟩
      · simpa only [Fin.rev_succ, Fin.rev_castSucc] using hj
      · rintro ⟨r, hr, rfl⟩
        simpa only [Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev] using hr
    change S.card = T.card
    rw [hbij, Finset.card_map]

/-- If $\omega : P^{\mathrm{op}} \simeq \mathrm{Fin}\, n$ is a natural labeling of the order dual
$P^{\mathrm{op}}$, then $h^*(\mathcal{O}(P); X)$ equals the $(P^{\mathrm{op}}, \omega)$-Eulerian
polynomial. -/
theorem orderPolytopeHStarPoly_eq_posetEulerianPoly_orderDual {P : Type*} [PartialOrder P]
    [Fintype P] {n : ℕ} {ω : Pᵒᵈ ≃ Fin n} (hω : IsNaturalLabeling ω) :
    orderPolytopeHStarPoly P = posetEulerianPoly Pᵒᵈ ω := by
  rw [← orderPolytopeHStarPoly_orderDual P, orderPolytopeHStarPoly_eq_posetEulerianPoly hω]

/-- For any bijection $\omega : P^{\mathrm{op}} \simeq \mathrm{Fin}\, n$ on a poset $P$, the
Eulerian polynomial `Order.posetEulerianPoly Pᵒᵈ ω` equals the ascent-generating polynomial over
all linear extensions $e : \mathrm{Fin}\, n \simeq P$ with respect to `OrderDual.toDual.trans ω`.
-/
theorem posetEulerianPoly_orderDual_eq_sum_linearExtension {P : Type*} [PartialOrder P]
    {n : ℕ} (ω : Pᵒᵈ ≃ Fin n) :
    posetEulerianPoly Pᵒᵈ ω =
      ∑ e ∈ {e : Fin n ≃ P | e.IsLinearExtension}.toFinite.toFinset,
        Polynomial.X ^ linearExtensionAscentCount (OrderDual.toDual.trans ω) e := by
  classical
  let lbl : P ≃ Fin n := OrderDual.toDual.trans ω
  rw [posetEulerianPoly_def]
  symm
  refine Finset.sum_bij (fun e _ ↦ Fin.revPerm.trans (e.trans lbl)) ?_ ?_ ?_ ?_
  · intro e he
    have he_le : e.IsLinearExtension := (Set.Finite.mem_toFinset _).mp he
    rw [mem_jordanHolderSet_iff_oneLine]
    intro a b hab
    have hba : e b.rev < e a.rev := by
      simpa only [lbl, Equiv.trans_apply, OrderDual.toDual_lt_toDual, Fin.revPerm_apply,
        Equiv.symm_apply_apply] using hab
    exact Fin.rev_lt_rev.mp (he_le.lt_of_lt hba)
  · intro e₁ _ e₂ _ hEq
    ext i
    have h1 := Equiv.congr_fun hEq i.rev
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] at h1
    exact lbl.injective h1
  · intro σ hσ
    refine ⟨Fin.revPerm.trans (σ.trans lbl.symm), (Set.Finite.mem_toFinset _).mpr ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, Equiv.isLinearExtension_iff_lt]
      intro i j hij
      have h1 : ω.symm (σ j.rev) < ω.symm (σ i.rev) := by
        simpa only [lbl, Equiv.symm_trans_apply, Equiv.trans_apply, Fin.revPerm_apply,
          OrderDual.toDual_symm_eq, OrderDual.ofDual_lt_ofDual] using hij
      exact Fin.rev_lt_rev.mp (mem_jordanHolderSet_iff_oneLine.mp hσ h1)
    · ext k
      simp [Fin.revPerm_apply]
  · intro e _
    rw [descentCount_revPerm_trans_eq_linearExtensionAscentCount lbl e]

/-- If $\omega : P^{\mathrm{op}} \simeq \mathrm{Fin}\, n$ is a natural labeling of
$P^{\mathrm{op}}$, then $h^*(\mathcal{O}(P); X)$ is the ascent-generating polynomial over linear
extensions $e : \mathrm{Fin}\, n \simeq P$ with respect to `OrderDual.toDual.trans ω`. -/
theorem orderPolytopeHStarPoly_eq_sum_linearExtension_of_orderDual {P : Type*} [PartialOrder P]
    [Fintype P] {n : ℕ} {ω : Pᵒᵈ ≃ Fin n} (hω : IsNaturalLabeling ω) :
    orderPolytopeHStarPoly P =
      ∑ e ∈ {e : Fin n ≃ P | e.IsLinearExtension}.toFinite.toFinset,
        Polynomial.X ^ linearExtensionAscentCount (OrderDual.toDual.trans ω) e := by
  rw [orderPolytopeHStarPoly_eq_posetEulerianPoly_orderDual hω,
    posetEulerianPoly_orderDual_eq_sum_linearExtension]

/-- Ascent-generating formula for $h^*(\mathcal{O}(P); X)$ of a reversely naturally labeled
poset: if $\omega : P \simeq \mathrm{Fin}\, n$ satisfies $a < b \implies \omega(b) < \omega(a)$,
then $h^*(\mathcal{O}(P); X) = \sum_{e \in \mathcal{L}(P)} X^{\mathrm{asc}_\omega(e)}$. -/
theorem orderPolytopeHStarPoly_eq_sum_linearExtension_of_isReverseNaturalLabeling {P : Type*}
    [PartialOrder P] [Fintype P] {n : ℕ} {ω : P ≃ Fin n} (hω : IsReverseNaturalLabeling ω) :
    orderPolytopeHStarPoly P =
      ∑ e ∈ {e : Fin n ≃ P | e.IsLinearExtension}.toFinite.toFinset,
        Polynomial.X ^ linearExtensionAscentCount ω e := by
  have hdual : IsNaturalLabeling (OrderDual.ofDual.trans ω) :=
    isReverseNaturalLabeling_iff_isNaturalLabeling_orderDual.mp hω
  have hEq : OrderDual.toDual.trans (OrderDual.ofDual.trans ω) = ω := by ext x; rfl
  rw [orderPolytopeHStarPoly_eq_sum_linearExtension_of_orderDual hdual]
  simp_rw [hEq]

/-- For a reverse natural labeling $\omega : P \simeq \mathrm{Fin}\, n$ of a finite poset $P$,
the coefficient $h^*_k(\mathcal{O}(P))$ equals the cardinality of the subtype of linear
extensions $e : \mathrm{Fin}\, n \simeq P$ with `Order.linearExtensionAscentCount ω e = k`. -/
theorem coeff_orderPolytopeHStarPoly_of_isReverseNaturalLabeling {P : Type*} [PartialOrder P]
    [Fintype P] {n : ℕ} {ω : P ≃ Fin n} (hω : IsReverseNaturalLabeling ω) (k : ℕ) :
    (orderPolytopeHStarPoly P).coeff k =
      (Nat.card {e : Fin n ≃ P //
        e.IsLinearExtension ∧ linearExtensionAscentCount ω e = k} : ℝ) := by
  classical
  let _ : Fintype (Fin n ≃ P) := Fintype.ofFinite (Fin n ≃ P)
  rw [orderPolytopeHStarPoly_eq_sum_linearExtension_of_isReverseNaturalLabeling hω,
    Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  refine congrArg Finset.card (Finset.ext fun e ↦ ?_)
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_univ,
    true_and, eq_comm]

end DualAndReverseLabeling

/-! ### Benchmark on the four-element diamond poset $\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$ -/

section Benchmark

private def diamondRevLabeling : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := ⟨3 - (2 * p.1.val + p.2.val), by omega⟩
  invFun k := (⟨(3 - k.val) / 2, by omega⟩, ⟨(3 - k.val) % 2, by omega⟩)
  left_inv p := by rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; ext <;> dsimp only <;> omega
  right_inv k := by rcases k with ⟨v, hv⟩; ext; dsimp only; omega

private lemma isReverseNaturalLabeling_diamondRevLabeling :
    IsReverseNaturalLabeling diamondRevLabeling := by
  rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ hlt
  rcases Prod.lt_iff.mp hlt with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' : a₁ < a₂ := ha
    have hb' : b₁ ≤ b₂ := hb
    simp only [diamondRevLabeling, Equiv.coe_fn_mk, Fin.lt_def]
    omega
  · have ha' : a₁ ≤ a₂ := ha
    have hb' : b₁ < b₂ := hb
    simp only [diamondRevLabeling, Equiv.coe_fn_mk, Fin.lt_def]
    omega

/-- Non-vacuity witness for `Order.IsReverseNaturalLabeling` and
`Order.linearExtensionAscentCount` on the four-element diamond poset
$\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$: its canonical reverse natural labeling admits a
linear extension with ascent count $1$. -/
theorem exists_isReverseNaturalLabeling_and_ascentCount_one :
    ∃ (ω : Fin 2 × Fin 2 ≃ Fin 4) (e : Fin 4 ≃ Fin 2 × Fin 2),
      IsReverseNaturalLabeling ω ∧ e.IsLinearExtension ∧ linearExtensionAscentCount ω e = 1 := by
  let σ : Equiv.Perm (Fin 4) := Fin.revPerm * Equiv.swap 1 2
  let e : Fin 4 ≃ Fin 2 × Fin 2 := σ.trans diamondRevLabeling.symm
  refine ⟨diamondRevLabeling, e, isReverseNaturalLabeling_diamondRevLabeling, ?_, ?_⟩
  · intro i j hij
    revert i j hij
    decide
  · rw [linearExtensionAscentCount_succ]
    have hEq :
        (fun i : Fin 3 ↦ diamondRevLabeling (e i.castSucc) < diamondRevLabeling (e i.succ)) =
          fun i : Fin 3 ↦ σ i.castSucc < σ i.succ := by
      funext i; simp [e]
    simp_rw [hEq]
    decide

/-- Concrete evaluation on the four-element diamond poset
$\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$: its $h^*$-polynomial is $1 + X$. -/
theorem orderPolytopeHStarPoly_fin_two_prod :
    orderPolytopeHStarPoly (Fin 2 × Fin 2) = 1 + Polynomial.X := by
  have hcard : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
  have hc0 : (orderPolytopeHStarPoly (Fin 2 × Fin 2)).coeff 0 = 1 :=
    coeff_zero_orderPolytopeHStarPoly (Fin 2 × Fin 2)
  have hsum : ∑ i ∈ Finset.range 5, (orderPolytopeHStarPoly (Fin 2 × Fin 2)).coeff i = 2 := by
    have hdeg : (orderPolytopeHStarPoly (Fin 2 × Fin 2)).natDegree < 5 := by
      have hle := natDegree_orderPolytopeHStarPoly_le (Fin 2 × Fin 2)
      omega
    have hev := Polynomial.eval_eq_sum_range' hdeg (1 : ℝ)
    simp only [one_pow, mul_one] at hev
    rw [← hev, orderPolytopeHStarPoly_eval_one, linearExtensionCount_fin_two_prod]
    norm_num
  have hlat1 : orderPolytopeLatticeCount (Fin 2 × Fin 2) 1 = 6 := by
    let equivMono : (Fin 2 × Fin 2 →o Fin 2) ≃ {f : Fin 2 × Fin 2 → Fin 2 // Monotone f} :=
      { toFun := fun f ↦ ⟨f.1, f.2⟩
        invFun := fun f ↦ ⟨f.1, f.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [orderPolytopeLatticeCount_def,
      Nat.card_congr ((orderPolytopeLatticeEquivOrderHom (Fin 2 × Fin 2) 1).trans equivMono),
      Nat.card_eq_fintype_card]
    decide
  have hc1 : (orderPolytopeHStarPoly (Fin 2 × Fin 2)).coeff 1 = 1 := by
    have hehr := eval_nat_orderPolytopeEhrhartPoly (Fin 2 × Fin 2) 1
    rw [hlat1, eval_orderPolytopeEhrhartPoly_eq_sum_choose, hcard] at hehr
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hehr
    have hr0 : Ring.choose (((1 : ℕ) : ℝ) + ((4 - 0 : ℕ) : ℝ)) 4 = 5 := by
      rw [show (((1 : ℕ) : ℝ) + ((4 - 0 : ℕ) : ℝ)) = ((5 : ℕ) : ℝ) by norm_num,
        Ring.choose_natCast]
      norm_num
    have hr1 : Ring.choose (((1 : ℕ) : ℝ) + ((4 - 1 : ℕ) : ℝ)) 4 = 1 := by
      rw [show (((1 : ℕ) : ℝ) + ((4 - 1 : ℕ) : ℝ)) = ((4 : ℕ) : ℝ) by norm_num,
        Ring.choose_natCast]
      norm_num
    have hr2 : Ring.choose (((1 : ℕ) : ℝ) + ((4 - 2 : ℕ) : ℝ)) 4 = 0 := by
      rw [show (((1 : ℕ) : ℝ) + ((4 - 2 : ℕ) : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
        Ring.choose_natCast, show Nat.choose 3 4 = 0 by decide, Nat.cast_zero]
    have hr3 : Ring.choose (((1 : ℕ) : ℝ) + ((4 - 3 : ℕ) : ℝ)) 4 = 0 := by
      rw [show (((1 : ℕ) : ℝ) + ((4 - 3 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
        Ring.choose_natCast, show Nat.choose 2 4 = 0 by decide, Nat.cast_zero]
    have hr4 : Ring.choose (((1 : ℕ) : ℝ) + ((4 - 4 : ℕ) : ℝ)) 4 = 0 := by
      rw [show (((1 : ℕ) : ℝ) + ((4 - 4 : ℕ) : ℝ)) = ((1 : ℕ) : ℝ) by norm_num,
        Ring.choose_natCast, show Nat.choose 1 4 = 0 by decide, Nat.cast_zero]
    rw [hr0, hr1, hr2, hr3, hr4, hc0] at hehr
    norm_num at hehr
    linarith
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
  have h2 := coeff_orderPolytopeHStarPoly_nonneg (Fin 2 × Fin 2) 2
  have h3 := coeff_orderPolytopeHStarPoly_nonneg (Fin 2 × Fin 2) 3
  have h4 := coeff_orderPolytopeHStarPoly_nonneg (Fin 2 × Fin 2) 4
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
  rcases k with _ | _ | _ | _ | _ | k
  · simp [hc0]
  · simp [hc1]
  · have hc2 : (orderPolytopeHStarPoly (Fin 2 × Fin 2)).coeff 2 = 0 := by linarith
    simp [hc2]
  · have hc3 : (orderPolytopeHStarPoly (Fin 2 × Fin 2)).coeff 3 = 0 := by linarith
    simp [hc3]
  · have hc4 : (orderPolytopeHStarPoly (Fin 2 × Fin 2)).coeff 4 = 0 := by linarith
    simp [hc4]
  · have hc5 : (orderPolytopeHStarPoly (Fin 2 × Fin 2)).coeff (k + 5) = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hle := natDegree_orderPolytopeHStarPoly_le (Fin 2 × Fin 2)
      omega
    rw [hc5, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]

/-- Concrete closed form of the Ehrhart polynomial of the four-element diamond poset
$\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$:
$L_{\mathcal{O}(\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2)}(X) =
1 + \frac{7}{3} X + \frac{23}{12} X^2 + \frac{2}{3} X^3 + \frac{1}{12} X^4$. -/
theorem orderPolytopeEhrhartPoly_fin_two_prod :
    orderPolytopeEhrhartPoly (Fin 2 × Fin 2) =
      1 + Polynomial.C (7 / 3 : ℝ) * Polynomial.X +
        Polynomial.C (23 / 12 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (2 / 3 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (1 / 12 : ℝ) * Polynomial.X ^ 4 := by
  apply Polynomial.funext
  intro x
  have hcard : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
  rw [eval_orderPolytopeEhrhartPoly_eq_sum_prod, hcard, orderPolytopeHStarPoly_fin_two_prod]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Finset.prod_range_succ, Finset.prod_empty, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  norm_num [Nat.factorial]
  ring

/-- The four-element diamond poset $\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$ is
Ehrhart-positive. -/
theorem isEhrhartPositive_fin_two_prod : IsEhrhartPositive (Fin 2 × Fin 2) := by
  rw [isEhrhartPositive_iff, orderPolytopeEhrhartPoly_fin_two_prod]
  intro k
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X]
  rcases k with _ | _ | _ | _ | _ | k <;> norm_num

end Benchmark

end Order
