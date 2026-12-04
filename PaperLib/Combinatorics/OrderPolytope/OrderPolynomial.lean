module

public import PaperLib.Combinatorics.OrderPolytope.Ehrhart
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.Roots

/-!
# Order Polynomials of Finite Posets and MacMahon's Box Product Formula

This module defines Stanley's order polynomial $\Omega(P; t) \in \mathbb{Q}[X]$ of a finite
partially ordered set $P$, establishes its evaluation at natural numbers as the count of
order-preserving maps $P \to \{0, \dots, t - 1\}$, its polynomial uniqueness, degree, leading
coefficient, and functoriality under order isomorphisms and order duality, and proves MacMahon's
box product formula for products of two finite chains $\mathrm{Fin}\, m \times \mathrm{Fin}\, n$
via the row-shift bijection onto bounded rectangular semistandard Young tableaux and the
hook-content formula, together with the Catalan rising-factorial specialization at $m = 2$.

## Main declarations

- `OrderHom.instFintypeOfFintype`: noncomputable `Fintype` instance on bundled monotone maps
  `α →o β` between finite preorders without decidability assumptions.
- `Order.orderPolynomial`, `Order.orderPolynomial_def`,
  `Order.orderPolynomial_eq_sum_jordanHolderSet`,
  `Order.orderPolynomial_eq_sum_coeff_posetEulerianPolyNat`: Stanley's order polynomial
  $\Omega(P; t) \in \mathbb{Q}[X]$ and its invariance across all natural labelings $\omega$ of $P$.
- `Order.eval_natCast_succ_orderPolynomial`, `Order.eval_natCast_orderPolynomial`,
  `Order.eval_one_orderPolynomial`, `Order.eq_orderPolynomial_of_eval_natCast_pos`: evaluation of
  $\Omega(P; t)$ at nonnegative integers via lattice points and monotone maps into `Fin t`, and
  uniqueness among polynomials in $\mathbb{Q}[X]$ agreeing at all integers $t \ge 1$.
- `Order.natDegree_orderPolynomial`, `Order.leadingCoeff_orderPolynomial`,
  `Order.leadingCoeff_orderPolynomial_of_isNaturalLabeling`, `Order.orderPolynomial_congr`,
  `Order.orderPolynomial_orderDual`, `Order.orderPolynomial_fin`: degree $|P|$, leading coefficient
  $|\mathcal{L}(P, \omega)| / |P|!$, invariance under order isomorphism and `OrderDual`, and closed
  form on finite chains `Fin n`.
- `Order.orderHomProdFinEquivBoundedSSYT`, `Order.orderPolynomial_prod_fin`,
  `Order.orderPolynomial_fin_two_prod_fin`, `Order.factorial_mul_orderPolynomial_fin_two_prod_fin`,
  `Order.eval_two_orderPolynomial_fin_two_prod_fin_two`: row-shift bijection onto
  `TauCeti.BoundedSSYT (m + c) (YoungDiagram.rectangle m n)`, MacMahon's box product formula for
  `Fin m × Fin n`, Catalan specialization for `Fin 2 × Fin n`, and concrete evaluation on
  `Fin 2 × Fin 2` at $t = 2$.
-/

@[expose] public section

open scoped Polynomial

/-- Noncomputable `Fintype` instance on bundled monotone maps `α →o β` between finite preorders,
requiring no decidability assumptions on `α` or `β`. -/
noncomputable instance (priority := 90) OrderHom.instFintypeOfFintype {α β : Type*}
    [Preorder α] [Preorder β] [Fintype α] [Fintype β] : Fintype (α →o β) := by
  classical
  exact Fintype.ofInjective (DFunLike.coe : (α →o β) → (α → β)) DFunLike.coe_injective

namespace Order

/-! ### Definition and natural-labeling invariance of Stanley's order polynomial -/

section Definition

/-- Stanley's order polynomial $\Omega(P; t) \in \mathbb{Q}[X]$ of a finite partial order $P$,
defined via its canonical natural labeling as
$\frac{1}{|P|!} \sum_{\sigma \in \mathcal{L}(P, \omega)}
(X - \mathrm{des}(\sigma))^{\overline{|P|}}$. -/
noncomputable def orderPolynomial (P : Type*) [PartialOrder P] [Fintype P] : ℚ[X] :=
  ((Fintype.card P).factorial : ℚ)⁻¹ •
    ∑ σ ∈ jordanHolderSet P (naturalLabeling P),
      (ascPochhammer ℚ (Fintype.card P)).comp (Polynomial.X - Polynomial.C (σ.descentCount : ℚ))

/-- Definitional characterization of `Order.orderPolynomial`. -/
theorem orderPolynomial_def (P : Type*) [PartialOrder P] [Fintype P] :
    orderPolynomial P =
      ((Fintype.card P).factorial : ℚ)⁻¹ •
        ∑ σ ∈ jordanHolderSet P (naturalLabeling P),
          (ascPochhammer ℚ (Fintype.card P)).comp
            (Polynomial.X - Polynomial.C (σ.descentCount : ℚ)) := rfl

private lemma sum_jordanHolderSet_ascPochhammer_eq_sum_coeff {P : Type*} [LT P] {n : ℕ}
    (ω : P ≃ Fin n) :
    ∑ σ ∈ jordanHolderSet P ω,
        (ascPochhammer ℚ n).comp (Polynomial.X - Polynomial.C (σ.descentCount : ℚ)) =
      ∑ j ∈ Finset.range (n + 1),
        (((posetEulerianPolyNat P ω).coeff j : ℕ) : ℚ) •
          (ascPochhammer ℚ n).comp (Polynomial.X - Polynomial.C (j : ℚ)) := by
  have hmaps : ∀ σ ∈ jordanHolderSet P ω, σ.descentCount ∈ Finset.range (n + 1) := fun σ _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (σ.descentCount_le_pred.trans (Nat.sub_le n 1)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst :
      ∑ σ ∈ (jordanHolderSet P ω).filter (fun σ ↦ σ.descentCount = j),
          (ascPochhammer ℚ n).comp (Polynomial.X - Polynomial.C (σ.descentCount : ℚ)) =
        ∑ _σ ∈ (jordanHolderSet P ω).filter (fun σ ↦ σ.descentCount = j),
          (ascPochhammer ℚ n).comp (Polynomial.X - Polynomial.C (j : ℚ)) :=
    Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  rw [hconst, Finset.sum_const, ← coeff_posetEulerianPolyNat, ← Nat.cast_smul_eq_nsmul ℚ]

/-- For every natural labeling $\omega : P \simeq \mathrm{Fin}\, n$ of a finite partial order $P$,
`Order.orderPolynomial P` expands in terms of the coefficients of the $(P, \omega)$-Eulerian
polynomial $W_{P, \omega}$. -/
theorem orderPolynomial_eq_sum_coeff_posetEulerianPolyNat {P : Type*} [PartialOrder P] [Fintype P]
    {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) :
    orderPolynomial P =
      (n.factorial : ℚ)⁻¹ •
        ∑ j ∈ Finset.range (n + 1),
          (((posetEulerianPolyNat P ω).coeff j : ℕ) : ℚ) •
            (ascPochhammer ℚ n).comp (Polynomial.X - Polynomial.C (j : ℚ)) := by
  have hn : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
  have hpoly : posetEulerianPolyNat P (naturalLabeling P) = posetEulerianPolyNat P ω :=
    posetEulerianPolyNat_eq_of_isNaturalLabeling (isNaturalLabeling_naturalLabeling P) hω
  rw [orderPolynomial_def, sum_jordanHolderSet_ascPochhammer_eq_sum_coeff, hpoly, hn]

/-- Stanley's order polynomial $\Omega(P; t)$ equals
$\frac{1}{n!} \sum_{\sigma \in \mathcal{L}(P, \omega)} (X - \mathrm{des}(\sigma))^{\overline{n}}$
for every natural labeling $\omega : P \simeq \mathrm{Fin}\, n$ of $P$. -/
theorem orderPolynomial_eq_sum_jordanHolderSet {P : Type*} [PartialOrder P] [Fintype P]
    {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) :
    orderPolynomial P =
      (n.factorial : ℚ)⁻¹ •
        ∑ σ ∈ jordanHolderSet P ω,
          (ascPochhammer ℚ n).comp (Polynomial.X - Polynomial.C (σ.descentCount : ℚ)) := by
  rw [orderPolynomial_eq_sum_coeff_posetEulerianPolyNat hω,
    sum_jordanHolderSet_ascPochhammer_eq_sum_coeff]

end Definition

/-! ### Integer evaluations and polynomial uniqueness -/

section EvaluationAndUniqueness

private lemma eval_ascPochhammer {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    (ascPochhammer R n).eval x = ∏ i ∈ Finset.range n, (x + (i : R)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma eval_succ_comp_ascPochhammer_sub {n d : ℕ} (hd : 1 ≤ n → d < n) (k : ℕ) :
    ((ascPochhammer ℚ n).comp (Polynomial.X - Polynomial.C (d : ℚ))).eval ((k + 1 : ℕ) : ℚ) =
      (n.factorial : ℚ) * ((k + n - d).choose n : ℚ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hdn : d < n := hd hn1
    by_cases hdk : d ≤ k
    · have hsub : ((k + 1 : ℕ) : ℚ) - (d : ℚ) = (((k - d) + 1 : ℕ) : ℚ) := by
        have hnat : (k - d) + 1 + d = k + 1 := by omega
        calc
          ((k + 1 : ℕ) : ℚ) - (d : ℚ) = (((k - d) + 1 + d : ℕ) : ℚ) - (d : ℚ) := by rw [hnat]
          _ = (((k - d) + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hsub,
        ascPochhammer_nat_eq_natCast_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose,
        show k - d + n = k + n - d by omega, Nat.cast_mul]
    · rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        eval_ascPochhammer]
      have hzero_lhs :
          ∏ i ∈ Finset.range n, (((k + 1 : ℕ) : ℚ) - (d : ℚ) + (i : ℚ)) = 0 := by
        refine Finset.prod_eq_zero (i := d - (k + 1)) (Finset.mem_range.mpr (by omega)) ?_
        have hnat : (k + 1) + (d - (k + 1)) = d := by omega
        calc
          ((k + 1 : ℕ) : ℚ) - (d : ℚ) + ((d - (k + 1) : ℕ) : ℚ) =
              (((k + 1) + (d - (k + 1)) : ℕ) : ℚ) - (d : ℚ) := by push_cast; ring
          _ = 0 := by rw [hnat, sub_self]
      rw [hzero_lhs, Nat.choose_eq_zero_of_lt (by omega : k + n - d < n), Nat.cast_zero, mul_zero]

/-- Evaluating `Order.orderPolynomial P` at $k + 1$ recovers the dilated order-polytope lattice
point count `Order.orderPolytopeLatticeCount P k`. -/
theorem eval_natCast_succ_orderPolynomial (P : Type*) [PartialOrder P] [Fintype P] (k : ℕ) :
    (orderPolynomial P).eval ((k + 1 : ℕ) : ℚ) = (orderPolytopeLatticeCount P k : ℚ) := by
  set n := Fintype.card P
  rw [orderPolynomial_def, Polynomial.eval_smul, Polynomial.eval_finsetSum, smul_eq_mul,
    orderPolytopeLatticeCount_eq_sum_jordanHolderSet_choose (isNaturalLabeling_naturalLabeling P) k,
    Nat.cast_sum]
  have hsum :
      ∑ σ ∈ jordanHolderSet P (naturalLabeling P),
          ((ascPochhammer ℚ n).comp (Polynomial.X - Polynomial.C (σ.descentCount : ℚ))).eval
            ((k + 1 : ℕ) : ℚ) =
        (n.factorial : ℚ) *
          ∑ σ ∈ jordanHolderSet P (naturalLabeling P),
            ((k + n - σ.descentCount).choose n : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ eval_succ_comp_ascPochhammer_sub (fun hn1 ↦ ?_) k
    have hle := σ.descentCount_le_pred
    omega
  rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

/-- At $t = 1$, Stanley's order polynomial evaluates to $1$ for every finite partial order $P$. -/
@[simp, grind =]
theorem eval_one_orderPolynomial (P : Type*) [PartialOrder P] [Fintype P] :
    (orderPolynomial P).eval 1 = 1 := by
  simpa [orderPolytopeLatticeCount_zero] using eval_natCast_succ_orderPolynomial P 0

/-- For every natural number $t \ge 0$, evaluating `Order.orderPolynomial P` at $t$ equals the
cardinality of the set `P →o Fin t` of order-preserving maps into the $t$-element chain. -/
theorem eval_natCast_orderPolynomial (P : Type*) [PartialOrder P] [Fintype P] (t : ℕ) :
    (orderPolynomial P).eval (t : ℚ) = (Fintype.card (P →o Fin t) : ℚ) := by
  rcases t with _ | k
  · by_cases hP : IsEmpty P
    · have hcard0 : Fintype.card P = 0 := Fintype.card_eq_zero
      have hsub : Subsingleton (Equiv.Perm (Fin (Fintype.card P))) := by
        have : IsEmpty (Fin (Fintype.card P)) := by rw [hcard0]; infer_instance
        infer_instance
      have hJH : jordanHolderSet P (naturalLabeling P) = {1} := by
        ext σ
        simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim σ 1,
          fun h ↦ h ▸ one_mem_jordanHolderSet_of_isNaturalLabeling
            (isNaturalLabeling_naturalLabeling P)⟩
      have huniq : Unique (P →o Fin 0) :=
        { default := ⟨isEmptyElim, fun x ↦ isEmptyElim x⟩
          uniq := fun f ↦ DFunLike.ext _ _ fun x ↦ isEmptyElim x }
      rw [orderPolynomial_def, hJH, Finset.sum_singleton, hcard0]
      simp [Fintype.card_unique]
    · have hne : Nonempty P := not_isEmpty_iff.mp hP
      have hn1 : 1 ≤ Fintype.card P := Fintype.card_pos
      have hempty : IsEmpty (P →o Fin 0) := ⟨fun f ↦ Fin.elim0 (f hne.some)⟩
      rw [Nat.cast_zero, Fintype.card_eq_zero, Nat.cast_zero, orderPolynomial_def,
        Polynomial.eval_smul, Polynomial.eval_finsetSum, smul_eq_mul]
      suffices h0 :
          ∑ x ∈ jordanHolderSet P (naturalLabeling P),
              ((ascPochhammer ℚ (Fintype.card P)).comp
                (Polynomial.X - Polynomial.C (x.descentCount : ℚ))).eval 0 = 0 by
        rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        zero_sub, eval_ascPochhammer]
      have hdes : σ.descentCount < Fintype.card P := by
        have hle := σ.descentCount_le_pred
        omega
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hdes) (neg_add_cancel _)
  · rw [eval_natCast_succ_orderPolynomial, orderPolytopeLatticeCount_eq_card_orderHom,
      Nat.card_eq_fintype_card]

/-- Uniqueness of Stanley's order polynomial: any polynomial $q \in \mathbb{Q}[X]$ agreeing with
`Fintype.card (P →o Fin t)` at all integers $t \ge 1$ equals `Order.orderPolynomial P`. -/
theorem eq_orderPolynomial_of_eval_natCast_pos {P : Type*} [PartialOrder P] [Fintype P] {q : ℚ[X]}
    (hq : ∀ t : ℕ, 1 ≤ t → q.eval (t : ℚ) = (Fintype.card (P →o Fin t) : ℚ)) :
    q = orderPolynomial P := by
  refine Polynomial.eq_of_infinite_eval_eq q (orderPolynomial P) ?_
  have hinj : Function.Injective (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ)) := fun a b h ↦
    Nat.succ_injective (Nat.cast_injective h)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  change q.eval ((k + 1 : ℕ) : ℚ) = (orderPolynomial P).eval ((k + 1 : ℕ) : ℚ)
  rw [hq (k + 1) (Nat.succ_pos k), eval_natCast_orderPolynomial]

end EvaluationAndUniqueness

/-! ### Degree, leading coefficient, functoriality, and finite chains -/

section StructureAndFunctoriality

private lemma monic_comp_ascPochhammer_sub (n : ℕ) (c : ℚ) :
    ((ascPochhammer ℚ n).comp (Polynomial.X - Polynomial.C c)).Monic :=
  (monic_ascPochhammer ℚ n).comp (Polynomial.monic_X_sub_C c)
    (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero)

private lemma natDegree_comp_ascPochhammer_sub (n : ℕ) (c : ℚ) :
    ((ascPochhammer ℚ n).comp (Polynomial.X - Polynomial.C c)).natDegree = n := by
  rw [Polynomial.natDegree_comp, ascPochhammer_natDegree, Polynomial.natDegree_X_sub_C, mul_one]

private lemma coeff_card_orderPolynomial (P : Type*) [PartialOrder P] [Fintype P] :
    (orderPolynomial P).coeff (Fintype.card P) =
      ((jordanHolderSet P (naturalLabeling P)).card : ℚ) / ((Fintype.card P).factorial : ℚ) := by
  set n := Fintype.card P
  rw [orderPolynomial_def, AddMonoidAlgebra.coeff_smul_apply, Polynomial.finsetSum_coeff,
    smul_eq_mul]
  have h1 : ∀ σ ∈ jordanHolderSet P (naturalLabeling P),
      ((ascPochhammer ℚ n).comp
        (Polynomial.X - Polynomial.C (σ.descentCount : ℚ))).coeff n = 1 := fun σ _ ↦ by
    have hdeg := natDegree_comp_ascPochhammer_sub n (σ.descentCount : ℚ)
    have hmon := monic_comp_ascPochhammer_sub n (σ.descentCount : ℚ)
    simpa only [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] using hmon
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one, div_eq_inv_mul]

/-- The natural degree of `Order.orderPolynomial P` equals `Fintype.card P`. -/
theorem natDegree_orderPolynomial (P : Type*) [PartialOrder P] [Fintype P] :
    (orderPolynomial P).natDegree = Fintype.card P := by
  set n := Fintype.card P
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_) ?_
  · rw [orderPolynomial_def, AddMonoidAlgebra.coeff_smul_apply, Polynomial.finsetSum_coeff,
      smul_eq_mul]
    suffices h0 :
        ∑ σ ∈ jordanHolderSet P (naturalLabeling P),
            ((ascPochhammer ℚ n).comp
              (Polynomial.X - Polynomial.C (σ.descentCount : ℚ))).coeff j = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun σ _ ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rwa [natDegree_comp_ascPochhammer_sub]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_card_orderPolynomial]
    have hmem : (1 : Equiv.Perm (Fin n)) ∈ jordanHolderSet P (naturalLabeling P) :=
      one_mem_jordanHolderSet_of_isNaturalLabeling (isNaturalLabeling_naturalLabeling P)
    have hpos : 0 < (jordanHolderSet P (naturalLabeling P)).card :=
      Finset.card_pos.mpr ⟨1, hmem⟩
    exact div_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- The leading coefficient of `Order.orderPolynomial P` equals
$|\mathcal{L}(P, \omega)| / |P|!$ for its canonical natural labeling $\omega$. -/
theorem leadingCoeff_orderPolynomial (P : Type*) [PartialOrder P] [Fintype P] :
    (orderPolynomial P).leadingCoeff =
      ((jordanHolderSet P (naturalLabeling P)).card : ℚ) / ((Fintype.card P).factorial : ℚ) := by
  rw [Polynomial.leadingCoeff, natDegree_orderPolynomial, coeff_card_orderPolynomial]

/-- For every natural labeling $\omega : P \simeq \mathrm{Fin}\, n$ of a finite partial order $P$,
the leading coefficient of `Order.orderPolynomial P` equals $|\mathcal{L}(P, \omega)| / |P|!$. -/
theorem leadingCoeff_orderPolynomial_of_isNaturalLabeling {P : Type*} [PartialOrder P] [Fintype P]
    {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) :
    (orderPolynomial P).leadingCoeff =
      ((jordanHolderSet P ω).card : ℚ) / ((Fintype.card P).factorial : ℚ) := by
  have hcard : (jordanHolderSet P ω).card = (jordanHolderSet P (naturalLabeling P)).card := by
    have heval := congrArg (fun p : ℕ[X] ↦ p.eval 1)
      (posetEulerianPolyNat_eq_of_isNaturalLabeling hω (isNaturalLabeling_naturalLabeling P))
    simpa only [posetEulerianPolyNat_def, Polynomial.eval_finsetSum, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, Finset.sum_const, smul_eq_mul, mul_one] using heval
  rw [leadingCoeff_orderPolynomial, hcard]

/-- Order-isomorphic finite partial orders have identical order polynomials. -/
theorem orderPolynomial_congr {P Q : Type*} [PartialOrder P] [Fintype P] [PartialOrder Q]
    [Fintype Q] (e : P ≃o Q) : orderPolynomial P = orderPolynomial Q := by
  refine eq_orderPolynomial_of_eval_natCast_pos fun t _ ↦ ?_
  rw [eval_natCast_orderPolynomial]
  refine congrArg Nat.cast (Fintype.card_congr ?_)
  exact
    { toFun := fun f ↦ f.comp (e.symm : Q →o P)
      invFun := fun g ↦ g.comp (e : P →o Q)
      left_inv := fun f ↦ DFunLike.ext _ _ fun x ↦ by simp
      right_inv := fun g ↦ DFunLike.ext _ _ fun y ↦ by simp }

/-- Duality invariance of Stanley's order polynomial: $\Omega(P^{\mathrm{op}}; t) = \Omega(P; t)$
for every finite partial order $P$. -/
theorem orderPolynomial_orderDual (P : Type*) [PartialOrder P] [Fintype P] :
    orderPolynomial Pᵒᵈ = orderPolynomial P := by
  refine eq_orderPolynomial_of_eval_natCast_pos fun t _ ↦ ?_
  rw [eval_natCast_orderPolynomial]
  refine congrArg Nat.cast (Fintype.card_congr ?_)
  exact
    { toFun := fun f ↦
        ⟨fun p ↦ (f (OrderDual.toDual p)).rev, fun _ _ hab ↦ Fin.rev_le_rev.mpr (f.monotone hab)⟩
      invFun := fun g ↦
        ⟨fun p ↦ (g (OrderDual.ofDual p)).rev, fun _ _ hab ↦ Fin.rev_le_rev.mpr (g.monotone hab)⟩
      left_inv := fun f ↦ DFunLike.ext _ _ fun _ ↦ Fin.rev_rev _
      right_inv := fun g ↦ DFunLike.ext _ _ fun _ ↦ Fin.rev_rev _ }

private lemma strictMono_perm_fin_eq_one {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : StrictMono τ) :
    τ = 1 := by
  have hid_le : ∀ (ρ : Equiv.Perm (Fin n)), StrictMono ρ → ∀ i : Fin n, i ≤ ρ i := by
    intro ρ hρ i
    let g : ℕ → ℕ := fun k ↦ if hk : k < n then (ρ ⟨k, hk⟩ : ℕ) else k
    have hg : StrictMono g := by
      intro a b hab
      simp only [g]
      split_ifs with ha hb hb
      · exact Fin.lt_def.mp (hρ (Fin.mk_lt_mk.mpr hab))
      · exact lt_of_lt_of_le (ρ ⟨a, ha⟩).isLt (not_lt.mp hb)
      · exact absurd (hab.trans hb) ha
      · exact hab
    simpa [g, i.isLt] using hg.id_le (i : ℕ)
  have hsymm : StrictMono τ.symm := by
    intro a b hab
    by_contra hge
    have hle : τ (τ.symm b) ≤ τ (τ.symm a) := hτ.monotone (le_of_not_gt hge)
    simp only [Equiv.apply_symm_apply] at hle
    exact not_lt_of_ge hle hab
  ext i
  exact le_antisymm (by simpa using hid_le τ.symm hsymm (τ i)) (hid_le τ hτ i)

/-- The order polynomial of the $n$-element chain `Fin n` is $\frac{1}{n!} X^{\overline{n}}$. -/
theorem orderPolynomial_fin (n : ℕ) :
    orderPolynomial (Fin n) = (n.factorial : ℚ)⁻¹ • ascPochhammer ℚ n := by
  have hω : IsNaturalLabeling (Equiv.refl (Fin n)) := fun _ _ hij ↦ hij
  have hJH : jordanHolderSet (Fin n) (Equiv.refl (Fin n)) = {1} := by
    ext σ
    simp only [Finset.mem_singleton]
    refine ⟨fun hσ ↦ ?_, fun h ↦ h ▸ one_mem_jordanHolderSet_of_isNaturalLabeling hω⟩
    have hsymm : StrictMono σ.symm := fun a b hab ↦ mem_jordanHolderSet.mp hσ hab
    exact inv_eq_one.mp (strictMono_perm_fin_eq_one hsymm)
  have hdes1 : (1 : Equiv.Perm (Fin n)).descentCount = 0 := by
    rw [Equiv.Perm.descentCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rcases (Equiv.Perm.isDescentAt_iff 1 i).mp ((Equiv.Perm.mem_descentSet_iff 1 i).mp hi)
      with ⟨_, hlt⟩
    exact Nat.not_lt.mpr (Nat.le_succ (i : ℕ)) (Fin.lt_def.mp hlt)
  rw [orderPolynomial_eq_sum_jordanHolderSet hω, hJH, Finset.sum_singleton, hdes1, Nat.cast_zero,
    map_zero, sub_zero, Polynomial.comp_X]

end StructureAndFunctoriality

/-! ### MacMahon's box product formula and Catalan specialization -/

section MacMahonBox

private lemma entry_add_sub_le_of_col_le {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂) (hmem : (i₂, j) ∈ μ) :
    T i₁ j + (i₂ - i₁) ≤ T i₂ j := by
  induction i₂ with
  | zero =>
    obtain rfl : i₁ = 0 := Nat.eq_zero_of_le_zero hi
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simp
    · have hk : i₁ ≤ k := Nat.lt_succ_iff.mp hlt
      have h1 := ih hk (μ.up_left_mem k.le_succ le_rfl hmem)
      have h2 : T k j < T (k + 1) j := T.col_strict k.lt_succ_self hmem
      omega

/-- Row-shift bijection $T(i, j) = f(i, j) + i$ between order-preserving maps
$(\mathrm{Fin}\, m \times \mathrm{Fin}\, n) \to \mathrm{Fin}\, (c + 1)$ and bounded semistandard
Young tableaux of rectangular shape $(n^m)$ in the alphabet $\{0, \dots, m + c - 1\}$. -/
def orderHomProdFinEquivBoundedSSYT (m n c : ℕ) :
    ((Fin m × Fin n) →o Fin (c + 1)) ≃ TauCeti.BoundedSSYT (m + c) (YoungDiagram.rectangle m n)
  where
  toFun f :=
    ⟨{ entry i j :=
         if hi : i < m then if hj : j < n then (f (⟨i, hi⟩, ⟨j, hj⟩) : ℕ) + i else 0 else 0
       row_weak' := by
         intro i j₁ j₂ hj hcell
         obtain ⟨hi, hj₂⟩ := YoungDiagram.mem_rectangle_iff.mp hcell
         have hj₁ : j₁ < n := hj.trans hj₂
         simp only [hi, hj₁, hj₂, ↓reduceDIte]
         have hle : (f (⟨i, hi⟩, ⟨j₁, hj₁⟩) : ℕ) ≤ (f (⟨i, hi⟩, ⟨j₂, hj₂⟩) : ℕ) :=
           f.monotone ⟨le_rfl, Fin.mk_le_mk.mpr hj.le⟩
         omega
       col_strict' := by
         intro i₁ i₂ j hi hcell
         obtain ⟨hi₂, hj⟩ := YoungDiagram.mem_rectangle_iff.mp hcell
         have hi₁ : i₁ < m := hi.trans hi₂
         simp only [hi₁, hi₂, hj, ↓reduceDIte]
         have hle : (f (⟨i₁, hi₁⟩, ⟨j, hj⟩) : ℕ) ≤ (f (⟨i₂, hi₂⟩, ⟨j, hj⟩) : ℕ) :=
           f.monotone ⟨Fin.mk_le_mk.mpr hi.le, le_rfl⟩
         omega
       zeros' := by
         intro i j hnot
         rw [YoungDiagram.mem_rectangle_iff] at hnot
         split_ifs with hi hj
         · exact absurd ⟨hi, hj⟩ hnot
         · rfl
         · rfl },
     fun i j hij ↦ by
       obtain ⟨hi, hj⟩ := YoungDiagram.mem_rectangle_iff.mp hij
       change (if hi' : i < m then if hj' : j < n then (f (⟨i, hi'⟩, ⟨j, hj'⟩) : ℕ) + i
         else 0 else 0) < m + c
       simp only [hi, hj, ↓reduceDIte]
       have hf := (f (⟨i, hi⟩, ⟨j, hj⟩)).isLt
       omega⟩
  invFun T :=
    { toFun := fun p ↦
        ⟨T.1 p.1 p.2 - p.1, by
          have hi : (p.1 : ℕ) < m := p.1.isLt
          have hj : (p.2 : ℕ) < n := p.2.isLt
          have hbot_mem : (m - 1, (p.2 : ℕ)) ∈ YoungDiagram.rectangle m n :=
            YoungDiagram.mem_rectangle_iff.mpr ⟨by omega, hj⟩
          have hcol := entry_add_sub_le_of_col_le T.1 (i₁ := p.1) (by omega) hbot_mem
          have hlt : T.1 (m - 1) p.2 < m + c := T.2 (m - 1) p.2 hbot_mem
          omega⟩
      monotone' := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi, hj⟩
        simp only [Fin.le_def] at hi hj ⊢
        have hmem₂ : ((i₂ : ℕ), (j₂ : ℕ)) ∈ YoungDiagram.rectangle m n :=
          YoungDiagram.mem_rectangle_iff.mpr ⟨i₂.isLt, j₂.isLt⟩
        have hmem₁₂ : ((i₁ : ℕ), (j₂ : ℕ)) ∈ YoungDiagram.rectangle m n :=
          YoungDiagram.mem_rectangle_iff.mpr ⟨i₁.isLt, j₂.isLt⟩
        have hrow : T.1 i₁ j₁ ≤ T.1 i₁ j₂ := T.1.row_weak_of_le hj hmem₁₂
        have hcol := entry_add_sub_le_of_col_le T.1 hi hmem₂
        have hle₁ : (i₁ : ℕ) ≤ T.1 i₁ j₂ := SemistandardYoungTableau.le_entry T.1 hmem₁₂
        omega }
  left_inv f := by
    refine DFunLike.ext _ _ fun ⟨i, j⟩ ↦ Fin.ext ?_
    change ((if hi : (i : ℕ) < m then if hj : (j : ℕ) < n then
      (f (⟨i, hi⟩, ⟨j, hj⟩) : ℕ) + i else 0 else 0) - (i : ℕ)) = f (i, j)
    simp only [i.isLt, j.isLt, ↓reduceDIte, Nat.add_sub_cancel]
  right_inv T := by
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ ?_)
    change (if hi : i < m then if hj : j < n then (T.1 i j - i) + i else 0 else 0) = T.1 i j
    by_cases hij : (i, j) ∈ YoungDiagram.rectangle m n
    · obtain ⟨hi, hj⟩ := YoungDiagram.mem_rectangle_iff.mp hij
      simp only [hi, hj, ↓reduceDIte]
      have hle : i ≤ T.1 i j := SemistandardYoungTableau.le_entry T.1 hij
      omega
    · rw [T.1.zeros hij]
      rw [YoungDiagram.mem_rectangle_iff] at hij
      split_ifs with hi hj
      · exact absurd ⟨hi, hj⟩ hij
      · rfl
      · rfl

/-- Explicit entry formula for `Order.orderHomProdFinEquivBoundedSSYT`. -/
theorem orderHomProdFinEquivBoundedSSYT_apply (m n c : ℕ)
    (f : (Fin m × Fin n) →o Fin (c + 1)) (i j : ℕ) :
    (orderHomProdFinEquivBoundedSSYT m n c f).1 i j =
      if hi : i < m then if hj : j < n then (f (⟨i, hi⟩, ⟨j, hj⟩) : ℕ) + i else 0 else 0 := rfl

@[simp, grind =]
lemma orderHomProdFinEquivBoundedSSYT_apply_of_lt {m n c i j : ℕ}
    (f : (Fin m × Fin n) →o Fin (c + 1)) (hi : i < m) (hj : j < n) :
    (orderHomProdFinEquivBoundedSSYT m n c f).1 i j = (f (⟨i, hi⟩, ⟨j, hj⟩) : ℕ) + i := by
  simp [orderHomProdFinEquivBoundedSSYT_apply, hi, hj]

@[simp, grind =]
lemma orderHomProdFinEquivBoundedSSYT_symm_apply_val (m n c : ℕ)
    (T : TauCeti.BoundedSSYT (m + c) (YoungDiagram.rectangle m n)) (p : Fin m × Fin n) :
    ((orderHomProdFinEquivBoundedSSYT m n c).symm T p : ℕ) = T.1 p.1 p.2 - p.1 := rfl

private lemma hookLength_rectangle_of_lt {m n i j : ℕ} (hi : i < m) (hj : j < n) :
    (YoungDiagram.rectangle m n).hookLength (i, j) = m + n - 1 - i - j := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
  dsimp only
  rw [YoungDiagram.rowLen_rectangle, YoungDiagram.colLen_rectangle, YoungDiagram.detColProfile_def,
    ite_eq_left hi, ite_eq_left hj]
  omega

private lemma prod_hookLength_rectangle_eq (m n : ℕ) :
    ∏ x ∈ (YoungDiagram.rectangle m n).cells, (YoungDiagram.rectangle m n).hookLength x =
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n, (i + j + 1) := by
  rw [YoungDiagram.cells_rectangle, Finset.prod_product]
  have h1 :
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n,
          (YoungDiagram.rectangle m n).hookLength (i, j) =
        ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n, (m + n - 1 - i - j) :=
    Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦
      hookLength_rectangle_of_lt (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  rw [h1, ← Finset.prod_range_reflect (fun i ↦ ∏ j ∈ Finset.range n, (i + j + 1)) m]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < m := Finset.mem_range.mp hi
  rw [← Finset.prod_range_reflect (fun j ↦ (m - 1 - i) + j + 1) n]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' : j < n := Finset.mem_range.mp hj
  omega

private lemma prod_shifted_content_rectangle_eq (m n c : ℕ) :
    ∏ x ∈ (YoungDiagram.rectangle m n).cells, (m + c + x.2 - x.1) =
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n, (c + 1 + i + j) := by
  rw [YoungDiagram.cells_rectangle, Finset.prod_product,
    ← Finset.prod_range_reflect (fun i ↦ ∏ j ∈ Finset.range n, (c + 1 + i + j)) m]
  refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have hi' : i < m := Finset.mem_range.mp hi
  omega

/-- **MacMahon's box product formula** for the order polynomial of a product of two finite chains
`Fin m × Fin n`:
$\Omega(\mathrm{Fin}\, m \times \mathrm{Fin}\, n; t) =
\prod_{i=0}^{m-1} \prod_{j=0}^{n-1} \frac{X + i + j}{i + j + 1}$. -/
theorem orderPolynomial_prod_fin (m n : ℕ) :
    orderPolynomial (Fin m × Fin n) =
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n,
        ((i + j + 1 : ℚ)⁻¹ • (Polynomial.X + Polynomial.C ((i + j : ℕ) : ℚ))) := by
  symm
  refine eq_orderPolynomial_of_eval_natCast_pos fun t ht ↦ ?_
  obtain ⟨c, rfl⟩ : ∃ c, t = c + 1 := ⟨t - 1, by omega⟩
  have hcol : (YoungDiagram.rectangle m n).colLen 0 ≤ m + c :=
    (YoungDiagram.colLen_zero_rectangle_le m n).trans (Nat.le_add_right m c)
  have hcard : Fintype.card ((Fin m × Fin n) →o Fin (c + 1)) =
      Nat.card (TauCeti.BoundedSSYT (m + c) (YoungDiagram.rectangle m n)) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (orderHomProdFinEquivBoundedSSYT m n c)
  have hhc := TauCeti.card_boundedSSYT_mul_prod_hookLength hcol
  rw [← hcard, prod_hookLength_rectangle_eq, prod_shifted_content_rectangle_eq] at hhc
  have hhc_rat :
      (Fintype.card ((Fin m × Fin n) →o Fin (c + 1)) : ℚ) *
          ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n, (i + j + 1 : ℚ) =
        ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n, (((c + 1 : ℕ) : ℚ) + ((i + j : ℕ) : ℚ)) := by
    have hcast := congrArg (Nat.cast : ℕ → ℚ) hhc
    push_cast at hcast
    rw [hcast]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
  have hprod_ne : (∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n, (i + j + 1 : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    exact_mod_cast Nat.succ_ne_zero (i + j)
  rw [Polynomial.eval_prod]
  have heval :
      (∏ i ∈ Finset.range m,
          (∏ j ∈ Finset.range n,
            (i + j + 1 : ℚ)⁻¹ • (Polynomial.X + Polynomial.C ((i + j : ℕ) : ℚ))).eval
            ((c + 1 : ℕ) : ℚ)) =
        ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n,
          ((i + j + 1 : ℚ)⁻¹ * (((c + 1 : ℕ) : ℚ) + ((i + j : ℕ) : ℚ))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      smul_eq_mul]
  rw [heval]
  refine mul_right_cancel₀ hprod_ne ?_
  rw [hhc_rat, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hij_ne : (i + j + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (i + j)
  rw [mul_right_comm, inv_mul_cancel₀ hij_ne, one_mul]

private lemma ascPochhammer_eq_prod {R : Type*} [CommSemiring R] (n : ℕ) :
    ascPochhammer R n = ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (j : R)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_right, ih, Finset.prod_range_succ, Polynomial.C_eq_natCast]

/-- Specialization of MacMahon's box product formula at $m = 2$:
$\Omega(\mathrm{Fin}\, 2 \times \mathrm{Fin}\, n; t) =
\frac{1}{n!\,(n + 1)!} X^{\overline{n}} (X + 1)^{\overline{n}}$. -/
theorem orderPolynomial_fin_two_prod_fin (n : ℕ) :
    orderPolynomial (Fin 2 × Fin n) =
      ((n.factorial * (n + 1).factorial : ℕ) : ℚ)⁻¹ •
        (ascPochhammer ℚ n * (ascPochhammer ℚ n).comp (Polynomial.X + 1)) := by
  rw [orderPolynomial_prod_fin, Finset.prod_range_succ, Finset.prod_range_one]
  have hrow0 :
      ∏ j ∈ Finset.range n,
          ((0 : ℕ) + j + 1 : ℚ)⁻¹ • (Polynomial.X + Polynomial.C (((0 + j : ℕ) : ℚ))) =
        (n.factorial : ℚ)⁻¹ • ascPochhammer ℚ n := by
    have hfac0 : ∏ j ∈ Finset.range n, ((0 : ℕ) + j + 1 : ℚ) = (n.factorial : ℚ) := by
      have hcast := congrArg (Nat.cast : ℕ → ℚ) (Finset.prod_range_add_one_eq_factorial n)
      push_cast at hcast
      rw [← hcast]
      exact Finset.prod_congr rfl fun j _ ↦ by ring
    simp_rw [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib, hfac0,
      Nat.zero_add, ← ascPochhammer_eq_prod]
  have hrow1 :
      ∏ j ∈ Finset.range n,
          ((1 : ℕ) + j + 1 : ℚ)⁻¹ • (Polynomial.X + Polynomial.C (((1 + j : ℕ) : ℚ))) =
        ((n + 1).factorial : ℚ)⁻¹ • (ascPochhammer ℚ n).comp (Polynomial.X + 1) := by
    have hfac1 : ∏ j ∈ Finset.range n, ((1 : ℕ) + j + 1 : ℚ) = ((n + 1).factorial : ℚ) := by
      have hnat : ∏ j ∈ Finset.range n, (j + 2) = (n + 1).factorial := by
        have h := Finset.prod_range_add_one_eq_factorial (n + 1)
        rw [Finset.prod_range_succ', zero_add, mul_one] at h
        exact h
      have hcast := congrArg (Nat.cast : ℕ → ℚ) hnat
      push_cast at hcast
      rw [← hcast]
      exact Finset.prod_congr rfl fun j _ ↦ by ring
    have hcomp :
        (ascPochhammer ℚ n).comp (Polynomial.X + 1) =
          ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (((1 + j : ℕ) : ℚ))) := by
      rw [ascPochhammer_eq_prod, Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add, Nat.cast_one,
        map_add, map_one, add_assoc]
    simp_rw [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib, hfac1,
      ← hcomp]
  rw [hrow0, hrow1, smul_mul_smul_comm, ← mul_inv, ← Nat.cast_mul]

/-- Cleared-factorial Catalan identity for the order polynomial of `Fin 2 × Fin n`:
$(2n)!\,\Omega(\mathrm{Fin}\, 2 \times \mathrm{Fin}\, n; t) =
C_n\, X^{\overline{n}} (X + 1)^{\overline{n}}$. -/
theorem factorial_mul_orderPolynomial_fin_two_prod_fin (n : ℕ) :
    ((2 * n).factorial : ℚ) • orderPolynomial (Fin 2 × Fin n) =
      (catalan n : ℚ) • (ascPochhammer ℚ n * (ascPochhammer ℚ n).comp (Polynomial.X + 1)) := by
  have hcat_nat : (2 * n).factorial = catalan n * (n.factorial * (n + 1).factorial) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n Nat.two_pos)
    rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose,
      ← succ_mul_catalan_eq_centralBinom] at h1
    rw [← h1, Nat.factorial_succ]
    ring
  have hdenom_ne : ((n.factorial * (n + 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero n.factorial_ne_zero (n + 1).factorial_ne_zero)
  rw [orderPolynomial_fin_two_prod_fin, smul_smul, hcat_nat, Nat.cast_mul,
    mul_inv_cancel_right₀ hdenom_ne]

/-- Concrete benchmark evaluation: for the $2 \times 2$ diamond poset `Fin 2 × Fin 2`,
$\Omega(\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2; 2) = 6$, counting the $6$ upper order ideals of
`Fin 2 × Fin 2`. -/
theorem eval_two_orderPolynomial_fin_two_prod_fin_two :
    (orderPolynomial (Fin 2 × Fin 2)).eval 2 = 6 := by
  rw [orderPolynomial_fin_two_prod_fin]
  simp [ascPochhammer_succ_right, Nat.factorial]
  norm_num

end MacMahonBox

end Order
