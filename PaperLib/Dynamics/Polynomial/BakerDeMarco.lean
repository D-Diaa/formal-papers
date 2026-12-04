module

public import PaperLib.Dynamics.Polynomial.PostcriticallyFinite
public import PaperLib.Dynamics.Polynomial.ProductMap
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Baker–DeMarco Unlikely Intersections for Common Preperiodic Points

This module develops the polynomial-to-projective rational map preperiodic bridge over arbitrary
fields, proves the preimage cardinality bound and infinitude of polynomial preperiodic loci in
degree $\ge 2$ over algebraically closed fields of characteristic zero via the algebraic
Riemann–Hurwitz formula, proves escape-radius boundedness and nonzero translation incompatibility
of preperiodic loci over $\mathbb{C}$ under standard Lean axioms, defines the canonical
Baker–DeMarco common
preperiodic finiteness property (`Dynamics.RatMap.BakerDeMarcoCommonPreperiodic`), derives its
(under standard Lean axioms) polynomial and shifted-family consequences, and establishes (Lean with
standard axioms) base-case,
finite-intersection, and degree-sharpness witnesses.

## Main declarations
- `Dynamics.RatMap.ofPoly`, `Dynamics.RatMap.evalP1_ofPoly_finite`,
  `Dynamics.RatMap.evalP1_ofPoly_infty`, `Dynamics.RatMap.singlePreperiodicSet_ofPoly`,
  `Dynamics.RatMap.singlePreperiodicSet_ofPoly_eq_iff`: embedding of nonconstant polynomials into
  $\mathrm{Rat}_{\deg f}(K)$ and exact projective preperiodic locus decomposition.
- `Polynomial.natDegree_mul_card_le_card_preimageFinsetOfFinset_add`,
  `Polynomial.exists_isFixedPt_eval_of_two_le_natDegree`,
  `Polynomial.infinite_singlePreperiodicSet`: preimage cardinality bound and infinitude of
  $\mathrm{Prep}(f)$ for $\deg f \ge 2$ over algebraically closed fields of characteristic zero.
- `Polynomial.polyEscapeRadius`, `Polynomial.two_mul_norm_le_norm_eval_of_escapeRadius`,
  `Polynomial.notMem_singlePreperiodicSet_of_escapeRadius`,
  `Polynomial.isBounded_singlePreperiodicSet_complex`,
  `Polynomial.singlePreperiodicSet_ne_add_C_complex`,
  `Polynomial.singlePreperiodicSet_add_C_ne_of_ne_complex`: escape-radius boundedness and
  shift-incompatibility of complex polynomial preperiodic loci.
- `Dynamics.RatMap.BakerDeMarcoCommonPreperiodic`,
  `Dynamics.RatMap.bakerDeMarcoCommonPreperiodic_def`,
  `Dynamics.RatMap.bakerDeMarcoCommonPreperiodic_iff`: canonical Baker–DeMarco common
  preperiodic finiteness property on $\mathbb{P}^1(K)$.
- `Dynamics.RatMap.singlePreperiodicSet_eq_of_infinite_inter`,
  `Polynomial.finite_inter_singlePreperiodicSet_of_ne`,
  `Polynomial.singlePreperiodicSet_eq_of_infinite_inter`,
  `Polynomial.infinite_inter_singlePreperiodicSet_iff_eq`,
  `Polynomial.finite_inter_singlePreperiodicSet_add_C_complex`,
  `Polynomial.finite_inter_singlePreperiodicSet_add_C_of_ne_complex`,
  `Polynomial.finite_biInter_singlePreperiodicSet_add_C_complex`: consequences in Lean with standard
  axioms under
  `BakerDeMarcoCommonPreperiodic`.
- `Polynomial.mem_singlePreperiodicSet_pow_iff`, `Polynomial.singlePreperiodicSet_X_pow_eq`,
  `Polynomial.infinite_inter_singlePreperiodicSet_X_sq_X_cube_complex`,
  `Polynomial.inter_singlePreperiodicSet_X_sq_X_sq_add_four_complex_eq_empty`,
  `Polynomial.finite_inter_singlePreperiodicSet_X_sq_X_sq_add_four_complex`,
  `Polynomial.singlePreperiodicSet_neg_X`,
  `Polynomial.two_notMem_singlePreperiodicSet_X_sq_complex`,
  `Polynomial.bakerDeMarco_degree_sharpness_neg_X_and_X_sq_complex`: proved in Lean with standard
  axioms, monomial base-case,
  disjoint quadratic shift, and degree-$1$ hypothesis-sharpness witnesses.
-/

@[expose] public section

namespace Dynamics.RatMap

open Polynomial

section PolynomialBridge

variable {K : Type*} [Field K]

/-- Every nonconstant polynomial $f \in K[X]$ ($\deg f \ge 1$) over a field $K$ forms a coprime
rational map pair $(f, 1)$ of formal degree `f.natDegree`. -/
theorem isRationalMapPair_ofPoly (f : K[X]) (hf : 1 ≤ f.natDegree) :
    IsRationalMapPair f.natDegree f 1 :=
  (isRationalMapPair_iff f.natDegree f 1).mpr
    ⟨Or.inl (fun h0 ↦ by simp [h0] at hf), by simp, isCoprime_one_right⟩

/-- Canonical embedding of a nonconstant polynomial $f \in K[X]$ ($\deg f \ge 1$) into the
projective rational map space $\mathrm{Rat}_{\deg f}(K)$ via $[f : 1]_{\deg f}$ (with $\infty$ as
its totally ramified fixed point). -/
noncomputable def ofPoly (f : K[X]) (hf : 1 ≤ f.natDegree) : RatMap f.natDegree K :=
  mkPair f 1 (isRationalMapPair_ofPoly f hf)

/-- Definitional unfolding of `Dynamics.RatMap.ofPoly`. -/
lemma ofPoly_def (f : K[X]) (hf : 1 ≤ f.natDegree) :
    ofPoly f hf = mkPair f 1 (isRationalMapPair_ofPoly f hf) :=
  rfl

/-- Projective evaluation of `Dynamics.RatMap.ofPoly` at an affine point $\iota(x) \in
\mathbb{P}^1(K)$ equals $\iota(f(x))$. -/
@[simp, grind =]
theorem evalP1_ofPoly_finite (f : K[X]) (hf : 1 ≤ f.natDegree) (x : K) :
    (ofPoly f hf).evalP1 (P1.finite x) = P1.finite (f.eval x) := by
  rw [ofPoly_def, evalP1_mkPair, Polynomial.evalP1_one_right_finite le_rfl, coe_aeval_eq_eval]

/-- Projective evaluation of `Dynamics.RatMap.ofPoly` fixes $\infty \in \mathbb{P}^1(K)$. -/
@[simp, grind =]
theorem evalP1_ofPoly_infty (f : K[X]) (hf : 1 ≤ f.natDegree) :
    (ofPoly f hf).evalP1 P1.infty = P1.infty := by
  have h1 : (1 : K[X]).coeff f.natDegree = 0 := by
    rw [coeff_one, ite_eq_right_iff]
    omega
  rw [ofPoly_def, evalP1_mkPair, Polynomial.evalP1_infty, h1, map_zero, P1.mkHom_zero_right]

/-- The $n$-th iterate of `(ofPoly f hf).evalP1` on an affine point $\iota(x) \in \mathbb{P}^1(K)$
equals $\iota((y \mapsto f(y))^{[n]}(x))$. -/
@[simp, grind =]
theorem evalP1_ofPoly_iterate_finite (f : K[X]) (hf : 1 ≤ f.natDegree) (n : ℕ) (x : K) :
    ((ofPoly f hf).evalP1)^[n] (P1.finite x) = P1.finite ((fun y : K ↦ f.eval y)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, evalP1_ofPoly_finite]

/-- The $n$-th iterate of `(ofPoly f hf).evalP1` fixes $\infty \in \mathbb{P}^1(K)$. -/
@[simp, grind =]
theorem evalP1_ofPoly_iterate_infty (f : K[X]) (hf : 1 ≤ f.natDegree) (n : ℕ) :
    ((ofPoly f hf).evalP1)^[n] P1.infty = P1.infty := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, evalP1_ofPoly_infty]

/-- An affine point $\iota(x) \in \mathbb{P}^1(K)$ is preperiodic under `(ofPoly f hf).evalP1` if
and only if $x \in K$ is preperiodic under $y \mapsto f(y)$. -/
@[grind =]
theorem mem_singlePreperiodicSet_ofPoly_finite_iff (f : K[X]) (hf : 1 ≤ f.natDegree) (x : K) :
    P1.finite x ∈ singlePreperiodicSet (ofPoly f hf).evalP1 ↔
      x ∈ singlePreperiodicSet (fun y : K ↦ f.eval y) := by
  simp only [mem_singlePreperiodicSet_iff, evalP1_ofPoly_iterate_finite, P1.finite_inj]

/-- The point at infinity $\infty \in \mathbb{P}^1(K)$ is fixed (hence preperiodic) under
`(ofPoly f hf).evalP1`. -/
theorem infty_mem_singlePreperiodicSet_ofPoly (f : K[X]) (hf : 1 ≤ f.natDegree) :
    (P1.infty : P1 K) ∈ singlePreperiodicSet (ofPoly f hf).evalP1 :=
  ⟨0, 1, Nat.zero_lt_one, by simp⟩

/-- Exact decomposition of the projective preperiodic locus of `ofPoly f hf` into the affine
preperiodic locus and $\{\infty\}$. -/
theorem singlePreperiodicSet_ofPoly (f : K[X]) (hf : 1 ≤ f.natDegree) :
    singlePreperiodicSet (ofPoly f hf).evalP1 =
      (P1.finite '' singlePreperiodicSet (fun x : K ↦ f.eval x)) ∪ {P1.infty} := by
  ext z
  cases z with
  | finite x =>
    simp
  | infty =>
    simp [infty_mem_singlePreperiodicSet_ofPoly f hf]

/-- Two nonconstant polynomials $f, g \in K[X]$ ($\deg f, \deg g \ge 1$) have the same projective
preperiodic locus on $\mathbb{P}^1(K)$ if and only if they have the same affine preperiodic locus
on $K$. -/
theorem singlePreperiodicSet_ofPoly_eq_iff {f g : K[X]}
    (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) :
    singlePreperiodicSet (ofPoly f hf).evalP1 = singlePreperiodicSet (ofPoly g hg).evalP1 ↔
      singlePreperiodicSet (fun x : K ↦ f.eval x) =
        singlePreperiodicSet (fun x : K ↦ g.eval x) := by
  constructor
  · intro h
    ext x
    rw [← mem_singlePreperiodicSet_ofPoly_finite_iff f hf x, h,
      mem_singlePreperiodicSet_ofPoly_finite_iff g hg x]
  · intro h
    rw [singlePreperiodicSet_ofPoly f hf, singlePreperiodicSet_ofPoly g hg, h]

end PolynomialBridge

end Dynamics.RatMap

namespace Polynomial

section PreimageCardAndInfinitePreperiodic

section AlgClosedFixedPoint

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field $K$, every polynomial $f \in K[X]$ of degree $\ge 2$ admits
a fixed point $x_0 \in K$ ($f(x_0) = x_0$). -/
theorem exists_isFixedPt_eval_of_two_le_natDegree {f : K[X]} (hf : 2 ≤ f.natDegree) :
    ∃ x₀ : K, f.eval x₀ = x₀ := by
  have hdeg : (f - X).natDegree = f.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (natDegree_X_le.trans_lt (by omega))
  have hne : (f - X).degree ≠ 0 := by
    rw [degree_eq_natDegree (fun h0 ↦ by simp [h0] at hdeg; omega), hdeg]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root (f - X) hne
  exact ⟨x₀, sub_eq_zero.mp (by simpa [IsRoot.def] using hx₀)⟩

end AlgClosedFixedPoint

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Over an algebraically closed field $K$ of characteristic zero, for any polynomial $f \in K[X]$
with $\deg f \ge 1$ and any finite set $S_0 \subseteq K$, the cardinality of the finite preimage
$f^{-1}_{\mathrm{fin}}(S_0)$ satisfies
$\deg(f) \cdot \#S_0 \le \#f^{-1}_{\mathrm{fin}}(S_0) + (\deg(f) - 1)$. -/
theorem natDegree_mul_card_le_card_preimageFinsetOfFinset_add [DecidableEq K] {f : K[X]}
    (hf : 1 ≤ f.natDegree) (S₀ : Finset K) :
    f.natDegree * S₀.card ≤ (f.preimageFinsetOfFinset S₀).card + (f.natDegree - 1) := by
  have hsplit : ∑ x ∈ f.preimageFinsetOfFinset S₀, (f.localDegree x - 1) =
      ∑ c ∈ f.criticalPreimageFinset S₀, (f.localDegree c - 1) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro c hc
      exact (mem_preimageFinsetOfFinset hf).mpr ((mem_criticalPreimageFinset hf).mp hc).2
    · intro x hx hnot
      by_cases hcrit : x ∈ f.criticalPoints
      · exact absurd ((mem_criticalPreimageFinset hf).mpr
          ⟨hcrit, (mem_preimageFinsetOfFinset hf).mp hx⟩) hnot
      · rw [(localDegree_eq_one_iff_notMem_criticalPoints hf x).mpr hcrit, Nat.sub_self]
  have hsum : ∑ x ∈ f.preimageFinsetOfFinset S₀, f.localDegree x =
      (f.preimageFinsetOfFinset S₀).card +
        ∑ x ∈ f.preimageFinsetOfFinset S₀, (f.localDegree x - 1) := by
    have h1 : ∀ x ∈ f.preimageFinsetOfFinset S₀, f.localDegree x = 1 + (f.localDegree x - 1) := by
      intro x _
      have := one_le_localDegree hf x
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hrh := sum_localDegree_sub_one_criticalPreimageFinset_le hf S₀
  have hdeg := sum_localDegree_preimageFinsetOfFinset hf S₀
  omega

/-- Over an algebraically closed field $K$ of characteristic zero, every polynomial $f \in K[X]$
of degree $\ge 2$ has at least two distinct fixed points if some fixed point $c_0$ is totally
ramified ($\mathrm{ord}_f(c_0) = \deg f$). -/
private lemma exists_ne_isFixedPt_of_preimageFinset_eq_singleton [DecidableEq K] {f : K[X]}
    (hf : 2 ≤ f.natDegree) {c₀ : K} (hfix : f.eval c₀ = c₀)
    (hpre : f.preimageFinset c₀ = {c₀}) :
    ∃ x₁ : K, x₁ ≠ c₀ ∧ f.eval x₁ = x₁ := by
  have hf1 : 1 ≤ f.natDegree := by omega
  have hord : f.localDegree c₀ = f.natDegree := by
    have hsum := sum_localDegree_preimage_eq_natDegree hf1 c₀
    simpa [hpre] using hsum
  have hdvd : (X - C c₀) ^ f.natDegree ∣ f - C c₀ := by
    rw [← hord, localDegree_def, hfix]
    exact pow_rootMultiplicity_dvd (f - C c₀) c₀
  obtain ⟨q, hq⟩ := hdvd
  have hf_sub_ne : f - C c₀ ≠ 0 := sub_C_ne_zero_of_one_le_natDegree hf1 c₀
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hf_sub_ne)
  have hp_ne : (X - C c₀ : K[X]) ^ f.natDegree ≠ 0 :=
    pow_ne_zero _ (X_sub_C_ne_zero c₀)
  have hdeg_eq : (f - C c₀).natDegree = f.natDegree + q.natDegree := by
    rw [hq, natDegree_mul hp_ne hq_ne, natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [natDegree_sub_C] at hdeg_eq
  have hq_deg : q.natDegree = 0 := by omega
  obtain ⟨a, ha⟩ := natDegree_eq_zero.mp hq_deg
  subst ha
  have ha_ne : a ≠ 0 := fun h0 ↦ hq_ne (by simp [h0])
  have hdeg_poly : (C a * X ^ (f.natDegree - 1) - 1).natDegree = f.natDegree - 1 := by
    rw [← C_1, natDegree_sub_C, natDegree_C_mul_X_pow _ _ ha_ne]
  have hdeg_ne : (C a * X ^ (f.natDegree - 1) - 1).degree ≠ 0 := by
    rw [degree_eq_natDegree (fun h0 ↦ by simp [h0] at hdeg_poly; omega), hdeg_poly]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (C a * X ^ (f.natDegree - 1) - 1) hdeg_ne
  have hay : a * y ^ (f.natDegree - 1) = 1 :=
    sub_eq_zero.mp (by simpa [IsRoot.def] using hy)
  have hy_ne : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), mul_zero] at hay
    exact zero_ne_one hay
  refine ⟨c₀ + y, fun h ↦ hy_ne (add_eq_left.mp h), ?_⟩
  have hfeval : f.eval (c₀ + y) - c₀ = y ^ f.natDegree * a := by
    have h1 := congrArg (eval (c₀ + y)) hq
    simpa [eval_sub, eval_mul, eval_pow, eval_C, eval_X, add_sub_cancel_left] using h1
  have hpow : y ^ f.natDegree * a = y := by
    set m : ℕ := f.natDegree - 1
    have hd : f.natDegree = m + 1 := by omega
    have hay' : a * y ^ m = 1 := hay
    calc y ^ f.natDegree * a
        = y * (a * y ^ m) := by rw [hd, pow_succ]; ring
      _ = y * 1 := by rw [hay']
      _ = y := mul_one y
  linear_combination hfeval + hpow

/-- Over an algebraically closed field $K$ of characteristic zero, the preperiodic locus
`Dynamics.singlePreperiodicSet` of any polynomial $f \in K[X]$ of degree $\ge 2$ is infinite. -/
theorem infinite_singlePreperiodicSet {f : K[X]} (hf : 2 ≤ f.natDegree) :
    (Dynamics.singlePreperiodicSet (fun x : K ↦ f.eval x)).Infinite := by
  classical
  intro hfin
  set S₀ : Finset K := hfin.toFinset
  have hf1 : 1 ≤ f.natDegree := by omega
  obtain ⟨x₀, hx₀⟩ := exists_isFixedPt_eval_of_two_le_natDegree hf
  have hx₀_mem : x₀ ∈ S₀ :=
    hfin.mem_toFinset.mpr (Dynamics.fixedPoints_subset_singlePreperiodicSet _ hx₀)
  have hpre_eq : f.preimageFinsetOfFinset S₀ = S₀ := by
    ext x
    rw [mem_preimageFinsetOfFinset hf1, hfin.mem_toFinset, hfin.mem_toFinset,
      Dynamics.mem_singlePreperiodicSet_apply_iff]
  have hineq := natDegree_mul_card_le_card_preimageFinsetOfFinset_add hf1 S₀
  rw [hpre_eq] at hineq
  have hcard1 : S₀.card = 1 := by
    have hpos : 1 ≤ S₀.card := Finset.one_le_card.mpr ⟨x₀, hx₀_mem⟩
    set m : ℕ := f.natDegree - 1
    have hdm : f.natDegree = m + 1 := by omega
    have hm1 : 1 ≤ m := by omega
    rw [hdm] at hineq
    nlinarith
  have hS₀_eq : S₀ = {x₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀_mem, fun y hy ↦
      Finset.card_le_one_iff.mp hcard1.le hy hx₀_mem⟩
  have hpre_x₀ : f.preimageFinset x₀ = {x₀} := by
    simpa [hS₀_eq, preimageFinsetOfFinset_def] using hpre_eq
  obtain ⟨x₁, hx₁_ne, hx₁_fix⟩ :=
    exists_ne_isFixedPt_of_preimageFinset_eq_singleton hf hx₀ hpre_x₀
  have hx₁_mem : x₁ ∈ S₀ :=
    hfin.mem_toFinset.mpr (Dynamics.fixedPoints_subset_singlePreperiodicSet _ hx₁_fix)
  rw [hS₀_eq, Finset.mem_singleton] at hx₁_mem
  exact hx₁_ne hx₁_mem

end PreimageCardAndInfinitePreperiodic

end Polynomial

namespace Polynomial

section EscapeRadiusAndShiftIncompatibility

/-- Escape radius $R_f := \max\bigl(2, (2 + \sum_{i < \deg f} \|f_i\|) / \|\mathrm{lc}(f)\| +
1\bigr)$ for a complex polynomial $f \in \mathbb{C}[X]$. -/
noncomputable def polyEscapeRadius (f : ℂ[X]) : ℝ :=
  max 2 ((2 + ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖) / ‖f.leadingCoeff‖ + 1)

/-- Definitional unfolding of `Polynomial.polyEscapeRadius`. -/
lemma polyEscapeRadius_def (f : ℂ[X]) :
    f.polyEscapeRadius =
      max 2 ((2 + ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖) / ‖f.leadingCoeff‖ + 1) := rfl

/-- The escape radius of any complex polynomial is at least $2$. -/
lemma two_le_escapeRadius (f : ℂ[X]) : 2 ≤ f.polyEscapeRadius :=
  le_max_left _ _

/-- For $f \in \mathbb{C}[X]$ of degree $\ge 2$ and $z \in \mathbb{C}$ with
$\|z\| \ge R_f$, evaluating $f$ at $z$ satisfies $2 \|z\| \le \|f(z)\|$. -/
theorem two_mul_norm_le_norm_eval_of_escapeRadius {f : ℂ[X]} (hf : 2 ≤ f.natDegree) {z : ℂ}
    (hz : f.polyEscapeRadius ≤ ‖z‖) :
    2 * ‖z‖ ≤ ‖f.eval z‖ := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  set d : ℕ := f.natDegree
  have hlc_pos : 0 < ‖f.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hf_ne)
  have hz2 : (2 : ℝ) ≤ ‖z‖ := (two_le_escapeRadius f).trans hz
  have hz1 : (1 : ℝ) ≤ ‖z‖ := by linarith
  have hz0 : (0 : ℝ) ≤ ‖z‖ := by linarith
  have hR : (2 + ∑ i ∈ Finset.range d, ‖f.coeff i‖) / ‖f.leadingCoeff‖ + 1 ≤ ‖z‖ :=
    (le_max_right 2 _).trans hz
  have hmul_lc : 2 + ∑ i ∈ Finset.range d, ‖f.coeff i‖ ≤ ‖f.leadingCoeff‖ * ‖z‖ := by
    have hlt : (2 + ∑ i ∈ Finset.range d, ‖f.coeff i‖) / ‖f.leadingCoeff‖ ≤ ‖z‖ := by linarith
    rw [div_le_iff₀ hlc_pos, mul_comm] at hlt
    exact hlt
  have hsplit : f.eval z =
      f.leadingCoeff * z ^ d + ∑ i ∈ Finset.range d, f.coeff i * z ^ i := by
    rw [f.eval_eq_sum_range, Finset.sum_range_succ, add_comm, coeff_natDegree]
  have htail : ‖∑ i ∈ Finset.range d, f.coeff i * z ^ i‖ ≤
      (∑ i ∈ Finset.range d, ‖f.coeff i‖) * ‖z‖ ^ (d - 1) := by
    calc ‖∑ i ∈ Finset.range d, f.coeff i * z ^ i‖
        ≤ ∑ i ∈ Finset.range d, ‖f.coeff i * z ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range d, ‖f.coeff i‖ * ‖z‖ ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_pow]
      _ ≤ ∑ i ∈ Finset.range d, ‖f.coeff i‖ * ‖z‖ ^ (d - 1) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ d - 1 := by
          have hi_lt : i < d := Finset.mem_range.mp hi
          omega
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hi_le) (norm_nonneg _)
      _ = (∑ i ∈ Finset.range d, ‖f.coeff i‖) * ‖z‖ ^ (d - 1) := by rw [← Finset.sum_mul]
  have hhead : ‖f.leadingCoeff * z ^ d‖ = ‖f.leadingCoeff‖ * ‖z‖ ^ d := by
    rw [norm_mul, norm_pow]
  have hpow_split : ‖z‖ ^ d = ‖z‖ ^ (d - 1) * ‖z‖ := by
    have hd : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd, pow_succ]
  have hpow_ge : ‖z‖ ≤ ‖z‖ ^ (d - 1) := by
    have hd1 : 1 ≤ d - 1 := by omega
    simpa using pow_le_pow_right₀ hz1 hd1
  have hdiff : ‖f.leadingCoeff * z ^ d‖ - ‖∑ i ∈ Finset.range d, f.coeff i * z ^ i‖ ≤
      ‖f.eval z‖ := by
    have htri := norm_sub_norm_le (f.leadingCoeff * z ^ d)
      (-(∑ i ∈ Finset.range d, f.coeff i * z ^ i))
    rw [norm_neg, sub_neg_eq_add, ← hsplit] at htri
    exact htri
  calc 2 * ‖z‖
      ≤ 2 * ‖z‖ ^ (d - 1) := by nlinarith
    _ ≤ (‖f.leadingCoeff‖ * ‖z‖ - ∑ i ∈ Finset.range d, ‖f.coeff i‖) * ‖z‖ ^ (d - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hz0 _)
    _ = ‖f.leadingCoeff‖ * ‖z‖ ^ d -
          (∑ i ∈ Finset.range d, ‖f.coeff i‖) * ‖z‖ ^ (d - 1) := by
        rw [sub_mul, mul_assoc, mul_comm ‖z‖ (‖z‖ ^ (d - 1)), ← hpow_split]
    _ ≤ ‖f.leadingCoeff * z ^ d‖ - ‖∑ i ∈ Finset.range d, f.coeff i * z ^ i‖ := by
        linarith
    _ ≤ ‖f.eval z‖ := hdiff

/-- Every complex number $z \in \mathbb{C}$ with $\|z\| \ge R_f$ escapes to infinity under
iteration of $f$ ($\deg f \ge 2$), hence is not preperiodic. -/
theorem notMem_singlePreperiodicSet_of_escapeRadius {f : ℂ[X]} (hf : 2 ≤ f.natDegree) {z : ℂ}
    (hz : f.polyEscapeRadius ≤ ‖z‖) :
    z ∉ Dynamics.singlePreperiodicSet (fun w : ℂ ↦ f.eval w) := by
  have hge : ∀ n : ℕ, f.polyEscapeRadius ≤ ‖(fun w : ℂ ↦ f.eval w)^[n] z‖ := by
    intro n
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hstep := two_mul_norm_le_norm_eval_of_escapeRadius hf ih
      have hR2 := two_le_escapeRadius f
      linarith
  have hmono : StrictMono (fun n : ℕ ↦ ‖(fun w : ℂ ↦ f.eval w)^[n] z‖) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [Function.iterate_succ_apply']
    have hn := hge n
    have hstep := two_mul_norm_le_norm_eval_of_escapeRadius hf hn
    have hR2 := two_le_escapeRadius f
    linarith
  rintro ⟨m, n, hmn, hEq⟩
  exact (hmono hmn).ne (congrArg norm hEq)

/-- For every complex polynomial $f \in \mathbb{C}[X]$ of degree $\ge 2$, the preperiodic locus
`Dynamics.singlePreperiodicSet` of $z \mapsto f(z)$ is bounded in $\mathbb{C}$. -/
theorem isBounded_singlePreperiodicSet_complex {f : ℂ[X]} (hf : 2 ≤ f.natDegree) :
    Bornology.IsBounded (Dynamics.singlePreperiodicSet (fun z : ℂ ↦ f.eval z)) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨f.polyEscapeRadius, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hgt
  exact notMem_singlePreperiodicSet_of_escapeRadius hf hgt.le hz

/-- Over $\mathbb{C}$, for any polynomial $f \in \mathbb{C}[X]$ of degree $\ge 2$ and any nonzero
constant $c \in \mathbb{C} \setminus \{0\}$, the preperiodic loci of $f$ and $f + C(c)$ are
distinct. -/
theorem singlePreperiodicSet_ne_add_C_complex {f : ℂ[X]} (hf : 2 ≤ f.natDegree) {c : ℂ}
    (hc : c ≠ 0) :
    Dynamics.singlePreperiodicSet (fun z : ℂ ↦ f.eval z) ≠
      Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (f + C c).eval z) := by
  set S : Set ℂ := Dynamics.singlePreperiodicSet (fun z : ℂ ↦ f.eval z)
  obtain ⟨z₀, hz₀_fix⟩ := exists_isFixedPt_eval_of_two_le_natDegree hf
  have hz₀ : z₀ ∈ S := Dynamics.fixedPoints_subset_singlePreperiodicSet _ hz₀_fix
  obtain ⟨B, hB⟩ :=
    (Metric.isBounded_iff_subset_closedBall 0).mp (isBounded_singlePreperiodicSet_complex hf)
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨N, hN⟩ := exists_nat_gt ((max B 0 + ‖z₀‖ + 1) / ‖c‖)
  have hnot_all : ¬ ∀ n : ℕ, z₀ + (n : ℂ) * c ∈ S := by
    intro hall
    have hmem : z₀ + (N : ℂ) * c ∈ Metric.closedBall (0 : ℂ) B := hB (hall N)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have htri : ‖(N : ℂ) * c‖ - ‖z₀‖ ≤ ‖z₀ + (N : ℂ) * c‖ := by
      have h1 := norm_sub_norm_le ((N : ℂ) * c) (-z₀)
      simpa [sub_neg_eq_add, add_comm] using h1
    rw [norm_mul, Complex.norm_natCast] at htri
    have hmul : max B 0 + ‖z₀‖ + 1 < (N : ℝ) * ‖c‖ := (div_lt_iff₀ hc_pos).mp hN
    have hBle : B ≤ max B 0 := le_max_left B 0
    linarith
  have hex_step : ∃ q ∈ S, q + c ∉ S := by
    by_contra! hclosed
    refine hnot_all fun n ↦ ?_
    induction n with
    | zero => simpa using hz₀
    | succ n ih =>
      have hstep := hclosed (z₀ + (n : ℂ) * c) ih
      push_cast
      have heq : z₀ + ((n : ℂ) + 1) * c = (z₀ + (n : ℂ) * c) + c := by ring
      rwa [heq]
  obtain ⟨q, hq_mem, hqc_notMem⟩ := hex_step
  have hdeg_fq : (f - C q).degree ≠ 0 := by
    have hd : (f - C q).natDegree = f.natDegree := natDegree_sub_C
    rw [degree_eq_natDegree (fun h0 ↦ by simp [h0] at hd; omega), hd]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨p, hp_root⟩ := IsAlgClosed.exists_root (f - C q) hdeg_fq
  have hp_eval : f.eval p = q := sub_eq_zero.mp (by simpa [IsRoot.def] using hp_root)
  have hp_mem : p ∈ S := by
    rw [← Dynamics.mem_singlePreperiodicSet_apply_iff (f := fun z : ℂ ↦ f.eval z), hp_eval]
    exact hq_mem
  intro hEq
  have hp_mem' : p ∈ Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (f + C c).eval z) := hEq ▸ hp_mem
  have himg : (f + C c).eval p ∈ Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (f + C c).eval z) :=
    Dynamics.mapsTo_singlePreperiodicSet _ hp_mem'
  rw [eval_add, eval_C, hp_eval, ← hEq] at himg
  exact hqc_notMem himg

/-- Over $\mathbb{C}$, for any polynomial $f \in \mathbb{C}[X]$ of degree $\ge 2$ and any two
distinct constants $c_1 \neq c_2$ in $\mathbb{C}$, the shifted polynomials $f + C(c_1)$ and
$f + C(c_2)$ have distinct preperiodic loci. -/
theorem singlePreperiodicSet_add_C_ne_of_ne_complex {f : ℂ[X]} (hf : 2 ≤ f.natDegree)
    {c₁ c₂ : ℂ} (hne : c₁ ≠ c₂) :
    Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (f + C c₁).eval z) ≠
      Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (f + C c₂).eval z) := by
  have hf₁ : 2 ≤ (f + C c₁).natDegree := by rw [natDegree_add_C]; exact hf
  have hshift : f + C c₂ = (f + C c₁) + C (c₂ - c₁) := by
    rw [add_assoc, ← C_add, add_sub_cancel]
  rw [hshift]
  exact singlePreperiodicSet_ne_add_C_complex hf₁ (sub_ne_zero.mpr hne.symm)

end EscapeRadiusAndShiftIncompatibility

end Polynomial

namespace Dynamics.RatMap

section BakerDeMarcoProperty

/-- **Baker–DeMarco common preperiodic finiteness property** over a field $K$: any two rational
maps $f \in \mathrm{Rat}_{d_1}(K)$ and $g \in \mathrm{Rat}_{d_2}(K)$ of degrees $d_1, d_2 \ge 2$
with distinct projective preperiodic loci on $\mathbb{P}^1(K)$ share only finitely many preperiodic
points (proved by M. Baker and L. DeMarco, *Duke Math. J.* **159** (2011), 1–29, Theorem 1.2 for
every algebraically closed field $K$ of characteristic zero). -/
def BakerDeMarcoCommonPreperiodic (K : Type*) [Field K] : Prop :=
  ∀ {d₁ d₂ : ℕ}, 2 ≤ d₁ → 2 ≤ d₂ → ∀ (f : RatMap d₁ K) (g : RatMap d₂ K),
    singlePreperiodicSet f.evalP1 ≠ singlePreperiodicSet g.evalP1 →
    (singlePreperiodicSet f.evalP1 ∩ singlePreperiodicSet g.evalP1).Finite

/-- Definitional unfolding of `Dynamics.RatMap.BakerDeMarcoCommonPreperiodic`. -/
lemma bakerDeMarcoCommonPreperiodic_def (K : Type*) [Field K] :
    BakerDeMarcoCommonPreperiodic K =
      (∀ {d₁ d₂ : ℕ}, 2 ≤ d₁ → 2 ≤ d₂ → ∀ (f : RatMap d₁ K) (g : RatMap d₂ K),
        singlePreperiodicSet f.evalP1 ≠ singlePreperiodicSet g.evalP1 →
        (singlePreperiodicSet f.evalP1 ∩ singlePreperiodicSet g.evalP1).Finite) :=
  rfl

/-- Equivalence characterization of `Dynamics.RatMap.BakerDeMarcoCommonPreperiodic`. -/
@[simp, grind =]
lemma bakerDeMarcoCommonPreperiodic_iff (K : Type*) [Field K] :
    BakerDeMarcoCommonPreperiodic K ↔
      ∀ {d₁ d₂ : ℕ}, 2 ≤ d₁ → 2 ≤ d₂ → ∀ (f : RatMap d₁ K) (g : RatMap d₂ K),
        singlePreperiodicSet f.evalP1 ≠ singlePreperiodicSet g.evalP1 →
        (singlePreperiodicSet f.evalP1 ∩ singlePreperiodicSet g.evalP1).Finite :=
  Iff.rfl

/-- Over any field $K$ satisfying `Dynamics.RatMap.BakerDeMarcoCommonPreperiodic K`, if
$f \in \mathrm{Rat}_{d_1}(K)$ and $g \in \mathrm{Rat}_{d_2}(K)$ ($d_1, d_2 \ge 2$) share infinitely
many preperiodic points on $\mathbb{P}^1(K)$, then their projective preperiodic loci coincide. -/
theorem singlePreperiodicSet_eq_of_infinite_inter
    {K : Type*} [Field K]
    (hbd : BakerDeMarcoCommonPreperiodic K)
    {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (f : RatMap d₁ K) (g : RatMap d₂ K)
    (hinf : (singlePreperiodicSet f.evalP1 ∩ singlePreperiodicSet g.evalP1).Infinite) :
    singlePreperiodicSet f.evalP1 = singlePreperiodicSet g.evalP1 := by
  by_contra hne
  exact hinf (hbd hd₁ hd₂ f g hne)

end BakerDeMarcoProperty

end Dynamics.RatMap

namespace Polynomial

section BakerDeMarcoCorollaries

/-- Over any field $K$ satisfying `Dynamics.RatMap.BakerDeMarcoCommonPreperiodic K`, if two
polynomials $f, g \in K[X]$ of degrees $\ge 2$ have distinct preperiodic loci on $K$, then they
share only finitely many preperiodic points. -/
theorem finite_inter_singlePreperiodicSet_of_ne
    {K : Type*} [Field K]
    (hbd : Dynamics.RatMap.BakerDeMarcoCommonPreperiodic K)
    {f g : K[X]} (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree)
    (hne : Dynamics.singlePreperiodicSet (fun x : K ↦ f.eval x) ≠
      Dynamics.singlePreperiodicSet (fun x : K ↦ g.eval x)) :
    (Dynamics.singlePreperiodicSet (fun x : K ↦ f.eval x) ∩
      Dynamics.singlePreperiodicSet (fun x : K ↦ g.eval x)).Finite := by
  have hf1 : 1 ≤ f.natDegree := by omega
  have hg1 : 1 ≤ g.natDegree := by omega
  have hne_proj :
      Dynamics.singlePreperiodicSet (Dynamics.RatMap.ofPoly f hf1).evalP1 ≠
        Dynamics.singlePreperiodicSet (Dynamics.RatMap.ofPoly g hg1).evalP1 := by
    rwa [ne_eq, Dynamics.RatMap.singlePreperiodicSet_ofPoly_eq_iff hf1 hg1]
  have hfin := hbd hf hg (Dynamics.RatMap.ofPoly f hf1) (Dynamics.RatMap.ofPoly g hg1) hne_proj
  refine (hfin.preimage P1.finite_injective.injOn).subset ?_
  rintro x ⟨hxf, hxg⟩
  exact ⟨(Dynamics.RatMap.mem_singlePreperiodicSet_ofPoly_finite_iff f hf1 x).mpr hxf,
    (Dynamics.RatMap.mem_singlePreperiodicSet_ofPoly_finite_iff g hg1 x).mpr hxg⟩

/-- Over any field $K$ satisfying `Dynamics.RatMap.BakerDeMarcoCommonPreperiodic K`, if two
polynomials $f, g \in K[X]$ of degrees $\ge 2$ share infinitely many preperiodic points on $K$, then
their preperiodic loci coincide. -/
theorem singlePreperiodicSet_eq_of_infinite_inter
    {K : Type*} [Field K]
    (hbd : Dynamics.RatMap.BakerDeMarcoCommonPreperiodic K)
    {f g : K[X]} (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree)
    (hinf : (Dynamics.singlePreperiodicSet (fun x : K ↦ f.eval x) ∩
      Dynamics.singlePreperiodicSet (fun x : K ↦ g.eval x)).Infinite) :
    Dynamics.singlePreperiodicSet (fun x : K ↦ f.eval x) =
      Dynamics.singlePreperiodicSet (fun x : K ↦ g.eval x) := by
  by_contra hne
  exact hinf (finite_inter_singlePreperiodicSet_of_ne hbd hf hg hne)

/-- Over an algebraically closed field $K$ of characteristic zero satisfying
`Dynamics.RatMap.BakerDeMarcoCommonPreperiodic K`, two polynomials $f, g \in K[X]$ of degrees
$\ge 2$ share infinitely many preperiodic points if and only if their preperiodic loci coincide. -/
theorem infinite_inter_singlePreperiodicSet_iff_eq
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (hbd : Dynamics.RatMap.BakerDeMarcoCommonPreperiodic K)
    {f g : K[X]} (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree) :
    (Dynamics.singlePreperiodicSet (fun x : K ↦ f.eval x) ∩
      Dynamics.singlePreperiodicSet (fun x : K ↦ g.eval x)).Infinite ↔
      Dynamics.singlePreperiodicSet (fun x : K ↦ f.eval x) =
        Dynamics.singlePreperiodicSet (fun x : K ↦ g.eval x) := by
  refine ⟨singlePreperiodicSet_eq_of_infinite_inter hbd hf hg, fun hEq ↦ ?_⟩
  rw [← hEq, Set.inter_self]
  exact infinite_singlePreperiodicSet hf

/-- Over $\mathbb{C}$, assuming `Dynamics.RatMap.BakerDeMarcoCommonPreperiodic ℂ`, for any
polynomial $f \in \mathbb{C}[X]$ of degree $\ge 2$ and any nonzero constant $c \in \mathbb{C}
\setminus \{0\}$, the polynomials $f$ and $f + C(c)$ share only finitely many complex preperiodic
points. -/
theorem finite_inter_singlePreperiodicSet_add_C_complex
    (hbd : Dynamics.RatMap.BakerDeMarcoCommonPreperiodic ℂ)
    {f : ℂ[X]} (hf : 2 ≤ f.natDegree) {c : ℂ} (hc : c ≠ 0) :
    (Dynamics.singlePreperiodicSet (fun z : ℂ ↦ f.eval z) ∩
      Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (f + C c).eval z)).Finite := by
  have hg : 2 ≤ (f + C c).natDegree := by
    rw [natDegree_add_C]
    exact hf
  exact finite_inter_singlePreperiodicSet_of_ne hbd hf hg
    (singlePreperiodicSet_ne_add_C_complex hf hc)

/-- Over $\mathbb{C}$, assuming `Dynamics.RatMap.BakerDeMarcoCommonPreperiodic ℂ`, for any
polynomial $f \in \mathbb{C}[X]$ of degree $\ge 2$ and any two distinct constants $c_1 \neq c_2$
in $\mathbb{C}$, the shifted polynomials $f + C(c_1)$ and $f + C(c_2)$ share only finitely many
complex preperiodic points. -/
theorem finite_inter_singlePreperiodicSet_add_C_of_ne_complex
    (hbd : Dynamics.RatMap.BakerDeMarcoCommonPreperiodic ℂ)
    {f : ℂ[X]} (hf : 2 ≤ f.natDegree) {c₁ c₂ : ℂ} (hne : c₁ ≠ c₂) :
    (Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (f + C c₁).eval z) ∩
      Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (f + C c₂).eval z)).Finite := by
  have hf₁ : 2 ≤ (f + C c₁).natDegree := by rw [natDegree_add_C]; exact hf
  have hshift : f + C c₂ = (f + C c₁) + C (c₂ - c₁) := by
    rw [add_assoc, ← C_add, add_sub_cancel]
  rw [hshift]
  exact finite_inter_singlePreperiodicSet_add_C_complex hbd hf₁ (sub_ne_zero.mpr hne.symm)

/-- Over $\mathbb{C}$, assuming `Dynamics.RatMap.BakerDeMarcoCommonPreperiodic ℂ`, for any
polynomial $f \in \mathbb{C}[X]$ of degree $\ge 2$, any set $s \subseteq \iota$, and any shift
family $c : \iota \to \mathbb{C}$ taking distinct values at two indices $i_1, i_2 \in s$, the
common preperiodic locus $\bigcap_{i \in s} \mathrm{Prep}(f + C(c_i))$ is finite. -/
theorem finite_biInter_singlePreperiodicSet_add_C_complex
    (hbd : Dynamics.RatMap.BakerDeMarcoCommonPreperiodic ℂ)
    {ι : Type*} {s : Set ι} {i₁ i₂ : ι} (hi₁ : i₁ ∈ s) (hi₂ : i₂ ∈ s)
    {f : ℂ[X]} (hf : 2 ≤ f.natDegree) {c : ι → ℂ} (hc : c i₁ ≠ c i₂) :
    (⋂ i ∈ s, Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (f + C (c i)).eval z)).Finite := by
  refine (finite_inter_singlePreperiodicSet_add_C_of_ne_complex hbd hf hc).subset ?_
  intro z hz
  exact ⟨Set.mem_iInter₂.mp hz i₁ hi₁, Set.mem_iInter₂.mp hz i₂ hi₂⟩

end BakerDeMarcoCorollaries

end Polynomial

namespace Polynomial

section BaseCaseAndSharpnessWitnesses

private lemma iterate_pow_apply {R : Type*} [Monoid R] (d k : ℕ) (z : R) :
    ((fun w : R ↦ w ^ d)^[k]) z = z ^ (d ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← pow_mul, pow_succ]

/-- Over an integral domain $R$, for any integer $d \ge 2$, a point $z \in R$ is preperiodic under
the $d$-th power map $w \mapsto w^d$ if and only if $z = 0$ or $z$ is a root of unity ($z^n = 1$
for some $n \ge 1$). -/
theorem mem_singlePreperiodicSet_pow_iff {R : Type*} [CommRing R] [IsDomain R]
    {d : ℕ} (hd : 2 ≤ d) (z : R) :
    z ∈ Dynamics.singlePreperiodicSet (fun w : R ↦ w ^ d) ↔
      z = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ z ^ n = 1 := by
  classical
  constructor
  · rintro ⟨m, k, hmk, hEq⟩
    by_cases hz : z = 0
    · exact Or.inl hz
    · right
      rw [iterate_pow_apply, iterate_pow_apply] at hEq
      have hsub : d ^ m < d ^ k := Nat.pow_lt_pow_right (by omega) hmk
      refine ⟨d ^ k - d ^ m, by omega, ?_⟩
      have hmul : z ^ (d ^ k - d ^ m) * z ^ (d ^ m) = 1 * z ^ (d ^ m) := by
        rw [← pow_add, Nat.sub_add_cancel hsub.le, one_mul, hEq]
      exact mul_right_cancel₀ (pow_ne_zero _ hz) hmul
  · rintro (rfl | ⟨n, hn, hzn⟩)
    · refine ⟨1, 2, by omega, ?_⟩
      rw [iterate_pow_apply, iterate_pow_apply, zero_pow (by positivity), zero_pow (by positivity)]
    · have hfin : (Set.range (fun k : ℕ ↦ ((fun w : R ↦ w ^ d)^[k]) z)).Finite := by
        have hroots : ({w : R | w ^ n = 1}).Finite := by
          have hp_ne : (X ^ n - 1 : R[X]) ≠ 0 := by
            intro h0
            have hd_eq : (X ^ n : R[X]).natDegree = (1 : R[X]).natDegree :=
              congrArg natDegree (sub_eq_zero.mp h0)
            rw [natDegree_X_pow, natDegree_one] at hd_eq
            omega
          refine ((X ^ n - 1 : R[X]).roots.toFinset.finite_toSet).subset fun w hw ↦ ?_
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def, eval_sub,
            eval_pow, eval_X, eval_one, sub_eq_zero]
          exact hw
        refine hroots.subset ?_
        rintro _ ⟨k, rfl⟩
        dsimp only
        rw [Set.mem_ofPred_eq, iterate_pow_apply, ← pow_mul, mul_comm, pow_mul, hzn, one_pow]
      exact (Dynamics.mem_singlePreperiodicSet_iff_finite_range _ z).mpr hfin

/-- Over an integral domain $R$, any two monomial power maps $X^{d_1}, X^{d_2} \in R[X]$ with
$d_1, d_2 \ge 2$ have identical preperiodic loci $\{0\} \cup \{z \in R \mid \exists n \ge 1,\,
z^n = 1\}$. -/
theorem singlePreperiodicSet_X_pow_eq {R : Type*} [CommRing R] [IsDomain R]
    {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) :
    Dynamics.singlePreperiodicSet (fun z : R ↦ (X ^ d₁ : R[X]).eval z) =
      Dynamics.singlePreperiodicSet (fun z : R ↦ (X ^ d₂ : R[X]).eval z) := by
  ext z
  simp only [eval_pow, eval_X]
  rw [mem_singlePreperiodicSet_pow_iff hd₁, mem_singlePreperiodicSet_pow_iff hd₂]

/-- Base-case (under standard Lean axioms) witness for Baker–DeMarco: over $\mathbb{C}$, the
polynomials $X^2$ and
$X^3$ have degrees $\ge 2$, share identical preperiodic loci, and their common preperiodic locus is
infinite. -/
theorem infinite_inter_singlePreperiodicSet_X_sq_X_cube_complex :
    Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (X ^ 2 : ℂ[X]).eval z) =
        Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (X ^ 3 : ℂ[X]).eval z) ∧
      (Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (X ^ 2 : ℂ[X]).eval z) ∩
        Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (X ^ 3 : ℂ[X]).eval z)).Infinite := by
  have heq : Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (X ^ 2 : ℂ[X]).eval z) =
      Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (X ^ 3 : ℂ[X]).eval z) :=
    singlePreperiodicSet_X_pow_eq (by decide) (by decide)
  refine ⟨heq, ?_⟩
  rw [← heq, Set.inter_self]
  exact infinite_singlePreperiodicSet (by simp)

private lemma norm_le_one_of_mem_singlePreperiodicSet_X_sq_complex {z : ℂ}
    (hz : z ∈ Dynamics.singlePreperiodicSet (fun w : ℂ ↦ (X ^ 2 : ℂ[X]).eval w)) :
    ‖z‖ ≤ 1 := by
  simp only [eval_pow, eval_X] at hz
  rcases (mem_singlePreperiodicSet_pow_iff (by decide : 2 ≤ 2) z).mp hz with rfl | ⟨n, hn, hzn⟩
  · simp
  · by_contra! hgt
    have hpow : 1 < ‖z‖ ^ n := one_lt_pow₀ hgt (by omega)
    have hnorm : ‖z‖ ^ n = 1 := by rw [← norm_pow, hzn, norm_one]
    linarith

private lemma notMem_singlePreperiodicSet_X_sq_add_four_of_three_le_norm {z : ℂ}
    (hz : 3 ≤ ‖z‖) :
    z ∉ Dynamics.singlePreperiodicSet (fun w : ℂ ↦ (X ^ 2 + C (4 : ℂ)).eval w) := by
  have hstep : ∀ w : ℂ, 3 ≤ ‖w‖ → ‖w‖ + 2 ≤ ‖(X ^ 2 + C (4 : ℂ)).eval w‖ := by
    intro w hw
    rw [eval_add, eval_pow, eval_X, eval_C]
    have htri : ‖w‖ ^ 2 - 4 ≤ ‖w ^ 2 + 4‖ := by
      have h1 := norm_sub_norm_le (w ^ 2) (-4 : ℂ)
      simpa [sub_neg_eq_add, norm_pow] using h1
    nlinarith
  have hge : ∀ n : ℕ, 3 ≤ ‖(fun w : ℂ ↦ (X ^ 2 + C (4 : ℂ)).eval w)^[n] z‖ := by
    intro n
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      linarith [hstep _ ih]
  have hmono : StrictMono (fun n : ℕ ↦ ‖(fun w : ℂ ↦ (X ^ 2 + C (4 : ℂ)).eval w)^[n] z‖) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [Function.iterate_succ_apply']
    linarith [hstep _ (hge n)]
  rintro ⟨m, n, hmn, hEq⟩
  exact (hmono hmn).ne (congrArg norm hEq)

/-- Under standard Lean axioms, disjoint quadratic-shift witness: over $\mathbb{C}$, the
polynomials $X^2$ and
$X^2 + 4$ have empty common preperiodic locus. -/
theorem inter_singlePreperiodicSet_X_sq_X_sq_add_four_complex_eq_empty :
    Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (X ^ 2 : ℂ[X]).eval z) ∩
      Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (X ^ 2 + C (4 : ℂ)).eval z) = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hz1 hz2
  have hle1 : ‖z‖ ≤ 1 := norm_le_one_of_mem_singlePreperiodicSet_X_sq_complex hz1
  have hstep1 : 3 ≤ ‖(X ^ 2 + C (4 : ℂ)).eval z‖ := by
    rw [eval_add, eval_pow, eval_X, eval_C]
    have htri : (4 : ℝ) - ‖z‖ ^ 2 ≤ ‖(4 : ℂ) - (-z ^ 2)‖ := by
      have h1 := norm_sub_norm_le (4 : ℂ) (-z ^ 2)
      simpa [norm_neg, norm_pow] using h1
    have hnorm : ‖(4 : ℂ) - (-z ^ 2)‖ = ‖z ^ 2 + 4‖ := by
      rw [sub_neg_eq_add, add_comm]
    have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    linarith
  have hz2' : (X ^ 2 + C (4 : ℂ)).eval z ∈
      Dynamics.singlePreperiodicSet (fun w : ℂ ↦ (X ^ 2 + C (4 : ℂ)).eval w) :=
    Dynamics.mapsTo_singlePreperiodicSet _ hz2
  exact notMem_singlePreperiodicSet_X_sq_add_four_of_three_le_norm hstep1 hz2'

/-- Under standard Lean axioms, unconditional finiteness witness: over $\mathbb{C}$, $X^2$ and
$X^2 + 4$ are degree-$2$
polynomials with distinct preperiodic loci and finite common preperiodic locus. -/
theorem finite_inter_singlePreperiodicSet_X_sq_X_sq_add_four_complex :
    (Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (X ^ 2 : ℂ[X]).eval z) ∩
      Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (X ^ 2 + C (4 : ℂ)).eval z)).Finite := by
  rw [inter_singlePreperiodicSet_X_sq_X_sq_add_four_complex_eq_empty]
  exact Set.finite_empty

/-- Over any ring $R$, the negation polynomial $-X \in R[X]$ is an involution under evaluation, so
its preperiodic locus is all of $R$. -/
theorem singlePreperiodicSet_neg_X {R : Type*} [Ring R] :
    Dynamics.singlePreperiodicSet (fun x : R ↦ (-X : R[X]).eval x) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ⟨0, 2, by decide, ?_⟩
  simp

/-- Over $\mathbb{C}$, the point $2 \in \mathbb{C}$ is not preperiodic under
$X^2 \in \mathbb{C}[X]$. -/
theorem two_notMem_singlePreperiodicSet_X_sq_complex :
    (2 : ℂ) ∉ Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (X ^ 2 : ℂ[X]).eval z) := by
  rintro ⟨m, k, hmk, hEq⟩
  simp only [eval_pow, eval_X] at hEq
  rw [iterate_pow_apply, iterate_pow_apply] at hEq
  have hnorm := congrArg norm hEq
  simp only [norm_pow, Complex.norm_ofNat] at hnorm
  have hlt : (2 : ℝ) ^ (2 ^ m) < (2 : ℝ) ^ (2 ^ k) :=
    pow_lt_pow_right₀ (by norm_num) (Nat.pow_lt_pow_right (by decide) hmk)
  exact hlt.ne hnorm

/-- **Hypothesis-sharpness counterexample to Baker–DeMarco when $\deg f = 1 < 2$**: for
$f = -X \in \mathbb{C}[X]$ ($\deg f = 1$) and $g = X^2 \in \mathbb{C}[X]$ ($\deg g = 2$), the
preperiodic loci $\mathrm{Prep}(f) = \mathbb{C}$ and $\mathrm{Prep}(g)$ are distinct, yet their
intersection $\mathrm{Prep}(f) \cap \mathrm{Prep}(g) = \mathrm{Prep}(g)$ is infinite. -/
theorem bakerDeMarco_degree_sharpness_neg_X_and_X_sq_complex :
    (-X : ℂ[X]).natDegree = 1 ∧
      (X ^ 2 : ℂ[X]).natDegree = 2 ∧
      Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (-X : ℂ[X]).eval z) ≠
        Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (X ^ 2 : ℂ[X]).eval z) ∧
      (Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (-X : ℂ[X]).eval z) ∩
        Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (X ^ 2 : ℂ[X]).eval z)).Infinite := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro hEq
    have h2 : (2 : ℂ) ∈ Dynamics.singlePreperiodicSet (fun z : ℂ ↦ (-X : ℂ[X]).eval z) := by
      rw [singlePreperiodicSet_neg_X]
      exact Set.mem_univ 2
    exact two_notMem_singlePreperiodicSet_X_sq_complex (hEq ▸ h2)
  · rw [singlePreperiodicSet_neg_X, Set.univ_inter]
    exact infinite_singlePreperiodicSet (by simp)

end BaseCaseAndSharpnessWitnesses

end Polynomial
