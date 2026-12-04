module

public import PaperLib.Analysis.Polynomial.HyperbolicPolynomial.Basic

/-!
# Vieta Centroid Invariance, Markov Root Dragging, and Critical-Point Spacing

Classical inequalities governing the critical points of univariate hyperbolic polynomials in
`ℝ[X]`: Vieta's critical-point sum and centroid invariance, Vladimir Markov's root-dragging
theorem and multiplicity-preserving single-cluster shifts, extremal root-midpoint comparisons,
P. Andrews' critical-point exclusion bounds, and Marcel Riesz's minimum root-gap inequality.

## Main declarations

- `PaperLib.Polynomial.orderedMidpoint`, `PaperLib.Polynomial.orderedMidpoint_monotone`,
  `PaperLib.Polynomial.sum_criticalPoint_eq`,
  `PaperLib.Polynomial.mean_criticalPoint_eq_mean_sortedRootAsc`.
- `PaperLib.Polynomial.criticalPoint_fromRootsAsc_le_of_le`,
  `PaperLib.Polynomial.sum_criticalPoint_fromRootsAsc_sub`,
  `PaperLib.Polynomial.criticalPoint_fromRootsAsc_sub_le`,
  `PaperLib.Polynomial.criticalPoint_fromRootsAsc_lt_of_le`,
  `PaperLib.Polynomial.criticalPoint_mul_X_sub_C_pow_le_of_add`,
  `PaperLib.Polynomial.criticalPoint_mul_X_sub_C_pow_sub_le_of_add`,
  `PaperLib.Polynomial.criticalPoint_mul_X_sub_C_pow_le_of_sub`,
  `PaperLib.Polynomial.criticalPoint_mul_X_sub_C_pow_sub_le_of_sub`.
- `PaperLib.Polynomial.criticalPoint_zero_eq_orderedMidpoint_zero`,
  `PaperLib.Polynomial.criticalPoint_zero_le_orderedMidpoint_zero`,
  `PaperLib.Polynomial.criticalPoint_zero_lt_orderedMidpoint_zero`,
  `PaperLib.Polynomial.orderedMidpoint_last_le_criticalPoint_last`,
  `PaperLib.Polynomial.orderedMidpoint_last_lt_criticalPoint_last`,
  `PaperLib.Polynomial.criticalPoint_last_sub_zero_gt_orderedMidpoint`,
  `PaperLib.Polynomial.andrews_lower_bound`, `PaperLib.Polynomial.andrews_upper_bound`,
  `PaperLib.Polynomial.andrews_strict_lower_bound`,
  `PaperLib.Polynomial.andrews_strict_upper_bound`.
- `PaperLib.Polynomial.minRootGap`, `PaperLib.Polynomial.minMidpointGap`,
  `PaperLib.Polynomial.maxMidpointGap`, `PaperLib.Polynomial.minCriticalGap`,
  `PaperLib.Polynomial.maxCriticalGap`, `PaperLib.Polynomial.minRootGap_le_minMidpointGap`,
  `PaperLib.Polynomial.maxMidpointGap_le_maxRootGap`,
  `PaperLib.Polynomial.minRootGap_lt_minCriticalGap_of_isStrictlyHyperbolic`,
  `PaperLib.Polynomial.minRootGap_le_minCriticalGap`.

## References

- M. Marden, *Geometry of Polynomials*, American Mathematical Society, 1949,
  DOI: `10.1090/surv/003`.
- Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002,
  DOI: `10.1093/oso/9780198534938.001.0001`.
- J. Borcea and P. Brändén, *The Lee-Yang and Pólya-Schur programs. I. Linear operators preserving
  stability*, Inventiones mathematicae **177** (2009), no. 3, 541–569,
  DOI: `10.1007/s00222-009-0189-3`.
- D. Dimitrov, *A refinement of the Gauss-Lucas theorem*, Proceedings of the American Mathematical
  Society **126** (1998), no. 7, 2065–2070, DOI: `10.1090/s0002-9939-98-04381-0`.
-/

public section

open scoped Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Consecutive root midpoints and Vieta critical-point centroid invariance -/

section VietaAndMidpoints

variable {P : ℝ[X]}

/-- The `j`-th consecutive root midpoint `(sortedRootAsc P j + sortedRootAsc P (j + 1)) / 2`. -/
@[expose] noncomputable def orderedMidpoint (P : ℝ[X]) (j : ℕ) : ℝ :=
  (sortedRootAsc P j + sortedRootAsc P (j + 1)) / 2

lemma orderedMidpoint_def (P : ℝ[X]) (j : ℕ) :
    orderedMidpoint P j = (sortedRootAsc P j + sortedRootAsc P (j + 1)) / 2 := rfl

@[simp] lemma orderedMidpoint_C_mul {c : ℝ} (hc : c ≠ 0) (P : ℝ[X]) (j : ℕ) :
    orderedMidpoint (C c * P) j = orderedMidpoint P j := by
  simp [orderedMidpoint_def, sortedRootAsc_C_mul hc]

@[simp] lemma orderedMidpoint_neg (P : ℝ[X]) (j : ℕ) :
    orderedMidpoint (-P) j = orderedMidpoint P j := by
  simp [orderedMidpoint_def]

/-- Consecutive root midpoints of a hyperbolic polynomial are nondecreasing. -/
theorem orderedMidpoint_monotone (hP : IsHyperbolic P) {i j : ℕ} (hij : i ≤ j)
    (hj : j + 1 < P.natDegree) : orderedMidpoint P i ≤ orderedMidpoint P j := by
  have h1 := sortedRootAsc_monotone hP hij (by omega)
  have h2 := sortedRootAsc_monotone hP (Nat.add_le_add_right hij 1) hj
  simp only [orderedMidpoint_def]; linarith

private lemma fin_sum_congr {n m : ℕ} (f : ℕ → ℝ) (h : n = m) :
    ∑ i : Fin n, f i.val = ∑ j : Fin m, f j.val := by subst h; rfl

private lemma list_getD_zero_eq_getElem {l : List ℝ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by simp [List.getElem?_eq_getElem hi]

private lemma prod_X_sub_C_list_props : ∀ (l : List ℝ),
    (l.map fun a ↦ X - C a).prod.Monic ∧
    (l.map fun a ↦ X - C a).prod.natDegree = l.length ∧
    (1 ≤ l.length → (l.map fun a ↦ X - C a).prod.coeff (l.length - 1) = -l.sum)
  | [] => ⟨by simp, by simp, fun h ↦ by simp at h⟩
  | a :: t => by
    obtain ⟨hm, hd, hc⟩ := prod_X_sub_C_list_props t
    have hm' : ((a :: t).map fun r ↦ X - C r).prod.Monic := by
      simpa [List.map_cons, List.prod_cons] using (monic_X_sub_C a).mul hm
    have hd' : ((a :: t).map fun r ↦ X - C r).prod.natDegree = (a :: t).length := by
      rw [List.map_cons, List.prod_cons, natDegree_mul (X_sub_C_ne_zero a) hm.ne_zero,
        natDegree_X_sub_C, hd, List.length_cons]; omega
    refine ⟨hm', hd', fun _ ↦ ?_⟩
    rcases t with _ | ⟨b, u⟩
    · simp
    · set q := ((b :: u).map fun r ↦ X - C r).prod
      have hq_lead : q.coeff (b :: u).length = 1 := hd ▸ hm.leadingCoeff
      have hq_sub : q.coeff ((b :: u).length - 1) = -(b :: u).sum := hc (by simp)
      change ((X - C a) * q).coeff (u.length + 1) = -(a + (b :: u).sum)
      have hq_lead' : q.coeff (u.length + 1) = 1 := hq_lead
      have hq_sub' : q.coeff u.length = -(b :: u).sum := hq_sub
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, hq_sub', hq_lead']; ring

private lemma coeff_fromRootsAsc_pred {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) :
    (fromRootsAsc x).coeff (d - 1) = - ∑ i : Fin d, x i := by
  have hprod : fromRootsAsc x = ((List.ofFn x).map fun a ↦ X - C a).prod := by
    rw [fromRootsAsc_def, List.map_ofFn, List.prod_ofFn]; rfl
  rw [hprod]
  have h := (prod_X_sub_C_list_props (List.ofFn x)).2.2 (by simpa using hd)
  simpa [List.sum_ofFn] using h

/-- Vieta's critical-point sum identity: `∑_{j=0}^{d-2} ξ_j = ((d - 1)/d) ∑_{i=0}^{d-1} x_i`. -/
theorem sum_criticalPoint_eq (hP : IsHyperbolic P) (hd : 2 ≤ P.natDegree) :
    ∑ j : Fin (P.natDegree - 1), criticalPoint P j.val =
      ((P.natDegree - 1 : ℝ) / P.natDegree) * ∑ i : Fin P.natDegree, sortedRootAsc P i.val := by
  have hdP : IsHyperbolic P.derivative := hP.derivative (by omega)
  have hdeg' : P.derivative.natDegree = P.natDegree - 1 :=
    natDegree_derivative_of_isHyperbolic hP (by omega)
  have h1 : P.coeff (P.natDegree - 1) =
      - P.leadingCoeff * ∑ i : Fin P.natDegree, sortedRootAsc P i.val := by
    calc P.coeff (P.natDegree - 1)
        = (C P.leadingCoeff * fromRootsAsc (sortedRootAscTuple P)).coeff (P.natDegree - 1) := by
          rw [← eq_C_leadingCoeff_mul_fromRootsAsc_sortedRootAscTuple hP]
      _ = - P.leadingCoeff * ∑ i : Fin P.natDegree, sortedRootAsc P i.val := by
          rw [coeff_C_mul, coeff_fromRootsAsc_pred (by omega)]; simp [sortedRootAscTuple_apply]
  have h2 : P.derivative.coeff (P.natDegree - 2) =
      ((P.natDegree - 1 : ℕ) : ℝ) * P.coeff (P.natDegree - 1) := by
    have hcast : ((P.natDegree - 2 : ℕ) : ℝ) + 1 = ((P.natDegree - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show P.natDegree - 2 + 1 = P.natDegree - 1 by omega)
    rw [coeff_derivative, show P.natDegree - 2 + 1 = P.natDegree - 1 by omega, hcast]; ring
  have h3 : P.derivative.coeff (P.natDegree - 2) =
      - (P.natDegree * P.leadingCoeff) *
        ∑ j : Fin (P.natDegree - 1), criticalPoint P j.val := by
    have h4 : (fromRootsAsc (sortedRootAscTuple P.derivative)).coeff (P.natDegree - 2) =
        - ∑ j : Fin (P.natDegree - 1), criticalPoint P j.val := by
      have h5 := coeff_fromRootsAsc_pred (by rw [hdeg']; omega) (sortedRootAscTuple P.derivative)
      have hidx : P.derivative.natDegree - 1 = P.natDegree - 2 := by omega
      rw [← hidx, h5]
      congr 1
      refine (fin_sum_congr (fun k ↦ criticalPoint P k) hdeg').trans ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [criticalPoint_def]
    calc P.derivative.coeff (P.natDegree - 2)
        = (C P.derivative.leadingCoeff *
            fromRootsAsc (sortedRootAscTuple P.derivative)).coeff (P.natDegree - 2) := by
          rw [← eq_C_leadingCoeff_mul_fromRootsAsc_sortedRootAscTuple hdP]
      _ = - (P.natDegree * P.leadingCoeff) *
            ∑ j : Fin (P.natDegree - 1), criticalPoint P j.val := by
          rw [coeff_C_mul, h4, leadingCoeff_derivative]; ring
  have hc0 : P.leadingCoeff ≠ 0 := hP.leadingCoeff_ne_zero
  have hd0 : (P.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [h2, h1, Nat.cast_sub (by omega), Nat.cast_one] at h3
  have hmul : (P.natDegree : ℝ) * ∑ j : Fin (P.natDegree - 1), criticalPoint P j.val =
      (P.natDegree - 1 : ℝ) * ∑ i : Fin P.natDegree, sortedRootAsc P i.val := by
    apply mul_left_cancel₀ hc0
    linarith
  rw [div_mul_eq_mul_div, eq_div_iff hd0]
  linarith

/-- Centroid invariance under differentiation: the arithmetic mean of the critical points equals
the arithmetic mean of the roots. -/
theorem mean_criticalPoint_eq_mean_sortedRootAsc (hP : IsHyperbolic P) (hd : 2 ≤ P.natDegree) :
    (1 / (P.natDegree - 1 : ℝ)) * ∑ j : Fin (P.natDegree - 1), criticalPoint P j.val =
      (1 / (P.natDegree : ℝ)) * ∑ i : Fin P.natDegree, sortedRootAsc P i.val := by
  rw [sum_criticalPoint_eq hP hd]
  have hd1 : (P.natDegree - 1 : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show P.natDegree ≠ 1 by omega))
  field_simp

end VietaAndMidpoints

/-! ### Vladimir Markov's root-dragging theorem and single-cluster root shifts -/

section MarkovRootDragging

/-- Vladimir Markov's root-dragging theorem: if `x, y : Fin d → ℝ` are nondecreasing tuples with
`x i ≤ y i` for all `i`, then `criticalPoint (fromRootsAsc x) j ≤ criticalPoint (fromRootsAsc y) j`.
-/
theorem criticalPoint_fromRootsAsc_le_of_le {d : ℕ} (hd : 2 ≤ d) {x y : Fin d → ℝ}
    (hx : Monotone x) (hy : Monotone y) (hxy : ∀ i : Fin d, x i ≤ y i) {j : ℕ} (hj : j + 1 < d) :
    criticalPoint (fromRootsAsc x) j ≤ criticalPoint (fromRootsAsc y) j := by
  have _ := hd
  set Px := fromRootsAsc x
  set Py := fromRootsAsc y
  have hPx : IsHyperbolic Px := isHyperbolic_fromRootsAsc x
  have hPy : IsHyperbolic Py := isHyperbolic_fromRootsAsc y
  have hdegx : Px.natDegree = d := natDegree_fromRootsAsc x
  have hdegy : Py.natDegree = d := natDegree_fromRootsAsc y
  have hrx : ∀ k : Fin d, sortedRootAsc Px k.val = x k := sortedRootAsc_fromRootsAsc hx
  have hry : ∀ k : Fin d, sortedRootAsc Py k.val = y k := sortedRootAsc_fromRootsAsc hy
  have hy_le_cp : y ⟨j, by omega⟩ ≤ criticalPoint Py j := by
    have h1 : sortedRootAsc Py j = y ⟨j, by omega⟩ := hry ⟨j, by omega⟩
    rw [← h1]; exact sortedRootAsc_le_criticalPoint hPy (by omega)
  by_cases hle : criticalPoint Px j ≤ y ⟨j, by omega⟩
  · exact hle.trans hy_le_cp
  push Not at hle
  set w := criticalPoint Px j
  have hxw_le : w ≤ x ⟨j + 1, hj⟩ := by
    have h1 : sortedRootAsc Px (j + 1) = x ⟨j + 1, hj⟩ := hrx ⟨j + 1, hj⟩
    rw [← h1]; exact criticalPoint_le_sortedRootAsc_succ hPx (by omega)
  have hxj_lt : sortedRootAsc Px j < sortedRootAsc Px (j + 1) := by
    have h0 : sortedRootAsc Px j = x ⟨j, by omega⟩ := hrx ⟨j, by omega⟩
    have h1 : sortedRootAsc Px (j + 1) = x ⟨j + 1, hj⟩ := hrx ⟨j + 1, hj⟩
    rw [h0, h1]
    exact lt_of_le_of_lt (hxy ⟨j, by omega⟩) (lt_of_lt_of_le hle hxw_le)
  have hw_gt_x : sortedRootAsc Px j < w := sortedRootAsc_lt_criticalPoint hPx (by omega) hxj_lt
  have hw_lt_x : w < sortedRootAsc Px (j + 1) :=
    criticalPoint_lt_sortedRootAsc_succ hPx (by omega) hxj_lt
  have hw_gt_y : sortedRootAsc Py j < w := by
    have h0 : sortedRootAsc Py j = y ⟨j, by omega⟩ := hry ⟨j, by omega⟩
    rwa [h0]
  have hw_lt_y : w < sortedRootAsc Py (j + 1) := by
    have h1 : sortedRootAsc Px (j + 1) = x ⟨j + 1, hj⟩ := hrx ⟨j + 1, hj⟩
    have h2 : sortedRootAsc Py (j + 1) = y ⟨j + 1, hj⟩ := hry ⟨j + 1, hj⟩
    rw [h1] at hw_lt_x; rw [h2]; exact lt_of_lt_of_le hw_lt_x (hxy ⟨j + 1, hj⟩)
  have hPx_ne : Px.eval w ≠ 0 :=
    eval_ne_zero_of_mem_Ioo_sortedRootAsc hPx (by omega) hw_gt_x hw_lt_x
  have hPy_ne : Py.eval w ≠ 0 :=
    eval_ne_zero_of_mem_Ioo_sortedRootAsc hPy (by omega) hw_gt_y hw_lt_y
  have hlogx0 : Px.derivative.eval w / Px.eval w = 0 := by
    rw [eval_derivative_criticalPoint hPx (by omega), zero_div]
  have hsum_le : ∑ i : Fin d, 1 / (w - x i) ≤ ∑ i : Fin d, 1 / (w - y i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hij : i.val ≤ j
    · have hwy : 0 < w - y i := by
        have : y i ≤ y ⟨j, by omega⟩ := hy (show i ≤ ⟨j, by omega⟩ from hij)
        linarith
      exact one_div_le_one_div_of_le hwy (by linarith [hxy i])
    · have hwx : 0 < x i - w := by
        have : x ⟨j + 1, hj⟩ ≤ x i := hx (show (⟨j + 1, hj⟩ : Fin d) ≤ i by
          exact Nat.succ_le_of_lt (Nat.not_le.mp hij))
        have h1 : sortedRootAsc Px (j + 1) = x ⟨j + 1, hj⟩ := hrx ⟨j + 1, hj⟩
        rw [h1] at hw_lt_x; linarith
      have h1 : 1 / (y i - w) ≤ 1 / (x i - w) := one_div_le_one_div_of_le hwx (by linarith [hxy i])
      have heq1 : 1 / (w - x i) = -(1 / (x i - w)) := by
        rw [one_div, one_div, ← inv_neg]; congr 1; ring
      have heq2 : 1 / (w - y i) = -(1 / (y i - w)) := by
        rw [one_div, one_div, ← inv_neg]; congr 1; ring
      linarith
  have hlogy_nonneg : 0 ≤ Py.derivative.eval w / Py.eval w := by
    have hfx := eval_derivative_div_eval_eq_sum_sortedRootAsc hPx hPx_ne
    have hfy := eval_derivative_div_eval_eq_sum_sortedRootAsc hPy hPy_ne
    have hsx : ∑ i : Fin Px.natDegree, 1 / (w - sortedRootAsc Px i.val) =
        ∑ i : Fin d, 1 / (w - x i) := by
      refine (fin_sum_congr (fun k ↦ 1 / (w - sortedRootAsc Px k)) hdegx).trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hrx]
    have hsy : ∑ i : Fin Py.natDegree, 1 / (w - sortedRootAsc Py i.val) =
        ∑ i : Fin d, 1 / (w - y i) := by
      refine (fin_sum_congr (fun k ↦ 1 / (w - sortedRootAsc Py k)) hdegy).trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hry]
    linarith
  exact (le_criticalPoint_iff_logDeriv_nonneg hPy (by omega) hw_gt_y hw_lt_y).mpr hlogy_nonneg

/-- Exact total critical-point shift between two root tuples `x` and `y`. -/
theorem sum_criticalPoint_fromRootsAsc_sub {d : ℕ} (hd : 2 ≤ d) {x y : Fin d → ℝ}
    (hx : Monotone x) (hy : Monotone y) :
    ∑ j : Fin (d - 1),
        (criticalPoint (fromRootsAsc y) j.val - criticalPoint (fromRootsAsc x) j.val) =
      ((d - 1 : ℝ) / d) * ∑ i : Fin d, (y i - x i) := by
  have hPx := isHyperbolic_fromRootsAsc x
  have hPy := isHyperbolic_fromRootsAsc y
  have hdegx : (fromRootsAsc x).natDegree = d := natDegree_fromRootsAsc x
  have hdegy : (fromRootsAsc y).natDegree = d := natDegree_fromRootsAsc y
  have hsx := sum_criticalPoint_eq hPx (by omega)
  have hsy := sum_criticalPoint_eq hPy (by omega)
  have hcx : ∑ j : Fin (d - 1), criticalPoint (fromRootsAsc x) j.val =
      ((d - 1 : ℝ) / d) * ∑ i : Fin d, x i := by
    have h1 := (fin_sum_congr (fun k ↦ criticalPoint (fromRootsAsc x) k)
      (show d - 1 = (fromRootsAsc x).natDegree - 1 by omega)).trans hsx
    rw [hdegx] at h1
    refine h1.trans ?_
    congr 1
    exact Fintype.sum_congr _ _ (sortedRootAsc_fromRootsAsc hx)
  have hcy : ∑ j : Fin (d - 1), criticalPoint (fromRootsAsc y) j.val =
      ((d - 1 : ℝ) / d) * ∑ i : Fin d, y i := by
    have h1 := (fin_sum_congr (fun k ↦ criticalPoint (fromRootsAsc y) k)
      (show d - 1 = (fromRootsAsc y).natDegree - 1 by omega)).trans hsy
    rw [hdegy] at h1
    refine h1.trans ?_
    congr 1
    exact Fintype.sum_congr _ _ (sortedRootAsc_fromRootsAsc hy)
  rw [Finset.sum_sub_distrib, hcy, hcx, Finset.sum_sub_distrib]; ring

/-- Individual critical-point shift bound under coordinatewise root dragging `x ≤ y`. -/
theorem criticalPoint_fromRootsAsc_sub_le {d : ℕ} (hd : 2 ≤ d) {x y : Fin d → ℝ}
    (hx : Monotone x) (hy : Monotone y) (hxy : ∀ i : Fin d, x i ≤ y i) {j : ℕ} (hj : j + 1 < d) :
    criticalPoint (fromRootsAsc y) j - criticalPoint (fromRootsAsc x) j ≤
      ((d - 1 : ℝ) / d) * ∑ i : Fin d, (y i - x i) := by
  rw [← sum_criticalPoint_fromRootsAsc_sub hd hx hy]
  have hle := Finset.single_le_sum (f := fun k : Fin (d - 1) ↦
      criticalPoint (fromRootsAsc y) k.val - criticalPoint (fromRootsAsc x) k.val)
    (fun k _ ↦ sub_nonneg.mpr (criticalPoint_fromRootsAsc_le_of_le hd hx hy hxy (by omega)))
    (Finset.mem_univ (⟨j, by omega⟩ : Fin (d - 1)))
  simpa using hle

/-- Strict critical-point monotonicity when at least one root increases strictly and the `j`-th
gap is not completely collapsed across both `x` and `y`. -/
theorem criticalPoint_fromRootsAsc_lt_of_le {d : ℕ} (hd : 2 ≤ d) {x y : Fin d → ℝ}
    (hx : Monotone x) (hy : Monotone y) (hxy : ∀ i : Fin d, x i ≤ y i)
    (hstrict : ∃ i₀ : Fin d, x i₀ < y i₀) {j : ℕ} (hj : j + 1 < d)
    (hgap : x ⟨j, by omega⟩ < x ⟨j + 1, hj⟩ ∨ y ⟨j, by omega⟩ < y ⟨j + 1, hj⟩) :
    criticalPoint (fromRootsAsc x) j < criticalPoint (fromRootsAsc y) j := by
  have _ := hd
  set Px := fromRootsAsc x
  set Py := fromRootsAsc y
  have hPx : IsHyperbolic Px := isHyperbolic_fromRootsAsc x
  have hPy : IsHyperbolic Py := isHyperbolic_fromRootsAsc y
  have hdegx : Px.natDegree = d := natDegree_fromRootsAsc x
  have hdegy : Py.natDegree = d := natDegree_fromRootsAsc y
  have hrx : ∀ k : Fin d, sortedRootAsc Px k.val = x k := sortedRootAsc_fromRootsAsc hx
  have hry : ∀ k : Fin d, sortedRootAsc Py k.val = y k := sortedRootAsc_fromRootsAsc hy
  have hy_le_cp : y ⟨j, by omega⟩ ≤ criticalPoint Py j := by
    have h1 : sortedRootAsc Py j = y ⟨j, by omega⟩ := hry ⟨j, by omega⟩
    rw [← h1]; exact sortedRootAsc_le_criticalPoint hPy (by omega)
  rcases lt_trichotomy (criticalPoint Px j) (y ⟨j, by omega⟩) with hlt | heq | hgt
  · exact hlt.trans_le hy_le_cp
  · have hy_gap : y ⟨j, by omega⟩ < y ⟨j + 1, hj⟩ := by
      rcases hgap with hxg | hyg
      · have hxw : criticalPoint Px j < x ⟨j + 1, hj⟩ := by
          have h0 : sortedRootAsc Px j = x ⟨j, by omega⟩ := hrx ⟨j, by omega⟩
          have h1 : sortedRootAsc Px (j + 1) = x ⟨j + 1, hj⟩ := hrx ⟨j + 1, hj⟩
          rw [← h1]
          refine criticalPoint_lt_sortedRootAsc_succ hPx (by omega) ?_
          rw [h0, h1]; exact hxg
        linarith [hxy ⟨j + 1, hj⟩]
      · exact hyg
    have h0 : sortedRootAsc Py j = y ⟨j, by omega⟩ := hry ⟨j, by omega⟩
    have h1 : sortedRootAsc Py (j + 1) = y ⟨j + 1, hj⟩ := hry ⟨j + 1, hj⟩
    rw [heq, ← h0]
    refine sortedRootAsc_lt_criticalPoint hPy (by omega) ?_
    rw [h0, h1]; exact hy_gap
  · set w := criticalPoint Px j
    have hxw_le : w ≤ x ⟨j + 1, hj⟩ := by
      have h1 : sortedRootAsc Px (j + 1) = x ⟨j + 1, hj⟩ := hrx ⟨j + 1, hj⟩
      rw [← h1]; exact criticalPoint_le_sortedRootAsc_succ hPx (by omega)
    have hxj_lt : sortedRootAsc Px j < sortedRootAsc Px (j + 1) := by
      have h0 : sortedRootAsc Px j = x ⟨j, by omega⟩ := hrx ⟨j, by omega⟩
      have h1 : sortedRootAsc Px (j + 1) = x ⟨j + 1, hj⟩ := hrx ⟨j + 1, hj⟩
      rw [h0, h1]
      exact lt_of_le_of_lt (hxy ⟨j, by omega⟩) (lt_of_lt_of_le hgt hxw_le)
    have hw_gt_x : sortedRootAsc Px j < w := sortedRootAsc_lt_criticalPoint hPx (by omega) hxj_lt
    have hw_lt_x : w < sortedRootAsc Px (j + 1) :=
      criticalPoint_lt_sortedRootAsc_succ hPx (by omega) hxj_lt
    have hw_gt_y : sortedRootAsc Py j < w := by
      have h0 : sortedRootAsc Py j = y ⟨j, by omega⟩ := hry ⟨j, by omega⟩
      rwa [h0]
    have hw_lt_y : w < sortedRootAsc Py (j + 1) := by
      have h1 : sortedRootAsc Px (j + 1) = x ⟨j + 1, hj⟩ := hrx ⟨j + 1, hj⟩
      have h2 : sortedRootAsc Py (j + 1) = y ⟨j + 1, hj⟩ := hry ⟨j + 1, hj⟩
      rw [h1] at hw_lt_x; rw [h2]; exact lt_of_lt_of_le hw_lt_x (hxy ⟨j + 1, hj⟩)
    have hPx_ne : Px.eval w ≠ 0 :=
      eval_ne_zero_of_mem_Ioo_sortedRootAsc hPx (by omega) hw_gt_x hw_lt_x
    have hPy_ne : Py.eval w ≠ 0 :=
      eval_ne_zero_of_mem_Ioo_sortedRootAsc hPy (by omega) hw_gt_y hw_lt_y
    have hlogx0 : Px.derivative.eval w / Px.eval w = 0 := by
      rw [eval_derivative_criticalPoint hPx (by omega), zero_div]
    obtain ⟨i₀, hi₀⟩ := hstrict
    have hsum_lt : ∑ i : Fin d, 1 / (w - x i) < ∑ i : Fin d, 1 / (w - y i) := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · by_cases hij : i.val ≤ j
        · have hwy : 0 < w - y i := by have := hy (show i ≤ ⟨j, by omega⟩ from hij); linarith
          exact one_div_le_one_div_of_le hwy (by linarith [hxy i])
        · have hwx : 0 < x i - w := by
            have := hx (show (⟨j + 1, hj⟩ : Fin d) ≤ i by
              exact Nat.succ_le_of_lt (Nat.not_le.mp hij))
            have h1 : sortedRootAsc Px (j + 1) = x ⟨j + 1, hj⟩ := hrx ⟨j + 1, hj⟩
            rw [h1] at hw_lt_x; linarith
          have h1 : 1 / (y i - w) ≤ 1 / (x i - w) :=
            one_div_le_one_div_of_le hwx (by linarith [hxy i])
          have heq1 : 1 / (w - x i) = -(1 / (x i - w)) := by
            rw [one_div, one_div, ← inv_neg]; congr 1; ring
          have heq2 : 1 / (w - y i) = -(1 / (y i - w)) := by
            rw [one_div, one_div, ← inv_neg]; congr 1; ring
          linarith
      · by_cases hij : i₀.val ≤ j
        · have hwy : 0 < w - y i₀ := by have := hy (show i₀ ≤ ⟨j, by omega⟩ from hij); linarith
          exact one_div_lt_one_div_of_lt hwy (by linarith)
        · have hwx : 0 < x i₀ - w := by
            have := hx (show (⟨j + 1, hj⟩ : Fin d) ≤ i₀ by
              exact Nat.succ_le_of_lt (Nat.not_le.mp hij))
            have h1 : sortedRootAsc Px (j + 1) = x ⟨j + 1, hj⟩ := hrx ⟨j + 1, hj⟩
            rw [h1] at hw_lt_x; linarith
          have h1 : 1 / (y i₀ - w) < 1 / (x i₀ - w) :=
            one_div_lt_one_div_of_lt hwx (by linarith)
          have heq1 : 1 / (w - x i₀) = -(1 / (x i₀ - w)) := by
            rw [one_div, one_div, ← inv_neg]; congr 1; ring
          have heq2 : 1 / (w - y i₀) = -(1 / (y i₀ - w)) := by
            rw [one_div, one_div, ← inv_neg]; congr 1; ring
          linarith
    have hlogy_pos : 0 < Py.derivative.eval w / Py.eval w := by
      have hfx := eval_derivative_div_eval_eq_sum_sortedRootAsc hPx hPx_ne
      have hfy := eval_derivative_div_eval_eq_sum_sortedRootAsc hPy hPy_ne
      have hsx : ∑ i : Fin Px.natDegree, 1 / (w - sortedRootAsc Px i.val) =
          ∑ i : Fin d, 1 / (w - x i) := by
        refine (fin_sum_congr (fun k ↦ 1 / (w - sortedRootAsc Px k)) hdegx).trans ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hrx]
      have hsy : ∑ i : Fin Py.natDegree, 1 / (w - sortedRootAsc Py i.val) =
          ∑ i : Fin d, 1 / (w - y i) := by
        refine (fin_sum_congr (fun k ↦ 1 / (w - sortedRootAsc Py k)) hdegy).trans ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hry]
      linarith
    exact (lt_criticalPoint_iff_logDeriv_pos hPy (by omega) hw_gt_y hw_lt_y).mpr hlogy_pos

private lemma isHyperbolic_mul_X_sub_C_pow {Q : ℝ[X]} (hQ : IsHyperbolic Q) (r : ℝ) (m : ℕ) :
    IsHyperbolic (Q * (X - C r) ^ m) := by
  induction m with
  | zero => simpa using hQ
  | succ m ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.mul (isHyperbolic_X_sub_C r)

private lemma natDegree_mul_X_sub_C_pow {Q : ℝ[X]} (hQ : Q ≠ 0) (r : ℝ) (m : ℕ) :
    (Q * (X - C r) ^ m).natDegree = Q.natDegree + m := by
  rw [natDegree_mul hQ (pow_ne_zero m (X_sub_C_ne_zero r)),
    natDegree_pow, natDegree_X_sub_C, mul_one]

private lemma roots_mul_X_sub_C_pow {Q : ℝ[X]} (hQ : Q ≠ 0) (r : ℝ) (m : ℕ) :
    (Q * (X - C r) ^ m).roots = Q.roots + Multiset.replicate m r := by
  rw [roots_mul (mul_ne_zero hQ (pow_ne_zero m (X_sub_C_ne_zero r))), roots_pow, roots_X_sub_C,
    Multiset.nsmul_singleton]

private lemma pairwise_filter_append_filter (r : ℝ) : ∀ (l : List ℝ), l.Pairwise (· ≤ ·) →
    l = l.filter (fun z ↦ decide (z ≤ r)) ++ l.filter (fun z ↦ decide (¬ z ≤ r))
  | [], _ => rfl
  | a :: t, hpair => by
    rw [List.pairwise_cons] at hpair
    by_cases har : a ≤ r
    · have h1 : decide (a ≤ r) = true := decide_eq_true har
      have h2 : decide (¬ a ≤ r) = false := decide_eq_false (not_not_intro har)
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact congrArg (a :: ·) (pairwise_filter_append_filter r t hpair.2)
    · have h1 : decide (a ≤ r) = false := decide_eq_false har
      have h2 : decide (¬ a ≤ r) = true := decide_eq_true har
      have hnil : t.filter (fun z ↦ decide (z ≤ r)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        simp only [decide_eq_true_eq]
        linarith [hpair.1 z hz]
      have hall : t.filter (fun z ↦ decide (¬ z ≤ r)) = t := by
        rw [List.filter_eq_self]
        intro z hz
        simp only [decide_eq_true_eq]
        linarith [hpair.1 z hz]
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, hnil, hall,
        List.nil_append]

private lemma exists_cluster_shift_tuples {Q : ℝ[X]} (hQ : IsHyperbolic Q) (r u : ℝ) (hu : 0 < u)
    (m : ℕ) (hsep : ∀ z ∈ Q.roots, z ≤ r ∨ r + u < z) :
    ∃ x y : Fin (Q.natDegree + m) → ℝ,
      Monotone x ∧ Monotone y ∧ (∀ i, x i ≤ y i) ∧
      (∑ i, (y i - x i)) = (m : ℝ) * u ∧
      Q * (X - C r) ^ m = C Q.leadingCoeff * fromRootsAsc x ∧
      Q * (X - C (r + u)) ^ m = C Q.leadingCoeff * fromRootsAsc y := by
  classical
  set q := sortedRootsAsc Q
  set q₁ := q.filter (fun z ↦ decide (z ≤ r))
  set q₂ := q.filter (fun z ↦ decide (¬ z ≤ r))
  have hq_pair : q.Pairwise (· ≤ ·) := pairwise_le_sortedRootsAsc Q
  have hq_split : q = q₁ ++ q₂ := pairwise_filter_append_filter r q hq_pair
  have hq_len : q₁.length + q₂.length = Q.natDegree := by
    have h1 : (q₁ ++ q₂).length = q.length := congrArg List.length hq_split.symm
    rw [List.length_append, length_sortedRootsAsc_of_isHyperbolic hQ] at h1
    exact h1
  set Lx := q₁ ++ (List.replicate m r ++ q₂)
  set Ly := q₁ ++ (List.replicate m (r + u) ++ q₂)
  have hLx_len : Lx.length = Q.natDegree + m := by simp [Lx]; omega
  have hLy_len : Ly.length = Q.natDegree + m := by simp [Ly]; omega
  let x : Fin (Q.natDegree + m) → ℝ := fun i ↦ Lx[i.val]'(by omega)
  let y : Fin (Q.natDegree + m) → ℝ := fun i ↦ Ly[i.val]'(by omega)
  have hq₁_le : ∀ z ∈ q₁, z ≤ r := fun z hz ↦ of_decide_eq_true (List.mem_filter.mp hz).2
  have hq₂_gt : ∀ z ∈ q₂, r + u < z := by
    intro z hz
    have hmem : z ∈ Q.roots := (mem_sortedRootsAsc).mp (List.mem_filter.mp hz).1
    have hnot : ¬ z ≤ r := by simpa using (List.mem_filter.mp hz).2
    exact (hsep z hmem).resolve_left hnot
  have hLx_pair : Lx.Pairwise (· ≤ ·) := by
    have hq₁_p : q₁.Pairwise (· ≤ ·) := hq_pair.filter _
    have hq₂_p : q₂.Pairwise (· ≤ ·) := hq_pair.filter _
    have hrep_p : (List.replicate m r).Pairwise (· ≤ ·) :=
      List.pairwise_replicate.mpr (Or.inr le_rfl)
    refine List.pairwise_append.mpr
      ⟨hq₁_p, List.pairwise_append.mpr ⟨hrep_p, hq₂_p, ?_⟩, ?_⟩
    · intro a ha b hb
      rw [(List.mem_replicate.mp ha).2]
      linarith [hq₂_gt b hb]
    · intro a ha b hb
      rcases List.mem_append.mp hb with hb1 | hb2
      · rw [(List.mem_replicate.mp hb1).2]; exact hq₁_le a ha
      · linarith [hq₁_le a ha, hq₂_gt b hb2]
  have hLy_pair : Ly.Pairwise (· ≤ ·) := by
    have hq₁_p : q₁.Pairwise (· ≤ ·) := hq_pair.filter _
    have hq₂_p : q₂.Pairwise (· ≤ ·) := hq_pair.filter _
    have hrep_p : (List.replicate m (r + u)).Pairwise (· ≤ ·) :=
      List.pairwise_replicate.mpr (Or.inr le_rfl)
    refine List.pairwise_append.mpr
      ⟨hq₁_p, List.pairwise_append.mpr ⟨hrep_p, hq₂_p, ?_⟩, ?_⟩
    · intro a ha b hb
      rw [(List.mem_replicate.mp ha).2]
      exact (hq₂_gt b hb).le
    · intro a ha b hb
      rcases List.mem_append.mp hb with hb1 | hb2
      · rw [(List.mem_replicate.mp hb1).2]; linarith [hq₁_le a ha]
      · linarith [hq₁_le a ha, hq₂_gt b hb2]
  have hx_mono : Monotone x := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
    exact List.pairwise_iff_getElem.mp hLx_pair i.val j.val (by omega) (by omega) hlt
  have hy_mono : Monotone y := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
    exact List.pairwise_iff_getElem.mp hLy_pair i.val j.val (by omega) (by omega) hlt
  have hxy : ∀ i, x i ≤ y i := by
    intro i
    dsimp [x, y, Lx, Ly]
    by_cases h1 : i.val < q₁.length
    · simp [List.getElem_append_left h1]
    · simp only [List.getElem_append_right (Nat.not_lt.mp h1)]
      by_cases h2 : i.val - q₁.length < m
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp [hu.le]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp
  have hsum : ∑ i, (y i - x i) = (m : ℝ) * u := by
    have h1 : ∑ i : Fin (Q.natDegree + m), (y i - x i) = (Ly.sum - Lx.sum) := by
      rw [Finset.sum_sub_distrib, ← List.sum_ofFn, ← List.sum_ofFn]
      have hof_x : List.ofFn x = Lx :=
        List.ext_getElem (by simp [hLx_len]) fun i hi _ ↦ by simp [x]
      have hof_y : List.ofFn y = Ly :=
        List.ext_getElem (by simp [hLy_len]) fun i hi _ ↦ by simp [y]
      rw [hof_x, hof_y]
    rw [h1]
    simp [Lx, Ly, List.sum_append, List.sum_replicate]
  have hPx_eq : Q * (X - C r) ^ m = C Q.leadingCoeff * fromRootsAsc x := by
    have hPxH := isHyperbolic_mul_X_sub_C_pow hQ r m
    conv_lhs => rw [eq_C_leadingCoeff_mul_fromRootsAsc_sortedRootAscTuple hPxH]
    have hlead : (Q * (X - C r) ^ m).leadingCoeff = Q.leadingCoeff := by
      rw [leadingCoeff_mul, ((monic_X_sub_C r).pow m).leadingCoeff, mul_one]
    rw [hlead]; congr 1
    have hroots : (Q * (X - C r) ^ m).roots = (Lx : Multiset ℝ) := by
      rw [roots_mul_X_sub_C_pow hQ.ne_zero r m, ← coe_sortedRootsAsc Q]
      change (q : Multiset ℝ) + _ = _
      rw [hq_split, ← Multiset.coe_replicate, ← Multiset.coe_add]
      refine Multiset.coe_eq_coe.mpr ?_
      rw [List.append_assoc]
      exact List.perm_append_comm.append_left q₁
    have hsort : sortedRootsAsc (Q * (X - C r) ^ m) = Lx := by
      refine (Multiset.coe_eq_coe.mp ((Multiset.sort_eq _ (· ≤ ·)).trans hroots)).eq_of_pairwise'
        (Multiset.pairwise_sort _ (· ≤ ·)) hLx_pair
    have hdegP : (Q * (X - C r) ^ m).natDegree = Q.natDegree + m :=
      natDegree_mul_X_sub_C_pow hQ.ne_zero r m
    rw [fromRootsAsc_def, fromRootsAsc_def]
    refine Fintype.prod_equiv (finCongr hdegP) _ _ fun i ↦ ?_
    simp only [sortedRootAscTuple_apply, sortedRootAsc_def, hsort]
    have hi' : i.val < Lx.length := by rw [hLx_len, ← hdegP]; exact i.isLt
    rw [list_getD_zero_eq_getElem hi']; rfl
  have hPy_eq : Q * (X - C (r + u)) ^ m = C Q.leadingCoeff * fromRootsAsc y := by
    have hPyH := isHyperbolic_mul_X_sub_C_pow hQ (r + u) m
    conv_lhs => rw [eq_C_leadingCoeff_mul_fromRootsAsc_sortedRootAscTuple hPyH]
    have hlead : (Q * (X - C (r + u)) ^ m).leadingCoeff = Q.leadingCoeff := by
      rw [leadingCoeff_mul, ((monic_X_sub_C (r + u)).pow m).leadingCoeff, mul_one]
    rw [hlead]; congr 1
    have hroots : (Q * (X - C (r + u)) ^ m).roots = (Ly : Multiset ℝ) := by
      rw [roots_mul_X_sub_C_pow hQ.ne_zero (r + u) m, ← coe_sortedRootsAsc Q]
      change (q : Multiset ℝ) + _ = _
      rw [hq_split, ← Multiset.coe_replicate, ← Multiset.coe_add]
      refine Multiset.coe_eq_coe.mpr ?_
      rw [List.append_assoc]
      exact List.perm_append_comm.append_left q₁
    have hsort : sortedRootsAsc (Q * (X - C (r + u)) ^ m) = Ly := by
      refine (Multiset.coe_eq_coe.mp ((Multiset.sort_eq _ (· ≤ ·)).trans hroots)).eq_of_pairwise'
        (Multiset.pairwise_sort _ (· ≤ ·)) hLy_pair
    have hdegP : (Q * (X - C (r + u)) ^ m).natDegree = Q.natDegree + m :=
      natDegree_mul_X_sub_C_pow hQ.ne_zero (r + u) m
    rw [fromRootsAsc_def, fromRootsAsc_def]
    refine Fintype.prod_equiv (finCongr hdegP) _ _ fun i ↦ ?_
    simp only [sortedRootAscTuple_apply, sortedRootAsc_def, hsort]
    have hi' : i.val < Ly.length := by rw [hLy_len, ← hdegP]; exact i.isLt
    rw [list_getD_zero_eq_getElem hi']; rfl
  exact ⟨x, y, hx_mono, hy_mono, hxy, hsum, hPx_eq, hPy_eq⟩

/-- Single-cluster right root shift: shifting a root cluster `(X - C r)^m` to `(X - C (r + u))^m`
(`u > 0`) without crossing any root of `Q` moves every ordered critical point to the right. -/
theorem criticalPoint_mul_X_sub_C_pow_le_of_add {Q : ℝ[X]} (hQ : IsHyperbolic Q) {r u : ℝ}
    (hu : 0 < u) (m : ℕ) (hd : 2 ≤ Q.natDegree + m)
    (hsep : ∀ z ∈ Q.roots, z ≤ r ∨ r + u < z) {j : ℕ} (hj : j + 1 < Q.natDegree + m) :
    criticalPoint (Q * (X - C r) ^ m) j ≤ criticalPoint (Q * (X - C (r + u)) ^ m) j := by
  obtain ⟨x, y, hx, hy, hxy, _, hPx, hPy⟩ := exists_cluster_shift_tuples hQ r u hu m hsep
  rw [hPx, hPy, criticalPoint_C_mul hQ.leadingCoeff_ne_zero,
    criticalPoint_C_mul hQ.leadingCoeff_ne_zero]
  exact criticalPoint_fromRootsAsc_le_of_le hd hx hy hxy hj

/-- Upper bound on the individual critical-point shift under a single-cluster right shift. -/
theorem criticalPoint_mul_X_sub_C_pow_sub_le_of_add {Q : ℝ[X]} (hQ : IsHyperbolic Q) {r u : ℝ}
    (hu : 0 < u) (m : ℕ) (hd : 2 ≤ Q.natDegree + m)
    (hsep : ∀ z ∈ Q.roots, z ≤ r ∨ r + u < z) {j : ℕ} (hj : j + 1 < Q.natDegree + m) :
    criticalPoint (Q * (X - C (r + u)) ^ m) j - criticalPoint (Q * (X - C r) ^ m) j ≤
      (((Q.natDegree + m : ℕ) - 1 : ℝ) / (Q.natDegree + m : ℕ)) * ((m : ℝ) * u) := by
  obtain ⟨x, y, hx, hy, hxy, hsum, hPx, hPy⟩ := exists_cluster_shift_tuples hQ r u hu m hsep
  rw [hPx, hPy, criticalPoint_C_mul hQ.leadingCoeff_ne_zero,
    criticalPoint_C_mul hQ.leadingCoeff_ne_zero, ← hsum]
  exact criticalPoint_fromRootsAsc_sub_le hd hx hy hxy hj

/-- Single-cluster left root shift: shifting `(X - C r)^m` to `(X - C (r - u))^m` (`u > 0`)
without crossing any root of `Q` moves every ordered critical point to the left. -/
theorem criticalPoint_mul_X_sub_C_pow_le_of_sub {Q : ℝ[X]} (hQ : IsHyperbolic Q) {r u : ℝ}
    (hu : 0 < u) (m : ℕ) (hd : 2 ≤ Q.natDegree + m)
    (hsep : ∀ z ∈ Q.roots, z ≤ r - u ∨ r < z) {j : ℕ} (hj : j + 1 < Q.natDegree + m) :
    criticalPoint (Q * (X - C (r - u)) ^ m) j ≤ criticalPoint (Q * (X - C r) ^ m) j := by
  have hsep' : ∀ z ∈ Q.roots, z ≤ r - u ∨ (r - u) + u < z := by
    intro z hz; rcases hsep z hz with h1 | h2
    · exact Or.inl h1
    · right; rw [sub_add_cancel]; exact h2
  have h := criticalPoint_mul_X_sub_C_pow_le_of_add hQ hu m hd hsep' hj
  rwa [sub_add_cancel] at h

/-- Upper bound on the individual critical-point shift under a single-cluster left shift. -/
theorem criticalPoint_mul_X_sub_C_pow_sub_le_of_sub {Q : ℝ[X]} (hQ : IsHyperbolic Q) {r u : ℝ}
    (hu : 0 < u) (m : ℕ) (hd : 2 ≤ Q.natDegree + m)
    (hsep : ∀ z ∈ Q.roots, z ≤ r - u ∨ r < z) {j : ℕ} (hj : j + 1 < Q.natDegree + m) :
    criticalPoint (Q * (X - C r) ^ m) j - criticalPoint (Q * (X - C (r - u)) ^ m) j ≤
      (((Q.natDegree + m : ℕ) - 1 : ℝ) / (Q.natDegree + m : ℕ)) * ((m : ℝ) * u) := by
  have hsep' : ∀ z ∈ Q.roots, z ≤ r - u ∨ (r - u) + u < z := by
    intro z hz; rcases hsep z hz with h1 | h2
    · exact Or.inl h1
    · right; rw [sub_add_cancel]; exact h2
  have h := criticalPoint_mul_X_sub_C_pow_sub_le_of_add hQ hu m hd hsep' hj
  rwa [sub_add_cancel] at h

end MarkovRootDragging

/-! ### Extremal midpoint comparisons and P. Andrews' critical-point bounds -/

section MidpointsAndAndrews

variable {P : ℝ[X]}

/-- In degree `2`, the unique critical point equals the midpoint of the two roots. -/
theorem criticalPoint_zero_eq_orderedMidpoint_zero (hP : IsHyperbolic P) (hd : P.natDegree = 2) :
    criticalPoint P 0 = orderedMidpoint P 0 := by
  have h := sum_criticalPoint_eq hP (by omega)
  have h1 : ∑ j : Fin (P.natDegree - 1), criticalPoint P j.val = criticalPoint P 0 := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · intro b _ hb; exfalso; apply hb; ext; omega
    · intro h0; exfalso; exact h0 (Finset.mem_univ _)
  have h2 : ∑ i : Fin P.natDegree, sortedRootAsc P i.val =
      sortedRootAsc P 0 + sortedRootAsc P 1 := by
    have hcast := fin_sum_congr (fun k ↦ sortedRootAsc P k) hd
    rw [hcast, Fin.sum_univ_two]; simp
  rw [h1, h2, hd] at h
  simp only [orderedMidpoint_def]; linarith

/-- In degree `≥ 3`, the first critical point satisfies `ξ_0 ≤ (x_0 + x_1) / 2`. -/
theorem criticalPoint_zero_le_orderedMidpoint_zero (hP : IsHyperbolic P) (hd : 3 ≤ P.natDegree) :
    criticalPoint P 0 ≤ orderedMidpoint P 0 := by
  rcases eq_or_lt_of_le (sortedRootAsc_monotone hP (Nat.zero_le 1) (by omega)) with heq | hlt
  · simp only [orderedMidpoint_def, criticalPoint_eq_sortedRootAsc_of_eq hP (by omega) heq, ← heq]
    linarith
  · set z0 := orderedMidpoint P 0
    have hz0_gt : sortedRootAsc P 0 < z0 := by simp only [z0, orderedMidpoint_def]; linarith
    have hz0_lt : z0 < sortedRootAsc P 1 := by simp only [z0, orderedMidpoint_def]; linarith
    have hev0 : P.eval z0 ≠ 0 := eval_ne_zero_of_mem_Ioo_sortedRootAsc hP (by omega) hz0_gt hz0_lt
    have hlog : P.derivative.eval z0 / P.eval z0 < 0 := by
      rw [eval_derivative_div_eval_eq_sum_sortedRootAsc hP hev0]
      have hcast := fin_sum_congr (fun k ↦ 1 / (z0 - sortedRootAsc P k))
        (show P.natDegree = 2 + (P.natDegree - 2) by omega)
      rw [hcast, Fin.sum_univ_add, Fin.sum_univ_two]
      simp only [Fin.val_castAdd, Fin.val_zero, Fin.val_one, Fin.val_natAdd]
      have hpair : 1 / (z0 - sortedRootAsc P 0) + 1 / (z0 - sortedRootAsc P 1) = 0 := by
        have hdiff : z0 - sortedRootAsc P 1 = -(z0 - sortedRootAsc P 0) := by
          dsimp [z0, orderedMidpoint]; ring
        rw [hdiff, one_div, one_div, inv_neg]; ring
      rw [hpair, zero_add]
      have htail : 0 < ∑ i : Fin (P.natDegree - 2), 1 / (sortedRootAsc P (2 + i.val) - z0) := by
        refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have hle := sortedRootAsc_monotone hP (show 1 ≤ 2 + i.val by omega) (by omega)
        exact one_div_pos.mpr (by linarith)
      have hneg : ∀ t : ℝ, 1 / (z0 - t) = -(1 / (t - z0)) := fun t ↦ by
        rw [one_div, one_div, ← inv_neg]; congr 1; ring
      simp_rw [hneg, Finset.sum_neg_distrib]
      linarith
    exact ((criticalPoint_lt_iff_logDeriv_neg hP (by omega) hz0_gt hz0_lt).mpr hlog).le

/-- In degree `≥ 3`, `ξ_0 < (x_0 + x_1) / 2` whenever `x_0 < x_1`. -/
theorem criticalPoint_zero_lt_orderedMidpoint_zero (hP : IsHyperbolic P) (hd : 3 ≤ P.natDegree)
    (hlt : sortedRootAsc P 0 < sortedRootAsc P 1) : criticalPoint P 0 < orderedMidpoint P 0 := by
  set z0 := orderedMidpoint P 0
  have hz0_gt : sortedRootAsc P 0 < z0 := by simp only [z0, orderedMidpoint_def]; linarith
  have hz0_lt : z0 < sortedRootAsc P 1 := by simp only [z0, orderedMidpoint_def]; linarith
  have hev0 : P.eval z0 ≠ 0 := eval_ne_zero_of_mem_Ioo_sortedRootAsc hP (by omega) hz0_gt hz0_lt
  have hlog : P.derivative.eval z0 / P.eval z0 < 0 := by
    rw [eval_derivative_div_eval_eq_sum_sortedRootAsc hP hev0]
    have hcast := fin_sum_congr (fun k ↦ 1 / (z0 - sortedRootAsc P k))
      (show P.natDegree = 2 + (P.natDegree - 2) by omega)
    rw [hcast, Fin.sum_univ_add, Fin.sum_univ_two]
    simp only [Fin.val_castAdd, Fin.val_zero, Fin.val_one, Fin.val_natAdd]
    have hpair : 1 / (z0 - sortedRootAsc P 0) + 1 / (z0 - sortedRootAsc P 1) = 0 := by
      have hdiff : z0 - sortedRootAsc P 1 = -(z0 - sortedRootAsc P 0) := by
        dsimp [z0, orderedMidpoint]; ring
      rw [hdiff, one_div, one_div, inv_neg]; ring
    rw [hpair, zero_add]
    have htail : 0 < ∑ i : Fin (P.natDegree - 2), 1 / (sortedRootAsc P (2 + i.val) - z0) := by
      refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hle := sortedRootAsc_monotone hP (show 1 ≤ 2 + i.val by omega) (by omega)
      exact one_div_pos.mpr (by linarith)
    have hneg : ∀ t : ℝ, 1 / (z0 - t) = -(1 / (t - z0)) := fun t ↦ by
      rw [one_div, one_div, ← inv_neg]; congr 1; ring
    simp_rw [hneg, Finset.sum_neg_distrib]
    linarith
  exact (criticalPoint_lt_iff_logDeriv_neg hP (by omega) hz0_gt hz0_lt).mpr hlog

/-- In degree `≥ 3`, the last critical point satisfies `z_{d-2} ≤ ξ_{d-2}`. -/
theorem orderedMidpoint_last_le_criticalPoint_last (hP : IsHyperbolic P) (hd : 3 ≤ P.natDegree) :
    orderedMidpoint P (P.natDegree - 2) ≤ criticalPoint P (P.natDegree - 2) := by
  set Q := affineComp P (-1) 0
  have hneg1 : (-1 : ℝ) < 0 := by norm_num
  have hQ : IsHyperbolic Q := (isHyperbolic_affineComp_iff hneg1.ne).mpr hP
  have hdegQ : Q.natDegree = P.natDegree := natDegree_affineComp P hneg1.ne 0
  have h1 := criticalPoint_zero_le_orderedMidpoint_zero hQ (by omega)
  have hcp0 : criticalPoint Q 0 = -criticalPoint P (P.natDegree - 2) := by
    rw [criticalPoint_affineComp_of_neg hP hneg1 0 (by omega),
      show P.natDegree - 2 - 0 = P.natDegree - 2 by omega]; ring
  have hr0 : sortedRootAsc Q 0 = -sortedRootAsc P (P.natDegree - 1) := by
    rw [sortedRootAsc_affineComp_of_neg hP hneg1 0 (by omega),
      show P.natDegree - 1 - 0 = P.natDegree - 1 by omega]; ring
  have hr1 : sortedRootAsc Q 1 = -sortedRootAsc P (P.natDegree - 2) := by
    rw [sortedRootAsc_affineComp_of_neg hP hneg1 0 (by omega),
      show P.natDegree - 1 - 1 = P.natDegree - 2 by omega]; ring
  simp only [orderedMidpoint_def, hcp0, hr0, hr1,
    show P.natDegree - 2 + 1 = P.natDegree - 1 by omega] at h1 ⊢
  linarith

/-- In degree `≥ 3`, `z_{d-2} < ξ_{d-2}` whenever `x_{d-2} < x_{d-1}`. -/
theorem orderedMidpoint_last_lt_criticalPoint_last (hP : IsHyperbolic P) (hd : 3 ≤ P.natDegree)
    (hlt : sortedRootAsc P (P.natDegree - 2) < sortedRootAsc P (P.natDegree - 1)) :
    orderedMidpoint P (P.natDegree - 2) < criticalPoint P (P.natDegree - 2) := by
  set Q := affineComp P (-1) 0
  have hneg1 : (-1 : ℝ) < 0 := by norm_num
  have hQ : IsHyperbolic Q := (isHyperbolic_affineComp_iff hneg1.ne).mpr hP
  have hdegQ : Q.natDegree = P.natDegree := natDegree_affineComp P hneg1.ne 0
  have hr0 : sortedRootAsc Q 0 = -sortedRootAsc P (P.natDegree - 1) := by
    rw [sortedRootAsc_affineComp_of_neg hP hneg1 0 (by omega),
      show P.natDegree - 1 - 0 = P.natDegree - 1 by omega]; ring
  have hr1 : sortedRootAsc Q 1 = -sortedRootAsc P (P.natDegree - 2) := by
    rw [sortedRootAsc_affineComp_of_neg hP hneg1 0 (by omega),
      show P.natDegree - 1 - 1 = P.natDegree - 2 by omega]; ring
  have h1 := criticalPoint_zero_lt_orderedMidpoint_zero hQ (by omega) (by linarith)
  have hcp0 : criticalPoint Q 0 = -criticalPoint P (P.natDegree - 2) := by
    rw [criticalPoint_affineComp_of_neg hP hneg1 0 (by omega),
      show P.natDegree - 2 - 0 = P.natDegree - 2 by omega]; ring
  simp only [orderedMidpoint_def, hcp0, hr0, hr1,
    show P.natDegree - 2 + 1 = P.natDegree - 1 by omega] at h1 ⊢
  linarith

/-- Extremal critical-point span strictly exceeds the extremal midpoint span in degree `≥ 3`
whenever `x_0 < x_1` or `x_{d-2} < x_{d-1}`. -/
theorem criticalPoint_last_sub_zero_gt_orderedMidpoint (hP : IsHyperbolic P) (hd : 3 ≤ P.natDegree)
    (hne : sortedRootAsc P 0 < sortedRootAsc P 1 ∨
      sortedRootAsc P (P.natDegree - 2) < sortedRootAsc P (P.natDegree - 1)) :
    orderedMidpoint P (P.natDegree - 2) - orderedMidpoint P 0 <
      criticalPoint P (P.natDegree - 2) - criticalPoint P 0 := by
  rcases hne with h0 | hlast
  · linarith [criticalPoint_zero_lt_orderedMidpoint_zero hP hd h0,
      orderedMidpoint_last_le_criticalPoint_last hP hd]
  · linarith [criticalPoint_zero_le_orderedMidpoint_zero hP hd,
      orderedMidpoint_last_lt_criticalPoint_last hP hd hlast]

/-- P. Andrews' lower bound (1995): `1 / (d - j + 1) ≤ (ξ_{j-1} - x_{j-1}) / (x_j - x_{j-1})`. -/
theorem andrews_lower_bound (hP : IsHyperbolic P) {j : ℕ} (hj1 : 1 ≤ j) (hjd : j < P.natDegree)
    (hlt : sortedRootAsc P (j - 1) < sortedRootAsc P j) :
    1 / ((P.natDegree - j + 1 : ℕ) : ℝ) ≤
      (criticalPoint P (j - 1) - sortedRootAsc P (j - 1)) /
        (sortedRootAsc P j - sortedRootAsc P (j - 1)) := by
  set h := sortedRootAsc P j - sortedRootAsc P (j - 1)
  have hh : 0 < h := sub_pos.mpr hlt
  set c : ℝ := ((P.natDegree - j + 1 : ℕ) : ℝ)
  have hc : 2 ≤ c := by dsimp [c]; exact_mod_cast (show 2 ≤ P.natDegree - j + 1 by omega)
  set u := sortedRootAsc P (j - 1) + h / c
  have hu_gt : sortedRootAsc P (j - 1) < u := by
    have : 0 < h / c := div_pos hh (by linarith)
    dsimp [u]; linarith
  have hu_lt : u < sortedRootAsc P j := by
    have : h / c < h := div_lt_self hh (by linarith)
    dsimp [u, h] at this ⊢; linarith
  have hj' : j - 1 + 1 < P.natDegree := by omega
  have hev : P.eval u ≠ 0 := eval_ne_zero_of_mem_Ioo_sortedRootAsc hP hj'
    hu_gt (by convert hu_lt using 2; omega)
  have hlog : 0 ≤ P.derivative.eval u / P.eval u := by
    rw [eval_derivative_div_eval_eq_sum_sortedRootAsc hP hev]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin P.natDegree ↦ i.val ≤ j - 1)]
    set A := Finset.univ.filter fun i : Fin P.natDegree ↦ i.val ≤ j - 1
    set B := Finset.univ.filter fun i : Fin P.natDegree ↦ ¬ i.val ≤ j - 1
    have hA_ge : 1 / (u - sortedRootAsc P (j - 1)) ≤ ∑ i ∈ A, 1 / (u - sortedRootAsc P i.val) := by
      have hmemA : (⟨j - 1, by omega⟩ : Fin P.natDegree) ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      refine Finset.single_le_sum (f := fun i : Fin P.natDegree ↦ 1 / (u - sortedRootAsc P i.val))
        (fun i hi ↦ ?_) hmemA
      have hle := sortedRootAsc_monotone hP (Finset.mem_filter.mp hi).2 (by omega)
      exact one_div_nonneg.mpr (by linarith)
    have hB_card : B.card = P.natDegree - j := by
      have heq : B = Finset.Ioi (⟨j - 1, by omega⟩ : Fin P.natDegree) := by
        ext i; simp [B, Fin.lt_def]
      rw [heq, Fin.card_Ioi]; dsimp; omega
    have hB_ge : -((P.natDegree - j : ℕ) : ℝ) * (1 / (sortedRootAsc P j - u)) ≤
        ∑ i ∈ B, 1 / (u - sortedRootAsc P i.val) := by
      have hterm : ∀ i ∈ B, -(1 / (sortedRootAsc P j - u)) ≤ 1 / (u - sortedRootAsc P i.val) := by
        intro i hi
        have hge : j ≤ i.val := by have := (Finset.mem_filter.mp hi).2; omega
        have hle := sortedRootAsc_monotone hP hge i.isLt
        have h1 : 1 / (sortedRootAsc P i.val - u) ≤ 1 / (sortedRootAsc P j - u) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        have heq : 1 / (u - sortedRootAsc P i.val) = -(1 / (sortedRootAsc P i.val - u)) := by
          rw [one_div, one_div, ← inv_neg]; congr 1; ring
        linarith
      calc -((P.natDegree - j : ℕ) : ℝ) * (1 / (sortedRootAsc P j - u))
          = ∑ _i ∈ B, -(1 / (sortedRootAsc P j - u)) := by
            rw [Finset.sum_const, hB_card, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ B, 1 / (u - sortedRootAsc P i.val) := Finset.sum_le_sum hterm
    have hbal : 1 / (u - sortedRootAsc P (j - 1)) -
        ((P.natDegree - j : ℕ) : ℝ) * (1 / (sortedRootAsc P j - u)) = 0 := by
      have hux : u - sortedRootAsc P (j - 1) = h / c := by dsimp [u]; ring
      have hxu : sortedRootAsc P j - u = h * (c - 1) / c := by
        dsimp [u, h]; field_simp; ring
      have hc1 : c - 1 = ((P.natDegree - j : ℕ) : ℝ) := by
        dsimp [c]; rw [Nat.cast_add, Nat.cast_one]; ring
      rw [hux, hxu, hc1]
      have hdj : ((P.natDegree - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc0 : c ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hle_cp : u ≤ criticalPoint P (j - 1) :=
    (le_criticalPoint_iff_logDeriv_nonneg hP hj' hu_gt (by convert hu_lt using 2; omega)).mpr hlog
  rw [le_div_iff₀ hh]
  have : h / c ≤ criticalPoint P (j - 1) - sortedRootAsc P (j - 1) := by
    dsimp [u] at hle_cp; linarith
  rwa [one_div_mul_eq_div]

/-- P. Andrews' upper bound (1995): `(ξ_{j-1} - x_{j-1}) / (x_j - x_{j-1}) ≤ j / (j + 1)`. -/
theorem andrews_upper_bound (hP : IsHyperbolic P) {j : ℕ} (hj1 : 1 ≤ j) (hjd : j < P.natDegree)
    (hlt : sortedRootAsc P (j - 1) < sortedRootAsc P j) :
    (criticalPoint P (j - 1) - sortedRootAsc P (j - 1)) /
        (sortedRootAsc P j - sortedRootAsc P (j - 1)) ≤ (j : ℝ) / (j + 1 : ℝ) := by
  set h := sortedRootAsc P j - sortedRootAsc P (j - 1)
  have hh : 0 < h := sub_pos.mpr hlt
  set c : ℝ := (j : ℝ) + 1
  have hc : 2 ≤ c := by dsimp [c]; exact_mod_cast (show 2 ≤ j + 1 by omega)
  set u := sortedRootAsc P (j - 1) + (j : ℝ) * h / c
  have hu_gt : sortedRootAsc P (j - 1) < u := by
    have : 0 < (j : ℝ) * h / c := div_pos (mul_pos (Nat.cast_pos.mpr hj1) hh) (by linarith)
    dsimp [u]; linarith
  have hu_lt : u < sortedRootAsc P j := by
    have hjlt : (j : ℝ) < c := by dsimp [c]; linarith
    have : (j : ℝ) * h / c < h := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    dsimp [u, h] at this ⊢; linarith
  have hj' : j - 1 + 1 < P.natDegree := by omega
  have hev : P.eval u ≠ 0 := eval_ne_zero_of_mem_Ioo_sortedRootAsc hP hj'
    hu_gt (by convert hu_lt using 2; omega)
  have hlog : P.derivative.eval u / P.eval u ≤ 0 := by
    rw [eval_derivative_div_eval_eq_sum_sortedRootAsc hP hev]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin P.natDegree ↦ i.val ≤ j - 1)]
    set A := Finset.univ.filter fun i : Fin P.natDegree ↦ i.val ≤ j - 1
    set B := Finset.univ.filter fun i : Fin P.natDegree ↦ ¬ i.val ≤ j - 1
    have hA_card : A.card = j := by
      have heq : A = Finset.Iic (⟨j - 1, by omega⟩ : Fin P.natDegree) := by
        ext i; simp [A, Fin.le_def]
      rw [heq, Fin.card_Iic]; simp; omega
    have hA_le : ∑ i ∈ A, 1 / (u - sortedRootAsc P i.val) ≤
        (j : ℝ) * (1 / (u - sortedRootAsc P (j - 1))) := by
      have hterm : ∀ i ∈ A,
          1 / (u - sortedRootAsc P i.val) ≤ 1 / (u - sortedRootAsc P (j - 1)) := by
        intro i hi
        have hle := sortedRootAsc_monotone hP (Finset.mem_filter.mp hi).2 (by omega)
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      calc ∑ i ∈ A, 1 / (u - sortedRootAsc P i.val)
          ≤ ∑ _i ∈ A, 1 / (u - sortedRootAsc P (j - 1)) := Finset.sum_le_sum hterm
        _ = (j : ℝ) * (1 / (u - sortedRootAsc P (j - 1))) := by
            rw [Finset.sum_const, hA_card, nsmul_eq_mul]
    have hB_le : ∑ i ∈ B, 1 / (u - sortedRootAsc P i.val) ≤ -(1 / (sortedRootAsc P j - u)) := by
      have hmem : (⟨j, hjd⟩ : Fin P.natDegree) ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have hnonpos : ∀ i ∈ B, 1 / (u - sortedRootAsc P i.val) ≤ 0 := by
        intro i hi
        have hge : j ≤ i.val := by have := (Finset.mem_filter.mp hi).2; omega
        have hle := sortedRootAsc_monotone hP hge i.isLt
        exact one_div_nonpos.mpr (by linarith)
      have h1 := Finset.sum_le_sum_of_subset_of_nonpos (Finset.singleton_subset_iff.mpr hmem)
        fun i hi _ ↦ hnonpos i hi
      rw [Finset.sum_singleton] at h1
      have hneg : 1 / (u - sortedRootAsc P j) = -(1 / (sortedRootAsc P j - u)) := by
        rw [one_div, one_div, ← inv_neg]; congr 1; ring
      exact h1.trans_eq hneg
    have hbal :
        (j : ℝ) * (1 / (u - sortedRootAsc P (j - 1))) - 1 / (sortedRootAsc P j - u) = 0 := by
      have hux : u - sortedRootAsc P (j - 1) = (j : ℝ) * h / c := by dsimp [u]; ring
      have hxu : sortedRootAsc P j - u = h / c := by dsimp [u, h, c]; field_simp; ring
      rw [hux, hxu]
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc0 : c ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hcp_le : criticalPoint P (j - 1) ≤ u :=
    (criticalPoint_le_iff_logDeriv_nonpos hP hj' hu_gt (by convert hu_lt using 2; omega)).mpr hlog
  rw [div_le_iff₀ hh]
  have : criticalPoint P (j - 1) - sortedRootAsc P (j - 1) ≤ (j : ℝ) * h / c := by
    dsimp [u] at hcp_le; linarith
  rwa [div_mul_eq_mul_div]

/-- Strict P. Andrews lower bound for strictly hyperbolic polynomials of degree `≥ 3`. -/
theorem andrews_strict_lower_bound (hP : IsStrictlyHyperbolic P) (hd : 3 ≤ P.natDegree)
    {j : ℕ} (hj1 : 1 ≤ j) (hjd : j < P.natDegree) :
    1 / ((P.natDegree - j + 1 : ℕ) : ℝ) <
      (criticalPoint P (j - 1) - sortedRootAsc P (j - 1)) /
        (sortedRootAsc P j - sortedRootAsc P (j - 1)) := by
  have hlt : sortedRootAsc P (j - 1) < sortedRootAsc P j :=
    sortedRootAsc_strictMono_of_isStrictlyHyperbolic hP (by omega) hjd
  set h := sortedRootAsc P j - sortedRootAsc P (j - 1)
  have hh : 0 < h := sub_pos.mpr hlt
  set c : ℝ := ((P.natDegree - j + 1 : ℕ) : ℝ)
  have hc : 2 ≤ c := by dsimp [c]; exact_mod_cast (show 2 ≤ P.natDegree - j + 1 by omega)
  set u := sortedRootAsc P (j - 1) + h / c
  have hu_gt : sortedRootAsc P (j - 1) < u := by
    have : 0 < h / c := div_pos hh (by linarith)
    dsimp [u]; linarith
  have hu_lt : u < sortedRootAsc P j := by
    have : h / c < h := div_lt_self hh (by linarith)
    dsimp [u, h] at this ⊢; linarith
  have hj' : j - 1 + 1 < P.natDegree := by omega
  have hev : P.eval u ≠ 0 := eval_ne_zero_of_mem_Ioo_sortedRootAsc hP.isHyperbolic hj'
    hu_gt (by convert hu_lt using 2; omega)
  have hlog : 0 < P.derivative.eval u / P.eval u := by
    rw [eval_derivative_div_eval_eq_sum_sortedRootAsc hP.isHyperbolic hev]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin P.natDegree ↦ i.val ≤ j - 1)]
    set A := Finset.univ.filter fun i : Fin P.natDegree ↦ i.val ≤ j - 1
    set B := Finset.univ.filter fun i : Fin P.natDegree ↦ ¬ i.val ≤ j - 1
    have hA_ge : 1 / (u - sortedRootAsc P (j - 1)) ≤ ∑ i ∈ A, 1 / (u - sortedRootAsc P i.val) := by
      have hmemA : (⟨j - 1, by omega⟩ : Fin P.natDegree) ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      refine Finset.single_le_sum (f := fun i : Fin P.natDegree ↦ 1 / (u - sortedRootAsc P i.val))
        (fun i hi ↦ ?_) hmemA
      have hle := sortedRootAsc_monotone hP.isHyperbolic (Finset.mem_filter.mp hi).2 (by omega)
      exact one_div_nonneg.mpr (by linarith)
    have hB_card : B.card = P.natDegree - j := by
      have heq : B = Finset.Ioi (⟨j - 1, by omega⟩ : Fin P.natDegree) := by
        ext i; simp [B, Fin.lt_def]
      rw [heq, Fin.card_Ioi]; dsimp; omega
    have hB_ge : -((P.natDegree - j : ℕ) : ℝ) * (1 / (sortedRootAsc P j - u)) ≤
        ∑ i ∈ B, 1 / (u - sortedRootAsc P i.val) := by
      have hterm : ∀ i ∈ B, -(1 / (sortedRootAsc P j - u)) ≤ 1 / (u - sortedRootAsc P i.val) := by
        intro i hi
        have hge : j ≤ i.val := by have := (Finset.mem_filter.mp hi).2; omega
        have hle := sortedRootAsc_monotone hP.isHyperbolic hge i.isLt
        have h1 : 1 / (sortedRootAsc P i.val - u) ≤ 1 / (sortedRootAsc P j - u) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        have heq : 1 / (u - sortedRootAsc P i.val) = -(1 / (sortedRootAsc P i.val - u)) := by
          rw [one_div, one_div, ← inv_neg]; congr 1; ring
        linarith
      calc -((P.natDegree - j : ℕ) : ℝ) * (1 / (sortedRootAsc P j - u))
          = ∑ _i ∈ B, -(1 / (sortedRootAsc P j - u)) := by
            rw [Finset.sum_const, hB_card, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ B, 1 / (u - sortedRootAsc P i.val) := Finset.sum_le_sum hterm
    have hbal : 1 / (u - sortedRootAsc P (j - 1)) -
        ((P.natDegree - j : ℕ) : ℝ) * (1 / (sortedRootAsc P j - u)) = 0 := by
      have hux : u - sortedRootAsc P (j - 1) = h / c := by dsimp [u]; ring
      have hxu : sortedRootAsc P j - u = h * (c - 1) / c := by
        dsimp [u, h]; field_simp; ring
      have hc1 : c - 1 = ((P.natDegree - j : ℕ) : ℝ) := by
        dsimp [c]; rw [Nat.cast_add, Nat.cast_one]; ring
      rw [hux, hxu, hc1]
      have hdj : ((P.natDegree - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc0 : c ≠ 0 := by linarith
      field_simp; ring
    by_cases hj2 : 2 ≤ j
    · have hA_strict :
          1 / (u - sortedRootAsc P (j - 1)) < ∑ i ∈ A, 1 / (u - sortedRootAsc P i.val) := by
        have hmem0 : (⟨0, by omega⟩ : Fin P.natDegree) ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩
        have hmemj : (⟨j - 1, by omega⟩ : Fin P.natDegree) ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        have hne : (⟨0, by omega⟩ : Fin P.natDegree) ≠ ⟨j - 1, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i : Fin P.natDegree ↦ 1 / (u - sortedRootAsc P i.val))
          (Finset.insert_subset hmem0 (Finset.singleton_subset_iff.mpr hmemj))
          fun i hi _ ↦ one_div_nonneg.mpr <| by
            have := sortedRootAsc_monotone hP.isHyperbolic (Finset.mem_filter.mp hi).2 (by omega)
            linarith
        rw [Finset.sum_pair hne] at hsub
        have h0pos : 0 < 1 / (u - sortedRootAsc P 0) := one_div_pos.mpr <| by
          have := sortedRootAsc_monotone hP.isHyperbolic (Nat.zero_le (j - 1)) (by omega)
          linarith
        linarith
      linarith
    · have hj_eq1 : j = 1 := by omega
      have hB_strict : -((P.natDegree - j : ℕ) : ℝ) * (1 / (sortedRootAsc P j - u)) <
          ∑ i ∈ B, 1 / (u - sortedRootAsc P i.val) := by
        have hmemd : (⟨P.natDegree - 1, by omega⟩ : Fin P.natDegree) ∈ B :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
        have hlt_last : sortedRootAsc P j < sortedRootAsc P (P.natDegree - 1) :=
          sortedRootAsc_strictMono_of_isStrictlyHyperbolic hP (by omega) (by omega)
        have hstrict_i : -(1 / (sortedRootAsc P j - u)) <
            1 / (u - sortedRootAsc P (P.natDegree - 1)) := by
          have h1 : 1 / (sortedRootAsc P (P.natDegree - 1) - u) < 1 / (sortedRootAsc P j - u) :=
            one_div_lt_one_div_of_lt (by linarith) (by linarith)
          have heq : 1 / (u - sortedRootAsc P (P.natDegree - 1)) =
              -(1 / (sortedRootAsc P (P.natDegree - 1) - u)) := by
            rw [one_div, one_div, ← inv_neg]; congr 1; ring
          linarith
        have hterm : ∀ i ∈ B, -(1 / (sortedRootAsc P j - u)) ≤ 1 / (u - sortedRootAsc P i.val) := by
          intro i hi
          have hge : j ≤ i.val := by have := (Finset.mem_filter.mp hi).2; omega
          have hle := sortedRootAsc_monotone hP.isHyperbolic hge i.isLt
          have h1 : 1 / (sortedRootAsc P i.val - u) ≤ 1 / (sortedRootAsc P j - u) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          have heq : 1 / (u - sortedRootAsc P i.val) = -(1 / (sortedRootAsc P i.val - u)) := by
            rw [one_div, one_div, ← inv_neg]; congr 1; ring
          linarith
        calc -((P.natDegree - j : ℕ) : ℝ) * (1 / (sortedRootAsc P j - u))
            = ∑ _i ∈ B, -(1 / (sortedRootAsc P j - u)) := by
              rw [Finset.sum_const, hB_card, nsmul_eq_mul]; ring
          _ < ∑ i ∈ B, 1 / (u - sortedRootAsc P i.val) :=
              Finset.sum_lt_sum hterm ⟨⟨P.natDegree - 1, by omega⟩, hmemd, hstrict_i⟩
      linarith
  have hlt_cp : u < criticalPoint P (j - 1) :=
    (lt_criticalPoint_iff_logDeriv_pos hP.isHyperbolic hj' hu_gt
      (by convert hu_lt using 2; omega)).mpr hlog
  rw [lt_div_iff₀ hh]
  have : h / c < criticalPoint P (j - 1) - sortedRootAsc P (j - 1) := by
    dsimp [u] at hlt_cp; linarith
  rwa [one_div_mul_eq_div]

/-- Strict P. Andrews upper bound for strictly hyperbolic polynomials of degree `≥ 3`. -/
theorem andrews_strict_upper_bound (hP : IsStrictlyHyperbolic P) (hd : 3 ≤ P.natDegree)
    {j : ℕ} (hj1 : 1 ≤ j) (hjd : j < P.natDegree) :
    (criticalPoint P (j - 1) - sortedRootAsc P (j - 1)) /
        (sortedRootAsc P j - sortedRootAsc P (j - 1)) < (j : ℝ) / (j + 1 : ℝ) := by
  set Q := affineComp P (-1) 0
  have hneg1 : (-1 : ℝ) < 0 := by norm_num
  have hQ : IsStrictlyHyperbolic Q := (isStrictlyHyperbolic_affineComp_iff hneg1.ne).mpr hP
  have hdegQ : Q.natDegree = P.natDegree := natDegree_affineComp P hneg1.ne 0
  set k := P.natDegree - j
  have hk1 : 1 ≤ k := by omega
  have hkd : k < Q.natDegree := by omega
  have hlow := andrews_strict_lower_bound hQ (by omega) hk1 hkd
  have hr_k1 : sortedRootAsc Q (k - 1) = -sortedRootAsc P j := by
    rw [sortedRootAsc_affineComp_of_neg hP.isHyperbolic hneg1 0 (by omega),
      show P.natDegree - 1 - (k - 1) = j by omega]; ring
  have hr_k : sortedRootAsc Q k = -sortedRootAsc P (j - 1) := by
    rw [sortedRootAsc_affineComp_of_neg hP.isHyperbolic hneg1 0 (by omega),
      show P.natDegree - 1 - k = j - 1 by omega]; ring
  have hcp_k1 : criticalPoint Q (k - 1) = -criticalPoint P (j - 1) := by
    rw [criticalPoint_affineComp_of_neg hP.isHyperbolic hneg1 0 (by omega),
      show P.natDegree - 2 - (k - 1) = j - 1 by omega]; ring
  rw [hdegQ, hr_k1, hr_k, hcp_k1, show P.natDegree - k + 1 = j + 1 by omega] at hlow
  have hden : 0 < sortedRootAsc P j - sortedRootAsc P (j - 1) :=
    sub_pos.mpr (sortedRootAsc_strictMono_of_isStrictlyHyperbolic hP (by omega) hjd)
  have hden' : 0 < -sortedRootAsc P (j - 1) - -sortedRootAsc P j := by linarith
  have hpos1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hlow' := (div_lt_div_iff₀ hpos1 hden').mp hlow
  rw [div_lt_div_iff₀ hden hpos2]
  push_cast at hlow'
  nlinarith

end MidpointsAndAndrews

/-! ### Marcel Riesz's spacing theorem and midpoint gap inequalities -/

section MarcelRiesz

variable {P : ℝ[X]}

/-- Minimum distance between consecutive ordered roots (`P.natDegree ≥ 2`, else `0`). -/
@[expose] noncomputable def minRootGap (P : ℝ[X]) : ℝ :=
  if h : 2 ≤ P.natDegree then
    (Finset.univ : Finset (Fin (P.natDegree - 1))).inf'
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i ↦ sortedRootAsc P (i.val + 1) - sortedRootAsc P i.val)
  else 0

/-- Minimum distance between consecutive root midpoints (`P.natDegree ≥ 3`, else `0`). -/
@[expose] noncomputable def minMidpointGap (P : ℝ[X]) : ℝ :=
  if h : 3 ≤ P.natDegree then
    (Finset.univ : Finset (Fin (P.natDegree - 2))).inf'
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j ↦ orderedMidpoint P (j.val + 1) - orderedMidpoint P j.val)
  else 0

/-- Maximum distance between consecutive root midpoints (`P.natDegree ≥ 3`, else `0`). -/
@[expose] noncomputable def maxMidpointGap (P : ℝ[X]) : ℝ :=
  if h : 3 ≤ P.natDegree then
    (Finset.univ : Finset (Fin (P.natDegree - 2))).sup'
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j ↦ orderedMidpoint P (j.val + 1) - orderedMidpoint P j.val)
  else 0

/-- Minimum distance between consecutive critical points (`P.natDegree ≥ 3`, else `0`). -/
@[expose] noncomputable def minCriticalGap (P : ℝ[X]) : ℝ :=
  if h : 3 ≤ P.natDegree then
    (Finset.univ : Finset (Fin (P.natDegree - 2))).inf'
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j ↦ criticalPoint P (j.val + 1) - criticalPoint P j.val)
  else 0

/-- Maximum distance between consecutive critical points (`P.natDegree ≥ 3`, else `0`). -/
@[expose] noncomputable def maxCriticalGap (P : ℝ[X]) : ℝ :=
  if h : 3 ≤ P.natDegree then
    (Finset.univ : Finset (Fin (P.natDegree - 2))).sup'
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j ↦ criticalPoint P (j.val + 1) - criticalPoint P j.val)
  else 0

lemma minRootGap_def (P : ℝ[X]) :
    minRootGap P = if h : 2 ≤ P.natDegree then
      (Finset.univ : Finset (Fin (P.natDegree - 1))).inf'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i ↦ sortedRootAsc P (i.val + 1) - sortedRootAsc P i.val)
    else 0 := rfl

lemma minMidpointGap_def (P : ℝ[X]) :
    minMidpointGap P = if h : 3 ≤ P.natDegree then
      (Finset.univ : Finset (Fin (P.natDegree - 2))).inf'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j ↦ orderedMidpoint P (j.val + 1) - orderedMidpoint P j.val)
    else 0 := rfl

lemma maxMidpointGap_def (P : ℝ[X]) :
    maxMidpointGap P = if h : 3 ≤ P.natDegree then
      (Finset.univ : Finset (Fin (P.natDegree - 2))).sup'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j ↦ orderedMidpoint P (j.val + 1) - orderedMidpoint P j.val)
    else 0 := rfl

lemma minCriticalGap_def (P : ℝ[X]) :
    minCriticalGap P = if h : 3 ≤ P.natDegree then
      (Finset.univ : Finset (Fin (P.natDegree - 2))).inf'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j ↦ criticalPoint P (j.val + 1) - criticalPoint P j.val)
    else 0 := rfl

lemma maxCriticalGap_def (P : ℝ[X]) :
    maxCriticalGap P = if h : 3 ≤ P.natDegree then
      (Finset.univ : Finset (Fin (P.natDegree - 2))).sup'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j ↦ criticalPoint P (j.val + 1) - criticalPoint P j.val)
    else 0 := rfl

private lemma fin_inf'_congr {n m : ℕ} (f g : ℕ → ℝ) (hn : 0 < n) (hnm : n = m)
    (hfg : ∀ i, f i = g i) :
    (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ f i.val) =
      (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hnm ▸ hn⟩, Finset.mem_univ _⟩
        (fun i ↦ g i.val) := by
  subst hnm
  exact Finset.inf'_congr _ rfl fun i _ ↦ hfg i.val

private lemma fin_sup'_congr {n m : ℕ} (f g : ℕ → ℝ) (hn : 0 < n) (hnm : n = m)
    (hfg : ∀ i, f i = g i) :
    (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ f i.val) =
      (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hnm ▸ hn⟩, Finset.mem_univ _⟩
        (fun i ↦ g i.val) := by
  subst hnm
  exact Finset.sup'_congr _ rfl fun i _ ↦ hfg i.val

@[simp] lemma minRootGap_C_mul {c : ℝ} (hc : c ≠ 0) (P : ℝ[X]) :
    minRootGap (C c * P) = minRootGap P := by
  have hdeg : (C c * P).natDegree = P.natDegree := natDegree_C_mul hc
  unfold minRootGap; split_ifs with h1 h2
  · exact fin_inf'_congr (fun i ↦ sortedRootAsc (C c * P) (i + 1) - sortedRootAsc (C c * P) i)
      (fun i ↦ sortedRootAsc P (i + 1) - sortedRootAsc P i) (by omega) (by omega)
      fun i ↦ by simp [sortedRootAsc_C_mul hc]
  · omega
  · omega
  · rfl

@[simp] lemma minMidpointGap_C_mul {c : ℝ} (hc : c ≠ 0) (P : ℝ[X]) :
    minMidpointGap (C c * P) = minMidpointGap P := by
  have hdeg : (C c * P).natDegree = P.natDegree := natDegree_C_mul hc
  unfold minMidpointGap; split_ifs with h1 h2
  · exact fin_inf'_congr (fun i ↦ orderedMidpoint (C c * P) (i + 1) - orderedMidpoint (C c * P) i)
      (fun i ↦ orderedMidpoint P (i + 1) - orderedMidpoint P i) (by omega) (by omega)
      fun i ↦ by simp [orderedMidpoint_C_mul hc]
  · omega
  · omega
  · rfl

@[simp] lemma maxMidpointGap_C_mul {c : ℝ} (hc : c ≠ 0) (P : ℝ[X]) :
    maxMidpointGap (C c * P) = maxMidpointGap P := by
  have hdeg : (C c * P).natDegree = P.natDegree := natDegree_C_mul hc
  unfold maxMidpointGap; split_ifs with h1 h2
  · exact fin_sup'_congr (fun i ↦ orderedMidpoint (C c * P) (i + 1) - orderedMidpoint (C c * P) i)
      (fun i ↦ orderedMidpoint P (i + 1) - orderedMidpoint P i) (by omega) (by omega)
      fun i ↦ by simp [orderedMidpoint_C_mul hc]
  · omega
  · omega
  · rfl

@[simp] lemma minCriticalGap_C_mul {c : ℝ} (hc : c ≠ 0) (P : ℝ[X]) :
    minCriticalGap (C c * P) = minCriticalGap P := by
  have hdeg : (C c * P).natDegree = P.natDegree := natDegree_C_mul hc
  unfold minCriticalGap; split_ifs with h1 h2
  · exact fin_inf'_congr (fun i ↦ criticalPoint (C c * P) (i + 1) - criticalPoint (C c * P) i)
      (fun i ↦ criticalPoint P (i + 1) - criticalPoint P i) (by omega) (by omega)
      fun i ↦ by simp [criticalPoint_C_mul hc]
  · omega
  · omega
  · rfl

@[simp] lemma maxCriticalGap_C_mul {c : ℝ} (hc : c ≠ 0) (P : ℝ[X]) :
    maxCriticalGap (C c * P) = maxCriticalGap P := by
  have hdeg : (C c * P).natDegree = P.natDegree := natDegree_C_mul hc
  unfold maxCriticalGap; split_ifs with h1 h2
  · exact fin_sup'_congr (fun i ↦ criticalPoint (C c * P) (i + 1) - criticalPoint (C c * P) i)
      (fun i ↦ criticalPoint P (i + 1) - criticalPoint P i) (by omega) (by omega)
      fun i ↦ by simp [criticalPoint_C_mul hc]
  · omega
  · omega
  · rfl

lemma minRootGap_le_of_lt (hd : 2 ≤ P.natDegree) {i : ℕ} (hi : i + 1 < P.natDegree) :
    minRootGap P ≤ sortedRootAsc P (i + 1) - sortedRootAsc P i := by
  unfold minRootGap; split_ifs
  exact Finset.inf'_le (fun i : Fin (P.natDegree - 1) ↦
    sortedRootAsc P (i.val + 1) - sortedRootAsc P i.val)
    (Finset.mem_univ (⟨i, by omega⟩ : Fin (P.natDegree - 1)))

lemma minMidpointGap_le_of_lt (hd : 3 ≤ P.natDegree) {j : ℕ} (hj : j + 2 < P.natDegree) :
    minMidpointGap P ≤ orderedMidpoint P (j + 1) - orderedMidpoint P j := by
  unfold minMidpointGap; split_ifs
  exact Finset.inf'_le (fun j : Fin (P.natDegree - 2) ↦
    orderedMidpoint P (j.val + 1) - orderedMidpoint P j.val)
    (Finset.mem_univ (⟨j, by omega⟩ : Fin (P.natDegree - 2)))

lemma le_maxMidpointGap_of_lt (hd : 3 ≤ P.natDegree) {j : ℕ} (hj : j + 2 < P.natDegree) :
    orderedMidpoint P (j + 1) - orderedMidpoint P j ≤ maxMidpointGap P := by
  unfold maxMidpointGap; split_ifs
  exact Finset.le_sup' (fun j : Fin (P.natDegree - 2) ↦
    orderedMidpoint P (j.val + 1) - orderedMidpoint P j.val)
    (Finset.mem_univ (⟨j, by omega⟩ : Fin (P.natDegree - 2)))

lemma minCriticalGap_le_of_lt (hd : 3 ≤ P.natDegree) {j : ℕ} (hj : j + 2 < P.natDegree) :
    minCriticalGap P ≤ criticalPoint P (j + 1) - criticalPoint P j := by
  unfold minCriticalGap; split_ifs
  exact Finset.inf'_le (fun j : Fin (P.natDegree - 2) ↦
    criticalPoint P (j.val + 1) - criticalPoint P j.val)
    (Finset.mem_univ (⟨j, by omega⟩ : Fin (P.natDegree - 2)))

lemma le_maxCriticalGap_of_lt (hd : 3 ≤ P.natDegree) {j : ℕ} (hj : j + 2 < P.natDegree) :
    criticalPoint P (j + 1) - criticalPoint P j ≤ maxCriticalGap P := by
  unfold maxCriticalGap; split_ifs
  exact Finset.le_sup' (fun j : Fin (P.natDegree - 2) ↦
    criticalPoint P (j.val + 1) - criticalPoint P j.val)
    (Finset.mem_univ (⟨j, by omega⟩ : Fin (P.natDegree - 2)))

/-- Minimum root gap is at most minimum midpoint gap (`m^† ≤ m`). -/
theorem minRootGap_le_minMidpointGap (hd : 3 ≤ P.natDegree) :
    minRootGap P ≤ minMidpointGap P := by
  unfold minMidpointGap; split_ifs
  apply Finset.le_inf'; intro j _
  have h1 := minRootGap_le_of_lt (P := P) (by omega) (i := j.val) (by omega)
  have h2 := minRootGap_le_of_lt (P := P) (by omega) (i := j.val + 1) (by omega)
  simp only [orderedMidpoint_def]; linarith

/-- Maximum midpoint gap is at most maximum root gap (`M ≤ M^†`). -/
theorem maxMidpointGap_le_maxRootGap (hd : 3 ≤ P.natDegree) :
    maxMidpointGap P ≤
      (Finset.univ : Finset (Fin (P.natDegree - 1))).sup'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i ↦ sortedRootAsc P (i.val + 1) - sortedRootAsc P i.val) := by
  unfold maxMidpointGap; split_ifs
  apply Finset.sup'_le; intro j _
  have h1 : sortedRootAsc P (j.val + 1) - sortedRootAsc P j.val ≤
      (Finset.univ : Finset (Fin (P.natDegree - 1))).sup'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i ↦ sortedRootAsc P (i.val + 1) - sortedRootAsc P i.val) :=
    Finset.le_sup' (fun i : Fin (P.natDegree - 1) ↦
      sortedRootAsc P (i.val + 1) - sortedRootAsc P i.val)
      (Finset.mem_univ (⟨j.val, by omega⟩ : Fin (P.natDegree - 1)))
  have h2 : sortedRootAsc P (j.val + 2) - sortedRootAsc P (j.val + 1) ≤
      (Finset.univ : Finset (Fin (P.natDegree - 1))).sup'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i ↦ sortedRootAsc P (i.val + 1) - sortedRootAsc P i.val) :=
    Finset.le_sup' (fun i : Fin (P.natDegree - 1) ↦
      sortedRootAsc P (i.val + 1) - sortedRootAsc P i.val)
      (Finset.mem_univ (⟨j.val + 1, by omega⟩ : Fin (P.natDegree - 1)))
  simp only [orderedMidpoint_def]; linarith

/-- Marcel Riesz's spacing theorem (Stoyanoff, 1926): for a strictly hyperbolic polynomial of
degree `≥ 3`, the minimum gap between consecutive critical points strictly exceeds the minimum
gap between consecutive roots. -/
theorem minRootGap_lt_minCriticalGap_of_isStrictlyHyperbolic (hP : IsStrictlyHyperbolic P)
    (hd : 3 ≤ P.natDegree) : minRootGap P < minCriticalGap P := by
  unfold minCriticalGap; split_ifs
  refine (Finset.lt_inf'_iff _).mpr fun j _ ↦ ?_
  by_contra! hle
  set ξ₀ := criticalPoint P j.val
  set ξ₁ := criticalPoint P (j.val + 1)
  have hξ₀_gt : sortedRootAsc P j.val < ξ₀ := hP.sortedRootAsc_lt_criticalPoint (by omega)
  have hξ₀_lt : ξ₀ < sortedRootAsc P (j.val + 1) :=
    hP.criticalPoint_lt_sortedRootAsc_succ (by omega)
  have hξ₁_gt : sortedRootAsc P (j.val + 1) < ξ₁ := hP.sortedRootAsc_lt_criticalPoint (by omega)
  have hξ₁_lt : ξ₁ < sortedRootAsc P (j.val + 2) :=
    hP.criticalPoint_lt_sortedRootAsc_succ (by omega)
  have hev₀ : P.eval ξ₀ ≠ 0 :=
    eval_ne_zero_of_mem_Ioo_sortedRootAsc hP.isHyperbolic (by omega) hξ₀_gt hξ₀_lt
  have hev₁ : P.eval ξ₁ ≠ 0 :=
    eval_ne_zero_of_mem_Ioo_sortedRootAsc hP.isHyperbolic (by omega) hξ₁_gt hξ₁_lt
  have hsum₀ : ∑ i : Fin P.natDegree, 1 / (ξ₀ - sortedRootAsc P i.val) = 0 := by
    rw [← eval_derivative_div_eval_eq_sum_sortedRootAsc hP.isHyperbolic hev₀,
      eval_derivative_criticalPoint hP.isHyperbolic (by omega), zero_div]
  have hsum₁ : ∑ i : Fin P.natDegree, 1 / (ξ₁ - sortedRootAsc P i.val) = 0 := by
    rw [← eval_derivative_div_eval_eq_sum_sortedRootAsc hP.isHyperbolic hev₁,
      eval_derivative_criticalPoint hP.isHyperbolic (by omega), zero_div]
  have hleft : ∑ i : Fin (j.val + 1), 1 / (ξ₀ - sortedRootAsc P i.val) <
      ∑ k : Fin (j.val + 2), 1 / (ξ₁ - sortedRootAsc P k.val) := by
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero]
    have h0pos : 0 < 1 / (ξ₁ - sortedRootAsc P 0) := one_div_pos.mpr <| by
      have := sortedRootAsc_monotone hP.isHyperbolic (Nat.zero_le (j.val + 1)) (by omega)
      linarith
    have hpair : ∑ i : Fin (j.val + 1), 1 / (ξ₀ - sortedRootAsc P i.val) ≤
        ∑ i : Fin (j.val + 1), 1 / (ξ₁ - sortedRootAsc P i.succ.val) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hgap := minRootGap_le_of_lt (P := P) (by omega) (i := i.val) (by omega)
      have hden : 0 < ξ₁ - sortedRootAsc P (i.val + 1) := by
        have := sortedRootAsc_monotone hP.isHyperbolic
          (show i.val + 1 ≤ j.val + 1 by omega) (by omega)
        linarith
      exact one_div_le_one_div_of_le hden (by simp only [Fin.val_succ]; linarith)
    linarith
  have hright : ∑ k : Fin (P.natDegree - (j.val + 2)),
      1 / (sortedRootAsc P (k.val + (j.val + 2)) - ξ₁) <
      ∑ i : Fin (P.natDegree - (j.val + 1)),
      1 / (sortedRootAsc P (i.val + (j.val + 1)) - ξ₀) := by
    have hsplit : P.natDegree - (j.val + 1) = (P.natDegree - (j.val + 2)) + 1 := by omega
    have hcast := fin_sum_congr (fun t ↦ 1 / (sortedRootAsc P (t + (j.val + 1)) - ξ₀)) hsplit
    rw [hcast, Fin.sum_univ_castSucc]
    have hlast_pos : 0 < 1 / (sortedRootAsc P (P.natDegree - (j.val + 2) + (j.val + 1)) - ξ₀) := by
      refine one_div_pos.mpr ?_
      have := sortedRootAsc_monotone hP.isHyperbolic
        (show j.val + 1 ≤ P.natDegree - (j.val + 2) + (j.val + 1) by omega) (by omega)
      linarith
    have hpair : ∑ k : Fin (P.natDegree - (j.val + 2)),
        1 / (sortedRootAsc P (k.val + (j.val + 2)) - ξ₁) ≤
        ∑ k : Fin (P.natDegree - (j.val + 2)),
        1 / (sortedRootAsc P (k.val + (j.val + 1)) - ξ₀) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hgap := minRootGap_le_of_lt (P := P) (by omega) (i := k.val + (j.val + 1)) (by omega)
      have hden : 0 < sortedRootAsc P (k.val + (j.val + 1)) - ξ₀ := by
        have := sortedRootAsc_monotone hP.isHyperbolic
          (show j.val + 1 ≤ k.val + (j.val + 1) by omega) (by omega)
        linarith
      have hid : k.val + (j.val + 2) = k.val + (j.val + 1) + 1 := by omega
      rw [hid]; exact one_div_le_one_div_of_le hden (by linarith)
    simp only [Fin.val_castSucc, Fin.val_last]; linarith
  have hsplit₀ : ∑ i : Fin P.natDegree, 1 / (ξ₀ - sortedRootAsc P i.val) =
      ∑ i : Fin (j.val + 1), 1 / (ξ₀ - sortedRootAsc P i.val) -
      ∑ i : Fin (P.natDegree - (j.val + 1)), 1 / (sortedRootAsc P (i.val + (j.val + 1)) - ξ₀) := by
    have hcast := fin_sum_congr (fun t ↦ 1 / (ξ₀ - sortedRootAsc P t))
      (show P.natDegree = (j.val + 1) + (P.natDegree - (j.val + 1)) by omega)
    rw [hcast, Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.add_comm (j.val + 1), one_div, one_div, ← inv_neg]; congr 1; ring
  have hsplit₁ : ∑ k : Fin P.natDegree, 1 / (ξ₁ - sortedRootAsc P k.val) =
      ∑ k : Fin (j.val + 2), 1 / (ξ₁ - sortedRootAsc P k.val) -
      ∑ k : Fin (P.natDegree - (j.val + 2)), 1 / (sortedRootAsc P (k.val + (j.val + 2)) - ξ₁) := by
    have hcast := fin_sum_congr (fun t ↦ 1 / (ξ₁ - sortedRootAsc P t))
      (show P.natDegree = (j.val + 2) + (P.natDegree - (j.val + 2)) by omega)
    rw [hcast, Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_comm (j.val + 2), one_div, one_div, ← inv_neg]; congr 1; ring
  linarith

/-- Non-strict Marcel Riesz inequality for every hyperbolic polynomial of degree `≥ 3`. -/
theorem minRootGap_le_minCriticalGap (hP : IsHyperbolic P) (hd : 3 ≤ P.natDegree) :
    minRootGap P ≤ minCriticalGap P := by
  by_cases hst : IsStrictlyHyperbolic P
  · exact (minRootGap_lt_minCriticalGap_of_isStrictlyHyperbolic hst hd).le
  · have hnot : ¬ StrictMono (sortedRootAscTuple P) :=
      mt (isStrictlyHyperbolic_iff_strictMono_sortedRootAscTuple hP).mpr hst
    rw [StrictMono] at hnot; push Not at hnot
    obtain ⟨a, b, hab, hba⟩ := hnot
    have hba' : sortedRootAsc P b.val ≤ sortedRootAsc P a.val := hba
    have heq : sortedRootAsc P a.val = sortedRootAsc P (a.val + 1) :=
      le_antisymm (sortedRootAsc_monotone hP (Nat.le_succ _) (by omega))
        ((sortedRootAsc_monotone hP (Nat.succ_le_of_lt hab) b.isLt).trans hba')
    have hmin0 : minRootGap P ≤ 0 := by
      have := minRootGap_le_of_lt (P := P) (by omega) (i := a.val) (by omega); linarith
    have hcp_nonneg : 0 ≤ minCriticalGap P := by
      unfold minCriticalGap; split_ifs
      apply Finset.le_inf'; intro j _
      exact sub_nonneg.mpr (criticalPoint_monotone hP (Nat.le_succ _) (by omega))
    exact hmin0.trans hcp_nonneg

end MarcelRiesz

end PaperLib.Polynomial
