module

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Gauss–Legendre, Gauss–Lobatto–Legendre, and Closed Newton–Cotes Quadrature on `[0, 1]`

Orthogonality and strict root separation of shifted Legendre polynomials on `[0, 1]`, the
`(M + 1)`-point Gauss–Legendre and Gauss–Lobatto–Legendre unit quadrature rules (exactness of
degrees `2M + 1` and `2M - 1`, strict weight positivity, explicit low-order formulas, and endpoint
Lebesgue-sum amplification for non-Lobatto Gauss–Legendre nodes), and weight positivity / sign-flip
classification of closed Newton–Cotes rules through order `M = 8`.

## Main declarations

* `Quadrature.shiftedLegendreReal`: real-coefficient shifted Legendre polynomial on `[0, 1]`,
  with Rodrigues' formula `Quadrature.factorial_mul_shiftedLegendreReal_eq`, orthogonality
  `Quadrature.integral_shiftedLegendreReal_mul_eq_zero`, and unique strictly increasing roots in
  `(0, 1)` (`Quadrature.existsUnique_strictMono_roots_shiftedLegendreReal`).
* `Quadrature.gaussLegendreUnitNodes`, `Quadrature.gaussLegendreUnitRule`: `(M + 1)`-point
  Gauss–Legendre nodes and unit quadrature rule on `[0, 1]`, exact of degree `2 * M + 1`
  (`Quadrature.isExactOfDegree_gaussLegendreUnitRule`) with strictly positive weights
  (`Quadrature.isPositive_gaussLegendreUnitRule`), unit weight norm, explicit formulas for `M = 0`
  and `M = 1`, and strict endpoint Lebesgue-sum amplification
  `Quadrature.one_lt_lebesgueSum_gaussLegendreUnitNodes_one`.
* `Quadrature.existsUnique_strictMono_roots_derivative_shiftedLegendreReal`,
  `Quadrature.gaussLobattoUnitNodes`, `Quadrature.gaussLobattoUnitRule`: `(M + 1)`-point
  Gauss–Lobatto–Legendre nodes and unit quadrature rule on `[0, 1]` (`1 ≤ M`), exact of degree
  `2 * M - 1` (`Quadrature.isExactOfDegree_gaussLobattoUnitRule`) with strictly positive weights
  (`Quadrature.isPositive_gaussLobattoUnitRule`), Lobatto endpoints, unit weight norm, and
  coincidence with the trapezoidal rule at `M = 1`.
* `Quadrature.closedNewtonCotesRule_weights_pos_of_le_seven`: strict weight positivity of all
  closed Newton–Cotes rules for `1 ≤ M ≤ 7`.
* `Quadrature.closedNewtonCotesRule_eight_weights`,
  `Quadrature.closedNewtonCotesRule_eight_weight_six_neg`,
  `Quadrature.closedNewtonCotesRule_eight_weight_neg`,
  `Quadrature.not_isPositive_closedNewtonCotesRule_eight`,
  `Quadrature.one_lt_weightNorm_closedNewtonCotesRule_eight`: exact weights and first
  negative-weight instability of the `9`-point (`M = 8`) closed Newton–Cotes rule.
-/

@[expose] public section

open scoped Polynomial

namespace Quadrature

/-! ### Weight-norm identities for exact unit quadrature rules -/

/-- Every positive unit quadrature rule exact of any degree `d` has unit `ℓ¹` weight norm. -/
theorem UnitRule.weightNorm_eq_one_of_isPositive {n d : ℕ} {Q : UnitRule n}
    (hpos : Q.IsPositive) (hdeg : Q.IsExactOfDegree d) : Q.weightNorm = 1 := by
  rw [UnitRule.weightNorm_apply,
    Finset.sum_congr rfl fun j _ ↦ abs_of_pos (hpos j), hdeg.sum_weights]

/-- Every unit quadrature rule exact of any degree `d` has `ℓ¹` weight norm at least `1`. -/
theorem UnitRule.one_le_weightNorm_of_isExactOfDegree {n d : ℕ} {Q : UnitRule n}
    (hdeg : Q.IsExactOfDegree d) : 1 ≤ Q.weightNorm := by
  calc (1 : ℝ) = |∑ j : Fin n, Q.weights j| := by rw [hdeg.sum_weights, abs_one]
    _ ≤ ∑ j : Fin n, |Q.weights j| := Finset.abs_sum_le_sum_abs _ _
    _ = Q.weightNorm := rfl

/-! ### Polynomial calculus, Rolle separation, and orthogonality helpers -/

private theorem poly_eval_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private theorem map_iterate_derivative {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (k : ℕ) (p : R[X]) :
    (Polynomial.derivative^[k] p).map f = Polynomial.derivative^[k] (p.map f) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih, Polynomial.derivative_map]

private theorem exists_mul_eq_iterate_derivative_X_pow_mul_one_sub_X_pow :
    ∀ (k a b : ℕ), k ≤ a → k ≤ b →
      ∃ r : ℝ[X], Polynomial.derivative^[k] (Polynomial.X ^ a * (1 - Polynomial.X) ^ b) =
        Polynomial.X ^ (a - k) * (1 - Polynomial.X) ^ (b - k) * r
  | 0, _, _, _, _ => ⟨1, by simp⟩
  | k + 1, a, b, ha, hb => by
    obtain ⟨r, hr⟩ := exists_mul_eq_iterate_derivative_X_pow_mul_one_sub_X_pow k a b
      (Nat.le_of_succ_le ha) (Nat.le_of_succ_le hb)
    have hak : a - k = (a - (k + 1)) + 1 := by omega
    have hbk : b - k = (b - (k + 1)) + 1 := by omega
    set u : ℕ := a - (k + 1)
    set v : ℕ := b - (k + 1)
    refine ⟨((Polynomial.C ((u + 1 : ℕ) : ℝ) * (1 - Polynomial.X) -
        Polynomial.C ((v + 1 : ℕ) : ℝ) * Polynomial.X) * r +
        Polynomial.X * (1 - Polynomial.X) * r.derivative), ?_⟩
    rw [Function.iterate_succ_apply', hr, hak, hbk]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub, mul_one, mul_neg,
      Nat.add_sub_cancel, Polynomial.C_eq_natCast]
    ring

private theorem eval_iterate_derivative_X_pow_mul_one_sub_X_pow_endpoints {n k : ℕ} (hk : k < n) :
    (Polynomial.derivative^[k] (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval 0 = 0 ∧
      (Polynomial.derivative^[k]
        (Polynomial.X ^ n * (1 - Polynomial.X : ℝ[X]) ^ n)).eval 1 = 0 := by
  obtain ⟨r, hr⟩ := exists_mul_eq_iterate_derivative_X_pow_mul_one_sub_X_pow k n n hk.le hk.le
  have hpos : n - k ≠ 0 := by omega
  constructor <;> simp [hr, zero_pow hpos]

private theorem integral_poly_derivative_mul_eq_neg {u v : ℝ[X]}
    (hu0 : u.eval 0 = 0) (hu1 : u.eval 1 = 0) :
    ∫ x in (0 : ℝ)..1, u.derivative.eval x * v.eval x =
      -∫ x in (0 : ℝ)..1, u.eval x * v.derivative.eval x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun x ↦ v.eval x) (u' := fun x ↦ v.derivative.eval x)
    (v := fun x ↦ u.eval x) (v' := fun x ↦ u.derivative.eval x)
    (fun x _ ↦ v.hasDerivAt x) (fun x _ ↦ u.hasDerivAt x)
    ((poly_eval_continuous v.derivative).intervalIntegrable _ _)
    ((poly_eval_continuous u.derivative).intervalIntegrable _ _)
  simp only [hu0, hu1, mul_zero, sub_self, zero_sub] at hibp
  calc ∫ x in (0 : ℝ)..1, u.derivative.eval x * v.eval x
      = ∫ x in (0 : ℝ)..1, v.eval x * u.derivative.eval x := by simp_rw [mul_comm]
    _ = -∫ x in (0 : ℝ)..1, v.derivative.eval x * u.eval x := hibp
    _ = -∫ x in (0 : ℝ)..1, u.eval x * v.derivative.eval x := by simp_rw [mul_comm]

private theorem integral_poly_pos_of_nonneg_of_exists_pos {p : ℝ[X]}
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x)
    (hpos : ∃ c ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval c) :
    0 < ∫ x in (0 : ℝ)..1, p.eval x := by
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (0 : ℝ)) (b := 1) zero_lt_one continuousOn_const (poly_eval_continuous p).continuousOn
    (fun x hx ↦ hnonneg x (Set.Ioc_subset_Icc_self hx)) hpos

private theorem exists_strictMono_roots_derivative_of_strictMono_roots {k : ℕ} {p : ℝ[X]}
    {x : Fin (k + 1) → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hx_root : ∀ i, p.eval (x i) = 0) :
    ∃ y : Fin k → ℝ, StrictMono y ∧ (∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i, p.derivative.eval (y i) = 0) := by
  have hrolle : ∀ i : Fin k,
      ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), p.derivative.eval y = 0 := fun i ↦ by
    obtain ⟨y, hy_mem, hy_deriv⟩ := exists_deriv_eq_zero (f := fun t ↦ p.eval t)
      (hx_mono Fin.castSucc_lt_succ) (poly_eval_continuous p).continuousOn
      ((hx_root i.castSucc).trans (hx_root i.succ).symm)
    exact ⟨y, hy_mem, by rwa [(p.hasDerivAt y).deriv] at hy_deriv⟩
  choose y hy_mem hy_root using hrolle
  refine ⟨y, ?_, ?_, hy_root⟩
  · intro i j hij
    exact (hy_mem i).2.trans
      ((hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1)
  · intro i
    exact ⟨lt_of_le_of_lt (hx_mem i.castSucc).1 (hy_mem i).1,
      lt_of_lt_of_le (hy_mem i).2 (hx_mem i.succ).2⟩

private theorem unique_strictMono_roots_of_natDegree {n : ℕ} {p : ℝ[X]}
    (hp0 : p ≠ 0) (hdeg : p.natDegree = n) {ξ η : Fin n → ℝ}
    (hξ_mono : StrictMono ξ) (hξ_root : ∀ j, p.eval (ξ j) = 0)
    (hη_mono : StrictMono η) (hη_root : ∀ j, p.eval (η j) = 0) :
    η = ξ := by
  classical
  set S : Finset ℝ := p.roots.toFinset
  have hmem : ∀ (f : Fin n → ℝ), (∀ j, p.eval (f j) = 0) → ∀ j, f j ∈ S := fun f hf j ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (hf j))
  have hsub : Finset.univ.image ξ ⊆ S := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact hmem ξ hξ_root j
  have hcard_le : S.card ≤ n :=
    (Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hdeg.le)
  have hcard_ge : n ≤ S.card := by
    calc n = (Finset.univ.image ξ).card := by
          rw [Finset.card_image_of_injective _ hξ_mono.injective, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ S.card := Finset.card_le_card hsub
  have hcard : S.card = n := le_antisymm hcard_le hcard_ge
  rw [Finset.orderEmbOfFin_unique hcard (hmem η hη_root) hη_mono,
    Finset.orderEmbOfFin_unique hcard (hmem ξ hξ_root) hξ_mono]

private theorem isExactOfDegree_of_orthogonal_nodal_poly {M d : ℕ} (hd : M ≤ d)
    {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (P : ℝ[X]) (hP0 : P ≠ 0)
    (hPdeg : P.natDegree = M + 1) (hProot : ∀ j : Fin (M + 1), P.eval (ξ j) = 0)
    (hPortho : ∀ q : ℝ[X], q ≠ 0 → q.natDegree + (M + 1) ≤ d →
      ∫ x in (0 : ℝ)..1, P.eval x * q.eval x = 0) :
    (interpolatoryUnitRule ξ).IsExactOfDegree d := by
  intro p hp
  set q : ℝ[X] := p / P
  set r : ℝ[X] := p % P
  have hdiv : P * q + r = p := by rw [add_comm]; exact EuclideanDomain.mod_add_div p P
  have hr_deg : r.natDegree ≤ M := by
    have hlt : r.degree < P.degree := Polynomial.degree_mod_lt p hP0
    rcases eq_or_ne r 0 with hr0 | hr0
    · simp [hr0]
    · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hP0, hPdeg] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  have hnodes : ∀ j : Fin (M + 1), p.eval (ξ j) = r.eval (ξ j) := fun j ↦ by
    rw [← hdiv, Polynomial.eval_add, Polynomial.eval_mul, hProot j, zero_mul, zero_add]
  have hr_exact := isExactOfDegree_interpolatoryUnitRule hξ r hr_deg
  rw [(interpolatoryUnitRule ξ).eval_congr (f := fun t ↦ p.eval t) (g := fun t ↦ r.eval t) hnodes,
    hr_exact]
  have hsplit : ∫ t in (0 : ℝ)..1, p.eval t =
      (∫ t in (0 : ℝ)..1, P.eval t * q.eval t) + ∫ t in (0 : ℝ)..1, r.eval t := by
    have hfun : ∀ t : ℝ, p.eval t = P.eval t * q.eval t + r.eval t := fun t ↦ by
      rw [← hdiv, Polynomial.eval_add, Polynomial.eval_mul]
    simp_rw [hfun]
    exact intervalIntegral.integral_add
      (((poly_eval_continuous P).mul (poly_eval_continuous q)).intervalIntegrable _ _)
      ((poly_eval_continuous r).intervalIntegrable _ _)
  have hPq_int : ∫ t in (0 : ℝ)..1, P.eval t * q.eval t = 0 := by
    rcases eq_or_ne q 0 with hq0 | hq0
    · simp [hq0]
    · have hPq_le : (P * q).natDegree ≤ d := by
        rw [show P * q = p - r from eq_sub_of_add_eq hdiv]
        exact (Polynomial.natDegree_sub_le p r).trans (max_le hp (hr_deg.trans hd))
      rw [Polynomial.natDegree_mul hP0 hq0, hPdeg] at hPq_le
      exact hPortho q hq0 (by omega)
  rw [hsplit, hPq_int, zero_add]

private theorem pos_weight_of_factor_mul_sq {M d : ℕ} {Q : UnitRule (M + 1)}
    (hQ : Q.IsExactOfDegree d) (hξ : Function.Injective Q.nodes)
    (j : Fin (M + 1)) (a : ℝ[X]) (t : Finset (Fin (M + 1)))
    (hdeg : a.natDegree + 2 * t.card ≤ d)
    (hzero : ∀ i : Fin (M + 1), i ≠ j → a.eval (Q.nodes i) = 0 ∨ i ∈ t)
    (hj_notMem : j ∉ t) (ha_j : 0 < a.eval (Q.nodes j))
    (ha_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a.eval x)
    (hj_mem : Q.nodes j ∈ Set.Icc (0 : ℝ) 1) :
    0 < Q.weights j := by
  let q : ℝ[X] := ∏ k ∈ t, (Polynomial.X - Polynomial.C (Q.nodes k))
  let p : ℝ[X] := a * q ^ 2
  have hq_deg : q.natDegree = t.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ ↦ Polynomial.monic_X_sub_C _)]; simp
  have hp_deg : p.natDegree ≤ d := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have hq2 : (q ^ 2).natDegree ≤ 2 * t.card :=
      Polynomial.natDegree_pow_le.trans (by rw [hq_deg])
    omega
  have hq_j : q.eval (Q.nodes j) ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact fun hEq ↦ hj_notMem (hξ hEq ▸ hk)
  have hp_j : 0 < p.eval (Q.nodes j) := by
    simpa [p] using mul_pos ha_j (sq_pos_of_ne_zero hq_j)
  have hint : 0 < ∫ x in (0 : ℝ)..1, p.eval x :=
    integral_poly_pos_of_nonneg_of_exists_pos
      (fun x hx ↦ by simpa [p] using mul_nonneg (ha_nonneg x hx) (sq_nonneg _))
      ⟨Q.nodes j, hj_mem, hp_j⟩
  have heval : Q.eval (fun x ↦ p.eval x) = Q.weights j * p.eval (Q.nodes j) := by
    rw [UnitRule.eval_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), smul_eq_mul]
    have hsum0 : ∑ i ∈ Finset.univ.erase j, Q.weights i • p.eval (Q.nodes i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rcases hzero i (Finset.mem_erase.mp hi).1 with ha0 | hit
        · simp [p, ha0]
        · have hqi : q.eval (Q.nodes i) = 0 := by
            rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hit (by simp)
          simp [p, hqi]
    rw [hsum0, add_zero]
  have hprod : 0 < Q.weights j * p.eval (Q.nodes j) := by rw [← heval, hQ p hp_deg]; exact hint
  exact pos_of_mul_pos_left hprod hp_j.le

/-! ### Shifted Legendre polynomials on `[0, 1]` -/

/-- The `n`-th shifted Legendre polynomial on `[0, 1]` with real coefficients, obtained by
casting Mathlib's integer-coefficient `Polynomial.shiftedLegendre n` into `ℝ[X]`. -/
noncomputable def shiftedLegendreReal (n : ℕ) : ℝ[X] :=
  (Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)

theorem shiftedLegendreReal_def (n : ℕ) :
    shiftedLegendreReal n = (Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ) := rfl

@[simp, grind =]
theorem natDegree_shiftedLegendreReal (n : ℕ) : (shiftedLegendreReal n).natDegree = n := by
  rw [shiftedLegendreReal_def, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
    Polynomial.natDegree_shiftedLegendre]

/-- Every shifted Legendre polynomial `shiftedLegendreReal n` is nonzero. -/
theorem shiftedLegendreReal_ne_zero (n : ℕ) : shiftedLegendreReal n ≠ 0 := by
  intro h
  rw [shiftedLegendreReal_def] at h
  have h0 : Polynomial.shiftedLegendre n = 0 :=
    Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by simpa using h)
  have hdeg := Polynomial.degree_shiftedLegendre n
  rw [h0, Polynomial.degree_zero] at hdeg
  exact WithBot.natCast_ne_bot n hdeg.symm

/-- Rodrigues' formula in `ℝ[X]` for `shiftedLegendreReal n`:
`n! * P_n(X) = d^n/dX^n (X^n (1 - X)^n)`. -/
theorem factorial_mul_shiftedLegendreReal_eq (n : ℕ) :
    Polynomial.C (n.factorial : ℝ) * shiftedLegendreReal n =
      Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  rw [Polynomial.map_mul, Polynomial.map_natCast, map_iterate_derivative] at h
  simpa [shiftedLegendreReal_def, Polynomial.C_eq_natCast] using h

private theorem integral_iterate_derivative_rodrigues_mul (n : ℕ) :
    ∀ k ≤ n, ∀ q : ℝ[X],
      ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x *
            q.eval x =
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[n - k] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x *
            (Polynomial.derivative^[k] q).eval x
  | 0, _, q => by simp
  | k + 1, hk, q => by
    rw [integral_iterate_derivative_rodrigues_mul n k (Nat.le_of_succ_le hk) q]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hlt : n - (k + 1) < n := by omega
    obtain ⟨h0, h1⟩ := eval_iterate_derivative_X_pow_mul_one_sub_X_pow_endpoints hlt
    rw [hsub, Function.iterate_succ_apply', integral_poly_derivative_mul_eq_neg h0 h1,
      ← Function.iterate_succ_apply' Polynomial.derivative k q]
    ring

/-- **Orthogonality of shifted Legendre polynomials on `[0, 1]`**: for every polynomial `q : ℝ[X]`
of degree strictly less than `n`, `∫ x in 0..1, (shiftedLegendreReal n).eval x * q.eval x = 0`. -/
theorem integral_shiftedLegendreReal_mul_eq_zero {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < n) :
    ∫ x in (0 : ℝ)..1, (shiftedLegendreReal n).eval x * q.eval x = 0 := by
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hprod : (n.factorial : ℝ) *
      ∫ x in (0 : ℝ)..1, (shiftedLegendreReal n).eval x * q.eval x = 0 := by
    rw [← intervalIntegral.integral_const_mul]
    have hfun : ∀ x : ℝ, (n.factorial : ℝ) * ((shiftedLegendreReal n).eval x * q.eval x) =
        (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x *
          q.eval x := fun x ↦ by
      have hx := congrArg (Polynomial.eval x) (factorial_mul_shiftedLegendreReal_eq n)
      simp only [Polynomial.eval_mul, Polynomial.eval_C] at hx
      rw [← mul_assoc, hx]
    simp_rw [hfun]
    rw [integral_iterate_derivative_rodrigues_mul n n le_rfl q,
      Polynomial.iterate_derivative_eq_zero hq]
    simp
  exact (mul_eq_zero.mp hprod).resolve_left hfac_ne

private theorem strictMono_padEndpoints {k : ℕ} {z : Fin k → ℝ} (hz_mono : StrictMono z)
    (hz_Ioo : ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMono (fun i : Fin (k + 2) ↦
      if hi0 : i.val = 0 then (0 : ℝ)
      else if hik : i.val = k + 1 then 1
      else z ⟨i.val - 1, by omega⟩) := by
  intro i j hij
  dsimp only
  split_ifs with hi0 hik hj0 hjk
  · omega
  · exact zero_lt_one
  · exact (hz_Ioo _).1
  · omega
  · omega
  · omega
  · omega
  · exact (hz_Ioo _).2
  · exact hz_mono (by simp [Fin.lt_def]; omega)

private theorem exists_strictMono_roots_iterate_derivative_rodrigues (n : ℕ) :
    ∀ k ≤ n, ∃ ξ : Fin k → ℝ, StrictMono ξ ∧ (∀ j, ξ j ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ j, (Polynomial.derivative^[k] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval (ξ j) = 0
  | 0, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | k + 1, hk => by
    obtain ⟨z, hz_mono, hz_Ioo, hz_root⟩ :=
      exists_strictMono_roots_iterate_derivative_rodrigues n k (Nat.le_of_succ_le hk)
    obtain ⟨h0, h1⟩ := eval_iterate_derivative_X_pow_mul_one_sub_X_pow_endpoints
      (Nat.lt_of_succ_le hk)
    let x : Fin (k + 2) → ℝ := fun i ↦
      if hi0 : i.val = 0 then 0 else if hik : i.val = k + 1 then 1 else z ⟨i.val - 1, by omega⟩
    have hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      dsimp only [x]; split_ifs
      · exact Set.left_mem_Icc.mpr zero_le_one
      · exact Set.right_mem_Icc.mpr zero_le_one
      · exact Set.Ioo_subset_Icc_self (hz_Ioo _)
    have hx_root : ∀ i,
        (Polynomial.derivative^[k] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval (x i) = 0 :=
      fun i ↦ by dsimp only [x]; split_ifs <;> [exact h0; exact h1; exact hz_root _]
    obtain ⟨y, hy_mono, hy_Ioo, hy_root⟩ := exists_strictMono_roots_derivative_of_strictMono_roots
      (strictMono_padEndpoints hz_mono hz_Ioo) hx_mem hx_root
    exact ⟨y, hy_mono, hy_Ioo, fun j ↦ by simpa [Function.iterate_succ_apply'] using hy_root j⟩

/-- **Unique strict root separation for shifted Legendre polynomials**: for every `n : ℕ`,
`shiftedLegendreReal n` has a unique strictly increasing `n`-tuple of roots in `(0, 1)`. -/
theorem existsUnique_strictMono_roots_shiftedLegendreReal (n : ℕ) :
    ∃! ξ : Fin n → ℝ, StrictMono ξ ∧ (∀ j, ξ j ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ j, (shiftedLegendreReal n).eval (ξ j) = 0 := by
  obtain ⟨ξ, hξ_mono, hξ_Ioo, hξ_rod⟩ :=
    exists_strictMono_roots_iterate_derivative_rodrigues n n le_rfl
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hξ_root : ∀ j, (shiftedLegendreReal n).eval (ξ j) = 0 := fun j ↦ by
    have hj := congrArg (Polynomial.eval (ξ j)) (factorial_mul_shiftedLegendreReal_eq n)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hξ_rod j] at hj
    exact (mul_eq_zero.mp hj).resolve_left hfac_ne
  refine ⟨ξ, ⟨hξ_mono, hξ_Ioo, hξ_root⟩, fun η ⟨hη_mono, _, hη_root⟩ ↦ ?_⟩
  exact unique_strictMono_roots_of_natDegree (shiftedLegendreReal_ne_zero n)
    (natDegree_shiftedLegendreReal n) hξ_mono hξ_root hη_mono hη_root

/-! ### Gauss–Legendre nodes and quadrature rules on `[0, 1]` -/

/-- The `M + 1` strictly increasing Gauss–Legendre nodes in `(0, 1)`, i.e. the roots of
`shiftedLegendreReal (M + 1)`. -/
noncomputable def gaussLegendreUnitNodes (M : ℕ) : Fin (M + 1) → ℝ :=
  (existsUnique_strictMono_roots_shiftedLegendreReal (M + 1)).choose

/-- The Gauss–Legendre nodes on `[0, 1]` are strictly increasing. -/
theorem strictMono_gaussLegendreUnitNodes (M : ℕ) : StrictMono (gaussLegendreUnitNodes M) :=
  (existsUnique_strictMono_roots_shiftedLegendreReal (M + 1)).choose_spec.1.1

/-- The Gauss–Legendre nodes on `[0, 1]` are pairwise distinct. -/
theorem injective_gaussLegendreUnitNodes (M : ℕ) :
    Function.Injective (gaussLegendreUnitNodes M) :=
  (strictMono_gaussLegendreUnitNodes M).injective

/-- Every Gauss–Legendre node lies in the open unit interval `(0, 1)`. -/
theorem gaussLegendreUnitNodes_mem_Ioo (M : ℕ) (j : Fin (M + 1)) :
    gaussLegendreUnitNodes M j ∈ Set.Ioo (0 : ℝ) 1 :=
  (existsUnique_strictMono_roots_shiftedLegendreReal (M + 1)).choose_spec.1.2.1 j

/-- Every Gauss–Legendre node lies in the closed unit interval `[0, 1]`. -/
theorem gaussLegendreUnitNodes_mem_Icc (M : ℕ) (j : Fin (M + 1)) :
    gaussLegendreUnitNodes M j ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (gaussLegendreUnitNodes_mem_Ioo M j)

/-- Every Gauss–Legendre node is a root of `shiftedLegendreReal (M + 1)`. -/
theorem eval_shiftedLegendreReal_gaussLegendreUnitNodes (M : ℕ) (j : Fin (M + 1)) :
    (shiftedLegendreReal (M + 1)).eval (gaussLegendreUnitNodes M j) = 0 :=
  (existsUnique_strictMono_roots_shiftedLegendreReal (M + 1)).choose_spec.1.2.2 j

/-- Uniqueness characterization of `gaussLegendreUnitNodes M`: any strictly increasing
`(M + 1)`-tuple of roots of `shiftedLegendreReal (M + 1)` coincides with
`gaussLegendreUnitNodes M`. -/
theorem eq_gaussLegendreUnitNodes_of_strictMono_roots {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hmono : StrictMono ξ) (hroot : ∀ j, (shiftedLegendreReal (M + 1)).eval (ξ j) = 0) :
    ξ = gaussLegendreUnitNodes M :=
  unique_strictMono_roots_of_natDegree (shiftedLegendreReal_ne_zero (M + 1))
    (natDegree_shiftedLegendreReal (M + 1)) (strictMono_gaussLegendreUnitNodes M)
    (eval_shiftedLegendreReal_gaussLegendreUnitNodes M) hmono hroot

/-- The `(M + 1)`-point Gauss–Legendre unit quadrature rule on `[0, 1]`. -/
noncomputable def gaussLegendreUnitRule (M : ℕ) : UnitRule (M + 1) :=
  interpolatoryUnitRule (gaussLegendreUnitNodes M)

theorem gaussLegendreUnitRule_def (M : ℕ) :
    gaussLegendreUnitRule M = interpolatoryUnitRule (gaussLegendreUnitNodes M) := rfl

@[simp, grind =]
theorem gaussLegendreUnitRule_nodes (M : ℕ) :
    (gaussLegendreUnitRule M).nodes = gaussLegendreUnitNodes M := rfl

@[simp, grind =]
theorem gaussLegendreUnitRule_weights (M : ℕ) (j : Fin (M + 1)) :
    (gaussLegendreUnitRule M).weights j =
      ∫ t in (0 : ℝ)..1, (Lagrange.basis Finset.univ (gaussLegendreUnitNodes M) j).eval t := rfl

/-- All nodes of `gaussLegendreUnitRule M` lie in `[0, 1]`. -/
theorem isInUnitInterval_gaussLegendreUnitRule (M : ℕ) :
    (gaussLegendreUnitRule M).IsInUnitInterval :=
  gaussLegendreUnitNodes_mem_Icc M

/-- **Gauss–Legendre polynomial exactness**: the `(M + 1)`-point Gauss–Legendre rule on `[0, 1]`
integrates every polynomial of degree at most `2 * M + 1` exactly. -/
theorem isExactOfDegree_gaussLegendreUnitRule (M : ℕ) :
    (gaussLegendreUnitRule M).IsExactOfDegree (2 * M + 1) :=
  isExactOfDegree_of_orthogonal_nodal_poly (by omega) (injective_gaussLegendreUnitNodes M)
    (shiftedLegendreReal (M + 1)) (shiftedLegendreReal_ne_zero (M + 1))
    (natDegree_shiftedLegendreReal (M + 1))
    (eval_shiftedLegendreReal_gaussLegendreUnitNodes M)
    fun _ _ hdeg ↦ integral_shiftedLegendreReal_mul_eq_zero (by omega)

/-- **Strict weight positivity of Gauss–Legendre quadrature**: every weight of
`gaussLegendreUnitRule M` is strictly positive. -/
theorem isPositive_gaussLegendreUnitRule (M : ℕ) : (gaussLegendreUnitRule M).IsPositive := fun j ↦
  pos_weight_of_factor_mul_sq (isExactOfDegree_gaussLegendreUnitRule M)
    (injective_gaussLegendreUnitNodes M) j 1 (Finset.univ.erase j)
    (by rw [Polynomial.natDegree_one, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]; omega)
    (fun i hi ↦ Or.inr (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
    (Finset.notMem_erase j _) (by simp) (fun _ _ ↦ by simp)
    (gaussLegendreUnitNodes_mem_Icc M j)

/-- The `ℓ¹` weight norm of every Gauss–Legendre rule on `[0, 1]` equals `1`. -/
theorem weightNorm_gaussLegendreUnitRule (M : ℕ) : (gaussLegendreUnitRule M).weightNorm = 1 :=
  UnitRule.weightNorm_eq_one_of_isPositive (isPositive_gaussLegendreUnitRule M)
    (isExactOfDegree_gaussLegendreUnitRule M)

/-! ### Explicit low-order Gauss–Legendre formulas and endpoint Lebesgue amplification -/

private theorem shiftedLegendreReal_one_eval (x : ℝ) :
    (shiftedLegendreReal 1).eval x = 1 - 2 * x := by
  simp only [shiftedLegendreReal_def, Polynomial.shiftedLegendre, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num
  ring

private theorem shiftedLegendreReal_two_eval (x : ℝ) :
    (shiftedLegendreReal 2).eval x = 1 - 6 * x + 6 * x ^ 2 := by
  have hc42 : Nat.choose 4 2 = 6 := by decide
  simp only [shiftedLegendreReal_def, Polynomial.shiftedLegendre, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [hc42]
  ring

/-- The unique `1`-point Gauss–Legendre node on `[0, 1]` is `1 / 2`. -/
theorem gaussLegendreUnitNodes_zero_zero : gaussLegendreUnitNodes 0 0 = 1 / 2 := by
  have hEq : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) = gaussLegendreUnitNodes 0 :=
    eq_gaussLegendreUnitNodes_of_strictMono_roots (fun i j hij ↦ by omega) fun j ↦ by
      rw [shiftedLegendreReal_one_eval]; norm_num
  exact (congrFun hEq 0).symm

/-- The unique weight of the `1`-point Gauss–Legendre rule on `[0, 1]` is `1`. -/
theorem gaussLegendreUnitRule_zero_weights_zero : (gaussLegendreUnitRule 0).weights 0 = 1 := by
  simp

private theorem gaussLegendreUnitNodes_one_eq :
    gaussLegendreUnitNodes 1 =
      ![(Real.sqrt 3 - 1) / (2 * Real.sqrt 3), (Real.sqrt 3 + 1) / (2 * Real.sqrt 3)] := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmono : StrictMono
      ![(Real.sqrt 3 - 1) / (2 * Real.sqrt 3), (Real.sqrt 3 + 1) / (2 * Real.sqrt 3)] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hij ⊢
    · exact absurd hij (lt_irrefl _)
    · exact div_lt_div_of_pos_right (by linarith) (by positivity)
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  have hroot : ∀ j : Fin 2, (shiftedLegendreReal 2).eval
      (![(Real.sqrt 3 - 1) / (2 * Real.sqrt 3), (Real.sqrt 3 + 1) / (2 * Real.sqrt 3)] j) = 0 := by
    intro j
    fin_cases j <;> simp only [shiftedLegendreReal_two_eval, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · field_simp [hpos.ne']; nlinarith [hsq]
    · field_simp [hpos.ne']; nlinarith [hsq]
  exact (eq_gaussLegendreUnitNodes_of_strictMono_roots hmono hroot).symm

/-- First node of the `2`-point Gauss–Legendre rule on `[0, 1]`. -/
theorem gaussLegendreUnitNodes_one_zero :
    gaussLegendreUnitNodes 1 0 = (Real.sqrt 3 - 1) / (2 * Real.sqrt 3) := by
  rw [gaussLegendreUnitNodes_one_eq]; rfl

/-- Second node of the `2`-point Gauss–Legendre rule on `[0, 1]`. -/
theorem gaussLegendreUnitNodes_one_one :
    gaussLegendreUnitNodes 1 1 = (Real.sqrt 3 + 1) / (2 * Real.sqrt 3) := by
  rw [gaussLegendreUnitNodes_one_eq]; rfl

private theorem gaussLegendreUnitRule_one_weights_eq :
    (gaussLegendreUnitRule 1).weights = ![(1 / 2 : ℝ), 1 / 2] := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let Q : UnitRule 2 := ⟨gaussLegendreUnitNodes 1, ![(1 / 2 : ℝ), 1 / 2]⟩
  have hQ : Q.IsExactOfDegree 1 := UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · simp only [Q, UnitRule.eval_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, pow_zero, Nat.cast_zero]
      norm_num
    · simp only [Q, UnitRule.eval_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, pow_one,
        gaussLegendreUnitNodes_one_zero, gaussLegendreUnitNodes_one_one, Nat.cast_one]
      field_simp [hpos.ne']; ring
  have hEq : Q = gaussLegendreUnitRule 1 :=
    eq_interpolatoryUnitRule_of_isExactOfDegree (injective_gaussLegendreUnitNodes 1) hQ
  exact (congrArg UnitRule.weights hEq).symm

/-- First weight of the `2`-point Gauss–Legendre rule on `[0, 1]`. -/
theorem gaussLegendreUnitRule_one_weights_zero : (gaussLegendreUnitRule 1).weights 0 = 1 / 2 := by
  rw [gaussLegendreUnitRule_one_weights_eq]; rfl

/-- Second weight of the `2`-point Gauss–Legendre rule on `[0, 1]`. -/
theorem gaussLegendreUnitRule_one_weights_one : (gaussLegendreUnitRule 1).weights 1 = 1 / 2 := by
  rw [gaussLegendreUnitRule_one_weights_eq]; rfl

/-- **Endpoint Lebesgue-sum amplification for non-Lobatto Gauss–Legendre nodes**: at `M = 1`,
`Lagrange.lebesgueSum (gaussLegendreUnitNodes 1) 1 = √3 > 1`. -/
theorem one_lt_lebesgueSum_gaussLegendreUnitNodes_one :
    1 < Lagrange.lebesgueSum (gaussLegendreUnitNodes 1) 1 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hgt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hbasis0 : (Lagrange.basis Finset.univ (gaussLegendreUnitNodes 1) 0).eval 1 =
      -(Real.sqrt 3 - 1) / 2 := by
    rw [Lagrange.basis, he0, Finset.prod_singleton, Lagrange.basisDivisor]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      gaussLegendreUnitNodes_one_zero, gaussLegendreUnitNodes_one_one]
    field_simp [hpos.ne']; ring
  have hbasis1 : (Lagrange.basis Finset.univ (gaussLegendreUnitNodes 1) 1).eval 1 =
      (Real.sqrt 3 + 1) / 2 := by
    rw [Lagrange.basis, he1, Finset.prod_singleton, Lagrange.basisDivisor]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      gaussLegendreUnitNodes_one_zero, gaussLegendreUnitNodes_one_one]
    field_simp [hpos.ne']; ring
  rw [Lagrange.lebesgueSum_apply, Fin.sum_univ_two, hbasis0, hbasis1,
    abs_of_neg (by linarith), abs_of_pos (by linarith)]
  linarith

/-! ### Gauss–Lobatto–Legendre nodes and quadrature rules on `[0, 1]` -/

/-- **Unique strict root separation for derivatives of shifted Legendre polynomials**: for every
`1 ≤ M`, `(shiftedLegendreReal M).derivative` has a unique strictly increasing `(M - 1)`-tuple of
roots in `(0, 1)`. -/
theorem existsUnique_strictMono_roots_derivative_shiftedLegendreReal {M : ℕ} (hM : 1 ≤ M) :
    ∃! ζ : Fin (M - 1) → ℝ, StrictMono ζ ∧ (∀ i, ζ i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ i, (shiftedLegendreReal M).derivative.eval (ζ i) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hm_sub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hm_sub]
  obtain ⟨ζ, hζ_mono, hζ_Ioo, hζ_root⟩ :=
    exists_strictMono_roots_derivative_of_strictMono_roots
      (strictMono_gaussLegendreUnitNodes m) (gaussLegendreUnitNodes_mem_Icc m)
      (eval_shiftedLegendreReal_gaussLegendreUnitNodes m)
  have hdeg_deriv : (shiftedLegendreReal (m + 1)).derivative.natDegree = m := by
    rw [Polynomial.natDegree_derivative, natDegree_shiftedLegendreReal, Nat.add_sub_cancel]
  have hderiv_ne : (shiftedLegendreReal (m + 1)).derivative ≠ 0 := by
    intro h0
    have hlc : (shiftedLegendreReal (m + 1)).derivative.coeff m = 0 := by simp [h0]
    rw [Polynomial.coeff_derivative] at hlc
    have hlead : (shiftedLegendreReal (m + 1)).coeff (m + 1) ≠ 0 := by
      have hne0 := Polynomial.leadingCoeff_ne_zero.mpr (shiftedLegendreReal_ne_zero (m + 1))
      rwa [Polynomial.leadingCoeff, natDegree_shiftedLegendreReal] at hne0
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    exact hlead ((mul_eq_zero.mp (by simpa using hlc)).resolve_right hne)
  refine ⟨ζ, ⟨hζ_mono, hζ_Ioo, hζ_root⟩, fun η ⟨hη_mono, _, hη_root⟩ ↦ ?_⟩
  exact unique_strictMono_roots_of_natDegree hderiv_ne hdeg_deriv hζ_mono hζ_root hη_mono hη_root

/-- Orthogonality of the Gauss–Lobatto nodal polynomial
`X * (1 - X) * (shiftedLegendreReal M).derivative` on `[0, 1]` against every polynomial `q` of
degree strictly less than `M - 1` (`1 ≤ M`). -/
theorem integral_lobattoPoly_mul_eq_zero {M : ℕ} (hM : 1 ≤ M) {q : ℝ[X]}
    (hq : q.natDegree < M - 1) :
    ∫ x in (0 : ℝ)..1,
      (Polynomial.X * (1 - Polynomial.X) * (shiftedLegendreReal M).derivative).eval x *
        q.eval x = 0 := by
  let u : ℝ[X] := Polynomial.X * (1 - Polynomial.X) * q
  have hu_deg : u.derivative.natDegree < M := by
    have h1X : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hX1 : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add Polynomial.natDegree_X_le h1X)
    have hu_le : u.natDegree ≤ 2 + q.natDegree :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right hX1 _)
    have hdu_le : u.derivative.natDegree ≤ u.natDegree - 1 := Polynomial.natDegree_derivative_le u
    omega
  have hfun : ∀ x : ℝ,
      (Polynomial.X * (1 - Polynomial.X) * (shiftedLegendreReal M).derivative).eval x * q.eval x =
        u.eval x * (shiftedLegendreReal M).derivative.eval x := fun x ↦ by
    simp only [u, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    ring
  simp_rw [hfun]
  have hibp := integral_poly_derivative_mul_eq_neg (u := u) (v := shiftedLegendreReal M)
    (by simp [u]) (by simp [u])
  have hzero : ∫ x in (0 : ℝ)..1, u.derivative.eval x * (shiftedLegendreReal M).eval x = 0 := by
    simpa [mul_comm] using integral_shiftedLegendreReal_mul_eq_zero hu_deg
  linarith

/-- The `(M + 1)`-point Gauss–Lobatto–Legendre nodes on `[0, 1]`: for `M ≥ 1`, the endpoints `0`
and `1` together with the `M - 1` strictly increasing roots of `(shiftedLegendreReal M).derivative`
in `(0, 1)`; for `M = 0`, the single node `0`. -/
noncomputable def gaussLobattoUnitNodes : (M : ℕ) → Fin (M + 1) → ℝ
  | 0, _ => 0
  | m + 1, j =>
    if hj0 : j.val = 0 then 0
    else if hjm : j.val = m + 1 then 1
    else
      (existsUnique_strictMono_roots_derivative_shiftedLegendreReal (Nat.succ_pos m)).choose
        ⟨j.val - 1, by omega⟩

/-- The initial Gauss–Lobatto–Legendre node is always `0`. -/
theorem gaussLobattoUnitNodes_zero (M : ℕ) : gaussLobattoUnitNodes M 0 = 0 := by
  cases M <;> simp [gaussLobattoUnitNodes]

/-- For `1 ≤ M`, the final Gauss–Lobatto–Legendre node is `1`. -/
theorem gaussLobattoUnitNodes_last {M : ℕ} (hM : 1 ≤ M) :
    gaussLobattoUnitNodes M (Fin.last M) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  simp [gaussLobattoUnitNodes]

private theorem gaussLobattoUnitNodes_interior_spec {m : ℕ} {j : Fin (m + 2)}
    (hj0 : j.val ≠ 0) (hjm : j.val ≠ m + 1) :
    gaussLobattoUnitNodes (m + 1) j ∈ Set.Ioo (0 : ℝ) 1 ∧
      (shiftedLegendreReal (m + 1)).derivative.eval (gaussLobattoUnitNodes (m + 1) j) = 0 := by
  have hspec :=
    (existsUnique_strictMono_roots_derivative_shiftedLegendreReal (Nat.succ_pos m)).choose_spec.1
  simp only [gaussLobattoUnitNodes, hj0, hjm, ↓reduceDIte]
  exact ⟨hspec.2.1 ⟨j.val - 1, by omega⟩, hspec.2.2 ⟨j.val - 1, by omega⟩⟩

/-- For `1 ≤ M`, the Gauss–Lobatto–Legendre nodes on `[0, 1]` are strictly increasing. -/
theorem strictMono_gaussLobattoUnitNodes {M : ℕ} (hM : 1 ≤ M) :
    StrictMono (gaussLobattoUnitNodes M) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hspec :=
    (existsUnique_strictMono_roots_derivative_shiftedLegendreReal (Nat.succ_pos m)).choose_spec.1
  exact strictMono_padEndpoints hspec.1 hspec.2.1

/-- For every `M : ℕ`, the Gauss–Lobatto–Legendre nodes on `[0, 1]` are pairwise distinct. -/
theorem injective_gaussLobattoUnitNodes (M : ℕ) :
    Function.Injective (gaussLobattoUnitNodes M) := by
  cases M with
  | zero => intro i j _; fin_cases i; fin_cases j; rfl
  | succ m => exact (strictMono_gaussLobattoUnitNodes (Nat.succ_pos m)).injective

/-- Every Gauss–Lobatto–Legendre node lies in `[0, 1]`. -/
theorem gaussLobattoUnitNodes_mem_Icc (M : ℕ) (j : Fin (M + 1)) :
    gaussLobattoUnitNodes M j ∈ Set.Icc (0 : ℝ) 1 := by
  cases M with
  | zero => simp [gaussLobattoUnitNodes]
  | succ m =>
    by_cases hj0 : j.val = 0
    · simp [gaussLobattoUnitNodes, hj0]
    · by_cases hjm : j.val = m + 1
      · simp [gaussLobattoUnitNodes, hjm]
      · exact Set.Ioo_subset_Icc_self (gaussLobattoUnitNodes_interior_spec hj0 hjm).1

/-- For `1 ≤ M`, every Gauss–Lobatto–Legendre node is a root of
`X * (1 - X) * (shiftedLegendreReal M).derivative`. -/
theorem eval_lobattoPoly_gaussLobattoUnitNodes {M : ℕ} (hM : 1 ≤ M) (j : Fin (M + 1)) :
    (Polynomial.X * (1 - Polynomial.X) * (shiftedLegendreReal M).derivative).eval
      (gaussLobattoUnitNodes M j) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    simp [hj, gaussLobattoUnitNodes_zero]
  · by_cases hjm : j.val = m + 1
    · have hj : j = Fin.last (m + 1) := Fin.ext hjm
      simp [hj, gaussLobattoUnitNodes_last (Nat.succ_pos m)]
    · rw [Polynomial.eval_mul, (gaussLobattoUnitNodes_interior_spec hj0 hjm).2, mul_zero]

/-- The `(M + 1)`-point Gauss–Lobatto–Legendre unit quadrature rule on `[0, 1]`. -/
noncomputable def gaussLobattoUnitRule (M : ℕ) : UnitRule (M + 1) :=
  interpolatoryUnitRule (gaussLobattoUnitNodes M)

theorem gaussLobattoUnitRule_def (M : ℕ) :
    gaussLobattoUnitRule M = interpolatoryUnitRule (gaussLobattoUnitNodes M) := rfl

@[simp, grind =]
theorem gaussLobattoUnitRule_nodes (M : ℕ) :
    (gaussLobattoUnitRule M).nodes = gaussLobattoUnitNodes M := rfl

@[simp, grind =]
theorem gaussLobattoUnitRule_weights (M : ℕ) (j : Fin (M + 1)) :
    (gaussLobattoUnitRule M).weights j =
      ∫ t in (0 : ℝ)..1, (Lagrange.basis Finset.univ (gaussLobattoUnitNodes M) j).eval t := rfl

/-- Every Gauss–Lobatto–Legendre unit rule has all its nodes in `[0, 1]`. -/
theorem isInUnitInterval_gaussLobattoUnitRule (M : ℕ) :
    (gaussLobattoUnitRule M).IsInUnitInterval :=
  gaussLobattoUnitNodes_mem_Icc M

/-- For `1 ≤ M`, `gaussLobattoUnitRule M` is of Lobatto type (`nodes 0 = 0`,
`nodes (Fin.last M) = 1`). -/
theorem isLobatto_gaussLobattoUnitRule {M : ℕ} (hM : 1 ≤ M) :
    (gaussLobattoUnitRule M).IsLobatto :=
  ⟨gaussLobattoUnitNodes_zero M, gaussLobattoUnitNodes_last hM⟩

/-- **Gauss–Lobatto–Legendre polynomial exactness**: for `1 ≤ M`, the `(M + 1)`-point
Gauss–Lobatto–Legendre rule on `[0, 1]` integrates every polynomial of degree at most `2 * M - 1`
exactly. -/
theorem isExactOfDegree_gaussLobattoUnitRule {M : ℕ} (hM : 1 ≤ M) :
    (gaussLobattoUnitRule M).IsExactOfDegree (2 * M - 1) := by
  by_cases hM1 : M = 1
  · subst hM1
    simpa using isExactOfDegree_interpolatoryUnitRule (injective_gaussLobattoUnitNodes 1)
  · have hM2 : 2 ≤ M := by omega
    set ω : ℝ[X] := Polynomial.X * (1 - Polynomial.X) * (shiftedLegendreReal M).derivative
    have hX1_ne : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]) ≠ 0 := fun h0 ↦ by
      have hv := congrArg (Polynomial.eval (1 / 2 : ℝ)) h0; norm_num at hv
    have hX1_deg : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]).natDegree = 2 := by
      have h1X_ne : (1 - Polynomial.X : ℝ[X]) ≠ 0 := fun h0 ↦ by
        have hv := congrArg (Polynomial.eval (0 : ℝ)) h0; norm_num at hv
      have h1X_deg : (1 - Polynomial.X : ℝ[X]).natDegree = 1 := by
        rw [show (1 - Polynomial.X : ℝ[X]) = Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 by
          simp; ring]
        exact Polynomial.natDegree_linear (by norm_num)
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h1X_ne, Polynomial.natDegree_X, h1X_deg]
    have hderiv_ne : (shiftedLegendreReal M).derivative ≠ 0 := fun h0 ↦ by
      have hdeg := Polynomial.natDegree_derivative (shiftedLegendreReal M)
      rw [h0, Polynomial.natDegree_zero, natDegree_shiftedLegendreReal] at hdeg; omega
    have hω_deg : ω.natDegree = M + 1 := by
      rw [Polynomial.natDegree_mul hX1_ne hderiv_ne, hX1_deg,
        Polynomial.natDegree_derivative, natDegree_shiftedLegendreReal]; omega
    exact isExactOfDegree_of_orthogonal_nodal_poly (by omega) (injective_gaussLobattoUnitNodes M)
      ω (mul_ne_zero hX1_ne hderiv_ne) hω_deg (eval_lobattoPoly_gaussLobattoUnitNodes hM)
      fun _ _ hdeg ↦ integral_lobattoPoly_mul_eq_zero hM (by omega)

/-- **Strict weight positivity of Gauss–Lobatto–Legendre quadrature**: for every `1 ≤ M`, all
weights of `gaussLobattoUnitRule M` are strictly positive. -/
theorem isPositive_gaussLobattoUnitRule {M : ℕ} (hM : 1 ≤ M) :
    (gaussLobattoUnitRule M).IsPositive := by
  intro j
  have hξ_mono : StrictMono (gaussLobattoUnitNodes M) := strictMono_gaussLobattoUnitNodes hM
  have h0_ne_last : (0 : Fin (M + 1)) ≠ Fin.last M := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  let s : Finset (Fin (M + 1)) := (Finset.univ.erase 0).erase (Fin.last M)
  have hs_card : s.card = M - 1 := by
    have hmem : Fin.last M ∈ Finset.univ.erase (0 : Fin (M + 1)) :=
      Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]; omega
  have h1X_deg : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  by_cases hj0 : j = 0
  · subst hj0
    refine pos_weight_of_factor_mul_sq (isExactOfDegree_gaussLobattoUnitRule hM)
      hξ_mono.injective 0 (1 - Polynomial.X) s (by omega) (fun i hi ↦ ?_)
      (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl)
      (by simp [gaussLobattoUnitNodes_zero])
      (fun x hx ↦ by simp [sub_nonneg.mpr hx.2]) (gaussLobattoUnitNodes_mem_Icc M 0)
    by_cases hil : i = Fin.last M
    · exact Or.inl (by simp [hil, gaussLobattoUnitNodes_last hM])
    · exact Or.inr (Finset.mem_erase.mpr ⟨hil, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)
  · by_cases hjl : j = Fin.last M
    · subst hjl
      refine pos_weight_of_factor_mul_sq (isExactOfDegree_gaussLobattoUnitRule hM)
        hξ_mono.injective (Fin.last M) Polynomial.X s
        (by have := Polynomial.natDegree_X_le (R := ℝ); omega) (fun i hi ↦ ?_)
        (fun h ↦ (Finset.mem_erase.mp h).1 rfl)
        (by simp [gaussLobattoUnitNodes_last hM])
        (fun x hx ↦ by simp [hx.1]) (gaussLobattoUnitNodes_mem_Icc M (Fin.last M))
      by_cases hi0 : i = 0
      · exact Or.inl (by simp [hi0, gaussLobattoUnitNodes_zero])
      · exact Or.inr (Finset.mem_erase.mpr ⟨hi, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩⟩)
    · have hjs : j ∈ s :=
        Finset.mem_erase.mpr ⟨hjl, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩
      have hsj_card : (s.erase j).card = M - 2 := by
        rw [Finset.card_erase_of_mem hjs, hs_card]; omega
      have hM2 : 2 ≤ M := by have := Finset.card_pos.mpr ⟨j, hjs⟩; omega
      have hX1_deg : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]).natDegree ≤ 2 :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add Polynomial.natDegree_X_le h1X_deg)
      refine pos_weight_of_factor_mul_sq (isExactOfDegree_gaussLobattoUnitRule hM)
        hξ_mono.injective j (Polynomial.X * (1 - Polynomial.X)) (s.erase j) (by omega)
        (fun i hi ↦ ?_) (Finset.notMem_erase j s) ?_
        (fun x hx ↦ by simp [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
        (gaussLobattoUnitNodes_mem_Icc M j)
      · by_cases hi0 : i = 0
        · exact Or.inl (by simp [hi0, gaussLobattoUnitNodes_zero])
        · by_cases hil : i = Fin.last M
          · exact Or.inl (by simp [hil, gaussLobattoUnitNodes_last hM])
          · exact Or.inr (Finset.mem_erase.mpr
              ⟨hi, Finset.mem_erase.mpr ⟨hil, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩⟩⟩)
      · have hj_pos : 0 < gaussLobattoUnitNodes M j := by
          rw [← gaussLobattoUnitNodes_zero M]; exact hξ_mono (Fin.pos_of_ne_zero hj0)
        have hj_lt1 : gaussLobattoUnitNodes M j < 1 := by
          rw [← gaussLobattoUnitNodes_last hM]
          exact hξ_mono (lt_of_le_of_ne (Fin.le_last j) hjl)
        simpa using mul_pos hj_pos (sub_pos.mpr hj_lt1)

/-- For `1 ≤ M`, the `ℓ¹` weight norm of `gaussLobattoUnitRule M` equals `1`. -/
theorem weightNorm_gaussLobattoUnitRule {M : ℕ} (hM : 1 ≤ M) :
    (gaussLobattoUnitRule M).weightNorm = 1 :=
  UnitRule.weightNorm_eq_one_of_isPositive (isPositive_gaussLobattoUnitRule hM)
    (isExactOfDegree_gaussLobattoUnitRule hM)

/-- At `M = 1`, the `2`-point Gauss–Lobatto–Legendre rule coincides with the trapezoidal rule
`closedNewtonCotesRule 1`. -/
theorem gaussLobattoUnitRule_one_eq_closedNewtonCotesRule_one :
    gaussLobattoUnitRule 1 = closedNewtonCotesRule 1 := by
  have hnodes : gaussLobattoUnitNodes 1 = equidistantUnitNodes 1 := by
    ext j
    fin_cases j
    · rw [Fin.zero_eta, gaussLobattoUnitNodes_zero, equidistantUnitNodes_zero]
    · change gaussLobattoUnitNodes 1 (Fin.last 1) = equidistantUnitNodes 1 (Fin.last 1)
      rw [gaussLobattoUnitNodes_last le_rfl, equidistantUnitNodes_last le_rfl]
  rw [gaussLobattoUnitRule_def, closedNewtonCotesRule_def, hnodes]

/-! ### Closed Newton–Cotes weight positivity (`1 ≤ M ≤ 7`) and `M = 8` sign flip -/

private theorem closedNewtonCotesRule_weights_eq_of_pow {M : ℕ} (hM : 1 ≤ M)
    (w : Fin (M + 1) → ℝ)
    (hw : ∀ k : Fin (M + 1),
      ∑ j : Fin (M + 1), w j * ((j : ℝ) / (M : ℝ)) ^ (k : ℕ) = ((k : ℝ) + 1)⁻¹) :
    (closedNewtonCotesRule M).weights = w := by
  have hM0 : M ≠ 0 := Nat.one_le_iff_ne_zero.mp hM
  let Q : UnitRule (M + 1) := ⟨equidistantUnitNodes M, w⟩
  have hQ : Q.IsExactOfDegree M := UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
    simpa [Q, UnitRule.eval_apply, smul_eq_mul, equidistantUnitNodes_apply, hM0] using
      hw ⟨k, Nat.lt_succ_of_le hk⟩
  have hEq : Q = closedNewtonCotesRule M :=
    eq_interpolatoryUnitRule_of_isExactOfDegree (injective_equidistantUnitNodes M) hQ
  exact (congrArg UnitRule.weights hEq).symm

private theorem isPositive_closedNewtonCotesRule_of_pow {M : ℕ} (hM : 1 ≤ M)
    (w : Fin (M + 1) → ℝ)
    (hw : ∀ k : Fin (M + 1),
      ∑ j : Fin (M + 1), w j * ((j : ℝ) / (M : ℝ)) ^ (k : ℕ) = ((k : ℝ) + 1)⁻¹)
    (hpos : ∀ j : Fin (M + 1), 0 < w j) :
    (closedNewtonCotesRule M).IsPositive := by
  rw [UnitRule.isPositive_iff, closedNewtonCotesRule_weights_eq_of_pow hM w hw]
  exact hpos

/-- **Positivity of closed Newton–Cotes weights through order `M = 7`**: for `1 ≤ M ≤ 7`, every
weight of `closedNewtonCotesRule M` is strictly positive. -/
theorem closedNewtonCotesRule_weights_pos_of_le_seven {M : ℕ} (hM1 : 1 ≤ M) (hM7 : M ≤ 7) :
    (closedNewtonCotesRule M).IsPositive := by
  have hcases : M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 ∨ M = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | refine isPositive_closedNewtonCotesRule_of_pow le_rfl ![(1 / 2 : ℝ), 1 / 2] ?_ ?_
    | refine isPositive_closedNewtonCotesRule_of_pow (by decide) ![(1 / 6 : ℝ), 4 / 6, 1 / 6] ?_ ?_
    | refine isPositive_closedNewtonCotesRule_of_pow (by decide)
        ![(1 / 8 : ℝ), 3 / 8, 3 / 8, 1 / 8] ?_ ?_
    | refine isPositive_closedNewtonCotesRule_of_pow (by decide)
        ![(7 / 90 : ℝ), 32 / 90, 12 / 90, 32 / 90, 7 / 90] ?_ ?_
    | refine isPositive_closedNewtonCotesRule_of_pow (by decide)
        ![(19 / 288 : ℝ), 75 / 288, 50 / 288, 50 / 288, 75 / 288, 19 / 288] ?_ ?_
    | refine isPositive_closedNewtonCotesRule_of_pow (by decide)
        ![(41 / 840 : ℝ), 216 / 840, 27 / 840, 272 / 840, 27 / 840, 216 / 840, 41 / 840] ?_ ?_
    | refine isPositive_closedNewtonCotesRule_of_pow (by decide)
        ![(751 / 17280 : ℝ), 3577 / 17280, 1323 / 17280, 2989 / 17280,
          2989 / 17280, 1323 / 17280, 3577 / 17280, 751 / 17280] ?_ ?_
  all_goals
    intro k
    fin_cases k <;> simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, add_zero] <;>
      norm_num

/-- For `1 ≤ M ≤ 7`, the `ℓ¹` weight norm of `closedNewtonCotesRule M` equals `1`. -/
theorem weightNorm_closedNewtonCotesRule_of_le_seven {M : ℕ} (hM1 : 1 ≤ M) (hM7 : M ≤ 7) :
    (closedNewtonCotesRule M).weightNorm = 1 :=
  UnitRule.weightNorm_eq_one_of_isPositive
    (closedNewtonCotesRule_weights_pos_of_le_seven hM1 hM7)
    (isExactOfDegree_closedNewtonCotesRule M)

/-- Exact weights of the `9`-point (`M = 8`) closed Newton–Cotes rule on `[0, 1]`:
`[989, 5888, -928, 10496, -4540, 10496, -928, 5888, 989] / 28350`. -/
theorem closedNewtonCotesRule_eight_weights :
    (closedNewtonCotesRule 8).weights =
      ![(989 : ℝ) / 28350, 5888 / 28350, -928 / 28350, 10496 / 28350, -4540 / 28350,
        10496 / 28350, -928 / 28350, 5888 / 28350, 989 / 28350] := by
  refine closedNewtonCotesRule_weights_eq_of_pow (by decide) _ fun k ↦ ?_
  fin_cases k <;> simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, add_zero] <;>
    norm_num

/-- The weight at index `6` of the `9`-point (`M = 8`) closed Newton–Cotes rule is strictly
negative (`-928 / 28350 < 0`). -/
theorem closedNewtonCotesRule_eight_weight_six_neg :
    (closedNewtonCotesRule 8).weights 6 < 0 := by
  rw [closedNewtonCotesRule_eight_weights]; norm_num

/-- The `9`-point (`M = 8`) closed Newton–Cotes rule has a strictly negative weight. -/
theorem closedNewtonCotesRule_eight_weight_neg :
    ∃ j : Fin 9, (closedNewtonCotesRule 8).weights j < 0 :=
  ⟨6, closedNewtonCotesRule_eight_weight_six_neg⟩

/-- The `9`-point (`M = 8`) closed Newton–Cotes rule is not positive. -/
theorem not_isPositive_closedNewtonCotesRule_eight :
    ¬ (closedNewtonCotesRule 8).IsPositive := by
  rw [UnitRule.isPositive_iff]
  push Not
  exact ⟨6, closedNewtonCotesRule_eight_weight_six_neg.le⟩

/-- The `ℓ¹` weight norm of the `9`-point (`M = 8`) closed Newton–Cotes rule is strictly greater
than `1` (in fact `6857 / 4725 > 1`). -/
theorem one_lt_weightNorm_closedNewtonCotesRule_eight :
    1 < (closedNewtonCotesRule 8).weightNorm := by
  rw [UnitRule.weightNorm_apply, closedNewtonCotesRule_eight_weights]
  simp only [Fin.sum_univ_succ, Fin.isValue, Finset.univ_eq_empty, Finset.sum_empty,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  norm_num

end Quadrature
