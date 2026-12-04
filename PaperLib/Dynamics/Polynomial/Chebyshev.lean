module

public import PaperLib.Dynamics.Polynomial.PostcriticallyFinite
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev Differential Equations, Critical Points, and Post-Critical Orbits

This module develops the differential, affine-conjugacy, ramification, and post-critical structure
of the Chebyshev polynomials $T_n, U_n \in R[X]$ of the first and second kinds:
1. The Chebyshev Pell identity $T_n^2 + (1 - X^2) U_{n-1}^2 = 1$, the first-order polynomial
   differential identity $n^2 (1 - T_n^2) = (1 - X^2) (T_n')^2$, parity under $X \mapsto -X$,
   forward invariance of $\{-1, 1\}$, affine-linear conjugacies $T_d \sim -T_d$ (for even $d$) and
   $T_n \sim C_n$, and uniqueness of low-degree solutions to the second-order Chebyshev ODE
   $(1 - X^2) Q'' = X Q' - d^2 Q$.
2. Over integral domains of characteristic zero, the fiber dichotomy
   $T_d^{-1}(\{-1, 1\}) = \{-1, 1\} \cup \mathrm{Crit}(T_d)$, post-critical finiteness
   $P_{T_d} \subseteq \{-1, 1\}$, simplicity of every critical point ($\mathrm{ord}_{T_d}(c) = 2$),
   and explicit evaluation of $\mathrm{Crit}(T_2)$, $T_2(\mathrm{Crit}(T_2))$, and $P_{T_2}$.
3. Over algebraically closed fields of characteristic zero, the exact critical-point count
   $\#\mathcal{C}(T_d) = d - 1$, critical-value locus $T_d(\mathrm{Crit}(T_d)) = \{-1, 1\}$ for
   $d \ge 3$ (bridged to `Polynomial.criticalValues`), and post-critical set
   $P_{T_d} = \{-1, 1\}$ for all $d \ge 2$.

## Main declarations
- `Polynomial.Chebyshev.T_sq_add_one_sub_X_sq_mul_U_sq`,
  `Polynomial.Chebyshev.sq_mul_one_sub_T_sq_eq`: Pell and first-order differential equations for
  $T_n$ and $U_{n-1}$.
- `Polynomial.second_order_ode_of_differential_eq`,
  `Polynomial.eq_zero_of_chebyshev_ode_of_natDegree_lt`: derivation and low-degree vanishing for
  the second-order Chebyshev ODE $(1 - X^2) f'' = X f' - d^2 f$.
- `Polynomial.Chebyshev.isPostcriticallyFinite_T`,
  `Polynomial.Chebyshev.localDegree_T_of_mem_criticalPoints`: post-critical finiteness and local
  degree $2$ at every critical point of $T_d$.
- `Polynomial.Chebyshev.card_criticalPointsFinset_T`,
  `Polynomial.Chebyshev.image_criticalPoints_T`, `Polynomial.Chebyshev.criticalValues_T`,
  `Polynomial.Chebyshev.postCriticalSet_T`: critical-point cardinality, critical values, and
  post-critical set $P_{T_d} = \{-1, 1\}$ over algebraically closed fields of characteristic zero.
-/

public section

namespace Polynomial

section ChebyshevCommRing

variable {R : Type*} [CommRing R]

/-- Pell identity for Chebyshev polynomials over a commutative ring $R$:
$T_n(X)^2 + (1 - X^2) U_{n-1}(X)^2 = 1$ for all $n \in \mathbb{Z}$. -/
theorem Chebyshev.T_sq_add_one_sub_X_sq_mul_U_sq (n : ℤ) :
    (Chebyshev.T R n) ^ 2 + (1 - X ^ 2) * (Chebyshev.U R (n - 1)) ^ 2 = 1 := by
  have hS := congr_arg (fun p : R[X] ↦ p.comp (2 * X)) (Chebyshev.S_sq_add_S_sq R (n - 2))
  simp only [sub_comp, add_comp, mul_comp, pow_comp, one_comp, X_comp,
    Chebyshev.S_comp_two_mul_X, show n - 2 + 1 = n - 1 by ring] at hS
  have hT := Chebyshev.T_eq_X_mul_U_sub_U R (n - 2)
  simp only [show n - 2 + 2 = n by ring, show n - 2 + 1 = n - 1 by ring] at hT
  linear_combination
    hS + (Chebyshev.T R n + X * Chebyshev.U R (n - 1) - Chebyshev.U R (n - 2)) * hT

/-- First-order polynomial differential equation for Chebyshev polynomials over a commutative ring
$R$: $n^2 (1 - T_n(X)^2) = (1 - X^2) (T_n'(X))^2$ for all $n \in \mathbb{Z}$. -/
theorem Chebyshev.sq_mul_one_sub_T_sq_eq (n : ℤ) :
    (n : R[X]) ^ 2 * (1 - (Chebyshev.T R n) ^ 2) =
      (1 - X ^ 2) * (derivative (Chebyshev.T R n)) ^ 2 := by
  rw [Chebyshev.T_derivative_eq_U]
  linear_combination -(n : R[X]) ^ 2 * Chebyshev.T_sq_add_one_sub_X_sq_mul_U_sq (R := R) n

/-- Parity of Chebyshev polynomials over a commutative ring $R$ under composition with $-X$:
$T_n(-X) = (-1)^n T_n(X)$ for all $n \in \mathbb{Z}$. -/
theorem Chebyshev.T_comp_neg_X (n : ℤ) :
    (Chebyshev.T R n).comp (-X) = (n.negOnePow : ℤ) * Chebyshev.T R n := by
  induction n using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp
  | add_two n ih1 ih2 =>
    rw [Chebyshev.T_add_two, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp, ih1, ih2]
    have hpow1 : ((n : ℤ) + 1).negOnePow = -(n : ℤ).negOnePow := by
      rw [Int.negOnePow_add, Int.negOnePow_one]
      simp
    have hpow2 : ((n : ℤ) + 2).negOnePow = (n : ℤ).negOnePow := by
      rw [Int.negOnePow_add]
      simp [Int.negOnePow_def 2]
    rw [hpow1, hpow2]
    push_cast
    ring
  | neg n ih => simp [ih]

/-- Over a commutative ring $R$, when $d \in \mathbb{N}$ is even, $T_d(-X) = T_d(X)$. -/
theorem Chebyshev.T_comp_neg_X_of_even {d : ℕ} (hd : Even d) :
    (Chebyshev.T R d).comp (-X) = Chebyshev.T R d := by
  have hpow : (d : ℤ).negOnePow = 1 := Int.negOnePow_even d ((Int.even_natCast d).mpr hd)
  rw [Chebyshev.T_comp_neg_X, hpow]
  simp

/-- Over a commutative ring $R$, when $d \in \mathbb{N}$ is odd, $T_d(-X) = -T_d(X)$. -/
theorem Chebyshev.T_comp_neg_X_of_odd {d : ℕ} (hd : Odd d) :
    (Chebyshev.T R d).comp (-X) = -Chebyshev.T R d := by
  have hpow : (d : ℤ).negOnePow = -1 := Int.negOnePow_odd d ((Int.odd_natCast d).mpr hd)
  rw [Chebyshev.T_comp_neg_X, hpow]
  simp

/-- Over a commutative ring $R$, when $d \in \mathbb{N}$ is even, $T_d(-1) = 1$. -/
theorem Chebyshev.T_eval_neg_one_of_even {d : ℕ} (hd : Even d) :
    (Chebyshev.T R d).eval (-1) = 1 := by
  have hpow : (d : ℤ).negOnePow = 1 := Int.negOnePow_even d ((Int.even_natCast d).mpr hd)
  rw [Chebyshev.T_eval_neg_one, hpow]
  simp

/-- Over a commutative ring $R$, when $d \in \mathbb{N}$ is odd, $T_d(-1) = -1$. -/
theorem Chebyshev.T_eval_neg_one_of_odd {d : ℕ} (hd : Odd d) :
    (Chebyshev.T R d).eval (-1) = -1 := by
  have hpow : (d : ℤ).negOnePow = -1 := Int.negOnePow_odd d ((Int.odd_natCast d).mpr hd)
  rw [Chebyshev.T_eval_neg_one, hpow]
  simp

/-- Over a commutative ring $R$, for every $d \in \mathbb{N}$, $T_d$ maps $\{-1, 1\}$ into
$\{-1, 1\}$. -/
theorem Chebyshev.mapsTo_neg_one_one_T (d : ℕ) :
    Set.MapsTo (Chebyshev.T R d).eval {-1, 1} {-1, 1} := by
  rw [Set.MapsTo]
  rintro x (rfl | rfl)
  · rcases Nat.even_or_odd d with heven | hodd
    · rw [Chebyshev.T_eval_neg_one_of_even heven]
      exact Or.inr rfl
    · rw [Chebyshev.T_eval_neg_one_of_odd hodd]
      exact Or.inl rfl
  · rw [Chebyshev.T_eval_one]
    exact Or.inr rfl

/-- Over any commutative ring $R$, when $d \in \mathbb{N}$ is even, $(-1, 0)$ is an explicit linear
conjugacy (`Polynomial.IsLinearConjugacy`) from $T_d$ to $-T_d$. -/
theorem Chebyshev.isLinearConjugacy_T_neg_T_of_even {d : ℕ} (hd : Even d) :
    (Chebyshev.T R d).IsLinearConjugacy (-Chebyshev.T R d) (-1) 0 := by
  rw [isLinearConjugacy_iff]
  refine ⟨isUnit_one.neg, ?_⟩
  simp only [map_neg, map_one, map_zero, add_zero, neg_one_mul, neg_comp, X_comp]
  rw [Chebyshev.T_comp_neg_X_of_even hd]

/-- Over any commutative ring $R$, when $d \in \mathbb{N}$ is even, $T_d$ and $-T_d$ satisfy
`Polynomial.IsLinearlyConjugate`. -/
theorem Chebyshev.isLinearlyConjugate_T_neg_T_of_even {d : ℕ} (hd : Even d) :
    (Chebyshev.T R d).IsLinearlyConjugate (-Chebyshev.T R d) :=
  isLinearlyConjugate_iff.mpr ⟨-1, 0, Chebyshev.isLinearConjugacy_T_neg_T_of_even hd⟩

end ChebyshevCommRing

section ChebyshevFieldConjugacy

variable {K : Type*} [Field K] [CharZero K]

/-- Over a field $K$ of characteristic zero, for every $n \in \mathbb{Z}$, $(2, 0)$ is an explicit
linear conjugacy from $T_n$ to the monic rescaled Chebyshev polynomial $C_n$. -/
theorem Chebyshev.isLinearConjugacy_T_C (n : ℤ) :
    (Chebyshev.T K n).IsLinearConjugacy (Chebyshev.C K n) 2 0 := by
  rw [isLinearConjugacy_iff]
  refine ⟨(two_ne_zero : (2 : K) ≠ 0).isUnit, ?_⟩
  simp only [map_zero, add_zero, mul_comp, X_comp, map_ofNat, ofNat_comp]
  exact (Chebyshev.C_comp_two_mul_X K n).symm

/-- Over a field $K$ of characteristic zero, $(2, 0)$ is an explicit linear conjugacy from
$T_2(X) = 2 X^2 - 1$ to $X^2 - 2$. -/
theorem Chebyshev.isLinearConjugacy_T_two_X_sq_sub_two :
    (Chebyshev.T K 2).IsLinearConjugacy (X ^ 2 - 2) 2 0 := by
  rw [← Chebyshev.C_two]
  exact Chebyshev.isLinearConjugacy_T_C 2

/-- Over a field $K$ of characteristic zero, $T_2(X) = 2 X^2 - 1$ and $X^2 - 2$ are linearly
conjugate (`Polynomial.IsLinearlyConjugate`). -/
theorem Chebyshev.isLinearlyConjugate_T_two_X_sq_sub_two :
    (Chebyshev.T K 2).IsLinearlyConjugate (X ^ 2 - 2) :=
  isLinearlyConjugate_iff.mpr ⟨2, 0, Chebyshev.isLinearConjugacy_T_two_X_sq_sub_two⟩

end ChebyshevFieldConjugacy

section ChebyshevDomainCharZero

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- Over an integral domain $R$ of characteristic zero, $\mathrm{natDegree}((1 - X^2)(f')^2) =
2 \cdot \mathrm{natDegree}(f)$ for every $f \in R[X]$ (including at $f = 0$). -/
theorem natDegree_one_sub_X_sq_mul_derivative_sq (f : R[X]) :
    ((1 - X ^ 2) * f.derivative ^ 2).natDegree = 2 * f.natDegree := by
  rcases eq_or_ne f.natDegree 0 with h0 | hf
  · rw [h0, eq_C_of_natDegree_eq_zero h0]
    simp
  · have h1X2_eq : (1 - X ^ 2 : R[X]) = -(X ^ 2 - C 1) := by
      rw [map_one]
      ring
    have h1X2_deg : (1 - X ^ 2 : R[X]).natDegree = 2 := by
      rw [h1X2_eq, natDegree_neg, natDegree_X_pow_sub_C]
    rw [natDegree_mul (by intro h0; rw [h0, natDegree_zero] at h1X2_deg; omega)
      (pow_ne_zero 2 (derivative_ne_zero.mpr hf)),
      h1X2_deg, natDegree_pow, natDegree_derivative]
    omega

/-- Over an integral domain $R$ of characteristic zero, the leading coefficient of
$(1 - X^2)(f')^2$ equals $-(\mathrm{natDegree}\,f)^2\,\mathrm{leadingCoeff}(f)^2$ for every
$f \in R[X]$. -/
theorem leadingCoeff_one_sub_X_sq_mul_derivative_sq (f : R[X]) :
    ((1 - X ^ 2) * f.derivative ^ 2).leadingCoeff =
      -(f.natDegree : R) ^ 2 * f.leadingCoeff ^ 2 := by
  have h1X2_eq : (1 - X ^ 2 : R[X]) = -(X ^ 2 - C 1) := by
    rw [map_one]
    ring
  have h1X2_lc : (1 - X ^ 2 : R[X]).leadingCoeff = -1 := by
    rw [h1X2_eq, leadingCoeff_neg, (monic_X_pow_sub_C (1 : R) (by decide : 2 ≠ 0)).leadingCoeff]
  rw [leadingCoeff_mul, h1X2_lc, leadingCoeff_pow, leadingCoeff_derivative]
  ring

/-- Over an integral domain $R$ of characteristic zero, if $f \in R[X]$ satisfies
$\mathrm{natDegree}(f) \ge 1$ and $(1 - X^2)(f')^2 = (\mathrm{natDegree}\,f)^2 (1 - f^2)$, then $f$
satisfies the second-order Chebyshev ODE $(1 - X^2) f'' = X f' - (\mathrm{natDegree}\,f)^2 f$. -/
theorem second_order_ode_of_differential_eq {f : R[X]} (hf : 1 ≤ f.natDegree)
    (heq : (1 - X ^ 2) * f.derivative ^ 2 = (f.natDegree : R[X]) ^ 2 * (1 - f ^ 2)) :
    (1 - X ^ 2) * f.derivative.derivative = X * f.derivative - (f.natDegree : R[X]) ^ 2 * f := by
  have hderiv := congr_arg derivative heq
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, derivative_pow,
    derivative_natCast, C_ofNat, Nat.cast_ofNat,
    show (2 : ℕ) - 1 = 1 by rfl, pow_one, zero_sub, mul_zero, zero_mul, zero_add, mul_one] at hderiv
  have hfac : (2 * f.derivative) *
      ((1 - X ^ 2) * f.derivative.derivative - (X * f.derivative - (f.natDegree : R[X]) ^ 2 * f)) =
      0 := by
    linear_combination hderiv
  have h2fd : 2 * f.derivative ≠ 0 :=
    mul_ne_zero two_ne_zero (derivative_ne_zero.mpr (by omega))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h2fd)

/-- Over an integral domain $R$ of characteristic zero, any polynomial $Q \in R[X]$ with
$\mathrm{natDegree}(Q) < d$ satisfying $(1 - X^2) Q'' = X Q' - d^2 Q$ is zero. -/
theorem eq_zero_of_chebyshev_ode_of_natDegree_lt {d : ℕ} {Q : R[X]}
    (hode : (1 - X ^ 2) * Q.derivative.derivative = X * Q.derivative - (d : R[X]) ^ 2 * Q)
    (hdeg : Q.natDegree < d) :
    Q = 0 := by
  by_contra hQ
  let m := Q.natDegree
  have hm_coeff1 : Q.derivative.derivative.coeff m = 0 := by
    rw [coeff_derivative, coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega),
      zero_mul, zero_mul]
  have hm_coeff2 : (X ^ 2 * Q.derivative.derivative).coeff m =
      (m : R) * ((m : R) - 1) * Q.coeff m := by
    rcases m with _ | _ | k
    · simp
    · simp [coeff_X_pow_mul']
    · rw [show k + 1 + 1 = k + 2 by rfl, coeff_X_pow_mul, coeff_derivative, coeff_derivative]
      push_cast
      ring
  have hm_coeff3 : (X * Q.derivative).coeff m = (m : R) * Q.coeff m := by
    rcases m with _ | k
    · simp
    · rw [mul_comm X, coeff_mul_X, coeff_derivative]
      push_cast
      ring
  have hc := congr_arg (fun p : R[X] ↦ p.coeff m) hode
  simp only [sub_mul, one_mul, coeff_sub, hm_coeff1, hm_coeff2, hm_coeff3, zero_sub,
    ← C_eq_natCast, ← C_pow, coeff_C_mul] at hc
  have hmul : ((d : R) ^ 2 - (m : R) ^ 2) * Q.leadingCoeff = 0 := by
    rw [leadingCoeff]
    linear_combination hc
  have hdm : (d : R) ^ 2 = (m : R) ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (leadingCoeff_ne_zero.mpr hQ))
  have hdm_nat : d ^ 2 = m ^ 2 := by exact_mod_cast hdm
  have hd_eq_m : d = m := Nat.pow_left_injective (by decide : 2 ≠ 0) hdm_nat
  omega

/-- Over an integral domain $R$ of characteristic zero, for $d \ge 1$ and $x \in R$,
$T_d(x)^2 = 1$ if and only if $x^2 = 1$ or $x \in \mathrm{Crit}(T_d)$. -/
theorem Chebyshev.eval_T_sq_eq_one_iff {d : ℕ} (hd : 1 ≤ d) {x : R} :
    (Chebyshev.T R d).eval x ^ 2 = 1 ↔
      x ^ 2 = 1 ∨ x ∈ (Chebyshev.T R d).criticalPoints := by
  have hid := congr_arg (eval x) (Chebyshev.sq_mul_one_sub_T_sq_eq (R := R) d)
  simp only [eval_mul, eval_pow, Int.cast_natCast, eval_natCast, eval_sub, eval_one, eval_X] at hid
  have hd0 : (d : R) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  rw [mem_criticalPoints, ← sub_eq_zero (a := (Chebyshev.T R d).eval x ^ 2),
    ← neg_eq_zero, neg_sub, ← mul_eq_zero_iff_left hd0, hid, mul_eq_zero, sq_eq_zero_iff,
    sub_eq_zero, eq_comm (a := (1 : R))]

/-- Over an integral domain $R$ of characteristic zero, for $d \ge 1$, the set $\{-1, 1\}$ is
disjoint from $\mathrm{Crit}(T_d)$. -/
theorem Chebyshev.disjoint_criticalPoints_T {d : ℕ} (hd : 1 ≤ d) :
    Disjoint ({-1, 1} : Set R) (Chebyshev.T R d).criticalPoints := by
  rw [Set.disjoint_left]
  intro x hx hcrit
  rw [mem_criticalPoints, Chebyshev.T_derivative_eq_U, eval_mul, Int.cast_natCast,
    eval_natCast] at hcrit
  have hd0 : (d : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases hx with rfl | rfl
  · rw [Chebyshev.U_eval_neg_one, Int.cast_sub, Int.cast_natCast, Int.cast_one,
      sub_add_cancel] at hcrit
    have hpow : ((((d : ℤ) - 1).negOnePow : ℤ) : R) ≠ 0 :=
      Int.cast_ne_zero.mpr (Units.ne_zero _)
    exact mul_ne_zero hd0 (mul_ne_zero hpow hd0) hcrit
  · rw [Chebyshev.U_eval_one, Int.cast_sub, Int.cast_natCast, Int.cast_one,
      sub_add_cancel] at hcrit
    exact mul_ne_zero hd0 hd0 hcrit

/-- Over an integral domain $R$ of characteristic zero, for $d \ge 1$, $T_d$ maps
$\mathrm{Crit}(T_d)$ into $\{-1, 1\}$. -/
theorem Chebyshev.mapsTo_criticalPoints_T {d : ℕ} (hd : 1 ≤ d) :
    Set.MapsTo (Chebyshev.T R d).eval (Chebyshev.T R d).criticalPoints {-1, 1} := by
  intro c hc
  have hsq : (Chebyshev.T R d).eval c ^ 2 = 1 :=
    (Chebyshev.eval_T_sq_eq_one_iff hd).mpr (Or.inr hc)
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Over an integral domain $R$ of characteristic zero, for $d \ge 1$,
$T_d^{-1}(\{-1, 1\}) = \{-1, 1\} \cup \mathrm{Crit}(T_d)$. -/
theorem Chebyshev.preimage_T_neg_one_one {d : ℕ} (hd : 1 ≤ d) :
    (Chebyshev.T R d).eval ⁻¹' ({-1, 1} : Set R) =
      {-1, 1} ∪ (Chebyshev.T R d).criticalPoints := by
  ext x
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
  rw [or_comm (a := (Chebyshev.T R d).eval x = -1), ← sq_eq_one_iff,
    Chebyshev.eval_T_sq_eq_one_iff hd, sq_eq_one_iff, or_comm (a := x = 1)]

/-- Over an integral domain $R$ of characteristic zero, for $d \ge 1$, the post-critical set of
$T_d$ is contained in $\{-1, 1\}$. -/
theorem Chebyshev.postCriticalSet_T_subset {d : ℕ} (hd : 1 ≤ d) :
    (Chebyshev.T R d).postCriticalSet ⊆ {-1, 1} := by
  intro z hz
  rcases mem_postCriticalSet.mp hz with ⟨n, hn, c, hc, rfl⟩
  have hmaps := Chebyshev.mapsTo_neg_one_one_T (R := R) d
  have hc1 : (Chebyshev.T R d).eval c ∈ ({-1, 1} : Set R) :=
    Chebyshev.mapsTo_criticalPoints_T hd hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 k, Function.iterate_add_apply, Function.iterate_one]
  exact hmaps.iterate k hc1

/-- Over an integral domain $R$ of characteristic zero, for $d \ge 1$, the Chebyshev polynomial
$T_d$ is post-critically finite (`Polynomial.IsPostcriticallyFinite`). -/
theorem Chebyshev.isPostcriticallyFinite_T {d : ℕ} (hd : 1 ≤ d) :
    (Chebyshev.T R d).IsPostcriticallyFinite :=
  isPostcriticallyFinite_iff.mpr
    ((Set.Finite.insert (-1) (Set.finite_singleton 1)).subset
      (Chebyshev.postCriticalSet_T_subset hd))

/-- Over an integral domain $R$ of characteristic zero, for $d \ge 1$, every critical point of
$T_d$ has local degree $2$ (`Polynomial.localDegree`). -/
theorem Chebyshev.localDegree_T_of_mem_criticalPoints {d : ℕ} (hd : 1 ≤ d) {c : R}
    (hc : c ∈ (Chebyshev.T R d).criticalPoints) :
    (Chebyshev.T R d).localDegree c = 2 := by
  set f : R[X] := Chebyshev.T R d with hf_def
  have hdeg : f.natDegree = d := by simp [f]
  have hf1 : 1 ≤ f.natDegree := by omega
  have hpos : 1 ≤ f.localDegree c := one_le_localDegree hf1 c
  have hc_val : f.eval c = 1 ∨ f.eval c = -1 := by
    rcases Chebyshev.mapsTo_criticalPoints_T hd hc with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hrm_lhs : rootMultiplicity c ((d : R[X]) ^ 2 * (1 - f ^ 2)) = f.localDegree c := by
    have hd_eq : ((d : R[X]) ^ 2) = Polynomial.C ((d : R) ^ 2) := by
      rw [← Polynomial.C_eq_natCast, ← Polynomial.C_pow]
    have hd_ne : (Polynomial.C ((d : R) ^ 2) : R[X]) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
    have h1f_ne : (1 - f ^ 2 : R[X]) ≠ 0 := by
      have hfac : 1 - f ^ 2 =
          Polynomial.C (-1) * (f - Polynomial.C 1) * (f - Polynomial.C (-1)) := by
        rw [map_neg, map_one]; ring
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero))
        (sub_C_ne_zero_of_one_le_natDegree hf1 1))
        (sub_C_ne_zero_of_one_le_natDegree hf1 (-1))
    rw [hd_eq, rootMultiplicity_mul (mul_ne_zero hd_ne h1f_ne), rootMultiplicity_C, zero_add,
      rootMultiplicity_one_sub_sq_eq_localDegree hf1 hc_val]
  have hrm_rhs :
      rootMultiplicity c ((1 - X ^ 2) * f.derivative ^ 2) = 2 * (f.localDegree c - 1) := by
    have hX2_ne : (1 - X ^ 2 : R[X]) ≠ 0 := by
      intro h0
      have h0' := congr_arg (eval 0) h0
      simp at h0'
    have hfd_ne : f.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
    have hnot_root : ¬ IsRoot (1 - X ^ 2 : R[X]) c := by
      rw [IsRoot.def, eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero, eq_comm, sq_eq_one_iff]
      rintro (rfl | rfl)
      · exact Set.disjoint_left.mp (Chebyshev.disjoint_criticalPoints_T hd) (Or.inr rfl) hc
      · exact Set.disjoint_left.mp (Chebyshev.disjoint_criticalPoints_T hd) (Or.inl rfl) hc
    rw [sq f.derivative, rootMultiplicity_mul (mul_ne_zero hX2_ne (mul_ne_zero hfd_ne hfd_ne)),
      rootMultiplicity_mul (mul_ne_zero hfd_ne hfd_ne), rootMultiplicity_eq_zero hnot_root,
      rootMultiplicity_derivative_eq_localDegree_sub_one hf1]
    omega
  have hid := congr_arg (rootMultiplicity c) (Chebyshev.sq_mul_one_sub_T_sq_eq (R := R) d)
  simp only [Int.cast_natCast, ← hf_def] at hid
  omega

/-- Over an integral domain $R$ of characteristic zero, the critical locus of $T_2(X) = 2 X^2 - 1$
is $\{0\}$. -/
@[simp]
theorem Chebyshev.criticalPoints_T_two :
    (Chebyshev.T R 2).criticalPoints = {0} := by
  ext c
  rw [mem_criticalPoints, Chebyshev.T_derivative_eq_U]
  simp [show (2 : ℤ) - 1 = 1 by ring, Chebyshev.U_one, ← C_ofNat]

/-- Over an integral domain $R$ of characteristic zero, $T_2(\mathrm{Crit}(T_2)) = \{-1\}$. -/
theorem Chebyshev.image_criticalPoints_T_two :
    (Chebyshev.T R 2).eval '' (Chebyshev.T R 2).criticalPoints = {-1} := by
  rw [Chebyshev.criticalPoints_T_two, Set.image_singleton, Chebyshev.T_two]
  simp

/-- Over an integral domain $R$ of characteristic zero, $T_2(\mathrm{Crit}(T_2)) \ne \{-1, 1\}$. -/
theorem Chebyshev.image_criticalPoints_T_two_ne_pair :
    (Chebyshev.T R 2).eval '' (Chebyshev.T R 2).criticalPoints ≠ {-1, 1} := by
  rw [Chebyshev.image_criticalPoints_T_two]
  intro h
  have h1 : (1 : R) ∈ ({-1} : Set R) := by
    rw [h]
    simp
  rw [Set.mem_singleton_iff] at h1
  have h2 : (2 : R) = 0 := by linear_combination h1
  exact two_ne_zero h2

/-- Over an integral domain $R$ of characteristic zero, the post-critical set of
$T_2(X) = 2 X^2 - 1$ is $\{-1, 1\}$. -/
@[simp]
theorem Chebyshev.postCriticalSet_T_two :
    (Chebyshev.T R 2).postCriticalSet = {-1, 1} := by
  refine Set.Subset.antisymm (Chebyshev.postCriticalSet_T_subset (by decide : 1 ≤ 2)) ?_
  rintro z (rfl | rfl)
  · refine mem_postCriticalSet.mpr ⟨1, le_rfl, 0, ?_, ?_⟩
    · simp
    · simp [Chebyshev.T_two]
  · refine mem_postCriticalSet.mpr ⟨2, by decide, 0, ?_, ?_⟩
    · simp
    · rw [Function.iterate_succ_apply', Function.iterate_one, Chebyshev.T_two]
      norm_num

end ChebyshevDomainCharZero

section ChebyshevAlgClosedCharZero

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- Over an algebraically closed field $K$ of characteristic zero, $T_d$ has $d - 1$ distinct
critical points for every $d \ge 1$. -/
theorem Chebyshev.card_criticalPointsFinset_T [DecidableEq K] {d : ℕ} (hd : 1 ≤ d) :
    (Chebyshev.T K d).criticalPointsFinset.card = d - 1 := by
  have hdeg : (Chebyshev.T K d).natDegree = d := by simp
  have h1 : 1 ≤ (Chebyshev.T K d).natDegree := by omega
  have hfd : (Chebyshev.T K d).derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hrh := sum_localDegree_sub_one_criticalPoints_eq_natDegree_sub_one h1
  have hsum : ∑ c ∈ (Chebyshev.T K d).criticalPointsFinset,
      ((Chebyshev.T K d).localDegree c - 1) = (Chebyshev.T K d).criticalPointsFinset.card := by
    trans ∑ _ ∈ (Chebyshev.T K d).criticalPointsFinset, 1
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcrit : c ∈ (Chebyshev.T K d).criticalPoints := (mem_criticalPointsFinset hfd).mp hc
      rw [Chebyshev.localDegree_T_of_mem_criticalPoints hd hcrit]
    · simp only [Finset.sum_const, smul_eq_mul, mul_one]
  rw [← hsum, hrh, hdeg]

/-- Over an algebraically closed field $K$ of characteristic zero, for every $d \ge 1$,
$\mathrm{Crit}(T_d) = \varnothing$ if and only if $d = 1$. -/
theorem Chebyshev.criticalPoints_T_eq_empty_iff {d : ℕ} (hd : 1 ≤ d) :
    (Chebyshev.T K d).criticalPoints = ∅ ↔ d = 1 := by
  classical
  have hdeg : (Chebyshev.T K d).natDegree = d := by simp
  rw [← coe_criticalPointsFinset (by omega), Finset.coe_eq_empty, ← Finset.card_eq_zero,
    Chebyshev.card_criticalPointsFinset_T hd]
  omega

/-- Over an algebraically closed field $K$ of characteristic zero, $T_d(\mathrm{Crit}(T_d)) =
\{-1, 1\}$ for every $d \ge 3$. -/
theorem Chebyshev.image_criticalPoints_T {d : ℕ} (hd : 3 ≤ d) :
    (Chebyshev.T K d).eval '' (Chebyshev.T K d).criticalPoints = {-1, 1} := by
  classical
  refine Set.Subset.antisymm (Chebyshev.mapsTo_criticalPoints_T (by omega)).image_subset ?_
  intro z hz
  have hdeg : (Chebyshev.T K d).natDegree = d := by simp
  have h1 : 1 ≤ (Chebyshev.T K d).natDegree := by omega
  have hsum := sum_localDegree_preimage_eq_natDegree h1 z
  rw [hdeg] at hsum
  by_contra hz_not
  have hsub : (Chebyshev.T K d).preimageFinset z ⊆ {-1, 1} := by
    intro x hx
    rw [mem_preimageFinset h1] at hx
    have hxpre : x ∈ (Chebyshev.T K d).eval ⁻¹' ({-1, 1} : Set K) := by
      rw [Set.mem_preimage, hx]
      exact hz
    rw [Chebyshev.preimage_T_neg_one_one (by omega), Set.mem_union] at hxpre
    rcases hxpre with hx1 | hxcrit
    · simpa using hx1
    · exact (hz_not ⟨x, hxcrit, hx⟩).elim
  have hsum_le :
      ∑ c ∈ (Chebyshev.T K d).preimageFinset z, (Chebyshev.T K d).localDegree c ≤ 2 := by
    calc ∑ c ∈ (Chebyshev.T K d).preimageFinset z, (Chebyshev.T K d).localDegree c
        = ∑ _ ∈ (Chebyshev.T K d).preimageFinset z, 1 := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [localDegree_eq_one_iff_notMem_criticalPoints h1]
          intro hccrit
          exact hz_not ⟨c, hccrit, (mem_preimageFinset h1).mp hc⟩
      _ = ((Chebyshev.T K d).preimageFinset z).card := by
          simp only [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ({-1, 1} : Finset K).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_insert_le (-1) {1}
  omega

/-- Over an algebraically closed field $K$ of characteristic zero, `Polynomial.criticalValues` of
$T_d$ in $K$ equals $\{-1, 1\}$ for every $d \ge 3$. -/
theorem Chebyshev.criticalValues_T {d : ℕ} (hd : 3 ≤ d) :
    (Chebyshev.T K d).criticalValues K = {-1, 1} := by
  have hdeg : (Chebyshev.T K d).natDegree = d := by simp
  rw [← image_criticalPoints_eq_criticalValues (derivative_ne_zero.mpr (by omega)),
    Chebyshev.image_criticalPoints_T hd]

/-- Over an algebraically closed field $K$ of characteristic zero, the post-critical set of $T_d$
is $\{-1, 1\}$ for every $d \ge 2$. -/
@[simp]
theorem Chebyshev.postCriticalSet_T {d : ℕ} (hd : 2 ≤ d) :
    (Chebyshev.T K d).postCriticalSet = {-1, 1} := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · exact Chebyshev.postCriticalSet_T_two
  · refine Set.Subset.antisymm (Chebyshev.postCriticalSet_T_subset (by omega)) ?_
    rw [← Chebyshev.image_criticalPoints_T hd3]
    exact image_criticalPoints_subset_postCriticalSet (Chebyshev.T K d)

end ChebyshevAlgClosedCharZero

end Polynomial

end
