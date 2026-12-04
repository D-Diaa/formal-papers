module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoLowerChambers

import Mathlib.Algebra.Polynomial.Roots

/-!
# Chambers' Formula, Periodic Floquet Bounds, and Periodic Lyapunov Bounds

Under standard Lean axioms, periodic foundations for the Almost Mathieu operator:

- **Chambers' formula** (`trace_almostMathieu_periodic`): for every coprime rational frequency
  $\alpha = p / q$ ($q \ge 1$, $\gcd(|p|, q) = 1$), coupling $\lambda \in \mathbb{R}$, and real
  energy $E \in \mathbb{R}$, there exists $\Delta \in \mathbb{R}$ such that
  $\mathrm{tr}\, M_q(z) = \Delta - 2\lambda^q \cos(2\pi q z)$ for all $z \in \mathbb{C}$.
- **Explicit Floquet Green's function bound** (`abs_trace_le_two_of_mem_periodic_spectrum`):
  if $E \in \mathrm{spec}_{\mathbb{R}}(H_{\lambda, p/q, x_0})$, then
  $|\mathrm{tr}\, M_q(x_0)| \le 2$ and hence $|\Delta| \le 2 + 2|\lambda|^q$.
- **Periodic Lyapunov upper and lower bounds**:
  - `complexifiedLyapunov_periodic_le`:
    $L(p/q, A_{\lambda, E', \varepsilon}) \le
    \max\{\log \lambda + 2\pi|\varepsilon|, 0\} + (\log 7)/q$.
  - `qpLyapunov_periodic_ge_cayley`:
    for any continuous $1$-periodic cocycle $A$ and any $s \ge 1$,
    $2 L_{2sq}(p/q, A) - L_{sq}(p/q, A) - (\log 4)/(sq) \le L(p/q, A)$.
-/

public section

open Complex Filter MeasureTheory Metric Polynomial Set Topology PaperLib.Dynamics
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2

namespace Dynamics

/-! ### 1. Chambers' Periodic Trace Formula -/

private noncomputable def amoPolyMatPoly (lam : ℝ) (E c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  Matrix.of ![![C (E * c) * X - C (lam : ℂ) * (C (c ^ 2) * X ^ 2 + 1), -(C c * X)],
              ![C c * X, 0]]

private noncomputable def amoPolyProdPoly (α lam : ℝ) (E : ℂ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ[X]
  | 0 => 1
  | n + 1 =>
      amoPolyMatPoly lam E (Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α))) *
        amoPolyProdPoly α lam E n

private lemma eval_amoPolyMatPoly (lam : ℝ) (E c w : ℂ) (i j : Fin 2) :
    (amoPolyMatPoly lam E c i j).eval w = amoPolyMat lam E (c * w) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [amoPolyMatPoly, amoPolyMat_def, mul_pow]; ring

private lemma eval_amoPolyProdPoly (α lam : ℝ) (E : ℂ) (n : ℕ) (w : ℂ) (i j : Fin 2) :
    (amoPolyProdPoly α lam E n i j).eval w = amoPolyProd α lam E n w i j := by
  induction n generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> simp [amoPolyProdPoly, amoPolyProd_zero]
  | succ n ih =>
    simp only [amoPolyProdPoly, amoPolyProd_succ, Matrix.mul_apply, Fin.sum_univ_two,
      Polynomial.eval_add, Polynomial.eval_mul, eval_amoPolyMatPoly, ih]

private lemma coeff_mul_X_eq_zero {P : ℂ[X]} {d k : ℕ} (hP : ∀ m ≥ d, P.coeff m = 0)
    (hk : k ≥ d + 1) : (X * P).coeff k = 0 := by
  cases k with
  | zero => omega
  | succ k => rw [Polynomial.coeff_X_mul]; exact hP k (by omega)

private lemma coeff_mul_X_sq_eq_zero {P : ℂ[X]} {d k : ℕ} (hP : ∀ m ≥ d, P.coeff m = 0)
    (hk : k ≥ d + 2) : (X ^ 2 * P).coeff k = 0 := by
  rw [sq, mul_assoc]
  exact coeff_mul_X_eq_zero (d := d + 1) (fun m hm ↦ coeff_mul_X_eq_zero hP hm) hk

private lemma coeff_amoPolyProdPoly_bounds (α lam : ℝ) (E : ℂ) (n : ℕ) :
    (∀ k > 2 * n, (amoPolyProdPoly α lam E n 0 0).coeff k = 0) ∧
    (∀ k ≥ 2 * n, (amoPolyProdPoly α lam E n 0 1).coeff k = 0) ∧
    (∀ k ≥ 2 * n, (amoPolyProdPoly α lam E n 1 0).coeff k = 0) ∧
    (∀ k > 2 * n, (amoPolyProdPoly α lam E n 1 1).coeff k = 0) ∧
    (1 ≤ n → (amoPolyProdPoly α lam E n 1 1).coeff (2 * n) = 0) ∧
    (amoPolyProdPoly α lam E n 0 0).coeff (2 * n) =
      (-lam : ℂ) ^ n *
        ∏ j ∈ Finset.range n, Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) * α)) ^ 2 := by
  induction n with
  | zero =>
    refine ⟨fun k hk ↦ ?_, fun k _ ↦ ?_, fun k _ ↦ ?_, fun k hk ↦ ?_, fun h ↦ by omega, ?_⟩
    · simp [amoPolyProdPoly, Polynomial.coeff_one, Nat.ne_of_gt hk]
    · simp [amoPolyProdPoly]
    · simp [amoPolyProdPoly]
    · simp [amoPolyProdPoly, Polynomial.coeff_one, Nat.ne_of_gt hk]
    · simp [amoPolyProdPoly]
  | succ n ih =>
    rcases ih with ⟨h00, h01, h10, h11, _, hlead⟩
    set c : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α))
    set A00 : ℂ[X] := amoPolyProdPoly α lam E n 0 0
    set A01 : ℂ[X] := amoPolyProdPoly α lam E n 0 1
    set A10 : ℂ[X] := amoPolyProdPoly α lam E n 1 0
    set A11 : ℂ[X] := amoPolyProdPoly α lam E n 1 1
    have hstep00 : amoPolyProdPoly α lam E (n + 1) 0 0 =
        C (E * c) * (X * A00) - C ((lam : ℂ) * c ^ 2) * (X ^ 2 * A00) -
          C (lam : ℂ) * A00 - C c * (X * A10) := by
      simp only [amoPolyProdPoly, amoPolyMatPoly, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        c, A00, A10]
      simp only [map_mul]; ring
    have hstep01 : amoPolyProdPoly α lam E (n + 1) 0 1 =
        C (E * c) * (X * A01) - C ((lam : ℂ) * c ^ 2) * (X ^ 2 * A01) -
          C (lam : ℂ) * A01 - C c * (X * A11) := by
      simp only [amoPolyProdPoly, amoPolyMatPoly, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        c, A01, A11]
      simp only [map_mul]; ring
    have hstep10 : amoPolyProdPoly α lam E (n + 1) 1 0 = C c * (X * A00) := by
      simp only [amoPolyProdPoly, amoPolyMatPoly, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, add_zero, c, A00]
      ring
    have hstep11 : amoPolyProdPoly α lam E (n + 1) 1 1 = C c * (X * A01) := by
      simp only [amoPolyProdPoly, amoPolyMatPoly, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, add_zero, c, A01]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hstep00, coeff_sub, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
        coeff_C_mul]
      rw [coeff_mul_X_eq_zero (d := 2 * n + 1) (fun m hm ↦ h00 m (by omega)) (by omega),
        coeff_mul_X_sq_eq_zero (d := 2 * n + 1) (fun m hm ↦ h00 m (by omega)) (by omega),
        h00 k (by omega),
        coeff_mul_X_eq_zero (d := 2 * n) h10 (by omega)]
      ring
    · intro k hk
      rw [hstep01, coeff_sub, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
        coeff_C_mul]
      rw [coeff_mul_X_eq_zero (d := 2 * n) h01 (by omega),
        coeff_mul_X_sq_eq_zero (d := 2 * n) h01 (by omega),
        h01 k (by omega),
        coeff_mul_X_eq_zero (d := 2 * n + 1) (fun m hm ↦ h11 m (by omega)) (by omega)]
      ring
    · intro k hk
      rw [hstep10, coeff_C_mul,
        coeff_mul_X_eq_zero (d := 2 * n + 1) (fun m hm ↦ h00 m (by omega)) (by omega), mul_zero]
    · intro k hk
      rw [hstep11, coeff_C_mul, coeff_mul_X_eq_zero (d := 2 * n) h01 (by omega), mul_zero]
    · intro _
      rw [hstep11, coeff_C_mul, coeff_mul_X_eq_zero (d := 2 * n) h01 (by omega), mul_zero]
    · rw [hstep00, coeff_sub, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
        coeff_C_mul]
      rw [coeff_mul_X_eq_zero (d := 2 * n + 1) (fun m hm ↦ h00 m (by omega)) (by omega),
        h00 (2 * (n + 1)) (by omega),
        coeff_mul_X_eq_zero (d := 2 * n) h10 (by omega)]
      have hX2 : (X ^ 2 * A00).coeff (2 * (n + 1)) = A00.coeff (2 * n) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, sq, mul_assoc, Polynomial.coeff_X_mul,
          Polynomial.coeff_X_mul]
      rw [hX2, hlead, Finset.prod_range_succ, pow_succ]
      ring

private lemma amoPolyProd_exp_exact (α lam : ℝ) (E : ℂ) (n : ℕ) (z : ℂ) :
    amoPolyProd α lam E n (Complex.exp (2 * Real.pi * Complex.I * z)) =
      ((∏ j ∈ Finset.range n, Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) * α))) *
        Complex.exp (2 * Real.pi * Complex.I * z) ^ n) •
        (TransferCocycle.complexIterate α (almostMathieuCocycle lam E) n z : Mat2ℂ) := by
  induction n with
  | zero => simp [amoPolyProd_zero]
  | succ n ih =>
    rw [amoPolyProd_succ, ih, TransferCocycle.complexIterate_succ,
      Matrix.SpecialLinearGroup.coe_mul]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α)) *
          Complex.exp (2 * Real.pi * Complex.I * z) =
        Complex.exp (2 * Real.pi * Complex.I * (z + (n : ℂ) * (α : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, amoPolyMat_exp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [← hexp, Finset.prod_range_succ, pow_succ]; ring

private lemma prod_exp_periodic_phase (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (∏ j ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) * ((p : ℝ) / (q : ℝ)) : ℝ) : ℂ))) =
      (-1 : ℂ) ^ (p.natAbs * (q - 1)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← Complex.exp_sum]
  have hsum : ∑ j ∈ Finset.range q,
      (2 * (Real.pi : ℂ) * Complex.I * (((j : ℝ) * ((p : ℝ) / (q : ℝ)) : ℝ) : ℂ)) =
      (Real.pi : ℂ) * Complex.I * ((p * ((q - 1 : ℕ) : ℤ) : ℤ) : ℂ) := by
    have hnat : (2 : ℂ) * ∑ j ∈ Finset.range q, (j : ℂ) = (q : ℂ) * ((q - 1 : ℕ) : ℂ) := by
      have h := Finset.sum_range_id_mul_two q
      have hcast := congrArg (Nat.cast (R := ℂ)) h
      push_cast at hcast
      rw [mul_comm, ← hcast, mul_comm]
    calc ∑ j ∈ Finset.range q,
          (2 * (Real.pi : ℂ) * Complex.I * (((j : ℝ) * ((p : ℝ) / (q : ℝ)) : ℝ) : ℂ))
        = (Real.pi : ℂ) * Complex.I * ((p : ℂ) / (q : ℂ)) *
            ((2 : ℂ) * ∑ j ∈ Finset.range q, (j : ℂ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast; ring
      _ = (Real.pi : ℂ) * Complex.I * ((p : ℂ) / (q : ℂ)) *
            ((q : ℂ) * ((q - 1 : ℕ) : ℂ)) := by rw [hnat]
      _ = (Real.pi : ℂ) * Complex.I * ((p * ((q - 1 : ℕ) : ℤ) : ℤ) : ℂ) := by
          push_cast; field_simp [hq0]
  rw [hsum]
  have hexp_int : ∀ m : ℤ, Complex.exp ((Real.pi : ℂ) * Complex.I * (m : ℂ)) =
      (-1 : ℂ) ^ m.natAbs := by
    intro m
    rcases Int.natAbs_eq m with hm | hm
    · conv_lhs => rw [hm]
      rw [Int.cast_natCast, mul_comm _ (m.natAbs : ℂ), Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    · conv_lhs => rw [hm]
      rw [Int.cast_neg, Int.cast_natCast, mul_neg, Complex.exp_neg,
        mul_comm _ (m.natAbs : ℂ), Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      have hsq : ((-1 : ℂ) ^ m.natAbs) * ((-1 : ℂ) ^ m.natAbs) = 1 := by
        rw [← mul_pow]; norm_num
      exact inv_eq_of_mul_eq_one_left hsq
  rw [hexp_int]
  simp [Int.natAbs_mul]

/-- **Chambers' Formula**: for any coprime rational frequency $\alpha = p / q$
($q \ge 1$, $\gcd(|p|, q) = 1$), coupling $\lambda \in \mathbb{R}$, and real energy
$E \in \mathbb{R}$, there exists $\Delta \in \mathbb{R}$ such that
$\mathrm{tr}\, M_q(z) = \Delta - 2\lambda^q \cos(2\pi q z)$ for all $z \in \mathbb{C}$. -/
theorem trace_almostMathieu_periodic {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p.natAbs q) (lam E : ℝ) :
    ∃ Δ : ℝ, ∀ z : ℂ,
      (TransferCocycle.complexIterate ((p : ℝ) / q)
        (almostMathieuCocycle lam (E : ℂ)) q z : Mat2ℂ).trace =
        (Δ : ℂ) - 2 * (lam : ℂ) ^ q * Complex.cos (2 * Real.pi * (q : ℂ) * z) := by
  set α : ℝ := (p : ℝ) / (q : ℝ)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))
  set T : ℂ[X] := amoPolyProdPoly α lam (E : ℂ) q 0 0 + amoPolyProdPoly α lam (E : ℂ) q 1 1
  have hbounds := coeff_amoPolyProdPoly_bounds α lam (E : ℂ) q
  rcases hbounds with ⟨h00, _, _, h11, h11_2q, hlead00⟩
  have hT_deg : ∀ k > 2 * q, T.coeff k = 0 := fun k hk ↦ by
    simp only [T, Polynomial.coeff_add, h00 k hk, h11 k hk, add_zero]
  have hT_eval : ∀ w : ℂ, T.eval w = (amoPolyProd α lam (E : ℂ) q w).trace := fun w ↦ by
    simp only [T, Polynomial.eval_add, eval_amoPolyProdPoly, Matrix.trace_fin_two]
  have hζq : ζ ^ q = 1 := by
    rw [show ζ ^ q = Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I * (α : ℂ))) from
      (Complex.exp_nat_mul _ q).symm]
    have harg : (q : ℂ) * (2 * Real.pi * Complex.I * (α : ℂ)) =
        (p : ℂ) * (2 * Real.pi * Complex.I) := by
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      simp only [α]; push_cast; field_simp [hq0]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hrot_tr : ∀ w : ℂ, T.eval (ζ * w) = T.eval w := fun w ↦ by
    rw [hT_eval, hT_eval]
    have hshift : ∀ m : ℕ, ∀ u : ℂ,
        amoPolyProd α lam (E : ℂ) (m + 1) u =
          amoPolyProd α lam (E : ℂ) m (ζ * u) * amoPolyMat lam (E : ℂ) u := by
      intro m; induction m with
      | zero => intro u; simp [amoPolyProd_zero, amoPolyProd_succ]
      | succ m ih =>
        intro u
        rw [amoPolyProd_succ, ih u, ← Matrix.mul_assoc]
        congr 1
        rw [amoPolyProd_succ]
        congr 2
        have : Complex.exp (2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℝ) * α)) * u =
            Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) * α)) * (ζ * u) := by
          dsimp only [ζ]
          conv_rhs => rw [← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        exact this
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    have hq_lhs : amoPolyProd α lam (E : ℂ) (m + 1) (ζ * w) =
        amoPolyMat lam (E : ℂ) w * amoPolyProd α lam (E : ℂ) m (ζ * w) := by
      rw [amoPolyProd_succ]
      congr 2
      have hpow : Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) * α)) * (ζ * w) =
          ζ ^ (m + 1) * w := by
        dsimp only [ζ]
        rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      rw [hpow, hζq, one_mul]
    rw [hq_lhs, hshift m w]
    exact Matrix.trace_mul_comm _ _
  have hT_coeff_inv : ∀ k ≤ 2 * q, T.coeff k * ζ ^ k = T.coeff k := by
    let T_rot : ℂ[X] := ∑ k ∈ Finset.range (2 * q + 1), Polynomial.monomial k (T.coeff k * ζ ^ k)
    have hTeval_sum : ∀ u : ℂ, T.eval u = ∑ k ∈ Finset.range (2 * q + 1), T.coeff k * u ^ k := by
      intro u
      rw [Polynomial.eval_eq_sum_range' (n := 2 * q + 1)]
      exact Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hT_deg)
    have hrot_eq : T_rot = T := by
      refine Polynomial.funext fun w ↦ ?_
      rw [← hrot_tr w, hTeval_sum (ζ * w)]
      have hev_rot : T_rot.eval w =
          ∑ k ∈ Finset.range (2 * q + 1), (Polynomial.monomial k (T.coeff k * ζ ^ k)).eval w := by
        dsimp only [T_rot]
        rw [← Polynomial.coe_evalRingHom, map_sum]
      rw [hev_rot]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.eval_monomial, mul_pow]; ring
    intro k hk
    have hck := congrArg (Polynomial.lcoeff ℂ k) hrot_eq
    simp only [T_rot, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
      Finsupp.single_apply] at hck
    simpa [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)] using hck
  have hζ_pow_ne_one : ∀ k : ℕ, ¬ (q ∣ k) → ζ ^ k ≠ 1 := by
    intro k hndvd h1
    rw [← Complex.exp_nat_mul] at h1
    have harg : (k : ℂ) * (2 * Real.pi * Complex.I * (α : ℂ)) =
        (((k : ℝ) * α : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hreal : (((k : ℝ) * α : ℝ) : ℂ) = ((m : ℝ) : ℂ) := by
      simpa using mul_right_cancel₀ h2piI hm
    have hreal' : (k : ℝ) * ((p : ℝ) / (q : ℝ)) = (m : ℝ) := Complex.ofReal_injective hreal
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hint_real : (((k : ℤ) * p : ℤ) : ℝ) = ((m * (q : ℤ) : ℤ) : ℝ) := by
      push_cast; field_simp [hq_ne] at hreal'; linarith
    have hint : (k : ℤ) * p = m * (q : ℤ) := by exact_mod_cast hint_real
    have hdvd_nat : q ∣ k * p.natAbs := by
      have hnat : k * p.natAbs = m.natAbs * q := by
        have := congrArg Int.natAbs hint
        simpa [Int.natAbs_mul] using this
      exact ⟨m.natAbs, by linarith⟩
    exact hndvd (hcop.symm.dvd_of_dvd_mul_right hdvd_nat)
  have hT_coeff_zero : ∀ k ≤ 2 * q, k ≠ 0 → k ≠ q → k ≠ 2 * q → T.coeff k = 0 := by
    intro k hk hne0 hneq hne2q
    have hndvd : ¬ (q ∣ k) := by
      rintro ⟨r, rfl⟩
      rcases r with _ | _ | _ | r
      · exact hne0 (by simp)
      · exact hneq (by simp)
      · exact hne2q (by ring)
      · exact absurd hk (not_le_of_gt (by nlinarith))
    have hinv := hT_coeff_inv k hk
    have hne : ζ ^ k - 1 ≠ 0 := sub_ne_zero.mpr (hζ_pow_ne_one k hndvd)
    exact mul_right_cancel₀ hne (by linear_combination hinv)
  have hT0 : T.coeff 0 = (-lam : ℂ) ^ q := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hT_eval 0, amoPolyProd_zero_apply, Matrix.trace_fin_two]
    simp [hq.ne']
  have hΦ : (∏ j ∈ Finset.range q,
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) * α))) =
      (-1 : ℂ) ^ (p.natAbs * (q - 1)) := by
    simpa [α] using prod_exp_periodic_phase p hq
  have hT2q : T.coeff (2 * q) = (-lam : ℂ) ^ q := by
    rw [Polynomial.coeff_add, h11_2q hq, add_zero, hlead00]
    have hprod_sq : (∏ j ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) * α)) ^ 2) = 1 := by
      rw [Finset.prod_pow, hΦ, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hprod_sq, mul_one]
  have hTeval_three : ∀ w : ℂ, T.eval w =
      (-lam : ℂ) ^ q + T.coeff q * w ^ q + (-lam : ℂ) ^ q * w ^ (2 * q) := by
    intro w
    rw [Polynomial.eval_eq_sum_range' (n := 2 * q + 1)
      (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hT_deg))]
    have hsub : ({0, q, 2 * q} : Finset ℕ) ⊆ Finset.range (2 * q + 1) := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub]
    · have h0q : (0 : ℕ) ≠ q := hq.ne
      have h02q : (0 : ℕ) ≠ 2 * q := by omega
      have hq2q : q ≠ 2 * q := by omega
      simp [Finset.sum_insert, h0q, h02q, hq2q, hT0, hT2q]; ring
    · intro k hk hnot
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hT_coeff_zero k (by omega) hnot.1 hnot.2.1 hnot.2.2, zero_mul]
  have hsign : (-1 : ℂ) ^ (p.natAbs * (q - 1)) * (-1 : ℂ) ^ q = -1 := by
    rw [← pow_add]
    have hodd : Odd (p.natAbs * (q - 1) + q) := by
      rcases Nat.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hp_odd : Odd p.natAbs := by
          rcases Nat.even_or_odd p.natAbs with ⟨s, hs⟩ | hodd_p
          · exfalso
            have h2 : 2 ∣ Nat.gcd p.natAbs q := Nat.dvd_gcd ⟨s, by omega⟩ ⟨r, by omega⟩
            rw [hcop.gcd_eq_one] at h2; omega
          · exact hodd_p
        obtain ⟨s, hs⟩ := hp_odd
        obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        rw [Nat.succ_eq_add_one] at hr
        refine ⟨2 * s * r' + s + 2 * r' + 1, ?_⟩
        have hq_sub : q - 1 = 2 * r' + 1 := by omega
        rw [hq_sub, hr, hs]; ring
      · refine ⟨p.natAbs * r + r, ?_⟩
        have hq_sub : q - 1 = 2 * r := by omega
        rw [hq_sub, hr]; ring
    exact hodd.neg_one_pow
  set Φ : ℂ := (-1 : ℂ) ^ (p.natAbs * (q - 1))
  have hΦ_sq : Φ * Φ = 1 := by
    simp only [Φ]; rw [← mul_pow]; norm_num
  set Δc : ℂ := Φ * T.coeff q
  have htr_formula : ∀ z : ℂ,
      (TransferCocycle.complexIterate α (almostMathieuCocycle lam (E : ℂ)) q z : Mat2ℂ).trace =
        Δc - 2 * (lam : ℂ) ^ q * Complex.cos (2 * Real.pi * (q : ℂ) * z) := by
    intro z
    set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hwq_ne : w ^ q ≠ 0 := pow_ne_zero q hw_ne
    have hprod := amoPolyProd_exp_exact α lam (E : ℂ) q z
    rw [hΦ] at hprod
    have htr := congrArg Matrix.trace hprod
    rw [Matrix.trace_smul, smul_eq_mul, ← hT_eval w, hTeval_three w] at htr
    have hcos_q : 2 * Complex.cos (2 * Real.pi * (q : ℂ) * z) = w ^ q + (w ^ q)⁻¹ := by
      rw [Complex.cos]
      have h1 : Complex.exp (2 * (Real.pi : ℂ) * (q : ℂ) * z * Complex.I) = w ^ q := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      have h2 : Complex.exp (-(2 * (Real.pi : ℂ) * (q : ℂ) * z) * Complex.I) = (w ^ q)⁻¹ := by
        rw [show -(2 * (Real.pi : ℂ) * (q : ℂ) * z) * Complex.I =
          -((q : ℂ) * (2 * Real.pi * Complex.I * z)) by ring, Complex.exp_neg, Complex.exp_nat_mul]
      rw [h1, h2]; ring
    have hdiv : (TransferCocycle.complexIterate α
          (almostMathieuCocycle lam (E : ℂ)) q z : Mat2ℂ).trace =
        Φ * (w ^ q)⁻¹ * ((-lam : ℂ) ^ q + T.coeff q * w ^ q + (-lam : ℂ) ^ q * w ^ (2 * q)) := by
      have h1 := congrArg (fun u : ℂ ↦ Φ * (w ^ q)⁻¹ * u) htr.symm
      have hcancel : Φ * (w ^ q)⁻¹ * (Φ * w ^ q) = 1 := by
        calc Φ * (w ^ q)⁻¹ * (Φ * w ^ q)
            = (Φ * Φ) * ((w ^ q)⁻¹ * w ^ q) := by ring
          _ = 1 := by rw [hΦ_sq, inv_mul_cancel₀ hwq_ne, mul_one]
      rw [← mul_assoc, hcancel, one_mul] at h1
      exact h1
    rw [hdiv]
    have hpow2q : (w ^ q)⁻¹ * w ^ (2 * q) = w ^ q := by
      rw [two_mul, pow_add, ← mul_assoc, inv_mul_cancel₀ hwq_ne, one_mul]
    have hlamq : (-lam : ℂ) ^ q = (-1 : ℂ) ^ q * (lam : ℂ) ^ q := by
      rw [show (-lam : ℂ) = (-1 : ℂ) * (lam : ℂ) by ring, mul_pow]
    calc Φ * (w ^ q)⁻¹ * ((-lam : ℂ) ^ q + T.coeff q * w ^ q + (-lam : ℂ) ^ q * w ^ (2 * q))
        = Φ * T.coeff q * ((w ^ q)⁻¹ * w ^ q) +
            Φ * (-lam : ℂ) ^ q * ((w ^ q)⁻¹ + (w ^ q)⁻¹ * w ^ (2 * q)) := by ring
      _ = Δc + (Φ * (-1 : ℂ) ^ q) * (lam : ℂ) ^ q * (w ^ q + (w ^ q)⁻¹) := by
            rw [inv_mul_cancel₀ hwq_ne, mul_one, hpow2q, hlamq]; ring
      _ = Δc - 2 * (lam : ℂ) ^ q * Complex.cos (2 * Real.pi * (q : ℂ) * z) := by
            rw [hsign, ← hcos_q]; ring
  have hΔ_im : Δc.im = 0 := by
    have h0 := htr_formula 0
    have hreal_mat : ∀ n : ℕ, ∀ i j : Fin 2,
        ((TransferCocycle.complexIterate α (almostMathieuCocycle lam (E : ℂ)) n 0 : Mat2ℂ) i j).im =
          0 := by
      intro n; induction n with
      | zero => intro i j; fin_cases i <;> fin_cases j <;> simp
      | succ n ih =>
        intro i j
        rw [TransferCocycle.complexIterate_succ, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.mul_apply, Fin.sum_univ_two, Complex.add_im, Complex.mul_im, Complex.mul_im]
        have hstep_im : ∀ a b : Fin 2,
            ((almostMathieuCocycle lam (E : ℂ) (0 + (n : ℂ) * (α : ℂ)) : Mat2ℂ) a b).im = 0 := by
          intro a b
          have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
          have hhr := hasRealSlice_qpSchrodingerCocycle hv E
          have hx : (0 : ℂ) + (n : ℂ) * (α : ℂ) = (((n : ℝ) * α : ℝ) : ℂ) := by push_cast; ring
          rw [almostMathieuCocycle_def, hx]
          exact hhr ((n : ℝ) * α) a b
        rw [hstep_im i 0, hstep_im i 1, ih 0 j, ih 1 j]; ring
    have htr0_im : ((TransferCocycle.complexIterate α
        (almostMathieuCocycle lam (E : ℂ)) q 0 : Mat2ℂ).trace).im = 0 := by
      rw [Matrix.trace_fin_two, Complex.add_im, hreal_mat q 0 0, hreal_mat q 1 1, add_zero]
    have hcos0 : (2 * (lam : ℂ) ^ q * Complex.cos (2 * Real.pi * (q : ℂ) * 0)).im = 0 := by
      rw [mul_zero, Complex.cos_zero, mul_one, ← Complex.ofReal_pow,
        show (2 : ℂ) * ((lam ^ q : ℝ) : ℂ) = ((2 * lam ^ q : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_im]
    have him := congrArg Complex.im h0
    rw [htr0_im, Complex.sub_im, hcos0, sub_zero] at him
    exact him.symm
  refine ⟨Δc.re, fun z ↦ ?_⟩
  rw [show (Δc.re : ℂ) = Δc from Complex.ext rfl hΔ_im.symm]
  exact htr_formula z

/-! ### 2. Explicit Floquet Green's Function Spectral Bound -/

private lemma qpIterate_periodic_add_mul {p : ℤ} {q : ℕ} (hq : 0 < q)
    {A : ℝ → SL2ℂ} (hper : Function.Periodic A 1) (n k : ℤ) (x : ℝ) :
    TransferCocycle.qpIterate ((p : ℝ) / q) A (n + k * (q : ℤ)) x =
      TransferCocycle.qpIterate ((p : ℝ) / q) A n x *
        TransferCocycle.qpIterate ((p : ℝ) / q) A (q : ℤ) x ^ k := by
  have hper_int : ∀ (m : ℤ) (y : ℝ), A (y + (m : ℝ)) = A y := fun m y ↦ by
    simpa [zsmul_eq_mul] using hper.int_mul m y
  have hiter_int : ∀ (m : ℤ) (s : ℤ) (y : ℝ),
      TransferCocycle.qpIterate ((p : ℝ) / q) A s (y + (m : ℝ)) =
        TransferCocycle.qpIterate ((p : ℝ) / q) A s y := by
    intro m s y
    induction s using Int.induction_on with
    | zero => simp
    | succ j ih =>
      rw [TransferCocycle.qpIterate_add_one, TransferCocycle.qpIterate_add_one, ih,
        show y + (m : ℝ) + ((j : ℤ) : ℝ) * ((p : ℝ) / q) =
          (y + ((j : ℤ) : ℝ) * ((p : ℝ) / q)) + (m : ℝ) by ring, hper_int]
    | pred j ih =>
      set r : ℤ := -(j : ℤ)
      have h1 := TransferCocycle.qpIterate_add_one ((p : ℝ) / q) A (r - 1) (y + (m : ℝ))
      have h2 := TransferCocycle.qpIterate_add_one ((p : ℝ) / q) A (r - 1) y
      rw [sub_add_cancel] at h1 h2
      have hA : A (y + (m : ℝ) + ((r - 1 : ℤ) : ℝ) * ((p : ℝ) / q)) =
          A (y + ((r - 1 : ℤ) : ℝ) * ((p : ℝ) / q)) := by
        rw [show y + (m : ℝ) + ((r - 1 : ℤ) : ℝ) * ((p : ℝ) / q) =
          (y + ((r - 1 : ℤ) : ℝ) * ((p : ℝ) / q)) + (m : ℝ) by ring, hper_int]
      rw [ih, hA] at h1
      exact mul_left_cancel (h1.symm.trans h2)
  have hkq : ((k * (q : ℤ) : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ)) = ((k * p : ℤ) : ℝ) := by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    push_cast; field_simp [hq0]
  have hpow : ∀ k' : ℤ,
      TransferCocycle.qpIterate ((p : ℝ) / q) A (k' * (q : ℤ)) x =
        TransferCocycle.qpIterate ((p : ℝ) / q) A (q : ℤ) x ^ k' := by
    intro k'
    induction k' using Int.induction_on with
    | zero => simp
    | succ j ih =>
      rw [show ((j : ℤ) + 1) * (q : ℤ) = (q : ℤ) + (j : ℤ) * (q : ℤ) by ring,
        TransferCocycle.qpIterate_add, ih]
      have harg : ((j * (q : ℤ) : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ)) = ((j * p : ℤ) : ℝ) := by
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        push_cast; field_simp [hq0]
      rw [show (((j : ℤ) * (q : ℤ) : ℤ) : ℝ) * ((p : ℝ) / q) = ((j * p : ℤ) : ℝ) from harg,
        hiter_int (j * p) (q : ℤ) x, add_comm (j : ℤ) 1, zpow_one_add]
    | pred j ih =>
      set r : ℤ := -(j : ℤ)
      have hstep := TransferCocycle.qpIterate_add ((p : ℝ) / q) A (q : ℤ) ((r - 1) * (q : ℤ)) x
      have harg : (((r - 1) * (q : ℤ) : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ)) =
          (((r - 1) * p : ℤ) : ℝ) := by
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        push_cast; field_simp [hq0]
      rw [show (q : ℤ) + (r - 1) * (q : ℤ) = r * (q : ℤ) by ring, ih, harg,
        hiter_int ((r - 1) * p) (q : ℤ) x] at hstep
      have hinv := congrArg
        (fun g : SL2ℂ ↦ (TransferCocycle.qpIterate ((p : ℝ) / q) A (q : ℤ) x)⁻¹ * g) hstep.symm
      rw [inv_mul_cancel_left] at hinv
      rw [hinv, show r - 1 = (-1 : ℤ) + r by ring, zpow_add, zpow_neg_one]
  rw [TransferCocycle.qpIterate_add, hkq, hiter_int (k * p) n x, hpow k]

private lemma exists_eigenvector_sl2_vec (M : SL2ℂ) (μ : ℂ)
    (hroot : μ ^ 2 - (M : Mat2ℂ).trace * μ + 1 = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (M : Mat2ℂ).mulVec v = μ • v := by
  let N : Mat2ℂ := (M : Mat2ℂ) - μ • (1 : Mat2ℂ)
  have hNdet : N.det = 0 := by
    have hMdet : (M : Mat2ℂ).det = 1 := M.2
    rw [Matrix.det_fin_two] at hMdet ⊢; rw [Matrix.trace_fin_two] at hroot
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero, sub_zero,
      one_ne_zero]
    linear_combination hroot + hMdet
  have hvec : ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ N.mulVec w = 0 := by
    by_cases h0 : N 0 0 = 0 ∧ N 0 1 = 0
    · by_cases h1 : N 1 0 = 0 ∧ N 1 1 = 0
      · refine ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2]
      · refine ⟨![N 1 1, -N 1 0], fun h ↦ h1 ⟨?_, ?_⟩, ?_⟩
        · have := congrFun h 1; simpa using this
        · have := congrFun h 0; simpa using this
        · ext i; fin_cases i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · refine ⟨![N 0 1, -N 0 0], fun h ↦ h0 ⟨?_, ?_⟩, ?_⟩
      · have := congrFun h 1; simpa using this
      · have := congrFun h 0; simpa using this
      · rw [Matrix.det_fin_two] at hNdet
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · ring
        · linear_combination -hNdet
  obtain ⟨w, hw_ne, hNw⟩ := hvec
  refine ⟨w, hw_ne, ?_⟩
  ext i
  have hi := congrFun hNw i
  simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hi
  exact hi

private lemma sl2_zpow_mulVec_eigenvector (M : SL2ℂ) {μ : ℂ} (hμ : μ ≠ 0) {v : Fin 2 → ℂ}
    (hMv : (M : Mat2ℂ).mulVec v = μ • v) (k : ℤ) :
    ((M ^ k : SL2ℂ) : Mat2ℂ).mulVec v = (μ ^ k) • v := by
  have hinv_v : ((M⁻¹ : SL2ℂ) : Mat2ℂ).mulVec v = (μ⁻¹) • v := by
    have h1 := congrArg (fun w : Fin 2 → ℂ ↦ ((M⁻¹ : SL2ℂ) : Mat2ℂ).mulVec w) hMv.symm
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun w : Fin 2 → ℂ ↦ (μ⁻¹) • w) h1
    rwa [smul_smul, inv_mul_cancel₀ hμ, one_smul] at h2
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hMv,
      Matrix.mulVec_smul, ih, smul_smul, zpow_add_one₀ hμ, mul_comm]
  | pred j ih =>
    set r : ℤ := -(j : ℤ)
    have h1 : (M : Mat2ℂ).mulVec (((M ^ (r - 1) : SL2ℂ) : Mat2ℂ).mulVec v) = (μ ^ r) • v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
        show M * M ^ (r - 1) = M ^ r by rw [← zpow_one_add, show 1 + (r - 1) = r by ring], ih]
    have h2 := congrArg (fun w : Fin 2 → ℂ ↦ ((M⁻¹ : SL2ℂ) : Mat2ℂ).mulVec w) h1
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h2
    rw [h2, Matrix.mulVec_smul, hinv_v, smul_smul, zpow_sub_one₀ hμ, mul_comm]

private lemma summable_rho_zpow_div_sub {q : ℕ} (hq : 0 < q) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k₀ : ℤ) :
    Summable (fun n : ℤ ↦ ρ ^ (n / (q : ℤ) - k₀).natAbs) ∧
      ∑' n : ℤ, ρ ^ (n / (q : ℤ) - k₀).natAbs ≤ (q : ℝ) * (2 / (1 - ρ)) := by
  have hgeom : Summable (fun j : ℕ ↦ ρ ^ j) := summable_geometric_of_lt_one hρ0 hρ1
  have hsum_Z : Summable (fun k : ℤ ↦ ρ ^ k.natAbs) ∧
      ∑' k : ℤ, ρ ^ k.natAbs ≤ 2 / (1 - ρ) := by
    have hs1 : Summable (fun j : ℕ ↦ ρ ^ (j : ℤ).natAbs) := by
      have : (fun j : ℕ ↦ ρ ^ (j : ℤ).natAbs) = fun j : ℕ ↦ ρ ^ j :=
        funext fun j ↦ by rw [Int.natAbs_natCast]
      rw [this]; exact hgeom
    have hs2 : Summable (fun j : ℕ ↦ ρ ^ (-((j : ℤ) + 1)).natAbs) := by
      have : (fun j : ℕ ↦ ρ ^ (-((j : ℤ) + 1)).natAbs) = fun j : ℕ ↦ ρ * ρ ^ j :=
        funext fun j ↦ by
          rw [Int.natAbs_neg, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl,
            Int.natAbs_natCast, pow_succ']
      rw [this]; exact hgeom.mul_left ρ
    have hsumZ : Summable (fun k : ℤ ↦ ρ ^ k.natAbs) :=
      Summable.of_nat_of_neg_add_one (f := fun k : ℤ ↦ ρ ^ k.natAbs) hs1 hs2
    refine ⟨hsumZ, ?_⟩
    have hsplit : ∑' k : ℤ, ρ ^ k.natAbs =
        (∑' j : ℕ, ρ ^ j) + ∑' j : ℕ, ρ ^ (j + 1) := by
      rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ ↦ ρ ^ k.natAbs) hs1 hs2]
      congr 1
    rw [hsplit, tsum_geometric_of_lt_one hρ0 hρ1]
    have htail : ∑' j : ℕ, ρ ^ (j + 1) = ρ * (1 - ρ)⁻¹ := by
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
    rw [htail]
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    rw [div_eq_mul_inv]
    nlinarith [inv_pos.mpr h1ρ]
  have hshift : Summable (fun k : ℤ ↦ ρ ^ (k - k₀).natAbs) ∧
      ∑' k : ℤ, ρ ^ (k - k₀).natAbs ≤ 2 / (1 - ρ) := by
    let e : ℤ ≃ ℤ := Equiv.subRight k₀
    have heq : (∑' k : ℤ, ρ ^ (k - k₀).natAbs) = ∑' k : ℤ, ρ ^ k.natAbs :=
      e.tsum_eq (fun k : ℤ ↦ ρ ^ k.natAbs)
    exact ⟨e.summable_iff.mpr hsum_Z.1, heq.le.trans hsum_Z.2⟩
  let eqv : ℤ ≃ ℤ × Fin q :=
    { toFun := fun n ↦ (n / (q : ℤ), ⟨(n % (q : ℤ)).toNat, by
        have hnn := Int.emod_nonneg n (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos n (by exact_mod_cast hq : (0 : ℤ) < q)
        omega⟩)
      invFun := fun p ↦ p.1 * (q : ℤ) + (p.2.val : ℤ)
      left_inv := fun n ↦ by
        have hnn := Int.emod_nonneg n (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
        dsimp only
        rw [Int.toNat_of_nonneg hnn, mul_comm, Int.mul_ediv_add_emod]
      right_inv := fun ⟨k, r⟩ ↦ by
        ext
        · dsimp only
          rw [Int.add_ediv_of_dvd_left (dvd_mul_left (q : ℤ) k),
            Int.mul_ediv_cancel k (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0),
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg r.val) (by exact_mod_cast r.isLt), add_zero]
        · dsimp only
          rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod,
            Int.emod_eq_of_lt (Nat.cast_nonneg r.val) (by exact_mod_cast r.isLt),
            Int.toNat_natCast] }
  have hprod : Summable (fun p : ℤ × Fin q ↦ ρ ^ (p.1 - k₀).natAbs) := by
    rw [summable_prod_of_nonneg (fun _ ↦ pow_nonneg hρ0 _)]
    refine ⟨fun k ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hshift.1.mul_left (q : ℝ)
  refine ⟨eqv.summable_iff.mpr hprod, ?_⟩
  have hts : (∑' n : ℤ, ρ ^ (n / (q : ℤ) - k₀).natAbs) =
      ∑' p : ℤ × Fin q, ρ ^ (p.1 - k₀).natAbs :=
    eqv.tsum_eq (fun p : ℤ × Fin q ↦ ρ ^ (p.1 - k₀).natAbs)
  rw [hts, hprod.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hshift.2 (Nat.cast_nonneg q)

private lemma schur_row_cauchy_schwarz {g : ℤ → ℂ} {M : ℝ}
    (hg : Summable (fun n : ℤ ↦ ‖g n‖)) (hgM : ∑' n : ℤ, ‖g n‖ ≤ M) (ψ : ℓ²ℤ) :
    Summable (fun n : ℤ ↦ ‖g n * ψ n‖) ∧
    Summable (fun n : ℤ ↦ ‖g n‖ * ‖ψ n‖ ^ 2) ∧
    ‖∑' n : ℤ, g n * ψ n‖ ^ 2 ≤ M * ∑' n : ℤ, ‖g n‖ * ‖ψ n‖ ^ 2 := by
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hsum_term : Summable (fun n : ℤ ↦ ‖g n * ψ n‖) := by
    refine (hg.mul_right ‖ψ‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm h2ne ψ n) (norm_nonneg _)
  have hsq_sum : Summable (fun n : ℤ ↦ ‖g n‖ * ‖ψ n‖ ^ 2) :=
    (hg.mul_right (‖ψ‖ ^ 2)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [norm_nonneg (ψ n), norm_nonneg ψ])
          (lp.norm_apply_le_norm h2ne ψ n)) (norm_nonneg _))
  refine ⟨hsum_term, hsq_sum, ?_⟩
  have htri : ‖∑' n : ℤ, g n * ψ n‖ ≤ ∑' n : ℤ, ‖g n‖ * ‖ψ n‖ := by
    calc ‖∑' n : ℤ, g n * ψ n‖
        ≤ ∑' n : ℤ, ‖g n * ψ n‖ := norm_tsum_le_tsum_norm hsum_term
      _ = ∑' n : ℤ, ‖g n‖ * ‖ψ n‖ := tsum_congr fun n ↦ norm_mul _ _
  have hcs_fin : ∀ s : Finset ℤ,
      (∑ n ∈ s, ‖g n‖ * ‖ψ n‖) ^ 2 ≤
        (∑ n ∈ s, ‖g n‖) * (∑ n ∈ s, ‖g n‖ * ‖ψ n‖ ^ 2) := fun s ↦ by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun n ↦ Real.sqrt ‖g n‖) (fun n ↦ Real.sqrt ‖g n‖ * ‖ψ n‖)
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    · congr 1
      · exact Finset.sum_congr rfl fun n _ ↦ Real.sq_sqrt (norm_nonneg _)
      · exact Finset.sum_congr rfl fun n _ ↦ by
          rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  have hsum_lhs : Summable (fun n : ℤ ↦ ‖g n‖ * ‖ψ n‖) := by
    simpa only [norm_mul] using hsum_term
  have hcs_tsum : (∑' n : ℤ, ‖g n‖ * ‖ψ n‖) ^ 2 ≤ M * (∑' n : ℤ, ‖g n‖ * ‖ψ n‖ ^ 2) := by
    refine le_of_tendsto (hsum_lhs.hasSum.pow 2) (Eventually.of_forall fun s ↦ ?_)
    calc (∑ n ∈ s, ‖g n‖ * ‖ψ n‖) ^ 2
        ≤ (∑ n ∈ s, ‖g n‖) * (∑ n ∈ s, ‖g n‖ * ‖ψ n‖ ^ 2) := hcs_fin s
      _ ≤ (∑' n : ℤ, ‖g n‖) * (∑' n : ℤ, ‖g n‖ * ‖ψ n‖ ^ 2) :=
          mul_le_mul (Summable.sum_le_tsum s (fun _ _ ↦ norm_nonneg _) hg)
            (Summable.sum_le_tsum s
              (fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) hsq_sum)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
            (tsum_nonneg fun _ ↦ norm_nonneg _)
      _ ≤ M * (∑' n : ℤ, ‖g n‖ * ‖ψ n‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hgM
            (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
  have htsum_nn : 0 ≤ ∑' n : ℤ, ‖g n‖ * ‖ψ n‖ :=
    tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (sq_le_sq' (by linarith [norm_nonneg (∑' n : ℤ, g n * ψ n), htsum_nn]) htri).trans hcs_tsum

private lemma schur_test_bounded {G : ℤ → ℤ → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hrow : ∀ m : ℤ, Summable (fun n : ℤ ↦ ‖G m n‖) ∧ ∑' n : ℤ, ‖G m n‖ ≤ M)
    (hcol : ∀ n : ℤ, Summable (fun m : ℤ ↦ ‖G m n‖) ∧ ∑' m : ℤ, ‖G m n‖ ≤ M) :
    ∃ R : ℓ²ℤ →L[ℂ] ℓ²ℤ, ∀ (ψ : ℓ²ℤ) (m : ℤ), R ψ m = ∑' n : ℤ, G m n * ψ n := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem_sq : ∀ ψ : ℓ²ℤ, Summable (fun n : ℤ ↦ ‖ψ n‖ ^ 2) ∧
      ∑' n : ℤ, ‖ψ n‖ ^ 2 = ‖ψ‖ ^ 2 := fun ψ ↦ by
    have hm := (memℓp_gen_iff hp2).mp ψ.2
    have hnorm := lp.norm_rpow_eq_tsum hp2 ψ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hm hnorm
    exact ⟨hm, hnorm.symm⟩
  have hdbl : ∀ ψ : ℓ²ℤ, Summable (fun m : ℤ ↦ ‖∑' n : ℤ, G m n * ψ n‖ ^ 2) ∧
      ∑' m : ℤ, ‖∑' n : ℤ, G m n * ψ n‖ ^ 2 ≤ (M * ‖ψ‖) ^ 2 := fun ψ ↦ by
    have hcol_sq : ∀ n : ℤ, Summable (fun m : ℤ ↦ ‖G m n‖ * ‖ψ n‖ ^ 2) := fun n ↦
      (hcol n).1.mul_right (‖ψ n‖ ^ 2)
    have houter : Summable (fun n : ℤ ↦ ∑' m : ℤ, ‖G m n‖ * ‖ψ n‖ ^ 2) := by
      refine ((hmem_sq ψ).1.mul_left M).of_nonneg_of_le
        (fun n ↦ tsum_nonneg fun m ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) fun n ↦ ?_
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (hcol n).2 (sq_nonneg _)
    have hswap : Summable (fun p : ℤ × ℤ ↦ ‖G p.2 p.1‖ * ‖ψ p.1‖ ^ 2) :=
      (summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))).mpr
        ⟨hcol_sq, houter⟩
    have hprod : Summable (fun p : ℤ × ℤ ↦ ‖G p.1 p.2‖ * ‖ψ p.2‖ ^ 2) :=
      (Equiv.prodComm ℤ ℤ).summable_iff.mp hswap
    have hsum_m : Summable (fun m : ℤ ↦ M * ∑' n : ℤ, ‖G m n‖ * ‖ψ n‖ ^ 2) :=
      ((summable_prod_of_nonneg
        (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))).mp hprod).2.mul_left M
    have hsum_R : Summable (fun m : ℤ ↦ ‖∑' n : ℤ, G m n * ψ n‖ ^ 2) :=
      hsum_m.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦
        (schur_row_cauchy_schwarz (hrow m).1 (hrow m).2 ψ).2.2
    have hcol_dom : Summable (fun n : ℤ ↦ (∑' m : ℤ, ‖G m n‖) * ‖ψ n‖ ^ 2) := by
      refine ((hmem_sq ψ).1.mul_left M).of_nonneg_of_le
        (fun n ↦ mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (sq_nonneg _))
        (fun n ↦ mul_le_mul_of_nonneg_right (hcol n).2 (sq_nonneg _))
    refine ⟨hsum_R, ?_⟩
    calc ∑' m : ℤ, ‖∑' n : ℤ, G m n * ψ n‖ ^ 2
        ≤ ∑' m : ℤ, M * ∑' n : ℤ, ‖G m n‖ * ‖ψ n‖ ^ 2 :=
          hsum_R.tsum_le_tsum (fun m ↦ (schur_row_cauchy_schwarz (hrow m).1 (hrow m).2 ψ).2.2)
            hsum_m
      _ = M * ∑' m : ℤ, ∑' n : ℤ, ‖G m n‖ * ‖ψ n‖ ^ 2 := tsum_mul_left
      _ = M * ∑' n : ℤ, ∑' m : ℤ, ‖G m n‖ * ‖ψ n‖ ^ 2 := by
          congr 1
          exact (Summable.tsum_comm' (f := fun m n ↦ ‖G m n‖ * ‖ψ n‖ ^ 2) hprod
            (fun m ↦ (schur_row_cauchy_schwarz (hrow m).1 (hrow m).2 ψ).2.1) hcol_sq).symm
      _ = M * ∑' n : ℤ, (∑' m : ℤ, ‖G m n‖) * ‖ψ n‖ ^ 2 := by
          congr 1; exact tsum_congr fun n ↦ tsum_mul_right
      _ ≤ M * ∑' n : ℤ, M * ‖ψ n‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (hcol_dom.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right (hcol n).2 (sq_nonneg _))
              ((hmem_sq ψ).1.mul_left M)) hM0
      _ = (M * ‖ψ‖) ^ 2 := by rw [tsum_mul_left, (hmem_sq ψ).2]; ring
  let Rlin : ℓ²ℤ →ₗ[ℂ] ℓ²ℤ :=
    { toFun := fun ψ ↦ ⟨fun m ↦ ∑' n : ℤ, G m n * ψ n,
        (memℓp_gen_iff hp2).mpr (by simpa [Real.rpow_two] using (hdbl ψ).1)⟩
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext m; change (∑' n : ℤ, G m n * (ψ₁ n + ψ₂ n)) = _
        simp_rw [mul_add]
        exact Summable.tsum_add
          (schur_row_cauchy_schwarz (hrow m).1 (hrow m).2 ψ₁).1.of_norm
          (schur_row_cauchy_schwarz (hrow m).1 (hrow m).2 ψ₂).1.of_norm
      map_smul' := fun c ψ ↦ by
        ext m; change (∑' n : ℤ, G m n * (c * ψ n)) = c * ∑' n : ℤ, G m n * ψ n
        simp_rw [← mul_assoc, mul_comm (G m _) c, mul_assoc]
        exact tsum_mul_left }
  refine ⟨Rlin.mkContinuous M fun ψ ↦ ?_, fun ψ m ↦ rfl⟩
  have hnorm_sq : ‖Rlin ψ‖ ^ 2 = ∑' m : ℤ, ‖∑' n : ℤ, G m n * ψ n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp2 (Rlin ψ)
    simpa [Rlin, Real.rpow_two] using h
  have hle_sq : ‖Rlin ψ‖ ^ 2 ≤ (M * ‖ψ‖) ^ 2 := hnorm_sq.le.trans (hdbl ψ).2
  nlinarith [norm_nonneg (Rlin ψ), mul_nonneg hM0 (norm_nonneg ψ)]

private lemma exists_floquet_solutions {p : ℤ} {q : ℕ} (hq : 0 < q) (lam E x₀ : ℝ)
    (hgt2 : 2 < ‖(TransferCocycle.complexIterate ((p : ℝ) / q)
      (almostMathieuCocycle lam (E : ℂ)) q (x₀ : ℂ) : Mat2ℂ).trace‖) :
    ∃ (up um : ℤ → ℂ) (W μp : ℂ) (C₀ : ℝ),
      W ≠ 0 ∧ 0 < ‖μp‖ ∧ ‖μp‖ < 1 ∧ 0 < C₀ ∧
      (∀ n : ℤ, up (n + 1) + up (n - 1) +
        ((qpPotential ((p : ℝ) / q) (almostMathieuPotentialFun lam) x₀ n : ℝ) : ℂ) * up n =
          (E : ℂ) * up n) ∧
      (∀ n : ℤ, um (n + 1) + um (n - 1) +
        ((qpPotential ((p : ℝ) / q) (almostMathieuPotentialFun lam) x₀ n : ℝ) : ℂ) * um n =
          (E : ℂ) * um n) ∧
      (∀ n : ℤ, up n * um (n - 1) - up (n - 1) * um n = W) ∧
      (∀ n : ℤ, ‖up n‖ ≤ C₀ * ‖μp‖ ^ (n / (q : ℤ))) ∧
      (∀ n : ℤ, ‖um n‖ ≤ C₀ * ‖μp‖ ^ (-(n / (q : ℤ)))) := by
  set α : ℝ := (p : ℝ) / (q : ℝ)
  set A : ℝ → SL2ℂ := TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) 0
  set M : SL2ℂ := TransferCocycle.complexIterate α (almostMathieuCocycle lam (E : ℂ)) q (x₀ : ℂ)
  have hMq : TransferCocycle.qpIterate α A (q : ℤ) x₀ = M := by
    simpa [A, M] using
      TransferCocycle.qpIterate_complexifiedSlice_natCast α
        (almostMathieuCocycle lam (E : ℂ)) 0 q x₀
  obtain ⟨μ₁, μ₂, hsum, hprod, _⟩ := TransferCocycle.exists_sl2_eigenvalues M
  have hnorm_prod : ‖μ₁‖ * ‖μ₂‖ = 1 := by rw [← norm_mul, hprod, norm_one]
  have hne_one : ‖μ₁‖ ≠ 1 := by
    intro h1
    have h2 : ‖μ₂‖ = 1 := by nlinarith
    have hle : ‖(M : Mat2ℂ).trace‖ ≤ 2 := by
      rw [← hsum]; exact (norm_add_le μ₁ μ₂).trans (by linarith)
    linarith
  have hex_pair : ∃ μp μm : ℂ, μp + μm = (M : Mat2ℂ).trace ∧ μp * μm = 1 ∧ ‖μp‖ < 1 := by
    rcases lt_or_gt_of_ne hne_one with hlt | hgt
    · exact ⟨μ₁, μ₂, hsum, hprod, hlt⟩
    · refine ⟨μ₂, μ₁, by linear_combination hsum, by linear_combination hprod, ?_⟩
      nlinarith [norm_nonneg μ₂]
  obtain ⟨μp, μm, hpm_sum, hpm_prod, hμp_lt1⟩ := hex_pair
  have hμp_ne : μp ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hpm_prod; exact zero_ne_one hpm_prod
  have hμm_ne : μm ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hpm_prod; exact zero_ne_one hpm_prod
  have hμp_pos : 0 < ‖μp‖ := norm_pos_iff.mpr hμp_ne
  have hμm_inv : ‖μm‖ = ‖μp‖⁻¹ := by
    have hp : ‖μp‖ * ‖μm‖ = 1 := by rw [← norm_mul, hpm_prod, norm_one]
    exact eq_inv_of_mul_eq_one_right hp
  have hμ_ne : μp ≠ μm := by
    intro h
    rw [← h] at hpm_prod
    have : ‖μp‖ * ‖μp‖ = 1 := by rw [← norm_mul, hpm_prod, norm_one]
    nlinarith [norm_nonneg μp]
  obtain ⟨vp, hvp_ne, hMvp⟩ :=
    exists_eigenvector_sl2_vec M μp (by rw [← hpm_sum]; linear_combination -hpm_prod)
  obtain ⟨vm, hvm_ne, hMvm⟩ :=
    exists_eigenvector_sl2_vec M μm (by rw [← hpm_sum]; linear_combination -hpm_prod)
  have hv_per : Function.Periodic A 1 := by
    have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
    have hA := isAnalyticCocycle_qpSchrodingerCocycle hv (E : ℂ)
    have h0mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := mem_Ioo.mpr ⟨by norm_num, by norm_num⟩
    simpa [A, almostMathieuCocycle_def] using hA.periodic_complexifiedSlice h0mem
  let Up : ℤ → Fin 2 → ℂ := fun n ↦ (TransferCocycle.qpIterate α A n x₀ : Mat2ℂ).mulVec vp
  let Um : ℤ → Fin 2 → ℂ := fun n ↦ (TransferCocycle.qpIterate α A n x₀ : Mat2ℂ).mulVec vm
  let up : ℤ → ℂ := fun n ↦ Up n 0
  let um : ℤ → ℂ := fun n ↦ Um n 0
  let V : lp (fun _ : ℤ ↦ ℝ) ⊤ := qpPotential α (almostMathieuPotentialFun lam) x₀
  have hstep_A : ∀ n : ℤ, (A (x₀ + (n : ℝ) * α) : Mat2ℂ) =
      Matrix.of ![![(E : ℂ) - (V n : ℂ), -1], ![1, 0]] := fun n ↦ by
    have hv := isAnalyticPotential_almostMathieuPotentialFun zero_lt_one lam
    have hqstep := qpSchrodingerCocycle_eq_transferStepSL hv (E : ℂ) α x₀ n
    have hcoe := congrArg (fun g : SL2ℂ ↦ (g : Mat2ℂ)) hqstep
    simpa [A, V, almostMathieuCocycle_def, TransferCocycle.complexifiedSlice_zero_apply,
      JacobiOperator.transferStep_def] using hcoe
  have hU_rec : ∀ (U : ℤ → Fin 2 → ℂ) (v : Fin 2 → ℂ),
      (∀ n, U n = (TransferCocycle.qpIterate α A n x₀ : Mat2ℂ).mulVec v) →
      (∀ n : ℤ, U (n + 1) 1 = U n 0) ∧
      (∀ n : ℤ, U (n + 1) 0 + U (n - 1) 0 + (V n : ℂ) * U n 0 = (E : ℂ) * U n 0) := by
    intro U v hU
    have hnext : ∀ n : ℤ, U (n + 1) = (A (x₀ + (n : ℝ) * α) : Mat2ℂ).mulVec (U n) := fun n ↦ by
      rw [hU (n + 1), TransferCocycle.qpIterate_add_one, Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.mulVec_mulVec, ← hU n]
    have h1 : ∀ n : ℤ, U (n + 1) 1 = U n 0 := fun n ↦ by
      have := congrFun (hnext n) 1
      simpa [hstep_A n, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    refine ⟨h1, fun n ↦ ?_⟩
    have h0 := congrFun (hnext n) 0
    simp only [hstep_A n, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
    have hprev : U n 1 = U (n - 1) 0 := by simpa [sub_add_cancel] using h1 (n - 1)
    rw [hprev] at h0
    linear_combination h0
  obtain ⟨hUp1, hup_eq⟩ := hU_rec Up vp (fun _ ↦ rfl)
  obtain ⟨hUm1, hum_eq⟩ := hU_rec Um vm (fun _ ↦ rfl)
  let W : ℂ := vp 0 * vm 1 - vp 1 * vm 0
  have hW_ne : W ≠ 0 := by
    intro hW0
    have hcol_dep : ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • vp + c₂ • vm = 0 := by
      by_cases h0 : vp 0 = 0
      · have h1 : vp 1 ≠ 0 := fun h1 ↦ hvp_ne (funext fun i ↦ by fin_cases i <;> assumption)
        have hm0 : vm 0 = 0 := by
          have : -vp 1 * vm 0 = 0 := by linear_combination hW0 - h0 * vm 1
          exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr h1)
        refine ⟨vm 1, -vp 1, Or.inr (neg_ne_zero.mpr h1), ?_⟩
        ext i; fin_cases i <;> simp [h0, hm0]; ring
      · refine ⟨vm 0, -vp 0, Or.inr (neg_ne_zero.mpr h0), ?_⟩
        ext i; fin_cases i <;> simp
        · ring
        · linear_combination -hW0
    obtain ⟨c₁, c₂, hne, hlin⟩ := hcol_dep
    have hMlin : (M : Mat2ℂ).mulVec (c₁ • vp + c₂ • vm) = 0 := by rw [hlin, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMvp, hMvm,
      smul_smul, smul_smul] at hMlin
    have hsub : (c₁ * (μp - μm)) • vp = 0 := by
      ext i; have hi1 := congrFun hlin i; have hi2 := congrFun hMlin i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢
      linear_combination hi2 - μm * hi1
    have hsub2 : (c₂ * (μm - μp)) • vm = 0 := by
      ext i; have hi1 := congrFun hlin i; have hi2 := congrFun hMlin i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢
      linear_combination hi2 - μp * hi1
    rcases hne with hc1 | hc2
    · exact hvp_ne ((smul_eq_zero.mp hsub).resolve_left (mul_ne_zero hc1 (sub_ne_zero.mpr hμ_ne)))
    · exact hvm_ne ((smul_eq_zero.mp hsub2).resolve_left
        (mul_ne_zero hc2 (sub_ne_zero.mpr hμ_ne.symm)))
  have hW_const : ∀ n : ℤ, up n * um (n - 1) - up (n - 1) * um n = W := by
    intro n
    have hdet1 : (Matrix.of ![![Up n 0, Um n 0], ![Up n 1, Um n 1]]).det =
        (Matrix.of ![![vp 0, vm 0], ![vp 1, vm 1]]).det := by
      have hmul : Matrix.of ![![Up n 0, Um n 0], ![Up n 1, Um n 1]] =
          (TransferCocycle.qpIterate α A n x₀ : Mat2ℂ) *
            Matrix.of ![![vp 0, vm 0], ![vp 1, vm 1]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Up, Um, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hmul, Matrix.det_mul, (TransferCocycle.qpIterate α A n x₀).2, one_mul]
    rw [Matrix.det_fin_two, Matrix.det_fin_two] at hdet1
    have hp1 : Up n 1 = up (n - 1) := by simpa [up, sub_add_cancel] using hUp1 (n - 1)
    have hm1 : Um n 1 = um (n - 1) := by simpa [um, sub_add_cancel] using hUm1 (n - 1)
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hp1, hm1] at hdet1
    linear_combination hdet1
  have hup_floq : ∀ n : ℤ, up n = μp ^ (n / (q : ℤ)) * up (n % (q : ℤ)) := fun n ↦ by
    have hsplit : n = n % (q : ℤ) + (n / (q : ℤ)) * (q : ℤ) := by
      rw [mul_comm, Int.emod_add_mul_ediv]
    change Up n 0 = _
    conv_lhs => rw [hsplit]
    dsimp only [Up]
    rw [qpIterate_periodic_add_mul hq hv_per, hMq, Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, sl2_zpow_mulVec_eigenvector M hμp_ne hMvp, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul]
  have hum_floq : ∀ n : ℤ, um n = μm ^ (n / (q : ℤ)) * um (n % (q : ℤ)) := fun n ↦ by
    have hsplit : n = n % (q : ℤ) + (n / (q : ℤ)) * (q : ℤ) := by
      rw [mul_comm, Int.emod_add_mul_ediv]
    change Um n 0 = _
    conv_lhs => rw [hsplit]
    dsimp only [Um]
    rw [qpIterate_periodic_add_mul hq hv_per, hMq, Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, sl2_zpow_mulVec_eigenvector M hμm_ne hMvm, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul]
  let C₀ : ℝ := 1 + ∑ r ∈ Finset.range q, (‖up (r : ℤ)‖ + ‖um (r : ℤ)‖)
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ ∑ r ∈ Finset.range q, (‖up (r : ℤ)‖ + ‖um (r : ℤ)‖) :=
      Finset.sum_nonneg fun r _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  have hrem_bd : ∀ n : ℤ, ‖up (n % (q : ℤ))‖ ≤ C₀ ∧ ‖um (n % (q : ℤ))‖ ≤ C₀ := fun n ↦ by
    have hnn := Int.emod_nonneg n (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos n (by exact_mod_cast hq : (0 : ℤ) < q)
    set r : ℕ := (n % (q : ℤ)).toNat
    have hr_lt : r ∈ Finset.range q := Finset.mem_range.mpr (by omega)
    have hr_eq : (r : ℤ) = n % (q : ℤ) := Int.toNat_of_nonneg hnn
    have hle := Finset.single_le_sum
      (f := fun j : ℕ ↦ ‖up (j : ℤ)‖ + ‖um (j : ℤ)‖)
      (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) hr_lt
    rw [hr_eq] at hle
    exact ⟨by linarith [norm_nonneg (um (n % (q : ℤ)))],
      by linarith [norm_nonneg (up (n % (q : ℤ)))]⟩
  refine ⟨up, um, W, μp, C₀, hW_ne, hμp_pos, hμp_lt1, hC₀_pos, hup_eq, hum_eq, hW_const, ?_, ?_⟩
  · intro n
    rw [hup_floq n, norm_mul, norm_zpow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hrem_bd n).1 (zpow_nonneg hμp_pos.le _)
  · intro n
    rw [hum_floq n, norm_mul, norm_zpow, hμm_inv, inv_zpow, ← zpow_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hrem_bd n).2 (zpow_nonneg hμp_pos.le _)

private lemma floquet_greens_right_inv {E : ℝ} {V : lp (fun _ : ℤ ↦ ℝ) ⊤}
    {up um : ℤ → ℂ} {W : ℂ} (hW_ne : W ≠ 0)
    (hup_eq : ∀ n : ℤ, up (n + 1) + up (n - 1) + (V n : ℂ) * up n = (E : ℂ) * up n)
    (hum_eq : ∀ n : ℤ, um (n + 1) + um (n - 1) + (V n : ℂ) * um n = (E : ℂ) * um n)
    (hW_const : ∀ n : ℤ, up n * um (n - 1) - up (n - 1) * um n = W)
    {G : ℤ → ℤ → ℂ} (hG : G = fun m n ↦ (-W⁻¹) * (if n ≤ m then up m * um n else um m * up n))
    (hrow : ∀ m : ℤ, Summable (fun n : ℤ ↦ ‖G m n‖))
    {R : ℓ²ℤ →L[ℂ] ℓ²ℤ} (hR : ∀ (ψ : ℓ²ℤ) (m : ℤ), R ψ m = ∑' n : ℤ, G m n * ψ n) :
    (algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - JacobiOperator.discreteSchrodinger V) * R = 1 := by
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  set S : ℓ²ℤ →L[ℂ] ℓ²ℤ := algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - JacobiOperator.discreteSchrodinger V
  have hS_apply : ∀ (ψ : ℓ²ℤ) (m : ℤ),
      S ψ m = ((E : ℂ) - (V m : ℂ)) * ψ m - ψ (m + 1) - ψ (m - 1) := fun ψ m ↦ by
    change ((algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E) ψ - JacobiOperator.discreteSchrodinger V ψ) m = _
    simp only [lp.coeFn_sub, Pi.sub_apply, JacobiOperator.discreteSchrodinger_apply]
    change (E : ℂ) * ψ m - (ψ (m + 1) + (V m : ℂ) * ψ m + ψ (m - 1)) = _
    ring
  have hsum_G : ∀ (ψ : ℓ²ℤ) (m : ℤ), Summable (fun n : ℤ ↦ G m n * ψ n) := fun ψ m ↦
    Summable.of_norm <| ((hrow m).mul_right ‖ψ‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm h2ne ψ n) (norm_nonneg _)
  ext ψ m
  change S (R ψ) m = ψ m
  rw [hS_apply, hR ψ m, hR ψ (m + 1), hR ψ (m - 1)]
  have hs1 := (hsum_G ψ m).mul_left ((E : ℂ) - (V m : ℂ))
  have hs2 := hsum_G ψ (m + 1)
  have hs3 := hsum_G ψ (m - 1)
  rw [← tsum_mul_left, ← Summable.tsum_sub hs1 hs2, ← Summable.tsum_sub (hs1.sub hs2) hs3]
  have hcoeff : ∀ n : ℤ,
      ((E : ℂ) - (V m : ℂ)) * (G m n * ψ n) - G (m + 1) n * ψ n - G (m - 1) n * ψ n =
        if n = m then ψ m else 0 := fun n ↦ by
    split_ifs with hnm
    · rw [hnm, hG]
      simp only [le_rfl, ↓reduceIte, show m ≤ m + 1 by omega, show ¬ (m ≤ m - 1) by omega]
      have hcalc : ((E : ℂ) - (V m : ℂ)) * (up m * um m) - up (m + 1) * um m -
          um (m - 1) * up m = -W := by
        linear_combination um m * (-(hup_eq m)) - hW_const m
      calc ((E : ℂ) - (V m : ℂ)) * (-W⁻¹ * (up m * um m) * ψ m) -
            -W⁻¹ * (up (m + 1) * um m) * ψ m - -W⁻¹ * (um (m - 1) * up m) * ψ m
          = -W⁻¹ * (((E : ℂ) - (V m : ℂ)) * (up m * um m) - up (m + 1) * um m -
              um (m - 1) * up m) * ψ m := by ring
        _ = -W⁻¹ * (-W) * ψ m := by rw [hcalc]
        _ = ψ m := by rw [neg_mul_neg, inv_mul_cancel₀ hW_ne, one_mul]
    · rcases lt_or_gt_of_ne hnm with hlt | hgt
      · rw [hG]
        simp only [show n ≤ m by omega, show n ≤ m + 1 by omega, show n ≤ m - 1 by omega,
          ↓reduceIte]
        linear_combination (-W⁻¹ * um n * ψ n) * (-(hup_eq m))
      · have h2 : G (m + 1) n = (-W⁻¹) * (um (m + 1) * up n) := by
          rw [hG]; dsimp only
          split_ifs with hle
          · rw [show n = m + 1 by omega]; ring
          · rfl
        rw [h2, hG]
        simp only [show ¬ (n ≤ m) by omega, show ¬ (n ≤ m - 1) by omega, ↓reduceIte]
        linear_combination (-W⁻¹ * up n * ψ n) * (-(hum_eq m))
  simp_rw [hcoeff]
  exact tsum_ite_eq m (fun _ ↦ ψ m)

private lemma floquet_greens_left_inv {E : ℝ} {V : lp (fun _ : ℤ ↦ ℝ) ⊤}
    {up um : ℤ → ℂ} {W : ℂ} (hW_ne : W ≠ 0)
    (hup_eq : ∀ n : ℤ, up (n + 1) + up (n - 1) + (V n : ℂ) * up n = (E : ℂ) * up n)
    (hum_eq : ∀ n : ℤ, um (n + 1) + um (n - 1) + (V n : ℂ) * um n = (E : ℂ) * um n)
    (hW_const : ∀ n : ℤ, up n * um (n - 1) - up (n - 1) * um n = W)
    {G : ℤ → ℤ → ℂ} (hG : G = fun m n ↦ (-W⁻¹) * (if n ≤ m then up m * um n else um m * up n))
    (hrow : ∀ m : ℤ, Summable (fun n : ℤ ↦ ‖G m n‖))
    {R : ℓ²ℤ →L[ℂ] ℓ²ℤ} (hR : ∀ (ψ : ℓ²ℤ) (m : ℤ), R ψ m = ∑' n : ℤ, G m n * ψ n) :
    R * (algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - JacobiOperator.discreteSchrodinger V) = 1 := by
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  set S : ℓ²ℤ →L[ℂ] ℓ²ℤ := algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - JacobiOperator.discreteSchrodinger V
  have hS_apply : ∀ (ψ : ℓ²ℤ) (n : ℤ),
      S ψ n = ((E : ℂ) - (V n : ℂ)) * ψ n - ψ (n + 1) - ψ (n - 1) := fun ψ n ↦ by
    change ((algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E) ψ - JacobiOperator.discreteSchrodinger V ψ) n = _
    simp only [lp.coeFn_sub, Pi.sub_apply, JacobiOperator.discreteSchrodinger_apply]
    change (E : ℂ) * ψ n - (ψ (n + 1) + (V n : ℂ) * ψ n + ψ (n - 1)) = _
    ring
  ext ψ m
  change R (S ψ) m = ψ m
  rw [hR (S ψ) m]
  simp_rw [hS_apply]
  have hV_le : ∀ n : ℤ, ‖(E : ℂ) - (V n : ℂ)‖ ≤ ‖(E : ℂ)‖ + ‖V‖ := fun n ↦
    (norm_sub_le _ _).trans (by
      have hVn := lp.norm_apply_le_norm ENNReal.top_ne_zero V n
      simpa using add_le_add_left hVn ‖(E : ℂ)‖)
  have hs1 : Summable (fun n : ℤ ↦ G m n * (((E : ℂ) - (V n : ℂ)) * ψ n)) :=
    Summable.of_norm <| ((hrow m).mul_right ((‖(E : ℂ)‖ + ‖V‖) * ‖ψ‖)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hV_le n) (lp.norm_apply_le_norm h2ne ψ n)
            (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
  have hs2 : Summable (fun n : ℤ ↦ G m n * ψ (n + 1)) :=
    Summable.of_norm <| ((hrow m).mul_right ‖ψ‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm h2ne ψ (n + 1)) (norm_nonneg _)
  have hs3 : Summable (fun n : ℤ ↦ G m n * ψ (n - 1)) :=
    Summable.of_norm <| ((hrow m).mul_right ‖ψ‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm h2ne ψ (n - 1)) (norm_nonneg _)
  have hsplit : (∑' n : ℤ, G m n * (((E : ℂ) - (V n : ℂ)) * ψ n - ψ (n + 1) - ψ (n - 1))) =
      (∑' n : ℤ, G m n * (((E : ℂ) - (V n : ℂ)) * ψ n)) -
        (∑' n : ℤ, G m n * ψ (n + 1)) - ∑' n : ℤ, G m n * ψ (n - 1) := by
    simp_rw [mul_sub]
    rw [Summable.tsum_sub (hs1.sub hs2) hs3, Summable.tsum_sub hs1 hs2]
  rw [hsplit]
  have hshift2 : (∑' n : ℤ, G m n * ψ (n + 1)) = ∑' n : ℤ, G m (n - 1) * ψ n := by
    have h := (Equiv.subRight (1 : ℤ)).tsum_eq (fun n ↦ G m n * ψ (n + 1))
    simpa [sub_add_cancel] using h.symm
  have hshift3 : (∑' n : ℤ, G m n * ψ (n - 1)) = ∑' n : ℤ, G m (n + 1) * ψ n := by
    have h := (Equiv.addRight (1 : ℤ)).tsum_eq (fun n ↦ G m n * ψ (n - 1))
    simpa [add_sub_cancel_right] using h.symm
  have hs2' : Summable (fun n : ℤ ↦ G m (n - 1) * ψ n) := by
    convert (Equiv.subRight (1 : ℤ)).summable_iff.mpr hs2 using 1
    ext n; simp
  have hs3' : Summable (fun n : ℤ ↦ G m (n + 1) * ψ n) := by
    convert (Equiv.addRight (1 : ℤ)).summable_iff.mpr hs3 using 1
    ext n; simp
  rw [hshift2, hshift3, ← Summable.tsum_sub hs1 hs2', ← Summable.tsum_sub (hs1.sub hs2') hs3']
  have hcoeff : ∀ n : ℤ,
      G m n * (((E : ℂ) - (V n : ℂ)) * ψ n) - G m (n - 1) * ψ n - G m (n + 1) * ψ n =
        if n = m then ψ m else 0 := fun n ↦ by
    split_ifs with hnm
    · rw [hnm, hG]
      simp only [le_rfl, ↓reduceIte, show m - 1 ≤ m by omega, show ¬ (m + 1 ≤ m) by omega]
      have hcalc : ((E : ℂ) - (V m : ℂ)) * (up m * um m) - up m * um (m - 1) -
          um m * up (m + 1) = -W := by
        linear_combination um m * (-(hup_eq m)) - hW_const m
      calc -W⁻¹ * (up m * um m) * (((E : ℂ) - (V m : ℂ)) * ψ m) -
            -W⁻¹ * (up m * um (m - 1)) * ψ m - -W⁻¹ * (um m * up (m + 1)) * ψ m
          = -W⁻¹ * (((E : ℂ) - (V m : ℂ)) * (up m * um m) - up m * um (m - 1) -
              um m * up (m + 1)) * ψ m := by ring
        _ = -W⁻¹ * (-W) * ψ m := by rw [hcalc]
        _ = ψ m := by rw [neg_mul_neg, inv_mul_cancel₀ hW_ne, one_mul]
    · rcases lt_or_gt_of_ne hnm with hlt | hgt
      · rw [hG]
        simp only [show n ≤ m by omega, show n - 1 ≤ m by omega, show n + 1 ≤ m by omega,
          ↓reduceIte]
        linear_combination (-W⁻¹ * up m * ψ n) * (-(hum_eq n))
      · have h2 : G m (n - 1) = (-W⁻¹) * (um m * up (n - 1)) := by
          rw [hG]; dsimp only
          split_ifs with hle
          · rw [show n - 1 = m by omega]; ring
          · rfl
        rw [h2, hG]
        simp only [show ¬ (n ≤ m) by omega, show ¬ (n + 1 ≤ m) by omega, ↓reduceIte]
        linear_combination (-W⁻¹ * um m * ψ n) * (-(hup_eq n))
  simp_rw [hcoeff]
  exact tsum_ite_eq m (fun _ ↦ ψ m)

/-- **Periodic Floquet Trace Bound**: if $E \in \mathrm{spec}_{\mathbb{R}}(H_{\lambda, p/q, x_0})$
for $q \ge 1$, then $|\mathrm{tr}\, M_q(x_0)| \le 2$. -/
theorem abs_trace_le_two_of_mem_periodic_spectrum {p : ℤ} {q : ℕ} (hq : 0 < q)
    (lam E x₀ : ℝ) (hE : E ∈ spectrum ℝ (almostMathieuOperator lam ((p : ℝ) / q) x₀)) :
    ‖(TransferCocycle.complexIterate ((p : ℝ) / q)
      (almostMathieuCocycle lam (E : ℂ)) q (x₀ : ℂ) : Mat2ℂ).trace‖ ≤ 2 := by
  by_contra! hgt2
  obtain ⟨up, um, W, μp, C₀, hW_ne, hμp_pos, hμp_lt1, hC₀_pos, hup_eq, hum_eq, hW_const,
    hup_bd, hum_bd⟩ := exists_floquet_solutions hq lam E x₀ hgt2
  let G : ℤ → ℤ → ℂ := fun m n ↦
    (-W⁻¹) * (if n ≤ m then up m * um n else um m * up n)
  have hG_bd : ∀ m n : ℤ,
      ‖G m n‖ ≤ ‖W‖⁻¹ * C₀ ^ 2 * ‖μp‖ ^ (m / (q : ℤ) - n / (q : ℤ)).natAbs := by
    intro m n
    dsimp only [G]
    rw [norm_mul, norm_neg, norm_inv]
    split_ifs with hle
    · have hdiv_le : n / (q : ℤ) ≤ m / (q : ℤ) := Int.ediv_le_ediv (by exact_mod_cast hq) hle
      have hmul : ‖up m * um n‖ ≤ C₀ ^ 2 * ‖μp‖ ^ (m / (q : ℤ) - n / (q : ℤ)).natAbs := by
        rw [norm_mul]
        calc ‖up m‖ * ‖um n‖
            ≤ (C₀ * ‖μp‖ ^ (m / (q : ℤ))) * (C₀ * ‖μp‖ ^ (-(n / (q : ℤ)))) :=
              mul_le_mul (hup_bd m) (hum_bd n) (norm_nonneg _)
                (mul_nonneg hC₀_pos.le (zpow_nonneg hμp_pos.le _))
          _ = C₀ ^ 2 * (‖μp‖ ^ (m / (q : ℤ)) * ‖μp‖ ^ (-(n / (q : ℤ)))) := by ring
          _ = C₀ ^ 2 * ‖μp‖ ^ (m / (q : ℤ) - n / (q : ℤ)).natAbs := by
              rw [← zpow_add₀ hμp_pos.ne',
                show m / (q : ℤ) + -(n / (q : ℤ)) = ((m / (q : ℤ) - n / (q : ℤ)).natAbs : ℤ)
                  by omega, zpow_natCast]
      calc ‖W‖⁻¹ * ‖up m * um n‖
          ≤ ‖W‖⁻¹ * (C₀ ^ 2 * ‖μp‖ ^ (m / (q : ℤ) - n / (q : ℤ)).natAbs) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (norm_nonneg _))
        _ = ‖W‖⁻¹ * C₀ ^ 2 * ‖μp‖ ^ (m / (q : ℤ) - n / (q : ℤ)).natAbs := by ring
    · have hlt : m < n := not_le.mp hle
      have hdiv_le : m / (q : ℤ) ≤ n / (q : ℤ) := Int.ediv_le_ediv (by exact_mod_cast hq) hlt.le
      have hmul : ‖um m * up n‖ ≤ C₀ ^ 2 * ‖μp‖ ^ (m / (q : ℤ) - n / (q : ℤ)).natAbs := by
        rw [norm_mul]
        calc ‖um m‖ * ‖up n‖
            ≤ (C₀ * ‖μp‖ ^ (-(m / (q : ℤ)))) * (C₀ * ‖μp‖ ^ (n / (q : ℤ))) :=
              mul_le_mul (hum_bd m) (hup_bd n) (norm_nonneg _)
                (mul_nonneg hC₀_pos.le (zpow_nonneg hμp_pos.le _))
          _ = C₀ ^ 2 * (‖μp‖ ^ (-(m / (q : ℤ))) * ‖μp‖ ^ (n / (q : ℤ))) := by ring
          _ = C₀ ^ 2 * ‖μp‖ ^ (m / (q : ℤ) - n / (q : ℤ)).natAbs := by
              rw [← zpow_add₀ hμp_pos.ne',
                show -(m / (q : ℤ)) + n / (q : ℤ) = ((m / (q : ℤ) - n / (q : ℤ)).natAbs : ℤ)
                  by omega, zpow_natCast]
      calc ‖W‖⁻¹ * ‖um m * up n‖
          ≤ ‖W‖⁻¹ * (C₀ ^ 2 * ‖μp‖ ^ (m / (q : ℤ) - n / (q : ℤ)).natAbs) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (norm_nonneg _))
        _ = ‖W‖⁻¹ * C₀ ^ 2 * ‖μp‖ ^ (m / (q : ℤ) - n / (q : ℤ)).natAbs := by ring
  set MG : ℝ := ‖W‖⁻¹ * C₀ ^ 2 * ((q : ℝ) * (2 / (1 - ‖μp‖)))
  have hMG0 : 0 ≤ MG := by
    have h1 : 0 < 1 - ‖μp‖ := sub_pos.mpr hμp_lt1
    positivity
  have hrow : ∀ m : ℤ, Summable (fun n : ℤ ↦ ‖G m n‖) ∧ ∑' n : ℤ, ‖G m n‖ ≤ MG := fun m ↦ by
    obtain ⟨hs, hle⟩ := summable_rho_zpow_div_sub hq hμp_pos.le hμp_lt1 (m / (q : ℤ))
    have hsym : ∀ n : ℤ, (m / (q : ℤ) - n / (q : ℤ)).natAbs =
        (n / (q : ℤ) - m / (q : ℤ)).natAbs := fun n ↦ by
      rw [← Int.natAbs_neg, neg_sub]
    have hsum : Summable (fun n : ℤ ↦ ‖G m n‖) :=
      (hs.mul_left (‖W‖⁻¹ * C₀ ^ 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by rw [← hsym n]; exact hG_bd m n)
    refine ⟨hsum, ?_⟩
    calc ∑' n : ℤ, ‖G m n‖
        ≤ ∑' n : ℤ, ‖W‖⁻¹ * C₀ ^ 2 * ‖μp‖ ^ (n / (q : ℤ) - m / (q : ℤ)).natAbs :=
          hsum.tsum_le_tsum (fun n ↦ by rw [← hsym n]; exact hG_bd m n)
            (hs.mul_left (‖W‖⁻¹ * C₀ ^ 2))
      _ = ‖W‖⁻¹ * C₀ ^ 2 * ∑' n : ℤ, ‖μp‖ ^ (n / (q : ℤ) - m / (q : ℤ)).natAbs := tsum_mul_left
      _ ≤ MG := mul_le_mul_of_nonneg_left hle (by positivity)
  have hcol : ∀ n : ℤ, Summable (fun m : ℤ ↦ ‖G m n‖) ∧ ∑' m : ℤ, ‖G m n‖ ≤ MG := fun n ↦ by
    obtain ⟨hs, hle⟩ := summable_rho_zpow_div_sub hq hμp_pos.le hμp_lt1 (n / (q : ℤ))
    have hsum : Summable (fun m : ℤ ↦ ‖G m n‖) :=
      (hs.mul_left (‖W‖⁻¹ * C₀ ^ 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ hG_bd m n)
    refine ⟨hsum, ?_⟩
    calc ∑' m : ℤ, ‖G m n‖
        ≤ ∑' m : ℤ, ‖W‖⁻¹ * C₀ ^ 2 * ‖μp‖ ^ (m / (q : ℤ) - n / (q : ℤ)).natAbs :=
          hsum.tsum_le_tsum (fun m ↦ hG_bd m n) (hs.mul_left (‖W‖⁻¹ * C₀ ^ 2))
      _ = ‖W‖⁻¹ * C₀ ^ 2 * ∑' m : ℤ, ‖μp‖ ^ (m / (q : ℤ) - n / (q : ℤ)).natAbs := tsum_mul_left
      _ ≤ MG := mul_le_mul_of_nonneg_left hle (by positivity)
  obtain ⟨R, hR⟩ := schur_test_bounded hMG0 hrow hcol
  have hSR := floquet_greens_right_inv hW_ne hup_eq hum_eq hW_const rfl (fun m ↦ (hrow m).1) hR
  have hRS := floquet_greens_left_inv hW_ne hup_eq hum_eq hW_const rfl (fun m ↦ (hrow m).1) hR
  rw [almostMathieuOperator_def, qpSchrodingerOp_def] at hE
  exact hE (isUnit_iff_exists.mpr ⟨R, hSR, hRS⟩)

/-! ### 3. Periodic Lyapunov Upper and Cayley–Hamilton Lower Bounds -/

/-- **Periodic Almost Mathieu Lyapunov Upper Bound**: if $\gcd(|p|, q) = 1$, $q \ge 1$,
$\lambda > 0$, and $E' \in \mathrm{spec}_{\mathbb{R}}(H_{\lambda, p/q, x_0})$, then
$L(p/q, A_{\lambda, E', \varepsilon}) \le \max\{\log \lambda + 2\pi|\varepsilon|, 0\} +
(\log 7)/q$. -/
theorem complexifiedLyapunov_periodic_le {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p.natAbs q) {lam : ℝ} (hlam : 0 < lam)
    {E' x₀ : ℝ} (hE' : E' ∈ spectrum ℝ (almostMathieuOperator lam ((p : ℝ) / q) x₀)) (ε : ℝ) :
    TransferCocycle.complexifiedLyapunov ((p : ℝ) / q) (almostMathieuCocycle lam (E' : ℂ)) ε ≤
      max (Real.log lam + 2 * Real.pi * |ε|) 0 + Real.log 7 / q := by
  set α : ℝ := (p : ℝ) / (q : ℝ)
  obtain ⟨Δ, hΔ⟩ := trace_almostMathieu_periodic hq hcop lam E'
  have htr0 := abs_trace_le_two_of_mem_periodic_spectrum hq lam E' x₀ hE'
  have hΔ_bd : |Δ| ≤ 2 + 2 * lam ^ q := by
    have h0 := hΔ (x₀ : ℂ)
    have hcos_le : ‖Complex.cos (2 * Real.pi * (q : ℂ) * (x₀ : ℂ))‖ ≤ 1 := by
      rw [show 2 * (Real.pi : ℂ) * (q : ℂ) * (x₀ : ℂ) = ((2 * Real.pi * q * x₀ : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    have htri : |Δ| ≤ ‖(Δ : ℂ) - 2 * (lam : ℂ) ^ q *
          Complex.cos (2 * Real.pi * (q : ℂ) * (x₀ : ℂ))‖ +
        ‖2 * (lam : ℂ) ^ q * Complex.cos (2 * Real.pi * (q : ℂ) * (x₀ : ℂ))‖ := by
      have := norm_add_le ((Δ : ℂ) - 2 * (lam : ℂ) ^ q *
        Complex.cos (2 * Real.pi * (q : ℂ) * (x₀ : ℂ)))
        (2 * (lam : ℂ) ^ q * Complex.cos (2 * Real.pi * (q : ℂ) * (x₀ : ℂ)))
      simpa [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] using this
    rw [← h0] at htri
    have hterm : ‖2 * (lam : ℂ) ^ q * Complex.cos (2 * Real.pi * (q : ℂ) * (x₀ : ℂ))‖ ≤
        2 * lam ^ q := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hlam.le]
      nlinarith [pow_nonneg hlam.le q]
    linarith
  set R : ℝ := max (lam * Real.exp (2 * Real.pi * |ε|)) 1
  have hR_ge1 : 1 ≤ R := le_max_right _ _
  have hR_ge_lam : lam ≤ R := by
    have hexp1 : 1 ≤ Real.exp (2 * Real.pi * |ε|) := Real.one_le_exp (by positivity)
    exact (le_mul_of_one_le_right hlam.le hexp1).trans (le_max_left _ _)
  have hR_ge_exp : lam * Real.exp (2 * Real.pi * |ε|) ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hlogR : Real.log R = max (Real.log lam + 2 * Real.pi * |ε|) 0 := by
    have h1 : Real.log (lam * Real.exp (2 * Real.pi * |ε|)) =
        Real.log lam + 2 * Real.pi * |ε| := by
      rw [Real.log_mul hlam.ne' (Real.exp_ne_zero _), Real.log_exp]
    rcases le_total (lam * Real.exp (2 * Real.pi * |ε|)) 1 with hle | hge
    · simp only [R, max_eq_right hle, Real.log_one]
      have hlog_le : Real.log lam + 2 * Real.pi * |ε| ≤ 0 := by
        rw [← h1, ← Real.log_one]
        exact Real.log_le_log (by positivity) hle
      exact (max_eq_right hlog_le).symm
    · simp only [R, max_eq_left hge, h1]
      have hlog_ge : 0 ≤ Real.log lam + 2 * Real.pi * |ε| := by
        rw [← h1, ← Real.log_one]
        exact Real.log_le_log zero_lt_one hge
      exact (max_eq_left hlog_ge).symm
  set Aε : ℝ → SL2ℂ := TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E' : ℂ)) ε
  have hv := isAnalyticPotential_almostMathieuPotentialFun (by positivity : (0 : ℝ) < |ε| + 1) lam
  have hA := isAnalyticCocycle_qpSchrodingerCocycle hv (E' : ℂ)
  have hε_mem : ε ∈ Ioo (-(|ε| + 1)) (|ε| + 1) := abs_lt.mp (by linarith)
  have hAε_eq : Aε = TransferCocycle.complexifiedSlice
      (qpSchrodingerCocycle (E' : ℂ) (almostMathieuPotentialFun lam)) ε := by
    simp [Aε, almostMathieuCocycle_def]
  have hAε_cont : Continuous Aε := hAε_eq ▸ hA.continuous_complexifiedSlice hε_mem
  have hAε_per : Function.Periodic Aε 1 := hAε_eq ▸ hA.periodic_complexifiedSlice hε_mem
  have hrho_bd : ∀ x : ℝ,
      TransferCocycle.sl2SpectralRadius (TransferCocycle.qpIterate α Aε (q : ℤ) x) ≤
        7 * R ^ q := fun x ↦ by
    have hiter := TransferCocycle.qpIterate_complexifiedSlice_natCast α
      (almostMathieuCocycle lam (E' : ℂ)) ε q x
    rw [show TransferCocycle.qpIterate α Aε (q : ℤ) x =
      TransferCocycle.complexIterate α (almostMathieuCocycle lam (E' : ℂ)) q
        ((x : ℂ) + (ε : ℂ) * Complex.I) from hiter]
    refine (sl2SpectralRadius_le_norm_trace_add_one _).trans ?_
    rw [hΔ ((x : ℂ) + (ε : ℂ) * Complex.I)]
    have hcos_bd : ‖Complex.cos (2 * Real.pi * (q : ℂ) * ((x : ℂ) + (ε : ℂ) * Complex.I))‖ ≤
        Real.exp (2 * Real.pi * |ε|) ^ q := by
      have harg : 2 * (Real.pi : ℂ) * (q : ℂ) * ((x : ℂ) + (ε : ℂ) * Complex.I) =
          2 * Real.pi * ((q : ℂ) * ((x : ℂ) + (ε : ℂ) * Complex.I)) := by ring
      rw [harg]
      refine (norm_cos_two_pi_le _).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      congr 1
      have him : ((q : ℂ) * ((x : ℂ) + (ε : ℂ) * Complex.I)).im = (q : ℝ) * ε := by simp
      rw [him, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]; ring
    have htr_le : ‖(Δ : ℂ) - 2 * (lam : ℂ) ^ q *
          Complex.cos (2 * Real.pi * (q : ℂ) * ((x : ℂ) + (ε : ℂ) * Complex.I))‖ ≤
        |Δ| + 2 * (lam * Real.exp (2 * Real.pi * |ε|)) ^ q := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hlam.le, mul_pow, ← mul_assoc]
      have hmul_bd := mul_le_mul_of_nonneg_left hcos_bd
        (mul_nonneg zero_le_two (pow_nonneg hlam.le q))
      linarith
    have h1q : 1 ≤ R ^ q := one_le_pow₀ hR_ge1
    have hlamq : lam ^ q ≤ R ^ q := pow_le_pow_left₀ hlam.le hR_ge_lam q
    have hexpq : (lam * Real.exp (2 * Real.pi * |ε|)) ^ q ≤ R ^ q :=
      pow_le_pow_left₀ (by positivity) hR_ge_exp q
    linarith
  have hnorm_Mq_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      ‖(TransferCocycle.qpIterate α Aε (q : ℤ) x : Mat2ℂ)‖ ≤ C := by
    have hcont : Continuous (fun x : ℝ ↦
        ‖(TransferCocycle.qpIterate α Aε (q : ℤ) x : Mat2ℂ)‖) := by
      have hlog := TransferCocycle.continuous_log_norm_qpIterate α hAε_cont q
      have heq : (fun x : ℝ ↦ ‖(TransferCocycle.qpIterate α Aε (q : ℤ) x : Mat2ℂ)‖) =
          fun x : ℝ ↦ Real.exp (Real.log ‖(TransferCocycle.qpIterate α Aε (q : ℤ) x : Mat2ℂ)‖) :=
        funext fun x ↦ (Real.exp_log (lt_of_lt_of_le zero_lt_one
          (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))).symm
      rw [heq]; exact Real.continuous_exp.comp hlog
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have h1 := hC x hx
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
  obtain ⟨C, hC0, hC⟩ := hnorm_Mq_bd
  have htend := TransferCocycle.tendsto_qpLyapunov α hAε_cont hAε_per
  have hsub : Tendsto (fun m : ℕ ↦
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α Aε ((m * q : ℕ) : ℤ) x : Mat2ℂ)‖) /
        ((m * q : ℕ) : ℝ)) atTop
      (𝓝 (TransferCocycle.qpLyapunov α Aε)) :=
    htend.comp (tendsto_id.atTop_mul_const' hq)
  have hupper_tend : Tendsto (fun m : ℕ ↦ Real.log (2 + (m : ℝ) * C) / ((m : ℝ) * q) +
      (Real.log 7 / q + Real.log R)) atTop (𝓝 (0 + (Real.log 7 / q + Real.log R))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have hlim0 : Tendsto (fun m : ℕ ↦ Real.log (2 + (m : ℝ) * C) / (m : ℝ)) atTop (𝓝 0) := by
      have hsub_eq : ∀ᶠ m : ℕ in atTop,
          0 ≤ Real.log (2 + (m : ℝ) * C) / (m : ℝ) ∧
          Real.log (2 + (m : ℝ) * C) / (m : ℝ) ≤
            (Real.log (2 + C) + Real.log (m : ℝ)) / (m : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        refine ⟨div_nonneg (Real.log_nonneg (by nlinarith)) hm_pos.le, ?_⟩
        refine div_le_div_of_nonneg_right ?_ hm_pos.le
        rw [← Real.log_mul (by linarith) hm_pos.ne']
        exact Real.log_le_log (by nlinarith) (by nlinarith)
      have htop : Tendsto (fun m : ℕ ↦ (Real.log (2 + C) + Real.log (m : ℝ)) / (m : ℝ))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ Real.log (2 + C) / (m : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
          have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
            simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          exact hreal.comp tendsto_natCast_atTop_atTop
        have hadd := h1.add h2
        simpa [add_div] using hadd
      exact squeeze_zero' (hsub_eq.mono fun _ h ↦ h.1) (hsub_eq.mono fun _ h ↦ h.2) htop
    have hdivq := hlim0.div_const (q : ℝ)
    simpa [div_div] using hdivq
  have hle_ev : ∀ᶠ m : ℕ in atTop,
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α Aε ((m * q : ℕ) : ℤ) x : Mat2ℂ)‖) /
        ((m * q : ℕ) : ℝ) ≤
        Real.log (2 + (m : ℝ) * C) / ((m : ℝ) * q) + (Real.log 7 / q + Real.log R) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hmq_pos : (0 : ℝ) < (m : ℝ) * q := mul_pos hm_pos hq_pos
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
        Real.log ‖(TransferCocycle.qpIterate α Aε ((m * q : ℕ) : ℤ) x : Mat2ℂ)‖ ≤
          Real.log (2 + (m : ℝ) * C) + (m : ℝ) * (Real.log 7 + (q : ℝ) * Real.log R) := by
      intro x hx
      have hpow_eq : TransferCocycle.qpIterate α Aε ((m * q : ℕ) : ℤ) x =
          TransferCocycle.qpIterate α Aε (q : ℤ) x ^ m := by
        have h := qpIterate_periodic_add_mul (p := p) hq hAε_per 0 (m : ℤ) x
        simpa [α, zero_add, zpow_natCast] using h
      rw [hpow_eq]
      have hschur := l2_opNorm_pow_le_of_sl2SpectralRadius
        (TransferCocycle.qpIterate α Aε (q : ℤ) x) m
      have hρ0 : 0 ≤ TransferCocycle.sl2SpectralRadius
          (TransferCocycle.qpIterate α Aε (q : ℤ) x) :=
        zero_le_one.trans (TransferCocycle.one_le_sl2SpectralRadius _)
      have hbound : ‖((TransferCocycle.qpIterate α Aε (q : ℤ) x ^ m : SL2ℂ) : Mat2ℂ)‖ ≤
          (2 + (m : ℝ) * C) * (7 * R ^ q) ^ m := by
        refine hschur.trans (mul_le_mul ?_ (pow_le_pow_left₀ hρ0 (hrho_bd x) m)
          (pow_nonneg hρ0 m) (by positivity))
        have := hC x hx
        nlinarith
      have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one
        (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)) hbound
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
      exact hlog
    have hint_le : (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α Aε ((m * q : ℕ) : ℤ) x : Mat2ℂ)‖) ≤
        Real.log (2 + (m : ℝ) * C) + (m : ℝ) * (Real.log 7 + (q : ℝ) * Real.log R) := by
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        ((TransferCocycle.continuous_log_norm_qpIterate α hAε_cont (m * q)).intervalIntegrable
          (μ := volume) 0 1)
        intervalIntegrable_const hpt
      simpa using hmono
    have hcast_mq : ((m * q : ℕ) : ℝ) = (m : ℝ) * q := Nat.cast_mul m q
    rw [hcast_mq]
    calc (∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate α Aε ((m * q : ℕ) : ℤ) x : Mat2ℂ)‖) /
            ((m : ℝ) * q)
        ≤ (Real.log (2 + (m : ℝ) * C) + (m : ℝ) * (Real.log 7 + (q : ℝ) * Real.log R)) /
            ((m : ℝ) * q) := div_le_div_of_nonneg_right hint_le hmq_pos.le
      _ = Real.log (2 + (m : ℝ) * C) / ((m : ℝ) * q) + (Real.log 7 / q + Real.log R) := by
            field_simp [hm_pos.ne', hq_pos.ne']
  have hfin := le_of_tendsto_of_tendsto hsub hupper_tend hle_ev
  rw [zero_add, hlogR] at hfin
  change TransferCocycle.qpLyapunov α Aε ≤ _
  linarith

/-- **Periodic Cayley–Hamilton Lyapunov Lower Bound**: for ANY continuous $1$-periodic
cocycle $A : \mathbb{R} \to \mathrm{SL}(2, \mathbb{C})$, any rational $\alpha = p / q$ ($q \ge 1$),
and any integer multiplier $s \ge 1$,
$$2 L_{2sq}(p/q, A) - L_{sq}(p/q, A) - \frac{\log 4}{sq} \le L(p/q, A).$$ -/
theorem qpLyapunov_periodic_ge_cayley {p : ℤ} {q : ℕ} (hq : 0 < q)
    {A : ℝ → SL2ℂ} (hA : Continuous A) (hper : Function.Periodic A 1) {s : ℕ} (hs : 1 ≤ s) :
    2 * ((∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate ((p : ℝ) / q) A ((2 * (s * q) : ℕ) : ℤ) x :
            Mat2ℂ)‖) / ((2 * (s * q) : ℕ) : ℝ)) -
      ((∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate ((p : ℝ) / q) A ((s * q : ℕ) : ℤ) x :
            Mat2ℂ)‖) / ((s * q : ℕ) : ℝ)) -
      Real.log 4 / ((s * q : ℕ) : ℝ) ≤
      TransferCocycle.qpLyapunov ((p : ℝ) / q) A := by
  set α : ℝ := (p : ℝ) / (q : ℝ)
  set N : ℕ := s * q
  have hN_pos : 0 < N := Nat.mul_pos hs hq
  have hN_rpos : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have htend := TransferCocycle.tendsto_qpLyapunov α hA hper
  have hsub : Tendsto (fun m : ℕ ↦
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α A ((m * N : ℕ) : ℤ) x : Mat2ℂ)‖) /
        ((m * N : ℕ) : ℝ)) atTop (𝓝 (TransferCocycle.qpLyapunov α A)) :=
    htend.comp (tendsto_id.atTop_mul_const' hN_pos)
  refine ge_of_tendsto hsub ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hiter_pow : ∀ (k : ℕ) (x : ℝ),
      TransferCocycle.qpIterate α A ((k * N : ℕ) : ℤ) x =
        TransferCocycle.qpIterate α A (N : ℤ) x ^ k := by
    intro k x
    have h1 := qpIterate_periodic_add_mul (p := p) hq hper 0 ((k * s : ℕ) : ℤ) x
    have h2 := qpIterate_periodic_add_mul (p := p) hq hper 0 (s : ℤ) x
    simp only [zero_add, zpow_natCast, TransferCocycle.qpIterate_zero, one_mul] at h1 h2
    have hmul : (((k * s : ℕ) : ℤ) * (q : ℤ)) = ((k * N : ℕ) : ℤ) := by
      simp only [N]; push_cast; ring
    have hmul2 : ((s : ℤ) * (q : ℤ)) = (N : ℤ) := by simp only [N]; push_cast; rfl
    rw [hmul] at h1; rw [hmul2] at h2
    change TransferCocycle.qpIterate ((p : ℝ) / q) A ((k * N : ℕ) : ℤ) x =
      TransferCocycle.qpIterate ((p : ℝ) / q) A (N : ℤ) x ^ k
    rw [h1, h2, ← pow_mul, mul_comm]
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
      (m : ℝ) * (Real.log ‖(TransferCocycle.qpIterate α A ((2 * N : ℕ) : ℤ) x : Mat2ℂ)‖ -
        Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) x : Mat2ℂ)‖ - Real.log 4) ≤
      Real.log ‖(TransferCocycle.qpIterate α A ((m * N : ℕ) : ℤ) x : Mat2ℂ)‖ := by
    intro x _
    set B : SL2ℂ := TransferCocycle.qpIterate α A (N : ℤ) x
    have hB2 : TransferCocycle.qpIterate α A ((2 * N : ℕ) : ℤ) x = B ^ 2 := hiter_pow 2 x
    have hBm : TransferCocycle.qpIterate α A ((m * N : ℕ) : ℤ) x = B ^ m := hiter_pow m x
    rw [hB2, hBm]
    have hch := log_sl2SpectralRadius_ge_log_norm_sq_sub B
    have hpow := sl2SpectralRadius_pow_le_l2_opNorm B m
    have hρ_pos : 0 < TransferCocycle.sl2SpectralRadius B :=
      lt_of_lt_of_le zero_lt_one (TransferCocycle.one_le_sl2SpectralRadius B)
    have hlog_pow : (m : ℝ) * Real.log (TransferCocycle.sl2SpectralRadius B) ≤
        Real.log ‖((B ^ m : SL2ℂ) : Mat2ℂ)‖ := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hρ_pos m) hpow
    nlinarith
  have hint2 :=
    (TransferCocycle.continuous_log_norm_qpIterate α hA (2 * N)).intervalIntegrable
      (μ := volume) 0 1
  have hint1 :=
    (TransferCocycle.continuous_log_norm_qpIterate α hA N).intervalIntegrable (μ := volume) 0 1
  have hintm :=
    (TransferCocycle.continuous_log_norm_qpIterate α hA (m * N)).intervalIntegrable
      (μ := volume) 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (((hint2.sub hint1).sub intervalIntegrable_const).const_mul (m : ℝ)) hintm hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hint2.sub hint1)
    intervalIntegrable_const, intervalIntegral.integral_sub hint2 hint1,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  have hdiv := div_le_div_of_nonneg_right hmono (mul_pos hm_pos hN_rpos).le
  rw [show ((m * N : ℕ) : ℝ) = (m : ℝ) * (N : ℝ) by push_cast; rfl,
    show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; rfl]
  have hsim : (m : ℝ) * ((∫ x in (0 : ℝ)..1,
      Real.log ‖(TransferCocycle.qpIterate α A ((2 * N : ℕ) : ℤ) x : Mat2ℂ)‖) -
      (∫ x in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) x : Mat2ℂ)‖) -
      Real.log 4) / ((m : ℝ) * (N : ℝ)) =
    2 * ((∫ x in (0 : ℝ)..1,
      Real.log ‖(TransferCocycle.qpIterate α A ((2 * N : ℕ) : ℤ) x : Mat2ℂ)‖) / (2 * (N : ℝ))) -
      (∫ x in (0 : ℝ)..1, Real.log ‖(TransferCocycle.qpIterate α A (N : ℤ) x : Mat2ℂ)‖) / (N : ℝ) -
      Real.log 4 / (N : ℝ) := by
    field_simp [hm_pos.ne', hN_rpos.ne']
  linarith [hdiv, hsim]

end Dynamics
