module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incoherent Hermitian Eisenstein Central Derivatives and Local Representation Densities

Closed-form central derivatives at $s = 0$ for incoherent Hermitian Eisenstein series associated
to an imaginary quadratic field $K = \mathbb{Q}(\sqrt{D_K})$, following J. H. Bruinier, B. Howard,
S. S. Kudla, M. Rapoport, and T. Yang (*Astérisque* **421**, Soc. Math. France, 2020, Ch. 3,
Theorem 3.5.1 and Proposition 4.3.1) and S. S. Kudla (*Ann. of Math.* (2) **146**, 1997, 545–646,
Theorem 1.1 and Sections 5–7):

* **Local $p$-adic Hermitian representation density polynomials and $s = 0$ chain rule**:
  representing local $p$-adic representation densities as genuine polynomials in the Dirichlet
  variable $X_p(s) = p^{-s} = \exp(-s \log p)$, proving the chain-rule derivative
  $\left.\frac{d}{ds}\right|_{s=0} P(\exp(-s \log p)) = -P'(1) \log p$, and establishing the
  explicit rank-$2$ inert-prime local density quotient
  $-\alpha'_{p_0}(m) / \alpha_{p_0}(m) = (v_{p_0}(m) + 1) / 2 = k + 1$ for odd $p_0$-adic
  valuations $v_{p_0}(m) = 2k + 1$;
* **Positive-index central derivative factorization ($m > 0$)**: proving via the product rule over
  finite sets of places that central vanishing $P^{\mathrm{inc}}_{p_0}(1) = 0$ at the unique
  diff-set obstruction prime $p_0 \in \mathrm{Diff}(m, \mathcal{C})$ annihilates every derivative
  away from $p_0$ (including the archimedean Whittaker derivative), yielding
  $E'_m(\tau, 0, \Phi) = (-\alpha'_{p_0}(m) / \alpha_{p_0}(m) \cdot \log p_0)
  \cdot (\alpha_{p_0}(m) \prod_{p \in S \setminus \{p_0\}} \alpha_p(m))\,W_{\infty, m}(\tau, 0)$
  together with strict positivity of the coherent local density product;
* **Constant-term central derivative ($m = 0$)**: differentiating the normalized intertwining ratio
  $M(s) = \exp(s \log |D_K|)\,L(s, \chi_K) / L(-s, \chi_K) - 1$ at $s = 0$ to obtain
  $M'(0) = 2 L'(0, \chi_K) / L(0, \chi_K) + \log |D_K|$ and its Dirichlet class-number
  specialization $w_K L'(0, \chi_K) / h_K + \log |D_K|$;
* **Finite-support modular generating series, quadratic ground realizations, and sharpness**:
  assembling $E'(\tau, 0, \Phi) = E'_0(\tau, 0, \Phi) + \sum_{m \in M^+} E'_m(\tau, 0, \Phi)
  q_\tau^m$, instantiating closed ground realizations for $K = \mathbb{Q}(\sqrt{-3})$ at inert
  prime $p_0 = 2$ and $K = \mathbb{Q}(i)$ at inert prime $p_0 = 3$, and proving four
  hypothesis-sharpness theorems.
-/

@[expose] public section

open Complex Finset Polynomial

namespace NumberTheory.Automorphic.IncoherentFourDer

/-! ### Local $p$-adic representation density polynomials and $s = 0$ chain rule -/

/-- Prime Dirichlet exponential variable $X_p(s) = p^{-s} = \exp(-s \log p)$ on $\mathbb{R}$. -/
noncomputable def primeDirichletVar (p : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-s * Real.log (p : ℝ))

/-- At the central point $s = 0$, the prime Dirichlet variable $X_p(0)$ equals $1$. -/
@[scoped simp] theorem primeDirichletVar_zero (p : ℕ) :
    primeDirichletVar p 0 = 1 := by
  simp [primeDirichletVar]

/-- Strict positivity of $\log p$ for every integer $p \ge 2$. -/
theorem log_prime_pos {p : ℕ} (hp : 2 ≤ p) : 0 < Real.log (p : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hp
  exact Real.log_pos hp1

/-- Exact derivative $\frac{d}{ds} \exp(-s \log p) = -(\log p)\,\exp(-s \log p)$ on $\mathbb{R}$. -/
theorem hasDerivAt_primeDirichletVar {p : ℕ} (hp : 2 ≤ p) (s : ℝ) :
    HasDerivAt (primeDirichletVar p) (-Real.log (p : ℝ) * primeDirichletVar p s) s := by
  have _hp_pos : 0 < Real.log (p : ℝ) := log_prime_pos hp
  have hlin : HasDerivAt (fun t : ℝ ↦ -t * Real.log (p : ℝ)) (-Real.log (p : ℝ)) s := by
    simpa using ((hasDerivAt_id s).fun_neg).mul_const (Real.log (p : ℝ))
  have hexp : HasDerivAt (primeDirichletVar p)
      (Real.exp (-s * Real.log (p : ℝ)) * -Real.log (p : ℝ)) s := hlin.exp
  have hval :
      Real.exp (-s * Real.log (p : ℝ)) * -Real.log (p : ℝ) =
        -Real.log (p : ℝ) * primeDirichletVar p s := by
    dsimp [primeDirichletVar]
    ring
  rw [← hval]
  exact hexp

/-- Local $p$-adic Hermitian representation density $s \mapsto P(\exp(-s \log p))$ attached to a
polynomial $P \in \mathbb{R}[X]$ in $X = p^{-s}$. -/
noncomputable def localDensityFn (P : Polynomial ℝ) (p : ℕ) (s : ℝ) : ℝ :=
  P.eval (primeDirichletVar p s)

/-- Central representation density value $\alpha_p = P(1)$ at $X = 1$ ($s = 0$). -/
noncomputable def centralDensityVal (P : Polynomial ℝ) : ℝ :=
  P.eval 1

/-- Central polynomial $X$-derivative $\alpha'_p = P'(1)$ at $X = 1$ ($s = 0$). -/
noncomputable def centralDensitySlope (P : Polynomial ℝ) : ℝ :=
  P.derivative.eval 1

/-- Evaluating `localDensityFn P p` at $s = 0$ yields the central value $P(1)$. -/
@[scoped simp] theorem localDensityFn_zero (P : Polynomial ℝ) (p : ℕ) :
    localDensityFn P p 0 = centralDensityVal P := by
  simp [localDensityFn, centralDensityVal]

/-- **Chain-rule central derivative of a local $p$-adic density polynomial**: for any polynomial
$P \in \mathbb{R}[X]$ and integer $p \ge 2$,
$\left.\frac{d}{ds}\right|_{s=0} P(\exp(-s \log p)) = -P'(1) \log p$. -/
theorem hasDerivAt_localDensityFn_zero (P : Polynomial ℝ) {p : ℕ} (hp : 2 ≤ p) :
    HasDerivAt (localDensityFn P p) (-centralDensitySlope P * Real.log (p : ℝ)) 0 := by
  have hvar : HasDerivAt (primeDirichletVar p) (-Real.log (p : ℝ)) 0 := by
    simpa [primeDirichletVar_zero, mul_one] using hasDerivAt_primeDirichletVar hp 0
  have hpoly : HasDerivAt (fun x : ℝ ↦ P.eval x) (centralDensitySlope P)
      (primeDirichletVar p 0) := by
    rw [primeDirichletVar_zero]
    exact P.hasDerivAt 1
  have hcomp := hpoly.comp 0 hvar
  have heq :
      centralDensitySlope P * -Real.log (p : ℝ) =
        -centralDensitySlope P * Real.log (p : ℝ) := by
    ring
  rw [← heq]
  exact hcomp

/-- Normalized local logarithmic derivative quotient
$(-\alpha'_{p_0}(m) / \alpha_{p_0}(m)) \log p_0$ comparing an incoherent polynomial
$P_{\mathrm{inc}}$ against a coherent local polynomial $P_{\mathrm{coh}}$ at $p_0$. -/
noncomputable def localDerivQuot (Pinc Pcoh : Polynomial ℝ) (p0 : ℕ) : ℝ :=
  (-centralDensitySlope Pinc / centralDensityVal Pcoh) * Real.log (p0 : ℝ)

/-- Clearing the coherent local density $\alpha_0 = P_{\mathrm{coh}}(1) > 0$ from `localDerivQuot`
recovers $-P'_{\mathrm{inc}}(1) \log p_0$, with positivity whenever $P'_{\mathrm{inc}}(1) < 0$. -/
theorem localDerivQuot_mul_coh {Pinc Pcoh : Polynomial ℝ} {p0 : ℕ} {a0 : ℝ}
    (hp0 : 2 ≤ p0) (ha0_eq : centralDensityVal Pcoh = a0) (ha0_pos : 0 < a0) (ha0_ne : a0 ≠ 0) :
    localDerivQuot Pinc Pcoh p0 * a0 = -centralDensitySlope Pinc * Real.log (p0 : ℝ) ∧
      (centralDensitySlope Pinc < 0 → 0 < localDerivQuot Pinc Pcoh p0) := by
  have hlog : 0 < Real.log (p0 : ℝ) := log_prime_pos hp0
  constructor
  · dsimp [localDerivQuot]
    rw [ha0_eq]
    field_simp [ha0_ne]
  · intro hslope
    dsimp [localDerivQuot]
    rw [ha0_eq]
    have hnum : 0 < -centralDensitySlope Pinc := neg_pos.mpr hslope
    exact mul_pos (div_pos hnum ha0_pos) hlog

/-- Alternating geometric polynomial $A_n(X) = \sum_{j=0}^{n} (-X)^j \in \mathbb{R}[X]$ governing
unramified inert-prime Siegel series of valuation $n$. -/
noncomputable def altGeomPoly (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1), (-Polynomial.X) ^ j

/-- Even-degree sum polynomial $Q_k(X) = \sum_{r=0}^{k} X^{2r} \in \mathbb{R}[X]$ factoring the
odd-valuation alternating polynomial $A_{2k+1}(X) = (1 - X)\,Q_k(X)$. -/
noncomputable def evenPowerPoly (k : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (k + 1), Polynomial.X ^ (2 * r)

/-- Exact factorization $A_{2k+1}(X) = (1 - X) \sum_{r=0}^{k} X^{2r}$ in $\mathbb{R}[X]$. -/
theorem altGeomPoly_odd_factor (k : ℕ) :
    altGeomPoly (2 * k + 1) = (1 - Polynomial.X) * evenPowerPoly k := by
  induction k with
  | zero =>
    simp only [altGeomPoly, evenPowerPoly, mul_zero, zero_add, Finset.sum_range_succ, pow_zero,
      pow_one]
    ring
  | succ m ih =>
    have hstep_even :
        evenPowerPoly (m + 1) = evenPowerPoly m + Polynomial.X ^ (2 * (m + 1)) := by
      dsimp [evenPowerPoly]
      rw [Finset.sum_range_succ]
    have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by
      omega
    have hstep_alt :
        altGeomPoly (2 * (m + 1) + 1) =
          altGeomPoly (2 * m + 1) + (-Polynomial.X) ^ (2 * m + 2) +
            (-Polynomial.X) ^ (2 * m + 3) := by
      rw [hidx]
      dsimp [altGeomPoly]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hpow_even :
        (-Polynomial.X : Polynomial ℝ) ^ (2 * m + 2) = Polynomial.X ^ (2 * (m + 1)) := by
      have he : 2 * m + 2 = 2 * (m + 1) := by omega
      rw [he, pow_mul, neg_sq, ← pow_mul]
    have hpow_odd :
        (-Polynomial.X : Polynomial ℝ) ^ (2 * m + 3) =
          -Polynomial.X * Polynomial.X ^ (2 * (m + 1)) := by
      have ho : 2 * m + 3 = (2 * m + 2) + 1 := by omega
      rw [ho, pow_succ, hpow_even]
      ring
    rw [hstep_alt, ih, hstep_even, hpow_even, hpow_odd]
    ring

/-- Central vanishing $A_{2k+1}(1) = 0$, positive evaluation $Q_k(1) = k + 1$, and central slope
$A'_{2k+1}(1) = -(k + 1)$ for every $k \in \mathbb{N}$. -/
theorem altGeomPoly_odd_eval_and_slope (k : ℕ) :
    centralDensityVal (altGeomPoly (2 * k + 1)) = 0 ∧
      centralDensityVal (evenPowerPoly k) = (k : ℝ) + 1 ∧
      centralDensitySlope (altGeomPoly (2 * k + 1)) = -((k : ℝ) + 1) := by
  have heven : ∀ n : ℕ, centralDensityVal (evenPowerPoly n) = (n : ℝ) + 1 := by
    intro n
    induction n with
    | zero =>
      simp [centralDensityVal, evenPowerPoly]
    | succ m ih =>
      dsimp [centralDensityVal, evenPowerPoly] at ih ⊢
      rw [Finset.sum_range_succ, Polynomial.eval_add, ih]
      simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Nat.cast_add, Nat.cast_one]
  refine ⟨?_, heven k, ?_⟩
  · dsimp [centralDensityVal]
    rw [altGeomPoly_odd_factor]
    simp
  · dsimp [centralDensitySlope]
    rw [altGeomPoly_odd_factor, Polynomial.derivative_mul]
    have hd1 : Polynomial.derivative (1 - Polynomial.X : Polynomial ℝ) = -1 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X, zero_sub]
    rw [hd1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, add_zero]
    have hq : (evenPowerPoly k).eval 1 = (k : ℝ) + 1 := heven k
    rw [hq]
    ring

/-- Rank-$2$ self-dual coherent local Siegel polynomial $P^{\mathrm{coh}}_{p_0}(X) = 1 + p_0^{-1} X$
at an inert prime $p_0$, with central representation density $\alpha_{p_0} = 1 + p_0^{-1} > 0$. -/
noncomputable def inertCohPoly (p0 : ℕ) : Polynomial ℝ :=
  1 + Polynomial.C ((p0 : ℝ)⁻¹) * Polynomial.X

/-- Rank-$2$ incoherent local representation density polynomial
$P^{\mathrm{inc}}_{p_0, k}(X) = (1 + p_0^{-1} X) \sum_{j=0}^{2k+1} (-X)^j$ at an inert obstruction
prime $p_0$ for odd valuation $v_{p_0}(m) = 2k + 1$ (Bruinier–Howard–Kudla–Rapoport–Yang,
Proposition 4.3.1). -/
noncomputable def inertIncPoly (p0 k : ℕ) : Polynomial ℝ :=
  inertCohPoly p0 * altGeomPoly (2 * k + 1)

/-- For $p_0 \ge 2$, the coherent inert-prime polynomial evaluates at $X = 1$ to
$1 + 1 / p_0 > 0$. -/
theorem inertCohPoly_val_pos {p0 : ℕ} (hp0 : 2 ≤ p0) :
    centralDensityVal (inertCohPoly p0) = 1 + 1 / (p0 : ℝ) ∧
      0 < centralDensityVal (inertCohPoly p0) ∧
      centralDensityVal (inertCohPoly p0) ≠ 0 := by
  have hp0_pos : (0 : ℝ) < (p0 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hp0
  have heval : centralDensityVal (inertCohPoly p0) = 1 + 1 / (p0 : ℝ) := by
    dsimp [centralDensityVal, inertCohPoly]
    simp [one_div]
  have hpos : 0 < centralDensityVal (inertCohPoly p0) := by
    rw [heval]
    positivity
  exact ⟨heval, hpos, ne_of_gt hpos⟩

/-- **Inert-prime local density quotient (Bruinier–Howard–Kudla–Rapoport–Yang, Proposition 4.3.1)**:
for $p_0 \ge 2$ and odd valuation $2k + 1$, $P^{\mathrm{inc}}_{p_0, k}(1) = 0$, the negative slope
ratio $-P'_{\mathrm{inc}}(1) / P_{\mathrm{coh}}(1)$ equals $k + 1$, and `localDerivQuot` evaluates
to $(k + 1) \log p_0$. -/
theorem inertIncPoly_vanish_and_quot {p0 k : ℕ} {a0 : ℝ} (hp0 : 2 ≤ p0)
    (ha0_eq : centralDensityVal (inertCohPoly p0) = a0) (ha0_ne : a0 ≠ 0) :
    centralDensityVal (inertIncPoly p0 k) = 0 ∧
      -centralDensitySlope (inertIncPoly p0 k) / a0 = (k : ℝ) + 1 ∧
      localDerivQuot (inertIncPoly p0 k) (inertCohPoly p0) p0 =
        ((k : ℝ) + 1) * Real.log (p0 : ℝ) := by
  have _hp0_guard : 2 ≤ p0 := hp0
  obtain ⟨hvan, _, hslope_alt⟩ := altGeomPoly_odd_eval_and_slope k
  have hvan_inc : centralDensityVal (inertIncPoly p0 k) = 0 := by
    dsimp [centralDensityVal, inertIncPoly]
    rw [Polynomial.eval_mul]
    have hv : (altGeomPoly (2 * k + 1)).eval 1 = 0 := hvan
    rw [hv, mul_zero]
  have hslope_inc : centralDensitySlope (inertIncPoly p0 k) = -((k : ℝ) + 1) * a0 := by
    dsimp [centralDensitySlope, inertIncPoly]
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
    have hv : (altGeomPoly (2 * k + 1)).eval 1 = 0 := hvan
    have hs : (altGeomPoly (2 * k + 1)).derivative.eval 1 = -((k : ℝ) + 1) := hslope_alt
    have hc : (inertCohPoly p0).eval 1 = a0 := ha0_eq
    rw [hv, mul_zero, zero_add, hc, hs]
    ring
  have hquot : -centralDensitySlope (inertIncPoly p0 k) / a0 = (k : ℝ) + 1 := by
    rw [hslope_inc]
    field_simp [ha0_ne]
  refine ⟨hvan_inc, hquot, ?_⟩
  dsimp [localDerivQuot]
  rw [ha0_eq, hquot]

/-- **$p_0$-adic valuation form of Proposition 4.3.1**: for a prime $p_0$ (`[Fact (Nat.Prime p0)]`)
and nonzero Fourier index $m \ne 0$ of odd $p_0$-adic valuation $v_{p_0}(m) = 2k + 1$,
$-\alpha'_{p_0}(m) / \alpha_{p_0}(m) = (v_{p_0}(m) + 1) / 2$ and the central $s$-derivative equals
$\frac{v_{p_0}(m) + 1}{2}\,(\log p_0)\,\alpha_{p_0}(m)$. -/
theorem inertIncPoly_padicVal_quot {p0 m k : ℕ} [Fact (Nat.Prime p0)] {a0 : ℝ}
    (hm : m ≠ 0) (hval : padicValNat p0 m = 2 * k + 1)
    (ha0_eq : centralDensityVal (inertCohPoly p0) = a0) (ha0_ne : a0 ≠ 0) :
    0 < Real.log (p0 : ℝ) ∧
      -centralDensitySlope (inertIncPoly p0 k) / a0 = ((padicValNat p0 m : ℝ) + 1) / 2 ∧
      HasDerivAt (localDensityFn (inertIncPoly p0 k) p0)
        ((((padicValNat p0 m : ℝ) + 1) / 2 * Real.log (p0 : ℝ)) * a0) 0 := by
  have _hm_guard : m ≠ 0 := hm
  have hp0 : 2 ≤ p0 := (Fact.out : Nat.Prime p0).two_le
  obtain ⟨_, hquot, _⟩ := inertIncPoly_vanish_and_quot hp0 ha0_eq ha0_ne
  have hcast : ((padicValNat p0 m : ℝ) + 1) / 2 = (k : ℝ) + 1 := by
    rw [hval]
    push_cast
    ring
  refine ⟨log_prime_pos hp0, ?_, ?_⟩
  · rw [hquot, hcast]
  · have hd := hasDerivAt_localDensityFn_zero (inertIncPoly p0 k) hp0
    have hslope : -centralDensitySlope (inertIncPoly p0 k) = ((k : ℝ) + 1) * a0 := by
      exact (div_eq_iff ha0_ne).mp hquot
    have hrw :
        -centralDensitySlope (inertIncPoly p0 k) * Real.log (p0 : ℝ) =
          (((padicValNat p0 m : ℝ) + 1) / 2 * Real.log (p0 : ℝ)) * a0 := by
      rw [hslope, hcast]
      ring
    rw [← hrw]
    exact hd

/-! ### Positive-index incoherent Fourier modes and BHKRY Theorem 3.5.1 factorization -/

/-- Local-global datum for a positive-index Fourier mode ($m \ge 1$) of an incoherent Hermitian
Eisenstein series with unique diff-set obstruction prime $p_0$, finite set of coherent places away
from $p_0$, local representation density polynomials, and archimedean Whittaker factor. -/
structure IncoherentMode where
  /-- Positive Fourier index $m \in \mathbb{N}$. -/
  index : ℕ
  /-- Unique diff-set obstruction prime $p_0 \in \mathrm{Diff}(m, \mathcal{C})$. -/
  obstPrime : ℕ
  /-- Finite set of non-archimedean places $S \setminus \{p_0\}$ away from $p_0$. -/
  awayPrimes : Finset ℕ
  /-- Incoherent local representation density polynomial $P^{\mathrm{inc}}_{p_0}(m, X)$ at $p_0$. -/
  incPoly : Polynomial ℝ
  /-- Coherent comparison local density polynomial $P^{\mathrm{coh}}_{p_0}(m, X)$ at $p_0$. -/
  cohObstPoly : Polynomial ℝ
  /-- Coherent local density polynomials $p \mapsto P^{\mathrm{coh}}_p(m, X)$ away from $p_0$. -/
  awayPoly : ℕ → Polynomial ℝ
  /-- Archimedean $s$-dependent Whittaker factor $s \mapsto W_{\infty, m}(\tau, s)$. -/
  whittaker : ℝ → ℂ

/-- Componentwise extensionality for `IncoherentMode`. -/
@[scoped ext] theorem incoherentMode_ext {F G : IncoherentMode}
    (h1 : F.index = G.index) (h2 : F.obstPrime = G.obstPrime)
    (h3 : F.awayPrimes = G.awayPrimes) (h4 : F.incPoly = G.incPoly)
    (h5 : F.cohObstPoly = G.cohObstPoly) (h6 : F.awayPoly = G.awayPoly)
    (h7 : F.whittaker = G.whittaker) : F = G := by
  cases F
  cases G
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  cases h7
  rfl

/-- Holomorphic modular Fourier character $q_\tau^m = \exp(2 \pi i m \tau)$ for $m \in \mathbb{N}$
and $\tau \in \mathbb{C}$. -/
noncomputable def modularExp (m : ℕ) (tau : ℂ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * tau)

/-- Nonvanishing $q_\tau^m \ne 0$ for all $\tau \in \mathbb{C}$ and strict upper half-plane decay
$\|q_\tau^m\| < 1$ whenever $m \ge 1$ and $\mathrm{Im}(\tau) > 0$. -/
theorem modularExp_ne_zero_and_decay {m : ℕ} {tau : ℂ} (hm : 1 ≤ m) (htau : 0 < tau.im) :
    modularExp m tau ≠ 0 ∧ ‖modularExp m tau‖ < 1 := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  dsimp [modularExp]
  rw [Complex.norm_exp]
  have hre : (2 * ↑Real.pi * Complex.I * (m : ℂ) * tau).re =
      -(2 * Real.pi * (m : ℝ) * tau.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_lt_one_iff]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 1) hm
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < 2 * Real.pi * (m : ℝ) * tau.im := by
    positivity
  linarith

/-- Finite product $\prod_{p \in S \setminus \{p_0\}} P^{\mathrm{coh}}_p(m, \exp(-s \log p))$ of
coherent local representation densities away from the obstruction prime $p_0$. -/
noncomputable def awayCoherentProd (F : IncoherentMode) (s : ℝ) : ℝ :=
  ∏ p ∈ F.awayPrimes, localDensityFn (F.awayPoly p) p s

/-- Complete finite product $\alpha_{p_0}(m) \prod_{p \in S \setminus \{p_0\}} \alpha_p(m)$ of
central coherent local representation densities across all places in $S$. -/
noncomputable def coherentLocalProd (F : IncoherentMode) : ℝ :=
  centralDensityVal F.cohObstPoly * ∏ p ∈ F.awayPrimes, centralDensityVal (F.awayPoly p)

/-- Global $s$-dependent $m$-th Fourier coefficient
$E_m(\tau, s, \Phi) = P^{\mathrm{inc}}_{p_0}(m, p_0^{-s})
\left(\prod_{p \in S \setminus \{p_0\}} P^{\mathrm{coh}}_p(m, p^{-s})\right)
W_{\infty, m}(\tau, s)$. -/
noncomputable def fourierModeCoeff (F : IncoherentMode) (s : ℝ) : ℂ :=
  ((localDensityFn F.incPoly F.obstPrime s * awayCoherentProd F s : ℝ) : ℂ) * F.whittaker s

/-- Real arithmetic intersection prefactor
$(-\alpha'_{p_0}(m) / \alpha_{p_0}(m) \cdot \log p_0) \cdot
(\alpha_{p_0}(m) \prod_{p \in S \setminus \{p_0\}} \alpha_p(m))$ in Theorem 3.5.1. -/
noncomputable def modeArithFactor (F : IncoherentMode) : ℝ :=
  localDerivQuot F.incPoly F.cohObstPoly F.obstPrime * coherentLocalProd F

/-- Closed-form central Fourier derivative $E'_m(\tau, 0, \Phi) =
\mathrm{modeArithFactor}(F) \cdot W_{\infty, m}(\tau, 0)$. -/
noncomputable def modeCentralDeriv (F : IncoherentMode) : ℂ :=
  (modeArithFactor F : ℂ) * F.whittaker 0

/-- At $s = 0$, `awayCoherentProd F 0` evaluates to the product of central coherent densities. -/
@[scoped simp] theorem awayCoherentProd_zero (F : IncoherentMode) :
    awayCoherentProd F 0 = ∏ p ∈ F.awayPrimes, centralDensityVal (F.awayPoly p) := by
  simp [awayCoherentProd]

/-- Central vanishing $E_m(\tau, 0, \Phi) = 0$ whenever $P^{\mathrm{inc}}_{p_0}(m, 1) = 0$. -/
theorem fourierModeCoeff_zero_of_vanish (F : IncoherentMode)
    (hvan : centralDensityVal F.incPoly = 0) :
    fourierModeCoeff F 0 = 0 := by
  simp [fourierModeCoeff, hvan]

/-- Strict positivity of the coherent local density product $\mathrm{coherentLocalProd}(F) > 0$ and
of the arithmetic intersection prefactor $\mathrm{modeArithFactor}(F) > 0$ when
$\alpha'_{p_0}(m) < 0$ and $p_0 \ge 2$. -/
theorem coherentLocalProd_pos_and_arith_pos (F : IncoherentMode)
    (hc0 : 0 < centralDensityVal F.cohObstPoly)
    (haway : ∀ p ∈ F.awayPrimes, 0 < centralDensityVal (F.awayPoly p)) :
    0 < coherentLocalProd F ∧
      (2 ≤ F.obstPrime → centralDensitySlope F.incPoly < 0 → 0 < modeArithFactor F) := by
  have hprod_pos : 0 < ∏ p ∈ F.awayPrimes, centralDensityVal (F.awayPoly p) :=
    Finset.prod_pos haway
  have hcoh_pos : 0 < coherentLocalProd F := mul_pos hc0 hprod_pos
  refine ⟨hcoh_pos, fun hp0 hslope ↦ ?_⟩
  have hquot := (localDerivQuot_mul_coh hp0 rfl hc0 (ne_of_gt hc0)).2 hslope
  exact mul_pos hquot hcoh_pos

private theorem exists_hasDerivAt_finset_prod_zero (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (hS : ∀ p ∈ S, 2 ≤ p) :
    ∃ D : ℝ, HasDerivAt (fun s : ℝ ↦ ∏ p ∈ S, localDensityFn (P p) p s) D 0 := by
  induction S using Finset.cons_induction with
  | empty =>
    refine ⟨0, ?_⟩
    simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | cons q T hq ih =>
    have hq2 : 2 ≤ q := hS q (Finset.mem_cons_self q T)
    have hT : ∀ p ∈ T, 2 ≤ p := fun p hp ↦ hS p (Finset.mem_cons_of_mem hp)
    obtain ⟨DT, hDT⟩ := ih hT
    have hq_der := hasDerivAt_localDensityFn_zero (P q) hq2
    have hmul := hq_der.mul hDT
    refine ⟨(-centralDensitySlope (P q) * Real.log (q : ℝ)) *
        (∏ p ∈ T, localDensityFn (P p) p 0) +
        localDensityFn (P q) q 0 * DT, ?_⟩
    have hfun : (fun s : ℝ ↦ ∏ p ∈ Finset.cons q T hq, localDensityFn (P p) p s) =
        (fun s : ℝ ↦ localDensityFn (P q) q s * ∏ p ∈ T, localDensityFn (P p) p s) := by
      ext s
      exact Finset.prod_cons hq
    rw [hfun]
    exact hmul

/-- **Positive-index central derivative factorization (Bruinier–Howard–Kudla–Rapoport–Yang,
Theorem 3.5.1)**: for $m \ge 1$, $p_0 \ge 2$, primes $p \ge 2$ in $S \setminus \{p_0\}$, central
vanishing $P^{\mathrm{inc}}_{p_0}(m, 1) = 0$, coherent value $\alpha_0 = P^{\mathrm{coh}}_{p_0}(1)$
with $0 < \alpha_0$ ($\alpha_0 \ne 0$), and differentiable Whittaker factor $W_{\infty, m}$ at
$s = 0$, all away-from-$p_0$ and archimedean derivatives vanish and $E'_m(\tau, 0, \Phi)$ factors as
$(-\alpha'_{p_0}(m) / \alpha_0 \cdot \log p_0)\,\mathrm{coherentLocalProd}(F)\,W_{\infty, m}(0)$. -/
theorem hasDerivAt_fourierModeCoeff_zero (F : IncoherentMode) {a0 : ℝ} {W' : ℂ}
    (hm : 1 ≤ F.index) (hp0 : 2 ≤ F.obstPrime) (haway : ∀ p ∈ F.awayPrimes, 2 ≤ p)
    (hvan : centralDensityVal F.incPoly = 0)
    (ha0_eq : centralDensityVal F.cohObstPoly = a0) (ha0_pos : 0 < a0) (ha0_ne : a0 ≠ 0)
    (hW : HasDerivAt F.whittaker W' 0) :
    HasDerivAt (fourierModeCoeff F) (modeCentralDeriv F) 0 ∧
      modeCentralDeriv F =
        (((-centralDensitySlope F.incPoly / a0 * Real.log (F.obstPrime : ℝ)) *
          coherentLocalProd F : ℝ) : ℂ) * F.whittaker 0 := by
  have _hm_guard : 1 ≤ F.index := hm
  have _ha0_pos_guard : 0 < a0 := ha0_pos
  obtain ⟨D_away, haway_der⟩ := exists_hasDerivAt_finset_prod_zero F.awayPrimes F.awayPoly haway
  have hinc_der := hasDerivAt_localDensityFn_zero F.incPoly hp0
  have hreal_prod : HasDerivAt (fun s : ℝ ↦ localDensityFn F.incPoly F.obstPrime s *
      awayCoherentProd F s)
      ((-centralDensitySlope F.incPoly * Real.log (F.obstPrime : ℝ)) * awayCoherentProd F 0 +
        localDensityFn F.incPoly F.obstPrime 0 * D_away) 0 :=
    hinc_der.mul haway_der
  have hreal_val0 : localDensityFn F.incPoly F.obstPrime 0 * awayCoherentProd F 0 = 0 := by
    rw [localDensityFn_zero, hvan, zero_mul]
  have hreal_der_simp :
      (-centralDensitySlope F.incPoly * Real.log (F.obstPrime : ℝ)) * awayCoherentProd F 0 +
        localDensityFn F.incPoly F.obstPrime 0 * D_away = modeArithFactor F := by
    rw [localDensityFn_zero, hvan, zero_mul, add_zero, awayCoherentProd_zero]
    dsimp [modeArithFactor, coherentLocalProd, localDerivQuot]
    rw [ha0_eq]
    field_simp [ha0_ne]
  rw [hreal_der_simp] at hreal_prod
  have hcast_der : HasDerivAt
      (fun s : ℝ ↦ ((localDensityFn F.incPoly F.obstPrime s * awayCoherentProd F s : ℝ) : ℂ))
      (modeArithFactor F : ℂ) 0 :=
    hreal_prod.ofReal_comp
  have hfull := hcast_der.mul hW
  have hfull_eq :
      (modeArithFactor F : ℂ) * F.whittaker 0 +
        ((localDensityFn F.incPoly F.obstPrime 0 * awayCoherentProd F 0 : ℝ) : ℂ) * W' =
      modeCentralDeriv F := by
    rw [hreal_val0, Complex.ofReal_zero, zero_mul, add_zero]
    rfl
  rw [hfull_eq] at hfull
  refine ⟨hfull, ?_⟩
  dsimp [modeCentralDeriv, modeArithFactor, localDerivQuot]
  rw [ha0_eq]

/-! ### Constant-term intertwining ratio and $2 L'(0, \chi_K) / L(0, \chi_K) + \log |D_K|$ -/

/-- Quadratic $L$-function and class-number constant-term datum for an imaginary quadratic field
$K = \mathbb{Q}(\sqrt{D_K})$ of absolute discriminant $|D_K|$, class number $h_K$, root-of-unity
order $w_K$, quadratic $L$-function $s \mapsto L(s, \chi_K)$ with central derivative
$L'(0, \chi_K)$, and archimedean constant-term normalization $c_\infty(\tau) \in \mathbb{C}$. -/
structure ConstantTermJet where
  /-- Positive absolute discriminant $|D_K|$ of $K = \mathbb{Q}(\sqrt{D_K})$. -/
  absDisc : ℕ
  /-- Ideal class number $h_K$ of $K$. -/
  classNum : ℕ
  /-- Order $w_K = |\mathcal{O}_K^\times|$ of the finite unit group of $K$. -/
  unitOrder : ℕ
  /-- Differentiable quadratic $L$-function $s \mapsto L(s, \chi_K)$ near $s = 0$. -/
  quadLFn : ℝ → ℝ
  /-- Central derivative value $L'(0, \chi_K)$ at $s = 0$. -/
  quadLDeriv : ℝ
  /-- Archimedean constant-term normalization $c_\infty(\tau) \in \mathbb{C}$. -/
  archFactor : ℂ

/-- Componentwise extensionality for `ConstantTermJet`. -/
@[scoped ext] theorem constantTermJet_ext {C1 C2 : ConstantTermJet}
    (h1 : C1.absDisc = C2.absDisc) (h2 : C1.classNum = C2.classNum)
    (h3 : C1.unitOrder = C2.unitOrder) (h4 : C1.quadLFn = C2.quadLFn)
    (h5 : C1.quadLDeriv = C2.quadLDeriv) (h6 : C1.archFactor = C2.archFactor) : C1 = C2 := by
  cases C1
  cases C2
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  rfl

/-- Normalized intertwining constant-term ratio
$M(s) = \exp(s \log |D_K|) \cdot \frac{L(s, \chi_K)}{L(-s, \chi_K)} - 1$, vanishing at $s = 0$
because the global functional equation cancels the incoherent sign $-1$. -/
noncomputable def intertwiningRatio (d : ℕ) (L : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (s * Real.log (d : ℝ)) * (L s / L (-s)) - 1

/-- $s$-dependent constant Fourier term $E_0(\tau, s, \Phi) = M(s) \cdot c_\infty(\tau)$. -/
noncomputable def constantTermFn (C : ConstantTermJet) (s : ℝ) : ℂ :=
  (intertwiningRatio C.absDisc C.quadLFn s : ℂ) * C.archFactor

/-- Algebraic Dirichlet class-number central value $L(0, \chi_K) = 2 h_K / w_K$. -/
noncomputable def dirichletZeroVal (C : ConstantTermJet) : ℝ :=
  2 * (C.classNum : ℝ) / (C.unitOrder : ℝ)

/-- Closed-form logarithmic constant-term derivative
$2 L'(0, \chi_K) / L(0, \chi_K) + \log |D_K|$. -/
noncomputable def constantLogDeriv (d : ℕ) (L0 L1 : ℝ) : ℝ :=
  2 * L1 / L0 + Real.log (d : ℝ)

/-- Central vanishing $M(0) = 0$ and $E_0(\tau, 0, \Phi) = 0$ whenever $L(0, \chi_K) \ne 0$. -/
theorem intertwiningRatio_zero (C : ConstantTermJet) {L0 : ℝ}
    (hL0_eq : C.quadLFn 0 = L0) (hL0 : L0 ≠ 0) :
    intertwiningRatio C.absDisc C.quadLFn 0 = 0 ∧ constantTermFn C 0 = 0 := by
  have hm0 : intertwiningRatio C.absDisc C.quadLFn 0 = 0 := by
    dsimp [intertwiningRatio]
    rw [zero_mul, Real.exp_zero, one_mul, neg_zero, hL0_eq, div_self hL0, sub_self]
  refine ⟨hm0, ?_⟩
  simp [constantTermFn, hm0]

/-- **Exact central derivative of the intertwining ratio $M(s)$**: for $d \ge 1$ and differentiable
$L$ at $s = 0$ with $L(0) = L_0 \ne 0$ and derivative $L_1$,
$M'(0) = \frac{2 L_1}{L_0} + \log d$. -/
theorem hasDerivAt_intertwiningRatio_zero {d : ℕ} {L : ℝ → ℝ} {L0 L1 : ℝ}
    (hd : 1 ≤ d) (hL0_eq : L 0 = L0) (hL0 : L0 ≠ 0) (hderiv : HasDerivAt L L1 0) :
    HasDerivAt (intertwiningRatio d L) (constantLogDeriv d L0 L1) 0 := by
  have _hd_guard : 1 ≤ d := hd
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s * Real.log (d : ℝ))) (Real.log (d : ℝ)) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s * Real.log (d : ℝ)) (Real.log (d : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.log (d : ℝ))
    simpa [zero_mul, Real.exp_zero, one_mul] using hlin.exp
  have hneg : HasDerivAt (fun s : ℝ ↦ L (-s)) (-L1) 0 := by
    have hn : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).fun_neg
    have hLneg : HasDerivAt L L1 (-(0 : ℝ)) := by
      simpa using hderiv
    have hc : HasDerivAt (fun s : ℝ ↦ L (-s)) (L1 * (-1 : ℝ)) 0 := hLneg.comp 0 hn
    have hmul : L1 * (-1 : ℝ) = -L1 := by ring
    rw [← hmul]
    exact hc
  have hL_neg0 : L (-(0 : ℝ)) ≠ 0 := by
    simpa [hL0_eq] using hL0
  have hdiv : HasDerivAt (fun s : ℝ ↦ L s / L (-s)) (2 * L1 / L0) 0 := by
    have hq := hderiv.div hneg hL_neg0
    have hsimp : (L1 * L (-(0 : ℝ)) - L 0 * -L1) / L (-(0 : ℝ)) ^ 2 = 2 * L1 / L0 := by
      rw [neg_zero, hL0_eq]
      field_simp [hL0]
      ring
    rw [← hsimp]
    exact hq
  have hprod := hexp.mul hdiv
  have hsub := hprod.sub_const (1 : ℝ)
  have hval :
      Real.log (d : ℝ) * (L 0 / L (-(0 : ℝ))) +
        Real.exp (0 * Real.log (d : ℝ)) * (2 * L1 / L0) =
      constantLogDeriv d L0 L1 := by
    rw [neg_zero, hL0_eq, div_self hL0, zero_mul, Real.exp_zero]
    dsimp [constantLogDeriv]
    ring
  rw [← hval]
  exact hsub

/-- **Closed-form constant-term central derivative (Bruinier–Howard–Kudla–Rapoport–Yang,
Theorem 3.5.1 and Kudla, Section 7)**: for $|D_K| \ge 3$ and $L(0, \chi_K) = L_0 \ne 0$,
$E'_0(\tau, 0, \Phi) = \left(\frac{2 L'(0, \chi_K)}{L_0} + \log |D_K|\right) c_\infty(\tau)$. -/
theorem hasDerivAt_constantTermFn_zero (C : ConstantTermJet) {L0 : ℝ}
    (hd : 3 ≤ C.absDisc) (hL0_eq : C.quadLFn 0 = L0) (hL0 : L0 ≠ 0)
    (hderiv : HasDerivAt C.quadLFn C.quadLDeriv 0) :
    HasDerivAt (constantTermFn C)
      ((constantLogDeriv C.absDisc L0 C.quadLDeriv : ℂ) * C.archFactor) 0 := by
  have hd1 : 1 ≤ C.absDisc := le_trans (by decide : 1 ≤ 3) hd
  have hm := hasDerivAt_intertwiningRatio_zero hd1 hL0_eq hL0 hderiv
  exact hm.ofReal_comp.mul_const C.archFactor

/-- **Dirichlet class-number specialization of $M'(0)$**: when $L(0, \chi_K) = 2 h_K / w_K$ with
$h_K \ne 0$ and $w_K \ne 0$, we have $2 h_K / w_K > 0$ and
$\frac{2 L'(0, \chi_K)}{2 h_K / w_K} + \log |D_K| = \frac{w_K L'(0, \chi_K)}{h_K} + \log |D_K|$. -/
theorem constantLogDeriv_dirichlet_eq (C : ConstantTermJet)
    (hd : 3 ≤ C.absDisc) (hh : C.classNum ≠ 0) (hw : C.unitOrder ≠ 0) :
    0 < dirichletZeroVal C ∧
      constantLogDeriv C.absDisc (dirichletZeroVal C) C.quadLDeriv =
        (C.unitOrder : ℝ) * C.quadLDeriv / (C.classNum : ℝ) + Real.log (C.absDisc : ℝ) := by
  have _hd_guard : 3 ≤ C.absDisc := hd
  have hh_pos : (0 : ℝ) < (C.classNum : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh)
  have hw_pos : (0 : ℝ) < (C.unitOrder : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw)
  have hh_ne : (C.classNum : ℝ) ≠ 0 := ne_of_gt hh_pos
  have hw_ne : (C.unitOrder : ℝ) ≠ 0 := ne_of_gt hw_pos
  have hdir_pos : 0 < dirichletZeroVal C := by
    dsimp [dirichletZeroVal]
    positivity
  refine ⟨hdir_pos, ?_⟩
  dsimp [constantLogDeriv, dirichletZeroVal]
  field_simp [hh_ne, hw_ne]

/-! ### Complete finite-support modular generating series central derivative -/

/-- Finite-support truncated incoherent Hermitian Eisenstein $q$-series packaging the $m = 0$
constant-term datum, a finite set $M^+$ of positive Fourier indices, the local-global incoherent
mode at each $m \in M^+$, and the upper half-plane point $\tau \in \mathbb{C}$. -/
structure TruncatedEisensteinJet where
  /-- Constant-term ($m = 0$) intertwining and quadratic $L$-function datum. -/
  constPart : ConstantTermJet
  /-- Finite set $M^+ \subset \mathbb{N}$ of active positive Fourier indices. -/
  posIndices : Finset ℕ
  /-- Assignment $m \mapsto F_m$ of local-global incoherent Fourier mode data on $M^+$. -/
  modeAt : ℕ → IncoherentMode
  /-- Complex modular variable $\tau \in \mathbb{C}$ (with $\mathrm{Im}(\tau) > 0$). -/
  tau : ℂ

/-- Componentwise extensionality for `TruncatedEisensteinJet`. -/
@[scoped ext] theorem truncatedEisensteinJet_ext {E1 E2 : TruncatedEisensteinJet}
    (h1 : E1.constPart = E2.constPart) (h2 : E1.posIndices = E2.posIndices)
    (h3 : E1.modeAt = E2.modeAt) (h4 : E1.tau = E2.tau) : E1 = E2 := by
  cases E1
  cases E2
  cases h1
  cases h2
  cases h3
  cases h4
  rfl

/-- $s$-dependent finite-support Hermitian Eisenstein Fourier expansion
$E(\tau, s, \Phi) = E_0(\tau, s, \Phi) + \sum_{m \in M^+} E_m(\tau, s, \Phi)\,q_\tau^m$. -/
noncomputable def truncatedEisensteinFn (E : TruncatedEisensteinJet) (s : ℝ) : ℂ :=
  constantTermFn E.constPart s +
    ∑ m ∈ E.posIndices, fourierModeCoeff (E.modeAt m) s * modularExp m E.tau

/-- Closed-form central derivative Fourier expansion
$E'(\tau, 0, \Phi) = E'_0(\tau, 0, \Phi) + \sum_{m \in M^+} E'_m(\tau, 0, \Phi)\,q_\tau^m$. -/
noncomputable def eisensteinCentralDeriv (E : TruncatedEisensteinJet) : ℂ :=
  (constantLogDeriv E.constPart.absDisc (E.constPart.quadLFn 0) E.constPart.quadLDeriv : ℂ) *
      E.constPart.archFactor +
    ∑ m ∈ E.posIndices, modeCentralDeriv (E.modeAt m) * modularExp m E.tau

/-- Central incoherent vanishing $E(\tau, 0, \Phi) = 0$ at $s = 0$ across the constant term and
every obstructed positive Fourier mode. -/
theorem truncatedEisensteinFn_zero (E : TruncatedEisensteinJet) {L0 : ℝ}
    (hL0_eq : E.constPart.quadLFn 0 = L0) (hL0 : L0 ≠ 0)
    (hvan : ∀ m ∈ E.posIndices, centralDensityVal (E.modeAt m).incPoly = 0) :
    truncatedEisensteinFn E 0 = 0 := by
  dsimp [truncatedEisensteinFn]
  rw [(intertwiningRatio_zero E.constPart hL0_eq hL0).2, zero_add]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [fourierModeCoeff_zero_of_vanish (E.modeAt m) (hvan m hm), zero_mul]

/-- **Complete Hermitian Eisenstein central derivative Fourier expansion
(Bruinier–Howard–Kudla–Rapoport–Yang, Theorem 3.5.1)**: differentiating the global $s$-family
$E(\tau, s, \Phi)$ at $s = 0$ yields the sum of the logarithmic $L$-derivative constant term and
the Diff-set local representation density Fourier terms. -/
theorem hasDerivAt_truncatedEisensteinFn_zero (E : TruncatedEisensteinJet)
    {L0 : ℝ} {a0 : ℕ → ℝ} {W' : ℕ → ℂ}
    (htau : 0 < E.tau.im) (hd : 3 ≤ E.constPart.absDisc)
    (hL0_eq : E.constPart.quadLFn 0 = L0) (hL0 : L0 ≠ 0)
    (hL_der : HasDerivAt E.constPart.quadLFn E.constPart.quadLDeriv 0)
    (hm_pos : ∀ m ∈ E.posIndices, 1 ≤ (E.modeAt m).index)
    (hp0 : ∀ m ∈ E.posIndices, 2 ≤ (E.modeAt m).obstPrime)
    (haway : ∀ m ∈ E.posIndices, ∀ p ∈ (E.modeAt m).awayPrimes, 2 ≤ p)
    (hvan : ∀ m ∈ E.posIndices, centralDensityVal (E.modeAt m).incPoly = 0)
    (ha0_eq : ∀ m ∈ E.posIndices, centralDensityVal (E.modeAt m).cohObstPoly = a0 m)
    (ha0_pos : ∀ m ∈ E.posIndices, 0 < a0 m)
    (ha0_ne : ∀ m ∈ E.posIndices, a0 m ≠ 0)
    (hW : ∀ m ∈ E.posIndices, HasDerivAt (E.modeAt m).whittaker (W' m) 0) :
    HasDerivAt (truncatedEisensteinFn E) (eisensteinCentralDeriv E) 0 := by
  have _htau_guard : 0 < E.tau.im := htau
  have hconst := hasDerivAt_constantTermFn_zero E.constPart hd hL0_eq hL0 hL_der
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ m ∈ E.posIndices, fourierModeCoeff (E.modeAt m) s * modularExp m E.tau)
      (∑ m ∈ E.posIndices, modeCentralDeriv (E.modeAt m) * modularExp m E.tau) 0 := by
    refine HasDerivAt.fun_sum fun m hm ↦ ?_
    have hmode := (hasDerivAt_fourierModeCoeff_zero (E.modeAt m)
      (hm_pos m hm) (hp0 m hm) (haway m hm) (hvan m hm)
      (ha0_eq m hm) (ha0_pos m hm) (ha0_ne m hm) (hW m hm)).1
    exact hmode.mul_const (modularExp m E.tau)
  have htot := hconst.add hsum
  rw [← hL0_eq] at htot
  exact htot

/-! ### Closed imaginary quadratic ground realizations and hypothesis sharpness -/

/-- Closed ground `IncoherentMode` for the Eisenstein field $K = \mathbb{Q}(\sqrt{-3})$ at inert
prime $p_0 = 2$ and Fourier index $m = 2$ ($v_2(2) = 1$, $k = 0$), with split coherent place
$p = 7$ and archimedean Whittaker factor $\exp(-s)$. -/
noncomputable def eisensteinIncohMode : IncoherentMode where
  index := 2
  obstPrime := 2
  awayPrimes := {7}
  incPoly := inertIncPoly 2 0
  cohObstPoly := inertCohPoly 2
  awayPoly := fun p ↦ inertCohPoly p
  whittaker := fun s ↦ Complex.exp (-(s : ℂ))

/-- Closed ground `IncoherentMode` for the Gaussian field $K = \mathbb{Q}(i)$ at inert prime
$p_0 = 3$ and Fourier index $m = 27$ ($v_3(27) = 3$, $k = 1$), with split coherent place $p = 5$
and archimedean Whittaker factor $2 \exp(-s)$. -/
noncomputable def gaussianIncohMode : IncoherentMode where
  index := 27
  obstPrime := 3
  awayPrimes := {5}
  incPoly := inertIncPoly 3 1
  cohObstPoly := inertCohPoly 3
  awayPoly := fun p ↦ inertCohPoly p
  whittaker := fun s ↦ (2 : ℂ) * Complex.exp (-(s : ℂ))

/-- Closed ground `ConstantTermJet` for the Eisenstein field $K = \mathbb{Q}(\sqrt{-3})$
($|D_K| = 3$, $h_K = 1$, $w_K = 6$, $L(0, \chi_{-3}) = 1 / 3$). -/
noncomputable def eisensteinConstJet : ConstantTermJet where
  absDisc := 3
  classNum := 1
  unitOrder := 6
  quadLFn := fun s ↦ (1 : ℝ) / 3 + s / 6
  quadLDeriv := (1 : ℝ) / 6
  archFactor := 1

/-- Closed ground `ConstantTermJet` for the Gaussian field $K = \mathbb{Q}(i)$
($|D_K| = 4$, $h_K = 1$, $w_K = 4$, $L(0, \chi_{-4}) = 1 / 2$). -/
noncomputable def gaussianConstJet : ConstantTermJet where
  absDisc := 4
  classNum := 1
  unitOrder := 4
  quadLFn := fun s ↦ (1 : ℝ) / 2 + s / 4
  quadLDeriv := (1 : ℝ) / 4
  archFactor := 2

/-- Closed ground `TruncatedEisensteinJet` for $K = \mathbb{Q}(\sqrt{-3})$ at $\tau = i$
supported on the obstructed index $M^+ = \{2\}$. -/
noncomputable def eisensteinSeriesJet : TruncatedEisensteinJet where
  constPart := eisensteinConstJet
  posIndices := {2}
  modeAt := fun _ ↦ eisensteinIncohMode
  tau := Complex.I

/-- Closed ground `TruncatedEisensteinJet` for $K = \mathbb{Q}(i)$ at $\tau = 2i$
supported on the obstructed index $M^+ = \{27\}$. -/
noncomputable def gaussianSeriesJet : TruncatedEisensteinJet where
  constPart := gaussianConstJet
  posIndices := {27}
  modeAt := fun _ ↦ gaussianIncohMode
  tau := 2 * Complex.I

/-- Exact closed-form evaluation of the Eisenstein quadratic ground realization
($K = \mathbb{Q}(\sqrt{-3})$, $|D_K| = 3$, $p_0 = 2$, $m = 2$). -/
theorem eisenstein_ground_evaluation :
    coherentLocalProd eisensteinIncohMode = 12 / 7 ∧
      modeArithFactor eisensteinIncohMode = (12 / 7 : ℝ) * Real.log 2 ∧
      HasDerivAt (truncatedEisensteinFn eisensteinSeriesJet)
        (((1 + Real.log 3 : ℝ) : ℂ) +
          (((12 / 7 : ℝ) * Real.log 2 : ℝ) : ℂ) * modularExp 2 Complex.I) 0 := by
  have hcoh2 : centralDensityVal (inertCohPoly 2) = 3 / 2 := by
    rw [(inertCohPoly_val_pos (by decide : 2 ≤ 2)).1]
    norm_num
  have hcoh7 : centralDensityVal (inertCohPoly 7) = 8 / 7 := by
    rw [(inertCohPoly_val_pos (by decide : 2 ≤ 7)).1]
    norm_num
  have hprod : coherentLocalProd eisensteinIncohMode = 12 / 7 := by
    dsimp [coherentLocalProd, eisensteinIncohMode]
    rw [Finset.prod_singleton, hcoh2, hcoh7]
    norm_num
  have hquot : localDerivQuot (inertIncPoly 2 0) (inertCohPoly 2) 2 = Real.log 2 := by
    have hq :=
      (inertIncPoly_vanish_and_quot (k := 0) (by decide : 2 ≤ 2) hcoh2 (by norm_num)).2.2
    simpa using hq
  have harith : modeArithFactor eisensteinIncohMode = (12 / 7 : ℝ) * Real.log 2 := by
    change localDerivQuot (inertIncPoly 2 0) (inertCohPoly 2) 2 *
        coherentLocalProd eisensteinIncohMode = _
    rw [hquot, hprod]
    ring
  refine ⟨hprod, harith, ?_⟩
  have hL_der : HasDerivAt eisensteinConstJet.quadLFn eisensteinConstJet.quadLDeriv 0 := by
    dsimp [eisensteinConstJet]
    have hid : HasDerivAt (fun s : ℝ ↦ s / 6) ((1 : ℝ) / 6) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (6 : ℝ)
    exact hid.const_add ((1 : ℝ) / 3)
  have hW_der : HasDerivAt eisensteinIncohMode.whittaker (-1 : ℂ) 0 := by
    dsimp [eisensteinIncohMode]
    have hof : HasDerivAt (fun s : ℝ ↦ -(s : ℂ)) (-1 : ℂ) 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp.fun_neg
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ)))
        (Complex.exp (-(0 : ℂ)) * -1) 0 :=
      (Complex.hasDerivAt_exp (-(0 : ℂ))).comp (0 : ℝ) hof
    simpa using hexp
  have hmain := hasDerivAt_truncatedEisensteinFn_zero eisensteinSeriesJet
    (L0 := (1 : ℝ) / 3) (a0 := fun _ ↦ (3 : ℝ) / 2) (W' := fun _ ↦ (-1 : ℂ))
    (by simp [eisensteinSeriesJet])
    (by decide)
    (by norm_num [eisensteinSeriesJet, eisensteinConstJet])
    (by norm_num)
    hL_der
    (fun _ _ ↦ by simp [eisensteinSeriesJet, eisensteinIncohMode])
    (fun _ _ ↦ by simp [eisensteinSeriesJet, eisensteinIncohMode])
    (fun _ _ p hp ↦ by
      simp only [eisensteinSeriesJet, eisensteinIncohMode, Finset.mem_singleton] at hp
      omega)
    (fun _ _ ↦
      (inertIncPoly_vanish_and_quot (k := 0) (by decide : 2 ≤ 2) hcoh2 (by norm_num)).1)
    (fun _ _ ↦ hcoh2)
    (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ hW_der)
  have hval : eisensteinCentralDeriv eisensteinSeriesJet =
      ((1 + Real.log 3 : ℝ) : ℂ) +
        (((12 / 7 : ℝ) * Real.log 2 : ℝ) : ℂ) * modularExp 2 Complex.I := by
    dsimp [eisensteinCentralDeriv, eisensteinSeriesJet, modeCentralDeriv]
    rw [Finset.sum_singleton, harith]
    have hc : constantLogDeriv eisensteinConstJet.absDisc (eisensteinConstJet.quadLFn 0)
        eisensteinConstJet.quadLDeriv = 1 + Real.log 3 := by
      dsimp [constantLogDeriv, eisensteinConstJet]
      norm_num
    have hw0 : eisensteinIncohMode.whittaker 0 = 1 := by
      simp [eisensteinIncohMode]
    have ha0 : eisensteinConstJet.archFactor = 1 := rfl
    rw [hc, hw0, ha0]
    ring
  rw [← hval]
  exact hmain

/-- Exact closed-form evaluation of the Gaussian quadratic ground realization
($K = \mathbb{Q}(i)$, $|D_K| = 4$, $p_0 = 3$, $m = 27$). -/
theorem gaussian_ground_evaluation :
    coherentLocalProd gaussianIncohMode = 8 / 5 ∧
      modeArithFactor gaussianIncohMode = (16 / 5 : ℝ) * Real.log 3 ∧
      HasDerivAt (truncatedEisensteinFn gaussianSeriesJet)
        ((2 : ℂ) * ((1 + Real.log 4 : ℝ) : ℂ) +
          ((2 : ℂ) * (((16 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ)) *
            modularExp 27 (2 * Complex.I)) 0 := by
  have hcoh3 : centralDensityVal (inertCohPoly 3) = 4 / 3 := by
    rw [(inertCohPoly_val_pos (by decide : 2 ≤ 3)).1]
    norm_num
  have hcoh5 : centralDensityVal (inertCohPoly 5) = 6 / 5 := by
    rw [(inertCohPoly_val_pos (by decide : 2 ≤ 5)).1]
    norm_num
  have hprod : coherentLocalProd gaussianIncohMode = 8 / 5 := by
    dsimp [coherentLocalProd, gaussianIncohMode]
    rw [Finset.prod_singleton, hcoh3, hcoh5]
    norm_num
  have hquot : localDerivQuot (inertIncPoly 3 1) (inertCohPoly 3) 3 = 2 * Real.log 3 := by
    have hq :=
      (inertIncPoly_vanish_and_quot (k := 1) (by decide : 2 ≤ 3) hcoh3 (by norm_num)).2.2
    norm_num at hq
    exact hq
  have harith : modeArithFactor gaussianIncohMode = (16 / 5 : ℝ) * Real.log 3 := by
    change localDerivQuot (inertIncPoly 3 1) (inertCohPoly 3) 3 *
        coherentLocalProd gaussianIncohMode = _
    rw [hquot, hprod]
    ring
  refine ⟨hprod, harith, ?_⟩
  have hL_der : HasDerivAt gaussianConstJet.quadLFn gaussianConstJet.quadLDeriv 0 := by
    dsimp [gaussianConstJet]
    have hid : HasDerivAt (fun s : ℝ ↦ s / 4) ((1 : ℝ) / 4) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (4 : ℝ)
    exact hid.const_add ((1 : ℝ) / 2)
  have hW_der : HasDerivAt gaussianIncohMode.whittaker (-2 : ℂ) 0 := by
    dsimp [gaussianIncohMode]
    have hof : HasDerivAt (fun s : ℝ ↦ -(s : ℂ)) (-1 : ℂ) 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp.fun_neg
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ)))
        (Complex.exp (-(0 : ℂ)) * -1) 0 :=
      (Complex.hasDerivAt_exp (-(0 : ℂ))).comp (0 : ℝ) hof
    have hmul := hexp.const_mul (2 : ℂ)
    have heq : (2 : ℂ) * (Complex.exp (-(0 : ℂ)) * -1) = -2 := by
      simp
    rw [← heq]
    exact hmul
  have hmain := hasDerivAt_truncatedEisensteinFn_zero gaussianSeriesJet
    (L0 := (1 : ℝ) / 2) (a0 := fun _ ↦ (4 : ℝ) / 3) (W' := fun _ ↦ (-2 : ℂ))
    (by simp [gaussianSeriesJet])
    (by decide)
    (by norm_num [gaussianSeriesJet, gaussianConstJet])
    (by norm_num)
    hL_der
    (fun _ _ ↦ by simp [gaussianSeriesJet, gaussianIncohMode])
    (fun _ _ ↦ by simp [gaussianSeriesJet, gaussianIncohMode])
    (fun _ _ p hp ↦ by
      simp only [gaussianSeriesJet, gaussianIncohMode, Finset.mem_singleton] at hp
      omega)
    (fun _ _ ↦
      (inertIncPoly_vanish_and_quot (k := 1) (by decide : 2 ≤ 3) hcoh3 (by norm_num)).1)
    (fun _ _ ↦ hcoh3)
    (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ hW_der)
  have hcd : eisensteinCentralDeriv gaussianSeriesJet =
      (2 : ℂ) * ((1 + Real.log 4 : ℝ) : ℂ) +
        ((2 : ℂ) * (((16 / 5 : ℝ) * Real.log 3 : ℝ) : ℂ)) *
          modularExp 27 (2 * Complex.I) := by
    dsimp [eisensteinCentralDeriv, gaussianSeriesJet, modeCentralDeriv]
    rw [Finset.sum_singleton, harith]
    have hc : constantLogDeriv gaussianConstJet.absDisc (gaussianConstJet.quadLFn 0)
        gaussianConstJet.quadLDeriv = 1 + Real.log 4 := by
      dsimp [constantLogDeriv, gaussianConstJet]
      norm_num
    have hw0 : gaussianIncohMode.whittaker 0 = 2 := by
      simp [gaussianIncohMode]
    have ha0 : gaussianConstJet.archFactor = 2 := rfl
    rw [hc, hw0, ha0]
    ring
  rw [← hcd]
  exact hmain

/-- Pairwise distinctness of the Eisenstein and Gaussian ground realizations across all three
structures, together with concrete central evaluations of the Dirichlet class-number and local
polynomial operators. -/
theorem ground_realizations_distinct :
    eisensteinIncohMode ≠ gaussianIncohMode ∧
      eisensteinConstJet ≠ gaussianConstJet ∧
      eisensteinSeriesJet ≠ gaussianSeriesJet ∧
      dirichletZeroVal eisensteinConstJet + dirichletZeroVal gaussianConstJet +
        primeDirichletVar 2 0 + localDensityFn (evenPowerPoly 1) 3 0 +
        centralDensityVal (altGeomPoly 0) + centralDensitySlope (inertCohPoly 2) +
        intertwiningRatio 3 eisensteinConstJet.quadLFn 0 = 16 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hidx : eisensteinIncohMode.index = gaussianIncohMode.index :=
      congrArg IncoherentMode.index h
    dsimp [eisensteinIncohMode, gaussianIncohMode] at hidx
    omega
  · intro h
    have hd : eisensteinConstJet.absDisc = gaussianConstJet.absDisc :=
      congrArg ConstantTermJet.absDisc h
    dsimp [eisensteinConstJet, gaussianConstJet] at hd
    omega
  · intro h
    have hd : eisensteinSeriesJet.constPart.absDisc = gaussianSeriesJet.constPart.absDisc :=
      congrArg (fun E ↦ E.constPart.absDisc) h
    dsimp [eisensteinSeriesJet, gaussianSeriesJet, eisensteinConstJet, gaussianConstJet] at hd
    omega
  · have hm0 : intertwiningRatio 3 eisensteinConstJet.quadLFn 0 = 0 :=
      (intertwiningRatio_zero eisensteinConstJet (L0 := (1 : ℝ) / 3)
        (by norm_num [eisensteinConstJet]) (by norm_num)).1
    have hev : localDensityFn (evenPowerPoly 1) 3 0 = 2 := by
      rw [localDensityFn_zero, (altGeomPoly_odd_eval_and_slope 1).2.1]
      norm_num
    have halt0 : centralDensityVal (altGeomPoly 0) = 1 := by
      simp [centralDensityVal, altGeomPoly]
    have hslope2 : centralDensitySlope (inertCohPoly 2) = 1 / 2 := by
      dsimp [centralDensitySlope, inertCohPoly]
      simp
    rw [hm0, hev, halt0, hslope2, primeDirichletVar_zero]
    dsimp [dirichletZeroVal, eisensteinConstJet, gaussianConstJet]
    norm_num

/-- **Sharpness of central vanishing at $p_0$ (`sharpness_unobstructed_away_deriv_nonzero`)**:
if $P_{p_0}(1) \ne 0$ (an unobstructed coherent mode with $P_2(X) = 1$ at $p_0 = 2$ and away
polynomial $P_3(X) = X$ at $p = 3$), the central derivative of `fourierModeCoeff` is strictly
nonzero ($-\log 3 \ne 0$) whereas the single-prime formula `modeCentralDeriv` vanishes! -/
theorem sharpness_unobstructed_away_deriv_nonzero :
    ∃ F : IncoherentMode,
      1 ≤ F.index ∧ 2 ≤ F.obstPrime ∧ (∀ p ∈ F.awayPrimes, 2 ≤ p) ∧
        0 < centralDensityVal F.cohObstPoly ∧
        ¬ HasDerivAt (fourierModeCoeff F) (modeCentralDeriv F) 0 := by
  let F : IncoherentMode :=
    { index := 1
      obstPrime := 2
      awayPrimes := {3}
      incPoly := 1
      cohObstPoly := 1
      awayPoly := fun _ ↦ Polynomial.X
      whittaker := fun _ ↦ 1 }
  refine ⟨F, by decide, by decide, ?_, ?_, ?_⟩
  · intro p hp
    simp only [F, Finset.mem_singleton] at hp
    omega
  · simp [F, centralDensityVal]
  · intro hwrong
    have hfun : fourierModeCoeff F = fun s : ℝ ↦ (primeDirichletVar 3 s : ℂ) := by
      ext s
      simp [F, fourierModeCoeff, awayCoherentProd, localDensityFn]
    have hreal : HasDerivAt (primeDirichletVar 3) (-Real.log (3 : ℝ)) 0 := by
      simpa [primeDirichletVar_zero, mul_one] using
        hasDerivAt_primeDirichletVar (by decide : 2 ≤ 3) 0
    have htrue : HasDerivAt (fourierModeCoeff F) ((-Real.log (3 : ℝ) : ℝ) : ℂ) 0 := by
      rw [hfun]
      exact hreal.ofReal_comp
    have heq : ((-Real.log (3 : ℝ) : ℝ) : ℂ) = modeCentralDeriv F :=
      htrue.unique hwrong
    have hzero : modeCentralDeriv F = 0 := by
      simp [F, modeCentralDeriv, modeArithFactor, localDerivQuot, centralDensitySlope]
    rw [hzero] at heq
    have hlog0 : -Real.log (3 : ℝ) = 0 := Complex.ofReal_eq_zero.mp heq
    have hlog_pos : 0 < Real.log (3 : ℝ) := log_prime_pos (by decide : 2 ≤ 3)
    linarith

/-- **Sharpness of odd inert valuation (`sharpness_even_inert_valuation_nonvanishing`)**:
for every even valuation $v_{p_0}(m) = 2k$ ($k \in \mathbb{N}$) and integer $p_0 \ge 2$, the
local inert polynomial $P^{\mathrm{coh}}_{p_0}(X)\,A_{2k}(X)$ evaluates at $X = 1$ to
$1 + 1 / p_0 > 0$, so central vanishing fails when $p_0 \notin \mathrm{Diff}(m, \mathcal{C})$. -/
theorem sharpness_even_inert_valuation_nonvanishing {p0 : ℕ} (hp0 : 2 ≤ p0) (k : ℕ) :
    centralDensityVal (inertCohPoly p0 * altGeomPoly (2 * k)) = 1 + 1 / (p0 : ℝ) ∧
      centralDensityVal (inertCohPoly p0 * altGeomPoly (2 * k)) ≠ 0 := by
  have halt_even : ∀ n : ℕ, (altGeomPoly (2 * n)).eval 1 = 1 := by
    intro n
    induction n with
    | zero =>
      simp [altGeomPoly]
    | succ r _ =>
      have hidx : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [hidx]
      dsimp [altGeomPoly]
      rw [Finset.sum_range_succ, Polynomial.eval_add]
      have hodd :
          (∑ j ∈ Finset.range (2 * r + 1 + 1), (-Polynomial.X : Polynomial ℝ) ^ j).eval 1 = 0 :=
        (altGeomPoly_odd_eval_and_slope r).1
      have hpow : ((-Polynomial.X : Polynomial ℝ) ^ (2 * r + 1 + 1)).eval 1 = 1 := by
        have he : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
        rw [he, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, pow_mul]
        norm_num
      rw [hodd, hpow, zero_add]
  obtain ⟨hcoh_eq, _, hcoh_ne⟩ := inertCohPoly_val_pos hp0
  have hval : centralDensityVal (inertCohPoly p0 * altGeomPoly (2 * k)) =
      centralDensityVal (inertCohPoly p0) := by
    dsimp [centralDensityVal]
    rw [Polynomial.eval_mul, halt_even k, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hval, hcoh_eq]
  · rw [hval]
    exact hcoh_ne

/-- **Sharpness of nontrivial imaginary quadratic discriminant
(`sharpness_unit_discriminant_omits_log_shift`)**: at unit discriminant $d = 1$,
`constantLogDeriv 1 L0 L1` equals $2 L_1 / L_0$ with zero logarithmic shift, strictly below
`constantLogDeriv d L0 L1` for every imaginary quadratic discriminant $d = |D_K| \ge 3$. -/
theorem sharpness_unit_discriminant_omits_log_shift {d : ℕ} {L0 L1 : ℝ}
    (hd : 3 ≤ d) (hL0 : L0 ≠ 0) :
    constantLogDeriv 1 L0 L1 = 2 * L1 / L0 ∧
      constantLogDeriv 1 L0 L1 < constantLogDeriv d L0 L1 := by
  have _hL0_guard : L0 ≠ 0 := hL0
  have h1 : constantLogDeriv 1 L0 L1 = 2 * L1 / L0 := by
    simp [constantLogDeriv]
  refine ⟨h1, ?_⟩
  rw [h1]
  dsimp [constantLogDeriv]
  have hlog : 0 < Real.log (d : ℝ) := log_prime_pos (le_trans (by decide : 2 ≤ 3) hd)
  linarith

/-- **Sharpness of upper half-plane positivity (`sharpness_boundary_real_tau_no_decay`)**:
on the real boundary $\tau = 1 \in \mathbb{R} \subset \mathbb{C}$ where $\mathrm{Im}(\tau) = 0$,
$\|q_1^m\| = 1$ for every $m \ge 1$, violating the strict cusp decay $\|q_\tau^m\| < 1$. -/
theorem sharpness_boundary_real_tau_no_decay {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℂ).im = 0 ∧ ‖modularExp m (1 : ℂ)‖ = 1 ∧ ¬ ‖modularExp m (1 : ℂ)‖ < 1 := by
  have _hm_guard : 1 ≤ m := hm
  have hnorm : ‖modularExp m (1 : ℂ)‖ = 1 := by
    dsimp [modularExp]
    rw [Complex.norm_exp]
    have hre : (2 * ↑Real.pi * Complex.I * (m : ℂ) * (1 : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  exact ⟨Complex.one_im, hnorm, by linarith⟩

end NumberTheory.Automorphic.IncoherentFourDer
