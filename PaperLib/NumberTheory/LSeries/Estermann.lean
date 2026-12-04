module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.ZMod
public import TauCeti.Analysis.Complex.FiniteOrder
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Contour.HigherOrderPole
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.NumberTheory.LSeries.MellinGrowth
import TauCeti.NumberTheory.LSeries.SumCoeff

/-!
# Estermann's Zeta Function

This module develops the analytic theory of Estermann's zeta function
$$E_2(s; q, A) = \sum_{n=1}^{\infty} \frac{\tau_2(n)\,e_q(nA)}{n^s},$$
where $q \ge 1$, $A \in \mathbb{Z}/q\mathbb{Z}$, $\tau_2(n)$ is the number of positive divisors
of $n$, and $e_q(x) = e^{2\pi i x / q}$ is the standard additive character on
$\mathbb{Z}/q\mathbb{Z}$ (Estermann 1930, *On the representations of a number as the sum of two
products*, Proc. London Math. Soc. (2) 31, 123–133).

Following Estermann's decomposition by residue classes of one divisor modulo $q$, we define
`LSeries.estermannZeta q A s` globally on $\mathbb{C}$ via `ZMod.LFunction`:
$$E_2(s; q, A) = \sum_{u \in \mathbb{Z}/q\mathbb{Z}}
  L(\mathbf{1}_{\{\cdot = u\}}, s)\, L(x \mapsto e_q(A u x), s).$$
This representation directly yields:
1. Specialization to $q = 1$: $E_2(s; 1, A) = \zeta(s)^2$, and agreement with the divisor-twisted
   Dirichlet series on $\mathrm{Re}(s) > 1$.
2. Holomorphy on $\mathbb{C} \setminus \{1\}$ for all $q \ge 1$ and $A \in \mathbb{Z}/q\mathbb{Z}$.
3. Estermann's functional equation for units $A \in (\mathbb{Z}/q\mathbb{Z})^\times$, relating
   $E_2(1 - s; q, A)$ to $E_2(s; q, -A^{-1})$ and $E_2(s; q, A^{-1})$ with auxiliary Gamma factor
   $G(s) = -i (2\pi)^{s - 1} \Gamma(1 - s)$.
4. Polar decomposition near $s = 1$: for $A \in (\mathbb{Z}/q\mathbb{Z})^\times$,
   $E_2(s; q, A) - q^{1 - 2s} \zeta(s)^2$ has a finite limit as $s \to 1$, whence $E_2(\cdot; q, A)$
   is meromorphic at $s = 1$ with a double pole of leading coefficient $q^{-1}$ and residue
   $2 q^{-1} (\gamma - \log q)$.
5. Uniform polynomial growth on vertical strips $\{a \le \mathrm{Re}(s) \le b,\; |\mathrm{Im}(s)|
   \ge 1\}$ and global finite order of the pole-cleared function
   $s \mapsto (s - 1)^2 E_2(s; q, A)$ updated to $q^{-1}$ at $s = 1$.

## Main declarations

- `LSeries.estermannG`, `LSeries.estermannG_def`: auxiliary Gamma factor
  $G(s) = -i (2\pi)^{s-1} \Gamma(1 - s)$.
- `LSeries.estermannZeta`, `LSeries.estermannZeta_def`: Estermann's zeta function $E_2(s; q, A)$.
- `LSeries.estermannZeta_modOne`: specialization $E_2(s; 1, A) = \zeta(s)^2$.
- `LSeries.estermannZeta_eq_LSeries`, `LSeries.estermannZeta_eq_tsum_of_one_lt_re`: Dirichlet
  series representation on $\mathrm{Re}(s) > 1$.
- `LSeries.differentiableAt_estermannZeta`: holomorphy away from $s = 1$.
- `LSeries.estermannZeta_one_sub`, `LSeries.estermannZeta_eq_one_sub`: Estermann's functional
  equation in both $1 - s \leftrightarrow s$ and $s \leftrightarrow 1 - s$ forms.
- `LSeries.tendsto_estermannZeta_sub_polarPart`, `LSeries.meromorphicAt_estermannZeta_one`,
  `LSeries.tendsto_sub_one_sq_mul_estermannZeta`, `LSeries.residue_estermannZeta_one`: polar
  structure, double-pole coefficient, and residue at $s = 1$.
- `LSeries.exists_norm_estermannZeta_le_on_strip`,
  `LSeries.isFiniteOrder_update_sub_one_sq_mul_estermannZeta`: vertical-strip polynomial growth
  and global finite order of the pole-cleared entire function.
-/

public section

open Complex Filter Finset Real Set Topology

namespace LSeries

/-! ### 1. Definitions and Basic Properties -/

/-- Auxiliary Gamma factor $G(s) = -i (2\pi)^{s-1} \Gamma(1 - s)$ appearing in Estermann's
functional equation. -/
@[expose] noncomputable def estermannG (s : ℂ) : ℂ :=
  -Complex.I * (2 * Real.pi : ℂ) ^ (s - 1) * Complex.Gamma (1 - s)

/-- Definitional unfolding of `estermannG`. -/
theorem estermannG_def (s : ℂ) :
    estermannG s = -Complex.I * (2 * Real.pi : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) :=
  rfl

/-- Estermann's zeta function $E_2(s; q, A) = \sum_{n=1}^{\infty} \tau_2(n) e_q(nA) n^{-s}$,
defined globally on $\mathbb{C}$ by its analytic continuation in terms of `ZMod.LFunction`. -/
@[expose] noncomputable def estermannZeta (q : ℕ) [NeZero q] (A : ZMod q) (s : ℂ) : ℂ :=
  ∑ u : ZMod q,
    ZMod.LFunction (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) s *
      ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s

/-- Definitional unfolding of `estermannZeta`. -/
theorem estermannZeta_def (q : ℕ) [NeZero q] (A : ZMod q) (s : ℂ) :
    estermannZeta q A s =
      ∑ u : ZMod q,
        ZMod.LFunction (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) s *
          ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s :=
  rfl

/-- At modulus $q = 1$, Estermann's zeta function reduces to $\zeta(s)^2$. -/
theorem estermannZeta_modOne (A : ZMod 1) (s : ℂ) :
    estermannZeta 1 A s = riemannZeta s ^ 2 := by
  rw [estermannZeta_def, ← Finset.singleton_eq_univ (0 : ZMod 1), Finset.sum_singleton,
    ZMod.LFunction_modOne_eq, ZMod.LFunction_modOne_eq]
  have h1 : ZMod.stdAddChar (0 : ZMod 1) = 1 := AddChar.map_zero_eq_one ZMod.stdAddChar
  simp [h1, sq]

/-- Estermann's zeta function is complex-differentiable at every $s \neq 1$. -/
theorem differentiableAt_estermannZeta {q : ℕ} [NeZero q] (A : ZMod q) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (estermannZeta q A) s := by
  have hfn : estermannZeta q A = fun z ↦
      ∑ u : ZMod q,
        ZMod.LFunction (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) z *
          ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) z :=
    funext (estermannZeta_def q A)
  rw [hfn]
  exact DifferentiableAt.fun_sum fun u _ ↦
    (ZMod.differentiableAt_LFunction _ s (Or.inl hs)).mul
      (ZMod.differentiableAt_LFunction _ s (Or.inl hs))

/-! ### 2. Dirichlet Series Representation on $\mathrm{Re}(s) > 1$ -/

/-- On $\mathrm{Re}(s) > 1$, Estermann's zeta function coincides with the Dirichlet series
$L(n \mapsto \tau_2(n)\,e_q(nA), s)$. -/
theorem estermannZeta_eq_LSeries {q : ℕ} [NeZero q] (A : ZMod q) {s : ℂ} (hs : 1 < s.re) :
    estermannZeta q A s =
      LSeries
        (fun n : ℕ ↦ (n.divisors.card : ℂ) * ZMod.stdAddChar ((n : ZMod q) * A)) s := by
  rw [estermannZeta_def]
  let f₁ : ZMod q → ℕ → ℂ := fun u n ↦ if (n : ZMod q) = u then (1 : ℂ) else 0
  let f₂ : ZMod q → ℕ → ℂ := fun u n ↦ ZMod.stdAddChar (A * u * (n : ZMod q))
  have hs₁ (u : ZMod q) : LSeriesSummable (f₁ u) s :=
    ZMod.LSeriesSummable_of_one_lt_re (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) hs
  have hs₂ (u : ZMod q) : LSeriesSummable (f₂ u) s :=
    ZMod.LSeriesSummable_of_one_lt_re (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) hs
  have hterm (u : ZMod q) :
      ZMod.LFunction (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) s *
          ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s =
        LSeries (LSeries.convolution (f₁ u) (f₂ u)) s := by
    rw [ZMod.LFunction_eq_LSeries (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) hs,
      ZMod.LFunction_eq_LSeries (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) hs]
    exact (LSeries_convolution' (hs₁ u) (hs₂ u)).symm
  simp_rw [hterm]
  rw [← LSeries_sum (f := fun u ↦ LSeries.convolution (f₁ u) (f₂ u)) (S := Finset.univ)
    (fun u _ ↦ (hs₁ u).convolution (hs₂ u))]
  congr 1
  funext n
  simp only [Finset.sum_apply, LSeries.convolution_def, f₁, f₂]
  rw [Finset.sum_comm]
  have hinner (p : ℕ × ℕ) (hp : p ∈ n.divisorsAntidiagonal) :
      ∑ u : ZMod q, (if (p.1 : ZMod q) = u then (1 : ℂ) else 0) *
          ZMod.stdAddChar (A * u * (p.2 : ZMod q)) =
        ZMod.stdAddChar ((n : ZMod q) * A) := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    congr 1
    rw [← hmul, Nat.cast_mul]
    ring
  have hcard : n.divisorsAntidiagonal.card = n.divisors.card := by
    simpa using Nat.sum_divisorsAntidiagonal (fun _ _ ↦ (1 : ℕ)) (n := n)
  calc ∑ p ∈ n.divisorsAntidiagonal, ∑ u : ZMod q,
        (if (p.1 : ZMod q) = u then (1 : ℂ) else 0) *
          ZMod.stdAddChar (A * u * (p.2 : ZMod q))
      = ∑ _p ∈ n.divisorsAntidiagonal, ZMod.stdAddChar ((n : ZMod q) * A) :=
        Finset.sum_congr rfl fun p hp ↦ hinner p hp
    _ = (n.divisorsAntidiagonal.card : ℂ) * ZMod.stdAddChar ((n : ZMod q) * A) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (n.divisors.card : ℂ) * ZMod.stdAddChar ((n : ZMod q) * A) := by
        rw [hcard]

/-- On $\mathrm{Re}(s) > 1$, Estermann's zeta function is given by the absolutely convergent series
$\sum_{n=1}^{\infty} \tau_2(n) e_q(n A) n^{-s}$. -/
theorem estermannZeta_eq_tsum_of_one_lt_re {q : ℕ} [NeZero q] (A : ZMod q) {s : ℂ}
    (hs : 1 < s.re) :
    estermannZeta q A s =
      ∑' n : ℕ, ((n.divisors.card : ℂ) * ZMod.stdAddChar ((n : ZMod q) * A)) / (n : ℂ) ^ s := by
  rw [estermannZeta_eq_LSeries A hs, LSeries]
  congr 1 with n
  exact LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs) _ _

/-! ### 3. Estermann's Functional Equation -/

private lemma dft_indicator_zmod {q : ℕ} [NeZero q] (u : ZMod q) :
    ZMod.dft (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) =
      fun k : ZMod q ↦ ZMod.stdAddChar (-u * k) := by
  funext k
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, neg_mul]

private lemma dft_indicator_neg_zmod {q : ℕ} [NeZero q] (u : ZMod q) :
    ZMod.dft (fun x : ZMod q ↦ if -x = u then (1 : ℂ) else 0) =
      fun k : ZMod q ↦ ZMod.stdAddChar (u * k) := by
  funext k
  rw [ZMod.dft_comp_neg (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0), dft_indicator_zmod]
  simp

private lemma dft_stdAddChar_mul {q : ℕ} [NeZero q] (v : ZMod q) :
    ZMod.dft (fun x : ZMod q ↦ ZMod.stdAddChar (v * x)) =
      fun k : ZMod q ↦ if k = v then (q : ℂ) else 0 := by
  funext k
  rw [ZMod.dft_apply]
  have hterm (j : ZMod q) :
      ZMod.stdAddChar (-(j * k)) • ZMod.stdAddChar (v * j) =
        ZMod.stdAddChar (j * (v - k)) := by
    rw [smul_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hsum := AddChar.sum_mulShift (v - k) (ZMod.isPrimitive_stdAddChar q)
  have hcast : (Fintype.card (ZMod q) : ℂ) = (q : ℂ) := by rw [ZMod.card]
  have hsub : v - k = 0 ↔ k = v := by
    constructor <;> intro h
    · exact (sub_eq_zero.mp h).symm
    · rw [h, sub_self]
  simpa [AddChar.mulShift_apply, hcast, hsub] using hsum

private lemma dft_stdAddChar_mul_neg {q : ℕ} [NeZero q] (v : ZMod q) :
    ZMod.dft (fun x : ZMod q ↦ ZMod.stdAddChar (v * (-x))) =
      fun k : ZMod q ↦ if k = -v then (q : ℂ) else 0 := by
  have heq : (fun x : ZMod q ↦ ZMod.stdAddChar (v * (-x))) =
      fun x : ZMod q ↦ ZMod.stdAddChar ((-v) * x) := by
    funext x; congr 1; ring
  rw [heq, dft_stdAddChar_mul]

private lemma LFunction_const_mul {q : ℕ} [NeZero q] (c : ℂ) (Φ : ZMod q → ℂ) (s : ℂ) :
    ZMod.LFunction (fun x ↦ c * Φ x) s = c * ZMod.LFunction Φ s := by
  simp only [ZMod.LFunction, mul_assoc, ← Finset.mul_sum]
  ring

private lemma reindex_estermann_sum {q : ℕ} [NeZero q] (uA : (ZMod q)ˣ) (ε₁ ε₂ B : ZMod q)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hB : B * (ε₁ * (uA : ZMod q)) = ε₂) (s : ℂ) :
    ∑ u : ZMod q,
        ZMod.LFunction (fun x : ZMod q ↦ if x = ε₁ * ((uA : ZMod q) * u) then (1 : ℂ) else 0) s *
          ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (ε₂ * u * x)) s =
      estermannZeta q B s := by
  rw [estermannZeta_def]
  let eSign : ZMod q ≃ ZMod q :=
    if ε₁ = 1 then Equiv.refl (ZMod q) else Equiv.neg (ZMod q)
  have heSign : ∀ y : ZMod q, eSign y = ε₁ * y := fun y ↦ by
    rcases hε₁ with rfl | rfl
    · simp [eSign]
    · by_cases h1 : (-1 : ZMod q) = 1 <;> simp [eSign, h1]
  refine Fintype.sum_equiv ((Units.mulLeft uA).trans eSign) _ _ fun u ↦ ?_
  have hev : ((Units.mulLeft uA).trans eSign) u = ε₁ * ((uA : ZMod q) * u) := by
    simp [Equiv.trans_apply, heSign]
  rw [hev]
  congr 2
  funext x
  congr 1
  linear_combination -u * x * hB

/-- **Estermann's functional equation** (Estermann 1930): for $q \ge 1$,
$A \in (\mathbb{Z}/q\mathbb{Z})^\times$, $s \notin \{0, -1, -2, \dots\}$, and $s \neq 1$,
$$E_2(1 - s; q, A) = 2 G(1 - s)^2 q^{2s - 1} \bigl(\cos(\pi(1 - s)) E_2(s; q, -A^{-1}) -
  E_2(s; q, A^{-1})\bigr).$$ -/
theorem estermannZeta_one_sub {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A)
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (hs1 : s ≠ 1) :
    estermannZeta q A (1 - s) =
      2 * estermannG (1 - s) ^ 2 * (q : ℂ) ^ (2 * s - 1) *
        (Complex.cos (Real.pi * (1 - s)) * estermannZeta q (-A⁻¹) s -
          estermannZeta q A⁻¹ s) := by
  rw [estermannZeta_def]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  set C₁ : ℂ := (q : ℂ) ^ (s - 1) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s
  set α : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I * s / 2)
  set β : ℂ := Complex.exp (-(Real.pi : ℂ) * Complex.I * s / 2)
  have hαβ : α * β = 1 := by
    dsimp [α, β]
    rw [← Complex.exp_add,
      show (Real.pi : ℂ) * Complex.I * s / 2 + -(Real.pi : ℂ) * Complex.I * s / 2 = 0 by ring,
      Complex.exp_zero]
  have hcos_sum : α ^ 2 + β ^ 2 = 2 * Complex.cos ((Real.pi : ℂ) * s) := by
    dsimp [α, β]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.cos,
      show (2 : ℕ) * ((Real.pi : ℂ) * Complex.I * s / 2) = (Real.pi : ℂ) * s * Complex.I by
        push_cast; ring,
      show (2 : ℕ) * (-(Real.pi : ℂ) * Complex.I * s / 2) = -((Real.pi : ℂ) * s) * Complex.I by
        push_cast; ring]
    ring
  have hterm (u : ZMod q) :
      ZMod.LFunction (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) (1 - s) *
          ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) (1 - s) =
        C₁ ^ 2 * (q : ℂ) *
          (α ^ 2 * (ZMod.LFunction (fun x : ZMod q ↦ if x = A * u then (1 : ℂ) else 0) s *
              ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (-u * x)) s) +
            ZMod.LFunction (fun x : ZMod q ↦ if x = -(A * u) then (1 : ℂ) else 0) s *
              ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (-u * x)) s +
            ZMod.LFunction (fun x : ZMod q ↦ if x = A * u then (1 : ℂ) else 0) s *
              ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (u * x)) s +
            β ^ 2 * (ZMod.LFunction (fun x : ZMod q ↦ if x = -(A * u) then (1 : ℂ) else 0) s *
              ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (u * x)) s)) := by
    rw [ZMod.LFunction_one_sub _ hs (Or.inr hs1), ZMod.LFunction_one_sub _ hs (Or.inr hs1),
      dft_indicator_zmod, dft_indicator_neg_zmod, dft_stdAddChar_mul, dft_stdAddChar_mul_neg]
    have hq_pull (v : ZMod q) :
        ZMod.LFunction (fun k : ZMod q ↦ if k = v then (q : ℂ) else 0) s =
          (q : ℂ) * ZMod.LFunction (fun k : ZMod q ↦ if k = v then (1 : ℂ) else 0) s := by
      rw [show (fun k : ZMod q ↦ if k = v then (q : ℂ) else 0) =
          fun k : ZMod q ↦ (q : ℂ) * (if k = v then (1 : ℂ) else 0) by
        funext k; split_ifs <;> simp, LFunction_const_mul]
    rw [hq_pull, hq_pull]
    change C₁ * (α * ZMod.LFunction (fun k : ZMod q ↦ ZMod.stdAddChar (-u * k)) s +
        β * ZMod.LFunction (fun k : ZMod q ↦ ZMod.stdAddChar (u * k)) s) *
      (C₁ * (α * ((q : ℂ) * ZMod.LFunction (fun k : ZMod q ↦ if k = A * u then (1 : ℂ) else 0) s) +
        β * ((q : ℂ) * ZMod.LFunction
          (fun k : ZMod q ↦ if k = -(A * u) then (1 : ℂ) else 0) s))) = _
    linear_combination
      (C₁ ^ 2 * (q : ℂ) *
        (ZMod.LFunction (fun k : ZMod q ↦ if k = -(A * u) then (1 : ℂ) else 0) s *
          ZMod.LFunction (fun k : ZMod q ↦ ZMod.stdAddChar (-u * k)) s +
         ZMod.LFunction (fun k : ZMod q ↦ if k = A * u then (1 : ℂ) else 0) s *
          ZMod.LFunction (fun k : ZMod q ↦ ZMod.stdAddChar (u * k)) s)) * hαβ
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨uA, huA⟩ := hA
  have hmul_inv : A⁻¹ * (uA : ZMod q) = 1 := by
    rw [← huA, ZMod.inv_coe_unit, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hS1 := reindex_estermann_sum uA 1 (-1) (-A⁻¹) (Or.inl rfl)
    (by linear_combination -hmul_inv) s
  have hS2 := reindex_estermann_sum uA (-1) (-1) A⁻¹ (Or.inr rfl)
    (by linear_combination -hmul_inv) s
  have hS3 := reindex_estermann_sum uA 1 1 A⁻¹ (Or.inl rfl)
    (by linear_combination hmul_inv) s
  have hS4 := reindex_estermann_sum uA (-1) 1 (-A⁻¹) (Or.inr rfl)
    (by linear_combination hmul_inv) s
  simp only [one_mul, neg_one_mul, huA] at hS1 hS2 hS3 hS4
  rw [hS1, hS2, hS3, hS4]
  have hq_pow : ((q : ℂ) ^ (s - 1)) ^ 2 * (q : ℂ) = (q : ℂ) ^ (2 * s - 1) := by
    calc ((q : ℂ) ^ (s - 1)) ^ 2 * (q : ℂ)
        = (q : ℂ) ^ (s - 1) * (q : ℂ) ^ (s - 1) * (q : ℂ) ^ (1 : ℂ) := by
          rw [sq, Complex.cpow_one]
      _ = (q : ℂ) ^ ((s - 1) + (s - 1) + 1) := by
          rw [← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0]
      _ = (q : ℂ) ^ (2 * s - 1) := by congr 1; ring
  have hG_sq :
      estermannG (1 - s) ^ 2 = -(((2 * (Real.pi : ℂ)) ^ (-s)) ^ 2 * Complex.Gamma s ^ 2) := by
    rw [estermannG_def, show (1 - s) - 1 = -s by ring, show 1 - (1 - s) = s by ring]
    ring_nf; rw [Complex.I_sq]; ring
  have hcos_pi : Complex.cos ((Real.pi : ℂ) * (1 - s)) = -Complex.cos ((Real.pi : ℂ) * s) := by
    rw [mul_sub, mul_one, Complex.cos_sub, Complex.cos_pi, Complex.sin_pi]; ring
  have hC1_sq : C₁ ^ 2 * (q : ℂ) = -(estermannG (1 - s) ^ 2 * (q : ℂ) ^ (2 * s - 1)) := by
    dsimp [C₁]; rw [hG_sq, ← hq_pow]; ring
  rw [hC1_sq, hcos_pi]
  linear_combination -(estermannG (1 - s) ^ 2 * (q : ℂ) ^ (2 * s - 1) *
    estermannZeta q (-A⁻¹) s) * hcos_sum

/-- **Estermann's functional equation** (symmetric form): for $q \ge 1$,
$A \in (\mathbb{Z}/q\mathbb{Z})^\times$, $1 - s \notin \{0, -1, -2, \dots\}$, and $s \neq 0$,
$$E_2(s; q, A) = 2 G(s)^2 q^{1 - 2s} \bigl(\cos(\pi s) E_2(1 - s; q, -A^{-1}) -
  E_2(1 - s; q, A^{-1})\bigr).$$ -/
theorem estermannZeta_eq_one_sub {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A)
    {s : ℂ} (hs : ∀ n : ℕ, 1 - s ≠ -n) (hs0 : s ≠ 0) :
    estermannZeta q A s =
      2 * estermannG s ^ 2 * (q : ℂ) ^ (1 - 2 * s) *
        (Complex.cos (Real.pi * s) * estermannZeta q (-A⁻¹) (1 - s) -
          estermannZeta q A⁻¹ (1 - s)) := by
  have h1s1 : 1 - s ≠ 1 := fun h ↦ hs0 (by linear_combination -h)
  have hfe := estermannZeta_one_sub hA hs h1s1
  have hss : 1 - (1 - s) = s := by ring
  have hpow : 2 * (1 - s) - 1 = 1 - 2 * s := by ring
  rwa [hss, hpow] at hfe

/-! ### 4. Polar Structure, Double-Pole Leading Coefficient, and Residue at $s = 1$ -/

private lemma sum_stdAddChar_eq_zero_of_ne_zero {q : ℕ} [NeZero q] {v : ZMod q} (hv : v ≠ 0) :
    ∑ x : ZMod q, ZMod.stdAddChar (v * x) = 0 := by
  have h := AddChar.sum_mulShift v (ZMod.isPrimitive_stdAddChar q)
  simpa [AddChar.mulShift_apply, hv, mul_comm] using h

private lemma LFunction_indicator_zero {q : ℕ} [NeZero q] (s : ℂ) :
    ZMod.LFunction (fun x : ZMod q ↦ if x = 0 then (1 : ℂ) else 0) s =
      (q : ℂ) ^ (-s) * riemannZeta s := by
  simp [ZMod.LFunction, HurwitzZeta.hurwitzZeta_zero]

private lemma LFunction_const_one_of_ne_one {q : ℕ} [NeZero q] {s : ℂ} (hs : s ≠ 1) :
    ZMod.LFunction (fun _ : ZMod q ↦ (1 : ℂ)) s = riemannZeta s := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have hf : AnalyticOnNhd ℂ (ZMod.LFunction (fun _ : ZMod q ↦ (1 : ℂ))) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (ZMod.differentiableAt_LFunction _ z (Or.inl hz)).differentiableWithinAt) hopen
  have hg : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := analyticOn_riemannZeta
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hEq : ZMod.LFunction (fun _ : ZMod q ↦ (1 : ℂ)) =ᶠ[𝓝 (2 : ℂ)] riemannZeta := by
    filter_upwards [hV] with z hz
    rw [ZMod.LFunction_eq_LSeries _ hz, show (fun _ : ℕ ↦ (1 : ℂ)) = 1 from rfl,
      LSeries_one_eq_riemannZeta hz]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconn (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ))
    hEq hs

private lemma sum_LFunction_stdAddChar_of_ne_one {q : ℕ} [NeZero q] {s : ℂ} (hs : s ≠ 1) :
    ∑ v : ZMod q, ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (v * x)) s =
      (q : ℂ) ^ (1 - s) * riemannZeta s := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  let f : ℂ → ℂ := fun z ↦
    ∑ v : ZMod q, ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (v * x)) z
  let g : ℂ → ℂ := fun z ↦ (q : ℂ) ^ (1 - z) * riemannZeta z
  have hf : AnalyticOnNhd ℂ f {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (DifferentiableAt.fun_sum fun v _ ↦
        ZMod.differentiableAt_LFunction _ z (Or.inl hz)).differentiableWithinAt) hopen
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hg : AnalyticOnNhd ℂ g {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow
        (Or.inl hq0)).mul (differentiableAt_riemannZeta hz) |>.differentiableWithinAt) hopen
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hEq : f =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [hV] with z hz
    dsimp [f, g]
    let φ : ZMod q → ℕ → ℂ := fun v n ↦ ZMod.stdAddChar (v * (n : ZMod q))
    have hL (v : ZMod q) :
        ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (v * x)) z =
          LSeries (φ v) z :=
      ZMod.LFunction_eq_LSeries (fun x : ZMod q ↦ ZMod.stdAddChar (v * x)) hz
    simp_rw [hL]
    rw [← LSeries_sum (f := φ) (S := Finset.univ)
      (fun v _ ↦ ZMod.LSeriesSummable_of_one_lt_re
        (fun x : ZMod q ↦ ZMod.stdAddChar (v * x)) hz)]
    have hsum_char (n : ℕ) :
        (∑ v : ZMod q, ZMod.stdAddChar (v * (n : ZMod q))) =
          (q : ℂ) * (if (n : ZMod q) = 0 then (1 : ℂ) else 0) := by
      have h := AddChar.sum_mulShift (n : ZMod q) (ZMod.isPrimitive_stdAddChar q)
      have hcard : (Fintype.card (ZMod q) : ℂ) = (q : ℂ) := by rw [ZMod.card]
      simpa [AddChar.mulShift_apply, hcard] using h
    have hfun : (∑ v : ZMod q, φ v) =
        (q : ℂ) • fun n : ℕ ↦ if (n : ZMod q) = 0 then (1 : ℂ) else 0 := by
      funext n; simp only [φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsum_char]
    rw [hfun, LSeries_smul,
      ← ZMod.LFunction_eq_LSeries (fun x : ZMod q ↦ if x = 0 then (1 : ℂ) else 0) hz,
      LFunction_indicator_zero]
    rw [← mul_assoc]
    congr 1
    calc (q : ℂ) * (q : ℂ) ^ (-z)
        = (q : ℂ) ^ (1 : ℂ) * (q : ℂ) ^ (-z) := by rw [Complex.cpow_one]
      _ = (q : ℂ) ^ ((1 : ℂ) + (-z)) := (Complex.cpow_add _ _ hq0).symm
      _ = (q : ℂ) ^ (1 - z) := by rw [sub_eq_add_neg]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconn (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ))
    hEq hs

private lemma sum_LFunction_stdAddChar_ne_zero_at_one {q : ℕ} [NeZero q] :
    ∑ v ∈ Finset.univ.erase (0 : ZMod q),
        ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (v * x)) 1 =
      -Complex.log (q : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hF_diff : Differentiable ℂ (fun s : ℂ ↦
      ∑ v ∈ Finset.univ.erase (0 : ZMod q),
        ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (v * x)) s) :=
    Differentiable.fun_sum fun v hv ↦
      ZMod.differentiable_LFunction_of_sum_zero
        (sum_stdAddChar_eq_zero_of_ne_zero (Finset.ne_of_mem_erase hv))
  have hlim1 : Tendsto (fun s : ℂ ↦
      ∑ v ∈ Finset.univ.erase (0 : ZMod q),
        ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (v * x)) s) (𝓝[≠] 1)
      (𝓝 (∑ v ∈ Finset.univ.erase (0 : ZMod q),
        ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (v * x)) 1)) :=
    hF_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hderiv : HasDerivAt (fun s : ℂ ↦ (q : ℂ) ^ (1 - s)) (-Complex.log (q : ℂ)) 1 := by
    have h1 : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) (0 - 1) 1 :=
      (hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))
    have h2 := h1.const_cpow (c := (q : ℂ)) (Or.inl hq0)
    simpa [sub_self, Complex.cpow_zero] using h2
  have hslope : Tendsto (fun s : ℂ ↦ ((q : ℂ) ^ (1 - s) - 1) / (s - 1)) (𝓝[≠] 1)
      (𝓝 (-Complex.log (q : ℂ))) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hderiv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [slope_def_field]
  have hlim2 : Tendsto (fun s : ℂ ↦ ((q : ℂ) ^ (1 - s) - 1) * riemannZeta s) (𝓝[≠] 1)
      (𝓝 (-Complex.log (q : ℂ))) := by
    have hprod := hslope.mul riemannZeta_residue_one
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp [hs1]
  have hEq : (fun s : ℂ ↦ ∑ v ∈ Finset.univ.erase (0 : ZMod q),
      ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (v * x)) s) =ᶠ[𝓝[≠] 1]
      fun s : ℂ ↦ ((q : ℂ) ^ (1 - s) - 1) * riemannZeta s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have htot := sum_LFunction_stdAddChar_of_ne_one (q := q) hs
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))] at htot
    have h0 : ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar ((0 : ZMod q) * x)) s =
        riemannZeta s := by
      simp only [zero_mul, AddChar.map_zero_eq_one]
      exact LFunction_const_one_of_ne_one hs
    rw [h0] at htot
    linear_combination htot
  exact tendsto_nhds_unique hlim1 (hlim2.congr' hEq.symm)

private lemma differentiable_div_sub_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z₀ : ℂ} (hf0 : f z₀ = 0) :
    Differentiable ℂ (fun s : ℂ ↦ if s = z₀ then deriv f z₀ else f s / (s - z₀)) := by
  let Q : ℂ → ℂ := fun s ↦ if s = z₀ then deriv f z₀ else f s / (s - z₀)
  change Differentiable ℂ Q
  rw [← differentiableOn_univ, ← differentiableOn_compl_singleton_and_continuousAt_iff
    (Filter.univ_mem : Set.univ ∈ 𝓝 z₀), continuousAt_iff_punctured_nhds,
    ← Set.compl_eq_univ_sdiff]
  refine ⟨?_, ?_⟩
  · refine DifferentiableOn.congr (f := fun s ↦ f s / (s - z₀))
      (fun z hz ↦ ((hf z).div (differentiableAt_id.sub_const z₀)
        (sub_ne_zero.mpr hz)).differentiableWithinAt)
      (fun z hz ↦ by simp only [Q, mem_compl_iff, mem_singleton_iff] at hz ⊢; simp [hz])
  · have hslope : Tendsto (fun s : ℂ ↦ f s / (s - z₀)) (𝓝[≠] z₀) (𝓝 (deriv f z₀)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp (hf z₀).hasDerivAt).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      simp [slope_def_field, hf0]
    rw [show Q z₀ = deriv f z₀ by simp [Q]]
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [mem_compl_iff, mem_singleton_iff] at hs
    simp [Q, hs]

/-- Entire function extending $s \mapsto L(\mathbf{1}_{\{\cdot = u\}}, s) - q^{-1} / (s - 1)$
across $s = 1$. -/
private noncomputable def indicatorLFunctionReg {q : ℕ} [NeZero q] (u : ZMod q) (s : ℂ) : ℂ :=
  let g : ℂ → ℂ := fun z ↦ (q : ℂ) ^ (-z) - (q : ℂ)⁻¹
  (q : ℂ) ^ (-s) *
      (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle u) s - HurwitzZeta.hurwitzZeta 0 s +
        riemannZeta₀ s) +
    if s = 1 then deriv g 1 else g s / (s - 1)

private lemma differentiable_indicatorLFunctionReg {q : ℕ} [NeZero q] (u : ZMod q) :
    Differentiable ℂ (indicatorLFunctionReg u) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  refine Differentiable.add ?_ ?_
  · exact (differentiable_id.neg.const_cpow (Or.inl hq0)).mul
      ((HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta (ZMod.toAddCircle u) 0).add
        differentiable_riemannZeta₀)
  · exact differentiable_div_sub_of_differentiable
      ((differentiable_id.neg.const_cpow (Or.inl hq0)).sub (differentiable_const _))
      (by simp [Complex.cpow_neg_one])

private lemma LFunction_indicator_eq_add_indicatorLFunctionReg {q : ℕ} [NeZero q] (u : ZMod q)
    {s : ℂ} (hs : s ≠ 1) :
    ZMod.LFunction (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) s =
      (q : ℂ)⁻¹ / (s - 1) + indicatorLFunctionReg u s := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  simp only [ZMod.LFunction, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, indicatorLFunctionReg, hs, HurwitzZeta.hurwitzZeta_zero,
    riemannZeta_eq_inv_sub_add hs]
  field_simp [hs1]
  ring

/-- Entire function extending $s \mapsto E_2(s; q, A) - q^{1 - 2s} \zeta(s)^2$ across $s = 1$
when $A \in (\mathbb{Z}/q\mathbb{Z})^\times$. -/
private noncomputable def estermannPolarRegularPart {q : ℕ} [NeZero q] (A : ZMod q) (s : ℂ) : ℂ :=
  let f₀ : ℂ → ℂ := fun z ↦ 1 - (q : ℂ) ^ (1 - z)
  let Q₁ : ℂ → ℂ := fun z ↦ if z = 1 then deriv f₀ 1 else f₀ z / (z - 1)
  let f₁ : ℂ → ℂ := fun z ↦ (q : ℂ) ^ (-z) * Q₁ z - (q : ℂ)⁻¹ * Complex.log (q : ℂ)
  let Q₂ : ℂ → ℂ := fun z ↦ if z = 1 then deriv f₁ 1 else f₁ z / (z - 1)
  let S_char : ℂ → ℂ := fun z ↦
    (∑ u ∈ Finset.univ.erase (0 : ZMod q),
      ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) z) + Complex.log (q : ℂ)
  let Q_char : ℂ → ℂ := fun z ↦ if z = 1 then deriv S_char 1 else S_char z / (z - 1)
  Q₂ s + 2 * (q : ℂ) ^ (-s) * Q₁ s * riemannZeta₀ s +
    (s - 1) * (q : ℂ) ^ (-s) * Q₁ s * riemannZeta₀ s ^ 2 +
    (q : ℂ)⁻¹ * Q_char s +
    ∑ u ∈ Finset.univ.erase (0 : ZMod q),
      indicatorLFunctionReg u s *
        ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s

private lemma differentiable_estermannPolarRegularPart {q : ℕ} [NeZero q] {A : ZMod q}
    (hA : IsUnit A) :
    Differentiable ℂ (estermannPolarRegularPart A) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  obtain ⟨uA, huA⟩ := hA
  let f₀ : ℂ → ℂ := fun z ↦ 1 - (q : ℂ) ^ (1 - z)
  have hf₀_diff : Differentiable ℂ f₀ :=
    (differentiable_const 1).sub
      (((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow (Or.inl hq0))
  have hf₀_1 : f₀ 1 = 0 := by simp [f₀]
  have hf₀_deriv : HasDerivAt f₀ (Complex.log (q : ℂ)) 1 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - z) (0 - 1) 1 :=
      (hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))
    have h2 : HasDerivAt (fun z : ℂ ↦ (q : ℂ) ^ ((1 : ℂ) - z)) (-Complex.log (q : ℂ)) 1 := by
      have hc := h1.const_cpow (c := (q : ℂ)) (Or.inl hq0)
      simpa [sub_self, Complex.cpow_zero] using hc
    have h3 : HasDerivAt f₀ (0 - -Complex.log (q : ℂ)) 1 :=
      (hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub h2
    simpa using h3
  let Q₁ : ℂ → ℂ := fun z ↦ if z = 1 then deriv f₀ 1 else f₀ z / (z - 1)
  have hQ₁_diff : Differentiable ℂ Q₁ := differentiable_div_sub_of_differentiable hf₀_diff hf₀_1
  have hQ₁_1 : Q₁ 1 = Complex.log (q : ℂ) := by simp [Q₁, hf₀_deriv.deriv]
  let f₁ : ℂ → ℂ := fun z ↦ (q : ℂ) ^ (-z) * Q₁ z - (q : ℂ)⁻¹ * Complex.log (q : ℂ)
  have hf₁_diff : Differentiable ℂ f₁ :=
    ((differentiable_id.neg.const_cpow (Or.inl hq0)).mul hQ₁_diff).sub (differentiable_const _)
  have hf₁_1 : f₁ 1 = 0 := by simp [f₁, hQ₁_1, Complex.cpow_neg_one]
  let Q₂ : ℂ → ℂ := fun z ↦ if z = 1 then deriv f₁ 1 else f₁ z / (z - 1)
  have hQ₂_diff : Differentiable ℂ Q₂ := differentiable_div_sub_of_differentiable hf₁_diff hf₁_1
  have hAu_ne : ∀ u ∈ Finset.univ.erase (0 : ZMod q), A * u ≠ 0 := by
    intro u hu h0
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    rw [← huA] at h0
    exact hu0 ((Units.mul_right_eq_zero uA).mp h0)
  let S_char : ℂ → ℂ := fun z ↦
    (∑ u ∈ Finset.univ.erase (0 : ZMod q),
      ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) z) + Complex.log (q : ℂ)
  have hS_diff : Differentiable ℂ S_char :=
    (Differentiable.fun_sum fun u hu ↦
      ZMod.differentiable_LFunction_of_sum_zero
        (sum_stdAddChar_eq_zero_of_ne_zero (hAu_ne u hu))).add (differentiable_const _)
  have hS_1 : S_char 1 = 0 := by
    dsimp [S_char]
    have hreindex :
        ∑ u ∈ Finset.univ.erase (0 : ZMod q),
          ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) 1 =
        ∑ v ∈ Finset.univ.erase (0 : ZMod q),
          ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (v * x)) 1 := by
      refine Finset.sum_bij (fun u _ ↦ A * u) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
        (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
      · exact Finset.mem_erase.mpr ⟨hAu_ne u hu, Finset.mem_univ _⟩
      · rw [← huA] at h; exact uA.isUnit.mul_left_cancel h
      · refine ⟨(uA⁻¹ : (ZMod q)ˣ) * v, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · exact fun h0 ↦ (Finset.ne_of_mem_erase hv) ((Units.mul_right_eq_zero uA⁻¹).mp h0)
        · rw [← huA, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rw [hreindex, sum_LFunction_stdAddChar_ne_zero_at_one, neg_add_cancel]
  let Q_char : ℂ → ℂ := fun z ↦ if z = 1 then deriv S_char 1 else S_char z / (z - 1)
  have hQ_char_diff : Differentiable ℂ Q_char :=
    differentiable_div_sub_of_differentiable hS_diff hS_1
  have hsum_reg_diff : Differentiable ℂ (fun z ↦
      ∑ u ∈ Finset.univ.erase (0 : ZMod q),
        indicatorLFunctionReg u z *
          ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) z) :=
    Differentiable.fun_sum fun u hu ↦
      (differentiable_indicatorLFunctionReg u).mul
        (ZMod.differentiable_LFunction_of_sum_zero
          (sum_stdAddChar_eq_zero_of_ne_zero (hAu_ne u hu)))
  have hfn : estermannPolarRegularPart A = fun s ↦
      Q₂ s + 2 * (q : ℂ) ^ (-s) * Q₁ s * riemannZeta₀ s +
        (s - 1) * (q : ℂ) ^ (-s) * Q₁ s * riemannZeta₀ s ^ 2 +
        (q : ℂ)⁻¹ * Q_char s +
        ∑ u ∈ Finset.univ.erase (0 : ZMod q),
          indicatorLFunctionReg u s *
            ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s := rfl
  rw [hfn]
  have hqneg : Differentiable ℂ (fun s : ℂ ↦ (q : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (Or.inl hq0)
  exact ((((hQ₂_diff.add
    ((((differentiable_const 2).mul hqneg).mul hQ₁_diff).mul differentiable_riemannZeta₀)).add
    ((((differentiable_id.sub_const 1).mul hqneg).mul hQ₁_diff).mul
      (differentiable_riemannZeta₀.pow 2))).add
    ((differentiable_const (q : ℂ)⁻¹).mul hQ_char_diff)).add hsum_reg_diff)

private lemma estermannZeta_sub_polarPart_eq_regularPart {q : ℕ} [NeZero q] (A : ZMod q)
    {s : ℂ} (hs : s ≠ 1) :
    estermannZeta q A s - (q : ℂ) ^ (1 - 2 * s) * riemannZeta s ^ 2 =
      estermannPolarRegularPart A s := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [estermannZeta_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  have hu0 : ZMod.LFunction (fun x : ZMod q ↦ if x = 0 then (1 : ℂ) else 0) s *
      ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * 0 * x)) s =
        (q : ℂ) ^ (-s) * riemannZeta s ^ 2 := by
    rw [LFunction_indicator_zero]
    simp only [mul_zero, zero_mul, AddChar.map_zero_eq_one, LFunction_const_one_of_ne_one hs]
    ring
  rw [hu0]
  have hpow : (q : ℂ) ^ (1 - 2 * s) = (q : ℂ) ^ (-s) * (q : ℂ) ^ (1 - s) := by
    rw [← Complex.cpow_add _ _ hq0]
    congr 1
    ring
  have hsum_split :
      ∑ u ∈ Finset.univ.erase (0 : ZMod q),
        ZMod.LFunction (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) s *
          ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s =
      (q : ℂ)⁻¹ / (s - 1) *
        (∑ u ∈ Finset.univ.erase (0 : ZMod q),
          ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s) +
      ∑ u ∈ Finset.univ.erase (0 : ZMod q),
        indicatorLFunctionReg u s *
          ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s := by
    calc ∑ u ∈ Finset.univ.erase (0 : ZMod q),
          ZMod.LFunction (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) s *
            ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s
        = ∑ u ∈ Finset.univ.erase (0 : ZMod q),
            ((q : ℂ)⁻¹ / (s - 1) *
              ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s +
            indicatorLFunctionReg u s *
              ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [LFunction_indicator_eq_add_indicatorLFunctionReg u hs, add_mul]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hpow, hsum_split, riemannZeta_eq_inv_sub_add hs]
  simp only [estermannPolarRegularPart, hs, ↓reduceIte]
  field_simp [hs1]
  ring

/-- **Polar decomposition of Estermann's zeta function at $s = 1$**: for every $q \ge 1$ and unit
$A \in (\mathbb{Z}/q\mathbb{Z})^\times$, the difference
$E_2(s; q, A) - q^{1 - 2s} \zeta(s)^2$ has a finite limit as $s \to 1$. -/
theorem tendsto_estermannZeta_sub_polarPart {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A) :
    ∃ L : ℂ,
      Tendsto (fun s : ℂ ↦ estermannZeta q A s - (q : ℂ) ^ (1 - 2 * s) * riemannZeta s ^ 2)
        (𝓝[≠] 1) (𝓝 L) := by
  refine ⟨estermannPolarRegularPart A 1, ?_⟩
  have hcont := (differentiable_estermannPolarRegularPart hA).continuous.continuousAt (x := 1)
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (estermannZeta_sub_polarPart_eq_regularPart A hs).symm

/-- Analytic cofactor of $(s - 1)^2 E_2(s; q, A)$ around $s = 1$:
$G(s) = q^{1 - 2s} \zeta_1(s)^2 + (s - 1)^2 R(s; q, A)$, where $\zeta_1(s) = (s - 1)\zeta(s)$. -/
private noncomputable def estermannPoleCofactor {q : ℕ} [NeZero q] (A : ZMod q) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (1 - 2 * s) * riemannZeta₁ s ^ 2 + (s - 1) ^ 2 * estermannPolarRegularPart A s

private lemma differentiable_estermannPoleCofactor {q : ℕ} [NeZero q] {A : ZMod q}
    (hA : IsUnit A) :
    Differentiable ℂ (estermannPoleCofactor A) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hfn : estermannPoleCofactor A = fun s ↦
      (q : ℂ) ^ (1 - 2 * s) * riemannZeta₁ s ^ 2 +
        (s - 1) ^ 2 * estermannPolarRegularPart A s := rfl
  rw [hfn]
  exact ((((differentiable_const (1 : ℂ)).sub
    ((differentiable_const (2 : ℂ)).mul differentiable_id)).const_cpow (Or.inl hq0)).mul
    (differentiable_riemannZeta₁.pow 2)).add
    (((differentiable_id.sub_const 1).pow 2).mul (differentiable_estermannPolarRegularPart hA))

private lemma sub_one_sq_mul_estermannZeta_eq_cofactor {q : ℕ} [NeZero q] (A : ZMod q)
    {s : ℂ} (hs : s ≠ 1) :
    (s - 1) ^ 2 * estermannZeta q A s = estermannPoleCofactor A s := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hreg := estermannZeta_sub_polarPart_eq_regularPart A hs
  have hest : estermannZeta q A s =
      (q : ℂ) ^ (1 - 2 * s) * riemannZeta s ^ 2 + estermannPolarRegularPart A s := by
    linear_combination hreg
  rw [hest, riemannZeta_eq_inv_sub_mul hs, estermannPoleCofactor]
  field_simp [hs1]

private lemma estermannPoleCofactor_one {q : ℕ} [NeZero q] (A : ZMod q) :
    estermannPoleCofactor A 1 = (q : ℂ)⁻¹ := by
  rw [estermannPoleCofactor, riemannZeta₁_one, show (1 : ℂ) - 2 * 1 = -1 by ring,
    Complex.cpow_neg_one]
  ring

/-- For every $q \ge 1$ and unit $A \in (\mathbb{Z}/q\mathbb{Z})^\times$, Estermann's zeta
function is meromorphic at $s = 1$. -/
theorem meromorphicAt_estermannZeta_one {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A) :
    MeromorphicAt (estermannZeta q A) 1 := by
  refine MeromorphicAt.congr ?_ (f := fun s ↦ estermannPoleCofactor A s / (s - 1) ^ 2) ?_
  · exact ((differentiable_estermannPoleCofactor hA).analyticAt 1).meromorphicAt.div
      (((differentiable_id.sub_const 1).pow 2).analyticAt 1).meromorphicAt
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : (s - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hs)
    rw [← sub_one_sq_mul_estermannZeta_eq_cofactor A hs, mul_div_cancel_left₀ _ hs1]

/-- For every $q \ge 1$ and unit $A \in (\mathbb{Z}/q\mathbb{Z})^\times$, Estermann's zeta
function has a double pole at $s = 1$ with leading coefficient $q^{-1}$. -/
theorem tendsto_sub_one_sq_mul_estermannZeta {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A) :
    Tendsto (fun s : ℂ ↦ (s - 1) ^ 2 * estermannZeta q A s) (𝓝[≠] 1) (𝓝 ((q : ℂ)⁻¹)) := by
  rw [← estermannPoleCofactor_one A]
  refine (((differentiable_estermannPoleCofactor hA).continuous.continuousAt
    (x := 1)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (sub_one_sq_mul_estermannZeta_eq_cofactor A hs).symm

/-- For every $q \ge 1$ and unit $A \in (\mathbb{Z}/q\mathbb{Z})^\times$, the residue of
Estermann's zeta function at $s = 1$ is $2 q^{-1} (\gamma - \log q)$. -/
theorem residue_estermannZeta_one {q : ℕ} [NeZero q] {A : ZMod q} (hA : IsUnit A) :
    TauCeti.Contour.residue (estermannZeta q A) 1 =
      2 * (q : ℂ)⁻¹ * ((Real.eulerMascheroniConstant : ℂ) - Complex.log (q : ℂ)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hEq : (fun s : ℂ ↦ (s - 1) ^ 2 • estermannZeta q A s) =ᶠ[𝓝[≠] 1]
      estermannPoleCofactor A := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [smul_eq_mul] using sub_one_sq_mul_estermannZeta_eq_cofactor A hs
  have hres := TauCeti.Contour.residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul
    (m := 2) (by norm_num) ((differentiable_estermannPoleCofactor hA).analyticAt 1) hEq
  have hm : (2 - 1 : ℕ) = 1 := rfl
  rw [hm, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedDeriv_one] at hres
  rw [hres]
  have hd1 : HasDerivAt (fun s : ℂ ↦ (q : ℂ) ^ (1 - 2 * s))
      (-2 * (q : ℂ)⁻¹ * Complex.log (q : ℂ)) 1 := by
    have hlin : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - 2 * s) (0 - 2 * 1) 1 :=
      (hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub ((hasDerivAt_id (1 : ℂ)).const_mul 2)
    have hc := hlin.const_cpow (c := (q : ℂ)) (Or.inl hq0)
    have hpow1 : (q : ℂ) ^ ((1 : ℂ) - 2 * 1) = (q : ℂ)⁻¹ := by
      rw [show (1 : ℂ) - 2 * 1 = -1 by ring, Complex.cpow_neg_one]
    refine hc.congr_deriv ?_
    rw [hpow1]
    ring
  have hd2 : HasDerivAt (fun s : ℂ ↦ riemannZeta₁ s ^ 2)
      (2 * (Real.eulerMascheroniConstant : ℂ)) 1 := by
    have hz : HasDerivAt riemannZeta₁ (Real.eulerMascheroniConstant : ℂ) 1 := by
      rw [← deriv_riemannZeta₁_one]
      exact (differentiable_riemannZeta₁ 1).hasDerivAt
    refine (hz.mul hz).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ sq (riemannZeta₁ s)) |>.congr_deriv ?_
    rw [riemannZeta₁_one]; ring
  have hd3 : HasDerivAt (fun s : ℂ ↦ (s - 1) ^ 2 * estermannPolarRegularPart A s) 0 1 := by
    have hlin : HasDerivAt (fun s : ℂ ↦ s - 1) 1 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)
    have hsub : HasDerivAt (fun s : ℂ ↦ (s - 1) ^ 2) 0 1 := by
      refine (hlin.mul hlin).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ sq (s - 1)) |>.congr_deriv ?_
      ring
    refine (hsub.mul ((differentiable_estermannPolarRegularPart hA 1).hasDerivAt)).congr_deriv ?_
    ring
  have htot : HasDerivAt (estermannPoleCofactor A)
      (2 * (q : ℂ)⁻¹ * ((Real.eulerMascheroniConstant : ℂ) - Complex.log (q : ℂ))) 1 := by
    have h := (hd1.mul hd2).add hd3
    have hval : (q : ℂ) ^ ((1 : ℂ) - 2 * 1) = (q : ℂ)⁻¹ := by
      rw [show (1 : ℂ) - 2 * 1 = -1 by ring, Complex.cpow_neg_one]
    refine h.congr_deriv ?_
    rw [hval, riemannZeta₁_one]
    ring
  exact htot.deriv

/-! ### 5. Vertical-Strip Growth and Finite Order -/

private lemma exists_norm_LFunction_le_of_half_le_re {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ)
    {B : ℝ} (hB : (1 / 2 : ℝ) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B → 1 ≤ |s.im| →
      ‖ZMod.LFunction Φ s‖ ≤ C * (1 + |s.im|) := by
  let f : ℕ → ℂ := fun n ↦ Φ (n : ZMod q)
  let κ : ℂ := (∑ j : ZMod q, Φ j) / (q : ℂ)
  let g : ℕ → ℂ := f - κ • (1 : ℕ → ℂ)
  have hq_pos : 0 < q := NeZero.pos q
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hg_per : ∀ m : ℕ, ∑ k ∈ Finset.Icc (m * q + 1) ((m + 1) * q), g k = 0 := by
    intro m
    have hbij : ∑ k ∈ Finset.Icc (m * q + 1) ((m + 1) * q), Φ (k : ZMod q) =
        ∑ j : ZMod q, Φ j := by
      refine Finset.sum_bij (fun k _ ↦ (k : ZMod q)) (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun j _ ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc, add_mul, one_mul] at hk₁ hk₂
        have hdvd : (q : ℤ) ∣ (k₂ : ℤ) - (k₁ : ℤ) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub k₁ k₂ q).mp (by exact_mod_cast heq)
        rcases hdvd with ⟨d, hd⟩
        have hk₁_lo : ((m * q + 1 : ℕ) : ℤ) ≤ k₁ := by exact_mod_cast hk₁.1
        have hk₁_hi : (k₁ : ℤ) ≤ ((m * q + q : ℕ) : ℤ) := by exact_mod_cast hk₁.2
        have hk₂_lo : ((m * q + 1 : ℕ) : ℤ) ≤ k₂ := by exact_mod_cast hk₂.1
        have hk₂_hi : (k₂ : ℤ) ≤ ((m * q + q : ℕ) : ℤ) := by exact_mod_cast hk₂.2
        push_cast at hk₁_lo hk₁_hi hk₂_lo hk₂_hi
        have hlt : |(k₂ : ℤ) - (k₁ : ℤ)| < (q : ℤ) := by
          rw [abs_lt]; constructor <;> linarith
        rw [hd, abs_mul, abs_of_pos (Nat.cast_pos.mpr hq_pos)] at hlt
        have hd0 : |d| < 1 := by nlinarith [abs_nonneg d]
        have hd_eq : d = 0 := Int.abs_lt_one_iff.mp hd0
        rw [hd_eq, mul_zero, sub_eq_zero] at hd
        exact Int.ofNat.inj hd.symm
      · refine ⟨m * q + (j + (-1 : ZMod q)).val + 1,
          Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
        · have hv := ZMod.val_lt (j + (-1 : ZMod q))
          rw [add_mul, one_mul]
          omega
        · push_cast
          simp
    have hcard : (Finset.Icc (m * q + 1) ((m + 1) * q)).card = q := by
      rw [Nat.card_Icc, add_mul, one_mul]; omega
    simp only [g, f, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hbij]
    dsimp [κ]
    rw [mul_div_cancel₀ _ hq0, sub_self]
  let Mg : ℝ := (q : ℝ) * ∑ j : ZMod q, ‖Φ j - κ‖
  have hMg_nonneg : 0 ≤ Mg :=
    mul_nonneg (Nat.cast_nonneg q) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hg_sum_le : ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, g k‖ ≤ Mg := by
    intro n
    let m : ℕ := n / q
    have hm_le : m * q ≤ n := Nat.div_mul_le_self n q
    have hn_lt : n < (m + 1) * q := by
      rw [add_mul, one_mul, mul_comm]
      exact Nat.lt_mul_div_succ n hq_pos
    have hsplit : Finset.Icc 1 n =
        Finset.Icc 1 (m * q) ∪ Finset.Icc (m * q + 1) n := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (m * q)) (Finset.Icc (m * q + 1) n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    have hzero_prefix : ∑ k ∈ Finset.Icc 1 (m * q), g k = 0 := by
      induction m with
      | zero => simp
      | succ d ih =>
        have hsp : Finset.Icc 1 ((d + 1) * q) =
            Finset.Icc 1 (d * q) ∪ Finset.Icc (d * q + 1) ((d + 1) * q) := by
          ext k
          simp only [Finset.mem_union, Finset.mem_Icc, add_mul, one_mul]
          omega
        have hdj : Disjoint (Finset.Icc 1 (d * q)) (Finset.Icc (d * q + 1) ((d + 1) * q)) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          rw [Finset.mem_Icc] at hk1 hk2
          omega
        rw [hsp, Finset.sum_union hdj, ih, zero_add, hg_per d]
    rw [hsplit, Finset.sum_union hdisj, hzero_prefix, zero_add]
    have hterm_le : ∀ k : ℕ, ‖g k‖ ≤ ∑ j : ZMod q, ‖Φ j - κ‖ := fun k ↦ by
      have hgk : g k = Φ (k : ZMod q) - κ := by simp [g, f]
      rw [hgk]
      exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (Φ j - κ)) (Finset.mem_univ _)
    have hcard_rem : (Finset.Icc (m * q + 1) n).card ≤ q := by
      rw [Nat.card_Icc]
      rw [add_mul, one_mul] at hn_lt
      omega
    calc ‖∑ k ∈ Finset.Icc (m * q + 1) n, g k‖
        ≤ ∑ k ∈ Finset.Icc (m * q + 1) n, ‖g k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc (m * q + 1) n, ∑ j : ZMod q, ‖Φ j - κ‖ :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = ((Finset.Icc (m * q + 1) n).card : ℝ) * ∑ j : ZMod q, ‖Φ j - κ‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * ∑ j : ZMod q, ‖Φ j - κ‖ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_rem)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hg_O : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, g k) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) :=
    Asymptotics.isBigO_iff.mpr ⟨Mg, Eventually.of_forall fun n ↦ by simpa using hg_sum_le n⟩
  let G_int : ℂ → ℂ := fun z ↦
    z * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * (t : ℂ) ^ (-(z + 1))
  have hU_open : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hU_conn : IsPreconnected {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
    let S₁ : Set ℂ := {z : ℂ | 1 < z.re}
    let S₂ : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
    let S₃ : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0}
    let S₄ : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}
    have h1 : IsPreconnected S₁ := (convex_halfSpace_re_gt 1).isPreconnected
    have h2 : IsPreconnected S₂ :=
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have h3 : IsPreconnected S₃ :=
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
    have h4 : IsPreconnected S₄ :=
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
    have h12 : IsPreconnected (S₁ ∪ S₂) :=
      h1.union (2 + Complex.I) (by simp [S₁]) (by simp [S₂]) h2
    have h123 : IsPreconnected ((S₁ ∪ S₂) ∪ S₃) :=
      h12.union (2 - Complex.I) (Or.inl (by simp [S₁])) (by simp [S₃]) h3
    have h1234 : IsPreconnected (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) :=
      h123.union ((1 / 2 : ℂ) + Complex.I)
        (Or.inl (Or.inr (by simp [S₂])))
        (by simp [S₄]; norm_num) h4
    have heq_set : (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) = {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
      ext z
      simp only [S₁, S₂, S₃, S₄, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (((hz | ⟨hz, _⟩) | ⟨hz, _⟩) | ⟨hz, hlt⟩)
        · exact ⟨zero_lt_one.trans hz, fun h ↦ by subst h; simp at hz⟩
        · exact ⟨hz, fun h ↦ by subst h; simp at *⟩
        · exact ⟨hz, fun h ↦ by subst h; simp at *⟩
        · exact ⟨hz, fun h ↦ by subst h; simp at hlt⟩
      · rintro ⟨hz0, hzne⟩
        rcases lt_trichotomy z.re 1 with hlt | hre1 | hgt
        · exact Or.inr ⟨hz0, hlt⟩
        · rcases lt_trichotomy z.im 0 with him_lt | him0 | him_gt
          · exact Or.inl (Or.inr ⟨hz0, him_lt⟩)
          · exfalso; apply hzne; apply Complex.ext <;> simp [hre1, him0]
          · exact Or.inl (Or.inl (Or.inr ⟨hz0, him_gt⟩))
        · exact Or.inl (Or.inl (Or.inl hgt))
    rwa [← heq_set]
  have hL_an : AnalyticOnNhd ℂ (ZMod.LFunction Φ) {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (ZMod.differentiableAt_LFunction Φ z (Or.inl hz.2)).differentiableWithinAt)
      hU_open
  have hR_an : AnalyticOnNhd ℂ (fun z ↦ G_int z + κ * riemannZeta z)
      {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU_open
    have hdG := (TauCeti.LSeries.differentiableOn_mul_integral_of_isBigO g hg_O z
      (by simpa using hz.1)).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1)
    exact (hdG.add ((differentiableAt_riemannZeta hz.2).const_mul κ)).differentiableWithinAt
  have hEq2 : ZMod.LFunction Φ =ᶠ[𝓝 (2 : ℂ)] fun z ↦ G_int z + κ * riemannZeta z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hsum_f : LSeriesSummable f z := ZMod.LSeriesSummable_of_one_lt_re Φ hz
    have hsum_1 : LSeriesSummable (κ • (1 : ℕ → ℂ)) z :=
      (LSeriesSummable_one_iff.mpr hz).smul κ
    have hG_eq : G_int z = LSeries g z :=
      (LSeries_eq_mul_integral g le_rfl (zero_lt_one.trans hz) (hsum_f.sub hsum_1) hg_O).symm
    rw [ZMod.LFunction_eq_LSeries Φ hz, hG_eq]
    have hL_sub : LSeries g z = LSeries f z - κ * riemannZeta z := by
      rw [LSeries_sub hsum_f hsum_1, LSeries_smul, LSeries_one_eq_riemannZeta hz]
    rw [hL_sub]
    ring
  have hident : ∀ s : ℂ, 0 < s.re → s ≠ 1 →
      ZMod.LFunction Φ s = G_int s + κ * riemannZeta s := fun s hs0 hs1 ↦
    hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_conn
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re ∧ z ≠ 1}) hEq2 ⟨hs0, hs1⟩
  refine ⟨2 * Mg * (B + 1) + ‖κ‖ * (4 + 2 * B) + 1, by positivity,
    fun s hs_lo hs_hi him ↦ ?_⟩
  have hs_pos : 0 < s.re := by linarith
  have hs_ne_one : s ≠ 1 := fun h ↦ by
    rw [h, one_im, abs_zero] at him
    linarith
  rw [hident s hs_pos hs_ne_one]
  have hG_bd : ‖G_int s‖ ≤ Mg * ‖s‖ / s.re :=
    TauCeti.LSeries.norm_mul_integral_le_of_bound g hg_sum_le hs_pos
  have hnorm_s : ‖s‖ ≤ (B + 1) * (1 + |s.im|) := by
    have htri := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs_pos] at htri
    nlinarith [abs_nonneg s.im]
  have hG_bd2 : ‖G_int s‖ ≤ 2 * Mg * (B + 1) * (1 + |s.im|) := by
    calc ‖G_int s‖ ≤ Mg * ‖s‖ / s.re := hG_bd
      _ ≤ Mg * ((B + 1) * (1 + |s.im|)) / (1 / 2) :=
          div_le_div₀ (by positivity) (by gcongr) (by norm_num) hs_lo
      _ = 2 * Mg * (B + 1) * (1 + |s.im|) := by ring
  have hζ_bd : ‖riemannZeta s‖ ≤ (4 + 2 * B) * (1 + |s.im|) := by
    have h := RiemannZeta.norm_riemannZeta_le_of_half_le_re hs_lo him
    nlinarith [abs_nonneg s.im]
  calc ‖G_int s + κ * riemannZeta s‖
      ≤ ‖G_int s‖ + ‖κ‖ * ‖riemannZeta s‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 2 * Mg * (B + 1) * (1 + |s.im|) + ‖κ‖ * ((4 + 2 * B) * (1 + |s.im|)) := by gcongr
    _ ≤ (2 * Mg * (B + 1) + ‖κ‖ * (4 + 2 * B) + 1) * (1 + |s.im|) := by
        nlinarith [abs_nonneg s.im]

private lemma exists_norm_LFunction_le_on_strip {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ) (a b : ℝ) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖ZMod.LFunction Φ s‖ ≤ C * (1 + |s.im|) ^ K := by
  set B : ℝ := max (1 / 2) (max b (1 - a))
  have hB : (1 / 2 : ℝ) ≤ B := le_max_left _ _
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_norm_LFunction_le_of_half_le_re Φ hB
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_norm_LFunction_le_of_half_le_re (ZMod.dft Φ) hB
  obtain ⟨C₃, hC₃, hbd₃⟩ :=
    exists_norm_LFunction_le_of_half_le_re (ZMod.dft fun x ↦ Φ (-x)) hB
  obtain ⟨_, c₂, _, hc₂, hst⟩ :=
    RiemannZeta.exists_stirling_bounds_on_strip (B := B) (by linarith)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  set C_q : ℝ := max ((q : ℝ) ^ (-1 / 2 : ℝ)) ((q : ℝ) ^ (B - 1))
  have hCq_pos : 0 < C_q := lt_max_of_lt_left (Real.rpow_pos_of_pos hq_pos _)
  set C₀ : ℝ := max C₁ (C_q * c₂ * (C₂ + C₃))
  set K₀ : ℝ := B + 1 / 2
  have hK₀_nonneg : 0 ≤ K₀ := by dsimp [K₀]; linarith
  refine ⟨C₀, K₀, lt_max_of_lt_left hC₁, hK₀_nonneg, fun s hsa hsb him ↦ ?_⟩
  have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  rcases le_or_gt (1 / 2 : ℝ) s.re with hge | hlt
  · have hsb' : s.re ≤ B := hsb.trans ((le_max_left _ _).trans (le_max_right _ _))
    calc ‖ZMod.LFunction Φ s‖
        ≤ C₁ * (1 + |s.im|) ^ (1 : ℝ) := by
          rw [Real.rpow_one]; exact hbd₁ s hge hsb' him
      _ ≤ C₀ * (1 + |s.im|) ^ K₀ := by
          gcongr
          · exact le_max_left _ _
          · dsimp [K₀]; linarith
  · set w : ℂ := 1 - s
    have hw_lo : (1 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
    have hw_hi : w.re ≤ B := by
      simp only [w, sub_re, one_re]
      exact (by linarith : 1 - s.re ≤ 1 - a).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hw_im : |w.im| = |s.im| := by simp [w]
    have hw_him : 1 ≤ |w.im| := by rwa [hw_im]
    have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h ↦ by
      have := congrArg Complex.re h
      simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne_one : w ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h
      simp only [w, sub_im, one_im, zero_sub, neg_eq_zero] at this
      rw [this, abs_zero] at him
      linarith
    have hfe := ZMod.LFunction_one_sub Φ hw_not_neg (Or.inr hw_ne_one)
    rw [show 1 - w = s by ring] at hfe
    rw [hfe, norm_mul, norm_mul, norm_mul]
    have hq_bd : ‖(q : ℂ) ^ (w - 1)‖ ≤ C_q := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
      simp only [sub_re, one_re]
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
      exact (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : w.re - 1 ≤ B - 1)).trans
        (le_max_right _ _)
    have h2pi_bd : ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ ≤ 1 := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
    have hGamma_bd := (hst w (by linarith) hw_hi).2
    have hexp_pos : ‖Complex.exp ((Real.pi : ℂ) * Complex.I * w / 2)‖ ≤
        Real.exp (Real.pi * |w.im| / 2) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : ((Real.pi : ℂ) * Complex.I * w / 2).re = -Real.pi * w.im / 2 := by
        simp [Complex.mul_re, Complex.div_ofNat_re]
      rw [hre]
      have : -w.im ≤ |w.im| := neg_le_abs w.im
      nlinarith [Real.pi_pos]
    have hexp_neg : ‖Complex.exp (-(Real.pi : ℂ) * Complex.I * w / 2)‖ ≤
        Real.exp (Real.pi * |w.im| / 2) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-(Real.pi : ℂ) * Complex.I * w / 2).re = Real.pi * w.im / 2 := by
        simp [Complex.mul_re, Complex.div_ofNat_re]
      rw [hre]
      have : w.im ≤ |w.im| := le_abs_self w.im
      nlinarith [Real.pi_pos]
    have hsum_bd :
        ‖Complex.exp ((Real.pi : ℂ) * Complex.I * w / 2) * ZMod.LFunction (ZMod.dft Φ) w +
          Complex.exp (-(Real.pi : ℂ) * Complex.I * w / 2) *
            ZMod.LFunction (ZMod.dft fun x ↦ Φ (-x)) w‖ ≤
          Real.exp (Real.pi * |w.im| / 2) * ((C₂ + C₃) * (1 + |w.im|)) := by
      calc ‖Complex.exp ((Real.pi : ℂ) * Complex.I * w / 2) * ZMod.LFunction (ZMod.dft Φ) w +
              Complex.exp (-(Real.pi : ℂ) * Complex.I * w / 2) *
                ZMod.LFunction (ZMod.dft fun x ↦ Φ (-x)) w‖
          ≤ ‖Complex.exp ((Real.pi : ℂ) * Complex.I * w / 2)‖ *
              ‖ZMod.LFunction (ZMod.dft Φ) w‖ +
            ‖Complex.exp (-(Real.pi : ℂ) * Complex.I * w / 2)‖ *
              ‖ZMod.LFunction (ZMod.dft fun x ↦ Φ (-x)) w‖ := by
            rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
        _ ≤ Real.exp (Real.pi * |w.im| / 2) * (C₂ * (1 + |w.im|)) +
            Real.exp (Real.pi * |w.im| / 2) * (C₃ * (1 + |w.im|)) := by
            gcongr
            · exact hbd₂ w hw_lo hw_hi hw_him
            · exact hbd₃ w hw_lo hw_hi hw_him
        _ = Real.exp (Real.pi * |w.im| / 2) * ((C₂ + C₃) * (1 + |w.im|)) := by ring
    calc ‖(q : ℂ) ^ (w - 1)‖ * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ *
          ‖Complex.exp ((Real.pi : ℂ) * Complex.I * w / 2) * ZMod.LFunction (ZMod.dft Φ) w +
            Complex.exp (-(Real.pi : ℂ) * Complex.I * w / 2) *
              ZMod.LFunction (ZMod.dft fun x ↦ Φ (-x)) w‖
        ≤ C_q * 1 * (c₂ * (1 + |w.im|) ^ (w.re - 1 / 2) * Real.exp (-Real.pi * |w.im| / 2)) *
            (Real.exp (Real.pi * |w.im| / 2) * ((C₂ + C₃) * (1 + |w.im|))) := by
          gcongr
      _ = (C_q * c₂ * (C₂ + C₃)) *
            ((1 + |w.im|) ^ (w.re - 1 / 2) * (1 + |w.im|)) *
            (Real.exp (-Real.pi * |w.im| / 2) * Real.exp (Real.pi * |w.im| / 2)) := by ring
      _ = (C_q * c₂ * (C₂ + C₃)) * (1 + |s.im|) ^ (w.re + 1 / 2) := by
          rw [← Real.exp_add, show -Real.pi * |w.im| / 2 + Real.pi * |w.im| / 2 = 0 by ring,
            Real.exp_zero, mul_one, hw_im,
            show w.re + 1 / 2 = (w.re - 1 / 2) + 1 by ring,
            Real.rpow_add (by positivity), Real.rpow_one]
      _ ≤ C₀ * (1 + |s.im|) ^ K₀ := by
          gcongr
          · exact le_max_right _ _
          · dsimp [K₀]; linarith

/-- **Polynomial growth on vertical strips**: for every $q \ge 1$, $A \in \mathbb{Z}/q\mathbb{Z}$,
and vertical strip $a \le \mathrm{Re}(s) \le b$, there exist $C > 0$ and $K \ge 0$ such that
$\|E_2(s; q, A)\| \le C (1 + |\mathrm{Im}(s)|)^K$ whenever $a \le \mathrm{Re}(s) \le b$ and
$1 \le |\mathrm{Im}(s)|$. -/
theorem exists_norm_estermannZeta_le_on_strip (q : ℕ) [NeZero q] (A : ZMod q) (a b : ℝ) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖estermannZeta q A s‖ ≤ C * (1 + |s.im|) ^ K := by
  classical
  have hterm (u : ZMod q) :
      ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
        ‖ZMod.LFunction (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) s *
          ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s‖ ≤
            C * (1 + |s.im|) ^ K := by
    obtain ⟨C₁, K₁, hC₁, hK₁, h₁⟩ :=
      exists_norm_LFunction_le_on_strip (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) a b
    obtain ⟨C₂, K₂, hC₂, hK₂, h₂⟩ :=
      exists_norm_LFunction_le_on_strip (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) a b
    refine ⟨C₁ * C₂, K₁ + K₂, mul_pos hC₁ hC₂, add_nonneg hK₁ hK₂, fun s hsa hsb him ↦ ?_⟩
    rw [norm_mul]
    calc ‖ZMod.LFunction (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) s‖ *
          ‖ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s‖
        ≤ (C₁ * (1 + |s.im|) ^ K₁) * (C₂ * (1 + |s.im|) ^ K₂) :=
          mul_le_mul (h₁ s hsa hsb him) (h₂ s hsa hsb him) (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂) * (1 + |s.im|) ^ (K₁ + K₂) := by
          rw [Real.rpow_add (by positivity)]; ring
  choose Cu Ku hCu hKu hbd using hterm
  let C_tot : ℝ := ∑ u : ZMod q, Cu u
  let K_tot : ℝ := Finset.univ.sup' Finset.univ_nonempty Ku
  have hC_pos : 0 < C_tot :=
    Finset.sum_pos (fun u _ ↦ hCu u) Finset.univ_nonempty
  have hK_nonneg : 0 ≤ K_tot :=
    (hKu 0).trans (Finset.le_sup' Ku (Finset.mem_univ 0))
  refine ⟨C_tot, K_tot, hC_pos, hK_nonneg, fun s hsa hsb him ↦ ?_⟩
  rw [estermannZeta_def]
  calc ‖∑ u : ZMod q,
        ZMod.LFunction (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) s *
          ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s‖
      ≤ ∑ u : ZMod q,
          ‖ZMod.LFunction (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) s *
            ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s‖ :=
        norm_sum_le _ _
    _ ≤ ∑ u : ZMod q, Cu u * (1 + |s.im|) ^ K_tot := by
        refine Finset.sum_le_sum fun u _ ↦ (hbd u s hsa hsb him).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im])
            (Finset.le_sup' Ku (Finset.mem_univ u)))
          (hCu u).le
    _ = C_tot * (1 + |s.im|) ^ K_tot := by rw [← Finset.sum_mul]

private lemma exists_exp_bound_on_Ioi_one {g : ℝ → ℝ} {g₀ p : ℝ}
    (hcont : ContinuousOn g (Set.Ioi 0))
    (hbigO : (fun u ↦ g u - g₀) =O[atTop] fun u ↦ Real.exp (-p * u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Ioi (1 : ℝ),
      ‖(g u : ℂ) - (g₀ : ℂ)‖ ≤ C * Real.exp (-p * u ^ (1 : ℝ)) := by
  obtain ⟨C₀, hR⟩ := Asymptotics.isBigO_iff.mp hbigO
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hR
  have hsub : Set.Icc (1 : ℝ) (max 1 R₀) ⊆ Set.Ioi 0 := fun _ hu ↦ lt_of_lt_of_le zero_lt_one hu.1
  have hcont_sub : ContinuousOn (fun u ↦ |g u - g₀| * Real.exp (p * u)) (Set.Icc 1 (max 1 R₀)) :=
    ((hcont.mono hsub).sub continuousOn_const).abs.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_sub
  refine ⟨max 0 (max C₀ M), le_max_left _ _, fun u hu ↦ ?_⟩
  have hu1 : 1 < u := hu
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one]
  by_cases huR : u ≤ max 1 R₀
  · have hbd : ‖|g u - g₀| * Real.exp (p * u)‖ ≤ M := hM u ⟨hu1.le, huR⟩
    rw [Real.norm_eq_abs] at hbd
    have hleM : |g u - g₀| * Real.exp (p * u) ≤ max 0 (max C₀ M) :=
      ((le_abs_self _).trans hbd).trans ((le_max_right C₀ M).trans (le_max_right 0 _))
    have hexp : Real.exp (p * u) * Real.exp (-p * u) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc |g u - g₀| = (|g u - g₀| * Real.exp (p * u)) * Real.exp (-p * u) := by
          rw [mul_assoc, hexp, mul_one]
      _ ≤ max 0 (max C₀ M) * Real.exp (-p * u) :=
          mul_le_mul_of_nonneg_right hleM (Real.exp_pos _).le
  · have h1 := hR₀ u ((le_max_right 1 R₀).trans (le_of_not_ge huR))
    simp only [Real.norm_eq_abs, Real.abs_exp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ M).trans (le_max_right 0 _)) (Real.exp_pos _).le)

private lemma orderLE_completedHurwitzZetaEven₀ (a : UnitAddCircle) :
    TauCeti.OrderLE (HurwitzZeta.completedHurwitzZetaEven₀ a) 1 := by
  obtain ⟨p₁, hp₁, hb₁⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub a
  obtain ⟨p₂, hp₂, hb₂⟩ := HurwitzZeta.isBigO_atTop_cosKernel_sub a
  obtain ⟨C₁, hC₁, hf⟩ := exists_exp_bound_on_Ioi_one (HurwitzZeta.continuousOn_evenKernel a) hb₁
  obtain ⟨C₂, hC₂, hg⟩ := exists_exp_bound_on_Ioi_one (HurwitzZeta.continuousOn_cosKernel a) hb₂
  have hΛ₀ : TauCeti.OrderLE (HurwitzZeta.hurwitzEvenFEPair a).Λ₀ 1 := by
    refine (HurwitzZeta.hurwitzEvenFEPair a).orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow
      hC₁ hp₁ zero_lt_one hC₂ hp₂ zero_lt_one (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have h0 : ((if a = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) = if a = 0 then 1 else 0 := by
        split_ifs <;> simp
      simpa only [HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply, h0] using hf u hu
    · simpa only [HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply, Complex.ofReal_one]
        using hg u hu
  have heq : HurwitzZeta.completedHurwitzZetaEven₀ a =
      fun s ↦ (1 / 2 : ℂ) * (HurwitzZeta.hurwitzEvenFEPair a).Λ₀ ((1 / 2 : ℂ) * s + 0) := by
    funext s
    simp only [HurwitzZeta.completedHurwitzZetaEven₀]
    rw [show s / 2 = (1 / 2 : ℂ) * s + 0 by ring]
    ring
  rw [heq]
  exact (hΛ₀.comp_mul_add (1 / 2) 0).const_mul (1 / 2)

private lemma orderLE_completedHurwitzZetaOdd (a : UnitAddCircle) :
    TauCeti.OrderLE (HurwitzZeta.completedHurwitzZetaOdd a) 1 := by
  obtain ⟨p₁, hp₁, hb₁⟩ := HurwitzZeta.isBigO_atTop_oddKernel a
  obtain ⟨p₂, hp₂, hb₂⟩ := HurwitzZeta.isBigO_atTop_sinKernel a
  have hb₁' : (fun u ↦ HurwitzZeta.oddKernel a u - 0) =O[atTop] fun u ↦ Real.exp (-p₁ * u) := by
    simpa using hb₁
  have hb₂' : (fun u ↦ HurwitzZeta.sinKernel a u - 0) =O[atTop] fun u ↦ Real.exp (-p₂ * u) := by
    simpa using hb₂
  obtain ⟨C₁, hC₁, hf⟩ := exists_exp_bound_on_Ioi_one (HurwitzZeta.continuousOn_oddKernel a) hb₁'
  obtain ⟨C₂, hC₂, hg⟩ := exists_exp_bound_on_Ioi_one (HurwitzZeta.continuousOn_sinKernel a) hb₂'
  have hΛ₀ : TauCeti.OrderLE (HurwitzZeta.hurwitzOddFEPair a).Λ₀ 1 := by
    refine (HurwitzZeta.hurwitzOddFEPair a).orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow
      hC₁ hp₁ zero_lt_one hC₂ hp₂ zero_lt_one (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · simpa only [HurwitzZeta.hurwitzOddFEPair, Function.comp_apply, Complex.ofReal_zero]
        using hf u hu
    · simpa only [HurwitzZeta.hurwitzOddFEPair, Function.comp_apply, Complex.ofReal_zero]
        using hg u hu
  have heq : HurwitzZeta.completedHurwitzZetaOdd a =
      fun s ↦ (1 / 2 : ℂ) *
        (HurwitzZeta.hurwitzOddFEPair a).Λ₀ ((1 / 2 : ℂ) * s + (1 / 2 : ℂ)) := by
    funext s
    simp only [HurwitzZeta.completedHurwitzZetaOdd, WeakFEPair.Λ,
      (HurwitzZeta.isStrong_hurwitzOddFEPair a).hf₀,
      (HurwitzZeta.isStrong_hurwitzOddFEPair a).hg₀, smul_zero, sub_zero]
    rw [show (s + 1) / 2 = (1 / 2 : ℂ) * s + (1 / 2 : ℂ) by ring]
    ring
  rw [heq]
  exact (hΛ₀.comp_mul_add (1 / 2) (1 / 2)).const_mul (1 / 2)

private lemma orderLE_inv_Gammaℝ : TauCeti.OrderLE (fun s : ℂ ↦ (Complex.Gammaℝ s)⁻¹) 1 :=
  TauCeti.orderLE_one_of_norm_le_exp_mul_log Complex.norm_inv_Gammaℝ_le_exp_mul_log

private lemma isFiniteOrder_div_sub_of_eq_zero {g : ℂ → ℂ}
    (hord : TauCeti.IsFiniteOrder g) (z₀ : ℂ) (hz₀ : g z₀ = 0) :
    TauCeti.IsFiniteOrder (fun s : ℂ ↦ if s = z₀ then deriv g z₀ else g s / (s - z₀)) := by
  let Q : ℂ → ℂ := fun s ↦ if s = z₀ then deriv g z₀ else g s / (s - z₀)
  have hP_ne : (Polynomial.X - Polynomial.C z₀ : Polynomial ℂ) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval (z₀ + 1)) h
    simp at this
  rw [← TauCeti.isFiniteOrder_polynomial_mul_iff (f := Q) hP_ne]
  have heq : (fun s : ℂ ↦ (Polynomial.X - Polynomial.C z₀).eval s * Q s) = g := by
    funext s
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Q]
    rcases eq_or_ne s z₀ with rfl | hs
    · simp [hz₀]
    · simp [hs, mul_div_cancel₀ _ (sub_ne_zero.mpr hs)]
  rwa [heq]

private lemma isFiniteOrder_sub_one_mul_hurwitzZeta (a : UnitAddCircle) :
    TauCeti.IsFiniteOrder
      (Function.update (fun s : ℂ ↦ (s - 1) * HurwitzZeta.hurwitzZeta a s) 1 1) := by
  let g_even : ℂ → ℂ := fun s ↦
    (s * (s - 1) * HurwitzZeta.completedHurwitzZetaEven₀ a s -
      (s - 1) * (if a = 0 then 1 else 0) + s) * (Complex.Gammaℝ s)⁻¹
  have hpoly_s : TauCeti.IsFiniteOrder (fun s : ℂ ↦ s) := by
    simpa using (Polynomial.X : Polynomial ℂ).isFiniteOrder_eval
  have hpoly_s1 : TauCeti.IsFiniteOrder (fun s : ℂ ↦ s - 1) := by
    have h := (Polynomial.X - Polynomial.C (1 : ℂ)).isFiniteOrder_eval
    simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using h
  have hg_diff : Differentiable ℂ g_even :=
    ((((differentiable_id.mul (differentiable_id.sub_const 1)).mul
      (HurwitzZeta.differentiable_completedHurwitzZetaEven₀ a)).sub
      ((differentiable_id.sub_const 1).mul_const _)).add differentiable_id).mul
      Complex.differentiable_Gammaℝ_inv
  have hg0 : g_even 0 = 0 := by
    simp [g_even, Complex.Gammaℝ_def, Complex.Gamma_zero]
  have hg_ord : TauCeti.IsFiniteOrder g_even := by
    have ht1 : TauCeti.IsFiniteOrder
        (fun s : ℂ ↦ s * (s - 1) * HurwitzZeta.completedHurwitzZetaEven₀ a s) :=
      (hpoly_s.mul hpoly_s1).mul (orderLE_completedHurwitzZetaEven₀ a).isFiniteOrder
    have ht2 : TauCeti.IsFiniteOrder
        (fun s : ℂ ↦ -((s - 1) * (if a = 0 then (1 : ℂ) else 0))) := by
      have h := (TauCeti.isFiniteOrder_const (-1 : ℂ)).mul
        (hpoly_s1.mul (TauCeti.isFiniteOrder_const (if a = 0 then (1 : ℂ) else 0)))
      convert h using 1; ext s; ring
    have ht123 := (ht1.add ht2).add hpoly_s
    exact ht123.mul orderLE_inv_Gammaℝ.isFiniteOrder
  let F_even : ℂ → ℂ := fun s ↦ if s = 0 then deriv g_even 0 else g_even s / (s - 0)
  have hF_even_ord : TauCeti.IsFiniteOrder F_even :=
    isFiniteOrder_div_sub_of_eq_zero hg_ord 0 hg0
  have hF_even_cont : Continuous F_even :=
    (differentiable_div_sub_of_differentiable hg_diff hg0).continuous
  let F_odd : ℂ → ℂ := fun s ↦
    (s - 1) * (HurwitzZeta.completedHurwitzZetaOdd a s * (Complex.Gammaℝ (1 * s + 1))⁻¹)
  have hF_odd_ord : TauCeti.IsFiniteOrder F_odd :=
    hpoly_s1.mul ((orderLE_completedHurwitzZetaOdd a).isFiniteOrder.mul
      (orderLE_inv_Gammaℝ.comp_mul_add 1 1).isFiniteOrder)
  have hsum_ord : TauCeti.IsFiniteOrder (fun s ↦ F_even s + F_odd s) :=
    hF_even_ord.add hF_odd_ord
  have hsum_eq_ne : ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
      F_even s + F_odd s = (s - 1) * HurwitzZeta.hurwitzZeta a s := by
    intro s hs0 hs1
    have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hev : F_even s = (s - 1) * HurwitzZeta.hurwitzZetaEven a s := by
      simp only [F_even, hs0, ↓reduceIte, g_even, sub_zero,
        HurwitzZeta.hurwitzZetaEven, Function.update_of_ne hs0,
        HurwitzZeta.completedHurwitzZetaEven_eq]
      field_simp [hs0, hs1']
      ring
    have hodd : F_odd s = (s - 1) * HurwitzZeta.hurwitzZetaOdd a s := by
      simp [F_odd, HurwitzZeta.hurwitzZetaOdd, div_eq_mul_inv]
    rw [hev, hodd, HurwitzZeta.hurwitzZeta, mul_add]
  have htarget_cont : Continuous
      (Function.update (fun s : ℂ ↦ (s - 1) * HurwitzZeta.hurwitzZeta a s) 1 1) := by
    have hdiff : Differentiable ℂ
        (Function.update (fun s : ℂ ↦ (s - 1) * HurwitzZeta.hurwitzZeta a s) 1 1) := by
      rw [← differentiableOn_univ, ← differentiableOn_compl_singleton_and_continuousAt_iff
        (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : ℂ)), continuousAt_iff_punctured_nhds,
        ← Set.compl_eq_univ_sdiff]
      refine ⟨?_, ?_⟩
      · refine DifferentiableOn.congr (f := fun s ↦ (s - 1) * HurwitzZeta.hurwitzZeta a s)
          (fun z hz ↦ ((differentiableAt_id.sub_const 1).mul
            (HurwitzZeta.differentiableAt_hurwitzZeta a hz)).differentiableWithinAt)
          (fun z hz ↦ Function.update_of_ne (by simpa using hz) _ _)
      · rw [Function.update_self]
        refine (HurwitzZeta.hurwitzZeta_residue_one a).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [Function.update_of_ne hs]
    exact hdiff.continuous
  have hF_sum_cont : Continuous (fun s ↦ F_even s + F_odd s) :=
    hF_even_cont.add ((differentiable_id.sub_const 1).mul
      ((HurwitzZeta.differentiable_completedHurwitzZetaOdd a).mul
        (Complex.differentiable_Gammaℝ_inv.comp
          ((differentiable_const (1 : ℂ)).mul differentiable_id |>.add
            (differentiable_const 1))))).continuous
  have hdense : Dense ({0, 1}ᶜ : Set ℂ) :=
    ((Set.countable_singleton (1 : ℂ)).insert 0).dense_compl ℝ
  have hfun_eq : Function.update (fun s : ℂ ↦ (s - 1) * HurwitzZeta.hurwitzZeta a s) 1 1 =
      fun s ↦ F_even s + F_odd s := by
    refine Continuous.ext_on hdense htarget_cont hF_sum_cont fun s hs ↦ ?_
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs
    rw [Function.update_of_ne hs.2, hsum_eq_ne s hs.1 hs.2]
  rwa [hfun_eq]

private lemma isFiniteOrder_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ S, TauCeti.IsFiniteOrder (f i)) :
    TauCeti.IsFiniteOrder (fun s : ℂ ↦ ∑ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h1 : TauCeti.IsFiniteOrder (f a) := hf a (Finset.mem_insert_self a S)
    have h2 : TauCeti.IsFiniteOrder (fun s ↦ ∑ i ∈ S, f i s) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma isFiniteOrder_sub_one_mul_LFunction {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ) :
    TauCeti.IsFiniteOrder
      (Function.update (fun s : ℂ ↦ (s - 1) * ZMod.LFunction Φ s) 1
        (∑ j : ZMod q, Φ j / (q : ℂ))) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hq_pow : TauCeti.IsFiniteOrder (fun s : ℂ ↦ (q : ℂ) ^ (-s)) := by
    have heq : (fun s : ℂ ↦ (q : ℂ) ^ (-s)) =
        fun s : ℂ ↦ Complex.exp ((-Complex.log (q : ℂ)) * s) := by
      funext s; rw [Complex.cpow_def_of_ne_zero hq0]; congr 1; ring
    rw [heq]
    exact (TauCeti.orderLE_cexp_mul (-Complex.log (q : ℂ))).isFiniteOrder
  let H : ℂ → ℂ := fun s ↦
    (q : ℂ) ^ (-s) * ∑ j : ZMod q,
      Φ j * Function.update (fun z : ℂ ↦ (z - 1) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) z)
        1 1 s
  have hH_ord : TauCeti.IsFiniteOrder H := by
    refine hq_pow.mul (isFiniteOrder_sum Finset.univ fun j _ ↦ ?_)
    exact (TauCeti.isFiniteOrder_const (Φ j)).mul
      (isFiniteOrder_sub_one_mul_hurwitzZeta (ZMod.toAddCircle j))
  have hfun_eq :
      Function.update (fun s : ℂ ↦ (s - 1) * ZMod.LFunction Φ s) 1
        (∑ j : ZMod q, Φ j / (q : ℂ)) = H := by
    funext s
    rcases eq_or_ne s 1 with rfl | hs
    · simp only [Function.update_self, H, Complex.cpow_neg_one, mul_one, Finset.mul_sum,
        div_eq_inv_mul]
    · simp only [Function.update_of_ne hs, H, ZMod.LFunction]
      rw [← mul_assoc, mul_comm (s - 1), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  rwa [hfun_eq]

/-- **Global finite order of the pole-cleared Estermann zeta function**: for every $q \ge 1$ and
unit $A \in (\mathbb{Z}/q\mathbb{Z})^\times$, updating $s \mapsto (s - 1)^2 E_2(s; q, A)$ at
$s = 1$ to $q^{-1}$ yields a function of finite order on $\mathbb{C}$. -/
theorem isFiniteOrder_update_sub_one_sq_mul_estermannZeta {q : ℕ} [NeZero q] {A : ZMod q}
    (hA : IsUnit A) :
    TauCeti.IsFiniteOrder
      (Function.update (fun s : ℂ ↦ (s - 1) ^ 2 * estermannZeta q A s) 1 ((q : ℂ)⁻¹)) := by
  obtain ⟨uA, huA⟩ := hA
  let F₁ : ZMod q → ℂ → ℂ := fun u ↦
    Function.update
      (fun s : ℂ ↦ (s - 1) * ZMod.LFunction (fun x : ZMod q ↦ if x = u then (1 : ℂ) else 0) s) 1
      (∑ j : ZMod q, (if j = u then (1 : ℂ) else 0) / (q : ℂ))
  let F₂ : ZMod q → ℂ → ℂ := fun u ↦
    Function.update
      (fun s : ℂ ↦ (s - 1) * ZMod.LFunction (fun x : ZMod q ↦ ZMod.stdAddChar (A * u * x)) s) 1
      (∑ j : ZMod q, ZMod.stdAddChar (A * u * j) / (q : ℂ))
  have hord : TauCeti.IsFiniteOrder (fun s : ℂ ↦ ∑ u : ZMod q, F₁ u s * F₂ u s) :=
    isFiniteOrder_sum Finset.univ fun u _ ↦
      (isFiniteOrder_sub_one_mul_LFunction _).mul (isFiniteOrder_sub_one_mul_LFunction _)
  have hfun_eq :
      Function.update (fun s : ℂ ↦ (s - 1) ^ 2 * estermannZeta q A s) 1 ((q : ℂ)⁻¹) =
        fun s : ℂ ↦ ∑ u : ZMod q, F₁ u s * F₂ u s := by
    funext s
    rcases eq_or_ne s 1 with rfl | hs
    · rw [Function.update_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
      have h0₁ : F₁ 0 1 = (q : ℂ)⁻¹ := by
        simp only [F₁, Function.update_self, ite_div, zero_div, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, one_div]
      have h0₂ : F₂ 0 1 = 1 := by
        have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        simp [F₂, zero_mul, AddChar.map_zero_eq_one, hq0]
      have hne : ∀ u ∈ Finset.univ.erase (0 : ZMod q), F₁ u 1 * F₂ u 1 = 0 := by
        intro u hu
        have hAu : A * u ≠ 0 := by
          intro h0
          rw [← huA] at h0
          exact (Finset.ne_of_mem_erase hu) ((Units.mul_right_eq_zero uA).mp h0)
        have hF₂0 : F₂ u 1 = 0 := by
          simp only [F₂, Function.update_self, ← Finset.sum_div,
            sum_stdAddChar_eq_zero_of_ne_zero hAu, zero_div]
        rw [hF₂0, mul_zero]
      rw [h0₁, h0₂, mul_one, Finset.sum_eq_zero hne, add_zero]
    · simp only [Function.update_of_ne hs, F₁, F₂, estermannZeta_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
  rwa [hfun_eq]

end LSeries
