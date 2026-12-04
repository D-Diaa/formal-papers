module

public import PaperLib.NumberTheory.SelbergClass.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.Calculus.FDeriv.Multiset

/-!
# Admissible Gamma Factors and the Extended Selberg Class

Reusable analytic number theory foundations for archimedean Gamma factors
$\gamma(s) = Q^s \prod_{j=1}^r \Gamma(\lambda_j s + \mu_j)$, their Kaczorowski–Perelli structural
invariants ($d$, $q$, $\omega^*$, and the Bernoulli polynomial invariants $H_n$), the functional
equation on the open critical strip $0 < \mathrm{Re}(s) < 1$, and the extended Selberg class
$\mathcal{S}^\sharp$ (dropping the Euler product and Ramanujan bound from $\mathcal{S}$).

## Main declarations

* `SelbergClass.GammaFactor`: archimedean Gamma factor carrying root number $\omega \in \mathbb{C}$,
  scale $Q \in \mathbb{R}$, and multiset of parameter pairs
  $(\lambda_j, \mu_j) \in \mathbb{R} \times \mathbb{C}$.
* `SelbergClass.GammaFactor.IsAdmissible`, `SelbergClass.GammaFactor.IsReduced`: admissibility
  ($|\omega| = 1$, $Q > 0$, $\lambda_j > 0$, $\mathrm{Re}(\mu_j) \ge 0$) and reducedness
  ($0 \le \mathrm{Re}(\mu_j) < 1$).
* `SelbergClass.GammaFactor.eval`, `SelbergClass.GammaFactor.conjEval`: meromorphic evaluation
  $\gamma(s)$ and conjugate-reflected evaluation $\overline{\gamma(\overline{s})}$, together with
  holomorphy and nonvanishing on $\mathrm{Re}(s) > 0$ and entirety of $s \mapsto \gamma(s)^{-1}$.
* `SelbergClass.GammaFactor.degree`, `SelbergClass.GammaFactor.archLambdaProd`,
  `SelbergClass.GammaFactor.structuralConductor`, `SelbergClass.GammaFactor.invRootNumber`,
  `SelbergClass.GammaFactor.hInvariant`: Kaczorowski–Perelli structural invariants.
* `SelbergClass.HasFunctionalEquation`, `SelbergClass.ExtendedSelbergFunction`,
  `SelbergClass.ExtendedSelbergFunction.IsExtendedSelbergClass`: functional equation and the
  extended Selberg class $\mathcal{S}^\sharp$, together with the embedding
  `SelbergClass.SelbergLFunction.IsSelbergClass.isExtendedSelbergClass` and positive/negative
  witnesses (`1`, $\zeta$, $0$, non-admissible and non-reduced Gamma factors).
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace SelbergClass

/-! ### 1. Gamma Factors and Structural Invariants -/

/-- An archimedean Gamma factor $\gamma(s) = Q^s \prod_{j=1}^r \Gamma(\lambda_j s + \mu_j)$
together with its root number $\omega$ and multiset of parameters $(\lambda_j, \mu_j)$. -/
@[ext] structure GammaFactor where
  /-- Root number $\omega \in \mathbb{C}$ in the functional equation. -/
  omega : ℂ
  /-- Archimedean conductor scale $Q \in \mathbb{R}$. -/
  conductor : ℝ
  /-- Multiset of Gamma parameter pairs $(\lambda_j, \mu_j)$. -/
  factors : Multiset (ℝ × ℂ)

namespace GammaFactor

/-- Admissibility of a Gamma factor: $|\omega| = 1$, $Q > 0$, and every factor $(\lambda, \mu)$
satisfies $\lambda > 0$ and $\mathrm{Re}(\mu) \ge 0$. -/
def IsAdmissible (g : GammaFactor) : Prop :=
  ‖g.omega‖ = 1 ∧ 0 < g.conductor ∧ ∀ p ∈ g.factors, 0 < p.1 ∧ 0 ≤ p.2.re

theorem isAdmissible_def (g : GammaFactor) : g.IsAdmissible ↔
    ‖g.omega‖ = 1 ∧ 0 < g.conductor ∧ ∀ p ∈ g.factors, 0 < p.1 ∧ 0 ≤ p.2.re := Iff.rfl

@[simp, grind =]
theorem isAdmissible_iff (g : GammaFactor) : g.IsAdmissible ↔
    ‖g.omega‖ = 1 ∧ 0 < g.conductor ∧ ∀ p ∈ g.factors, 0 < p.1 ∧ 0 ≤ p.2.re := Iff.rfl

/-- Unimodularity $|\omega| = 1$ for an admissible Gamma factor. -/
theorem IsAdmissible.norm_omega {g : GammaFactor} (hg : g.IsAdmissible) : ‖g.omega‖ = 1 := hg.1

/-- Nonvanishing $\omega \ne 0$ for an admissible Gamma factor. -/
theorem IsAdmissible.omega_ne_zero {g : GammaFactor} (hg : g.IsAdmissible) : g.omega ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hg.norm_omega]; exact one_ne_zero)

/-- Positivity $Q > 0$ of the conductor scale for an admissible Gamma factor. -/
theorem IsAdmissible.conductor_pos {g : GammaFactor} (hg : g.IsAdmissible) :
    0 < g.conductor := hg.2.1

/-- Positivity $\lambda > 0$ of every Gamma scale in an admissible Gamma factor. -/
theorem IsAdmissible.scale_pos {g : GammaFactor} (hg : g.IsAdmissible) {p : ℝ × ℂ}
    (hp : p ∈ g.factors) : 0 < p.1 := (hg.2.2 p hp).1

/-- Nonnegativity $\mathrm{Re}(\mu) \ge 0$ of every Gamma shift in an admissible Gamma factor. -/
theorem IsAdmissible.shift_re_nonneg {g : GammaFactor} (hg : g.IsAdmissible) {p : ℝ × ℂ}
    (hp : p ∈ g.factors) : 0 ≤ p.2.re := (hg.2.2 p hp).2

/-- Reducedness of a Gamma factor: admissibility together with $0 \le \mathrm{Re}(\mu) < 1$
for every factor $(\lambda, \mu)$. -/
def IsReduced (g : GammaFactor) : Prop := g.IsAdmissible ∧ ∀ p ∈ g.factors, p.2.re < 1

theorem isReduced_def (g : GammaFactor) :
    g.IsReduced ↔ g.IsAdmissible ∧ ∀ p ∈ g.factors, p.2.re < 1 := Iff.rfl

@[simp, grind =]
theorem isReduced_iff (g : GammaFactor) :
    g.IsReduced ↔ g.IsAdmissible ∧ ∀ p ∈ g.factors, p.2.re < 1 := Iff.rfl

/-- Every reduced Gamma factor is admissible. -/
theorem IsReduced.isAdmissible {g : GammaFactor} (hg : g.IsReduced) : g.IsAdmissible := hg.1

/-- Upper bound $\mathrm{Re}(\mu) < 1$ on every Gamma shift in a reduced Gamma factor. -/
theorem IsReduced.shift_re_lt_one {g : GammaFactor} (hg : g.IsReduced) {p : ℝ × ℂ}
    (hp : p ∈ g.factors) : p.2.re < 1 := hg.2 p hp

/-- Evaluation of the Gamma factor $\gamma(s) = Q^s \prod_{(\lambda, \mu)} \Gamma(\lambda s + \mu)$.
-/
noncomputable def eval (g : GammaFactor) (s : ℂ) : ℂ :=
  (g.conductor : ℂ) ^ s * (g.factors.map fun p ↦ Complex.Gamma ((p.1 : ℂ) * s + p.2)).prod

theorem eval_def (g : GammaFactor) (s : ℂ) : g.eval s = (g.conductor : ℂ) ^ s *
    (g.factors.map fun p ↦ Complex.Gamma ((p.1 : ℂ) * s + p.2)).prod := by rfl

/-- Conjugate-reflected evaluation $\overline{\gamma(\overline{s})}$. -/
noncomputable def conjEval (g : GammaFactor) (s : ℂ) : ℂ :=
  starRingEnd ℂ (g.eval (starRingEnd ℂ s))

theorem conjEval_def (g : GammaFactor) (s : ℂ) :
    g.conjEval s = starRingEnd ℂ (g.eval (starRingEnd ℂ s)) := by rfl

/-- The degree $d = 2 \sum_{(\lambda, \mu)} \lambda$. -/
def degree (g : GammaFactor) : ℝ := 2 * (g.factors.map (·.1)).sum

theorem degree_def (g : GammaFactor) : g.degree = 2 * (g.factors.map (·.1)).sum := by rfl

private lemma multiset_prod_norm_one {ι : Type*} (m : Multiset ι) {f : ι → ℂ}
    (hf : ∀ x ∈ m, ‖f x‖ = 1) : ‖(m.map f).prod‖ = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, hf _ (Multiset.mem_cons_self _ _), one_mul]
    exact ih fun _ hx ↦ hf _ (Multiset.mem_cons_of_mem hx)

/-- Nonnegativity of `degree` for an admissible Gamma factor. -/
theorem IsAdmissible.degree_nonneg {g : GammaFactor} (hg : g.IsAdmissible) : 0 ≤ g.degree :=
  mul_nonneg zero_le_two (Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
    exact (hg.scale_pos hp).le)

/-- The archimedean scale product $\Lambda = \prod_{(\lambda, \mu)} \lambda^{2\lambda}$. -/
noncomputable def archLambdaProd (g : GammaFactor) : ℝ :=
  (g.factors.map fun p ↦ p.1 ^ (2 * p.1)).prod

theorem archLambdaProd_def (g : GammaFactor) :
    g.archLambdaProd = (g.factors.map fun p ↦ p.1 ^ (2 * p.1)).prod := by rfl

/-- Positivity of `archLambdaProd` for an admissible Gamma factor. -/
theorem IsAdmissible.archLambdaProd_pos {g : GammaFactor} (hg : g.IsAdmissible) :
    0 < g.archLambdaProd := Multiset.prod_pos fun x hx ↦ by
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
  exact Real.rpow_pos_of_pos (hg.scale_pos hp) _

/-- The structural conductor $q = (2\pi)^d Q^2 \Lambda$. -/
noncomputable def structuralConductor (g : GammaFactor) : ℝ :=
  (2 * Real.pi) ^ g.degree * g.conductor ^ 2 * g.archLambdaProd

theorem structuralConductor_def (g : GammaFactor) :
    g.structuralConductor = (2 * Real.pi) ^ g.degree * g.conductor ^ 2 * g.archLambdaProd := by rfl

/-- Positivity of `structuralConductor` for an admissible Gamma factor. -/
theorem IsAdmissible.structuralConductor_pos {g : GammaFactor} (hg : g.IsAdmissible) :
    0 < g.structuralConductor :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (pow_pos hg.conductor_pos 2))
    hg.archLambdaProd_pos

/-- The Kaczorowski–Perelli invariant root number
$\omega^* = \omega \prod_{(\lambda, \mu)} \lambda^{-2 i\,\mathrm{Im}(\mu)}$. -/
noncomputable def invRootNumber (g : GammaFactor) : ℂ :=
  g.omega * (g.factors.map fun p ↦ (p.1 : ℂ) ^ (-(2 * Complex.I * (p.2.im : ℂ)))).prod

theorem invRootNumber_def (g : GammaFactor) : g.invRootNumber =
    g.omega * (g.factors.map fun p ↦ (p.1 : ℂ) ^ (-(2 * Complex.I * (p.2.im : ℂ)))).prod := by rfl

/-- Unimodularity of `invRootNumber` for an admissible Gamma factor. -/
theorem IsAdmissible.norm_invRootNumber {g : GammaFactor} (hg : g.IsAdmissible) :
    ‖g.invRootNumber‖ = 1 := by
  rw [invRootNumber_def, norm_mul, hg.norm_omega, one_mul]
  refine multiset_prod_norm_one g.factors fun p hp ↦ ?_
  have hpos := hg.scale_pos hp
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'), Complex.norm_exp,
    ← Complex.ofReal_log hpos.le]
  simp

/-- The $n$-th Kaczorowski–Perelli Bernoulli invariant
$H_n = 2 \sum_{(\lambda, \mu)} B_n(\mu) / \lambda^{n - 1}$. -/
noncomputable def hInvariant (g : GammaFactor) (n : ℕ) : ℂ :=
  2 * (g.factors.map fun p ↦
    Polynomial.aeval p.2 (Polynomial.bernoulli n) / ((p.1 : ℂ) ^ ((n : ℤ) - 1))).sum

theorem hInvariant_def (g : GammaFactor) (n : ℕ) : g.hInvariant n =
    2 * (g.factors.map fun p ↦
      Polynomial.aeval p.2 (Polynomial.bernoulli n) / ((p.1 : ℂ) ^ ((n : ℤ) - 1))).sum := by rfl

/-- At $n = 0$, the invariant $H_0$ equals the degree $d$. -/
@[simp, grind =]
theorem hInvariant_zero (g : GammaFactor) : g.hInvariant 0 = (g.degree : ℂ) := by
  rw [hInvariant_def, degree_def]
  simp only [Polynomial.bernoulli_zero, map_one, Nat.cast_zero, zero_sub, zpow_neg_one,
    div_inv_eq_mul, one_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  generalize g.factors = m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp [ih]

/-- Successor formula $H_{n+1} = 2 \sum_{(\lambda, \mu)} B_{n+1}(\mu) / \lambda^n$. -/
theorem hInvariant_succ (g : GammaFactor) (n : ℕ) :
    g.hInvariant (n + 1) = 2 * (g.factors.map fun p ↦
      Polynomial.aeval p.2 (Polynomial.bernoulli (n + 1)) / (p.1 : ℂ) ^ n).sum := by
  rw [hInvariant_def]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast]

/-- At $n = 1$, $H_1 = 2 \sum_{(\lambda, \mu)} (\mu - 1 / 2)$. -/
@[simp, grind =]
theorem hInvariant_one (g : GammaFactor) :
    g.hInvariant 1 = 2 * (g.factors.map fun p ↦ p.2 - 1 / 2).sum := by
  rw [hInvariant_succ g 0]
  simp [Polynomial.bernoulli_one, one_div]

/-- Nonvanishing of an admissible Gamma factor on $\mathrm{Re}(s) > 0$. -/
theorem IsAdmissible.eval_ne_zero_of_re_pos {g : GammaFactor} (hg : g.IsAdmissible) {s : ℂ}
    (hs : 0 < s.re) : g.eval s ≠ 0 := by
  rw [eval_def]
  refine mul_ne_zero (by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hg.conductor_pos.ne')]
    exact Complex.exp_ne_zero _) fun hz ↦ ?_
  rw [Multiset.prod_eq_zero_iff] at hz
  obtain ⟨p, hp, h0⟩ := Multiset.mem_map.mp hz
  exact Complex.Gamma_ne_zero_of_re_pos (by
    simpa using add_pos_of_pos_of_nonneg (mul_pos (hg.scale_pos hp) hs) (hg.shift_re_nonneg hp)) h0

/-- Explicit formula for `conjEval` when `0 < g.conductor`:
$\overline{\gamma(\overline{s})} = Q^s \prod_{(\lambda, \mu)} \Gamma(\lambda s + \overline{\mu})$.
-/
theorem conjEval_eq_eval {g : GammaFactor} (hc : 0 < g.conductor) (s : ℂ) : g.conjEval s =
    (g.conductor : ℂ) ^ s * (g.factors.map fun p ↦ Complex.Gamma ((p.1 : ℂ) * s +
      starRingEnd ℂ p.2)).prod := by
  rw [conjEval_def, eval_def, map_mul, map_multiset_prod, Multiset.map_map]
  congr 1
  · have hcp := Complex.cpow_conj (g.conductor : ℂ) (starRingEnd ℂ s)
      (by simp [Complex.arg_ofReal_of_nonneg hc.le, Real.pi_pos.ne])
    rw [Complex.conj_conj, Complex.conj_ofReal] at hcp
    exact hcp.symm
  · refine congrArg Multiset.prod (Multiset.map_congr rfl fun p _ ↦ ?_)
    rw [Function.comp_apply, ← Complex.Gamma_conj]
    simp

/-- Nonvanishing of `g.conjEval` on $\mathrm{Re}(s) > 0$ for an admissible Gamma factor. -/
theorem IsAdmissible.conjEval_ne_zero_of_re_pos {g : GammaFactor} (hg : g.IsAdmissible) {s : ℂ}
    (hs : 0 < s.re) : g.conjEval s ≠ 0 := by
  rw [conjEval_def]
  exact (map_ne_zero (starRingEnd ℂ)).mpr (hg.eval_ne_zero_of_re_pos (by simpa))

/-- Complex differentiability of an admissible Gamma factor on $\mathrm{Re}(s) > 0$. -/
theorem IsAdmissible.differentiableOn_eval_re_pos {g : GammaFactor} (hg : g.IsAdmissible) :
    DifferentiableOn ℂ g.eval {s : ℂ | 0 < s.re} := by
  rw [show g.eval = fun s : ℂ ↦ (g.conductor : ℂ) ^ s * (g.factors.map fun p ↦
      Complex.Gamma ((p.1 : ℂ) * s + p.2)).prod from funext g.eval_def]
  have hQ : Differentiable ℂ fun s : ℂ ↦ (g.conductor : ℂ) ^ s := by
    rw [show (fun s : ℂ ↦ (g.conductor : ℂ) ^ s) = fun s ↦ Complex.exp (Complex.log
      (g.conductor : ℂ) * s) from funext (Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr hg.conductor_pos.ne'))]
    fun_prop
  refine hQ.differentiableOn.mul (DifferentiableOn.fun_multisetProd fun p hp s hs ↦ ?_)
  have hre : 0 < ((p.1 : ℂ) * s + p.2).re := by
    simpa using add_pos_of_pos_of_nonneg (mul_pos (hg.scale_pos hp) hs) (hg.shift_re_nonneg hp)
  have hne : ∀ m : ℕ, (p.1 : ℂ) * s + p.2 ≠ -(m : ℂ) := fun m hm ↦ by
    have hrem := congr_arg Complex.re hm
    rw [Complex.neg_re, Complex.natCast_re] at hrem
    linarith
  exact ((Complex.differentiableAt_Gamma _ hne).comp s ((differentiableAt_id.const_mul
    (p.1 : ℂ)).add_const p.2)).differentiableWithinAt

/-- Complex differentiability of `g.conjEval` on $\mathrm{Re}(s) > 0$ for an admissible `g`. -/
theorem IsAdmissible.differentiableOn_conjEval_re_pos {g : GammaFactor} (hg : g.IsAdmissible) :
    DifferentiableOn ℂ g.conjEval {s : ℂ | 0 < s.re} := by
  let g' : GammaFactor :=
    { omega := g.omega
      conductor := g.conductor
      factors := g.factors.map fun p ↦ (p.1, starRingEnd ℂ p.2) }
  have hg' : g'.IsAdmissible := ⟨hg.norm_omega, hg.conductor_pos, fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hq
    simpa using hg.2.2 p hp⟩
  rw [show g.conjEval = g'.eval from funext fun s ↦ by
    rw [conjEval_eq_eval hg.conductor_pos, eval_def]
    simp [g', Multiset.map_map]]
  exact hg'.differentiableOn_eval_re_pos

/-- Product formula for the total reciprocal `(g.eval s)⁻¹` on all of $\mathbb{C}$. -/
theorem inv_eval_eq_prod (g : GammaFactor) (s : ℂ) : (g.eval s)⁻¹ = (g.conductor : ℂ) ^ (-s) *
    (g.factors.map fun p ↦ (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod := by
  rw [eval_def, mul_inv, Complex.cpow_neg, Multiset.prod_map_inv]

/-- Entirety of the total reciprocal `s ↦ (g.eval s)⁻¹` when `0 < g.conductor`. -/
theorem differentiable_inv_eval {g : GammaFactor} (hc : 0 < g.conductor) :
    Differentiable ℂ (fun s ↦ (g.eval s)⁻¹) := by
  rw [show (fun s ↦ (g.eval s)⁻¹) = fun s ↦ (g.conductor : ℂ) ^ (-s) * (g.factors.map fun p ↦
    (Complex.Gamma ((p.1 : ℂ) * s + p.2))⁻¹).prod from funext (inv_eval_eq_prod g)]
  have hQ : Differentiable ℂ fun s : ℂ ↦ (g.conductor : ℂ) ^ (-s) := by
    rw [show (fun s : ℂ ↦ (g.conductor : ℂ) ^ (-s)) = fun s ↦ Complex.exp (Complex.log
      (g.conductor : ℂ) * (-s)) from funext fun s ↦ Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr hc.ne') _]
    fun_prop
  exact hQ.mul (Differentiable.fun_multisetProd fun p _ ↦
    Complex.differentiable_one_div_Gamma.comp
      ((differentiable_id.const_mul (p.1 : ℂ)).add_const _))

/-- Entirety of the total reciprocal `s ↦ (g.conjEval s)⁻¹` when `0 < g.conductor`. -/
theorem differentiable_inv_conjEval {g : GammaFactor} (hc : 0 < g.conductor) :
    Differentiable ℂ (fun s ↦ (g.conjEval s)⁻¹) := by
  rw [show (fun s ↦ (g.conjEval s)⁻¹) = starRingEnd ℂ ∘ (fun s ↦ (g.eval s)⁻¹) ∘ starRingEnd ℂ
    from by ext s; simp [conjEval_def]]
  exact fun s ↦ differentiableAt_conj_conj_iff.mpr (differentiable_inv_eval hc (starRingEnd ℂ s))

end GammaFactor

/-! ### 2. Functional Equation, `ExtendedSelbergFunction`, and Bridges -/

/-- The strip functional equation for $F : \mathbb{C} \to \mathbb{C}$ with respect to a Gamma
factor $g$: for all $0 < \mathrm{Re}(s) < 1$,
$\gamma(s) F(s) = \omega\,\overline{\gamma}(1 - s)\,\overline{F(1 - \overline{s})}$. -/
def HasFunctionalEquation (F : ℂ → ℂ) (g : GammaFactor) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    g.eval s * F s = g.omega * g.conjEval (1 - s) * starRingEnd ℂ (F (1 - starRingEnd ℂ s))

theorem hasFunctionalEquation_def (F : ℂ → ℂ) (g : GammaFactor) : HasFunctionalEquation F g ↔
    ∀ s : ℂ, 0 < s.re → s.re < 1 → g.eval s * F s = g.omega * g.conjEval (1 - s) *
      starRingEnd ℂ (F (1 - starRingEnd ℂ s)) := Iff.rfl

@[simp, grind =]
theorem hasFunctionalEquation_iff (F : ℂ → ℂ) (g : GammaFactor) : HasFunctionalEquation F g ↔
    ∀ s : ℂ, 0 < s.re → s.re < 1 → g.eval s * F s = g.omega * g.conjEval (1 - s) *
      starRingEnd ℂ (F (1 - starRingEnd ℂ s)) := Iff.rfl

/-- An element of the extended Selberg class $\mathcal{S}^\sharp$ carrying Dirichlet coefficients
$a_F(n)$, meromorphic values $F(s)$, and pole order $m_F$ at $s = 1$. -/
@[ext] structure ExtendedSelbergFunction where
  /-- Dirichlet series coefficients $a_F(n)$. -/
  coeff : ℕ → ℂ
  /-- Meromorphic $L$-function values $F(s)$. -/
  funVal : ℂ → ℂ
  /-- Order $m_F$ of the pole of $F$ at $s = 1$. -/
  poleOrder : ℕ

namespace ExtendedSelbergFunction

/-- The desingularized pole-cleared product $(z - 1)^{m_F} F(z)$. -/
noncomputable def poleCleared (F : ExtendedSelbergFunction) (s : ℂ) : ℂ :=
  desingularizedEval (fun z ↦ (z - 1) ^ F.poleOrder * F.funVal z) s

theorem poleCleared_def (F : ExtendedSelbergFunction) (s : ℂ) :
    F.poleCleared s = desingularizedEval (fun z ↦ (z - 1) ^ F.poleOrder * F.funVal z) s := by rfl

/-- The desingularized entire completion $\xi_{F, g}(s)$ relative to a Gamma factor $g$. -/
noncomputable def xiFunction (F : ExtendedSelbergFunction) (g : GammaFactor) (s : ℂ) : ℂ :=
  desingularizedEval (fun z ↦ z ^ F.poleOrder * (z - 1) ^ F.poleOrder * (g.eval z * F.funVal z)) s

theorem xiFunction_def (F : ExtendedSelbergFunction) (g : GammaFactor) (s : ℂ) : F.xiFunction g s =
    desingularizedEval (fun z ↦ z ^ F.poleOrder * (z - 1) ^ F.poleOrder *
      (g.eval z * F.funVal z)) s := by rfl

/-- Axioms characterizing membership in the extended Selberg class $\mathcal{S}^\sharp$. -/
structure IsExtendedSelbergClass (F : ExtendedSelbergFunction) : Prop where
  /-- Absolute convergence of the Dirichlet series on $\mathrm{Re}(s) > 1$. -/
  dirichlet_summable : ∀ s : ℂ, 1 < s.re → LSeriesSummable F.coeff s
  /-- Agreement of the Dirichlet series with $F(s)$ on $\mathrm{Re}(s) > 1$. -/
  dirichlet_eq : ∀ s : ℂ, 1 < s.re → LSeries F.coeff s = F.funVal s
  /-- Nonvanishing witness on $\mathrm{Re}(s) > 1$. -/
  exists_ne_zero : ∃ s : ℂ, 1 < s.re ∧ F.funVal s ≠ 0
  /-- Analyticity of $F$ away from $s = 1$. -/
  differentiableOn : DifferentiableOn ℂ F.funVal {1}ᶜ
  /-- Analytic continuation: the desingularized product $(z - 1)^{m_F} F(z)$ is entire. -/
  analyticContinuation : Differentiable ℂ F.poleCleared
  /-- Minimality of $m_F$: $\|(z - 1)^m F(z)\| \to +\infty$ along `𝓝[≠] 1` for every $m < m_F$. -/
  poleOrder_minimal : ∀ m < F.poleOrder,
    Tendsto (fun z ↦ ‖(z - 1) ^ m * F.funVal z‖) (𝓝[≠] 1) atTop
  /-- Existence of an admissible Gamma factor giving a functional equation and finite-order
  completion. -/
  exists_gammaFactor : ∃ g : GammaFactor, g.IsAdmissible ∧ HasFunctionalEquation F.funVal g ∧
    TauCeti.IsFiniteOrder (F.xiFunction g)

end ExtendedSelbergFunction

namespace SelbergLFunction

/-- Extract the archimedean `GammaFactor` from a `SelbergLFunction`. -/
def toGammaFactor (F : SelbergLFunction) : GammaFactor where
  omega := F.rootNumber
  conductor := F.conductor
  factors := Finset.univ.val.map fun j ↦ (F.gammaScale j, F.gammaShift j)

@[simp, grind =]
theorem toGammaFactor_omega (F : SelbergLFunction) : F.toGammaFactor.omega = F.rootNumber := by rfl

@[simp, grind =]
theorem toGammaFactor_conductor (F : SelbergLFunction) :
    F.toGammaFactor.conductor = F.conductor := by rfl

@[simp, grind =]
theorem toGammaFactor_factors (F : SelbergLFunction) : F.toGammaFactor.factors =
    Finset.univ.val.map fun j ↦ (F.gammaScale j, F.gammaShift j) := by rfl

/-- A `SelbergLFunction` in `IsSelbergClass` induces an admissible `GammaFactor`. -/
theorem toGammaFactor_isAdmissible {F : SelbergLFunction} (hF : F.IsSelbergClass) :
    F.toGammaFactor.IsAdmissible := by
  refine ⟨hF.rootNumber_norm, hF.conductor_pos, fun p hp ↦ ?_⟩
  rw [toGammaFactor_factors] at hp
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hp
  exact ⟨hF.gammaScale_pos j, hF.gammaShift_re_nonneg j⟩

/-- `F.toGammaFactor.eval` coincides with `F.gammaFactor` everywhere on $\mathbb{C}$. -/
@[simp, grind =]
theorem toGammaFactor_eval (F : SelbergLFunction) (s : ℂ) : F.toGammaFactor.eval s =
    F.gammaFactor s := by
  rw [GammaFactor.eval_def, F.gammaFactor_def, toGammaFactor_conductor, toGammaFactor_factors,
    Multiset.map_map]
  rfl

/-- `F.toGammaFactor.degree` equals `F.degree`. -/
@[simp, grind =]
theorem toGammaFactor_degree (F : SelbergLFunction) : F.toGammaFactor.degree = F.degree := by
  rw [GammaFactor.degree_def, F.degree_def, toGammaFactor_factors, Multiset.map_map]
  rfl

/-- `F.toGammaFactor.archLambdaProd` equals `F.archLambdaProd`. -/
@[simp, grind =]
theorem toGammaFactor_archLambdaProd (F : SelbergLFunction) :
    F.toGammaFactor.archLambdaProd = F.archLambdaProd := by
  rw [GammaFactor.archLambdaProd_def, F.archLambdaProd_def, toGammaFactor_factors, Multiset.map_map]
  rfl

/-- `F.toGammaFactor.structuralConductor` equals `F.structuralConductor`. -/
@[simp, grind =]
theorem toGammaFactor_structuralConductor (F : SelbergLFunction) :
    F.toGammaFactor.structuralConductor = F.structuralConductor := by
  rw [GammaFactor.structuralConductor_def, F.structuralConductor_def, toGammaFactor_degree,
    toGammaFactor_conductor, toGammaFactor_archLambdaProd]

/-- Forgetful projection from `SelbergLFunction` to `ExtendedSelbergFunction`. -/
def toExtendedSelbergFunction (F : SelbergLFunction) : ExtendedSelbergFunction where
  coeff := F.coeff
  funVal := F.funVal
  poleOrder := F.poleOrder

@[simp, grind =]
theorem toExtendedSelbergFunction_coeff (F : SelbergLFunction) (n : ℕ) :
    F.toExtendedSelbergFunction.coeff n = F.coeff n := by rfl

@[simp, grind =]
theorem toExtendedSelbergFunction_funVal (F : SelbergLFunction) (s : ℂ) :
    F.toExtendedSelbergFunction.funVal s = F.funVal s := by rfl

@[simp, grind =]
theorem toExtendedSelbergFunction_poleOrder (F : SelbergLFunction) :
    F.toExtendedSelbergFunction.poleOrder = F.poleOrder := by rfl

/-- `F.toExtendedSelbergFunction.xiFunction F.toGammaFactor` coincides with `F.xiFunction`. -/
@[simp, grind =]
theorem toExtendedSelbergFunction_xiFunction (F : SelbergLFunction) (s : ℂ) :
    F.toExtendedSelbergFunction.xiFunction F.toGammaFactor s = F.xiFunction s := by
  rw [ExtendedSelbergFunction.xiFunction_def, F.xiFunction_def]
  congr 1
  ext z
  rw [F.rawXiFunction_def, F.rawPhiFunction_def, toGammaFactor_eval]
  rfl

/-- Every element of the Selberg class $\mathcal{S}$ that is holomorphic on
$\mathbb{C} \setminus \{1\}$ belongs to the extended Selberg class $\mathcal{S}^\sharp$. -/
theorem IsSelbergClass.isExtendedSelbergClass {F : SelbergLFunction} (hF : F.IsSelbergClass)
    (hd : DifferentiableOn ℂ F.funVal {1}ᶜ) :
    F.toExtendedSelbergFunction.IsExtendedSelbergClass where
  dirichlet_summable := hF.dirichlet_summable
  dirichlet_eq := hF.dirichlet_eq
  exists_ne_zero := ⟨2, by norm_num, hF.funVal_ne_zero_of_one_lt_re (s := 2) (by norm_num)⟩
  differentiableOn := hd
  poleOrder_minimal := hF.poleOrder_minimal
  analyticContinuation := by
    rw [show F.toExtendedSelbergFunction.poleCleared = fun s ↦ desingularizedEval
        (fun z ↦ (z - 1) ^ F.poleOrder * F.funVal z) s from
      funext fun s ↦ F.toExtendedSelbergFunction.poleCleared_def s]
    exact hF.analyticContinuation
  exists_gammaFactor := by
    refine ⟨F.toGammaFactor, toGammaFactor_isAdmissible hF, ?_, ?_⟩
    · intro s hs0 hs1
      have hc (z : ℂ) (hz_pos : 0 < z.re) (hz1 : z ≠ 1) : ContinuousAt F.rawPhiFunction z := by
        rw [show F.rawPhiFunction = fun w ↦ F.gammaFactor w * F.funVal w from
          funext F.rawPhiFunction_def]
        exact (hF.continuousAt_gammaFactor_of_re_pos hz_pos).mul
          ((hd.differentiableAt (isOpen_compl_singleton.mem_nhds hz1)).continuousAt)
      have hcs_pos : 0 < (1 - starRingEnd ℂ s).re := by simp; linarith
      have hphi := hF.phi_functionalEquation s (fun h ↦ by rw [h, Complex.zero_re] at hs0; linarith)
        (fun h ↦ by rw [h, Complex.one_re] at hs1; linarith)
      rw [F.phiFunction_eq_raw_of_continuousAt (hc s hs0 (fun h ↦ by
          rw [h, Complex.one_re] at hs1; linarith)), F.phiFunction_eq_raw_of_continuousAt
          (hc _ hcs_pos (fun h ↦ by have hre := congr_arg Complex.re h; simp at hre; linarith)),
        F.rawPhiFunction_def, F.rawPhiFunction_def, ← toGammaFactor_eval, ← toGammaFactor_eval]
        at hphi
      simpa [GammaFactor.conjEval_def, map_mul, map_sub, map_one, mul_assoc] using hphi
    · rw [show F.toExtendedSelbergFunction.xiFunction F.toGammaFactor = F.xiFunction from
        funext F.toExtendedSelbergFunction_xiFunction]
      exact hF.xi_finiteOrder

end SelbergLFunction

/-- The constant function $1$ belongs to the extended Selberg class $\mathcal{S}^\sharp$. -/
theorem isExtendedSelbergClass_one :
    SelbergLFunction.one.toExtendedSelbergFunction.IsExtendedSelbergClass :=
  SelbergLFunction.isSelbergClass_one.isExtendedSelbergClass (by
    rw [show SelbergLFunction.one.funVal = fun _ ↦ (1 : ℂ) from funext SelbergLFunction.one_funVal]
    exact (differentiable_const (1 : ℂ)).differentiableOn)

/-- The Riemann zeta function belongs to the extended Selberg class $\mathcal{S}^\sharp$. -/
theorem isExtendedSelbergClass_riemannZeta :
    SelbergLFunction.riemannZeta.toExtendedSelbergFunction.IsExtendedSelbergClass :=
  SelbergLFunction.isSelbergClass_riemannZeta.isExtendedSelbergClass (fun s hs ↦ by
    rw [show SelbergLFunction.riemannZeta.funVal = riemannZeta from
      funext SelbergLFunction.riemannZeta_funVal]
    exact (differentiableAt_riemannZeta hs).differentiableWithinAt)

/-- The identically zero function fails `IsExtendedSelbergClass`. -/
theorem not_isExtendedSelbergClass_identicallyZero :
    ¬ SelbergLFunction.identicallyZero.toExtendedSelbergFunction.IsExtendedSelbergClass := by
  rintro ⟨_, _, ⟨s, _, hs⟩, _⟩
  exact hs (SelbergLFunction.identicallyZero_funVal s)

/-- A Gamma factor with vanishing conductor fails `GammaFactor.IsAdmissible`. -/
theorem not_isAdmissible_zeroConductor :
    ¬ ({ omega := 1, conductor := 0, factors := 0 } : GammaFactor).IsAdmissible :=
  fun h ↦ lt_irrefl (0 : ℝ) h.conductor_pos

/-- A Gamma factor with vanishing root number fails `GammaFactor.IsAdmissible`. -/
theorem not_isAdmissible_zeroRootNumber :
    ¬ ({ omega := 0, conductor := 1, factors := 0 } : GammaFactor).IsAdmissible :=
  fun h ↦ by have hn := h.norm_omega; simp at hn

/-- An admissible Gamma factor with shift $\mu = 1$ fails `GammaFactor.IsReduced`. -/
theorem not_isReduced_shiftOne :
    ({ omega := 1, conductor := 1, factors := {(1, 1)} } : GammaFactor).IsAdmissible ∧
      ¬ ({ omega := 1, conductor := 1, factors := {(1, 1)} } : GammaFactor).IsReduced := by
  refine ⟨⟨by simp, zero_lt_one, fun p hp ↦ ?_⟩, fun hred ↦ ?_⟩
  · simp only [Multiset.mem_singleton] at hp
    subst hp
    norm_num
  · have hlt := hred.shift_re_lt_one (p := (1, 1)) (by simp)
    norm_num at hlt

end SelbergClass
