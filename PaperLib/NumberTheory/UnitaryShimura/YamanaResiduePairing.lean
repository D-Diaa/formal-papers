module

public import PaperLib.NumberTheory.UnitaryShimura.NormGaussSum
public import PaperLib.NumberTheory.UnitaryShimura.OscillatorHermitianTheta
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regularized Unitary Siegel--Weil Formula and the Rallis Inner Product Pairing

Capelli, Casimir, and Hecke boundary-annihilating polynomials at the Siegel--Weil critical point
$s_0 = (m - n)/2$, regularized unitary theta integrals $I^{\mathrm{reg}}(g; \varphi)$, independence
of the regularizing operator, Laurent leading-term and normalized Eisenstein residue calculus
(Ichino 2004, *Math. Z.* 247, 241--277), doubling seesaw unfolding and the Rallis inner product
formula (Yamana 2014, *Invent. Math.* 196, 651--732), low-rank ($n = 0, 1$) evaluations over
$\mathbb{Q}(\sqrt{-3})$, and sharpness counterexamples.

## Main declarations

* `UnitaryShimura.siegelWeilPoint`, `UnitaryShimura.boundaryParam`, `UnitaryShimura.capelliFactor`,
  `UnitaryShimura.capelliBoundaryPoly`, `UnitaryShimura.casimirFactor`,
  `UnitaryShimura.casimirBoundaryPoly`, `UnitaryShimura.eval_capelliBoundaryPoly_boundaryParam`,
  `UnitaryShimura.eval_capelliBoundaryPoly_siegelWeilPoint`,
  `UnitaryShimura.eval_capelliBoundaryPoly_siegelWeilPoint_ne_zero`,
  `UnitaryShimura.eval_casimirBoundaryPoly_boundaryParam`,
  `UnitaryShimura.eval_casimirBoundaryPoly_neg_boundaryParam`,
  `UnitaryShimura.eval_casimirBoundaryPoly_siegelWeilPoint`,
  `UnitaryShimura.eval_casimirBoundaryPoly_siegelWeilPoint_ne_zero_iff`:
  Siegel--Weil critical parameter, boundary induced parameters $s_k = s_0 - k$, chiral Capelli
  factorial scalar $c_P(s_0) = r! \neq 0$, and second-range symmetric Casimir dichotomy.
* `UnitaryShimura.oscPolyAction`, `UnitaryShimura.regThetaIntegral`, `UnitaryShimura.ichinoKappa`,
  `UnitaryShimura.oscPolyAction_comm_actG`, `UnitaryShimura.oscPolyAction_comm_actH`,
  `UnitaryShimura.integral_dualPairThetaKernel_oscPolyAction_eq`,
  `UnitaryShimura.regThetaIntegral_eq_thetaIntegral`,
  `UnitaryShimura.regThetaIntegral_indep_of_dvd`,
  `UnitaryShimura.regThetaIntegral_ratG_invariant`,
  `UnitaryShimura.regThetaIntegral_actH_invariant`,
  `UnitaryShimura.ichinoKappa_eq_two_of_le`, `UnitaryShimura.ichinoKappa_eq_one_of_lt`:
  polynomial oscillator operators $\omega(P)$, regularized theta integrals, agreement with
  convergent integrals, and independence of the regularizing polynomial.
* `UnitaryShimura.HasLeadingLaurentTerm`, `UnitaryShimura.IsSiegelWeilResiduePair`,
  `UnitaryShimura.HasLeadingLaurentTerm.unique`, `UnitaryShimura.HasLeadingLaurentTerm.add`,
  `UnitaryShimura.HasLeadingLaurentTerm.const_mul`,
  `UnitaryShimura.hasLeadingLaurentTerm_zero_of_continuousAt`,
  `UnitaryShimura.tendsto_normalizedEisenstein_of_simple_pole`,
  `UnitaryShimura.siegelWeil_normalized_eq_deriv_mul_regThetaIntegral`:
  punctured Laurent leading-term calculus and normalized Siegel Eisenstein residue identification.
* `UnitaryShimura.dualPairThetaLift`, `UnitaryShimura.quotientPeterssonInner`,
  `UnitaryShimura.dualPairDoubledThetaKernel`, `UnitaryShimura.seesawDoublingZeta`,
  `UnitaryShimura.dualPairDoubledThetaKernel_eq_mul_conj`,
  `UnitaryShimura.dualPairThetaLift_add_left`, `UnitaryShimura.dualPairThetaLift_smul_left`,
  `UnitaryShimura.dualPairThetaLift_ratH_invariant`,
  `UnitaryShimura.quotientPeterssonInner_dualPairThetaLift_eq_convergent_doubling`,
  `UnitaryShimura.quotientPeterssonInner_dualPairThetaLift_eq_reg_doubling`,
  `UnitaryShimura.rallis_inner_product_laurent`, `UnitaryShimura.rallis_norm_sq_laurent`,
  `UnitaryShimura.dualPairThetaLift_nonvanishing_iff_zeta_leading_ne_zero`,
  `UnitaryShimura.dualPairThetaLift_ae_ne_zero_iff_zeta_leading_ne_zero`:
  doubling seesaw factorization, Rallis inner product theorem, and $L^2$-nonvanishing criterion.
* `UnitaryShimura.pos1Space`, `UnitaryShimura.dualPairThetaKernel_genus_zero`,
  `UnitaryShimura.thetaIntegral_genus_zero`, `UnitaryShimura.pos1Space_anisotropic`,
  `UnitaryShimura.sig11Space_isotropic_witness`, `UnitaryShimura.sig21Space_weilRange_witness`,
  `UnitaryShimura.quadNorm3_unit_card_eq_six`,
  `UnitaryShimura.not_integrableOn_outside_weilRange_u11`,
  `UnitaryShimura.casimirBoundaryPoly_vanishes_at_s0_u11`,
  `UnitaryShimura.not_integrableOn_unkilled_second_boundary`:
  genus $n = 0, 1$ evaluations over $\mathbb{Q}(\sqrt{-3})$ and sharpness counterexamples.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped ComplexConjugate Real Topology

namespace UnitaryShimura

/-! ### 1. Capelli, Casimir, and Hecke Boundary Annihilators at $s_0 = (m - n)/2$ -/

section BoundaryAnnihilators

/-- The Siegel--Weil critical point $s_0(m, n) = (m - n)/2 \in \mathbb{C}$. -/
def siegelWeilPoint (m n : ℕ) : ℂ :=
  ((m : ℂ) - (n : ℂ)) / 2

@[scoped simp]
theorem siegelWeilPoint_def (m n : ℕ) :
    siegelWeilPoint m n = ((m : ℂ) - (n : ℂ)) / 2 :=
  rfl

/-- The $k$-th boundary induced parameter $s_k(m, n) = s_0(m, n) - k \in \mathbb{C}$. -/
def boundaryParam (m n k : ℕ) : ℂ :=
  siegelWeilPoint m n - (k : ℂ)

@[scoped simp]
theorem boundaryParam_def (m n k : ℕ) :
    boundaryParam m n k = siegelWeilPoint m n - (k : ℂ) :=
  rfl

/-- Single-wall chiral Capelli--Hecke linear factor $X - s_k(m, n) \in \mathbb{C}[X]$. -/
def capelliFactor (m n k : ℕ) : ℂ[X] :=
  Polynomial.X - Polynomial.C (boundaryParam m n k)

@[scoped simp]
theorem capelliFactor_eval (m n k : ℕ) (z : ℂ) :
    (capelliFactor m n k).eval z = z - boundaryParam m n k := by
  simp [capelliFactor]

/-- Degree-$r$ Capelli--Hecke boundary annihilator
$P^{\mathrm{Cap}}_{m, n, r}(X) = \prod_{k = 1}^r (X - s_k(m, n)) \in \mathbb{C}[X]$. -/
def capelliBoundaryPoly (m n r : ℕ) : ℂ[X] :=
  ∏ k ∈ Finset.Icc 1 r, capelliFactor m n k

/-- Single-wall symmetric Casimir quadratic factor $X^2 - s_k(m, n)^2 \in \mathbb{C}[X]$. -/
def casimirFactor (m n k : ℕ) : ℂ[X] :=
  Polynomial.X ^ 2 - Polynomial.C (boundaryParam m n k ^ 2)

@[scoped simp]
theorem casimirFactor_eval (m n k : ℕ) (z : ℂ) :
    (casimirFactor m n k).eval z = z ^ 2 - boundaryParam m n k ^ 2 := by
  simp [casimirFactor]

/-- Degree-$2r$ symmetric Casimir boundary annihilator
$P^{\mathrm{Cas}}_{m, n, r}(X) = \prod_{k = 1}^r (X^2 - s_k(m, n)^2) \in \mathbb{C}[X]$. -/
def casimirBoundaryPoly (m n r : ℕ) : ℂ[X] :=
  ∏ k ∈ Finset.Icc 1 r, casimirFactor m n k

/-- $P^{\mathrm{Cap}}_{m, n, r}$ annihilates every boundary parameter $s_k(m, n)$ for
$1 \le k \le r$. -/
theorem eval_capelliBoundaryPoly_boundaryParam {m n r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    (capelliBoundaryPoly m n r).eval (boundaryParam m n k) = 0 := by
  rw [capelliBoundaryPoly, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hk1, hkr⟩) ?_
  rw [capelliFactor_eval, sub_self]

private lemma prod_Icc_cast_eq_factorial :
    ∀ r : ℕ, (∏ k ∈ Finset.Icc 1 r, (k : ℂ)) = (r.factorial : ℂ)
  | 0 => by simp
  | r + 1 => by
    rw [Finset.prod_Icc_succ_top (by omega), prod_Icc_cast_eq_factorial r, Nat.factorial_succ,
      Nat.cast_mul, mul_comm]

/-- At the Siegel--Weil critical point $s_0(m, n)$,
$P^{\mathrm{Cap}}_{m, n, r}(s_0(m, n)) = r!$. -/
theorem eval_capelliBoundaryPoly_siegelWeilPoint (m n r : ℕ) :
    (capelliBoundaryPoly m n r).eval (siegelWeilPoint m n) = (r.factorial : ℂ) := by
  rw [capelliBoundaryPoly, Polynomial.eval_prod]
  have hterm : ∀ k ∈ Finset.Icc 1 r,
      (capelliFactor m n k).eval (siegelWeilPoint m n) = (k : ℂ) := fun k _ ↦ by
    rw [capelliFactor_eval, boundaryParam_def]
    ring
  rw [Finset.prod_congr rfl hterm, prod_Icc_cast_eq_factorial]

/-- Nonvanishing scalar $P^{\mathrm{Cap}}_{m, n, r}(s_0(m, n)) \neq 0$ for every $(m, n, r)$. -/
theorem eval_capelliBoundaryPoly_siegelWeilPoint_ne_zero (m n r : ℕ) :
    (capelliBoundaryPoly m n r).eval (siegelWeilPoint m n) ≠ 0 := by
  rw [eval_capelliBoundaryPoly_siegelWeilPoint]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)

/-- $P^{\mathrm{Cas}}_{m, n, r}$ annihilates $+s_k(m, n)$ for every $1 \le k \le r$. -/
theorem eval_casimirBoundaryPoly_boundaryParam {m n r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    (casimirBoundaryPoly m n r).eval (boundaryParam m n k) = 0 := by
  rw [casimirBoundaryPoly, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hk1, hkr⟩) ?_
  rw [casimirFactor_eval, sub_self]

/-- $P^{\mathrm{Cas}}_{m, n, r}$ annihilates $-s_k(m, n)$ for every $1 \le k \le r$. -/
theorem eval_casimirBoundaryPoly_neg_boundaryParam {m n r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    (casimirBoundaryPoly m n r).eval (-boundaryParam m n k) = 0 := by
  rw [casimirBoundaryPoly, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hk1, hkr⟩) ?_
  rw [casimirFactor_eval, neg_sq, sub_self]

/-- Exact evaluation $P^{\mathrm{Cas}}_{m, n, r}(s_0(m, n)) =
r! \prod_{k = 1}^r (m - n - k)$. -/
theorem eval_casimirBoundaryPoly_siegelWeilPoint (m n r : ℕ) :
    (casimirBoundaryPoly m n r).eval (siegelWeilPoint m n) =
      (r.factorial : ℂ) * ∏ k ∈ Finset.Icc 1 r, ((m : ℂ) - (n : ℂ) - (k : ℂ)) := by
  rw [casimirBoundaryPoly, Polynomial.eval_prod]
  have hterm : ∀ k ∈ Finset.Icc 1 r,
      (casimirFactor m n k).eval (siegelWeilPoint m n) =
        (k : ℂ) * ((m : ℂ) - (n : ℂ) - (k : ℂ)) := fun k _ ↦ by
    rw [casimirFactor_eval, boundaryParam_def, siegelWeilPoint_def]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, prod_Icc_cast_eq_factorial]

/-- **Second-range Casimir dichotomy**: $P^{\mathrm{Cas}}_{m, n, r}(s_0(m, n)) \neq 0$ if and only
if $m \neq n + k$ for every $1 \le k \le r$. -/
theorem eval_casimirBoundaryPoly_siegelWeilPoint_ne_zero_iff (m n r : ℕ) :
    (casimirBoundaryPoly m n r).eval (siegelWeilPoint m n) ≠ 0 ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ r → m ≠ n + k := by
  rw [eval_casimirBoundaryPoly_siegelWeilPoint, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  constructor
  · rintro ⟨_, hprod⟩ k hk1 hkr hmn
    apply hprod k (Finset.mem_Icc.mpr ⟨hk1, hkr⟩)
    rw [hmn]
    push_cast
    ring
  · intro hall
    refine ⟨hrf, fun k hk h0 ↦ ?_⟩
    obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
    have hcast : (m : ℂ) = ((n + k : ℕ) : ℂ) := by
      push_cast
      linear_combination h0
    exact hall k hk1 hkr (Nat.cast_injective hcast)

end BoundaryAnnihilators

/-! ### 2. Regularized Unitary Theta Integrals and Independence of Regularizer -/

section RegularizedTheta

/-- Polynomial oscillator operator $\omega(P) = P(D) \in \mathrm{End}_{\mathbb{C}}(\Phi)$ induced
by algebra evaluation of $P \in \mathbb{C}[X]$ at a central operator $D$. -/
def oscPolyAction {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ]
    (D : Module.End ℂ Φ) (P : ℂ[X]) : Module.End ℂ Φ :=
  Polynomial.aeval D P

@[scoped simp]
theorem oscPolyAction_def {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ]
    (D : Module.End ℂ Φ) (P : ℂ[X]) :
    oscPolyAction D P = Polynomial.aeval D P :=
  rfl

/-- The **regularized global theta integral**
$I^{\mathrm{reg}}(g; \varphi, \mu_H, D, P, s_0) =
P(s_0)^{-1} \int_H \Theta(g, h; P(D)\varphi)\,d\mu_H(h)$. -/
def regThetaIntegral {G H X Φ : Type*} [Monoid G] [Monoid H] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (D : Module.End ℂ Φ) (P : ℂ[X]) (s₀ : ℂ) (g : G) (φ : Φ) : ℂ :=
  (P.eval s₀)⁻¹ * thetaIntegral ev ωG ωH μH g (oscPolyAction D P φ)

@[scoped simp]
theorem regThetaIntegral_def {G H X Φ : Type*} [Monoid G] [Monoid H] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (D : Module.End ℂ Φ) (P : ℂ[X]) (s₀ : ℂ) (g : G) (φ : Φ) :
    regThetaIntegral ev ωG ωH μH D P s₀ g φ =
      (P.eval s₀)⁻¹ * thetaIntegral ev ωG ωH μH g (oscPolyAction D P φ) :=
  rfl

/-- The **Ichino Siegel--Weil multiplicity constant** $\kappa(m, n) = 2$ for $m \le n$ and $1$
for $m > n$ (Ichino 2004, *Math. Z.* 247, Theorem 1.1). -/
def ichinoKappa (m n : ℕ) : ℝ :=
  if m ≤ n then 2 else 1

@[scoped simp]
theorem ichinoKappa_def (m n : ℕ) :
    ichinoKappa m n = if m ≤ n then 2 else 1 :=
  rfl

private lemma end_pow_comm {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ]
    (D T : Module.End ℂ Φ) (hcomm : ∀ φ : Φ, D (T φ) = T (D φ)) :
    ∀ (j : ℕ) (φ : Φ), (D ^ j) (T φ) = T ((D ^ j) φ)
  | 0, _ => rfl
  | j + 1, φ => by
    rw [pow_succ' D j, mul_apply_eq_comp, mul_apply_eq_comp, end_pow_comm D T hcomm j φ, hcomm]

private lemma oscPolyAction_comm_end {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ]
    (D T : Module.End ℂ Φ) (hcomm : ∀ φ : Φ, D (T φ) = T (D φ)) (P : ℂ[X]) (φ : Φ) :
    oscPolyAction D P (T φ) = T (oscPolyAction D P φ) := by
  rw [oscPolyAction_def]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | monomial j c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul, end_pow_comm D T hcomm j φ]

/-- If $D$ commutes with $\omega_G(g)$, then $\omega(P) = P(D)$ commutes with $\omega_G(g)$. -/
theorem oscPolyAction_comm_actG {G Φ : Type*} [Monoid G] [AddCommGroup Φ] [Module ℂ Φ]
    (ωG : Representation ℂ G Φ) (D : Module.End ℂ Φ) (g : G)
    (hcomm : ∀ φ : Φ, D (ωG g φ) = ωG g (D φ)) (P : ℂ[X]) (φ : Φ) :
    oscPolyAction D P (ωG g φ) = ωG g (oscPolyAction D P φ) :=
  oscPolyAction_comm_end D (ωG g) hcomm P φ

/-- If $D$ commutes with $\omega_H(h)$, then $\omega(P) = P(D)$ commutes with $\omega_H(h)$. -/
theorem oscPolyAction_comm_actH {H Φ : Type*} [Monoid H] [AddCommGroup Φ] [Module ℂ Φ]
    (ωH : Representation ℂ H Φ) (D : Module.End ℂ Φ) (h : H)
    (hcomm : ∀ φ : Φ, D (ωH h φ) = ωH h (D φ)) (P : ℂ[X]) (φ : Φ) :
    oscPolyAction D P (ωH h φ) = ωH h (oscPolyAction D P φ) :=
  oscPolyAction_comm_end D (ωH h) hcomm P φ

private lemma thetaIntegral_pow_eq {G H X Φ : Type*} [Monoid G] [Monoid H] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ) (μH : Measure H)
    (D : Module.End ℂ Φ) (s₀ : ℂ) (g : G) (ψ : Φ)
    (heig : ∀ j : ℕ,
      thetaIntegral ev ωG ωH μH g (D ((D ^ j) ψ)) =
        s₀ * thetaIntegral ev ωG ωH μH g ((D ^ j) ψ)) :
    ∀ j : ℕ, thetaIntegral ev ωG ωH μH g ((D ^ j) ψ) = s₀ ^ j * thetaIntegral ev ωG ωH μH g ψ
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ' D j, mul_apply_eq_comp, heig j,
      thetaIntegral_pow_eq ev ωG ωH μH D s₀ g ψ heig j, pow_succ', mul_assoc]

private lemma oscPolyAction_convergent_aux {G H X Φ : Type*} [Monoid G] [Monoid H]
    [MeasurableSpace H] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (D : Module.End ℂ Φ) (s₀ : ℂ) (g : G) (ψ : Φ)
    (hsum : ∀ (j : ℕ) (h : H), Summable (ev (ωG g (ωH h ((D ^ j) ψ)))))
    (hint : ∀ j : ℕ, Integrable (fun h : H ↦ dualPairThetaKernel ev ωG ωH g h ((D ^ j) ψ)) μH)
    (heig : ∀ j : ℕ,
      thetaIntegral ev ωG ωH μH g (D ((D ^ j) ψ)) =
        s₀ * thetaIntegral ev ωG ωH μH g ((D ^ j) ψ))
    (P : ℂ[X]) :
    (∀ h : H, Summable (ev (ωG g (ωH h (oscPolyAction D P ψ))))) ∧
      Integrable (fun h : H ↦ dualPairThetaKernel ev ωG ωH g h (oscPolyAction D P ψ)) μH ∧
      thetaIntegral ev ωG ωH μH g (oscPolyAction D P ψ) =
        P.eval s₀ * thetaIntegral ev ωG ωH μH g ψ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨hsp, hip, hep⟩ := hp
    obtain ⟨hsq, hiq, heq⟩ := hq
    have hact : oscPolyAction D (p + q) ψ = oscPolyAction D p ψ + oscPolyAction D q ψ := by
      rw [oscPolyAction_def, oscPolyAction_def, oscPolyAction_def, map_add, LinearMap.add_apply]
    refine ⟨fun h ↦ ?_, ?_, ?_⟩
    · rw [hact, map_add, map_add, map_add]
      exact (hsp h).add (hsq h)
    · have hker :
          (fun h : H ↦ dualPairThetaKernel ev ωG ωH g h (oscPolyAction D (p + q) ψ)) =
            fun h : H ↦
              dualPairThetaKernel ev ωG ωH g h (oscPolyAction D p ψ) +
                dualPairThetaKernel ev ωG ωH g h (oscPolyAction D q ψ) := by
        ext h
        rw [hact, dualPairThetaKernel_add ev ωG ωH g h (hsp h) (hsq h)]
      rw [hker]
      exact hip.add hiq
    · rw [thetaIntegral_def]
      have hker : ∀ h : H,
          dualPairThetaKernel ev ωG ωH g h (oscPolyAction D (p + q) ψ) =
            dualPairThetaKernel ev ωG ωH g h (oscPolyAction D p ψ) +
              dualPairThetaKernel ev ωG ωH g h (oscPolyAction D q ψ) := fun h ↦ by
        rw [hact, dualPairThetaKernel_add ev ωG ωH g h (hsp h) (hsq h)]
      simp_rw [hker]
      rw [integral_add hip hiq, ← thetaIntegral_def, ← thetaIntegral_def, hep, heq,
        Polynomial.eval_add, add_mul]
  | monomial j c =>
    have hact : oscPolyAction D (Polynomial.monomial j c) ψ = c • ((D ^ j) ψ) := by
      rw [oscPolyAction_def, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, LinearMap.smul_apply]
    refine ⟨fun h ↦ ?_, ?_, ?_⟩
    · rw [hact, map_smul, map_smul, map_smul]
      exact (hsum j h).const_smul c
    · have hker :
          (fun h : H ↦
            dualPairThetaKernel ev ωG ωH g h (oscPolyAction D (Polynomial.monomial j c) ψ)) =
          fun h : H ↦ c * dualPairThetaKernel ev ωG ωH g h ((D ^ j) ψ) := by
        ext h
        rw [hact, dualPairThetaKernel_smul]
      rw [hker]
      exact (hint j).const_mul c
    · rw [thetaIntegral_def]
      simp_rw [hact, dualPairThetaKernel_smul]
      rw [integral_const_mul, ← thetaIntegral_def,
        thetaIntegral_pow_eq ev ωG ωH μH D s₀ g ψ heig j, Polynomial.eval_monomial, mul_assoc]

/-- Polynomial eigenfunctional identity on convergent test vectors:
$\int_H \Theta(g, h; P(D)\psi)\,d\mu_H(h) = P(s_0) \int_H \Theta(g, h; \psi)\,d\mu_H(h)$. -/
theorem integral_dualPairThetaKernel_oscPolyAction_eq {G H X Φ : Type*} [Monoid G] [Monoid H]
    [MeasurableSpace H] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (D : Module.End ℂ Φ) (s₀ : ℂ) (g : G) (ψ : Φ)
    (hsum : ∀ (j : ℕ) (h : H), Summable (ev (ωG g (ωH h ((D ^ j) ψ)))))
    (hint : ∀ j : ℕ, Integrable (fun h : H ↦ dualPairThetaKernel ev ωG ωH g h ((D ^ j) ψ)) μH)
    (heig : ∀ j : ℕ,
      thetaIntegral ev ωG ωH μH g (D ((D ^ j) ψ)) =
        s₀ * thetaIntegral ev ωG ωH μH g ((D ^ j) ψ))
    (P : ℂ[X]) :
    thetaIntegral ev ωG ωH μH g (oscPolyAction D P ψ) =
      P.eval s₀ * thetaIntegral ev ωG ωH μH g ψ :=
  (oscPolyAction_convergent_aux ev ωG ωH μH D s₀ g ψ hsum hint heig P).2.2

/-- **Agreement in the convergent Weil range**: when $\psi$ satisfies the convergent integrability
and $s_0$-eigenvalue hypotheses and $P(s_0) \neq 0$, the regularized theta integral equals the
convergent theta integral. -/
theorem regThetaIntegral_eq_thetaIntegral {G H X Φ : Type*} [Monoid G] [Monoid H]
    [MeasurableSpace H] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (D : Module.End ℂ Φ) {P : ℂ[X]} {s₀ : ℂ} (hP : P.eval s₀ ≠ 0)
    (g : G) (ψ : Φ)
    (hsum : ∀ (j : ℕ) (h : H), Summable (ev (ωG g (ωH h ((D ^ j) ψ)))))
    (hint : ∀ j : ℕ, Integrable (fun h : H ↦ dualPairThetaKernel ev ωG ωH g h ((D ^ j) ψ)) μH)
    (heig : ∀ j : ℕ,
      thetaIntegral ev ωG ωH μH g (D ((D ^ j) ψ)) =
        s₀ * thetaIntegral ev ωG ωH μH g ((D ^ j) ψ)) :
    regThetaIntegral ev ωG ωH μH D P s₀ g ψ = thetaIntegral ev ωG ωH μH g ψ := by
  rw [regThetaIntegral_def,
    integral_dualPairThetaKernel_oscPolyAction_eq ev ωG ωH μH D s₀ g ψ hsum hint heig P,
    ← mul_assoc, inv_mul_cancel₀ hP, one_mul]

/-- **Independence of the regularizing polynomial** (Ichino 2004, Lemma 2.3): if $P_0 \mid P$,
$P(s_0) \neq 0$, and the base regularized vector $\psi_0 = P_0(D)\varphi$ lies in the convergent
eigenregime, then $I^{\mathrm{reg}}$ for $P$ equals $I^{\mathrm{reg}}$ for $P_0$. -/
theorem regThetaIntegral_indep_of_dvd {G H X Φ : Type*} [Monoid G] [Monoid H]
    [MeasurableSpace H] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (D : Module.End ℂ Φ) {P₀ P : ℂ[X]} {s₀ : ℂ}
    (hdvd : P₀ ∣ P) (hP : P.eval s₀ ≠ 0) (g : G) (φ : Φ)
    (hsum : ∀ (j : ℕ) (h : H),
      Summable (ev (ωG g (ωH h ((D ^ j) (oscPolyAction D P₀ φ))))))
    (hint : ∀ j : ℕ,
      Integrable
        (fun h : H ↦ dualPairThetaKernel ev ωG ωH g h ((D ^ j) (oscPolyAction D P₀ φ))) μH)
    (heig : ∀ j : ℕ,
      thetaIntegral ev ωG ωH μH g (D ((D ^ j) (oscPolyAction D P₀ φ))) =
        s₀ * thetaIntegral ev ωG ωH μH g ((D ^ j) (oscPolyAction D P₀ φ))) :
    regThetaIntegral ev ωG ωH μH D P s₀ g φ = regThetaIntegral ev ωG ωH μH D P₀ s₀ g φ := by
  obtain ⟨Q, rfl⟩ := hdvd
  rw [Polynomial.eval_mul] at hP
  have hP₀ : P₀.eval s₀ ≠ 0 := left_ne_zero_of_mul hP
  have hQ : Q.eval s₀ ≠ 0 := right_ne_zero_of_mul hP
  have hfact : oscPolyAction D (P₀ * Q) φ = oscPolyAction D Q (oscPolyAction D P₀ φ) := by
    rw [mul_comm P₀ Q, oscPolyAction_def, oscPolyAction_def, oscPolyAction_def, map_mul,
      mul_apply_eq_comp]
  rw [regThetaIntegral_def, regThetaIntegral_def, hfact,
    integral_dualPairThetaKernel_oscPolyAction_eq ev ωG ωH μH D s₀ g
      (oscPolyAction D P₀ φ) hsum hint heig Q,
    Polynomial.eval_mul]
  field_simp [hP₀, hQ]

/-- Left $\gamma$-automorphy of $I^{\mathrm{reg}}$ from kernel invariance at $P(D)\varphi$. -/
theorem regThetaIntegral_ratG_invariant {G H X Φ : Type*} [Monoid G] [Monoid H]
    [MeasurableSpace H] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (D : Module.End ℂ Φ) (P : ℂ[X]) (s₀ : ℂ) {γ g : G} {φ : Φ}
    (hγ : ∀ h : H,
      dualPairThetaKernel ev ωG ωH (γ * g) h (oscPolyAction D P φ) =
        dualPairThetaKernel ev ωG ωH g h (oscPolyAction D P φ)) :
    regThetaIntegral ev ωG ωH μH D P s₀ (γ * g) φ = regThetaIntegral ev ωG ωH μH D P s₀ g φ := by
  rw [regThetaIntegral_def, regThetaIntegral_def, thetaIntegral_ratG_invariant ev ωG ωH μH hγ]

/-- Right $H$-invariance of $I^{\mathrm{reg}}$ when $D$ commutes with $\omega_H(h_0)$ and $\mu_H$
is right-invariant. -/
theorem regThetaIntegral_actH_invariant {G H X Φ : Type*} [Monoid G] [Group H]
    [MeasurableSpace H] [MeasurableMul H] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) [μH.IsMulRightInvariant]
    (D : Module.End ℂ Φ) (P : ℂ[X]) (s₀ : ℂ) (g : G) (h₀ : H)
    (hcomm : ∀ ψ : Φ, D (ωH h₀ ψ) = ωH h₀ (D ψ)) (φ : Φ) :
    regThetaIntegral ev ωG ωH μH D P s₀ g (ωH h₀ φ) =
      regThetaIntegral ev ωG ωH μH D P s₀ g φ := by
  rw [regThetaIntegral_def, regThetaIntegral_def, oscPolyAction_comm_actH ωH D h₀ hcomm P φ,
    thetaIntegral_actH_invariant]

/-- In the second-range / low-rank regime $m \le n$, $\kappa(m, n) = 2$. -/
theorem ichinoKappa_eq_two_of_le {m n : ℕ} (hmn : m ≤ n) :
    ichinoKappa m n = 2 := by
  simp [ichinoKappa_def, hmn]

/-- In the high-rank regime $n < m$, $\kappa(m, n) = 1$. -/
theorem ichinoKappa_eq_one_of_lt {m n : ℕ} (hmn : n < m) :
    ichinoKappa m n = 1 := by
  simp [ichinoKappa_def, not_le.mpr hmn]

end RegularizedTheta

/-! ### 3. Siegel--Weil Laurent Leading-Term and Residue Calculus -/

section LaurentSiegelWeil

/-- Order-$d$ Laurent leading term $L \in \mathbb{C}$ of $F : \mathbb{C} \to \mathbb{C}$ at $s_0$:
$\lim_{s \to s_0, s \neq s_0} (s - s_0)^d F(s) = L$. -/
def HasLeadingLaurentTerm (d : ℕ) (s₀ : ℂ) (F : ℂ → ℂ) (L : ℂ) : Prop :=
  Tendsto (fun s : ℂ ↦ (s - s₀) ^ d * F s) (𝓝[≠] s₀) (𝓝 L)

@[scoped simp]
theorem hasLeadingLaurentTerm_iff (d : ℕ) (s₀ : ℂ) (F : ℂ → ℂ) (L : ℂ) :
    HasLeadingLaurentTerm d s₀ F L ↔
      Tendsto (fun s : ℂ ↦ (s - s₀) ^ d * F s) (𝓝[≠] s₀) (𝓝 L) :=
  Iff.rfl

/-- An order-$d$ **Siegel--Weil residue pair** links the Laurent leading term of a Siegel
Eisenstein family $E(g, s; \varphi)$ at $s_0(m, n)$ to
$\kappa(m, n) \, I^{\mathrm{reg}}$ up to $c_0 \in \mathbb{C}^\times$. -/
def IsSiegelWeilResiduePair {G H X Φ : Type*} [Monoid G] [Monoid H] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (D : Module.End ℂ Φ) (P : ℂ[X]) (m n d : ℕ)
    (E : G → ℂ → Φ → ℂ) (c₀ : ℂ) : Prop :=
  c₀ ≠ 0 ∧ ∀ (g : G) (φ : Φ),
    HasLeadingLaurentTerm d (siegelWeilPoint m n) (fun s ↦ E g s φ)
      (c₀ * (ichinoKappa m n : ℂ) *
        regThetaIntegral ev ωG ωH μH D P (siegelWeilPoint m n) g φ)

/-- Uniqueness of the order-$d$ Laurent leading term at $s_0 \in \mathbb{C}$. -/
theorem HasLeadingLaurentTerm.unique {d : ℕ} {s₀ : ℂ} {F : ℂ → ℂ} {L₁ L₂ : ℂ}
    (h₁ : HasLeadingLaurentTerm d s₀ F L₁) (h₂ : HasLeadingLaurentTerm d s₀ F L₂) :
    L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Additive linearity of order-$d$ Laurent leading terms. -/
theorem HasLeadingLaurentTerm.add {d : ℕ} {s₀ : ℂ} {F₁ F₂ : ℂ → ℂ} {L₁ L₂ : ℂ}
    (h₁ : HasLeadingLaurentTerm d s₀ F₁ L₁) (h₂ : HasLeadingLaurentTerm d s₀ F₂ L₂) :
    HasLeadingLaurentTerm d s₀ (fun s ↦ F₁ s + F₂ s) (L₁ + L₂) := by
  rw [hasLeadingLaurentTerm_iff] at h₁ h₂ ⊢
  simp_rw [mul_add]
  exact Tendsto.add h₁ h₂

/-- Complex scalar linearity of order-$d$ Laurent leading terms. -/
theorem HasLeadingLaurentTerm.const_mul {d : ℕ} {s₀ : ℂ} {F : ℂ → ℂ} {L : ℂ} (c : ℂ)
    (h : HasLeadingLaurentTerm d s₀ F L) :
    HasLeadingLaurentTerm d s₀ (fun s ↦ c * F s) (c * L) := by
  rw [hasLeadingLaurentTerm_iff] at h ⊢
  have hmul : (fun s : ℂ ↦ (s - s₀) ^ d * (c * F s)) =
      fun s : ℂ ↦ c * ((s - s₀) ^ d * F s) := by
    ext s
    ring
  rw [hmul]
  exact Tendsto.const_mul c h

/-- Holomorphic specialization ($d = 0$): if $F$ is continuous at $s_0$, then $F$ has order-$0$
Laurent leading term $F(s_0)$. -/
theorem hasLeadingLaurentTerm_zero_of_continuousAt {s₀ : ℂ} {F : ℂ → ℂ}
    (hF : ContinuousAt F s₀) :
    HasLeadingLaurentTerm 0 s₀ F (F s₀) := by
  rw [hasLeadingLaurentTerm_iff]
  simp_rw [pow_zero, one_mul]
  exact hF.tendsto.mono_left nhdsWithin_le_nhds

/-- **Order-$0$ holomorphic Siegel--Weil pair construction**: any Eisenstein family $E$ that is
continuous at $s_0(m, n)$ with value $c_0 \, \kappa(m, n) \, I^{\mathrm{reg}}(g; \varphi)$ forms
an order-$0$ Siegel--Weil residue pair. -/
theorem isSiegelWeilResiduePair_zero_of_continuousAt {G H X Φ : Type*} [Monoid G]
    [Monoid H] [MeasurableSpace H] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (D : Module.End ℂ Φ) (P : ℂ[X]) (m n : ℕ)
    {E : G → ℂ → Φ → ℂ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hcont : ∀ (g : G) (φ : Φ), ContinuousAt (fun s ↦ E g s φ) (siegelWeilPoint m n))
    (heval : ∀ (g : G) (φ : Φ), E g (siegelWeilPoint m n) φ =
      c₀ * (ichinoKappa m n : ℂ) *
        regThetaIntegral ev ωG ωH μH D P (siegelWeilPoint m n) g φ) :
    IsSiegelWeilResiduePair ev ωG ωH μH D P m n 0 E c₀ := by
  refine ⟨hc₀, fun g φ ↦ ?_⟩
  rw [← heval g φ]
  exact hasLeadingLaurentTerm_zero_of_continuousAt (hcont g φ)

/-- **Order-$1$ polar Siegel--Weil pair construction**: a simple-pole Eisenstein family
$(s - s_0(m, n))^{-1} c_0 \, \kappa(m, n) \, I^{\mathrm{reg}}(g; \varphi) +
H_{\mathrm{hol}}(g, s; \varphi)$ with $H_{\mathrm{hol}}$ continuous at $s_0(m, n)$ forms an
order-$1$ Siegel--Weil residue pair. -/
theorem isSiegelWeilResiduePair_one_of_polar {G H X Φ : Type*} [Monoid G]
    [Monoid H] [MeasurableSpace H] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (D : Module.End ℂ Φ) (P : ℂ[X]) (m n : ℕ)
    {Hhol : G → ℂ → Φ → ℂ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hcont : ∀ (g : G) (φ : Φ), ContinuousAt (fun s ↦ Hhol g s φ) (siegelWeilPoint m n)) :
    IsSiegelWeilResiduePair ev ωG ωH μH D P m n 1
      (fun g s φ ↦
        (s - siegelWeilPoint m n)⁻¹ *
          (c₀ * (ichinoKappa m n : ℂ) *
            regThetaIntegral ev ωG ωH μH D P (siegelWeilPoint m n) g φ) +
        Hhol g s φ)
      c₀ := by
  refine ⟨hc₀, fun g φ ↦ ?_⟩
  let s₀ := siegelWeilPoint m n
  let R := c₀ * (ichinoKappa m n : ℂ) * regThetaIntegral ev ωG ωH μH D P s₀ g φ
  rw [hasLeadingLaurentTerm_iff]
  have hlin : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝[≠] s₀) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℂ ↦ s - s₀) s₀ := continuousAt_id.sub continuousAt_const
    simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hhol : Tendsto (fun s : ℂ ↦ (s - s₀) * Hhol g s φ) (𝓝[≠] s₀) (𝓝 0) := by
    simpa [zero_mul] using hlin.mul ((hcont g φ).tendsto.mono_left nhdsWithin_le_nhds)
  have hsum : Tendsto (fun s : ℂ ↦ R + (s - s₀) * Hhol g s φ) (𝓝[≠] s₀) (𝓝 R) := by
    simpa [add_zero] using tendsto_const_nhds.add hhol
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  change R + (s - s₀) * Hhol g s φ = (s - s₀) ^ 1 * ((s - s₀)⁻¹ * R + Hhol g s φ)
  rw [pow_one, mul_add, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- **Normalized simple-pole Eisenstein conversion**: if $F$ has order-$1$ residue $R$ at $s_0$
and $b(s_0) = 0$ with `HasDerivAt b b' s₀`, then $\lim_{s \to s_0, s \neq s_0} b(s) F(s) = b' R$. -/
theorem tendsto_normalizedEisenstein_of_simple_pole {s₀ R b' : ℂ} {F b : ℂ → ℂ}
    (hres : HasLeadingLaurentTerm 1 s₀ F R) (hb0 : b s₀ = 0) (hb' : HasDerivAt b b' s₀) :
    Tendsto (fun s : ℂ ↦ b s * F s) (𝓝[≠] s₀) (𝓝 (b' * R)) := by
  have hslope : Tendsto (slope b s₀) (𝓝[≠] s₀) (𝓝 b') :=
    hasDerivAt_iff_tendsto_slope.mp hb'
  have hprod : Tendsto (fun s : ℂ ↦ slope b s₀ s * ((s - s₀) ^ 1 * F s)) (𝓝[≠] s₀) (𝓝 (b' * R)) :=
    hslope.mul hres
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  change slope b s₀ s * ((s - s₀) ^ 1 * F s) = b s * F s
  rw [slope_def_field, hb0, sub_zero, pow_one]
  field_simp [hne]

/-- **Normalized Siegel--Weil residue identity** (Ichino 2004, Theorem 4.1): for an order-$1$
Siegel--Weil residue pair, normalizing $E(g, s; \varphi)$ by a factor $b(s)$ with $b(s_0) = 0$ and
derivative $b'(s_0)$ evaluates $\lim_{s \to s_0, s \neq s_0} b(s) E(g, s; \varphi)$ to
$b'(s_0) \, c_0 \, \kappa(m, n) \, I^{\mathrm{reg}}(g; \varphi)$. -/
theorem siegelWeil_normalized_eq_deriv_mul_regThetaIntegral {G H X Φ : Type*} [Monoid G]
    [Monoid H] [MeasurableSpace H] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) (D : Module.End ℂ Φ) (P : ℂ[X])
    (m n : ℕ) {E : G → ℂ → Φ → ℂ} {c₀ : ℂ}
    (hpair : IsSiegelWeilResiduePair ev ωG ωH μH D P m n 1 E c₀)
    {b : ℂ → ℂ} {b' : ℂ} (hb0 : b (siegelWeilPoint m n) = 0)
    (hb' : HasDerivAt b b' (siegelWeilPoint m n)) (g : G) (φ : Φ) :
    Tendsto (fun s : ℂ ↦ b s * E g s φ) (𝓝[≠] siegelWeilPoint m n)
      (𝓝 (b' * (c₀ * (ichinoKappa m n : ℂ) *
        regThetaIntegral ev ωG ωH μH D P (siegelWeilPoint m n) g φ))) :=
  tendsto_normalizedEisenstein_of_simple_pole (hpair.2 g φ) hb0 hb'

end LaurentSiegelWeil

/-! ### 4. Doubling Seesaw Unfolding and the Rallis Inner Product Formula -/

section RallisInnerProduct

/-- The **theta lift** $\Theta_\varphi(f)(h) =
\int_{G_1} \Theta(g, h; \varphi) \, \overline{f(g)} \, d\mu_G(g)$. -/
def dualPairThetaLift {G₁ H X Φ : Type*} [Monoid G₁] [Monoid H] [MeasurableSpace G₁]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G₁ Φ) (ωH : Representation ℂ H Φ)
    (μG : Measure G₁) (f : G₁ → ℂ) (φ : Φ) (h : H) : ℂ :=
  ∫ g : G₁, dualPairThetaKernel ev ωG ωH g h φ * conj (f g) ∂μG

@[scoped simp]
theorem dualPairThetaLift_apply {G₁ H X Φ : Type*} [Monoid G₁] [Monoid H] [MeasurableSpace G₁]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G₁ Φ) (ωH : Representation ℂ H Φ)
    (μG : Measure G₁) (f : G₁ → ℂ) (φ : Φ) (h : H) :
    dualPairThetaLift ev ωG ωH μG f φ h =
      ∫ g : G₁, dualPairThetaKernel ev ωG ωH g h φ * conj (f g) ∂μG :=
  rfl

/-- The **quotient Petersson inner product** $\langle F_1, F_2 \rangle_{\mu_H} =
\int_H F_1(h) \, \overline{F_2(h)} \, d\mu_H(h)$. -/
def quotientPeterssonInner {H : Type*} [MeasurableSpace H] (μH : Measure H)
    (F₁ F₂ : H → ℂ) : ℂ :=
  ∫ h : H, F₁ h * conj (F₂ h) ∂μH

@[scoped simp]
theorem quotientPeterssonInner_def {H : Type*} [MeasurableSpace H] (μH : Measure H)
    (F₁ F₂ : H → ℂ) :
    quotientPeterssonInner μH F₁ F₂ = ∫ h : H, F₁ h * conj (F₂ h) ∂μH :=
  rfl

/-- The **doubled theta kernel** $\Theta^\square(g_1, g_2, h; \varphi_1, \varphi_2)$
over $X \times X$. -/
def dualPairDoubledThetaKernel {G₁ H X Φ : Type*} [Monoid G₁] [Monoid H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G₁ Φ) (ωH : Representation ℂ H Φ)
    (g₁ g₂ : G₁) (h : H) (φ₁ φ₂ : Φ) : ℂ :=
  ∑' p : X × X,
    ev (ωG g₁ (ωH h φ₁)) p.1 * conj (ev (ωG g₂ (ωH h φ₂)) p.2)

@[scoped simp]
theorem dualPairDoubledThetaKernel_def {G₁ H X Φ : Type*} [Monoid G₁] [Monoid H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G₁ Φ) (ωH : Representation ℂ H Φ)
    (g₁ g₂ : G₁) (h : H) (φ₁ φ₂ : Φ) :
    dualPairDoubledThetaKernel ev ωG ωH g₁ g₂ h φ₁ φ₂ =
      ∑' p : X × X,
        ev (ωG g₁ (ωH h φ₁)) p.1 * conj (ev (ωG g₂ (ωH h φ₂)) p.2) :=
  rfl

/-- The **Piatetski-Shapiro--Rallis seesaw doubling zeta integral**
$Z(s; f_1, f_2, \mathcal{E}, \mu_G) =
\int_{G_1 \times G_1} \overline{f_1(g_1)} \, f_2(g_2) \, \mathcal{E}((g_1, g_2), s) \,
d(\mu_G \otimes \mu_G)$. -/
def seesawDoublingZeta {G₁ : Type*} [MeasurableSpace G₁] (μG : Measure G₁)
    (f₁ f₂ : G₁ → ℂ) (ℰ : G₁ × G₁ → ℂ → ℂ) (s : ℂ) : ℂ :=
  ∫ p : G₁ × G₁, conj (f₁ p.1) * f₂ p.2 * ℰ p s ∂(μG.prod μG)

@[scoped simp]
theorem seesawDoublingZeta_def {G₁ : Type*} [MeasurableSpace G₁] (μG : Measure G₁)
    (f₁ f₂ : G₁ → ℂ) (ℰ : G₁ × G₁ → ℂ → ℂ) (s : ℂ) :
    seesawDoublingZeta μG f₁ f₂ ℰ s =
      ∫ p : G₁ × G₁, conj (f₁ p.1) * f₂ p.2 * ℰ p s ∂(μG.prod μG) :=
  rfl

/-- **Doubling seesaw factorization**: under absolute summability on $X$,
$\Theta^\square(g_1, g_2, h; \varphi_1, \varphi_2) =
\Theta(g_1, h; \varphi_1) \, \overline{\Theta(g_2, h; \varphi_2)}$. -/
theorem dualPairDoubledThetaKernel_eq_mul_conj {G₁ H X Φ : Type*} [Monoid G₁] [Monoid H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G₁ Φ) (ωH : Representation ℂ H Φ)
    (g₁ g₂ : G₁) (h : H) {φ₁ φ₂ : Φ}
    (hs₁ : Summable fun x : X ↦ ‖ev (ωG g₁ (ωH h φ₁)) x‖)
    (hs₂ : Summable fun x : X ↦ ‖ev (ωG g₂ (ωH h φ₂)) x‖) :
    dualPairDoubledThetaKernel ev ωG ωH g₁ g₂ h φ₁ φ₂ =
      dualPairThetaKernel ev ωG ωH g₁ h φ₁ * conj (dualPairThetaKernel ev ωG ωH g₂ h φ₂) := by
  have hs₂_conj : Summable fun x : X ↦ ‖conj (ev (ωG g₂ (ωH h φ₂)) x)‖ := by
    simpa only [Complex.norm_conj] using hs₂
  rw [dualPairDoubledThetaKernel_def, dualPairThetaKernel_def, dualPairThetaKernel_def,
    Complex.conj_tsum]
  exact (tsum_mul_tsum_of_summable_norm hs₁ hs₂_conj).symm

/-- Conjugate-additivity of the theta lift in $f$. -/
theorem dualPairThetaLift_add_left {G₁ H X Φ : Type*} [Monoid G₁] [Monoid H] [MeasurableSpace G₁]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G₁ Φ) (ωH : Representation ℂ H Φ)
    (μG : Measure G₁) {f₁ f₂ : G₁ → ℂ} (φ : Φ) (h : H)
    (hi₁ : Integrable (fun g : G₁ ↦ dualPairThetaKernel ev ωG ωH g h φ * conj (f₁ g)) μG)
    (hi₂ : Integrable (fun g : G₁ ↦ dualPairThetaKernel ev ωG ωH g h φ * conj (f₂ g)) μG) :
    dualPairThetaLift ev ωG ωH μG (fun g ↦ f₁ g + f₂ g) φ h =
      dualPairThetaLift ev ωG ωH μG f₁ φ h + dualPairThetaLift ev ωG ωH μG f₂ φ h := by
  rw [dualPairThetaLift_apply, dualPairThetaLift_apply, dualPairThetaLift_apply]
  have hpt : (fun g : G₁ ↦ dualPairThetaKernel ev ωG ωH g h φ * conj (f₁ g + f₂ g)) =
      fun g : G₁ ↦
        dualPairThetaKernel ev ωG ωH g h φ * conj (f₁ g) +
          dualPairThetaKernel ev ωG ωH g h φ * conj (f₂ g) := by
    ext g
    rw [map_add, mul_add]
  rw [hpt]
  exact integral_add hi₁ hi₂

/-- Conjugate-scalar homogeneity of the theta lift in $f$:
$\Theta_\varphi(c \cdot f)(h) = \overline{c} \, \Theta_\varphi(f)(h)$. -/
theorem dualPairThetaLift_smul_left {G₁ H X Φ : Type*} [Monoid G₁] [Monoid H] [MeasurableSpace G₁]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G₁ Φ) (ωH : Representation ℂ H Φ)
    (μG : Measure G₁) (c : ℂ) (f : G₁ → ℂ) (φ : Φ) (h : H) :
    dualPairThetaLift ev ωG ωH μG (fun g ↦ c * f g) φ h =
      conj c * dualPairThetaLift ev ωG ωH μG f φ h := by
  rw [dualPairThetaLift_apply, dualPairThetaLift_apply]
  have hpt : (fun g : G₁ ↦ dualPairThetaKernel ev ωG ωH g h φ * conj (c * f g)) =
      fun g : G₁ ↦ conj c * (dualPairThetaKernel ev ωG ωH g h φ * conj (f g)) := by
    ext g
    rw [map_mul]
    ring
  rw [hpt, integral_const_mul]

/-- Rational $\mathrm{U}(V)(K)$-automorphy of the theta lift $\Theta_\varphi(f)$. -/
theorem dualPairThetaLift_ratH_invariant {G₁ H X Φ : Type*} [Monoid G₁] [Monoid H]
    [MeasurableSpace G₁] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) {ωG : Representation ℂ G₁ Φ} {ωH : Representation ℂ H Φ}
    (hcomm : IsDualPairRep ωG ωH) (μG : Measure G₁) (f : G₁ → ℂ) (φ : Φ)
    {δ : H} (σδ : X ≃ X) (hδ : ∀ (ψ : Φ) (x : X), ev (ωH δ ψ) x = ev ψ (σδ.symm x))
    (h : H) :
    dualPairThetaLift ev ωG ωH μG f φ (δ * h) = dualPairThetaLift ev ωG ωH μG f φ h := by
  rw [dualPairThetaLift_apply, dualPairThetaLift_apply]
  have hpt : ∀ g : G₁,
      dualPairThetaKernel ev ωG ωH g (δ * h) φ = dualPairThetaKernel ev ωG ωH g h φ :=
    fun g ↦ dualPairThetaKernel_ratH_invariant ev hcomm g σδ hδ h φ
  simp_rw [hpt]

/-- **Convergent Rallis seesaw unfolding**: under joint integrability on $H \times (G_1 \times G_1)$
and $X$-norm summability, the Petersson inner product of theta lifts unfolds into the doubled
theta integral over $G_1 \times G_1$. -/
theorem quotientPeterssonInner_dualPairThetaLift_eq_convergent_doubling {G₁ H X Φ : Type*}
    [Monoid G₁] [Monoid H] [MeasurableSpace G₁] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G₁ Φ) (ωH : Representation ℂ H Φ)
    (μG : Measure G₁) [SFinite μG] (μH : Measure H) [SFinite μH]
    (f₁ f₂ : G₁ → ℂ) (φ₁ φ₂ : Φ)
    (hs₁ : ∀ (g₁ : G₁) (h : H), Summable fun x : X ↦ ‖ev (ωG g₁ (ωH h φ₁)) x‖)
    (hs₂ : ∀ (g₂ : G₁) (h : H), Summable fun x : X ↦ ‖ev (ωG g₂ (ωH h φ₂)) x‖)
    (hint : Integrable
      (fun q : H × (G₁ × G₁) ↦
        conj (f₁ q.2.1) * f₂ q.2.2 *
          dualPairDoubledThetaKernel ev ωG ωH q.2.1 q.2.2 q.1 φ₁ φ₂)
      (μH.prod (μG.prod μG))) :
    quotientPeterssonInner μH
        (dualPairThetaLift ev ωG ωH μG f₁ φ₁) (dualPairThetaLift ev ωG ωH μG f₂ φ₂) =
      ∫ p : G₁ × G₁,
        conj (f₁ p.1) * f₂ p.2 *
          (∫ h : H, dualPairDoubledThetaKernel ev ωG ωH p.1 p.2 h φ₁ φ₂ ∂μH) ∂(μG.prod μG) := by
  rw [quotientPeterssonInner_def]
  have hinner_eq : ∀ h : H,
      dualPairThetaLift ev ωG ωH μG f₁ φ₁ h * conj (dualPairThetaLift ev ωG ωH μG f₂ φ₂ h) =
        ∫ p : G₁ × G₁,
          conj (f₁ p.1) * f₂ p.2 *
            dualPairDoubledThetaKernel ev ωG ωH p.1 p.2 h φ₁ φ₂ ∂(μG.prod μG) :=
    fun h ↦ by
      rw [dualPairThetaLift_apply, dualPairThetaLift_apply, ← integral_conj, ← integral_prod_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [dualPairDoubledThetaKernel_eq_mul_conj ev ωG ωH p.1 p.2 h (hs₁ p.1 h) (hs₂ p.2 h),
        map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
  simp_rw [hinner_eq]
  rw [MeasureTheory.integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [integral_const_mul]

/-- **Regularized Rallis seesaw identity**: swapping integration on $H \times (G_1 \times G_1)$
expresses $\langle \Theta_{\varphi_1}(f_1), \Theta_{\varphi_2}(f_2) \rangle_{\mu_H}$ as the
doubled integral against $I^{\square,\mathrm{reg}}(g_1, g_2) =
c_P^{-1} \int_H \Theta^{\square,\mathrm{reg}}\,d\mu_H$. -/
theorem quotientPeterssonInner_dualPairThetaLift_eq_reg_doubling {G₁ H X Φ : Type*}
    [Monoid G₁] [Monoid H] [MeasurableSpace G₁] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G₁ Φ) (ωH : Representation ℂ H Φ)
    (μG : Measure G₁) [SFinite μG] (μH : Measure H) [SFinite μH]
    (f₁ f₂ : G₁ → ℂ) (φ₁ φ₂ : Φ) (cP : ℂ)
    (Θreg : G₁ × G₁ → H → ℂ)
    (hreg_eq : quotientPeterssonInner μH
        (dualPairThetaLift ev ωG ωH μG f₁ φ₁) (dualPairThetaLift ev ωG ωH μG f₂ φ₂) =
      cP⁻¹ * ∫ h : H,
        (∫ p : G₁ × G₁, conj (f₁ p.1) * f₂ p.2 * Θreg p h ∂(μG.prod μG)) ∂μH)
    (hint : Integrable
      (fun q : H × (G₁ × G₁) ↦ conj (f₁ q.2.1) * f₂ q.2.2 * Θreg q.2 q.1)
      (μH.prod (μG.prod μG))) :
    quotientPeterssonInner μH
        (dualPairThetaLift ev ωG ωH μG f₁ φ₁) (dualPairThetaLift ev ωG ωH μG f₂ φ₂) =
      ∫ p : G₁ × G₁,
        conj (f₁ p.1) * f₂ p.2 * (cP⁻¹ * ∫ h : H, Θreg p h ∂μH) ∂(μG.prod μG) := by
  rw [hreg_eq, MeasureTheory.integral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [integral_const_mul]
  ring

/-- **Rallis inner product formula via evaluated / residue doubling** (Yamana 2014, *Invent. Math.*
196, Theorem 2.1 and Section 10): under regularized seesaw unfolding and dominated order-$d$
Laurent convergence of the doubled Siegel Eisenstein series $\mathcal{E}((g_1, g_2), s)$ to
$c_0 \, I^{\square,\mathrm{reg}}(g_1, g_2)$ at $s_0$, the doubling zeta integral
$Z(s; f_1, f_2, \mathcal{E}, \mu_G)$ has order-$d$ Laurent leading term
$c_0 \langle \Theta_{\varphi_1}(f_1), \Theta_{\varphi_2}(f_2) \rangle_{\mu_H}$ at $s_0$. -/
theorem rallis_inner_product_laurent {G₁ H X Φ : Type*}
    [Monoid G₁] [Monoid H] [MeasurableSpace G₁] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G₁ Φ) (ωH : Representation ℂ H Φ)
    (μG : Measure G₁) [SFinite μG] (μH : Measure H) [SFinite μH]
    (f₁ f₂ : G₁ → ℂ) (φ₁ φ₂ : Φ) (cP c₀ : ℂ) (d : ℕ) (s₀ : ℂ)
    (Θreg : G₁ × G₁ → H → ℂ) (ℰ : G₁ × G₁ → ℂ → ℂ) (B : G₁ × G₁ → ℝ)
    (hreg_eq : quotientPeterssonInner μH
        (dualPairThetaLift ev ωG ωH μG f₁ φ₁) (dualPairThetaLift ev ωG ωH μG f₂ φ₂) =
      cP⁻¹ * ∫ h : H,
        (∫ p : G₁ × G₁, conj (f₁ p.1) * f₂ p.2 * Θreg p h ∂(μG.prod μG)) ∂μH)
    (hint : Integrable
      (fun q : H × (G₁ × G₁) ↦ conj (f₁ q.2.1) * f₂ q.2.2 * Θreg q.2 q.1)
      (μH.prod (μG.prod μG)))
    (hmeas : ∀ᶠ s : ℂ in 𝓝[≠] s₀,
      AEStronglyMeasurable
        (fun p : G₁ × G₁ ↦ (s - s₀) ^ d * (conj (f₁ p.1) * f₂ p.2 * ℰ p s))
        (μG.prod μG))
    (hB_int : Integrable B (μG.prod μG))
    (hbound : ∀ᶠ s : ℂ in 𝓝[≠] s₀, ∀ᵐ p : G₁ × G₁ ∂(μG.prod μG),
      ‖(s - s₀) ^ d * (conj (f₁ p.1) * f₂ p.2 * ℰ p s)‖ ≤ B p)
    (hsw : ∀ᵐ p : G₁ × G₁ ∂(μG.prod μG),
      HasLeadingLaurentTerm d s₀ (fun s ↦ ℰ p s)
        (c₀ * (cP⁻¹ * ∫ h : H, Θreg p h ∂μH))) :
    HasLeadingLaurentTerm d s₀ (fun s ↦ seesawDoublingZeta μG f₁ f₂ ℰ s)
      (c₀ * quotientPeterssonInner μH
        (dualPairThetaLift ev ωG ωH μG f₁ φ₁) (dualPairThetaLift ev ωG ωH μG f₂ φ₂)) := by
  rw [hasLeadingLaurentTerm_iff]
  have hpull : ∀ s : ℂ,
      (s - s₀) ^ d * seesawDoublingZeta μG f₁ f₂ ℰ s =
        ∫ p : G₁ × G₁,
          (s - s₀) ^ d * (conj (f₁ p.1) * f₂ p.2 * ℰ p s) ∂(μG.prod μG) := fun s ↦ by
    rw [seesawDoublingZeta_def, ← integral_const_mul]
  simp_rw [hpull]
  have hlim_ae : ∀ᵐ p : G₁ × G₁ ∂(μG.prod μG),
      Tendsto (fun s : ℂ ↦ (s - s₀) ^ d * (conj (f₁ p.1) * f₂ p.2 * ℰ p s)) (𝓝[≠] s₀)
        (𝓝 (c₀ * (conj (f₁ p.1) * f₂ p.2 * (cP⁻¹ * ∫ h : H, Θreg p h ∂μH)))) := by
    filter_upwards [hsw] with p hp
    rw [hasLeadingLaurentTerm_iff] at hp
    have hmul : Tendsto
        (fun s : ℂ ↦ (conj (f₁ p.1) * f₂ p.2) * ((s - s₀) ^ d * ℰ p s)) (𝓝[≠] s₀)
        (𝓝 ((conj (f₁ p.1) * f₂ p.2) * (c₀ * (cP⁻¹ * ∫ h : H, Θreg p h ∂μH)))) :=
      Tendsto.const_mul (conj (f₁ p.1) * f₂ p.2) hp
    have hfn : (fun s : ℂ ↦ (conj (f₁ p.1) * f₂ p.2) * ((s - s₀) ^ d * ℰ p s)) =
        fun s : ℂ ↦ (s - s₀) ^ d * (conj (f₁ p.1) * f₂ p.2 * ℰ p s) := by
      ext s
      ring
    have hval : (conj (f₁ p.1) * f₂ p.2) * (c₀ * (cP⁻¹ * ∫ h : H, Θreg p h ∂μH)) =
        c₀ * (conj (f₁ p.1) * f₂ p.2 * (cP⁻¹ * ∫ h : H, Θreg p h ∂μH)) := by
      ring
    rwa [hfn, hval] at hmul
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    B hmeas hbound hB_int hlim_ae
  rw [integral_const_mul, ← quotientPeterssonInner_dualPairThetaLift_eq_reg_doubling
    ev ωG ωH μG μH f₁ f₂ φ₁ φ₂ cP Θreg hreg_eq hint] at htend
  exact htend

/-- **Diagonal Rallis $L^2$-norm formula**: for $f_1 = f_2 = f$ and
$\varphi_1 = \varphi_2 = \varphi$,
the order-$d$ Laurent leading term of $Z(s; f, f, \mathcal{E}, \mu_G)$ at $s_0$ equals
$c_0 \int_H \|\Theta_\varphi(f)(h)\|^2\,d\mu_H(h)$. -/
theorem rallis_norm_sq_laurent {G₁ H X Φ : Type*}
    [Monoid G₁] [Monoid H] [MeasurableSpace G₁] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G₁ Φ) (ωH : Representation ℂ H Φ)
    (μG : Measure G₁) [SFinite μG] (μH : Measure H) [SFinite μH]
    (f : G₁ → ℂ) (φ : Φ) (cP c₀ : ℂ) (d : ℕ) (s₀ : ℂ)
    (Θreg : G₁ × G₁ → H → ℂ) (ℰ : G₁ × G₁ → ℂ → ℂ) (B : G₁ × G₁ → ℝ)
    (hreg_eq : quotientPeterssonInner μH
        (dualPairThetaLift ev ωG ωH μG f φ) (dualPairThetaLift ev ωG ωH μG f φ) =
      cP⁻¹ * ∫ h : H,
        (∫ p : G₁ × G₁, conj (f p.1) * f p.2 * Θreg p h ∂(μG.prod μG)) ∂μH)
    (hint : Integrable
      (fun q : H × (G₁ × G₁) ↦ conj (f q.2.1) * f q.2.2 * Θreg q.2 q.1)
      (μH.prod (μG.prod μG)))
    (hmeas : ∀ᶠ s : ℂ in 𝓝[≠] s₀,
      AEStronglyMeasurable
        (fun p : G₁ × G₁ ↦ (s - s₀) ^ d * (conj (f p.1) * f p.2 * ℰ p s))
        (μG.prod μG))
    (hB_int : Integrable B (μG.prod μG))
    (hbound : ∀ᶠ s : ℂ in 𝓝[≠] s₀, ∀ᵐ p : G₁ × G₁ ∂(μG.prod μG),
      ‖(s - s₀) ^ d * (conj (f p.1) * f p.2 * ℰ p s)‖ ≤ B p)
    (hsw : ∀ᵐ p : G₁ × G₁ ∂(μG.prod μG),
      HasLeadingLaurentTerm d s₀ (fun s ↦ ℰ p s)
        (c₀ * (cP⁻¹ * ∫ h : H, Θreg p h ∂μH))) :
    HasLeadingLaurentTerm d s₀ (fun s ↦ seesawDoublingZeta μG f f ℰ s)
      (c₀ * ((∫ h : H, ‖dualPairThetaLift ev ωG ωH μG f φ h‖ ^ 2 ∂μH : ℝ) : ℂ)) := by
  have hmain := rallis_inner_product_laurent ev ωG ωH μG μH f f φ φ cP c₀ d s₀
    Θreg ℰ B hreg_eq hint hmeas hB_int hbound hsw
  have hdiag : quotientPeterssonInner μH
        (dualPairThetaLift ev ωG ωH μG f φ) (dualPairThetaLift ev ωG ωH μG f φ) =
      ((∫ h : H, ‖dualPairThetaLift ev ωG ωH μG f φ h‖ ^ 2 ∂μH : ℝ) : ℂ) := by
    rw [quotientPeterssonInner_def]
    have hpt : ∀ h : H,
        dualPairThetaLift ev ωG ωH μG f φ h * conj (dualPairThetaLift ev ωG ωH μG f φ h) =
          ((‖dualPairThetaLift ev ωG ωH μG f φ h‖ ^ 2 : ℝ) : ℂ) := fun h ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hpt]
    exact integral_ofReal
  rwa [hdiag] at hmain

/-- **Yamana theta-lift $L^2$-nonvanishing criterion**: when $c_0 \neq 0$ and the diagonal
doubling zeta integral has order-$d$ Laurent leading term $L$ matching
$c_0 \int_H \|\Theta_\varphi(f)(h)\|^2\,d\mu_H(h)$, the $L^2$-norm squared is
strictly positive if and only if $L \neq 0$. -/
theorem dualPairThetaLift_nonvanishing_iff_zeta_leading_ne_zero {G₁ H X Φ : Type*}
    [Monoid G₁] [Monoid H] [MeasurableSpace G₁] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G₁ Φ) (ωH : Representation ℂ H Φ)
    (μG : Measure G₁) (μH : Measure H) (f : G₁ → ℂ) (φ : Φ)
    {c₀ L : ℂ} (hc₀ : c₀ ≠ 0) {d : ℕ} {s₀ : ℂ} {ℰ : G₁ × G₁ → ℂ → ℂ}
    (hnorm : HasLeadingLaurentTerm d s₀ (fun s ↦ seesawDoublingZeta μG f f ℰ s)
      (c₀ * ((∫ h : H, ‖dualPairThetaLift ev ωG ωH μG f φ h‖ ^ 2 ∂μH : ℝ) : ℂ)))
    (hL : HasLeadingLaurentTerm d s₀ (fun s ↦ seesawDoublingZeta μG f f ℰ s) L) :
    (0 < ∫ h : H, ‖dualPairThetaLift ev ωG ωH μG f φ h‖ ^ 2 ∂μH) ↔ L ≠ 0 := by
  have heq : L = c₀ * ((∫ h : H, ‖dualPairThetaLift ev ωG ωH μG f φ h‖ ^ 2 ∂μH : ℝ) : ℂ) :=
    hL.unique hnorm
  have hnn : 0 ≤ ∫ h : H, ‖dualPairThetaLift ev ωG ωH μG f φ h‖ ^ 2 ∂μH :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [heq, mul_ne_zero_iff]
  constructor
  · intro hpos
    exact ⟨hc₀, Complex.ofReal_ne_zero.mpr hpos.ne'⟩
  · rintro ⟨_, hne⟩
    exact lt_of_le_of_ne hnn (Ne.symm (Complex.ofReal_ne_zero.mp hne))

/-- **Almost-everywhere $L^2$-nonvanishing criterion**: for $\Theta_\varphi(f) \in L^2(H, \mu_H)$,
$\Theta_\varphi(f)$ does not vanish $\mu_H$-almost everywhere if and only if the order-$d$ Laurent
leading term $L$ of $Z(s; f, f, \mathcal{E}, \mu_G)$ at $s_0$ is nonzero. -/
theorem dualPairThetaLift_ae_ne_zero_iff_zeta_leading_ne_zero {G₁ H X Φ : Type*}
    [Monoid G₁] [Monoid H] [MeasurableSpace G₁] [MeasurableSpace H]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G₁ Φ) (ωH : Representation ℂ H Φ)
    (μG : Measure G₁) (μH : Measure H) (f : G₁ → ℂ) (φ : Φ)
    (hint_sq : Integrable (fun h : H ↦ ‖dualPairThetaLift ev ωG ωH μG f φ h‖ ^ 2) μH)
    {c₀ L : ℂ} (hc₀ : c₀ ≠ 0) {d : ℕ} {s₀ : ℂ} {ℰ : G₁ × G₁ → ℂ → ℂ}
    (hnorm : HasLeadingLaurentTerm d s₀ (fun s ↦ seesawDoublingZeta μG f f ℰ s)
      (c₀ * ((∫ h : H, ‖dualPairThetaLift ev ωG ωH μG f φ h‖ ^ 2 ∂μH : ℝ) : ℂ)))
    (hL : HasLeadingLaurentTerm d s₀ (fun s ↦ seesawDoublingZeta μG f f ℰ s) L) :
    (¬ ∀ᵐ h : H ∂μH, dualPairThetaLift ev ωG ωH μG f φ h = 0) ↔ L ≠ 0 := by
  have hpos : (0 < ∫ h : H, ‖dualPairThetaLift ev ωG ωH μG f φ h‖ ^ 2 ∂μH) ↔
      ¬ ∀ᵐ h : H ∂μH, dualPairThetaLift ev ωG ωH μG f φ h = 0 := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq, pos_iff_ne_zero]
    refine not_congr ?_
    have hset :
        (Function.support fun x : H ↦ ‖dualPairThetaLift ev ωG ωH μG f φ x‖ ^ 2) =
          {a : H | ¬dualPairThetaLift ev ωG ωH μG f φ a = 0} := by
      ext h
      simp [Function.mem_support]
    rw [ae_iff, hset]
  exact hpos.symm.trans
    (dualPairThetaLift_nonvanishing_iff_zeta_leading_ne_zero ev ωG ωH μG μH f φ hc₀ hnorm hL)

end RallisInnerProduct

/-! ### 5. Low-Rank ($n = 0, 1$) Evaluations over $\mathbb{Q}(\sqrt{-3})$ and Sharpness -/

section LowRankAndSharpness

/-- Rank-$1$ positive-definite Hermitian space $H_{1, 0} = (K^1, x_0 \overline{y_0})$ over
$K = \mathbb{Q}(\sqrt{-3})$. -/
def pos1Space : HermitianSpace QuadNeg3 conjNeg3 (Fin 1 → QuadNeg3) :=
  diagHermitianSpace conjNeg3 (involutive_of_ne_one conjNeg3_ne_one) ![1]

@[scoped simp]
theorem pos1Space_form (x y : Fin 1 → QuadNeg3) :
    pos1Space.form x y = x 0 * conjNeg3 (y 0) := by
  rw [pos1Space, diagHermitianSpace_form, Fin.sum_univ_one]
  simp

/-- **Genus $n = 0$ theta kernel evaluation**: on any one-element grid $X$ with unique point
$x_0 \in X$, $\Theta(g, h; \varphi) =
\mathrm{ev}(\omega_G(g)\omega_H(h)\varphi)(x_0)$. -/
theorem dualPairThetaKernel_genus_zero {G H X Φ : Type*} [Monoid G] [Monoid H] [Unique X]
    [AddCommGroup Φ] [Module ℂ Φ] (ev : Φ →ₗ[ℂ] (X → ℂ))
    (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (g : G) (h : H) (φ : Φ) :
    dualPairThetaKernel ev ωG ωH g h φ = ev (ωG g (ωH h φ)) default := by
  rw [dualPairThetaKernel_def, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]

/-- **Genus $n = 0$ theta integral evaluation**: on a probability-normalized quotient
$\mu_H(H) = 1$, if $H$ fixes evaluation at the unique origin $x_0 \in X$, then
$I(1; \varphi, \mu_H) = \mathrm{ev}(\varphi)(x_0)$. -/
theorem thetaIntegral_genus_zero {G H X Φ : Type*} [Monoid G] [Monoid H] [Unique X]
    [MeasurableSpace H] [AddCommGroup Φ] [Module ℂ Φ]
    (ev : Φ →ₗ[ℂ] (X → ℂ)) (ωG : Representation ℂ G Φ) (ωH : Representation ℂ H Φ)
    (μH : Measure H) [IsProbabilityMeasure μH]
    (φ : Φ) (hH : ∀ h : H, ev (ωH h φ) default = ev φ default) :
    thetaIntegral ev ωG ωH μH 1 φ = ev φ default := by
  rw [thetaIntegral_def]
  have hpt : ∀ h : H, dualPairThetaKernel ev ωG ωH 1 h φ = ev φ default := fun h ↦ by
    rw [dualPairThetaKernel_genus_zero, map_one]
    exact hH h
  simp_rw [hpt]
  rw [integral_const, probReal_univ, one_smul]

/-- **Strict anisotropy of `pos1Space`** over $\mathbb{Q}(\sqrt{-3})$:
$h(x, x) = 0 \implies x = 0$. -/
theorem pos1Space_anisotropic (x : Fin 1 → QuadNeg3) (hx : pos1Space.form x x = 0) :
    x = 0 := by
  have hx0 : x 0 = 0 := by
    rw [pos1Space_form, ← algebraMap_norm_eq_mul_conj conjNeg3_ne_one (x 0)] at hx
    have hnorm0 : Algebra.norm ℚ (x 0) = 0 :=
      (map_eq_zero_iff (algebraMap ℚ QuadNeg3) (algebraMap ℚ QuadNeg3).injective).mp hx
    by_contra hne
    exact norm_ne_zero_of_ne_zero conjNeg3_ne_one hne hnorm0
  funext i
  fin_cases i
  exact hx0

/-- `sig11Space` over $\mathbb{Q}(\sqrt{-3})$ has a nonzero isotropic vector $(1, 1)$ and lies
outside the genus-$1$ Weil convergence range ($m = 2 \not> 2$). -/
theorem sig11Space_isotropic_witness :
    (![1, 1] : Fin 2 → QuadNeg3) ≠ 0 ∧
      sig11Space.form ![1, 1] ![1, 1] = 0 ∧
      ¬ InWeilRange 2 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h10 : ((![1, 1] : Fin 2 → QuadNeg3) 0) = 0 := congrFun h0 0
    exact one_ne_zero h10
  · rw [sig11Space_def, diagHermitianSpace_form, Fin.sum_univ_two]
    simp
  · rw [inWeilRange_iff]
    omega

/-- `sig21Space` over $\mathbb{Q}(\sqrt{-3})$ has a nonzero isotropic vector $(1, 0, 1)$, lies
strictly inside the genus-$1$ Weil convergence range ($m = 3 > 2$), and has radial boundary
majorant integral $\int_1^\infty y^{\alpha_{3, 1}(1)}\,dy = 1$. -/
theorem sig21Space_weilRange_witness :
    (![1, 0, 1] : Fin 3 → QuadNeg3) ≠ 0 ∧
      sig21Space.form ![1, 0, 1] ![1, 0, 1] = 0 ∧
      InWeilRange 3 1 ∧
      IntegrableOn (fun y : ℝ ↦ y ^ boundaryIntegrandExp 3 1 1) (Ioi (1 : ℝ)) ∧
      (∫ y : ℝ in Ioi (1 : ℝ), y ^ boundaryIntegrandExp 3 1 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h10 : ((![1, 0, 1] : Fin 3 → QuadNeg3) 0) = 0 := congrFun h0 0
    exact one_ne_zero h10
  · rw [sig21Space_def, diagHermitianSpace_form, Fin.sum_univ_three]
    simp
  · rw [inWeilRange_iff]
    omega
  · exact (integrableOn_boundaryMajorant_iff (le_refl 1)).mpr (by omega)
  · rw [integral_boundaryMajorant_eq (le_refl 1) (by omega)]
    norm_num

/-- Exact cardinality $6$ of the unit norm locus
$\{(a, b) \in \mathbb{Z}^2 \mid Q_3(a, b) = a^2 + a b + b^2 = 1\}$ of
$\mathbb{Z}[\omega]^\times$. -/
theorem quadNorm3_unit_card_eq_six :
    Nat.card {p : ℤ × ℤ // quadNormForm 3 p.1 p.2 = 1} = 6 := by
  let S : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}
  have hmem : ∀ p : ℤ × ℤ, quadNormForm 3 p.1 p.2 = 1 ↔ p ∈ S := by
    rintro ⟨a, b⟩
    dsimp only
    constructor
    · intro h1
      have h4 := four_mul_quadNormForm (D := 3) (by norm_num) a b
      rw [h1] at h4
      have h4' : (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 := by
        push_cast at h4
        linarith
      have hb_le : b ≤ 1 := by nlinarith [sq_nonneg (2 * a + b)]
      have hb_ge : -1 ≤ b := by nlinarith [sq_nonneg (2 * a + b)]
      have ha_le : a ≤ 1 := by nlinarith [sq_nonneg b]
      have ha_ge : -1 ≤ a := by nlinarith [sq_nonneg b]
      rw [quadNormForm_def] at h1
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with rfl | rfl | rfl
      · rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with rfl | rfl | rfl
        · omega
        · omega
        · omega
      · rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with rfl | rfl | rfl
        · omega
        · omega
        · omega
      · rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with rfl | rfl | rfl
        · omega
        · omega
        · omega
    · intro hp
      rw [quadNormForm_def]
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
  let e : {p : ℤ × ℤ // quadNormForm 3 p.1 p.2 = 1} ≃ {p : ℤ × ℤ // p ∈ S} :=
    Equiv.subtypeEquivRight hmem
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- **Sharpness Counterexample 1**: Outside the Weil range at $(m, n, k) = (2, 1, 1)$
(split $\mathrm{U}(1, 1)$ paired with $\mathrm{U}(1, 1)$), the boundary radial majorant
$y \mapsto y^{\alpha_{2, 1}(1)} = y^{-1}$ is not integrable on $(1, \infty)$. -/
theorem not_integrableOn_outside_weilRange_u11 :
    ¬ IntegrableOn (fun y : ℝ ↦ y ^ boundaryIntegrandExp 2 1 1) (Ioi (1 : ℝ)) := by
  rw [integrableOn_boundaryMajorant_iff (le_refl 1)]
  omega

/-- **Sharpness Counterexample 2**: At $(m, n, r) = (2, 1, 1)$, the symmetric Casimir boundary
annihilator $P^{\mathrm{Cas}}_{2, 1, 1}$ kills $s_1 = -1/2$ yet vanishes at $s_0 = 1/2$
($c_P(s_0) = 0$), whereas the chiral Capelli--Hecke polynomial $P^{\mathrm{Cap}}_{2, 1, 1}$
satisfies $P^{\mathrm{Cap}}_{2, 1, 1}(s_1) = 0$ and $P^{\mathrm{Cap}}_{2, 1, 1}(s_0) = 1 \neq 0$. -/
theorem casimirBoundaryPoly_vanishes_at_s0_u11 :
    (casimirBoundaryPoly 2 1 1).eval (boundaryParam 2 1 1) = 0 ∧
      (casimirBoundaryPoly 2 1 1).eval (siegelWeilPoint 2 1) = 0 ∧
      (capelliBoundaryPoly 2 1 1).eval (boundaryParam 2 1 1) = 0 ∧
      (capelliBoundaryPoly 2 1 1).eval (siegelWeilPoint 2 1) = 1 := by
  refine ⟨eval_casimirBoundaryPoly_boundaryParam (le_refl 1) (le_refl 1), ?_,
    eval_capelliBoundaryPoly_boundaryParam (le_refl 1) (le_refl 1), ?_⟩
  · rw [eval_casimirBoundaryPoly_siegelWeilPoint]
    norm_num
  · rw [eval_capelliBoundaryPoly_siegelWeilPoint]
    norm_num

/-- **Sharpness Counterexample 3**: At $(m, n, r) = (4, 3, 2)$, the single-wall factor
$L_{4, 3, 1}(X)$ satisfies $L_{4, 3, 1}(s_0) = 1 \neq 0$ and kills the $k = 1$ boundary wall, yet
leaves the $k = 2$ boundary term $y \mapsto \mathrm{Re}(L_{4, 3, 1}(s_2)) \, y^{\alpha_{4, 3}(2)}$
non-integrable on $(1, \infty)$. -/
theorem not_integrableOn_unkilled_second_boundary :
    (capelliFactor 4 3 1).eval (siegelWeilPoint 4 3) = 1 ∧
      (capelliFactor 4 3 1).eval (boundaryParam 4 3 1) = 0 ∧
      ¬ IntegrableOn
        (fun y : ℝ ↦
          ((capelliFactor 4 3 1).eval (boundaryParam 4 3 2)).re *
            y ^ boundaryIntegrandExp 4 3 2)
        (Ioi (1 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [capelliFactor_eval, boundaryParam_def, siegelWeilPoint_def]
    norm_num
  · rw [capelliFactor_eval, sub_self]
  · have hre : ((capelliFactor 4 3 1).eval (boundaryParam 4 3 2)).re = -1 := by
      rw [capelliFactor_eval, boundaryParam_def, boundaryParam_def, siegelWeilPoint_def]
      norm_num
    rw [hre]
    intro hint
    have hneg : IntegrableOn
        (fun y : ℝ ↦ (-1 : ℝ) * ((-1 : ℝ) * y ^ boundaryIntegrandExp 4 3 2)) (Ioi (1 : ℝ)) :=
      hint.const_mul (-1 : ℝ)
    have hint_pos : IntegrableOn (fun y : ℝ ↦ y ^ boundaryIntegrandExp 4 3 2) (Ioi (1 : ℝ)) :=
      hneg.congr_fun (fun y _ ↦ by ring) measurableSet_Ioi
    have hlt := (integrableOn_boundaryMajorant_iff (by omega : 1 ≤ 2)).mp hint_pos
    omega

end LowRankAndSharpness

end UnitaryShimura
