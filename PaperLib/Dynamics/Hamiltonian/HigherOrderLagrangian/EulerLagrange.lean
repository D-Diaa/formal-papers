module

public import PaperLib.Dynamics.Hamiltonian.HigherOrderLagrangian.JetCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Higher-Order Euler–Lagrange Equations, Nonlocal Conservation, and Ostrogradsky Energy

This module develops higher-order Lagrangian variational calculus on real inner product and Hilbert
spaces: the alternating Leibniz–Lagrange telescoping identity
(`PaperLib.Dynamics.alternatingInnerSum`), higher-order Euler–Lagrange operators, boundary
concomitants, and actions (`PaperLib.Dynamics.higherOrderEulerLagrangeOp`,
`PaperLib.Dynamics.IsHigherOrderEulerLagrangeSol`, `PaperLib.Dynamics.higherOrderConcomitant`,
`PaperLib.Dynamics.higherOrderAction`), first variation and $N = 1$ reduction
(`PaperLib.Dynamics.hasDerivAt_higherOrderAction_family`), nonlocal variational conservation laws
and local Noether reductions (`PaperLib.Dynamics.higherOrderNonlocalConstant`,
`PaperLib.Dynamics.concomitant_sub_mul_eq`, `PaperLib.Dynamics.concomitant_sub_gauge_eq`), the
autonomous Jacobi–Ostrogradsky energy on $E^{2N}$ (`PaperLib.Dynamics.ostrogradskyEnergy`,
`PaperLib.Dynamics.ostrogradskyEnergy_jetCurve_eq`), and fourth-order bi-frequency oscillator
witnesses (`PaperLib.Dynamics.biFreqOscillatorLagrangian`).

## Main definitions

- `PaperLib.Dynamics.alternatingInnerSum`: alternating Leibniz–Lagrange inner-product sum.
- `PaperLib.Dynamics.higherOrderAction`: oriented interval action functional.
- `PaperLib.Dynamics.higherOrderEulerLagrangeOp`,
  `PaperLib.Dynamics.IsHigherOrderEulerLagrangeSol`, `PaperLib.Dynamics.higherOrderConcomitant`:
  variational Euler–Lagrange operator, solution predicate, and boundary concomitant.
- `PaperLib.Dynamics.higherOrderNonlocalConstant`: higher-order nonlocal variational constant.
- `PaperLib.Dynamics.ostrogradskyEnergy`: autonomous Jacobi–Ostrogradsky energy on $E^{2N}$.
- `PaperLib.Dynamics.biFreqOscillatorLagrangian`: fourth-order bi-frequency oscillator
  Lagrangian witness.

## Main results

- `PaperLib.Dynamics.hasDerivAt_alternatingInnerSum`: alternating telescoping identity.
- `PaperLib.Dynamics.hasDerivAt_higherOrderConcomitant`,
  `PaperLib.Dynamics.hasDerivAt_higherOrderAction_family`,
  `PaperLib.Dynamics.isHigherOrderEulerLagrangeSol_one_iff`: first variation and $N = 1$ reduction.
- `PaperLib.Dynamics.higherOrderNonlocalConstant_eq_base`,
  `PaperLib.Dynamics.concomitant_sub_mul_eq`, `PaperLib.Dynamics.concomitant_sub_gauge_eq`:
  nonlocal variational conservation law and local Noether reductions.
- `PaperLib.Dynamics.ostrogradskyEnergy_jetCurve`,
  `PaperLib.Dynamics.ostrogradskyEnergy_jetCurve_eq`: jet evaluation and conservation of the
  autonomous Jacobi–Ostrogradsky energy on $E^{2N}$.
- `PaperLib.Dynamics.biFreqOscillator_nonSol_energy_ne`,
  `PaperLib.Dynamics.biFreqOscillator_boundary_sharpness`: fourth-order bi-frequency oscillator
  mode and sharpness witnesses.

## References

* M. de León and P. R. Rodrigues, *Generalized Classical Mechanics and Field Theory*,
  North-Holland Mathematics Studies 112, North-Holland, Amsterdam, 1985,
  `doi:10.1016/s0304-0208(08)x7087-2`.
* M. Crampin, W. Sarlet, and F. Cantrijn, *Higher-order differential equations and higher-order
  Lagrangian mechanics*, Math. Proc. Cambridge Philos. Soc. **99** (1986), no. 3, 565–587,
  `doi:10.1017/s0305004100064501`.
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer-Verlag, New York, 1989, ISBN `978-0-387-96890-2`,
  `doi:10.1007/978-1-4757-2063-1`.
* X. Gràcia, J. M. Pons, and N. Román-Roy, *Higher-order Lagrangian systems: Geometric
  structures, dynamics, and constraints*, J. Math. Phys. **32** (1991), no. 10, 2744–2763,
  `doi:10.1063/1.529066`.
-/

public section

namespace PaperLib.Dynamics

open Function InnerProductSpace MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Alternating Leibniz–Lagrange telescoping on real inner product spaces -/

section Telescoping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Alternating Leibniz–Lagrange inner-product sum
$\Lambda_j(P, \eta)(t) = \sum_{k=0}^{j-1} (-1)^k \langle P^{(k)}(t), \eta^{(j-1-k)}(t) \rangle$. -/
noncomputable def alternatingInnerSum (j : ℕ) (P η : ℝ → E) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range j, (-1 : ℝ) ^ k * ⟪iteratedDeriv k P t, iteratedDeriv (j - 1 - k) η t⟫_ℝ

/-- Definitional formula for `PaperLib.Dynamics.alternatingInnerSum`. -/
lemma alternatingInnerSum_def (j : ℕ) (P η : ℝ → E) (t : ℝ) :
    alternatingInnerSum j P η t = ∑ k ∈ Finset.range j,
      (-1 : ℝ) ^ k * ⟪iteratedDeriv k P t, iteratedDeriv (j - 1 - k) η t⟫_ℝ := by rfl

/-- At order $j = 0$, `PaperLib.Dynamics.alternatingInnerSum` vanishes identically. -/
@[simp, grind =] lemma alternatingInnerSum_zero (P η : ℝ → E) (t : ℝ) :
    alternatingInnerSum 0 P η t = 0 := by simp [alternatingInnerSum_def]

@[simp] lemma alternatingInnerSum_one (P η : ℝ → E) (t : ℝ) :
    alternatingInnerSum 1 P η t = ⟪P t, η t⟫_ℝ := by simp [alternatingInnerSum_def]

/-- Order-lowering recursion $\Lambda_{j+1}(P, \eta)(t) =
\langle P(t), \eta^{(j)}(t) \rangle - \Lambda_j(\dot{P}, \eta)(t)$. -/
theorem alternatingInnerSum_succ (j : ℕ) (P η : ℝ → E) (t : ℝ) :
    alternatingInnerSum (j + 1) P η t =
      ⟪P t, iteratedDeriv j η t⟫_ℝ - alternatingInnerSum j (deriv P) η t := by
  rw [alternatingInnerSum_def, Finset.sum_range_succ']
  have h0 : (-1 : ℝ) ^ 0 * ⟪iteratedDeriv 0 P t, iteratedDeriv (j + 1 - 1 - 0) η t⟫_ℝ =
      ⟪P t, iteratedDeriv j η t⟫_ℝ := by simp
  have hsum : (∑ m ∈ Finset.range j, (-1 : ℝ) ^ (m + 1) *
        ⟪iteratedDeriv (m + 1) P t, iteratedDeriv (j + 1 - 1 - (m + 1)) η t⟫_ℝ) =
      -alternatingInnerSum j (deriv P) η t := by
    rw [alternatingInnerSum_def, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show j + 1 - 1 - (m + 1) = j - 1 - m by omega, iteratedDeriv_succ', pow_succ]; ring
  rw [h0, hsum]; ring

/-- If $P, \eta : \mathbb{R} \to E$ are $C^\infty$, then $\Lambda_j(P, \eta)$ is $C^\infty$. -/
theorem contDiff_alternatingInnerSum (j : ℕ) {P η : ℝ → E}
    (hP : ContDiff ℝ ∞ P) (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (alternatingInnerSum j P η) := by
  unfold alternatingInnerSum; exact ContDiff.sum fun k _ ↦ contDiff_const.mul
    ((contDiff_iteratedDeriv hP k).inner ℝ (contDiff_iteratedDeriv hη (j - 1 - k)))

/-- **Alternating Leibniz–Lagrange telescoping identity**: for $C^\infty$ curves
$P, \eta : \mathbb{R} \to E$, $\Lambda_j(P, \eta)$ has time derivative
$\langle P(t), \eta^{(j)}(t) \rangle - (-1)^j \langle P^{(j)}(t), \eta(t) \rangle$ at $t$. -/
theorem hasDerivAt_alternatingInnerSum (j : ℕ) {P η : ℝ → E}
    (hP : ContDiff ℝ ∞ P) (hη : ContDiff ℝ ∞ η) (t : ℝ) :
    HasDerivAt (alternatingInnerSum j P η)
      (⟪P t, iteratedDeriv j η t⟫_ℝ - (-1 : ℝ) ^ j * ⟪iteratedDeriv j P t, η t⟫_ℝ) t := by
  induction j generalizing P with
  | zero =>
    rw [show alternatingInnerSum 0 P η = fun _ ↦ (0 : ℝ) from funext (alternatingInnerSum_zero P η)]
    simpa using hasDerivAt_const t (0 : ℝ)
  | succ j ih =>
    have hfn := funext (alternatingInnerSum_succ j P η)
    have hP_der : HasDerivAt P (deriv P t) t := (hP.differentiable (by simp) t).hasDerivAt
    have hη_der : HasDerivAt (iteratedDeriv j η) (iteratedDeriv (j + 1) η t) t := by
      rw [iteratedDeriv_succ]
      exact ((contDiff_iteratedDeriv hη j).differentiable (by simp) t).hasDerivAt
    have hP' : ContDiff ℝ ∞ (deriv P) := by
      rw [← iteratedDeriv_one]; exact contDiff_iteratedDeriv hP 1
    have h_sub := (hP_der.inner ℝ hη_der).fun_sub (ih hP')
    rw [← iteratedDeriv_succ'] at h_sub; rw [hfn]; convert h_sub using 1; rw [pow_succ]; ring

/-- Time derivative of `PaperLib.Dynamics.alternatingInnerSum` along $C^\infty$ curves
$P, \eta$. -/
theorem deriv_alternatingInnerSum (j : ℕ) {P η : ℝ → E}
    (hP : ContDiff ℝ ∞ P) (hη : ContDiff ℝ ∞ η) (t : ℝ) :
    deriv (alternatingInnerSum j P η) t =
      ⟪P t, iteratedDeriv j η t⟫_ℝ - (-1 : ℝ) ^ j * ⟪iteratedDeriv j P t, η t⟫_ℝ :=
  (hasDerivAt_alternatingInnerSum j hP hη t).deriv

end Telescoping

/-! ### Higher-order action functional -/

section Action

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Oriented interval action $\mathcal{S}_L(q; a, b) = \int_a^b L(t, j^N q(t))\,\mathrm{d}t$. -/
noncomputable def higherOrderAction {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (q : ℝ → E) (a b : ℝ) : ℝ := ∫ t in a..b, L (t, jetCurve N q t)

/-- Definitional formula for `PaperLib.Dynamics.higherOrderAction`. -/
lemma higherOrderAction_def {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ) (q : ℝ → E) (a b : ℝ) :
    higherOrderAction L q a b = ∫ t in a..b, L (t, jetCurve N q t) := by rfl

/-- On a degenerate interval $[a, a]$, `PaperLib.Dynamics.higherOrderAction` vanishes. -/
@[simp, grind =] lemma higherOrderAction_same {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ) (q : ℝ → E)
    (a : ℝ) : higherOrderAction L q a a = 0 := intervalIntegral.integral_same

/-- Reversing interval orientation negates `PaperLib.Dynamics.higherOrderAction`. -/
theorem higherOrderAction_symm {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ) (q : ℝ → E) (a b : ℝ) :
    higherOrderAction L q b a = -higherOrderAction L q a b := intervalIntegral.integral_symm a b

/-- For $C^\infty$ Lagrangian $L$ and $C^\infty$ curve $q$, $t \mapsto L(t, j^N q(t))$ is
interval-integrable on every $[a, b]$. -/
theorem intervalIntegrable_lagrangian_jetCurve {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    (hL : ContDiff ℝ ∞ L) (hq : ContDiff ℝ ∞ q) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ L (t, jetCurve N q t)) volume a b :=
  (hL.comp (contDiff_id.prodMk (contDiff_jetCurve hq))).continuous.intervalIntegrable a b

end Action

/-! ### Higher-order Euler–Lagrange operator, concomitant, and first variation -/

section EulerLagrange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The $2N$-th order Euler–Lagrange operator
$\mathcal{E}_L(q)(t) = \sum_{k=0}^N (-1)^k \frac{\mathrm{d}^k}{\mathrm{d}t^k}
(s \mapsto \nabla_{q^{(k)}} L(s, j^N q(s)))(t)$ on a real Hilbert space $E$. -/
noncomputable def higherOrderEulerLagrangeOp {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (q : ℝ → E) (t : ℝ) : E :=
  ∑ k : Fin (N + 1), (-1 : ℝ) ^ (k : ℕ) •
    iteratedDeriv k (fun s ↦ jetSlotGrad L k s (jetCurve N q s)) t

/-- Definitional formula for `PaperLib.Dynamics.higherOrderEulerLagrangeOp`. -/
lemma higherOrderEulerLagrangeOp_def {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ) (q : ℝ → E)
    (t : ℝ) : higherOrderEulerLagrangeOp L q t = ∑ k : Fin (N + 1), (-1 : ℝ) ^ (k : ℕ) •
      iteratedDeriv k (fun s ↦ jetSlotGrad L k s (jetCurve N q s)) t := by rfl

@[simp] lemma higherOrderEulerLagrangeOp_zero (L : ℝ × (Fin 1 → E) → ℝ) (q : ℝ → E) (t : ℝ) :
    higherOrderEulerLagrangeOp L q t = jetSlotGrad L 0 t (jetCurve 0 q t) := by
  simp [higherOrderEulerLagrangeOp_def]

/-- If $L$ and $q$ are $C^\infty$, then $\mathcal{E}_L(q)$ is $C^\infty$. -/
theorem contDiff_higherOrderEulerLagrangeOp {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    (hL : ContDiff ℝ ∞ L) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (higherOrderEulerLagrangeOp L q) := by
  unfold higherOrderEulerLagrangeOp; exact ContDiff.sum fun k _ ↦
    contDiff_const.smul (contDiff_iteratedDeriv (contDiff_jetSlotGrad_along hL hq k) k)

/-- Smooth higher-order Euler–Lagrange solution predicate: $q \in C^\infty(\mathbb{R}, E)$ and
$\mathcal{E}_L(q)(t) = 0$ for every $t \in \mathbb{R}$. -/
def IsHigherOrderEulerLagrangeSol {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ) (q : ℝ → E) : Prop :=
  ContDiff ℝ ∞ q ∧ ∀ t : ℝ, higherOrderEulerLagrangeOp L q t = 0

/-- Definitional equality for `PaperLib.Dynamics.IsHigherOrderEulerLagrangeSol`. -/
lemma isHigherOrderEulerLagrangeSol_def {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ) (q : ℝ → E) :
    IsHigherOrderEulerLagrangeSol L q =
      (ContDiff ℝ ∞ q ∧ ∀ t : ℝ, higherOrderEulerLagrangeOp L q t = 0) := by rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsHigherOrderEulerLagrangeSol`. -/
@[grind =] lemma isHigherOrderEulerLagrangeSol_iff {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (q : ℝ → E) : IsHigherOrderEulerLagrangeSol L q ↔
      ContDiff ℝ ∞ q ∧ ∀ t : ℝ, higherOrderEulerLagrangeOp L q t = 0 := Iff.rfl

/-- An Euler–Lagrange solution $q$ is $C^\infty$. -/
theorem IsHigherOrderEulerLagrangeSol.contDiff {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    (hq : IsHigherOrderEulerLagrangeSol L q) : ContDiff ℝ ∞ q := hq.1

/-- An Euler–Lagrange solution $q$ satisfies $\mathcal{E}_L(q)(t) = 0$ for all $t$. -/
theorem IsHigherOrderEulerLagrangeSol.eulerLagrange_eq_zero {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ}
    {q : ℝ → E} (hq : IsHigherOrderEulerLagrangeSol L q) (t : ℝ) :
    higherOrderEulerLagrangeOp L q t = 0 := hq.2 t

/-- Legendre–Noether boundary concomitant $B_L(q, \eta)(t)$. -/
noncomputable def higherOrderConcomitant {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (q η : ℝ → E) (t : ℝ) : ℝ :=
  ∑ j : Fin (N + 1), alternatingInnerSum j.1 (fun s ↦ jetSlotGrad L j s (jetCurve N q s)) η t

/-- Definitional formula for `PaperLib.Dynamics.higherOrderConcomitant`. -/
lemma higherOrderConcomitant_def {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ) (q η : ℝ → E) (t : ℝ) :
    higherOrderConcomitant L q η t = ∑ j : Fin (N + 1),
      alternatingInnerSum j.1 (fun s ↦ jetSlotGrad L j s (jetCurve N q s)) η t := by rfl

@[simp, grind =] lemma higherOrderConcomitant_zero (L : ℝ × (Fin 1 → E) → ℝ) (q η : ℝ → E)
    (t : ℝ) : higherOrderConcomitant L q η t = 0 := by simp [higherOrderConcomitant_def]

/-- Shifted `Fin N` double-sum representation of `PaperLib.Dynamics.higherOrderConcomitant`,
dropping the empty $j = 0$ summand via $j = i + 1$ ($i \in \mathrm{Fin}\,N$). -/
theorem higherOrderConcomitant_eq_sum_fin {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ) (q η : ℝ → E)
    (t : ℝ) : higherOrderConcomitant L q η t =
      ∑ i : Fin N, ∑ k ∈ Finset.range (i.1 + 1), (-1 : ℝ) ^ k *
        ⟪iteratedDeriv k (fun s ↦ jetSlotGrad L i.succ s (jetCurve N q s)) t,
          iteratedDeriv (i.1 - k) η t⟫_ℝ := by
  rw [higherOrderConcomitant_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, alternatingInnerSum_zero, zero_add, Fin.val_succ]
  simp only [alternatingInnerSum_def, Nat.add_sub_cancel]

/-- Closed-interval `Finset.Icc` outer-sum representation of
`PaperLib.Dynamics.higherOrderConcomitant` over $1 \le j \le N$ when $N \ge 1$. -/
theorem higherOrderConcomitant_eq_sum_Icc {N : ℕ} (hN : 1 ≤ N) (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (q η : ℝ → E) (t : ℝ) : higherOrderConcomitant L q η t =
      ∑ j ∈ Finset.Icc (⟨1, by omega⟩ : Fin (N + 1)) (Fin.last N),
        ∑ k ∈ Finset.range j.1, (-1 : ℝ) ^ k *
          ⟪iteratedDeriv k (fun s ↦ jetSlotGrad L j s (jetCurve N q s)) t,
            iteratedDeriv (j.1 - 1 - k) η t⟫_ℝ := by
  rw [higherOrderConcomitant_def]
  have huniv : (Finset.univ : Finset (Fin (N + 1))) =
      insert (0 : Fin (N + 1)) (Finset.Icc (⟨1, by omega⟩ : Fin (N + 1)) (Fin.last N)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Icc, Fin.le_last, and_true, true_iff]
    rcases eq_or_ne j 0 with rfl | hj
    · exact Or.inl rfl
    · exact Or.inr (Fin.le_def.mpr (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hj)))
  have hnot : (0 : Fin (N + 1)) ∉ Finset.Icc (⟨1, by omega⟩ : Fin (N + 1)) (Fin.last N) := by simp
  rw [huniv, Finset.sum_insert hnot]; simp [alternatingInnerSum_def]

/-- If $L$, $q$, and $\eta$ are $C^\infty$, then $B_L(q, \eta)$ is $C^\infty$. -/
theorem contDiff_higherOrderConcomitant {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q η : ℝ → E}
    (hL : ContDiff ℝ ∞ L) (hq : ContDiff ℝ ∞ q) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (higherOrderConcomitant L q η) := by
  unfold higherOrderConcomitant; exact ContDiff.sum fun j _ ↦
    contDiff_alternatingInnerSum j.1 (contDiff_jetSlotGrad_along hL hq j) hη

/-- **Pointwise Lagrange–Green variational identity (`HasDerivAt` form)**: for $C^\infty$
Lagrangian $L$ and $C^\infty$ curves $q, \eta : \mathbb{R} \to E$, $B_L(q, \eta)$ has derivative
$\sum_{j=0}^N \langle \nabla_{q^{(j)}} L(t, j^N q(t)), \eta^{(j)}(t) \rangle -
\langle \mathcal{E}_L(q)(t), \eta(t) \rangle$ at $t$. -/
theorem hasDerivAt_higherOrderConcomitant {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q η : ℝ → E}
    (hL : ContDiff ℝ ∞ L) (hq : ContDiff ℝ ∞ q) (hη : ContDiff ℝ ∞ η) (t : ℝ) :
    HasDerivAt (higherOrderConcomitant L q η)
      ((∑ j : Fin (N + 1), ⟪jetSlotGrad L j t (jetCurve N q t), iteratedDeriv j.1 η t⟫_ℝ) -
        ⟪higherOrderEulerLagrangeOp L q t, η t⟫_ℝ) t := by
  have hsum : HasDerivAt (higherOrderConcomitant L q η)
      (∑ j : Fin (N + 1), (⟪jetSlotGrad L j t (jetCurve N q t), iteratedDeriv j.1 η t⟫_ℝ -
        (-1 : ℝ) ^ j.1 *
          ⟪iteratedDeriv j.1 (fun s ↦ jetSlotGrad L j s (jetCurve N q s)) t, η t⟫_ℝ)) t :=
    HasDerivAt.fun_sum fun j _ ↦
      hasDerivAt_alternatingInnerSum j.1 (contDiff_jetSlotGrad_along hL hq j) hη t
  convert hsum using 1; rw [Finset.sum_sub_distrib, higherOrderEulerLagrangeOp_def, sum_inner]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left]

/-- Time derivative of `PaperLib.Dynamics.higherOrderConcomitant` along $C^\infty$ curves
$q, \eta$. -/
theorem deriv_higherOrderConcomitant {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q η : ℝ → E}
    (hL : ContDiff ℝ ∞ L) (hq : ContDiff ℝ ∞ q) (hη : ContDiff ℝ ∞ η) (t : ℝ) :
    deriv (higherOrderConcomitant L q η) t =
      (∑ j : Fin (N + 1), ⟪jetSlotGrad L j t (jetCurve N q t), iteratedDeriv j.1 η t⟫_ℝ) -
        ⟪higherOrderEulerLagrangeOp L q t, η t⟫_ℝ :=
  (hasDerivAt_higherOrderConcomitant hL hq hη t).deriv

/-- **Pointwise first-variation decomposition along a smooth trajectory family**:
$\partial_\lambda L(t, j^N q_\lambda(t))|_{\lambda = 0} =
\langle \mathcal{E}_L(q)(t), \eta(t) \rangle + \frac{\mathrm{d}}{\mathrm{d}t} B_L(q, \eta)(t)$. -/
theorem deriv_lagrangian_eq_inner_eulerLagrange_add_deriv_concomitant {N : ℕ}
    {L : ℝ × (Fin (N + 1) → E) → ℝ} {qFam : ℝ → ℝ → E} {q : ℝ → E} (hL : ContDiff ℝ ∞ L)
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t) (t : ℝ) :
    deriv (fun lam ↦ L (t, jetCurve N (qFam lam) t)) 0 =
      ⟪higherOrderEulerLagrangeOp L q t, deriv (fun lam ↦ qFam lam t) 0⟫_ℝ +
        deriv (higherOrderConcomitant L q (fun s ↦ deriv (fun lam ↦ qFam lam s) 0)) t := by
  rw [deriv_lagrangian_jetCurve_family_zero hL hFam hq0 t,
    deriv_higherOrderConcomitant hL (contDiff_of_uncurry_zero hFam hq0)
      (contDiff_paramVariation hFam) t]; ring

/-- **Integrated first-variation formula for `PaperLib.Dynamics.higherOrderAction`**: along any
$C^\infty$ family $(\lambda, t) \mapsto q_\lambda(t)$ with $q_0 = q$ and variation $\eta$,
$\lambda \mapsto \mathcal{S}_L(q_\lambda; a, b)$ has derivative
$\int_a^b \langle \mathcal{E}_L(q)(t), \eta(t) \rangle\,\mathrm{d}t + B_L(q, \eta)(b) -
B_L(q, \eta)(a)$ at $\lambda = 0$. -/
theorem hasDerivAt_higherOrderAction_family {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ}
    {qFam : ℝ → ℝ → E} {q : ℝ → E} (hL : ContDiff ℝ ∞ L) (hFam : ContDiff ℝ ∞ (uncurry qFam))
    (hq0 : ∀ t, qFam 0 t = q t) (a b : ℝ) :
    HasDerivAt (fun lam ↦ higherOrderAction L (qFam lam) a b)
      ((∫ t in a..b, ⟪higherOrderEulerLagrangeOp L q t, deriv (fun lam ↦ qFam lam t) 0⟫_ℝ) +
        higherOrderConcomitant L q (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) b -
        higherOrderConcomitant L q (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) a) 0 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ L (p.2, jetCurve N (qFam p.1) p.2)
  have hF_smooth : ContDiff ℝ ∞ F := hL.comp (contDiff_snd.prodMk (contDiff_jetCurve_family hFam))
  let F' : ℝ → ℝ → ℝ := fun lam t ↦ fderiv ℝ F (lam, t) (1, 0)
  have hF'_smooth : ContDiff ℝ ∞ (uncurry F') :=
    (hF_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hF_der := fun (lam t : ℝ) ↦ HasFDerivAt.comp_hasDerivAt lam
    (hF_smooth.differentiable (by simp) (lam, t)).hasFDerivAt
    ((hasDerivAt_id' lam).prodMk (hasDerivAt_const lam t))
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ uIcc a b) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_smooth.continuous.continuousOn
  have hFc : ∀ lam, Continuous fun t ↦ F (lam, t) :=
    fun _ ↦ hF_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Icc (-1 : ℝ) 1) (x₀ := (0 : ℝ)) (μ := volume) (a := a) (b := b)
    (F := fun lam t ↦ F (lam, t)) (F' := F') (bound := fun _ ↦ C)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun lam ↦ (hFc lam).aestronglyMeasurable)
    ((hFc 0).intervalIntegrable a b)
    (hF'_smooth.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht lam hlam ↦ hC (lam, t) ⟨hlam, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (Filter.Eventually.of_forall fun t _ lam _ ↦ hF_der lam t)).2
  let η : ℝ → E := fun s ↦ deriv (fun lam ↦ qFam lam s) 0
  have hq : ContDiff ℝ ∞ q := contDiff_of_uncurry_zero hFam hq0
  have hη : ContDiff ℝ ∞ η := contDiff_paramVariation hFam
  have hF'0 : F' 0 = fun t ↦
      ⟪higherOrderEulerLagrangeOp L q t, η t⟫_ℝ + deriv (higherOrderConcomitant L q η) t := by
    ext t; rw [show F' 0 t = deriv (fun lam ↦ L (t, jetCurve N (qFam lam) t)) 0 from
      (hF_der 0 t).deriv.symm]
    exact deriv_lagrangian_eq_inner_eulerLagrange_add_deriv_concomitant hL hFam hq0 t
  have h_bulk_cont := ((contDiff_higherOrderEulerLagrangeOp hL hq).inner ℝ hη).continuous
  have h_bdy_smooth := contDiff_higherOrderConcomitant hL hq hη
  have h_bdy_cont : Continuous (deriv (higherOrderConcomitant L q η)) := by
    rw [← iteratedDeriv_one]; exact (contDiff_iteratedDeriv h_bdy_smooth 1).continuous
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (h_bdy_smooth.differentiable (by simp) t).hasDerivAt)
    (h_bdy_cont.intervalIntegrable a b)
  have h_int_eq : (∫ t in a..b, F' 0 t) =
      (∫ t in a..b, ⟪higherOrderEulerLagrangeOp L q t, η t⟫_ℝ) +
        higherOrderConcomitant L q η b - higherOrderConcomitant L q η a := by
    rw [hF'0, intervalIntegral.integral_add (h_bulk_cont.intervalIntegrable a b)
      (h_bdy_cont.intervalIntegrable a b), h_ftc]; ring
  rwa [h_int_eq] at hdom

/-- First variation of `PaperLib.Dynamics.higherOrderAction` at $\lambda = 0$ along a $C^\infty$
family. -/
theorem deriv_higherOrderAction_family_zero {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ}
    {qFam : ℝ → ℝ → E} {q : ℝ → E} (hL : ContDiff ℝ ∞ L) (hFam : ContDiff ℝ ∞ (uncurry qFam))
    (hq0 : ∀ t, qFam 0 t = q t) (a b : ℝ) :
    deriv (fun lam ↦ higherOrderAction L (qFam lam) a b) 0 =
      (∫ t in a..b, ⟪higherOrderEulerLagrangeOp L q t, deriv (fun lam ↦ qFam lam t) 0⟫_ℝ) +
        higherOrderConcomitant L q (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) b -
        higherOrderConcomitant L q (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) a :=
  (hasDerivAt_higherOrderAction_family hL hFam hq0 a b).deriv

/-- If $\eta^{(m)}(t) = 0$ for every $0 \le m < N$, then $B_L(q, \eta)(t) = 0$. -/
theorem higherOrderConcomitant_eq_zero_of_iteratedDeriv_eq_zero {N : ℕ}
    (L : ℝ × (Fin (N + 1) → E) → ℝ) (q : ℝ → E) {η : ℝ → E} {t : ℝ}
    (hη : ∀ m < N, iteratedDeriv m η t = 0) : higherOrderConcomitant L q η t = 0 := by
  rw [higherOrderConcomitant_eq_sum_fin]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
    rw [hη (i.1 - k) (by omega), inner_zero_right, mul_zero]

/-- When the $(N - 1)$-jet of the variation field vanishes at $a$ and $b$, the first variation of
the action reduces purely to the bulk Euler–Lagrange pairing integral. -/
theorem hasDerivAt_higherOrderAction_family_of_jet_vanish {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ}
    {qFam : ℝ → ℝ → E} {q : ℝ → E} (hL : ContDiff ℝ ∞ L) (hFam : ContDiff ℝ ∞ (uncurry qFam))
    (hq0 : ∀ t, qFam 0 t = q t) {a b : ℝ}
    (ha : ∀ m < N, iteratedDeriv m (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) a = 0)
    (hb : ∀ m < N, iteratedDeriv m (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) b = 0) :
    HasDerivAt (fun lam ↦ higherOrderAction L (qFam lam) a b)
      (∫ t in a..b, ⟪higherOrderEulerLagrangeOp L q t, deriv (fun lam ↦ qFam lam t) 0⟫_ℝ) 0 := by
  have hd := hasDerivAt_higherOrderAction_family hL hFam hq0 a b
  rwa [higherOrderConcomitant_eq_zero_of_iteratedDeriv_eq_zero L q ha,
    higherOrderConcomitant_eq_zero_of_iteratedDeriv_eq_zero L q hb, add_zero, sub_zero] at hd

/-- **Stationarity of the higher-order action along Euler–Lagrange solutions**: if $q$ solves
$\mathcal{E}_L(q) = 0$ and the variation has vanishing $(N - 1)$-jet at $a$ and $b$, then
$\lambda \mapsto \mathcal{S}_L(q_\lambda; a, b)$ has derivative $0$ at $\lambda = 0$. -/
theorem hasDerivAt_higherOrderAction_family_eq_zero_of_sol {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ}
    {qFam : ℝ → ℝ → E} {q : ℝ → E} (hL : ContDiff ℝ ∞ L) (hq : IsHigherOrderEulerLagrangeSol L q)
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t) {a b : ℝ}
    (ha : ∀ m < N, iteratedDeriv m (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) a = 0)
    (hb : ∀ m < N, iteratedDeriv m (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) b = 0) :
    HasDerivAt (fun lam ↦ higherOrderAction L (qFam lam) a b) 0 0 := by
  have hd := hasDerivAt_higherOrderAction_family_of_jet_vanish hL hFam hq0 ha hb
  simpa [hq.eulerLagrange_eq_zero] using hd

/-- Derivative form of action stationarity along Euler–Lagrange solutions with fixed $(N - 1)$-jet
endpoints. -/
theorem deriv_higherOrderAction_family_zero_eq_zero_of_sol {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ}
    {qFam : ℝ → ℝ → E} {q : ℝ → E} (hL : ContDiff ℝ ∞ L) (hq : IsHigherOrderEulerLagrangeSol L q)
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t) {a b : ℝ}
    (ha : ∀ m < N, iteratedDeriv m (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) a = 0)
    (hb : ∀ m < N, iteratedDeriv m (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) b = 0) :
    deriv (fun lam ↦ higherOrderAction L (qFam lam) a b) 0 = 0 :=
  (hasDerivAt_higherOrderAction_family_eq_zero_of_sol hL hq hFam hq0 ha hb).deriv

/-- Classical $N = 1$ reduction of `PaperLib.Dynamics.higherOrderEulerLagrangeOp`. -/
theorem higherOrderEulerLagrangeOp_one (L : ℝ × (Fin 2 → E) → ℝ) (q : ℝ → E) (t : ℝ) :
    higherOrderEulerLagrangeOp L q t = jetSlotGrad L 0 t (jetCurve 1 q t) -
      deriv (fun s ↦ jetSlotGrad L 1 s (jetCurve 1 q s)) t := by
  rw [higherOrderEulerLagrangeOp_def, Fin.sum_univ_two]; simp [sub_eq_add_neg]

/-- Classical $N = 1$ reduction of `PaperLib.Dynamics.higherOrderConcomitant`. -/
theorem higherOrderConcomitant_one (L : ℝ × (Fin 2 → E) → ℝ) (q η : ℝ → E) (t : ℝ) :
    higherOrderConcomitant L q η t = ⟪jetSlotGrad L 1 t (jetCurve 1 q t), η t⟫_ℝ := by
  rw [higherOrderConcomitant_def, Fin.sum_univ_two]; simp

/-- Classical $N = 1$ characterization of Euler–Lagrange solutions. -/
theorem isHigherOrderEulerLagrangeSol_one_iff (L : ℝ × (Fin 2 → E) → ℝ) (q : ℝ → E) :
    IsHigherOrderEulerLagrangeSol L q ↔ ContDiff ℝ ∞ q ∧ ∀ t : ℝ,
      deriv (fun s ↦ jetSlotGrad L 1 s (jetCurve 1 q s)) t =
        jetSlotGrad L 0 t (jetCurve 1 q t) := by
  rw [isHigherOrderEulerLagrangeSol_iff]; exact and_congr_right' (forall_congr' fun t ↦ by
    rw [higherOrderEulerLagrangeOp_one, sub_eq_zero, eq_comm])

end EulerLagrange

/-! ### Higher-order nonlocal variational conservation law and Noether reductions -/

section NonlocalNoether

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Higher-order nonlocal variational constant of motion
$I_{L, q_\lambda, t_0}(t) = B_L(q, \eta)(t) -
\int_{t_0}^t \partial_\lambda L(s, j^N q_\lambda(s))|_{\lambda = 0}\,\mathrm{d}s$. -/
noncomputable def higherOrderNonlocalConstant {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (q : ℝ → E) (qFam : ℝ → ℝ → E) (t₀ t : ℝ) : ℝ :=
  higherOrderConcomitant L q (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) t -
    ∫ s in t₀..t, deriv (fun lam ↦ L (s, jetCurve N (qFam lam) s)) 0

/-- Definitional formula for `PaperLib.Dynamics.higherOrderNonlocalConstant`. -/
lemma higherOrderNonlocalConstant_def {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ) (q : ℝ → E)
    (qFam : ℝ → ℝ → E) (t₀ t : ℝ) : higherOrderNonlocalConstant L q qFam t₀ t =
      higherOrderConcomitant L q (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) t -
        ∫ s in t₀..t, deriv (fun lam ↦ L (s, jetCurve N (qFam lam) s)) 0 := by rfl

/-- At $t = t_0$, `PaperLib.Dynamics.higherOrderNonlocalConstant` equals
$B_L(q, \eta)(t_0)$. -/
@[simp, grind =] lemma higherOrderNonlocalConstant_same {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ)
    (q : ℝ → E) (qFam : ℝ → ℝ → E) (t₀ : ℝ) : higherOrderNonlocalConstant L q qFam t₀ t₀ =
      higherOrderConcomitant L q (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) t₀ := by
  simp [higherOrderNonlocalConstant_def]

/-- Raw parameter-derivative representation of `PaperLib.Dynamics.higherOrderNonlocalConstant`
along a jointly $C^\infty$ family $q_\lambda$. -/
theorem higherOrderNonlocalConstant_eq_raw {N : ℕ} (L : ℝ × (Fin (N + 1) → E) → ℝ) (q : ℝ → E)
    {qFam : ℝ → ℝ → E} (hFam : ContDiff ℝ ∞ (uncurry qFam)) (t₀ t : ℝ) :
    higherOrderNonlocalConstant L q qFam t₀ t =
      (∑ j : Fin (N + 1), ∑ k ∈ Finset.range j.1, (-1 : ℝ) ^ k *
        ⟪iteratedDeriv k (fun s ↦ jetSlotGrad L j s (jetCurve N q s)) t,
          deriv (fun lam ↦ iteratedDeriv (j.1 - 1 - k) (qFam lam) t) 0⟫_ℝ) -
        ∫ s in t₀..t, deriv (fun lam ↦ L (s, jetCurve N (qFam lam) s)) 0 := by
  rw [higherOrderNonlocalConstant_def, higherOrderConcomitant_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [alternatingInnerSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [deriv_param_iteratedDeriv_eq hFam (j.1 - 1 - k) t]

private lemma hasDerivAt_concomitant_of_sol {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    {qFam : ℝ → ℝ → E} (hL : ContDiff ℝ ∞ L) (hq : IsHigherOrderEulerLagrangeSol L q)
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t) (t : ℝ) :
    HasDerivAt (higherOrderConcomitant L q (fun s ↦ deriv (fun lam ↦ qFam lam s) 0))
      (deriv (fun lam ↦ L (t, jetCurve N (qFam lam) t)) 0) t := by
  have hd := hasDerivAt_higherOrderConcomitant hL hq.contDiff (contDiff_paramVariation hFam) t
  rwa [hq.eulerLagrange_eq_zero t, inner_zero_left, sub_zero,
    ← deriv_lagrangian_jetCurve_family_zero hL hFam hq0 t] at hd

/-- **Higher-order nonlocal variational conservation law (`HasDerivAt` form)**: along any
Euler–Lagrange solution $q$ for $L \in C^\infty$ and $C^\infty$ family $q_\lambda$ with $q_0 = q$,
$I_{L, q_\lambda, t_0}$ has derivative $0$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_higherOrderNonlocalConstant_zero {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ}
    {q : ℝ → E} {qFam : ℝ → ℝ → E} (hL : ContDiff ℝ ∞ L) (hq : IsHigherOrderEulerLagrangeSol L q)
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t) (t₀ t : ℝ) :
    HasDerivAt (higherOrderNonlocalConstant L q qFam t₀) 0 t := by
  have hB := hasDerivAt_concomitant_of_sol hL hq hFam hq0 t
  have hψ := (contDiff_deriv_lagrangian_jetCurve_family_zero hL hFam).continuous
  have hint := intervalIntegral.integral_hasDerivAt_right
    (hψ.intervalIntegrable t₀ t) (hψ.stronglyMeasurableAtFilter volume (𝓝 t)) hψ.continuousAt
  have hsub := hB.fun_sub hint; rwa [sub_self] at hsub

/-- Time derivative of `PaperLib.Dynamics.higherOrderNonlocalConstant` vanishes along
solutions. -/
theorem deriv_higherOrderNonlocalConstant {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    {qFam : ℝ → ℝ → E} (hL : ContDiff ℝ ∞ L) (hq : IsHigherOrderEulerLagrangeSol L q)
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t) (t₀ t : ℝ) :
    deriv (higherOrderNonlocalConstant L q qFam t₀) t = 0 :=
  (hasDerivAt_higherOrderNonlocalConstant_zero hL hq hFam hq0 t₀ t).deriv

/-- **Constancy of `PaperLib.Dynamics.higherOrderNonlocalConstant` relative to $t_0$**: for all
$t \in \mathbb{R}$, $I_{L, q_\lambda, t_0}(t) = B_L(q, \eta)(t_0)$. -/
theorem higherOrderNonlocalConstant_eq_base {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    {qFam : ℝ → ℝ → E} (hL : ContDiff ℝ ∞ L) (hq : IsHigherOrderEulerLagrangeSol L q)
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t) (t₀ t : ℝ) :
    higherOrderNonlocalConstant L q qFam t₀ t =
      higherOrderConcomitant L q (fun s ↦ deriv (fun lam ↦ qFam lam s) 0) t₀ := by
  have hconst := is_const_of_deriv_eq_zero
    (fun u ↦ (hasDerivAt_higherOrderNonlocalConstant_zero hL hq hFam hq0 t₀ u).differentiableAt)
    (deriv_higherOrderNonlocalConstant hL hq hFam hq0 t₀) t t₀
  rwa [higherOrderNonlocalConstant_same] at hconst

/-- **Two-time nonlocal conservation identity**: along an Euler–Lagrange solution $q$,
$I_{L, q_\lambda, t_0}(t_1) = I_{L, q_\lambda, t_0}(t_2)$ for all $t_0, t_1, t_2 \in \mathbb{R}$. -/
theorem higherOrderNonlocalConstant_eq {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    {qFam : ℝ → ℝ → E} (hL : ContDiff ℝ ∞ L) (hq : IsHigherOrderEulerLagrangeSol L q)
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t) (t₀ t₁ t₂ : ℝ) :
    higherOrderNonlocalConstant L q qFam t₀ t₁ = higherOrderNonlocalConstant L q qFam t₀ t₂ := by
  rw [higherOrderNonlocalConstant_eq_base hL hq hFam hq0 t₀ t₁,
    higherOrderNonlocalConstant_eq_base hL hq hFam hq0 t₀ t₂]

/-- **Gauge / total-derivative Noether conservation (`HasDerivAt` form)**: if $G' =
\partial_\lambda L(\cdot, j^N q_\lambda)|_{\lambda = 0}$, then $B_L(q, \eta) - G$ has derivative
$0$ everywhere. -/
theorem hasDerivAt_concomitant_sub_gauge_zero {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    {qFam : ℝ → ℝ → E} {G : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hq : IsHigherOrderEulerLagrangeSol L q)
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t)
    (hG : ∀ t, HasDerivAt G (deriv (fun lam ↦ L (t, jetCurve N (qFam lam) t)) 0) t) (t : ℝ) :
    HasDerivAt
      (fun s ↦ higherOrderConcomitant L q (fun u ↦ deriv (fun lam ↦ qFam lam u) 0) s - G s)
      0 t := by
  simpa only [sub_self] using (hasDerivAt_concomitant_of_sol hL hq hFam hq0 t).fun_sub (hG t)

/-- **Gauge / total-derivative Noether conservation**: $B_L(q, \eta)(t) - G(t)$ is constant when
$G' = \partial_\lambda L(\cdot, j^N q_\lambda)|_{\lambda = 0}$. -/
theorem concomitant_sub_gauge_eq {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    {qFam : ℝ → ℝ → E} {G : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hq : IsHigherOrderEulerLagrangeSol L q)
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t)
    (hG : ∀ t, HasDerivAt G (deriv (fun lam ↦ L (t, jetCurve N (qFam lam) t)) 0) t) (t t₀ : ℝ) :
    higherOrderConcomitant L q (fun u ↦ deriv (fun lam ↦ qFam lam u) 0) t - G t =
      higherOrderConcomitant L q (fun u ↦ deriv (fun lam ↦ qFam lam u) 0) t₀ - G t₀ :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_concomitant_sub_gauge_zero hL hq hFam hq0 hG s).differentiableAt)
    (fun s ↦ (hasDerivAt_concomitant_sub_gauge_zero hL hq hFam hq0 hG s).deriv) t t₀

/-- **Constant-variation Noether reduction (`HasDerivAt` form)**: if
$\partial_\lambda L(t, j^N q_\lambda(t))|_{\lambda = 0} = \mu$, then $s \mapsto B_L(q, \eta)(s) -
\mu s$ has derivative $0$. -/
theorem hasDerivAt_concomitant_sub_mul_zero {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    {qFam : ℝ → ℝ → E} {μ : ℝ} (hL : ContDiff ℝ ∞ L) (hq : IsHigherOrderEulerLagrangeSol L q)
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t)
    (hμ : ∀ t, deriv (fun lam ↦ L (t, jetCurve N (qFam lam) t)) 0 = μ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ higherOrderConcomitant L q (fun u ↦ deriv (fun lam ↦ qFam lam u) 0) s - μ * s) 0 t :=
  hasDerivAt_concomitant_sub_gauge_zero hL hq hFam hq0
    (fun s ↦ by rw [hμ s]; exact hasDerivAt_const_mul μ) t

/-- **Constant-variation Noether conservation**: $B_L(q, \eta)(t) - \mu t$ is constant when
$\partial_\lambda L(t, j^N q_\lambda(t))|_{\lambda = 0} = \mu$. -/
theorem concomitant_sub_mul_eq {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    {qFam : ℝ → ℝ → E} {μ : ℝ} (hL : ContDiff ℝ ∞ L) (hq : IsHigherOrderEulerLagrangeSol L q)
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t)
    (hμ : ∀ t, deriv (fun lam ↦ L (t, jetCurve N (qFam lam) t)) 0 = μ) (t t₀ : ℝ) :
    higherOrderConcomitant L q (fun u ↦ deriv (fun lam ↦ qFam lam u) 0) t - μ * t =
      higherOrderConcomitant L q (fun u ↦ deriv (fun lam ↦ qFam lam u) 0) t₀ - μ * t₀ :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_concomitant_sub_mul_zero hL hq hFam hq0 hμ s).differentiableAt)
    (fun s ↦ (hasDerivAt_concomitant_sub_mul_zero hL hq hFam hq0 hμ s).deriv) t t₀

/-- **Classical higher-order Noether conservation**: when $\mu = 0$, $B_L(q, \eta)$ is constant. -/
theorem concomitant_eq_of_deriv_lagrangian_eq_zero {N : ℕ} {L : ℝ × (Fin (N + 1) → E) → ℝ}
    {q : ℝ → E} {qFam : ℝ → ℝ → E} (hL : ContDiff ℝ ∞ L) (hq : IsHigherOrderEulerLagrangeSol L q)
    (hFam : ContDiff ℝ ∞ (uncurry qFam)) (hq0 : ∀ t, qFam 0 t = q t)
    (hinv : ∀ t, deriv (fun lam ↦ L (t, jetCurve N (qFam lam) t)) 0 = 0) (t t₀ : ℝ) :
    higherOrderConcomitant L q (fun u ↦ deriv (fun lam ↦ qFam lam u) 0) t =
      higherOrderConcomitant L q (fun u ↦ deriv (fun lam ↦ qFam lam u) 0) t₀ := by
  simpa using concomitant_sub_mul_eq hL hq hFam hq0 hinv t t₀

end NonlocalNoether

/-! ### Autonomous Jacobi–Ostrogradsky energy on $E^{2N}$ -/

section OstrogradskyEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Autonomous Jacobi–Ostrogradsky energy
$\mathcal{H}_{L_0} : (\mathrm{Fin}((2N - 1) + 1) \to E) \to \mathbb{R}$ on $E^{2N}$ ($N \ge 1$). -/
noncomputable def ostrogradskyEnergy {N : ℕ} (hN : 1 ≤ N)
    (L₀ : (Fin (N + 1) → E) → ℝ) (w : Fin (2 * N - 1 + 1) → E) : ℝ :=
  (∑ i : Fin N, ∑ k : Fin (i.1 + 1), (-1 : ℝ) ^ k.1 *
    ⟪iteratedFormalTotalDeriv k.1
        (fun p : ℝ × (Fin (N + 1) → E) ↦
          jetSlotGrad (fun q : ℝ × (Fin (N + 1) → E) ↦ L₀ q.2) i.succ p.1 p.2)
        (0, jetTruncate (by omega : N + k.1 ≤ 2 * N - 1) w),
      w ⟨i.1 + 1 - k.1, by omega⟩⟫_ℝ) -
    L₀ (jetTruncate (Nat.le_sub_one_of_lt (by omega : N < 2 * N)) w)

/-- Definitional formula for `PaperLib.Dynamics.ostrogradskyEnergy`. -/
lemma ostrogradskyEnergy_def {N : ℕ} (hN : 1 ≤ N) (L₀ : (Fin (N + 1) → E) → ℝ)
    (w : Fin (2 * N - 1 + 1) → E) : ostrogradskyEnergy hN L₀ w =
      (∑ i : Fin N, ∑ k : Fin (i.1 + 1), (-1 : ℝ) ^ k.1 *
        ⟪iteratedFormalTotalDeriv k.1
            (fun p : ℝ × (Fin (N + 1) → E) ↦
              jetSlotGrad (fun q : ℝ × (Fin (N + 1) → E) ↦ L₀ q.2) i.succ p.1 p.2)
            (0, jetTruncate (by omega : N + k.1 ≤ 2 * N - 1) w),
          w ⟨i.1 + 1 - k.1, by omega⟩⟫_ℝ) -
        L₀ (jetTruncate (Nat.le_sub_one_of_lt (by omega : N < 2 * N)) w) := by rfl

/-- If $L_0 \in C^\infty(E^{N+1}, \mathbb{R})$ with $N \ge 1$, then $\mathcal{H}_{L_0}$ is
$C^\infty$ on $E^{2N}$. -/
theorem contDiff_ostrogradskyEnergy {N : ℕ} (hN : 1 ≤ N) {L₀ : (Fin (N + 1) → E) → ℝ}
    (hL₀ : ContDiff ℝ ∞ L₀) : ContDiff ℝ ∞ (ostrogradskyEnergy hN L₀) := by
  unfold ostrogradskyEnergy
  have hL : ContDiff ℝ ∞ (fun q : ℝ × (Fin (N + 1) → E) ↦ L₀ q.2) := hL₀.comp contDiff_snd
  refine (ContDiff.sum fun i _ ↦ ContDiff.sum fun k _ ↦ ?_).sub
    (hL₀.comp (contDiff_jetTruncate (Nat.le_sub_one_of_lt (by omega : N < 2 * N))))
  have hΦ := contDiff_iteratedFormalTotalDeriv k.1 (contDiff_jetSlotGrad hL i.succ)
  exact contDiff_const.mul ((hΦ.comp (contDiff_const.prodMk
    (contDiff_jetTruncate (by omega : N + k.1 ≤ 2 * N - 1)))).inner ℝ
      (contDiff_apply ℝ (fun _ : Fin (2 * N - 1 + 1) ↦ E) ⟨i.1 + 1 - k.1, by omega⟩))

/-- At order $N = 1$, `PaperLib.Dynamics.ostrogradskyEnergy` reduces to the classical Legendre
energy $\langle \nabla_{q^{(1)}} L_0(0, w), w_1 \rangle - L_0(w)$ on $E^2$. -/
theorem ostrogradskyEnergy_one (L₀ : (Fin 2 → E) → ℝ) (w : Fin 2 → E) :
    ostrogradskyEnergy (le_refl 1) L₀ w =
      ⟪jetSlotGrad (fun p : ℝ × (Fin 2 → E) ↦ L₀ p.2) 1 0 w, w 1⟫_ℝ - L₀ w := by
  rw [ostrogradskyEnergy_def, Fin.sum_univ_one]
  simp only [Fin.val_zero, Fin.succ_zero_eq_one, jetTruncate_rfl]; rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_mul, iteratedFormalTotalDeriv_zero, jetTruncate_rfl]; rfl

/-- **Jet evaluation of `PaperLib.Dynamics.ostrogradskyEnergy`**: along any $C^\infty$
trajectory $q : \mathbb{R} \to E$ and $C^\infty$ autonomous Lagrangian $L_0$,
$\mathcal{H}_{L_0}(j^{2N-1} q(t)) = B_L(q, \dot{q})(t) - L_0(j^N q(t))$. -/
theorem ostrogradskyEnergy_jetCurve {N : ℕ} (hN : 1 ≤ N) {L₀ : (Fin (N + 1) → E) → ℝ} {q : ℝ → E}
    (hL₀ : ContDiff ℝ ∞ L₀) (hq : ContDiff ℝ ∞ q) (t : ℝ) :
    ostrogradskyEnergy hN L₀ (jetCurve (2 * N - 1) q t) =
      higherOrderConcomitant (fun p : ℝ × (Fin (N + 1) → E) ↦ L₀ p.2) q (deriv q) t -
        L₀ (jetCurve N q t) := by
  let L : ℝ × (Fin (N + 1) → E) → ℝ := fun p ↦ L₀ p.2
  have hL : ContDiff ℝ ∞ L := hL₀.comp contDiff_snd
  rw [ostrogradskyEnergy_def, higherOrderConcomitant_eq_sum_fin, jetTruncate_jetCurve]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let Φ : ℝ × (Fin (N + 1) → E) → E := fun p ↦ jetSlotGrad L i.succ p.1 p.2
  have hleft : iteratedFormalTotalDeriv k.1 Φ
        (0, jetTruncate (by omega : N + k.1 ≤ 2 * N - 1) (jetCurve (2 * N - 1) q t)) =
      iteratedDeriv k.1 (fun s ↦ jetSlotGrad L i.succ s (jetCurve N q s)) t := by
    have hind : ∀ s z, Φ (s, z) = Φ (0, z) := fun s z ↦ jetSlotGrad_comp_snd_eq L₀ i.succ s 0 z
    rw [jetTruncate_jetCurve, iteratedFormalTotalDeriv_time_indep k.1 hind 0 t]
    exact iteratedFormalTotalDeriv_jetCurve k.1 (contDiff_jetSlotGrad hL i.succ) hq t
  have hright : jetCurve (2 * N - 1) q t ⟨i.1 + 1 - k.1, by omega⟩ =
      iteratedDeriv (i.1 - k.1) (deriv q) t := by
    simp only [jetCurve_apply]
    rw [show i.1 + 1 - k.1 = (i.1 - k.1) + 1 by omega, iteratedDeriv_succ']
  rw [hleft, hright]

/-- **Energy balance for `PaperLib.Dynamics.ostrogradskyEnergy` along smooth trajectories**:
$s \mapsto \mathcal{H}_{L_0}(j^{2N-1} q(s))$ has time derivative
$-\langle \mathcal{E}_L(q)(t), \dot{q}(t) \rangle$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_ostrogradskyEnergy_jetCurve {N : ℕ} (hN : 1 ≤ N) {L₀ : (Fin (N + 1) → E) → ℝ}
    {q : ℝ → E} (hL₀ : ContDiff ℝ ∞ L₀) (hq : ContDiff ℝ ∞ q) (t : ℝ) :
    HasDerivAt (fun s ↦ ostrogradskyEnergy hN L₀ (jetCurve (2 * N - 1) q s))
      (-⟪higherOrderEulerLagrangeOp (fun p : ℝ × (Fin (N + 1) → E) ↦ L₀ p.2) q t, deriv q t⟫_ℝ)
      t := by
  let L : ℝ × (Fin (N + 1) → E) → ℝ := fun p ↦ L₀ p.2
  have hL : ContDiff ℝ ∞ L := hL₀.comp contDiff_snd
  have hdq : ContDiff ℝ ∞ (deriv q) := by
    rw [← iteratedDeriv_one]; exact contDiff_iteratedDeriv hq 1
  have hfn := funext (ostrogradskyEnergy_jetCurve hN hL₀ hq)
  have hB := hasDerivAt_higherOrderConcomitant hL hq hdq t
  have hsum_eq : (∑ j : Fin (N + 1),
        ⟪jetSlotGrad L j t (jetCurve N q t), iteratedDeriv j.1 (deriv q) t⟫_ℝ) =
      ∑ j : Fin (N + 1), ⟪jetSlotGrad L j t (jetCurve N q t), iteratedDeriv (j.1 + 1) q t⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← iteratedDeriv_succ']
  rw [hfn]; have hsub := hB.fun_sub (hasDerivAt_autonomous_lagrangian_jetCurve hL₀ hq t)
  rw [hsum_eq] at hsub; convert hsub using 1; ring

/-- Time derivative of $s \mapsto \mathcal{H}_{L_0}(j^{2N-1} q(s))$ along a $C^\infty$ curve $q$. -/
theorem deriv_ostrogradskyEnergy_jetCurve {N : ℕ} (hN : 1 ≤ N) {L₀ : (Fin (N + 1) → E) → ℝ}
    {q : ℝ → E} (hL₀ : ContDiff ℝ ∞ L₀) (hq : ContDiff ℝ ∞ q) (t : ℝ) :
    deriv (fun s ↦ ostrogradskyEnergy hN L₀ (jetCurve (2 * N - 1) q s)) t =
      -⟪higherOrderEulerLagrangeOp (fun p : ℝ × (Fin (N + 1) → E) ↦ L₀ p.2) q t, deriv q t⟫_ℝ :=
  (hasDerivAt_ostrogradskyEnergy_jetCurve hN hL₀ hq t).deriv

/-- Along an Euler–Lagrange solution $q$, $s \mapsto \mathcal{H}_{L_0}(j^{2N-1} q(s))$ has
derivative $0$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_ostrogradskyEnergy_jetCurve_zero {N : ℕ} (hN : 1 ≤ N)
    {L₀ : (Fin (N + 1) → E) → ℝ} {q : ℝ → E} (hL₀ : ContDiff ℝ ∞ L₀)
    (hq : IsHigherOrderEulerLagrangeSol (fun p : ℝ × (Fin (N + 1) → E) ↦ L₀ p.2) q) (t : ℝ) :
    HasDerivAt (fun s ↦ ostrogradskyEnergy hN L₀ (jetCurve (2 * N - 1) q s)) 0 t := by
  simpa only [hq.eulerLagrange_eq_zero t, inner_zero_left, neg_zero] using
    hasDerivAt_ostrogradskyEnergy_jetCurve hN hL₀ hq.contDiff t

/-- **Conservation of the Jacobi–Ostrogradsky energy**: along any Euler–Lagrange solution $q$ for an
autonomous $C^\infty$ Lagrangian $L_0$ ($N \ge 1$), $\mathcal{H}_{L_0}(j^{2N-1} q(t)) =
\mathcal{H}_{L_0}(j^{2N-1} q(t_0))$ for all $t, t_0 \in \mathbb{R}$. -/
theorem ostrogradskyEnergy_jetCurve_eq {N : ℕ} (hN : 1 ≤ N) {L₀ : (Fin (N + 1) → E) → ℝ}
    {q : ℝ → E} (hL₀ : ContDiff ℝ ∞ L₀)
    (hq : IsHigherOrderEulerLagrangeSol (fun p : ℝ × (Fin (N + 1) → E) ↦ L₀ p.2) q) (t t₀ : ℝ) :
    ostrogradskyEnergy hN L₀ (jetCurve (2 * N - 1) q t) =
      ostrogradskyEnergy hN L₀ (jetCurve (2 * N - 1) q t₀) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_ostrogradskyEnergy_jetCurve_zero hN hL₀ hq s).differentiableAt)
    (fun s ↦ (hasDerivAt_ostrogradskyEnergy_jetCurve_zero hN hL₀ hq s).deriv) t t₀

end OstrogradskyEnergy

/-! ### Fourth-order bi-frequency oscillator mode and sharpness witnesses -/

section Witnesses

/-- Second-order ($N = 2$) autonomous bi-frequency oscillator Lagrangian
$\mathcal{L}_{\omega_1, \omega_2}(z_0, z_1, z_2) = \frac{1}{2} z_2^2 -
\frac{1}{2}(\omega_1^2 + \omega_2^2) z_1^2 + \frac{1}{2}\omega_1^2 \omega_2^2 z_0^2$. -/
noncomputable def biFreqOscillatorLagrangian (ω₁ ω₂ : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * (z 2) ^ 2 - (1 / 2) * (ω₁ ^ 2 + ω₂ ^ 2) * (z 1) ^ 2 +
    (1 / 2) * ω₁ ^ 2 * ω₂ ^ 2 * (z 0) ^ 2

/-- Definitional formula for `PaperLib.Dynamics.biFreqOscillatorLagrangian`. -/
lemma biFreqOscillatorLagrangian_def (ω₁ ω₂ : ℝ) (z : Fin 3 → ℝ) :
    biFreqOscillatorLagrangian ω₁ ω₂ z = (1 / 2) * (z 2) ^ 2 -
      (1 / 2) * (ω₁ ^ 2 + ω₂ ^ 2) * (z 1) ^ 2 + (1 / 2) * ω₁ ^ 2 * ω₂ ^ 2 * (z 0) ^ 2 := by rfl

@[simp, grind =] lemma biFreqOscillatorLagrangian_apply (ω₁ ω₂ : ℝ) (z : Fin 3 → ℝ) :
    biFreqOscillatorLagrangian ω₁ ω₂ z = (1 / 2) * (z 2) ^ 2 -
      (1 / 2) * (ω₁ ^ 2 + ω₂ ^ 2) * (z 1) ^ 2 + (1 / 2) * ω₁ ^ 2 * ω₂ ^ 2 * (z 0) ^ 2 := by rfl

/-- `PaperLib.Dynamics.biFreqOscillatorLagrangian` is $C^\infty$ for all $\omega_1, \omega_2$. -/
theorem contDiff_biFreqOscillatorLagrangian (ω₁ ω₂ : ℝ) :
    ContDiff ℝ ∞ (biFreqOscillatorLagrangian ω₁ ω₂) := by
  unfold biFreqOscillatorLagrangian
  have h0 : ContDiff ℝ ∞ (fun z : Fin 3 → ℝ ↦ z 0) := contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0
  have h1 : ContDiff ℝ ∞ (fun z : Fin 3 → ℝ ↦ z 1) := contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
  have h2 : ContDiff ℝ ∞ (fun z : Fin 3 → ℝ ↦ z 2) := contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2
  exact ((contDiff_const.mul (h2.pow 2)).sub (contDiff_const.mul (h1.pow 2))).add
    (contDiff_const.mul (h0.pow 2))

private lemma deriv_half_mul_sq_add_const (a c x : ℝ) :
    deriv (fun v : ℝ ↦ (1 / 2) * a * v ^ 2 + c) x = a * x := by
  rw [(((hasDerivAt_pow 2 x).const_mul ((1 / 2) * a)).fun_add (hasDerivAt_const x c)).deriv]; ring

/-- Explicit partial Riesz gradients of the lifted bi-frequency oscillator Lagrangian. -/
theorem jetSlotGrad_biFreqOscillatorLagrangian (ω₁ ω₂ t : ℝ) (z : Fin 3 → ℝ) :
    jetSlotGrad (fun p : ℝ × (Fin 3 → ℝ) ↦ biFreqOscillatorLagrangian ω₁ ω₂ p.2) 0 t z =
      ω₁ ^ 2 * ω₂ ^ 2 * z 0 ∧
    jetSlotGrad (fun p : ℝ × (Fin 3 → ℝ) ↦ biFreqOscillatorLagrangian ω₁ ω₂ p.2) 1 t z =
      -(ω₁ ^ 2 + ω₂ ^ 2) * z 1 ∧
    jetSlotGrad (fun p : ℝ × (Fin 3 → ℝ) ↦ biFreqOscillatorLagrangian ω₁ ω₂ p.2) 2 t z = z 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [jetSlotGrad_def, gradient_eq_deriv', show (fun v ↦ biFreqOscillatorLagrangian ω₁ ω₂
        (update z 0 v)) = fun v ↦ (1 / 2) * (ω₁ ^ 2 * ω₂ ^ 2) * v ^ 2 +
        ((1 / 2) * (z 2) ^ 2 - (1 / 2) * (ω₁ ^ 2 + ω₂ ^ 2) * (z 1) ^ 2) by ext v; simp; ring,
      deriv_half_mul_sq_add_const]
  · rw [jetSlotGrad_def, gradient_eq_deriv', show (fun v ↦ biFreqOscillatorLagrangian ω₁ ω₂
        (update z 1 v)) = fun v ↦ (1 / 2) * (-(ω₁ ^ 2 + ω₂ ^ 2)) * v ^ 2 +
        ((1 / 2) * (z 2) ^ 2 + (1 / 2) * ω₁ ^ 2 * ω₂ ^ 2 * (z 0) ^ 2) by ext v; simp; ring,
      deriv_half_mul_sq_add_const]
  · rw [jetSlotGrad_def, gradient_eq_deriv', show (fun v ↦ biFreqOscillatorLagrangian ω₁ ω₂
        (update z 2 v)) = fun v ↦ (1 / 2) * 1 * v ^ 2 + (-(1 / 2) * (ω₁ ^ 2 + ω₂ ^ 2) * (z 1) ^ 2 +
        (1 / 2) * ω₁ ^ 2 * ω₂ ^ 2 * (z 0) ^ 2) by ext v; simp; ring,
      deriv_half_mul_sq_add_const, one_mul]

/-- Explicit fourth-order Euler–Lagrange operator of
`PaperLib.Dynamics.biFreqOscillatorLagrangian`. -/
theorem higherOrderEulerLagrangeOp_biFreqOscillatorLagrangian (ω₁ ω₂ : ℝ) {q : ℝ → ℝ}
    (hq : ContDiff ℝ ∞ q) (t : ℝ) : higherOrderEulerLagrangeOp
      (fun p : ℝ × (Fin 3 → ℝ) ↦ biFreqOscillatorLagrangian ω₁ ω₂ p.2) q t =
      iteratedDeriv 4 q t + (ω₁ ^ 2 + ω₂ ^ 2) * iteratedDeriv 2 q t + ω₁ ^ 2 * ω₂ ^ 2 * q t := by
  let L : ℝ × (Fin 3 → ℝ) → ℝ := fun p ↦ biFreqOscillatorLagrangian ω₁ ω₂ p.2
  have hg0 : jetSlotGrad L 0 t (jetCurve 2 q t) = ω₁ ^ 2 * ω₂ ^ 2 * q t := by
    rw [(jetSlotGrad_biFreqOscillatorLagrangian ω₁ ω₂ t (jetCurve 2 q t)).1]; simp
  have hg1 : (fun s ↦ jetSlotGrad L 1 s (jetCurve 2 q s)) =
      fun s ↦ -(ω₁ ^ 2 + ω₂ ^ 2) * iteratedDeriv 1 q s := by
    ext s; rw [(jetSlotGrad_biFreqOscillatorLagrangian ω₁ ω₂ s (jetCurve 2 q s)).2.1]; simp
  have hg2 : (fun s ↦ jetSlotGrad L 2 s (jetCurve 2 q s)) = iteratedDeriv 2 q := by
    ext s; rw [(jetSlotGrad_biFreqOscillatorLagrangian ω₁ ω₂ s (jetCurve 2 q s)).2.2]; simp
  rw [higherOrderEulerLagrangeOp_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, iteratedDeriv_zero, one_smul, Fin.val_one, pow_one,
    iteratedDeriv_one, Fin.val_two]
  have hd1 := (((contDiff_iteratedDeriv hq 1).differentiable (by simp) t).hasDerivAt.const_mul
    (-(ω₁ ^ 2 + ω₂ ^ 2))).deriv
  have hd2 : iteratedDeriv 2 (iteratedDeriv 2 q) t = iteratedDeriv 4 q t := by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  rw [hg0, hg1, hg2, hd1, ← iteratedDeriv_succ, hd2]; simp only [smul_eq_mul]; ring

/-- Explicit Jacobi–Ostrogradsky energy of `PaperLib.Dynamics.biFreqOscillatorLagrangian`. -/
theorem ostrogradskyEnergy_biFreqOscillatorLagrangian (ω₁ ω₂ : ℝ) (w : Fin 4 → ℝ) :
    ostrogradskyEnergy (by decide : 1 ≤ 2) (biFreqOscillatorLagrangian ω₁ ω₂) w =
      (1 / 2) * (w 2) ^ 2 - (1 / 2) * (ω₁ ^ 2 + ω₂ ^ 2) * (w 1) ^ 2 -
        w 3 * w 1 - (1 / 2) * ω₁ ^ 2 * ω₂ ^ 2 * (w 0) ^ 2 := by
  have hΦ2 : (fun p : ℝ × (Fin 3 → ℝ) ↦ jetSlotGrad
      (fun q : ℝ × (Fin 3 → ℝ) ↦ biFreqOscillatorLagrangian ω₁ ω₂ q.2) 2 p.1 p.2) =
      fun p ↦ p.2 2 := funext fun ⟨s, z⟩ ↦ (jetSlotGrad_biFreqOscillatorLagrangian ω₁ ω₂ s z).2.2
  have hDΦ2 : formalTotalDeriv (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 2) (0, w) = w 3 := by
    let clm := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
    rw [formalTotalDeriv_apply, show (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 2) = clm from rfl, clm.fderiv]
    rfl
  rw [ostrogradskyEnergy_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, iteratedFormalTotalDeriv_zero,
    iteratedFormalTotalDeriv_one, jetTruncate_rfl]
  rw [(jetSlotGrad_biFreqOscillatorLagrangian ω₁ ω₂ 0 _).2.1,
    (jetSlotGrad_biFreqOscillatorLagrangian ω₁ ω₂ 0 _).2.2, hΦ2, hDΦ2]
  simp only [biFreqOscillatorLagrangian_apply, jetTruncate_apply, RCLike.inner_apply, conj_trivial,
    Nat.reduceAdd, Nat.reduceSub, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show ∀ h, w ⟨0, h⟩ = w 0 from fun _ ↦ rfl, show ∀ h, w ⟨1, h⟩ = w 1 from fun _ ↦ rfl,
    show ∀ h, w ⟨2, h⟩ = w 2 from fun _ ↦ rfl]; ring

private lemma iteratedDeriv_cos_mul_witness (ω₀ t : ℝ) :
    iteratedDeriv 1 (fun s : ℝ ↦ Real.cos (ω₀ * s)) t = -ω₀ * Real.sin (ω₀ * t) ∧
    iteratedDeriv 2 (fun s : ℝ ↦ Real.cos (ω₀ * s)) t = -ω₀ ^ 2 * Real.cos (ω₀ * t) ∧
    iteratedDeriv 3 (fun s : ℝ ↦ Real.cos (ω₀ * s)) t = ω₀ ^ 3 * Real.sin (ω₀ * t) ∧
    iteratedDeriv 4 (fun s : ℝ ↦ Real.cos (ω₀ * s)) t = ω₀ ^ 4 * Real.cos (ω₀ * t) := by
  have hfn1 : iteratedDeriv 1 (fun s : ℝ ↦ Real.cos (ω₀ * s)) =
      fun s : ℝ ↦ -ω₀ * Real.sin (ω₀ * s) :=
    funext fun s ↦ by rw [iteratedDeriv_one, ((hasDerivAt_const_mul ω₀).cos).deriv]; ring
  have hfn2 : iteratedDeriv 2 (fun s : ℝ ↦ Real.cos (ω₀ * s)) =
      fun s : ℝ ↦ -ω₀ ^ 2 * Real.cos (ω₀ * s) := funext fun s ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, hfn1,
      (((hasDerivAt_const_mul ω₀).sin).const_mul (-ω₀)).deriv]; ring
  have hfn3 : iteratedDeriv 3 (fun s : ℝ ↦ Real.cos (ω₀ * s)) =
      fun s : ℝ ↦ ω₀ ^ 3 * Real.sin (ω₀ * s) := funext fun s ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hfn2,
      (((hasDerivAt_const_mul ω₀).cos).const_mul (-ω₀ ^ 2)).deriv]; ring
  have hfn4 : iteratedDeriv 4 (fun s : ℝ ↦ Real.cos (ω₀ * s)) =
      fun s : ℝ ↦ ω₀ ^ 4 * Real.cos (ω₀ * s) := funext fun s ↦ by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hfn3,
      (((hasDerivAt_const_mul ω₀).sin).const_mul (ω₀ ^ 3)).deriv]; ring
  exact ⟨congr_fun hfn1 t, congr_fun hfn2 t, congr_fun hfn3 t, congr_fun hfn4 t⟩

/-- **Harmonic mode solution witness**: $q_{\omega_1}(t) = \cos(\omega_1 t)$ is a smooth
Euler–Lagrange solution for `PaperLib.Dynamics.biFreqOscillatorLagrangian`. -/
theorem isHigherOrderEulerLagrangeSol_biFreqOscillator_cos (ω₁ ω₂ : ℝ) :
    IsHigherOrderEulerLagrangeSol (fun p : ℝ × (Fin 3 → ℝ) ↦ biFreqOscillatorLagrangian ω₁ ω₂ p.2)
      (fun t ↦ Real.cos (ω₁ * t)) := by
  have hq : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.cos (ω₁ * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  refine ⟨hq, fun t ↦ ?_⟩; obtain ⟨_, h2, _, h4⟩ := iteratedDeriv_cos_mul_witness ω₁ t
  rw [higherOrderEulerLagrangeOp_biFreqOscillatorLagrangian ω₁ ω₂ hq t, h2, h4]; ring

/-- **Sign-indefinite conserved Ostrogradsky energy of the harmonic mode**: along
$q_{\omega_1}(t) = \cos(\omega_1 t)$, the energy equals $\frac{1}{2}\omega_1^2(\omega_1^2 -
\omega_2^2)$ for all $t$. -/
theorem ostrogradskyEnergy_biFreqOscillator_cos (ω₁ ω₂ t : ℝ) :
    ostrogradskyEnergy (by decide : 1 ≤ 2) (biFreqOscillatorLagrangian ω₁ ω₂)
        (jetCurve 3 (fun s ↦ Real.cos (ω₁ * s)) t) = (1 / 2) * ω₁ ^ 2 * (ω₁ ^ 2 - ω₂ ^ 2) := by
  obtain ⟨h1, h2, h3, _⟩ := iteratedDeriv_cos_mul_witness ω₁ t
  rw [ostrogradskyEnergy_biFreqOscillatorLagrangian]
  simp only [jetCurve_apply, Fin.val_zero, iteratedDeriv_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, h1, h2, h3]
  calc
    (1 / 2) * (-ω₁ ^ 2 * Real.cos (ω₁ * t)) ^ 2 -
        (1 / 2) * (ω₁ ^ 2 + ω₂ ^ 2) * (-ω₁ * Real.sin (ω₁ * t)) ^ 2 -
        ω₁ ^ 3 * Real.sin (ω₁ * t) * (-ω₁ * Real.sin (ω₁ * t)) -
        (1 / 2) * ω₁ ^ 2 * ω₂ ^ 2 * Real.cos (ω₁ * t) ^ 2
      = (1 / 2) * ω₁ ^ 2 * (ω₁ ^ 2 - ω₂ ^ 2) *
          (Real.cos (ω₁ * t) ^ 2 + Real.sin (ω₁ * t) ^ 2) := by ring
    _ = (1 / 2) * ω₁ ^ 2 * (ω₁ ^ 2 - ω₂ ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- **Sharpness of the Euler–Lagrange hypothesis for Ostrogradsky energy conservation**: for
$\omega_1 = 1$, $\omega_2 = 2$, and $\tilde{q}(t) = t$, $\mathcal{E}_{L_{1, 2}}(\tilde{q})(1) = 4$
and $\mathcal{H}_{\mathcal{L}_{1, 2}}(j^3 \tilde{q}(0)) = -\frac{5}{2} \ne -\frac{9}{2} =
\mathcal{H}_{\mathcal{L}_{1, 2}}(j^3 \tilde{q}(1))$. -/
theorem biFreqOscillator_nonSol_energy_ne :
    ContDiff ℝ ∞ (fun t : ℝ ↦ t) ∧
    higherOrderEulerLagrangeOp
      (fun p : ℝ × (Fin 3 → ℝ) ↦ biFreqOscillatorLagrangian 1 2 p.2) (fun t ↦ t) 1 = 4 ∧
    ostrogradskyEnergy (by decide : 1 ≤ 2) (biFreqOscillatorLagrangian 1 2)
      (jetCurve 3 (fun t : ℝ ↦ t) 0) = -(5 / 2) ∧
    ostrogradskyEnergy (by decide : 1 ≤ 2) (biFreqOscillatorLagrangian 1 2)
      (jetCurve 3 (fun t : ℝ ↦ t) 1) = -(9 / 2) ∧
    ostrogradskyEnergy (by decide : 1 ≤ 2) (biFreqOscillatorLagrangian 1 2)
      (jetCurve 3 (fun t : ℝ ↦ t) 0) ≠
      ostrogradskyEnergy (by decide : 1 ≤ 2) (biFreqOscillatorLagrangian 1 2)
        (jetCurve 3 (fun t : ℝ ↦ t) 1) := by
  let L : ℝ × (Fin 3 → ℝ) → ℝ := fun p ↦ biFreqOscillatorLagrangian 1 2 p.2
  have hid_eq : (fun t : ℝ ↦ t) = fun t : ℝ ↦ t ^ 1 := funext fun t ↦ (pow_one t).symm
  have hel : higherOrderEulerLagrangeOp L (fun t ↦ t) 1 = 4 := by
    rw [higherOrderEulerLagrangeOp_biFreqOscillatorLagrangian 1 2 contDiff_fun_id 1, hid_eq]
    simp only [iteratedDeriv_pow]; norm_num
  have henergy : ∀ t : ℝ, ostrogradskyEnergy (by decide : 1 ≤ 2) (biFreqOscillatorLagrangian 1 2)
        (jetCurve 3 (fun s : ℝ ↦ s) t) = -(5 / 2) - 2 * t ^ 2 := fun t ↦ by
    rw [ostrogradskyEnergy_biFreqOscillatorLagrangian, hid_eq]
    simp only [jetCurve_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, iteratedDeriv_pow]; norm_num
  refine ⟨contDiff_fun_id, hel, by rw [henergy 0]; norm_num, by rw [henergy 1]; norm_num, ?_⟩
  rw [henergy 0, henergy 1]; norm_num

/-- **Sharpness of higher-order jet boundary conditions for stationary action**: for $\omega_1 = 1$,
$\omega_2 = 2$, $q(t) = \cos t$, and $q_\lambda(t) = \cos t + \lambda \sin(2t)$ on $[0, \pi]$,
$\eta(0) = \eta(\pi) = 0$ while $\eta^{(1)}(0) = \eta^{(1)}(\pi) = 2$, and the action derivative
at $\lambda = 0$ equals $4 \ne 0$. -/
theorem biFreqOscillator_boundary_sharpness :
    IsHigherOrderEulerLagrangeSol
      (fun p : ℝ × (Fin 3 → ℝ) ↦ biFreqOscillatorLagrangian 1 2 p.2) Real.cos ∧
    (∀ t : ℝ, deriv (fun lam : ℝ ↦ Real.cos t + lam * Real.sin (2 * t)) 0 = Real.sin (2 * t)) ∧
    deriv (fun lam : ℝ ↦ Real.cos 0 + lam * Real.sin (2 * 0)) 0 = 0 ∧
    deriv (fun lam : ℝ ↦ Real.cos Real.pi + lam * Real.sin (2 * Real.pi)) 0 = 0 ∧
    iteratedDeriv 1
      (fun s : ℝ ↦ deriv (fun lam : ℝ ↦ Real.cos s + lam * Real.sin (2 * s)) 0) 0 = 2 ∧
    iteratedDeriv 1
      (fun s : ℝ ↦ deriv (fun lam : ℝ ↦ Real.cos s + lam * Real.sin (2 * s)) 0) Real.pi = 2 ∧
    deriv (fun lam : ℝ ↦
      higherOrderAction (fun p : ℝ × (Fin 3 → ℝ) ↦ biFreqOscillatorLagrangian 1 2 p.2)
        (fun t ↦ Real.cos t + lam * Real.sin (2 * t)) 0 Real.pi) 0 = 4 := by
  let L : ℝ × (Fin 3 → ℝ) → ℝ := fun p ↦ biFreqOscillatorLagrangian 1 2 p.2
  have hcos_eq : Real.cos = fun t : ℝ ↦ Real.cos (1 * t) := funext fun t ↦ by simp
  have hsol : IsHigherOrderEulerLagrangeSol L Real.cos := by
    rw [hcos_eq]; exact isHigherOrderEulerLagrangeSol_biFreqOscillator_cos 1 2
  have hη : ∀ t : ℝ,
      deriv (fun lam : ℝ ↦ Real.cos t + lam * Real.sin (2 * t)) 0 = Real.sin (2 * t) := fun t ↦ by
    rw [((hasDerivAt_const (0 : ℝ) (Real.cos t)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (Real.sin (2 * t)))).deriv]; ring
  have hη_fn := funext hη
  have hη_der : ∀ s : ℝ, deriv (fun u : ℝ ↦ Real.sin (2 * u)) s = 2 * Real.cos (2 * s) :=
    fun s ↦ by rw [((hasDerivAt_const_mul (2 : ℝ)).sin).deriv]; ring
  have hB_end : ∀ t : ℝ, Real.sin (2 * t) = 0 →
      higherOrderConcomitant L Real.cos (fun s ↦ Real.sin (2 * s)) t =
        -2 * Real.cos t * Real.cos (2 * t) := fun t hsin ↦ by
    obtain ⟨_, h2, _, _⟩ := iteratedDeriv_cos_mul_witness 1 t
    rw [higherOrderConcomitant_eq_sum_fin, Fin.sum_univ_two]
    simp only [Fin.val_zero, zero_add, Finset.sum_range_one, pow_zero, iteratedDeriv_zero,
      Nat.sub_zero, one_mul, Fin.succ_zero_eq_one, Fin.val_one, Fin.succ_one_eq_two]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, iteratedDeriv_zero, Nat.sub_zero, one_mul, pow_one, Nat.sub_self,
      iteratedDeriv_one, hsin, inner_zero_right, mul_zero, add_zero, hη_der t]
    rw [(jetSlotGrad_biFreqOscillatorLagrangian 1 2 t (jetCurve 2 Real.cos t)).2.2]
    simp only [jetCurve_apply, Fin.val_two, RCLike.inner_apply, conj_trivial]
    rw [hcos_eq, h2]; simp only [one_pow, one_mul, neg_mul]; ring
  have hact : deriv (fun lam : ℝ ↦
      higherOrderAction L (fun t ↦ Real.cos t + lam * Real.sin (2 * t)) 0 Real.pi) 0 = 4 := by
    have hL : ContDiff ℝ ∞ L := (contDiff_biFreqOscillatorLagrangian 1 2).comp contDiff_snd
    have hFam : ContDiff ℝ ∞ (uncurry fun lam t : ℝ ↦ Real.cos t + lam * Real.sin (2 * t)) :=
      (Real.contDiff_cos.comp contDiff_snd).add
        (contDiff_fst.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)))
    rw [deriv_higherOrderAction_family_zero hL hFam (q := Real.cos) (fun t ↦ by simp) 0 Real.pi,
      hη_fn, hB_end Real.pi (by rw [Real.sin_two_mul, Real.sin_pi]; ring), hB_end 0 (by simp),
      Real.cos_two_mul, Real.cos_pi]
    simp only [hsol.eulerLagrange_eq_zero, inner_zero_left, intervalIntegral.integral_zero,
      Real.cos_zero]
    norm_num
  exact ⟨hsol, hη, by rw [hη 0]; simp, by rw [hη Real.pi, Real.sin_two_mul, Real.sin_pi]; ring,
    by rw [hη_fn, iteratedDeriv_one, hη_der 0]; simp,
    by rw [hη_fn, iteratedDeriv_one, hη_der Real.pi, Real.cos_two_mul, Real.cos_pi]; norm_num, hact⟩

end Witnesses

end PaperLib.Dynamics
