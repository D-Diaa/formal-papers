module

public import PaperLib.Analysis.PDE.BoxSineBasis
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Regular Even-Order Self-Adjoint Differential Operators on $(0, \pi)$

Develops the operator framework, integration-by-parts symmetry, eigenvalue positivity under
alternating sign conditions, explicit second-order trigonometric spectral base case, and
negative-potential sharpness witness for regular $2s$-th order self-adjoint differential operators
$$l(v)(x) = (-1)^s v^{(2s)}(x) + \sum_{j=0}^{s-1} \frac{\mathrm{d}^j}{\mathrm{d}x^j}
  \left(p_j(x) v^{(j)}(x)\right)$$
on $[0, \pi]$ subject to the hinged (Navier) boundary conditions
$$v^{(2j)}(0) = v^{(2j)}(\pi) = 0 \qquad (j = 0, 1, \dots, s - 1).$$

## Main declarations

- `ODE.evenOrderSelfAdjointOp`, `ODE.evenOrderSelfAdjointOp_def`: the $2s$-th order formal
  differential operator $l(v)$ on $[0, \pi]$ realized via `iteratedDerivWithin`.
- `ODE.IsAdmissibleEvenOrderCoeff`, `ODE.isAdmissibleEvenOrderCoeff_def`,
  `ODE.isAdmissibleEvenOrderCoeff_iff`: $C^\infty([0, \pi])$ smoothness and odd-order endpoint
  vanishing $p_j^{(2i+1)}(0) = p_j^{(2i+1)}(\pi) = 0$.
- `ODE.SatisfiesHingedBC`, `ODE.satisfiesHingedBC_def`, `ODE.satisfiesHingedBC_iff`: hinged
  even-derivative boundary conditions $v^{(2j)}(0) = v^{(2j)}(\pi) = 0$ ($0 \le j < s$).
- `ODE.IsEvenOrderEigenpair`, `ODE.isEvenOrderEigenpair_def`, `ODE.isEvenOrderEigenpair_iff`:
  classical eigenpair predicate $l(X) = \lambda X$ on $[0, \pi]$ with hinged boundary conditions.
- `ODE.integral_evenOrderSelfAdjointOp_mul_eq_bilinear`,
  `ODE.integral_evenOrderSelfAdjointOp_mul_eq`, `ODE.integral_evenOrderSelfAdjointOp_mul_self_eq`,
  `ODE.eigenvalue_pos_of_alternating_nonneg`: integration-by-parts symmetry, symmetric quadratic
  form representation, and strict eigenvalue positivity when $(-1)^j p_j \ge 0$ on $[0, \pi]$.
- `ODE.sturmLiouville_s1_zero_potential_base_case`,
  `ODE.not_eigenvalue_pos_of_negative_potential`: unconditional under standard Lean axioms
  trigonometric base
  case ($s = 1, p_0 = 0$) and negative-potential sharpness counterexample ($s = 1, p_0 = -2$).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Real Topology

namespace ODE

/-! ### 1. Differential Operator, Admissible Coefficients, and Hinged Boundary Conditions -/

section Definitions

/-- The $2s$-th order symmetric differential operator
$l(v)(x) = (-1)^s v^{(2s)}(x) + \sum_{j=0}^{s-1} \frac{\mathrm{d}^j}{\mathrm{d}x^j}(p_j v^{(j)})$
on $[0, \pi]$, realized via `iteratedDerivWithin` on `Set.Icc 0 Real.pi`. -/
@[expose] noncomputable def evenOrderSelfAdjointOp (s : ℕ) (p : Fin s → ℝ → ℝ)
    (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ s * iteratedDerivWithin (2 * s) v (Icc 0 Real.pi) x +
    ∑ j : Fin s, iteratedDerivWithin j.1
      (fun t ↦ p j t * iteratedDerivWithin j.1 v (Icc 0 Real.pi) t) (Icc 0 Real.pi) x

/-- Definitional unfolding of `ODE.evenOrderSelfAdjointOp`. -/
lemma evenOrderSelfAdjointOp_def (s : ℕ) (p : Fin s → ℝ → ℝ) (v : ℝ → ℝ) (x : ℝ) :
    evenOrderSelfAdjointOp s p v x =
      (-1 : ℝ) ^ s * iteratedDerivWithin (2 * s) v (Icc 0 Real.pi) x +
        ∑ j : Fin s, iteratedDerivWithin j.1
          (fun t ↦ p j t * iteratedDerivWithin j.1 v (Icc 0 Real.pi) t) (Icc 0 Real.pi) x :=
  rfl

/-- Admissibility of the spatial coefficients $p_0, \dots, p_{s-1}$ on $[0, \pi]$: each $p_j$ is
$C^\infty$ on $[0, \pi]$ and all odd-order derivatives $p_j^{(2i+1)}$ vanish at $0$ and $\pi$. -/
@[expose] def IsAdmissibleEvenOrderCoeff (s : ℕ) (p : Fin s → ℝ → ℝ) : Prop :=
  (∀ j : Fin s, ContDiffOn ℝ ⊤ (p j) (Icc 0 Real.pi)) ∧
    ∀ (j : Fin s) (i : ℕ),
      iteratedDerivWithin (2 * i + 1) (p j) (Icc 0 Real.pi) 0 = 0 ∧
        iteratedDerivWithin (2 * i + 1) (p j) (Icc 0 Real.pi) Real.pi = 0

/-- Definitional unfolding of `ODE.IsAdmissibleEvenOrderCoeff`. -/
lemma isAdmissibleEvenOrderCoeff_def (s : ℕ) (p : Fin s → ℝ → ℝ) :
    IsAdmissibleEvenOrderCoeff s p =
      ((∀ j : Fin s, ContDiffOn ℝ ⊤ (p j) (Icc 0 Real.pi)) ∧
        ∀ (j : Fin s) (i : ℕ),
          iteratedDerivWithin (2 * i + 1) (p j) (Icc 0 Real.pi) 0 = 0 ∧
            iteratedDerivWithin (2 * i + 1) (p j) (Icc 0 Real.pi) Real.pi = 0) :=
  rfl

/-- Characterization of `ODE.IsAdmissibleEvenOrderCoeff`. -/
@[simp, grind =]
theorem isAdmissibleEvenOrderCoeff_iff (s : ℕ) (p : Fin s → ℝ → ℝ) :
    IsAdmissibleEvenOrderCoeff s p ↔
      (∀ j : Fin s, ContDiffOn ℝ ⊤ (p j) (Icc 0 Real.pi)) ∧
        ∀ (j : Fin s) (i : ℕ),
          iteratedDerivWithin (2 * i + 1) (p j) (Icc 0 Real.pi) 0 = 0 ∧
            iteratedDerivWithin (2 * i + 1) (p j) (Icc 0 Real.pi) Real.pi = 0 :=
  Iff.rfl

/-- Hinged (Navier) boundary conditions $v^{(2j)}(0) = v^{(2j)}(\pi) = 0$ for $j = 0, \dots, s - 1$
on $[0, \pi]$. -/
@[expose] def SatisfiesHingedBC (s : ℕ) (v : ℝ → ℝ) : Prop :=
  ∀ j : Fin s,
    iteratedDerivWithin (2 * j.1) v (Icc 0 Real.pi) 0 = 0 ∧
      iteratedDerivWithin (2 * j.1) v (Icc 0 Real.pi) Real.pi = 0

/-- Definitional unfolding of `ODE.SatisfiesHingedBC`. -/
lemma satisfiesHingedBC_def (s : ℕ) (v : ℝ → ℝ) :
    SatisfiesHingedBC s v =
      ∀ j : Fin s,
        iteratedDerivWithin (2 * j.1) v (Icc 0 Real.pi) 0 = 0 ∧
          iteratedDerivWithin (2 * j.1) v (Icc 0 Real.pi) Real.pi = 0 :=
  rfl

/-- Characterization of `ODE.SatisfiesHingedBC`. -/
@[simp, grind =]
theorem satisfiesHingedBC_iff (s : ℕ) (v : ℝ → ℝ) :
    SatisfiesHingedBC s v ↔
      ∀ j : Fin s,
        iteratedDerivWithin (2 * j.1) v (Icc 0 Real.pi) 0 = 0 ∧
          iteratedDerivWithin (2 * j.1) v (Icc 0 Real.pi) Real.pi = 0 :=
  Iff.rfl

/-- Classical eigenpair predicate: $X \in C^{2s}([0, \pi])$ satisfies the hinged boundary
conditions and $l(X)(x) = \lambda X(x)$ for all $x \in [0, \pi]$. -/
@[expose] def IsEvenOrderEigenpair (s : ℕ) (p : Fin s → ℝ → ℝ) (lam : ℝ) (X : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (2 * s) X (Icc 0 Real.pi) ∧
    SatisfiesHingedBC s X ∧
    ∀ x ∈ Icc 0 Real.pi, evenOrderSelfAdjointOp s p X x = lam * X x

/-- Definitional unfolding of `ODE.IsEvenOrderEigenpair`. -/
lemma isEvenOrderEigenpair_def (s : ℕ) (p : Fin s → ℝ → ℝ) (lam : ℝ) (X : ℝ → ℝ) :
    IsEvenOrderEigenpair s p lam X =
      (ContDiffOn ℝ (2 * s) X (Icc 0 Real.pi) ∧
        SatisfiesHingedBC s X ∧
        ∀ x ∈ Icc 0 Real.pi, evenOrderSelfAdjointOp s p X x = lam * X x) :=
  rfl

/-- Characterization of `ODE.IsEvenOrderEigenpair`. -/
@[simp, grind =]
theorem isEvenOrderEigenpair_iff (s : ℕ) (p : Fin s → ℝ → ℝ) (lam : ℝ) (X : ℝ → ℝ) :
    IsEvenOrderEigenpair s p lam X ↔
      ContDiffOn ℝ (2 * s) X (Icc 0 Real.pi) ∧
        SatisfiesHingedBC s X ∧
        ∀ x ∈ Icc 0 Real.pi, evenOrderSelfAdjointOp s p X x = lam * X x :=
  Iff.rfl

end Definitions

/-! ### 2. Integration-by-Parts Symmetry and Eigenvalue Positivity -/

section SymmetryAndPositivity

private lemma uniqueDiffOn_Icc_pi : UniqueDiffOn ℝ (Icc 0 Real.pi) :=
  uniqueDiffOn_Icc Real.pi_pos

private lemma iteratedDerivWithin_iteratedDerivWithin (m n : ℕ) (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) :
    iteratedDerivWithin m (iteratedDerivWithin n f s) s x =
      iteratedDerivWithin (m + n) f s x := by
  have h1 : iteratedDerivWithin n f s = (fun g : ℝ → ℝ ↦ derivWithin g s)^[n] f :=
    funext fun y ↦ iteratedDerivWithin_eq_iterate
  rw [iteratedDerivWithin_eq_iterate, h1, ← Function.iterate_add_apply,
    ← iteratedDerivWithin_eq_iterate]

private lemma contDiffOn_iteratedDerivWithin_of_add {m n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + n : ℕ) f (Icc 0 Real.pi)) :
    ContDiffOn ℝ (m : ℕ) (iteratedDerivWithin n f (Icc 0 Real.pi)) (Icc 0 Real.pi) := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv uniqueDiffOn_Icc_pi] at hf ⊢
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [show iteratedDerivWithin k (iteratedDerivWithin n f (Icc 0 Real.pi)) (Icc 0 Real.pi) =
        iteratedDerivWithin (k + n) f (Icc 0 Real.pi) from
      funext (iteratedDerivWithin_iteratedDerivWithin k n f (Icc 0 Real.pi))]
    exact hf.1 (k + n) (by omega)
  · rw [show iteratedDerivWithin k (iteratedDerivWithin n f (Icc 0 Real.pi)) (Icc 0 Real.pi) =
        iteratedDerivWithin (k + n) f (Icc 0 Real.pi) from
      funext (iteratedDerivWithin_iteratedDerivWithin k n f (Icc 0 Real.pi))]
    exact hf.2 (k + n) (by omega)

private lemma continuousOn_iteratedDerivWithin_Icc_pi {f : ℝ → ℝ} {n m : ℕ}
    (hf : ContDiffOn ℝ n f (Icc 0 Real.pi)) (hm : (m : WithTop ℕ∞) ≤ n) :
    ContinuousOn (iteratedDerivWithin m f (Icc 0 Real.pi)) (Icc 0 Real.pi) :=
  hf.continuousOn_iteratedDerivWithin (mod_cast hm) uniqueDiffOn_Icc_pi

private lemma intervalIntegral_ibp_Icc_pi {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 Real.pi)) (hg : ContDiffOn ℝ 1 g (Icc 0 Real.pi)) :
    ∫ x in (0 : ℝ)..Real.pi, derivWithin f (Icc 0 Real.pi) x * g x =
      f Real.pi * g Real.pi - f 0 * g 0 -
        ∫ x in (0 : ℝ)..Real.pi, f x * derivWithin g (Icc 0 Real.pi) x := by
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hfd : ∀ x ∈ Icc 0 Real.pi, HasDerivWithinAt f (derivWithin f (Icc 0 Real.pi) x)
      (Icc 0 Real.pi) x := fun x hx ↦
    (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hgd : ∀ x ∈ Icc 0 Real.pi, HasDerivWithinAt g (derivWithin g (Icc 0 Real.pi) x)
      (Icc 0 Real.pi) x := fun x hx ↦
    (hg.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hfi : IntervalIntegrable (derivWithin f (Icc 0 Real.pi)) volume 0 Real.pi :=
    (hf.continuousOn_derivWithin uniqueDiffOn_Icc_pi le_rfl).intervalIntegrable_of_Icc hpi
  have hgi : IntervalIntegrable (derivWithin g (Icc 0 Real.pi)) volume 0 Real.pi :=
    (hg.continuousOn_derivWithin uniqueDiffOn_Icc_pi le_rfl).intervalIntegrable_of_Icc hpi
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := f) (v := g) (u' := derivWithin f (Icc 0 Real.pi)) (v' := derivWithin g (Icc 0 Real.pi))
    (by rwa [uIcc_of_le hpi]) (by rwa [uIcc_of_le hpi]) hfi hgi
  linarith

private lemma iterated_ibp_zero_bc {f g : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ k f (Icc 0 Real.pi)) (hg : ContDiffOn ℝ k g (Icc 0 Real.pi))
    (hbc : ∀ m < k,
      iteratedDerivWithin (k - 1 - m) f (Icc 0 Real.pi) 0 *
        iteratedDerivWithin m g (Icc 0 Real.pi) 0 = 0 ∧
      iteratedDerivWithin (k - 1 - m) f (Icc 0 Real.pi) Real.pi *
        iteratedDerivWithin m g (Icc 0 Real.pi) Real.pi = 0) :
    ∫ x in (0 : ℝ)..Real.pi, iteratedDerivWithin k f (Icc 0 Real.pi) x * g x =
      (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..Real.pi, f x * iteratedDerivWithin k g (Icc 0 Real.pi) x := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    have hf1 : ContDiffOn ℝ (1 : ℕ) (iteratedDerivWithin k f (Icc 0 Real.pi)) (Icc 0 Real.pi) :=
      contDiffOn_iteratedDerivWithin_of_add
        (hf.of_le (by exact_mod_cast (by omega : 1 + k ≤ k + 1)))
    have hg1 : ContDiffOn ℝ (1 : ℕ) g (Icc 0 Real.pi) :=
      hg.of_le (by exact_mod_cast Nat.le_add_left 1 k)
    have hibp := intervalIntegral_ibp_Icc_pi hf1 hg1
    rw [← iteratedDerivWithin_succ] at hibp
    have h0 := (hbc 0 (Nat.succ_pos k)).1
    have hpi := (hbc 0 (Nat.succ_pos k)).2
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, iteratedDerivWithin_zero] at h0 hpi
    rw [h0, hpi, sub_zero, zero_sub] at hibp
    have hg_succ : ContDiffOn ℝ k (derivWithin g (Icc 0 Real.pi)) (Icc 0 Real.pi) := by
      rw [← iteratedDerivWithin_one]
      exact contDiffOn_iteratedDerivWithin_of_add
        (hg.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1)))
    have hf_k : ContDiffOn ℝ k f (Icc 0 Real.pi) :=
      hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hih := ih hf_k hg_succ fun m hm ↦ by
      have hstep := hbc (m + 1) (Nat.succ_lt_succ hm)
      rw [show k + 1 - 1 - (m + 1) = k - 1 - m by omega, iteratedDerivWithin_succ'] at hstep
      exact hstep
    simp_rw [← iteratedDerivWithin_succ'] at hih
    rw [hibp, hih, pow_succ']
    ring

private lemma odd_deriv_coeff_mul_even_deriv_eq_zero {s : ℕ} {p : Fin s → ℝ → ℝ} {v : ℝ → ℝ}
    (hp : IsAdmissibleEvenOrderCoeff s p) (hv : SatisfiesHingedBC s v)
    (j : Fin s) {m r : ℕ} (hm : m < j.1) (hm_odd : Odd m)
    {x : ℝ} (hx : x = 0 ∨ x = Real.pi) :
    iteratedDerivWithin r (p j) (Icc 0 Real.pi) x *
      iteratedDerivWithin (2 * j.1 - 1 - m - r) v (Icc 0 Real.pi) x = 0 := by
  have hj := j.2
  rcases hm_odd with ⟨u, hu⟩
  rcases Nat.even_or_odd r with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [← two_mul] at hq
    have heven_ord : Even (2 * j.1 - 1 - m - r) := ⟨j.1 - 1 - u - q, by omega⟩
    rcases heven_ord with ⟨i, hi⟩
    rw [← two_mul] at hi
    have his : i < s := by omega
    have hvi := hv ⟨i, his⟩
    dsimp only at hvi
    rw [hi]
    rcases hx with rfl | rfl
    · rw [hvi.1, mul_zero]
    · rw [hvi.2, mul_zero]
  · rw [hq]
    have hpq := hp.2 j q
    rcases hx with rfl | rfl
    · rw [hpq.1, zero_mul]
    · rw [hpq.2, zero_mul]

private lemma term_deriv_boundary_vanish {s : ℕ} {p : Fin s → ℝ → ℝ} {v : ℝ → ℝ}
    (hp : IsAdmissibleEvenOrderCoeff s p) (hv_smooth : ContDiffOn ℝ (2 * s) v (Icc 0 Real.pi))
    (hv : SatisfiesHingedBC s v) (j : Fin s) {m : ℕ} (hm : m < j.1) (hm_odd : Odd m)
    {x : ℝ} (hx : x = 0 ∨ x = Real.pi) :
    iteratedDerivWithin (j.1 - 1 - m)
      (fun t ↦ p j t * iteratedDerivWithin j.1 v (Icc 0 Real.pi) t) (Icc 0 Real.pi) x = 0 := by
  have hj := j.2
  have hp_sm : ContDiffOn ℝ (j.1 - 1 - m : ℕ) (p j) (Icc 0 Real.pi) :=
    (hp.1 j).of_le le_top
  have hv_j : ContDiffOn ℝ (j.1 - 1 - m : ℕ) (iteratedDerivWithin j.1 v (Icc 0 Real.pi))
      (Icc 0 Real.pi) :=
    contDiffOn_iteratedDerivWithin_of_add
      (hv_smooth.of_le (by exact_mod_cast (by omega : (j.1 - 1 - m) + j.1 ≤ 2 * s)))
  have hx_mem : x ∈ Icc 0 Real.pi := by
    rcases hx with rfl | rfl
    · exact left_mem_Icc.mpr Real.pi_pos.le
    · exact right_mem_Icc.mpr Real.pi_pos.le
  change iteratedDerivWithin (j.1 - 1 - m)
    (p j * iteratedDerivWithin j.1 v (Icc 0 Real.pi)) (Icc 0 Real.pi) x = 0
  rw [iteratedDerivWithin_mul hx_mem uniqueDiffOn_Icc_pi (hp_sm x hx_mem) (hv_j x hx_mem)]
  apply Finset.sum_eq_zero
  intro r hr
  have hcomb : iteratedDerivWithin (j.1 - 1 - m - r)
      (iteratedDerivWithin j.1 v (Icc 0 Real.pi)) (Icc 0 Real.pi) x =
      iteratedDerivWithin (2 * j.1 - 1 - m - r) v (Icc 0 Real.pi) x := by
    rw [iteratedDerivWithin_iteratedDerivWithin]
    congr 1
    have hd_le : r ≤ j.1 - 1 - m := Finset.mem_range_succ_iff.mp hr
    set d : ℕ := j.1
    omega
  rw [hcomb, mul_assoc, odd_deriv_coeff_mul_even_deriv_eq_zero hp hv j hm hm_odd hx, mul_zero]

private lemma leading_term_ibp_symmetric {s : ℕ} {u v : ℝ → ℝ}
    (hu_sm : ContDiffOn ℝ (2 * s) u (Icc 0 Real.pi))
    (hv_sm : ContDiffOn ℝ (2 * s) v (Icc 0 Real.pi))
    (hu_bc : SatisfiesHingedBC s u) (hv_bc : SatisfiesHingedBC s v) :
    ∫ x in (0 : ℝ)..Real.pi,
      ((-1 : ℝ) ^ s * iteratedDerivWithin (2 * s) u (Icc 0 Real.pi) x) * v x =
      ∫ x in (0 : ℝ)..Real.pi,
        iteratedDerivWithin s u (Icc 0 Real.pi) x * iteratedDerivWithin s v (Icc 0 Real.pi) x := by
  have hu_s : ContDiffOn ℝ (s : ℕ) (iteratedDerivWithin s u (Icc 0 Real.pi)) (Icc 0 Real.pi) :=
    contDiffOn_iteratedDerivWithin_of_add
      (hu_sm.of_le (by exact_mod_cast (by omega : s + s ≤ 2 * s)))
  have hv_s : ContDiffOn ℝ (s : ℕ) v (Icc 0 Real.pi) :=
    hv_sm.of_le (by exact_mod_cast (by omega : s ≤ 2 * s))
  have hibp := iterated_ibp_zero_bc (k := s) hu_s hv_s fun m hm ↦ by
    constructor <;> {
      have hcomb : iteratedDerivWithin (s - 1 - m)
          (iteratedDerivWithin s u (Icc 0 Real.pi)) (Icc 0 Real.pi) =
          iteratedDerivWithin (2 * s - 1 - m) u (Icc 0 Real.pi) := by
        ext x
        rw [iteratedDerivWithin_iteratedDerivWithin]
        congr 1; omega
      rw [hcomb]
      rcases Nat.even_or_odd m with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [← two_mul] at hi
        have his : i < s := by omega
        have hvi := hv_bc ⟨i, his⟩
        dsimp only at hvi
        rw [hi]
        first
        | rw [hvi.1, mul_zero]
        | rw [hvi.2, mul_zero]
      · have hjs : s - 1 - i < s := by omega
        have huj := hu_bc ⟨s - 1 - i, hjs⟩
        dsimp only at huj
        rw [show 2 * s - 1 - m = 2 * (s - 1 - i) by omega]
        first
        | rw [huj.1, zero_mul]
        | rw [huj.2, zero_mul]
    }
  have h2s : iteratedDerivWithin s (iteratedDerivWithin s u (Icc 0 Real.pi)) (Icc 0 Real.pi) =
      iteratedDerivWithin (2 * s) u (Icc 0 Real.pi) := by
    ext x
    rw [iteratedDerivWithin_iteratedDerivWithin]
    congr 1; omega
  rw [h2s] at hibp
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hibp, ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul s), one_mul]

private lemma lower_term_ibp_symmetric {s : ℕ} {p : Fin s → ℝ → ℝ} {u v : ℝ → ℝ}
    (hp : IsAdmissibleEvenOrderCoeff s p)
    (hu_sm : ContDiffOn ℝ (2 * s) u (Icc 0 Real.pi))
    (hv_sm : ContDiffOn ℝ (2 * s) v (Icc 0 Real.pi))
    (hu_bc : SatisfiesHingedBC s u) (hv_bc : SatisfiesHingedBC s v) (j : Fin s) :
    ∫ x in (0 : ℝ)..Real.pi,
      iteratedDerivWithin j.1
        (fun t ↦ p j t * iteratedDerivWithin j.1 u (Icc 0 Real.pi) t) (Icc 0 Real.pi) x * v x =
      (-1 : ℝ) ^ j.1 * ∫ x in (0 : ℝ)..Real.pi,
        p j x * iteratedDerivWithin j.1 u (Icc 0 Real.pi) x *
          iteratedDerivWithin j.1 v (Icc 0 Real.pi) x := by
  have hj := j.2
  have hfj : ContDiffOn ℝ (j.1 : ℕ)
      (fun t ↦ p j t * iteratedDerivWithin j.1 u (Icc 0 Real.pi) t) (Icc 0 Real.pi) :=
    ((hp.1 j).of_le le_top).mul (contDiffOn_iteratedDerivWithin_of_add
      (hu_sm.of_le (by exact_mod_cast (by omega : j.1 + j.1 ≤ 2 * s))))
  have hvj : ContDiffOn ℝ (j.1 : ℕ) v (Icc 0 Real.pi) :=
    hv_sm.of_le (by exact_mod_cast (by omega : j.1 ≤ 2 * s))
  have hibp := iterated_ibp_zero_bc (k := j.1) hfj hvj fun m hm ↦ by
    rcases Nat.even_or_odd m with ⟨i, hi⟩ | hm_odd
    · rw [← two_mul] at hi
      have his : i < s := by omega
      have hvi := hv_bc ⟨i, his⟩
      dsimp only at hvi
      rw [hi]
      exact ⟨by rw [hvi.1, mul_zero], by rw [hvi.2, mul_zero]⟩
    · constructor
      · rw [term_deriv_boundary_vanish hp hu_sm hu_bc j hm hm_odd (Or.inl rfl), zero_mul]
      · rw [term_deriv_boundary_vanish hp hu_sm hu_bc j hm hm_odd (Or.inr rfl), zero_mul]
  simpa only [mul_assoc] using hibp

/-- **Symmetric bilinear form of `ODE.evenOrderSelfAdjointOp`**: for $u, v \in C^{2s}([0, \pi])$
satisfying the hinged boundary conditions and admissible coefficients $p_j$,
$$\int_0^\pi l(u)(x)\,v(x)\,\mathrm{d}x = \int_0^\pi u^{(s)}(x)\,v^{(s)}(x)\,\mathrm{d}x +
  \sum_{j=0}^{s-1} (-1)^j \int_0^\pi p_j(x)\,u^{(j)}(x)\,v^{(j)}(x)\,\mathrm{d}x.$$ -/
theorem integral_evenOrderSelfAdjointOp_mul_eq_bilinear {s : ℕ} {p : Fin s → ℝ → ℝ}
    {u v : ℝ → ℝ} (hp : IsAdmissibleEvenOrderCoeff s p)
    (hu_sm : ContDiffOn ℝ (2 * s) u (Icc 0 Real.pi))
    (hv_sm : ContDiffOn ℝ (2 * s) v (Icc 0 Real.pi))
    (hu_bc : SatisfiesHingedBC s u) (hv_bc : SatisfiesHingedBC s v) :
    ∫ x in (0 : ℝ)..Real.pi, evenOrderSelfAdjointOp s p u x * v x =
      (∫ x in (0 : ℝ)..Real.pi,
        iteratedDerivWithin s u (Icc 0 Real.pi) x * iteratedDerivWithin s v (Icc 0 Real.pi) x) +
      ∑ j : Fin s, (-1 : ℝ) ^ j.1 * ∫ x in (0 : ℝ)..Real.pi,
        p j x * iteratedDerivWithin j.1 u (Icc 0 Real.pi) x *
          iteratedDerivWithin j.1 v (Icc 0 Real.pi) x := by
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hv_cont : ContinuousOn v (Icc 0 Real.pi) := hv_sm.continuousOn
  have hlead_int : IntervalIntegrable
      (fun x ↦ ((-1 : ℝ) ^ s * iteratedDerivWithin (2 * s) u (Icc 0 Real.pi) x) * v x)
      volume 0 Real.pi :=
    ((continuousOn_const.mul (continuousOn_iteratedDerivWithin_Icc_pi hu_sm le_rfl)).mul
      hv_cont).intervalIntegrable_of_Icc hpi
  have hterm_int : ∀ j : Fin s, IntervalIntegrable
      (fun x ↦ iteratedDerivWithin j.1
        (fun t ↦ p j t * iteratedDerivWithin j.1 u (Icc 0 Real.pi) t) (Icc 0 Real.pi) x * v x)
      volume 0 Real.pi := fun j ↦ by
    have hj := j.2
    have hprod : ContDiffOn ℝ (j.1 : ℕ)
        (fun t ↦ p j t * iteratedDerivWithin j.1 u (Icc 0 Real.pi) t) (Icc 0 Real.pi) :=
      ((hp.1 j).of_le le_top).mul (contDiffOn_iteratedDerivWithin_of_add
        (hu_sm.of_le (by exact_mod_cast (by omega : j.1 + j.1 ≤ 2 * s))))
    exact ((continuousOn_iteratedDerivWithin_Icc_pi hprod le_rfl).mul
      hv_cont).intervalIntegrable_of_Icc hpi
  have hsum_int : IntervalIntegrable
      (fun x ↦ ∑ j : Fin s, iteratedDerivWithin j.1
        (fun t ↦ p j t * iteratedDerivWithin j.1 u (Icc 0 Real.pi) t) (Icc 0 Real.pi) x * v x)
      volume 0 Real.pi :=
    (IntervalIntegrable.sum Finset.univ fun j _ ↦ hterm_int j).congr
      (fun x _ ↦ Finset.sum_apply x Finset.univ _)
  have hrew : (fun x ↦ evenOrderSelfAdjointOp s p u x * v x) =
      (fun x ↦ ((-1 : ℝ) ^ s * iteratedDerivWithin (2 * s) u (Icc 0 Real.pi) x) * v x +
        ∑ j : Fin s, iteratedDerivWithin j.1
          (fun t ↦ p j t * iteratedDerivWithin j.1 u (Icc 0 Real.pi) t)
          (Icc 0 Real.pi) x * v x) := by
    ext x
    simp only [evenOrderSelfAdjointOp_def, add_mul, Finset.sum_mul]
  rw [hrew, intervalIntegral.integral_add hlead_int hsum_int,
    intervalIntegral.integral_finsetSum fun j _ ↦ hterm_int j,
    leading_term_ibp_symmetric hu_sm hv_sm hu_bc hv_bc]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ lower_term_ibp_symmetric hp hu_sm hv_sm hu_bc hv_bc j

/-- **Integration-by-parts self-adjointness of `ODE.evenOrderSelfAdjointOp`**:
$$\int_0^\pi l(u)(x)\,v(x)\,\mathrm{d}x = \int_0^\pi u(x)\,l(v)(x)\,\mathrm{d}x$$
for all $u, v \in C^{2s}([0, \pi])$ satisfying the hinged boundary conditions. -/
theorem integral_evenOrderSelfAdjointOp_mul_eq {s : ℕ} {p : Fin s → ℝ → ℝ}
    {u v : ℝ → ℝ} (hp : IsAdmissibleEvenOrderCoeff s p)
    (hu_sm : ContDiffOn ℝ (2 * s) u (Icc 0 Real.pi))
    (hv_sm : ContDiffOn ℝ (2 * s) v (Icc 0 Real.pi))
    (hu_bc : SatisfiesHingedBC s u) (hv_bc : SatisfiesHingedBC s v) :
    ∫ x in (0 : ℝ)..Real.pi, evenOrderSelfAdjointOp s p u x * v x =
      ∫ x in (0 : ℝ)..Real.pi, u x * evenOrderSelfAdjointOp s p v x := by
  rw [integral_evenOrderSelfAdjointOp_mul_eq_bilinear hp hu_sm hv_sm hu_bc hv_bc]
  have hsym := integral_evenOrderSelfAdjointOp_mul_eq_bilinear hp hv_sm hu_sm hv_bc hu_bc
  have hmul_comm : ∫ x in (0 : ℝ)..Real.pi, u x * evenOrderSelfAdjointOp s p v x =
      ∫ x in (0 : ℝ)..Real.pi, evenOrderSelfAdjointOp s p v x * u x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hmul_comm, hsym]
  congr 1
  · exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring

/-- **Quadratic form identity** for `ODE.evenOrderSelfAdjointOp`:
$$\int_0^\pi l(u)(x)\,u(x)\,\mathrm{d}x = \int_0^\pi \bigl(u^{(s)}(x)\bigr)^2\,\mathrm{d}x +
  \sum_{j=0}^{s-1} (-1)^j \int_0^\pi p_j(x)\,\bigl(u^{(j)}(x)\bigr)^2\,\mathrm{d}x.$$ -/
theorem integral_evenOrderSelfAdjointOp_mul_self_eq {s : ℕ} {p : Fin s → ℝ → ℝ}
    {u : ℝ → ℝ} (hp : IsAdmissibleEvenOrderCoeff s p)
    (hu_sm : ContDiffOn ℝ (2 * s) u (Icc 0 Real.pi))
    (hu_bc : SatisfiesHingedBC s u) :
    ∫ x in (0 : ℝ)..Real.pi, evenOrderSelfAdjointOp s p u x * u x =
      (∫ x in (0 : ℝ)..Real.pi, (iteratedDerivWithin s u (Icc 0 Real.pi) x) ^ 2) +
      ∑ j : Fin s, (-1 : ℝ) ^ j.1 * ∫ x in (0 : ℝ)..Real.pi,
        p j x * (iteratedDerivWithin j.1 u (Icc 0 Real.pi) x) ^ 2 := by
  rw [integral_evenOrderSelfAdjointOp_mul_eq_bilinear hp hu_sm hu_sm hu_bc hu_bc]
  congr 1
  · exact intervalIntegral.integral_congr fun x _ ↦ (sq _).symm
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring

private lemma eqOn_zero_Icc_pi_of_derivWithin_eq_zero {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (1 : ℕ) f (Icc 0 Real.pi))
    (hderiv : ∀ x ∈ Icc 0 Real.pi, derivWithin f (Icc 0 Real.pi) x = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 Real.pi) (hf₀ : f x₀ = 0) :
    EqOn f 0 (Icc 0 Real.pi) := fun x hx ↦ by
  have hd : ∀ y ∈ Ioo 0 Real.pi, HasDerivAt f 0 y := fun y hy ↦ by
    have h1 := (hf.differentiableOn (by norm_num) y (Ioo_subset_Icc_self hy)).hasDerivWithinAt
    rw [hderiv y (Ioo_subset_Icc_self hy)] at h1
    exact h1.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hcont : ContinuousOn f (Icc 0 Real.pi) := hf.continuousOn
  have heq : ∀ a b : ℝ, a ∈ Icc 0 Real.pi → b ∈ Icc 0 Real.pi → a < b → f b = f a := by
    intro a b ha hb hab
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hab
      (hcont.mono (Icc_subset_Icc ha.1 hb.2))
      (fun y hy ↦ hd y ⟨lt_of_le_of_lt ha.1 hy.1, lt_of_lt_of_le hy.2 hb.2⟩)
    rw [eq_comm, div_eq_zero_iff] at hslope
    rcases hslope with hsub | hne
    · exact sub_eq_zero.mp hsub
    · exact False.elim (hab.ne' (sub_eq_zero.mp hne))
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · dsimp only [Pi.zero_apply]
    linarith [heq x x₀ hx hx₀ hlt]
  · exact hf₀
  · dsimp only [Pi.zero_apply]
    linarith [heq x₀ x hx₀ hx hgt]

private lemma eqOn_zero_Icc_pi_of_forall_deriv_vanish {m : ℕ} {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ (m : ℕ) w (Icc 0 Real.pi))
    (hm : ∀ x ∈ Icc 0 Real.pi, iteratedDerivWithin m w (Icc 0 Real.pi) x = 0)
    (hzeros : ∀ j < m, ∃ x₀ ∈ Icc 0 Real.pi, iteratedDerivWithin j w (Icc 0 Real.pi) x₀ = 0) :
    EqOn w 0 (Icc 0 Real.pi) := by
  induction m generalizing w with
  | zero =>
    intro x hx
    simpa [iteratedDerivWithin_zero] using hm x hx
  | succ m ih =>
    have hdw_sm : ContDiffOn ℝ (m : ℕ) (derivWithin w (Icc 0 Real.pi)) (Icc 0 Real.pi) := by
      rw [← iteratedDerivWithin_one]
      exact contDiffOn_iteratedDerivWithin_of_add
        (hw.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 1)))
    have hdw_zero : EqOn (derivWithin w (Icc 0 Real.pi)) 0 (Icc 0 Real.pi) := by
      refine ih hdw_sm (fun x hx ↦ ?_) (fun j hj ↦ ?_)
      · rw [← iteratedDerivWithin_succ']
        exact hm x hx
      · obtain ⟨x₀, hx₀, hz⟩ := hzeros (j + 1) (Nat.succ_lt_succ hj)
        refine ⟨x₀, hx₀, ?_⟩
        rwa [← iteratedDerivWithin_succ']
    obtain ⟨x₀, hx₀, hw₀⟩ := hzeros 0 (Nat.succ_pos m)
    rw [iteratedDerivWithin_zero] at hw₀
    exact eqOn_zero_Icc_pi_of_derivWithin_eq_zero
      (hw.of_le (by exact_mod_cast Nat.le_add_left 1 m)) hdw_zero hx₀ hw₀

private lemma hinged_iteratedDerivWithin_eq_zero_of_s_zero {s : ℕ} {X : ℝ → ℝ}
    (hX_sm : ContDiffOn ℝ (s : ℕ) X (Icc 0 Real.pi)) (hX_bc : SatisfiesHingedBC s X)
    (hs_zero : ∀ x ∈ Icc 0 Real.pi, iteratedDerivWithin s X (Icc 0 Real.pi) x = 0) :
    EqOn X 0 (Icc 0 Real.pi) := by
  refine eqOn_zero_Icc_pi_of_forall_deriv_vanish hX_sm hs_zero fun j hj ↦ ?_
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hks : k < s := by omega
    have hXk := hX_bc ⟨k, hks⟩
    dsimp only at hXk
    rw [← two_mul]
    exact ⟨0, left_mem_Icc.mpr Real.pi_pos.le, hXk.1⟩
  · have hks : k < s := by omega
    have hXk := hX_bc ⟨k, hks⟩
    dsimp only at hXk
    have h2k_sm : ContDiffOn ℝ (1 : ℕ)
        (iteratedDerivWithin (2 * k) X (Icc 0 Real.pi)) (Icc 0 Real.pi) :=
      contDiffOn_iteratedDerivWithin_of_add
        (hX_sm.of_le (by exact_mod_cast (by omega : 1 + 2 * k ≤ s)))
    have hd : ∀ x ∈ Ioo 0 Real.pi,
        HasDerivAt (iteratedDerivWithin (2 * k) X (Icc 0 Real.pi))
          (iteratedDerivWithin (2 * k + 1) X (Icc 0 Real.pi) x) x := fun x hx ↦ by
      have h1 := (h2k_sm.differentiableOn (by norm_num) x
        (Ioo_subset_Icc_self hx)).hasDerivWithinAt
      rw [← iteratedDerivWithin_succ] at h1
      exact h1.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
      (iteratedDerivWithin (2 * k) X (Icc 0 Real.pi))
      (iteratedDerivWithin (2 * k + 1) X (Icc 0 Real.pi))
      Real.pi_pos
      (continuousOn_iteratedDerivWithin_Icc_pi hX_sm (by exact_mod_cast (by omega : 2 * k ≤ s)))
      hd
    rw [hXk.1, hXk.2, sub_self, zero_div] at hslope
    exact ⟨c, Ioo_subset_Icc_self hc, hslope⟩

/-- **Strict positivity of eigenvalues under alternating coefficient signs**: for $s \ge 1$, if
$(-1)^j p_j(x) \ge 0$ for all $j < s$ and $x \in [0, \pi]$ (in particular when $p_j = 0$ for
$j \ge 1$ and $p_0(x) \ge 0$), then every non-zero hinged eigenfunction has strictly positive
eigenvalue $\lambda > 0$. -/
theorem eigenvalue_pos_of_alternating_nonneg {s : ℕ} (hs : 1 ≤ s) {p : Fin s → ℝ → ℝ}
    {lam : ℝ} {X : ℝ → ℝ} (hp : IsAdmissibleEvenOrderCoeff s p)
    (hp_sign : ∀ (j : Fin s), ∀ x ∈ Icc 0 Real.pi, 0 ≤ (-1 : ℝ) ^ j.1 * p j x)
    (heig : IsEvenOrderEigenpair s p lam X)
    (hX_ne : ∃ x ∈ Icc 0 Real.pi, X x ≠ 0) :
    0 < lam := by
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  obtain ⟨hX_sm, hX_bc, hX_eq⟩ := heig
  have hX_cont : ContinuousOn X (Icc 0 Real.pi) := hX_sm.continuousOn
  have hquad := integral_evenOrderSelfAdjointOp_mul_self_eq hp hX_sm hX_bc
  have hlhs : ∫ x in (0 : ℝ)..Real.pi, evenOrderSelfAdjointOp s p X x * X x =
      lam * ∫ x in (0 : ℝ)..Real.pi, (X x) ^ 2 := by
    calc
      ∫ x in (0 : ℝ)..Real.pi, evenOrderSelfAdjointOp s p X x * X x
        = ∫ x in (0 : ℝ)..Real.pi, lam * (X x) ^ 2 := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [uIcc_of_le hpi] at hx
          rw [hX_eq x hx]
          ring
      _ = lam * ∫ x in (0 : ℝ)..Real.pi, (X x) ^ 2 := intervalIntegral.integral_const_mul _ _
  have hX_sq_pos : 0 < ∫ x in (0 : ℝ)..Real.pi, (X x) ^ 2 := by
    obtain ⟨x₀, hx₀, hne⟩ := hX_ne
    refine intervalIntegral.integral_pos Real.pi_pos (hX_cont.pow 2)
      (fun x _ ↦ sq_nonneg (X x)) ⟨x₀, hx₀, sq_pos_of_ne_zero hne⟩
  have hsum_nonneg : 0 ≤ ∑ j : Fin s, (-1 : ℝ) ^ j.1 * ∫ x in (0 : ℝ)..Real.pi,
      p j x * (iteratedDerivWithin j.1 X (Icc 0 Real.pi) x) ^ 2 := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_nonneg hpi fun x hx ↦ ?_
    have h1 := hp_sign j x hx
    have h2 : 0 ≤ (iteratedDerivWithin j.1 X (Icc 0 Real.pi) x) ^ 2 := sq_nonneg _
    calc
      0 ≤ ((-1 : ℝ) ^ j.1 * p j x) * (iteratedDerivWithin j.1 X (Icc 0 Real.pi) x) ^ 2 :=
        mul_nonneg h1 h2
      _ = (-1 : ℝ) ^ j.1 * (p j x * (iteratedDerivWithin j.1 X (Icc 0 Real.pi) x) ^ 2) := by ring
  have hlead_pos : 0 < ∫ x in (0 : ℝ)..Real.pi,
      (iteratedDerivWithin s X (Icc 0 Real.pi) x) ^ 2 := by
    have hs_cont : ContinuousOn (fun x ↦ (iteratedDerivWithin s X (Icc 0 Real.pi) x) ^ 2)
        (Icc 0 Real.pi) :=
      (continuousOn_iteratedDerivWithin_Icc_pi hX_sm
        (by exact_mod_cast (by omega : s ≤ 2 * s))).pow 2
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..Real.pi,
        (iteratedDerivWithin s X (Icc 0 Real.pi) x) ^ 2 :=
      intervalIntegral.integral_nonneg hpi fun x _ ↦ sq_nonneg _
    have hzero_int : ∫ x in (0 : ℝ)..Real.pi,
        (iteratedDerivWithin s X (Icc 0 Real.pi) x) ^ 2 = 0 := le_antisymm hle hnonneg
    have hs_zero : ∀ x ∈ Icc 0 Real.pi, iteratedDerivWithin s X (Icc 0 Real.pi) x = 0 := by
      intro x hx
      by_contra hne
      have hpos_pt : 0 < (iteratedDerivWithin s X (Icc 0 Real.pi) x) ^ 2 := sq_pos_of_ne_zero hne
      have hpos_int := intervalIntegral.integral_pos Real.pi_pos hs_cont
        (fun y _ ↦ sq_nonneg _) ⟨x, hx, hpos_pt⟩
      linarith
    have hX_zero := hinged_iteratedDerivWithin_eq_zero_of_s_zero
      (hX_sm.of_le (by exact_mod_cast (by omega : s ≤ 2 * s))) hX_bc hs_zero
    obtain ⟨x₀, hx₀, hne⟩ := hX_ne
    exact hne (hX_zero hx₀)
  have hprod_pos : 0 < lam * ∫ x in (0 : ℝ)..Real.pi, (X x) ^ 2 := by
    linarith [hlhs, hquad]
  exact (mul_pos_iff_of_pos_right hX_sq_pos).mp hprod_pos

end SymmetryAndPositivity

/-! ### 3. Base Case (under standard Lean axioms) ($s = 1, p_0 = 0$) and Sharpness Counterexample -/

section Witnesses

private noncomputable def trigSineMode (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin (((k + 1 : ℕ) : ℝ) * x)

private lemma deriv_trigSineMode (k : ℕ) (x : ℝ) :
    deriv (trigSineMode k) x =
      Real.sqrt (2 / Real.pi) * (((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * x)) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ((k + 1 : ℕ) : ℝ) * s) ((k + 1 : ℕ) : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul ((k + 1 : ℕ) : ℝ)
  have h2 := ((Real.hasDerivAt_sin (((k + 1 : ℕ) : ℝ) * x)).comp x h1).const_mul
    (Real.sqrt (2 / Real.pi))
  have h2d := h2.deriv
  dsimp only [Function.comp_apply] at h2d
  change deriv (fun y ↦ Real.sqrt (2 / Real.pi) * Real.sin (((k + 1 : ℕ) : ℝ) * y)) x = _
  rw [h2d]
  ring

private lemma iteratedDeriv_trigSineMode_four_step (k m : ℕ) (x : ℝ) :
    iteratedDeriv (m + 2) (trigSineMode k) x =
      -(((k + 1 : ℕ) : ℝ) ^ 2) * iteratedDeriv m (trigSineMode k) x := by
  induction m generalizing x with
  | zero =>
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero, funext (deriv_trigSineMode k)]
    have hd2 : HasDerivAt
        (fun t ↦ Real.sqrt (2 / Real.pi) * (((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * t)))
        (Real.sqrt (2 / Real.pi) * (((k + 1 : ℕ) : ℝ) *
          (-Real.sin (((k + 1 : ℕ) : ℝ) * x) * ((k + 1 : ℕ) : ℝ)))) x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ((k + 1 : ℕ) : ℝ) * s) ((k + 1 : ℕ) : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul ((k + 1 : ℕ) : ℝ)
      exact (((Real.hasDerivAt_cos (((k + 1 : ℕ) : ℝ) * x)).comp x h1).const_mul
        ((k + 1 : ℕ) : ℝ)).const_mul (Real.sqrt (2 / Real.pi))
    rw [hd2.deriv]
    dsimp only [trigSineMode]
    ring
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, iteratedDeriv_succ, funext ih,
      deriv_const_mul_field, ← iteratedDeriv_succ]

private lemma iteratedDeriv_trigSineMode_two_mul (k j : ℕ) (x : ℝ) :
    iteratedDeriv (2 * j) (trigSineMode k) x =
      (-1 : ℝ) ^ j * (((k + 1 : ℕ) : ℝ) ^ (2 * j)) * trigSineMode k x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, iteratedDeriv_trigSineMode_four_step, ih,
      pow_succ', pow_add]
    ring

private lemma abs_iteratedDeriv_trigSineMode_le (k m : ℕ) (x : ℝ) :
    |iteratedDeriv m (trigSineMode k) x| ≤ Real.sqrt (2 / Real.pi) * ((k + 1 : ℝ) ^ m) := by
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, iteratedDeriv_trigSineMode_two_mul, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
    dsimp only [trigSineMode]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : |Real.sin (((k + 1 : ℕ) : ℝ) * x)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : (((k + 1 : ℕ) : ℝ) ^ (2 * j)) = ((k + 1 : ℝ) ^ (2 * j)) := by push_cast; rfl
    rw [h2]
    calc
      ((k + 1 : ℝ) ^ (2 * j)) *
          (Real.sqrt (2 / Real.pi) * |Real.sin (((k + 1 : ℕ) : ℝ) * x)|)
        ≤ ((k + 1 : ℝ) ^ (2 * j)) * (Real.sqrt (2 / Real.pi) * 1) := by gcongr
      _ = Real.sqrt (2 / Real.pi) * ((k + 1 : ℝ) ^ (2 * j)) := by ring
  · rw [iteratedDeriv_succ, funext (iteratedDeriv_trigSineMode_two_mul k j),
      deriv_const_mul_field, deriv_trigSineMode, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_mul, abs_of_nonneg (by positivity)]
    have h1 : |Real.cos (((k + 1 : ℕ) : ℝ) * x)| ≤ 1 := Real.abs_cos_le_one _
    have h2 : (((k + 1 : ℕ) : ℝ) ^ (2 * j)) * ((k + 1 : ℕ) : ℝ) =
        ((k + 1 : ℝ) ^ (2 * j + 1)) := by
      push_cast
      rw [pow_succ]
    calc
      (((k + 1 : ℕ) : ℝ) ^ (2 * j)) *
          (Real.sqrt (2 / Real.pi) * (((k + 1 : ℕ) : ℝ) * |Real.cos (((k + 1 : ℕ) : ℝ) * x)|))
        ≤ (((k + 1 : ℕ) : ℝ) ^ (2 * j)) *
            (Real.sqrt (2 / Real.pi) * (((k + 1 : ℕ) : ℝ) * 1)) := by
          gcongr
      _ = Real.sqrt (2 / Real.pi) * ((k + 1 : ℝ) ^ (2 * j + 1)) := by
          rw [mul_one, ← h2]
          ring

private lemma contDiff_trigSineMode (k : ℕ) : ContDiff ℝ ⊤ (trigSineMode k) := by
  unfold trigSineMode
  fun_prop

private noncomputable def trigSineHilbertBasis :
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 Real.pi))) //
      ∀ k : ℕ, ⇑(B k) =ᵐ[volume.restrict (Ioo 0 Real.pi)] trigSineMode k} := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have : IsFiniteMeasure (volume.restrict (Ioo 0 Real.pi)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hm : ∀ k : ℕ, MemLp (trigSineMode k) 2 (volume.restrict (Ioo 0 Real.pi)) := fun k ↦
    MemLp.of_bound (contDiff_trigSineMode k).continuous.aestronglyMeasurable
      (Real.sqrt (2 / Real.pi)) (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]
        simpa using abs_iteratedDeriv_trigSineMode_le k 0 t)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot (v := fun k ↦ (hm k).toLp (trigSineMode k)) ?_ ?_,
    fun k ↦ by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; exact (hm k).coeFn_toLp⟩
  · rw [orthonormal_iff_ite]
    intro m n
    rw [L2.inner_def]
    have hcongr : ∫ t in Ioo 0 Real.pi,
        inner ℝ ((hm m).toLp (trigSineMode m) t) ((hm n).toLp (trigSineMode n) t) =
        (2 / Real.pi) * ∫ t in Ioo 0 Real.pi,
          Real.sin (((m + 1 : ℕ) : ℝ) * t) * Real.sin (((n + 1 : ℕ) : ℝ) * t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(hm m).coeFn_toLp, (hm n).coeFn_toLp] with t h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, h2]
      dsimp only [trigSineMode]
      linear_combination (Real.sin (((m + 1 : ℕ) : ℝ) * t) * Real.sin (((n + 1 : ℕ) : ℝ) * t)) *
        Real.mul_self_sqrt (div_nonneg zero_le_two hpi.le)
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le]
    simpa [Nat.cast_add, Nat.cast_one] using
      TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ m n
  · rw [Submodule.eq_bot_iff]
    intro f hf
    have : IsFiniteMeasure (volume.restrict (Ioc 0 Real.pi)) :=
      isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hf_oc : IntegrableOn f (Ioc 0 Real.pi) := by
      have hm_oc : MemLp f 2 (volume.restrict (Ioc 0 Real.pi)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
      exact hm_oc.integrable one_le_two
    have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hf_oc fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨m, rfl⟩)
      rw [L2.inner_def] at hin
      have hmul0 : Real.sqrt (2 / Real.pi) * ∫ t in Ioo 0 Real.pi,
          f t * Real.sin (((m + 1 : ℕ) : ℝ) * t) = 0 := by
        rw [← integral_const_mul]
        refine (integral_congr_ae ((hm m).coeFn_toLp.mono fun t ht ↦ ?_)).trans hin
        rw [RCLike.inner_apply, conj_trivial, ht]
        dsimp only [trigSineMode]
        ring
      have hint0 : ∫ t in Ioo 0 Real.pi, f t * Real.sin (((m + 1 : ℕ) : ℝ) * t) = 0 :=
        (mul_eq_zero.1 hmul0).resolve_left (Real.sqrt_pos.2 (div_pos two_pos hpi)).ne'
      rw [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo]
      convert hint0 using 2
      funext t
      simp only [sub_zero]
      congr 2
      field_simp [hpi.ne']
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
    exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- **Unconditional base case (under standard Lean axioms) ($s = 1, p_0 = 0$)**: for $l(v) = -v''$
  on $[0, \pi]$
with Dirichlet boundary conditions $v(0) = v(\pi) = 0$, the sine modes
$X_k(x) = \sqrt{2/\pi} \sin((k + 1)x)$ and eigenvalues $\lambda_k = (k + 1)^2$ ($k \in \mathbb{N}$)
satisfy the full spectral expansion, eigenvalue asymptotics, derivative bounds, and Green's
function square-summability unconditionally in Lean under standard Lean axioms. -/
theorem sturmLiouville_s1_zero_potential_base_case :
    let p : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    IsAdmissibleEvenOrderCoeff 1 p ∧
      ∃ (lam : ℕ → ℝ) (X : ℕ → ℝ → ℝ)
        (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 Real.pi)))),
        (∀ k : ℕ, 0 < lam k) ∧
        (∀ k : ℕ, ContDiffOn ℝ ⊤ (X k) (Icc 0 Real.pi)) ∧
        (∀ k : ℕ, IsEvenOrderEigenpair 1 p (lam k) (X k)) ∧
        (∀ k : ℕ, ⇑(B k) =ᵐ[volume.restrict (Ioo 0 Real.pi)] X k) ∧
        Tendsto (fun k : ℕ ↦ lam k / ((k + 1 : ℝ) ^ 2)) atTop (𝓝 1) ∧
        (∀ m ≤ 2, ∃ C > 0, ∀ (k : ℕ), ∀ x ∈ Icc 0 Real.pi,
          |iteratedDerivWithin m (X k) (Icc 0 Real.pi) x| ≤ C * ((k + 1 : ℝ) ^ m)) ∧
        ∃ C > 0, ∀ x ∈ Icc 0 Real.pi,
          Summable (fun k : ℕ ↦ (X k x) ^ 2 / (lam k) ^ 2) ∧
          (∑' k : ℕ, (X k x) ^ 2 / (lam k) ^ 2) ≤ C := by
  dsimp only
  refine ⟨⟨fun _ ↦ contDiffOn_const, fun _ _ ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · exact iteratedDerivWithin_const
  · exact iteratedDerivWithin_const
  obtain ⟨B, hB⟩ := trigSineHilbertBasis
  let lam : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ) ^ 2)
  refine ⟨lam, trigSineMode, B, fun k ↦ by positivity,
    fun k ↦ (contDiff_trigSineMode k).contDiffOn,
    fun k ↦ ⟨(contDiff_trigSineMode k).contDiffOn.of_le le_top, ?_, ?_⟩,
    hB, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    dsimp only [Fin.zero_eta, Fin.val_zero, mul_zero]
    rw [iteratedDerivWithin_zero]
    dsimp only [trigSineMode]
    refine ⟨by simp, ?_⟩
    have hsin : Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi) = 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (k + 1)
    rw [hsin, mul_zero]
  · intro x hx
    rw [evenOrderSelfAdjointOp_def, Fin.sum_univ_one]
    dsimp only [Fin.val_zero]
    rw [iteratedDerivWithin_zero, iteratedDerivWithin_zero]
    simp only [zero_mul, add_zero, pow_one]
    rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_pi
      ((contDiff_trigSineMode k).of_le le_top).contDiffAt hx]
    have hd2 := iteratedDeriv_trigSineMode_two_mul k 1 x
    simp only [mul_one, pow_one, Nat.cast_add, Nat.cast_one] at hd2
    rw [hd2]
    dsimp only [lam]
    ring
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
    have hk : ((k + 1 : ℝ) ^ 2) ≠ 0 := by positivity
    dsimp only [lam]
    field_simp [hk]
  · intro m _
    refine ⟨Real.sqrt (2 / Real.pi) + 1, by positivity, fun k x hx ↦ ?_⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_pi
      ((contDiff_trigSineMode k).of_le le_top).contDiffAt hx]
    have hbd := abs_iteratedDeriv_trigSineMode_le k m x
    have hpow : 0 ≤ ((k + 1 : ℝ) ^ m) := by positivity
    nlinarith
  · have hsum4 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 4)) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p := 4)).mpr (by decide))
    let C : ℝ := (2 / Real.pi) * (∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ 4)) + 1
    have hC_pos : 0 < C := by
      have htsum_nonneg : 0 ≤ ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ 4) :=
        tsum_nonneg fun k ↦ by positivity
      have hpi_nonneg : 0 ≤ 2 / Real.pi := div_nonneg zero_le_two Real.pi_pos.le
      have hmul_nonneg : 0 ≤ (2 / Real.pi) * ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ 4) :=
        mul_nonneg hpi_nonneg htsum_nonneg
      dsimp only [C]
      linarith
    refine ⟨C, hC_pos, fun x _ ↦ ?_⟩
    have hterm : ∀ k : ℕ, (trigSineMode k x) ^ 2 / (lam k) ^ 2 ≤
        (2 / Real.pi) * ((1 : ℝ) / ((k + 1 : ℝ) ^ 4)) := fun k ↦ by
      have hsin_sq : (trigSineMode k x) ^ 2 ≤ 2 / Real.pi := by
        dsimp only [trigSineMode]
        rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_two Real.pi_pos.le)]
        nlinarith [Real.sin_sq_le_one (((k + 1 : ℕ) : ℝ) * x),
          div_nonneg zero_le_two Real.pi_pos.le]
      have hlam_sq : (lam k) ^ 2 = ((k + 1 : ℝ) ^ 4) := by
        dsimp only [lam]; ring
      rw [hlam_sq, div_eq_mul_inv, mul_one_div]
      exact mul_le_mul_of_nonneg_right hsin_sq (by positivity)
    have hsumm : Summable (fun k : ℕ ↦ (trigSineMode k x) ^ 2 / (lam k) ^ 2) :=
      Summable.of_nonneg_of_le (fun k ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
        hterm (hsum4.mul_left _)
    refine ⟨hsumm, ?_⟩
    calc
      (∑' k : ℕ, (trigSineMode k x) ^ 2 / (lam k) ^ 2)
        ≤ ∑' k : ℕ, (2 / Real.pi) * ((1 : ℝ) / ((k + 1 : ℝ) ^ 4)) :=
          Summable.tsum_le_tsum hterm hsumm (hsum4.mul_left _)
      _ = (2 / Real.pi) * ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ 4) := tsum_mul_left
      _ ≤ C := by dsimp only [C]; linarith

/-- **Hypothesis-sharpness counterexample for eigenvalue positivity**: dropping the nonnegativity
hypothesis $p_0 \ge 0$ allows negative eigenvalues. Specifically, for $s = 1$ and $p_0(x) = -2$,
the fundamental mode $X_0(x) = \sqrt{2/\pi} \sin x$ is a classical hinged eigenfunction with
eigenvalue $\lambda_0 = -1 < 0$. -/
theorem not_eigenvalue_pos_of_negative_potential :
    let p : Fin 1 → ℝ → ℝ := fun _ _ ↦ -2
    IsAdmissibleEvenOrderCoeff 1 p ∧
      ∃ (lam : ℝ) (X : ℝ → ℝ),
        IsEvenOrderEigenpair 1 p lam X ∧
        (∃ x ∈ Icc 0 Real.pi, X x ≠ 0) ∧
        lam < 0 := by
  dsimp only
  refine ⟨⟨fun _ ↦ contDiffOn_const, fun _ _ ↦ ⟨?_, ?_⟩⟩, -1, trigSineMode 0, ?_, ?_, by norm_num⟩
  · exact iteratedDerivWithin_const
  · exact iteratedDerivWithin_const
  · refine ⟨(contDiff_trigSineMode 0).contDiffOn.of_le le_top, ?_, ?_⟩
    · intro j
      fin_cases j
      dsimp only [Fin.zero_eta, Fin.val_zero, mul_zero]
      rw [iteratedDerivWithin_zero]
      dsimp only [trigSineMode]
      simp [Real.sin_zero, Real.sin_pi]
    · intro x hx
      rw [evenOrderSelfAdjointOp_def, Fin.sum_univ_one]
      dsimp only [Fin.val_zero]
      rw [iteratedDerivWithin_zero, iteratedDerivWithin_zero]
      simp only [pow_one]
      rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_pi
        ((contDiff_trigSineMode 0).of_le le_top).contDiffAt hx]
      have hd2 := iteratedDeriv_trigSineMode_two_mul 0 1 x
      simp only [mul_one, pow_one, zero_add] at hd2
      rw [hd2]
      ring
  · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    dsimp only [trigSineMode]
    have hsin : Real.sin (((0 + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 1 := by
      rw [Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_add, one_mul, Real.sin_pi_div_two]
    rw [hsin, mul_one]
    exact ne_of_gt (Real.sqrt_pos.2 (div_pos two_pos Real.pi_pos))

end Witnesses

end ODE
