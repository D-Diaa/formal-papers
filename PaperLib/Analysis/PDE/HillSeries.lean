module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hill's Moving-Curve Series and Cauchy–Kowalevski Jet Recurrence

Develops C. D. Hill's (1967) parabolic non-characteristic Cauchy series along $x = \xi(t)$ and
proves its equivalence with the Cauchy–Kowalevski power series (`movingHeatJetSeries`). Under
`HasExpDerivBound ξ A Ω` ($|\xi^{(k)}(t)| \le A\Omega^k$), `stefanHillSeries` converges globally
on $\mathbb{R}^2$ (uniformly on compact sets), is $C^\infty$ in each variable, solves
$u_t = u_{xx}$, satisfies $u(\xi(t), t) = 0$ and $u_x(\xi(t), t) = -\xi'(t)$, induces the
uniformly convergent boundary flux $-u_x(0, t)$, and equals `movingHeatJetSeries`.

## Main declarations

* Jet recurrence: `IsMovingHeatJet`, `movingHeatJet`, `movingHeatJetTerm`, `movingHeatJetSeries`.
* Hill series & flux: `hillHeatBasis`, `hillHeatSeries`, `stefanHillSeries`, `hillBoundaryFlux`,
  `movingHeatJet_eq_sum_hill`.
* Bounds & PDE: `HasExpDerivBound`, `abs_iteratedDeriv_pow_le`, `abs_hillHeatBasis_le`,
  `abs_deriv_hillHeatBasis_succ_space_le`, `heat_eq_stefanHillSeries`,
  `contDiff_stefanHillSeries_time`, `contDiff_stefanHillSeries_space`, `contDiff_hillBoundaryFlux`,
  `tendstoUniformly_hillBoundaryFlux`, `movingHeatJetSeries_eq_stefanHillSeries`.
-/

@[expose] public section
noncomputable section
namespace TauCeti.PDE
open scoped ContDiff Nat

/-! ### 1. Cauchy–Kowalevski moving-heat jet recurrence -/

/-- Moving-heat jet recurrence along $x = \xi(t)$:
$a_0 = 0$, $a_1 = -\xi'$, and $a_{i+2}(t) = a_i'(t) - a_{i+1}(t) \xi'(t)$. -/
def IsMovingHeatJet (ξ : ℝ → ℝ) (a : ℕ → ℝ → ℝ) : Prop :=
  a 0 = 0 ∧ a 1 = -deriv ξ ∧ ∀ i, a (i + 2) = fun t ↦ deriv (a i) t - a (i + 1) t * deriv ξ t

theorem isMovingHeatJet_iff (ξ : ℝ → ℝ) (a : ℕ → ℝ → ℝ) : IsMovingHeatJet ξ a ↔
    a 0 = 0 ∧ a 1 = -deriv ξ ∧
      ∀ i, a (i + 2) = fun t ↦ deriv (a i) t - a (i + 1) t * deriv ξ t := Iff.rfl

/-- Canonical Cauchy–Kowalevski moving-heat jet sequence along $x = \xi(t)$. -/
def movingHeatJet (ξ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => 0
  | 1 => fun t ↦ -deriv ξ t
  | i + 2 => fun t ↦ deriv (movingHeatJet ξ i) t - movingHeatJet ξ (i + 1) t * deriv ξ t

@[simp] theorem movingHeatJet_zero (ξ : ℝ → ℝ) (t : ℝ) : movingHeatJet ξ 0 t = 0 := rfl

@[simp] theorem movingHeatJet_one (ξ : ℝ → ℝ) (t : ℝ) : movingHeatJet ξ 1 t = -deriv ξ t := rfl

theorem movingHeatJet_add_two (ξ : ℝ → ℝ) (i : ℕ) (t : ℝ) : movingHeatJet ξ (i + 2) t =
    deriv (movingHeatJet ξ i) t - movingHeatJet ξ (i + 1) t * deriv ξ t := rfl

theorem isMovingHeatJet_movingHeatJet (ξ : ℝ → ℝ) : IsMovingHeatJet ξ (movingHeatJet ξ) :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- Uniqueness of solutions to `IsMovingHeatJet`. -/
theorem IsMovingHeatJet.eq_movingHeatJet {ξ : ℝ → ℝ} {a : ℕ → ℝ → ℝ} (ha : IsMovingHeatJet ξ a) :
    a = movingHeatJet ξ := by
  rcases ha with ⟨h0, h1, hrec⟩; funext i
  induction i using Nat.strongRecOn with
  | ind n ih => match n with
    | 0 => exact h0 | 1 => exact h1
    | i + 2 => rw [hrec i, ih i (by omega), ih (i + 1) (by omega)]; rfl

/-- Closed form of the second moving-heat jet coefficient: $a_2(t) = (\xi'(t))^2$. -/
theorem movingHeatJet_two (ξ : ℝ → ℝ) (t : ℝ) : movingHeatJet ξ 2 t = (deriv ξ t) ^ 2 := by
  change deriv (fun _ ↦ (0 : ℝ)) t - (-deriv ξ t) * deriv ξ t = _; rw [deriv_const]; ring

/-- Closed form of the third moving-heat jet coefficient: $a_3(t) = -\xi''(t) - (\xi'(t))^3$. -/
theorem movingHeatJet_three (ξ : ℝ → ℝ) (t : ℝ) :
    movingHeatJet ξ 3 t = -iteratedDeriv 2 ξ t - (deriv ξ t) ^ 3 := by
  rw [movingHeatJet_add_two, movingHeatJet_two, show movingHeatJet ξ 1 = -deriv ξ from rfl,
    deriv.neg, show deriv (deriv ξ) t = iteratedDeriv 2 ξ t by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]; ring

/-- Closed form of the fourth jet coefficient: $a_4(t) = 3\xi'(t)\xi''(t) + (\xi'(t))^4$. -/
theorem movingHeatJet_four {ξ : ℝ → ℝ} {t : ℝ} (hξ : DifferentiableAt ℝ (deriv ξ) t) :
    movingHeatJet ξ 4 t = 3 * deriv ξ t * iteratedDeriv 2 ξ t + (deriv ξ t) ^ 4 := by
  rw [movingHeatJet_add_two,
    show movingHeatJet ξ 2 = fun τ ↦ (deriv ξ τ) ^ 2 from funext (movingHeatJet_two ξ),
    movingHeatJet_three, (hξ.hasDerivAt.fun_pow 2).deriv,
    show deriv (deriv ξ) t = iteratedDeriv 2 ξ t by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  norm_num; ring

/-- Smoothness inheritance: if $\xi \in C^\infty$, then every `movingHeatJet ξ i` is $C^\infty$. -/
theorem contDiff_movingHeatJet {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) (i : ℕ) :
    ContDiff ℝ ∞ (movingHeatJet ξ i) := by
  have hdξ : ContDiff ℝ ∞ (deriv ξ) := (contDiff_infty_iff_deriv.mp hξ).2
  induction i using Nat.strongRecOn with
  | ind n ih => match n with
    | 0 => exact contDiff_const | 1 => exact hdξ.neg
    | j + 2 =>
      exact (contDiff_infty_iff_deriv.mp (ih j (by omega))).2.sub ((ih (j + 1) (by omega)).mul hdξ)

@[simp] theorem movingHeatJet_const (c : ℝ) (i : ℕ) (t : ℝ) : movingHeatJet (fun _ ↦ c) i t = 0 :=
  congrFun (congrFun (show IsMovingHeatJet (fun _ ↦ c) (fun _ _ ↦ 0) from
    ⟨rfl, by funext τ; simp, fun _ ↦ by funext τ; simp⟩).eq_movingHeatJet.symm i) t

/-- Spatial shift invariance of `movingHeatJet`. -/
theorem movingHeatJet_const_add (c : ℝ) (ξ : ℝ → ℝ) :
    movingHeatJet (fun t ↦ c + ξ t) = movingHeatJet ξ := by
  have hd : deriv (fun t ↦ c + ξ t) = deriv ξ := funext fun _ ↦ deriv_const_add c
  exact (show IsMovingHeatJet (fun t ↦ c + ξ t) (movingHeatJet ξ) from
    ⟨rfl, by rw [hd]; rfl, fun _ ↦ by rw [hd]; rfl⟩).eq_movingHeatJet.symm

theorem movingHeatJet_add_const (ξ : ℝ → ℝ) (c : ℝ) :
    movingHeatJet (fun t ↦ ξ t + c) = movingHeatJet ξ := by
  simpa [add_comm] using movingHeatJet_const_add c ξ

/-- Time-shift equivariance of `movingHeatJet`. -/
theorem movingHeatJet_comp_add_const (ξ : ℝ → ℝ) (d : ℝ) (i : ℕ) (t : ℝ) :
    movingHeatJet (fun τ ↦ ξ (τ + d)) i t = movingHeatJet ξ i (t + d) := by
  have h : IsMovingHeatJet (fun τ ↦ ξ (τ + d)) (fun j τ ↦ movingHeatJet ξ j (τ + d)) :=
    ⟨rfl, funext fun τ ↦ by simp [deriv_comp_add_const], fun j ↦ funext fun τ ↦ by
      change movingHeatJet ξ (j + 2) (τ + d) = deriv (fun s ↦ movingHeatJet ξ j (s + d)) τ -
        movingHeatJet ξ (j + 1) (τ + d) * deriv (fun s ↦ ξ (s + d)) τ
      rw [deriv_comp_add_const, deriv_comp_add_const]; rfl⟩
  exact congrFun (congrFun h.eq_movingHeatJet.symm i) t

/-- The $i$-th term $\frac{a_i(t)}{i!}(x - \xi(t))^i$ of the Cauchy–Kowalevski power series. -/
def movingHeatJetTerm (ξ : ℝ → ℝ) (i : ℕ) (x t : ℝ) : ℝ :=
  movingHeatJet ξ i t / (i.factorial : ℝ) * (x - ξ t) ^ i

theorem movingHeatJetTerm_def (ξ : ℝ → ℝ) (i : ℕ) (x t : ℝ) :
    movingHeatJetTerm ξ i x t = movingHeatJet ξ i t / (i.factorial : ℝ) * (x - ξ t) ^ i := rfl

@[simp] theorem movingHeatJetTerm_zero (ξ : ℝ → ℝ) (x t : ℝ) :
    movingHeatJetTerm ξ 0 x t = 0 := by simp [movingHeatJetTerm]

theorem movingHeatJetTerm_one (ξ : ℝ → ℝ) (x t : ℝ) :
    movingHeatJetTerm ξ 1 x t = -deriv ξ t * (x - ξ t) := by simp [movingHeatJetTerm]

theorem movingHeatJetTerm_const_add (c : ℝ) (ξ : ℝ → ℝ) (i : ℕ) (x t : ℝ) :
    movingHeatJetTerm (fun τ ↦ c + ξ τ) i x t = movingHeatJetTerm ξ i (x - c) t := by
  rw [movingHeatJetTerm, movingHeatJetTerm, movingHeatJet_const_add]; ring

/-- Cauchy–Kowalevski power series $\sum_{i=0}^\infty \frac{a_i(t)}{i!}(x - \xi(t))^i$. -/
def movingHeatJetSeries (ξ : ℝ → ℝ) (x t : ℝ) : ℝ := ∑' i : ℕ, movingHeatJetTerm ξ i x t

theorem movingHeatJetSeries_def (ξ : ℝ → ℝ) (x t : ℝ) :
    movingHeatJetSeries ξ x t = ∑' i : ℕ, movingHeatJetTerm ξ i x t := rfl

theorem movingHeatJetSeries_const_add (c : ℝ) (ξ : ℝ → ℝ) (x t : ℝ) :
    movingHeatJetSeries (fun τ ↦ c + ξ τ) x t = movingHeatJetSeries ξ (x - c) t := by
  simp only [movingHeatJetSeries, movingHeatJetTerm_const_add]

/-! ### 2. Hill's iterated-derivative basis, polynomial expansion, and series -/

private def hillPoly (ξ : ℝ → ℝ) (m n : ℕ) (x t : ℝ) : ℝ :=
  (1 / (n.factorial : ℝ)) * iteratedDeriv m (fun τ ↦ (x - ξ τ) ^ n) t

private lemma nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by simp

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, f i = ∑ i ∈ Finset.range k, f (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp; omega, Finset.sum_insert (by simp), add_comm]

private lemma iteratedDeriv_pow_eq_zero_of_lt {f : ℝ → ℝ} {t : ℝ} {r m : ℕ}
    (hf : ContDiffAt ℝ r f t) (h0 : f t = 0) (hrm : r < m) :
    iteratedDeriv r (fun τ ↦ f τ ^ m) t = 0 := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    rw [show (fun τ ↦ f τ ^ (m + 1)) = f * (fun τ ↦ f τ ^ m) from
      funext fun τ ↦ pow_succ' (f τ) m, iteratedDeriv_mul hf (hf.pow m)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [h0]
    · rw [ih (hf.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.sub_le r j))))
        (by omega)]; ring

/-- Hill's $i$-th basis function $\frac{1}{(2i)!} \partial_t^i((x - \xi(t))^{2i})$. -/
def hillHeatBasis (ξ : ℝ → ℝ) (i : ℕ) (x t : ℝ) : ℝ :=
  (1 / ((2 * i).factorial : ℝ)) * iteratedDeriv i (fun τ ↦ (x - ξ τ) ^ (2 * i)) t

theorem hillHeatBasis_def (ξ : ℝ → ℝ) (i : ℕ) (x t : ℝ) : hillHeatBasis ξ i x t =
    (1 / ((2 * i).factorial : ℝ)) * iteratedDeriv i (fun τ ↦ (x - ξ τ) ^ (2 * i)) t := rfl

@[simp] theorem hillHeatBasis_zero (ξ : ℝ → ℝ) (x t : ℝ) : hillHeatBasis ξ 0 x t = 1 := by
  simp [hillHeatBasis]

/-- Unshifted Hill heat series $\sum_{i=0}^\infty \mathrm{hillHeatBasis}(\xi, i, x, t)$. -/
def hillHeatSeries (ξ : ℝ → ℝ) (x t : ℝ) : ℝ := ∑' i : ℕ, hillHeatBasis ξ i x t

theorem hillHeatSeries_def (ξ : ℝ → ℝ) (x t : ℝ) :
    hillHeatSeries ξ x t = ∑' i : ℕ, hillHeatBasis ξ i x t := rfl

/-- Stefan-shifted Hill heat series $\sum_{i=0}^\infty \mathrm{hillHeatBasis}(\xi, i + 1, x, t)$. -/
def stefanHillSeries (ξ : ℝ → ℝ) (x t : ℝ) : ℝ := ∑' i : ℕ, hillHeatBasis ξ (i + 1) x t

theorem stefanHillSeries_def (ξ : ℝ → ℝ) (x t : ℝ) :
    stefanHillSeries ξ x t = ∑' i : ℕ, hillHeatBasis ξ (i + 1) x t := rfl

/-- Induced boundary heat flux $-\sum_{i=0}^\infty \frac{1}{(2i+1)!}\partial_t^{i+1}((-\xi)^{2i+1})$
at $x = 0$. -/
def hillBoundaryFlux (ξ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -∑' i : ℕ, (1 / ((2 * i + 1).factorial : ℝ)) *
    iteratedDeriv (i + 1) (fun τ ↦ (-ξ τ) ^ (2 * i + 1)) t

theorem hillBoundaryFlux_def (ξ : ℝ → ℝ) (t : ℝ) : hillBoundaryFlux ξ t =
    -∑' i : ℕ, (1 / ((2 * i + 1).factorial : ℝ)) *
      iteratedDeriv (i + 1) (fun τ ↦ (-ξ τ) ^ (2 * i + 1)) t := rfl

/-- First Hill basis term: $\mathrm{hillHeatBasis}(\xi, 1, x, t) = -(x - \xi(t))\xi'(t)$. -/
theorem hillHeatBasis_one {ξ : ℝ → ℝ} {x t : ℝ} (hξ : DifferentiableAt ℝ ξ t) :
    hillHeatBasis ξ 1 x t = -(x - ξ t) * deriv ξ t := by
  rw [hillHeatBasis, iteratedDeriv_one]
  have hd := (((hasDerivAt_const t x).fun_sub hξ.hasDerivAt).fun_pow 2).deriv
  simp only [Nat.cast_ofNat, zero_sub] at hd
  rw [show 2 * 1 = 2 from rfl, hd]; norm_num [Nat.factorial]; ring

/-- Every higher Hill basis term ($i \ge 1$) vanishes along $x = \xi(t)$. -/
theorem hillHeatBasis_self_succ {ξ : ℝ → ℝ} {t : ℝ} (i : ℕ) (hξ : ContDiffAt ℝ (i + 1 : ℕ) ξ t) :
    hillHeatBasis ξ (i + 1) (ξ t) t = 0 := by
  rw [hillHeatBasis, iteratedDeriv_pow_eq_zero_of_lt (contDiffAt_const.sub hξ) (sub_self (ξ t))
    (by omega : i + 1 < 2 * (i + 1)), mul_zero]

@[simp] theorem stefanHillSeries_const (c x t : ℝ) : stefanHillSeries (fun _ ↦ c) x t = 0 := by
  simp [stefanHillSeries, hillHeatBasis, iteratedDeriv_const]

@[simp] theorem hillHeatSeries_const (c x t : ℝ) : hillHeatSeries (fun _ ↦ c) x t = 1 := by
  rw [hillHeatSeries, tsum_eq_single 0 (fun i hi ↦ by
    rcases Nat.exists_eq_succ_of_ne_zero hi with ⟨j, rfl⟩
    simp [hillHeatBasis, iteratedDeriv_const]), hillHeatBasis_zero]

@[simp] theorem hillBoundaryFlux_const (c t : ℝ) : hillBoundaryFlux (fun _ ↦ c) t = 0 := by
  simp [hillBoundaryFlux, iteratedDeriv_const]

/-- Spatial shift identities for `hillHeatBasis`, `hillHeatSeries`, and `stefanHillSeries`. -/
theorem hillHeatBasis_add_const (c : ℝ) (ξ : ℝ → ℝ) (i : ℕ) (x t : ℝ) :
    hillHeatBasis (fun τ ↦ c + ξ τ) i x t = hillHeatBasis ξ i (x - c) t := by
  simp only [hillHeatBasis]; congr 2; funext τ; ring

theorem hillHeatSeries_add_const (c : ℝ) (ξ : ℝ → ℝ) (x t : ℝ) :
    hillHeatSeries (fun τ ↦ c + ξ τ) x t = hillHeatSeries ξ (x - c) t := by
  simp only [hillHeatSeries, hillHeatBasis_add_const]

theorem stefanHillSeries_add_const (c : ℝ) (ξ : ℝ → ℝ) (x t : ℝ) :
    stefanHillSeries (fun τ ↦ c + ξ τ) x t = stefanHillSeries ξ (x - c) t := by
  simp only [stefanHillSeries, hillHeatBasis_add_const]

/-- Time-shift equivariance for Hill's basis, series, and boundary flux. -/
theorem hillHeatBasis_comp_add_const (ξ : ℝ → ℝ) (d : ℝ) (i : ℕ) (x t : ℝ) :
    hillHeatBasis (fun τ ↦ ξ (τ + d)) i x t = hillHeatBasis ξ i x (t + d) :=
  congrArg _ (congrFun (iteratedDeriv_comp_add_const (f := fun s ↦ (x - ξ s) ^ (2 * i)) i d) t)

theorem hillHeatSeries_comp_add_const (ξ : ℝ → ℝ) (d x t : ℝ) :
    hillHeatSeries (fun τ ↦ ξ (τ + d)) x t = hillHeatSeries ξ x (t + d) := by
  simp only [hillHeatSeries, hillHeatBasis_comp_add_const]

theorem stefanHillSeries_comp_add_const (ξ : ℝ → ℝ) (d x t : ℝ) :
    stefanHillSeries (fun τ ↦ ξ (τ + d)) x t = stefanHillSeries ξ x (t + d) := by
  simp only [stefanHillSeries, hillHeatBasis_comp_add_const]

theorem hillBoundaryFlux_comp_add_const (ξ : ℝ → ℝ) (d t : ℝ) :
    hillBoundaryFlux (fun τ ↦ ξ (τ + d)) t = hillBoundaryFlux ξ (t + d) :=
  congrArg Neg.neg <| tsum_congr fun i ↦ congrArg _ <|
    congrFun (iteratedDeriv_comp_add_const (f := fun s ↦ (-ξ s) ^ (2 * i + 1)) (i + 1) d) t

/-- Splitting off the $i = 0$ term relates `hillHeatSeries` and `stefanHillSeries`. -/
theorem hillHeatSeries_eq_one_add_stefanHillSeries {ξ : ℝ → ℝ} {x t : ℝ}
    (hs : Summable fun i ↦ hillHeatBasis ξ i x t) :
    hillHeatSeries ξ x t = 1 + stefanHillSeries ξ x t := by
  rw [hillHeatSeries, hs.tsum_eq_zero_add, hillHeatBasis_zero, stefanHillSeries]

/-- Vanishing of `stefanHillSeries` along $x = \xi(t)$ for every $C^\infty$ trajectory $\xi$. -/
theorem stefanHillSeries_self {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) (t : ℝ) :
    stefanHillSeries ξ (ξ t) t = 0 :=
  (tsum_congr fun i ↦ hillHeatBasis_self_succ i (hξ.contDiffAt.of_le (nat_le_infty (i + 1)))).trans
    tsum_zero

/-- Rewriting `hillBoundaryFlux` with positive powers $(\xi(\tau))^{2i+1}$. -/
theorem hillBoundaryFlux_eq_tsum_pow (ξ : ℝ → ℝ) (t : ℝ) :
    hillBoundaryFlux ξ t = ∑' i : ℕ, (1 / ((2 * i + 1).factorial : ℝ)) *
      iteratedDeriv (i + 1) (fun τ ↦ (ξ τ) ^ (2 * i + 1)) t := by
  rw [hillBoundaryFlux, ← tsum_neg]; refine tsum_congr fun i ↦ ?_
  rw [show (fun τ ↦ (-ξ τ) ^ (2 * i + 1)) = fun τ ↦ (-1 : ℝ) * (ξ τ ^ (2 * i + 1)) from
    funext fun τ ↦ by rw [Odd.neg_pow ⟨i, rfl⟩]; ring, iteratedDeriv_const_mul_field]; ring

/-! #### Binomial expansion, differentiation of `hillPoly`, and algebraic jet identity -/

private lemma choose_inv_fac {n k : ℕ} (hkn : k ≤ n) : (1 / (n.factorial : ℝ)) * (n.choose k : ℝ) =
    (1 / (k.factorial : ℝ)) * (1 / ((n - k).factorial : ℝ)) := by
  have h : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  field_simp [Nat.factorial_ne_zero]; linarith

private def hillDiagCoeff (ξ : ℝ → ℝ) (i k : ℕ) (t : ℝ) : ℝ :=
  if k ≤ 2 * i then hillPoly ξ i (2 * i - k) (ξ t) t else 0

private lemma hillDiagCoeff_eq_zero_of_ge (ξ : ℝ → ℝ) {i k : ℕ} (hi : 1 ≤ i) (hk : 2 * i ≤ k)
    (t : ℝ) : hillDiagCoeff ξ i k t = 0 := by
  unfold hillDiagCoeff; split_ifs with h
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨j, rfl⟩
    simp [show 2 * (j + 1) - k = 0 by omega, hillPoly, iteratedDeriv_const]
  · rfl

section SmoothHelpers
variable {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ)
include hξ
private lemma hillPoly_eq_sum_sub (m n : ℕ) (x₀ x t : ℝ) : hillPoly ξ m n x t =
    ∑ k ∈ Finset.range (n + 1), ((x - x₀) ^ k / (k.factorial : ℝ)) * hillPoly ξ m (n - k) x₀ t := by
  have hfun : (fun τ ↦ (x - ξ τ) ^ n) = fun τ ↦ ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (x - x₀) ^ k) * (x₀ - ξ τ) ^ (n - k) := funext fun τ ↦ by
    rw [show x - ξ τ = (x - x₀) + (x₀ - ξ τ) by ring, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hillPoly, hfun, iteratedDeriv_fun_sum (fun k _ ↦
    (contDiff_const.mul ((contDiff_const.sub hξ).pow (n - k))).contDiffAt.of_le (nat_le_infty m)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDeriv_const_mul_field, hillPoly, ← mul_assoc, ← mul_assoc,
    choose_inv_fac (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring

private lemma sum_deriv_term_eq (m n : ℕ) (x t : ℝ) : ∑ k ∈ Finset.range (n + 2),
    ((k : ℝ) * x ^ (k - 1) / (k.factorial : ℝ)) * hillPoly ξ m (n + 1 - k) 0 t =
      hillPoly ξ m n x t := by
  rw [Finset.sum_range_succ', hillPoly_eq_sum_sub hξ m n 0 x t]
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, sub_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hk1]

private lemma hasDerivAt_hillPoly_space_succ (m n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y ↦ hillPoly ξ m (n + 1) y t) (hillPoly ξ m n x t) x := by
  rw [show (fun y ↦ hillPoly ξ m (n + 1) y t) = fun y ↦ ∑ k ∈ Finset.range (n + 2),
      (y ^ k / (k.factorial : ℝ)) * hillPoly ξ m (n + 1 - k) 0 t from
    funext fun y ↦ by simpa [sub_zero] using hillPoly_eq_sum_sub hξ m (n + 1) 0 y t,
    ← sum_deriv_term_eq hξ m n x t]
  exact HasDerivAt.fun_sum fun k _ ↦ by
    simpa [mul_assoc] using ((hasDerivAt_pow k x).div_const (k.factorial : ℝ)).mul_const _

private lemma hasDerivAt_hillPoly_time (m n : ℕ) (x t : ℝ) :
    HasDerivAt (fun τ ↦ hillPoly ξ m n x τ) (hillPoly ξ (m + 1) n x t) t := by
  have hdiff : DifferentiableAt ℝ (iteratedDeriv m (fun τ ↦ (x - ξ τ) ^ n)) t :=
    ((((contDiff_const.sub hξ).pow n).of_le (by exact_mod_cast le_top :
      ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ∞)).differentiable_iteratedDeriv' m).differentiableAt
  simpa [hillPoly, iteratedDeriv_succ] using hdiff.hasDerivAt.const_mul (1 / (n.factorial : ℝ))

private lemma hasDerivAt_hillPoly_diag (m n : ℕ) (t : ℝ) :
    HasDerivAt (fun τ ↦ hillPoly ξ m (n + 1) (ξ τ) τ)
      (hillPoly ξ m n (ξ t) t * deriv ξ t + hillPoly ξ (m + 1) (n + 1) (ξ t) t) t := by
  rw [show (fun τ ↦ hillPoly ξ m (n + 1) (ξ τ) τ) = fun τ ↦ ∑ k ∈ Finset.range (n + 2),
      (ξ τ ^ k / (k.factorial : ℝ)) * hillPoly ξ m (n + 1 - k) 0 τ from
    funext fun τ ↦ by simpa [sub_zero] using hillPoly_eq_sum_sub hξ m (n + 1) 0 (ξ τ) τ]
  have hξd := (hξ.differentiable (by simp)).differentiableAt.hasDerivAt (x := t)
  convert HasDerivAt.fun_sum (u := Finset.range (n + 2)) fun k _ ↦
    ((hξd.fun_pow k).div_const (k.factorial : ℝ)).mul
      (hasDerivAt_hillPoly_time hξ m (n + 1 - k) 0 t) using 1
  rw [Finset.sum_add_distrib, ← sum_deriv_term_eq hξ m n (ξ t) t, Finset.sum_mul]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
    (by simpa [sub_zero] using hillPoly_eq_sum_sub hξ (m + 1) (n + 1) 0 (ξ t) t)

private lemma hillDiagCoeff_eq_zero_of_lt {i k : ℕ} (hik : k < i) (t : ℝ) :
    hillDiagCoeff ξ i k t = 0 := by
  unfold hillDiagCoeff; split_ifs with h
  · rw [hillPoly, iteratedDeriv_pow_eq_zero_of_lt
      ((contDiff_const.sub hξ).contDiffAt.of_le (nat_le_infty i)) (sub_self (ξ t)) (by omega),
      mul_zero]
  · rfl

private lemma hasDerivAt_hillDiagCoeff {i : ℕ} (hi : 1 ≤ i) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun τ ↦ hillDiagCoeff ξ i k τ)
      (hillDiagCoeff ξ i (k + 1) t * deriv ξ t + hillDiagCoeff ξ (i + 1) (k + 2) t) t := by
  by_cases hk : k < 2 * i
  · obtain ⟨n, hn⟩ : ∃ n, 2 * i - k = n + 1 := ⟨2 * i - k - 1, by omega⟩
    rw [show (fun τ ↦ hillDiagCoeff ξ i k τ) = fun τ ↦ hillPoly ξ i (n + 1) (ξ τ) τ from
      funext fun τ ↦ by simp [hillDiagCoeff, hk.le, hn]]
    simp only [hillDiagCoeff, show k + 1 ≤ 2 * i by omega, show k + 2 ≤ 2 * (i + 1) by omega,
      ↓reduceIte, show 2 * i - (k + 1) = n by omega, show 2 * (i + 1) - (k + 2) = n + 1 by omega]
    exact hasDerivAt_hillPoly_diag hξ i n t
  · rw [show (fun τ ↦ hillDiagCoeff ξ i k τ) = fun _ ↦ 0 from
        funext (hillDiagCoeff_eq_zero_of_ge ξ hi (by omega)),
      hillDiagCoeff_eq_zero_of_ge ξ hi (by omega),
      hillDiagCoeff_eq_zero_of_ge ξ (by omega) (by omega)]
    simpa using hasDerivAt_const t (0 : ℝ)

/-- Algebraic finite-sum representation of `movingHeatJet` via Hill iterated derivatives. -/
theorem movingHeatJet_eq_sum_hill (k : ℕ) (t : ℝ) : movingHeatJet ξ k t =
    ∑ i ∈ Finset.Icc 1 k, if k ≤ 2 * i then (1 / ((2 * i - k).factorial : ℝ)) *
      iteratedDeriv i (fun τ ↦ (ξ t - ξ τ) ^ (2 * i - k)) t else 0 := by
  let a : ℕ → ℝ → ℝ := fun m τ ↦ ∑ i ∈ Finset.Icc 1 m, hillDiagCoeff ξ i m τ
  have ha_ext : ∀ m N, m ≤ N → ∀ τ, a m τ = ∑ i ∈ Finset.Icc 1 N, hillDiagCoeff ξ i m τ :=
    fun m N hN τ ↦ Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun i hi him ↦ by
      simp only [Finset.mem_Icc] at hi him; exact hillDiagCoeff_eq_zero_of_lt hξ (by omega) τ
  have his : IsMovingHeatJet ξ a := by
    refine ⟨funext fun _ ↦ by simp [a], funext fun τ ↦ ?_, fun m ↦ funext fun τ ↦ ?_⟩
    · have hd := ((hasDerivAt_const τ (ξ τ)).fun_sub
        (hξ.differentiable (by simp)).differentiableAt.hasDerivAt).deriv
      rw [show a 1 τ = hillPoly ξ 1 1 (ξ τ) τ by simp [a, hillDiagCoeff],
        hillPoly, iteratedDeriv_one]; simp [pow_one, hd]
    · have hd := HasDerivAt.fun_sum (u := Finset.Icc 1 (m + 2)) fun i hi ↦
        hasDerivAt_hillDiagCoeff hξ (Finset.mem_Icc.mp hi).1 m τ
      have hshift : a (m + 2) τ =
          ∑ i ∈ Finset.Icc 1 (m + 2), hillDiagCoeff ξ (i + 1) (m + 2) τ := by
        rw [ha_ext (m + 2) (m + 3) (by omega) τ, sum_Icc_one_eq_sum_range, Finset.sum_range_succ',
          show (0 + 1 : ℕ) = 1 from rfl, hillDiagCoeff_eq_zero_of_ge ξ le_rfl (by omega) τ,
          add_zero, sum_Icc_one_eq_sum_range (fun i ↦ hillDiagCoeff ξ (i + 1) (m + 2) τ)]
      rw [show a m = fun s ↦ ∑ i ∈ Finset.Icc 1 (m + 2), hillDiagCoeff ξ i m s from
          funext (ha_ext m (m + 2) (by omega)), hd.deriv, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← ha_ext (m + 1) (m + 2) (by omega) τ, ← hshift]; ring
  simpa [a, hillDiagCoeff, hillPoly] using (congrFun (congrFun his.eq_movingHeatJet k) t).symm

/-- Exact formula for the spatial derivative of `hillHeatBasis ξ (i + 1)`. -/
theorem deriv_hillHeatBasis_succ_space (i : ℕ) (x t : ℝ) :
    deriv (fun y ↦ hillHeatBasis ξ (i + 1) y t) x = (1 / ((2 * i + 1).factorial : ℝ)) *
      iteratedDeriv (i + 1) (fun τ ↦ (x - ξ τ) ^ (2 * i + 1)) t :=
  (hasDerivAt_hillPoly_space_succ hξ (i + 1) (2 * i + 1) x t).deriv
end SmoothHelpers

/-! ### 3. Exponential-type derivative bounds and factorial estimates -/

/-- A trajectory $\xi \in C^\infty(\mathbb{R})$ satisfies an exponential-type derivative bound
with parameters $(A, \Omega)$ if $A, \Omega \ge 0$ and $|\xi^{(k)}(t)| \le A \Omega^k$. -/
def HasExpDerivBound (ξ : ℝ → ℝ) (A Ω : ℝ) : Prop :=
  ContDiff ℝ ∞ ξ ∧ 0 ≤ A ∧ 0 ≤ Ω ∧ ∀ k t, |iteratedDeriv k ξ t| ≤ A * Ω ^ k

theorem hasExpDerivBound_iff (ξ : ℝ → ℝ) (A Ω : ℝ) : HasExpDerivBound ξ A Ω ↔
    ContDiff ℝ ∞ ξ ∧ 0 ≤ A ∧ 0 ≤ Ω ∧ ∀ k t, |iteratedDeriv k ξ t| ≤ A * Ω ^ k := Iff.rfl
namespace HasExpDerivBound
variable {ξ : ℝ → ℝ} {A Ω : ℝ} (h : HasExpDerivBound ξ A Ω)
include h
theorem contDiff : ContDiff ℝ ∞ ξ := h.1

theorem amp_nonneg : 0 ≤ A := h.2.1

theorem freq_nonneg : 0 ≤ Ω := h.2.2.1

theorem bound (k : ℕ) (t : ℝ) : |iteratedDeriv k ξ t| ≤ A * Ω ^ k := h.2.2.2 k t

/-- Adding a constant preserves `HasExpDerivBound` with amplitude $|c| + A$. -/
theorem const_add (c : ℝ) : HasExpDerivBound (fun t ↦ c + ξ t) (|c| + A) Ω := by
  refine ⟨contDiff_const.add h.contDiff, by linarith [abs_nonneg c, h.amp_nonneg],
    h.freq_nonneg, fun k t ↦ ?_⟩
  cases k with
  | zero =>
    have h0 : |ξ t| ≤ A := by simpa using h.bound 0 t
    simpa [pow_zero] using (abs_add_le c (ξ t)).trans (by linarith)
  | succ k =>
    rw [iteratedDeriv_const_add (Nat.succ_pos k) c]
    nlinarith [abs_nonneg c, h.bound (k + 1) t, pow_nonneg h.freq_nonneg (k + 1)]
end HasExpDerivBound
/-- Constant trajectories satisfy `HasExpDerivBound` with amplitude $|c|$ and any $\Omega \ge 0$. -/
theorem hasExpDerivBound_const (c : ℝ) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    HasExpDerivBound (fun _ ↦ c) |c| Ω :=
  ⟨contDiff_const, abs_nonneg c, hΩ, fun k _ ↦ by
    cases k with
    | zero => simp
    | succ k =>
      simp only [iteratedDeriv_const, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        abs_zero]; positivity⟩

/-- Iterated derivative bound for sinusoidal trajectories $t \mapsto a \sin(w t)$. -/
theorem abs_iteratedDeriv_mul_sin_le (a w : ℝ) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (fun τ ↦ a * Real.sin (w * τ)) t| ≤ |a| * |w| ^ k := by
  rw [iteratedDeriv_const_mul_field,
    congrFun (iteratedDeriv_comp_const_mul (Real.contDiff_sin.of_le (nat_le_infty k)) w) t,
    abs_mul, abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.abs_iteratedDeriv_sin_le_one k (w * t)) (by positivity)) (abs_nonneg a)).trans_eq
    (by ring)

/-- Sinusoidal trajectories $t \mapsto a \sin(w t)$ satisfy `HasExpDerivBound` with $(|a|, |w|)$. -/
theorem hasExpDerivBound_mul_sin (a w : ℝ) :
    HasExpDerivBound (fun τ ↦ a * Real.sin (w * τ)) |a| |w| :=
  ⟨contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)),
    abs_nonneg a, abs_nonneg w, fun k t ↦ abs_iteratedDeriv_mul_sin_le a w k t⟩

/-- `Real.sin` satisfies `HasExpDerivBound Real.sin 1 1`. -/
theorem hasExpDerivBound_sin : HasExpDerivBound Real.sin 1 1 := by
  simpa using hasExpDerivBound_mul_sin 1 1

/-- Leibniz power bound: $|f^{(k)}| \le M \Omega^k$ implies $|(f^m)^{(r)}| \le m^r M^m \Omega^r$. -/
theorem abs_iteratedDeriv_pow_le {f : ℝ → ℝ} {M Ω : ℝ} (hf : ContDiff ℝ ∞ f)
    (hM : 0 ≤ M) (hΩ : 0 ≤ Ω) (hb : ∀ k τ, |iteratedDeriv k f τ| ≤ M * Ω ^ k)
    (m r : ℕ) (t : ℝ) : |iteratedDeriv r (fun τ ↦ f τ ^ m) t| ≤ (m : ℝ) ^ r * M ^ m * Ω ^ r := by
  induction m generalizing r with
  | zero => cases r <;> simp [iteratedDeriv_const]
  | succ m ih =>
    rw [show (fun τ ↦ f τ ^ (m + 1)) = f * (fun τ ↦ f τ ^ m) from funext fun τ ↦ pow_succ' _ m,
      iteratedDeriv_mul (hf.contDiffAt.of_le (nat_le_infty r))
        ((hf.pow m).contDiffAt.of_le (nat_le_infty r))]
    have hstep : ∑ j ∈ Finset.range (r + 1), |(r.choose j : ℝ) * iteratedDeriv j f t *
          iteratedDeriv (r - j) (fun τ ↦ f τ ^ m) t| ≤ ∑ j ∈ Finset.range (r + 1),
          (r.choose j : ℝ) * (M * Ω ^ j) * ((m : ℝ) ^ (r - j) * M ^ m * Ω ^ (r - j)) :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 := hb j t; have h2 := ih (r - j); gcongr
    have hsum : ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (M * Ω ^ j) *
        ((m : ℝ) ^ (r - j) * M ^ m * Ω ^ (r - j)) = M ^ (m + 1) * Ω ^ r *
        ∑ j ∈ Finset.range (r + 1), (1 : ℝ) ^ j * (m : ℝ) ^ (r - j) * (r.choose j : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [one_pow, pow_succ, show Ω ^ r = Ω ^ j * Ω ^ (r - j) by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]; ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans (hstep.trans_eq ?_)
    rw [hsum, ← add_pow (1 : ℝ) (m : ℝ) r]; push_cast; ring

/-! #### Elementary factorial and shifted-series helpers -/
private lemma factorial_mul_prod_range (n k : ℕ) :
    n ! * ∏ j ∈ Finset.range k, (n + 1 + j) = (n + k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]; ring

private lemma double_factorial_le_pow_mul_sub_factorial {n d : ℕ} (hd : d ≤ 2 * n) :
    (2 * n)! ≤ (2 * n) ^ d * (2 * n - d)! := by
  have h1 := factorial_mul_prod_range (2 * n - d) d; rw [Nat.sub_add_cancel hd] at h1
  rw [← h1, mul_comm ((2 * n - d)!)]
  exact Nat.mul_le_mul_right _ <| (Finset.prod_le_prod (g := fun _ ↦ 2 * n) fun j hj ↦ by
    have := Finset.mem_range.mp hj; omega).trans_eq (by simp)

private lemma div_double_factorial_le (n : ℕ) :
    (2 * n : ℝ) ^ n / ((2 * n).factorial : ℝ) ≤ (2 : ℝ) ^ n / (n.factorial : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow, mul_assoc]
  have hnat : (n : ℝ) ^ n * (n.factorial : ℝ) ≤ ((2 * n).factorial : ℝ) := by
    exact_mod_cast (by
      rw [show 2 * n = n + n by omega, ← factorial_mul_prod_range n n, mul_comm (n !)]
      exact Nat.mul_le_mul_right _ <| (by simp : n ^ n = ∏ _j ∈ Finset.range n, n).trans_le
        (Finset.prod_le_prod fun _ _ ↦ by omega) : n ^ n * n ! ≤ (2 * n)!)
  gcongr

private lemma summable_hillSeriesBound (A Ω R : ℝ) (hΩ : 0 ≤ Ω) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (k d : ℕ) : Summable fun i : ℕ ↦ (2 * Ω) ^ k * (2 : ℝ) ^ d * (((i + 1 : ℕ) : ℝ) ^ (k + d) *
      (2 * Ω * (R + A + 1) ^ 2) ^ (i + 1) / ((i + 1).factorial : ℝ)) := by
  set C : ℝ := 2 * Ω * (R + A + 1) ^ 2; have hC : 0 ≤ C := by positivity
  have hsum : Summable fun n : ℕ ↦ (n : ℝ) ^ (k + d) * C ^ n / (n.factorial : ℝ) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have hnk : (n : ℝ) ^ (k + d) ≤ ((2 : ℝ) ^ (k + d)) ^ n :=
        (pow_le_pow_left₀ (Nat.cast_nonneg n) hn _).trans_eq
          (by rw [← pow_mul, ← pow_mul, mul_comm])
      rw [mul_pow ((2 : ℝ) ^ (k + d)) C n]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnk (pow_nonneg hC n)) (by positivity))
      (Real.summable_pow_div_factorial ((2 : ℝ) ^ (k + d) * C))
  exact (hsum.comp_injective Nat.succ_injective).mul_left _

private def hillSeriesTerm (ξ : ℝ → ℝ) (k d i : ℕ) (x t : ℝ) : ℝ :=
  if d ≤ 2 * (i + 1) then hillPoly ξ (i + 1 + k) (2 * (i + 1) - d) x t else 0

private def hillSeriesSum (ξ : ℝ → ℝ) (k d : ℕ) (x t : ℝ) : ℝ :=
  ∑' i : ℕ, hillSeriesTerm ξ k d i x t

private lemma hillSeriesSum_zero_zero (ξ : ℝ → ℝ) (x t : ℝ) :
    hillSeriesSum ξ 0 0 x t = stefanHillSeries ξ x t := by
  simp [hillSeriesSum, hillSeriesTerm, hillPoly, stefanHillSeries, hillHeatBasis]

private lemma hillSeriesTerm_one (ξ : ℝ → ℝ) (i : ℕ) (x t : ℝ) : hillSeriesTerm ξ 0 1 i x t =
    (1 / ((2 * i + 1).factorial : ℝ)) *
      iteratedDeriv (i + 1) (fun τ ↦ (x - ξ τ) ^ (2 * i + 1)) t := by
  simp [hillSeriesTerm, hillPoly, show 1 ≤ 2 * (i + 1) by omega,
    show 2 * (i + 1) - 1 = 2 * i + 1 by omega]

private lemma hillSeriesTerm_two (ξ : ℝ → ℝ) (i : ℕ) (x t : ℝ) : hillSeriesTerm ξ 0 2 i x t =
    (1 / ((2 * i).factorial : ℝ)) * iteratedDeriv (i + 1) (fun τ ↦ (x - ξ τ) ^ (2 * i)) t := by
  simp [hillSeriesTerm, hillPoly, show 2 ≤ 2 * (i + 1) by omega,
    show 2 * (i + 1) - 2 = 2 * i by omega]

private lemma contDiff_infty_of_hasDerivAt_seq (F : ℕ → ℝ → ℝ)
    (hF : ∀ k x, HasDerivAt (F k) (F (k + 1) x) x) (k : ℕ) : ContDiff ℝ ∞ (F k) := by
  rw [contDiff_infty]; intro n
  induction n generalizing k with
  | zero => exact contDiff_zero.mpr (Differentiable.continuous fun x ↦ (hF k x).differentiableAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hF k x).differentiableAt, fun h ↦ by simp at h, by
      rw [show deriv (F k) = F (k + 1) from funext fun x ↦ (hF k x).deriv]; exact ih (k + 1)⟩

/-! ### 4. Analytic theorems under `HasExpDerivBound` -/

section ExpBound
variable {ξ : ℝ → ℝ} {A Ω : ℝ} (hξ : HasExpDerivBound ξ A Ω)
include hξ

/-- Leibniz power bound specialized to $f(\tau) = x - \xi(\tau)$ under `HasExpDerivBound`. -/
theorem abs_iteratedDeriv_sub_pow_le (m r : ℕ) (x t : ℝ) :
    |iteratedDeriv r (fun τ ↦ (x - ξ τ) ^ m) t| ≤ (m : ℝ) ^ r * (|x| + A) ^ m * Ω ^ r := by
  refine abs_iteratedDeriv_pow_le (contDiff_const.sub hξ.contDiff)
    (by linarith [abs_nonneg x, hξ.amp_nonneg]) hξ.freq_nonneg (fun k τ ↦ ?_) m r t
  cases k with
  | zero =>
    have h0 : |ξ τ| ≤ A := by simpa using hξ.bound 0 τ
    simpa [pow_zero] using (abs_sub x (ξ τ)).trans (by linarith)
  | succ k =>
    rw [show (fun s ↦ x - ξ s) = fun s ↦ x + ((-1 : ℝ) * ξ s) from funext fun s ↦ by ring,
      iteratedDeriv_const_add (Nat.succ_pos k) x, iteratedDeriv_const_mul_field, abs_mul]
    simp only [abs_neg, abs_one, one_mul]
    nlinarith [abs_nonneg x, hξ.bound (k + 1) τ, pow_nonneg hξ.freq_nonneg (k + 1)]

/-- Sharp factorial bound on `hillHeatBasis` under `HasExpDerivBound`. -/
theorem abs_hillHeatBasis_le_factorial (i : ℕ) (x t : ℝ) : |hillHeatBasis ξ i x t| ≤
    (2 * i : ℝ) ^ i * (|x| + A) ^ (2 * i) * Ω ^ i / ((2 * i).factorial : ℝ) := by
  rw [hillHeatBasis, one_div, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), inv_mul_eq_div]
  have hb := abs_iteratedDeriv_sub_pow_le hξ (2 * i) i x t; push_cast at hb; gcongr

/-- Exponential-type termwise bound on `hillHeatBasis` under `HasExpDerivBound`. -/
theorem abs_hillHeatBasis_le (i : ℕ) (x t : ℝ) :
    |hillHeatBasis ξ i x t| ≤ (2 * Ω * (|x| + A) ^ 2) ^ i / (i.factorial : ℝ) := by
  have hM : 0 ≤ |x| + A := by linarith [abs_nonneg x, hξ.amp_nonneg]
  have hΩ : 0 ≤ Ω := hξ.freq_nonneg
  exact (by simpa [mul_div_assoc, mul_assoc, mul_comm, mul_left_comm] using
      abs_hillHeatBasis_le_factorial hξ i x t : |hillHeatBasis ξ i x t| ≤
      ((2 * i : ℝ) ^ i / ((2 * i).factorial : ℝ)) * ((|x| + A) ^ (2 * i) * Ω ^ i)).trans <|
    (mul_le_mul_of_nonneg_right (div_double_factorial_le i) (by positivity)).trans_eq
      (by rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 i]; ring)

/-- Sharp factorial bound on the spatial derivative of `hillHeatBasis ξ (i + 1)`. -/
theorem abs_deriv_hillHeatBasis_succ_space_le (i : ℕ) (x t : ℝ) :
    |deriv (fun y ↦ hillHeatBasis ξ (i + 1) y t) x| ≤ (2 * i + 1 : ℝ) ^ (i + 1) *
      (|x| + A) ^ (2 * i + 1) * Ω ^ (i + 1) / ((2 * i + 1).factorial : ℝ) := by
  rw [deriv_hillHeatBasis_succ_space hξ.contDiff, one_div, abs_mul, abs_inv,
    abs_of_nonneg (Nat.cast_nonneg _), inv_mul_eq_div]
  have hb := abs_iteratedDeriv_sub_pow_le hξ (2 * i + 1) (i + 1) x t; push_cast at hb; gcongr

/-- Exponential-type bound on the spatial derivative of `hillHeatBasis ξ (i + 1)`. -/
theorem abs_deriv_hillHeatBasis_succ_space_le_exp (i : ℕ) (x t : ℝ) :
    |deriv (fun y ↦ hillHeatBasis ξ (i + 1) y t) x| ≤ 2 * (i + 1 : ℝ) * (2 * Ω) ^ (i + 1) *
      (|x| + A) ^ (2 * i + 1) / ((i + 1).factorial : ℝ) := by
  have hM : 0 ≤ |x| + A := by linarith [abs_nonneg x, hξ.amp_nonneg]
  have hΩ : 0 ≤ Ω := hξ.freq_nonneg
  have hfac : ((2 * (i + 1)).factorial : ℝ) = (2 * (i + 1) : ℝ) * ((2 * i + 1).factorial : ℝ) := by
    exact_mod_cast (by simpa [show 2 * (i + 1) = (2 * i + 1) + 1 by omega] using
      Nat.factorial_succ (2 * i + 1))
  have h1 : (2 * i + 1 : ℝ) ≤ 2 * (i + 1 : ℝ) := by linarith
  have hdiv : (2 * i + 1 : ℝ) ^ (i + 1) / ((2 * i + 1).factorial : ℝ) ≤
      2 * (i + 1 : ℝ) * (2 : ℝ) ^ (i + 1) / ((i + 1).factorial : ℝ) := by
    rw [show (2 * i + 1 : ℝ) ^ (i + 1) / ((2 * i + 1).factorial : ℝ) =
      (2 * (i + 1 : ℝ)) * ((2 * i + 1 : ℝ) ^ (i + 1) / ((2 * (i + 1)).factorial : ℝ)) by
        rw [hfac]; field_simp]
    exact (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 _) (by positivity)).trans
        (by simpa [Nat.cast_add, Nat.cast_one] using div_double_factorial_le (i + 1)))
      (by positivity)).trans_eq (by ring)
  exact (by simpa [mul_div_assoc, mul_assoc, mul_comm, mul_left_comm] using
    abs_deriv_hillHeatBasis_succ_space_le hξ i x t : |deriv (fun y ↦ hillHeatBasis ξ (i + 1) y t) x|
      ≤ ((2 * i + 1 : ℝ) ^ (i + 1) / ((2 * i + 1).factorial : ℝ)) *
        ((|x| + A) ^ (2 * i + 1) * Ω ^ (i + 1))).trans <|
    (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq (by rw [mul_pow]; ring)

/-- Global summability of Hill's basis series for all $x, t \in \mathbb{R}$. -/
theorem summable_hillHeatBasis (x t : ℝ) : Summable fun i ↦ hillHeatBasis ξ i x t :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (2 * Ω * (|x| + A) ^ 2)) fun i ↦ by
    simpa [Real.norm_eq_abs] using abs_hillHeatBasis_le hξ i x t

theorem summable_hillHeatBasis_succ (x t : ℝ) : Summable fun i ↦ hillHeatBasis ξ (i + 1) x t :=
  (summable_hillHeatBasis hξ x t).comp_injective Nat.succ_injective

theorem hasSum_hillHeatSeries (x t : ℝ) :
    HasSum (fun i ↦ hillHeatBasis ξ i x t) (hillHeatSeries ξ x t) :=
  (summable_hillHeatBasis hξ x t).hasSum

theorem hasSum_stefanHillSeries (x t : ℝ) :
    HasSum (fun i ↦ hillHeatBasis ξ (i + 1) x t) (stefanHillSeries ξ x t) :=
  (summable_hillHeatBasis_succ hξ x t).hasSum

/-- Uniform convergence of `stefanHillSeries` on sets with bounded spatial coordinate. -/
theorem tendstoUniformlyOn_stefanHillSeries_of_bdd (R : ℝ) {S : Set (ℝ × ℝ)}
    (hR : ∀ p ∈ S, |p.1| ≤ R) :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ ∑ i ∈ Finset.range n, hillHeatBasis ξ (i + 1) p.1 p.2)
      (fun p : ℝ × ℝ ↦ stefanHillSeries ξ p.1 p.2) Filter.atTop S := by
  let B : ℝ := max R 0
  have hu : Summable fun i : ℕ ↦ (2 * Ω * (B + A) ^ 2) ^ (i + 1) / ((i + 1).factorial : ℝ) :=
    (Real.summable_pow_div_factorial (2 * Ω * (B + A) ^ 2)).comp_injective Nat.succ_injective
  refine tendstoUniformlyOn_tsum_nat hu fun i p hp ↦ ?_
  have hpB : |p.1| ≤ B := (hR p hp).trans (le_max_left R 0)
  have hM0 : 0 ≤ |p.1| + A := by linarith [abs_nonneg p.1, hξ.amp_nonneg]
  have hΩ : 0 ≤ Ω := hξ.freq_nonneg
  rw [Real.norm_eq_abs]; exact (abs_hillHeatBasis_le hξ (i + 1) p.1 p.2).trans (by gcongr)

/-- Uniform convergence of `stefanHillSeries` on every compact subset $K \subseteq \mathbb{R}^2$. -/
theorem tendstoUniformlyOn_stefanHillSeries_of_isCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ ∑ i ∈ Finset.range n, hillHeatBasis ξ (i + 1) p.1 p.2)
      (fun p : ℝ × ℝ ↦ stefanHillSeries ξ p.1 p.2) Filter.atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  exact tendstoUniformlyOn_stefanHillSeries_of_bdd hξ R fun p hp ↦
    (show |p.1| ≤ ‖p‖ by simpa [Real.norm_eq_abs] using norm_fst_le p).trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hp)

private lemma abs_hillSeriesTerm_le {R : ℝ} (k d i : ℕ) {x : ℝ} (hx : |x| ≤ R) (t : ℝ) :
    |hillSeriesTerm ξ k d i x t| ≤ (2 * Ω) ^ k * (2 : ℝ) ^ d * (((i + 1 : ℕ) : ℝ) ^ (k + d) *
      (2 * Ω * (R + A + 1) ^ 2) ^ (i + 1) / ((i + 1).factorial : ℝ)) := by
  have hΩ : 0 ≤ Ω := hξ.freq_nonneg
  have hM0 : 0 ≤ |x| + A := by linarith [abs_nonneg x, hξ.amp_nonneg]
  unfold hillSeriesTerm; split_ifs with hd
  · set n : ℕ := i + 1; set m : ℕ := 2 * n - d
    have hmn : m ≤ 2 * n := Nat.sub_le (2 * n) d
    have hpowM : (|x| + A) ^ m ≤ (R + A + 1) ^ (2 * n) :=
      (pow_le_pow_left₀ hM0 (by linarith) m).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg x, hξ.amp_nonneg]) hmn)
    rw [hillPoly, one_div, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), inv_mul_eq_div]
    have hb := abs_iteratedDeriv_sub_pow_le hξ m (n + k) x t
    have hinv : (1 : ℝ) / (m.factorial : ℝ) ≤ (2 * n : ℝ) ^ d / ((2 * n).factorial : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast double_factorial_le_pow_mul_sub_factorial hd
    have hm_le : (m : ℝ) ^ (n + k) ≤ (2 * n : ℝ) ^ (n + k) :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hmn) (n + k)
    have hcore : (m : ℝ) ^ (n + k) / (m.factorial : ℝ) ≤
        (2 : ℝ) ^ (k + d) * ((n : ℝ) ^ (k + d) * (2 : ℝ) ^ n / (n.factorial : ℝ)) := calc
      _ = (m : ℝ) ^ (n + k) * (1 / (m.factorial : ℝ)) := by ring
      _ ≤ (2 * n : ℝ) ^ (n + k) * ((2 * n : ℝ) ^ d / ((2 * n).factorial : ℝ)) := by gcongr
      _ = (2 * n : ℝ) ^ (k + d) * ((2 * n : ℝ) ^ n / ((2 * n).factorial : ℝ)) := by
          rw [← mul_div_assoc, ← pow_add, show n + k + d = (k + d) + n by omega, pow_add]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (div_double_factorial_le n) (by positivity)).trans_eq
          (by rw [mul_pow]; ring)
    have hstep1 : |iteratedDeriv (n + k) (fun τ ↦ (x - ξ τ) ^ m) t| / (m.factorial : ℝ) ≤
        ((m : ℝ) ^ (n + k) / (m.factorial : ℝ)) * ((|x| + A) ^ m * Ω ^ (n + k)) :=
      (div_le_div_of_nonneg_right hb (by positivity)).trans_eq (by ring)
    exact hstep1.trans <| (mul_le_mul hcore (mul_le_mul_of_nonneg_right hpowM (by positivity))
      (by positivity) (by positivity)).trans_eq (by
      rw [pow_add, pow_add Ω n k, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 2 n]; ring)
  · rw [abs_zero]; positivity

private lemma summable_hillSeriesTerm (k d : ℕ) (x t : ℝ) :
    Summable fun i ↦ hillSeriesTerm ξ k d i x t :=
  Summable.of_norm_bounded
    (summable_hillSeriesBound A Ω |x| hξ.freq_nonneg hξ.amp_nonneg (abs_nonneg x) k d)
    fun i ↦ by simpa [Real.norm_eq_abs] using abs_hillSeriesTerm_le hξ k d i le_rfl t

private lemma hasDerivAt_hillSeriesSum_space (k d : ℕ) (x t : ℝ) :
    HasDerivAt (fun y ↦ hillSeriesSum ξ k d y t) (hillSeriesSum ξ k (d + 1) x t) x := by
  set R : ℝ := |x| + 1
  have hterm : ∀ i y, HasDerivAt (fun z ↦ hillSeriesTerm ξ k d i z t)
      (hillSeriesTerm ξ k (d + 1) i y t) y := fun i y ↦ by
    unfold hillSeriesTerm; by_cases h1 : d + 1 ≤ 2 * (i + 1)
    · simp only [show d ≤ 2 * (i + 1) by omega, h1, ↓reduceIte,
        show 2 * (i + 1) - d = (2 * (i + 1) - (d + 1)) + 1 by omega]
      exact hasDerivAt_hillPoly_space_succ hξ.contDiff (i + 1 + k) _ y t
    · by_cases h0 : d ≤ 2 * (i + 1)
      · simp only [h0, h1, ↓reduceIte, show 2 * (i + 1) - d = 0 by omega, hillPoly, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, one_mul]; exact hasDerivAt_const y _
      · simp only [h0, h1, ↓reduceIte]; exact hasDerivAt_const y (0 : ℝ)
  exact hasDerivAt_tsum_of_isPreconnected
    (summable_hillSeriesBound A Ω R hξ.freq_nonneg hξ.amp_nonneg (by positivity) k (d + 1))
    isOpen_Ioo (isPreconnected_Ioo : IsPreconnected (Set.Ioo (-R) R)) (fun i y _ ↦ hterm i y)
    (fun i y hy ↦ by
      rw [Real.norm_eq_abs]
      exact abs_hillSeriesTerm_le hξ k (d + 1) i (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) t)
    ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩
    (summable_hillSeriesTerm hξ k d 0 t) ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

private lemma hasDerivAt_hillSeriesSum_time (k d : ℕ) (x t : ℝ) :
    HasDerivAt (fun τ ↦ hillSeriesSum ξ k d x τ) (hillSeriesSum ξ (k + 1) d x t) t :=
  hasDerivAt_tsum
    (summable_hillSeriesBound A Ω |x| hξ.freq_nonneg hξ.amp_nonneg (abs_nonneg x) (k + 1) d)
    (fun i τ ↦ by
      unfold hillSeriesTerm; split_ifs with h
      · simpa [Nat.add_assoc] using
          hasDerivAt_hillPoly_time hξ.contDiff (i + 1 + k) (2 * (i + 1) - d) x τ
      · exact hasDerivAt_const τ (0 : ℝ))
    (fun i τ ↦ by simpa [Real.norm_eq_abs] using abs_hillSeriesTerm_le hξ (k + 1) d i le_rfl τ)
    (summable_hillSeriesTerm hξ k d x 0) t

/-- Termwise spatial derivative of `stefanHillSeries`. -/
theorem hasDerivAt_stefanHillSeries_space (x t : ℝ) :
    HasDerivAt (fun y ↦ stefanHillSeries ξ y t) (∑' i : ℕ, (1 / ((2 * i + 1).factorial : ℝ)) *
      iteratedDeriv (i + 1) (fun τ ↦ (x - ξ τ) ^ (2 * i + 1)) t) x := by
  have hd := hasDerivAt_hillSeriesSum_space hξ 0 0 x t
  rw [show (fun y ↦ hillSeriesSum ξ 0 0 y t) = fun y ↦ stefanHillSeries ξ y t from
    funext fun y ↦ hillSeriesSum_zero_zero ξ y t] at hd
  convert hd using 1; exact tsum_congr fun i ↦ (hillSeriesTerm_one ξ i x t).symm

/-- First spatial derivative formula for `stefanHillSeries`. -/
theorem deriv_stefanHillSeries_space (x t : ℝ) :
    deriv (fun y ↦ stefanHillSeries ξ y t) x = ∑' i : ℕ, (1 / ((2 * i + 1).factorial : ℝ)) *
      iteratedDeriv (i + 1) (fun τ ↦ (x - ξ τ) ^ (2 * i + 1)) t :=
  (hasDerivAt_stefanHillSeries_space hξ x t).deriv

/-- Termwise second spatial derivative of `stefanHillSeries`. -/
theorem hasDerivAt_deriv_stefanHillSeries_space (x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ stefanHillSeries ξ z t) y)
      (∑' i : ℕ, (1 / ((2 * i).factorial : ℝ)) *
        iteratedDeriv (i + 1) (fun τ ↦ (x - ξ τ) ^ (2 * i)) t) x := by
  rw [show (fun y ↦ deriv (fun z ↦ stefanHillSeries ξ z t) y) =
      fun y ↦ hillSeriesSum ξ 0 1 y t from funext fun y ↦
    (deriv_stefanHillSeries_space hξ y t).trans
      (tsum_congr fun i ↦ (hillSeriesTerm_one ξ i y t).symm)]
  convert hasDerivAt_hillSeriesSum_space hξ 0 1 x t using 1
  exact tsum_congr fun i ↦ (hillSeriesTerm_two ξ i x t).symm

/-- Termwise time derivative of `stefanHillSeries`. -/
theorem hasDerivAt_stefanHillSeries_time (x t : ℝ) :
    HasDerivAt (fun τ ↦ stefanHillSeries ξ x τ) (∑' i : ℕ, (1 / ((2 * i + 2).factorial : ℝ)) *
      iteratedDeriv (i + 2) (fun τ ↦ (x - ξ τ) ^ (2 * i + 2)) t) t := by
  have hd := hasDerivAt_hillSeriesSum_time hξ 0 0 x t
  rw [show (fun τ ↦ hillSeriesSum ξ 0 0 x τ) = fun τ ↦ stefanHillSeries ξ x τ from
    funext fun τ ↦ hillSeriesSum_zero_zero ξ x τ] at hd
  convert hd using 1
  exact tsum_congr fun i ↦ by simp [hillSeriesTerm, hillPoly, show 2 * (i + 1) = 2 * i + 2 by omega]

/-- Global one-dimensional heat equation $u_t = u_{xx}$ on $\mathbb{R}^2$ for `stefanHillSeries`. -/
theorem heat_eq_stefanHillSeries (x t : ℝ) : deriv (fun τ ↦ stefanHillSeries ξ x τ) t =
    deriv (fun y ↦ deriv (fun z ↦ stefanHillSeries ξ z t) y) x := by
  rw [(hasDerivAt_stefanHillSeries_time hξ x t).deriv,
    (hasDerivAt_deriv_stefanHillSeries_space hξ x t).deriv,
    ((summable_hillSeriesTerm hξ 0 2 x t).congr fun i ↦
      hillSeriesTerm_two ξ i x t).tsum_eq_zero_add]
  simp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_zero,
    iteratedDeriv_const, Nat.one_ne_zero, ↓reduceIte, zero_add]
  exact tsum_congr fun i ↦ by rw [show 2 * (i + 1) = 2 * i + 2 by omega]

/-- Global one-dimensional heat equation $u_t = u_{xx}$ on $\mathbb{R}^2$ for `hillHeatSeries`. -/
theorem heat_eq_hillHeatSeries (x t : ℝ) : deriv (fun τ ↦ hillHeatSeries ξ x τ) t =
    deriv (fun y ↦ deriv (fun z ↦ hillHeatSeries ξ z t) y) x := by
  simp_rw [fun y τ ↦ hillHeatSeries_eq_one_add_stefanHillSeries (summable_hillHeatBasis hξ y τ),
    deriv_const_add]
  exact heat_eq_stefanHillSeries hξ x t

/-- Moving-boundary Stefan flux condition: $u_x(\xi(t), t) = -\xi'(t)$. -/
theorem deriv_stefanHillSeries_space_self (t : ℝ) :
    deriv (fun y ↦ stefanHillSeries ξ y t) (ξ t) = -deriv ξ t := by
  rw [deriv_stefanHillSeries_space hξ (ξ t) t, tsum_eq_single 0]
  · simp only [mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_mul, pow_one,
      iteratedDeriv_one]
    exact (((hasDerivAt_const t (ξ t)).fun_sub
      (hξ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).deriv).trans (zero_sub _)
  · intro i hi; rw [iteratedDeriv_pow_eq_zero_of_lt
      ((contDiff_const.sub hξ.contDiff).contDiffAt.of_le (nat_le_infty (i + 1))) (sub_self (ξ t))
      (by omega : i + 1 < 2 * i + 1), mul_zero]

/-- Fixed-boundary flux identity: $-u_x(0, t) = \mathrm{hillBoundaryFlux}(\xi, t)$. -/
theorem neg_deriv_stefanHillSeries_space_zero (t : ℝ) :
    -deriv (fun y ↦ stefanHillSeries ξ y t) 0 = hillBoundaryFlux ξ t := by
  rw [deriv_stefanHillSeries_space hξ 0 t, hillBoundaryFlux]; simp only [zero_sub]

/-- Smoothness ($C^\infty$) of `stefanHillSeries` in time $t \in \mathbb{R}$. -/
theorem contDiff_stefanHillSeries_time (x : ℝ) : ContDiff ℝ ∞ (fun t ↦ stefanHillSeries ξ x t) := by
  simpa only [← hillSeriesSum_zero_zero] using contDiff_infty_of_hasDerivAt_seq
    (fun k τ ↦ hillSeriesSum ξ k 0 x τ) (fun k τ ↦ hasDerivAt_hillSeriesSum_time hξ k 0 x τ) 0

/-- Smoothness ($C^\infty$) of `stefanHillSeries` in space $x \in \mathbb{R}$. -/
theorem contDiff_stefanHillSeries_space (t : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ stefanHillSeries ξ x t) := by
  simpa only [← hillSeriesSum_zero_zero] using contDiff_infty_of_hasDerivAt_seq
    (fun d y ↦ hillSeriesSum ξ 0 d y t) (fun d y ↦ hasDerivAt_hillSeriesSum_space hξ 0 d y t) 0

/-- Smoothness ($C^\infty$) of `hillBoundaryFlux ξ` on $\mathbb{R}$. -/
theorem contDiff_hillBoundaryFlux : ContDiff ℝ ∞ (hillBoundaryFlux ξ) := by
  rw [show hillBoundaryFlux ξ = fun t ↦ -hillSeriesSum ξ 0 1 0 t from funext fun t ↦
    congrArg Neg.neg <| tsum_congr fun i ↦ by
      simpa [zero_sub] using (hillSeriesTerm_one ξ i 0 t).symm]
  exact (contDiff_infty_of_hasDerivAt_seq (fun k τ ↦ hillSeriesSum ξ k 1 0 τ)
    (fun k τ ↦ hasDerivAt_hillSeriesSum_time hξ k 1 0 τ) 0).neg

/-- `HasSum` witness for the defining series of `hillBoundaryFlux`. -/
theorem hasSum_neg_pow_hillBoundaryFlux (t : ℝ) :
    HasSum (fun i : ℕ ↦ -((1 / ((2 * i + 1).factorial : ℝ)) *
      iteratedDeriv (i + 1) (fun τ ↦ (-ξ τ) ^ (2 * i + 1)) t)) (hillBoundaryFlux ξ t) :=
  ((summable_hillSeriesTerm hξ 0 1 0 t).congr fun i ↦ by
    simpa [zero_sub] using hillSeriesTerm_one ξ i 0 t).hasSum.neg

/-- Global uniform convergence of the partial sums of `hillBoundaryFlux` on all of $\mathbb{R}$. -/
theorem tendstoUniformly_hillBoundaryFlux : TendstoUniformly
    (fun n t ↦ -∑ i ∈ Finset.range n, (1 / ((2 * i + 1).factorial : ℝ)) *
      iteratedDeriv (i + 1) (fun τ ↦ (-ξ τ) ^ (2 * i + 1)) t)
    (hillBoundaryFlux ξ) Filter.atTop := by
  let g : ℕ → ℝ → ℝ := fun i t ↦ -((1 / ((2 * i + 1).factorial : ℝ)) *
    iteratedDeriv (i + 1) (fun τ ↦ (-ξ τ) ^ (2 * i + 1)) t)
  have htu := tendstoUniformly_tsum_nat
    (summable_hillSeriesBound A Ω 0 hξ.freq_nonneg hξ.amp_nonneg le_rfl 0 1) (f := g) fun i t ↦ by
      rw [Real.norm_eq_abs]; simpa [g, abs_neg, zero_sub, hillSeriesTerm_one] using
        abs_hillSeriesTerm_le hξ 0 1 i (by simp : |(0 : ℝ)| ≤ 0) t
  rwa [show (fun n t ↦ ∑ i ∈ Finset.range n, g i t) = fun n t ↦ -∑ i ∈ Finset.range n,
        (1 / ((2 * i + 1).factorial : ℝ)) * iteratedDeriv (i + 1) (fun τ ↦ (-ξ τ) ^ (2 * i + 1)) t
        from funext fun n ↦ funext fun t ↦ by simp [g, Finset.sum_neg_distrib],
      show (fun t ↦ ∑' i, g i t) = hillBoundaryFlux ξ from
        funext fun t ↦ (hasSum_neg_pow_hillBoundaryFlux hξ t).tsum_eq] at htu

/-- Every spatial iterated derivative of `stefanHillSeries` at $x = \xi(t)$ equals
`movingHeatJet ξ k t`. -/
theorem iteratedDeriv_stefanHillSeries_space_self (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x ↦ stefanHillSeries ξ x t) (ξ t) = movingHeatJet ξ k t := by
  have hiter : ∀ m d x, iteratedDeriv m (fun y ↦ hillSeriesSum ξ 0 d y t) x =
      hillSeriesSum ξ 0 (d + m) x t := by
    intro m; induction m with
    | zero => intro d x; simp
    | succ m ih =>
      intro d x; rw [iteratedDeriv_succ',
        show deriv (fun y ↦ hillSeriesSum ξ 0 d y t) = fun y ↦ hillSeriesSum ξ 0 (d + 1) y t from
          funext fun y ↦ (hasDerivAt_hillSeriesSum_space hξ 0 d y t).deriv,
        ih (d + 1), show d + 1 + m = d + (m + 1) by omega]
  rw [show (fun x ↦ stefanHillSeries ξ x t) = fun x ↦ hillSeriesSum ξ 0 0 x t from
      funext fun x ↦ (hillSeriesSum_zero_zero ξ x t).symm, hiter, zero_add,
    movingHeatJet_eq_sum_hill hξ.contDiff k t, sum_Icc_one_eq_sum_range, hillSeriesSum,
    tsum_eq_sum (s := Finset.range k) fun i hi ↦ by
      change hillDiagCoeff ξ (i + 1) k t = 0
      exact hillDiagCoeff_eq_zero_of_lt hξ.contDiff (by simp at hi; omega) t]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [hillSeriesTerm, hillPoly]

/-! ### 5. Equivalence with the Cauchy–Kowalevski moving-curve power series -/

private lemma hill_double_row_abs_le (x t : ℝ) (i : ℕ) :
    (∑ k ∈ Finset.range (2 * (i + 1) + 1),
      |((x - ξ t) ^ k / (k.factorial : ℝ)) * hillDiagCoeff ξ (i + 1) k t|) ≤
      (2 * Ω * (|x - ξ t| + 2 * A) ^ 2) ^ (i + 1) / ((i + 1).factorial : ℝ) := by
  set n : ℕ := i + 1; have hΩ : 0 ≤ Ω := hξ.freq_nonneg; have hA : 0 ≤ A := hξ.amp_nonneg
  have hMξ : |ξ t| ≤ A := by simpa using hξ.bound 0 t
  have hstep : ∑ k ∈ Finset.range (2 * n + 1),
        |((x - ξ t) ^ k / (k.factorial : ℝ)) * hillDiagCoeff ξ n k t| ≤
      ∑ k ∈ Finset.range (2 * n + 1), ((2 * n : ℝ) ^ n * Ω ^ n / ((2 * n).factorial : ℝ)) *
        (|x - ξ t| ^ k * (2 * A) ^ (2 * n - k) * ((2 * n).choose k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkn : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); set m : ℕ := 2 * n - k
    have hF : |((x - ξ t) ^ k / (k.factorial : ℝ)) * hillDiagCoeff ξ n k t| =
        ((2 * n).choose k : ℝ) / ((2 * n).factorial : ℝ) *
          (|x - ξ t| ^ k * |iteratedDeriv n (fun τ ↦ (ξ t - ξ τ) ^ m) t|) := by
      simp only [hillDiagCoeff, hkn, ↓reduceIte, hillPoly, abs_mul, abs_div, abs_pow, abs_one,
        abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ k.factorial),
        abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (2 * n - k).factorial)]
      linear_combination |x - ξ t| ^ k * |iteratedDeriv n (fun τ ↦ (ξ t - ξ τ) ^ m) t| *
        (choose_inv_fac hkn).symm
    have hm_le : (m : ℝ) ^ n ≤ (2 * n : ℝ) ^ n :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast Nat.sub_le (2 * n) k) n
    have h2A : (|ξ t| + A) ^ m ≤ (2 * A) ^ m :=
      pow_le_pow_left₀ (by linarith [abs_nonneg (ξ t)]) (by linarith) m
    have hbd := (abs_iteratedDeriv_sub_pow_le hξ m n (ξ t) t).trans
      (by gcongr : (m : ℝ) ^ n * (|ξ t| + A) ^ m * Ω ^ n ≤ (2 * n : ℝ) ^ n * (2 * A) ^ m * Ω ^ n)
    rw [hF]; exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbd (by positivity)) (by positivity)).trans_eq (by ring)
  have hsum : ∑ k ∈ Finset.range (2 * n + 1), ((2 * n : ℝ) ^ n * Ω ^ n / ((2 * n).factorial : ℝ)) *
        (|x - ξ t| ^ k * (2 * A) ^ (2 * n - k) * ((2 * n).choose k : ℝ)) =
      ((2 * n : ℝ) ^ n / ((2 * n).factorial : ℝ)) * (Ω ^ n * (|x - ξ t| + 2 * A) ^ (2 * n)) := by
    rw [← Finset.mul_sum, ← add_pow |x - ξ t| (2 * A) (2 * n)]; ring
  exact (hstep.trans_eq hsum).trans <|
    (mul_le_mul_of_nonneg_right (div_double_factorial_le n) (by positivity)).trans_eq
      (by rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 n]; ring)

/-- The Cauchy–Kowalevski moving-curve power series converges to `stefanHillSeries ξ x t` for
all $x, t \in \mathbb{R}$ under `HasExpDerivBound ξ A Ω`. -/
theorem hasSum_movingHeatJetTerm_of_exp_bound (x t : ℝ) :
    HasSum (fun k : ℕ ↦ movingHeatJetTerm ξ k x t) (stefanHillSeries ξ x t) := by
  let F : ℕ → ℕ → ℝ := fun i k ↦ ((x - ξ t) ^ k / (k.factorial : ℝ)) * hillDiagCoeff ξ (i + 1) k t
  have hz_row : ∀ i k, k ∉ Finset.range (2 * (i + 1) + 1) → F i k = 0 := fun i k hk ↦ by
    simp only [Finset.mem_range, not_lt] at hk
    simp [F, hillDiagCoeff, show ¬ k ≤ 2 * (i + 1) by omega]
  have hz_col : ∀ k i, i ∉ Finset.range k → F i k = 0 := fun k i hi ↦ by
    simp only [Finset.mem_range, not_lt] at hi
    simp [F, hillDiagCoeff_eq_zero_of_lt hξ.contDiff (by omega : k < i + 1) t]
  have hrow_eq : ∀ i, ∑' k, F i k = hillHeatBasis ξ (i + 1) x t := fun i ↦ by
    rw [tsum_eq_sum (hz_row i)]
    exact ((hillPoly_eq_sum_sub hξ.contDiff (i + 1) (2 * (i + 1)) (ξ t) x t).trans
      (Finset.sum_congr rfl fun k hk ↦ by
        simp [F, hillDiagCoeff, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)])).symm
  have hcol_eq : ∀ k, ∑' i, F i k = movingHeatJetTerm ξ k x t := fun k ↦ by
    rw [tsum_eq_sum (hz_col k), movingHeatJetTerm, movingHeatJet_eq_sum_hill hξ.contDiff k t,
      sum_Icc_one_eq_sum_range, ← Finset.mul_sum, show (∑ i ∈ Finset.range k,
        if k ≤ 2 * (i + 1) then (1 / ((2 * (i + 1) - k).factorial : ℝ)) *
          iteratedDeriv (i + 1) (fun τ ↦ (ξ t - ξ τ) ^ (2 * (i + 1) - k)) t else 0) =
        ∑ i ∈ Finset.range k, hillDiagCoeff ξ (i + 1) k t from rfl]; ring
  have habs_prod : Summable fun p : ℕ × ℕ ↦ |F p.1 p.2| := by
    rw [summable_prod_of_nonneg fun p ↦ abs_nonneg (F p.1 p.2)]
    refine ⟨fun i ↦ summable_of_ne_finset_zero fun k hk ↦ by rw [hz_row i k hk, abs_zero],
      Summable.of_nonneg_of_le (fun i ↦ tsum_nonneg fun k ↦ abs_nonneg (F i k)) (fun i ↦ ?_)
        ((Real.summable_pow_div_factorial (2 * Ω * (|x - ξ t| + 2 * A) ^ 2)).comp_injective
          Nat.succ_injective)⟩
    rw [tsum_eq_sum fun k hk ↦ by rw [hz_row i k hk, abs_zero]]
    exact hill_double_row_abs_le hξ x t i
  have hsumm_k : Summable fun k ↦ movingHeatJetTerm ξ k x t := Summable.of_norm_bounded
    ((summable_prod_of_nonneg fun p : ℕ × ℕ ↦ abs_nonneg (F p.2 p.1)).mp habs_prod.prod_symm).2
    fun k ↦ by
      rw [Real.norm_eq_abs, ← hcol_eq k, tsum_eq_sum (hz_col k),
        tsum_eq_sum fun i hi ↦ by rw [hz_col k i hi, abs_zero]]
      exact Finset.abs_sum_le_sum_abs _ _
  have htsum_eq : ∑' k, movingHeatJetTerm ξ k x t = stefanHillSeries ξ x t :=
    (tsum_congr fun k ↦ (hcol_eq k).symm).trans <|
      (habs_prod.of_abs.tsum_comm).trans (tsum_congr hrow_eq)
  rw [← htsum_eq]; exact hsumm_k.hasSum

theorem summable_movingHeatJetTerm_of_exp_bound (x t : ℝ) :
    Summable fun k : ℕ ↦ movingHeatJetTerm ξ k x t :=
  (hasSum_movingHeatJetTerm_of_exp_bound hξ x t).summable

/-- Exact global equality between `movingHeatJetSeries` and `stefanHillSeries` under
`HasExpDerivBound ξ A Ω`. -/
theorem movingHeatJetSeries_eq_stefanHillSeries (x t : ℝ) :
    movingHeatJetSeries ξ x t = stefanHillSeries ξ x t :=
  (hasSum_movingHeatJetTerm_of_exp_bound hξ x t).tsum_eq
end ExpBound

/-! ### 6. Non-vacuity and sharpness witnesses -/

/-- Non-example witness: $t \mapsto t$ satisfies no global `HasExpDerivBound`. -/
theorem not_hasExpDerivBound_id (A Ω : ℝ) : ¬ HasExpDerivBound (fun t : ℝ ↦ t) A Ω := by
  intro h; have hb := h.bound 0 (A + 1)
  simp only [iteratedDeriv_zero, pow_zero, mul_one] at hb
  rw [abs_of_nonneg (by linarith [h.amp_nonneg])] at hb; linarith

/-- Separation witness on $\xi = \sin$: at $(\sin 0, 0)$, `hillHeatSeries` equals $1 \ne 0$
whereas `stefanHillSeries` vanishes. -/
theorem hillHeatSeries_sin_zero_eq_one : hillHeatSeries Real.sin (Real.sin 0) 0 = 1 := by
  rw [hillHeatSeries_eq_one_add_stefanHillSeries (summable_hillHeatBasis hasExpDerivBound_sin _ _),
    stefanHillSeries_self hasExpDerivBound_sin.contDiff 0, add_zero]

theorem hillHeatSeries_sin_zero_ne_zero : hillHeatSeries Real.sin (Real.sin 0) 0 ≠ 0 := by
  rw [hillHeatSeries_sin_zero_eq_one]; exact one_ne_zero

theorem stefanHillSeries_sin_zero_eq_zero : stefanHillSeries Real.sin (Real.sin 0) 0 = 0 :=
  stefanHillSeries_self hasExpDerivBound_sin.contDiff 0

/-- Active nontrivial flux witness on $\xi = \sin$: $u_x(\sin 0, 0) = -1 \ne 0$. -/
theorem deriv_stefanHillSeries_sin_zero :
    deriv (fun x ↦ stefanHillSeries Real.sin x 0) (Real.sin 0) = -1 := by
  rw [deriv_stefanHillSeries_space_self hasExpDerivBound_sin 0, Real.deriv_sin, Real.cos_zero]

end TauCeti.PDE
