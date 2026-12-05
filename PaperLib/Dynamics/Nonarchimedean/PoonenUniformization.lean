module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.NumberTheory.Padics.Factorial
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Iterate
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.PowerSeries.TateAlgebra

/-!
# Tate-Algebra Mahler Uniformization and Strassmann Dynamics

Over a complete ultrametric normed field $K$, an analytic self-map $F = (F_0, \dots, F_{n-1})$ of
$O_K^n$ is given by unit-radius Tate series with $\|F_i\| \le 1$. Its forward-difference operator
$\Delta_F(H) = H \circ F - H$ contracts by $\delta$ whenever $\|F_i - X_i\| \le \delta$. When
$\mathrm{char}(K) = 0$ and $\|m\| = p^{-v_p(m)}$ on positive integers, Legendre's bound
$p^{-m/(p-1)} \le \|m!\|$ yields Poonen's $(n+1)$-variable Mahler uniformization ($c > 1/(p-1)$),
Bell's corollary over $\mathbb{Q}_p$ ($p \ge 3$), congruence boosting $c \mapsto \min(p c, c + 1)$,
and Strassmann dynamical rigidity on uniformized polydiscs.

## Main declarations

- `Dynamics.UnitTate`, `Dynamics.tateX`, `Dynamics.tateSubst`, `Dynamics.tateCompIter`,
  `Dynamics.tateEvalAt`, `Dynamics.tateEvalMap`, `Dynamics.tateForwardDiff`
- `Dynamics.norm_tateForwardDiff_le`, `Dynamics.norm_iterate_tateForwardDiff_le`,
  `Dynamics.tateCompIter_eq_sum_choose_tateForwardDiff`
- `Dynamics.padic_natCast_norm_eq`, `Dynamics.rpow_neg_div_le_norm_factorial_of_natCast_norm`
- `Dynamics.poonenIterSeries`, `Dynamics.poonenMahlerSeries`, `Dynamics.poonenOrbitSeries`,
  `Dynamics.eval_poonenMahlerSeries_eq_evalAt_poonenOrbitSeries`,
  `Dynamics.poonen_tate_mahler_uniformization`, `Dynamics.bell_padic_orbit_uniformization`
- `Dynamics.norm_tateCompIter_prime_sub_X_le`,
  `Dynamics.exists_pow_iterate_congruence_gt_inv_sub_one`,
  `Dynamics.exists_pow_poonen_tate_mahler_uniformization`
- `Dynamics.finite_or_univ_eval_tateEvalMap_eq_zero`,
  `Dynamics.iterate_eq_self_of_finite_orbit_tateUniformized`,
  `Dynamics.eval_iterate_eq_zero_of_periodic_subvariety_tateUniformized`
- `Dynamics.padicThreeNonlinearTateMap`, `Dynamics.padicThreeNonlinearTateMap_eval_zero`,
  `Dynamics.padicThreeNonlinearTateMap_eval_one`, `Dynamics.padicThreeNonlinearTateMap_eval_two`,
  `Dynamics.sharpness_prime_two_exponent_one`

## Source correspondence

- `\label{sec:dynamics_nonarchimedean}`, `\label{subsec:poonen_tate_uniformization}`,
  `\label{def:tate_forward_diff}`: `Dynamics.UnitTate`, `Dynamics.tateX`, `Dynamics.tateSubst`,
  `Dynamics.tateCompIter`, `Dynamics.tateEvalAt`, `Dynamics.tateEvalMap`,
  `Dynamics.tateForwardDiff`.
- `\label{lem:tate_forward_diff_contraction}`: `Dynamics.norm_tateForwardDiff_le`,
  `Dynamics.norm_iterate_tateForwardDiff_le`, `Dynamics.tateCompIter_eq_sum_choose_tateForwardDiff`.
- `\label{thm:poonen_tate_mahler_uniformization}`: `Dynamics.padic_natCast_norm_eq`,
  `Dynamics.rpow_neg_div_le_norm_factorial_of_natCast_norm`, `Dynamics.poonenIterSeries`,
  `Dynamics.poonenMahlerSeries`, `Dynamics.poonenOrbitSeries`,
  `Dynamics.eval_poonenMahlerSeries_eq_evalAt_poonenOrbitSeries`,
  `Dynamics.poonen_tate_mahler_uniformization`.
- `\label{cor:bell_padic_orbit_uniformization}`: `Dynamics.bell_padic_orbit_uniformization`.
- `\label{prop:congruence_exponent_boosting}`: `Dynamics.norm_tateCompIter_prime_sub_X_le`,
  `Dynamics.exists_pow_iterate_congruence_gt_inv_sub_one`,
  `Dynamics.exists_pow_poonen_tate_mahler_uniformization`.
- `\label{thm:strassmann_uniformized_dynamics}`:
  `Dynamics.finite_or_univ_eval_tateEvalMap_eq_zero`,
  `Dynamics.iterate_eq_self_of_finite_orbit_tateUniformized`,
  `Dynamics.eval_iterate_eq_zero_of_periodic_subvariety_tateUniformized`.
- `\label{rem:poonen_witnesses_and_sharpness}`: `Dynamics.padicThreeNonlinearTateMap`,
  `Dynamics.padicThreeNonlinearTateMap_eval_zero`,
  `Dynamics.padicThreeNonlinearTateMap_eval_one`,
  `Dynamics.padicThreeNonlinearTateMap_eval_two`, `Dynamics.sharpness_prime_two_exponent_one`.
-/

@[expose] public section

namespace Dynamics

open Filter Topology
open scoped Nat

/-- The unit-radius multivariate Tate algebra $K\langle X_i : i \in \sigma \rangle$. -/
abbrev UnitTate (σ : Type*) (K : Type*) [NormedRing K] [IsUltrametricDist K] :=
  MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ))

/-- The univariate unit-radius Tate algebra $R\langle t\rangle$ over a normed ultrametric ring. -/
abbrev UnitTate1 (R : Type*) [NormedRing R] [IsUltrametricDist R] :=
  PowerSeries.IsRestricted.subring (R := R) 1

section TateBasic

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The $i$-th coordinate indeterminate $X_i$ in `Dynamics.UnitTate σ K`. -/
noncomputable def tateX {σ : Type*} (i : σ) : UnitTate σ K :=
  ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_monomial _ (Finsupp.single i 1) (1 : K)⟩

lemma tateX_def {σ : Type*} (i : σ) : (tateX (K := K) i : MvPowerSeries σ K) = MvPowerSeries.X i :=
  rfl

@[simp, grind =] lemma norm_tateX {σ : Type*} (i : σ) : ‖tateX (K := K) i‖ = 1 :=
  MvPowerSeries.norm_X (c := fun _ : σ ↦ (1 : ℝ)) i

/-- Embedding $P(t) \in K[t]$ into the univariate unit-radius Tate algebra over
`Dynamics.UnitTate (Fin n) K`. -/
noncomputable def polyInTime {n : ℕ} (P : Polynomial K) : UnitTate1 (UnitTate (Fin n) K) :=
  TauCeti.PowerSeries.polynomialToRestricted (1 : ℝ) (P.map (algebraMap K (UnitTate (Fin n) K)))

private lemma norm_polyInTime_descPochhammer_le_one {n : ℕ} (m : ℕ) :
    ‖polyInTime (K := K) (n := n) (descPochhammer K m)‖ ≤ 1 := by
  rw [TauCeti.PowerSeries.norm_le_iff]; intro j
  simp only [polyInTime, TauCeti.PowerSeries.coe_polynomialToRestricted, Polynomial.coeff_coe,
    Polynomial.coeff_map, one_pow, mul_one, MvPowerSeries.norm_algebraMap_isRestrictedSubring]
  rw [← descPochhammer_map (Int.castRingHom K) m, Polynomial.coeff_map]
  simpa using IsUltrametricDist.norm_intCast_le_one K ((descPochhammer ℤ m).coeff j)

end TateBasic

section TateEndomorphisms

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {n : ℕ}

/-- Analytic substitution $H \mapsto H \circ F$ on `Dynamics.UnitTate (Fin n) K`. -/
noncomputable def tateSubst (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1) :
    UnitTate (Fin n) K →ₐ[K] UnitTate (Fin n) K :=
  TauCeti.MvPowerSeries.restrictedAnalyticSubst (s := fun _ : Fin n ↦ (1 : ℝ)) F hF

lemma tateSubst_def (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1) :
    tateSubst F hF =
      TauCeti.MvPowerSeries.restrictedAnalyticSubst (s := fun _ : Fin n ↦ (1 : ℝ)) F hF := rfl

@[simp, grind =] lemma tateSubst_tateX (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    (i : Fin n) : tateSubst F hF (tateX i) = F i :=
  TauCeti.MvPowerSeries.restrictedAnalyticSubst_X F hF i

/-- Analytic substitution does not increase the unit-polydisc Gauss norm. -/
lemma norm_tateSubst_le (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    (H : UnitTate (Fin n) K) : ‖tateSubst F hF H‖ ≤ ‖H‖ :=
  TauCeti.MvPowerSeries.norm_restrictedAnalyticSubst_le F hF H

/-- The $k$-fold composition $F^{[k]}$ of a unit-ball Tate endomorphism $F$. -/
noncomputable def tateCompIter (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1) :
    ℕ → Fin n → UnitTate (Fin n) K
  | 0 => tateX
  | k + 1 => fun i ↦ tateSubst F hF (tateCompIter F hF k i)

@[simp, grind =] lemma tateCompIter_zero (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1) :
    tateCompIter F hF 0 = tateX := rfl

@[simp, grind =] lemma tateCompIter_succ (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    (k : ℕ) (i : Fin n) : tateCompIter F hF (k + 1) i = tateSubst F hF (tateCompIter F hF k i) :=
  rfl

@[simp, grind =] lemma tateCompIter_one (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1) :
    tateCompIter F hF 1 = F := by ext1 i; simp [tateCompIter]

/-- Every iterate $F^{[k]}$ of a unit-ball Tate endomorphism stays in the closed unit ball. -/
lemma norm_tateCompIter_le_one (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1) (k : ℕ)
    (i : Fin n) : ‖tateCompIter F hF k i‖ ≤ 1 := by
  induction k with | zero => simp | succ k ih => exact (norm_tateSubst_le F hF _).trans ih

/-- Iterating analytic substitution by $F$ equals substituting by `tateCompIter F hF k`. -/
lemma iterate_tateSubst_eq_tateSubst_tateCompIter (F : Fin n → UnitTate (Fin n) K)
    (hF : ∀ i, ‖F i‖ ≤ 1) (k : ℕ) (H : UnitTate (Fin n) K) :
    (tateSubst F hF)^[k] H =
      tateSubst (tateCompIter F hF k) (norm_tateCompIter_le_one F hF k) H := by
  induction k generalizing H with
  | zero =>
    exact (DFunLike.congr_fun (TauCeti.MvPowerSeries.restrictedAnalyticSubst_self (R := K)
      (r := fun _ : Fin n ↦ (1 : ℝ))) H).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    exact TauCeti.MvPowerSeries.restrictedAnalyticSubst_restrictedAnalyticSubst
      (tateCompIter F hF k) (norm_tateCompIter_le_one F hF k) F hF H

@[simp] lemma iterate_tateSubst_tateX (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    (k : ℕ) (i : Fin n) : (tateSubst F hF)^[k] (tateX i) = tateCompIter F hF k i := by
  rw [iterate_tateSubst_eq_tateSubst_tateCompIter, tateSubst_tateX]

/-- Composing $m$ times with $F^{[l]}$ yields $F^{[l \cdot m]}$. -/
lemma tateCompIter_tateCompIter (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1) (l m : ℕ) :
    tateCompIter (tateCompIter F hF l) (norm_tateCompIter_le_one F hF l) m =
      tateCompIter F hF (l * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    ext1 i
    rw [tateCompIter_succ, ih, ← iterate_tateSubst_eq_tateSubst_tateCompIter,
      ← iterate_tateSubst_tateX, ← Function.iterate_add_apply, ← iterate_tateSubst_tateX,
      Nat.mul_succ, add_comm]

/-- Evaluation of $H \in K\langle X_0, \dots, X_{n-1}\rangle$ at $x \in O_K^n$. -/
noncomputable def tateEvalAt {x : Fin n → K} (hx : ∀ i, ‖x i‖ ≤ 1) : UnitTate (Fin n) K →+* K :=
  MvPowerSeries.restrictedEval₂ (RingHom.id K) x (fun _ ↦ le_rfl) hx

lemma tateEvalAt_def {x : Fin n → K} (hx : ∀ i, ‖x i‖ ≤ 1) (H : UnitTate (Fin n) K) :
    tateEvalAt hx H = MvPowerSeries.restrictedEval₂ (RingHom.id K) x (fun _ ↦ le_rfl) hx H := rfl

@[simp, grind =] lemma tateEvalAt_tateX {x : Fin n → K} (hx : ∀ i, ‖x i‖ ≤ 1) (i : Fin n) :
    tateEvalAt hx (tateX i) = x i :=
  MvPowerSeries.restrictedEval₂_X (RingHom.id K) x (fun _ ↦ le_rfl) hx i

@[simp, grind =] lemma tateEvalAt_algebraMap {x : Fin n → K} (hx : ∀ i, ‖x i‖ ≤ 1) (a : K) :
    tateEvalAt hx (algebraMap K (UnitTate (Fin n) K) a) = a :=
  MvPowerSeries.restrictedEval₂_algebraMap (RingHom.id K) x (fun _ ↦ le_rfl) hx a

@[simp] lemma tateEvalAt_smul {x : Fin n → K} (hx : ∀ i, ‖x i‖ ≤ 1) (a : K)
    (H : UnitTate (Fin n) K) : tateEvalAt hx (a • H) = a * tateEvalAt hx H := by
  rw [Algebra.smul_def, map_mul, tateEvalAt_algebraMap]

/-- Evaluation at a unit-polydisc point is bounded by the Gauss norm. -/
lemma norm_tateEvalAt_le {x : Fin n → K} (hx : ∀ i, ‖x i‖ ≤ 1) (H : UnitTate (Fin n) K) :
    ‖tateEvalAt hx H‖ ≤ ‖H‖ :=
  MvPowerSeries.norm_restrictedEval₂_le (RingHom.id K) x (fun _ ↦ le_rfl) hx H

/-- Self-map on $K^n$ evaluating $F$ on $O_K^n$ and fixing points outside $O_K^n$. -/
noncomputable def tateEvalMap (F : Fin n → UnitTate (Fin n) K) (x : Fin n → K) : Fin n → K := by
  classical exact if hx : ∀ i, ‖x i‖ ≤ 1 then fun i ↦ tateEvalAt hx (F i) else x

lemma tateEvalMap_apply_of_norm_le_one (F : Fin n → UnitTate (Fin n) K) {x : Fin n → K}
    (hx : ∀ i, ‖x i‖ ≤ 1) (i : Fin n) : tateEvalMap F x i = tateEvalAt hx (F i) := by
  classical simp [tateEvalMap, hx]

/-- A unit-ball Tate endomorphism preserves the closed unit polydisc $O_K^n$. -/
lemma norm_tateEvalMap_le_one (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {x : Fin n → K} (hx : ∀ i, ‖x i‖ ≤ 1) (i : Fin n) : ‖tateEvalMap F x i‖ ≤ 1 :=
  (tateEvalMap_apply_of_norm_le_one F hx i).symm ▸ (norm_tateEvalAt_le hx (F i)).trans (hF i)

/-- Every forward iterate of a unit-ball Tate endomorphism preserves $O_K^n$. -/
lemma norm_iterate_tateEvalMap_le_one (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {x : Fin n → K} (hx : ∀ i, ‖x i‖ ≤ 1) (k : ℕ) (i : Fin n) :
    ‖((tateEvalMap F)^[k] x) i‖ ≤ 1 := by
  induction k generalizing i with
  | zero => exact hx i
  | succ k ih => rw [Function.iterate_succ_apply']; exact norm_tateEvalMap_le_one F hF ih i

/-- Evaluating a substituted Tate series $H \circ F$ at $x \in O_K^n$ equals evaluating $H$ at
`tateEvalMap F x`. -/
lemma tateEvalAt_tateSubst (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {x : Fin n → K} (hx : ∀ i, ‖x i‖ ≤ 1) (H : UnitTate (Fin n) K) :
    tateEvalAt hx (tateSubst F hF H) = tateEvalAt (norm_tateEvalMap_le_one F hF hx) H := by
  have h := TauCeti.MvPowerSeries.restrictedEval₂_restrictedAnalyticSubst (RingHom.id K)
    (fun _ ↦ le_rfl) x hx F hF H
  have hpt : (fun i ↦ MvPowerSeries.restrictedEval₂ (RingHom.id K) x (fun _ ↦ le_rfl) hx (F i)) =
      tateEvalMap F x := funext fun i ↦ (tateEvalMap_apply_of_norm_le_one F hx i).symm
  rw [tateEvalAt_def, tateSubst_def, h, tateEvalAt_def, MvPowerSeries.restrictedEval₂_apply,
    MvPowerSeries.restrictedEval₂_apply, hpt]

/-- On $O_K^n$, the $k$-th iterate of `tateEvalMap F` evaluates `tateCompIter F hF k`. -/
theorem iterate_tateEvalMap_eq_tateEvalAt_tateCompIter (F : Fin n → UnitTate (Fin n) K)
    (hF : ∀ i, ‖F i‖ ≤ 1) {x : Fin n → K} (hx : ∀ i, ‖x i‖ ≤ 1) (k : ℕ) (i : Fin n) :
    ((tateEvalMap F)^[k] x) i = tateEvalAt hx (tateCompIter F hF k i) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (norm_tateEvalMap_le_one F hF hx),
      tateCompIter_succ, tateEvalAt_tateSubst]

/-- The forward-difference $K$-linear operator $\Delta_F(H) = H \circ F - H$. -/
noncomputable def tateForwardDiff (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1) :
    UnitTate (Fin n) K →ₗ[K] UnitTate (Fin n) K :=
  (tateSubst F hF).toLinearMap - LinearMap.id

@[simp, grind =] lemma tateForwardDiff_apply (F : Fin n → UnitTate (Fin n) K)
    (hF : ∀ i, ‖F i‖ ≤ 1) (H : UnitTate (Fin n) K) :
    tateForwardDiff F hF H = tateSubst F hF H - H := rfl

@[grind =] lemma tateForwardDiff_tateX (F : Fin n → UnitTate (Fin n) K)
    (hF : ∀ i, ‖F i‖ ≤ 1) (i : Fin n) : tateForwardDiff F hF (tateX i) = F i - tateX i := by simp

private lemma norm_mul_sub_mul_le {A : Type*} [NormedCommRing A] [IsUltrametricDist A]
    {a b c d : A} {δ : ℝ} (hc : ‖c‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ ≤ δ) (hcd : ‖c - d‖ ≤ δ)
    (hδ0 : 0 ≤ δ) : ‖a * c - b * d‖ ≤ δ := by
  rw [show a * c - b * d = (a - b) * c + b * (c - d) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (norm_mul_le _ _).trans <| (mul_le_mul hab hc (norm_nonneg _) hδ0).trans (by rw [mul_one])
  · exact (norm_mul_le _ _).trans <|
      (mul_le_mul hb hcd (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

private lemma norm_pow_sub_pow_le {A : Type*} [NormedCommRing A] [IsUltrametricDist A]
    [NormOneClass A] {a b : A} {δ : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ ≤ δ)
    (hδ0 : 0 ≤ δ) (m : ℕ) : ‖a ^ m - b ^ m‖ ≤ δ := by
  induction m with
  | zero => simpa using hδ0
  | succ m ih =>
    rw [pow_succ', pow_succ']
    exact norm_mul_sub_mul_le
      ((norm_pow_le a m).trans (pow_le_one₀ (norm_nonneg a) ha)) hb hab ih hδ0

private lemma norm_prod_sub_prod_le {ι A : Type*} [NormedCommRing A] [IsUltrametricDist A]
    [NormOneClass A] (s : Finset ι) {a b : ι → A} {δ : ℝ} (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ δ) (hδ0 : 0 ≤ δ) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hδ0
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact norm_mul_sub_mul_le
      ((Finset.norm_prod_le s a).trans (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg (a i))
        fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)))
      (hb j (Finset.mem_insert_self j s)) (hab j (Finset.mem_insert_self j s))
      (ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hab i (Finset.mem_insert_of_mem hi))) hδ0

/-- **Contraction estimate for $\Delta_F$.** If $\|F_i\| \le 1$ and $\|F_i - X_i\| \le \delta$
with $0 \le \delta$, then $\|\Delta_F(H)\| \le \delta \|H\|$. -/
theorem norm_tateForwardDiff_le (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hFδ : ∀ i, ‖F i - tateX i‖ ≤ δ) (H : UnitTate (Fin n) K) :
    ‖tateForwardDiff F hF H‖ ≤ δ * ‖H‖ := by
  have hsumF := TauCeti.MvPowerSeries.hasSum_restrictedAnalyticSubst
    (s := fun _ : Fin n ↦ (1 : ℝ)) F hF H
  have hsumX : HasSum (fun t : Fin n →₀ ℕ ↦
      algebraMap K (UnitTate (Fin n) K) (MvPowerSeries.coeff t (H : MvPowerSeries (Fin n) K)) *
        ∏ i, tateX i ^ t i) H := by
    have h := TauCeti.MvPowerSeries.hasSum_restrictedAnalyticSubst (s := fun _ : Fin n ↦ (1 : ℝ))
      (fun i : Fin n ↦ (⟨MvPowerSeries.X i,
        MvPowerSeries.isRestricted_monomial (fun _ : Fin n ↦ (1 : ℝ)) (Finsupp.single i 1) 1⟩ :
          UnitTate (Fin n) K)) (fun i ↦ (MvPowerSeries.norm_X i).le) H
    rwa [DFunLike.congr_fun (TauCeti.MvPowerSeries.restrictedAnalyticSubst_self (R := K)
      (r := fun _ : Fin n ↦ (1 : ℝ))) H, AlgHom.id_apply] at h
  have hdiff : HasSum (fun t : Fin n →₀ ℕ ↦
      algebraMap K (UnitTate (Fin n) K) (MvPowerSeries.coeff t (H : MvPowerSeries (Fin n) K)) *
        ((∏ i, F i ^ t i) - ∏ i, tateX i ^ t i)) (tateForwardDiff F hF H) := by
    simpa only [mul_sub, tateForwardDiff_apply, tateSubst_def] using hsumF.sub hsumX
  rw [← hdiff.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg hδ0 (norm_nonneg H))
    fun t ↦ ?_
  have hprod : ‖(∏ i, F i ^ t i) - ∏ i, tateX i ^ t i‖ ≤ δ :=
    norm_prod_sub_prod_le Finset.univ
      (fun i _ ↦ (norm_pow_le (F i) (t i)).trans (pow_le_one₀ (norm_nonneg _) (hF i)))
      (fun i _ ↦ (norm_pow_le (tateX i) (t i)).trans (by simp))
      (fun i _ ↦ norm_pow_sub_pow_le (hF i) (norm_tateX i).le (hFδ i) hδ0 (t i)) hδ0
  exact (norm_mul_le _ _).trans <| by
    rw [MvPowerSeries.norm_algebraMap_isRestrictedSubring, mul_comm δ]
    exact mul_le_mul (MvPowerSeries.norm_coeff_le_norm H t) hprod (norm_nonneg _) (norm_nonneg H)

/-- Iterated contraction estimate: $\|\Delta_F^m(H)\| \le \delta^m \|H\|$. -/
theorem norm_iterate_tateForwardDiff_le (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hFδ : ∀ i, ‖F i - tateX i‖ ≤ δ) (m : ℕ) (H : UnitTate (Fin n) K) :
    ‖(tateForwardDiff F hF)^[m] H‖ ≤ δ ^ m * ‖H‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc _ ≤ δ * ‖(tateForwardDiff F hF)^[m] H‖ := norm_tateForwardDiff_le F hF hδ0 hFδ _
      _ ≤ δ * (δ ^ m * ‖H‖) := mul_le_mul_of_nonneg_left ih hδ0
      _ = δ ^ m * δ * ‖H‖ := by ring

lemma iterate_tateSubst_eq_sum_choose_tateForwardDiff (F : Fin n → UnitTate (Fin n) K)
    (hF : ∀ i, ‖F i‖ ≤ 1) (k : ℕ) (H : UnitTate (Fin n) K) :
    (tateSubst F hF)^[k] H =
      ∑ m ∈ Finset.range (k + 1), (Nat.choose k m : K) • ((tateForwardDiff F hF)^[m] H) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (tateSubst F hF)^[k + 1] H =
        (tateSubst F hF)^[k] H + tateForwardDiff F hF ((tateSubst F hF)^[k] H) by
      rw [Function.iterate_succ_apply', tateForwardDiff_apply, add_sub_cancel], ih, map_sum]
    have hsum1 : ∑ m ∈ Finset.range (k + 1),
        tateForwardDiff F hF ((Nat.choose k m : K) • (tateForwardDiff F hF)^[m] H) =
        ∑ m ∈ Finset.range (k + 1), (Nat.choose k m : K) • (tateForwardDiff F hF)^[m + 1] H :=
      Finset.sum_congr rfl fun m _ ↦ by rw [LinearMap.map_smul, Function.iterate_succ_apply']
    rw [hsum1, Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ k,
      Finset.sum_range_succ _ k, Finset.sum_range_succ _ k]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul,
      Function.iterate_zero_apply]
    have hmid :
        (∑ m ∈ Finset.range k, (Nat.choose k (m + 1) : K) • (tateForwardDiff F hF)^[m + 1] H) +
          (∑ m ∈ Finset.range k, (Nat.choose k m : K) • (tateForwardDiff F hF)^[m + 1] H) =
        ∑ m ∈ Finset.range k,
          (Nat.choose (k + 1) (m + 1) : K) • (tateForwardDiff F hF)^[m + 1] H := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [← add_smul, ← Nat.cast_add, add_comm (Nat.choose k (m + 1)), Nat.choose_succ_succ]
    rw [← hmid]; abel

/-- Newton's binomial iteration identity: $F^{[k]}_i = \sum_{m=0}^k \binom{k}{m} \Delta_F^m(X_i)$.
-/
theorem tateCompIter_eq_sum_choose_tateForwardDiff (F : Fin n → UnitTate (Fin n) K)
    (hF : ∀ i, ‖F i‖ ≤ 1) (k : ℕ) (i : Fin n) :
    tateCompIter F hF k i =
      ∑ m ∈ Finset.range (k + 1),
        (Nat.choose k m : K) • ((tateForwardDiff F hF)^[m] (tateX i)) := by
  simpa only [iterate_tateSubst_tateX] using
    iterate_tateSubst_eq_sum_choose_tateForwardDiff F hF k (tateX i)

end TateEndomorphisms

section PadicFactorialAndPoonen

/-- In $\mathbb{Q}_p$, every nonzero natural number $n$ satisfies $\|n\|_p = p^{-v_p(n)}$. -/
theorem padic_natCast_norm_eq (p : ℕ) [Fact p.Prime] :
    ∀ n : ℕ, n ≠ 0 → ‖(n : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) :=
  fun _ hn ↦ Padic.norm_natCast_eq_zpow hn

/-- Legendre's factorial lower bound $p^{-m / (p - 1)} \le \|m!\|$ whenever
$\|n\| = p^{-v_p(n)}$ on positive integers. -/
theorem rpow_neg_div_le_norm_factorial_of_natCast_norm {K : Type*} [NormedField K]
    {p : ℕ} [hp : Fact p.Prime]
    (hnorm : ∀ n : ℕ, n ≠ 0 → ‖(n : K)‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ))) (m : ℕ) :
    (p : ℝ) ^ (-((m : ℝ) / ((p : ℝ) - 1))) ≤ ‖(m ! : K)‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [hnorm m ! (Nat.factorial_ne_zero m), ← Real.rpow_intCast]
  simp only [Int.cast_neg, Int.cast_natCast]
  refine Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg ?_)
  rw [le_div_iff₀ (sub_pos.mpr hp1)]
  have hleg : (p - 1) * padicValNat p m ! ≤ m := by
    rw [Nat.padicValNat_def, Nat.Prime.sub_one_mul_multiplicity_factorial hp.out]
    exact Nat.sub_le _ _
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]
  simpa only [Nat.cast_mul, hcast, mul_comm] using (Nat.cast_le (α := ℝ)).mpr hleg

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {n p : ℕ}

/-- The $m$-th Mahler summand $\frac{\Delta_F^m(X_i)}{m!} t(t-1)\cdots(t-m+1)$. -/
noncomputable def poonenMahlerTerm (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    (i : Fin n) (m : ℕ) : UnitTate1 (UnitTate (Fin n) K) :=
  algebraMap (UnitTate (Fin n) K) (UnitTate1 (UnitTate (Fin n) K))
      (((m ! : K)⁻¹) • (tateForwardDiff F hF)^[m] (tateX i)) *
    polyInTime (descPochhammer K m)

private lemma norm_poonenMahlerTerm_le [hp : Fact p.Prime]
    (hnorm : ∀ k : ℕ, k ≠ 0 → ‖(k : K)‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)))
    (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {c : ℝ} (hFc : ∀ i, ‖F i - tateX i‖ ≤ (p : ℝ) ^ (-c)) (i : Fin n) (m : ℕ) :
    ‖poonenMahlerTerm F hF i m‖ ≤ ((p : ℝ) ^ (-(c - 1 / ((p : ℝ) - 1)))) ^ m := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hfac_inv : ‖(m ! : K)⁻¹‖ ≤ (p : ℝ) ^ ((m : ℝ) / ((p : ℝ) - 1)) := by
    rw [norm_inv]
    exact (inv_anti₀ (Real.rpow_pos_of_pos hp0 _)
      (rpow_neg_div_le_norm_factorial_of_natCast_norm hnorm m)).trans_eq
        (by rw [← Real.rpow_neg hp0.le, neg_neg])
  have hdiff := norm_iterate_tateForwardDiff_le F hF (Real.rpow_pos_of_pos hp0 _).le hFc m (tateX i)
  rw [norm_tateX, mul_one] at hdiff
  let a : UnitTate (Fin n) K := ((m ! : K)⁻¹) • (tateForwardDiff F hF)^[m] (tateX i)
  have hconst : ‖algebraMap (UnitTate (Fin n) K) (UnitTate1 (UnitTate (Fin n) K)) a‖ = ‖a‖ := by
    rw [show algebraMap (UnitTate (Fin n) K) (UnitTate1 (UnitTate (Fin n) K)) a =
          ⟨PowerSeries.C a, PowerSeries.isRestricted_C 1 a⟩ from
        Subtype.ext (MvPowerSeries.coe_algebraMap_isRestrictedSubring a),
      TauCeti.PowerSeries.norm_C]
  calc ‖poonenMahlerTerm F hF i m‖ ≤ ‖a‖ * 1 := (norm_mul_le _ _).trans <| by
        rw [hconst]
        exact mul_le_mul_of_nonneg_left (norm_polyInTime_descPochhammer_le_one m) (norm_nonneg _)
    _ = ‖(m ! : K)⁻¹‖ * ‖(tateForwardDiff F hF)^[m] (tateX i)‖ := by rw [mul_one, norm_smul]
    _ ≤ (p : ℝ) ^ ((m : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) ^ (-c)) ^ m :=
        mul_le_mul hfac_inv hdiff (norm_nonneg _) (Real.rpow_pos_of_pos hp0 _).le
    _ = ((p : ℝ) ^ (-(c - 1 / ((p : ℝ) - 1)))) ^ m := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (-c)) m, ← Real.rpow_mul hp0.le,
          ← Real.rpow_add hp0, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; congr 1; ring

private lemma summable_poonenMahlerTerms [hp : Fact p.Prime]
    (hnorm : ∀ k : ℕ, k ≠ 0 → ‖(k : K)‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)))
    (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {c : ℝ} (hc : 1 / ((p : ℝ) - 1) < c) (hFc : ∀ i, ‖F i - tateX i‖ ≤ (p : ℝ) ^ (-c)) (i : Fin n) :
    Summable (poonenMahlerTerm F hF i) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hq1 : (p : ℝ) ^ (-(c - 1 / ((p : ℝ) - 1))) < 1 :=
    (Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)).trans_eq (Real.rpow_zero _)
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (norm_poonenMahlerTerm_le hnorm F hF hFc i)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos (zero_lt_one.trans hp1) _).le hq1)

/-- The univariate-over-Tate Mahler series
$\sum_{m \ge 0} \frac{\Delta_F^m(X_i)}{m!} t^{\underline{m}}$. -/
noncomputable def poonenIterSeries (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    (i : Fin n) : UnitTate1 (UnitTate (Fin n) K) :=
  ∑' m : ℕ, poonenMahlerTerm F hF i m

/-- **Poonen's $(n + 1)$-variable Mahler uniformization series** in
`Dynamics.UnitTate (Option (Fin n)) K`, where `none` is $t$ and `some j` is $X_j$. -/
noncomputable def poonenMahlerSeries (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    (i : Fin n) : UnitTate (Option (Fin n)) K :=
  (MvPowerSeries.restrictedOptionEquiv (R := K) (c := fun _ : Option (Fin n) ↦ (1 : ℝ))).symm
    (poonenIterSeries F hF i)

/-- The univariate orbit uniformization series $t \mapsto G_i(x, t) \in K\llbracket t\rrbracket$. -/
noncomputable def poonenOrbitSeries (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {x : Fin n → K} (hx : ∀ j, ‖x j‖ ≤ 1) (i : Fin n) : PowerSeries K :=
  PowerSeries.map (tateEvalAt hx) (poonenIterSeries F hF i : PowerSeries (UnitTate (Fin n) K))

private lemma isRestricted_map_tateEvalAt {x : Fin n → K} (hx : ∀ j, ‖x j‖ ≤ 1)
    (g : UnitTate1 (UnitTate (Fin n) K)) :
    (PowerSeries.map (tateEvalAt hx) (g : PowerSeries (UnitTate (Fin n) K))).IsRestricted 1 := by
  rw [PowerSeries.isRestricted_iff]
  refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((PowerSeries.isRestricted_iff 1 (g : PowerSeries (UnitTate (Fin n) K))).mp g.2)
  simpa only [PowerSeries.coeff_map, one_pow, mul_one] using norm_tateEvalAt_le hx _

private noncomputable def evalSliceHom {x : Fin n → K} (hx : ∀ j, ‖x j‖ ≤ 1) :
    UnitTate1 (UnitTate (Fin n) K) →+* UnitTate1 K where
  toFun g := ⟨PowerSeries.map (tateEvalAt hx) (g : PowerSeries (UnitTate (Fin n) K)),
    isRestricted_map_tateEvalAt hx g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private lemma norm_evalAt_evalSliceHom_le {x : Fin n → K} (hx : ∀ j, ‖x j‖ ≤ 1) {t : K}
    (ht : ‖t‖ ≤ 1) (g : UnitTate1 (UnitTate (Fin n) K)) :
    ‖PowerSeries.IsRestricted.evalAtHom K (c := (1 : ℝ)) ht (evalSliceHom hx g)‖ ≤ ‖g‖ := by
  rw [PowerSeries.IsRestricted.evalAtHom_apply]
  refine (PowerSeries.norm_evalAt_le_gaussNorm
    (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted (evalSliceHom hx g).2) ht).trans ?_
  rw [PowerSeries.gaussNorm_eq]
  refine Real.iSup_le (fun m ↦ ?_) (norm_nonneg g)
  simpa only [evalSliceHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_map,
    one_pow, mul_one] using (norm_tateEvalAt_le hx _).trans
      (by simpa only [one_pow, mul_one] using TauCeti.PowerSeries.norm_coeff_mul_pow_le g m)

private lemma evalAt_poonenOrbitSeries_nat [Fact p.Prime] [CharZero K]
    (hnorm : ∀ k : ℕ, k ≠ 0 → ‖(k : K)‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)))
    (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {c : ℝ} (hc : 1 / ((p : ℝ) - 1) < c) (hFc : ∀ i, ‖F i - tateX i‖ ≤ (p : ℝ) ^ (-c))
    {x : Fin n → K} (hx : ∀ j, ‖x j‖ ≤ 1) (i : Fin n) (k : ℕ) :
    (poonenOrbitSeries F hF hx i).evalAt (k : K) = ((tateEvalMap F)^[k] x) i := by
  have hk_norm : ‖(k : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K k
  let evT : UnitTate1 (UnitTate (Fin n) K) →+* K :=
    (PowerSeries.IsRestricted.evalAtHom K (c := (1 : ℝ)) hk_norm).comp (evalSliceHom hx)
  have hevT_cont : Continuous evT := AddMonoidHomClass.continuous_of_bound evT 1 fun g ↦ by
    rw [one_mul]; exact norm_evalAt_evalSliceHom_le hx hk_norm g
  have hsum := ((summable_poonenMahlerTerms hnorm F hF hc hFc i).hasSum).map evT hevT_cont
  rw [show (poonenOrbitSeries F hF hx i).evalAt (k : K) = evT (poonenIterSeries F hF i) by
    simp [evT, evalSliceHom, poonenOrbitSeries], poonenIterSeries, ← hsum.tsum_eq]
  have hterm : ∀ m : ℕ, evT (poonenMahlerTerm F hF i m) =
      (Nat.choose k m : K) * tateEvalAt hx ((tateForwardDiff F hF)^[m] (tateX i)) := fun m ↦ by
    rw [poonenMahlerTerm, map_mul]
    have h1 : evT (algebraMap (UnitTate (Fin n) K) (UnitTate1 (UnitTate (Fin n) K))
          (((m ! : K)⁻¹) • (tateForwardDiff F hF)^[m] (tateX i))) =
        (m ! : K)⁻¹ * tateEvalAt hx ((tateForwardDiff F hF)^[m] (tateX i)) := by
      simp only [evT, RingHom.comp_apply, PowerSeries.IsRestricted.evalAtHom_apply, evalSliceHom,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      change (PowerSeries.map (tateEvalAt hx)
        (PowerSeries.C (((m ! : K)⁻¹) • (tateForwardDiff F hF)^[m] (tateX i)))).evalAt (k : K) = _
      rw [PowerSeries.map_C, PowerSeries.evalAt_C, Algebra.algebraMap_self, RingHom.id_apply,
        tateEvalAt_smul]
    have h2 : evT (polyInTime (descPochhammer K m)) = (descPochhammer K m).eval (k : K) := by
      simp only [evT, RingHom.comp_apply, PowerSeries.IsRestricted.evalAtHom_apply, evalSliceHom,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, polyInTime,
        TauCeti.PowerSeries.coe_polynomialToRestricted, ← Polynomial.polynomial_map_coe]
      rw [Polynomial.map_map,
        show (tateEvalAt hx).comp (algebraMap K (UnitTate (Fin n) K)) = RingHom.id K from
          RingHom.ext fun a ↦ tateEvalAt_algebraMap hx a,
        Polynomial.map_id, PowerSeries.evalAt_coe, Polynomial.coe_aeval_eq_eval]
    rw [h1, h2, Nat.cast_choose_eq_descPochhammer_div (K := K) k m, div_eq_inv_mul]; ring
  simp_rw [Function.comp_apply, hterm]
  rw [tsum_eq_sum (s := Finset.range (k + 1))]
  · rw [iterate_tateEvalMap_eq_tateEvalAt_tateCompIter F hF hx k i,
      tateCompIter_eq_sum_choose_tateForwardDiff F hF k i, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (tateEvalAt_smul hx _ _).symm
  · intro m hm
    rw [Nat.choose_eq_zero_of_lt (not_lt.mp (Finset.mem_range.not.mp hm)), Nat.cast_zero, zero_mul]

/-- The Gauss norm of `Dynamics.poonenMahlerSeries F hF i` is at most $1$. -/
lemma norm_poonenMahlerSeries_le_one [hp : Fact p.Prime]
    (hnorm : ∀ k : ℕ, k ≠ 0 → ‖(k : K)‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)))
    (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {c : ℝ} (hc : 1 / ((p : ℝ) - 1) < c) (hFc : ∀ i, ‖F i - tateX i‖ ≤ (p : ℝ) ^ (-c))
    (i : Fin n) : ‖poonenMahlerSeries F hF i‖ ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hq1 : (p : ℝ) ^ (-(c - 1 / ((p : ℝ) - 1))) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)).trans_eq (Real.rpow_zero _)
  rw [← MvPowerSeries.norm_restrictedOptionEquiv (R := K) (c := fun _ : Option (Fin n) ↦ (1 : ℝ)),
    poonenMahlerSeries, AlgEquiv.apply_symm_apply]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun m ↦
    (norm_poonenMahlerTerm_le hnorm F hF hFc i m).trans
      (pow_le_one₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hp1) _).le hq1)

/-- Evaluating `Dynamics.poonenMahlerSeries F hF i` at `(x, t)` in $O_K^{n+1}$ (via `finSuccEquiv`)
agrees with evaluating `Dynamics.poonenOrbitSeries F hF hx i` at `t`. -/
lemma eval_poonenMahlerSeries_eq_evalAt_poonenOrbitSeries (F : Fin n → UnitTate (Fin n) K)
    (hF : ∀ i, ‖F i‖ ≤ 1) {x : Fin n → K} (hx : ∀ j, ‖x j‖ ≤ 1) {t : K} (ht : ‖t‖ ≤ 1)
    (i : Fin n) :
    MvPowerSeries.restrictedEval₂ (RingHom.id K) (Option.elim' t x ∘ finSuccEquiv n)
        (fun _ ↦ le_rfl)
        (fun j ↦ by dsimp; cases finSuccEquiv n j with | none => exact ht | some k => exact hx k)
        (MvPowerSeries.IsRestricted.renameAlgEquiv (finSuccEquiv n).symm
          (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (poonenMahlerSeries F hF i)) =
      (poonenOrbitSeries F hF hx i).evalAt t := by
  let pt : Fin (n + 1) → K := Option.elim' t x ∘ finSuccEquiv n
  have hpt : ∀ j, ‖pt j‖ ≤ 1 := fun j ↦ by
    dsimp [pt]; cases finSuccEquiv n j with | none => exact ht | some k => exact hx k
  let splitEquiv := MvPowerSeries.restrictedSplitEquiv (R := K)
    (c := fun _ : Option (Fin n) ↦ (1 : ℝ)) (finSuccEquiv n)
  let rhsHom : UnitTate (Fin (n + 1)) K →+* K :=
    ((PowerSeries.IsRestricted.evalAtHom K (c := (1 : ℝ)) ht).comp (evalSliceHom hx)).comp
      splitEquiv.toRingHom
  have hrhs_apply : ∀ f, rhsHom f =
      (PowerSeries.map (tateEvalAt hx)
        (splitEquiv f : PowerSeries (UnitTate (Fin n) K))).evalAt t := fun f ↦ by
    simp [rhsHom, evalSliceHom]
  have hrhs_cont : Continuous rhsHom :=
    AddMonoidHomClass.continuous_of_bound rhsHom 1 fun f ↦ by
      rw [one_mul]
      have hbound := norm_evalAt_evalSliceHom_le hx ht (splitEquiv f)
      rwa [MvPowerSeries.norm_restrictedSplitEquiv] at hbound
  have heq_hom : rhsHom = MvPowerSeries.restrictedEval₂ (RingHom.id K) pt (fun _ ↦ le_rfl) hpt := by
    refine MvPowerSeries.eq_restrictedEval₂ (RingHom.id K) pt (fun _ ↦ le_rfl) hpt
      rhsHom hrhs_cont (fun a ↦ ?_) (fun j ↦ ?_)
    · rw [hrhs_apply]
      have hcomm : splitEquiv (algebraMap K (UnitTate (Fin (n + 1)) K) a) =
          algebraMap (UnitTate (Fin n) K) (UnitTate1 (UnitTate (Fin n) K))
            (algebraMap K (UnitTate (Fin n) K) a) :=
        (splitEquiv.commutes a).trans (IsScalarTower.algebraMap_apply K (UnitTate (Fin n) K) _ a)
      rw [hcomm]; change (PowerSeries.map (tateEvalAt hx)
        (PowerSeries.C (algebraMap K (UnitTate (Fin n) K) a))).evalAt t = a
      rw [PowerSeries.map_C, tateEvalAt_algebraMap, PowerSeries.evalAt_C,
        Algebra.algebraMap_self, RingHom.id_apply]
    · rw [hrhs_apply]; dsimp [pt]
      cases h : finSuccEquiv n j with
      | none =>
        have hj : j = (finSuccEquiv n).symm none := (Equiv.eq_symm_apply _).mpr h; subst hj
        rw [MvPowerSeries.coe_restrictedSplitEquiv_X_none, PowerSeries.map_X, PowerSeries.evalAt_X]
        rfl
      | some k =>
        have hj : j = (finSuccEquiv n).symm (some k) := (Equiv.eq_symm_apply _).mpr h; subst hj
        rw [MvPowerSeries.coe_restrictedSplitEquiv_X_some, PowerSeries.map_C,
          PowerSeries.evalAt_C, Algebra.algebraMap_self, RingHom.id_apply]
        exact tateEvalAt_tateX hx k
  have hsplit_apply : splitEquiv
      (MvPowerSeries.IsRestricted.renameAlgEquiv (finSuccEquiv n).symm
        (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (poonenMahlerSeries F hF i)) =
      poonenIterSeries F hF i := by
    rw [MvPowerSeries.restrictedSplitEquiv_apply,
      show MvPowerSeries.IsRestricted.renameAlgEquiv (finSuccEquiv n)
          (fun _ : Option (Fin n) ↦ (1 : ℝ))
          (MvPowerSeries.IsRestricted.renameAlgEquiv (finSuccEquiv n).symm
            (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (poonenMahlerSeries F hF i)) =
          poonenMahlerSeries F hF i from
        Subtype.ext (by simp [MvPowerSeries.IsRestricted.coe_renameAlgEquiv]),
      poonenMahlerSeries, AlgEquiv.apply_symm_apply]
  rw [← DFunLike.congr_fun heq_hom _, hrhs_apply, hsplit_apply]; rfl

/-- **Poonen's Tate-algebra Mahler uniformization theorem.** If $\mathrm{char}(K) = 0$,
$\|m\| = p^{-v_p(m)}$ on positive integers, $\|F_i\| \le 1$, and $\|F_i - X_i\| \le p^{-c}$ with
$c > 1 / (p - 1)$, then `poonenMahlerSeries F hF` has Gauss norm $\le 1$, and every orbit slice
`poonenOrbitSeries F hF hx i` is restricted at radius $1$ and interpolates $(F^{[k]}(x))_i$. -/
theorem poonen_tate_mahler_uniformization [Fact p.Prime] [CharZero K]
    (hnorm : ∀ k : ℕ, k ≠ 0 → ‖(k : K)‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)))
    (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {c : ℝ} (hc : 1 / ((p : ℝ) - 1) < c) (hFc : ∀ i, ‖F i - tateX i‖ ≤ (p : ℝ) ^ (-c)) :
    (∀ i, ‖poonenMahlerSeries F hF i‖ ≤ 1) ∧
    (∀ (x : Fin n → K) (hx : ∀ j, ‖x j‖ ≤ 1) (i : Fin n),
      (poonenOrbitSeries F hF hx i).IsRestricted 1 ∧
      ∀ k : ℕ, (poonenOrbitSeries F hF hx i).evalAt (k : K) = ((tateEvalMap F)^[k] x) i) :=
  ⟨fun i ↦ norm_poonenMahlerSeries_le_one hnorm F hF hc hFc i,
   fun _ hx i ↦ ⟨isRestricted_map_tateEvalAt hx (poonenIterSeries F hF i),
     fun k ↦ evalAt_poonenOrbitSeries_nat hnorm F hF hc hFc hx i k⟩⟩

/-- **Bell's $p$-adic orbit uniformization corollary.** Over $\mathbb{Q}_p$ with $p \ge 3$,
$\|F_i\| \le 1$ and $\|F_i - X_i\| \le p^{-1}$ suffice for Mahler uniformization. -/
theorem bell_padic_orbit_uniformization [Fact p.Prime] (hp3 : 3 ≤ p)
    (F : Fin n → UnitTate (Fin n) ℚ_[p]) (hF : ∀ i, ‖F i‖ ≤ 1)
    (hFp : ∀ i, ‖F i - tateX i‖ ≤ (p : ℝ)⁻¹) :
    (∀ i, ‖poonenMahlerSeries F hF i‖ ≤ 1) ∧
    (∀ (x : Fin n → ℚ_[p]) (hx : ∀ j, ‖x j‖ ≤ 1) (i : Fin n),
      (poonenOrbitSeries F hF hx i).IsRestricted 1 ∧
      ∀ k : ℕ,
        (poonenOrbitSeries F hF hx i).evalAt (k : ℚ_[p]) = ((tateEvalMap F)^[k] x) i) := by
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hc : 1 / ((p : ℝ) - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact poonen_tate_mahler_uniformization (padic_natCast_norm_eq p) F hF hc
    fun i ↦ by simpa [Real.rpow_neg_one] using hFp i

end PadicFactorialAndPoonen

section CongruenceBoosting

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {n p : ℕ}

/-- **Congruence exponent boosting under $p$-fold iteration**:
$\|F_i - X_i\| \le p^{-c}$ ($c > 0$) implies $\|F^{[p]}_i - X_i\| \le p^{-\min(p c, c + 1)}$. -/
theorem norm_tateCompIter_prime_sub_X_le [hp : Fact p.Prime]
    (hnorm : ∀ k : ℕ, k ≠ 0 → ‖(k : K)‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)))
    (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) (hFc : ∀ i, ‖F i - tateX i‖ ≤ (p : ℝ) ^ (-c)) (i : Fin n) :
    ‖tateCompIter F hF p i - tateX i‖ ≤ (p : ℝ) ^ (-min ((p : ℝ) * c) (c + 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hδ0 : 0 ≤ (p : ℝ) ^ (-c) := (Real.rpow_pos_of_pos hp0 _).le
  have hδ1 : (p : ℝ) ^ (-c) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)).trans_eq (Real.rpow_zero _)
  have hnewton := tateCompIter_eq_sum_choose_tateForwardDiff F hF p i
  rw [Finset.sum_range_succ' _ p, Nat.choose_zero_right, Nat.cast_one, one_smul,
    Function.iterate_zero_apply] at hnewton
  rw [show tateCompIter F hF p i - tateX i = ∑ m ∈ Finset.range p,
      (Nat.choose p (m + 1) : K) • ((tateForwardDiff F hF)^[m + 1] (tateX i)) by
      rw [hnewton, add_sub_cancel_right]]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.rpow_pos_of_pos hp0 _).le fun m hm ↦ ?_
  have hdiff := norm_iterate_tateForwardDiff_le F hF hδ0 hFc (m + 1) (tateX i)
  rw [norm_tateX, mul_one] at hdiff
  by_cases hmp : m + 1 = p
  · rw [hmp, Nat.choose_self, Nat.cast_one, one_smul]
    calc _ ≤ ((p : ℝ) ^ (-c)) ^ p := hmp ▸ hdiff
      _ = (p : ℝ) ^ (-((p : ℝ) * c)) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ (-c)) p, ← Real.rpow_mul hp0.le]; congr 1; ring
      _ ≤ (p : ℝ) ^ (-min ((p : ℝ) * c) (c + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg (min_le_left _ _))
  · have hm1_lt : m + 1 < p := lt_of_le_of_ne (Nat.succ_le_of_lt (Finset.mem_range.mp hm)) hmp
    have hch_ne : Nat.choose p (m + 1) ≠ 0 := (Nat.choose_pos hm1_lt.le).ne'
    have hval_ge : (1 : ℕ) ≤ padicValNat p (Nat.choose p (m + 1)) := by
      rw [Nat.padicValNat_def]
      exact one_le_multiplicity_of_dvd hch_ne
        (Nat.Prime.dvd_choose_self hp.out (Nat.succ_ne_zero m) hm1_lt)
    have hch_norm : ‖(Nat.choose p (m + 1) : K)‖ ≤ (p : ℝ) ^ (-(1 : ℝ)) := by
      rw [hnorm _ hch_ne, ← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
      have hge : (1 : ℝ) ≤ (padicValNat p (Nat.choose p (m + 1)) : ℝ) := by exact_mod_cast hval_ge
      simp only [Int.cast_neg, Int.cast_natCast]; linarith
    have hpow_le : ((p : ℝ) ^ (-c)) ^ (m + 1) ≤ (p : ℝ) ^ (-c) := by
      rw [pow_succ']; exact mul_le_of_le_one_right hδ0 (pow_le_one₀ hδ0 hδ1)
    calc _ = ‖(Nat.choose p (m + 1) : K)‖ * ‖(tateForwardDiff F hF)^[m + 1] (tateX i)‖ :=
            norm_smul _ _
      _ ≤ (p : ℝ) ^ (-(1 : ℝ)) * (p : ℝ) ^ (-c) :=
          mul_le_mul hch_norm (hdiff.trans hpow_le) (norm_nonneg _) (Real.rpow_pos_of_pos hp0 _).le
      _ = (p : ℝ) ^ (-(c + 1)) := by rw [← Real.rpow_add hp0]; congr 1; ring
      _ ≤ (p : ℝ) ^ (-min ((p : ℝ) * c) (c + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg (min_le_right _ _))

/-- Iterating $p$-fold congruence boosting raises any $c > 0$ strictly above $1 / (p - 1)$. -/
theorem exists_pow_iterate_congruence_gt_inv_sub_one [hp : Fact p.Prime]
    (hnorm : ∀ k : ℕ, k ≠ 0 → ‖(k : K)‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)))
    (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) (hFc : ∀ i, ‖F i - tateX i‖ ≤ (p : ℝ) ^ (-c)) :
    ∃ r : ℕ, ∃ c' : ℝ, 1 / ((p : ℝ) - 1) < c' ∧
      ∀ i, ‖tateCompIter F hF (p ^ r) i - tateX i‖ ≤ (p : ℝ) ^ (-c') := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp1 : (1 : ℝ) < p := by linarith
  have hstep_seq : ∀ r : ℕ, ∃ c_r : ℝ, 0 < c_r ∧ min ((p : ℝ) ^ r * c) (c + 1) ≤ c_r ∧
      ∀ i, ‖tateCompIter F hF (p ^ r) i - tateX i‖ ≤ (p : ℝ) ^ (-c_r) := by
    intro r; induction r with
    | zero => exact ⟨c, hc, by simp, by simpa using hFc⟩
    | succ r ih =>
      obtain ⟨c_r, hcr_pos, hcr_ge, hFr⟩ := ih
      let G := tateCompIter F hF (p ^ r)
      have hG : ∀ i, ‖G i‖ ≤ 1 := norm_tateCompIter_le_one F hF (p ^ r)
      have hboost := norm_tateCompIter_prime_sub_X_le hnorm G hG hcr_pos hFr
      rw [show tateCompIter G hG p = tateCompIter F hF (p ^ (r + 1)) by
        rw [tateCompIter_tateCompIter, pow_succ]] at hboost
      refine ⟨min ((p : ℝ) * c_r) (c_r + 1),
        lt_min (mul_pos (by linarith) hcr_pos) (by linarith), ?_, hboost⟩
      rcases le_total ((p : ℝ) ^ r * c) (c + 1) with hle | hle
      · rw [min_eq_left hle] at hcr_ge
        have hge_c : c ≤ c_r := le_trans (le_mul_of_one_le_left hc.le (one_le_pow₀ hp1.le)) hcr_ge
        refine le_min ?_ ((min_le_right _ _).trans (by linarith))
        calc min ((p : ℝ) ^ (r + 1) * c) (c + 1) ≤ (p : ℝ) ^ (r + 1) * c := min_le_left _ _
          _ = (p : ℝ) * ((p : ℝ) ^ r * c) := by rw [pow_succ]; ring
          _ ≤ (p : ℝ) * c_r := mul_le_mul_of_nonneg_left hcr_ge (by linarith)
      · rw [min_eq_right hle] at hcr_ge
        exact le_min
          ((min_le_right _ _).trans (hcr_ge.trans (le_mul_of_one_le_left hcr_pos.le hp1.le)))
          ((min_le_right _ _).trans (by linarith))
  have htarget : 1 / ((p : ℝ) - 1) < c + 1 := by
    have hinv : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  obtain ⟨r, hr⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hp1).atTop_mul_const hc).eventually
    (Filter.eventually_gt_atTop (c + 1))).exists
  obtain ⟨c_r, -, hge, hFr⟩ := hstep_seq r
  rw [min_eq_right hr.le] at hge
  exact ⟨r, c_r, htarget.trans_le hge, hFr⟩

/-- **Eventual Poonen uniformization from any positive congruence exponent.** -/
theorem exists_pow_poonen_tate_mahler_uniformization [Fact p.Prime] [CharZero K]
    (hnorm : ∀ k : ℕ, k ≠ 0 → ‖(k : K)‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)))
    (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) (hFc : ∀ i, ‖F i - tateX i‖ ≤ (p : ℝ) ^ (-c)) :
    ∃ r : ℕ,
      let G := tateCompIter F hF (p ^ r)
      let hG := norm_tateCompIter_le_one F hF (p ^ r)
      (∀ i, ‖poonenMahlerSeries G hG i‖ ≤ 1) ∧
      (∀ (x : Fin n → K) (hx : ∀ j, ‖x j‖ ≤ 1) (i : Fin n),
        (poonenOrbitSeries G hG hx i).IsRestricted 1 ∧
        ∀ k : ℕ, (poonenOrbitSeries G hG hx i).evalAt (k : K) =
          ((tateEvalMap F)^[p ^ r * k] x) i) := by
  obtain ⟨r, c', hc', hFr⟩ := exists_pow_iterate_congruence_gt_inv_sub_one hnorm F hF hc hFc
  let G := tateCompIter F hF (p ^ r)
  have hG : ∀ i, ‖G i‖ ≤ 1 := norm_tateCompIter_le_one F hF (p ^ r)
  obtain ⟨hnormG, horbit⟩ := poonen_tate_mahler_uniformization hnorm G hG hc' hFr
  refine ⟨r, hnormG, fun x hx i ↦ ⟨(horbit x hx i).1, fun k ↦ ?_⟩⟩
  rw [(horbit x hx i).2 k, iterate_tateEvalMap_eq_tateEvalAt_tateCompIter G hG hx k i,
    tateCompIter_tateCompIter, iterate_tateEvalMap_eq_tateEvalAt_tateCompIter F hF hx]

end CongruenceBoosting

section StrassmannDynamics

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {n p l : ℕ}

private lemma polynomial_compose_restricted (P : MvPolynomial (Fin n) K) (g : Fin n → PowerSeries K)
    (hg : ∀ i, (g i).IsRestricted 1) :
    (MvPolynomial.eval₂ (PowerSeries.C (R := K)) g P).IsRestricted 1 ∧
    ∀ t : K, ‖t‖ ≤ 1 →
      (MvPolynomial.eval₂ (PowerSeries.C (R := K)) g P).evalAt t =
        MvPolynomial.eval (fun i ↦ (g i).evalAt t) P := by
  let gSub : Fin n → UnitTate1 K := fun i ↦ ⟨g i, hg i⟩
  let fSub : UnitTate1 K := MvPolynomial.eval₂ (algebraMap K (UnitTate1 K)) gSub P
  have hval : (fSub : PowerSeries K) = MvPolynomial.eval₂ (PowerSeries.C (R := K)) g P := by
    have hmap := MvPolynomial.hom_eval₂ P (algebraMap K (UnitTate1 K)) (UnitTate1 K).subtype gSub
    rwa [show (UnitTate1 K).subtype.comp (algebraMap K (UnitTate1 K)) = PowerSeries.C from
      RingHom.ext fun _ ↦ rfl] at hmap
  refine ⟨hval ▸ fSub.2, fun t ht ↦ ?_⟩
  rw [← hval]
  have hhom := MvPolynomial.hom_eval₂ P (algebraMap K (UnitTate1 K))
    (PowerSeries.IsRestricted.evalAtHom K (c := (1 : ℝ)) ht) gSub
  rw [show (PowerSeries.IsRestricted.evalAtHom K (c := (1 : ℝ)) ht).comp
    (algebraMap K (UnitTate1 K)) = RingHom.id K from
      RingHom.ext fun a ↦ by simp [PowerSeries.IsRestricted.evalAtHom_apply]] at hhom
  simpa only [fSub, gSub, PowerSeries.IsRestricted.evalAtHom_apply, MvPolynomial.eval,
    MvPolynomial.coe_eval₂Hom] using hhom

/-- **Strassmann dynamical dichotomy on a uniformized polydisc.**
For any Poonen-uniformized $F$, $x \in O_K^n$, and $P \in K[X_0, \dots, X_{n-1}]$,
$\{k \in \mathbb{N} \mid P(F^{[k]}(x)) = 0\}$ is either finite or all of $\mathbb{N}$. -/
theorem finite_or_univ_eval_tateEvalMap_eq_zero [Fact p.Prime] [CharZero K]
    (hnorm : ∀ k : ℕ, k ≠ 0 → ‖(k : K)‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)))
    (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {c : ℝ} (hc : 1 / ((p : ℝ) - 1) < c) (hFc : ∀ i, ‖F i - tateX i‖ ≤ (p : ℝ) ^ (-c))
    {x : Fin n → K} (hx : ∀ j, ‖x j‖ ≤ 1) (P : MvPolynomial (Fin n) K) :
    {k : ℕ | MvPolynomial.eval ((tateEvalMap F)^[k] x) P = 0}.Finite ∨
      {k : ℕ | MvPolynomial.eval ((tateEvalMap F)^[k] x) P = 0} = Set.univ := by
  let g : Fin n → PowerSeries K := fun i ↦ poonenOrbitSeries F hF hx i
  have hg_eval : ∀ k : ℕ, (fun i ↦ (g i).evalAt (k : K)) = (tateEvalMap F)^[k] x := fun k ↦
    funext fun i ↦ evalAt_poonenOrbitSeries_nat hnorm F hF hc hFc hx i k
  obtain ⟨hf_res, hf_eval⟩ := polynomial_compose_restricted P g
    (fun i ↦ isRestricted_map_tateEvalAt hx (poonenIterSeries F hF i))
  set f : PowerSeries K := MvPolynomial.eval₂ (PowerSeries.C (R := K)) g P
  by_cases hf0 : f = 0
  · right; ext k; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [← hg_eval k, ← hf_eval (k : K) (IsUltrametricDist.norm_natCast_le_one K k), hf0,
      PowerSeries.evalAt_zero]
  · left
    have hfin := hf_res.finite_setOf_norm_le_and_evalAt_eq_zero (L := K) hf0
    have hpre : (Nat.cast : ℕ → K) ⁻¹' {t : K | ‖t‖ ≤ 1 ∧ f.evalAt t = 0} =
        {k : ℕ | MvPolynomial.eval ((tateEvalMap F)^[k] x) P = 0} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        IsUltrametricDist.norm_natCast_le_one K k, true_and]
      rw [hf_eval (k : K) (IsUltrametricDist.norm_natCast_le_one K k), hg_eval k]
    rw [← hpre]; exact hfin.preimage Nat.cast_injective.injOn

private lemma iterate_mul_eq_tateEvalMap {Φ : (Fin n → K) → (Fin n → K)}
    (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    (hΦ : ∀ y : Fin n → K, (∀ j, ‖y j‖ ≤ 1) → Φ^[l] y = tateEvalMap F y)
    {x : Fin n → K} (hx : ∀ j, ‖x j‖ ≤ 1) (k : ℕ) : Φ^[l * k] x = (tateEvalMap F)^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, Function.iterate_succ_apply', ih]
    exact hΦ _ (norm_iterate_tateEvalMap_le_one F hF hx k)

/-- **Rigidity of finite orbits under Poonen uniformization.**
If $\Phi^{[l]}$ is uniformized on $O_K^n$ by a Poonen Tate endomorphism $F$ and $x \in O_K^n$ has
finite forward orbit under $\Phi$, then $\Phi^{[l]}(x) = x$. -/
theorem iterate_eq_self_of_finite_orbit_tateUniformized [Fact p.Prime] [CharZero K]
    (hnorm : ∀ k : ℕ, k ≠ 0 → ‖(k : K)‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)))
    {Φ : (Fin n → K) → (Fin n → K)} (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {c : ℝ} (hc : 1 / ((p : ℝ) - 1) < c) (hFc : ∀ i, ‖F i - tateX i‖ ≤ (p : ℝ) ^ (-c))
    (hΦ : ∀ y : Fin n → K, (∀ j, ‖y j‖ ≤ 1) → Φ^[l] y = tateEvalMap F y)
    {x : Fin n → K} (hx : ∀ j, ‖x j‖ ≤ 1) (hfin : (Set.range fun m : ℕ ↦ Φ^[m] x).Finite) :
    Φ^[l] x = x := by
  have hsub_fin : (Set.range fun k : ℕ ↦ (tateEvalMap F)^[k] x).Finite :=
    hfin.subset fun _ ⟨k, hk⟩ ↦ ⟨l * k, (iterate_mul_eq_tateEvalMap F hF hΦ hx k).trans hk⟩
  have hex_inf : ∃ y, {k : ℕ | (tateEvalMap F)^[k] x = y}.Infinite := by
    by_contra hall; push Not at hall
    exact Set.infinite_univ <| (hsub_fin.biUnion fun y _ ↦ hall y).subset fun k _ ↦
      Set.mem_biUnion ⟨k, rfl⟩ rfl
  obtain ⟨y, hy_inf⟩ := hex_inf
  have hall : ∀ k : ℕ, (tateEvalMap F)^[k] x = y := fun k ↦ funext fun i ↦ by
    let P : MvPolynomial (Fin n) K := MvPolynomial.X i - MvPolynomial.C (y i)
    rcases finite_or_univ_eval_tateEvalMap_eq_zero hnorm F hF hc hFc hx P with hPfin | hPuniv
    · exact False.elim <| hy_inf <| hPfin.subset fun m hm ↦ by
        rw [Set.mem_ofPred_eq] at hm ⊢; simp [P, hm]
    · have hk_mem : k ∈ {m : ℕ | MvPolynomial.eval ((tateEvalMap F)^[m] x) P = 0} := by
        rw [hPuniv]; trivial
      simpa [P, sub_eq_zero] using hk_mem
  rw [hΦ x hx, show tateEvalMap F x = y by simpa using hall 1, show x = y by simpa using hall 0]

/-- **Periodic subvariety propagation under Poonen uniformization.**
If $\Phi^{[l]}$ coincides with a Poonen-uniformized Tate map $F$ on $O_K^n$, $l \mid N$ with
$N > 0$, and $P(\Phi^{[N m]}(x)) = 0$ for infinitely many $m \in \mathbb{N}$, then
$P(\Phi^{[l k]}(x)) = 0$ for all $k \in \mathbb{N}$. -/
theorem eval_iterate_eq_zero_of_periodic_subvariety_tateUniformized {N : ℕ} [Fact p.Prime]
    [CharZero K] (hnorm : ∀ k : ℕ, k ≠ 0 → ‖(k : K)‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)))
    {Φ : (Fin n → K) → (Fin n → K)} (F : Fin n → UnitTate (Fin n) K) (hF : ∀ i, ‖F i‖ ≤ 1)
    {c : ℝ} (hc : 1 / ((p : ℝ) - 1) < c) (hFc : ∀ i, ‖F i - tateX i‖ ≤ (p : ℝ) ^ (-c))
    (hΦ : ∀ y : Fin n → K, (∀ j, ‖y j‖ ≤ 1) → Φ^[l] y = tateEvalMap F y)
    (hN : 0 < N) (hlN : l ∣ N) {x : Fin n → K} (hx : ∀ j, ‖x j‖ ≤ 1)
    (P : MvPolynomial (Fin n) K)
    (hinf : {m : ℕ | MvPolynomial.eval (Φ^[N * m] x) P = 0}.Infinite) :
    ∀ k : ℕ, MvPolynomial.eval (Φ^[l * k] x) P = 0 := by
  obtain ⟨q, rfl⟩ := hlN
  have hinf_F : {k : ℕ | MvPolynomial.eval ((tateEvalMap F)^[k] x) P = 0}.Infinite := by
    have hinj : Function.Injective (fun m : ℕ ↦ q * m) :=
      fun _ _ hab ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_left hN) hab
    refine (hinf.image hinj.injOn).mono ?_
    rintro _ ⟨m, hm, rfl⟩
    rw [Set.mem_ofPred_eq, ← iterate_mul_eq_tateEvalMap F hF hΦ hx (q * m), ← mul_assoc]; exact hm
  rcases finite_or_univ_eval_tateEvalMap_eq_zero hnorm F hF hc hFc hx P with hPfin | hPuniv
  · exact False.elim (hinf_F hPfin)
  · intro k
    have hk_mem : k ∈ {m : ℕ | MvPolynomial.eval ((tateEvalMap F)^[m] x) P = 0} := by
      rw [hPuniv]; trivial
    rw [iterate_mul_eq_tateEvalMap F hF hΦ hx k]; exact hk_mem

end StrassmannDynamics

section Witnesses

/-- Concrete nonlinear unit-radius Tate map $F(X) = X + 3 + 3 X^2$ over $\mathbb{Q}_3$. -/
noncomputable def padicThreeNonlinearTateMap : Fin 1 → UnitTate (Fin 1) ℚ_[3] :=
  fun _ ↦ tateX 0 + algebraMap ℚ_[3] (UnitTate (Fin 1) ℚ_[3]) 3 +
    algebraMap ℚ_[3] (UnitTate (Fin 1) ℚ_[3]) 3 * tateX 0 ^ 2

private lemma norm_three_padicThree : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := Padic.norm_natCast_eq_zpow (p := 3) (m := 3) (by decide)
  rw [Nat.padicValNat_def, Nat.multiplicity_self (by decide)] at h; simpa using h

/-- `padicThreeNonlinearTateMap` lies in the closed unit ball of `UnitTate (Fin 1) ℚ_[3]`. -/
lemma norm_padicThreeNonlinearTateMap_le_one :
    ∀ i : Fin 1, ‖padicThreeNonlinearTateMap i‖ ≤ 1 := fun _ ↦ by
  rw [padicThreeNonlinearTateMap]
  have h3a : ‖algebraMap ℚ_[3] (UnitTate (Fin 1) ℚ_[3]) 3‖ ≤ 1 := by
    rw [MvPowerSeries.norm_algebraMap_isRestrictedSubring, norm_three_padicThree]; norm_num
  have h3X2 : ‖algebraMap ℚ_[3] (UnitTate (Fin 1) ℚ_[3]) 3 * tateX 0 ^ 2‖ ≤ 1 :=
    (norm_mul_le _ _).trans <| by
      simpa using mul_le_mul h3a ((norm_pow_le (tateX (K := ℚ_[3]) (0 : Fin 1)) 2).trans (by simp))
        (norm_nonneg _) zero_le_one
  exact (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) h3a)) h3X2

/-- `padicThreeNonlinearTateMap` is congruent to the identity modulo $3$. -/
lemma norm_padicThreeNonlinearTateMap_sub_X_le :
    ∀ i : Fin 1, ‖padicThreeNonlinearTateMap i - tateX i‖ ≤ (3 : ℝ)⁻¹ := fun i ↦ by
  rw [Fin.eq_zero i, padicThreeNonlinearTateMap,
    show tateX (K := ℚ_[3]) (0 : Fin 1) + algebraMap ℚ_[3] (UnitTate (Fin 1) ℚ_[3]) 3 +
        algebraMap ℚ_[3] (UnitTate (Fin 1) ℚ_[3]) 3 * tateX 0 ^ 2 - tateX 0 =
      algebraMap ℚ_[3] (UnitTate (Fin 1) ℚ_[3]) 3 * (1 + tateX 0 ^ 2) by ring]
  have h3a : ‖algebraMap ℚ_[3] (UnitTate (Fin 1) ℚ_[3]) 3‖ = (3 : ℝ)⁻¹ := by
    rw [MvPowerSeries.norm_algebraMap_isRestrictedSubring, norm_three_padicThree]
  have h1X2 : ‖(1 : UnitTate (Fin 1) ℚ_[3]) + tateX 0 ^ 2‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans <|
      max_le (by simp) ((norm_pow_le _ 2).trans (by simp))
  exact (norm_mul_le _ _).trans <| by
    simpa [h3a] using mul_le_mul h3a.le h1X2 (norm_nonneg _) (by positivity)

private lemma padicThree_orbit_eval (k : ℕ) :
    (poonenOrbitSeries padicThreeNonlinearTateMap norm_padicThreeNonlinearTateMap_le_one
      (x := fun _ ↦ (0 : ℚ_[3])) (fun _ ↦ by simp) 0).evalAt (k : ℚ_[3]) =
      ((tateEvalMap padicThreeNonlinearTateMap)^[k] (fun _ ↦ (0 : ℚ_[3]))) 0 :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  ((bell_padic_orbit_uniformization (p := 3) (by decide) padicThreeNonlinearTateMap
    norm_padicThreeNonlinearTateMap_le_one norm_padicThreeNonlinearTateMap_sub_X_le).2
    (fun _ ↦ 0) (fun _ ↦ by simp) 0).2 k

/-- At $k = 0$, the Poonen–Bell orbit series of $F(X) = X + 3 + 3 X^2$ at $0$ evaluates to $0$. -/
theorem padicThreeNonlinearTateMap_eval_zero :
    (poonenOrbitSeries padicThreeNonlinearTateMap norm_padicThreeNonlinearTateMap_le_one
      (x := fun _ ↦ (0 : ℚ_[3])) (fun _ ↦ by simp) 0).evalAt (0 : ℚ_[3]) = 0 := by
  simpa using padicThree_orbit_eval 0

/-- At $k = 1$, the Poonen–Bell orbit series of $F(X) = X + 3 + 3 X^2$ at $0$ evaluates to $3$. -/
theorem padicThreeNonlinearTateMap_eval_one :
    (poonenOrbitSeries padicThreeNonlinearTateMap norm_padicThreeNonlinearTateMap_le_one
      (x := fun _ ↦ (0 : ℚ_[3])) (fun _ ↦ by simp) 0).evalAt (1 : ℚ_[3]) = 3 := by
  have h1 := padicThree_orbit_eval 1; simp only [Nat.cast_one, Function.iterate_one] at h1
  rw [h1, tateEvalMap_apply_of_norm_le_one _ (fun _ ↦ by simp) 0]; simp [padicThreeNonlinearTateMap]

/-- At $k = 2$, the Poonen–Bell orbit series of $F(X) = X + 3 + 3 X^2$ at $0$ evaluates to $33$. -/
theorem padicThreeNonlinearTateMap_eval_two :
    (poonenOrbitSeries padicThreeNonlinearTateMap norm_padicThreeNonlinearTateMap_le_one
      (x := fun _ ↦ (0 : ℚ_[3])) (fun _ ↦ by simp) 0).evalAt (2 : ℚ_[3]) = 33 := by
  have hstep1 : tateEvalMap padicThreeNonlinearTateMap (fun _ ↦ (0 : ℚ_[3])) = fun _ ↦ 3 :=
    funext fun i ↦ by
      rw [Fin.eq_zero i, tateEvalMap_apply_of_norm_le_one _ (fun _ ↦ by simp) 0]
      simp [padicThreeNonlinearTateMap]
  have h3_le : ∀ _ : Fin 1, ‖(3 : ℚ_[3])‖ ≤ 1 := fun _ ↦ by rw [norm_three_padicThree]; norm_num
  rw [show (2 : ℚ_[3]) = ((2 : ℕ) : ℚ_[3]) by norm_num, padicThree_orbit_eval 2,
    Function.iterate_succ_apply, Function.iterate_one, hstep1,
    tateEvalMap_apply_of_norm_le_one _ h3_le 0]
  simp only [padicThreeNonlinearTateMap, map_add, map_mul, map_pow, tateEvalAt_tateX,
    tateEvalAt_algebraMap]; norm_num

/-- **Sharpness witness at $p = 2$.** Exponent $c = 1$ fails $c > 1 / (2 - 1) = 1$, whereas a
single $2$-fold boost gives $\min(2 \cdot 1, 1 + 1) = 2 > 1 / (2 - 1)$. -/
theorem sharpness_prime_two_exponent_one :
    ¬ (1 / ((2 : ℝ) - 1) < (1 : ℝ)) ∧ 1 / ((2 : ℝ) - 1) < min ((2 : ℝ) * 1) ((1 : ℝ) + 1) := by
  norm_num
end Witnesses
end Dynamics
