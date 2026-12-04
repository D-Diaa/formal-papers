module

public import PaperLib.Analysis.Convex.LpStrongConvex
public import PaperLib.Analysis.Holder.IntervalHolder
public import PaperLib.Data.Finset.MultiIndexOrder
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Higher-Order Kernels, Moments, Rescaling, and Hölder Bias Bounds

This module develops multi-index coordinate partial differentiation, the multivariate Taylor
theorem with integral remainder, and higher-order multivariate smoothing kernels on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms (`0` `sorry`, `0` custom axioms):

1. `ProbabilityTheory.iteratedCoordDeriv`, `ProbabilityTheory.contDiffAt_iteratedCoordDeriv`,
   `ProbabilityTheory.iteratedFDeriv_apply_self`, `ProbabilityTheory.taylor_integral_multiIndex`,
   and `ProbabilityTheory.taylor_integral_multiIndex_real`: iterated coordinate derivatives,
   regularity reduction, multi-index Fréchet derivative expansion, and Taylor remainder formula.
2. `ProbabilityTheory.IsMultivariateKernel`, `ProbabilityTheory.IsHigherOrderKernel`,
   `ProbabilityTheory.rescaledMvKernel`, `ProbabilityTheory.mvKernelAbsMoment`, and
   `ProbabilityTheory.mvKernelSqNorm`: multivariate kernels of order $\ell$, bandwidth rescaling,
   and $L^t$/$L^2$ kernel moments.
3. `ProbabilityTheory.abs_integral_mul_sub_le_of_isHigherOrderKernel`: deterministic
   $(\beta, L)$-Hölder convolution bias estimate for kernels of order $\ell \ge \lceil \beta
   \rceil$.
4. `ProbabilityTheory.epanechnikovProd2D`: explicit $d = 2$ product Epanechnikov order-$2$ witness.

Pairs 1-to-1.
-/

public section

open Filter Finset MeasureTheory
open scoped BigOperators ContDiff ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Iterated Coordinate Derivatives and Multi-Index Taylor Integral Remainder -/

section MultiIndexTaylor

private noncomputable def coordDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

private lemma coordDeriv_congr_nhds {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (h : f =ᶠ[𝓝 x] g) :
    coordDeriv i f x = coordDeriv i g x := by
  simp only [coordDeriv, h.fderiv_eq]

private lemma contDiffAt_coordDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ n f x) (hm : m + 1 ≤ n) (i : Fin d) :
    ContDiffAt ℝ m (coordDeriv i f) x := by
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] F) →L[ℝ] F :=
    ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))
  exact ev.contDiff.contDiffAt.comp x (hf.fderiv_right hm)

private lemma coordDeriv_comm {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    coordDeriv i (coordDeriv j f) x = coordDeriv j (coordDeriv i f) x := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : ∀ a b : Fin d, coordDeriv a (coordDeriv b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    rw [coordDeriv, show coordDeriv b f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single b 1) from rfl,
      fderiv_clm_apply hf' (differentiableAt_const _)]
    simp
  rw [h1 i j, h1 j i, (hf.isSymmSndFDerivAt (by simp)).eq]

private noncomputable def foldrCoordDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin d)) (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F) :
    EuclideanSpace ℝ (Fin d) → F :=
  l.foldr (fun i g ↦ (coordDeriv i)^[α i] g) f

private lemma foldrCoordDeriv_nil {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F) :
    foldrCoordDeriv [] α f = f := rfl

private lemma foldrCoordDeriv_cons {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin d) (ls : List (Fin d)) (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F) :
    foldrCoordDeriv (j :: ls) α f = (coordDeriv j)^[α j] (foldrCoordDeriv ls α f) := rfl

private lemma foldrCoordDeriv_congr_of_notMem {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : List (Fin d)} {α β : MultiIndex d} (h : ∀ i ∈ l, α i = β i)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    foldrCoordDeriv l α f = foldrCoordDeriv l β f := by
  induction l with
  | nil => rfl
  | cons j ls ih =>
    rw [foldrCoordDeriv_cons, foldrCoordDeriv_cons, h j (by simp),
      ih fun i hi ↦ h i (by simp [hi])]

private lemma contDiffAt_iterate_coordDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ n f x)
    (hm : m + (k : ℕ) ≤ n) (i : Fin d) :
    ContDiffAt ℝ m ((coordDeriv i)^[k] f) x := by
  induction k generalizing m with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, Nat.cast_zero, add_zero] using hf.of_le hm
  | succ k ih =>
    rw [Function.iterate_succ']
    have hm1 : (m + 1) + (k : ℕ) ≤ n := by
      have hk1 : ((k + 1 : ℕ) : WithTop ℕ∞) = 1 + (k : ℕ) := by
        rw [Nat.cast_add, Nat.cast_one, add_comm]
      rwa [hk1, ← add_assoc] at hm
    exact contDiffAt_coordDeriv (ih hm1) le_rfl i

private lemma contDiffAt_foldrCoordDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin d)) (α : MultiIndex d) {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ n f x) (hm : m + ((l.map α).sum : ℕ) ≤ n) :
    ContDiffAt ℝ m (foldrCoordDeriv l α f) x := by
  induction l generalizing m with
  | nil =>
    simpa [foldrCoordDeriv_nil] using hf.of_le hm
  | cons j ls ih =>
    rw [foldrCoordDeriv_cons]
    have hm' : (m + (α j : ℕ)) + ((ls.map α).sum : ℕ) ≤ n := by
      refine le_trans ?_ hm
      rw [add_assoc, List.map_cons, List.sum_cons, Nat.cast_add]
    exact contDiffAt_iterate_coordDeriv (α j) (ih hm') le_rfl j

private lemma iterate_coordDeriv_congr_nhds {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (k : ℕ) {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) :
    (coordDeriv i)^[k] f =ᶠ[𝓝 x] (coordDeriv i)^[k] g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ', Function.comp_apply]
    filter_upwards [ih.eventually_nhds] with y hy
    exact coordDeriv_congr_nhds i hy

private lemma coordDeriv_comm_iterate {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i j : Fin d) (k : ℕ) {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f x) :
    coordDeriv i ((coordDeriv j)^[k] f) x = (coordDeriv j)^[k] (coordDeriv i f) x := by
  induction k generalizing f x with
  | zero => rfl
  | succ k ih =>
    have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ((k + 2 : ℕ) : WithTop ℕ∞) f y :=
      hf.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))
    have hcomm_inner : coordDeriv i ((coordDeriv j)^[k] f) =ᶠ[𝓝 x]
        (coordDeriv j)^[k] (coordDeriv i f) := by
      filter_upwards [hev] with y hy
      exact ih (hy.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr (Nat.le_succ (k + 1))))
    rw [Function.iterate_succ', Function.comp_apply]
    have h2 : ContDiffAt ℝ 2 ((coordDeriv j)^[k] f) x := by
      refine contDiffAt_iterate_coordDeriv k hf ?_ j
      have hle : ((2 + k : ℕ) : WithTop ℕ∞) ≤ ((k + 1 + 1 : ℕ) : WithTop ℕ∞) :=
        Nat.cast_le.mpr (by omega)
      simpa [Nat.cast_add] using hle
    rw [coordDeriv_comm h2 i j, coordDeriv_congr_nhds j hcomm_inner]
    rfl

private lemma foldrCoordDeriv_add_single {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin d)) (hl : l.Nodup) (α : MultiIndex d) {i : Fin d} (hi : i ∈ l)
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (((l.map α).sum + 1 : ℕ) : WithTop ℕ∞) f x) :
    foldrCoordDeriv l (α + Pi.single i 1) f x = coordDeriv i (foldrCoordDeriv l α f) x := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j ls ih =>
    rw [List.nodup_cons] at hl
    rw [foldrCoordDeriv_cons, foldrCoordDeriv_cons]
    by_cases hji : j = i
    · subst hji
      have hcongr : foldrCoordDeriv ls (α + Pi.single j 1) f = foldrCoordDeriv ls α f := by
        refine foldrCoordDeriv_congr_of_notMem (fun r hr ↦ ?_) f
        have hne : r ≠ j := fun h ↦ hl.1 (h ▸ hr)
        simp [hne]
      rw [hcongr, Pi.add_apply, Pi.single_eq_same, Function.iterate_succ_apply']
    · have hils : i ∈ ls := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      have hj_eq : (α + (Pi.single i 1 : MultiIndex d)) j = α j := by
        rw [Pi.add_apply, Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hji), add_zero]
      rw [hj_eq]
      have hev : ∀ᶠ y in 𝓝 x,
          ContDiffAt ℝ (((List.map α (j :: ls)).sum + 1 : ℕ) : WithTop ℕ∞) f y :=
        hf.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))
      have hcongr : foldrCoordDeriv ls (α + Pi.single i 1) f =ᶠ[𝓝 x]
          coordDeriv i (foldrCoordDeriv ls α f) := by
        filter_upwards [hev] with y hy
        exact ih hl.2 hils (hy.of_le ((Nat.cast_le (α := WithTop ℕ∞)).mpr
          (by simp [List.map_cons, List.sum_cons])))
      rw [(iterate_coordDeriv_congr_nhds j (α j) hcongr).self_of_nhds]
      have hg : ContDiffAt ℝ ((α j + 1 : ℕ) : WithTop ℕ∞) (foldrCoordDeriv ls α f) x := by
        refine contDiffAt_foldrCoordDeriv ls α hf ?_
        have hle : (((α j + 1) + (ls.map α).sum : ℕ) : WithTop ℕ∞) ≤
            ((List.map α (j :: ls)).sum + 1 : ℕ) :=
          Nat.cast_le.mpr (by simp [List.map_cons, List.sum_cons]; omega)
        simpa [Nat.cast_add] using hle
      exact (coordDeriv_comm_iterate i j (α j) hg).symm

private lemma sum_map_finRange {d : ℕ} (α : MultiIndex d) :
    ((List.finRange d).map α).sum = α.degree := by
  rw [MultiIndex.degree_def, ← Fin.sum_ofFn]
  simp [List.ofFn_eq_map]

/-- Iterated multi-index coordinate partial derivative operator
$\partial^\alpha f := \partial_0^{\alpha_0} \cdots \partial_{d-1}^{\alpha_{d-1}} f$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def iteratedCoordDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) : F :=
  (List.finRange d).foldr
    (fun i g ↦ (fun h y ↦ fderiv ℝ h y (EuclideanSpace.single i 1))^[α i] g) f x

/-- Definitional `foldr` formula for `ProbabilityTheory.iteratedCoordDeriv`. -/
theorem iteratedCoordDeriv_def {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F) :
    iteratedCoordDeriv α f = (List.finRange d).foldr
      (fun i g ↦ (fun h y ↦ fderiv ℝ h y (EuclideanSpace.single i 1))^[α i] g) f := by rfl

/-- Evaluating `ProbabilityTheory.iteratedCoordDeriv` at the zero multi-index returns `f x`. -/
@[simp, grind =]
theorem iteratedCoordDeriv_zero {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedCoordDeriv 0 f x = f x := by
  have aux : ∀ l : List (Fin d), foldrCoordDeriv l (0 : MultiIndex d) f = f := fun l ↦ by
    induction l with
    | nil => rfl
    | cons j ls ih => simp [foldrCoordDeriv_cons, ih]
  exact congrFun (aux (List.finRange d)) x

/-- Evaluating `ProbabilityTheory.iteratedCoordDeriv` at `Pi.single i 1` gives the first
coordinate directional derivative. -/
@[simp, grind =]
theorem iteratedCoordDeriv_single_one {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedCoordDeriv (Pi.single i 1) f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have aux : ∀ l : List (Fin d), l.Nodup →
      foldrCoordDeriv l (Pi.single i 1) f = if i ∈ l then coordDeriv i f else f := by
    intro l hl
    induction l with
    | nil => simp [foldrCoordDeriv_nil]
    | cons j ls ih =>
      rw [List.nodup_cons] at hl
      rw [foldrCoordDeriv_cons, ih hl.2]
      by_cases hj : j = i
      · subst hj; simp [hl.1]
      · have hij : i ≠ j := Ne.symm hj; simp [hij, hj]
  have hfin := aux (List.finRange d) (List.nodup_finRange d)
  simp only [List.mem_finRange, ↓reduceIte] at hfin
  exact congrFun hfin x

/-- Multi-index coordinate differentiation reduces `ContDiffAt` regularity by $|\alpha|$. -/
theorem contDiffAt_iteratedCoordDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ n f x)
    (α : MultiIndex d) (hm : m + (α.degree : ℕ) ≤ n) :
    ContDiffAt ℝ m (iteratedCoordDeriv α f) x := by
  change ContDiffAt ℝ m (foldrCoordDeriv (List.finRange d) α f) x
  exact contDiffAt_foldrCoordDeriv (List.finRange d) α hf (by simpa [sum_map_finRange] using hm)

private lemma iteratedCoordDeriv_add_single {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (α : MultiIndex d) (i : Fin d)
    (hf : ContDiffAt ℝ ((α.degree + 1 : ℕ) : WithTop ℕ∞) f x) :
    iteratedCoordDeriv (α + Pi.single i 1) f x = coordDeriv i (iteratedCoordDeriv α f) x := by
  change foldrCoordDeriv (List.finRange d) (α + Pi.single i 1) f x =
    coordDeriv i (foldrCoordDeriv (List.finRange d) α f) x
  exact foldrCoordDeriv_add_single (List.finRange d) (List.nodup_finRange d) α
    (List.mem_finRange i) (by simpa [sum_map_finRange] using hf)

private def coordCount {d k : ℕ} (ι : Fin k → Fin d) : MultiIndex d :=
  fun r ↦ (univ.filter fun j : Fin k ↦ ι j = r).card

private lemma coordCount_degree {d k : ℕ} (ι : Fin k → Fin d) :
    (coordCount ι).degree = k := by
  rw [MultiIndex.degree_def]
  have hsum : ∑ r : Fin d, (univ.filter fun j : Fin k ↦ ι j = r).card =
      (univ : Finset (Fin k)).card := by
    symm; exact card_eq_sum_card_fiberwise fun j _ ↦ mem_univ (ι j)
  simpa [coordCount] using hsum

private lemma coordCount_succ {d k : ℕ} (ι : Fin (k + 1) → Fin d) :
    coordCount (Fin.tail ι) + Pi.single (ι 0) 1 = coordCount ι := by
  ext r
  simp only [Pi.add_apply, coordCount, Pi.single_apply, Finset.card_filter]
  rw [Fin.sum_univ_succ (f := fun j : Fin (k + 1) ↦ if ι j = r then 1 else 0)]
  have htail : (∑ j : Fin k, if ι j.succ = r then 1 else 0) =
      ∑ j : Fin k, if Fin.tail ι j = r then 1 else 0 := rfl
  have h0 : (if ι 0 = r then (1 : ℕ) else 0) = if r = ι 0 then 1 else 0 := by simp only [eq_comm]
  rw [htail, h0, add_comm]

private lemma iteratedFDeriv_apply_basisFun {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (k : ℕ) f x) (ι : Fin k → Fin d) :
    iteratedFDeriv ℝ k f x (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (ι j)) =
      iteratedCoordDeriv (coordCount ι) f x := by
  induction k generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_apply]
    have h0 : coordCount ι = 0 := by ext r; simp [coordCount]
    rw [h0, iteratedCoordDeriv_zero]
  | succ k ih =>
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
      hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f y :=
      hf.eventually (by simp)
    have hcongr : (fun y ↦ iteratedFDeriv ℝ k f y
        (Fin.tail fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (ι j))) =ᶠ[𝓝 x]
        iteratedCoordDeriv (coordCount (Fin.tail ι)) f := by
      filter_upwards [hev] with y hy
      exact ih (hy.of_le (by exact_mod_cast Nat.le_succ k)) (Fin.tail ι)
    rw [EuclideanSpace.basisFun_apply]
    change coordDeriv (ι 0) (fun y ↦ iteratedFDeriv ℝ k f y
      (Fin.tail fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (ι j))) x = _
    rw [coordDeriv_congr_nhds (ι 0) hcongr]
    have hdeg : (coordCount (Fin.tail ι)).degree = k := coordCount_degree (Fin.tail ι)
    rw [← iteratedCoordDeriv_add_single (coordCount (Fin.tail ι)) (ι 0) (by rwa [hdeg]),
      coordCount_succ]

private lemma card_fiber_coordCount_mul_factorial {d k : ℕ} (α : MultiIndex d)
    (hα : α.degree = k) :
    (univ.filter fun ι : Fin k → Fin d ↦ coordCount ι = α).card * α.factorial = k.factorial := by
  induction k generalizing α with
  | zero =>
    have hα0 : α = 0 := MultiIndex.degree_eq_zero_iff.mp hα
    subst hα0
    have hsub : univ.filter (fun ι : Fin 0 → Fin d ↦ coordCount ι = 0) = univ := by
      ext ι; simp only [mem_filter, mem_univ, true_and, iff_true]; ext r; simp [coordCount]
    rw [hsub, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero,
      MultiIndex.factorial_zero, Nat.factorial_zero, mul_one]
  | succ k ih =>
    have hpart : (univ.filter fun ι : Fin (k + 1) → Fin d ↦ coordCount ι = α).card =
        ∑ i : Fin d, (univ.filter fun ι : Fin (k + 1) → Fin d ↦
          ι 0 = i ∧ coordCount ι = α).card := by
      have hcard := card_eq_sum_card_fiberwise
        (s := univ.filter fun ι : Fin (k + 1) → Fin d ↦ coordCount ι = α)
        (t := (univ : Finset (Fin d))) (f := fun ι ↦ ι 0) (fun _ _ ↦ mem_univ _)
      rw [hcard]
      exact sum_congr rfl fun i _ ↦ by congr 1; ext ι; simp only [mem_filter, mem_univ]; tauto
    rw [hpart, sum_mul]
    have hterm : ∀ i : Fin d,
        (univ.filter fun ι : Fin (k + 1) → Fin d ↦ ι 0 = i ∧ coordCount ι = α).card *
          α.factorial = k.factorial * α i := by
      intro i
      by_cases hi0 : α i = 0
      · have hempty : univ.filter (fun ι : Fin (k + 1) → Fin d ↦
            ι 0 = i ∧ coordCount ι = α) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro ι hι; rw [mem_filter] at hι
          have h1 : 0 < coordCount ι i := by
            rw [coordCount, card_pos]; exact ⟨0, mem_filter.mpr ⟨mem_univ _, hι.2.1⟩⟩
          rw [hι.2.2, hi0] at h1; exact Nat.not_lt_zero 0 h1
        rw [hempty, card_empty, zero_mul, hi0, mul_zero]
      · have hi_pos : 0 < α i := Nat.pos_of_ne_zero hi0
        let β : MultiIndex d := α - Pi.single i 1
        have hle : Pi.single i 1 ≤ α := fun r ↦ by
          by_cases hr : r = i
          · subst hr; simpa [Pi.single_eq_same] using Nat.succ_le_of_lt hi_pos
          · simp [hr]
        have hαeq : Pi.single i 1 + β = α := (add_comm _ _).trans (MultiIndex.sub_add_cancel hle)
        have hβdeg : β.degree = k := by
          have := congrArg MultiIndex.degree hαeq
          rw [MultiIndex.degree_add, MultiIndex.degree_single, hα] at this; omega
        have hαfac : α.factorial = α i * β.factorial := by
          have := congrArg MultiIndex.factorial hαeq
          rw [MultiIndex.factorial_single_one_add i β] at this
          have hbi : β i + 1 = α i := by
            have := congrFun hαeq i; simp only [Pi.add_apply, Pi.single_eq_same] at this; omega
          rw [hbi] at this; exact this.symm
        have hcard_eq : (univ.filter fun ι : Fin (k + 1) → Fin d ↦
            ι 0 = i ∧ coordCount ι = α).card =
            (univ.filter fun ι' : Fin k → Fin d ↦ coordCount ι' = β).card := by
          refine card_bij (fun ι _ ↦ Fin.tail ι) ?_ ?_ ?_
          · intro ι hι; rw [mem_filter] at hι ⊢; refine ⟨mem_univ _, ?_⟩
            have hc := coordCount_succ ι; rw [hι.2.1, hι.2.2, ← hαeq] at hc
            ext r; have hcr := congrFun hc r; simp only [Pi.add_apply] at hcr; omega
          · intro ι₁ hι₁ ι₂ hι₂ htail; rw [mem_filter] at hι₁ hι₂
            refine funext fun j ↦ ?_
            cases j using Fin.cases with
            | zero => exact hι₁.2.1.trans hι₂.2.1.symm
            | succ j => exact congrFun htail j
          · intro ι' hι'; rw [mem_filter] at hι'
            refine ⟨Fin.cons i ι', mem_filter.mpr ⟨mem_univ _, by simp, ?_⟩, by simp⟩
            have hc := coordCount_succ (Fin.cons (α := fun _ ↦ Fin d) i ι')
            have htail : Fin.tail (Fin.cons (α := fun _ ↦ Fin d) i ι') = ι' := by simp
            rw [Fin.cons_zero, htail, hι'.2, add_comm] at hc; exact hc.symm.trans hαeq
        calc (univ.filter fun ι : Fin (k + 1) → Fin d ↦ ι 0 = i ∧ coordCount ι = α).card *
              α.factorial
            = ((univ.filter fun ι' : Fin k → Fin d ↦ coordCount ι' = β).card * β.factorial) *
                α i := by rw [hcard_eq, hαfac]; ring
          _ = k.factorial * α i := by rw [ih β hβdeg]
    simp_rw [hterm, ← mul_sum, ← MultiIndex.degree_def, hα, Nat.factorial_succ, mul_comm (k + 1)]

/-- **Multi-index expansion of the $k$-th directional derivative**: for a $C^k$ function $f$ at
$x$, `iteratedFDeriv ℝ k f x (fun _ ↦ v)` equals
$\sum_{|\alpha| = k} \frac{k!}{\alpha!} v^\alpha \partial^\alpha f(x)$. -/
theorem iteratedFDeriv_apply_self {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (k : ℕ) f x) (v : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ k f x (fun _ ↦ v) =
      ∑ α ∈ MultiIndex.degreeEqFinset d k,
        ((k.factorial / α.factorial : ℕ) : ℝ) •
          MultiIndex.monomial v.ofLp α • iteratedCoordDeriv α f x := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.basisFun (Fin d) ℝ i := by
    refine (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' v |>.symm.trans ?_
    exact sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  conv_lhs =>
    rw [show (fun _ : Fin k ↦ v) =
      fun _ : Fin k ↦ ∑ i : Fin d, v i • EuclideanSpace.basisFun (Fin d) ℝ i from funext fun _ ↦ hv]
    rw [ContinuousMultilinearMap.map_sum_finset]
  have hpi : (Fintype.piFinset fun _ : Fin k ↦ (univ : Finset (Fin d))) = univ := by
    ext ι; simp
  rw [hpi]
  have hterm : ∀ ι : Fin k → Fin d,
      (iteratedFDeriv ℝ k f x fun j ↦ v (ι j) • EuclideanSpace.basisFun (Fin d) ℝ (ι j)) =
        MultiIndex.monomial v.ofLp (coordCount ι) •
          iteratedCoordDeriv (coordCount ι) f x := by
    intro ι
    rw [ContinuousMultilinearMap.map_smul_univ, iteratedFDeriv_apply_basisFun hf ι]
    congr 1; rw [MultiIndex.monomial_def]
    have hprod := prod_fiberwise_of_maps_to (s := (univ : Finset (Fin k)))
      (t := (univ : Finset (Fin d))) (g := ι) (fun _ _ ↦ mem_univ _) (fun j ↦ v (ι j))
    change (∏ j ∈ univ, v (ι j)) = ∏ r : Fin d, v r ^ coordCount ι r
    rw [← hprod]
    refine prod_congr rfl fun r _ ↦ ?_
    have hconst : ∏ _j ∈ univ.filter (fun j : Fin k ↦ ι j = r), v r = v r ^ coordCount ι r := by
      rw [prod_const, coordCount]
    exact (prod_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2]).trans hconst
  simp_rw [hterm]
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Fin k → Fin d)))
    (t := MultiIndex.degreeEqFinset d k) (g := coordCount)
    (fun ι _ ↦ MultiIndex.mem_degreeEqFinset_iff.mpr (coordCount_degree ι))]
  refine sum_congr rfl fun α hα ↦ ?_
  have hdeg : α.degree = k := MultiIndex.mem_degreeEqFinset_iff.mp hα
  have hconst : ∑ _ι ∈ univ.filter (fun ι : Fin k → Fin d ↦ coordCount ι = α),
      MultiIndex.monomial v.ofLp α • iteratedCoordDeriv α f x =
      ((univ.filter (fun ι : Fin k → Fin d ↦ coordCount ι = α)).card : ℝ) •
        (MultiIndex.monomial v.ofLp α • iteratedCoordDeriv α f x) := by
    rw [sum_const, (Nat.cast_smul_eq_nsmul ℝ _ _).symm]
  refine (sum_congr rfl fun ι hι ↦ by rw [(mem_filter.mp hι).2]).trans (hconst.trans ?_)
  rw [Nat.eq_div_of_mul_eq_left (MultiIndex.factorial_ne_zero α)
    (card_fiber_coordCount_mul_factorial α hdeg)]

private lemma intervalIntegral_one_sub_pow (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m = ((m + 1 : ℕ) : ℝ)⁻¹ := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at hsub; rw [hsub]
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ u ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (x ^ m) x := fun x _ ↦ by
    convert (hasDerivAt_pow (m + 1) x).div_const ((m + 1 : ℕ) : ℝ) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow m).intervalIntegrable 0 1)]
  norm_num

private lemma intervalIntegral_finset_sum {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    have hfs : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) MeasureTheory.volume a b :=
      (show (∑ j ∈ s, f j) = fun t ↦ ∑ j ∈ s, f j t by ext t; simp only [Finset.sum_apply]) ▸
        IntervalIntegrable.sum s fun j hj ↦ hf j (mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (mem_insert_self i s)) hfs,
      ih fun j hj ↦ hf j (mem_insert_of_mem hj)]

/-- **Multivariate Taylor theorem with integral remainder in multi-index form**:
for any $k \ge 1$ and $f$ that is $C^k$ along the segment $\{x + t v \mid t \in [0, 1]\}$,
$f(x + v) - f(x)$ equals the degree-$[1, k]$ Taylor polynomial plus the $k$-th integral
remainder written in terms of `ProbabilityTheory.iteratedCoordDeriv`. -/
theorem taylor_integral_multiIndex {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x v : EuclideanSpace ℝ (Fin d)}
    (hk : 1 ≤ k) (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (k : ℕ) f (x + t • v)) :
    f (x + v) - f x =
      (∑ α ∈ (MultiIndex.degreeLeFinset d k).filter (fun α : MultiIndex d ↦ 1 ≤ α.degree),
        ((α.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp α) •
          iteratedCoordDeriv α f x) +
      ∑ α ∈ MultiIndex.degreeEqFinset d k,
        ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp α) •
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) •
            (iteratedCoordDeriv α f (x + t • v) - iteratedCoordDeriv α f x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv fun t ht ↦ by
    simpa [Nat.cast_add, Nat.cast_one] using hf t ht
  have hpoly : ∀ j : ℕ, j ≤ n + 1 →
      ((j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j f x fun _ ↦ v) =
        ∑ α ∈ MultiIndex.degreeEqFinset d j,
          ((α.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp α) •
            iteratedCoordDeriv α f x := fun j hj ↦ by
    have hfx : ContDiffAt ℝ (j : ℕ) f x := by
      have h0 := hf 0 (Set.left_mem_Icc.mpr zero_le_one); rw [zero_smul, add_zero] at h0
      exact h0.of_le (by exact_mod_cast hj)
    rw [iteratedFDeriv_apply_self hfx v, smul_sum]
    refine sum_congr rfl fun α hα ↦ ?_
    have hdvd : α.factorial ∣ j.factorial :=
      (MultiIndex.mem_degreeEqFinset_iff.mp hα) ▸ MultiIndex.factorial_dvd_degree_factorial α
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hαf : (α.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (MultiIndex.factorial_pos α).ne'
    rw [smul_smul, smul_smul, Nat.cast_div hdvd hαf]; congr 1; field_simp
  have hsum_split : (∑ j ∈ range (n + 1),
      ((j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j f x fun _ ↦ v)) =
      f x + ∑ j ∈ Ico 1 (n + 1), ∑ α ∈ MultiIndex.degreeEqFinset d j,
        ((α.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp α) • iteratedCoordDeriv α f x := by
    rw [Finset.range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply]
    exact congrArg (f x + ·) (sum_congr rfl fun j hj ↦ hpoly j (mem_Ico.mp hj).2.le)
  have hint_t : ∀ α ∈ MultiIndex.degreeEqFinset d (n + 1),
      IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ n • iteratedCoordDeriv α f (x + t • v))
        MeasureTheory.volume 0 1 := fun α hα ↦ by
    have hdeg : α.degree = n + 1 := MultiIndex.mem_degreeEqFinset_iff.mp hα
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hct := contDiffAt_iteratedCoordDeriv (hf t ht) α (by rw [hdeg, zero_add])
    have hcomp : ContinuousAt (fun u : ℝ ↦ iteratedCoordDeriv α f (x + u • v)) t := by
      have hline : ContinuousAt (fun u : ℝ ↦ x + u • v) t :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      exact ContinuousAt.comp (g := iteratedCoordDeriv α f) hct.continuousAt hline
    exact (((continuousAt_const.sub continuousAt_id).pow n).smul hcomp).continuousWithinAt
  have hint_c : ∀ α : MultiIndex d,
      IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ n • iteratedCoordDeriv α f x)
        MeasureTheory.volume 0 1 := fun α ↦
    (((continuous_const.sub continuous_id).pow n).smul continuous_const).intervalIntegrable 0 1
  have hint_full : (n.factorial : ℝ)⁻¹ •
      (∫ t in (0 : ℝ)..1, (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • v) (fun _ ↦ v)) =
      (∑ α ∈ MultiIndex.degreeEqFinset d (n + 1),
        ((α.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp α) • iteratedCoordDeriv α f x) +
      ∑ α ∈ MultiIndex.degreeEqFinset d (n + 1),
        (((n + 1 : ℕ) : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp α) •
          ∫ t in (0 : ℝ)..1, (1 - t) ^ n •
            (iteratedCoordDeriv α f (x + t • v) - iteratedCoordDeriv α f x) := by
    have hcongr : (∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • v) (fun _ ↦ v)) =
        ∫ t in (0 : ℝ)..1, ∑ α ∈ MultiIndex.degreeEqFinset d (n + 1),
          ((((n + 1).factorial / α.factorial : ℕ) : ℝ) * MultiIndex.monomial v.ofLp α) •
            ((1 - t) ^ n • iteratedCoordDeriv α f (x + t • v)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [iteratedFDeriv_apply_self (hf t ht) v, smul_sum]
      refine sum_congr rfl fun α _ ↦ ?_
      simp_rw [smul_smul]; rw [Nat.succ_eq_add_one, add_comm n 1]; congr 1; ring
    have hswap := intervalIntegral_finset_sum (MultiIndex.degreeEqFinset d (n + 1))
      (f := fun α t ↦ ((((n + 1).factorial / α.factorial : ℕ) : ℝ) *
        MultiIndex.monomial v.ofLp α) • ((1 - t) ^ n • iteratedCoordDeriv α f (x + t • v)))
      fun α hα ↦ (hint_t α hα).smul _
    rw [hcongr, hswap, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun α hα ↦ ?_
    have hdeg : α.degree = n + 1 := MultiIndex.mem_degreeEqFinset_iff.mp hα
    have hdvd : α.factorial ∣ (n + 1).factorial :=
      hdeg ▸ MultiIndex.factorial_dvd_degree_factorial α
    have hαf : (α.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (MultiIndex.factorial_pos α).ne'
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hcoeff : (n.factorial : ℝ)⁻¹ * (((n + 1).factorial / α.factorial : ℕ) : ℝ) *
        MultiIndex.monomial v.ofLp α =
        ((n + 1 : ℕ) : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp α := by
      rw [Nat.cast_div hdvd hαf, Nat.factorial_succ, Nat.cast_mul]; field_simp
    have hint_diff : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ n •
        (iteratedCoordDeriv α f (x + t • v) - iteratedCoordDeriv α f x))
        MeasureTheory.volume 0 1 := by
      simp_rw [smul_sub]; exact (hint_t α hα).sub (hint_c α)
    have hsplit_int : (∫ t in (0 : ℝ)..1, (1 - t) ^ n • iteratedCoordDeriv α f (x + t • v)) =
        (∫ t in (0 : ℝ)..1, (1 - t) ^ n •
          (iteratedCoordDeriv α f (x + t • v) - iteratedCoordDeriv α f x)) +
        (∫ t in (0 : ℝ)..1, (1 - t) ^ n • iteratedCoordDeriv α f x) := by
      conv_rhs => rw [← intervalIntegral.integral_add hint_diff (hint_c α)]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp only [smul_sub]; abel
    have hconst_int : (∫ t in (0 : ℝ)..1, (1 - t) ^ n • iteratedCoordDeriv α f x) =
        (((n + 1 : ℕ) : ℝ)⁻¹) • iteratedCoordDeriv α f x := by
      rw [intervalIntegral.integral_smul_const, intervalIntegral_one_sub_pow n]
    rw [intervalIntegral.integral_smul, smul_smul, ← mul_assoc, hcoeff, hsplit_int,
      smul_add, hconst_int, smul_smul, add_comm]
    congr 2; have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n); field_simp
  have hfilter : ((MultiIndex.degreeLeFinset d (n + 1)).filter
      (fun α : MultiIndex d ↦ 1 ≤ α.degree)) =
      (Ico 1 (n + 1 + 1)).biUnion (MultiIndex.degreeEqFinset d) := by
    ext α
    simp only [mem_filter, MultiIndex.mem_degreeLeFinset_iff, mem_biUnion, mem_Ico,
      MultiIndex.mem_degreeEqFinset_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨α.degree, ⟨h2, Nat.lt_succ_of_le h1⟩, rfl⟩,
      fun ⟨_, ⟨h1, h2⟩, hdeg⟩ ↦ ⟨hdeg ▸ Nat.lt_succ_iff.mp h2, hdeg ▸ h1⟩⟩
  have hpoly_sum : ∑ α ∈ (MultiIndex.degreeLeFinset d (n + 1)).filter
        (fun α : MultiIndex d ↦ 1 ≤ α.degree),
        ((α.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp α) • iteratedCoordDeriv α f x =
      (∑ j ∈ Ico 1 (n + 1), ∑ α ∈ MultiIndex.degreeEqFinset d j,
        ((α.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp α) • iteratedCoordDeriv α f x) +
      ∑ α ∈ MultiIndex.degreeEqFinset d (n + 1),
        ((α.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp α) • iteratedCoordDeriv α f x := by
    rw [hfilter, sum_biUnion (fun ℓ₁ _ ℓ₂ _ hne ↦
      MultiIndex.pairwiseDisjoint_degreeEqFinset d trivial trivial hne),
        sum_Ico_succ_top (by omega)]
  rw [htay, hsum_split, hint_full, Nat.succ_sub_one, add_assoc (f x), add_sub_cancel_left,
    hpoly_sum, add_assoc]

/-- Real-valued specialization of `ProbabilityTheory.taylor_integral_multiIndex`. -/
theorem taylor_integral_multiIndex_real {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x v : EuclideanSpace ℝ (Fin d)}
    (hk : 1 ≤ k) (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (k : ℕ) f (x + t • v)) :
    f (x + v) - f x =
      (∑ α ∈ (MultiIndex.degreeLeFinset d k).filter (fun α : MultiIndex d ↦ 1 ≤ α.degree),
        (α.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp α * iteratedCoordDeriv α f x) +
      ∑ α ∈ MultiIndex.degreeEqFinset d k,
        (k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp α *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) *
            (iteratedCoordDeriv α f (x + t • v) - iteratedCoordDeriv α f x) := by
  simpa only [smul_eq_mul] using taylor_integral_multiIndex hk hf

end MultiIndexTaylor

/-! ### 2. Multivariate Higher-Order Kernels, Moments, and Rescaling -/

section HigherOrderKernelAPI

variable {d : ℕ}

/-- A multivariate smoothing kernel on `EuclideanSpace ℝ (Fin d)` is measurable, Lebesgue
integrable, and integrates to $1$. -/
def IsMultivariateKernel (K : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable K ∧ Integrable K volume ∧ ∫ ν, K ν = 1

/-- Definitional equality for `ProbabilityTheory.IsMultivariateKernel`. -/
theorem isMultivariateKernel_def (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMultivariateKernel K = (Measurable K ∧ Integrable K volume ∧ ∫ ν, K ν = 1) := by rfl

/-- Characterization of `ProbabilityTheory.IsMultivariateKernel`. -/
@[simp, grind =]
theorem isMultivariateKernel_iff {K : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMultivariateKernel K ↔ Measurable K ∧ Integrable K volume ∧ ∫ ν, K ν = 1 := by
  exact Iff.rfl

/-- Every multivariate smoothing kernel is Borel measurable. -/
theorem IsMultivariateKernel.measurable {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsMultivariateKernel K) : Measurable K := hK.1

/-- Every multivariate smoothing kernel is Lebesgue integrable. -/
theorem IsMultivariateKernel.integrable {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsMultivariateKernel K) : Integrable K volume := hK.2.1

/-- Every multivariate smoothing kernel integrates to $1$. -/
theorem IsMultivariateKernel.integral_eq_one {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsMultivariateKernel K) : ∫ ν, K ν = 1 := hK.2.2

/-- Spatial reflection $\nu \mapsto K(-\nu)$ preserves `ProbabilityTheory.IsMultivariateKernel`. -/
theorem IsMultivariateKernel.comp_neg {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsMultivariateKernel K) : IsMultivariateKernel (fun ν ↦ K (-ν)) :=
  ⟨hK.measurable.comp measurable_neg, hK.integrable.comp_neg,
    (integral_neg_eq_self K volume).trans hK.integral_eq_one⟩

/-- A multivariate smoothing kernel has order $\ell$ if it satisfies `IsMultivariateKernel` and all
monomial moments of total degree $1 \le |\alpha| \le \ell - 1$ are integrable and vanish. -/
def IsHigherOrderKernel (ℓ : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsMultivariateKernel K ∧ ∀ α : MultiIndex d, 1 ≤ α.degree → α.degree + 1 ≤ ℓ →
    Integrable (fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α) volume ∧
      ∫ ν, K ν * MultiIndex.monomial ν.ofLp α = 0

/-- Definitional equality for `ProbabilityTheory.IsHigherOrderKernel`. -/
theorem isHigherOrderKernel_def (ℓ : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsHigherOrderKernel ℓ K = (IsMultivariateKernel K ∧
      ∀ α : MultiIndex d, 1 ≤ α.degree → α.degree + 1 ≤ ℓ →
        Integrable (fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α) volume ∧
          ∫ ν, K ν * MultiIndex.monomial ν.ofLp α = 0) := by rfl

/-- Characterization of `ProbabilityTheory.IsHigherOrderKernel`. -/
@[simp, grind =]
theorem isHigherOrderKernel_iff {ℓ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsHigherOrderKernel ℓ K ↔ (Measurable K ∧ Integrable K volume ∧ ∫ ν, K ν = 1) ∧
      ∀ α : MultiIndex d, 1 ≤ α.degree → α.degree + 1 ≤ ℓ →
        Integrable (fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α) volume ∧
          ∫ ν, K ν * MultiIndex.monomial ν.ofLp α = 0 := by
  rw [isHigherOrderKernel_def, isMultivariateKernel_def]

/-- At order $\ell = 1$, `ProbabilityTheory.IsHigherOrderKernel 1 K` is equivalent to
`ProbabilityTheory.IsMultivariateKernel K`. -/
theorem isHigherOrderKernel_one_iff {K : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsHigherOrderKernel 1 K ↔ IsMultivariateKernel K :=
  ⟨And.left, fun hK ↦ ⟨hK, fun _ _ hle ↦ by omega⟩⟩

/-- Extracting `ProbabilityTheory.IsMultivariateKernel` from `IsHigherOrderKernel`. -/
theorem IsHigherOrderKernel.isMultivariateKernel {ℓ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsHigherOrderKernel ℓ K) : IsMultivariateKernel K := hK.1

/-- Extracting integrability of monomial moments of degree $1 \le |\alpha| \le \ell - 1$. -/
theorem IsHigherOrderKernel.integrable_mul_monomial {ℓ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsHigherOrderKernel ℓ K) {α : MultiIndex d} (h1 : 1 ≤ α.degree)
    (hle : α.degree + 1 ≤ ℓ) :
    Integrable (fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α) volume := (hK.2 α h1 hle).1

/-- Extracting vanishing of monomial moments of degree $1 \le |\alpha| \le \ell - 1$. -/
theorem IsHigherOrderKernel.integral_mul_monomial_eq_zero {ℓ : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsHigherOrderKernel ℓ K)
    {α : MultiIndex d} (h1 : 1 ≤ α.degree) (hle : α.degree + 1 ≤ ℓ) :
    ∫ ν, K ν * MultiIndex.monomial ν.ofLp α = 0 := (hK.2 α h1 hle).2

/-- Monotonicity of `ProbabilityTheory.IsHigherOrderKernel` in the kernel order $\ell$. -/
theorem IsHigherOrderKernel.mono {ℓ₁ ℓ₂ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : ℓ₁ ≤ ℓ₂) (hK : IsHigherOrderKernel ℓ₂ K) : IsHigherOrderKernel ℓ₁ K :=
  ⟨hK.1, fun α h1 hle ↦ hK.2 α h1 (hle.trans hℓ)⟩

/-- Any origin-symmetric (`K (-ν) = K ν`) multivariate kernel with integrable degree-$1$ monomial
moments has order $2$. -/
theorem isHigherOrderKernel_two_of_even {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsMultivariateKernel K) (heven : ∀ ν, K (-ν) = K ν)
    (hK1 : ∀ α : MultiIndex d, α.degree = 1 →
      Integrable (fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α) volume) :
    IsHigherOrderKernel 2 K := by
  refine ⟨hK, fun α h1 hle ↦ ⟨hK1 α (by omega), ?_⟩⟩
  have hneg : ∫ ν, K ν * MultiIndex.monomial ν.ofLp α =
      -(∫ ν, K ν * MultiIndex.monomial ν.ofLp α) := by
    nth_rw 1 [← integral_neg_eq_self (fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α) volume]
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
    simp only [heven, show (-ν).ofLp = (-1 : ℝ) • ν.ofLp from by ext; simp,
      MultiIndex.monomial_smul, show α.degree = 1 by omega, pow_one, neg_one_mul, mul_neg]
  linarith

/-- Bandwidth-rescaled multivariate kernel $K_h(z) := h^{-d} K(h^{-1} z)$. -/
noncomputable def rescaledMvKernel (h : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  h⁻¹ ^ d * K (h⁻¹ • z)

/-- Definitional equality for `ProbabilityTheory.rescaledMvKernel`. -/
theorem rescaledMvKernel_def (h : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    rescaledMvKernel h K = fun z ↦ h⁻¹ ^ d * K (h⁻¹ • z) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.rescaledMvKernel`. -/
@[simp, grind =]
theorem rescaledMvKernel_apply (h : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    rescaledMvKernel h K z = (h ^ d)⁻¹ * K (h⁻¹ • z) := by
  simp [rescaledMvKernel_def, inv_pow]

/-- Integer-power evaluation formula for `ProbabilityTheory.rescaledMvKernel`. -/
theorem rescaledMvKernel_eq_zpow (h : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    rescaledMvKernel h K z = h ^ (-(d : ℤ)) * K (h⁻¹ • z) := by
  simp [rescaledMvKernel_apply]

/-- Borel measurability of `rescaledMvKernel h K` for measurable $K$. -/
theorem measurable_rescaledMvKernel {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Measurable K)
    (h : ℝ) : Measurable (rescaledMvKernel h K) :=
  measurable_const.mul (hK.comp (measurable_id.const_smul h⁻¹))

/-- Lebesgue integrability of `rescaledMvKernel h K` for integrable $K$ and $h \ne 0$. -/
theorem integrable_rescaledMvKernel {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Integrable K volume)
    {h : ℝ} (hh : h ≠ 0) : Integrable (rescaledMvKernel h K) volume :=
  (hK.comp_smul (inv_ne_zero hh)).const_mul _

/-- Haar scaling identity for `rescaledMvKernel`: $\int K_h(z)\, dz = \int K(\nu)\, d\nu$. -/
theorem integral_rescaledMvKernel (K : EuclideanSpace ℝ (Fin d) → ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ z, rescaledMvKernel h K z = ∫ ν, K ν := by
  simp only [rescaledMvKernel_def, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume K h⁻¹ (hR := inv_nonneg.mpr hh.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero d (inv_ne_zero hh.ne')), one_mul]

/-- Absolute moment integral $R_t(K) := \int_{\mathbb{R}^d} |K(\nu)|^t\, d\nu$. -/
noncomputable def mvKernelAbsMoment (t : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ ν, |K ν| ^ t

/-- Definitional equality for `ProbabilityTheory.mvKernelAbsMoment`. -/
theorem mvKernelAbsMoment_def (t : ℝ) :
    mvKernelAbsMoment (d := d) t = fun K ↦ ∫ ν, |K ν| ^ t := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.mvKernelAbsMoment`. -/
@[simp, grind =]
theorem mvKernelAbsMoment_apply (t : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    mvKernelAbsMoment t K = ∫ ν, |K ν| ^ t := by rfl

/-- `ProbabilityTheory.mvKernelAbsMoment` is everywhere nonnegative. -/
theorem mvKernelAbsMoment_nonneg (t : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ mvKernelAbsMoment t K :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) t

/-- Squared $L^2$ norm $R_2(K) := \int_{\mathbb{R}^d} K(\nu)^2\, d\nu$ of a multivariate kernel. -/
noncomputable def mvKernelSqNorm (K : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ ν, K ν ^ 2

/-- Definitional equality for `ProbabilityTheory.mvKernelSqNorm`. -/
theorem mvKernelSqNorm_def :
    mvKernelSqNorm (d := d) = fun K ↦ ∫ ν, K ν ^ 2 := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.mvKernelSqNorm`. -/
@[simp, grind =]
theorem mvKernelSqNorm_apply (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    mvKernelSqNorm K = ∫ ν, K ν ^ 2 := by rfl

/-- `ProbabilityTheory.mvKernelSqNorm` is everywhere nonnegative. -/
theorem mvKernelSqNorm_nonneg (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ mvKernelSqNorm K :=
  integral_nonneg fun ν ↦ sq_nonneg (K ν)

end HigherOrderKernelAPI

/-! ### 3. Hölder Convolution Bias Bound for Higher-Order Kernels -/

section HolderConvolutionBias

variable {d : ℕ}

private lemma lpNorm_smul_sub_add_le {q : ℝ≥0∞} (hq : 1 ≤ q) (x₀ ν : EuclideanSpace ℝ (Fin d))
    (hν : Convex.lpNorm q ν ≤ 1) {t h : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hh : 0 < h) :
    Convex.lpNorm q ((x₀ + (t * h) • ν) - x₀) ≤ h := by
  rw [add_sub_cancel_left, Convex.lpNorm_smul hq, abs_of_nonneg (mul_nonneg ht0 hh.le)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right ht1 hh.le) hν (Convex.lpNorm_nonneg q ν)
    (mul_nonneg zero_le_one hh.le)).trans_eq (by ring)

private lemma integrable_and_abs_integral_le_of_support {q : ℝ≥0∞} (hq : 1 ≤ q)
    {K g : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hK_int : Integrable K volume)
    (hK_supp : ∀ ν, ¬ Convex.lpNorm q ν ≤ 1 → K ν = 0)
    (hg_cont : ContinuousOn g {ν | Convex.lpNorm q ν ≤ 1})
    (hg_bd : ∀ ν, Convex.lpNorm q ν ≤ 1 → |g ν| ≤ C) :
    Integrable (fun ν ↦ K ν * g ν) volume ∧ |∫ ν, K ν * g ν| ≤ C * mvKernelAbsMoment 1 K := by
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := {ν | Convex.lpNorm q ν ≤ 1}
  have hB₁ : MeasurableSet B₁ := have : Fact (1 ≤ q) := ⟨hq⟩; (isClosed_Iic.preimage
    (continuous_norm.comp ((PiLp.continuous_toLp q _).comp (PiLp.continuous_ofLp 2 _)))
    ).measurableSet
  have h_eq : (fun ν ↦ K ν * g ν) = fun ν ↦ K ν * B₁.indicator g ν := funext fun ν ↦ by
    by_cases hν : ν ∈ B₁
    · rw [Set.indicator_of_mem hν]
    · rw [Set.indicator_of_notMem hν, hK_supp ν hν, zero_mul, zero_mul]
  have h_pt (ν) : ‖K ν * g ν‖ ≤ C * |K ν| := by
    rw [Real.norm_eq_abs, abs_mul]; by_cases hν : ν ∈ B₁
    · exact (mul_le_mul_of_nonneg_left (hg_bd ν hν) (abs_nonneg _)).trans_eq (mul_comm _ _)
    · rw [hK_supp ν hν, abs_zero, zero_mul]; exact mul_nonneg hC le_rfl
  have h_main : Integrable (fun ν ↦ K ν * g ν) volume := (hK_int.abs.const_mul C).mono' (h_eq ▸
    hK_int.aestronglyMeasurable.mul ((aestronglyMeasurable_indicator_iff hB₁).mpr
      (hg_cont.aestronglyMeasurable hB₁))) (ae_of_all _ h_pt)
  refine ⟨h_main, (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans
    ((integral_mono h_main.norm (hK_int.abs.const_mul C) h_pt).trans_eq ?_))⟩
  simp [integral_const_mul, mvKernelAbsMoment_apply]

private noncomputable def remTermCore (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (α : MultiIndex d) : EuclideanSpace ℝ (Fin d) → ℝ := fun ν ↦
  K ν * MultiIndex.monomial ν.ofLp α * ∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) *
    (iteratedCoordDeriv α f (x₀ + (t * h) • ν) - iteratedCoordDeriv α f x₀)

private lemma integrable_remTerm {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {K : EuclideanSpace ℝ (Fin d) → ℝ} {h βstar L : ℝ}
    {q : ℝ≥0∞} (hk : 1 ≤ k) (hsub : 0 ≤ βstar - (k : ℝ)) (hL : 0 ≤ L) (hh : 0 < h)
    (hq : 1 ≤ q) (hK_int : Integrable K volume)
    (hK_supp : ∀ ν, ¬ Convex.lpNorm q ν ≤ 1 → K ν = 0)
    (hf_cd : ∀ x, Convex.lpNorm q (x - x₀) ≤ h → ContDiffAt ℝ (k : ℕ) f x)
    (hf_hol : ∀ α : MultiIndex d, α.degree = k → ∀ x, Convex.lpNorm q (x - x₀) ≤ h →
      |iteratedCoordDeriv α f x - iteratedCoordDeriv α f x₀| ≤
        L * Convex.lpNorm q (x - x₀) ^ (βstar - (k : ℝ))) {α : MultiIndex d} (hα : α.degree = k) :
    Integrable (remTermCore k f x₀ K h α) volume ∧ |∫ ν, remTermCore k f x₀ K h α ν| ≤
      (L * h ^ (βstar - (k : ℝ)) / (k : ℝ)) * mvKernelAbsMoment 1 K := by
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := {ν | Convex.lpNorm q ν ≤ 1}
  let bound : ℝ := L * h ^ (βstar - (k : ℝ))
  let F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun ν t ↦ (1 - t) ^ (k - 1) *
    (iteratedCoordDeriv α f (x₀ + (t * h) • ν) - iteratedCoordDeriv α f x₀)
  have hF_c (ν) (hν : ν ∈ B₁) (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContinuousAt (iteratedCoordDeriv α f) (x₀ + (t * h) • ν) :=
    (contDiffAt_iteratedCoordDeriv (hf_cd _ (lpNorm_smul_sub_add_le hq x₀ ν hν ht.1
      ht.2 hh)) α (by rw [hα, zero_add])).continuousAt
  have hF_t (ν) (hν : ν ∈ B₁) : ContinuousOn (F ν) (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    ((Continuous.continuousAt (by fun_prop) : ContinuousAt (fun s : ℝ ↦ (1 - s) ^ (k - 1)) t).mul
      (((hF_c ν hν t ht).comp (f := fun s : ℝ ↦ x₀ + (s * h) • ν) (by fun_prop)).sub
        continuousAt_const)).continuousWithinAt
  have hF_bd (ν) (hν : ν ∈ B₁) (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖F ν t‖ ≤ (1 - t) ^ (k - 1) * bound := by
    have hx := lpNorm_smul_sub_add_le hq x₀ ν hν ht.1 ht.2 hh
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
    exact mul_le_mul_of_nonneg_left ((hf_hol α hα _ hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Convex.lpNorm_nonneg q _) hx hsub) hL))
      (pow_nonneg (sub_nonneg.mpr ht.2) _)
  have h01 : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc 0 1 :=
    Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.Ioc_subset_Icc_self
  have hI_c : ContinuousOn (fun ν ↦ ∫ t in (0 : ℝ)..1, F ν t) B₁ := fun ν₀ hν₀ ↦
    intervalIntegral.continuousWithinAt_of_dominated_interval (F := F)
      (bound := fun t ↦ (1 - t) ^ (k - 1) * bound)
      (by filter_upwards [self_mem_nhdsWithin] with ν hν; rw [Set.uIoc_of_le zero_le_one]
          exact ((hF_t ν hν).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (eventually_nhdsWithin_of_forall fun ν hν ↦ ae_of_all _ fun t ht ↦ hF_bd ν hν t (h01 ht))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (ae_of_all _ fun t ht ↦
        (continuousAt_const.mul (((hF_c ν₀ hν₀ t (h01 ht)).comp
          (f := fun ν : EuclideanSpace ℝ (Fin d) ↦ x₀ + (t * h) • ν) (by fun_prop)).sub
          continuousAt_const)).continuousWithinAt)
  have hle : (∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) * bound) = bound / (k : ℝ) := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (· ^ (k - 1)) 1
    simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _), one_pow] at h1
    rw [intervalIntegral.integral_mul_const, h1, show ((k - 1 : ℕ) : ℝ) + 1 = k by
      exact_mod_cast Nat.sub_add_cancel hk, one_div, div_eq_mul_inv, mul_comm bound]
  have hres := integrable_and_abs_integral_le_of_support hq (C := bound / (k : ℝ))
    (div_nonneg (mul_nonneg hL (Real.rpow_nonneg hh.le _)) (Nat.cast_nonneg k)) hK_int hK_supp
    ((MultiIndex.contDiff_monomial_euclideanSpace α (n := (0 : ℕ))).continuous.continuousOn.mul
      hI_c) fun ν hν ↦ by
      have hI_bd : |∫ t in (0 : ℝ)..1, F ν t| ≤ bound / (k : ℝ) := by
        rw [← Real.norm_eq_abs, ← hle]
        exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
          (intervalIntegral.integral_mono_on zero_le_one
            ((hF_t ν hν).norm.intervalIntegrable_of_Icc zero_le_one)
            (Continuous.intervalIntegrable (by fun_prop) _ _) (hF_bd ν hν))
      have hmon : |MultiIndex.monomial ν.ofLp α| ≤ 1 := by
        rw [MultiIndex.monomial_def, Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _)
            ((Convex.abs_apply_le_lpNorm (zero_lt_one.trans_le hq) ν r).trans hν)
      exact (abs_mul _ _).trans_le ((mul_le_mul hmon hI_bd (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _))
  exact (show remTermCore k f x₀ K h α = fun ν ↦
      K ν * (MultiIndex.monomial ν.ofLp α * ∫ t in (0 : ℝ)..1, F ν t) from
      funext fun ν ↦ by simp only [remTermCore, F, mul_assoc]) ▸ hres

/-- **Hölder convolution bias estimate** for higher-order multivariate kernels:
for $\beta^* > 0$, $k = \lceil \beta^* \rceil - 1$, $q \in [1, \infty]$, a kernel $K$ of order
$\ell \ge k + 1$ supported in the unit $\ell_q$-ball, and $f$ locally $C^k$ on the $h$-ball
around $x_0$ with $\beta^*$-Hölder top partial derivatives,
$\bigl|h^{-\beta^*} \int K(\nu)(f(x_0 + h\nu) - f(x_0))\, d\nu\bigr| \le
\frac{L d^k R_1(K)}{k!}$. -/
theorem abs_integral_mul_sub_le_of_isHigherOrderKernel
    {ℓ : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {h βstar L : ℝ} {q : ℝ≥0∞}
    (hβ : 0 < βstar) (hL : 0 ≤ L) (hh : 0 < h) (hq : 1 ≤ q)
    (hkℓ : Real.holderOrder βstar + 1 ≤ ℓ) (hK_ord : IsHigherOrderKernel ℓ K)
    (hK_supp : ∀ ν, ¬ Convex.lpNorm q ν ≤ 1 → K ν = 0)
    (hf_cd : ∀ x, Convex.lpNorm q (x - x₀) ≤ h → ContDiffAt ℝ (Real.holderOrder βstar : ℕ) f x)
    (hf_hol : ∀ α : MultiIndex d, α.degree = Real.holderOrder βstar →
      ∀ x, Convex.lpNorm q (x - x₀) ≤ h →
        |iteratedCoordDeriv α f x - iteratedCoordDeriv α f x₀| ≤
          L * Convex.lpNorm q (x - x₀) ^ (βstar - (Real.holderOrder βstar : ℝ))) :
    |h ^ (-βstar) * ∫ ν, K ν * (f (x₀ + h • ν) - f x₀)| ≤
      L * (d : ℝ) ^ Real.holderOrder βstar * mvKernelAbsMoment 1 K /
        ((Real.holderOrder βstar).factorial : ℝ) := by
  by_cases hk0 : Real.holderOrder βstar = 0
  · rw [hk0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hh (-βstar))]
    have hx (ν) (hν : Convex.lpNorm q ν ≤ 1) : Convex.lpNorm q ((x₀ + h • ν) - x₀) ≤ h := by
      simpa only [one_mul] using lpNorm_smul_sub_add_le hq x₀ ν hν zero_le_one le_rfl hh
    have hbd := (integrable_and_abs_integral_le_of_support hq (g := fun ν ↦ f (x₀ + h • ν) - f x₀)
      (C := L * h ^ βstar) (mul_nonneg hL (Real.rpow_nonneg hh.le _))
      hK_ord.isMultivariateKernel.integrable hK_supp
      (fun ν hν ↦ (((hk0 ▸ hf_cd _ (hx ν hν) : ContDiffAt ℝ (0 : ℕ) f _).continuousAt.comp
        (f := fun u : EuclideanSpace ℝ (Fin d) ↦ x₀ + h • u) (by fun_prop)).sub
          continuousAt_const).continuousWithinAt)
      fun ν hν ↦ (show |f (x₀ + h • ν) - f x₀| ≤ L * Convex.lpNorm q ((x₀ + h • ν) - x₀) ^ βstar
        by simpa only [hk0, iteratedCoordDeriv_zero, Nat.cast_zero, sub_zero] using
          hf_hol 0 (by rw [MultiIndex.degree_zero, hk0]) _ (hx ν hν)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Convex.lpNorm_nonneg q _) (hx ν hν) hβ.le)
          hL)).2
    exact (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hh.le _)).trans_eq (by
      rw [mul_comm L, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hh]; simp)
  · set k : ℕ := Real.holderOrder βstar; have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let S_poly := (MultiIndex.degreeLeFinset d k).filter fun α : MultiIndex d ↦ 1 ≤ α.degree
    let pTerm : MultiIndex d → EuclideanSpace ℝ (Fin d) → ℝ := fun α ν ↦
      ((α.factorial : ℝ)⁻¹ * h ^ α.degree * iteratedCoordDeriv α f x₀) *
        (K ν * MultiIndex.monomial ν.ofLp α)
    let rTerm : MultiIndex d → EuclideanSpace ℝ (Fin d) → ℝ := fun α ν ↦
      ((k : ℝ) / (α.factorial : ℝ) * h ^ k) * remTermCore k f x₀ K h α ν
    have hdeg {α} (hα : α ∈ S_poly) : 1 ≤ α.degree ∧ α.degree + 1 ≤ ℓ :=
      ⟨(Finset.mem_filter.mp hα).2, (Nat.add_le_add_right
        (MultiIndex.mem_degreeLeFinset_iff.mp (Finset.mem_filter.mp hα).1) 1).trans hkℓ⟩
    have hp_int (α) (hα : α ∈ S_poly) : Integrable (pTerm α) volume :=
      (hK_ord.integrable_mul_monomial (hdeg hα).1 (hdeg hα).2).const_mul _
    have hr_int (α) (hα : α ∈ MultiIndex.degreeEqFinset d k) : Integrable (rTerm α) volume :=
      (integrable_remTerm hk_pos (Real.sub_holderOrder_pos hβ).le hL hh hq
        hK_ord.isMultivariateKernel.integrable hK_supp hf_cd hf_hol
        (MultiIndex.mem_degreeEqFinset_iff.mp hα)).1.const_mul _
    have h_pt : (fun ν ↦ K ν * (f (x₀ + h • ν) - f x₀)) = fun ν ↦
        (∑ α ∈ S_poly, pTerm α ν) + ∑ α ∈ MultiIndex.degreeEqFinset d k, rTerm α ν := by
      ext ν; by_cases hν : Convex.lpNorm q ν ≤ 1
      · rw [taylor_integral_multiIndex_real hk_pos fun t ht ↦ by
          rw [smul_smul]; exact hf_cd _ (lpNorm_smul_sub_add_le hq x₀ ν hν ht.1 ht.2 hh),
          mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1
        · exact Finset.sum_congr rfl fun α _ ↦ by
            simp only [pTerm, WithLp.ofLp_smul, MultiIndex.monomial_smul]; ring
        · exact Finset.sum_congr rfl fun α hα ↦ by
            simp only [rTerm, remTermCore, WithLp.ofLp_smul, MultiIndex.monomial_smul,
              MultiIndex.mem_degreeEqFinset_iff.mp hα, smul_smul]; ring
      · simp [pTerm, rTerm, remTermCore, hK_supp ν hν]
    have h_eq : h ^ (-βstar) * ∫ ν, K ν * (f (x₀ + h • ν) - f x₀) =
        h ^ ((k : ℝ) - βstar) * ∑ α ∈ MultiIndex.degreeEqFinset d k,
          ((k : ℝ) / (α.factorial : ℝ)) * ∫ ν, remTermCore k f x₀ K h α ν := by
      rw [h_pt, integral_add (integrable_finsetSum _ hp_int) (integrable_finsetSum _ hr_int),
        integral_finsetSum _ hp_int, integral_finsetSum _ hr_int, Finset.sum_eq_zero fun α hα ↦ by
          simp only [pTerm, integral_const_mul, hK_ord.integral_mul_monomial_eq_zero (hdeg hα).1
            (hdeg hα).2, mul_zero], zero_add, Finset.sum_congr rfl (fun α _ ↦ show
          (∫ ν, rTerm α ν) = h ^ k * (((k : ℝ) / (α.factorial : ℝ)) *
            ∫ ν, remTermCore k f x₀ K h α ν) by dsimp only [rTerm]; rw [integral_const_mul]; ring),
        ← Finset.mul_sum, ← mul_assoc]
      congr 1; rw [← Real.rpow_natCast h k, ← Real.rpow_add hh, neg_add_eq_sub]
    have hterm : ∀ α ∈ MultiIndex.degreeEqFinset d k,
        |((k : ℝ) / (α.factorial : ℝ)) * ∫ ν, remTermCore k f x₀ K h α ν| ≤
          (α.factorial : ℝ)⁻¹ * (L * h ^ (βstar - (k : ℝ)) * mvKernelAbsMoment 1 K) := by
      intro α hα; rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (integrable_remTerm hk_pos
        (Real.sub_holderOrder_pos hβ).le hL hh hq hK_ord.isMultivariateKernel.integrable hK_supp
        hf_cd hf_hol (MultiIndex.mem_degreeEqFinset_iff.mp hα)).2 (div_nonneg (Nat.cast_nonneg k)
        (Nat.cast_nonneg _))).trans_eq (by
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0; field_simp [hk_ne])
    rw [h_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh ((k : ℝ) - βstar))]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum hterm)) (Real.rpow_nonneg hh.le _)).trans_eq ?_
    rw [← Finset.sum_mul, MultiIndex.sum_inv_factorial_degreeEq d k, show h ^ ((k : ℝ) - βstar) *
        ((d : ℝ) ^ k / (k.factorial : ℝ) * (L * h ^ (βstar - (k : ℝ)) *
          mvKernelAbsMoment 1 K)) = (h ^ ((k : ℝ) - βstar) * h ^ (βstar - (k : ℝ))) *
        (L * (d : ℝ) ^ k * mvKernelAbsMoment 1 K / (k.factorial : ℝ)) by ring,
      ← Real.rpow_add hh, sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul]

end HolderConvolutionBias

/-! ### 4. Concrete `d = 2` Product Epanechnikov Order-2 Witness -/

section EpanechnikovWitness2D

private noncomputable def epan1D (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (3 / 4 : ℝ) * (1 - u ^ 2) else 0

private lemma epan1D_eq_indicator (u : ℝ) : epan1D u =
    (Set.Icc (-1 : ℝ) 1).indicator (fun s : ℝ ↦ (3 / 4 : ℝ) * (1 - s ^ 2)) u := by
  simp only [epan1D, Set.indicator_apply, Set.mem_Icc, abs_le]

private lemma integrable_epan1D_mul_pow (m : ℕ) :
    Integrable (fun u : ℝ ↦ epan1D u * u ^ m) volume :=
  (show (fun u : ℝ ↦ epan1D u * u ^ m) = (Set.Icc (-1 : ℝ) 1).indicator (fun s : ℝ ↦
      (3 / 4 : ℝ) * (1 - s ^ 2) * s ^ m) from funext fun u ↦ by
      rw [epan1D_eq_indicator]; by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu]) ▸
    (by fun_prop : Continuous fun s : ℝ ↦
      (3 / 4 : ℝ) * (1 - s ^ 2) * s ^ m).integrableOn_Icc.integrable_indicator measurableSet_Icc

private lemma integral_Icc_neg_one_one (g : ℝ → ℝ) :
    ∫ u : ℝ, (Set.Icc (-1 : ℝ) 1).indicator g u = ∫ t in (-1 : ℝ)..1, g t := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma ci_Icc {g : ℝ → ℝ} (hg : Continuous g := by fun_prop) :
    IntervalIntegrable g volume (-1) 1 := hg.intervalIntegrable (-1) 1

private lemma integral_epan1D : ∫ u : ℝ, epan1D u = 1 := by
  rw [funext epan1D_eq_indicator, integral_Icc_neg_one_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (ci_Icc) (ci_Icc), intervalIntegral.integral_const,
    integral_pow]; norm_num

private lemma integral_epan1D_sq : ∫ u : ℝ, epan1D u ^ 2 = 3 / 5 := by
  rw [show (fun u : ℝ ↦ epan1D u ^ 2) = (Set.Icc (-1 : ℝ) 1).indicator (fun s : ℝ ↦
      ((9 / 16 : ℝ) - (9 / 8 : ℝ) * s ^ 2) + (9 / 16 : ℝ) * s ^ 4) from funext fun u ↦ by
      rw [epan1D_eq_indicator]; by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu]; ring,
    integral_Icc_neg_one_one, intervalIntegral.integral_add (ci_Icc) (ci_Icc),
    intervalIntegral.integral_sub (ci_Icc) (ci_Icc), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]; norm_num

private noncomputable def equivEucTwoProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))

private lemma measurePreserving_equivEucTwoProd :
    MeasurePreserving equivEucTwoProd volume ((volume : Measure ℝ).prod volume) :=
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  by simpa only [Measure.volume_eq_prod, equivEucTwoProd, MeasurableEquiv.coe_trans] using
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp h1

private lemma integrable_prod2D {g₁ g₂ : ℝ → ℝ} (h₁ : Integrable g₁ volume)
    (h₂ : Integrable g₂ volume) :
    Integrable (fun ν : EuclideanSpace ℝ (Fin 2) ↦ g₁ (ν 0) * g₂ (ν 1)) volume :=
  (measurePreserving_equivEucTwoProd.integrable_comp
    (h₁.mul_prod h₂).aestronglyMeasurable).mpr (h₁.mul_prod h₂)

private lemma integral_prod2D (g₁ g₂ : ℝ → ℝ) :
    ∫ ν : EuclideanSpace ℝ (Fin 2), g₁ (ν 0) * g₂ (ν 1) = (∫ u : ℝ, g₁ u) * (∫ v : ℝ, g₂ v) := by
  change ∫ ν : EuclideanSpace ℝ (Fin 2), (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2) (equivEucTwoProd ν) = _
  rw [measurePreserving_equivEucTwoProd.integral_comp' (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2),
    integral_prod_mul]

/-- Explicit compactly supported product Epanechnikov kernel in dimension $2$. -/
noncomputable def epanechnikovProd2D (ν : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (if |ν 0| ≤ 1 then (3 / 4 : ℝ) * (1 - (ν 0) ^ 2) else 0) *
    (if |ν 1| ≤ 1 then (3 / 4 : ℝ) * (1 - (ν 1) ^ 2) else 0)

/-- Definitional equality for `ProbabilityTheory.epanechnikovProd2D`. -/
theorem epanechnikovProd2D_def : epanechnikovProd2D = fun ν : EuclideanSpace ℝ (Fin 2) ↦
    (if |ν 0| ≤ 1 then (3 / 4 : ℝ) * (1 - (ν 0) ^ 2) else 0) *
      (if |ν 1| ≤ 1 then (3 / 4 : ℝ) * (1 - (ν 1) ^ 2) else 0) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.epanechnikovProd2D`. -/
@[simp, grind =]
theorem epanechnikovProd2D_apply (ν : EuclideanSpace ℝ (Fin 2)) :
    epanechnikovProd2D ν = (if |ν 0| ≤ 1 then (3 / 4 : ℝ) * (1 - (ν 0) ^ 2) else 0) *
      (if |ν 1| ≤ 1 then (3 / 4 : ℝ) * (1 - (ν 1) ^ 2) else 0) := by rfl

/-- Compact unit $\ell_\infty$-ball support property of `ProbabilityTheory.epanechnikovProd2D`. -/
theorem epanechnikovProd2D_eq_zero_of_lpNorm_top_gt {ν : EuclideanSpace ℝ (Fin 2)}
    (hν : ¬ Convex.lpNorm ⊤ ν ≤ 1) : epanechnikovProd2D ν = 0 := by
  rw [Convex.lpNorm_top_eq] at hν
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, 1 < |ν i| := by by_contra! hall; exact hν (ciSup_le hall)
  fin_cases i <;> simp [(by simpa using hi : 1 < |ν _|).not_ge]

/-- The 2D product Epanechnikov kernel `epanechnikovProd2D` is a multivariate kernel
of order $2$. -/
theorem isHigherOrderKernel_epanechnikovProd2D : IsHigherOrderKernel 2 epanechnikovProd2D := by
  have hm : Measurable epan1D := (funext epan1D_eq_indicator) ▸
    (by fun_prop : Continuous fun s : ℝ ↦ (3 / 4 : ℝ) * (1 - s ^ 2)).measurable.indicator
      measurableSet_Icc
  have hmeas : Measurable epanechnikovProd2D :=
    (hm.comp (PiLp.continuous_apply 2 _ 0).measurable).mul
      (hm.comp (PiLp.continuous_apply 2 _ 1).measurable)
  have h0 : Integrable epan1D volume := by simpa using integrable_epan1D_mul_pow 0
  refine isHigherOrderKernel_two_of_even ⟨hmeas, integrable_prod2D h0 h0,
    (integral_prod2D epan1D epan1D).trans (by rw [integral_epan1D, mul_one])⟩
    (fun ν ↦ by simp) fun α _ ↦ ?_
  rw [show (fun ν : EuclideanSpace ℝ (Fin 2) ↦
      epanechnikovProd2D ν * MultiIndex.monomial ν.ofLp α) = fun ν ↦ (epan1D (ν 0) * ν 0 ^ α 0) *
      (epan1D (ν 1) * ν 1 ^ α 1) from funext fun ν ↦ by
    rw [MultiIndex.monomial_def, Fin.prod_univ_two]
    change (epan1D (ν 0) * epan1D (ν 1)) * (ν 0 ^ α 0 * ν 1 ^ α 1) = _; ring]
  exact integrable_prod2D (integrable_epan1D_mul_pow (α 0)) (integrable_epan1D_mul_pow (α 1))

/-- Exact squared $L^2$ norm of `epanechnikovProd2D`: $R_2(K) = (3/5)^2$. -/
theorem mvKernelSqNorm_epanechnikovProd2D :
    mvKernelSqNorm epanechnikovProd2D = (3 / 5 : ℝ) ^ 2 := by
  rw [mvKernelSqNorm_apply, show (fun ν : EuclideanSpace ℝ (Fin 2) ↦ epanechnikovProd2D ν ^ 2) =
      fun ν ↦ epan1D (ν 0) ^ 2 * epan1D (ν 1) ^ 2 from funext fun ν ↦ mul_pow _ _ _,
    integral_prod2D (fun u ↦ epan1D u ^ 2) (fun v ↦ epan1D v ^ 2), integral_epan1D_sq, sq]

end EpanechnikovWitness2D

end ProbabilityTheory
