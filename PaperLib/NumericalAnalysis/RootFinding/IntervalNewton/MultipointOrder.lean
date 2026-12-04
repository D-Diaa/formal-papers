module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convergence Orders of Classical Newton, Two-Step Newton, and King--Ostrowski Solvers

This module develops real one-point and two-point root-finding iteration maps together with their
ratio reformulations and asymptotic convergence orders around simple zeros of $C^3$ functions:

1. **Real one-point and two-point iteration maps**: classical Newton `newtonStep`, un-accelerated
   two-step Newton `twoStepNewton`, King's one-parameter fourth-order family `kingStep`,
   Ostrowski's fourth-order method `ostrowskiStep`, and the corrective factor
   `kingCorrectiveFactor` and weight `kingWeight` functions, together with fixed-point and
   reciprocal identities.
2. **Ratio reformulation of King's step**: expressing the rational weight in `kingStep` via
   `kingWeight β (f y / f x)` whenever `f x ≠ 0`, and characterizing when `kingCorrectiveFactor`
   equals `1`.
3. **Asymptotic convergence orders around simple zeros**: for $f : \mathbb{R} \to \mathbb{R}$ of
   class $C^3$ at a simple root $x^*$ ($f(x^*) = 0$, $f'(x^*) \ne 0$), quadratic order $2$ of
   `newtonStep`, exact cubic order $3$ of `twoStepNewton` (including failure of $O((x - x^*)^4)$
   whenever $f''(x^*) \ne 0$), fourth-order convergence $O((x - x^*)^4)$ of `kingStep β` for every
   parameter $\beta \in \mathbb{R}$ (and hence of `ostrowskiStep`), and concrete benchmark
   instantiations on $x \mapsto x^2 - 4$ at $x^* = 2$.

## Main definitions

* `PaperLib.RootFinding.newtonStep`: classical one-point Newton iteration
  $x - f(x) / f'(x)$.
* `PaperLib.RootFinding.twoStepNewton`: un-accelerated two-step Newton iteration
  $y - f(y) / f'(x)$ with $y = \Phi_{\mathrm{N}}(f, f'; x)$.
* `PaperLib.RootFinding.kingStep`: King's one-parameter fourth-order two-point family.
* `PaperLib.RootFinding.ostrowskiStep`: Ostrowski's fourth-order two-point method (`kingStep 0`).
* `PaperLib.RootFinding.kingCorrectiveFactor`, `PaperLib.RootFinding.kingWeight`: the corrective
  factor and reciprocal weight appearing in the ratio reformulation of King's family.

## Main results

* `PaperLib.RootFinding.newtonStep_of_eq_zero`, `PaperLib.RootFinding.twoStepNewton_of_eq_zero`,
  `PaperLib.RootFinding.kingStep_of_eq_zero`, `PaperLib.RootFinding.ostrowskiStep_of_eq_zero`,
  `PaperLib.RootFinding.ostrowskiStep_eq_kingStep_zero`,
  `PaperLib.RootFinding.kingWeight_eq_inv_kingCorrectiveFactor`,
  `PaperLib.RootFinding.kingCorrectiveFactor_mul_kingWeight`,
  `PaperLib.RootFinding.kingWeight_mul_kingCorrectiveFactor`: fixed-point and reciprocal identities.
* `PaperLib.RootFinding.kingWeight_ratio`, `PaperLib.RootFinding.kingStep_eq_ratio_form`,
  `PaperLib.RootFinding.kingCorrectiveFactor_sub_one`,
  `PaperLib.RootFinding.kingCorrectiveFactor_eq_one_iff`,
  `PaperLib.RootFinding.kingCorrectiveFactor_ne_one`: ratio reformulation of King's step.
* `PaperLib.RootFinding.tendsto_newtonStep_sub_div_sq`,
  `PaperLib.RootFinding.isBigO_newtonStep_sub_sq`, `PaperLib.RootFinding.tendsto_newtonStep`:
  quadratic order of classical Newton iteration around simple $C^3$ zeros.
* `PaperLib.RootFinding.tendsto_twoStepNewton_sub_div_cube`,
  `PaperLib.RootFinding.isBigO_twoStepNewton_sub_cube`,
  `PaperLib.RootFinding.not_isBigO_twoStepNewton_sub_pow_four`,
  `PaperLib.RootFinding.tendsto_twoStepNewton`: exact cubic order of two-step Newton iteration.
* `PaperLib.RootFinding.isBigO_kingStep_sub_pow_four`,
  `PaperLib.RootFinding.isBigO_ostrowskiStep_sub_pow_four`,
  `PaperLib.RootFinding.tendsto_kingStep`, `PaperLib.RootFinding.tendsto_ostrowskiStep`:
  fourth-order convergence of King's family and Ostrowski's method around simple $C^3$ zeros.
* `PaperLib.RootFinding.isBigO_kingStep_sq_sub_four`,
  `PaperLib.RootFinding.not_isBigO_twoStepNewton_sq_sub_four`: concrete benchmark instantiations
  on $x \mapsto x^2 - 4$ at $x^* = 2$.

## References

* J. F. Traub, *Iterative Methods for the Solution of Equations*, Prentice-Hall, Englewood Cliffs,
  NJ, 1964.
* A. M. Ostrowski, *Solution of Equations in Euclidean and Banach Spaces*, Academic Press,
  New York, 1973.
* R. F. King, *A family of fourth order methods for nonlinear equations*, SIAM J. Numer. Anal.
  **10** (1973), no. 5, 876--879, DOI `10.1137/0710072`.
* M. S. Petković, B. Neta, L. D. Petković, and J. Dunić, *Multipoint methods for solving nonlinear
  equations: A survey*, Appl. Math. Comput. **226** (2014), 635--660,
  DOI `10.1016/j.amc.2013.10.072`.

## Tags

root-finding, Newton method, two-step Newton method, King family, Ostrowski method,
multipoint iteration, convergence order
-/

public section

open Filter Set
open scoped Asymptotics Topology

namespace PaperLib.RootFinding

/-! ### 1. Real Newton, Two-Step Newton, and King--Ostrowski Iteration Maps -/

/-- One step of classical real Newton iteration $\Phi_{\mathrm{N}}(f, f'; x) = x - f(x) / f'(x)$. -/
noncomputable def newtonStep (f f' : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - f x / f' x

/-- Unfolding identity for `newtonStep`. -/
theorem newtonStep_def (f f' : ℝ → ℝ) (x : ℝ) :
    newtonStep f f' x = x - f x / f' x := by rfl

/-- One step of the un-accelerated two-step Newton iteration
$\Phi_{2\mathrm{N}}(f, f'; x) = y - f(y) / f'(x)$ with $y = \Phi_{\mathrm{N}}(f, f'; x)$, reusing
the base derivative $f'(x)$. -/
noncomputable def twoStepNewton (f f' : ℝ → ℝ) (x : ℝ) : ℝ :=
  let y := newtonStep f f' x
  y - f y / f' x

/-- Unfolding identity for `twoStepNewton`. -/
theorem twoStepNewton_def (f f' : ℝ → ℝ) (x : ℝ) :
    twoStepNewton f f' x = newtonStep f f' x - f (newtonStep f f' x) / f' x := by rfl

/-- One step of King's fourth-order two-point family with parameter $\beta \in \mathbb{R}$,
$\Phi_{\mathrm{K},\beta}(f, f'; x) = y - \frac{f(x) + \beta f(y)}{f(x) + (\beta - 2) f(y)}
\cdot \frac{f(y)}{f'(x)}$ where $y = \Phi_{\mathrm{N}}(f, f'; x)$. -/
noncomputable def kingStep (β : ℝ) (f f' : ℝ → ℝ) (x : ℝ) : ℝ :=
  let y := newtonStep f f' x
  y - (f x + β * f y) / (f x + (β - 2) * f y) * (f y / f' x)

/-- Unfolding identity for `kingStep`. -/
theorem kingStep_def (β : ℝ) (f f' : ℝ → ℝ) (x : ℝ) :
    kingStep β f f' x =
      newtonStep f f' x -
        (f x + β * f (newtonStep f f' x)) / (f x + (β - 2) * f (newtonStep f f' x)) *
          (f (newtonStep f f' x) / f' x) := by rfl

/-- One step of Ostrowski's fourth-order two-point method, defined as the $\beta = 0$ member of
King's family `kingStep 0`. -/
noncomputable def ostrowskiStep (f f' : ℝ → ℝ) (x : ℝ) : ℝ :=
  kingStep 0 f f' x

/-- Unfolding identity for `ostrowskiStep`. -/
theorem ostrowskiStep_def (f f' : ℝ → ℝ) (x : ℝ) :
    ostrowskiStep f f' x = kingStep 0 f f' x := by rfl

/-- Ostrowski's iteration map coincides with `kingStep 0`. -/
theorem ostrowskiStep_eq_kingStep_zero (f f' : ℝ → ℝ) :
    ostrowskiStep f f' = kingStep 0 f f' := by rfl

/-- The denominator-rescaling corrective factor
$c_\beta(t) = (1 + (\beta - 2)t) / (1 + \beta t)$ associated with King's family at ratio $t$. -/
noncomputable def kingCorrectiveFactor (β t : ℝ) : ℝ :=
  (1 + (β - 2) * t) / (1 + β * t)

/-- Unfolding identity for `kingCorrectiveFactor`. -/
theorem kingCorrectiveFactor_def (β t : ℝ) :
    kingCorrectiveFactor β t = (1 + (β - 2) * t) / (1 + β * t) := by rfl

/-- The multiplier weight $w_\beta(t) = (1 + \beta t) / (1 + (\beta - 2)t)$ appearing in the
ratio form of King's corrector step at ratio $t = f(y) / f(x)$. -/
noncomputable def kingWeight (β t : ℝ) : ℝ :=
  (1 + β * t) / (1 + (β - 2) * t)

/-- Unfolding identity for `kingWeight`. -/
theorem kingWeight_def (β t : ℝ) :
    kingWeight β t = (1 + β * t) / (1 + (β - 2) * t) := by rfl

/-- Every zero of `f` is a fixed point of `newtonStep`. -/
@[simp, grind =]
theorem newtonStep_of_eq_zero {f f' : ℝ → ℝ} {xStar : ℝ} (h : f xStar = 0) :
    newtonStep f f' xStar = xStar := by
  simp [newtonStep, h]

/-- Every zero of `f` is a fixed point of `twoStepNewton`. -/
@[simp, grind =]
theorem twoStepNewton_of_eq_zero {f f' : ℝ → ℝ} {xStar : ℝ} (h : f xStar = 0) :
    twoStepNewton f f' xStar = xStar := by
  simp [twoStepNewton, h]

/-- Every zero of `f` is a fixed point of `kingStep β`. -/
@[simp, grind =]
theorem kingStep_of_eq_zero {β : ℝ} {f f' : ℝ → ℝ} {xStar : ℝ} (h : f xStar = 0) :
    kingStep β f f' xStar = xStar := by
  simp [kingStep, h]

/-- Every zero of `f` is a fixed point of `ostrowskiStep`. -/
@[simp, grind =]
theorem ostrowskiStep_of_eq_zero {f f' : ℝ → ℝ} {xStar : ℝ} (h : f xStar = 0) :
    ostrowskiStep f f' xStar = xStar := by
  simp [ostrowskiStep, h]

/-- At zero ratio $t = 0$, King's corrective factor equals $1$. -/
@[simp, grind =]
theorem kingCorrectiveFactor_zero (β : ℝ) : kingCorrectiveFactor β 0 = 1 := by
  simp [kingCorrectiveFactor]

/-- At zero ratio $t = 0$, King's multiplier weight equals $1$. -/
@[simp, grind =]
theorem kingWeight_zero (β : ℝ) : kingWeight β 0 = 1 := by
  simp [kingWeight]

/-- The King weight $w_\beta(t)$ is the exact multiplicative inverse of the corrective factor
$c_\beta(t)$ for all $\beta, t \in \mathbb{R}$. -/
theorem kingWeight_eq_inv_kingCorrectiveFactor (β t : ℝ) :
    kingWeight β t = (kingCorrectiveFactor β t)⁻¹ := by
  rw [kingWeight_def, kingCorrectiveFactor_def, inv_div]

/-- When both denominators $1 + \beta t$ and $1 + (\beta - 2)t$ are nonzero, the corrective factor
and King weight multiply to $1$. -/
theorem kingCorrectiveFactor_mul_kingWeight (β : ℝ) {t : ℝ}
    (h₁ : 1 + β * t ≠ 0) (h₂ : 1 + (β - 2) * t ≠ 0) :
    kingCorrectiveFactor β t * kingWeight β t = 1 := by
  rw [kingCorrectiveFactor_def, kingWeight_def]
  field_simp

/-- Symmetric inverse identity: when $1 + \beta t \ne 0$ and $1 + (\beta - 2)t \ne 0$, the product
$w_\beta(t) \cdot c_\beta(t)$ equals $1$. -/
theorem kingWeight_mul_kingCorrectiveFactor (β : ℝ) {t : ℝ}
    (h₁ : 1 + β * t ≠ 0) (h₂ : 1 + (β - 2) * t ≠ 0) :
    kingWeight β t * kingCorrectiveFactor β t = 1 := by
  rw [mul_comm]
  exact kingCorrectiveFactor_mul_kingWeight β h₁ h₂

/-! ### 2. Ratio Reformulation of King's Step and Corrective Factor Properties -/

/-- Whenever $f(x) \ne 0$, dividing numerator and denominator by $f(x)$ rewrites King's rational
factor $(f(x) + \beta f(y)) / (f(x) + (\beta - 2) f(y))$ as $w_\beta(f(y) / f(x))$. -/
theorem kingWeight_ratio {f : ℝ → ℝ} (β : ℝ) {x y : ℝ} (hfx : f x ≠ 0) :
    (f x + β * f y) / (f x + (β - 2) * f y) = kingWeight β (f y / f x) := by
  rw [kingWeight_def]
  have hnum : 1 + β * (f y / f x) = (f x + β * f y) / f x := by
    field_simp
  have hden : 1 + (β - 2) * (f y / f x) = (f x + (β - 2) * f y) / f x := by
    field_simp
  rw [hnum, hden, div_div_div_cancel_right₀ hfx]

/-- Ratio reformulation of `kingStep`: whenever $f(x) \ne 0$, King's step equals
$y - w_\beta(f(y) / f(x)) \cdot (f(y) / f'(x))$ with $y = \Phi_{\mathrm{N}}(f, f'; x)$. -/
theorem kingStep_eq_ratio_form (β : ℝ) {f f' : ℝ → ℝ} {x : ℝ} (hfx : f x ≠ 0) :
    kingStep β f f' x =
      newtonStep f f' x -
        kingWeight β (f (newtonStep f f' x) / f x) * (f (newtonStep f f' x) / f' x) := by
  rw [kingStep_def, kingWeight_ratio β hfx]

/-- Deviation of King's corrective factor from unity: when $1 + \beta t \ne 0$,
$c_\beta(t) - 1 = -2t / (1 + \beta t)$. -/
theorem kingCorrectiveFactor_sub_one (β : ℝ) {t : ℝ} (hden : 1 + β * t ≠ 0) :
    kingCorrectiveFactor β t - 1 = -2 * t / (1 + β * t) := by
  rw [kingCorrectiveFactor_def, div_sub_one hden]
  congr 1
  ring

/-- When $1 + \beta t \ne 0$, King's corrective factor $c_\beta(t)$ equals $1$ (corresponding to
un-accelerated two-step Newton) if and only if the function-value ratio $t$ vanishes. -/
theorem kingCorrectiveFactor_eq_one_iff (β : ℝ) {t : ℝ} (hden : 1 + β * t ≠ 0) :
    kingCorrectiveFactor β t = 1 ↔ t = 0 := by
  rw [← sub_eq_zero, kingCorrectiveFactor_sub_one β hden, div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun ht ↦ Or.inl (by simp [ht])⟩
  rcases h with hnum | hfalse
  · linarith
  · exact (hden hfalse).elim

/-- Whenever $t \ne 0$ and $1 + \beta t \ne 0$, King's corrective factor strictly differs from the
un-accelerated choice $c = 1$. -/
theorem kingCorrectiveFactor_ne_one (β : ℝ) {t : ℝ} (ht : t ≠ 0) (hden : 1 + β * t ≠ 0) :
    kingCorrectiveFactor β t ≠ 1 :=
  mt (kingCorrectiveFactor_eq_one_iff β hden).mp ht

/-! ### 3. Asymptotic Convergence Orders Around Simple Zeros -/

section AsymptoticHelpers

private lemma isLittleO_pow_sub_lt {xStar : ℝ} {n m : ℕ} (hnm : n < m) :
    (fun x : ℝ ↦ (x - xStar) ^ m) =o[𝓝 xStar] (fun x : ℝ ↦ (x - xStar) ^ n) := by
  have h := Asymptotics.isLittleO_pow_sub_pow_sub xStar hnm
  simp_rw [← norm_pow] at h
  exact Asymptotics.isLittleO_norm_norm.mp h

private lemma isBigO_pow_sub_le {xStar : ℝ} {n m : ℕ} (hnm : n ≤ m) :
    (fun x : ℝ ↦ (x - xStar) ^ m) =O[𝓝 xStar] (fun x : ℝ ↦ (x - xStar) ^ n) := by
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · exact Asymptotics.isBigO_refl _ _
  · exact (isLittleO_pow_sub_lt hlt).isBigO

private lemma isBigO_nhds_of_nhds_ne {g : ℝ → ℝ} {xStar : ℝ} {k : ℕ} (hk : k ≠ 0)
    (hg0 : g xStar = 0) (h : g =O[𝓝[≠] xStar] (fun x ↦ (x - xStar) ^ k)) :
    g =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ k) := by
  obtain ⟨c, hc⟩ := h.isBigOWith
  have hinsert : insert xStar ({xStar}ᶜ : Set ℝ) = univ := by
    ext x
    by_cases hx : x = xStar <;> simp [hx]
  have hc' : Asymptotics.IsBigOWith c (𝓝 xStar) g (fun x ↦ (x - xStar) ^ k) := by
    rw [← nhdsWithin_univ, ← hinsert]
    refine hc.insert ?_
    simp only [hg0, sub_self, zero_pow hk, norm_zero, mul_zero, le_rfl]
  exact hc'.isBigO

private lemma tendsto_div_pow_of_sub_isBigO {g : ℝ → ℝ} {xStar L : ℝ} {k : ℕ}
    (h : (fun x ↦ g x - L * (x - xStar) ^ k) =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ (k + 1))) :
    Tendsto (fun x ↦ g x / (x - xStar) ^ k) (𝓝[≠] xStar) (𝓝 L) := by
  have ho : (fun x ↦ g x - L * (x - xStar) ^ k) =o[𝓝[≠] xStar] (fun x ↦ (x - xStar) ^ k) :=
    (h.trans_isLittleO (isLittleO_pow_sub_lt (Nat.lt_succ_self k))).mono nhdsWithin_le_nhds
  have hdiv : Tendsto (fun x ↦ (g x - L * (x - xStar) ^ k) / (x - xStar) ^ k + L)
      (𝓝[≠] xStar) (𝓝 (0 + L)) :=
    ho.tendsto_div_nhds_zero.add_const L
  rw [zero_add] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hne : (x - xStar) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hx)
  field_simp
  ring

private lemma tendsto_of_sub_isBigO_pow {g : ℝ → ℝ} {xStar : ℝ} {k : ℕ} (hk : k ≠ 0)
    (h : (fun x ↦ g x - xStar) =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ k)) :
    Tendsto g (𝓝 xStar) (𝓝 xStar) := by
  have hcont : Continuous fun x : ℝ ↦ (x - xStar) ^ k :=
    (continuous_id.sub continuous_const).pow k
  have hp : Tendsto (fun x : ℝ ↦ (x - xStar) ^ k) (𝓝 xStar) (𝓝 0) := by
    simpa only [sub_self, zero_pow hk] using hcont.tendsto xStar
  exact tendsto_sub_nhds_zero_iff.mp (h.trans_tendsto hp)

private lemma exists_open_Ioo_contDiffOn_three {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) :
    ∃ δ > 0, ContDiffOn ℝ (3 : ℕ) f (Ioo (xStar - δ) (xStar + δ)) := by
  obtain ⟨u, hu_open, hx_u, hfu⟩ := hf.contDiffOn' (m := (3 : ℕ)) le_rfl (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu_open xStar hx_u
  refine ⟨δ, hδ, hfu.mono fun y hy ↦ ⟨Or.inr (mem_univ y), hball ?_⟩⟩
  rcases hy with ⟨hy1, hy2⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

private lemma taylor_two_isBigO_of_contDiffAt_three {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0) :
    (fun x ↦ f x - (deriv f xStar * (x - xStar) + (deriv^[2] f xStar / 2) * (x - xStar) ^ 2))
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 3) := by
  obtain ⟨δ, hδ, hfs⟩ := exists_open_Ioo_contDiffOn_three hf
  have hx_s : xStar ∈ Ioo (xStar - δ) (xStar + δ) := ⟨by linarith, by linarith⟩
  have hnhds : 𝓝[Ioo (xStar - δ) (xStar + δ)] xStar = 𝓝 xStar :=
    nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx_s)
  have ho := taylor_isLittleO (convex_Ioo _ _) hx_s hfs
  rw [hnhds] at ho
  have hd1 : iteratedDerivWithin 1 f (Ioo (xStar - δ) (xStar + δ)) xStar = deriv f xStar :=
    iteratedDerivWithin_of_isOpen_eq_iterate isOpen_Ioo hx_s
  have hd2 : iteratedDerivWithin 2 f (Ioo (xStar - δ) (xStar + δ)) xStar = deriv^[2] f xStar :=
    iteratedDerivWithin_of_isOpen_eq_iterate isOpen_Ioo hx_s
  let c₃ : ℝ := ((2 + 1 : ℝ) * (2 : ℕ).factorial)⁻¹ *
    iteratedDerivWithin 3 f (Ioo (xStar - δ) (xStar + δ)) xStar
  have hsum := ho.isBigO.add (Asymptotics.isBigO_const_mul_self c₃ (fun x ↦ (x - xStar) ^ 3) _)
  refine hsum.congr_left fun x ↦ ?_
  simp only [c₃, taylorWithinEval_succ, taylor_within_zero_eval, hd1, hd2, hroot, smul_eq_mul,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma deriv_taylor_one_isBigO_of_contDiffAt_three {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) :
    (fun x ↦ deriv f x - (deriv f xStar + deriv^[2] f xStar * (x - xStar)))
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 2) := by
  obtain ⟨δ, hδ, hfs⟩ := exists_open_Ioo_contDiffOn_three hf
  have hx_s : xStar ∈ Ioo (xStar - δ) (xStar + δ) := ⟨by linarith, by linarith⟩
  have hnhds : 𝓝[Ioo (xStar - δ) (xStar + δ)] xStar = 𝓝 xStar :=
    nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx_s)
  have hds : ContDiffOn ℝ (2 : ℕ) (deriv f) (Ioo (xStar - δ) (xStar + δ)) :=
    hfs.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have ho := taylor_isLittleO (convex_Ioo _ _) hx_s hds
  rw [hnhds] at ho
  have hd1 : iteratedDerivWithin 1 (deriv f) (Ioo (xStar - δ) (xStar + δ)) xStar =
      deriv^[2] f xStar :=
    iteratedDerivWithin_of_isOpen_eq_iterate (f := deriv f) (n := 1) isOpen_Ioo hx_s
  let c₂ : ℝ := ((1 + 1 : ℝ) * (1 : ℕ).factorial)⁻¹ *
    iteratedDerivWithin 2 (deriv f) (Ioo (xStar - δ) (xStar + δ)) xStar
  have hsum := ho.isBigO.add (Asymptotics.isBigO_const_mul_self c₂ (fun x ↦ (x - xStar) ^ 2) _)
  refine hsum.congr_left fun x ↦ ?_
  simp only [c₂, taylorWithinEval_succ, taylor_within_zero_eval, hd1, smul_eq_mul,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  ring

private lemma deriv_sub_isBigO_sub {f : ℝ → ℝ} {xStar : ℝ} (hf : ContDiffAt ℝ 3 f xStar) :
    (fun x ↦ deriv f x - deriv f xStar) =O[𝓝 xStar] (fun x ↦ x - xStar) := by
  have h1 := (deriv_taylor_one_isBigO_of_contDiffAt_three hf).trans
    ((isBigO_pow_sub_le (xStar := xStar) (by omega : 1 ≤ 2)).congr_right fun x ↦ pow_one _)
  have h2 := Asymptotics.isBigO_const_mul_self (deriv^[2] f xStar) (fun x ↦ x - xStar) (𝓝 xStar)
  exact (h1.add h2).congr_left fun x ↦ by ring

private lemma tendsto_deriv_of_contDiffAt_three {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) :
    Tendsto (deriv f) (𝓝 xStar) (𝓝 (deriv f xStar)) := by
  have hcont : Continuous fun x : ℝ ↦ x - xStar := continuous_id.sub continuous_const
  have hp : Tendsto (fun x : ℝ ↦ x - xStar) (𝓝 xStar) (𝓝 0) := by
    simpa only [sub_self] using hcont.tendsto xStar
  exact tendsto_sub_nhds_zero_iff.mp ((deriv_sub_isBigO_sub hf).trans_tendsto hp)

private lemma inv_deriv_isBigO_one {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hderiv : deriv f xStar ≠ 0) :
    (fun x ↦ (deriv f x)⁻¹) =O[𝓝 xStar] (fun _ ↦ (1 : ℝ)) :=
  ((tendsto_deriv_of_contDiffAt_three hf).inv₀ hderiv).isBigO_one ℝ

private lemma eventually_deriv_ne_zero {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hderiv : deriv f xStar ≠ 0) :
    ∀ᶠ x in 𝓝 xStar, deriv f x ≠ 0 :=
  (tendsto_deriv_of_contDiffAt_three hf).eventually_ne hderiv

private lemma isBigO_newtonStep_sub_quad {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0) (hderiv : deriv f xStar ≠ 0) :
    (fun x ↦ (newtonStep f (deriv f) x - xStar) -
        (deriv^[2] f xStar / (2 * deriv f xStar)) * (x - xStar) ^ 2)
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 3) := by
  set d₁ := deriv f xStar
  set d₂ := deriv^[2] f xStar
  set c₂ := d₂ / (2 * d₁)
  have hc₂d₁ : c₂ * d₁ = d₂ / 2 := by
    simp only [c₂]
    field_simp
  have h_ft := taylor_two_isBigO_of_contDiffAt_three hf hroot
  have h_dt := deriv_taylor_one_isBigO_of_contDiffAt_three hf
  have h_ed : (fun x ↦ (x - xStar) * (deriv f x - (d₁ + d₂ * (x - xStar))))
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 3) :=
    ((Asymptotics.isBigO_refl (fun x ↦ x - xStar) _).mul h_dt).congr_right fun x ↦ by ring
  have hN₁ : (fun x ↦ ((x - xStar) * deriv f x - f x) - (d₂ / 2) * (x - xStar) ^ 2)
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 3) :=
    (h_ed.sub h_ft).congr_left fun x ↦ by ring
  have hN₂ : (fun x ↦ c₂ * (x - xStar) ^ 2 * (deriv f x - d₁))
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 3) := by
    have hsq := Asymptotics.isBigO_const_mul_self c₂ (fun x ↦ (x - xStar) ^ 2) (𝓝 xStar)
    exact (hsq.mul (deriv_sub_isBigO_sub hf)).congr_right fun x ↦ by ring
  have hnum : (fun x ↦ ((x - xStar) * deriv f x - f x) - c₂ * (x - xStar) ^ 2 * deriv f x)
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 3) :=
    (hN₁.sub hN₂).congr_left fun x ↦ by
      calc
        (((x - xStar) * deriv f x - f x) - d₂ / 2 * (x - xStar) ^ 2) -
            c₂ * (x - xStar) ^ 2 * (deriv f x - d₁)
          = ((x - xStar) * deriv f x - f x) - c₂ * (x - xStar) ^ 2 * deriv f x +
              (c₂ * d₁ - d₂ / 2) * (x - xStar) ^ 2 := by ring
        _ = ((x - xStar) * deriv f x - f x) - c₂ * (x - xStar) ^ 2 * deriv f x := by
          rw [hc₂d₁, sub_self, zero_mul, add_zero]
  have hprod := (hnum.mul (inv_deriv_isBigO_one hf hderiv)).congr_right fun x ↦ mul_one _
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_deriv_ne_zero hf hderiv] with x hdx
  rw [newtonStep_def]
  field_simp
  ring

end AsymptoticHelpers

section AsymptoticOrders

variable {f : ℝ → ℝ} {xStar : ℝ}

/-- Around a simple zero $x^*$ of a $C^3$ function $f$, the quadratically scaled error of
classical Newton iteration converges to $f''(x^*) / (2 f'(x^*))$ along $x \to x^*$ ($x \ne x^*$). -/
theorem tendsto_newtonStep_sub_div_sq (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0)
    (hderiv : deriv f xStar ≠ 0) :
    Tendsto (fun x ↦ (newtonStep f (deriv f) x - xStar) / (x - xStar) ^ 2) (𝓝[≠] xStar)
      (𝓝 (deriv^[2] f xStar / (2 * deriv f xStar))) :=
  tendsto_div_pow_of_sub_isBigO (isBigO_newtonStep_sub_quad hf hroot hderiv)

/-- Around a simple zero $x^*$ of a $C^3$ function $f$, classical Newton iteration converges with
at least quadratic order: $\Phi_{\mathrm{N}}(f, f'; x) - x^* = O((x - x^*)^2)$. -/
theorem isBigO_newtonStep_sub_sq (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0)
    (hderiv : deriv f xStar ≠ 0) :
    (fun x ↦ newtonStep f (deriv f) x - xStar) =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 2) := by
  have h1 := (isBigO_newtonStep_sub_quad hf hroot hderiv).trans
    (isBigO_pow_sub_le (by omega : 2 ≤ 3))
  have h2 := Asymptotics.isBigO_const_mul_self
    (deriv^[2] f xStar / (2 * deriv f xStar)) (fun x ↦ (x - xStar) ^ 2) (𝓝 xStar)
  exact (h1.add h2).congr_left fun x ↦ sub_add_cancel _ _

/-- Around a simple zero $x^*$ of a $C^3$ function $f$, classical Newton iteration is continuous
at $x^*$ and converges to $x^*$ as $x \to x^*$. -/
theorem tendsto_newtonStep (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0)
    (hderiv : deriv f xStar ≠ 0) :
    Tendsto (newtonStep f (deriv f)) (𝓝 xStar) (𝓝 xStar) :=
  tendsto_of_sub_isBigO_pow (by omega : 2 ≠ 0) (isBigO_newtonStep_sub_sq hf hroot hderiv)

private lemma isBigO_comp_newtonStep_sub_linear (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0)
    (hderiv : deriv f xStar ≠ 0) :
    (fun x ↦ f (newtonStep f (deriv f) x) -
        deriv f xStar * (newtonStep f (deriv f) x - xStar))
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 4) := by
  have h_ft := (taylor_two_isBigO_of_contDiffAt_three hf hroot).trans
    (isBigO_pow_sub_le (by omega : 2 ≤ 3))
  have h_quad := Asymptotics.isBigO_const_mul_self (deriv^[2] f xStar / 2)
    (fun z ↦ (z - xStar) ^ 2) (𝓝 xStar)
  have h_lin : (fun z ↦ f z - deriv f xStar * (z - xStar))
      =O[𝓝 xStar] (fun z ↦ (z - xStar) ^ 2) :=
    (h_ft.add h_quad).congr_left fun z ↦ by ring
  have h_comp := h_lin.comp_tendsto (tendsto_newtonStep hf hroot hderiv)
  have h_ey4 : (fun x ↦ (newtonStep f (deriv f) x - xStar) ^ 2)
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 4) :=
    ((isBigO_newtonStep_sub_sq hf hroot hderiv).pow 2).congr_right fun x ↦ by ring
  exact h_comp.trans h_ey4

private lemma isBigO_twoStepNewton_sub_cubic (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0)
    (hderiv : deriv f xStar ≠ 0) :
    (fun x ↦ (twoStepNewton f (deriv f) x - xStar) -
        2 * (deriv^[2] f xStar / (2 * deriv f xStar)) ^ 2 * (x - xStar) ^ 3)
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 4) := by
  set d₁ := deriv f xStar
  set d₂ := deriv^[2] f xStar
  set c₂ := d₂ / (2 * d₁)
  set y := newtonStep f (deriv f)
  have hd₂ : 2 * d₁ * c₂ = d₂ := by
    simp only [c₂]
    field_simp
  have h_ey_quad := isBigO_newtonStep_sub_quad hf hroot hderiv
  have h_d_sub := deriv_sub_isBigO_sub hf
  have h_d_tay := deriv_taylor_one_isBigO_of_contDiffAt_three hf
  have h_fy := isBigO_comp_newtonStep_sub_linear hf hroot hderiv
  have h₁ : (fun x ↦ ((y x - xStar) - c₂ * (x - xStar) ^ 2) * (deriv f x - d₁))
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 4) :=
    (h_ey_quad.mul h_d_sub).congr_right fun x ↦ by ring
  have h₂ : (fun x ↦ c₂ * (x - xStar) ^ 2 * (deriv f x - (d₁ + d₂ * (x - xStar))))
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 4) :=
    ((Asymptotics.isBigO_const_mul_self c₂ (fun x ↦ (x - xStar) ^ 2) _).mul h_d_tay).congr_right
      fun x ↦ by ring
  have h₄ : (fun x ↦ (2 * c₂ ^ 2) * (x - xStar) ^ 3 * (deriv f x - d₁))
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 4) :=
    ((Asymptotics.isBigO_const_mul_self (2 * c₂ ^ 2) (fun x ↦ (x - xStar) ^ 3) _).mul
      h_d_sub).congr_right fun x ↦ by ring
  have hnum : (fun x ↦ ((y x - xStar) * (deriv f x - d₁) - (f (y x) - d₁ * (y x - xStar))) -
        2 * c₂ ^ 2 * (x - xStar) ^ 3 * deriv f x)
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 4) :=
    (((h₁.add h₂).sub h_fy).sub h₄).congr_left fun x ↦ by
      rw [← hd₂]
      ring
  have hprod := (hnum.mul (inv_deriv_isBigO_one hf hderiv)).congr_right fun x ↦ mul_one _
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_deriv_ne_zero hf hderiv] with x hdx
  simp only [twoStepNewton_def, y]
  field_simp
  ring

/-- Around a simple zero $x^*$ of a $C^3$ function $f$, the cubically scaled error of the
un-accelerated two-step Newton iteration converges to $2 c_2^2$ with
$c_2 = f''(x^*) / (2 f'(x^*))$ along $x \to x^*$ ($x \ne x^*$). -/
theorem tendsto_twoStepNewton_sub_div_cube (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0)
    (hderiv : deriv f xStar ≠ 0) :
    Tendsto (fun x ↦ (twoStepNewton f (deriv f) x - xStar) / (x - xStar) ^ 3) (𝓝[≠] xStar)
      (𝓝 (2 * (deriv^[2] f xStar / (2 * deriv f xStar)) ^ 2)) :=
  tendsto_div_pow_of_sub_isBigO (isBigO_twoStepNewton_sub_cubic hf hroot hderiv)

/-- Around a simple zero $x^*$ of a $C^3$ function $f$, the un-accelerated two-step Newton
iteration converges with at least cubic order:
$\Phi_{2\mathrm{N}}(f, f'; x) - x^* = O((x - x^*)^3)$. -/
theorem isBigO_twoStepNewton_sub_cube (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0)
    (hderiv : deriv f xStar ≠ 0) :
    (fun x ↦ twoStepNewton f (deriv f) x - xStar) =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 3) := by
  have h1 := (isBigO_twoStepNewton_sub_cubic hf hroot hderiv).trans
    (isBigO_pow_sub_le (by omega : 3 ≤ 4))
  have h2 := Asymptotics.isBigO_const_mul_self
    (2 * (deriv^[2] f xStar / (2 * deriv f xStar)) ^ 2) (fun x ↦ (x - xStar) ^ 3) (𝓝 xStar)
  exact (h1.add h2).congr_left fun x ↦ sub_add_cancel _ _

/-- Around a simple zero $x^*$ of a $C^3$ function $f$, the two-step Newton iteration converges to
$x^*$ as $x \to x^*$. -/
theorem tendsto_twoStepNewton (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0)
    (hderiv : deriv f xStar ≠ 0) :
    Tendsto (twoStepNewton f (deriv f)) (𝓝 xStar) (𝓝 xStar) :=
  tendsto_of_sub_isBigO_pow (by omega : 3 ≠ 0) (isBigO_twoStepNewton_sub_cube hf hroot hderiv)

/-- Sharpness of cubic convergence for un-accelerated two-step Newton ($c = 1$): whenever
$f''(x^*) \ne 0$ at a simple zero $x^*$ of a $C^3$ function $f$, the error
$\Phi_{2\mathrm{N}}(f, f'; x) - x^*$ is strictly cubic and fails to be $O((x - x^*)^4)$. -/
theorem not_isBigO_twoStepNewton_sub_pow_four (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0)
    (hderiv : deriv f xStar ≠ 0) (hderiv2 : deriv^[2] f xStar ≠ 0) :
    ¬ ((fun x ↦ twoStepNewton f (deriv f) x - xStar) =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 4)) := by
  intro h4
  have ho : (fun x ↦ twoStepNewton f (deriv f) x - xStar)
      =o[𝓝[≠] xStar] (fun x ↦ (x - xStar) ^ 3) :=
    (h4.trans_isLittleO (isLittleO_pow_sub_lt (by omega : 3 < 4))).mono nhdsWithin_le_nhds
  have hlim0 := ho.tendsto_div_nhds_zero
  have hlimc := tendsto_twoStepNewton_sub_div_cube hf hroot hderiv
  have heq : 2 * (deriv^[2] f xStar / (2 * deriv f xStar)) ^ 2 = 0 :=
    tendsto_nhds_unique hlimc hlim0
  have hne : 2 * (deriv^[2] f xStar / (2 * deriv f xStar)) ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (div_ne_zero hderiv2 (mul_ne_zero two_ne_zero hderiv)))
  exact hne heq

private lemma sub_isBigO_self_of_contDiffAt_three (hf : ContDiffAt ℝ 3 f xStar)
    (hroot : f xStar = 0) (hderiv : deriv f xStar ≠ 0) :
    (fun x ↦ x - xStar) =O[𝓝 xStar] f := by
  set d₁ := deriv f xStar
  have h_ft := (taylor_two_isBigO_of_contDiffAt_three hf hroot).trans
    (isBigO_pow_sub_le (by omega : 2 ≤ 3))
  have h_quad := Asymptotics.isBigO_const_mul_self (deriv^[2] f xStar / 2)
    (fun x ↦ (x - xStar) ^ 2) (𝓝 xStar)
  have h_sub_sq : (fun x ↦ f x - d₁ * (x - xStar)) =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 2) :=
    (h_ft.add h_quad).congr_left fun x ↦ by ring
  have h_little : (fun x ↦ f x - d₁ * (x - xStar)) =o[𝓝 xStar] (fun x ↦ d₁ * (x - xStar)) := by
    have h1 : (fun x ↦ (x - xStar) ^ 2) =o[𝓝 xStar] (fun x ↦ x - xStar) :=
      (isLittleO_pow_sub_lt (xStar := xStar) (by omega : 1 < 2)).congr_right fun x ↦ pow_one _
    exact (h_sub_sq.trans_isLittleO h1).const_mul_right hderiv
  have h_d1 : (fun x ↦ d₁ * (x - xStar)) =O[𝓝 xStar] f :=
    h_little.right_isBigO_add.congr_right fun x ↦ sub_add_cancel (f x) _
  exact (Asymptotics.isBigO_const_mul_left_iff hderiv).mp h_d1

private lemma kingWeight_taylor_identity (β t c₂ e : ℝ) (h : 1 + (β - 2) * t ≠ 0) :
    (2 * (t - c₂ * e) - 2 * (β - 2) * c₂ * e * t) * (1 + (β - 2) * t)⁻¹ =
      kingWeight β t - (1 + 2 * c₂ * e) := by
  rw [kingWeight_def, ← div_eq_mul_inv, div_eq_iff h, sub_mul, div_mul_cancel₀ _ h]
  ring

private lemma kingStep_error_decomp (y xStar fy f' d₁ w : ℝ) (hf' : f' ≠ 0) :
    (y - xStar) * (f' - d₁ * w) * f'⁻¹ - w * (fy - d₁ * (y - xStar)) * f'⁻¹ =
      (y - w * (fy / f')) - xStar := by
  have h1 : ((y - w * (fy / f')) - xStar) * f' =
      (y - xStar) * f' - w * (fy / f' * f') := by ring
  rw [div_mul_cancel₀ _ hf'] at h1
  calc
    (y - xStar) * (f' - d₁ * w) * f'⁻¹ - w * (fy - d₁ * (y - xStar)) * f'⁻¹
      = ((y - xStar) * f' - w * fy) * f'⁻¹ := by ring
    _ = ((y - w * (fy / f')) - xStar) * f' * f'⁻¹ := by rw [← h1]
    _ = (y - w * (fy / f')) - xStar := mul_inv_cancel_right₀ hf' _

/-- Fourth-order convergence of King's two-point family: for every parameter $\beta \in \mathbb{R}$
and every $C^3$ function $f$ at a simple zero $x^*$, the King step satisfies
$\Phi_{\mathrm{K},\beta}(f, f'; x) - x^* = O((x - x^*)^4)$. -/
theorem isBigO_kingStep_sub_pow_four (β : ℝ) (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0)
    (hderiv : deriv f xStar ≠ 0) :
    (fun x ↦ kingStep β f (deriv f) x - xStar) =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 4) := by
  set d₁ := deriv f xStar
  set d₂ := deriv^[2] f xStar
  set c₂ := d₂ / (2 * d₁)
  set y := newtonStep f (deriv f)
  set ratio : ℝ → ℝ := fun x ↦ f (y x) / f x
  have hd₁c₂ : d₁ * (2 * c₂) = d₂ := by
    simp only [c₂]
    field_simp
  -- Step 1: On `𝓝[≠] xStar`, `f x ≠ 0` eventually and `(f x)⁻¹ = O((x - xStar)⁻¹)`.
  have h_e_f := sub_isBigO_self_of_contDiffAt_three hf hroot hderiv
  have h_fx_ne : ∀ᶠ x in 𝓝[≠] xStar, f x ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds h_e_f.eq_zero_imp, self_mem_nhdsWithin] with x himp hx h0
    exact hx (sub_eq_zero.mp (himp h0))
  have h_inv_f : (fun x ↦ (f x)⁻¹) =O[𝓝[≠] xStar] (fun x ↦ (x - xStar)⁻¹) :=
    (h_e_f.mono nhdsWithin_le_nhds).inv_rev <| by
      filter_upwards [self_mem_nhdsWithin] with x hx h0
      exact (hx (sub_eq_zero.mp h0)).elim
  -- Step 2: `ratio x = c₂ * (x - xStar) + O((x - xStar) ^ 2)` on `𝓝[≠] xStar`.
  have h_fy_lin := isBigO_comp_newtonStep_sub_linear hf hroot hderiv
  have h_ey_quad := isBigO_newtonStep_sub_quad hf hroot hderiv
  have h_fy_quad : (fun x ↦ f (y x) - d₁ * c₂ * (x - xStar) ^ 2)
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 3) := by
    have p1 := h_fy_lin.trans (isBigO_pow_sub_le (by omega : 3 ≤ 4))
    have p2 := h_ey_quad.const_mul_left d₁
    exact (p1.add p2).congr_left fun x ↦ by ring
  have h_f_lin : (fun x ↦ f x - d₁ * (x - xStar)) =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 2) := by
    have p1 := (taylor_two_isBigO_of_contDiffAt_three hf hroot).trans
      (isBigO_pow_sub_le (by omega : 2 ≤ 3))
    have p2 := Asymptotics.isBigO_const_mul_self (d₂ / 2) (fun x ↦ (x - xStar) ^ 2) (𝓝 xStar)
    exact (p1.add p2).congr_left fun x ↦ by ring
  have h_ratio_num : (fun x ↦ f (y x) - c₂ * (x - xStar) * f x)
      =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 3) := by
    have p2 : (fun x ↦ c₂ * (x - xStar) * (f x - d₁ * (x - xStar)))
        =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 3) :=
      ((Asymptotics.isBigO_const_mul_self c₂ (fun x ↦ x - xStar) _).mul h_f_lin).congr_right
        fun x ↦ by ring
    exact (h_fy_quad.sub p2).congr_left fun x ↦ by ring
  have h_ratio_tay : (fun x ↦ ratio x - c₂ * (x - xStar))
      =O[𝓝[≠] xStar] (fun x ↦ (x - xStar) ^ 2) := by
    have hp := ((h_ratio_num.mono nhdsWithin_le_nhds).mul h_inv_f).congr_right fun x ↦ rfl
    refine hp.congr' ?_ ?_
    · filter_upwards [h_fx_ne] with x hfx
      simp only [ratio]
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hne : x - xStar ≠ 0 := sub_ne_zero.mpr hx
      field_simp
  have h_ratio_O1 : ratio =O[𝓝[≠] xStar] (fun x ↦ x - xStar) := by
    have p1 := h_ratio_tay.trans
      (((isBigO_pow_sub_le (xStar := xStar) (by omega : 1 ≤ 2)).mono nhdsWithin_le_nhds).congr_right
        fun x ↦ pow_one _)
    have p2 := Asymptotics.isBigO_const_mul_self c₂ (fun x ↦ x - xStar) (𝓝[≠] xStar)
    exact (p1.add p2).congr_left fun x ↦ sub_add_cancel _ _
  -- Step 3: expand `kingWeight β (ratio x)` to `1 + 2 * c₂ * (x - xStar) + O((x - xStar) ^ 2)`.
  have h_sub_zero : Tendsto (fun x : ℝ ↦ x - xStar) (𝓝[≠] xStar) (𝓝 0) := by
    have hcont : Continuous fun x : ℝ ↦ x - xStar := continuous_id.sub continuous_const
    have hp : Tendsto (fun x : ℝ ↦ x - xStar) (𝓝 xStar) (𝓝 0) := by
      simpa only [sub_self] using hcont.tendsto xStar
    exact hp.mono_left nhdsWithin_le_nhds
  have h_ratio_zero : Tendsto ratio (𝓝[≠] xStar) (𝓝 0) :=
    h_ratio_O1.trans_tendsto h_sub_zero
  have h_wden_tendsto : Tendsto (fun x ↦ 1 + (β - 2) * ratio x) (𝓝[≠] xStar) (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (h_ratio_zero.const_mul (β - 2))
  have h_wden_ne : ∀ᶠ x in 𝓝[≠] xStar, 1 + (β - 2) * ratio x ≠ 0 :=
    h_wden_tendsto.eventually_ne one_ne_zero
  have h_wden_inv : (fun x ↦ (1 + (β - 2) * ratio x)⁻¹) =O[𝓝[≠] xStar] (fun _ ↦ (1 : ℝ)) :=
    (h_wden_tendsto.inv₀ one_ne_zero).isBigO_one ℝ
  have h_weight_tay : (fun x ↦ kingWeight β (ratio x) - (1 + 2 * c₂ * (x - xStar)))
      =O[𝓝[≠] xStar] (fun x ↦ (x - xStar) ^ 2) := by
    have q1 := h_ratio_tay.const_mul_left 2
    have q2 : (fun x ↦ 2 * (β - 2) * c₂ * (x - xStar) * ratio x)
        =O[𝓝[≠] xStar] (fun x ↦ (x - xStar) ^ 2) :=
      ((Asymptotics.isBigO_const_mul_self (2 * (β - 2) * c₂) (fun x ↦ x - xStar) _).mul
        h_ratio_O1).congr_right fun x ↦ by ring
    have qprod := ((q1.sub q2).mul h_wden_inv).congr_right fun x ↦ mul_one _
    refine qprod.congr' ?_ EventuallyEq.rfl
    filter_upwards [h_wden_ne] with x hwne
    exact kingWeight_taylor_identity β (ratio x) c₂ (x - xStar) hwne
  have h_weight_O1 : (fun x ↦ kingWeight β (ratio x)) =O[𝓝[≠] xStar] (fun _ ↦ (1 : ℝ)) := by
    have h_sq_zero : Tendsto (fun x : ℝ ↦ (x - xStar) ^ 2) (𝓝[≠] xStar) (𝓝 0) := by
      simpa only [zero_pow (by omega : 2 ≠ 0)] using h_sub_zero.pow 2
    have q1 : (fun x ↦ kingWeight β (ratio x) - (1 + 2 * c₂ * (x - xStar)))
        =O[𝓝[≠] xStar] (fun _ ↦ (1 : ℝ)) :=
      (h_weight_tay.trans_tendsto h_sq_zero).isBigO_one ℝ
    have hlin_cont : Continuous fun x : ℝ ↦ 1 + 2 * c₂ * (x - xStar) :=
      continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    have q2 : (fun x ↦ 1 + 2 * c₂ * (x - xStar)) =O[𝓝[≠] xStar] (fun _ ↦ (1 : ℝ)) :=
      ((hlin_cont.tendsto xStar).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    exact (q1.add q2).congr_left fun x ↦ sub_add_cancel _ _
  -- Step 4: Combine via `kingStep_eq_ratio_form` on `𝓝[≠] xStar`, then insert `xStar`.
  have h_cancel : (fun x ↦ deriv f x - d₁ * kingWeight β (ratio x))
      =O[𝓝[≠] xStar] (fun x ↦ (x - xStar) ^ 2) := by
    have r1 := (deriv_taylor_one_isBigO_of_contDiffAt_three hf).mono
      (nhdsWithin_le_nhds (s := {xStar}ᶜ))
    have r2 := h_weight_tay.const_mul_left d₁
    exact (r1.sub r2).congr_left fun x ↦ by
      calc
        (deriv f x - (d₁ + d₂ * (x - xStar))) -
            d₁ * (kingWeight β (ratio x) - (1 + 2 * c₂ * (x - xStar)))
          = deriv f x - d₁ * kingWeight β (ratio x) + (d₁ * (2 * c₂) - d₂) * (x - xStar) := by
            ring
        _ = deriv f x - d₁ * kingWeight β (ratio x) := by
          rw [hd₁c₂, sub_self, zero_mul, add_zero]
  have h_inv_d := (inv_deriv_isBigO_one hf hderiv).mono (nhdsWithin_le_nhds (s := {xStar}ᶜ))
  have h_term1 : (fun x ↦ (y x - xStar) * (deriv f x - d₁ * kingWeight β (ratio x)) *
        (deriv f x)⁻¹) =O[𝓝[≠] xStar] (fun x ↦ (x - xStar) ^ 4) := by
    have p12 : (fun x ↦ (y x - xStar) * (deriv f x - d₁ * kingWeight β (ratio x)))
        =O[𝓝[≠] xStar] (fun x ↦ (x - xStar) ^ 4) :=
      (((isBigO_newtonStep_sub_sq hf hroot hderiv).mono nhdsWithin_le_nhds).mul
        h_cancel).congr_right fun x ↦ by ring
    exact (p12.mul h_inv_d).congr_right fun x ↦ mul_one _
  have h_term2 : (fun x ↦ kingWeight β (ratio x) * (f (y x) - d₁ * (y x - xStar)) *
        (deriv f x)⁻¹) =O[𝓝[≠] xStar] (fun x ↦ (x - xStar) ^ 4) := by
    have p12 : (fun x ↦ kingWeight β (ratio x) * (f (y x) - d₁ * (y x - xStar)))
        =O[𝓝[≠] xStar] (fun x ↦ (x - xStar) ^ 4) :=
      (h_weight_O1.mul (h_fy_lin.mono nhdsWithin_le_nhds)).congr_right fun x ↦ one_mul _
    exact (p12.mul h_inv_d).congr_right fun x ↦ mul_one _
  have h_ne : (fun x ↦ kingStep β f (deriv f) x - xStar)
      =O[𝓝[≠] xStar] (fun x ↦ (x - xStar) ^ 4) := by
    refine (h_term1.sub h_term2).congr' ?_ EventuallyEq.rfl
    filter_upwards [h_fx_ne, nhdsWithin_le_nhds (eventually_deriv_ne_zero hf hderiv)] with x hfx hdx
    rw [kingStep_eq_ratio_form β hfx]
    exact kingStep_error_decomp (y x) xStar (f (y x)) (deriv f x) d₁ (kingWeight β (ratio x)) hdx
  exact isBigO_nhds_of_nhds_ne (by omega : 4 ≠ 0) (by simp [hroot]) h_ne

/-- Fourth-order convergence of Ostrowski's two-point method ($\beta = 0$): around a simple zero
$x^*$ of a $C^3$ function $f$, $\Phi_{\mathrm{Ost}}(f, f'; x) - x^* = O((x - x^*)^4)$. -/
theorem isBigO_ostrowskiStep_sub_pow_four (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0)
    (hderiv : deriv f xStar ≠ 0) :
    (fun x ↦ ostrowskiStep f (deriv f) x - xStar) =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 4) := by
  exact isBigO_kingStep_sub_pow_four 0 hf hroot hderiv

/-- Around a simple zero $x^*$ of a $C^3$ function $f$, King's step $\Phi_{\mathrm{K},\beta}$
converges to $x^*$ as $x \to x^*$ for every $\beta \in \mathbb{R}$. -/
theorem tendsto_kingStep (β : ℝ) (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0)
    (hderiv : deriv f xStar ≠ 0) :
    Tendsto (kingStep β f (deriv f)) (𝓝 xStar) (𝓝 xStar) :=
  tendsto_of_sub_isBigO_pow (by omega : 4 ≠ 0) (isBigO_kingStep_sub_pow_four β hf hroot hderiv)

/-- Around a simple zero $x^*$ of a $C^3$ function $f$, Ostrowski's step converges to $x^*$ as
$x \to x^*$. -/
theorem tendsto_ostrowskiStep (hf : ContDiffAt ℝ 3 f xStar) (hroot : f xStar = 0)
    (hderiv : deriv f xStar ≠ 0) :
    Tendsto (ostrowskiStep f (deriv f)) (𝓝 xStar) (𝓝 xStar) := by
  exact tendsto_kingStep 0 hf hroot hderiv

end AsymptoticOrders

/-! ### 4. Concrete Quadratic Benchmark ($x \mapsto x^2 - 4$ at $x^* = 2$) -/

private lemma deriv_sq_sub_four :
    deriv (fun t : ℝ ↦ t ^ 2 - 4) = fun t : ℝ ↦ 2 * t := by
  ext t
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 4) (2 * t ^ (2 - 1) - 0) t :=
    (hasDerivAt_pow 2 t).sub (hasDerivAt_const t (4 : ℝ))
  rw [hd.deriv]
  ring

/-- Concrete fourth-order convergence witness on the benchmark polynomial $f(t) = t^2 - 4$ at its
simple positive root $x^* = 2$: for every $\beta \in \mathbb{R}$, King's step achieves
$O((x - 2)^4)$ convergence. -/
theorem isBigO_kingStep_sq_sub_four (β : ℝ) :
    (fun x ↦ kingStep β (fun t ↦ t ^ 2 - 4) (deriv fun t ↦ t ^ 2 - 4) x - 2)
      =O[𝓝 2] (fun x ↦ (x - 2) ^ 4) := by
  refine isBigO_kingStep_sub_pow_four β (by fun_prop) (by norm_num) ?_
  rw [deriv_sq_sub_four]
  norm_num

/-- Concrete sharpness witness on the benchmark polynomial $f(t) = t^2 - 4$ at $x^* = 2$: the
un-accelerated two-step Newton iteration ($c = 1$) fails to achieve $O((x - 2)^4)$ convergence,
confirming strict acceleration from cubic to fourth order by King--Ostrowski weighting. -/
theorem not_isBigO_twoStepNewton_sq_sub_four :
    ¬ ((fun x ↦ twoStepNewton (fun t ↦ t ^ 2 - 4) (deriv fun t ↦ t ^ 2 - 4) x - 2)
      =O[𝓝 2] (fun x ↦ (x - 2) ^ 4)) := by
  refine not_isBigO_twoStepNewton_sub_pow_four (by fun_prop) (by norm_num) ?_ ?_
  · rw [deriv_sq_sub_four]
    norm_num
  · change deriv (deriv fun t : ℝ ↦ t ^ 2 - 4) 2 ≠ 0
    rw [deriv_sq_sub_four]
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 2 := by
      simpa using (hasDerivAt_id (2 : ℝ)).const_mul (2 : ℝ)
    rw [hd2.deriv]
    norm_num

end PaperLib.RootFinding
