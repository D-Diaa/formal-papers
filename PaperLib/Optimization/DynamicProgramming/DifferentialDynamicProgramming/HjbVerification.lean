module

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Order.Interval.Finite

/-!
# Hamilton–Jacobi–Bellman Verification with Terminal Constraints

This module develops continuous-time Hamilton–Jacobi–Bellman (HJB) global verification for
Bolza optimal control problems with equality terminal constraints in real Hilbert spaces along
piecewise-`C¹` trajectories (`Dynamics.IsPiecewiseAdmissibleProcess`) under standard Lean axioms:

- `PaperLib.Optimization.adjoinedTerminalCost`: terminal cost augmented with Lagrange
  multipliers `φ x t_f + ν ⬝ᵥ ψ x t_f`, together with `adjoinedTerminalCost_apply` and
  `adjoinedTerminalCost_eq_of_eq_zero`.
- `PaperLib.Optimization.bolzaCost_eq_value_of_hjb`: exact value-function identity
  `Dynamics.bolzaCost L (fun y ↦ φ y t_f) t₀ t_f x_star u_star = V x₀ t₀` along an HJB-optimal
  piecewise admissible control process satisfying the terminal equality constraint
  `ψ (x_star t_f) t_f = 0`.
- `PaperLib.Optimization.bolzaCost_le_of_hjb`: global HJB verification theorem proving that
  any piecewise admissible control process `(x_star, u_star)` satisfying the HJB equality off a
  finite set `F_opt` and `ψ (x_star t_f) t_f = 0` globally minimizes `Dynamics.bolzaCost` among
  all piecewise admissible processes satisfying `ψ (x t_f) t_f = 0`.

## Main definitions

- `PaperLib.Optimization.adjoinedTerminalCost`: terminal cost augmented with Lagrange
  multipliers for terminal equality constraints.

## Main results

- `PaperLib.Optimization.adjoinedTerminalCost_apply`,
  `PaperLib.Optimization.adjoinedTerminalCost_eq_of_eq_zero`.
- `PaperLib.Optimization.bolzaCost_eq_value_of_hjb`,
  `PaperLib.Optimization.bolzaCost_le_of_hjb`.

## References

- M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser, 1997, doi:10.1007/978-0-8176-4755-1.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer, 2006,
  doi:10.1007/978-0-387-40065-5.
- D. M. Murray and S. J. Yakowitz, *Constrained differential dynamic programming and its
  application to multireservoir control*, Water Resources Research, 1979,
  doi:10.1029/wr015i005p01017.
- R. Glowinski and P. Le Tallec, *Augmented Lagrangian and Operator-Splitting Methods in
  Nonlinear Mechanics*, SIAM, 1989, doi:10.1137/1.9781611970838.
-/

public section

open Dynamics Set

namespace PaperLib.Optimization

/-! ### Adjoined terminal cost -/

section AdjoinedTerminalCost

/-- Terminal cost `φ x t_f + ν ⬝ᵥ ψ x t_f` obtained by adjoining terminal equality constraints
`ψ x t_f = 0` with Lagrange multiplier vector `ν : Fin d → ℝ`. -/
def adjoinedTerminalCost {H : Type*} {d : ℕ}
    (φ : H → ℝ → ℝ) (ψ : H → ℝ → (Fin d → ℝ))
    (x : H) (t_f : ℝ) (ν : Fin d → ℝ) : ℝ :=
  φ x t_f + ν ⬝ᵥ ψ x t_f

/-- Pointwise evaluation of `PaperLib.Optimization.adjoinedTerminalCost`. -/
lemma adjoinedTerminalCost_apply {H : Type*} {d : ℕ}
    (φ : H → ℝ → ℝ) (ψ : H → ℝ → (Fin d → ℝ))
    (x : H) (t_f : ℝ) (ν : Fin d → ℝ) :
    adjoinedTerminalCost φ ψ x t_f ν = φ x t_f + ν ⬝ᵥ ψ x t_f := by
  rfl

/-- When the terminal constraint `ψ x t_f = 0` holds, `adjoinedTerminalCost` reduces to
`φ x t_f`. -/
lemma adjoinedTerminalCost_eq_of_eq_zero {H : Type*} {d : ℕ}
    {φ : H → ℝ → ℝ} {ψ : H → ℝ → (Fin d → ℝ)} {x : H} {t_f : ℝ}
    (hψ : ψ x t_f = 0) (ν : Fin d → ℝ) :
    adjoinedTerminalCost φ ψ x t_f ν = φ x t_f := by
  simp [adjoinedTerminalCost_apply, hψ]

end AdjoinedTerminalCost

/-! ### Hamilton–Jacobi–Bellman verification theorem -/

section Verification

private lemma hasDerivAt_value_comp
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → U → H} {t₀ t_f : ℝ}
    {V : H → ℝ → ℝ} {Vx : H → ℝ → H} {Vt : H → ℝ → ℝ}
    (hV_deriv : ∀ x : H, ∀ t ∈ Icc t₀ t_f,
      HasFDerivAt (fun p : H × ℝ ↦ V p.1 p.2)
        ((InnerProductSpace.toDual ℝ H (Vx x t)).comp (ContinuousLinearMap.fst ℝ H ℝ) +
          (ContinuousLinearMap.snd ℝ H ℝ).smulRight (Vt x t)) (x, t))
    {x : ℝ → H} {u : ℝ → U}
    (hx_cont : ContinuousOn x (Icc t₀ t_f))
    {F_x : Finset ℝ}
    (hdx : ∀ t ∈ Ioo t₀ t_f \ (F_x : Set ℝ), HasDerivAt x (f t (x t) (u t)) t) :
    ContinuousOn (fun t ↦ V (x t) t) (Icc t₀ t_f) ∧
      ∀ t ∈ Ioo t₀ t_f \ (F_x : Set ℝ),
        HasDerivAt (fun s ↦ V (x s) s)
          (Vt (x t) t + inner ℝ (Vx (x t) t) (f t (x t) (u t))) t := by
  let Vfun : H × ℝ → ℝ := fun p ↦ V p.1 p.2
  have hV_deriv' : ∀ t ∈ Icc t₀ t_f,
      HasFDerivAt Vfun
        ((InnerProductSpace.toDual ℝ H (Vx (x t) t)).comp (ContinuousLinearMap.fst ℝ H ℝ) +
          (ContinuousLinearMap.snd ℝ H ℝ).smulRight (Vt (x t) t)) (x t, t) :=
    fun t ht_mem ↦ hV_deriv (x t) t ht_mem
  refine ⟨fun t ht_mem ↦ ?_, fun t ht_mem ↦ ?_⟩
  · exact ContinuousAt.comp_continuousWithinAt (g := Vfun) (f := fun s ↦ (x s, s))
      (hV_deriv' t ht_mem).continuousAt ((hx_cont t ht_mem).prodMk continuousWithinAt_id)
  · have hpair : HasDerivAt (fun s ↦ (x s, s)) (f t (x t) (u t), (1 : ℝ)) t :=
      (hdx t ht_mem).prodMk (hasDerivAt_id t)
    have hcomp := HasFDerivAt.comp_hasDerivAt (l := Vfun) (f := fun s ↦ (x s, s))
      t (hV_deriv' t (Ioo_subset_Icc_self ht_mem.1)) hpair
    have hval :
        ((InnerProductSpace.toDual ℝ H (Vx (x t) t)).comp (ContinuousLinearMap.fst ℝ H ℝ) +
          (ContinuousLinearMap.snd ℝ H ℝ).smulRight (Vt (x t) t))
          (f t (x t) (u t), (1 : ℝ)) =
        Vt (x t) t + inner ℝ (Vx (x t) t) (f t (x t) (u t)) := by
      simp [InnerProductSpace.toDual_apply_apply, add_comm]
    rwa [hval] at hcomp

open MeasureTheory in
private lemma integral_le_sub_of_hasDerivAt_off_finset
    {a b : ℝ} (hab : a ≤ b) {g g' φ : ℝ → ℝ} {F : Finset ℝ}
    (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt g (g' t) t)
    (hφ_int : IntervalIntegrable φ volume a b)
    (hφg : ∀ t ∈ Ioo a b \ (F : Set ℝ), φ t ≤ g' t) :
    (∫ t in a..b, φ t) ≤ g b - g a := by
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := F) (s := Icc a b)
    (Q := fun c d ↦ (∫ t in c..d, φ t) ≤ g d - g c) ?_ ?_ hab Subset.rfl
  · intro c d hcd hsub hdisj
    have hmem : ∀ t ∈ Ioo c d, t ∈ Ioo a b \ (F : Set ℝ) := fun t ht ↦
      ⟨⟨lt_of_le_of_lt (hsub (left_mem_Icc.mpr hcd)).1 ht.1,
        lt_of_lt_of_le ht.2 (hsub (right_mem_Icc.mpr hcd)).2⟩,
        disjoint_right.mp hdisj ht⟩
    have hφ_cd : IntegrableOn φ (Icc c d) := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
      exact hφ_int.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le hab]; exact hsub)
    exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hcd (hcont.mono hsub)
      (fun t ht ↦ (hderiv t (hmem t ht)).hasDerivWithinAt) hφ_cd
      (fun t ht ↦ hφg t (hmem t ht))
  · intro c m d hcm hmd hsub hQcm hQmd
    have hint_cm : IntervalIntegrable φ volume c m :=
      hφ_int.mono_set (by
        rw [uIcc_of_le hcm, uIcc_of_le hab]
        exact (Icc_subset_Icc_right hmd).trans hsub)
    have hint_md : IntervalIntegrable φ volume m d :=
      hφ_int.mono_set (by
        rw [uIcc_of_le hmd, uIcc_of_le hab]
        exact (Icc_subset_Icc_left hcm).trans hsub)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_cm hint_md]
    linarith

/-- **HJB value-function identity along an optimal trajectory.** If `V` satisfies the HJB
equality along a piecewise admissible control process `(x_star, u_star)` off a finite
breakpoint set `F_opt`, with terminal condition `V x t_f = adjoinedTerminalCost φ ψ x t_f ν`
and `ψ (x_star t_f) t_f = 0`, then
`bolzaCost L (fun y ↦ φ y t_f) t₀ t_f x_star u_star = V x₀ t₀`. -/
theorem bolzaCost_eq_value_of_hjb
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {d : ℕ}
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ}
    {φ : H → ℝ → ℝ} {ψ : H → ℝ → (Fin d → ℝ)} {Ω : Set U}
    {t₀ t_f : ℝ} (ht : t₀ ≤ t_f) {x₀ : H} {ν : Fin d → ℝ}
    {V : H → ℝ → ℝ} {Vx : H → ℝ → H} {Vt : H → ℝ → ℝ}
    (hV_deriv : ∀ x : H, ∀ t ∈ Icc t₀ t_f,
      HasFDerivAt (fun p : H × ℝ ↦ V p.1 p.2)
        ((InnerProductSpace.toDual ℝ H (Vx x t)).comp (ContinuousLinearMap.fst ℝ H ℝ) +
          (ContinuousLinearMap.snd ℝ H ℝ).smulRight (Vt x t)) (x, t))
    (hV_term : ∀ x : H, V x t_f = adjoinedTerminalCost φ ψ x t_f ν)
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess f L Ω t₀ t_f x₀ x_star u_star)
    (hψ_star : ψ (x_star t_f) t_f = 0)
    {F_opt : Finset ℝ}
    (hjb_opt : ∀ t ∈ Ioo t₀ t_f \ (F_opt : Set ℝ),
      Vt (x_star t) t + L t (x_star t) (u_star t) +
        inner ℝ (Vx (x_star t) t) (f t (x_star t) (u_star t)) = 0) :
    bolzaCost L (fun y ↦ φ y t_f) t₀ t_f x_star u_star = V x₀ t₀ := by
  classical
  obtain ⟨hx_init, hx_cont, -, -, hL_int, F_star, hdx_star⟩ := hadm_star
  obtain ⟨hg_cont, hg_deriv⟩ := hasDerivAt_value_comp hV_deriv hx_cont hdx_star
  have hftc :
      ∫ t in t₀..t_f, (-L t (x_star t) (u_star t)) =
        V (x_star t_f) t_f - V (x_star t₀) t₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F_star ∪ F_opt)
      (uIcc_of_le ht ▸ hg_cont) (fun t ht_mem ↦ ?_) hL_int.neg
    rw [min_eq_left ht, max_eq_right ht] at ht_mem
    have ht_Fstar : t ∉ (F_star : Set ℝ) :=
      fun h ↦ ht_mem.2 (Finset.mem_coe.mpr (Finset.mem_union_left F_opt h))
    have ht_Fopt : t ∉ (F_opt : Set ℝ) :=
      fun h ↦ ht_mem.2 (Finset.mem_coe.mpr (Finset.mem_union_right F_star h))
    have hopt := hjb_opt t ⟨ht_mem.1, ht_Fopt⟩
    have hd := hg_deriv t ⟨ht_mem.1, ht_Fstar⟩
    have hneg : Vt (x_star t) t + inner ℝ (Vx (x_star t) t) (f t (x_star t) (u_star t)) =
        -L t (x_star t) (u_star t) := by
      linarith
    rwa [hneg] at hd
  rw [intervalIntegral.integral_neg, hx_init, hV_term (x_star t_f),
    adjoinedTerminalCost_eq_of_eq_zero hψ_star ν] at hftc
  simp only [bolzaCost_apply]
  linarith

/-- **Hamilton–Jacobi–Bellman global verification theorem.** Let `V` solve the HJB inequality
`0 ≤ Vt x t + L t x u + inner ℝ (Vx x t) (f t x u)` on `(t₀, t_f) × H × Ω` with terminal
condition `V x t_f = adjoinedTerminalCost φ ψ x t_f ν`. If `(x_star, u_star)` is a piecewise
admissible process with `ψ (x_star t_f) t_f = 0` attaining HJB equality off a finite set
`F_opt`, then `(x_star, u_star)` globally minimizes `bolzaCost` over all piecewise admissible
processes `(x, u)` satisfying `ψ (x t_f) t_f = 0`. -/
theorem bolzaCost_le_of_hjb
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {d : ℕ}
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ}
    {φ : H → ℝ → ℝ} {ψ : H → ℝ → (Fin d → ℝ)} {Ω : Set U}
    {t₀ t_f : ℝ} (ht : t₀ ≤ t_f) {x₀ : H} {ν : Fin d → ℝ}
    {V : H → ℝ → ℝ} {Vx : H → ℝ → H} {Vt : H → ℝ → ℝ}
    (hV_deriv : ∀ x : H, ∀ t ∈ Icc t₀ t_f,
      HasFDerivAt (fun p : H × ℝ ↦ V p.1 p.2)
        ((InnerProductSpace.toDual ℝ H (Vx x t)).comp (ContinuousLinearMap.fst ℝ H ℝ) +
          (ContinuousLinearMap.snd ℝ H ℝ).smulRight (Vt x t)) (x, t))
    (hjb_ineq : ∀ t ∈ Ioo t₀ t_f, ∀ x : H, ∀ u ∈ Ω,
      0 ≤ Vt x t + L t x u + inner ℝ (Vx x t) (f t x u))
    (hV_term : ∀ x : H, V x t_f = adjoinedTerminalCost φ ψ x t_f ν)
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess f L Ω t₀ t_f x₀ x_star u_star)
    (hψ_star : ψ (x_star t_f) t_f = 0)
    {F_opt : Finset ℝ}
    (hjb_opt : ∀ t ∈ Ioo t₀ t_f \ (F_opt : Set ℝ),
      Vt (x_star t) t + L t (x_star t) (u_star t) +
        inner ℝ (Vx (x_star t) t) (f t (x_star t) (u_star t)) = 0)
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω t₀ t_f x₀ x u)
    (hψ : ψ (x t_f) t_f = 0) :
    bolzaCost L (fun y ↦ φ y t_f) t₀ t_f x_star u_star ≤
      bolzaCost L (fun y ↦ φ y t_f) t₀ t_f x u := by
  have hval_star := bolzaCost_eq_value_of_hjb ht hV_deriv hV_term hadm_star hψ_star hjb_opt
  obtain ⟨hx_init, hx_cont, hu_mem, -, hL_int, F_x, hdx⟩ := hadm
  obtain ⟨hg_cont, hg_deriv⟩ := hasDerivAt_value_comp hV_deriv hx_cont hdx
  have hineq := integral_le_sub_of_hasDerivAt_off_finset (φ := fun t ↦ -L t (x t) (u t))
    ht hg_cont hg_deriv hL_int.neg
    (fun t ht_mem ↦ by
      have hineq_t := hjb_ineq t ht_mem.1 (x t) (u t) (hu_mem t (Ioo_subset_Icc_self ht_mem.1))
      linarith)
  rw [intervalIntegral.integral_neg, hx_init, hV_term (x t_f),
    adjoinedTerminalCost_eq_of_eq_zero hψ ν] at hineq
  simp only [bolzaCost_apply] at hval_star ⊢
  linarith

end Verification

/-! ### Concrete 1D quadratic integrator HJB witness -/

section Witness

open MeasureTheory in
private theorem exists_hjbVerification_integrator_witness :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ u
    let L : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2
    let φ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let ψ : ℝ → ℝ → (Fin 1 → ℝ) := fun x _ _ ↦ x - 1
    let Ω : Set ℝ := Set.univ
    let V : ℝ → ℝ → ℝ := fun x t ↦ -(x - 1) - (1 / 2 : ℝ) * (1 - t)
    let x_star : ℝ → ℝ := fun t ↦ t
    let u_star : ℝ → ℝ := fun _ ↦ 1
    let x : ℝ → ℝ := fun t ↦ t ^ 2
    let u : ℝ → ℝ := fun t ↦ 2 * t
    IsPiecewiseAdmissibleProcess f L Ω 0 1 0 x_star u_star ∧
      IsPiecewiseAdmissibleProcess f L Ω 0 1 0 x u ∧
      ψ (x_star 1) 1 = 0 ∧
      ψ (x 1) 1 = 0 ∧
      bolzaCost L (fun y ↦ φ y 1) 0 1 x_star u_star = V 0 0 ∧
      bolzaCost L (fun y ↦ φ y 1) 0 1 x u = 2 / 3 ∧
      bolzaCost L (fun y ↦ φ y 1) 0 1 x_star u_star ≤
        bolzaCost L (fun y ↦ φ y 1) 0 1 x u := by
  dsimp only
  let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ u
  let L : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ (1 / 2 : ℝ) * u ^ 2
  let φ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let ψ : ℝ → ℝ → (Fin 1 → ℝ) := fun x _ _ ↦ x - 1
  let Ω : Set ℝ := Set.univ
  let ν : Fin 1 → ℝ := fun _ ↦ -1
  let V : ℝ → ℝ → ℝ := fun x t ↦ -(x - 1) - (1 / 2 : ℝ) * (1 - t)
  let Vx : ℝ → ℝ → ℝ := fun _ _ ↦ -1
  let Vt : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
  let x_star : ℝ → ℝ := fun t ↦ t
  let u_star : ℝ → ℝ := fun _ ↦ 1
  let x : ℝ → ℝ := fun t ↦ t ^ 2
  let u : ℝ → ℝ := fun t ↦ 2 * t
  have hV_deriv : ∀ y : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun p : ℝ × ℝ ↦ V p.1 p.2)
        ((InnerProductSpace.toDual ℝ ℝ (Vx y t)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Vt y t)) (y, t) := by
    intro y t _
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -(p.1 - 1))
        (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) (y, t) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const 1).neg
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (1 - p.2))
        ((1 / 2 : ℝ) • ((0 : (ℝ × ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ)) (y, t) :=
      ((hasFDerivAt_const (1 : ℝ) (y, t)).sub
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).const_mul (1 / 2 : ℝ)
    have hsub := h1.sub h2
    have heq :
        -(ContinuousLinearMap.fst ℝ ℝ ℝ) -
          (1 / 2 : ℝ) • ((0 : (ℝ × ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ) =
        (InnerProductSpace.toDual ℝ ℝ (Vx y t)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Vt y t) := by
      ext <;> simp [Vx, Vt, InnerProductSpace.toDual_apply_apply]
    rwa [heq] at hsub
  have hjb_ineq : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, ∀ v ∈ Ω,
      0 ≤ Vt y t + L t y v + inner ℝ (Vx y t) (f t y v) := by
    intro t _ y v _
    simp only [Vt, L, Vx, f, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (v - 1)]
  have hV_term : ∀ y : ℝ, V y 1 = adjoinedTerminalCost φ ψ y 1 ν := by
    intro y
    simp [V, adjoinedTerminalCost_apply, φ, ψ, ν, dotProduct]
  have hadm_star : IsPiecewiseAdmissibleProcess f L Ω 0 1 0 x_star u_star :=
    ⟨rfl, continuousOn_id, fun _ _ ↦ trivial,
      by simp [f, u_star], by simp [L, u_star],
      ∅, fun t _ ↦ hasDerivAt_id t⟩
  have hψ_star : ψ (x_star 1) 1 = 0 := by
    ext i
    simp [ψ, x_star]
  have hjb_opt : ∀ t ∈ Ioo (0 : ℝ) 1 \ ((∅ : Finset ℝ) : Set ℝ),
      Vt (x_star t) t + L t (x_star t) (u_star t) +
        inner ℝ (Vx (x_star t) t) (f t (x_star t) (u_star t)) = 0 := by
    intro t _
    simp [Vt, L, Vx, f, u_star]
    norm_num
  have hadm : IsPiecewiseAdmissibleProcess f L Ω 0 1 0 x u := by
    refine ⟨by norm_num [x], (continuous_pow 2).continuousOn, fun _ _ ↦ trivial,
      (continuous_const.mul continuous_id).intervalIntegrable 0 1,
      (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).intervalIntegrable
        0 1,
      ∅, fun t _ ↦ ?_⟩
    simpa [x, f, u] using hasDerivAt_pow 2 t
  have hψ : ψ (x 1) 1 = 0 := by
    ext i
    simp [ψ, x]
  have hcost_sub : bolzaCost L (fun y ↦ φ y 1) 0 1 x u = 2 / 3 := by
    simp only [bolzaCost_apply, L, u, φ, add_zero]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * s ^ 3) ((1 / 2 : ℝ) * (2 * t) ^ 2) t := by
      intro t _
      convert (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ) using 1
      ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * (2 * t) ^ 2) volume 0 1 :=
      (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  refine ⟨hadm_star, hadm, hψ_star, hψ, ?_, hcost_sub, ?_⟩
  · exact bolzaCost_eq_value_of_hjb zero_le_one hV_deriv hV_term hadm_star hψ_star hjb_opt
  · exact bolzaCost_le_of_hjb zero_le_one hV_deriv hjb_ineq hV_term hadm_star hψ_star hjb_opt
      hadm hψ

end Witness

end PaperLib.Optimization
