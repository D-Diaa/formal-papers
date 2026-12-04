module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Analysis.PDE.StefanProblem.Conservation
public import PaperLib.Analysis.PDE.StefanProblem.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import PaperLib.Analysis.PDE.StefanProblem.InteriorTruncation
import PaperLib.Analysis.PDE.StefanProblem.MaximumPrinciple
import PaperLib.Analysis.PDE.StefanProblem.PhaseLayerPotentials

/-!
# Finite-Horizon Two-Phase Stefan Solutions, Box Barriers, and Velocity Bounds

Finite-horizon classical solution infrastructure and a priori estimates for the 1D two-phase Stefan
problem on `[0, L]` under Cannon–Primicerio hypotheses under standard Lean axioms: the
finite-horizon classical solution predicate `IsTwoPhaseHorizonSol`, its exact enthalpy balance on
`[0, T]`, stationary box barriers and quantitative interface margin, and the self-closing moving
exponential strip barrier yielding the horizon-uniform velocity bound `|s'(t)| ≤ (3 / 4) Λ_T`.

## Main definitions

* `PaperLib.StefanProblem.IsTwoPhaseHorizonSol`: finite-horizon `[0, T]` classical two-phase
  Stefan solution predicate.

## Main results

* `PaperLib.StefanProblem.IsTwoPhaseHorizonSol.of_classicalSol`: restriction of a global jump-free
  classical two-phase Stefan solution to any finite horizon `[0, T]`.
* `PaperLib.StefanProblem.IsTwoPhaseHorizonSol.enthalpy_balance`: exact finite-horizon two-phase
  enthalpy conservation law on `[0, T]`.
* `PaperLib.StefanProblem.twoPhaseHorizonSol_box_and_margin`: stationary box barriers and
  quantitative Cannon–Primicerio interface margin on `[0, t₀]`.
* `PaperLib.StefanProblem.twoPhaseHorizonSol_apriori_velocity`: self-closing moving exponential
  strip barrier yielding uniform interface flux and velocity bounds `|s'(t)| ≤ (3 / 4) Λ_T`.

## References

* J. R. Cannon and M. Primicerio, *A two phase Stefan problem with flux boundary conditions*,
  Ann. Mat. Pura Appl. (4) **88** (1971), 193–205.
* J. R. Cannon, *The One-Dimensional Heat Equation*, Addison-Wesley, 1984.
* A. Fasano and M. Primicerio, *General free-boundary problems for the heat equation, I*,
  J. Math. Anal. Appl. **57** (1977), 694–723.
-/

public section

open Filter MeasureTheory Set Topology

namespace PaperLib.StefanProblem

/-! ### 1. Finite-Horizon Classical Two-Phase Stefan Solutions and Enthalpy Balance -/

section HorizonSolution

/-- Finite-horizon classical solution `(Tl, Ts, s)` of the 1D two-phase Stefan problem on `[0, T]`
inside `(0, L)` with empty jump set `J = ∅`. -/
structure IsTwoPhaseHorizonSol (T : ℝ) (M : _root_.StefanProblem.TwoPhaseMaterial)
    (s₀ : ℝ) (Tl₀ Ts₀ q_c q_f : ℝ → ℝ) (Tl Ts : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop where
  /-- Positivity of horizon `T`. -/ T_pos : 0 < T
  /-- Initial interface `s 0 = s₀`. -/ interface_init : s 0 = s₀
  /-- Interface in `(0, L)`. -/ interface_mem_Ioo : ∀ t ∈ Icc 0 T, s t ∈ Ioo 0 M.domainLength
  /-- Continuity of `s`. -/ interface_continuousOn : ContinuousOn s (Icc 0 T)
  /-- Local Lipschitz regularity of `s` on `[a, b] ⊆ (0, T]`. -/
  interface_locally_lipschitz :
    ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ T → ∃ K : NNReal, LipschitzOnWith K s (Icc a b)
  /-- Two-phase Stefan velocity law on `(0, T]`. -/
  interface_hasDerivWithinAt : ∀ t ∈ Ioc 0 T, HasDerivWithinAt s
    ((-M.liquidConductivity * derivWithin (fun y ↦ Tl y t) (Icc 0 (s t)) (s t) +
      M.solidConductivity * derivWithin (fun y ↦ Ts y t) (Icc (s t) M.domainLength) (s t)) /
      M.latentHeatVol) (Icc 0 T) t
  /-- Joint continuity of `Tl`. -/
  liquid_continuousOn : ContinuousOn (Function.uncurry Tl)
    {p : ℝ × ℝ | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc 0 (s p.2)}
  /-- Initial liquid temperature. -/ liquid_init : ∀ x ∈ Icc 0 s₀, Tl x 0 = Tl₀ x
  /-- Liquid interface condition. -/ liquid_interface : ∀ t ∈ Ioc 0 T, Tl (s t) t = M.meltingTemp
  /-- Interior spatial diff. of `Tl`. -/
  liquid_diff_space_interior : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (s t),
    DifferentiableAt ℝ (fun y ↦ Tl y t) x
  /-- Interior 2nd spatial diff. of `Tl`. -/
  liquid_diff2_space_interior :
    ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (s t), DifferentiableAt ℝ (deriv (fun y ↦ Tl y t)) x
  /-- Interior time diff. of `Tl`. -/
  liquid_diff_time_interior : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (s t),
    DifferentiableAt ℝ (fun τ ↦ Tl x τ) t
  /-- Interior continuity of `∂_x Tl`. -/
  liquid_deriv_space_continuousOn_interior : ContinuousOn
    (fun p : ℝ × ℝ ↦ deriv (fun y ↦ Tl y p.2) p.1) {p | p.2 ∈ Ioo 0 T ∧ p.1 ∈ Ioo 0 (s p.2)}
  /-- Interior continuity of `∂_{xx} Tl`. -/
  liquid_deriv2_space_continuousOn_interior : ContinuousOn
    (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ Tl y p.2)) p.1) {p | p.2 ∈ Ioo 0 T ∧ p.1 ∈ Ioo 0 (s p.2)}
  /-- Interior continuity of `∂_t Tl`. -/
  liquid_deriv_time_continuousOn_interior : ContinuousOn
    (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ Tl p.1 τ) p.2) {p | p.2 ∈ Ioo 0 T ∧ p.1 ∈ Ioo 0 (s p.2)}
  /-- Liquid heat equation. -/
  liquid_heat_eq : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (s t),
    deriv (fun τ ↦ Tl x τ) t = M.liquidDiffusivity * deriv (deriv (fun y ↦ Tl y t)) x
  /-- Spatial diff. of `Tl` on `[0, s t]`. -/
  liquid_diffOn_space : ∀ t ∈ Ioc 0 T, DifferentiableOn ℝ (fun y ↦ Tl y t) (Icc 0 (s t))
  /-- Joint continuity of `derivWithin Tl`. -/
  liquid_derivWithin_space_continuousOn : ContinuousOn
    (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ Tl y p.2) (Icc 0 (s p.2)) p.1)
    {p | p.2 ∈ Ioc 0 T ∧ p.1 ∈ Icc 0 (s p.2)}
  /-- Left Neumann flux condition. -/
  liquid_left_neumann :
    ∀ t ∈ Ioc 0 T, derivWithin (fun y ↦ Tl y t) (Icc 0 (s t)) 0 = -q_c t / M.liquidConductivity
  /-- Joint continuity of `Ts`. -/
  solid_continuousOn : ContinuousOn (Function.uncurry Ts)
    {p : ℝ × ℝ | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc (s p.2) M.domainLength}
  /-- Initial solid temperature. -/ solid_init : ∀ x ∈ Icc s₀ M.domainLength, Ts x 0 = Ts₀ x
  /-- Solid interface condition. -/ solid_interface : ∀ t ∈ Ioc 0 T, Ts (s t) t = M.meltingTemp
  /-- Interior spatial diff. of `Ts`. -/
  solid_diff_space_interior :
    ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (s t) M.domainLength, DifferentiableAt ℝ (fun y ↦ Ts y t) x
  /-- Interior 2nd spatial diff. of `Ts`. -/
  solid_diff2_space_interior :
    ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (s t) M.domainLength, DifferentiableAt ℝ (deriv (fun y ↦ Ts y t)) x
  /-- Interior time diff. of `Ts`. -/
  solid_diff_time_interior :
    ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (s t) M.domainLength, DifferentiableAt ℝ (fun τ ↦ Ts x τ) t
  /-- Interior continuity of `∂_x Ts`. -/
  solid_deriv_space_continuousOn_interior : ContinuousOn
    (fun p : ℝ × ℝ ↦ deriv (fun y ↦ Ts y p.2) p.1)
    {p | p.2 ∈ Ioo 0 T ∧ p.1 ∈ Ioo (s p.2) M.domainLength}
  /-- Interior continuity of `∂_{xx} Ts`. -/
  solid_deriv2_space_continuousOn_interior : ContinuousOn
    (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ Ts y p.2)) p.1)
    {p | p.2 ∈ Ioo 0 T ∧ p.1 ∈ Ioo (s p.2) M.domainLength}
  /-- Interior continuity of `∂_t Ts`. -/
  solid_deriv_time_continuousOn_interior : ContinuousOn
    (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ Ts p.1 τ) p.2)
    {p | p.2 ∈ Ioo 0 T ∧ p.1 ∈ Ioo (s p.2) M.domainLength}
  /-- Solid heat equation. -/
  solid_heat_eq : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (s t) M.domainLength,
    deriv (fun τ ↦ Ts x τ) t = M.solidDiffusivity * deriv (deriv (fun y ↦ Ts y t)) x
  /-- Spatial diff. of `Ts` on `[s t, L]`. -/
  solid_diffOn_space : ∀ t ∈ Ioc 0 T, DifferentiableOn ℝ (fun y ↦ Ts y t) (Icc (s t) M.domainLength)
  /-- Joint continuity of `derivWithin Ts`. -/
  solid_derivWithin_space_continuousOn : ContinuousOn
    (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ Ts y p.2) (Icc (s p.2) M.domainLength) p.1)
    {p | p.2 ∈ Ioc 0 T ∧ p.1 ∈ Icc (s p.2) M.domainLength}
  /-- Right Neumann flux condition. -/
  solid_right_neumann : ∀ t ∈ Ioc 0 T,
    derivWithin (fun y ↦ Ts y t) (Icc (s t) M.domainLength) M.domainLength =
      -q_f t / M.solidConductivity

private structure PhaseSol (α k L t₀ : ℝ) (r q : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  hα : 0 < α
  hk : 0 < k
  hL : 0 < L
  ht₀ : 0 < t₀
  hr_c : ContinuousOn r (Icc 0 t₀)
  hr_p : ∀ t ∈ Icc 0 t₀, 0 < r t
  hr_le : ∀ t ∈ Icc 0 t₀, r t ≤ L
  hu_c : ContinuousOn (Function.uncurry u) {p : ℝ × ℝ | p.2 ∈ Icc 0 t₀ ∧ p.1 ∈ Icc 0 (r p.2)}
  hu_r : ∀ t ∈ Ioc 0 t₀, u (r t) t = 0
  hu_dx : ∀ t ∈ Ioo 0 t₀, ∀ x ∈ Ioo 0 (r t), DifferentiableAt ℝ (fun y ↦ u y t) x
  hu_dxx : ∀ t ∈ Ioo 0 t₀, ∀ x ∈ Ioo 0 (r t), DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x
  hu_dt : ∀ t ∈ Ioo 0 t₀, ∀ x ∈ Ioo 0 (r t), DifferentiableAt ℝ (fun τ ↦ u x τ) t
  hu_dxx_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
    {p | p.2 ∈ Ioo 0 t₀ ∧ p.1 ∈ Ioo 0 (r p.2)}
  hu_dt_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u p.1 τ) p.2)
    {p | p.2 ∈ Ioo 0 t₀ ∧ p.1 ∈ Ioo 0 (r p.2)}
  hu_heat : ∀ t ∈ Ioo 0 t₀, ∀ x ∈ Ioo 0 (r t),
    deriv (fun τ ↦ u x τ) t = α * deriv (deriv (fun y ↦ u y t)) x
  hu_diffOn : ∀ t ∈ Ioc 0 t₀, DifferentiableOn ℝ (fun y ↦ u y t) (Icc 0 (r t))
  hu_dw_c : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ u y p.2) (Icc 0 (r p.2)) p.1)
    {p | p.2 ∈ Ioc 0 t₀ ∧ p.1 ∈ Icc 0 (r p.2)}
  hu_neum : ∀ t ∈ Ioc 0 t₀, derivWithin (fun y ↦ u y t) (Icc 0 (r t)) 0 = -q t / k

private theorem PhaseSol.l1_sub {α k L t₀ : ℝ} {r q : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (P : PhaseSol α k L t₀ r q u) {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (hsub : Icc t₁ t₂ ⊆ Ioo 0 t₀)
    (hr_d : ∀ τ ∈ Icc t₁ t₂, DifferentiableAt ℝ r τ) (hr_dc : ContinuousOn (deriv r) (Icc t₁ t₂)) :
    (∫ x in (0 : ℝ)..(r t₂), u x t₂) - (∫ x in (0 : ℝ)..(r t₁), u x t₁) =
      α * ∫ τ in t₁..t₂, (derivWithin (fun y ↦ u y τ) (Icc 0 (r τ)) (r τ) + q τ / k) := by
  have hsub_c : Icc t₁ t₂ ⊆ Icc 0 t₀ := fun τ hτ ↦ ⟨(hsub hτ).1.le, (hsub hτ).2.le⟩
  have hl1 := (_root_.StefanProblem.moving_liquid_l1_and_l2_sub (w_fn := u) (α := α) ht₁₂
    (fun τ hτ ↦ P.hr_p τ (hsub_c hτ)) (P.hr_c.mono hsub_c) hr_d hr_dc
    (P.hu_c.mono fun _ hp ↦ ⟨hsub_c hp.1, hp.2⟩)
    (fun τ hτ ↦ P.hu_r τ ⟨(hsub hτ).1, (hsub hτ).2.le⟩) (fun τ hτ ↦ P.hu_dx τ (hsub hτ))
    (fun τ hτ ↦ P.hu_dxx τ (hsub hτ)) (fun τ hτ ↦ P.hu_dt τ (hsub hτ))
    (P.hu_dxx_c.mono fun _ hp ↦ ⟨hsub hp.1, hp.2⟩) (P.hu_dt_c.mono fun _ hp ↦ ⟨hsub hp.1, hp.2⟩)
    (fun τ hτ ↦ P.hu_heat τ (hsub hτ))
    (fun τ hτ x hx ↦ by
      have hd := P.hu_diffOn τ ⟨(hsub hτ).1, (hsub hτ).2.le⟩ x (Ioo_subset_Icc_self hx)
      rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (P.hr_p τ (hsub_c hτ)) x
        (Ioo_subset_Icc_self hx)), (hd.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv])
    (P.hu_dw_c.mono fun _ hp ↦ ⟨⟨(hsub hp.1).1, (hsub hp.1).2.le⟩, hp.2⟩)).1
  rw [hl1]; congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [P.hu_neum τ ⟨(hsub (uIcc_of_le ht₁₂.le ▸ hτ)).1, (hsub (uIcc_of_le ht₁₂.le ▸ hτ)).2.le⟩]; ring

namespace IsTwoPhaseHorizonSol

private theorem s₀_mem_Ioo {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s) : s₀ ∈ Ioo 0 M.domainLength :=
  hsol.interface_init ▸ hsol.interface_mem_Ioo 0 ⟨le_rfl, hsol.T_pos.le⟩

private theorem interface_hasDerivAt {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt s ((-M.liquidConductivity * derivWithin (fun y ↦ Tl y t) (Icc 0 (s t)) (s t) +
      M.solidConductivity * derivWithin (fun y ↦ Ts y t) (Icc (s t) M.domainLength) (s t)) /
      M.latentHeatVol) t :=
  (hsol.interface_hasDerivWithinAt t ⟨ht.1, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private theorem deriv_interface_continuousOn {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀ : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s)
    {t₁ t₂ : ℝ} (hsub : Icc t₁ t₂ ⊆ Ioo 0 T) : ContinuousOn (deriv s) (Icc t₁ t₂) := by
  have hsub_c : Icc t₁ t₂ ⊆ Icc 0 T := fun τ hτ ↦ ⟨(hsub hτ).1.le, (hsub hτ).2.le⟩
  have hl := hsol.liquid_derivWithin_space_continuousOn.comp
    ((hsol.interface_continuousOn.mono hsub_c).prodMk continuousOn_id)
    fun τ hτ ↦ ⟨⟨(hsub hτ).1, (hsub hτ).2.le⟩, (hsol.interface_mem_Ioo τ (hsub_c hτ)).1.le, le_rfl⟩
  have hs := hsol.solid_derivWithin_space_continuousOn.comp
    ((hsol.interface_continuousOn.mono hsub_c).prodMk continuousOn_id)
    fun τ hτ ↦ ⟨⟨(hsub hτ).1, (hsub hτ).2.le⟩, le_rfl, (hsol.interface_mem_Ioo τ (hsub_c hτ)).2.le⟩
  exact (((continuousOn_const.mul hl).add (continuousOn_const.mul hs)).div_const _).congr
    fun τ hτ ↦ (hsol.interface_hasDerivAt (hsub hτ)).deriv

/-- Restriction of a global jump-free classical two-phase Stefan solution to any finite horizon
`[0, T]` (`0 < T`). -/
theorem of_classicalSol {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hT : 0 < T)
    (hsol : _root_.StefanProblem.IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f ∅ Tl Ts s) :
    IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s where
  T_pos := hT
  interface_init := hsol.interface_init
  interface_mem_Ioo t ht := hsol.interface_mem_Ioo t ht.1
  interface_continuousOn := hsol.interface_continuousOn.mono fun _ ht ↦ ht.1
  interface_locally_lipschitz a b ha hab _ := hsol.interface_locally_lipschitz a b ha hab
  interface_hasDerivWithinAt t ht := (hsol.stefan_cond t ⟨ht.1, notMem_empty t⟩).hasDerivWithinAt
  liquid_continuousOn := hsol.liquid_continuousOn.mono fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  liquid_init := hsol.liquid_init
  liquid_interface t ht := hsol.liquid_interface t ht.1
  liquid_diff_space_interior t ht := hsol.liquid_diff_space_interior t ht.1
  liquid_diff2_space_interior t ht := hsol.liquid_diff2_space_interior t ht.1
  liquid_diff_time_interior t ht := hsol.liquid_diff_time_interior t ht.1
  liquid_deriv_space_continuousOn_interior :=
    hsol.liquid_deriv_space_continuousOn_interior.mono fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  liquid_deriv2_space_continuousOn_interior :=
    hsol.liquid_deriv2_space_continuousOn_interior.mono fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  liquid_deriv_time_continuousOn_interior :=
    hsol.liquid_deriv_time_continuousOn_interior.mono fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  liquid_heat_eq t ht := hsol.liquid_heat_eq t ht.1
  liquid_diffOn_space t ht := hsol.liquid_diffOn_space_compl t ⟨ht.1, notMem_empty t⟩
  liquid_derivWithin_space_continuousOn :=
    hsol.liquid_derivWithin_space_continuousOn.mono fun p hp ↦ ⟨⟨hp.1.1, notMem_empty p.2⟩, hp.2⟩
  liquid_left_neumann t ht := hsol.liquid_left_neumann t ⟨ht.1, notMem_empty t⟩
  solid_continuousOn := hsol.solid_continuousOn.mono fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  solid_init := hsol.solid_init
  solid_interface t ht := hsol.solid_interface t ht.1
  solid_diff_space_interior t ht := hsol.solid_diff_space_interior t ht.1
  solid_diff2_space_interior t ht := hsol.solid_diff2_space_interior t ht.1
  solid_diff_time_interior t ht := hsol.solid_diff_time_interior t ht.1
  solid_deriv_space_continuousOn_interior :=
    hsol.solid_deriv_space_continuousOn_interior.mono fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  solid_deriv2_space_continuousOn_interior :=
    hsol.solid_deriv2_space_continuousOn_interior.mono fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  solid_deriv_time_continuousOn_interior :=
    hsol.solid_deriv_time_continuousOn_interior.mono fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  solid_heat_eq t ht := hsol.solid_heat_eq t ht.1
  solid_diffOn_space t ht := hsol.solid_diffOn_space_compl t ⟨ht.1, notMem_empty t⟩
  solid_derivWithin_space_continuousOn :=
    hsol.solid_derivWithin_space_continuousOn.mono fun p hp ↦ ⟨⟨hp.1.1, notMem_empty p.2⟩, hp.2⟩
  solid_right_neumann t ht := hsol.solid_right_neumann t ⟨ht.1, notMem_empty t⟩

private theorem liquidPhase {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s) :
    PhaseSol M.liquidDiffusivity M.liquidConductivity M.domainLength T s q_c
      (fun x t ↦ Tl x t - M.meltingTemp) := by
  have hds : ∀ t, deriv (fun y ↦ Tl y t - M.meltingTemp) = deriv (fun y ↦ Tl y t) :=
    fun _ ↦ funext fun _ ↦ deriv_sub_const M.meltingTemp
  have hdw_eq : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc 0 (s t),
      derivWithin (fun y ↦ Tl y t - M.meltingTemp) (Icc 0 (s t)) x =
        derivWithin (fun y ↦ Tl y t) (Icc 0 (s t)) x := fun t ht x hx ↦
    ((hsol.liquid_diffOn_space t ht x hx).hasDerivWithinAt.sub_const M.meltingTemp).derivWithin
      (uniqueDiffOn_Icc (hsol.interface_mem_Ioo t ⟨ht.1.le, ht.2⟩).1 x hx)
  exact ⟨M.liquidDiffusivity_pos, M.liquidConductivity_pos, M.domainLength_pos, hsol.T_pos,
    hsol.interface_continuousOn, fun t ht ↦ (hsol.interface_mem_Ioo t ht).1,
    fun t ht ↦ (hsol.interface_mem_Ioo t ht).2.le,
    (hsol.liquid_continuousOn.sub continuousOn_const).congr fun _ _ ↦ rfl,
    fun t ht ↦ by rw [hsol.liquid_interface t ht, sub_self],
    fun t ht x hx ↦ (hsol.liquid_diff_space_interior t ht x hx).sub_const _,
    fun t ht x hx ↦ by rw [hds]; exact hsol.liquid_diff2_space_interior t ht x hx,
    fun t ht x hx ↦ (hsol.liquid_diff_time_interior t ht x hx).sub_const _,
    hsol.liquid_deriv2_space_continuousOn_interior.congr fun p _ ↦ by rw [hds],
    hsol.liquid_deriv_time_continuousOn_interior.congr fun _ _ ↦ deriv_sub_const M.meltingTemp,
    fun t ht x hx ↦ by rw [deriv_sub_const, hds]; exact hsol.liquid_heat_eq t ht x hx,
    fun t ht ↦ (hsol.liquid_diffOn_space t ht).sub_const _,
    hsol.liquid_derivWithin_space_continuousOn.congr fun p (hp : p.2 ∈ Ioc 0 T ∧
      p.1 ∈ Icc 0 (s p.2)) ↦ hdw_eq p.2 hp.1 p.1 hp.2,
    fun t ht ↦ by
      rw [hdw_eq t ht 0 (left_mem_Icc.mpr (hsol.interface_mem_Ioo t ⟨ht.1.le, ht.2⟩).1.le),
        hsol.liquid_left_neumann t ht]⟩

private theorem solidPhase_derivWithin {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s)
    {t : ℝ} (ht : t ∈ Ioc 0 T) {y : ℝ} (hy : y ∈ Icc 0 (M.domainLength - s t)) :
    HasDerivWithinAt (fun z ↦ M.meltingTemp - Ts (M.domainLength - z) t)
      (derivWithin (fun x ↦ Ts x t) (Icc (s t) M.domainLength) (M.domainLength - y))
      (Icc 0 (M.domainLength - s t)) y :=
  ((hasDerivWithinAt_const y (Icc 0 (M.domainLength - s t)) M.meltingTemp).sub
    ((hsol.solid_diffOn_space t ht (M.domainLength - y)
      ⟨by linarith [hy.2], by linarith [hy.1]⟩).hasDerivWithinAt.comp y
      (((hasDerivAt_const y M.domainLength).sub (hasDerivAt_id' y)).congr_deriv
        (zero_sub 1)).hasDerivWithinAt fun _ hz ↦ ⟨by linarith [hz.2],
          by linarith [hz.1]⟩)).congr_deriv
    (by ring)

private theorem solidPhase {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s) :
    PhaseSol M.solidDiffusivity M.solidConductivity M.domainLength T
      (fun t ↦ M.domainLength - s t) q_f (fun y t ↦ M.meltingTemp - Ts (M.domainLength - y) t) := by
  have hrefl : ∀ y : ℝ, HasDerivAt (fun z ↦ M.domainLength - z) (-1) y :=
    fun y ↦ ((hasDerivAt_const y M.domainLength).sub (hasDerivAt_id' y)).congr_deriv (zero_sub 1)
  have hrefl_c : Continuous fun p : ℝ × ℝ ↦ (M.domainLength - p.1, p.2) := by fun_prop
  have hd1 : ∀ t ∈ Ioo 0 T, ∀ y ∈ Ioo 0 (M.domainLength - s t),
      HasDerivAt (fun z ↦ M.meltingTemp - Ts (M.domainLength - z) t)
        (deriv (fun x ↦ Ts x t) (M.domainLength - y)) y := fun t ht y hy ↦
    ((hasDerivAt_const y M.meltingTemp).sub ((hsol.solid_diff_space_interior t ht
      (M.domainLength - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).hasDerivAt.comp y
        (hrefl y))).congr_deriv (by ring)
  have hd2 : ∀ t ∈ Ioo 0 T, ∀ y ∈ Ioo 0 (M.domainLength - s t),
      HasDerivAt (deriv (fun z ↦ M.meltingTemp - Ts (M.domainLength - z) t))
        (-deriv (deriv (fun x ↦ Ts x t)) (M.domainLength - y)) y := fun t ht y hy ↦ by
    have heq : deriv (fun z ↦ M.meltingTemp - Ts (M.domainLength - z) t) =ᶠ[𝓝 y]
        fun z ↦ deriv (fun x ↦ Ts x t) (M.domainLength - z) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz; exact (hd1 t ht z hz).deriv
    exact ((hsol.solid_diff2_space_interior t ht (M.domainLength - y)
      ⟨by linarith [hy.2], by linarith [hy.1]⟩).hasDerivAt.comp y (hrefl y)).congr_deriv
      (by ring) |>.congr_of_eventuallyEq heq
  have hdt : ∀ t ∈ Ioo 0 T, ∀ y ∈ Ioo 0 (M.domainLength - s t),
      HasDerivAt (fun τ ↦ M.meltingTemp - Ts (M.domainLength - y) τ)
        (-deriv (fun τ ↦ Ts (M.domainLength - y) τ) t) t := fun t ht y hy ↦
    ((hasDerivAt_const t M.meltingTemp).sub (hsol.solid_diff_time_interior t ht
      (M.domainLength - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).hasDerivAt).congr_deriv
      (zero_sub _)
  have hmap_i : MapsTo (fun p : ℝ × ℝ ↦ (M.domainLength - p.1, p.2))
      {p | p.2 ∈ Ioo 0 T ∧ p.1 ∈ Ioo 0 (M.domainLength - s p.2)}
      {p | p.2 ∈ Ioo 0 T ∧ p.1 ∈ Ioo (s p.2) M.domainLength} :=
    fun _ hp ↦ ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩
  have hmap_c : MapsTo (fun p : ℝ × ℝ ↦ (M.domainLength - p.1, p.2))
      {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc 0 (M.domainLength - s p.2)}
      {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc (s p.2) M.domainLength} :=
    fun _ hp ↦ ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩
  have hmap_oc : MapsTo (fun p : ℝ × ℝ ↦ (M.domainLength - p.1, p.2))
      {p | p.2 ∈ Ioc 0 T ∧ p.1 ∈ Icc 0 (M.domainLength - s p.2)}
      {p | p.2 ∈ Ioc 0 T ∧ p.1 ∈ Icc (s p.2) M.domainLength} :=
    fun _ hp ↦ ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩
  exact ⟨M.solidDiffusivity_pos, M.solidConductivity_pos, M.domainLength_pos, hsol.T_pos,
    continuousOn_const.sub hsol.interface_continuousOn,
    fun t ht ↦ sub_pos.mpr (hsol.interface_mem_Ioo t ht).2,
    fun t ht ↦ by linarith [(hsol.interface_mem_Ioo t ht).1],
    (continuousOn_const.sub (hsol.solid_continuousOn.comp hrefl_c.continuousOn hmap_c)).congr
      fun _ _ ↦ rfl,
    fun t ht ↦ by rw [sub_sub_cancel, hsol.solid_interface t ht, sub_self],
    fun t ht y hy ↦ (hd1 t ht y hy).differentiableAt,
    fun t ht y hy ↦ (hd2 t ht y hy).differentiableAt,
    fun t ht y hy ↦ (hdt t ht y hy).differentiableAt,
    ((hsol.solid_deriv2_space_continuousOn_interior.comp hrefl_c.continuousOn hmap_i).neg).congr
      fun p (hp : p.2 ∈ Ioo 0 T ∧ p.1 ∈ Ioo 0 (M.domainLength - s p.2)) ↦
        (hd2 p.2 hp.1 p.1 hp.2).deriv,
    ((hsol.solid_deriv_time_continuousOn_interior.comp hrefl_c.continuousOn hmap_i).neg).congr
      fun p (hp : p.2 ∈ Ioo 0 T ∧ p.1 ∈ Ioo 0 (M.domainLength - s p.2)) ↦
        (hdt p.2 hp.1 p.1 hp.2).deriv,
    fun t ht y hy ↦ by
      rw [(hdt t ht y hy).deriv, (hd2 t ht y hy).deriv,
        hsol.solid_heat_eq t ht (M.domainLength -
          y) ⟨by linarith [hy.2], by linarith [hy.1]⟩]; ring,
    fun t ht y hy ↦ (hsol.solidPhase_derivWithin ht hy).differentiableWithinAt,
    (hsol.solid_derivWithin_space_continuousOn.comp hrefl_c.continuousOn hmap_oc).congr
      fun p (hp : p.2 ∈ Ioc 0 T ∧ p.1 ∈ Icc 0 (M.domainLength - s p.2)) ↦
        (hsol.solidPhase_derivWithin hp.1 hp.2).derivWithin
          (uniqueDiffOn_Icc (sub_pos.mpr (hsol.interface_mem_Ioo p.2 ⟨hp.1.1.le, hp.1.2⟩).2)
            p.1 hp.2),
    fun t ht ↦ by
      have hrp := sub_pos.mpr (hsol.interface_mem_Ioo t ⟨ht.1.le, ht.2⟩).2
      rw [(hsol.solidPhase_derivWithin ht (left_mem_Icc.mpr hrp.le)).derivWithin
        (uniqueDiffOn_Icc hrp 0 (left_mem_Icc.mpr hrp.le)), sub_zero,
        hsol.solid_right_neumann t ht]⟩

/-- Exact finite-horizon two-phase enthalpy conservation law on `[0, T]` when `q_c` and `q_f` are
continuous on `[0, T]`. -/
theorem enthalpy_balance {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s)
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    _root_.StefanProblem.twoPhaseEnthalpy M (s t) (fun x ↦ Tl x t) (fun x ↦ Ts x t) =
      M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
        ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) := by
  let Φ : ℝ → ℝ := fun τ ↦
    _root_.StefanProblem.twoPhaseEnthalpy M (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ) -
      ∫ r in (0 : ℝ)..τ, (q_c r - q_f r)
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := by
    have hl := _root_.StefanProblem.continuousOn_liquid_integral_Icc
      (F := fun x τ ↦ Tl x τ - M.meltingTemp) hsol.T_pos.le hsol.interface_continuousOn
      (fun τ hτ ↦ (hsol.interface_mem_Ioo τ hτ).1.le) continuousOn_const hsol.interface_continuousOn
      (fun τ hτ ↦ ⟨le_rfl, (hsol.interface_mem_Ioo τ hτ).1.le⟩)
      (fun τ hτ ↦ ⟨(hsol.interface_mem_Ioo τ hτ).1.le, le_rfl⟩)
      ((hsol.liquid_continuousOn.sub continuousOn_const).congr fun _ _ ↦ rfl)
    have hs := _root_.StefanProblem.continuousOn_solid_integral_Icc
      (F := fun x τ ↦ Ts x τ - M.meltingTemp) hsol.T_pos.le hsol.interface_continuousOn
      (fun τ hτ ↦ (hsol.interface_mem_Ioo τ hτ).2.le)
      ((hsol.solid_continuousOn.sub continuousOn_const).congr fun _ _ ↦ rfl)
    have hE_c : ContinuousOn (fun τ ↦
        _root_.StefanProblem.twoPhaseEnthalpy M (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ))
        (Icc 0 T) := (((continuousOn_const.mul hl).add (continuousOn_const.mul hs)).add
      (continuousOn_const.mul hsol.interface_continuousOn)).congr fun τ _ ↦
        (_root_.StefanProblem.twoPhaseEnthalpy_def M (s τ) (fun x ↦ Tl x τ) (fun x ↦ Ts x τ)).symm
    have hsub_c : ContinuousOn (fun r ↦ q_c r - q_f r) (Icc 0 T) := hqc_cont.sub hqf_cont
    obtain ⟨rM, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hsol.T_pos.le⟩
      (continuous_abs.comp_continuousOn hsub_c)
    have hnet_c : ContinuousOn (fun τ ↦ ∫ r in (0 : ℝ)..τ, (q_c r - q_f r)) (Icc 0 T) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := ⟨|q_c rM - q_f rM|, abs_nonneg _⟩)
        fun x hx y hy ↦ ?_).continuousOn
      have hsub_i : (∫ r in (0 : ℝ)..x, (q_c r - q_f r)) - ∫ r in (0 : ℝ)..y, (q_c r - q_f r) =
          ∫ r in y..x, (q_c r - q_f r) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hsub_c.mono (uIcc_subset_Icc ⟨le_rfl, hsol.T_pos.le⟩ hy)).intervalIntegrable)
          ((hsub_c.mono (uIcc_subset_Icc hy hx)).intervalIntegrable)]; ring
      rw [Real.dist_eq, hsub_i, Real.dist_eq]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
        (C := |q_c rM - q_f rM|) fun r hr ↦
          (Real.norm_eq_abs _).trans_le (hmax (uIcc_subset_Icc hy hx (uIoc_subset_uIcc hr)))
      rwa [Real.norm_eq_abs] at hle
    exact hE_c.sub hnet_c
  have hΦ_eq_Ioo : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < T → Φ t₂ = Φ t₁ := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂
    have hsub : Icc t₁ t₂ ⊆ Ioo 0 T := fun τ hτ ↦ ⟨ht₁.trans_le hτ.1, hτ.2.trans_lt ht₂⟩
    have hsub_c : Icc t₁ t₂ ⊆ Icc 0 T := fun τ hτ ↦ ⟨(hsub hτ).1.le, (hsub hτ).2.le⟩
    have hs_dc := hsol.deriv_interface_continuousOn hsub
    have hliq := hsol.liquidPhase.l1_sub ht₁₂ hsub
      (fun τ hτ ↦ (hsol.interface_hasDerivAt (hsub hτ)).differentiableAt) hs_dc
    have hr_hd : ∀ τ ∈ Icc t₁ t₂, HasDerivAt (fun r ↦ M.domainLength - s r) (-deriv s τ) τ :=
      fun τ hτ ↦ ((hasDerivAt_const τ M.domainLength).sub
        (hsol.interface_hasDerivAt (hsub hτ)).differentiableAt.hasDerivAt).congr_deriv (zero_sub _)
    have hsol_l1 := hsol.solidPhase.l1_sub ht₁₂ hsub (fun τ hτ ↦ (hr_hd τ hτ).differentiableAt)
      (hs_dc.neg.congr fun τ hτ ↦ (hr_hd τ hτ).deriv)
    have hcov : ∀ τ : ℝ, (∫ y in (0 : ℝ)..(M.domainLength - s τ),
          (M.meltingTemp - Ts (M.domainLength - y) τ)) =
        -(∫ x in (s τ)..M.domainLength, (Ts x τ - M.meltingTemp)) := fun τ ↦ by
      rw [← intervalIntegral.integral_neg]
      have h1 := intervalIntegral.integral_comp_sub_left (fun x ↦ M.meltingTemp - Ts x τ)
        M.domainLength (a := 0) (b := M.domainLength - s τ)
      simp only [sub_sub_cancel, sub_zero] at h1
      rw [h1]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hcov t₂, hcov t₁] at hsol_l1
    have hliq_m := congrArg ((M.liquidConductivity / M.liquidDiffusivity) * ·) hliq
    have hsol_m := congrArg (-(M.solidConductivity / M.solidDiffusivity) * ·) hsol_l1
    rw [← mul_assoc, div_mul_cancel₀ _ M.liquidDiffusivity_ne_zero,
      ← intervalIntegral.integral_const_mul] at hliq_m
    rw [← mul_assoc, show -(M.solidConductivity / M.solidDiffusivity) * M.solidDiffusivity =
      -M.solidConductivity by field_simp [M.solidDiffusivity_ne_zero],
      ← intervalIntegral.integral_const_mul] at hsol_m
    have hint_qc : IntervalIntegrable q_c volume t₁ t₂ :=
      (hqc_cont.mono (uIcc_of_le ht₁₂.le ▸ hsub_c)).intervalIntegrable
    have hint_qf : IntervalIntegrable q_f volume t₁ t₂ :=
      (hqf_cont.mono (uIcc_of_le ht₁₂.le ▸ hsub_c)).intervalIntegrable
    have hdw_l : ∀ τ ∈ Icc t₁ t₂, derivWithin (fun y ↦ Tl y τ - M.meltingTemp) (Icc 0 (s τ)) (s τ) =
        derivWithin (fun y ↦ Tl y τ) (Icc 0 (s τ)) (s τ) := fun τ hτ ↦
      ((hsol.liquid_diffOn_space τ ⟨(hsub hτ).1, (hsub hτ).2.le⟩ (s τ)
        (right_mem_Icc.mpr (hsol.interface_mem_Ioo τ (hsub_c hτ)).1.le)).hasDerivWithinAt.sub_const
          M.meltingTemp).derivWithin
        (uniqueDiffOn_Icc (hsol.interface_mem_Ioo τ (hsub_c hτ)).1 (s τ)
          (right_mem_Icc.mpr (hsol.interface_mem_Ioo τ (hsub_c hτ)).1.le))
    have hdw_s : ∀ τ ∈ Icc t₁ t₂,
        derivWithin (fun y ↦ M.meltingTemp - Ts (M.domainLength - y) τ)
          (Icc 0 (M.domainLength - s τ)) (M.domainLength - s τ) =
          derivWithin (fun x ↦ Ts x τ) (Icc (s τ) M.domainLength) (s τ) := fun τ hτ ↦ by
      have hrp := sub_pos.mpr (hsol.interface_mem_Ioo τ (hsub_c hτ)).2
      rw [(hsol.solidPhase_derivWithin ⟨(hsub hτ).1, (hsub hτ).2.le⟩
        (right_mem_Icc.mpr hrp.le)).derivWithin
        (uniqueDiffOn_Icc hrp (M.domainLength - s τ) (right_mem_Icc.mpr hrp.le)), sub_sub_cancel]
    have hc_l : ContinuousOn (fun τ ↦ M.liquidConductivity *
        (derivWithin (fun y ↦ Tl y τ - M.meltingTemp) (Icc 0 (s τ)) (s τ) +
          q_c τ / M.liquidConductivity)) (Icc t₁ t₂) :=
      (continuousOn_const.mul ((hsol.liquid_derivWithin_space_continuousOn.comp
        ((hsol.interface_continuousOn.mono hsub_c).prodMk continuousOn_id)
        fun τ hτ ↦ ⟨⟨(hsub hτ).1, (hsub hτ).2.le⟩,
          (hsol.interface_mem_Ioo τ (hsub_c hτ)).1.le, le_rfl⟩).add
        ((hqc_cont.mono hsub_c).div_const _))).congr fun τ hτ ↦ by rw [hdw_l τ hτ]; rfl
    have hc_s : ContinuousOn (fun τ ↦ -M.solidConductivity *
        (derivWithin (fun y ↦ M.meltingTemp - Ts (M.domainLength - y) τ)
            (Icc 0 (M.domainLength - s τ)) (M.domainLength - s τ) +
          q_f τ / M.solidConductivity)) (Icc t₁ t₂) :=
      (continuousOn_const.mul ((hsol.solid_derivWithin_space_continuousOn.comp
        ((hsol.interface_continuousOn.mono hsub_c).prodMk continuousOn_id)
        fun τ hτ ↦ ⟨⟨(hsub hτ).1, (hsub hτ).2.le⟩, le_rfl,
          (hsol.interface_mem_Ioo τ (hsub_c hτ)).2.le⟩).add
        ((hqf_cont.mono hsub_c).div_const _))).congr fun τ hτ ↦ by rw [hdw_s τ hτ]; rfl
    have hsum_int : (∫ τ in t₁..t₂, M.liquidConductivity *
          (derivWithin (fun y ↦ Tl y τ - M.meltingTemp) (Icc 0 (s τ)) (s τ) +
            q_c τ / M.liquidConductivity)) +
        (∫ τ in t₁..t₂, -M.solidConductivity *
          (derivWithin (fun y ↦ M.meltingTemp - Ts (M.domainLength - y) τ)
              (Icc 0 (M.domainLength - s τ)) (M.domainLength - s τ) +
            q_f τ / M.solidConductivity)) =
        -M.latentHeatVol * (s t₂ - s t₁) + ∫ τ in t₁..t₂, (q_c τ - q_f τ) := by
      rw [← intervalIntegral.integral_add
        (hc_l.mono (uIcc_of_le ht₁₂.le ▸ Subset.rfl)).intervalIntegrable
        (hc_s.mono (uIcc_of_le ht₁₂.le ▸ Subset.rfl)).intervalIntegrable]
      have hcongr : (∫ τ in t₁..t₂, (M.liquidConductivity *
            (derivWithin (fun y ↦ Tl y τ - M.meltingTemp) (Icc 0 (s τ)) (s τ) +
              q_c τ / M.liquidConductivity) +
          -M.solidConductivity *
            (derivWithin (fun y ↦ M.meltingTemp - Ts (M.domainLength - y) τ)
                (Icc 0 (M.domainLength - s τ)) (M.domainLength - s τ) +
              q_f τ / M.solidConductivity))) =
          ∫ τ in t₁..t₂, (-M.latentHeatVol * deriv s τ + (q_c τ - q_f τ)) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          have hτm : τ ∈ Icc t₁ t₂ := uIcc_of_le ht₁₂.le ▸ hτ
          rw [hdw_l τ hτm, hdw_s τ hτm, (hsol.interface_hasDerivAt (hsub hτm)).deriv]
          field_simp [M.liquidConductivity_ne_zero, M.solidConductivity_ne_zero,
            M.latentHeatVol_ne_zero]; ring
      rw [hcongr, intervalIntegral.integral_add
        ((hs_dc.mono (uIcc_of_le ht₁₂.le ▸ Subset.rfl)).intervalIntegrable.const_mul
          (-M.latentHeatVol))
        (hint_qc.sub hint_qf), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ hτ ↦ (hsol.interface_hasDerivAt
            (hsub (uIcc_of_le ht₁₂.le ▸ hτ))).differentiableAt.hasDerivAt)
          (hs_dc.mono (uIcc_of_le ht₁₂.le ▸ Subset.rfl)).intervalIntegrable]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (((hqc_cont.sub hqf_cont).mono
        (uIcc_of_le ht₁.le ▸ Icc_subset_Icc_right (ht₁₂.trans ht₂).le)).intervalIntegrable)
      (hint_qc.sub hint_qf)
    simp only [Pi.sub_apply] at hadj
    dsimp only [Φ]
    rw [_root_.StefanProblem.twoPhaseEnthalpy_def, _root_.StefanProblem.twoPhaseEnthalpy_def]
    linarith [hliq_m, hsol_m, hsum_int, hadj]
  have hΦ_const : ∀ τ ∈ Icc 0 T, Φ τ = Φ (T / 2) := fun τ hτ ↦ by
    have hc_m : T / 2 ∈ Ioo 0 T := ⟨half_pos hsol.T_pos, half_lt_self hsol.T_pos⟩
    have hne : (𝓝[Ioo (0 : ℝ) T] τ).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hsol.T_pos.ne]; exact hτ)
    refine tendsto_nhds_unique ((hΦ_cont τ hτ).mono_left (nhdsWithin_mono τ Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ?_))
    rcases lt_trichotomy r (T / 2) with hlt | rfl | hgt
    · exact hΦ_eq_Ioo r (T / 2) hr.1 hlt hc_m.2
    · rfl
    · exact (hΦ_eq_Ioo (T / 2) r hc_m.1 hgt hr.2).symm
  have hΦ0 : Φ 0 =
      M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ := by
    dsimp only [Φ]
    rw [intervalIntegral.integral_same, sub_zero, hsol.interface_init,
      _root_.StefanProblem.twoPhaseEnthalpy_def,
        _root_.StefanProblem.twoPhaseAsymptoticInterface_def,
      intervalIntegral.integral_congr fun x hx ↦
        congrArg (· - M.meltingTemp) (hsol.liquid_init x (uIcc_of_le hsol.s₀_mem_Ioo.1.le ▸ hx)),
      intervalIntegral.integral_congr fun x hx ↦
        congrArg (· - M.meltingTemp) (hsol.solid_init x (uIcc_of_le hsol.s₀_mem_Ioo.2.le ▸ hx))]
    field_simp [M.latentHeatVol_ne_zero, M.liquidDiffusivity_ne_zero, M.solidDiffusivity_ne_zero]
    ring
  have hEq := (hΦ_const t ht).trans (hΦ_const 0 ⟨le_rfl, hsol.T_pos.le⟩).symm
  rw [hΦ0] at hEq; dsimp only [Φ] at hEq; linarith

end IsTwoPhaseHorizonSol

end HorizonSolution

/-! ### 2. Finite-Horizon Box Barriers, Interface Margin, and Self-Closing Velocity Bound -/

section BoxBarriersAndVelocity

private theorem derivWithin_Icc_right_nonpos_of_isMinOn {g : ℝ → ℝ} {a b g' : ℝ}
    (hab : a < b) (hmin : IsMinOn g (Set.Icc a b) b)
    (hd : HasDerivWithinAt g g' (Set.Icc a b) b) : g' ≤ 0 := by
  have hne : (𝓝[Set.Ioo a b] b).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ right_mem_Icc.mpr hab.le)
  have hpt : ∀ x ∈ Set.Ioo a b, slope g b x ≤ 0 := fun x hx ↦ by
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin ⟨hx.1.le, hx.2.le⟩))
      (sub_neg.mpr hx.2).le
  exact le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono b fun x (hx : x ∈ Set.Ioo a b) ↦ ⟨⟨hx.1.le, hx.2.le⟩, hx.2.ne⟩))
    (Filter.eventually_of_mem self_mem_nhdsWithin hpt)

private theorem cannonPrimicerio_phase_small {α k γ L Tbar qBar η : ℝ}
    (hα : 0 < α) (hk : 0 < k) (hL : 0 < L) (hTbar : 0 < Tbar) (hη : 0 < η)
    (hsm : (k * max Tbar (qBar * L * k⁻¹) / α) * (1 + α / (L ^ 2 * η)) < γ / 4) :
    (k / α) * (Tbar + qBar * L / k) < γ / 2 := by
  let ε := max Tbar (qBar * L * k⁻¹)
  have h1 : Tbar + qBar * L / k ≤ 2 * ε := by
    dsimp [ε]; rw [div_eq_mul_inv]
    linarith [le_max_left Tbar (qBar * L * k⁻¹), le_max_right Tbar (qBar * L * k⁻¹)]
  have h2 : k * ε / α < γ / 4 :=
    (le_mul_of_one_le_right (by positivity)
      (by linarith [div_pos hα (mul_pos (sq_pos_of_pos hL) hη)])).trans_lt hsm
  have h3 : (k / α) * (2 * ε) = 2 * (k * ε / α) := by ring
  nlinarith [mul_le_mul_of_nonneg_left h1 (div_pos hk hα).le]

private theorem PhaseSol.affine_nonneg {α k L t₀ : ℝ} {r q : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (P : PhaseSol α k L t₀ r q u) (a b c : ℝ)
    (hinit : ∀ x ∈ Set.Icc 0 (r 0), 0 ≤ a + b * x + c * u x 0)
    (hright : ∀ t ∈ Set.Ioc 0 t₀, 0 ≤ a + b * r t)
    (hneum : ∀ t ∈ Set.Ioo 0 t₀, b + c * (-q t / k) ≤ 0) :
    ∀ t ∈ Set.Icc 0 t₀, ∀ x ∈ Set.Icc 0 (r t), 0 ≤ a + b * x + c * u x t := by
  have hd1 : ∀ t ∈ Set.Ioo 0 t₀, ∀ x ∈ Set.Ioo 0 (r t),
      HasDerivAt (fun y ↦ a + b * y + c * u y t) (b + c * deriv (fun y ↦ u y t) x) x :=
    fun t ht x hx ↦ (((hasDerivAt_id' x).const_mul b).const_add a).congr_deriv (by ring) |>.add
      ((P.hu_dx t ht x hx).hasDerivAt.const_mul c)
  have hd2 : ∀ t ∈ Set.Ioo 0 t₀, ∀ x ∈ Set.Ioo 0 (r t),
      HasDerivAt (deriv (fun y ↦ a + b * y + c * u y t))
        (c * deriv (deriv (fun y ↦ u y t)) x) x := fun t ht x hx ↦ by
    have heq : deriv (fun y ↦ a + b * y + c * u y t) =ᶠ[𝓝 x]
        fun y ↦ b + c * deriv (fun z ↦ u z t) y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact (hd1 t ht y hy).deriv
    exact (((P.hu_dxx t ht x hx).hasDerivAt.const_mul c).const_add b).congr_of_eventuallyEq heq
  have hdt : ∀ t ∈ Set.Ioo 0 t₀, ∀ x ∈ Set.Ioo 0 (r t),
      HasDerivAt (fun τ ↦ a + b * x + c * u x τ) (c * deriv (fun τ ↦ u x τ) t) t :=
    fun t ht x hx ↦ ((P.hu_dt t ht x hx).hasDerivAt.const_mul c).const_add _
  have hdw : ∀ t ∈ Set.Ioo 0 t₀, HasDerivWithinAt (fun y ↦ a + b * y + c * u y t)
      (b + c * derivWithin (fun y ↦ u y t) (Set.Icc 0 (r t)) 0) (Set.Icc 0 (r t)) 0 := fun t ht ↦
    (((((hasDerivAt_id' (0 : ℝ)).const_mul b).const_add a).congr_deriv
      (by ring)).hasDerivWithinAt).add
      ((P.hu_diffOn t ⟨ht.1, ht.2.le⟩ 0
        (left_mem_Icc.mpr (P.hr_p t ⟨ht.1.le, ht.2.le⟩).le)).hasDerivWithinAt.const_mul c)
  refine _root_.StefanProblem.moving_neumann_dirichlet_min_principle P.hα P.ht₀ P.hr_c P.hr_p
    (((continuousOn_const.add (continuousOn_const.mul continuousOn_fst)).add
      (continuousOn_const.mul P.hu_c)).congr fun _ _ ↦ rfl)
    hinit (fun t ht ↦ by rw [P.hu_r t ht, mul_zero, add_zero]; exact hright t ht)
    (fun t ht x hx ↦ (hd1 t ht x hx).differentiableAt)
    (fun t ht x hx ↦ (hd2 t ht x hx).differentiableAt)
    (fun t ht x hx ↦ (hdt t ht x hx).differentiableAt)
    (fun t ht x hx ↦ by
      rw [(hd2 t ht x hx).deriv, (hdt t ht x hx).deriv, P.hu_heat t ht x hx]; linarith)
    (fun t ht ↦ (hdw t ht).differentiableWithinAt)
    (fun t ht ↦ by
      have hrp := P.hr_p t ⟨ht.1.le, ht.2.le⟩
      rw [(hdw t ht).derivWithin (uniqueDiffOn_Icc hrp 0 (left_mem_Icc.mpr hrp.le)),
        P.hu_neum t ⟨ht.1, ht.2.le⟩]; exact hneum t ht)

private theorem PhaseSol.box_barrier {α k L t₀ Tbar qBar : ℝ} {r q : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (P : PhaseSol α k L t₀ r q u) (hTbar : 0 < Tbar) (hqBar : 0 < qBar)
    (hinit : ∀ x ∈ Set.Icc 0 (r 0), 0 ≤ u x 0 ∧ u x 0 ≤ Tbar)
    (hq : ∀ t ∈ Set.Ioo 0 t₀, q t ∈ Set.Icc 0 qBar) :
    ∀ t ∈ Set.Icc 0 t₀, ∀ x ∈ Set.Icc 0 (r t), 0 ≤ u x t ∧ u x t ≤ Tbar + qBar * L / k := by
  have hlo := P.affine_nonneg 0 0 1 (fun x hx ↦ by linarith [(hinit x hx).1])
    (fun _ _ ↦ by linarith) (fun t ht ↦ by
      have := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hq t ht).1) P.hk.le; linarith)
  have hhi := P.affine_nonneg (Tbar + qBar * L / k) (-(qBar / k)) (-1)
    (fun x hx ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hx.2.trans (P.hr_le 0 ⟨le_rfl, P.ht₀.le⟩))
        (div_nonneg hqBar.le P.hk.le)
      have h2 : qBar / k * L = qBar * L / k := div_mul_eq_mul_div qBar k L
      linarith [(hinit x hx).2])
    (fun t ht ↦ by
      have h1 := mul_le_mul_of_nonneg_left (P.hr_le t ⟨ht.1.le, ht.2⟩) (div_nonneg hqBar.le P.hk.le)
      have h2 : qBar / k * L = qBar * L / k := div_mul_eq_mul_div qBar k L
      linarith)
    (fun t ht ↦ by
      have h1 := div_le_div_of_nonneg_right (hq t ht).2 P.hk.le
      have h2 : -1 * (-q t / k) = q t / k := by ring
      linarith)
  intro t ht x hx
  have h0 := mul_nonneg (div_nonneg hqBar.le P.hk.le) hx.1
  exact ⟨by linarith [hlo t ht x hx], by linarith [hhi t ht x hx]⟩

private theorem horizon_box_barriers {T t₀ : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀ TlBar TsBar ηl ηs qcBar qfBar : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (ht₀_le : t₀ ≤ T) (hsol : IsTwoPhaseHorizonSol t₀ M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s)
    (hTlBar : 0 < TlBar) (hTsBar : 0 < TsBar) (hqcBar : 0 < qcBar) (hqfBar : 0 < qfBar)
    (hTl₀_barrier : ∀ x ∈ Set.Icc 0 s₀,
      Tl₀ x - M.meltingTemp ∈ Set.Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)))))
    (hTs₀_barrier : ∀ x ∈ Set.Icc s₀ M.domainLength,
      Ts₀ x - M.meltingTemp ∈ Set.Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀)))) 0)
    (hqc_bounds : ∀ t ∈ Set.Icc 0 T, q_c t ∈ Set.Icc 0 qcBar)
    (hqf_bounds : ∀ t ∈ Set.Icc 0 T, q_f t ∈ Set.Icc 0 qfBar) :
    (∀ t ∈ Set.Icc 0 t₀, ∀ x ∈ Set.Icc 0 (s t),
      0 ≤ Tl x t - M.meltingTemp ∧
        Tl x t - M.meltingTemp ≤ TlBar + qcBar * M.domainLength / M.liquidConductivity) ∧
    (∀ t ∈ Set.Icc 0 t₀, ∀ x ∈ Set.Icc (s t) M.domainLength,
      0 ≤ M.meltingTemp - Ts x t ∧
        M.meltingTemp - Ts x t ≤ TsBar + qfBar * M.domainLength / M.solidConductivity) := by
  have hl := hsol.liquidPhase.box_barrier hTlBar hqcBar
    (fun x hx ↦ by
      rw [hsol.interface_init] at hx; rw [hsol.liquid_init x hx]
      have he := Real.exp_pos (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀))
      exact ⟨(hTl₀_barrier x hx).1, by nlinarith [(hTl₀_barrier x hx).2]⟩)
    (fun t ht ↦ hqc_bounds t ⟨ht.1.le, ht.2.le.trans ht₀_le⟩)
  have hs := hsol.solidPhase.box_barrier hTsBar hqfBar
    (fun y hy ↦ by
      rw [hsol.interface_init] at hy
      have hLy : M.domainLength - y ∈ Set.Icc s₀ M.domainLength :=
        ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [hsol.solid_init _ hLy]
      have he := Real.exp_pos
        (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (M.domainLength - y - s₀))
      exact ⟨by linarith [(hTs₀_barrier _ hLy).2], by nlinarith [(hTs₀_barrier _ hLy).1]⟩)
    (fun t ht ↦ hqf_bounds t ⟨ht.1.le, ht.2.le.trans ht₀_le⟩)
  refine ⟨hl, fun t ht x hx ↦ ?_⟩
  have h := hs t ht (M.domainLength - x) ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
  simpa only [sub_sub_cancel] using h

/-- Finite-horizon stationary box barriers and Cannon–Primicerio quantitative interface margin
for any `IsTwoPhaseHorizonSol` on `[0, t₀]` (`0 < t₀ ≤ T`). -/
theorem twoPhaseHorizonSol_box_and_margin {T t₀ : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀ TlBar TsBar ηl ηs qcBar qfBar : ℝ} {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (ht₀_le : t₀ ≤ T) (hsol : IsTwoPhaseHorizonSol t₀ M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s)
    (hTlBar : 0 < TlBar) (hTsBar : 0 < TsBar) (hηl : 0 < ηl) (hηs : 0 < ηs)
    (hqcBar : 0 < qcBar) (hqfBar : 0 < qfBar)
    (hTl₀_barrier : ∀ x ∈ Set.Icc 0 s₀,
      Tl₀ x - M.meltingTemp ∈ Set.Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)))))
    (hTs₀_barrier : ∀ x ∈ Set.Icc s₀ M.domainLength,
      Ts₀ x - M.meltingTemp ∈ Set.Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀)))) 0)
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T))
    (hqc_bounds : ∀ t ∈ Set.Icc 0 T, q_c t ∈ Set.Icc 0 qcBar)
    (hqf_bounds : ∀ t ∈ Set.Icc 0 T, q_f t ∈ Set.Icc 0 qfBar)
    (hsmall :
      let εl := max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹)
      let εs := max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹)
      max ((M.liquidConductivity * εl / M.liquidDiffusivity) *
            (1 + M.liquidDiffusivity / (M.domainLength ^ 2 * ηl)))
          ((M.solidConductivity * εs / M.solidDiffusivity) *
            (1 + M.solidDiffusivity / (M.domainLength ^ 2 * ηs))) <
        M.latentHeatVol / 4)
    (hE_open : ∀ t ∈ Set.Icc 0 T,
      M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
        ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∈ Set.Ioo 0 (M.latentHeatVol * M.domainLength)) :
    (∀ t ∈ Set.Icc 0 t₀, ∀ x ∈ Set.Icc 0 (s t),
      0 ≤ Tl x t - M.meltingTemp ∧
        Tl x t - M.meltingTemp ≤ TlBar + qcBar * M.domainLength / M.liquidConductivity) ∧
    (∀ t ∈ Set.Icc 0 t₀, ∀ x ∈ Set.Icc (s t) M.domainLength,
      0 ≤ M.meltingTemp - Ts x t ∧
        M.meltingTemp - Ts x t ≤ TsBar + qfBar * M.domainLength / M.solidConductivity) ∧
    (∀ t ∈ Set.Icc 0 t₀,
      let E := M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
        ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ)
      2 * E / (3 * M.latentHeatVol) < s t ∧
        s t < M.domainLength -
          2 * (M.latentHeatVol * M.domainLength - E) / (3 * M.latentHeatVol)) := by
  obtain ⟨hliq_box, hsol_box⟩ := horizon_box_barriers ht₀_le hsol hTlBar hTsBar hqcBar hqfBar
    hTl₀_barrier hTs₀_barrier hqc_bounds hqf_bounds
  refine ⟨hliq_box, hsol_box, fun t ht ↦ ?_⟩; dsimp only
  have hE := hE_open t ⟨ht.1, ht.2.trans ht₀_le⟩
  let E := M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
    ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ)
  have hbal := (hsol.enthalpy_balance (hqc_cont.mono (Icc_subset_Icc_right ht₀_le))
    (hqf_cont.mono (Icc_subset_Icc_right ht₀_le)) ht).symm
  rw [_root_.StefanProblem.twoPhaseEnthalpy_def] at hbal
  have hs_pos := (hsol.interface_mem_Ioo t ht).1; have hs_lt := (hsol.interface_mem_Ioo t ht).2
  have hkl := M.liquidConductivity_pos; have hαl := M.liquidDiffusivity_pos
  have hks := M.solidConductivity_pos; have hαs := M.solidDiffusivity_pos
  have hγ := M.latentHeatVol_pos; have hL := M.domainLength_pos
  let Ml := TlBar + qcBar * M.domainLength / M.liquidConductivity
  let Ms := TsBar + qfBar * M.domainLength / M.solidConductivity
  have hl_nn : 0 ≤ ∫ x in (0 : ℝ)..(s t), (Tl x t - M.meltingTemp) :=
    intervalIntegral.integral_nonneg hs_pos.le fun x hx ↦ (hliq_box t ht x hx).1
  have hl_hi : (∫ x in (0 : ℝ)..(s t), (Tl x t - M.meltingTemp)) ≤ Ml * s t := by
    have hlc : ContinuousOn (fun x ↦ Tl x t - M.meltingTemp) (Icc 0 (s t)) :=
      (hsol.liquid_continuousOn.sub continuousOn_const).comp
        (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨ht, hx⟩
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] using
      intervalIntegral.integral_mono_on (μ := volume) hs_pos.le
        (hlc.mono (uIcc_of_le hs_pos.le ▸ Subset.rfl)).intervalIntegrable
        (intervalIntegrable_const (c := Ml)) fun x hx ↦ (hliq_box t ht x hx).2
  have hs_np : (∫ x in (s t)..M.domainLength, (Ts x t - M.meltingTemp)) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hs_lt.le fun x hx ↦ by linarith [(hsol_box t ht x hx).1]
  have hs_lo : -Ms * (M.domainLength - s t) ≤
      ∫ x in (s t)..M.domainLength, (Ts x t - M.meltingTemp) := by
    have hsc : ContinuousOn (fun x ↦ Ts x t - M.meltingTemp) (Icc (s t) M.domainLength) :=
      (hsol.solid_continuousOn.sub continuousOn_const).comp
        (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨ht, hx⟩
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on (μ := volume) hs_lt.le (intervalIntegrable_const (c := -Ms))
        (hsc.mono (uIcc_of_le hs_lt.le ▸ Subset.rfl)).intervalIntegrable
        fun x hx ↦ by linarith [(hsol_box t ht x hx).2]
  let Dl := M.latentHeatVol + (M.liquidConductivity / M.liquidDiffusivity) * Ml
  let Ds := M.latentHeatVol + (M.solidConductivity / M.solidDiffusivity) * Ms
  have hDl_pos : 0 < Dl := by dsimp [Dl, Ml]; positivity
  have hDs_pos : 0 < Ds := by dsimp [Ds, Ms]; positivity
  have hDl_lt : Dl < (3 / 2 : ℝ) * M.latentHeatVol := by
    have := cannonPrimicerio_phase_small hαl hkl hL hTlBar hηl ((le_max_left _ _).trans_lt hsmall)
    dsimp [Dl, Ml]; linarith
  have hDs_lt : Ds < (3 / 2 : ℝ) * M.latentHeatVol := by
    have := cannonPrimicerio_phase_small hαs hks hL hTsBar hηs ((le_max_right _ _).trans_lt hsmall)
    dsimp [Ds, Ms]; linarith
  have hlo : E / Dl ≤ s t := (div_le_iff₀ hDl_pos).mpr <| by
    have hm1 := mul_le_mul_of_nonneg_left hl_hi (div_pos hkl hαl).le
    have hm2 := mul_nonpos_of_nonneg_of_nonpos (div_pos hks hαs).le hs_np
    have : E ≤ (M.liquidConductivity / M.liquidDiffusivity) * (Ml * s t) + 0 +
        M.latentHeatVol * s t := by linarith [hbal]
    linarith [show (M.liquidConductivity / M.liquidDiffusivity) * (Ml * s t) + 0 +
      M.latentHeatVol * s t = s t * Dl by dsimp [Dl]; ring]
  have hhi : (M.latentHeatVol * M.domainLength - E) / Ds ≤ M.domainLength - s t :=
    (div_le_iff₀ hDs_pos).mpr <| by
      have hm1 := mul_nonneg (div_pos hkl hαl).le hl_nn
      have hm2 := mul_le_mul_of_nonneg_left hs_lo (div_pos hks hαs).le
      have : M.latentHeatVol * M.domainLength - E ≤ M.latentHeatVol * M.domainLength -
          (0 + (M.solidConductivity / M.solidDiffusivity) * (-Ms * (M.domainLength - s t)) +
            M.latentHeatVol * s t) := by linarith [hbal]
      linarith [show M.latentHeatVol * M.domainLength -
        (0 + (M.solidConductivity / M.solidDiffusivity) * (-Ms * (M.domainLength - s t)) +
          M.latentHeatVol * s t) = (M.domainLength - s t) * Ds by dsimp [Ds]; ring]
  refine ⟨?_, ?_⟩
  · rw [show 2 * E / (3 * M.latentHeatVol) = E / ((3 / 2 : ℝ) * M.latentHeatVol) by
      field_simp [hγ.ne']]
    exact (div_lt_div_of_pos_left hE.1 hDl_pos hDl_lt).trans_le hlo
  · have hdiv := div_lt_div_of_pos_left (sub_pos.mpr hE.2) hDs_pos hDs_lt
    have heq : 2 * (M.latentHeatVol * M.domainLength - E) / (3 * M.latentHeatVol) =
        (M.latentHeatVol * M.domainLength - E) / ((3 / 2 : ℝ) * M.latentHeatVol) := by
      field_simp [hγ.ne']
    linarith

private theorem PhaseSol.exp_strip_grad_bound {α k L t₀ γ Tbar qBar η δ_T Λ : ℝ}
    {r q : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (P : PhaseSol α k L t₀ r q u)
    (hTbar : 0 < Tbar) (hqBar : 0 < qBar) (hη : 0 < η) (hδ_T : 0 < δ_T)
    (hr_m : ∀ t ∈ Set.Icc 0 t₀, δ_T < r t)
    (hr_d : ∀ t ∈ Set.Ioo 0 t₀, DifferentiableAt ℝ r t ∧ |deriv r t| ≤ Λ)
    (hu_box : ∀ t ∈ Set.Icc 0 t₀, ∀ x ∈ Set.Icc 0 (r t), 0 ≤ u x t ∧ u x t ≤ Tbar + qBar * L / k)
    (hu_init : ∀ x ∈ Set.Icc 0 (r 0), u x 0 ≤ Tbar * (1 - Real.exp (L * η * α⁻¹ * (x - r 0))))
    (hsmall : (k * max Tbar (qBar * L * k⁻¹) / α) * (1 + α / (L ^ 2 * η)) < γ / 4)
    (hΛ_η : L * η ≤ Λ) (hΛ_log : α / δ_T * Real.log 3 ≤ Λ) :
    ∀ t ∈ Set.Ioc 0 t₀, 0 ≤ -derivWithin (fun y ↦ u y t) (Set.Icc 0 (r t)) (r t) ∧
      -derivWithin (fun y ↦ u y t) (Set.Icc 0 (r t)) (r t) ≤ (3 * γ / (4 * k)) * Λ := by
  have hα := P.hα; have hk := P.hk; have hL := P.hL
  have hΛ_pos : 0 < Λ := (mul_pos hL hη).trans_le hΛ_η
  let M_b := Tbar + qBar * L / k; let μ := Λ / α
  have hμ_pos : 0 < μ := div_pos hΛ_pos hα
  have hd_pos : 0 < 1 - Real.exp (-μ * δ_T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hd_ge : (2 / 3 : ℝ) ≤ 1 - Real.exp (-μ * δ_T) := by
    have h1 : Real.log 3 ≤ μ * δ_T := by
      have h2 := mul_le_mul_of_nonneg_right hΛ_log (div_pos hδ_T hα).le
      have h3 : α / δ_T * Real.log 3 * (δ_T / α) = Real.log 3 := by field_simp [hδ_T.ne', hα.ne']
      have h4 : Λ * (δ_T / α) = μ * δ_T := by dsimp [μ]; ring
      linarith
    have h2 : Real.exp (-μ * δ_T) ≤ Real.exp (-Real.log 3) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h2; linarith
  let A := M_b / (1 - Real.exp (-μ * δ_T))
  let B : ℝ → ℝ → ℝ := fun x t ↦ A * (1 - Real.exp (μ * (x - r t)))
  have hlin_x : ∀ t x, HasDerivAt (fun y ↦ μ * (y - r t)) μ x := fun t x ↦ by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const (r t)).const_mul μ
  have hB_d1 : ∀ t x, HasDerivAt (fun y ↦ B y t) (-A * μ * Real.exp (μ * (x - r t))) x :=
    fun t x ↦
      (((hasDerivAt_const x (1 : ℝ)).sub (hlin_x t x).exp).const_mul A).congr_deriv (by ring)
  have hB_ge : ∀ t ∈ Set.Icc 0 t₀, ∀ x ∈ Set.Icc (r t - δ_T) (r t), 0 ≤ B x t - u x t := by
    refine moving_strip_min_principle (α := α) (c := 0) (a := fun t ↦ r t - δ_T) (b := r)
      (u := fun x t ↦ B x t - u x t)
      (ux := fun x t ↦ -A * μ * Real.exp (μ * (x - r t)) - deriv (fun y ↦ u y t) x)
      (uxx := fun x t ↦ -A * μ ^ 2 * Real.exp (μ * (x - r t)) - deriv (deriv (fun y ↦ u y t)) x)
      hα P.ht₀ le_rfl (P.hr_c.sub continuousOn_const) P.hr_c (fun _ _ ↦ by linarith) ?_ ?_ ?_ ?_ ?_
    · have hr_p : ContinuousOn (fun p : ℝ × ℝ ↦ r p.2)
          {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 t₀ ∧ p.1 ∈ Set.Icc (r p.2 - δ_T) (r p.2)} :=
        P.hr_c.comp continuousOn_snd fun _ hp ↦ hp.1
      exact (continuousOn_const.mul (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_fst.sub hr_p))))).sub
        (P.hu_c.mono fun p hp ↦ ⟨hp.1, by linarith [hr_m p.2 hp.1, hp.2.1], hp.2.2⟩)
    · intro x hx
      have hx0 : x ∈ Set.Icc 0 (r 0) := ⟨by linarith [hr_m 0 ⟨le_rfl, P.ht₀.le⟩, hx.1], hx.2⟩
      have hA_ge : Tbar ≤ A := (le_div_iff₀ hd_pos).mpr <| by
        have h1 : 1 - Real.exp (-μ * δ_T) ≤ 1 := by linarith [Real.exp_pos (-μ * δ_T)]
        have h2 : 0 ≤ qBar * L / k := by positivity
        dsimp [M_b]; nlinarith
      have hμ_ge : L * η * α⁻¹ ≤ μ := by
        dsimp [μ]; rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hΛ_η (inv_nonneg.mpr hα.le)
      have h1m_le : 1 - Real.exp (L * η * α⁻¹ * (x - r 0)) ≤ 1 - Real.exp (μ * (x - r 0)) :=
        sub_le_sub_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_right hμ_ge (sub_nonpos.mpr hx.2))) 1
      have h1m_nn : 0 ≤ 1 - Real.exp (L * η * α⁻¹ * (x - r 0)) := sub_nonneg.mpr <|
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr hx.2))
      have hmul := mul_le_mul hA_ge h1m_le h1m_nn (hTbar.le.trans hA_ge)
      dsimp [B]; linarith [hu_init x hx0]
    · intro t ht; refine Or.inl ?_
      have hBl : B (r t - δ_T) t = M_b := by
        dsimp [B, A]; rw [show μ * (r t - δ_T - r t) = -μ * δ_T by ring]
        exact div_mul_cancel₀ M_b hd_pos.ne'
      rw [hBl]; linarith [(hu_box t ⟨ht.1.le, ht.2⟩ (r t - δ_T)
        ⟨by linarith [hr_m t ⟨ht.1.le, ht.2⟩], by linarith⟩).2]
    · intro t ht; dsimp [B]; rw [P.hu_r t ht]; simp
    · intro t ht x hx
      have hxi : x ∈ Set.Ioo 0 (r t) := ⟨by linarith [hr_m t ⟨ht.1.le, ht.2.le⟩, hx.1], hx.2⟩
      have hB_d2 : HasDerivAt (fun y ↦ -A * μ * Real.exp (μ * (y - r t)))
          (-A * μ ^ 2 * Real.exp (μ * (x - r t))) x :=
        ((hlin_x t x).exp.const_mul (-A * μ)).congr_deriv (by ring)
      have hB_dt : HasDerivAt (fun τ ↦ B x τ) (A * μ * deriv r t * Real.exp (μ * (x - r t))) t := by
        have hlin_t : HasDerivAt (fun τ ↦ μ * (x - r τ)) (-μ * deriv r t) t :=
          (((hr_d t ht).1.hasDerivAt.const_sub x).const_mul μ).congr_deriv (by ring)
        exact (((hasDerivAt_const t (1 : ℝ)).sub hlin_t.exp).const_mul A).congr_deriv (by ring)
      refine ⟨(hB_d1 t x).sub (P.hu_dx t ht x hxi).hasDerivAt,
        hB_d2.sub (P.hu_dxx t ht x hxi).hasDerivAt, _,
        hB_dt.sub (P.hu_dt t ht x hxi).hasDerivAt, ?_⟩
      rw [P.hu_heat t ht x hxi]
      have hαμ : α * μ ^ 2 = μ * Λ := by dsimp [μ]; field_simp [hα.ne']
      have hA_nn : 0 ≤ A := div_nonneg (by dsimp [M_b]; positivity) hd_pos.le
      have hterm : 0 ≤ A * μ * (deriv r t + Λ) * Real.exp (μ * (x - r t)) :=
        mul_nonneg (mul_nonneg (mul_nonneg hA_nn hμ_pos.le)
          (by linarith [(abs_le.mp (hr_d t ht).2).1])) (Real.exp_pos _).le
      have halg : A * μ * deriv r t * Real.exp (μ * (x - r t)) -
          α * (-A * μ ^ 2 * Real.exp (μ * (x - r t))) =
          A * μ * (deriv r t + Λ) * Real.exp (μ * (x - r t)) := by
        have h1 : α * (-A * μ ^ 2 * Real.exp (μ * (x - r t))) =
            -(A * (α * μ ^ 2) * Real.exp (μ * (x - r t))) := by ring
        rw [h1, hαμ]; ring
      linarith
  have hAμ_le : A * μ ≤ (3 * γ / (4 * k)) * Λ := by
    have hsm := cannonPrimicerio_phase_small hα hk hL hTbar hη hsmall
    have hM_bnd : M_b / α ≤ γ / (2 * k) := by
      rw [div_le_div_iff₀ hα (by positivity : 0 < 2 * k)]
      have h1 : (k / α) * M_b = k * M_b / α := by ring
      rw [h1, div_lt_iff₀ hα] at hsm; linarith
    have hinv : (1 - Real.exp (-μ * δ_T))⁻¹ ≤ 3 / 2 := by
      rw [inv_le_comm₀ hd_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
    rw [show A * μ = (1 - Real.exp (-μ * δ_T))⁻¹ * (M_b / α) * Λ by dsimp [A, μ]; ring]
    calc (1 - Real.exp (-μ * δ_T))⁻¹ * (M_b / α) * Λ
        ≤ (3 / 2) * (γ / (2 * k)) * Λ := mul_le_mul_of_nonneg_right
          (mul_le_mul hinv hM_bnd (by dsimp [M_b]; positivity) (by norm_num)) hΛ_pos.le
      _ = (3 * γ / (4 * k)) * Λ := by ring
  intro t ht
  have ht_Icc : t ∈ Set.Icc 0 t₀ := ⟨ht.1.le, ht.2⟩
  have hdr := P.hu_diffOn t ht (r t) (right_mem_Icc.mpr (P.hr_p t ht_Icc).le)
  have hnn : 0 ≤ -derivWithin (fun y ↦ u y t) (Set.Icc 0 (r t)) (r t) := by
    have hmin : IsMinOn (fun y ↦ u y t) (Set.Icc 0 (r t)) (r t) := fun y hy ↦ by
      dsimp only; rw [P.hu_r t ht]; exact (hu_box t ht_Icc y hy).1
    linarith [derivWithin_Icc_right_nonpos_of_isMinOn (hδ_T.trans (hr_m t ht_Icc)) hmin
      hdr.hasDerivWithinAt]
  have hhi : -derivWithin (fun y ↦ u y t) (Set.Icc 0 (r t)) (r t) ≤ A * μ := by
    have hB_dr : HasDerivAt (fun y ↦ B y t) (-A * μ) (r t) := by
      simpa only [sub_self, mul_zero, Real.exp_zero, mul_one] using hB_d1 t (r t)
    have hdiff_hd : HasDerivWithinAt (fun y ↦ B y t - u y t)
        (-A * μ - derivWithin (fun y ↦ u y t) (Set.Icc 0 (r t)) (r t))
        (Set.Icc (r t - δ_T) (r t)) (r t) :=
      hB_dr.hasDerivWithinAt.sub (hdr.hasDerivWithinAt.mono fun y hy ↦
        ⟨by linarith [hr_m t ht_Icc, hy.1], hy.2⟩)
    have hmin : IsMinOn (fun y ↦ B y t - u y t) (Set.Icc (r t - δ_T) (r t)) (r t) := fun y hy ↦ by
      have h0 : B (r t) t - u (r t) t = 0 := by dsimp [B]; rw [P.hu_r t ht]; simp
      change B (r t) t - u (r t) t ≤ B y t - u y t; rw [h0]; exact hB_ge t ht_Icc y hy
    linarith [derivWithin_Icc_right_nonpos_of_isMinOn (by linarith : r t - δ_T < r t) hmin hdiff_hd]
  exact ⟨hnn, hhi.trans hAμ_le⟩

/-- Self-closing moving exponential barrier velocity bound for any `IsTwoPhaseHorizonSol` on
`[0, t₀]` (`0 < t₀ ≤ T`) with uniformly bounded interface velocity and interface margin
`δ_T > 0`. -/
theorem twoPhaseHorizonSol_apriori_velocity {T t₀ : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ TlBar TsBar ηl ηs qcBar qfBar δ_T : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (ht₀_le : t₀ ≤ T) (hsol : IsTwoPhaseHorizonSol t₀ M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s)
    (hTlBar : 0 < TlBar) (hTsBar : 0 < TsBar) (hηl : 0 < ηl) (hηs : 0 < ηs)
    (hqcBar : 0 < qcBar) (hqfBar : 0 < qfBar) (hδ_T : 0 < δ_T)
    (hTl₀_barrier : ∀ x ∈ Set.Icc 0 s₀,
      Tl₀ x - M.meltingTemp ∈ Set.Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)))))
    (hTs₀_barrier : ∀ x ∈ Set.Icc s₀ M.domainLength,
      Ts₀ x - M.meltingTemp ∈ Set.Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀)))) 0)
    (hqc_bounds : ∀ t ∈ Set.Icc 0 T, q_c t ∈ Set.Icc 0 qcBar)
    (hqf_bounds : ∀ t ∈ Set.Icc 0 T, q_f t ∈ Set.Icc 0 qfBar)
    (hsmall :
      let εl := max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹)
      let εs := max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹)
      max ((M.liquidConductivity * εl / M.liquidDiffusivity) *
            (1 + M.liquidDiffusivity / (M.domainLength ^ 2 * ηl)))
          ((M.solidConductivity * εs / M.solidDiffusivity) *
            (1 + M.solidDiffusivity / (M.domainLength ^ 2 * ηs))) <
        M.latentHeatVol / 4)
    (hmargin : ∀ t ∈ Set.Icc 0 t₀, δ_T < s t ∧ s t < M.domainLength - δ_T)
    (hvel_bdd : ∃ Λ_b : ℝ, ∀ t ∈ Set.Ioc 0 t₀,
      |(-M.liquidConductivity * derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)) (s t) +
        M.solidConductivity *
          derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) (s t)) /
        M.latentHeatVol| ≤ Λ_b) :
    let Λ_T := max (max (M.domainLength * ηl) (M.domainLength * ηs))
      (max (M.liquidDiffusivity / δ_T * Real.log 3)
        (M.solidDiffusivity / δ_T * Real.log 3))
    ∀ t ∈ Set.Ioc 0 t₀,
      (0 ≤ -derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)) (s t) ∧
        -derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)) (s t) ≤
          (3 * M.latentHeatVol / (4 * M.liquidConductivity)) * Λ_T) ∧
      (0 ≤ -derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) (s t) ∧
        -derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) (s t) ≤
          (3 * M.latentHeatVol / (4 * M.solidConductivity)) * Λ_T) ∧
      |(-M.liquidConductivity * derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)) (s t) +
        M.solidConductivity *
          derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) (s t)) /
        M.latentHeatVol| ≤ (3 / 4 : ℝ) * Λ_T := by
  dsimp only
  obtain ⟨hliq_box, hsol_box⟩ := horizon_box_barriers ht₀_le hsol hTlBar hTsBar hqcBar hqfBar
    hTl₀_barrier hTs₀_barrier hqc_bounds hqf_bounds
  let Λ_T := max (max (M.domainLength * ηl) (M.domainLength * ηs))
    (max (M.liquidDiffusivity / δ_T * Real.log 3) (M.solidDiffusivity / δ_T * Real.log 3))
  let vel : ℝ → ℝ := fun t ↦
    (-M.liquidConductivity * derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)) (s t) +
      M.solidConductivity *
        derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) (s t)) / M.latentHeatVol
  have hstep : ∀ Λ, Λ_T ≤ Λ → (∀ t ∈ Set.Ioc 0 t₀, |vel t| ≤ Λ) → ∀ t ∈ Set.Ioc 0 t₀,
      (0 ≤ -derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)) (s t) ∧
        -derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)) (s t) ≤
          (3 * M.latentHeatVol / (4 * M.liquidConductivity)) * Λ) ∧
      (0 ≤ -derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) (s t) ∧
        -derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) (s t) ≤
          (3 * M.latentHeatVol / (4 * M.solidConductivity)) * Λ) ∧ |vel t| ≤ (3 / 4 : ℝ) * Λ := by
    intro Λ hΛ hvel
    have hl := hsol.liquidPhase.exp_strip_grad_bound hTlBar hqcBar hηl hδ_T
      (fun t ht ↦ (hmargin t ht).1)
      (fun t ht ↦ ⟨(hsol.interface_hasDerivAt ht).differentiableAt,
        by rw [(hsol.interface_hasDerivAt ht).deriv]; exact hvel t ⟨ht.1, ht.2.le⟩⟩)
      hliq_box (fun x hx ↦ by rw [hsol.interface_init] at hx ⊢; rw [hsol.liquid_init x hx]
                              exact (hTl₀_barrier x hx).2)
      ((le_max_left _ _).trans_lt hsmall)
      (((le_max_left _ _).trans (le_max_left _ _)).trans hΛ)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hΛ)
    have hs := hsol.solidPhase.exp_strip_grad_bound hTsBar hqfBar hηs hδ_T
      (fun t ht ↦ by linarith [(hmargin t ht).2])
      (fun t ht ↦ by
        have hd : HasDerivAt (fun τ ↦ M.domainLength - s τ) (-deriv s t) t :=
          ((hasDerivAt_const t M.domainLength).sub
            (hsol.interface_hasDerivAt ht).differentiableAt.hasDerivAt).congr_deriv (zero_sub _)
        refine ⟨hd.differentiableAt, ?_⟩
        rw [hd.deriv, abs_neg, (hsol.interface_hasDerivAt ht).deriv]; exact hvel t ⟨ht.1, ht.2.le⟩)
      (fun t ht y hy ↦ hsol_box t ht (M.domainLength - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (fun y hy ↦ by
        rw [hsol.interface_init] at hy ⊢
        have hLy : M.domainLength - y ∈ Set.Icc s₀ M.domainLength :=
          ⟨by linarith [hy.2], by linarith [hy.1]⟩
        rw [hsol.solid_init _ hLy]
        have harg : -M.domainLength * ηs * M.solidDiffusivity⁻¹ * (M.domainLength - y - s₀) =
            M.domainLength * ηs * M.solidDiffusivity⁻¹ * (y - (M.domainLength - s₀)) := by ring
        have hb := (hTs₀_barrier _ hLy).1; rw [harg] at hb; linarith)
      ((le_max_right _ _).trans_lt hsmall)
      (((le_max_right _ _).trans (le_max_left _ _)).trans hΛ)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hΛ)
    intro t ht
    have hsp := (hsol.interface_mem_Ioo t ⟨ht.1.le, ht.2⟩).1
    have hsl := (hsol.interface_mem_Ioo t ⟨ht.1.le, ht.2⟩).2
    have hlt := hl t ht
    rw [((hsol.liquid_diffOn_space t ht (s t) (right_mem_Icc.mpr hsp.le)).hasDerivWithinAt.sub_const
      M.meltingTemp).derivWithin (uniqueDiffOn_Icc hsp (s t) (right_mem_Icc.mpr hsp.le))] at hlt
    have hst := hs t ht
    rw [(hsol.solidPhase_derivWithin ht (right_mem_Icc.mpr (sub_pos.mpr hsl).le)).derivWithin
      (uniqueDiffOn_Icc (sub_pos.mpr hsl) (M.domainLength - s t)
        (right_mem_Icc.mpr (sub_pos.mpr hsl).le)), sub_sub_cancel] at hst
    refine ⟨hlt, hst, ?_⟩
    have hkl := M.liquidConductivity_pos; have hks := M.solidConductivity_pos
    have hγ := M.latentHeatVol_pos
    let A := M.liquidConductivity / M.latentHeatVol *
      (-derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)) (s t))
    let B := M.solidConductivity / M.latentHeatVol *
      (-derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) (s t))
    have hA0 : 0 ≤ A := mul_nonneg (div_pos hkl hγ).le hlt.1
    have hB0 : 0 ≤ B := mul_nonneg (div_pos hks hγ).le hst.1
    have hA1 : A ≤ (3 / 4 : ℝ) * Λ := (mul_le_mul_of_nonneg_left hlt.2 (div_pos hkl hγ).le).trans_eq
      (by field_simp [hkl.ne', hγ.ne'])
    have hB1 : B ≤ (3 / 4 : ℝ) * Λ := (mul_le_mul_of_nonneg_left hst.2 (div_pos hks hγ).le).trans_eq
      (by field_simp [hks.ne', hγ.ne'])
    rw [show vel t = A - B by dsimp [vel, A, B]; ring, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hΛT_pos : 0 < Λ_T :=
    (mul_pos M.domainLength_pos hηl).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨Λ_b, hΛ_b⟩ := hvel_bdd
  let Λ₀ := max Λ_T Λ_b
  have hiter : ∀ n : ℕ, ∀ t ∈ Set.Ioc 0 t₀, |vel t| ≤ max Λ_T ((3 / 4 : ℝ) ^ n * Λ₀) := by
    intro n; induction n with
    | zero =>
      intro t ht; rw [pow_zero, one_mul, max_eq_right (le_max_left Λ_T Λ_b)]
      exact (hΛ_b t ht).trans (le_max_right Λ_T Λ_b)
    | succ n ih =>
      intro t ht
      refine (hstep _ (le_max_left _ _) ih t ht).2.2.trans ?_
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4), pow_succ', mul_assoc]
      exact max_le_max (by linarith) le_rfl
  have htend : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n * Λ₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const Λ₀
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hΛT_pos)).exists
  exact hstep Λ_T le_rfl (fun t ht ↦ by have h := hiter N t ht; rwa [max_eq_left hN.le] at h)

end BoxBarriersAndVelocity

end PaperLib.StefanProblem
