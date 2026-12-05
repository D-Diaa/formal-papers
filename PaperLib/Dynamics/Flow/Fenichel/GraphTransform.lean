module

public import PaperLib.Dynamics.Flow.Fenichel.CutoffFlow
public import PaperLib.Dynamics.Flow.Fenichel.FiberContraction

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Fenichel Graph Transform: Definitions and Basic Estimates

Given `D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F'`, this module defines the Fenichel
center-stable graph-transform operator `graphOp D` and its component maps (`projCS`, `coordU`,
`linUnstableInv`, `liftFlow`, `basePush`, `unstableRem`), establishes Fréchet-derivative bounds
for `projCS`, `coordU`, and `linUnstableInv`, proves tube-invariance and $C^0$ estimates for
`liftFlow`, `basePush`, and `unstableRem`, and establishes their $C^r$ regularity on `gtDomain D`.

## Main declarations

* `PaperLib.Dynamics.norm_fderiv_exp_le`: explicit Fréchet-derivative bound
  `‖fderiv ℝ NormedSpace.exp A‖ ≤ Real.exp (2 * ‖A‖)` in `E →L[ℝ] E`.
* `PaperLib.Dynamics.projCS`, `PaperLib.Dynamics.coordU`, `PaperLib.Dynamics.linUnstableInv`,
  `PaperLib.Dynamics.liftFlow`, `PaperLib.Dynamics.basePush`, `PaperLib.Dynamics.unstableRem`,
  `PaperLib.Dynamics.graphOp`: components and definition of the graph transform.
* `PaperLib.Dynamics.GraphTransformParams`, `PaperLib.Dynamics.GraphTransformParams.derived`:
  packaged non-circular contraction hypotheses and their arithmetic consequences.
* `PaperLib.Dynamics.fderiv_projCS_sub_le`, `PaperLib.Dynamics.fderiv_coordU_sub_le`,
  `PaperLib.Dynamics.fderiv_exp_comp_Pu_mul_two_rho_le`: Fréchet-derivative bounds on the tubular
  neighborhood.
* `PaperLib.Dynamics.liftFlow_mem_tube_and_unstableRem_le`: tube-invariance and $C^0$ bounds for
  the lifted flow, base pushforward, and unstable remainder.
* `PaperLib.Dynamics.gtDomain`, `PaperLib.Dynamics.liftFlow_contDiffOn`,
  `PaperLib.Dynamics.basePush_contDiffOn`, `PaperLib.Dynamics.unstableRem_contDiffOn`: open domain
  and $C^r$ regularity of the component maps.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98, §IV–V, Theorem 9.1.
* C. Kuehn, *Multiple Time Scale Dynamics*, Applied Mathematical Sciences **191**,
  Springer, 2015, Chapter 3, Theorem 3.1.4.
-/

public section

namespace PaperLib.Dynamics

open Set Filter Topology Metric ContinuousLinearMap

/-! ### Operator-Exponential Derivative Bound -/

section ExpDerivBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Operator-norm bound `‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖` in `E →L[ℝ] E`. -/
theorem norm_exp_clm_le (A : E →L[ℝ] E) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  exact TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le A

/-- Explicit Fréchet-derivative norm bound for `NormedSpace.exp` on `E →L[ℝ] E`:
`‖fderiv ℝ NormedSpace.exp A‖ ≤ Real.exp (2 * ‖A‖)`. -/
theorem norm_fderiv_exp_le [CompleteSpace E] (A : E →L[ℝ] E) :
    ‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) A‖ ≤ Real.exp (2 * ‖A‖) := by
  have hexp_cd : ContDiff ℝ 1 (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
    AnalyticOnNhd.contDiff (𝕜 := ℝ) (f := (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)))
      fun x _ ↦ NormedSpace.exp_analytic x
  refine opNorm_le_bound _ (Real.exp_nonneg _) fun H ↦ ?_
  have hline : HasDerivAt (fun s : ℝ ↦ A + s • H) H 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add A
  have hcomp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (A + s • H))
      (fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) A H) 0 := by
    have hd : HasFDerivAt (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E))
        (fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) A) (A + (0 : ℝ) • H) := by
      simpa using (hexp_cd.differentiable one_ne_zero A).hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) hline
  have htend : Tendsto (fun s : ℝ ↦ ‖s⁻¹ • (NormedSpace.exp (A + s • H) - NormedSpace.exp A)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) A H‖) := by
    have hslope := hcomp.tendsto_slope_zero_right
    simpa [slope_def_module, zero_smul, add_zero] using hslope.norm
  have hrhs_tend : Tendsto (fun s : ℝ ↦ ‖H‖ * Real.exp ‖A‖ * Real.exp (‖A‖ + s * ‖H‖))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (2 * ‖A‖) * ‖H‖)) := by
    have h0 : Tendsto (fun s : ℝ ↦ ‖H‖ * Real.exp ‖A‖ * Real.exp (‖A‖ + s * ‖H‖))
        (𝓝 (0 : ℝ)) (𝓝 (‖H‖ * Real.exp ‖A‖ * Real.exp (‖A‖ + 0 * ‖H‖))) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.add (continuous_id.mul continuous_const)))).continuousAt.tendsto
    have heq : ‖H‖ * Real.exp ‖A‖ * Real.exp (‖A‖ + 0 * ‖H‖) = Real.exp (2 * ‖A‖) * ‖H‖ := by
      rw [zero_mul, add_zero, mul_assoc, ← Real.exp_add, two_mul, mul_comm]
    rw [heq] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto htend hrhs_tend ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := hs
  let B : E →L[ℝ] E := A + s • H
  have hB_norm : ‖B‖ ≤ ‖A‖ + s * ‖H‖ := by
    calc ‖A + s • H‖ ≤ ‖A‖ + ‖s • H‖ := norm_add_le _ _
      _ = ‖A‖ + s * ‖H‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
  have hBA_diff : ‖B - A‖ ≤ s * ‖H‖ := by
    have hsub : B - A = s • H := by simp [B]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
  have hode := norm_sub_le_of_linear_ode_perturbation_nonneg
    (K_loc := ‖A‖ + s * ‖H‖) (C₀ := Real.exp ‖A‖) (δ₁ := s * ‖H‖) (t := 1)
    (by positivity) (Real.exp_nonneg _) (by positivity) zero_le_one
    (Z := fun t ↦ NormedSpace.exp (t • B)) (Z₀ := fun t ↦ NormedSpace.exp (t • A))
    (A := fun _ ↦ B) (A₀ := fun _ ↦ A)
    (by simp)
    (fun t _ ↦ by
      have hd := hasDerivAt_exp_smul_const' (𝔸 := E →L[ℝ] E) B t
      simpa [ContinuousLinearMap.mul_def] using hd)
    (fun t _ ↦ by
      have hd := hasDerivAt_exp_smul_const' (𝔸 := E →L[ℝ] E) A t
      simpa [ContinuousLinearMap.mul_def] using hd)
    continuousOn_const continuousOn_const
    (fun _ _ ↦ hB_norm)
    (fun t ht ↦ (norm_exp_clm_le (t • A)).trans (Real.exp_le_exp.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2)))
    (fun _ _ ↦ hBA_diff)
    1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, mul_one] at hode
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
  calc s⁻¹ * ‖NormedSpace.exp B - NormedSpace.exp A‖
      ≤ s⁻¹ * (s * ‖H‖ * Real.exp ‖A‖ * Real.exp (‖A‖ + s * ‖H‖)) :=
        mul_le_mul_of_nonneg_left hode (by positivity)
    _ = ‖H‖ * Real.exp ‖A‖ * Real.exp (‖A‖ + s * ‖H‖) := by
        have hne : s ≠ 0 := hs_pos.ne'
        field_simp

end ExpDerivBound

/-! ### Graph-Transform Definitions and Component Bounds -/

section GraphTransformDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Center-stable projection onto the fiber `Pc + Ps`: `y ↦ π y + Ps (π y) (y - π y)`. -/
def projCS {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    (T : TubularRetraction S r) (y : E) : E :=
  T.π y + S.Ps (T.π y) (y - T.π y)

omit [CompleteSpace E] in
theorem projCS_eq {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    (T : TubularRetraction S r) (y : E) :
    projCS T y = T.π y + S.Ps (T.π y) (y - T.π y) := by rfl

/-- Unstable fiber coordinate `y ↦ Pu (π y) (y - π y)`. -/
def coordU {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    (T : TubularRetraction S r) (y : E) : E :=
  S.Pu (T.π y) (y - T.π y)

omit [CompleteSpace E] in
theorem coordU_eq {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    (T : TubularRetraction S r) (y : E) :
    coordU T y = S.Pu (T.π y) (y - T.π y) := by rfl

/-- Backward linear unstable contraction `y ↦ exp (-T_step • A₀ (π y)) ∘L Pu (π y)`. -/
noncomputable def linUnstableInv {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    (T : TubularRetraction S r) (T_step : ℝ) (y : E) : E →L[ℝ] E :=
  NormedSpace.exp ((-T_step) • S.A₀ (T.π y)) ∘L S.Pu (T.π y)

omit [CompleteSpace E] in
theorem linUnstableInv_eq {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    (T : TubularRetraction S r) (T_step : ℝ) (y : E) :
    linUnstableInv T T_step y = NormedSpace.exp ((-T_step) • S.A₀ (T.π y)) ∘L S.Pu (T.π y) := by
  rfl

/-- Lifted time-`T_step` flow map `(y, w) ↦ Φ_{T_step} (projCS T y + Pu (π y) w)`. -/
noncomputable def liftFlow {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') (p : E × E) : E :=
  D.flow T_step (projCS T p.1 + S.Pu (T.π p.1) p.2)

theorem liftFlow_eq {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') (p : E × E) :
    liftFlow D p = D.flow T_step (projCS T p.1 + S.Pu (T.π p.1) p.2) := by rfl

/-- Center-stable base pushforward `(y, w) ↦ projCS T (liftFlow D (y, w))`. -/
noncomputable def basePush {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') (p : E × E) : E :=
  projCS T (liftFlow D p)

theorem basePush_eq {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') (p : E × E) :
    basePush D p = projCS T (liftFlow D p) := by rfl

/-- Nonlinear unstable remainder
`(y, w) ↦ coordU T (liftFlow D (y, w)) - exp (T_step • A₀ (π y)) (Pu (π y) w)`. -/
noncomputable def unstableRem {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') (p : E × E) : E :=
  coordU T (liftFlow D p) - NormedSpace.exp (T_step • S.A₀ (T.π p.1)) (S.Pu (T.π p.1) p.2)

theorem unstableRem_eq {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') (p : E × E) :
    unstableRem D p =
      coordU T (liftFlow D p) - NormedSpace.exp (T_step • S.A₀ (T.π p.1)) (S.Pu (T.π p.1) p.2) := by
  rfl

/-- Fenichel center-stable graph-transform operator
`(graphOp D u) y = linUnstableInv T T_step y (u (basePush D (y, u y)) - unstableRem D (y, u y))`. -/
noncomputable def graphOp {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') (u : E → E) (y : E) : E :=
  linUnstableInv T T_step y (u (basePush D (y, u y)) - unstableRem D (y, u y))

theorem graphOp_eq {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') (u : E → E) (y : E) :
    graphOp D u y =
      linUnstableInv T T_step y (u (basePush D (y, u y)) - unstableRem D (y, u y)) := by
  rfl

/-- Non-circular contraction parameters for the Fenichel center-stable graph transform. -/
structure GraphTransformParams {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') (ε_cs : ℝ) : Prop where
  hε_cs : 0 < ε_cs
  hlam : S.Kh * Real.exp (-S.α * T_step) * (16 * (M + 2) ^ 2 * (S.Kh + 2)) ^ r ≤ 1 / 64
  hδ : 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1) * δ_flow ≤
    min (min (1 / 8) ε_cs / 32)
      (1 / (64 * M * Real.exp (T_step * M) * (16 * (M + 2) ^ 2 * (S.Kh + 2)) ^ r))

/-! #### Algebraic identities on the tubular neighborhood -/

omit [CompleteSpace E] in
theorem projCS_contDiffOn {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) :
    ContDiffOn ℝ r (projCS T) T.V := by
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hPs : ContDiffOn ℝ r (fun y ↦ S.Ps (T.π y)) T.V :=
    (S.contDiff_Ps.of_le hr_top).comp T.contDiff_π fun y hy ↦ T.V_subset_W (T.mapsTo_M₀ y hy).2
  exact T.contDiff_π.add (hPs.clm_apply (contDiffOn_id.sub T.contDiff_π))

omit [CompleteSpace E] in
theorem coordU_contDiffOn {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) :
    ContDiffOn ℝ r (coordU T) T.V := by
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hPu : ContDiffOn ℝ r (fun y ↦ S.Pu (T.π y)) T.V :=
    (S.contDiff_Pu.of_le hr_top).comp T.contDiff_π fun y hy ↦ T.V_subset_W (T.mapsTo_M₀ y hy).2
  exact hPu.clm_apply (contDiffOn_id.sub T.contDiff_π)

theorem linUnstableInv_contDiffOn {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r) (T_step : ℝ) :
    ContDiffOn ℝ r (linUnstableInv T T_step) T.V := by
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hA : ContDiffOn ℝ r (fun y ↦ (-T_step) • S.A₀ (T.π y)) T.V :=
    ((S.contDiff_A₀.of_le hr_top).comp T.contDiff_π
      fun y hy ↦ T.V_subset_W (T.mapsTo_M₀ y hy).2).const_smul (-T_step)
  have hexp : ContDiff ℝ r (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
    AnalyticOnNhd.contDiff (𝕜 := ℝ) (f := (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)))
      fun x _ ↦ NormedSpace.exp_analytic x
  have hPu : ContDiffOn ℝ r (fun y ↦ S.Pu (T.π y)) T.V :=
    (S.contDiff_Pu.of_le hr_top).comp T.contDiff_π fun y hy ↦ T.V_subset_W (T.mapsTo_M₀ y hy).2
  exact (hexp.comp_contDiffOn hA).clm_comp hPu

theorem liftPt_retract {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    {y w : E} (hy : y ∈ tubeClosed T U_M ρ) (hw : ‖S.Pu (T.π y) w‖ ≤ ρ) :
    let z := projCS T y + S.Pu (T.π y) w
    z ∈ T.V ∧ T.π z = T.π y ∧
    S.Ps (T.π z) (z - T.π z) = S.Ps (T.π y) (y - T.π y) ∧
    S.Pu (T.π z) (z - T.π z) = S.Pu (T.π y) w ∧
    z ∈ tubeClosed T U_M ρ := by
  intro z
  have hxK : T.π y ∈ K₀ := D.hM₀_clUM ⟨(T.mapsTo_M₀ y hy.1).1, hy.2.1⟩
  have hxW : T.π y ∈ S.W := T.V_subset_W (T.mapsTo_M₀ y hy.1).2
  let v : E := S.Ps (T.π y) (y - T.π y) + S.Pu (T.π y) w
  have hz_eq : z = T.π y + v := by simp [z, v, projCS, add_assoc]
  have hv_ker : S.Pc (T.π y) v = 0 := by
    have h1 : S.Pc (T.π y) (S.Ps (T.π y) (y - T.π y)) = 0 := by
      have hm := congrFun (congrArg DFunLike.coe (S.mul_Pc_Ps (T.π y) hxW)) (y - T.π y)
      simpa using hm
    have h2 : S.Pc (T.π y) (S.Pu (T.π y) w) = 0 := by
      have hm := congrFun (congrArg DFunLike.coe (S.mul_Pc_Pu (T.π y) hxW)) w
      simpa using hm
    change S.Pc (T.π y) (S.Ps (T.π y) (y - T.π y) + S.Pu (T.π y) w) = 0
    rw [map_add, h1, h2, add_zero]
  have hv_lt : ‖v‖ < T.δ := by
    calc ‖v‖ ≤ ‖S.Ps (T.π y) (y - T.π y)‖ + ‖S.Pu (T.π y) w‖ := norm_add_le _ _
      _ ≤ ρ + ρ := add_le_add hy.2.2.1 hw
      _ = 2 * ρ := by ring
      _ < T.δ := D.h2ρ_lt_δ
  have hret := T.retract_fiber (T.π y) ⟨D.hK₀_sub hxK, T.K₀_subset_U₀ hxK⟩ v hv_ker hv_lt
  rw [← hz_eq] at hret
  have hsub : z - T.π z = v := by rw [hret.2, hz_eq, add_sub_cancel_left]
  have hPs_v : S.Ps (T.π z) (z - T.π z) = S.Ps (T.π y) (y - T.π y) := by
    rw [hsub, hret.2]
    have h1 : S.Ps (T.π y) (S.Ps (T.π y) (y - T.π y)) = S.Ps (T.π y) (y - T.π y) := by
      have hm := congrFun (congrArg DFunLike.coe (S.idem_Ps (T.π y) hxW)) (y - T.π y)
      simpa using hm
    have h2 : S.Ps (T.π y) (S.Pu (T.π y) w) = 0 := by
      have hm := congrFun (congrArg DFunLike.coe (S.mul_Ps_Pu (T.π y) hxW)) w
      simpa using hm
    change S.Ps (T.π y) (S.Ps (T.π y) (y - T.π y) + S.Pu (T.π y) w) = S.Ps (T.π y) (y - T.π y)
    rw [map_add, h1, h2, add_zero]
  have hPu_v : S.Pu (T.π z) (z - T.π z) = S.Pu (T.π y) w := by
    rw [hsub, hret.2]
    have h1 : S.Pu (T.π y) (S.Ps (T.π y) (y - T.π y)) = 0 := by
      have hm := congrFun (congrArg DFunLike.coe (S.mul_Pu_Ps (T.π y) hxW)) (y - T.π y)
      simpa using hm
    have h2 : S.Pu (T.π y) (S.Pu (T.π y) w) = S.Pu (T.π y) w := by
      have hm := congrFun (congrArg DFunLike.coe (S.idem_Pu (T.π y) hxW)) w
      simpa using hm
    change S.Pu (T.π y) (S.Ps (T.π y) (y - T.π y) + S.Pu (T.π y) w) = S.Pu (T.π y) w
    rw [map_add, h1, h2, zero_add]
  refine ⟨hret.1, hret.2, hPs_v, hPu_v, ?_⟩
  refine ⟨hret.1, ?_, ?_, ?_⟩
  · rw [hret.2]; exact hy.2.1
  · rw [hPs_v]; exact hy.2.2.1
  · rw [hPu_v]; exact hw

theorem liftPt_mem_tubeOpen {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    {y w : E} (hy : y ∈ tubeOpen T U_M ρ) (hw : ‖S.Pu (T.π y) w‖ < ρ) :
    projCS T y + S.Pu (T.π y) w ∈ tubeOpen T U_M ρ := by
  have hret := liftPt_retract D (tubeOpen_subset_tubeClosed T U_M ρ hy) hw.le
  refine ⟨hret.1, ?_, ?_, ?_⟩
  · rw [hret.2.1]; exact hy.2.1
  · rw [hret.2.2.1]; exact hy.2.2.1
  · rw [hret.2.2.2.1]; exact hw

theorem projCS_idem_on_tubeClosed {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    {y : E} (hy : y ∈ tubeClosed T U_M ρ) :
    projCS T y ∈ tubeClosed T U_M ρ ∧ T.π (projCS T y) = T.π y ∧
      projCS T (projCS T y) = projCS T y := by
  have hret := liftPt_retract D hy (w := 0) (by simp [D.hρ.le])
  simp only [map_zero, add_zero] at hret
  refine ⟨hret.2.2.2.2, hret.2.1, ?_⟩
  conv_lhs => rw [projCS_eq]
  rw [hret.2.2.1, hret.2.1, projCS_eq]

theorem linUnstableInv_norm_le {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    {y : E} (hy : y ∈ tubeClosed T U_M ρ) :
    ‖linUnstableInv T T_step y‖ ≤ S.Kh * Real.exp (-S.α * T_step) := by
  have hxW : T.π y ∈ S.W := T.V_subset_W (T.mapsTo_M₀ y hy.1).2
  refine opNorm_le_bound _ (by have := S.Kh_pos; positivity) fun v ↦ ?_
  have hdec := S.decay_u (T.π y) hxW (-T_step) (by linarith [D.hT_step]) v
  simpa [linUnstableInv_eq, mul_neg, neg_mul] using hdec

omit [CompleteSpace E] in
@[simp]
theorem Pu_comp_linUnstableInv {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) (T_step : ℝ) {y : E} (hy : y ∈ T.V) (v : E) :
    S.Pu (T.π y) (linUnstableInv T T_step y v) = linUnstableInv T T_step y v := by
  have hxW : T.π y ∈ S.W := T.V_subset_W (T.mapsTo_M₀ y hy).2
  have hcomm : Commute (S.Pu (T.π y)) (NormedSpace.exp ((-T_step) • S.A₀ (T.π y))) :=
    ((S.comm_A₀_Pu (T.π y) hxW).symm.smul_right (-T_step)).exp_right
  rw [linUnstableInv_eq, comp_apply]
  have h1 : S.Pu (T.π y) (NormedSpace.exp ((-T_step) • S.A₀ (T.π y)) (S.Pu (T.π y) v)) =
      (S.Pu (T.π y) * NormedSpace.exp ((-T_step) • S.A₀ (T.π y)) * S.Pu (T.π y)) v := rfl
  rw [h1, hcomm.eq, mul_assoc, S.idem_Pu (T.π y) hxW]
  rfl

theorem linUnstableInv_exp_apply {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) (T_step : ℝ) {y : E} (hy : y ∈ T.V) (v : E) :
    linUnstableInv T T_step y (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) v)) =
      S.Pu (T.π y) v := by
  have hxW : T.π y ∈ S.W := T.V_subset_W (T.mapsTo_M₀ y hy).2
  have hcomm : Commute (S.Pu (T.π y)) (NormedSpace.exp (T_step • S.A₀ (T.π y))) :=
    ((S.comm_A₀_Pu (T.π y) hxW).symm.smul_right T_step).exp_right
  have hadd : NormedSpace.exp ((-T_step) • S.A₀ (T.π y)) *
      NormedSpace.exp (T_step • S.A₀ (T.π y)) = 1 := by
    let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
    have hc : Commute ((-T_step) • S.A₀ (T.π y)) (T_step • S.A₀ (T.π y)) :=
      (Commute.refl (S.A₀ (T.π y))).smul_left (-T_step) |>.smul_right T_step
    rw [← NormedSpace.exp_add_of_commute hc, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  rw [linUnstableInv_eq, comp_apply]
  have h1 : NormedSpace.exp ((-T_step) • S.A₀ (T.π y))
      (S.Pu (T.π y) (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) v))) =
      (NormedSpace.exp ((-T_step) • S.A₀ (T.π y)) * S.Pu (T.π y) *
        NormedSpace.exp (T_step • S.A₀ (T.π y)) * S.Pu (T.π y)) v := rfl
  rw [h1, mul_assoc (NormedSpace.exp _), hcomm.eq, ← mul_assoc (NormedSpace.exp _), hadd, one_mul,
    S.idem_Pu (T.π y) hxW]

/-! #### Fréchet-derivative bounds on `projCS`, `coordU`, `linUnstableInv` -/

theorem fderiv_projCS_sub_le {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    {y : E} (hy : y ∈ tubeClosed T U_M ρ) :
    ‖fderiv ℝ (projCS T) y - (S.Pc (T.π y) + S.Ps (T.π y))‖ ≤ (M + 2) * δ_flow := by
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast D.hr
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hxK : T.π y ∈ K₀ := D.hM₀_clUM ⟨(T.mapsTo_M₀ y hy.1).1, hy.2.1⟩
  have hxW : T.π y ∈ S.W := T.V_subset_W (T.mapsTo_M₀ y hy.1).2
  have hπ_d : DifferentiableAt ℝ T.π y :=
    ((T.contDiff_π.of_le hr1).contDiffAt (T.isOpen_V.mem_nhds hy.1)).differentiableAt one_ne_zero
  have hPs_cd : ContDiffOn ℝ 1 (fun z ↦ S.Ps (T.π z)) T.V :=
    ((S.contDiff_Ps.of_le hr_top).comp T.contDiff_π
      fun z hz ↦ T.V_subset_W (T.mapsTo_M₀ z hz).2).of_le hr1
  have hPs_d : DifferentiableAt ℝ (fun z ↦ S.Ps (T.π z)) y :=
    (hPs_cd.contDiffAt (T.isOpen_V.mem_nhds hy.1)).differentiableAt one_ne_zero
  have hprod_d := hPs_d.hasFDerivAt.clm_apply ((hasFDerivAt_id y).sub hπ_d.hasFDerivAt)
  have hfd : fderiv ℝ (projCS T) y =
      fderiv ℝ T.π y + S.Ps (T.π y) ∘L (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y) +
        (fderiv ℝ (fun z ↦ S.Ps (T.π z)) y).flip (y - T.π y) := by
    have hfun : projCS T = fun z ↦ T.π z + S.Ps (T.π z) (z - T.π z) := funext (projCS_eq T)
    rw [hfun]
    have h := (hπ_d.hasFDerivAt.add hprod_d).fderiv
    exact h.trans (by ext v; simp; abel)
  have hPs_Pc : S.Ps (T.π y) ∘L (ContinuousLinearMap.id ℝ E - S.Pc (T.π y)) = S.Ps (T.π y) := by
    ext v
    have h0 : S.Ps (T.π y) (S.Pc (T.π y) v) = 0 := by
      have hm := congrFun (congrArg DFunLike.coe (S.mul_Ps_Pc (T.π y) hxW)) v
      simpa using hm
    simp [h0]
  have hdecomp : fderiv ℝ (projCS T) y - (S.Pc (T.π y) + S.Ps (T.π y)) =
      (fderiv ℝ T.π y - S.Pc (T.π y)) - S.Ps (T.π y) ∘L (fderiv ℝ T.π y - S.Pc (T.π y)) +
        (fderiv ℝ (fun z ↦ S.Ps (T.π z)) y).flip (y - T.π y) := by
    rw [hfd]
    nth_rw 2 [← hPs_Pc]
    ext v
    simp only [sub_apply, add_apply, comp_apply, id_apply, map_sub]
    abel
  rw [hdecomp]
  have h1 : ‖fderiv ℝ T.π y - S.Pc (T.π y)‖ ≤ δ_flow := D.hπ_fderiv_bd y hy
  have h2 : ‖S.Ps (T.π y) ∘L (fderiv ℝ T.π y - S.Pc (T.π y))‖ ≤ M * δ_flow :=
    (opNorm_comp_le _ _).trans
      (mul_le_mul (D.hK₀_bounds _ hxK).2.1 h1 (norm_nonneg _) (by linarith [D.hM]))
  have h3 : ‖(fderiv ℝ (fun z ↦ S.Ps (T.π z)) y).flip (y - T.π y)‖ ≤ δ_flow := by
    have hfl : ‖(fderiv ℝ (fun z ↦ S.Ps (T.π z)) y).flip (y - T.π y)‖ ≤
        ‖fderiv ℝ (fun z ↦ S.Ps (T.π z)) y‖ * ‖y - T.π y‖ := by
      simpa [opNorm_flip] using ((fderiv ℝ (fun z ↦ S.Ps (T.π z)) y).flip).le_opNorm (y - T.π y)
    have hfib : ‖y - T.π y‖ ≤ 2 * ρ := norm_sub_pi_le_of_mem_tubeClosed T hy
    have hP := D.hP_deriv_bd y hy
    have hPs_le : ‖fderiv ℝ (fun z ↦ S.Ps (T.π z)) y‖ * (2 * ρ) ≤ δ_flow := by
      have hnn1 : 0 ≤ ‖fderiv ℝ (fun z ↦ S.Pc (T.π z)) y‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖fderiv ℝ (fun z ↦ S.Pu (T.π z)) y‖ := norm_nonneg _
      nlinarith only [hP, hnn1, hnn2, D.hρ]
    exact hfl.trans ((mul_le_mul_of_nonneg_left hfib (norm_nonneg _)).trans hPs_le)
  have htri1 := norm_add_le
    ((fderiv ℝ T.π y - S.Pc (T.π y)) - S.Ps (T.π y) ∘L (fderiv ℝ T.π y - S.Pc (T.π y)))
    ((fderiv ℝ (fun z ↦ S.Ps (T.π z)) y).flip (y - T.π y))
  have htri2 := norm_sub_le (fderiv ℝ T.π y - S.Pc (T.π y))
    (S.Ps (T.π y) ∘L (fderiv ℝ T.π y - S.Pc (T.π y)))
  linarith only [htri1, htri2, h1, h2, h3]

theorem fderiv_coordU_sub_le {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    {y : E} (hy : y ∈ tubeClosed T U_M ρ) :
    ‖fderiv ℝ (coordU T) y - S.Pu (T.π y)‖ ≤ (M + 1) * δ_flow := by
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast D.hr
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hxK : T.π y ∈ K₀ := D.hM₀_clUM ⟨(T.mapsTo_M₀ y hy.1).1, hy.2.1⟩
  have hxW : T.π y ∈ S.W := T.V_subset_W (T.mapsTo_M₀ y hy.1).2
  have hπ_d : DifferentiableAt ℝ T.π y :=
    ((T.contDiff_π.of_le hr1).contDiffAt (T.isOpen_V.mem_nhds hy.1)).differentiableAt one_ne_zero
  have hPu_cd : ContDiffOn ℝ 1 (fun z ↦ S.Pu (T.π z)) T.V :=
    ((S.contDiff_Pu.of_le hr_top).comp T.contDiff_π
      fun z hz ↦ T.V_subset_W (T.mapsTo_M₀ z hz).2).of_le hr1
  have hPu_d : DifferentiableAt ℝ (fun z ↦ S.Pu (T.π z)) y :=
    (hPu_cd.contDiffAt (T.isOpen_V.mem_nhds hy.1)).differentiableAt one_ne_zero
  have hfd : fderiv ℝ (coordU T) y =
      S.Pu (T.π y) ∘L (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y) +
        (fderiv ℝ (fun z ↦ S.Pu (T.π z)) y).flip (y - T.π y) := by
    have hfun : coordU T = fun z ↦ S.Pu (T.π z) (z - T.π z) := funext (coordU_eq T)
    rw [hfun]
    have h := (hPu_d.hasFDerivAt.clm_apply ((hasFDerivAt_id y).sub hπ_d.hasFDerivAt)).fderiv
    exact h.trans (by ext v; simp)
  have hPu_Pc : S.Pu (T.π y) ∘L (ContinuousLinearMap.id ℝ E - S.Pc (T.π y)) = S.Pu (T.π y) := by
    ext v
    have h0 : S.Pu (T.π y) (S.Pc (T.π y) v) = 0 := by
      have hm := congrFun (congrArg DFunLike.coe (S.mul_Pu_Pc (T.π y) hxW)) v
      simpa using hm
    simp [h0]
  have hdecomp : fderiv ℝ (coordU T) y - S.Pu (T.π y) =
      -(S.Pu (T.π y) ∘L (fderiv ℝ T.π y - S.Pc (T.π y))) +
        (fderiv ℝ (fun z ↦ S.Pu (T.π z)) y).flip (y - T.π y) := by
    rw [hfd]
    nth_rw 2 [← hPu_Pc]
    ext v
    simp only [sub_apply, add_apply, neg_apply, comp_apply, id_apply, map_sub]
    abel
  rw [hdecomp]
  have h1 : ‖-(S.Pu (T.π y) ∘L (fderiv ℝ T.π y - S.Pc (T.π y)))‖ ≤ M * δ_flow := by
    rw [norm_neg]
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul (D.hK₀_bounds _ hxK).2.2.1 (D.hπ_fderiv_bd y hy)
        (norm_nonneg _) (by linarith [D.hM]))
  have h2 : ‖(fderiv ℝ (fun z ↦ S.Pu (T.π z)) y).flip (y - T.π y)‖ ≤ δ_flow := by
    have hfl : ‖(fderiv ℝ (fun z ↦ S.Pu (T.π z)) y).flip (y - T.π y)‖ ≤
        ‖fderiv ℝ (fun z ↦ S.Pu (T.π z)) y‖ * ‖y - T.π y‖ := by
      simpa [opNorm_flip] using ((fderiv ℝ (fun z ↦ S.Pu (T.π z)) y).flip).le_opNorm (y - T.π y)
    have hfib : ‖y - T.π y‖ ≤ 2 * ρ := norm_sub_pi_le_of_mem_tubeClosed T hy
    have hP := D.hP_deriv_bd y hy
    have hPu_le : ‖fderiv ℝ (fun z ↦ S.Pu (T.π z)) y‖ * (2 * ρ) ≤ δ_flow := by
      have hnn1 : 0 ≤ ‖fderiv ℝ (fun z ↦ S.Pc (T.π z)) y‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖fderiv ℝ (fun z ↦ S.Ps (T.π z)) y‖ := norm_nonneg _
      nlinarith only [hP, hnn1, hnn2, D.hρ]
    exact hfl.trans ((mul_le_mul_of_nonneg_left hfib (norm_nonneg _)).trans hPu_le)
  have htri := norm_add_le (-(S.Pu (T.π y) ∘L (fderiv ℝ T.π y - S.Pc (T.π y))))
    ((fderiv ℝ (fun z ↦ S.Pu (T.π z)) y).flip (y - T.π y))
  linarith only [htri, h1, h2]

theorem fderiv_exp_comp_Pu_mul_two_rho_le {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    {t : ℝ} (ht : |t| ≤ T_step) {y : E} (hy : y ∈ tubeClosed T U_M ρ) :
    ‖fderiv ℝ (fun z ↦ NormedSpace.exp (t • S.A₀ (T.π z)) ∘L S.Pu (T.π z)) y‖ * (2 * ρ) ≤
      Real.exp (2 * T_step * M) * (T_step * M + 1) * δ_flow := by
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast D.hr
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hxK : T.π y ∈ K₀ := D.hM₀_clUM ⟨(T.mapsTo_M₀ y hy.1).1, hy.2.1⟩
  have hA_bd : ‖S.A₀ (T.π y)‖ ≤ M := (D.hK₀_bounds _ hxK).2.2.2
  have hPu_bd : ‖S.Pu (T.π y)‖ ≤ M := (D.hK₀_bounds _ hxK).2.2.1
  have hA_cd : ContDiffOn ℝ 1 (fun z ↦ S.A₀ (T.π z)) T.V :=
    ((S.contDiff_A₀.of_le hr_top).comp T.contDiff_π
      fun z hz ↦ T.V_subset_W (T.mapsTo_M₀ z hz).2).of_le hr1
  have hPu_cd : ContDiffOn ℝ 1 (fun z ↦ S.Pu (T.π z)) T.V :=
    ((S.contDiff_Pu.of_le hr_top).comp T.contDiff_π
      fun z hz ↦ T.V_subset_W (T.mapsTo_M₀ z hz).2).of_le hr1
  have hA_d : DifferentiableAt ℝ (fun z ↦ S.A₀ (T.π z)) y :=
    (hA_cd.contDiffAt (T.isOpen_V.mem_nhds hy.1)).differentiableAt one_ne_zero
  have hPu_d : DifferentiableAt ℝ (fun z ↦ S.Pu (T.π z)) y :=
    (hPu_cd.contDiffAt (T.isOpen_V.mem_nhds hy.1)).differentiableAt one_ne_zero
  have hexp_cd : ContDiff ℝ 1 (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
    AnalyticOnNhd.contDiff (𝕜 := ℝ) (f := (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)))
      fun x _ ↦ NormedSpace.exp_analytic x
  have hexp_d : HasFDerivAt (fun z ↦ NormedSpace.exp (t • S.A₀ (T.π z)))
      (fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y)) ∘L
        (t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y)) y :=
    (hexp_cd.differentiable one_ne_zero _).hasFDerivAt.comp y (hA_d.hasFDerivAt.const_smul t)
  have hcomp_d := hexp_d.clm_comp hPu_d.hasFDerivAt
  have hnorm_fd : ‖fderiv ℝ (fun z ↦ NormedSpace.exp (t • S.A₀ (T.π z)) ∘L S.Pu (T.π z)) y‖ ≤
      Real.exp (2 * T_step * M) * T_step * ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ * M +
      Real.exp (2 * T_step * M) * ‖fderiv ℝ (fun z ↦ S.Pu (T.π z)) y‖ := by
    rw [hcomp_d.fderiv]
    refine opNorm_le_bound _ (by have := D.hM; have := D.hT_step; positivity) fun v ↦ ?_
    have hnorm_tA : ‖t • S.A₀ (T.π y)‖ ≤ T_step * M := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ht hA_bd (norm_nonneg _) D.hT_step.le
    have hexp_le : ‖NormedSpace.exp (t • S.A₀ (T.π y))‖ ≤ Real.exp (2 * T_step * M) :=
      (norm_exp_clm_le _).trans
        (Real.exp_le_exp.mpr (by nlinarith only [hnorm_tA, D.hT_step, D.hM]))
    have hfd_exp_le : ‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E))
        (t • S.A₀ (T.π y))‖ ≤ Real.exp (2 * T_step * M) :=
      (norm_fderiv_exp_le _).trans (Real.exp_le_exp.mpr (by linarith only [hnorm_tA]))
    have hterm1 : ‖NormedSpace.exp (t • S.A₀ (T.π y)) ∘L (fderiv ℝ (fun z ↦ S.Pu (T.π z)) y v)‖ ≤
        Real.exp (2 * T_step * M) * ‖fderiv ℝ (fun z ↦ S.Pu (T.π z)) y‖ * ‖v‖ := by
      calc _ ≤ ‖NormedSpace.exp (t • S.A₀ (T.π y))‖ * ‖fderiv ℝ (fun z ↦ S.Pu (T.π z)) y v‖ :=
            opNorm_comp_le _ _
        _ ≤ Real.exp (2 * T_step * M) * (‖fderiv ℝ (fun z ↦ S.Pu (T.π z)) y‖ * ‖v‖) :=
            mul_le_mul hexp_le (le_opNorm _ _) (norm_nonneg _) (Real.exp_nonneg _)
        _ = _ := by ring
    have hterm2 : ‖(fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))
          (t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y v)) ∘L S.Pu (T.π y)‖ ≤
        Real.exp (2 * T_step * M) * T_step * ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ * M * ‖v‖ := by
      have hM0 : 0 ≤ M := by linarith [D.hM]
      calc _ ≤ ‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))
            (t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y v)‖ * ‖S.Pu (T.π y)‖ := opNorm_comp_le _ _
        _ ≤ (Real.exp (2 * T_step * M) * ‖t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y v‖) * M := by
            refine mul_le_mul ?_ hPu_bd (norm_nonneg _) (by positivity)
            exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hfd_exp_le (norm_nonneg _))
        _ ≤ (Real.exp (2 * T_step * M) * (T_step * (‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ * ‖v‖))) *
            M := by
            gcongr
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ht (le_opNorm _ _) (norm_nonneg _) D.hT_step.le
        _ = _ := by ring
    have htri := norm_add_le
      (NormedSpace.exp (t • S.A₀ (T.π y)) ∘L (fderiv ℝ (fun z ↦ S.Pu (T.π z)) y v))
      ((fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))
        (t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y v)) ∘L S.Pu (T.π y))
    change ‖NormedSpace.exp (t • S.A₀ (T.π y)) ∘L (fderiv ℝ (fun z ↦ S.Pu (T.π z)) y v) +
      (fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))
        (t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y v)) ∘L S.Pu (T.π y)‖ ≤ _
    linarith only [htri, hterm1, hterm2]
  have hA_d2 := D.hA₀_deriv_bd y hy
  have hP_d2 := D.hP_deriv_bd y hy
  have hPu_d2 : ‖fderiv ℝ (fun z ↦ S.Pu (T.π z)) y‖ * (2 * ρ) ≤ δ_flow := by
    have hnn1 : 0 ≤ ‖fderiv ℝ (fun z ↦ S.Pc (T.π z)) y‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖fderiv ℝ (fun z ↦ S.Ps (T.π z)) y‖ := norm_nonneg _
    nlinarith only [hP_d2, hnn1, hnn2, D.hρ]
  have hmul := mul_le_mul_of_nonneg_right hnorm_fd (by have := D.hρ; positivity : 0 ≤ 2 * ρ)
  have h1 : Real.exp (2 * T_step * M) * T_step * ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ * M *
      (2 * ρ) ≤ Real.exp (2 * T_step * M) * (T_step * M) * δ_flow := by
    calc _ = Real.exp (2 * T_step * M) * (T_step * M) *
          (‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ * (2 * ρ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA_d2 (by have := D.hM; have := D.hT_step; positivity)
  have h2 : Real.exp (2 * T_step * M) * ‖fderiv ℝ (fun z ↦ S.Pu (T.π z)) y‖ * (2 * ρ) ≤
      Real.exp (2 * T_step * M) * δ_flow := by
    calc _ = Real.exp (2 * T_step * M) * (‖fderiv ℝ (fun z ↦ S.Pu (T.π z)) y‖ * (2 * ρ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPu_d2 (Real.exp_nonneg _)
  linarith only [hmul, h1, h2]

/-! #### Self-mapping and $C^0$ estimates for `liftFlow`, `basePush`, `unstableRem` -/

/-- Radius of the unstable fiber ball `closedBall 0 (fiberRadius M ρ T_step)`:
`ρ / (16 * M * exp (T_step * M))`. -/
noncomputable def fiberRadius (M ρ T_step : ℝ) : ℝ :=
  ρ / (16 * M * Real.exp (T_step * M))

theorem fiberRadius_eq (M ρ T_step : ℝ) :
    fiberRadius M ρ T_step = ρ / (16 * M * Real.exp (T_step * M)) := by rfl

theorem fiberRadius_pos {M ρ T_step : ℝ} (hM : 1 ≤ M) (hρ : 0 < ρ) :
    0 < fiberRadius M ρ T_step := by
  rw [fiberRadius_eq]; positivity

theorem mul_fiberRadius_le {M ρ T_step : ℝ} (hM : 1 ≤ M) (hρ : 0 < ρ) (hT : 0 < T_step) :
    M * fiberRadius M ρ T_step ≤ ρ / 16 ∧
    Real.exp (T_step * M) * (M * fiberRadius M ρ T_step) = ρ / 16 := by
  have hMpos : 0 < M := by linarith
  have hEge : 1 ≤ Real.exp (T_step * M) := Real.one_le_exp (by positivity)
  have hEne : Real.exp (T_step * M) ≠ 0 := (Real.exp_pos _).ne'
  have hMne : M ≠ 0 := hMpos.ne'
  have heq : Real.exp (T_step * M) * (M * fiberRadius M ρ T_step) = ρ / 16 := by
    rw [fiberRadius_eq]; field_simp
  refine ⟨?_, heq⟩
  have hnn : 0 ≤ M * fiberRadius M ρ T_step :=
    mul_nonneg hMpos.le (fiberRadius_pos hM hρ).le
  nlinarith only [hEge, heq, hnn]

theorem liftFlow_mem_tube_and_unstableRem_le {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    {y w : E} (hy : y ∈ tubeClosed T U_M ρ) (hw : ‖w‖ ≤ fiberRadius M ρ T_step) :
    liftFlow D (y, w) ∈ tubeClosed T U_M ρ ∧
    basePush D (y, w) ∈ tubeClosed T U_M ρ ∧
    (y ∈ tubeOpen T U_M ρ →
      liftFlow D (y, w) ∈ tubeOpen T U_M ρ ∧ basePush D (y, w) ∈ tubeOpen T U_M ρ) ∧
    ‖unstableRem D (y, w)‖ ≤ (M + 2) ^ 2 * δ_flow * ρ := by
  have hxK : T.π y ∈ K₀ := D.hM₀_clUM ⟨(T.mapsTo_M₀ y hy.1).1, hy.2.1⟩
  have hxW : T.π y ∈ S.W := T.V_subset_W (T.mapsTo_M₀ y hy.1).2
  have hPu_bd : ‖S.Pu (T.π y)‖ ≤ M := (D.hK₀_bounds _ hxK).2.2.1
  have hPs_bd : ‖S.Ps (T.π y)‖ ≤ M := (D.hK₀_bounds _ hxK).2.1
  have hA_bd : ‖S.A₀ (T.π y)‖ ≤ M := (D.hK₀_bounds _ hxK).2.2.2
  have hfr := mul_fiberRadius_le D.hM D.hρ D.hT_step
  have hPuw_le : ‖S.Pu (T.π y) w‖ ≤ M * fiberRadius M ρ T_step :=
    (le_opNorm _ _).trans (mul_le_mul hPu_bd hw (norm_nonneg _) (by linarith [D.hM]))
  have hPuw_lt_ρ : ‖S.Pu (T.π y) w‖ < ρ := by linarith only [hPuw_le, hfr.1, D.hρ]
  let z : E := projCS T y + S.Pu (T.π y) w
  have hz_ret := liftPt_retract D hy hPuw_lt_ρ.le
  have hz_cl : z ∈ tubeClosed T U_M ρ := hz_ret.2.2.2.2
  have ht_mem : T_step ∈ Icc (-T_step) T_step := ⟨by linarith [D.hT_step], le_rfl⟩
  let gz : E := D.flow T_step z
  have hgz_V : gz ∈ T.V := by
    rw [show gz = D.flow T_step z from rfl, CutoffFlowSpec.flow_eq]
    exact D.hflow_mem_V z hz_cl T_step ht_mem
  have hgz_clUM : T.π gz ∈ closure U_M := by
    rw [show gz = D.flow T_step z from rfl, CutoffFlowSpec.flow_eq]
    exact D.hflow_π_mem_closed z hz_cl T_step ht_mem
  have hgz_C0 : ‖gz - linModelFlow T T_step z‖ ≤ δ_flow * ρ := by
    rw [show gz = D.flow T_step z from rfl, CutoffFlowSpec.flow_eq]
    exact D.hflow_C0 z hz_cl T_step ht_mem
  have hgz_π_C0 : ‖T.π gz - T.π y‖ ≤ (M + 2) * δ_flow * ρ := by
    have h := D.hflow_π_C0 z hz_cl T_step ht_mem
    rwa [hz_ret.2.1, ← CutoffFlowSpec.flow_eq] at h
  have hgz_proj := D.hflow_proj_close z hz_cl T_step ht_mem
  rw [hz_ret.2.1, ← CutoffFlowSpec.flow_eq] at hgz_proj
  have hPs_diff : ‖S.Ps (T.π gz) - S.Ps (T.π y)‖ ≤ δ_flow := by
    have h1 : 0 ≤ ‖S.Pc (T.π gz) - S.Pc (T.π y)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖S.Pu (T.π gz) - S.Pu (T.π y)‖ := norm_nonneg _
    linarith only [hgz_proj, h1, h2]
  have hPu_diff : ‖S.Pu (T.π gz) - S.Pu (T.π y)‖ ≤ δ_flow := by
    have h1 : 0 ≤ ‖S.Pc (T.π gz) - S.Pc (T.π y)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖S.Ps (T.π gz) - S.Ps (T.π y)‖ := norm_nonneg _
    linarith only [hgz_proj, h1, h2]
  have hgz_K₀ : T.π gz ∈ K₀ := D.hM₀_clUM ⟨(T.mapsTo_M₀ gz hgz_V).1, hgz_clUM⟩
  have hPs_gz_bd : ‖S.Ps (T.π gz)‖ ≤ M := (D.hK₀_bounds _ hgz_K₀).2.1
  have hPu_gz_bd : ‖S.Pu (T.π gz)‖ ≤ M := (D.hK₀_bounds _ hgz_K₀).2.2.1
  -- Decompose `linModelFlow T T_step z - T.π y` into stable and unstable parts
  let v_lin : E := linModelFlow T T_step z - T.π y
  have hv_lin_eq : v_lin = NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Ps (T.π y) (y - T.π y)) +
      NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) w) := by
    have hz_sub : z - T.π z = S.Ps (T.π y) (y - T.π y) + S.Pu (T.π y) w := by
      rw [hz_ret.2.1]; simp [z, projCS, add_assoc]
    simp only [v_lin, linModelFlow_eq]
    rw [hz_sub, hz_ret.2.1, add_sub_cancel_left, map_add]
  have hlam_le : S.Kh * Real.exp (-S.α * T_step) ≤ 1 / 64 := by
    have hCb : 1 ≤ (16 * (M + 2) ^ 2 * (S.Kh + 2)) ^ r :=
      one_le_pow₀ (by have := D.hM; have := S.Kh_pos; nlinarith)
    have hnn : 0 ≤ S.Kh * Real.exp (-S.α * T_step) := by have := S.Kh_pos; positivity
    nlinarith only [P.hlam, hCb, hnn]
  have hs_lin_norm : ‖NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Ps (T.π y) (y - T.π y))‖ ≤
      (1 / 64) * ρ := by
    have hdec := S.decay_s (T.π y) hxW T_step D.hT_step.le (S.Ps (T.π y) (y - T.π y))
    have hidem : S.Ps (T.π y) (S.Ps (T.π y) (y - T.π y)) = S.Ps (T.π y) (y - T.π y) := by
      have hm := congrFun (congrArg DFunLike.coe (S.idem_Ps (T.π y) hxW)) (y - T.π y)
      simpa using hm
    rw [hidem] at hdec
    exact hdec.trans (mul_le_mul hlam_le hy.2.2.1 (norm_nonneg _) (by norm_num))
  have hu_lin_norm : ‖NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) w)‖ ≤ ρ / 16 := by
    have hexp_le : ‖NormedSpace.exp (T_step • S.A₀ (T.π y))‖ ≤ Real.exp (T_step * M) := by
      refine (norm_exp_clm_le _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos D.hT_step]
      exact mul_le_mul_of_nonneg_left hA_bd D.hT_step.le
    calc _ ≤ ‖NormedSpace.exp (T_step • S.A₀ (T.π y))‖ * ‖S.Pu (T.π y) w‖ := le_opNorm _ _
      _ ≤ Real.exp (T_step * M) * (M * fiberRadius M ρ T_step) :=
          mul_le_mul hexp_le hPuw_le (norm_nonneg _) (Real.exp_nonneg _)
      _ = ρ / 16 := hfr.2
  have hv_lin_norm : ‖v_lin‖ ≤ ρ := by
    rw [hv_lin_eq]
    have htri := norm_add_le
      (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Ps (T.π y) (y - T.π y)))
      (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) w))
    linarith only [htri, hs_lin_norm, hu_lin_norm, D.hρ]
  have herr_sub : ‖(gz - T.π gz) - v_lin‖ ≤ (M + 3) * δ_flow * ρ := by
    have hsp : (gz - T.π gz) - v_lin = (gz - linModelFlow T T_step z) - (T.π gz - T.π y) := by
      simp [v_lin]; abel
    rw [hsp]
    have htri := norm_sub_le (gz - linModelFlow T T_step z) (T.π gz - T.π y)
    linarith only [htri, hgz_C0, hgz_π_C0]
  -- Algebraic identities: `S.Ps (T.π y) v_lin` and `S.Pu (T.π y) v_lin`
  have hcomm_s : Commute (S.Ps (T.π y)) (NormedSpace.exp (T_step • S.A₀ (T.π y))) :=
    ((S.comm_A₀_Ps (T.π y) hxW).symm.smul_right T_step).exp_right
  have hcomm_u : Commute (S.Pu (T.π y)) (NormedSpace.exp (T_step • S.A₀ (T.π y))) :=
    ((S.comm_A₀_Pu (T.π y) hxW).symm.smul_right T_step).exp_right
  have hPs_vlin : S.Ps (T.π y) v_lin =
      NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Ps (T.π y) (y - T.π y)) := by
    rw [hv_lin_eq, map_add]
    have h1 : S.Ps (T.π y) (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Ps (T.π y) (y - T.π y))) =
        (S.Ps (T.π y) * NormedSpace.exp (T_step • S.A₀ (T.π y)) * S.Ps (T.π y)) (y - T.π y) := rfl
    have h2 : S.Ps (T.π y) (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) w)) =
        (S.Ps (T.π y) * NormedSpace.exp (T_step • S.A₀ (T.π y)) * S.Pu (T.π y)) w := rfl
    rw [h1, h2, hcomm_s.eq, mul_assoc, S.idem_Ps (T.π y) hxW, mul_assoc, S.mul_Ps_Pu (T.π y) hxW,
      mul_zero]
    simp
  have hPu_vlin : S.Pu (T.π y) v_lin =
      NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) w) := by
    rw [hv_lin_eq, map_add]
    have h1 : S.Pu (T.π y) (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Ps (T.π y) (y - T.π y))) =
        (S.Pu (T.π y) * NormedSpace.exp (T_step • S.A₀ (T.π y)) * S.Ps (T.π y)) (y - T.π y) := rfl
    have h2 : S.Pu (T.π y) (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) w)) =
        (S.Pu (T.π y) * NormedSpace.exp (T_step • S.A₀ (T.π y)) * S.Pu (T.π y)) w := rfl
    rw [h1, h2, hcomm_u.eq, mul_assoc, S.mul_Pu_Ps (T.π y) hxW, mul_zero,
      mul_assoc, S.idem_Pu (T.π y) hxW]
    simp
  -- Bound `unstableRem D (y, w)`
  have hrem_bd : ‖unstableRem D (y, w)‖ ≤ (M + 2) ^ 2 * δ_flow * ρ := by
    have hsp : unstableRem D (y, w) =
        S.Pu (T.π gz) ((gz - T.π gz) - v_lin) + (S.Pu (T.π gz) - S.Pu (T.π y)) v_lin := by
      rw [unstableRem_eq, coordU_eq, liftFlow_eq, ← hPu_vlin]
      change S.Pu (T.π gz) (gz - T.π gz) - S.Pu (T.π y) v_lin = _
      simp only [map_sub, sub_apply]
      abel
    rw [hsp]
    have h1 : ‖S.Pu (T.π gz) ((gz - T.π gz) - v_lin)‖ ≤ M * ((M + 3) * δ_flow * ρ) :=
      (le_opNorm _ _).trans (mul_le_mul hPu_gz_bd herr_sub (norm_nonneg _) (by linarith [D.hM]))
    have h2 : ‖(S.Pu (T.π gz) - S.Pu (T.π y)) v_lin‖ ≤ δ_flow * ρ :=
      (le_opNorm _ _).trans (mul_le_mul hPu_diff hv_lin_norm (norm_nonneg _) D.hδ_flow.le)
    have htri := norm_add_le (S.Pu (T.π gz) ((gz - T.π gz) - v_lin))
      ((S.Pu (T.π gz) - S.Pu (T.π y)) v_lin)
    have hpoly : M * (M + 3) + 1 ≤ (M + 2) ^ 2 := by nlinarith only [D.hM]
    have hnn : 0 ≤ δ_flow * ρ := by have := D.hδ_flow; have := D.hρ; positivity
    nlinarith only [htri, h1, h2, hpoly, hnn]
  -- Bound `δ_flow` smallness: `(M + 2)^2 * δ_flow ≤ 1 / 4`
  have hδ_small : (M + 2) ^ 2 * δ_flow ≤ 1 / 4 := by
    have h1 := P.hδ.trans (min_le_right _ _)
    have hE2ge : 1 ≤ Real.exp (2 * T_step * M) :=
      Real.one_le_exp (by have := D.hM; have := D.hT_step; positivity)
    have hEge : 1 ≤ Real.exp (T_step * M) :=
      Real.one_le_exp (by have := D.hM; have := D.hT_step; positivity)
    have hCb : 1 ≤ (16 * (M + 2) ^ 2 * (S.Kh + 2)) ^ r :=
      one_le_pow₀ (by have := D.hM; have := S.Kh_pos; nlinarith)
    have hME : 1 ≤ M * Real.exp (T_step * M) := by nlinarith only [D.hM, hEge]
    have hden_ge : 1 ≤ 64 * M * Real.exp (T_step * M) * (16 * (M + 2) ^ 2 * (S.Kh + 2)) ^ r := by
      have hmul : 64 * (M * Real.exp (T_step * M)) * (16 * (M + 2) ^ 2 * (S.Kh + 2)) ^ r ≥ 1 := by
        nlinarith only [hME, hCb]
      linarith only [hmul]
    have hle1 : 1 / (64 * M * Real.exp (T_step * M) * (16 * (M + 2) ^ 2 * (S.Kh + 2)) ^ r) ≤ 1 := by
      rw [div_le_one (by linarith only [hden_ge])]; exact hden_ge
    have hle2 : 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1) * δ_flow ≤ 1 :=
      h1.trans hle1
    have hfac : 4 * (M + 2) ^ 2 ≤
        64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1) := by
      have hM3 : (M + 2) ^ 2 ≤ (M + 2) ^ 3 := by nlinarith only [D.hM]
      have hET : 1 ≤ (Real.exp (2 * T_step * M) + 2) * (T_step + 1) := by
        nlinarith only [hE2ge, D.hT_step]
      have hnn : 0 ≤ (M + 2) ^ 3 := by have := D.hM; positivity
      have hmul : 64 * (M + 2) ^ 3 ≤
          64 * (M + 2) ^ 3 * ((Real.exp (2 * T_step * M) + 2) * (T_step + 1)) := by
        nlinarith only [hET, hnn]
      have heq : 64 * (M + 2) ^ 3 * ((Real.exp (2 * T_step * M) + 2) * (T_step + 1)) =
          64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1) := by ring
      linarith only [hM3, hmul, heq, hnn]
    nlinarith only [hle2, hfac, D.hδ_flow]
  -- Bound stable and unstable coordinates of `gz` strictly `< ρ`
  have hPs_gz_lt : ‖S.Ps (T.π gz) (gz - T.π gz)‖ < ρ := by
    have hsp : S.Ps (T.π gz) (gz - T.π gz) =
        S.Ps (T.π y) v_lin + S.Ps (T.π gz) ((gz - T.π gz) - v_lin) +
          (S.Ps (T.π gz) - S.Ps (T.π y)) v_lin := by
      simp only [map_sub, sub_apply]; abel
    rw [hsp, hPs_vlin]
    have h1 : ‖S.Ps (T.π gz) ((gz - T.π gz) - v_lin)‖ ≤ M * ((M + 3) * δ_flow * ρ) :=
      (le_opNorm _ _).trans (mul_le_mul hPs_gz_bd herr_sub (norm_nonneg _) (by linarith [D.hM]))
    have h2 : ‖(S.Ps (T.π gz) - S.Ps (T.π y)) v_lin‖ ≤ δ_flow * ρ :=
      (le_opNorm _ _).trans (mul_le_mul hPs_diff hv_lin_norm (norm_nonneg _) D.hδ_flow.le)
    have htri1 := norm_add_le
      (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Ps (T.π y) (y - T.π y)) +
        S.Ps (T.π gz) ((gz - T.π gz) - v_lin))
      ((S.Ps (T.π gz) - S.Ps (T.π y)) v_lin)
    have htri2 := norm_add_le
      (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Ps (T.π y) (y - T.π y)))
      (S.Ps (T.π gz) ((gz - T.π gz) - v_lin))
    have hpoly : M * (M + 3) + 1 ≤ (M + 2) ^ 2 := by nlinarith only [D.hM]
    have hnn : 0 ≤ δ_flow * ρ := by have := D.hδ_flow; have := D.hρ; positivity
    nlinarith only [htri1, htri2, hs_lin_norm, h1, h2, hpoly, hδ_small, D.hρ, hnn]
  have hPu_gz_lt : ‖S.Pu (T.π gz) (gz - T.π gz)‖ < ρ := by
    have hsp : S.Pu (T.π gz) (gz - T.π gz) =
        NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) w) + unstableRem D (y, w) := by
      rw [unstableRem_eq, coordU_eq, liftFlow_eq]; abel
    rw [hsp]
    have htri := norm_add_le (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) w))
      (unstableRem D (y, w))
    nlinarith only [htri, hu_lin_norm, hrem_bd, hδ_small, D.hρ]
  have hgz_cl : gz ∈ tubeClosed T U_M ρ := ⟨hgz_V, hgz_clUM, hPs_gz_lt.le, hPu_gz_lt.le⟩
  have hbp_cl : projCS T gz ∈ tubeClosed T U_M ρ := (projCS_idem_on_tubeClosed D hgz_cl).1
  refine ⟨hgz_cl, hbp_cl, fun hy_open ↦ ?_, hrem_bd⟩
  have hz_open : z ∈ tubeOpen T U_M ρ := liftPt_mem_tubeOpen D hy_open hPuw_lt_ρ
  have hgz_openUM : T.π gz ∈ U_M := by
    rw [show gz = D.flow T_step z from rfl, CutoffFlowSpec.flow_eq]
    exact D.hflow_π_mem_open z hz_open T_step ht_mem
  have hgz_open : gz ∈ tubeOpen T U_M ρ := ⟨hgz_V, hgz_openUM, hPs_gz_lt, hPu_gz_lt⟩
  have hbp_ret := projCS_idem_on_tubeClosed D hgz_cl
  refine ⟨hgz_open, ?_⟩
  rw [basePush_eq, liftFlow_eq]
  change projCS T gz ∈ tubeOpen T U_M ρ
  refine ⟨hbp_ret.1.1, ?_, ?_, ?_⟩
  · rw [hbp_ret.2.1]; exact hgz_openUM
  · have hret0 := liftPt_retract D hgz_cl (w := 0) (by simp [D.hρ.le])
    simp only [map_zero, add_zero] at hret0
    rw [hret0.2.2.1]; exact hPs_gz_lt
  · have hret0 := liftPt_retract D hgz_cl (w := 0) (by simp [D.hρ.le])
    simp only [map_zero, add_zero] at hret0
    rw [hret0.2.2.2.1, norm_zero]; exact D.hρ

/-! #### Derived constants, open domain `gtDomain`, and $C^r$ regularity -/

/-- Convenience arithmetic consequences of `GraphTransformParams D ε_cs`. -/
theorem GraphTransformParams.derived {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    {D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F'}
    (P : GraphTransformParams D ε_cs) :
    let lam := S.Kh * Real.exp (-S.α * T_step)
    let C_base := 16 * (M + 2) ^ 2 * (S.Kh + 2)
    let C_err := 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1)
    let L₀ := min (1 / 8) ε_cs
    0 < L₀ ∧ L₀ ≤ 1 / 8 ∧ 16 ≤ C_base ∧ lam ≤ 1 / 64 ∧ lam * C_base ≤ 1 / 64 ∧
    C_err * δ_flow ≤ L₀ / 32 ∧ C_err * δ_flow ≤ 1 / 256 ∧
    (M + 2) ^ 2 * δ_flow * ρ ≤ fiberRadius M ρ T_step / 4 ∧
    (M + 3) * δ_flow ≤ 1 ∧ δ_flow ≤ 1 / 64 := by
  intro lam C_base C_err L₀
  have hL₀_pos : 0 < L₀ := lt_min (by norm_num) P.hε_cs
  have hL₀_le : L₀ ≤ 1 / 8 := min_le_left _ _
  have hCb_ge : 16 ≤ C_base := by
    have h1 : 9 ≤ (M + 2) ^ 2 := by nlinarith only [D.hM]
    have h2 : 2 ≤ S.Kh + 2 := by linarith [S.Kh_pos]
    dsimp only [C_base]
    nlinarith only [h1, h2]
  have hCb1 : 1 ≤ C_base := by linarith only [hCb_ge]
  have hCb_pow : C_base ≤ C_base ^ r := by
    calc C_base = C_base ^ 1 := (pow_one C_base).symm
      _ ≤ C_base ^ r := pow_le_pow_right₀ hCb1 D.hr
  have hCb_pow1 : 1 ≤ C_base ^ r := hCb1.trans hCb_pow
  have hlam_nn : 0 ≤ lam := by have := S.Kh_pos; positivity
  have hlam_Cb : lam * C_base ≤ 1 / 64 :=
    (mul_le_mul_of_nonneg_left hCb_pow hlam_nn).trans P.hlam
  have hlam_le : lam ≤ 1 / 64 := by nlinarith only [hlam_Cb, hCb1, hlam_nn]
  have hδ_L₀ : C_err * δ_flow ≤ L₀ / 32 := P.hδ.trans (min_le_left _ _)
  have hδ_256 : C_err * δ_flow ≤ 1 / 256 := by linarith only [hδ_L₀, hL₀_le]
  have hδ_r : C_err * δ_flow ≤ 1 / (64 * M * Real.exp (T_step * M) * C_base ^ r) :=
    P.hδ.trans (min_le_right _ _)
  have hEge : 1 ≤ Real.exp (T_step * M) :=
    Real.one_le_exp (by have := D.hM; have := D.hT_step; positivity)
  have hE2ge : 1 ≤ Real.exp (2 * T_step * M) :=
    Real.one_le_exp (by have := D.hM; have := D.hT_step; positivity)
  have hME_pos : 0 < 64 * M * Real.exp (T_step * M) := by
    have := D.hM; positivity
  have hδ_fr : C_err * δ_flow ≤ 1 / (64 * M * Real.exp (T_step * M)) := by
    refine hδ_r.trans ?_
    rw [one_div_le_one_div (mul_pos hME_pos (by linarith only [hCb_pow1])) hME_pos]
    nlinarith only [hME_pos, hCb_pow1]
  have hM2_le : (M + 2) ^ 2 ≤ C_err := by
    have hM3 : (M + 2) ^ 2 ≤ (M + 2) ^ 3 := by nlinarith only [D.hM]
    have hET : 1 ≤ (Real.exp (2 * T_step * M) + 2) * (T_step + 1) := by
      nlinarith only [hE2ge, D.hT_step]
    have hnn : 0 ≤ (M + 2) ^ 3 := by have := D.hM; positivity
    have h1 : 64 * (M + 2) ^ 3 ≤
        64 * (M + 2) ^ 3 * ((Real.exp (2 * T_step * M) + 2) * (T_step + 1)) := by
      nlinarith only [hET, hnn]
    have h2 : C_err = 64 * (M + 2) ^ 3 * ((Real.exp (2 * T_step * M) + 2) * (T_step + 1)) := by
      dsimp only [C_err]; ring
    linarith only [hM3, h1, h2, hnn]
  have hrem_fr : (M + 2) ^ 2 * δ_flow * ρ ≤ fiberRadius M ρ T_step / 4 := by
    have h1 : (M + 2) ^ 2 * δ_flow ≤ 1 / (64 * M * Real.exp (T_step * M)) :=
      (mul_le_mul_of_nonneg_right hM2_le D.hδ_flow.le).trans hδ_fr
    have h2 := mul_le_mul_of_nonneg_right h1 D.hρ.le
    have heq : 1 / (64 * M * Real.exp (T_step * M)) * ρ = fiberRadius M ρ T_step / 4 := by
      rw [fiberRadius_eq]; ring
    rwa [heq] at h2
  have hM3_le : M + 3 ≤ C_err := by
    have h1 : M + 3 ≤ (M + 2) ^ 2 := by nlinarith only [D.hM]
    linarith only [h1, hM2_le]
  have hM3δ : (M + 3) * δ_flow ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hM3_le D.hδ_flow.le
    linarith only [h1, hδ_256]
  have hδ64 : δ_flow ≤ 1 / 64 := by
    have h64 : 64 ≤ C_err := by
      have h1 : 1 ≤ (M + 2) ^ 2 := by nlinarith only [D.hM]
      have hET : 1 ≤ (Real.exp (2 * T_step * M) + 2) * (T_step + 1) := by
        nlinarith only [hE2ge, D.hT_step]
      have hnn : 0 ≤ (M + 2) ^ 3 := by have := D.hM; positivity
      have hM3 : 1 ≤ (M + 2) ^ 3 := by nlinarith only [h1, D.hM]
      have h2 : C_err = 64 * (M + 2) ^ 3 * ((Real.exp (2 * T_step * M) + 2) * (T_step + 1)) := by
        dsimp only [C_err]; ring
      nlinarith only [hM3, hET, hnn, h2]
    nlinarith only [h64, hδ_256, D.hδ_flow]
  exact ⟨hL₀_pos, hL₀_le, hCb_ge, hlam_le, hlam_Cb, hδ_L₀, hδ_256, hrem_fr, hM3δ, hδ64⟩

/-- Open domain `{p : E × E | p.1 ∈ T.V ∧ liftFlow D p ∈ T.V}` on which `basePush D` and
`unstableRem D` are `C^r`. -/
def gtDomain {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') : Set (E × E) :=
  {p : E × E | p.1 ∈ T.V ∧ liftFlow D p ∈ T.V}

theorem gtDomain_eq {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') :
    gtDomain D = {p : E × E | p.1 ∈ T.V ∧ liftFlow D p ∈ T.V} := by rfl

theorem liftFlow_contDiffOn {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') :
    ContDiffOn ℝ r (liftFlow D) (T.V ×ˢ Set.univ) := by
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have h1 : ContDiffOn ℝ r (fun p : E × E ↦ projCS T p.1) (T.V ×ˢ Set.univ) :=
    (projCS_contDiffOn T).comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
  have hPu : ContDiffOn ℝ r (fun p : E × E ↦ S.Pu (T.π p.1)) (T.V ×ˢ Set.univ) :=
    ((S.contDiff_Pu.of_le hr_top).comp T.contDiff_π
      fun y hy ↦ T.V_subset_W (T.mapsTo_M₀ y hy).2).comp
      contDiff_fst.contDiffOn fun p hp ↦ hp.1
  have h2 : ContDiffOn ℝ r (fun p : E × E ↦ S.Pu (T.π p.1) p.2) (T.V ×ˢ Set.univ) :=
    hPu.clm_apply contDiff_snd.contDiffOn
  exact (D.contDiff_flow T_step).comp_contDiffOn (h1.add h2)

theorem isOpen_gtDomain {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') :
    IsOpen (gtDomain D) := by
  have hV_prod : IsOpen (T.V ×ˢ (Set.univ : Set E)) := T.isOpen_V.prod isOpen_univ
  have hcont : ContinuousOn (liftFlow D) (T.V ×ˢ Set.univ) := (liftFlow_contDiffOn D).continuousOn
  have heq : gtDomain D = (T.V ×ˢ Set.univ) ∩ liftFlow D ⁻¹' T.V := by
    ext p; simp [gtDomain]
  rw [heq]
  exact hcont.isOpen_inter_preimage hV_prod T.isOpen_V

theorem tubeClosed_prod_subset_gtDomain {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs) :
    tubeClosed T U_M ρ ×ˢ closedBall (0 : E) (fiberRadius M ρ T_step) ⊆ gtDomain D := by
  rintro ⟨y, w⟩ ⟨hy, hw⟩
  rw [mem_closedBall_zero_iff] at hw
  exact ⟨hy.1, (liftFlow_mem_tube_and_unstableRem_le D P hy hw).1.1⟩

theorem basePush_contDiffOn {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') :
    ContDiffOn ℝ r (basePush D) (gtDomain D) := by
  have hsub : gtDomain D ⊆ T.V ×ˢ Set.univ := fun p hp ↦ ⟨hp.1, trivial⟩
  exact (projCS_contDiffOn T).comp ((liftFlow_contDiffOn D).mono hsub) fun p hp ↦ hp.2

theorem unstableRem_contDiffOn {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} {T : TubularRetraction S r} {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') :
    ContDiffOn ℝ r (unstableRem D) (gtDomain D) := by
  have hsub : gtDomain D ⊆ T.V ×ˢ Set.univ := fun p hp ↦ ⟨hp.1, trivial⟩
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have h1 : ContDiffOn ℝ r (fun p : E × E ↦ coordU T (liftFlow D p)) (gtDomain D) :=
    (coordU_contDiffOn T).comp ((liftFlow_contDiffOn D).mono hsub) fun p hp ↦ hp.2
  have hA : ContDiffOn ℝ r (fun y ↦ T_step • S.A₀ (T.π y)) T.V :=
    ((S.contDiff_A₀.of_le hr_top).comp T.contDiff_π
      fun y hy ↦ T.V_subset_W (T.mapsTo_M₀ y hy).2).const_smul T_step
  have hexp : ContDiff ℝ r (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
    AnalyticOnNhd.contDiff (𝕜 := ℝ) (f := (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)))
      fun x _ ↦ NormedSpace.exp_analytic x
  have hPu : ContDiffOn ℝ r (fun y ↦ S.Pu (T.π y)) T.V :=
    (S.contDiff_Pu.of_le hr_top).comp T.contDiff_π fun y hy ↦ T.V_subset_W (T.mapsTo_M₀ y hy).2
  have hlin : ContDiffOn ℝ r
      (fun p : E × E ↦ NormedSpace.exp (T_step • S.A₀ (T.π p.1)) ∘L S.Pu (T.π p.1))
      (gtDomain D) :=
    ((hexp.comp_contDiffOn hA).clm_comp hPu).comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
  exact h1.sub (hlin.clm_apply contDiff_snd.contDiffOn)

end GraphTransformDefs

end PaperLib.Dynamics
