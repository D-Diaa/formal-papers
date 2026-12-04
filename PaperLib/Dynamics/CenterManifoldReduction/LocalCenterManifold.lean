module

public import PaperLib.Dynamics.CenterManifoldReduction.SpectralSplitting
public import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.CenterDuhamel
public import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.HyperbolicGreen
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Lyapunov--Perron Center Manifolds, Local Radial Cutoff, and Scalar Heteroclinic Orbits

Global and local Lipschitz center manifold reduction on Banach spaces `Ec × Eh` under standard
Lean axioms, together with scalar autonomous heteroclinic connections and witnesses.

## Main declarations

* `Dynamics.MemExpWeighted.of_bounded`, `Dynamics.ExpWeightedMap.compLipschitz'`,
  `Dynamics.ExpWeightedMap.lipschitzWith_compLipschitz`: bounded curves and Nemytskii lift.
* `Dynamics.lyapunovPerronCenterMap`, `Dynamics.contractingWith_lyapunovPerronCenterMap`,
  `Dynamics.globalCenterOrbit`, `Dynamics.globalCenterOrbit_def`,
  `Dynamics.globalCenterGraphMap`, `Dynamics.globalCenterGraphMap_def`,
  `Dynamics.hasDerivAt_coupledVectorField_iff_eq_globalCenterOrbit`,
  `Dynamics.hasDerivAt_coupledVectorField_of_hasDerivAt_reducedVectorField`,
  `Dynamics.hasFDerivAt_globalCenterGraphMap_zero`: global center manifold, lifting, and tangency.
* `Dynamics.exists_localCenterManifold`: local Lipschitz tangent center manifold via cutoff.
* `Dynamics.exists_heteroclinic_of_pos_on_Ioo`, `Dynamics.exists_heteroclinic_of_neg_on_Ioo`,
  `Dynamics.exists_planar_center_heteroclinic`,
  `Dynamics.not_exists_heteroclinic_of_eq_zero_mem_Ioo`: heteroclinic connections and witnesses.
-/

namespace Dynamics
open Filter MeasureTheory Metric Set Topology
open scoped NNReal
/-! ### Part 1: Bounded curves and Lipschitz Nemytskii composition on `ExpWeightedMap` -/
/-- Every continuous uniformly bounded curve belongs to `MemExpWeighted η` whenever `0 ≤ η`. -/
public theorem MemExpWeighted.of_bounded {X : Type*} [SeminormedAddCommGroup X] {η : ℝ}
    (hη : 0 ≤ η) {γ : ℝ → X} (hcont : Continuous γ) (hbdd : ∃ C : ℝ, ∀ t : ℝ, ‖γ t‖ ≤ C) :
    MemExpWeighted η γ := let ⟨C, hC⟩ := hbdd
  ⟨hcont, C, fun t ↦ (mul_le_mul (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])) (hC t)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul C)⟩

namespace ExpWeightedMap
section Nemytskii
variable {η : ℝ} {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- Every `ExpWeightedMap η X` is nonempty, witnessed by the zero curve. -/
instance instNonempty : Nonempty (ExpWeightedMap η X) := ⟨0⟩

/-- Pointwise weighted norm bound `e^{-η |t|} ‖f (z t)‖ ≤ L * ‖z‖ + ‖f 0‖` for `0 ≤ η`. -/
theorem exp_neg_mul_norm_comp_le (hη : 0 ≤ η) {L : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith L f) (z : ExpWeightedMap η X) (t : ℝ) :
    Real.exp (-η * |t|) * ‖f (z t)‖ ≤ (L : ℝ) * ‖z‖ + ‖f 0‖ := by
  have hd : ‖f (z t) - f 0‖ ≤ (L : ℝ) * ‖z t‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul (z t) 0
  have hfn : ‖f (z t)‖ ≤ (L : ℝ) * ‖z t‖ + ‖f 0‖ := by linarith [norm_sub_norm_le (f (z t)) (f 0)]
  have hexp1 : Real.exp (-η * |t|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
  linarith [mul_le_mul_of_nonneg_left hfn (Real.exp_nonneg (-η * |t|)),
    mul_le_mul_of_nonneg_left (exp_neg_mul_norm_apply_le z t) L.coe_nonneg,
    mul_le_mul_of_nonneg_right hexp1 (norm_nonneg (f 0))]

/-- Nonlinear Nemytskii composition `z ↦ f ∘ z` on `ExpWeightedMap η` for `0 ≤ η`. -/
noncomputable def compLipschitz' (hη : 0 ≤ η) {L : ℝ≥0} {f : X → Y} (hf : LipschitzWith L f)
    (z : ExpWeightedMap η X) : ExpWeightedMap η Y :=
  mkOfBound (fun t ↦ f (z t)) (hf.continuous.comp (map_continuous z))
    ((L : ℝ) * ‖z‖ + ‖f 0‖) (exp_neg_mul_norm_comp_le hη hf z)

/-- Definitional expansion of `Dynamics.ExpWeightedMap.compLipschitz`. -/
private theorem compLipschitz_def (hη : 0 ≤ η) {L : ℝ≥0} {f : X → Y} (hf : LipschitzWith L f)
    (z : ExpWeightedMap η X) : compLipschitz' hη hf z = mkOfBound (fun t ↦ f (z t))
      (hf.continuous.comp (map_continuous z)) ((L : ℝ) * ‖z‖ + ‖f 0‖)
      (exp_neg_mul_norm_comp_le hη hf z) := rfl

/-- Pointwise evaluation of `Dynamics.ExpWeightedMap.compLipschitz`. -/
@[simp, grind =] theorem compLipschitz_apply' (hη : 0 ≤ η) {L : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith L f) (z : ExpWeightedMap η X) (t : ℝ) :
    compLipschitz' hη hf z t = f (z t) := rfl

/-- Global `LipschitzWith L` bound for `Dynamics.ExpWeightedMap.compLipschitz`. -/
theorem lipschitzWith_compLipschitz (hη : 0 ≤ η) {L : ℝ≥0} {f : X → Y} (hf : LipschitzWith L f) :
    LipschitzWith L (compLipschitz' (X := X) (Y := Y) hη hf) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ dist_le.2 fun t ↦
    ((mul_le_mul_of_nonneg_left (hf.dist_le_mul _ _) (Real.exp_nonneg _)).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_left (dist_le.1 le_rfl t) L.coe_nonneg)
end Nemytskii
end ExpWeightedMap
/-! ### Part 2: Global Lipschitz Lyapunov--Perron center manifold -/
section GlobalCenterManifold
variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [CompleteSpace Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh] [CompleteSpace Eh]
section OperatorAndContraction
variable (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh) (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh)
  {Kc Kh γ η α : ℝ} {Lc Lh : ℝ≥0} (hKc : 0 ≤ Kc)
  (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|)) (hKh : 0 ≤ Kh)
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
  (hγ : 0 ≤ γ) (hγη : γ < η) (hηα : η < α) (hfc : LipschitzWith Lc fc) (hfh : LipschitzWith Lh fh)

/-- The coupled Lyapunov--Perron operator on `C_η(ℝ, Ec × Eh)` for center initial state `ξ`. -/
noncomputable def lyapunovPerronCenterMap (ξ : Ec)
    (z : ExpWeightedMap η (Ec × Eh)) : ExpWeightedMap η (Ec × Eh) :=
  (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh).symm
    (centerHomogeneousCLM Ac hKc hc hγη.le ξ +
      centerDuhamelCLM Ac hKc hc hγη (ExpWeightedMap.compLipschitz' (hγ.trans_lt hγη).le hfc z),
     hyperbolicGreenCLM Ah Ps hKh hs hu (hγ.trans_lt hγη).le hηα
      (ExpWeightedMap.compLipschitz' (hγ.trans_lt hγη).le hfh z))

variable {Ac Ah Ps fc fh}
local notation "lpMap" =>
  lyapunovPerronCenterMap Ac Ah Ps fc fh hKc hc hKh hs hu hγ hγη hηα hfc hfh

/-- Definitional expansion of `Dynamics.lyapunovPerronCenterMap`. -/
theorem lyapunovPerronCenterMap_def (ξ : Ec) (z : ExpWeightedMap η (Ec × Eh)) :
    lpMap ξ z = (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh).symm
      (centerHomogeneousCLM Ac hKc hc hγη.le ξ +
        centerDuhamelCLM Ac hKc hc hγη (ExpWeightedMap.compLipschitz' (hγ.trans_lt hγη).le hfc z),
       hyperbolicGreenCLM Ah Ps hKh hs hu (hγ.trans_lt hγη).le hηα
        (ExpWeightedMap.compLipschitz' (hγ.trans_lt hγη).le hfh z)) := rfl

/-- Pointwise evaluation of `Dynamics.lyapunovPerronCenterMap`. -/
@[simp, grind =] theorem lyapunovPerronCenterMap_apply (ξ : Ec)
    (z : ExpWeightedMap η (Ec × Eh)) (t : ℝ) :
    lpMap ξ z t = (NormedSpace.exp (t • Ac) ξ + centerDuhamelIntegral Ac (fun s ↦ fc (z s)) t,
      hyperbolicGreenIntegral Ah Ps (fun s ↦ fh (z s)) t) := rfl

/-- `lyapunovPerronCenterMap` is a strict contraction when
`max (Kc * Lc / (η - γ)) (2 * Kh * Lh / (α - η)) < 1`. -/
theorem contractingWith_lyapunovPerronCenterMap
    (hsmall : max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)) < 1) (ξ : Ec) :
    ContractingWith ⟨max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)),
      le_max_of_le_left (div_nonneg (mul_nonneg hKc Lc.coe_nonneg) (sub_pos.2 hγη).le)⟩
      (lpMap ξ) := by
  have hη : 0 ≤ η := (hγ.trans_lt hγη).le
  refine ⟨Subtype.mk_lt_mk.2 hsmall, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  change dist (lpMap ξ z₁) (lpMap ξ z₂) ≤
    max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)) * dist z₁ z₂
  rw [lyapunovPerronCenterMap_def, lyapunovPerronCenterMap_def,
    (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh).symm.dist_map, Prod.dist_eq,
    max_mul_of_nonneg _ _ dist_nonneg]; refine max_le_max ?_ ?_
  · rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
    have hop := ContinuousLinearMap.le_opNorm (centerDuhamelCLM Ac hKc hc hγη)
      (ExpWeightedMap.compLipschitz' hη hfc z₁ - ExpWeightedMap.compLipschitz' hη hfc z₂)
    rw [← dist_eq_norm] at hop
    exact (hop.trans (mul_le_mul (norm_centerDuhamelCLM_le Ac hKc hc hγη)
      ((ExpWeightedMap.lipschitzWith_compLipschitz hη hfc).dist_le_mul z₁ z₂)
      dist_nonneg (div_nonneg hKc (sub_pos.2 hγη).le))).trans_eq (by ring)
  · rw [dist_eq_norm, ← map_sub]
    have hop := ContinuousLinearMap.le_opNorm (hyperbolicGreenCLM Ah Ps hKh hs hu hη hηα)
      (ExpWeightedMap.compLipschitz' hη hfh z₁ - ExpWeightedMap.compLipschitz' hη hfh z₂)
    rw [← dist_eq_norm] at hop
    exact (hop.trans (mul_le_mul (norm_hyperbolicGreenCLM_le Ah Ps hKh hs hu hη hηα)
      ((ExpWeightedMap.lipschitzWith_compLipschitz hη hfh).dist_le_mul z₁ z₂)
      dist_nonneg (div_nonneg (by linarith) (sub_pos.2 hηα).le))).trans_eq (by ring)

section FixedPointAndGraph
variable (Ac Ah Ps fc fh)
  (hsmall : max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)) < 1)
include hsmall

/-- Unique global weighted center orbit in `C_η(ℝ, Ec × Eh)` with center initial state `ξ`. -/
noncomputable def globalCenterOrbit (ξ : Ec) : ExpWeightedMap η (Ec × Eh) :=
  ContractingWith.fixedPoint _
    (contractingWith_lyapunovPerronCenterMap hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall ξ)

/-- Global center manifold graph map `Ec → Eh`, evaluating `(globalCenterOrbit ... ξ 0).2`. -/
noncomputable def globalCenterGraphMap (ξ : Ec) : Eh :=
  (globalCenterOrbit Ac Ah Ps fc fh hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall ξ 0).2

variable {Ac Ah Ps fc fh}
local notation "cOrbit" =>
  globalCenterOrbit Ac Ah Ps fc fh hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall
local notation "cGraph" =>
  globalCenterGraphMap Ac Ah Ps fc fh hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall

/-- Definitional expansion of `Dynamics.globalCenterOrbit`. -/
theorem globalCenterOrbit_def (ξ : Ec) : cOrbit ξ = ContractingWith.fixedPoint _
    (contractingWith_lyapunovPerronCenterMap hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall ξ) := rfl

/-- Definitional expansion of `Dynamics.globalCenterGraphMap`. -/
theorem globalCenterGraphMap_def (ξ : Ec) : cGraph ξ = (cOrbit ξ 0).2 := rfl

private theorem eq_globalCenterOrbit_of_isFixedPt {ξ : Ec} {z : ExpWeightedMap η (Ec × Eh)}
    (hz : Function.IsFixedPt (lpMap ξ) z) : z = cOrbit ξ :=
  (contractingWith_lyapunovPerronCenterMap hKc hc hKh hs hu hγ hγη hηα hfc hfh
    hsmall ξ).fixedPoint_unique hz

/-- Pointwise integral identity satisfied by `Dynamics.globalCenterOrbit`. -/
theorem globalCenterOrbit_apply (ξ : Ec) (t : ℝ) : cOrbit ξ t =
    (NormedSpace.exp (t • Ac) ξ + centerDuhamelIntegral Ac (fun s ↦ fc (cOrbit ξ s)) t,
      hyperbolicGreenIntegral Ah Ps (fun s ↦ fh (cOrbit ξ s)) t) := by
  conv_lhs => rw [globalCenterOrbit_def, ← (contractingWith_lyapunovPerronCenterMap hKc hc hKh
    hs hu hγ hγη hηα hfc hfh hsmall ξ).fixedPoint_isFixedPt.eq]
  rfl

/-- First coordinate of `globalCenterOrbit ... ξ` at `t = 0` equals `ξ`. -/
@[simp, grind =] theorem globalCenterOrbit_zero_fst (ξ : Ec) : (cOrbit ξ 0).1 = ξ := by
  rw [globalCenterOrbit_apply]; simp

/-- Second coordinate of `globalCenterOrbit ... ξ` at `0` equals `globalCenterGraphMap ... ξ`. -/
@[simp, grind =] theorem globalCenterOrbit_zero_snd (ξ : Ec) : (cOrbit ξ 0).2 = cGraph ξ := rfl

/-- Global `LipschitzWith` bound for `ξ ↦ globalCenterOrbit ... ξ` into `C_η(ℝ, Ec × Eh)`. -/
theorem lipschitzWith_globalCenterOrbit :
    LipschitzWith ⟨Kc / (1 - max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η))),
      div_nonneg hKc (sub_pos.2 hsmall).le⟩ cOrbit := by
  refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
  have hc₁ := contractingWith_lyapunovPerronCenterMap (Ac := Ac) (Ah := Ah) (Ps := Ps) (fc := fc)
    (fh := fh) hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall ξ₁
  have hc₂ := contractingWith_lyapunovPerronCenterMap (Ac := Ac) (Ah := Ah) (Ps := Ps) (fc := fc)
    (fh := fh) hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall ξ₂
  refine (hc₁.fixedPoint_lipschitz_in_map hc₂ fun z ↦ ?_).trans_eq
    (div_mul_eq_mul_div₀ _ _ _).symm
  rw [lyapunovPerronCenterMap_def, lyapunovPerronCenterMap_def,
    (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh).symm.dist_map, Prod.dist_eq, dist_self,
    dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub, max_eq_left (norm_nonneg _), dist_eq_norm]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_centerHomogeneousCLM_le Ac hKc hc hγη.le) (norm_nonneg _))

/-- Global `LipschitzWith` bound for `Dynamics.globalCenterGraphMap`, vanishing with `Lh`. -/
theorem lipschitzWith_globalCenterGraphMap :
    LipschitzWith ⟨(2 * Kh * (Lh : ℝ) / (α - η)) *
      (Kc / (1 - max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)))),
      mul_nonneg (div_nonneg (mul_nonneg (by linarith) Lh.coe_nonneg) (sub_pos.2 hηα).le)
        (div_nonneg hKc (sub_pos.2 hsmall).le)⟩ cGraph := by
  have hη : 0 ≤ η := (hγ.trans_lt hγη).le; refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
  have hg (ξ : Ec) : cGraph ξ = hyperbolicGreenCLM Ah Ps hKh hs hu hη hηα
      (ExpWeightedMap.compLipschitz' hη hfh (cOrbit ξ)) 0 := by
    rw [globalCenterGraphMap_def, globalCenterOrbit_apply]; rfl
  rw [hg ξ₁, hg ξ₂, dist_eq_norm, ← ExpWeightedMap.sub_apply, ← map_sub]
  have hop := ContinuousLinearMap.le_opNorm (hyperbolicGreenCLM Ah Ps hKh hs hu hη hηα)
    (ExpWeightedMap.compLipschitz' hη hfh (cOrbit ξ₁) -
      ExpWeightedMap.compLipschitz' hη hfh (cOrbit ξ₂)); rw [← dist_eq_norm] at hop
  have hm := mul_le_mul (norm_hyperbolicGreenCLM_le Ah Ps hKh hs hu hη hηα)
    ((ExpWeightedMap.lipschitzWith_compLipschitz hη hfh).dist_le_mul (cOrbit ξ₁) (cOrbit ξ₂))
    dist_nonneg (div_nonneg (by linarith) (sub_pos.2 hηα).le)
  have h1 := (((ExpWeightedMap.norm_apply_zero_le _).trans (hop.trans hm)).trans_eq (by ring) :
    _ ≤ (2 * Kh * (Lh : ℝ) / (α - η)) * dist (cOrbit ξ₁) (cOrbit ξ₂))
  have h2 := (lipschitzWith_globalCenterOrbit (Ac := Ac) (Ah := Ah) (Ps := Ps) (fc := fc)
    (fh := fh) hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall).dist_le_mul ξ₁ ξ₂
  exact (h1.trans (mul_le_mul_of_nonneg_left h2
    (div_nonneg (mul_nonneg (by linarith) Lh.coe_nonneg) (sub_pos.2 hηα).le))).trans_eq
    (mul_assoc _ _ _).symm

/-- Every `globalCenterOrbit ... ξ` solves `z' = coupledVectorField Ac Ah fc fh z` on `ℝ`. -/
theorem hasDerivAt_globalCenterOrbit (ξ : Ec) (t : ℝ) : HasDerivAt
    (fun s ↦ (cOrbit ξ s : Ec × Eh)) (coupledVectorField Ac Ah fc fh (cOrbit ξ t)) t := by
  have hη : 0 ≤ η := (hγ.trans_lt hγη).le
  have hfp : lpMap ξ (cOrbit ξ) = cOrbit ξ := (contractingWith_lyapunovPerronCenterMap hKc hc
    hKh hs hu hγ hγη hηα hfc hfh hsmall ξ).fixedPoint_isFixedPt.eq
  have hfst_eq : (fun s ↦ (cOrbit ξ s).1) = ⇑(centerHomogeneousCLM Ac hKc hc hγη.le ξ +
      centerDuhamelCLM Ac hKc hc hγη (ExpWeightedMap.compLipschitz' hη hfc (cOrbit ξ))) :=
    funext fun s ↦ congrArg (fun w : ExpWeightedMap η (Ec × Eh) ↦ (w s).1) hfp.symm
  have hsnd_eq : (fun s ↦ (cOrbit ξ s).2) = ⇑(hyperbolicGreenCLM Ah Ps hKh hs hu hη hηα
      (ExpWeightedMap.compLipschitz' hη hfh (cOrbit ξ))) :=
    funext fun s ↦ congrArg (fun w : ExpWeightedMap η (Ec × Eh) ↦ (w s).2) hfp.symm
  have hfst : HasDerivAt (fun s ↦ (cOrbit ξ s).1) (Ac (cOrbit ξ t).1 + fc (cOrbit ξ t)) t := by
    rw [hfst_eq]; refine ((hasDerivAt_centerHomogeneousCLM Ac hKc hc hγη.le ξ t).add
      (hasDerivAt_centerDuhamelCLM Ac hKc hc hγη
        (ExpWeightedMap.compLipschitz' hη hfc (cOrbit ξ)) t)).congr_deriv ?_
    have hzt := congrFun hfst_eq t
    simp only [ExpWeightedMap.add_apply, ExpWeightedMap.compLipschitz_apply'] at hzt ⊢
    rw [hzt, map_add, add_assoc]
  have hsnd : HasDerivAt (fun s ↦ (cOrbit ξ s).2) (Ah (cOrbit ξ t).2 + fh (cOrbit ξ t)) t := by
    rw [hsnd_eq]; exact (hasDerivAt_hyperbolicGreenCLM Ah Ps hKh hs hu hη hηα
      (ExpWeightedMap.compLipschitz' hη hfh (cOrbit ξ)) t).congr_deriv
      (by rw [congrFun hsnd_eq t]; rfl)
  exact hfst.prodMk hsnd

/-- Every `globalCenterOrbit ... ξ` is a global integral curve of `coupledVectorField`. -/
theorem isIntegralCurve_globalCenterOrbit (ξ : Ec) :
    IsIntegralCurve (fun s ↦ (cOrbit ξ s : Ec × Eh)) (fun _ ↦ coupledVectorField Ac Ah fc fh) :=
  hasDerivAt_globalCenterOrbit hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall ξ

section WeightedInvariance
variable (hcomm : Commute Ah Ps)
include hcomm

/-- **Weighted-orbit characterization**: a curve `z : ℝ → Ec × Eh` in `MemExpWeighted η` solves
`z' = coupledVectorField Ac Ah fc fh z` iff it equals `globalCenterOrbit ... (z 0).1`. -/
theorem hasDerivAt_coupledVectorField_iff_eq_globalCenterOrbit {z : ℝ → Ec × Eh}
    (hz_mem : MemExpWeighted η z) :
    (∀ t : ℝ, HasDerivAt z (coupledVectorField Ac Ah fc fh (z t)) t) ↔
      ∀ t : ℝ, z t = cOrbit (z 0).1 t := by
  have hη : 0 ≤ η := (hγ.trans_lt hγη).le
  refine ⟨fun hz_ode ↦ ?_, fun hz_eq t ↦ funext hz_eq ▸
    hasDerivAt_globalCenterOrbit hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall (z 0).1 t⟩
  let Z : ExpWeightedMap η (Ec × Eh) := ⟨z, hz_mem.1, hz_mem.2⟩
  let UV := ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh Z
  have hU := (eq_centerHomogeneousCLM_add_centerDuhamelCLM_iff Ac hKc hc hγη
    (ExpWeightedMap.compLipschitz' hη hfc Z) UV.1 (z 0).1).1
    ⟨rfl, fun t ↦ (ContinuousLinearMap.fst ℝ Ec Eh).hasFDerivAt.comp_hasDerivAt t (hz_ode t)⟩
  have hV := (eq_hyperbolicGreenCLM_iff Ah Ps hKh hs hu hcomm hη hηα
    (ExpWeightedMap.compLipschitz' hη hfh Z) UV.2).1
    fun t ↦ (ContinuousLinearMap.snd ℝ Ec Eh).hasFDerivAt.comp_hasDerivAt t (hz_ode t)
  have hZ : Z = cOrbit (z 0).1 := eq_globalCenterOrbit_of_isFixedPt hKc hc hKh hs hu hγ hγη hηα
    hfc hfh hsmall (by rw [Function.IsFixedPt, lyapunovPerronCenterMap_def, ← hU, ← hV,
      Prod.mk.eta, LinearIsometryEquiv.symm_apply_apply])
  exact fun t ↦ congrArg (fun w : ExpWeightedMap η (Ec × Eh) ↦ w t) hZ

/-- **Global flow invariance**: every point on `globalCenterOrbit` lies on the center graph. -/
theorem globalCenterOrbit_snd (ξ : Ec) (t : ℝ) : (cOrbit ξ t).2 = cGraph (cOrbit ξ t).1 := by
  have hW_mem := (ExpWeightedMap.timeShift (hγ.trans_lt hγη).le t (cOrbit ξ)).memExpWeighted
  have h0 := (hasDerivAt_coupledVectorField_iff_eq_globalCenterOrbit hKc hc hKh hs hu hγ hγη hηα
    hfc hfh hsmall hcomm hW_mem).1 (fun s ↦
      ((hasDerivAt_globalCenterOrbit (Ac := Ac) (Ah := Ah) (Ps := Ps) (fc := fc) (fh := fh)
        hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall ξ (s + t)).scomp s
        ((hasDerivAt_id s).add_const t)).congr_deriv (one_smul ℝ _)) 0
  change cOrbit ξ (0 + t) = cOrbit (cOrbit ξ (0 + t)).1 0 at h0
  rw [zero_add] at h0; exact congrArg Prod.snd h0

/-- Membership of `globalCenterOrbit ... ξ t` in `centerGraph (globalCenterGraphMap ...)`. -/
theorem globalCenterOrbit_mem_centerGraph (ξ : Ec) (t : ℝ) : cOrbit ξ t ∈ centerGraph cGraph :=
  globalCenterOrbit_snd hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall hcomm ξ t

/-- The center projection `t ↦ (globalCenterOrbit ... ξ t).1` solves the reduced ODE on `Ec`. -/
theorem hasDerivAt_globalCenterOrbit_fst (ξ : Ec) (t : ℝ) :
    HasDerivAt (fun s ↦ (cOrbit ξ s).1) (reducedVectorField Ac fc cGraph (cOrbit ξ t).1) t :=
  isIntegralCurve_reducedVectorField_of_mem_centerGraph
    (isIntegralCurve_globalCenterOrbit hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall ξ)
    (globalCenterOrbit_mem_centerGraph hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall hcomm ξ) t

/-- Every `MemExpWeighted η` solution of `coupledVectorField` lies on `centerGraph` and projects
to a solution of `reducedVectorField`. -/
theorem mem_centerGraph_and_hasDerivAt_of_memExpWeighted {z : ℝ → Ec × Eh}
    (hz_mem : MemExpWeighted η z)
    (hz_ode : ∀ t : ℝ, HasDerivAt z (coupledVectorField Ac Ah fc fh (z t)) t) :
    (∀ t : ℝ, z t ∈ centerGraph cGraph) ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ (z s).1) (reducedVectorField Ac fc cGraph (z t).1) t := by
  rw [funext ((hasDerivAt_coupledVectorField_iff_eq_globalCenterOrbit hKc hc hKh hs hu hγ hγη hηα
    hfc hfh hsmall hcomm hz_mem).1 hz_ode)]
  exact ⟨globalCenterOrbit_mem_centerGraph hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall hcomm _,
    hasDerivAt_globalCenterOrbit_fst hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall hcomm _⟩

/-- Uniqueness of reduced solutions: any global solution `u` of `reducedVectorField` equals
`(globalCenterOrbit ... (u 0)).1`. -/
theorem eq_globalCenterOrbit_fst_of_hasDerivAt_reducedVectorField {u : ℝ → Ec}
    (hu_ode : ∀ t : ℝ, HasDerivAt u (reducedVectorField Ac fc cGraph (u t)) t) (t : ℝ) :
    u t = (cOrbit (u 0) t).1 := by
  have hlip_red := lipschitzWith_reducedVectorField Ac hfc (lipschitzWith_globalCenterGraphMap
    (Ac := Ac) (Ah := Ah) (Ps := Ps) (fc := fc) (fh := fh) hKc hc hKh hs hu hγ hγη hηα
    hfc hfh hsmall)
  have hu_sol := ODE.eq_globalSolution (reducedVectorField Ac fc cGraph) hlip_red hu_ode
  have hz_sol := ODE.eq_globalSolution (reducedVectorField Ac fc cGraph) hlip_red
    (hasDerivAt_globalCenterOrbit_fst hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall hcomm (u 0))
  rw [globalCenterOrbit_zero_fst] at hz_sol; exact congrFun (hu_sol.trans hz_sol.symm) t

/-- **Non-`C¹` global trajectory lifting**: every global solution `u : ℝ → Ec` of the reduced ODE
lifts via `(u t, globalCenterGraphMap ... (u t))` to a differentiable global solution of
`coupledVectorField` without requiring differentiability of `globalCenterGraphMap`. -/
theorem hasDerivAt_coupledVectorField_of_hasDerivAt_reducedVectorField {u : ℝ → Ec}
    (hu_ode : ∀ t : ℝ, HasDerivAt u (reducedVectorField Ac fc cGraph (u t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ (u s, cGraph (u s)))
      (coupledVectorField Ac Ah fc fh (u t, cGraph (u t))) t := by
  have hlift : (fun s ↦ (u s, cGraph (u s))) = fun s ↦ (cOrbit (u 0) s : Ec × Eh) := funext
    fun s ↦ by
      have hs1 := eq_globalCenterOrbit_fst_of_hasDerivAt_reducedVectorField hKc hc hKh hs hu hγ
        hγη hηα hfc hfh hsmall hcomm hu_ode s
      exact Prod.ext hs1 (hs1 ▸ (globalCenterOrbit_snd hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall
        hcomm (u 0) s).symm)
  rw [hlift, congrFun hlift t]
  exact hasDerivAt_globalCenterOrbit hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall (u 0) t

/-- **Equilibrium characterization**: `z₀` is an equilibrium of `coupledVectorField` iff
`z₀ ∈ centerGraph (globalCenterGraphMap ...)` and `z₀.1` is a reduced equilibrium. -/
theorem coupledVectorField_eq_zero_iff_mem_centerGraph (z₀ : Ec × Eh) :
    coupledVectorField Ac Ah fc fh z₀ = 0 ↔
      z₀ ∈ centerGraph cGraph ∧ reducedVectorField Ac fc cGraph z₀.1 = 0 := by
  refine ⟨fun hz0 ↦ ?_, fun ⟨hgraph, hred0⟩ ↦ ?_⟩
  · have hcap := mem_centerGraph_and_hasDerivAt_of_memExpWeighted hKc hc hKh hs hu hγ hγη hηα
      hfc hfh hsmall hcomm (MemExpWeighted.of_bounded (hγ.trans_lt hγη).le continuous_const
        ⟨‖z₀‖, fun _ ↦ le_rfl⟩) fun t ↦ hz0 ▸ hasDerivAt_const t z₀
    exact ⟨hcap.1 0, (hcap.2 0).unique (hasDerivAt_const 0 z₀.1)⟩
  · have hlift := hasDerivAt_coupledVectorField_of_hasDerivAt_reducedVectorField hKc hc hKh hs hu
      hγ hγη hηα hfc hfh hsmall hcomm (u := fun _ ↦ z₀.1)
      (fun t ↦ hred0 ▸ hasDerivAt_const t z₀.1) 0
    rw [show (z₀.1, cGraph z₀.1) = z₀ from Prod.ext rfl hgraph.symm] at hlift
    exact hlift.unique (hasDerivAt_const 0 z₀)
end WeightedInvariance

section OriginPinningAndTangency
/-- When `fc 0 = 0` and `fh 0 = 0`, the zero curve is the unique weighted center orbit at `0`. -/
theorem globalCenterOrbit_zero_of_apply_zero (hfc0 : fc 0 = 0) (hfh0 : fh 0 = 0) : cOrbit 0 = 0 :=
  (eq_globalCenterOrbit_of_isFixedPt hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall <| by
    ext t <;> simp [hfc0, hfh0, centerDuhamelIntegral_def, hyperbolicGreenIntegral_def]).symm

/-- When `fc 0 = 0` and `fh 0 = 0`, `globalCenterGraphMap` vanishes at `0`. -/
theorem globalCenterGraphMap_zero_of_apply_zero (hfc0 : fc 0 = 0) (hfh0 : fh 0 = 0) :
    cGraph 0 = 0 :=
  congrArg (fun z : ExpWeightedMap η (Ec × Eh) ↦ (z 0).2)
    (globalCenterOrbit_zero_of_apply_zero hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall hfc0 hfh0)

/-- **Origin tangency of the global center manifold**: when `fc 0 = 0`, `fh 0 = 0`, and
`HasFDerivAt fh 0 0`, `globalCenterGraphMap` has zero Fréchet derivative at `0`, proved by
splitting `hyperbolicGreenIntegral` at `t = 0` into `|s| ≤ T` and `|s| > T`. -/
theorem hasFDerivAt_globalCenterGraphMap_zero (hfc0 : fc 0 = 0) (hfh0 : fh 0 = 0)
    (hfh' : HasFDerivAt fh (0 : (Ec × Eh) →L[ℝ] Eh) 0) :
    HasFDerivAt cGraph (0 : Ec →L[ℝ] Eh) 0 := by
  have hη : 0 ≤ η := (hγ.trans_lt hγη).le; have hαη : 0 < α - η := sub_pos.2 hηα
  have hh0 := globalCenterGraphMap_zero_of_apply_zero (Ac := Ac) (Ah := Ah) (Ps := Ps) (fc := fc)
    (fh := fh) hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall hfc0 hfh0
  have hz0 := globalCenterOrbit_zero_of_apply_zero (Ac := Ac) (Ah := Ah) (Ps := Ps) (fc := fc)
    (fh := fh) hKc hc hKh hs hu hγ hγη hηα hfc hfh hsmall hfc0 hfh0
  set B : ℝ := Kc / (1 - max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)))
  have hB0 : 0 ≤ B := div_nonneg hKc (sub_pos.2 hsmall).le
  have hz_norm (ξ : Ec) : ‖cOrbit ξ‖ ≤ B * ‖ξ‖ := by
    have hd : dist (cOrbit ξ) (cOrbit 0) ≤ B * dist ξ 0 := (lipschitzWith_globalCenterOrbit
      (Ac := Ac) (Ah := Ah) (Ps := Ps) (fc := fc) (fh := fh) hKc hc hKh hs hu hγ hγη hηα
      hfc hfh hsmall).dist_le_mul ξ 0
    simpa [hz0, dist_zero_right] using hd
  have hfh_little : fh =o[𝓝 (0 : Ec × Eh)] fun w ↦ w := by simpa [hfh0] using hfh'.isLittleO
  suffices cGraph =o[𝓝 (0 : Ec)] fun ξ ↦ ξ from
    HasFDerivAt.of_isLittleO (by simpa only [hh0, sub_zero, zero_apply] using this)
  refine Asymptotics.isLittleO_iff.2 fun c hc_pos ↦ ?_
  set η' : ℝ := (η + α) / 2; have hηη' : 0 < η' - η := by dsimp only [η']; linarith
  set Ct : ℝ := 2 * Kh * (Lh : ℝ) * B / (α - η')
  have htail_lim : Tendsto (fun T : ℝ ↦ Ct * Real.exp (-((η' - η) * T))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hηη')).const_mul Ct
  obtain ⟨T, -, hT_small⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htail_lim.eventually (Iio_mem_nhds (half_pos hc_pos)))).exists
  set δ : ℝ := (c / 2) * (α - η) / (2 * (Kh + 1) * (B + 1)); have hδ_pos : 0 < δ := by positivity
  obtain ⟨r_δ, hr_δ, hfh_δ⟩ := Metric.mem_nhds_iff.1 (hfh_little.def hδ_pos)
  have hscale_pos : 0 < (B + 1) * Real.exp (η * T) := by positivity
  filter_upwards [eventually_norm_sub_lt (0 : Ec) (div_pos hr_δ hscale_pos)] with ξ hξ
  rw [sub_zero] at hξ; set g : ℝ → Eh := fun s ↦ fh (cOrbit ξ s)
  have hg_cont : Continuous g := hfh.continuous.comp (map_continuous (cOrbit ξ))
  have hzs_le (s : ℝ) : ‖cOrbit ξ s‖ ≤ B * ‖ξ‖ * Real.exp (η * |s|) :=
    ((cOrbit ξ).norm_apply_le_exp_mul_norm s).trans
      ((mul_le_mul_of_nonneg_left (hz_norm ξ) (Real.exp_nonneg _)).trans_eq (by ring))
  have hg_lip (s : ℝ) : ‖g s‖ ≤ ((Lh : ℝ) * B * ‖ξ‖) * Real.exp (η * |s|) := by
    have hd := hfh.dist_le_mul (cOrbit ξ s) 0; rw [hfh0, dist_zero_right, dist_zero_right] at hd
    exact (hd.trans (mul_le_mul_of_nonneg_left (hzs_le s) Lh.coe_nonneg)).trans_eq (by ring)
  set S : Set ℝ := Icc (-T) T
  have hcore_bound (s : ℝ) : ‖S.indicator g s‖ ≤ (δ * B * ‖ξ‖) * Real.exp (η * |s|) := by
    by_cases hsS : s ∈ S
    · rw [indicator_of_mem hsS]
      have hexp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.2 hsS) hη)
      have hstep := (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 1)
        (norm_nonneg ξ)) hexp (Real.exp_nonneg _) (by positivity)).trans_eq
        (by ring : (B + 1) * ‖ξ‖ * Real.exp (η * T) = ((B + 1) * Real.exp (η * T)) * ‖ξ‖)
      have hzb : cOrbit ξ s ∈ ball (0 : Ec × Eh) r_δ :=
        mem_ball_zero_iff.2 (((hzs_le s).trans hstep).trans_lt ((lt_div_iff₀' hscale_pos).1 hξ))
      exact ((hfh_δ hzb).trans
        (mul_le_mul_of_nonneg_left (hzs_le s) hδ_pos.le)).trans_eq (by ring)
    · rw [indicator_of_notMem hsS, norm_zero]; positivity
  have htail_bound (s : ℝ) : ‖Sᶜ.indicator g s‖ ≤
      ((Lh : ℝ) * B * Real.exp (-((η' - η) * T)) * ‖ξ‖) * Real.exp (η' * |s|) := by
    by_cases hsS : s ∈ Sᶜ
    · rw [indicator_of_mem hsS]; have hsT : T < |s| := lt_of_not_ge fun hle ↦ hsS (abs_le.1 hle)
      have hexp : Real.exp (η * |s|) ≤ Real.exp (-((η' - η) * T)) * Real.exp (η' * |s|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      exact ((hg_lip s).trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq (by ring)
    · rw [indicator_of_notMem hsS, norm_zero]; positivity
  have hind_int {D : Set ℝ} (hD : MeasurableSet D) (L : ℝ → Eh →L[ℝ] Eh)
      (hint : IntegrableOn (fun s ↦ L s (g s)) D) : (∫ s in D, L s (g s)) =
        (∫ s in D, L s (S.indicator g s)) + ∫ s in D, L s (Sᶜ.indicator g s) := by
    have heq (A : Set ℝ) : (∫ s in D, L s (A.indicator g s)) =
        ∫ s in D, A.indicator (fun s ↦ L s (g s)) s := setIntegral_congr_fun hD fun s _ ↦ by
      by_cases hsA : s ∈ A <;> simp [hsA]
    rw [heq S, heq Sᶜ, ← integral_add (hint.indicator measurableSet_Icc)
      (hint.indicator measurableSet_Icc.compl)]
    exact setIntegral_congr_fun hD fun s _ ↦ by simp
  have hsplit : hyperbolicGreenIntegral Ah Ps g 0 =
      hyperbolicGreenIntegral Ah Ps (S.indicator g) 0 +
        hyperbolicGreenIntegral Ah Ps (Sᶜ.indicator g) 0 := by
    have hs_eq := hind_int (D := Iic (0 : ℝ)) measurableSet_Iic
      (fun s ↦ (NormedSpace.exp ((0 - s) • Ah)).comp Ps)
      (integrableOn_hyperbolicGreen_stable hKh hs hη hηα hg_cont hg_lip 0)
    have hu_eq := hind_int (D := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun s ↦ (NormedSpace.exp ((0 - s) • Ah)).comp (ContinuousLinearMap.id ℝ Eh - Ps))
      (integrableOn_hyperbolicGreen_unstable hKh hu hη hηα hg_cont hg_lip 0)
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply] at hs_eq hu_eq
    rw [hyperbolicGreenIntegral_def, hyperbolicGreenIntegral_def, hyperbolicGreenIntegral_def,
      hs_eq, hu_eq]; abel
  have hn_core := norm_hyperbolicGreenIntegral_le hKh hs hu hη hηα hcore_bound 0
  have hn_tail := norm_hyperbolicGreenIntegral_le hKh hs hu
    (by dsimp only [η']; linarith) (by dsimp only [η']; linarith) htail_bound 0
  rw [abs_zero, mul_zero, Real.exp_zero, mul_one] at hn_core hn_tail
  have hcore_le : 2 * Kh * (δ * B * ‖ξ‖) / (α - η) ≤ (c / 2) * ‖ξ‖ := by
    have hKB : Kh * B ≤ (Kh + 1) * (B + 1) := by nlinarith
    have hg : 2 * ((Kh * B) * δ / (α - η)) * ‖ξ‖ ≤ 2 * ((Kh + 1) * (B + 1) * δ / (α - η)) * ‖ξ‖ :=
      by gcongr
    have heq : 2 * ((Kh + 1) * (B + 1) * δ / (α - η)) = c / 2 := by dsimp only [δ]; field_simp
    exact ((by ring : 2 * Kh * (δ * B * ‖ξ‖) / (α - η) =
      2 * ((Kh * B) * δ / (α - η)) * ‖ξ‖).le.trans hg).trans_eq (by rw [heq])
  have htail_le :
      2 * Kh * ((Lh : ℝ) * B * Real.exp (-((η' - η) * T)) * ‖ξ‖) / (α - η') ≤ (c / 2) * ‖ξ‖ :=
    (by dsimp only [Ct]; ring : 2 * Kh * ((Lh : ℝ) * B * Real.exp (-((η' - η) * T)) * ‖ξ‖) /
      (α - η') = (Ct * Real.exp (-((η' - η) * T))) * ‖ξ‖) ▸
      mul_le_mul_of_nonneg_right hT_small.le (norm_nonneg ξ)
  have hh_eq : cGraph ξ = hyperbolicGreenIntegral Ah Ps g 0 := by
    rw [globalCenterGraphMap_def, globalCenterOrbit_apply]
  rw [hh_eq, hsplit]; exact ((norm_add_le _ _).trans (add_le_add (hn_core.trans hcore_le)
    (hn_tail.trans htail_le))).trans_eq (by ring)
end OriginPinningAndTangency
end FixedPointAndGraph
end OperatorAndContraction

/-! ### Part 3: Local Lipschitz tangent center manifold via radial retraction -/

/-- **Local Lipschitz tangent center manifold via radial cutoff.** For `C¹` nonlinearities `fc`
and `fh` on `U₀ ∈ 𝓝 0` vanishing together with their derivatives at `0`, and any `ε > 0`,
radially retracting `(fc, fh)` to `closedBall 0 r₀ ⊆ U₀` produces an `ε`-Lipschitz center graph
`h : Ec → Eh` tangent to `Ec` at `0` that captures all local equilibria and lifts all reduced
trajectories in `closedBall 0 r₀` to solutions of the unmodified coupled ODE. -/
theorem exists_localCenterManifold (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh) {Kc Kh γ α : ℝ}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hKh : 0 ≤ Kh) (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hcomm : Commute Ah Ps) (hγ : 0 ≤ γ) (hγα : γ < α) {U₀ : Set (Ec × Eh)} (hU₀ : U₀ ∈ 𝓝 0)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    (hfc_diff : ContDiffOn ℝ 1 fc U₀) (hfh_diff : ContDiffOn ℝ 1 fh U₀)
    (hfc0 : fc 0 = 0) (hfh0 : fh 0 = 0)
    (hfc' : HasFDerivAt fc (0 : (Ec × Eh) →L[ℝ] Ec) 0)
    (hfh' : HasFDerivAt fh (0 : (Ec × Eh) →L[ℝ] Eh) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r₀ : ℝ) (h : Ec → Eh) (fc_mod : Ec × Eh → Ec) (Lred : ℝ≥0),
      0 < r₀ ∧ closedBall (0 : Ec × Eh) r₀ ⊆ U₀ ∧
      fc_mod = fc ∘ TauCeti.radialRetraction r₀ ∧
      (∀ z ∈ closedBall (0 : Ec × Eh) r₀, fc_mod z = fc z) ∧
      h 0 = 0 ∧ HasFDerivAt h (0 : Ec →L[ℝ] Eh) 0 ∧ LipschitzWith ⟨ε, hε.le⟩ h ∧
      LipschitzWith Lred (reducedVectorField Ac fc_mod h) ∧
      HasFDerivAt (reducedVectorField Ac fc_mod h) Ac 0 ∧
      (∀ z₀ ∈ closedBall (0 : Ec × Eh) r₀, coupledVectorField Ac Ah fc fh z₀ = 0 ↔
        z₀ ∈ centerGraph h ∧ reducedVectorField Ac fc_mod h z₀.1 = 0) ∧
      (∀ u : ℝ → Ec, (∀ t : ℝ, HasDerivAt u (reducedVectorField Ac fc_mod h (u t)) t) →
        (∀ t : ℝ, (u t, h (u t)) ∈ closedBall (0 : Ec × Eh) r₀) →
        ∀ t : ℝ, HasDerivAt (fun s ↦ (u s, h (u s)))
          (coupledVectorField Ac Ah fc fh (u t, h (u t))) t) := by
  let η : ℝ := (γ + α) / 2; have hγη : γ < η := by dsimp only [η]; linarith
  have hηα : η < α := by dsimp only [η]; linarith
  have hηγ_pos : 0 < η - γ := sub_pos.2 hγη; have hαη_pos : 0 < α - η := sub_pos.2 hηα
  let M : ℝ := max 1 (max ((Kc + 1) / (η - γ))
    (max (2 * (Kh + 1) / (α - η)) (4 * (Kh + 1) * (Kc + 1) / (α - η))))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hδ_pos : 0 < min (1 / 2) ε / (4 * M) := div_pos (lt_min (by norm_num) hε) (by positivity)
  let δ : ℝ≥0 := ⟨min (1 / 2) ε / (4 * M), hδ_pos.le⟩
  have hδ_nn : (0 : ℝ≥0) < δ := Subtype.mk_lt_mk.2 hδ_pos
  obtain ⟨tc, htc, hfc_lip_tc⟩ := ((hfc_diff.contDiffAt hU₀).hasStrictFDerivAt hfc'
    one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt δ (by simpa using hδ_nn)
  obtain ⟨th, hth, hfh_lip_th⟩ := ((hfh_diff.contDiffAt hU₀).hasStrictFDerivAt hfh'
    one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt δ (by simpa using hδ_nn)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    (Metric.nhds_basis_closedBall.mem_iff).1 (Filter.inter_mem hU₀ (Filter.inter_mem htc hth))
  let fc_mod := fc ∘ TauCeti.radialRetraction r₀; let fh_mod := fh ∘ TauCeti.radialRetraction r₀
  have hfc_mod_lip : LipschitzWith (δ * 2) fc_mod :=
    (hfc_lip_tc.mono fun z hz ↦ (hr₀_sub hz).2.1).comp_radialRetraction hr₀_pos.le
  have hfh_mod_lip : LipschitzWith (δ * 2) fh_mod :=
    (hfh_lip_th.mono fun z hz ↦ (hr₀_sub hz).2.2).comp_radialRetraction hr₀_pos.le
  have h2δ_eq : ((δ * 2 : ℝ≥0) : ℝ) = min (1 / 2) ε / (2 * M) := by
    change (min (1 / 2) ε / (4 * M)) * 2 = _; ring
  have hM_mul {A : ℝ} (hAM : A ≤ M) : A * ((δ * 2 : ℝ≥0) : ℝ) ≤ min (1 / 2) ε / 2 :=
    (mul_le_mul hAM h2δ_eq.le (by positivity) hM_pos.le).trans_eq (by field_simp)
  have hqc_half : Kc * ((δ * 2 : ℝ≥0) : ℝ) / (η - γ) ≤ 1 / 2 :=
    ((by rw [div_mul_eq_mul_div]; gcongr; linarith : Kc * ((δ * 2 : ℝ≥0) : ℝ) / (η - γ) ≤
      ((Kc + 1) / (η - γ)) * ((δ * 2 : ℝ≥0) : ℝ)).trans
      (hM_mul ((le_max_left _ _).trans (le_max_right _ _)))).trans
      (by linarith [min_le_left (1 / 2) ε])
  have hqh_half : 2 * Kh * ((δ * 2 : ℝ≥0) : ℝ) / (α - η) ≤ 1 / 2 :=
    ((by rw [div_mul_eq_mul_div]; gcongr; linarith : 2 * Kh * ((δ * 2 : ℝ≥0) : ℝ) / (α - η) ≤
      (2 * (Kh + 1) / (α - η)) * ((δ * 2 : ℝ≥0) : ℝ)).trans
      (hM_mul (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))).trans
      (by linarith [min_le_left (1 / 2) ε])
  have hq_half := max_le hqc_half hqh_half; have hsmall : max (Kc * ((δ * 2 : ℝ≥0) : ℝ) / (η - γ))
      (2 * Kh * ((δ * 2 : ℝ≥0) : ℝ) / (α - η)) < 1 := by linarith
  let h := globalCenterGraphMap Ac Ah Ps fc_mod fh_mod hKc hc hKh hs hu hγ hγη hηα
    hfc_mod_lip hfh_mod_lip hsmall
  have hfc_mod0 : fc_mod 0 = 0 := by simp [fc_mod, hfc0]
  have hfh_mod0 : fh_mod 0 = 0 := by simp [fh_mod, hfh0]
  have hretract_id :=
    TauCeti.radialRetraction_eventuallyEq_id (by simpa using hr₀_pos : ‖(0 : Ec × Eh)‖ < r₀)
  have hfc_mod' := hfc'.congr_of_eventuallyEq (by simpa [fc_mod] using hretract_id.fun_comp fc)
  have hfh_mod' := hfh'.congr_of_eventuallyEq (by simpa [fh_mod] using hretract_id.fun_comp fh)
  have hh0 : h 0 = 0 := globalCenterGraphMap_zero_of_apply_zero hKc hc hKh hs hu hγ hγη hηα
    hfc_mod_lip hfh_mod_lip hsmall hfc_mod0 hfh_mod0
  have hh' : HasFDerivAt h (0 : Ec →L[ℝ] Eh) 0 := hasFDerivAt_globalCenterGraphMap_zero hKc hc
    hKh hs hu hγ hγη hηα hfc_mod_lip hfh_mod_lip hsmall hfc_mod0 hfh_mod0 hfh_mod'
  have hh_lip : LipschitzWith ⟨ε, hε.le⟩ h := by
    refine (lipschitzWith_globalCenterGraphMap hKc hc hKh hs hu hγ hγη hηα hfc_mod_lip hfh_mod_lip
      hsmall).weaken (Subtype.mk_le_mk.2 ?_)
    let q := max (Kc * ((δ * 2 : ℝ≥0) : ℝ) / (η - γ)) (2 * Kh * ((δ * 2 : ℝ≥0) : ℝ) / (α - η))
    have hKc_div : Kc / (1 - q) ≤ 2 * (Kc + 1) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    exact (((mul_le_mul (by gcongr; linarith : 2 * Kh * ((δ * 2 : ℝ≥0) : ℝ) / (α - η) ≤
        2 * (Kh + 1) * ((δ * 2 : ℝ≥0) : ℝ) / (α - η)) hKc_div
        (div_nonneg hKc (by linarith)) (by positivity)).trans_eq (by ring)).trans
      (hM_mul (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))).trans
      (by linarith [min_le_right (1 / 2) ε])
  have hcoupled_eq_on (z : Ec × Eh) (hz : z ∈ closedBall (0 : Ec × Eh) r₀) :
      coupledVectorField Ac Ah fc_mod fh_mod z = coupledVectorField Ac Ah fc fh z := by
    simp [coupledVectorField_apply, fc_mod, fh_mod,
      TauCeti.radialRetraction_of_norm_le (mem_closedBall_zero_iff.1 hz)]
  refine ⟨r₀, h, fc_mod, _, hr₀_pos, fun z hz ↦ (hr₀_sub hz).1, rfl, fun z hz ↦ by
      simp [fc_mod, TauCeti.radialRetraction_of_norm_le (mem_closedBall_zero_iff.1 hz)],
    hh0, hh', hh_lip, lipschitzWith_reducedVectorField Ac hfc_mod_lip hh_lip,
    hasFDerivAt_reducedVectorField_zero Ac hh0 hh' hfc_mod',
    fun z₀ hz₀ ↦ (hcoupled_eq_on z₀ hz₀) ▸ coupledVectorField_eq_zero_iff_mem_centerGraph hKc hc
      hKh hs hu hγ hγη hηα hfc_mod_lip hfh_mod_lip hsmall hcomm z₀,
    fun u hu_ode hu_ball t ↦ (hcoupled_eq_on (u t, h (u t)) (hu_ball t)) ▸
      hasDerivAt_coupledVectorField_of_hasDerivAt_reducedVectorField hKc hc hKh hs hu hγ hγη hηα
        hfc_mod_lip hfh_mod_lip hsmall hcomm hu_ode t⟩
end GlobalCenterManifold
/-! ### Part 4: One-dimensional autonomous heteroclinic connection theorems -/
section ScalarHeteroclinic
private theorem globalSolution_mem_Ioo_of_eq_zero {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {a b x₀ : ℝ} (hga : g a = 0) (hgb : g b = 0) (hx₀ : x₀ ∈ Ioo a b) (t : ℝ) :
    ODE.globalSolution g hg x₀ t ∈ Ioo a b := by
  set u := ODE.globalSolution g hg x₀; have hu0 : u 0 = x₀ := ODE.globalSolution_zero g hg x₀
  have hu_cont : Continuous u := ODE.continuous_globalSolution_apply g hg x₀
  have hne_eq {e : ℝ} (hge : g e = 0) (hne : x₀ ≠ e) (s : ℝ) : u s ≠ e := fun hus ↦ by
    have hw_eq := ODE.eq_globalSolution g hg (γ := fun r ↦ u (r + s)) fun r ↦
      ((ODE.hasDerivAt_globalSolution g hg x₀ (r + s)).comp r
        ((hasDerivAt_id r).add_const s)).congr_deriv (mul_one _)
    rw [zero_add, hus] at hw_eq
    have h0 := congrFun (hw_eq.trans
      (ODE.eq_globalSolution g hg fun r ↦ hge ▸ hasDerivAt_const r e).symm) (-s)
    simp only [neg_add_cancel, hu0] at h0; exact hne h0
  refine ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩
  · obtain ⟨s, -, hus⟩ := intermediate_value_uIcc hu_cont.continuousOn
      (Icc_subset_uIcc' ⟨hle, hx₀.1.le.trans_eq hu0.symm⟩); exact hne_eq hga hx₀.1.ne' s hus
  · obtain ⟨s, -, hus⟩ := intermediate_value_uIcc hu_cont.continuousOn
      (Icc_subset_uIcc ⟨hu0.le.trans hx₀.2.le, hge⟩); exact hne_eq hgb hx₀.2.ne s hus

private theorem tendsto_globalSolution_atTop_of_pos_on_Ioo {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {a b x₀ : ℝ} (hga : g a = 0) (hgb : g b = 0)
    (hpos : ∀ x ∈ Ioo a b, 0 < g x) (hx₀ : x₀ ∈ Ioo a b) :
    Tendsto (ODE.globalSolution g hg x₀) atTop (𝓝 b) := by
  set u := ODE.globalSolution g hg x₀
  have hu_ode (t : ℝ) : HasDerivAt u (g (u t)) t := ODE.hasDerivAt_globalSolution g hg x₀ t
  have hu_mem (t : ℝ) : u t ∈ Ioo a b := globalSolution_mem_Ioo_of_eq_zero hg hga hgb hx₀ t
  have hu_mono : Monotone u :=
    (strictMono_of_deriv_pos fun t ↦ (hu_ode t).deriv ▸ hpos _ (hu_mem t)).monotone
  have hbdd_top : BddAbove (range u) := ⟨b, forall_mem_range.2 fun t ↦ (hu_mem t).2.le⟩
  have htop_L : Tendsto u atTop (𝓝 (⨆ t : ℝ, u t)) := tendsto_atTop_ciSup hu_mono hbdd_top
  suffices (⨆ t : ℝ, u t) = b from this ▸ htop_L
  have hgt : a < ⨆ t : ℝ, u t :=
    hx₀.1.trans_le ((ODE.globalSolution_zero g hg x₀).symm.le.trans (le_ciSup hbdd_top 0))
  refine le_antisymm (ciSup_le fun t ↦ (hu_mem t).2.le) (le_of_not_gt fun hlt ↦ ?_)
  have hgL_pos : 0 < g (⨆ t : ℝ, u t) := hpos _ ⟨hgt, hlt⟩
  set c : ℝ := g (⨆ t : ℝ, u t) / 2; have hc_pos : 0 < c := half_pos hgL_pos
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hg.continuous.tendsto _).comp htop_L |>.eventually (Ioi_mem_nhds (half_lt_self hgL_pos)))
  have hφ_deriv (s : ℝ) : HasDerivAt (fun r ↦ u r - c * r) (g (u s) - c) s :=
    (hu_ode s).sub (((hasDerivAt_id s).const_mul c).congr_deriv (mul_one c))
  have hφ_mono := monotoneOn_of_deriv_nonneg (convex_Ici T)
    (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [interior_Ici] at hs; rw [(hφ_deriv s).deriv]
      have hTs : c < g (u s) := hT s hs.le; linarith
  let t₁ : ℝ := T + (b - u T + 1) / c
  have ht₁_ge : T ≤ t₁ := by
    dsimp [t₁]; linarith [div_nonneg (by linarith [(hu_mem T).2] : 0 ≤ b - u T + 1) hc_pos.le]
  have hle_φ := hφ_mono (le_rfl : T ∈ Ici T) ht₁_ge ht₁_ge
  have hlin : c * (t₁ - T) = b - u T + 1 := by
    rw [show t₁ - T = (b - u T + 1) / c by dsimp only [t₁]; ring, mul_div_cancel₀ _ hc_pos.ne']
  dsimp only at hle_φ; linarith [(hu_mem t₁).2]

/-- **Scalar heteroclinic connection (`g > 0` on `(a, b)`).** If `g : ℝ → ℝ` is `K`-Lipschitz,
`g a = g b = 0` for `a < b`, and `0 < g x` on `Ioo a b`, there exists a strictly increasing global
solution `u : ℝ → ℝ` of `u' = g u` in `Ioo a b` connecting `a` at `-∞` to `b` at `+∞`. -/
theorem exists_heteroclinic_of_pos_on_Ioo {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {a b : ℝ} (hab : a < b) (hga : g a = 0) (hgb : g b = 0) (hpos : ∀ x ∈ Ioo a b, 0 < g x) :
    ∃ u : ℝ → ℝ, (∀ t : ℝ, HasDerivAt u (g (u t)) t) ∧ (∀ t : ℝ, u t ∈ Ioo a b) ∧
      StrictMono u ∧ Tendsto u atBot (𝓝 a) ∧ Tendsto u atTop (𝓝 b) := by
  let x₀ : ℝ := (a + b) / 2; set u := ODE.globalSolution g hg x₀
  have hx₀ : x₀ ∈ Ioo a b := ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
  have hu_ode (t : ℝ) : HasDerivAt u (g (u t)) t := ODE.hasDerivAt_globalSolution g hg x₀ t
  have hu_mem (t : ℝ) : u t ∈ Ioo a b := globalSolution_mem_Ioo_of_eq_zero hg hga hgb hx₀ t
  let g_sym : ℝ → ℝ := fun y ↦ g (-y)
  have hg_sym : LipschitzWith K g_sym := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [g_sym, Real.dist_eq, neg_sub_neg, abs_sub_comm] using hg.dist_le_mul (-x) (-y)
  have hv_ode (t : ℝ) : HasDerivAt (fun s ↦ -u (-s)) (g_sym (-u (-t))) t :=
    ((HasDerivAt.comp t (hu_ode (-t)) (hasDerivAt_neg t)).neg).congr_deriv (by simp [g_sym])
  have hv_eq : (fun s ↦ -u (-s)) = ODE.globalSolution g_sym hg_sym (-x₀) := by
    have heq := ODE.eq_globalSolution g_sym hg_sym hv_ode
    rwa [neg_zero, show u 0 = x₀ from ODE.globalSolution_zero g hg x₀] at heq
  have hv_top := tendsto_globalSolution_atTop_of_pos_on_Ioo hg_sym
    (a := -b) (b := -a) (x₀ := -x₀) (by simp [g_sym, hgb]) (by simp [g_sym, hga])
    (fun y hy ↦ hpos (-y) ⟨lt_neg.1 hy.2, neg_lt.1 hy.1⟩) ⟨neg_lt_neg hx₀.2, neg_lt_neg hx₀.1⟩
  rw [← hv_eq] at hv_top
  refine ⟨u, hu_ode, hu_mem, strictMono_of_deriv_pos fun t ↦ (hu_ode t).deriv ▸ hpos _ (hu_mem t),
    by simpa [Function.comp_def] using
      (tendsto_neg (-a)).comp (hv_top.comp tendsto_neg_atBot_atTop),
    tendsto_globalSolution_atTop_of_pos_on_Ioo hg hga hgb hpos hx₀⟩

/-- **Scalar heteroclinic connection (`g < 0` on `(a, b)`).** If `g : ℝ → ℝ` is `K`-Lipschitz,
`g a = g b = 0` for `a < b`, and `g x < 0` on `Ioo a b`, there exists a strictly decreasing global
solution `u : ℝ → ℝ` of `u' = g u` in `Ioo a b` connecting `b` at `-∞` to `a` at `+∞`. -/
theorem exists_heteroclinic_of_neg_on_Ioo {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {a b : ℝ} (hab : a < b) (hga : g a = 0) (hgb : g b = 0) (hneg : ∀ x ∈ Ioo a b, g x < 0) :
    ∃ u : ℝ → ℝ, (∀ t : ℝ, HasDerivAt u (g (u t)) t) ∧ (∀ t : ℝ, u t ∈ Ioo a b) ∧
      StrictAnti u ∧ Tendsto u atBot (𝓝 b) ∧ Tendsto u atTop (𝓝 a) := by
  obtain ⟨w, hw_ode, hw_mem, hw_mono, hw_bot, hw_top⟩ := exists_heteroclinic_of_pos_on_Ioo hg.neg
    hab (by simp [hga]) (by simp [hgb]) fun x hx ↦ neg_pos.2 (hneg x hx)
  exact ⟨fun t ↦ w (-t),
    fun t ↦ (HasDerivAt.comp t (hw_ode (-t)) (hasDerivAt_neg t)).congr_deriv (by simp),
    fun t ↦ hw_mem (-t), fun _ _ hst ↦ hw_mono (neg_lt_neg hst),
    hw_top.comp tendsto_neg_atBot_atTop, hw_bot.comp tendsto_neg_atTop_atBot⟩
end ScalarHeteroclinic

/-! ### Part 5: Non-vacuity and sharpness witnesses -/

section Witnesses
/-- **Interior-equilibrium obstruction (sharpness of strict sign on `(a, b)`).** If a Lipschitz
scalar vector field `g : ℝ → ℝ` vanishes at an interior point `c ∈ Ioo a b`, no global solution of
`u' = g u` can connect `a` at `-∞` to `b` at `+∞`. -/
theorem not_exists_heteroclinic_of_eq_zero_mem_Ioo {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {a b c : ℝ} (hc : c ∈ Ioo a b) (hgc : g c = 0) :
    ¬ ∃ u : ℝ → ℝ, (∀ t : ℝ, HasDerivAt u (g (u t)) t) ∧
      Tendsto u atBot (𝓝 a) ∧ Tendsto u atTop (𝓝 b) := by
  rintro ⟨u, hu_ode, hu_bot, hu_top⟩
  obtain ⟨t₁, ht₁⟩ := (hu_bot.eventually (Iio_mem_nhds hc.1)).exists
  obtain ⟨t₂, ht₂⟩ := (hu_top.eventually (Ioi_mem_nhds hc.2)).exists
  obtain ⟨t₀, -, hut₀⟩ := intermediate_value_uIcc
    (continuous_iff_continuousAt.2 fun t ↦ (hu_ode t).continuousAt).continuousOn
    (Icc_subset_uIcc ⟨ht₁.le, ht₂.le⟩)
  have hw_eq := ODE.eq_globalSolution g hg (γ := fun r ↦ u (r + t₀)) fun r ↦
    ((hu_ode (r + t₀)).comp r ((hasDerivAt_id r).add_const t₀)).congr_deriv (mul_one _)
  rw [zero_add, hut₀] at hw_eq
  have hconst : u = fun _ ↦ c := funext fun s ↦ by
    simpa [sub_add_cancel] using congrFun (hw_eq.trans
      (ODE.eq_globalSolution g hg fun r ↦ hgc ▸ hasDerivAt_const r c).symm) (s - t₀)
  rw [hconst] at hu_top; exact hc.2.ne (tendsto_nhds_unique (tendsto_const_nhds (x := c)) hu_top)

/-- **Planar center-manifold heteroclinic witness on `ℝ × ℝ`.** The coupled logistic-parabolic
system `x' = (1 / 32) x (1 - x)`, `y' = -y + (1 / 32) x^2` admits a curved center graph
`h : ℝ → ℝ` (`h 0 = 0`, `HasFDerivAt h 0 0`) and a global differentiable solution `z : ℝ → ℝ × ℝ`
with `StrictMono (Prod.fst ∘ z)`, `(z t).1 ∈ Ioo 0 1`, `z t ∈ centerGraph h`,
`Tendsto z atBot (𝓝 (0, 0))`, and `Tendsto z atTop (𝓝 (1, h 1))`. -/
theorem exists_planar_center_heteroclinic :
    ∃ (h : ℝ → ℝ) (z : ℝ → ℝ × ℝ), h 0 = 0 ∧ HasFDerivAt h (0 : ℝ →L[ℝ] ℝ) 0 ∧
      (∀ t : ℝ, HasDerivAt z
        ((1 / 32 : ℝ) * (z t).1 * (1 - (z t).1), -(z t).2 + (1 / 32 : ℝ) * (z t).1 ^ 2) t) ∧
      (∀ t : ℝ, (z t).1 ∈ Ioo (0 : ℝ) 1 ∧ z t ∈ centerGraph h) ∧ StrictMono (fun t ↦ (z t).1) ∧
      Tendsto z atBot (𝓝 (0, 0)) ∧ Tendsto z atTop (𝓝 (1, h 1)) := by
  let cl : ℝ → ℝ := TauCeti.radialRetraction (3 / 2); have hr : (0 : ℝ) ≤ 3 / 2 := by norm_num
  have hcl_abs (x : ℝ) : |cl x| ≤ 3 / 2 := by
    rw [← Real.norm_eq_abs, TauCeti.norm_radialRetraction hr]; exact min_le_right _ _
  have hcl_eq (x : ℝ) (hx : |x| ≤ 3 / 2) : cl x = x :=
    TauCeti.radialRetraction_of_norm_le (by rwa [Real.norm_eq_abs])
  let s : ℝ → ℝ := fun u ↦ (1 / 32 : ℝ) * (cl u) ^ 2
  have hs_lip : LipschitzWith (3 / 16 : ℝ≥0) s := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq]
    have hx := abs_le.1 (hcl_abs x); have hy := abs_le.1 (hcl_abs y)
    have h1 : |cl x - cl y| ≤ 2 * |x - y| := by
      simpa [Real.dist_eq] using
        (TauCeti.lipschitzWith_radialRetraction (E := ℝ) hr).dist_le_mul x y
    have hb : |(1 / 32 : ℝ) * (cl x + cl y)| ≤ 3 / 32 :=
      abs_le.2 ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    rw [show s x - s y = (cl x - cl y) * ((1 / 32 : ℝ) * (cl x + cl y)) by dsimp only [s]; ring,
      abs_mul]
    exact (mul_le_mul h1 hb (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let q : ℝ × ℝ → ℝ := s ∘ Prod.fst; let fc : ℝ × ℝ → ℝ := -q
  have hq_lip : LipschitzWith (3 / 16 : ℝ≥0) q :=
    (hs_lip.comp LipschitzWith.prod_fst).weaken (by norm_num)
  let Ac : ℝ →L[ℝ] ℝ := (1 / 32 : ℝ) • .id ℝ ℝ; let Ah : ℝ →L[ℝ] ℝ := -.id ℝ ℝ
  let Ps : ℝ →L[ℝ] ℝ := .id ℝ ℝ
  have hc_b (t : ℝ) : ‖NormedSpace.exp (t • Ac)‖ ≤ 1 * Real.exp ((1 / 32 : ℝ) * |t|) := by
    rw [show t • Ac = ((1 / 32 : ℝ) * t) • (1 : ℝ →L[ℝ] ℝ) from
      ContinuousLinearMap.ext fun x ↦ by simp [Ac]; ring, NormedSpace.exp_real_smul_one,
      norm_smul, norm_one, mul_one, one_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self t) (by norm_num))
  have hs_b (t : ℝ) (_ : 0 ≤ t) (w : ℝ) :
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ 1 * Real.exp (-1 * t) * ‖w‖ := by
    rw [show t • Ah = (-t) • (1 : ℝ →L[ℝ] ℝ) from ContinuousLinearMap.ext fun _ ↦ by simp [Ah],
      NormedSpace.exp_real_smul_one]; simp [Ps, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hu_b (t : ℝ) (_ : t ≤ 0) (w : ℝ) :
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ 1 * Real.exp (1 * t) * ‖w‖ := by
    rw [show w - Ps w = 0 by simp [Ps], map_zero, norm_zero]; positivity
  have hsmall : max ((1 : ℝ) * ((3 / 16 : ℝ≥0) : ℝ) / ((1 / 2 : ℝ) - 1 / 32))
      (2 * (1 : ℝ) * ((3 / 16 : ℝ≥0) : ℝ) / (1 - (1 / 2 : ℝ))) < 1 := by norm_num
  set h := globalCenterGraphMap Ac Ah Ps fc q zero_le_one hc_b zero_le_one hs_b hu_b
    (by norm_num) (by norm_num) (by norm_num) hq_lip.neg hq_lip hsmall
  have hq0 : q 0 = 0 := by simp [q, s, hcl_eq 0 (by norm_num)]
  have hfc0 : fc 0 = 0 := by simp [fc, hq0]
  have hq' : HasFDerivAt q (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    have hev : s =ᶠ[𝓝 (0 : ℝ)] fun u ↦ (1 / 32 : ℝ) * u ^ 2 := by
      filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 3 / 2)] with u hu
      exact congrArg (fun v ↦ (1 / 32 : ℝ) * v ^ 2)
        (hcl_eq u (le_of_lt (by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.1 hu)))
    have hs' : HasFDerivAt s (0 : ℝ →L[ℝ] ℝ) 0 :=
      ((show ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) = 0 by ext; simp) ▸
        ((by simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 32 : ℝ) :
          HasDerivAt (fun u : ℝ ↦ (1 / 32 : ℝ) * u ^ 2) 0 0).hasFDerivAt)).congr_of_eventuallyEq
        hev
    simpa [q] using hs'.comp (0 : ℝ × ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hh0 : h 0 = 0 := globalCenterGraphMap_zero_of_apply_zero zero_le_one hc_b zero_le_one hs_b
    hu_b (by norm_num) (by norm_num) (by norm_num) hq_lip.neg hq_lip hsmall hfc0 hq0
  have hh' : HasFDerivAt h (0 : ℝ →L[ℝ] ℝ) 0 := hasFDerivAt_globalCenterGraphMap_zero zero_le_one
    hc_b zero_le_one hs_b hu_b (by norm_num) (by norm_num) (by norm_num) hq_lip.neg hq_lip
    hsmall hfc0 hq0 hq'
  have hlip_h : LipschitzWith _ h := lipschitzWith_globalCenterGraphMap zero_le_one hc_b
    zero_le_one hs_b hu_b (by norm_num) (by norm_num) (by norm_num) hq_lip.neg hq_lip hsmall
  have hg_red_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      reducedVectorField Ac fc h x = (1 / 32 : ℝ) * x * (1 - x) := by
    rw [reducedVectorField_apply, show Ac x = (1 / 32 : ℝ) * x by simp [Ac],
      show fc (x, h x) = -(1 / 32 * cl x ^ 2) from rfl,
      hcl_eq x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)]; ring
  obtain ⟨u, hu_ode, hu_mem, hu_mono, hu_bot, hu_top⟩ :=
    exists_heteroclinic_of_pos_on_Ioo (lipschitzWith_reducedVectorField Ac hq_lip.neg hlip_h)
      (zero_lt_one : (0 : ℝ) < 1) (by rw [hg_red_eq ⟨le_rfl, zero_le_one⟩]; ring)
      (by rw [hg_red_eq ⟨zero_le_one, le_rfl⟩]; ring) fun x hx ↦ by
        rw [hg_red_eq ⟨hx.1.le, hx.2.le⟩]; have := hx.1; have := sub_pos.2 hx.2; positivity
  refine ⟨h, fun t ↦ (u t, h (u t)), hh0, hh', fun t ↦ ?_, fun t ↦ ⟨hu_mem t, rfl⟩, hu_mono,
    hu_bot.prodMk_nhds (hh0 ▸ hlip_h.continuous.continuousAt.tendsto.comp hu_bot),
    hu_top.prodMk_nhds (hlip_h.continuous.continuousAt.tendsto.comp hu_top)⟩
  have hlift := hasDerivAt_coupledVectorField_of_hasDerivAt_reducedVectorField zero_le_one hc_b
    zero_le_one hs_b hu_b (by norm_num) (by norm_num) (by norm_num) hq_lip.neg hq_lip hsmall
    (Commute.refl _).neg_left hu_ode t
  have hcu := hcl_eq (u t) (abs_le.2 ⟨by linarith [(hu_mem t).1], by linarith [(hu_mem t).2]⟩)
  refine hlift.congr_deriv (Prod.ext ?_ ?_)
  · change (1 / 32 : ℝ) * u t + -(1 / 32 * cl (u t) ^ 2) = (1 / 32 : ℝ) * u t * (1 - u t)
    rw [hcu]; ring
  · change -h (u t) + (1 / 32 : ℝ) * cl (u t) ^ 2 = -h (u t) + (1 / 32 : ℝ) * u t ^ 2; rw [hcu]
end Witnesses
end Dynamics
