/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ConservationLaw.DivCurlLp
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.MeasureTheory.Covering.ApproximateContinuity
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral

/-!
# Planar Eikonal Equation, Circle Entropies, Jin–Kohn Coercivity, and Rigidity Conjectures

Weak and entropy solutions of the planar Eikonal equation $\|m\| = 1$ a.e., $\mathrm{div}\,m = 0$
in $\mathcal{D}'(\Omega)$ on open planar domains $\Omega \subseteq \mathbb{R}^2$, periodic $C^k$
norms on $\mathbb{R} / 2\pi\mathbb{Z}$, circle entropies $\Phi \in \mathrm{ENT}$, Jin–Kohn cubic
entropies $\Sigma_1, \Sigma_2$ and their unit-circle wedge coercivity, local $L^p$ and Radon
distributional divergences, vortex rigidity, and the De Lellis–Otto and $L^p$ Aviles–Giga rigidity
conjectures. Literature: Aviles–Giga (*Comm. Math. Phys.* 110 (1987),
527–550); Jin–Kohn (*J. Nonlinear Sci.* 10 (2000), 355–390); DeSimone–Müller–Kohn–Otto (*Proc. Roy.
Soc. Edinburgh Sect. A* 131 (2001), 833–844); Jabin–Otto–Perthame (*Ann. Sc. Norm. Super. Pisa Cl.
Sci.* 1 (2002), 187–202); De Lellis–Otto (*J. Eur. Math. Soc.* 5 (2003), 107–145); Ghiraldin–Lamy
(*Comm. Pure Appl. Math.* 73 (2020), 317–349).
-/
public section
noncomputable section
namespace PDE
open ConservationLaw Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Real
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Circle2π" => AddCircle (2 * Real.pi)
private lemma vec2_eq_smul (a b : ℝ) :
    (!₂[a, b] : E2) = a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma contDiff_vec2 {n : WithTop ℕ∞} {a b : ℝ → ℝ} (ha : ContDiff ℝ n a)
    (hb : ContDiff ℝ n b) : ContDiff ℝ n (fun t ↦ (!₂[a t, b t] : E2)) := by
  simp_rw [vec2_eq_smul]; exact (ha.smul contDiff_const).add (hb.smul contDiff_const)

private lemma hasDerivAt_vec2 {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun s ↦ (!₂[a s, b s] : E2)) (!₂[a', b'] : E2) t := by
  simp_rw [vec2_eq_smul]; exact (ha.smul_const _).add (hb.smul_const _)

/-! ### 1. Planar Geometry and Measurable Unit-Circle Angle -/

/-- Counterclockwise quarter-turn $z^\perp = (-z_1, z_0)$ on $\mathbb{R}^2$. -/
def perpVec (z : E2) : E2 := !₂[-z 1, z 0]

theorem perpVec_def (z : E2) : perpVec z = !₂[-z 1, z 0] := by rfl

@[simp, grind =] theorem perpVec_apply_zero (z : E2) : perpVec z 0 = -z 1 := by rfl

@[simp, grind =] theorem perpVec_apply_one (z : E2) : perpVec z 1 = z 0 := by rfl

@[simp] theorem perpVec_zero : perpVec 0 = 0 := by ext i; fin_cases i <;> simp

theorem perpVec_add (z w : E2) : perpVec (z + w) = perpVec z + perpVec w := by
  ext i; fin_cases i <;> simp; ring

theorem perpVec_neg (z : E2) : perpVec (-z) = -perpVec z := by ext i; fin_cases i <;> simp

theorem perpVec_sub (z w : E2) : perpVec (z - w) = perpVec z - perpVec w := by
  ext i; fin_cases i <;> simp; ring

theorem perpVec_smul (c : ℝ) (z : E2) : perpVec (c • z) = c • perpVec z := by
  ext i; fin_cases i <;> simp [mul_neg]

@[simp] theorem perpVec_perpVec (z : E2) : perpVec (perpVec z) = -z := by
  ext i; fin_cases i <;> simp

@[simp] theorem inner_perpVec_self (z : E2) : ⟪perpVec z, z⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring

@[simp] theorem inner_self_perpVec (z : E2) : ⟪z, perpVec z⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_perpVec_self]

@[simp] theorem norm_perpVec (z : E2) : ‖perpVec z‖ = ‖z‖ := (sq_eq_sq₀ (norm_nonneg _)
  (norm_nonneg _)).mp <| by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; ring

theorem planarWedge_eq_inner_perpVec (u v : E2) : planarWedge u v = ⟪perpVec u, v⟫_ℝ :=
  planarWedge_eq_inner_perp u v

private def perpVecCLM : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap
  { toFun := perpVec, map_add' := perpVec_add, map_smul' := fun c z ↦ by simp [perpVec_smul] }

/-- Unit-circle parametrization $t \mapsto (\cos t, \sin t)$ in $\mathbb{R}^2$. -/
def unitAngleVec (t : ℝ) : E2 := !₂[Real.cos t, Real.sin t]

theorem unitAngleVec_def (t : ℝ) : unitAngleVec t = !₂[Real.cos t, Real.sin t] := by rfl

@[simp, grind =] theorem unitAngleVec_apply_zero (t : ℝ) : unitAngleVec t 0 = Real.cos t := by rfl

@[simp, grind =] theorem unitAngleVec_apply_one (t : ℝ) : unitAngleVec t 1 = Real.sin t := by rfl

@[simp] theorem norm_unitAngleVec (t : ℝ) : ‖unitAngleVec t‖ = 1 := (sq_eq_sq₀ (norm_nonneg _)
  zero_le_one).mp (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq])

theorem unitAngleVec_periodic : Periodic unitAngleVec (2 * Real.pi) := fun t ↦ by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem unitAngleVec_add_two_pi (t : ℝ) : unitAngleVec (t + 2 * Real.pi) = unitAngleVec t :=
  unitAngleVec_periodic t

theorem contDiff_unitAngleVec {n : WithTop ℕ∞} : ContDiff ℝ n unitAngleVec :=
  contDiff_vec2 Real.contDiff_cos Real.contDiff_sin

theorem hasDerivAt_unitAngleVec (t : ℝ) : HasDerivAt unitAngleVec (perpVec (unitAngleVec t)) t :=
  hasDerivAt_vec2 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)

@[simp] theorem deriv_unitAngleVec (t : ℝ) : deriv unitAngleVec t = perpVec (unitAngleVec t) :=
  (hasDerivAt_unitAngleVec t).deriv

/-- Quotient lift of `unitAngleVec` to $\mathbb{R} / 2\pi\mathbb{Z}$. -/
def circleVec : Circle2π → E2 := unitAngleVec_periodic.lift

@[simp, grind =] theorem circleVec_coe (t : ℝ) : circleVec (t : Circle2π) = unitAngleVec t :=
  unitAngleVec_periodic.lift_coe t

theorem continuous_circleVec : Continuous circleVec :=
  continuous_coinduced_dom.mpr (contDiff_unitAngleVec (n := ∞)).continuous

@[simp] theorem norm_circleVec (θ : Circle2π) : ‖circleVec θ‖ = 1 := by
  induction θ using QuotientAddGroup.induction_on with | H t => exact norm_unitAngleVec t

/-- Double-angle quadratic map $(z_0, z_1) \mapsto (z_0^2 - z_1^2, 2 z_0 z_1)$ on $\mathbb{R}^2$. -/
def doubleAngleVec (z : E2) : E2 := !₂[z 0 ^ 2 - z 1 ^ 2, 2 * z 0 * z 1]

@[simp, grind =] theorem doubleAngleVec_apply_zero (z : E2) : doubleAngleVec z 0 = z 0 ^ 2 - z 1 ^ 2
  := by rfl

@[simp, grind =] theorem doubleAngleVec_apply_one (z : E2) : doubleAngleVec z 1 = 2 * z 0 * z 1 :=
  by rfl

theorem doubleAngleVec_unitAngleVec (t : ℝ) : doubleAngleVec (unitAngleVec t) = unitAngleVec (2 * t)
    := by ext i; fin_cases i; · simp [Real.cos_two_mul']
          · simp [Real.sin_two_mul]; ring

theorem perpVec_doubleAngleVec (z : E2) :
    perpVec (doubleAngleVec z) = !₂[-2 * z 0 * z 1, z 0 ^ 2 - z 1 ^ 2] := by
  ext i; fin_cases i <;> simp

/-- Borel measurable planar angle in $[0, 2\pi)$ obtained from `Complex.arg`. -/
def planarAngle (z : E2) : ℝ :=
  let α := Complex.arg ⟨z 0, z 1⟩; if 0 ≤ α then α else α + 2 * Real.pi

theorem planarAngle_def (z : E2) :
    planarAngle z = (let α := Complex.arg ⟨z 0, z 1⟩; if 0 ≤ α then α else α + 2 * Real.pi) := by
  rfl

theorem planarAngle_mem_Ico (z : E2) : planarAngle z ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  dsimp only [planarAngle]; have h := Complex.arg_mem_Ioc ⟨z 0, z 1⟩; split_ifs with hα
  · exact ⟨hα, by linarith [h.2, Real.pi_pos]⟩
  · exact ⟨by linarith [h.1, Real.pi_pos], by linarith⟩

theorem measurable_planarAngle : Measurable planarAngle := by
  have hc : Continuous fun z : E2 ↦ (⟨z 0, z 1⟩ : ℂ) := by
    rw [show (fun z : E2 ↦ (⟨z 0, z 1⟩ : ℂ)) = fun z ↦ (z 0 : ℂ) + (z 1 : ℂ) * Complex.I from
      funext fun _ ↦ Complex.ext (by simp) (by simp)]
    exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul continuous_const)
  have harg := Complex.measurable_arg.comp hc.measurable
  exact Measurable.ite (measurableSet_Ici.preimage harg) harg (harg.add_const _)

theorem unitAngleVec_planarAngle {z : E2} (hz : ‖z‖ = 1) : unitAngleVec (planarAngle z) = z := by
  let w : ℂ := ⟨z 0, z 1⟩; have hw : ‖w‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [Complex.sq_norm, Complex.normSq_apply, ← hz, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [w, sq])
  have hu : unitAngleVec (Complex.arg w) = z := by
    ext i; fin_cases i; · simpa [hw] using Complex.norm_mul_cos_arg w
    · simpa [hw] using Complex.norm_mul_sin_arg w
  dsimp only [planarAngle]; split_ifs; · exact hu
  · rwa [unitAngleVec_add_two_pi]

/-- Projection of `planarAngle` into $\mathbb{R} / 2\pi\mathbb{Z}$. -/
def toAddCircle (z : E2) : Circle2π := (planarAngle z : Circle2π)

theorem toAddCircle_def (z : E2) : toAddCircle z = (planarAngle z : Circle2π) := by rfl

private theorem toAddCircle_eq_coe_arg (z : E2) :
    toAddCircle z = (Complex.arg ⟨z 0, z 1⟩ : Circle2π) := by
  rw [toAddCircle_def, planarAngle_def]; dsimp only; split_ifs; · rfl
  · exact AddCircle.coe_add_period (p := 2 * Real.pi) _

theorem circleVec_toAddCircle {z : E2} (hz : ‖z‖ = 1) : circleVec (toAddCircle z) = z := by
  rw [toAddCircle_def, circleVec_coe, unitAngleVec_planarAngle hz]

theorem measurable_toAddCircle : Measurable toAddCircle :=
  measurable_quotient_mk''.comp measurable_planarAngle

@[simp] theorem toAddCircle_unitAngleVec (t : ℝ) : toAddCircle (unitAngleVec t) = (t : Circle2π) :=
  by rw [toAddCircle_eq_coe_arg]
     have hw : (⟨Real.cos t, Real.sin t⟩ : ℂ) = Complex.cos t + Complex.sin t * Complex.I := by
       rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; apply Complex.ext <;>
         simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
           Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring
     have heq : Complex.arg ⟨Real.cos t, Real.sin t⟩ =
         t + ⌊(Real.pi - t) / (2 * Real.pi)⌋ • (2 * Real.pi) := by
       rw [hw, zsmul_eq_mul]; linarith [Complex.arg_cos_add_sin_mul_I_sub t]
     simp [heq]

theorem toAddCircle_smul_pos {r : ℝ} (hr : 0 < r) (z : E2) :
    toAddCircle (r • z) = toAddCircle z := by
  rw [toAddCircle_eq_coe_arg, toAddCircle_eq_coe_arg, show (⟨(r • z) 0, (r • z) 1⟩ : ℂ) =
    (⟨z 0, z 1⟩ : ℂ) * (r : ℂ) from Complex.ext (by simp [mul_comm]) (by simp [mul_comm]),
    Complex.arg_mul_real hr]

/-! ### 2. Planar Eikonal Weak Solutions -/

/-- Weak solution of the planar Eikonal equation: $\|m\| = 1$ a.e. and $\mathrm{div}\,m = 0$. -/
def IsPlanarEikonalSol (Ω : Opens E2) (m : E2 → E2) : Prop :=
  (∀ᵐ x ∂volume.restrict (Ω : Set E2), ‖m x‖ = 1) ∧ TauCeti.PDE.IsWeakDivergenceFreeOn volume Ω m

theorem isPlanarEikonalSol_def (Ω : Opens E2) (m : E2 → E2) : IsPlanarEikonalSol Ω m =
    ((∀ᵐ x ∂volume.restrict (Ω : Set E2), ‖m x‖ = 1) ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume Ω m) := by rfl

@[simp, grind =] theorem isPlanarEikonalSol_iff {Ω : Opens E2} {m : E2 → E2} :
    IsPlanarEikonalSol Ω m ↔ (∀ᵐ x ∂volume.restrict (Ω : Set E2), ‖m x‖ = 1) ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume Ω m := by exact Iff.rfl

theorem IsPlanarEikonalSol.mono {Ω₁ Ω₂ : Opens E2} {m : E2 → E2} (hm : IsPlanarEikonalSol Ω₂ m)
    (hsub : Ω₁ ≤ Ω₂) : IsPlanarEikonalSol Ω₁ m :=
  ⟨ae_mono (Measure.restrict_mono hsub le_rfl) hm.1, hm.2.mono hsub⟩

theorem isPlanarEikonalSol_const (Ω : Opens E2) {v : E2} (hv : ‖v‖ = 1) :
    IsPlanarEikonalSol Ω (fun _ ↦ v) :=
  ⟨Eventually.of_forall fun _ ↦ hv, (TauCeti.PDE.isClassicalDivergenceFreeOn_const (Ω : Set E2)
    v).isWeakDivergenceFreeOn contDiffOn_const⟩

theorem isPlanarEikonalSol_perpGrad {Ω : Opens E2} {u : E2 → ℝ}
    (hu : ContDiffOn ℝ 2 u (Ω : Set E2)) (hnorm : ∀ x ∈ (Ω : Set E2), ‖∇ u x‖ = 1) :
    IsPlanarEikonalSol Ω (fun x ↦ perpVec (∇ u x)) := by
  refine ⟨(ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
    rw [norm_perpVec, hnorm x hx], ?_⟩
  let e₀ : E2 := EuclideanSpace.single 0 1; let e₁ : E2 := EuclideanSpace.single 1 1
  have hcoord (y : E2) (i : Fin 2) : (∇ u y) i = fderiv ℝ u y (EuclideanSpace.single i 1) := by
    have h := EuclideanSpace.inner_single_right i (1 : ℝ) (∇ u y)
    simp only [starRingEnd_apply, star_trivial, one_mul] at h
    rw [← h, gradient, InnerProductSpace.toDual_symm_apply]
  have hrep : (fun y : E2 ↦ perpVec (∇ u y)) =
      fun y ↦ (-fderiv ℝ u y e₁) • e₀ + (fderiv ℝ u y e₀) • e₁ := by
    ext y i; fin_cases i <;> simp [e₀, e₁, hcoord]
  have hfc1 := hu.fderiv_of_isOpen Ω.isOpen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hm_c1 : ContDiffOn ℝ 1 (fun x ↦ perpVec (∇ u x)) (Ω : Set E2) := by
    rw [hrep]; exact (((ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.comp_contDiffOn hfc1).neg.smul
      contDiffOn_const).add (((ContinuousLinearMap.apply ℝ ℝ e₀).contDiff.comp_contDiffOn
        hfc1).smul contDiffOn_const)
  refine TauCeti.PDE.IsClassicalDivergenceFreeOn.isWeakDivergenceFreeOn hm_c1
    ⟨hm_c1.differentiableOn one_ne_zero, fun x hx ↦ ?_⟩
  have hnhds := Ω.isOpen.mem_nhds hx
  have hsymm := (hu.contDiffAt hnhds).isSymmSndFDerivAt (by simp)
  have hdu := ((hfc1.differentiableOn one_ne_zero).differentiableAt hnhds).hasFDerivAt
  have hd0 : HasFDerivAt (fun y ↦ (-fderiv ℝ u y e₁) • e₀) _ x :=
    (((ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp x hdu).neg).smul_const e₀
  have hd1 : HasFDerivAt (fun y ↦ (fderiv ℝ u y e₀) • e₁) _ x :=
    ((ContinuousLinearMap.apply ℝ ℝ e₀).hasFDerivAt.comp x hdu).smul_const e₁
  rw [TauCeti.PDE.pointwiseDiv_apply, hrep, show (fun y ↦ (-fderiv ℝ u y e₁) • e₀ +
    (fderiv ℝ u y e₀) • e₁) = (fun y ↦ (-fderiv ℝ u y e₁) • e₀) + fun y ↦ (fderiv ℝ u y e₀) • e₁
    from rfl, (hd0.add hd1).fderiv, ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.coe_smulRight, ContinuousLinearMap.coe_smulRight,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  change -fderiv ℝ (fderiv ℝ u) x e₀ e₁ + fderiv ℝ (fderiv ℝ u) x e₁ e₀ = 0
  rw [hsymm.eq e₀ e₁, neg_add_cancel]

/-! ### 3. Periodic $C^k$ Norms, Circle Entropies, and Jin–Kohn Entropies -/

/-- Periodic $C^k$ norm $\sum_{j=0}^k \sup_{t \in [0, 2\pi]} \|(g \circ \pi)^{(j)}(t)\|$. -/
def periodicCkNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    (g : Circle2π → F) : ℝ := ∑ j ∈ Finset.range (k + 1),
  sSup ((fun t : ℝ ↦ ‖iteratedDeriv j (fun s : ℝ ↦ g ↑s) t‖) '' Icc 0 (2 * Real.pi))

theorem periodicCkNorm_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    (g : Circle2π → F) : periodicCkNorm k g = ∑ j ∈ Finset.range (k + 1),
      sSup ((fun t : ℝ ↦ ‖iteratedDeriv j (fun s : ℝ ↦ g ↑s) t‖) '' Icc 0 (2 * Real.pi)) := by rfl

private theorem periodic_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : ℝ → F} {T : ℝ} (hh : Periodic h T) : ∀ j : ℕ, Periodic (iteratedDeriv j h) T
  | 0 => by simpa using hh
  | j + 1 => fun t ↦ by rw [iteratedDeriv_succ, ← deriv_comp_add_const,
      funext (periodic_iteratedDeriv hh j), ← iteratedDeriv_succ]

private lemma sSup_norm_iteratedDeriv_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (g : Circle2π → F) :
    0 ≤ sSup ((fun t : ℝ ↦ ‖iteratedDeriv j (fun s : ℝ ↦ g ↑s) t‖) '' Icc 0 (2 * Real.pi)) := by
  by_cases hbdd : BddAbove ((fun t : ℝ ↦ ‖iteratedDeriv j (fun s : ℝ ↦ g ↑s) t‖) ''
      Icc 0 (2 * Real.pi))
  · exact (norm_nonneg _).trans (le_csSup hbdd ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

theorem periodicCkNorm_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    (g : Circle2π → F) : 0 ≤ periodicCkNorm k g := by
  rw [periodicCkNorm_def]; exact Finset.sum_nonneg fun j _ ↦ sSup_norm_iteratedDeriv_nonneg j g

@[simp] theorem periodicCkNorm_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    periodicCkNorm k (0 : Circle2π → F) = 0 := by
  rw [periodicCkNorm_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hz : ∀ t : ℝ, iteratedDeriv j (fun _ : ℝ ↦ (0 : F)) t = 0 := fun _ ↦ by cases j <;> simp
  have himg : ((fun t : ℝ ↦ ‖iteratedDeriv j (fun s : ℝ ↦ (0 : Circle2π → F) ↑s) t‖) ''
      Icc 0 (2 * Real.pi)) = {0} := by
    ext y; simp only [Pi.zero_apply, hz, norm_zero, mem_image, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, hy.symm⟩⟩
  rw [himg, csSup_singleton]

theorem periodicCkNorm_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (c : ℝ)
    (g : Circle2π → F) : periodicCkNorm k (c • g) = |c| * periodicCkNorm k g := by
  rw [periodicCkNorm_def, periodicCkNorm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [Pi.smul_apply]
  have himg : ((fun t : ℝ ↦ ‖iteratedDeriv j (fun s : ℝ ↦ c • g ↑s) t‖) '' Icc 0 (2 * Real.pi)) =
      |c| • ((fun t : ℝ ↦ ‖iteratedDeriv j (fun s : ℝ ↦ g ↑s) t‖) '' Icc 0 (2 * Real.pi)) := by
    ext y; simp [Set.mem_smul_set, norm_smul, Real.norm_eq_abs]
  rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

theorem periodicCkNorm_add_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {g₁ g₂ : Circle2π → F} (hg₁ : ContDiff ℝ k (fun s : ℝ ↦ g₁ ↑s))
    (hg₂ : ContDiff ℝ k (fun s : ℝ ↦ g₂ ↑s)) :
    periodicCkNorm k (g₁ + g₂) ≤ periodicCkNorm k g₁ + periodicCkNorm k g₂ := by
  rw [periodicCkNorm_def, periodicCkNorm_def, periodicCkNorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : (j : WithTop ℕ∞) ≤ k := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hb₁ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    (hg₁.continuous_iteratedDeriv j hjk).norm.continuousOn
  have hb₂ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    (hg₂.continuous_iteratedDeriv j hjk).norm.continuousOn
  refine csSup_le ⟨_, ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, rfl⟩⟩ fun _ ⟨t, ht, hEq⟩ ↦ ?_
  subst hEq; dsimp only [Pi.add_apply]
  rw [show (fun s : ℝ ↦ g₁ ↑s + g₂ ↑s) = (fun s : ℝ ↦ g₁ ↑s) + fun s : ℝ ↦ g₂ ↑s from rfl,
    iteratedDeriv_add ((hg₁.of_le hjk).contDiffAt) ((hg₂.of_le hjk).contDiffAt)]
  exact (norm_add_le _ _).trans (add_le_add (le_csSup hb₁ ⟨t, ht, rfl⟩) (le_csSup hb₂ ⟨t, ht, rfl⟩))

theorem norm_iteratedDeriv_le_periodicCkNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k j : ℕ} {g : Circle2π → F} (hg : ContDiff ℝ k (fun s : ℝ ↦ g ↑s)) (hj : j ≤ k) (t : ℝ) :
    ‖iteratedDeriv j (fun s : ℝ ↦ g ↑s) t‖ ≤ periodicCkNorm k g := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have huniv : (t : Circle2π) ∈ ((↑) : ℝ → Circle2π) '' Icc 0 (0 + 2 * Real.pi) := by
    rw [AddCircle.coe_image_Icc_eq (p := 2 * Real.pi) 0]; trivial
  rcases huniv with ⟨s, hs, hst⟩; rw [zero_add] at hs
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := 2 * Real.pi)).mp
    (by rw [AddCircle.coe_sub, hst, sub_self] : ((t - s : ℝ) : Circle2π) = 0)
  have heval : iteratedDeriv j (fun u : ℝ ↦ g ↑u) t = iteratedDeriv j (fun u : ℝ ↦ g ↑u) s := by
    rw [show t = s + n • (2 * Real.pi) by rw [zsmul_eq_mul] at hn ⊢; linarith]
    exact (periodic_iteratedDeriv (by simp : Periodic (fun u : ℝ ↦ g ↑u) (2 * Real.pi)) j).zsmul n s
  have hbdd := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    (hg.continuous_iteratedDeriv j (Nat.cast_le.mpr hj)).norm.continuousOn
  rw [heval, periodicCkNorm_def]
  exact (le_csSup hbdd ⟨s, hs, rfl⟩).trans (Finset.single_le_sum (f := fun i ↦
    sSup ((fun u : ℝ ↦ ‖iteratedDeriv i (fun v : ℝ ↦ g ↑v) u‖) '' Icc 0 (2 * Real.pi)))
    (fun i _ ↦ sSup_norm_iteratedDeriv_nonneg i g) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- Circle entropies $\Phi \in \mathrm{ENT}$: $C^2$ regularity and tangential derivative. -/
def IsCircleEntropy (Φ : Circle2π → E2) : Prop :=
  ContDiff ℝ 2 (fun t : ℝ ↦ Φ ↑t) ∧ ∀ t : ℝ, ⟪unitAngleVec t, deriv (fun s : ℝ ↦ Φ ↑s) t⟫_ℝ = 0

@[simp, grind =] theorem isCircleEntropy_iff {Φ : Circle2π → E2} : IsCircleEntropy Φ ↔ ContDiff ℝ 2
    (fun t : ℝ ↦ Φ ↑t) ∧ ∀ t : ℝ, ⟪unitAngleVec t, deriv (fun s : ℝ ↦ Φ ↑s) t⟫_ℝ = 0 := by
  exact Iff.rfl

/-- Restriction of $\Psi : \mathbb{R}^2 \to F$ to the unit circle via `circleVec`. -/
def restrictToCircle {F : Type*} (Ψ : E2 → F) : Circle2π → F := fun θ ↦ Ψ (circleVec θ)

@[simp, grind =] theorem restrictToCircle_apply {F : Type*} (Ψ : E2 → F) (θ : Circle2π) :
    restrictToCircle Ψ θ = Ψ (circleVec θ) := by rfl

/-- Composite entropy vector field $x \mapsto \Phi(\mathrm{toAddCircle}(m(x)))$. -/
def entropyField (Φ : Circle2π → E2) (m : E2 → E2) : E2 → E2 := fun x ↦ Φ (toAddCircle (m x))

@[simp, grind =] theorem entropyField_apply (Φ : Circle2π → E2) (m : E2 → E2) (x : E2) :
    entropyField Φ m x = Φ (toAddCircle (m x)) := by rfl

theorem entropyField_restrictToCircle_eq_of_norm_eq_one (Ψ : E2 → E2) {m : E2 → E2} {x : E2}
    (hx : ‖m x‖ = 1) : entropyField (restrictToCircle Ψ) m x = Ψ (m x) := by
  rw [entropyField_apply, restrictToCircle_apply, circleVec_toAddCircle hx]

@[simp] theorem entropyField_zero (m : E2 → E2) : entropyField 0 m = 0 := by rfl

theorem entropyField_smul (c : ℝ) (Φ : Circle2π → E2) (m : E2 → E2) :
    entropyField (c • Φ) m = c • entropyField Φ m := by rfl

theorem isCircleEntropy_zero : IsCircleEntropy 0 := ⟨contDiff_const, fun _ ↦ by simp⟩

theorem IsCircleEntropy.add {Φ₁ Φ₂ : Circle2π → E2} (h₁ : IsCircleEntropy Φ₁)
    (h₂ : IsCircleEntropy Φ₂) : IsCircleEntropy (Φ₁ + Φ₂) := ⟨h₁.1.add h₂.1, fun t ↦ by
  change ⟪unitAngleVec t, deriv ((fun s : ℝ ↦ Φ₁ ↑s) + fun s : ℝ ↦ Φ₂ ↑s) t⟫_ℝ = 0
  rw [deriv_add ((h₁.1.differentiable (by norm_num)).differentiableAt)
    ((h₂.1.differentiable (by norm_num)).differentiableAt), inner_add_right, h₁.2 t, h₂.2 t,
    add_zero]⟩

theorem IsCircleEntropy.smul (c : ℝ) {Φ : Circle2π → E2} (h : IsCircleEntropy Φ) :
    IsCircleEntropy (c • Φ) := ⟨h.1.const_smul c, fun t ↦ by
  change ⟪unitAngleVec t, deriv (c • fun s : ℝ ↦ Φ ↑s) t⟫_ℝ = 0
  rw [deriv_const_smul c ((h.1.differentiable (by norm_num)).differentiableAt),
    real_inner_smul_right, h.2 t, mul_zero]⟩

theorem IsCircleEntropy.neg {Φ : Circle2π → E2} (h : IsCircleEntropy Φ) : IsCircleEntropy (-Φ) := by
  simpa using h.smul (-1 : ℝ)

theorem IsCircleEntropy.sub {Φ₁ Φ₂ : Circle2π → E2} (h₁ : IsCircleEntropy Φ₁)
    (h₂ : IsCircleEntropy Φ₂) : IsCircleEntropy (Φ₁ - Φ₂) := sub_eq_add_neg Φ₁ Φ₂ ▸ h₁.add h₂.neg

theorem isCircleEntropy_circleVec : IsCircleEntropy circleVec :=
  ⟨by simpa [circleVec_coe] using (contDiff_unitAngleVec (n := 2)),
    fun t ↦ by simp [circleVec_coe, deriv_unitAngleVec]⟩

/-- First Jin–Kohn cubic entropy $\Sigma_1$. -/
def jinKohnSigma1 (m : E2) : E2 :=
  !₂[m 1 * (1 - m 0 ^ 2 - m 1 ^ 2 / 3), m 0 * (1 - m 1 ^ 2 - m 0 ^ 2 / 3)]

@[simp, grind =] theorem jinKohnSigma1_apply_zero (m : E2) :
    jinKohnSigma1 m 0 = m 1 * (1 - m 0 ^ 2 - m 1 ^ 2 / 3) := by rfl

@[simp, grind =] theorem jinKohnSigma1_apply_one (m : E2) :
    jinKohnSigma1 m 1 = m 0 * (1 - m 1 ^ 2 - m 0 ^ 2 / 3) := by rfl

/-- Second Jin–Kohn cubic entropy $\Sigma_2$. -/
def jinKohnSigma2 (m : E2) : E2 := !₂[-m 0 * (1 - 2 * m 0 ^ 2 / 3), m 1 * (1 - 2 * m 1 ^ 2 / 3)]

@[simp, grind =] theorem jinKohnSigma2_apply_zero (m : E2) :
    jinKohnSigma2 m 0 = -m 0 * (1 - 2 * m 0 ^ 2 / 3) := by rfl

@[simp, grind =] theorem jinKohnSigma2_apply_one (m : E2) :
    jinKohnSigma2 m 1 = m 1 * (1 - 2 * m 1 ^ 2 / 3) := by rfl

/-- Combined Jin–Kohn entropy-production vector $x \mapsto (g_1(x), g_2(x))$. -/
def jinKohnSigmaVec (g₁ g₂ : E2 → ℝ) (x : E2) : E2 := !₂[g₁ x, g₂ x]

@[simp, grind =] theorem jinKohnSigmaVec_apply_zero (g₁ g₂ : E2 → ℝ) (x : E2) :
    jinKohnSigmaVec g₁ g₂ x 0 = g₁ x := by rfl

@[simp, grind =] theorem jinKohnSigmaVec_apply_one (g₁ g₂ : E2 → ℝ) (x : E2) :
    jinKohnSigmaVec g₁ g₂ x 1 = g₂ x := by rfl

theorem isCircleEntropy_jinKohnSigma1 : IsCircleEntropy (restrictToCircle jinKohnSigma1) := by
  have heq : (fun t : ℝ ↦ restrictToCircle jinKohnSigma1 (t : Circle2π)) =
      fun t : ℝ ↦ (!₂[(2 / 3 : ℝ) * Real.sin t ^ 3, (2 / 3 : ℝ) * Real.cos t ^ 3] : E2) := by
    ext t i; have hcs := Real.cos_sq_add_sin_sq t; fin_cases i
    · simp; linear_combination (-Real.sin t) * hcs
    · simp; linear_combination (-Real.cos t) * hcs
  rw [isCircleEntropy_iff, heq]; refine ⟨contDiff_vec2 (contDiff_const.mul
    (Real.contDiff_sin.pow 3)) (contDiff_const.mul (Real.contDiff_cos.pow 3)), fun t ↦ ?_⟩
  have h0 : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * Real.sin s ^ 3) _ t :=
    (((Real.hasDerivAt_sin t).pow 3).const_mul (2 / 3 : ℝ))
  have h1 : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * Real.cos s ^ 3) _ t :=
    (((Real.hasDerivAt_cos t).pow 3).const_mul (2 / 3 : ℝ))
  rw [(hasDerivAt_vec2 h0 h1).deriv]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring

theorem isCircleEntropy_jinKohnSigma2 : IsCircleEntropy (restrictToCircle jinKohnSigma2) := by
  have heq : (fun t : ℝ ↦ restrictToCircle jinKohnSigma2 (t : Circle2π)) = fun t : ℝ ↦
      (!₂[-Real.cos t + (2 / 3 : ℝ) * Real.cos t ^ 3, Real.sin t - (2 / 3 : ℝ) * Real.sin t ^ 3] :
        E2) := by ext t i; fin_cases i <;> simp <;> ring
  rw [isCircleEntropy_iff, heq]
  refine ⟨contDiff_vec2 (Real.contDiff_cos.neg.add (contDiff_const.mul (Real.contDiff_cos.pow 3)))
    (Real.contDiff_sin.sub (contDiff_const.mul (Real.contDiff_sin.pow 3))), fun t ↦ ?_⟩
  have h0 : HasDerivAt (fun s : ℝ ↦ -Real.cos s + (2 / 3 : ℝ) * Real.cos s ^ 3) _ t :=
    (Real.hasDerivAt_cos t).neg.add (((Real.hasDerivAt_cos t).pow 3).const_mul (2 / 3 : ℝ))
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin s - (2 / 3 : ℝ) * Real.sin s ^ 3) _ t :=
    (Real.hasDerivAt_sin t).sub (((Real.hasDerivAt_sin t).pow 3).const_mul (2 / 3 : ℝ))
  rw [(hasDerivAt_vec2 h0 h1).deriv]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    unitAngleVec_apply_zero, unitAngleVec_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (-2 * Real.cos t * Real.sin t) * Real.cos_sq_add_sin_sq t

private lemma unit_coord_sq_sum {z : E2} (hz : ‖z‖ = 1) : z 0 ^ 2 + z 1 ^ 2 = 1 := by
  have h := congrArg (· ^ 2) hz
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h; simpa using h

/-- Exact unit-circle Jin–Kohn wedge identity. -/
theorem planarWedge_jinKohnSigma_sub_eq {m n : E2} (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) :
    planarWedge (jinKohnSigma1 n - jinKohnSigma1 m) (jinKohnSigma2 n - jinKohnSigma2 m) =
      (1 / 36 : ℝ) * ‖n - m‖ ^ 4 * (6 - ‖n - m‖ ^ 2) := by
  have hm_sq := unit_coord_sq_sum hm; have hn_sq := unit_coord_sq_sum hn
  rw [show ‖n - m‖ ^ 4 = (‖n - m‖ ^ 2) ^ 2 by ring, show ‖n - m‖ ^ 2 = (n 0 - m 0) ^ 2 +
    (n 1 - m 1) ^ 2 by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]]
  simp only [planarWedge_apply, PiLp.sub_apply, jinKohnSigma1_apply_zero, jinKohnSigma1_apply_one,
    jinKohnSigma2_apply_zero, jinKohnSigma2_apply_one]
  linear_combination ((1/12 : ℝ) - (1/4 : ℝ) * n 1^2 + (1/12 : ℝ) * n 1^4 - (7/12 : ℝ) * n 0^2 +
    (1/2 : ℝ) * n 0^2 * n 1^2 + (5/12 : ℝ) * n 0^4 + (3/2 : ℝ) * m 1 * n 1 - m 1 * n 1^3 -
    m 1 * n 0^2 * n 1 - (11/12 : ℝ) * m 1^2 + (5/12 : ℝ) * m 1^2 * n 1^2 +
    (1/12 : ℝ) * m 1^2 * n 0^2 - (1/6 : ℝ) * m 1^3 * n 1 + (1/4 : ℝ) * m 1^4 +
    (3/2 : ℝ) * m 0 * n 0 - m 0 * n 0 * n 1^2 - m 0 * n 0^3 + (2/3 : ℝ) * m 0 * m 1 * n 0 * n 1 -
    (1/6 : ℝ) * m 0 * m 1^2 * n 0 - (11/12 : ℝ) * m 0^2 + (1/12 : ℝ) * m 0^2 * n 1^2 +
    (5/12 : ℝ) * m 0^2 * n 0^2 - (1/6 : ℝ) * m 0^2 * m 1 * n 1 + (1/2 : ℝ) * m 0^2 * m 1^2 -
    (1/6 : ℝ) * m 0^3 * n 0 + (1/4 : ℝ) * m 0^4) * hm_sq + (-(1/12 : ℝ) - (5/6 : ℝ) * n 1^2 +
    (1/4 : ℝ) * n 1^4 - (1/2 : ℝ) * n 0^2 + (1/2 : ℝ) * n 0^2 * n 1^2 + (1/4 : ℝ) * n 0^4 +
    (1/2 : ℝ) * m 1 * n 1 - (1/6 : ℝ) * m 1 * n 1^3 - (1/6 : ℝ) * m 1 * n 0^2 * n 1 +
    (1/3 : ℝ) * m 1^2 * n 1^2 - (1/3 : ℝ) * m 1^2 * n 0^2 + (1/2 : ℝ) * m 0 * n 0 -
    (1/6 : ℝ) * m 0 * n 0 * n 1^2 - (1/6 : ℝ) * m 0 * n 0^3 +
    (2/3 : ℝ) * m 0 * m 1 * n 0 * n 1) * hn_sq

/-- Quantitative unit-circle Jin–Kohn wedge coercivity. -/
theorem planarWedge_jinKohnSigma_sub_ge {m n : E2} (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) :
    (1 / 18 : ℝ) * ‖n - m‖ ^ 4 ≤
      planarWedge (jinKohnSigma1 n - jinKohnSigma1 m) (jinKohnSigma2 n - jinKohnSigma2 m) := by
  rw [planarWedge_jinKohnSigma_sub_eq hm hn]
  have hle2 : ‖n - m‖ ≤ 2 := (norm_sub_le n m).trans_eq (by rw [hm, hn]; norm_num)
  have hsq : ‖n - m‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (n - m)]
  nlinarith [pow_nonneg (norm_nonneg (n - m)) 4]

private lemma coord_sq_le_one {z : E2} (hz : z ∈ closedBall (0 : E2) 1) (i : Fin 2) :
    z i ^ 2 ≤ 1 := by
  nlinarith [abs_le.mp ((Real.norm_eq_abs (z i) ▸ PiLp.norm_apply_le z i).trans
    (mem_closedBall_zero_iff.mp hz))]

theorem norm_jinKohnSigma1_sub_le {m n : E2} (hm : m ∈ closedBall (0 : E2) 1)
    (hn : n ∈ closedBall (0 : E2) 1) : ‖jinKohnSigma1 n - jinKohnSigma1 m‖ ≤ 6 * ‖n - m‖ := by
  have hcomp (a₀ a₁ b₀ b₁ : ℝ) (ha₀ : a₀ ^ 2 ≤ 1) (ha₁ : a₁ ^ 2 ≤ 1) (hb₀ : b₀ ^ 2 ≤ 1)
      (hb₁ : b₁ ^ 2 ≤ 1) : (b₁ * (1 - b₀ ^ 2 - b₁ ^ 2 / 3) - a₁ * (1 - a₀ ^ 2 - a₁ ^ 2 / 3)) ^ 2 ≤
        5 * ((b₀ - a₀) ^ 2 + (b₁ - a₁) ^ 2) := by
    let p := 1 - b₀ ^ 2 - (b₁ ^ 2 + b₁ * a₁ + a₁ ^ 2) / 3; let q := a₁ * (b₀ + a₀)
    have hp : p ^ 2 ≤ 1 := by
      have hp1 : -1 ≤ p := by dsimp [p]; nlinarith [sq_nonneg (b₁ - a₁)]
      have hp2 : p ≤ 1 := by
        dsimp [p]; nlinarith [sq_nonneg b₀, sq_nonneg (b₁ + a₁ / 2), sq_nonneg a₁]
      nlinarith
    have hq : q ^ 2 ≤ 4 := by dsimp [q]; nlinarith [sq_nonneg (b₀ - a₀), sq_nonneg a₁]
    rw [show b₁ * (1 - b₀ ^ 2 - b₁ ^ 2 / 3) - a₁ * (1 - a₀ ^ 2 - a₁ ^ 2 / 3) =
      (b₁ - a₁) * p - (b₀ - a₀) * q by dsimp [p, q]; ring]
    nlinarith [sq_nonneg ((b₁ - a₁) * q + (b₀ - a₀) * p)]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, PiLp.sub_apply,
    jinKohnSigma1_apply_zero, jinKohnSigma1_apply_one, Real.norm_eq_abs, sq_abs]
  linarith [hcomp (m 0) (m 1) (n 0) (n 1) (coord_sq_le_one hm 0) (coord_sq_le_one hm 1)
    (coord_sq_le_one hn 0) (coord_sq_le_one hn 1), hcomp (m 1) (m 0) (n 1) (n 0)
    (coord_sq_le_one hm 1) (coord_sq_le_one hm 0) (coord_sq_le_one hn 1) (coord_sq_le_one hn 0),
    sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)]

theorem norm_jinKohnSigma2_sub_le {m n : E2} (hm : m ∈ closedBall (0 : E2) 1)
    (hn : n ∈ closedBall (0 : E2) 1) : ‖jinKohnSigma2 n - jinKohnSigma2 m‖ ≤ ‖n - m‖ := by
  have h1d (a b : ℝ) (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) :
      (b * (1 - 2 * b ^ 2 / 3) - a * (1 - 2 * a ^ 2 / 3)) ^ 2 ≤ (b - a) ^ 2 := by
    let r := 1 - 2 * (b ^ 2 + b * a + a ^ 2) / 3
    have hr1 : -1 ≤ r := by dsimp [r]; nlinarith [sq_nonneg (b - a)]
    have hr2 : r ≤ 1 := by dsimp [r]; nlinarith [sq_nonneg (b + a / 2), sq_nonneg a]
    rw [show b * (1 - 2 * b ^ 2 / 3) - a * (1 - 2 * a ^ 2 / 3) = (b - a) * r by dsimp [r]; ring]
    nlinarith [sq_nonneg (b - a), show r ^ 2 ≤ 1 by nlinarith]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, jinKohnSigma2_apply_zero,
    jinKohnSigma2_apply_one, Real.norm_eq_abs, sq_abs]
  linarith [h1d (m 0) (n 0) (coord_sq_le_one hm 0) (coord_sq_le_one hn 0),
    h1d (m 1) (n 1) (coord_sq_le_one hm 1) (coord_sq_le_one hn 1),
    show (-n 0 * (1 - 2 * n 0 ^ 2 / 3) - -m 0 * (1 - 2 * m 0 ^ 2 / 3)) ^ 2 =
      (n 0 * (1 - 2 * n 0 ^ 2 / 3) - m 0 * (1 - 2 * m 0 ^ 2 / 3)) ^ 2 by ring]

/-! ### 4. Local $L^p$, Weak Divergence, Entropy Solutions, and Conjectures -/

/-- Relative compactness $U \Subset \Omega$ for open subsets of a topological space $X$. -/
def IsRelCompactIn {X : Type*} [TopologicalSpace X] (U Ω : Opens X) : Prop :=
  IsCompact (closure (U : Set X)) ∧ closure (U : Set X) ⊆ (Ω : Set X)

@[simp, grind =] theorem isRelCompactIn_iff {X : Type*} [TopologicalSpace X] {U Ω : Opens X} :
    IsRelCompactIn U Ω ↔ IsCompact (closure (U : Set X)) ∧ closure (U : Set X) ⊆ (Ω : Set X) := by
  exact Iff.rfl

theorem IsRelCompactIn.isCompact_closure {X : Type*} [TopologicalSpace X] {U Ω : Opens X}
    (h : IsRelCompactIn U Ω) : IsCompact (closure (U : Set X)) := h.1

theorem IsRelCompactIn.closure_subset {X : Type*} [TopologicalSpace X] {U Ω : Opens X}
    (h : IsRelCompactIn U Ω) : closure (U : Set X) ⊆ (Ω : Set X) := h.2

theorem IsRelCompactIn.le {X : Type*} [TopologicalSpace X] {U Ω : Opens X}
    (h : IsRelCompactIn U Ω) : U ≤ Ω := subset_closure.trans h.2

/-- Local $L^p$ membership $g \in L^p_{\mathrm{loc}}(\Omega, \mu)$ on compact subsets. -/
def MemLpLoc {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
    (μ : Measure X) (Ω : Opens X) (p : ℝ≥0∞) (g : X → F) : Prop :=
  ∀ K : Set X, K ⊆ (Ω : Set X) → IsCompact K → MemLp g p (μ.restrict K)

@[simp, grind =] theorem memLpLoc_iff {X F : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup F] {μ : Measure X} {Ω : Opens X} {p : ℝ≥0∞} {g : X → F} :
    MemLpLoc μ Ω p g ↔ ∀ K : Set X, K ⊆ (Ω : Set X) → IsCompact K → MemLp g p (μ.restrict K) := by
  exact Iff.rfl

theorem MemLpLoc.mono {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {Ω₁ Ω₂ : Opens X} {p : ℝ≥0∞} {g : X → F} (hg : MemLpLoc μ Ω₂ p g)
    (hsub : Ω₁ ≤ Ω₂) : MemLpLoc μ Ω₁ p g := fun K hK ↦ hg K (hK.trans hsub)

theorem memLpLoc_iff_forall_isRelCompactIn {F : Type*} [NormedAddCommGroup F] {Ω : Opens E2}
    {p : ℝ≥0∞} {g : E2 → F} : MemLpLoc volume Ω p g ↔
      ∀ U : Opens E2, IsRelCompactIn U Ω → MemLp g p (volume.restrict (U : Set E2)) := by
  refine ⟨fun hg U hU ↦ (hg _ hU.2 hU.1).mono_measure (Measure.restrict_mono subset_closure le_rfl),
    fun hg K hKΩ hK ↦ ?_⟩
  classical
  have hrad : ∀ x : E2, ∃ r > (0 : ℝ), x ∈ K → closedBall x r ⊆ (Ω : Set E2) := fun x ↦
    if hx : x ∈ K then let ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds
      (hKΩ hx)); ⟨r, hr, fun _ ↦ hs⟩ else ⟨1, zero_lt_one, fun h ↦ False.elim (hx h)⟩
  choose r hr_pos hr_sub using hrad
  obtain ⟨s, hsK, hcov⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (r x))
    fun x _ ↦ ball_mem_nhds x (hr_pos x)
  let U : Opens E2 := ⟨⋃ x ∈ s, ball x (r x), isOpen_biUnion fun x _ ↦ isOpen_ball⟩
  have hC : IsCompact (⋃ x ∈ s, closedBall x (r x)) :=
    s.isCompact_biUnion fun x _ ↦ isCompact_closedBall x (r x)
  have hcl : closure (U : Set E2) ⊆ ⋃ x ∈ s, closedBall x (r x) :=
    hC.isClosed.closure_subset_iff.mpr (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall)
  exact (hg U ⟨hC.of_isClosed_subset isClosed_closure hcl,
    hcl.trans (iUnion₂_subset fun x hx ↦ hr_sub x (hsK x hx))⟩).mono_measure
    (Measure.restrict_mono hcov le_rfl)

theorem MemLpLoc.locallyIntegrableOn {F : Type*} [NormedAddCommGroup F]
    {Ω : Opens E2} {p : ℝ≥0∞} {g : E2 → F} (hp : 1 ≤ p) (hg : MemLpLoc volume Ω p g) :
    LocallyIntegrableOn g (Ω : Set E2) volume :=
  (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr fun K hKΩ hK ↦ by
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact (hg K hKΩ hK).integrable hp

/-- Distributional divergence $\mathrm{div}\,F = g$ in $\mathcal{D}'(\Omega)$. -/
def HasWeakDivFun (Ω : Opens E2) (F : E2 → E2) (g : E2 → ℝ) : Prop :=
  LocallyIntegrableOn F (Ω : Set E2) volume ∧ LocallyIntegrableOn g (Ω : Set E2) volume ∧
    ∀ ζ : 𝓓(Ω, ℝ),
      -∫ x in (Ω : Set E2), ⟪F x, ∇ (ζ : E2 → ℝ) x⟫_ℝ = ∫ x in (Ω : Set E2), g x * (ζ : E2 → ℝ) x

@[simp, grind =] theorem hasWeakDivFun_iff {Ω : Opens E2} {F : E2 → E2} {g : E2 → ℝ} :
    HasWeakDivFun Ω F g ↔ LocallyIntegrableOn F (Ω : Set E2) volume ∧
      LocallyIntegrableOn g (Ω : Set E2) volume ∧ ∀ ζ : 𝓓(Ω, ℝ),
        -∫ x in (Ω : Set E2), ⟪F x, ∇ (ζ : E2 → ℝ) x⟫_ℝ =
          ∫ x in (Ω : Set E2), g x * (ζ : E2 → ℝ) x := by exact Iff.rfl

theorem hasWeakDivFun_zero_iff {Ω : Opens E2} {F : E2 → E2} :
    HasWeakDivFun Ω F 0 ↔ TauCeti.PDE.IsWeakDivergenceFreeOn volume Ω F := by
  refine ⟨fun ⟨hF, _, hζ⟩ ↦ ⟨hF, fun ζ ↦ ?_⟩, fun h ↦ ⟨h.1, locallyIntegrableOn_zero, fun ζ ↦ ?_⟩⟩
  · have hz := hζ ζ
    rw [ζ.setIntegral_inner_gradient_eq_integral_inner_gradient F ζ.tsupport_subset] at hz
    simp only [Pi.zero_apply, zero_mul, integral_zero, neg_eq_zero] at hz
    rwa [show (fun x ↦ ⟪∇ (ζ : E2 → ℝ) x, F x⟫_ℝ) = fun x ↦ ⟪F x, ∇ (ζ : E2 → ℝ) x⟫_ℝ from
      funext fun x ↦ real_inner_comm _ _]
  · rw [h.setIntegral_inner_gradient_eq_zero ζ, neg_zero]; symm; simp

theorem HasWeakDivFun.mono {Ω₁ Ω₂ : Opens E2} {F : E2 → E2} {g : E2 → ℝ}
    (h : HasWeakDivFun Ω₂ F g) (hsub : Ω₁ ≤ Ω₂) : HasWeakDivFun Ω₁ F g := by
  refine ⟨h.1.mono_set hsub, h.2.1.mono_set hsub, fun ζ ↦ ?_⟩
  let ζ₂ : 𝓓(Ω₂, ℝ) := ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, ζ.tsupport_subset.trans hsub⟩
  have h1 : ∫ x in (Ω₁ : Set E2), ⟪F x, ∇ (ζ : E2 → ℝ) x⟫_ℝ =
      ∫ x in (Ω₂ : Set E2), ⟪F x, ∇ (ζ₂ : E2 → ℝ) x⟫_ℝ := by
    rw [ζ.setIntegral_inner_gradient_eq_integral_inner_gradient F ζ.tsupport_subset,
      ζ₂.setIntegral_inner_gradient_eq_integral_inner_gradient F ζ₂.tsupport_subset]; rfl
  have h2 : ∫ x in (Ω₁ : Set E2), g x * (ζ : E2 → ℝ) x =
      ∫ x in (Ω₂ : Set E2), g x * (ζ₂ : E2 → ℝ) x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ζ.tsupport_subset hm)]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ζ₂.tsupport_subset hm)])]; rfl
  rw [h1, h2]; exact h.2.2 ζ₂

theorem HasWeakDivFun.smul {Ω : Opens E2} {F : E2 → E2} {g : E2 → ℝ} (c : ℝ)
    (h : HasWeakDivFun Ω F g) : HasWeakDivFun Ω (c • F) (c • g) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun ζ ↦ ?_⟩; simp_rw [Pi.smul_apply, real_inner_smul_left,
    smul_eq_mul, mul_assoc]; rw [integral_const_mul, integral_const_mul, ← h.2.2 ζ]; ring

theorem HasWeakDivFun.neg {Ω : Opens E2} {F : E2 → E2} {g : E2 → ℝ} (h : HasWeakDivFun Ω F g) :
    HasWeakDivFun Ω (-F) (-g) := by simpa using h.smul (-1 : ℝ)

theorem HasWeakDivFun.add {Ω : Opens E2} {F₁ F₂ : E2 → E2} {g₁ g₂ : E2 → ℝ}
    (h₁ : HasWeakDivFun Ω F₁ g₁) (h₂ : HasWeakDivFun Ω F₂ g₂) :
    HasWeakDivFun Ω (F₁ + F₂) (g₁ + g₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun ζ ↦ ?_⟩
  have hgrad : Continuous fun x : E2 ↦ ∇ (ζ : E2 → ℝ) x :=
    (InnerProductSpace.toDual ℝ E2).symm.continuous.comp (ζ.contDiff.continuous_fderiv (by simp))
  have hiF (F : E2 → E2) (hF : LocallyIntegrableOn F (Ω : Set E2) volume) :
      IntegrableOn (fun x ↦ ⟪F x, ∇ (ζ : E2 → ℝ) x⟫_ℝ) (Ω : Set E2) volume := by
    obtain ⟨C, hC⟩ := ζ.hasCompactSupport.exists_bound_of_continuousOn hgrad.continuousOn
    have hFK := (hF.mono_set ζ.tsupport_subset).integrableOn_isCompact ζ.hasCompactSupport
    have honK : IntegrableOn (fun x ↦ ⟪F x, ∇ (ζ : E2 → ℝ) x⟫_ℝ) (tsupport (ζ : E2 → ℝ)) volume :=
      Integrable.mono' (hFK.norm.const_mul C)
        (hFK.aestronglyMeasurable.inner hgrad.aestronglyMeasurable)
        ((ae_restrict_mem ζ.hasCompactSupport.measurableSet).mono fun x hx ↦ by
          rw [Real.norm_eq_abs, mul_comm]; exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)))
    exact ((integrableOn_iff_integrable_of_support_subset fun x hx ↦ by
      by_contra hxK; exact hx (by simp [gradient,
        image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (tsupport_fderiv_subset ℝ hm)])).mp
      honK).integrableOn
  have hig (g : E2 → ℝ) (hg : LocallyIntegrableOn g (Ω : Set E2) volume) :
      IntegrableOn (fun x ↦ g x * (ζ : E2 → ℝ) x) (Ω : Set E2) volume := by
    simpa [mul_comm, smul_eq_mul] using (TestFunction.integrable_smul ζ hg).integrableOn
  simp only [Pi.add_apply, inner_add_left, add_mul]
  rw [integral_add (hiF F₁ h₁.1) (hiF F₂ h₂.1), integral_add (hig g₁ h₁.2.1) (hig g₂ h₂.2.1)]
  linarith [h₁.2.2 ζ, h₂.2.2 ζ]

theorem HasWeakDivFun.sub {Ω : Opens E2} {F₁ F₂ : E2 → E2} {g₁ g₂ : E2 → ℝ}
    (h₁ : HasWeakDivFun Ω F₁ g₁) (h₂ : HasWeakDivFun Ω F₂ g₂) : HasWeakDivFun Ω (F₁ - F₂) (g₁ - g₂)
  := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem HasWeakDivFun.ae_eq {Ω : Opens E2} {F : E2 → E2} {g₁ g₂ : E2 → ℝ}
    (h₁ : HasWeakDivFun Ω F g₁) (h₂ : HasWeakDivFun Ω F g₂) :
    g₁ =ᵐ[volume.restrict (Ω : Set E2)] g₂ := by
  have key : ∀ φ : E2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (Ω : Set E2) →
      ∫ x, φ x • (g₁ - g₂) x = 0 := fun φ hφ hφc hφs ↦ by
    let ζ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    have hi₁ : Integrable (fun x ↦ φ x • g₁ x) volume := TestFunction.integrable_smul ζ h₁.2.1
    have hi₂ : Integrable (fun x ↦ φ x • g₂ x) volume := TestFunction.integrable_smul ζ h₂.2.1
    have hset (g : E2 → ℝ) : ∫ x, φ x • g x = ∫ x in (Ω : Set E2), g x * (ζ : E2 → ℝ) x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ζ.tsupport_subset hm)]]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm (φ x) (g x))
    rw [show (fun x ↦ φ x • (g₁ - g₂) x) = fun x ↦ φ x • g₁ x - φ x • g₂ x from funext fun x ↦
      smul_sub (φ x) (g₁ x) (g₂ x), integral_sub hi₁ hi₂, hset g₁, hset g₂, ← h₁.2.2 ζ, ← h₂.2.2 ζ,
      sub_self]
  have hzero := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero Ω.isOpen (h₁.2.1.sub h₂.2.1) key
  rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hzero] with x hx hxΩ; simpa [sub_eq_zero] using hx hxΩ

/-- Distributional divergence $\mathrm{div}\,F \in L^p_{\mathrm{loc}}(\Omega)$. -/
def HasWeakDivLpLoc (Ω : Opens E2) (p : ℝ≥0∞) (F : E2 → E2) : Prop :=
  ∃ g : E2 → ℝ, MemLpLoc volume Ω p g ∧ HasWeakDivFun Ω F g

@[simp, grind =] theorem hasWeakDivLpLoc_iff {Ω : Opens E2} {p : ℝ≥0∞} {F : E2 → E2} :
    HasWeakDivLpLoc Ω p F ↔ ∃ g : E2 → ℝ, MemLpLoc volume Ω p g ∧ HasWeakDivFun Ω F g := by
  exact Iff.rfl

/-- Locally finite Radon distributional divergence $\mathrm{div}\,F \in
\mathcal{M}_{\mathrm{loc}}(\Omega)$. -/
def HasWeakDivRadonLoc (Ω : Opens E2) (F : E2 → E2) : Prop :=
  LocallyIntegrableOn F (Ω : Set E2) volume ∧ ∀ U : Opens E2, (hU : IsRelCompactIn U Ω) →
    have : CompactSpace ↥(closure (U : Set E2)) :=
      isCompact_iff_compactSpace.mp hU.isCompact_closure
    ∃ μ : RadonSignedMeasure ↥(closure (U : Set E2)), ∀ ζ : 𝓓(U, ℝ),
      -∫ x in (U : Set E2), ⟪F x, ∇ (ζ : E2 → ℝ) x⟫_ℝ = RadonSignedMeasure.toContinuousMapDual μ
        ⟨fun y ↦ (ζ : E2 → ℝ) y.1, ζ.contDiff.continuous.comp continuous_subtype_val⟩

@[simp, grind =] theorem hasWeakDivRadonLoc_iff {Ω : Opens E2} {F : E2 → E2} :
    HasWeakDivRadonLoc Ω F ↔ LocallyIntegrableOn F (Ω : Set E2) volume ∧
      ∀ U : Opens E2, (hU : IsRelCompactIn U Ω) →
        have : CompactSpace ↥(closure (U : Set E2)) :=
          isCompact_iff_compactSpace.mp hU.isCompact_closure
        ∃ μ : RadonSignedMeasure ↥(closure (U : Set E2)), ∀ ζ : 𝓓(U, ℝ),
          -∫ x in (U : Set E2), ⟪F x, ∇ (ζ : E2 → ℝ) x⟫_ℝ = RadonSignedMeasure.toContinuousMapDual μ
            ⟨fun y ↦ (ζ : E2 → ℝ) y.1, ζ.contDiff.continuous.comp continuous_subtype_val⟩ := by
  exact Iff.rfl

theorem hasWeakDivRadonLoc_of_isWeakDivergenceFreeOn {Ω : Opens E2} {F : E2 → E2}
    (hF : TauCeti.PDE.IsWeakDivergenceFreeOn volume Ω F) : HasWeakDivRadonLoc Ω F := by
  refine ⟨hF.1, fun U hU ↦ ?_⟩; have := isCompact_iff_compactSpace.mp hU.isCompact_closure
  exact ⟨0, fun ζ ↦ by
    rw [(hF.mono hU.le).setIntegral_inner_gradient_eq_zero ζ, neg_zero, map_zero]; rfl⟩

/-- Entropy solution $m \in \mathcal{A}(\Omega)$ of the planar Eikonal equation. -/
def IsEntropySolution (Ω : Opens E2) (m : E2 → E2) : Prop :=
  IsPlanarEikonalSol Ω m ∧ ∀ Φ, IsCircleEntropy Φ → HasWeakDivRadonLoc Ω (entropyField Φ m)

@[simp, grind =] theorem isEntropySolution_iff {Ω : Opens E2} {m : E2 → E2} : IsEntropySolution Ω m
    ↔ IsPlanarEikonalSol Ω m ∧ ∀ Φ, IsCircleEntropy Φ → HasWeakDivRadonLoc Ω (entropyField Φ m) :=
  by exact Iff.rfl

/-- Vortex rigidity on $\Omega$: local Lipschitz regularity outside a locally finite vortex set. -/
def IsVortexRigidOn (Ω : Opens E2) (m : E2 → E2) : Prop :=
  ∃ S ⊆ (Ω : Set E2), (∀ y ∈ (Ω : Set E2), ∃ V ∈ 𝓝 y, (V ∩ S).Finite) ∧
    LocallyLipschitzOn ((Ω : Set E2) \ S) m ∧ ∀ x₀ ∈ S, ∀ r > 0, ball x₀ r ⊆ (Ω : Set E2) →
      ball x₀ r ∩ S = {x₀} → ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
        ∀ᵐ x ∂volume.restrict (ball x₀ r \ {x₀}), m x = sgn • (‖x - x₀‖⁻¹ • perpVec (x - x₀))

@[simp, grind =] theorem isVortexRigidOn_iff {Ω : Opens E2} {m : E2 → E2} : IsVortexRigidOn Ω m ↔
    ∃ S ⊆ (Ω : Set E2), (∀ y ∈ (Ω : Set E2), ∃ V ∈ 𝓝 y, (V ∩ S).Finite) ∧
      LocallyLipschitzOn ((Ω : Set E2) \ S) m ∧ ∀ x₀ ∈ S, ∀ r > 0, ball x₀ r ⊆ (Ω : Set E2) →
        ball x₀ r ∩ S = {x₀} → ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
          ∀ᵐ x ∂volume.restrict (ball x₀ r \ {x₀}), m x = sgn • (‖x - x₀‖⁻¹ • perpVec (x - x₀)) :=
  by exact Iff.rfl

/-- **De Lellis–Otto Conjecture** (De Lellis–Otto, *J. Eur. Math. Soc.* 5 (2003), 107–145). -/
def DeLellisOttoConjecture : Prop := ∀ (Ω : Opens E2) (m : E2 → E2), IsEntropySolution Ω m →
  ∃ J ⊆ (Ω : Set E2), MeasurableSet J ∧ TauCeti.CountablyRectifiable 1 J ∧
    SigmaFinite (μHE[1].restrict J) ∧ ∃ η mPlus mMinus : E2 → E2,
      Measurable η ∧ Measurable mPlus ∧ Measurable mMinus ∧ (∀ᵐ x ∂μHE[1].restrict J,
        ‖η x‖ = 1 ∧ ‖mPlus x‖ = 1 ∧ ‖mMinus x‖ = 1 ∧
        HasApproxLimitAt (volume.restrict {y : E2 | 0 < ⟪y - x, η x⟫_ℝ}) m x (mPlus x) ∧
        HasApproxLimitAt (volume.restrict {y : E2 | ⟪y - x, η x⟫_ℝ < 0}) m x (mMinus x)) ∧
      ∀ Φ, IsCircleEntropy Φ → ∀ ζ : 𝓓(Ω, ℝ), IntegrableOn (fun x ↦
        ⟪η x, Φ (toAddCircle (mPlus x)) - Φ (toAddCircle (mMinus x))⟫_ℝ * (ζ : E2 → ℝ) x) J μHE[1] ∧
        -∫ x in (Ω : Set E2), ⟪entropyField Φ m x, ∇ (ζ : E2 → ℝ) x⟫_ℝ = ∫ x in J,
          ⟪η x, Φ (toAddCircle (mPlus x)) - Φ (toAddCircle (mMinus x))⟫_ℝ * (ζ : E2 → ℝ) x ∂μHE[1]

theorem deLellisOttoConjecture_def : DeLellisOttoConjecture =
    ∀ (Ω : Opens E2) (m : E2 → E2), IsEntropySolution Ω m → ∃ J ⊆ (Ω : Set E2),
      MeasurableSet J ∧ TauCeti.CountablyRectifiable 1 J ∧ SigmaFinite (μHE[1].restrict J) ∧
      ∃ η mPlus mMinus : E2 → E2, Measurable η ∧ Measurable mPlus ∧ Measurable mMinus ∧
        (∀ᵐ x ∂μHE[1].restrict J, ‖η x‖ = 1 ∧ ‖mPlus x‖ = 1 ∧ ‖mMinus x‖ = 1 ∧
          HasApproxLimitAt (volume.restrict {y : E2 | 0 < ⟪y - x, η x⟫_ℝ}) m x (mPlus x) ∧
          HasApproxLimitAt (volume.restrict {y : E2 | ⟪y - x, η x⟫_ℝ < 0}) m x (mMinus x)) ∧
        ∀ Φ, IsCircleEntropy Φ → ∀ ζ : 𝓓(Ω, ℝ), IntegrableOn (fun x ↦
          ⟪η x, Φ (toAddCircle (mPlus x)) - Φ (toAddCircle (mMinus x))⟫_ℝ * (ζ : E2 → ℝ) x)
          J μHE[1] ∧ -∫ x in (Ω : Set E2), ⟪entropyField Φ m x, ∇ (ζ : E2 → ℝ) x⟫_ℝ = ∫ x in J,
            ⟪η x, Φ (toAddCircle (mPlus x)) - Φ (toAddCircle (mMinus x))⟫_ℝ *
              (ζ : E2 → ℝ) x ∂μHE[1] := by rfl

@[simp, grind =] theorem deLellisOttoConjecture_iff : DeLellisOttoConjecture ↔
    ∀ (Ω : Opens E2) (m : E2 → E2), IsEntropySolution Ω m → ∃ J ⊆ (Ω : Set E2),
      MeasurableSet J ∧ TauCeti.CountablyRectifiable 1 J ∧ SigmaFinite (μHE[1].restrict J) ∧
      ∃ η mPlus mMinus : E2 → E2, Measurable η ∧ Measurable mPlus ∧ Measurable mMinus ∧
        (∀ᵐ x ∂μHE[1].restrict J, ‖η x‖ = 1 ∧ ‖mPlus x‖ = 1 ∧ ‖mMinus x‖ = 1 ∧
          HasApproxLimitAt (volume.restrict {y : E2 | 0 < ⟪y - x, η x⟫_ℝ}) m x (mPlus x) ∧
          HasApproxLimitAt (volume.restrict {y : E2 | ⟪y - x, η x⟫_ℝ < 0}) m x (mMinus x)) ∧
        ∀ Φ, IsCircleEntropy Φ → ∀ ζ : 𝓓(Ω, ℝ), IntegrableOn (fun x ↦
          ⟪η x, Φ (toAddCircle (mPlus x)) - Φ (toAddCircle (mMinus x))⟫_ℝ * (ζ : E2 → ℝ) x)
          J μHE[1] ∧ -∫ x in (Ω : Set E2), ⟪entropyField Φ m x, ∇ (ζ : E2 → ℝ) x⟫_ℝ = ∫ x in J,
            ⟪η x, Φ (toAddCircle (mPlus x)) - Φ (toAddCircle (mMinus x))⟫_ℝ *
              (ζ : E2 → ℝ) x ∂μHE[1] := by exact Iff.rfl

/-- **$L^p$ Aviles–Giga Vortex Rigidity Conjecture** (Aviles–Giga 1987; Ghiraldin–Lamy 2020). -/
def AvilesGigaLpRigidityConjecture : Prop :=
  ∀ (Ω : Opens E2) (m : E2 → E2) (p : ℝ≥0∞), IsPlanarEikonalSol Ω m → 1 < p → p ≠ ⊤ →
    (∀ Φ, IsCircleEntropy Φ → HasWeakDivLpLoc Ω p (entropyField Φ m)) →
    (∀ Φ, IsCircleEntropy Φ → TauCeti.PDE.IsWeakDivergenceFreeOn volume Ω (entropyField Φ m)) ∧
      IsVortexRigidOn Ω m

theorem avilesGigaLpRigidityConjecture_def : AvilesGigaLpRigidityConjecture =
    ∀ (Ω : Opens E2) (m : E2 → E2) (p : ℝ≥0∞), IsPlanarEikonalSol Ω m → 1 < p → p ≠ ⊤ →
      (∀ Φ, IsCircleEntropy Φ → HasWeakDivLpLoc Ω p (entropyField Φ m)) →
      (∀ Φ, IsCircleEntropy Φ → TauCeti.PDE.IsWeakDivergenceFreeOn volume Ω (entropyField Φ m)) ∧
        IsVortexRigidOn Ω m := by rfl

@[simp, grind =] theorem avilesGigaLpRigidityConjecture_iff : AvilesGigaLpRigidityConjecture ↔
    ∀ (Ω : Opens E2) (m : E2 → E2) (p : ℝ≥0∞), IsPlanarEikonalSol Ω m → 1 < p → p ≠ ⊤ →
      (∀ Φ, IsCircleEntropy Φ → HasWeakDivLpLoc Ω p (entropyField Φ m)) →
      (∀ Φ, IsCircleEntropy Φ → TauCeti.PDE.IsWeakDivergenceFreeOn volume Ω (entropyField Φ m)) ∧
        IsVortexRigidOn Ω m := by exact Iff.rfl

theorem isEntropySolution_const (Ω : Opens E2) {v : E2} (hv : ‖v‖ = 1) :
    IsEntropySolution Ω (fun _ ↦ v) :=
  ⟨isPlanarEikonalSol_const Ω hv, fun Φ _ ↦ hasWeakDivRadonLoc_of_isWeakDivergenceFreeOn
    ((TauCeti.PDE.isClassicalDivergenceFreeOn_const (Ω : Set E2)
      (Φ (toAddCircle v))).isWeakDivergenceFreeOn contDiffOn_const)⟩

theorem isVortexRigidOn_const (Ω : Opens E2) (v : E2) : IsVortexRigidOn Ω (fun _ ↦ v) := by
  refine ⟨∅, empty_subset _, fun _ _ ↦ ⟨univ, univ_mem, by simp⟩, ?_, fun _ hx ↦ False.elim hx⟩
  rw [sdiff_empty]; exact (LipschitzWith.const v).locallyLipschitz.locallyLipschitzOn

/-- Canonical unit planar vortex $x \mapsto \|x - x_0\|^{-1} (x - x_0)^\perp$. -/
def canonicalVortex (x₀ x : E2) : E2 := ‖x - x₀‖⁻¹ • perpVec (x - x₀)

@[simp, grind =] theorem canonicalVortex_apply (x₀ x : E2) :
    canonicalVortex x₀ x = ‖x - x₀‖⁻¹ • perpVec (x - x₀) := by rfl

theorem isVortexRigidOn_canonicalVortex (Ω : Opens E2) (x₀ : E2) :
    IsVortexRigidOn Ω (canonicalVortex x₀) := by
  have hlip (s : Set E2) (_ : IsOpen s) (hx₀ : x₀ ∉ s) :
      LocallyLipschitzOn s (canonicalVortex x₀) := fun x hx ↦ by
    have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr fun heq ↦ hx₀ (heq ▸ hx)
    have hsub : ContDiffAt ℝ 1 (fun y : E2 ↦ y - x₀) x := contDiffAt_id.sub contDiffAt_const
    have hc := ((hsub.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul
      (perpVecCLM.contDiff.contDiffAt.comp x hsub)
    obtain ⟨t, ht, hKt⟩ := hc.exists_lipschitzOnWith_of_nnNorm_lt
      (‖fderiv ℝ (canonicalVortex x₀) x‖₊ + 1) (lt_add_one _)
    exact ⟨_, t, nhdsWithin_le_nhds ht, hKt⟩
  by_cases hx₀ : x₀ ∈ (Ω : Set E2)
  · refine ⟨{x₀}, singleton_subset_iff.mpr hx₀, fun _ _ ↦ ⟨univ, univ_mem, by simp⟩,
      hlip ((Ω : Set E2) \ {x₀}) (Ω.isOpen.sdiff isClosed_singleton) (fun h ↦ h.2 rfl),
      fun y hy _ _ _ _ ↦ ?_⟩
    rcases mem_singleton_iff.mp hy with rfl
    exact ⟨1, Or.inl rfl, Eventually.of_forall fun _ ↦ (one_smul ℝ _).symm⟩
  · refine ⟨∅, empty_subset _, fun _ _ ↦ ⟨univ, univ_mem, by simp⟩, ?_, fun _ h ↦ False.elim h⟩
    rw [sdiff_empty]; exact hlip (Ω : Set E2) Ω.isOpen hx₀

end PDE
