module

public import PaperLib.Geometry.SymplecticContact.ContactReebLegendrian
public import PaperLib.Geometry.SymplecticContact.GirouxThreeDim
public import PaperLib.Geometry.Contact.LegendrianOvertwisted
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Geometry.Contact.Hamiltonian
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.RegularValue

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Contact Three-Manifolds: Tight vs. Overtwisted, Convex Surfaces, and Giroux Open Books

This module develops the foundational geometry of three-dimensional contact manifolds under
standard Lean axioms:
1. **Darboux and Geiges trigonometric overtwisted structures on $\mathbb{R}^3$**:
   `standardContactR3`, `evenCosSqrt`, `evenSincSqrt`, `standardOvertwistedR3`,
   `alpha_ot_isContact`, and `isOvertwistedDisk_standardOvertwistedDiskMap`.
2. **Contact Hamiltonian isomorphism, Giroux convex surfaces, and dividing multicurves**:
   `IsContactVectorField`, `contactVectorFieldSubmodule`, `contactVectorFieldEquivHamiltonian`,
   `IsConvexSurface`, `dividingSet`, `dividingPartition`, `verticallyInvariantCollarForm`,
   `convexSurface_verticallyInvariant_collar`, and `dividingSet_isEmbeddedMulticurve`.
3. **Supporting open books, positive Hopf stabilization, and the Cayley–Heisenberg embedding**:
   `SupportsContact`, `PositiveHopfStabilization`, `supportsContact_hopf`,
   `girouxForms_grayIsotopic_of_convexSegment`, and `cayleyHeisenbergMap`.
4. **Oriented contact three-forms, plane-field homotopies, and tight/overtwisted separation**:
   `IsPositiveContactThreeForm`, `IsHomotopicPlaneField`, and
   `not_isContactomorphism_tight_overtwisted`.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Univ. Press, 2008, Chs. 2, 4.
* D. Bennequin, *Entrelacements et équations de Pfaff*, Astérisque **107–108** (1983), 87–161.
* E. Giroux, *Comment. Math. Helv.* **66** (1991), 637–677; **76** (2001), 218–262;
  *Proc. ICM Beijing*, Vol. II, 2002, pp. 405–414.
-/

public section

noncomputable section

open Bundle Contact Filter Function Manifold Metric Module Set TauCeti TopologicalSpace Topology
open PaperLib.Geometry.Contact
open scoped ContDiff InnerProductSpace Manifold Nat

namespace ContactThreeManifold

attribute [local instance] finrank_real_complex_fact'

/-! ### 1. Standard Darboux and Geiges Trigonometric Overtwisted Contact Forms on `ℝ³` -/

section StandardAndOvertwistedR3

/-- The **standard Darboux contact one-form** $\alpha_{\mathrm{std}} = dz - y\,dx$ on
$\mathbb{R}^3 = \mathbb{R} \times \mathbb{R} \times \mathbb{R}$ with coordinates $(x, y, z)$. -/
@[expose] def standardContactR3 : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  innerProductContactForm ℝ

/-- Pointwise coordinate evaluation of `ContactThreeManifold.standardContactR3`. -/
@[simp, grind =]
theorem standardContactR3_apply (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    standardContactR3.1 p ![v] = v.2.2 - p.2.1 * v.1 := by
  rw [standardContactR3, innerProductContactForm_apply]
  simp [RCLike.inner_apply, mul_comm]

private def evenFactCoeff (d n : ℕ) : ℝ := (-1 : ℝ) ^ n / (2 * n + d)!

/-- Entire even power series $f(s) = \sum_{n \ge 0} (-1)^n s^n / (2n)!$ satisfying
$f(r^2) = \cos r$ across $r = 0$. -/
@[expose] def evenCosSqrt : ℝ → ℝ :=
  FormalMultilinearSeries.ofScalarsSum (fun n ↦ (-1 : ℝ) ^ n / (2 * n)!)

/-- Entire even power series $g(s) = \sum_{n \ge 0} (-1)^n s^n / (2n + 1)!$ satisfying
$g(r^2) = \mathrm{sinc}(r)$ across $r = 0$. -/
@[expose] def evenSincSqrt : ℝ → ℝ :=
  FormalMultilinearSeries.ofScalarsSum (fun n ↦ (-1 : ℝ) ^ n / (2 * n + 1)!)

private theorem radius_evenFactCoeff_eq_top (d : ℕ) :
    (FormalMultilinearSeries.ofScalars ℝ (evenFactCoeff d)).radius = ⊤ := by
  apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto
  · exact Eventually.of_forall fun n ↦ div_ne_zero (pow_ne_zero n (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · refine squeeze_zero (fun _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hnorm (k : ℕ) : ‖evenFactCoeff d k‖ = 1 / ((2 * k + d)! : ℝ) := by simp [evenFactCoeff]
    rw [hnorm (n + 1), hnorm n]
    have hfac : (2 * (n + 1) + d)! = (2 * n + d + 2) * ((2 * n + d + 1) * (2 * n + d)!) := by
      rw [show 2 * (n + 1) + d = (2 * n + d + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
    have : ((2 * n + d)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : (1 / ((2 * (n + 1) + d)! : ℝ)) / (1 / ((2 * n + d)! : ℝ)) =
        1 / (((2 * n + d + 2) : ℝ) * (2 * n + d + 1)) := by rw [hfac]; push_cast; field_simp
    rw [h1]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private theorem contDiff_evenCosSqrt : ContDiff ℝ ∞ evenCosSqrt := by
  have han := (FormalMultilinearSeries.ofScalars ℝ (evenFactCoeff 0)).analyticOnNhd
  rw [radius_evenFactCoeff_eq_top 0, Metric.eball_top] at han
  have hc : (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * n)!) = evenFactCoeff 0 :=
    funext fun n ↦ by simp [evenFactCoeff]
  rw [evenCosSqrt, FormalMultilinearSeries.ofScalarsSum, hc]; exact han.contDiff

private theorem contDiff_evenSincSqrt : ContDiff ℝ ∞ evenSincSqrt := by
  have han := (FormalMultilinearSeries.ofScalars ℝ (evenFactCoeff 1)).analyticOnNhd
  rw [radius_evenFactCoeff_eq_top 1, Metric.eball_top] at han
  rw [evenSincSqrt, FormalMultilinearSeries.ofScalarsSum]; exact han.contDiff

private theorem evenCosSqrt_sq (r : ℝ) : evenCosSqrt (r ^ 2) = Real.cos r := by
  rw [evenCosSqrt, FormalMultilinearSeries.ofScalars_sum_eq, Real.cos_eq_tsum]
  exact tsum_congr fun n ↦ by simp only [smul_eq_mul, ← pow_mul]; ring

private theorem mul_evenSincSqrt_sq (r : ℝ) : r * evenSincSqrt (r ^ 2) = Real.sin r := by
  rw [evenSincSqrt, FormalMultilinearSeries.ofScalars_sum_eq, ← tsum_mul_left, Real.sin_eq_tsum]
  exact tsum_congr fun n ↦ by simp only [smul_eq_mul]; ring

private theorem evenSincSqrt_sq (r : ℝ) : evenSincSqrt (r ^ 2) = Real.sinc r := by
  by_cases hr : r = 0
  · subst hr; simp [evenSincSqrt]
  · rw [Real.sinc_of_ne_zero hr, eq_div_iff hr, mul_comm]; exact mul_evenSincSqrt_sq r

private theorem deriv_evenCosSqrt_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    deriv evenCosSqrt s = -(2⁻¹ : ℝ) * evenSincSqrt s := by
  have h_on : Set.EqOn (deriv evenCosSqrt) (fun x ↦ -(2⁻¹ : ℝ) * evenSincSqrt x) (Ioi 0) := by
    intro x (hx : 0 < x)
    have hev : evenCosSqrt =ᶠ[𝓝 x] fun y ↦ Real.cos (Real.sqrt y) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : 0 < y)
      rw [← evenCosSqrt_sq (Real.sqrt y), Real.sq_sqrt hy.le]
    have hd : HasDerivAt (fun y ↦ Real.cos (Real.sqrt y))
        (-Real.sin (Real.sqrt x) * (1 / (2 * Real.sqrt x))) x :=
      (Real.hasDerivAt_cos (Real.sqrt x)).comp x (Real.hasDerivAt_sqrt hx.ne')
    rw [hev.deriv_eq, hd.deriv]; dsimp only
    have hr0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hsinc : evenSincSqrt x = Real.sin (Real.sqrt x) / Real.sqrt x := by
      rw [← Real.sq_sqrt hx.le, evenSincSqrt_sq, Real.sinc_of_ne_zero hr0, Real.sq_sqrt hx.le]
    rw [hsinc]; field_simp
  have hcl : closure (Ioi (0 : ℝ)) = Ici 0 := by simp
  exact (hcl ▸ h_on.closure (contDiff_evenCosSqrt.continuous_deriv (by simp))
    (continuous_const.mul contDiff_evenSincSqrt.continuous)) hs

private theorem deriv_evenSincSqrt_rel_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    2 * (evenSincSqrt s + s * deriv evenSincSqrt s) = evenCosSqrt s + evenSincSqrt s := by
  have h_on : Set.EqOn (fun x ↦ 2 * (evenSincSqrt x + x * deriv evenSincSqrt x))
      (fun x ↦ evenCosSqrt x + evenSincSqrt x) (Ioi 0) := by
    intro x (hx : 0 < x)
    have hev : (fun y ↦ Real.sqrt y * evenSincSqrt y) =ᶠ[𝓝 x] fun y ↦ Real.sin (Real.sqrt y) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : 0 < y)
      simpa [Real.sq_sqrt hy.le] using mul_evenSincSqrt_sq (Real.sqrt y)
    have hd1 := (Real.hasDerivAt_sqrt hx.ne').mul
      (contDiff_evenSincSqrt.differentiable (by simp) x).hasDerivAt
    have hd2 := (Real.hasDerivAt_sin (Real.sqrt x)).comp x (Real.hasDerivAt_sqrt hx.ne')
    have hm := congrArg (fun z ↦ 2 * Real.sqrt x * z) ((hev.hasDerivAt_iff.mp hd1).unique hd2)
    have hcos : evenCosSqrt x = Real.cos (Real.sqrt x) := by
      rw [← evenCosSqrt_sq (Real.sqrt x), Real.sq_sqrt hx.le]
    have : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    rw [show Real.cos (Real.sqrt x) = evenCosSqrt x from hcos.symm] at hm
    have h1 : 2 * Real.sqrt x * (1 / (2 * Real.sqrt x) * evenSincSqrt x +
        Real.sqrt x * deriv evenSincSqrt x) =
        evenSincSqrt x + 2 * (Real.sqrt x * Real.sqrt x) * deriv evenSincSqrt x := by field_simp
    have h2 : 2 * Real.sqrt x * (evenCosSqrt x * (1 / (2 * Real.sqrt x))) = evenCosSqrt x := by
      field_simp
    rw [h1, Real.mul_self_sqrt hx.le, h2] at hm
    change 2 * (evenSincSqrt x + x * deriv evenSincSqrt x) = evenCosSqrt x + evenSincSqrt x
    linarith
  have hcl : closure (Ioi (0 : ℝ)) = Ici 0 := by simp
  exact (hcl ▸ h_on.closure (continuous_const.mul (contDiff_evenSincSqrt.continuous.add
    (continuous_id.mul (contDiff_evenSincSqrt.continuous_deriv (by simp)))))
    (contDiff_evenCosSqrt.continuous.add contDiff_evenSincSqrt.continuous)) hs

private def cgDx : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private def cgDy : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def cgDz : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def trigOvertwistedCLM (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  let s := p.1 ^ 2 + p.2.1 ^ 2
  (-evenSincSqrt s * p.2.1) • cgDx + (evenSincSqrt s * p.1) • cgDy + evenCosSqrt s • cgDz

private def trigOvertwistedFun (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ × ℝ) ℝ (0 : Fin 1) (trigOvertwistedCLM p)

private theorem contDiff_trigOvertwistedFun : ContDiff ℝ ∞ trigOvertwistedFun := by
  refine (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℝ × ℝ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp ?_
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 + p.2.1 ^ 2) :=
    (contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)
  have hc1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ -evenSincSqrt (p.1 ^ 2 + p.2.1 ^ 2) * p.2.1) :=
    (contDiff_evenSincSqrt.comp hs).neg.mul (contDiff_fst.comp contDiff_snd)
  have hc2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ evenSincSqrt (p.1 ^ 2 + p.2.1 ^ 2) * p.1) :=
    (contDiff_evenSincSqrt.comp hs).mul contDiff_fst
  have hc3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ evenCosSqrt (p.1 ^ 2 + p.2.1 ^ 2)) :=
    contDiff_evenCosSqrt.comp hs
  exact ((hc1.smul contDiff_const).add (hc2.smul contDiff_const)).add (hc3.smul contDiff_const)

/-- Geiges' **standard trigonometric overtwisted contact one-form**
$\alpha_{\mathrm{ot}} = \cos r\,dz + r\sin r\,d\theta =
f(x^2 + y^2)\,dz + g(x^2 + y^2)(x\,dy - y\,dx)$ on $\mathbb{R}^3$. -/
def standardOvertwistedR3 : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  ⟨trigOvertwistedFun,
    (isSmoothForm_modelSpace_iff.mpr contDiff_trigOvertwistedFun).mem_smoothBundleForms⟩

/-- Pointwise coordinate evaluation of `ContactThreeManifold.standardOvertwistedR3`. -/
@[simp, grind =]
theorem standardOvertwistedR3_apply (p : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    standardOvertwistedR3.1 p ![v] =
      evenCosSqrt (p.1 ^ 2 + p.2.1 ^ 2) * v.2.2 +
        evenSincSqrt (p.1 ^ 2 + p.2.1 ^ 2) * (p.1 * v.2.1 - p.2.1 * v.1) := by
  change trigOvertwistedFun p ![v] = _
  simp only [trigOvertwistedFun, trigOvertwistedCLM, cgDx, cgDy, cgDz,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, add_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  let u : ℝ × ℝ × ℝ := v
  change (-evenSincSqrt (p.1 ^ 2 + p.2.1 ^ 2) * p.2.1) * u.1 +
      (evenSincSqrt (p.1 ^ 2 + p.2.1 ^ 2) * p.1) * u.2.1 +
      evenCosSqrt (p.1 ^ 2 + p.2.1 ^ 2) * u.2.2 =
    evenCosSqrt (p.1 ^ 2 + p.2.1 ^ 2) * u.2.2 +
      evenSincSqrt (p.1 ^ 2 + p.2.1 ^ 2) * (p.1 * u.2.1 - p.2.1 * u.1)
  ring

/-- Planar embedding $(u, v) \mapsto (\pi u, \pi v, 0)$ of the **standard overtwisted disk**
$\Delta_{\mathrm{ot}} = \{z = 0,\; r \le \pi\}$ into $\mathbb{R}^3$. -/
@[expose] def standardOvertwistedDiskMap (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.pi * q.1, Real.pi * q.2, 0)

private theorem mextDeriv_standardOvertwistedR3_apply (p : ℝ × ℝ × ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    let s := p.1 ^ 2 + p.2.1 ^ 2
    mextDeriv standardOvertwistedR3.1 p ![v, w] =
      (evenCosSqrt s + evenSincSqrt s) * (v.1 * w.2.1 - v.2.1 * w.1) -
        p.2.1 * evenSincSqrt s * (v.2.1 * w.2.2 - v.2.2 * w.2.1) +
        p.1 * evenSincSqrt s * (v.2.2 * w.1 - v.1 * w.2.2) := by
  intro s
  have hs_nn : 0 ≤ s := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hf_d : HasDerivAt evenCosSqrt (-(2⁻¹ : ℝ) * evenSincSqrt s) s := by
    rw [← deriv_evenCosSqrt_of_nonneg hs_nn]
    exact (contDiff_evenCosSqrt.differentiable (by simp) s).hasDerivAt
  have hg_d : HasDerivAt evenSincSqrt (deriv evenSincSqrt s) s :=
    (contDiff_evenSincSqrt.differentiable (by simp) s).hasDerivAt
  have hrel := deriv_evenSincSqrt_rel_of_nonneg hs_nn
  have hfderiv (u : ℝ × ℝ × ℝ) :
      HasFDerivAt (fun q ↦ trigOvertwistedFun q ![u])
        ((-(2⁻¹ : ℝ) * evenSincSqrt s * (2 * p.1) * u.2.2 +
            deriv evenSincSqrt s * (2 * p.1) * (p.1 * u.2.1 - p.2.1 * u.1) +
            evenSincSqrt s * u.2.1) • cgDx +
          (-(2⁻¹ : ℝ) * evenSincSqrt s * (2 * p.2.1) * u.2.2 +
            deriv evenSincSqrt s * (2 * p.2.1) * (p.1 * u.2.1 - p.2.1 * u.1) -
            evenSincSqrt s * u.1) • cgDy) p := by
    have hfun : (fun q ↦ trigOvertwistedFun q ![u]) =
        fun q ↦ evenCosSqrt (cgDx q ^ 2 + cgDy q ^ 2) * u.2.2 +
          evenSincSqrt (cgDx q ^ 2 + cgDy q ^ 2) * (cgDx q * u.2.1 - cgDy q * u.1) := by
      funext q
      simp only [trigOvertwistedFun, trigOvertwistedCLM, cgDx, cgDy, cgDz,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero, add_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    rw [hfun]
    have hx : HasFDerivAt cgDx cgDx p := cgDx.hasFDerivAt
    have hy : HasFDerivAt cgDy cgDy p := cgDy.hasFDerivAt
    have hs_fd : HasFDerivAt (fun q ↦ cgDx q ^ 2 + cgDy q ^ 2)
        ((2 * p.1) • cgDx + (2 * p.2.1) • cgDy) p := by
      have hx2 : HasFDerivAt (fun q ↦ cgDx q ^ 2) ((2 * p.1) • cgDx) p :=
        (hx.pow 2).congr_fderiv <| ContinuousLinearMap.ext fun z ↦ by
          simp [cgDx, nsmul_eq_mul, smul_eq_mul]
      have hy2 : HasFDerivAt (fun q ↦ cgDy q ^ 2) ((2 * p.2.1) • cgDy) p :=
        (hy.pow 2).congr_fderiv <| ContinuousLinearMap.ext fun z ↦ by
          simp [cgDy, nsmul_eq_mul, smul_eq_mul]
      exact hx2.add hy2
    have h1 := ((hf_d.comp_hasFDerivAt p hs_fd).mul_const u.2.2)
    have h2 := (hg_d.comp_hasFDerivAt p hs_fd).mul ((hx.mul_const u.2.1).sub (hy.mul_const u.1))
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [cgDx, cgDy, add_apply, smul_apply, sub_apply, Pi.sub_apply, Function.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    dsimp only [s]; ring
  let v' : ℝ × ℝ × ℝ := v; let w' : ℝ × ℝ × ℝ := w
  have heq := congrArg (fun A ↦ A ![v, w]) (mextDeriv_eq_extDeriv standardOvertwistedR3.1 p)
  have hr0 : Fin.removeNth 0 ![v', w'] = ![w'] := by funext i; fin_cases i; rfl
  have hr1 : Fin.removeNth 1 ![v', w'] = ![v'] := by funext i; fin_cases i; rfl
  rw [heq]
  change extDeriv trigOvertwistedFun p ![v', w'] =
    (evenCosSqrt s + evenSincSqrt s) * (v'.1 * w'.2.1 - v'.2.1 * w'.1) -
      p.2.1 * evenSincSqrt s * (v'.2.1 * w'.2.2 - v'.2.2 * w'.2.1) +
      p.1 * evenSincSqrt s * (v'.2.2 * w'.1 - v'.1 * w'.2.2)
  rw [extDeriv_apply (contDiff_trigOvertwistedFun.differentiable (by simp) p), Fin.sum_univ_two]
  change (-1 : ℤ) ^ (0 : ℕ) •
      fderiv ℝ (fun q ↦ trigOvertwistedFun q (Fin.removeNth 0 ![v', w'])) p v' +
      (-1 : ℤ) ^ (1 : ℕ) •
      fderiv ℝ (fun q ↦ trigOvertwistedFun q (Fin.removeNth 1 ![v', w'])) p w' = _
  rw [hr0, hr1, (hfderiv w').fderiv, (hfderiv v').fderiv, ← hrel]
  simp only [pow_zero, pow_one, one_smul, neg_smul, add_apply, smul_apply, cgDx, cgDy,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  dsimp only [s]; ring

private theorem contactDet_standardOvertwistedR3_pos {s : ℝ} (hs : 0 ≤ s) :
    0 < s * evenSincSqrt s ^ 2 + evenCosSqrt s ^ 2 + evenCosSqrt s * evenSincSqrt s := by
  let r := Real.sqrt s
  rw [← Real.sq_sqrt hs, evenCosSqrt_sq, evenSincSqrt_sq]
  have hsin2 : r ^ 2 * Real.sinc r ^ 2 + Real.cos r ^ 2 = 1 := by
    rw [show r ^ 2 * Real.sinc r ^ 2 = (r * Real.sinc r) ^ 2 by ring,
      ← evenSincSqrt_sq, mul_evenSincSqrt_sq, Real.sin_sq_add_cos_sq]
  rw [show r ^ 2 * Real.sinc r ^ 2 + Real.cos r ^ 2 + Real.cos r * Real.sinc r =
    1 + Real.cos r * Real.sinc r by linarith]
  by_cases hr0 : r = 0
  · rw [hr0]; simp
  · have : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg s) (Ne.symm hr0)
    rw [show Real.cos r * Real.sinc r = Real.sin (2 * r) / (2 * r) by
      rw [Real.sinc_of_ne_zero hr0, Real.sin_two_mul]; field_simp]
    by_cases hu : 2 * r ≤ 1
    · have hsin : 0 < Real.sin (2 * r) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.two_le_pi])
      linarith [div_pos hsin (by positivity : (0 : ℝ) < 2 * r)]
    · push Not at hu
      have hdiv : -1 < Real.sin (2 * r) / (2 * r) :=
        (lt_div_iff₀ (by positivity)).mpr (by linarith [Real.neg_one_le_sin (2 * r)])
      linarith

/-- Geiges' trigonometric one-form `standardOvertwistedR3` is globally a contact one-form on
$\mathbb{R}^3$. -/
theorem alpha_ot_isContact : standardOvertwistedR3.IsContactForm := by
  refine SmoothForm.isContactForm_iff.mpr fun p ↦ ⟨?_, fun v hv hvw ↦ ?_⟩
  · set s := p.1 ^ 2 + p.2.1 ^ 2
    let e : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
      (-p.2.1 * evenSincSqrt s, p.1 * evenSincSqrt s, evenCosSqrt s + evenSincSqrt s)
    refine ⟨e, ?_⟩
    rw [standardOvertwistedR3_apply]
    have heq : evenCosSqrt s * e.2.2 + evenSincSqrt s * (p.1 * e.2.1 - p.2.1 * e.1) =
        s * evenSincSqrt s ^ 2 + evenCosSqrt s ^ 2 + evenCosSqrt s * evenSincSqrt s := by
      dsimp only [e, s]; ring
    exact (heq ▸ contactDet_standardOvertwistedR3_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
  · rw [standardOvertwistedR3_apply] at hv
    set s := p.1 ^ 2 + p.2.1 ^ 2
    set a₁ := -p.2.1 * evenSincSqrt s; set a₂ := p.1 * evenSincSqrt s; set a₃ := evenCosSqrt s
    set b₃ := evenCosSqrt s + evenSincSqrt s
    let w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
      (v.2.1 * a₃ - v.2.2 * a₂, v.2.2 * a₁ - v.1 * a₃, v.1 * a₂ - v.2.1 * a₁)
    have hd := hvw w (by rw [standardOvertwistedR3_apply]; dsimp only [w, a₁, a₂, a₃, s]; ring)
    rw [mextDeriv_standardOvertwistedR3_apply] at hd
    let u : ℝ × ℝ × ℝ := v
    have hlag : b₃ * (u.1 * (u.2.2 * a₁ - u.1 * a₃) - u.2.1 * (u.2.1 * a₃ - u.2.2 * a₂)) +
        a₁ * (u.2.1 * (u.1 * a₂ - u.2.1 * a₁) - u.2.2 * (u.2.2 * a₁ - u.1 * a₃)) +
        a₂ * (u.2.2 * (u.2.1 * a₃ - u.2.2 * a₂) - u.1 * (u.1 * a₂ - u.2.1 * a₁)) =
        (a₁ * u.1 + a₂ * u.2.1 + b₃ * u.2.2) *
          (evenCosSqrt s * u.2.2 + evenSincSqrt s * (p.1 * u.2.1 - p.2.1 * u.1)) -
        (s * evenSincSqrt s ^ 2 + evenCosSqrt s ^ 2 + evenCosSqrt s * evenSincSqrt s) *
          (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) := by dsimp only [a₁, a₂, a₃, b₃, s]; ring
    have hd' : b₃ * (u.1 * (u.2.2 * a₁ - u.1 * a₃) - u.2.1 * (u.2.1 * a₃ - u.2.2 * a₂)) +
        a₁ * (u.2.1 * (u.1 * a₂ - u.2.1 * a₁) - u.2.2 * (u.2.2 * a₁ - u.1 * a₃)) +
        a₂ * (u.2.2 * (u.2.1 * a₃ - u.2.2 * a₂) - u.1 * (u.1 * a₂ - u.2.1 * a₁)) = 0 := by
      dsimp only [u, a₁, a₂, b₃, w] at hd ⊢; linarith
    have hv' : evenCosSqrt s * u.2.2 + evenSincSqrt s * (p.1 * u.2.1 - p.2.1 * u.1) = 0 := hv
    rw [hlag, hv', mul_zero, zero_sub, neg_eq_zero] at hd'
    have hsq0 : u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = 0 := (mul_eq_zero.mp hd').resolve_left
      (contactDet_standardOvertwistedR3_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
    change u = (0, 0, 0)
    exact Prod.ext (by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2])
      (Prod.ext (by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2])
        (by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]))

private def otDiskCLM : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (Real.pi • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((Real.pi • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))

private theorem coe_otDiskCLM : ⇑otDiskCLM = standardOvertwistedDiskMap := by
  funext q; simp [otDiskCLM, standardOvertwistedDiskMap]

private theorem mem_range_mfderiv_standardOvertwistedDiskMap (q : ℝ × ℝ)
    (w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (standardOvertwistedDiskMap q)) :
    w ∈ LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      standardOvertwistedDiskMap q).toLinearMap ↔ w.2.2 = 0 := by
  have hmf : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) standardOvertwistedDiskMap q = otDiskCLM := by
    rw [← coe_otDiskCLM, mfderiv_eq_fderiv, otDiskCLM.fderiv]; rfl
  constructor
  · rintro ⟨u, hu⟩
    rw [hmf] at hu
    change (Real.pi * u.1, Real.pi * u.2, (0 : ℝ)) = (w : ℝ × ℝ × ℝ) at hu
    exact (congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) hu).symm
  · intro hw0
    refine ⟨(w.1 / Real.pi, w.2.1 / Real.pi), ?_⟩
    rw [hmf]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    change (Real.pi * (w.1 / Real.pi), Real.pi * (w.2.1 / Real.pi), (0 : ℝ)) = (w : ℝ × ℝ × ℝ)
    exact Prod.ext (mul_div_cancel₀ _ hpi) (Prod.ext (mul_div_cancel₀ _ hpi) hw0.symm)

/-- The planar map `standardOvertwistedDiskMap` $(u, v) \mapsto (\pi u, \pi v, 0)$ is an
overtwisted disk for `standardOvertwistedR3`. -/
theorem isOvertwistedDisk_standardOvertwistedDiskMap :
    IsOvertwistedDisk 𝓘(ℝ, ℝ × ℝ × ℝ) standardOvertwistedR3 standardOvertwistedDiskMap := by
  have hmf (q : ℝ × ℝ) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) standardOvertwistedDiskMap q = otDiskCLM := by
    rw [← coe_otDiskCLM, mfderiv_eq_fderiv, otDiskCLM.fderiv]; rfl
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [isOvertwistedDisk_iff]
  refine ⟨by simp, alpha_ot_isContact, ⟨univ, isOpen_univ, subset_univ _, ?_, fun q _ ↦ ?_⟩,
    fun q₁ _ q₂ _ hq ↦ Prod.ext (mul_left_cancel₀ hpi (congrArg Prod.fst hq))
      (mul_left_cancel₀ hpi (congrArg (Prod.fst ∘ Prod.snd) hq)),
    fun q hq1 ↦ ?_, ?_, fun q hq0 hq1 ↦ ⟨?_, fun heq ↦ ?_⟩⟩
  · rw [← coe_otDiskCLM]; exact otDiskCLM.contDiff.contMDiff.contMDiffOn
  · rw [hmf q]; intro u₁ u₂ hu
    change (Real.pi * u₁.1, Real.pi * u₁.2, (0 : ℝ)) =
      (Real.pi * u₂.1, Real.pi * u₂.2, (0 : ℝ)) at hu
    exact Prod.ext (mul_left_cancel₀ hpi (congrArg Prod.fst hu))
      (mul_left_cancel₀ hpi (congrArg (Prod.fst ∘ Prod.snd) hu))
  · ext w
    rw [mem_range_mfderiv_standardOvertwistedDiskMap, SmoothForm.mem_kerDistribution,
      standardOvertwistedR3_apply,
      show (standardOvertwistedDiskMap q).1 ^ 2 + (standardOvertwistedDiskMap q).2.1 ^ 2 =
        Real.pi ^ 2 by
        dsimp only [standardOvertwistedDiskMap]
        linear_combination Real.pi ^ 2 * hq1,
      evenCosSqrt_sq, evenSincSqrt_sq, Real.cos_pi, Real.sinc_of_ne_zero hpi, Real.sin_pi]; simp
  · ext w
    rw [mem_range_mfderiv_standardOvertwistedDiskMap, SmoothForm.mem_kerDistribution,
      standardOvertwistedR3_apply]
    have hc0 : evenCosSqrt 0 = 1 := by simpa using evenCosSqrt_sq 0
    simp [standardOvertwistedDiskMap, hc0]
  · rw [SmoothForm.mem_kerDistribution, standardOvertwistedR3_apply, hmf q]
    change evenCosSqrt _ * (0 : ℝ) + evenSincSqrt _ *
      ((Real.pi * q.1) * (Real.pi * q.2) - (Real.pi * q.2) * (Real.pi * q.1)) = 0; ring
  · let u_θ : TangentSpace 𝓘(ℝ, ℝ × ℝ) q := (-q.2, q.1)
    let w_θ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (standardOvertwistedDiskMap q) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) standardOvertwistedDiskMap q u_θ
    have hw_mem : w_θ ∈ LinearMap.range
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) standardOvertwistedDiskMap q).toLinearMap :=
      ⟨u_θ, rfl⟩
    rw [heq, SmoothForm.mem_kerDistribution, standardOvertwistedR3_apply] at hw_mem
    let r := Real.pi * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
    have hsq : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt hq0.le
    have hr2 : (standardOvertwistedDiskMap q).1 ^ 2 + (standardOvertwistedDiskMap q).2.1 ^ 2 =
        r ^ 2 := by
      dsimp only [standardOvertwistedDiskMap, r]; linear_combination -Real.pi ^ 2 * hsq
    let w_θ' : ℝ × ℝ × ℝ := w_θ
    have hw_eq : w_θ' = (-Real.pi * q.2, Real.pi * q.1, 0) := by
      have h1 : w_θ' = standardOvertwistedDiskMap (-q.2, q.1) := by
        dsimp only [w_θ', w_θ, u_θ]; rw [hmf q]; exact congrFun coe_otDiskCLM (-q.2, q.1)
      rw [h1]; exact Prod.ext (by dsimp only [standardOvertwistedDiskMap]; ring) rfl
    have hval : evenCosSqrt ((standardOvertwistedDiskMap q).1 ^ 2 +
          (standardOvertwistedDiskMap q).2.1 ^ 2) * w_θ.2.2 +
        evenSincSqrt ((standardOvertwistedDiskMap q).1 ^ 2 +
          (standardOvertwistedDiskMap q).2.1 ^ 2) *
          ((standardOvertwistedDiskMap q).1 * w_θ.2.1 -
            (standardOvertwistedDiskMap q).2.1 * w_θ.1) = r ^ 2 * Real.sinc r := by
      rw [hr2, evenSincSqrt_sq]
      change evenCosSqrt (r ^ 2) * w_θ'.2.2 +
        Real.sinc r * ((Real.pi * q.1) * w_θ'.2.1 - (Real.pi * q.2) * w_θ'.1) = r ^ 2 * Real.sinc r
      rw [hw_eq]; dsimp only [r]; linear_combination -Real.sinc r * Real.pi ^ 2 * hsq
    have hr_pos : 0 < r := mul_pos Real.pi_pos (Real.sqrt_pos.mpr hq0)
    have hsqrt_lt : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) < 1 := by
      nlinarith [hsq, Real.sqrt_nonneg (q.1 ^ 2 + q.2 ^ 2)]
    have hr_lt : |r| < Real.pi := by
      rw [abs_of_pos hr_pos]; dsimp only [r]; nlinarith [Real.pi_pos, hsqrt_lt]
    linarith [hval ▸ hw_mem, mul_pos (sq_pos_of_pos hr_pos) (Real.sinc_pos hr_lt)]

/-- $(\mathbb{R}^3, \alpha_{\mathrm{ot}})$ is an overtwisted contact three-manifold. -/
theorem standardOvertwistedR3_isOvertwisted :
    IsOvertwisted 𝓘(ℝ, ℝ × ℝ × ℝ) standardOvertwistedR3 :=
  isOvertwisted_iff.mpr ⟨standardOvertwistedDiskMap, isOvertwistedDisk_standardOvertwistedDiskMap⟩

/-- $(\mathbb{R}^3, \alpha_{\mathrm{ot}})$ is not tight. -/
theorem not_isTight_standardOvertwistedR3 :
    ¬ IsTight 𝓘(ℝ, ℝ × ℝ × ℝ) standardOvertwistedR3 := fun ht ↦
  (isTight_iff.mp ht).2.2 standardOvertwistedR3_isOvertwisted

end StandardAndOvertwistedR3

/-! ### 2. Contact Hamiltonian Bijection, Convex Surfaces, and Dividing Multicurves -/

section ContactHamiltonianAndConvex

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

variable (I) in
/-- A smooth vector field $X$ on $(Y, \alpha)$ is a **contact vector field** if $\mathcal{L}_X
\alpha = g \alpha$ for some function $g \colon Y \to \mathbb{R}$. -/
@[expose] def IsContactVectorField (α : SmoothForm I Y ℝ 1) (X : (y : Y) → TangentSpace I y) :
    Prop :=
  ContMDiff I I.tangent ∞ (T% X) ∧ ∃ g : Y → ℝ, mlieDerivForm X α.1 = fun y ↦ g y • α.1 y

/-- Equivalence characterization of `ContactThreeManifold.IsContactVectorField`. -/
@[simp, grind =]
theorem isContactVectorField_iff {α : SmoothForm I Y ℝ 1} {X : (y : Y) → TangentSpace I y} :
    IsContactVectorField I α X ↔
      ContMDiff I I.tangent ∞ (T% X) ∧
        ∃ g : Y → ℝ, mlieDerivForm X α.1 = fun y ↦ g y • α.1 y := Iff.rfl

variable (I) in
/-- Smooth contact vector fields on $(Y, \alpha)$ form an $\mathbb{R}$-submodule
$\mathfrak{X}_{\mathrm{cont}}(Y, \alpha)$. -/
def contactVectorFieldSubmodule (α : SmoothForm I Y ℝ 1) :
    Submodule ℝ ((y : Y) → TangentSpace I y) where
  carrier := {X | IsContactVectorField I α X}
  zero_mem' := by
    refine ⟨Bundle.contMDiff_zeroSection ℝ (TangentSpace I), fun _ ↦ 0, ?_⟩
    funext y; ext v; obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, by ext i; fin_cases i; rfl⟩
    have hf0 : ∀ z : Y, α.1 z ![(0 : (z : Y) → TangentSpace I z) z] = (0 : ℝ) := fun z ↦
      (α.1 z).toContinuousMultilinearMap.map_coord_zero 0 rfl
    have hz_sm : ContMDiff I I.tangent ∞ (T% (0 : (z : Y) → TangentSpace I z)) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace I)
    have hm0 : (mextDeriv α.1 y) ![(0 : TangentSpace I y), w] = 0 :=
      (mextDeriv α.1 y).toContinuousMultilinearMap.map_coord_zero 0 rfl
    rw [mlieDerivForm_apply_eq_mextDeriv_add hf0 (α.mdifferentiableAt y)
      ((hz_sm y).mdifferentiableAt (by simp))]
    dsimp only [Pi.zero_apply]; rw [hm0, mvfderiv_const]; simp
  add_mem' := by
    rintro X₁ X₂ ⟨hX₁, g₁, hg₁⟩ ⟨hX₂, g₂, hg₂⟩
    refine ⟨hX₁.add_section hX₂, fun y ↦ g₁ y + g₂ y, funext fun y ↦ ?_⟩
    rw [mlieDerivForm_add_left α.1 ((hX₁ y).mdifferentiableAt (by simp))
      ((hX₂ y).mdifferentiableAt (by simp)), congrFun hg₁ y, congrFun hg₂ y, add_smul]
  smul_mem' := by
    rintro c X ⟨hX, g, hg⟩
    have hcX := (contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ fun _ : Y ↦ c).smul_section hX
    refine ⟨hcX, fun y ↦ c * g y, funext fun y ↦ ?_⟩
    ext v; obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, by ext i; fin_cases i; rfl⟩
    let f : Y → ℝ := fun z ↦ α.1 z ![X z]
    have hcf : ∀ z : Y, α.1 z ![(c • X) z] = (c • f) z := fun z ↦ by
      dsimp only [f, Pi.smul_apply]
      rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
        map_smul]
    rw [mlieDerivForm_apply_eq_mextDeriv_add hcf (α.mdifferentiableAt y)
      ((hcX y).mdifferentiableAt (by simp))]
    have hm2 : mextDeriv α.1 y ![(c • X) y, w] = c * mextDeriv α.1 y ![X y, w] := by
      have hup : (![c • X y, w] : Fin 2 → TangentSpace I y) =
          Function.update ![X y, w] 0 (c • X y) := by ext i; fin_cases i <;> rfl
      have h0 : Function.update ![X y, w] 0 (X y) = ![X y, w] := by ext i; fin_cases i <;> rfl
      rw [Pi.smul_apply, hup, (mextDeriv α.1 y).map_update_smul ![X y, w] 0 c (X y), h0,
        smul_eq_mul]
    rw [hm2, mvfderiv_const_smul_field]
    have hL := mlieDerivForm_apply_eq_mextDeriv_add (f := f) (fun _ ↦ rfl) (α.mdifferentiableAt y)
      ((hX y).mdifferentiableAt (by simp)) w
    have hg_eval : mlieDerivForm X α.1 y ![w] = g y * α.1 y ![w] := by rw [congrFun hg y]; simp
    rw [hg_eval] at hL
    simp only [smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    linear_combination -c * hL

/-- **Contact vector field / contact Hamiltonian linear isomorphism**
(Geiges, *An Introduction to Contact Topology*, Theorem 2.3.1): on any finite-dimensional contact
manifold $(Y, \alpha)$, evaluating $X \mapsto \alpha(X)$ defines an $\mathbb{R}$-linear isomorphism
$\mathfrak{X}_{\mathrm{cont}}(Y, \alpha) \simeq_{\mathbb{R}} C^\infty(Y)$ with inverse
$H \mapsto X_H$. -/
def contactVectorFieldEquivHamiltonian [FiniteDimensional ℝ E] {α : SmoothForm I Y ℝ 1}
    (hα : α.IsContactForm) : contactVectorFieldSubmodule I α ≃ₗ[ℝ] C^∞⟮I, Y; ℝ⟯ where
  toFun X := ⟨fun y ↦ α.1 y ![X.1 y], fun y ↦
    ((contMDiffAt_totalSpace_iff.mp (((SmoothForm.degreeOneEquiv α).contMDiff.clm_bundle_apply
      (E₂ := Trivial Y ℝ) X.2.1) y)).2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [Trivial.eq_trivialization Y ℝ])⟩
  map_add' X₁ X₂ := ContMDiffMap.ext fun y ↦ by
    change α.1 y ![X₁.1 y + X₂.1 y] = α.1 y ![X₁.1 y] + α.1 y ![X₂.1 y]
    simp only [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_add]
  map_smul' c X := ContMDiffMap.ext fun y ↦ by
    change α.1 y ![c • X.1 y] = c • α.1 y ![X.1 y]
    simp only [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul]
  invFun H := ⟨α.contactHamiltonianVectorField H, by
    have hX_sm := hα.contMDiff_contactHamiltonianVectorField le_rfl (by simpa using H.contMDiff)
    exact ⟨hX_sm, _, (hα.isContactHamiltonianVectorField_contactHamiltonianVectorField H)
      |>.mlieDerivForm_eq (hX_sm.mdifferentiable (by simp))⟩⟩
  left_inv X := by
    obtain ⟨hX_sm, _, hg⟩ := X.2
    exact Subtype.ext (hα.eq_contactHamiltonianVectorField_of_mlieDerivForm_eq_smul
      (hX_sm.mdifferentiable (by simp)) hg).symm
  right_inv H := ContMDiffMap.ext fun y ↦ hα.apply_contactHamiltonianVectorField H y

variable (I) in
/-- A smoothly embedded surface $\iota \colon \Sigma \hookrightarrow Y$ in $(Y, \alpha)$ is a
**Giroux convex surface** if there exists a smooth contact vector field $X$ for $\alpha$ that is
transverse to $\iota$ everywhere along $\Sigma$. -/
@[expose] def IsConvexSurface {E_S H_S S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S) [TopologicalSpace S]
    [ChartedSpace H_S S] (α : SmoothForm I Y ℝ 1) (ι : S → Y) : Prop :=
  IsSmoothEmbedding I_S I ∞ ι ∧
    ∃ X : (y : Y) → TangentSpace I y, IsContactVectorField I α X ∧ IsTransverseAlong I_S X ι

/-- Equivalence characterization of `ContactThreeManifold.IsConvexSurface`. -/
@[simp, grind =]
theorem isConvexSurface_iff {E_S H_S S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [TopologicalSpace S]
    [ChartedSpace H_S S] {α : SmoothForm I Y ℝ 1} {ι : S → Y} :
    IsConvexSurface I I_S α ι ↔
      IsSmoothEmbedding I_S I ∞ ι ∧
        ∃ X : (y : Y) → TangentSpace I y,
          IsContactVectorField I α X ∧ IsTransverseAlong I_S X ι := Iff.rfl

/-- **Giroux dividing set** $\Gamma_\Sigma(\iota, X) = \{p \in \Sigma \mid \alpha_{\iota(p)}(
X_{\iota(p)}) = 0\}$ of a surface $\iota \colon \Sigma \to Y$ with respect to $X$. -/
@[expose] def dividingSet {S : Type*} (α : SmoothForm I Y ℝ 1) (ι : S → Y)
    (X : (y : Y) → TangentSpace I y) : Set S :=
  {p : S | α.1 (ι p) ![X (ι p)] = 0}

/-- Definitional unfolding of `ContactThreeManifold.dividingSet`. -/
theorem dividingSet_def {S : Type*} (α : SmoothForm I Y ℝ 1) (ι : S → Y)
    (X : (y : Y) → TangentSpace I y) :
    dividingSet α ι X = {p : S | α.1 (ι p) ![X (ι p)] = 0} := rfl

/-- Membership characterization of `ContactThreeManifold.dividingSet`. -/
@[simp, grind =]
theorem mem_dividingSet_iff {S : Type*} {α : SmoothForm I Y ℝ 1} {ι : S → Y}
    {X : (y : Y) → TangentSpace I y} {p : S} :
    p ∈ dividingSet α ι X ↔ α.1 (ι p) ![X (ι p)] = 0 := Iff.rfl

/-- Positive Giroux region $R_+ = \{p \in \Sigma \mid \alpha_{\iota(p)}(X_{\iota(p)}) > 0\}$. -/
@[expose] def positiveRegion {S : Type*} (α : SmoothForm I Y ℝ 1) (ι : S → Y)
    (X : (y : Y) → TangentSpace I y) : Set S :=
  {p : S | 0 < α.1 (ι p) ![X (ι p)]}

/-- Negative Giroux region $R_- = \{p \in \Sigma \mid \alpha_{\iota(p)}(X_{\iota(p)}) < 0\}$. -/
@[expose] def negativeRegion {S : Type*} (α : SmoothForm I Y ℝ 1) (ι : S → Y)
    (X : (y : Y) → TangentSpace I y) : Set S :=
  {p : S | α.1 (ι p) ![X (ι p)] < 0}

/-- **Pairwise-disjoint Giroux dividing partition** $\Sigma = \Gamma_\Sigma \sqcup R_+ \sqcup R_-$.
-/
theorem dividingPartition {S : Type*} (α : SmoothForm I Y ℝ 1) (ι : S → Y)
    (X : (y : Y) → TangentSpace I y) :
    dividingSet α ι X ∪ positiveRegion α ι X ∪ negativeRegion α ι X = univ ∧
      Disjoint (dividingSet α ι X) (positiveRegion α ι X) ∧
      Disjoint (dividingSet α ι X) (negativeRegion α ι X) ∧
      Disjoint (positiveRegion α ι X) (negativeRegion α ι X) := by
  refine ⟨?_, Set.disjoint_left.mpr fun p h0 hpos ↦ ?_,
    Set.disjoint_left.mpr fun p h0 hneg ↦ ?_, Set.disjoint_left.mpr fun p hpos hneg ↦ ?_⟩
  · ext p
    simp only [mem_union, mem_dividingSet_iff, positiveRegion, negativeRegion, mem_ofPred_eq,
      mem_univ, iff_true]
    rcases lt_trichotomy (α.1 (ι p) ![X (ι p)]) 0 with hlt | heq | hgt
    · exact Or.inr hlt
    · exact Or.inl (Or.inl heq)
    · exact Or.inl (Or.inr hgt)
  · simp only [mem_dividingSet_iff, positiveRegion, mem_ofPred_eq] at h0 hpos; linarith
  · simp only [mem_dividingSet_iff, negativeRegion, mem_ofPred_eq] at h0 hneg; linarith
  · simp only [positiveRegion, negativeRegion, mem_ofPred_eq] at hpos hneg; linarith

private def collarDt : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1 :=
  SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
    (ContinuousLinearMap.id ℝ ℝ))

private def collarPullFun {E_S H_S S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [TopologicalSpace S]
    [ChartedSpace H_S S] (u : C^∞⟮I_S, S; ℝ⟯) :
    C^∞⟮I_S.prod 𝓘(ℝ, ℝ), S × ℝ; ℝ⟯ :=
  ⟨u ∘ Prod.fst, u.contMDiff.comp contMDiff_fst⟩

/-- **Vertically invariant Giroux collar one-form** $\tilde{\alpha} = u(x)\,dt + \beta(x)$ on
$\Sigma \times \mathbb{R}$. -/
def verticallyInvariantCollarForm {E_S H_S S : Type*} [NormedAddCommGroup E_S]
    [NormedSpace ℝ E_S] [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    (u : C^∞⟮I_S, S; ℝ⟯) (β : SmoothForm I_S S ℝ 1) :
    SmoothForm (I_S.prod 𝓘(ℝ, ℝ)) (S × ℝ) ℝ 1 :=
  SmoothForm.funSMulₗ (collarPullFun u)
    (SmoothForm.mpullback (Prod.snd : S × ℝ → ℝ) contMDiff_snd collarDt) +
    SmoothForm.mpullback (Prod.fst : S × ℝ → S) contMDiff_fst β

private def collarVerticalField {E_S H_S S : Type*} [NormedAddCommGroup E_S]
    [NormedSpace ℝ E_S] [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
    [TopologicalSpace S] [ChartedSpace H_S S] :
    (q : S × ℝ) → TangentSpace (I_S.prod 𝓘(ℝ, ℝ)) q :=
  Manifold.prodVectorField (fun x : S ↦ (0 : TangentSpace I_S x))
    (fun t : ℝ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ))

private theorem verticallyInvariantCollarForm_apply {E_S H_S S : Type*} [NormedAddCommGroup E_S]
    [NormedSpace ℝ E_S] [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    (u : C^∞⟮I_S, S; ℝ⟯) (β : SmoothForm I_S S ℝ 1) (q : S × ℝ)
    (w : TangentSpace (I_S.prod 𝓘(ℝ, ℝ)) q) :
    (verticallyInvariantCollarForm u β).1 q ![w] =
      u q.1 * NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2
          (Manifold.tangentSpaceProdEquiv q w).2 +
        β.1 q.1 ![(Manifold.tangentSpaceProdEquiv q w).1] := by
  rw [verticallyInvariantCollarForm, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, SmoothForm.coe_funSMulₗ]; dsimp only [collarPullFun]
  rw [ContMDiffMap.coeFn_mk, Function.comp_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    SmoothForm.mpullback_apply, SmoothForm.mpullback_apply, collarDt, SmoothForm.const_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.id_apply,
    Matrix.cons_val_zero, mfderiv_fst, mfderiv_snd, Manifold.tangentSpaceProdEquiv_apply]
  refine congrArg₂ (· + ·) rfl (congrArg (β.1 q.1) ?_)
  ext i; fin_cases i; rfl

private theorem mextDeriv_verticallyInvariantCollarForm_vertical {E_S H_S S : Type*}
    [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [TopologicalSpace H_S]
    {I_S : ModelWithCorners ℝ E_S H_S} [TopologicalSpace S] [ChartedSpace H_S S]
    [IsManifold I_S ∞ S] (u : C^∞⟮I_S, S; ℝ⟯) (β : SmoothForm I_S S ℝ 1) (q : S × ℝ)
    (w : TangentSpace (I_S.prod 𝓘(ℝ, ℝ)) q) :
    mextDeriv (verticallyInvariantCollarForm u β).1 q ![collarVerticalField I_S q, w] =
      -mvfderiv I_S u q.1 (Manifold.tangentSpaceProdEquiv q w).1 := by
  let dtPull := SmoothForm.mpullback (I := I_S.prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (Prod.snd : S × ℝ → ℝ) contMDiff_snd collarDt
  let βPull := SmoothForm.mpullback (I := I_S.prod 𝓘(ℝ, ℝ)) (I' := I_S)
    (Prod.fst : S × ℝ → S) contMDiff_fst β
  have hdt_closed : mextDeriv dtPull.1 = 0 := by
    have hc : mextDerivₗ 𝓘(ℝ, ℝ) 1 collarDt = 0 := Subtype.ext
      ((mextDerivₗ_apply 𝓘(ℝ, ℝ) 1 collarDt).trans
        ((SmoothForm.isClosed_def _).1 (SmoothForm.isClosed_const _)))
    have hp : mextDerivₗ (I_S.prod 𝓘(ℝ, ℝ)) 1 dtPull = 0 := by
      rw [SmoothForm.mextDerivₗ_mpullback, hc, map_zero]
    exact (mextDerivₗ_apply _ 1 dtPull).symm.trans (congrArg Subtype.val hp)
  have hβ_vert : mextDeriv βPull.1 q ![collarVerticalField I_S q, w] = 0 := by
    have hp : mextDeriv βPull.1 = (SmoothForm.mpullback (Prod.fst : S × ℝ → S) contMDiff_fst
        (mextDerivₗ I_S 1 β)).1 := by
      rw [← SmoothForm.mextDerivₗ_mpullback]; exact (mextDerivₗ_apply _ 1 βPull).symm
    rw [hp, SmoothForm.mpullback_apply]
    have h0 : mfderiv (I_S.prod 𝓘(ℝ, ℝ)) I_S Prod.fst q (collarVerticalField I_S q) = 0 := by
      rw [mfderiv_fst]; exact Manifold.prodVectorField_fst (I := I_S) (J := 𝓘(ℝ, ℝ)) _ _ q
    exact ((mextDerivₗ I_S 1 β).1 q.1).toContinuousMultilinearMap.map_coord_zero 0
      (by rw [Matrix.cons_val_zero]; exact h0)
  have hsum : mextDeriv (verticallyInvariantCollarForm u β).1 =
      mextDeriv (SmoothForm.funSMulₗ (collarPullFun u) dtPull).1 + mextDeriv βPull.1 := by
    rw [← mextDerivₗ_apply, verticallyInvariantCollarForm, map_add, SmoothForm.add_toRoughForm,
      mextDerivₗ_apply, mextDerivₗ_apply]
  rw [hsum, Pi.add_apply, ContinuousAlternatingMap.add_apply, hβ_vert, add_zero,
    SmoothForm.coe_funSMulₗ, mextDeriv_fun_smul_apply
      (((collarPullFun u).contMDiff.contMDiffAt).mdifferentiableAt (by simp))
      (dtPull.mdifferentiableAt q), hdt_closed]
  simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero]
  have hcoe : ⇑(collarPullFun u) = u ∘ Prod.fst := rfl
  rw [hcoe]
  have hdu_vert : mvfderiv (I_S.prod 𝓘(ℝ, ℝ)) (u ∘ Prod.fst) q (collarVerticalField I_S q) = 0 := by
    rw [mvfderiv_comp_fst_apply]
    exact (congrArg (mvfderiv I_S u q.1)
      (Manifold.prodVectorField_fst (I := I_S) (J := 𝓘(ℝ, ℝ)) _ _ q)).trans (map_zero _)
  have hdu_w : mvfderiv (I_S.prod 𝓘(ℝ, ℝ)) (u ∘ Prod.fst) q w =
      mvfderiv I_S u q.1 (Manifold.tangentSpaceProdEquiv q w).1 := by
    rw [mvfderiv_comp_fst_apply, Manifold.tangentSpaceProdEquiv_apply]
  have hdt_vert : dtPull.1 q ![collarVerticalField I_S q] = 1 := by
    simp only [dtPull, SmoothForm.mpullback_apply, collarDt, SmoothForm.const_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.id_apply,
      Matrix.cons_val_zero]
    have hs : mfderiv (I_S.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd q (collarVerticalField I_S q) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm 1 := by
      rw [mfderiv_snd]; exact Manifold.prodVectorField_snd (I := I_S) (J := 𝓘(ℝ, ℝ)) _ _ q
    rw [hs, ContinuousLinearEquiv.apply_symm_apply]
  rw [hdu_vert, zero_mul, zero_sub, hdu_w, hdt_vert, mul_one, mul_zero, add_zero]

/-- **Vertically invariant Giroux collar properties**: on $\Sigma \times \mathbb{R}$ with
$\tilde{\alpha} = u(x)\,dt + \beta(x)$, the vertical vector field $\partial_t$ is a smooth contact
vector field ($\mathcal{L}_{\partial_t} \tilde{\alpha} = 0$) with Hamiltonian
$\tilde{\alpha}(\partial_t)(x, t) = u(x)$, making $\Sigma \hookrightarrow \Sigma \times \mathbb{R}$,
$x \mapsto (x, 0)$, convex with dividing set $u^{-1}(0)$. -/
theorem convexSurface_verticallyInvariant_collar {E_S H_S S : Type*} [NormedAddCommGroup E_S]
    [NormedSpace ℝ E_S] [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    (u : C^∞⟮I_S, S; ℝ⟯) (β : SmoothForm I_S S ℝ 1) :
    let V_t := Manifold.prodVectorField (fun x : S ↦ (0 : TangentSpace I_S x))
      (fun t : ℝ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ))
    let ι₀ : S → S × ℝ := fun x ↦ (x, 0)
    IsContactVectorField (I_S.prod 𝓘(ℝ, ℝ)) (verticallyInvariantCollarForm u β) V_t ∧
      mlieDerivForm V_t (verticallyInvariantCollarForm u β).1 = 0 ∧
      (∀ q : S × ℝ, (verticallyInvariantCollarForm u β).1 q ![V_t q] = u q.1) ∧
      dividingSet (verticallyInvariantCollarForm u β) ι₀ V_t = (u : S → ℝ) ⁻¹' {0} := by
  intro V_t ι₀
  have hVt_sm : ContMDiff (I_S.prod 𝓘(ℝ, ℝ)) (I_S.prod 𝓘(ℝ, ℝ)).tangent ∞ (T% V_t) :=
    Manifold.contMDiff_prodVectorField (Bundle.contMDiff_zeroSection ℝ (TangentSpace I_S))
      (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const)
  have heval (q : S × ℝ) : (verticallyInvariantCollarForm u β).1 q ![V_t q] = u q.1 := by
    rw [verticallyInvariantCollarForm_apply]; dsimp only [V_t]
    rw [Manifold.tangentSpaceProdEquiv_prodVectorField]; dsimp only
    rw [ContinuousLinearEquiv.apply_symm_apply, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
      map_zero, mul_one, add_zero]
  have hlie : mlieDerivForm V_t (verticallyInvariantCollarForm u β).1 = 0 := by
    funext q; ext v
    obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, by ext i; fin_cases i; rfl⟩
    rw [mlieDerivForm_apply_eq_mextDeriv_add heval
      ((verticallyInvariantCollarForm u β).mdifferentiableAt q)
      ((hVt_sm q).mdifferentiableAt (by simp))]
    change mextDeriv (verticallyInvariantCollarForm u β).1 q ![collarVerticalField I_S q, w] +
      mvfderiv (I_S.prod 𝓘(ℝ, ℝ)) (u ∘ Prod.fst) q w = 0
    rw [mextDeriv_verticallyInvariantCollarForm_vertical]
    have hdu : mvfderiv (I_S.prod 𝓘(ℝ, ℝ)) (u ∘ Prod.fst) q w =
        mvfderiv I_S u q.1 (Manifold.tangentSpaceProdEquiv q w).1 := by
      rw [mvfderiv_comp_fst_apply, Manifold.tangentSpaceProdEquiv_apply]
    rw [hdu, neg_add_cancel]
  refine ⟨⟨hVt_sm, fun _ ↦ 0, by rw [hlie]; funext q; simp⟩, hlie, heval, ?_⟩
  ext x; simp [mem_dividingSet_iff, heval, ι₀]

/-- **Dividing-set regular-value and characteristic-transversality theorem**
(Giroux, *Comment. Math. Helv.* **66** (1991), §I.3; Geiges, Lemma 4.6.11): whenever
$\tilde{\alpha} = u(x)\,dt + \beta(x)$ is a contact form on $\Sigma \times \mathbb{R}$, $0$ is a
regular value of $u \colon \Sigma \to \mathbb{R}$ (so $\Gamma_\Sigma = u^{-1}(0)$ is a smooth
codimension-one submanifold), $\beta_p|_{\ker du_p} \ne 0$ at every $p \in u^{-1}(0)$, and
$u^{-1}(0)$ is nonempty whenever $u$ takes both signs on a preconnected surface $\Sigma$. -/
theorem dividingSet_isEmbeddedMulticurve {E_S H_S S : Type*} [NormedAddCommGroup E_S]
    [NormedSpace ℝ E_S] [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    {u : C^∞⟮I_S, S; ℝ⟯} {β : SmoothForm I_S S ℝ 1}
    (hcf : (verticallyInvariantCollarForm u β).IsContactForm) :
    TauCeti.IsRegularValue I_S 𝓘(ℝ) u 0 ∧
      (∀ p : S, u p = 0 →
        ∃ w : TangentSpace I_S p, mvfderiv I_S u p w = 0 ∧ β.1 p ![w] ≠ 0) ∧
      ([PreconnectedSpace S] → (∃ p_pos p_neg : S, 0 < u p_pos ∧ u p_neg < 0) →
        ((u : S → ℝ) ⁻¹' {0}).Nonempty) := by
  have hkey (p : S) (hp0 : u p = 0) :
      (∃ x₀ : TangentSpace I_S p, β.1 p ![x₀] ≠ 0) ∧
        ∃ v₀ : TangentSpace I_S p, β.1 p ![v₀] = 0 ∧ mvfderiv I_S u p v₀ ≠ 0 := by
    obtain ⟨⟨e, he_ne⟩, hnd⟩ := SmoothForm.isContactForm_iff.mp hcf (p, 0)
    rw [verticallyInvariantCollarForm_apply, hp0, zero_mul, zero_add] at he_ne
    refine ⟨⟨(Manifold.tangentSpaceProdEquiv (p, (0 : ℝ)) e).1, he_ne⟩, ?_⟩
    let vt := collarVerticalField I_S (p, (0 : ℝ))
    have hvt_ker : (verticallyInvariantCollarForm u β).1 (p, 0) ![vt] = 0 := by
      rw [verticallyInvariantCollarForm_apply, hp0, zero_mul, zero_add]
      dsimp only [vt, collarVerticalField]
      rw [Manifold.tangentSpaceProdEquiv_prodVectorField]; dsimp only
      rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_zero]
    have hvt_ne : vt ≠ 0 := fun h0 ↦ by
      let pr₂ : TangentSpace (I_S.prod 𝓘(ℝ, ℝ)) (p, (0 : ℝ)) →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
        (ContinuousLinearMap.snd ℝ (TangentSpace I_S p) (TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))).comp
          (Manifold.tangentSpaceProdEquiv (p, (0 : ℝ))).toContinuousLinearMap
      have hsnd : pr₂ vt = 0 := by rw [h0, map_zero]
      dsimp only [pr₂, vt, collarVerticalField, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe] at hsnd
      rw [Manifold.tangentSpaceProdEquiv_prodVectorField, ContinuousLinearMap.coe_snd'] at hsnd
      dsimp only at hsnd
      have h10 := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)) hsnd
      rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h10
      exact one_ne_zero h10
    by_contra hnot; push Not at hnot
    apply hvt_ne (hnd vt hvt_ker fun w hw_ker ↦ ?_)
    rw [verticallyInvariantCollarForm_apply, hp0, zero_mul, zero_add] at hw_ker
    dsimp only [vt]; rw [mextDeriv_verticallyInvariantCollarForm_vertical, hnot _ hw_ker, neg_zero]
  refine ⟨isRegularValue_iff.mpr fun p hp0 ↦ ?_, fun p hp0 ↦ ?_,
    fun ⟨p_pos, p_neg, hp_pos, hp_neg⟩ ↦ ?_⟩
  · obtain ⟨_, v₀, -, hv₀⟩ := hkey p hp0
    rw [isRegularPoint_iff]; intro r
    let r' : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (u p) r
    refine ⟨(r' / mvfderiv I_S u p v₀) • v₀, ?_⟩
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (u p)).injective
    have hm : mvfderiv I_S u p ((r' / mvfderiv I_S u p v₀) • v₀) = r' := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]
    rw [mvfderiv_apply_eq_mfderiv_apply] at hm
    exact (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (u p) _).trans hm
  · obtain ⟨⟨x₀, hx₀⟩, v₀, hv₀_β, hv₀_du⟩ := hkey p hp0
    let c := mvfderiv I_S u p x₀ / mvfderiv I_S u p v₀
    refine ⟨x₀ - c • v₀, ?_, ?_⟩
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀_du, sub_self]
    · have hlin : β.1 p ![x₀ - c • v₀] = β.1 p ![x₀] - c * β.1 p ![v₀] := by
        simp only [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub, map_smul, smul_eq_mul]
      rw [hlin, hv₀_β, mul_zero, sub_zero]; exact hx₀
  · obtain ⟨q, hq0⟩ := intermediate_value_univ₂ u.contMDiff.continuous
      (continuous_const : Continuous fun _ : S ↦ (0 : ℝ)) hp_neg.le hp_pos.le
    exact ⟨q, by simp [hq0]⟩

end ContactHamiltonianAndConvex

/-! ### 3. Supporting Open Books and Positive Hopf Stabilization -/

section OpenBooksAndStabilization

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

variable (I) in
/-- An open book decomposition $(i_B, \pi)$ on $Y$ **supports** a contact one-form $\alpha$ if
there exists a strictly positive smooth conformal factor $g \in C^\infty(Y, \mathbb{R}_{>0})$ such
that $g \alpha$ is Giroux-compatible with $(i_B, \pi)$. -/
@[expose] def SupportsContact {F H' B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] (J : ModelWithCorners ℝ F H') [TopologicalSpace B] [ChartedSpace H' B]
    [IsManifold J ∞ B] (α : SmoothForm I Y ℝ 1) (i_B : B → Y) (proj : Y → Circle) : Prop :=
  ∃ g : C^∞⟮I, Y; ℝ⟯, (∀ y : Y, 0 < g y) ∧
    IsGirouxCompatible J I (SmoothForm.funSMulₗ g α) i_B proj

/-- Equivalence characterization of `ContactThreeManifold.SupportsContact`. -/
@[simp, grind =]
theorem supportsContact_iff {F H' B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]
    [IsManifold J ∞ B] {α : SmoothForm I Y ℝ 1} {i_B : B → Y} {proj : Y → Circle} :
    SupportsContact I J α i_B proj ↔
      ∃ g : C^∞⟮I, Y; ℝ⟯, (∀ y : Y, 0 < g y) ∧
        IsGirouxCompatible J I (SmoothForm.funSMulₗ g α) i_B proj := Iff.rfl

variable (I) in
/-- **Positive Hopf stabilization** relating open books $(i_{B_0}, \pi_0)$ and $(i_{B_1}, \pi_1)$
on $Y$: they support coorientation-diffeotopic contact forms $\beta_0, \beta_1$, agree outside a
proper regular-closed compact neighborhood $K \subsetneq Y$ ($K^c \setminus \mathrm{range}\,i_{B_0}$
nonempty) of a properly embedded page arc $\gamma \colon [0, 1] \to \pi_0^{-1}(\theta_0)$, and
match $(\{z_0 z_1 = 0\}, z_0 z_1 / \lVert z_0 z_1 \rVert)$ on $\mathrm{int}(K)$ via a positively
contact-oriented partial diffeomorphism $\chi$ into $(S^3, \alpha_{\mathrm{std}})$. -/
@[expose] def PositiveHopfStabilization {B₀ B₁ : Type*}
    [TopologicalSpace B₀] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B₀] [IsManifold (𝓡 1) ∞ B₀]
    [TopologicalSpace B₁] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B₁] [IsManifold (𝓡 1) ∞ B₁]
    (i_B₀ : B₀ → Y) (proj₀ : Y → Circle) (i_B₁ : B₁ → Y) (proj₁ : Y → Circle) : Prop :=
  IsOpenBookDecomposition (𝓡 1) I i_B₀ proj₀ ∧ IsOpenBookDecomposition (𝓡 1) I i_B₁ proj₁ ∧
    ∃ (Ψ Φ_c : Diffeotopy I ∞ Y) (K : Set Y) (γ : ℝ → Y) (θ₀ : Circle)
      (χ : PartialDiffeomorph I (𝓡 3) Y (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) ∞)
      (β₀ β₁ : SmoothForm I Y ℝ 1),
      IsCompact K ∧ closure (interior K) = K ∧ Kᶜ.Nonempty ∧ (Kᶜ \ Set.range i_B₀).Nonempty ∧
      SupportsContact I (𝓡 1) β₀ i_B₀ proj₀ ∧ SupportsContact I (𝓡 1) β₁ i_B₁ proj₁ ∧
      Φ_c.final.PreservesCoorientation β₀ β₁ ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ InjOn γ (Icc 0 1) ∧
      γ 0 ∈ Set.range i_B₀ ∧ γ 1 ∈ Set.range i_B₀ ∧ γ '' Icc 0 1 ⊆ interior K ∧ K ⊆ χ.source ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, γ s ∉ Set.range i_B₀ ∧ proj₀ (γ s) = θ₀) ∧
      (Ψ.final '' Set.range i_B₁) \ K = Set.range i_B₀ \ K ∧
      (∀ y ∉ K ∪ Set.range i_B₀, proj₁ (Ψ.final.symm y) = proj₀ y) ∧
      χ '' ((Ψ.final '' Set.range i_B₁) ∩ interior K) =
        {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
          (z : EuclideanSpace ℂ (Fin 2)) 0 * (z : EuclideanSpace ℂ (Fin 2)) 1 = 0} ∩
          χ '' interior K ∧
      (∀ y ∈ interior K \ (Ψ.final '' Set.range i_B₁), (proj₁ (Ψ.final.symm y) : ℂ) =
        ((χ y : EuclideanSpace ℂ (Fin 2)) 0 * (χ y : EuclideanSpace ℂ (Fin 2)) 1) /
          ‖(χ y : EuclideanSpace ℂ (Fin 2)) 0 * (χ y : EuclideanSpace ℂ (Fin 2)) 1‖) ∧
      ∀ y ∈ interior K, ∃ c : ℝ, 0 < c ∧ TauCeti.mpullback I (𝓡 3) χ
        (SmoothForm.wedge hopfStdForm (mextDerivₗ (𝓡 3) 1 hopfStdForm)).1 y =
          c • (SmoothForm.wedge β₀ (mextDerivₗ I 1 β₀)).1 y

/-- Equivalence characterization of `ContactThreeManifold.PositiveHopfStabilization`. -/
@[grind =]
theorem positiveHopfStabilization_iff {B₀ B₁ : Type*}
    [TopologicalSpace B₀] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B₀] [IsManifold (𝓡 1) ∞ B₀]
    [TopologicalSpace B₁] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B₁] [IsManifold (𝓡 1) ∞ B₁]
    {i_B₀ : B₀ → Y} {proj₀ : Y → Circle} {i_B₁ : B₁ → Y} {proj₁ : Y → Circle} :
    PositiveHopfStabilization I i_B₀ proj₀ i_B₁ proj₁ ↔
      IsOpenBookDecomposition (𝓡 1) I i_B₀ proj₀ ∧ IsOpenBookDecomposition (𝓡 1) I i_B₁ proj₁ ∧
        ∃ (Ψ Φ_c : Diffeotopy I ∞ Y) (K : Set Y) (γ : ℝ → Y) (θ₀ : Circle)
          (χ : PartialDiffeomorph I (𝓡 3) Y (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) ∞)
          (β₀ β₁ : SmoothForm I Y ℝ 1),
          IsCompact K ∧ closure (interior K) = K ∧ Kᶜ.Nonempty ∧ (Kᶜ \ Set.range i_B₀).Nonempty ∧
          SupportsContact I (𝓡 1) β₀ i_B₀ proj₀ ∧ SupportsContact I (𝓡 1) β₁ i_B₁ proj₁ ∧
          Φ_c.final.PreservesCoorientation β₀ β₁ ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ InjOn γ (Icc 0 1) ∧
          γ 0 ∈ Set.range i_B₀ ∧ γ 1 ∈ Set.range i_B₀ ∧ γ '' Icc 0 1 ⊆ interior K ∧
          K ⊆ χ.source ∧ (∀ s ∈ Ioo (0 : ℝ) 1, γ s ∉ Set.range i_B₀ ∧ proj₀ (γ s) = θ₀) ∧
          (Ψ.final '' Set.range i_B₁) \ K = Set.range i_B₀ \ K ∧
          (∀ y ∉ K ∪ Set.range i_B₀, proj₁ (Ψ.final.symm y) = proj₀ y) ∧
          χ '' ((Ψ.final '' Set.range i_B₁) ∩ interior K) =
            {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
              (z : EuclideanSpace ℂ (Fin 2)) 0 * (z : EuclideanSpace ℂ (Fin 2)) 1 = 0} ∩
              χ '' interior K ∧
          (∀ y ∈ interior K \ (Ψ.final '' Set.range i_B₁), (proj₁ (Ψ.final.symm y) : ℂ) =
            ((χ y : EuclideanSpace ℂ (Fin 2)) 0 * (χ y : EuclideanSpace ℂ (Fin 2)) 1) /
              ‖(χ y : EuclideanSpace ℂ (Fin 2)) 0 * (χ y : EuclideanSpace ℂ (Fin 2)) 1‖) ∧
          ∀ y ∈ interior K, ∃ c : ℝ, 0 < c ∧ TauCeti.mpullback I (𝓡 3) χ
            (SmoothForm.wedge hopfStdForm (mextDerivₗ (𝓡 3) 1 hopfStdForm)).1 y =
              c • (SmoothForm.wedge β₀ (mextDerivₗ I 1 β₀)).1 y := Iff.rfl

/-- The Hopf open book `(hopfBinding, hopfPageProj)` on $S^3$ supports `hopfStdForm`. -/
theorem supportsContact_hopf :
    SupportsContact (𝓡 3) (𝓡 1) hopfStdForm hopfBinding hopfPageProj := by
  let oneS3 : C^∞⟮𝓡 3, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1; ℝ⟯ := ⟨fun _ ↦ 1, contMDiff_const⟩
  refine ⟨oneS3, fun _ ↦ one_pos, ?_⟩
  have h1 : SmoothForm.funSMulₗ oneS3 hopfStdForm = hopfStdForm := Subtype.ext <| funext fun z ↦ by
    rw [SmoothForm.coe_funSMulₗ]; dsimp only [oneS3]
    rw [ContMDiffMap.coeFn_mk]; exact one_smul ℝ (hopfStdForm.1 z)
  rw [h1]; exact isGirouxCompatible_hopf

/-- **Gray stability of Giroux-compatible contact forms along convex segments**: on a compact
boundaryless Hausdorff manifold $Y$, any two Giroux-compatible forms $\alpha_0, \alpha_1$ for
$(i_B, \pi)$ whose linear interpolants $(1 - t)\alpha_0 + t\alpha_1$ are contact forms for all
$t \in [0, 1]$ are related by a coorientation-preserving `Diffeotopy`. -/
theorem girouxForms_grayIsotopic_of_convexSegment [FiniteDimensional ℝ E] [I.Boundaryless]
    [CompactSpace Y] [T2Space Y] {F H' B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]
    [IsManifold J ∞ B] {i_B : B → Y} {proj : Y → Circle} {α₀ α₁ : SmoothForm I Y ℝ 1}
    (_h₀ : IsGirouxCompatible J I α₀ i_B proj) (_h₁ : IsGirouxCompatible J I α₁ i_B proj)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • α₀ + t • α₁).IsContactForm) :
    ∃ Φ : Diffeotopy I ∞ Y, Φ.final.PreservesCoorientation α₀ α₁ :=
  (exists_diffeotopy_preservesCoorientation_of_segment hseg).imp fun _ h ↦ h.1

end OpenBooksAndStabilization

/-! ### 4. Cayley–Heisenberg Contact Embedding -/

section CayleyHeisenberg

private def cayleyR (p : ℝ × ℝ × ℝ) : ℝ := 1 + (p.1 ^ 2 + p.2.1 ^ 2) / 4

private def cayleyTau (p : ℝ × ℝ × ℝ) : ℝ := p.1 * p.2.1 / 2 - p.2.2

private def cayleyDenom (p : ℝ × ℝ × ℝ) : ℝ := cayleyR p ^ 2 + cayleyTau p ^ 2

private theorem one_le_cayleyR (p : ℝ × ℝ × ℝ) : 1 ≤ cayleyR p := by
  dsimp only [cayleyR]; linarith [sq_nonneg p.1, sq_nonneg p.2.1]

private theorem one_le_cayleyDenom (p : ℝ × ℝ × ℝ) : 1 ≤ cayleyDenom p := by
  dsimp only [cayleyDenom]; nlinarith [one_le_cayleyR p, sq_nonneg (cayleyTau p)]

private theorem cayleyDenom_pos (p : ℝ × ℝ × ℝ) : 0 < cayleyDenom p :=
  lt_of_lt_of_le one_pos (one_le_cayleyDenom p)

private def realQuadToComplexLp : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun q := WithLp.toLp 2
        ![(q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I, (q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I]
      map_add' q₁ q₂ := by ext i; fin_cases i <;> simp <;> ring
      map_smul' r q := by ext i; fin_cases i <;> simp <;> ring }

@[simp] private theorem realQuadToComplexLp_apply_zero (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    realQuadToComplexLp q 0 = (q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I := by simp [realQuadToComplexLp]

@[simp] private theorem realQuadToComplexLp_apply_one (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    realQuadToComplexLp q 1 = (q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I := by simp [realQuadToComplexLp]

private def cayleyQuad (p : ℝ × ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (((p.1 * cayleyR p + p.2.1 * cayleyTau p) / cayleyDenom p,
      (p.2.1 * cayleyR p - p.1 * cayleyTau p) / cayleyDenom p),
    (((2 - cayleyR p) * cayleyR p - cayleyTau p ^ 2) / cayleyDenom p,
      -2 * cayleyTau p / cayleyDenom p))

private def cayleyAmbient (p : ℝ × ℝ × ℝ) : EuclideanSpace ℂ (Fin 2) :=
  realQuadToComplexLp (cayleyQuad p)

private theorem norm_cayleyAmbient_sq (p : ℝ × ℝ × ℝ) : ‖cayleyAmbient p‖ ^ 2 = 1 := by
  have hd0 : cayleyDenom p ≠ 0 := (cayleyDenom_pos p).ne'
  have hn (a b : ℝ) : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  dsimp only [cayleyAmbient]
  rw [realQuadToComplexLp_apply_zero, realQuadToComplexLp_apply_one, hn, hn]
  dsimp only [cayleyQuad, cayleyDenom, cayleyR, cayleyTau] at hd0 ⊢
  field_simp; ring

/-- **Cayley–Heisenberg contact embedding** $\Psi \colon \mathbb{R}^3 \hookrightarrow S^3 \subset
\mathbb{C}^2$ pulling back `hopfStdForm` to $(R^2 + \tau^2)^{-1}\,\alpha_{\mathrm{std}}$. -/
def cayleyHeisenbergMap (p : ℝ × ℝ × ℝ) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨cayleyAmbient p, by
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_cayleyAmbient_sq p, norm_nonneg (cayleyAmbient p)]⟩

private theorem contDiff_cayleyDenom : ContDiff ℝ ∞ cayleyDenom := by
  have hR : ContDiff ℝ ∞ cayleyR :=
    contDiff_const.add (((contDiff_fst.pow 2).add
      ((contDiff_fst.comp contDiff_snd).pow 2)).div_const 4)
  have hT : ContDiff ℝ ∞ cayleyTau :=
    ((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).div_const 2).sub
      (contDiff_snd.comp contDiff_snd)
  exact (hR.pow 2).add (hT.pow 2)

private theorem contDiff_cayleyAmbient : ContDiff ℝ ∞ cayleyAmbient := by
  have hR : ContDiff ℝ ∞ cayleyR :=
    contDiff_const.add (((contDiff_fst.pow 2).add
      ((contDiff_fst.comp contDiff_snd).pow 2)).div_const 4)
  have hT : ContDiff ℝ ∞ cayleyTau :=
    ((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).div_const 2).sub
      (contDiff_snd.comp contDiff_snd)
  have hD := contDiff_cayleyDenom
  have hd0 : ∀ p, cayleyDenom p ≠ 0 := fun p ↦ (cayleyDenom_pos p).ne'
  have hq : ContDiff ℝ ∞ cayleyQuad :=
    ((((contDiff_fst.mul hR).add ((contDiff_fst.comp contDiff_snd).mul hT)).div hD hd0).prodMk
      ((((contDiff_fst.comp contDiff_snd).mul hR).sub (contDiff_fst.mul hT)).div hD hd0)).prodMk
      (((((contDiff_const.sub hR).mul hR).sub (hT.pow 2)).div hD hd0).prodMk
        ((contDiff_const.mul hT).div hD hd0))
  exact realQuadToComplexLp.contDiff.comp hq

private theorem contMDiff_cayleyHeisenbergMap :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ cayleyHeisenbergMap :=
  ContMDiff.codRestrict_sphere contDiff_cayleyAmbient.contMDiff _

private def cayleyLeftInv (u : EuclideanSpace ℂ (Fin 2)) : ℝ × ℝ × ℝ :=
  let a₀ := (u 0).re; let b₀ := (u 0).im; let a₁ := (u 1).re; let b₁ := (u 1).im
  let Q := (1 + a₁) ^ 2 + b₁ ^ 2
  let x := 2 * (a₀ * (1 + a₁) + b₀ * b₁) / Q; let y := 2 * (b₀ * (1 + a₁) - a₀ * b₁) / Q
  (x, y, x * y / 2 + 2 * b₁ / Q)

private theorem cayleyLeftInv_comp_cayleyAmbient (p : ℝ × ℝ × ℝ) :
    cayleyLeftInv (cayleyAmbient p) = p := by
  have hd0 : cayleyDenom p ≠ 0 := (cayleyDenom_pos p).ne'
  dsimp only [cayleyLeftInv, cayleyAmbient]
  rw [realQuadToComplexLp_apply_zero, realQuadToComplexLp_apply_one]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  have hQ : (1 + (cayleyQuad p).2.1) ^ 2 + (cayleyQuad p).2.2 ^ 2 = 4 / cayleyDenom p := by
    dsimp only [cayleyQuad]; field_simp; dsimp only [cayleyDenom]; ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [hQ]; dsimp only [cayleyQuad]; field_simp; dsimp only [cayleyDenom]; ring
  · rw [hQ]; dsimp only [cayleyQuad]; field_simp; dsimp only [cayleyDenom]; ring
  · rw [hQ]; dsimp only [cayleyQuad]; field_simp; dsimp only [cayleyDenom, cayleyTau]; ring

private def complexCoordCLM (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ :=
  ContinuousLinearMap.restrictScalars ℝ (EuclideanSpace.proj (𝕜 := ℂ) i)

@[simp] private theorem complexCoordCLM_apply (i : Fin 2) (u : EuclideanSpace ℂ (Fin 2)) :
    complexCoordCLM i u = u i := rfl

private theorem contDiffAt_cayleyLeftInv (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ ∞ cayleyLeftInv (cayleyAmbient p) := by
  let re0 := Complex.reCLM.comp (complexCoordCLM 0)
  let im0 := Complex.imCLM.comp (complexCoordCLM 0)
  let re1 := Complex.reCLM.comp (complexCoordCLM 1)
  let im1 := Complex.imCLM.comp (complexCoordCLM 1)
  have hQ_sm : ContDiff ℝ ∞ (fun u ↦ (1 + re1 u) ^ 2 + im1 u ^ 2) :=
    ((contDiff_const.add re1.contDiff).pow 2).add (im1.contDiff.pow 2)
  have hQ_ne : (1 + re1 (cayleyAmbient p)) ^ 2 + im1 (cayleyAmbient p) ^ 2 ≠ 0 := by
    have hd0 : cayleyDenom p ≠ 0 := (cayleyDenom_pos p).ne'
    dsimp only [re1, im1, cayleyAmbient, ContinuousLinearMap.comp_apply, complexCoordCLM_apply,
      Complex.reCLM_apply, Complex.imCLM_apply]
    rw [realQuadToComplexLp_apply_one]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rw [show (1 + (cayleyQuad p).2.1) ^ 2 + (cayleyQuad p).2.2 ^ 2 = 4 / cayleyDenom p by
      dsimp only [cayleyQuad]; field_simp; dsimp only [cayleyDenom]; ring]
    exact div_ne_zero (by norm_num) hd0
  have hx : ContDiffAt ℝ ∞
      (fun u ↦ 2 * (re0 u * (1 + re1 u) + im0 u * im1 u) / ((1 + re1 u) ^ 2 + im1 u ^ 2))
      (cayleyAmbient p) :=
    ((contDiff_const.mul ((re0.contDiff.mul (contDiff_const.add re1.contDiff)).add
      (im0.contDiff.mul im1.contDiff))).contDiffAt).div hQ_sm.contDiffAt hQ_ne
  have hy : ContDiffAt ℝ ∞
      (fun u ↦ 2 * (im0 u * (1 + re1 u) - re0 u * im1 u) / ((1 + re1 u) ^ 2 + im1 u ^ 2))
      (cayleyAmbient p) :=
    ((contDiff_const.mul ((im0.contDiff.mul (contDiff_const.add re1.contDiff)).sub
      (re0.contDiff.mul im1.contDiff))).contDiffAt).div hQ_sm.contDiffAt hQ_ne
  have hb : ContDiffAt ℝ ∞ (fun u ↦ 2 * im1 u / ((1 + re1 u) ^ 2 + im1 u ^ 2))
      (cayleyAmbient p) :=
    (contDiff_const.mul im1.contDiff).contDiffAt.div hQ_sm.contDiffAt hQ_ne
  exact (hx.prodMk (hy.prodMk (((hx.mul hy).div_const (2 : ℝ)).add hb))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private theorem injective_cayleyHeisenbergMap : Injective cayleyHeisenbergMap := fun p₁ p₂ h ↦ by
  have ha : cayleyAmbient p₁ = cayleyAmbient p₂ := congrArg Subtype.val h
  rw [← cayleyLeftInv_comp_cayleyAmbient p₁, ← cayleyLeftInv_comp_cayleyAmbient p₂, ha]

private theorem bijective_mfderiv_cayleyHeisenbergMap (p : ℝ × ℝ × ℝ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) cayleyHeisenbergMap p) := by
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) cayleyHeisenbergMap p) := by
    have hcomp_id : (cayleyLeftInv ∘ Subtype.val) ∘ cayleyHeisenbergMap = _root_.id :=
      funext fun q ↦ cayleyLeftInv_comp_cayleyAmbient q
    have hd1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (cayleyLeftInv ∘ Subtype.val)
        (cayleyHeisenbergMap p) :=
      ((contDiffAt_cayleyLeftInv p).contMDiffAt.mdifferentiableAt (by simp)).comp
        (cayleyHeisenbergMap p) (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) cayleyHeisenbergMap p :=
      (contMDiff_cayleyHeisenbergMap p).mdifferentiableAt (by simp)
    have hmv : mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((cayleyLeftInv ∘ Subtype.val) ∘ cayleyHeisenbergMap) p =
        mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) _root_.id p :=
      Filter.EventuallyEq.mvfderiv_eq (Eventually.of_forall (congrFun hcomp_id))
    refine Function.LeftInverse.injective (g := fun w ↦ (NormedSpace.fromTangentSpace
      (𝕜 := ℝ) p).symm (mvfderiv (𝓡 3) (cayleyLeftInv ∘ Subtype.val) (cayleyHeisenbergMap p) w))
      fun v ↦ ?_
    have hv := congrArg (fun L ↦ L v) hmv
    rw [mvfderiv_comp_apply p hd1 hd2, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, fderiv_id, ContinuousLinearMap.id_apply] at hv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]; exact hv
  have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) =
      Module.finrank ℝ (TangentSpace (𝓡 3) (cayleyHeisenbergMap p)) := by
    rw [finrank_tangentSpace, finrank_tangentSpace]
    change Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)); simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

private theorem im_inner_two_ofReal_add_I (a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℝ) :
    (inner ℂ ((a₀ : ℂ) + b₀ * Complex.I) ((c₀ : ℂ) + d₀ * Complex.I) +
      inner ℂ ((a₁ : ℂ) + b₁ * Complex.I) ((c₁ : ℂ) + d₁ * Complex.I)).im =
      a₀ * d₀ - b₀ * c₀ + (a₁ * d₁ - b₁ * c₁) := by
  rw [Complex.add_im, RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_im, Complex.mul_im,
    Complex.add_re, Complex.mul_re, Complex.neg_im, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private theorem mpullback_cayleyHeisenbergMap_hopfStdForm (p : ℝ × ℝ × ℝ) :
    (SmoothForm.mpullback cayleyHeisenbergMap contMDiff_cayleyHeisenbergMap hopfStdForm).1 p =
      (cayleyDenom p)⁻¹ • standardContactR3.1 p := by
  ext v; obtain ⟨u, rfl⟩ : ∃ u, v = ![u] := ⟨v 0, by ext i; fin_cases i; rfl⟩
  simp only [SmoothForm.mpullback_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    standardContactR3_apply]
  have hhopf : hopfStdForm = (stdComplexEuclideanSymplecticForm 2).sphereContactForm 3 := rfl
  rw [show (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) cayleyHeisenbergMap p (![u] i)) =
    ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) cayleyHeisenbergMap p u] by ext i; fin_cases i; rfl,
    hhopf, SymplecticForm.sphereContactForm_apply]
  let w : ℝ × ℝ × ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) p u
  have hvel : mvfderiv (𝓡 3) ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 →
      EuclideanSpace ℂ (Fin 2)) (cayleyHeisenbergMap p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) cayleyHeisenbergMap p u) = fderiv ℝ cayleyAmbient p w := by
    rw [← mvfderiv_comp_apply p (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero)
      ((contMDiff_cayleyHeisenbergMap p).mdifferentiableAt (by simp)), mvfderiv_eq_fderiv]; rfl
  rw [hvel, stdComplexEuclideanSymplecticForm_eq_im_inner]
  have hx := cgDx.hasFDerivAt (x := p); have hy := cgDy.hasFDerivAt (x := p)
  let dR : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (p.1 / 2) • cgDx + (p.2.1 / 2) • cgDy
  have hR_fd : HasFDerivAt cayleyR dR p :=
    ((((hasFDerivAt_const (1 : ℝ) p).add (((hx.pow 2).add (hy.pow 2)).mul_const (4⁻¹ : ℝ)))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
        simp [cayleyR, cgDx, cgDy, div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun v₀ ↦ by simp [dR, cgDx, cgDy, nsmul_eq_mul, smul_eq_mul]; ring))
  let dT : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (p.2.1 / 2) • cgDx + (p.1 / 2) • cgDy - cgDz
  have hT_fd : HasFDerivAt cayleyTau dT p :=
    (((((hx.mul hy).mul_const (2⁻¹ : ℝ)).sub (cgDz.hasFDerivAt (x := p)))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
        simp [cayleyTau, cgDx, cgDy, cgDz, div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun v₀ ↦ by simp [dT, cgDx, cgDy, cgDz, smul_eq_mul]; ring))
  let dD : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (2 * cayleyR p) • dR + (2 * cayleyTau p) • dT
  have hD_fd : HasFDerivAt cayleyDenom dD p := ((hR_fd.pow 2).add (hT_fd.pow 2)).congr_fderiv <|
    ContinuousLinearMap.ext fun v₀ ↦ by simp [dD, nsmul_eq_mul, smul_eq_mul]
  have hd0 : cayleyDenom p ≠ 0 := (cayleyDenom_pos p).ne'
  have hDinv : HasFDerivAt (fun q ↦ (cayleyDenom q)⁻¹) (-(cayleyDenom p ^ 2)⁻¹ • dD) p :=
    ((hasDerivAt_inv hd0).comp_hasFDerivAt p hD_fd).congr_fderiv <|
      ContinuousLinearMap.ext fun v₀ ↦ by simp [smul_eq_mul]
  have hq0a : HasFDerivAt (fun q ↦ (cayleyQuad q).1.1) _ p :=
    (((hx.mul hR_fd).add (hy.mul hT_fd)).mul hDinv).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [cayleyQuad, cgDx, cgDy, div_eq_mul_inv])
  have hq0b : HasFDerivAt (fun q ↦ (cayleyQuad q).1.2) _ p :=
    (((hy.mul hR_fd).sub (hx.mul hT_fd)).mul hDinv).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [cayleyQuad, cgDx, cgDy, div_eq_mul_inv])
  have hq1a : HasFDerivAt (fun q ↦ (cayleyQuad q).2.1) _ p :=
    (((((hasFDerivAt_const (2 : ℝ) p).sub hR_fd).mul hR_fd).sub (hT_fd.pow 2)).mul hDinv)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [cayleyQuad, div_eq_mul_inv])
  have hq1b : HasFDerivAt (fun q ↦ (cayleyQuad q).2.2) _ p :=
    (((hasFDerivAt_const (-2 : ℝ) p).mul hT_fd).mul hDinv).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [cayleyQuad, div_eq_mul_inv])
  have hA_fd : HasFDerivAt cayleyAmbient _ p :=
    (realQuadToComplexLp.hasFDerivAt.comp p ((hq0a.prodMk hq0b).prodMk
      (hq1a.prodMk hq1b))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have huw : (cayleyDenom p)⁻¹ * (u.2.2 - p.2.1 * u.1) =
      (cayleyDenom p)⁻¹ * (w.2.2 - p.2.1 * w.1) := rfl
  rw [huw, hA_fd.fderiv]
  dsimp only [cayleyHeisenbergMap, cayleyAmbient, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply]
  rw [PiLp.inner_apply, Fin.sum_univ_two, realQuadToComplexLp_apply_zero,
    realQuadToComplexLp_apply_zero, realQuadToComplexLp_apply_one, realQuadToComplexLp_apply_one,
    im_inner_two_ofReal_add_I]
  simp only [add_apply, sub_apply, smul_apply, zero_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    dD, dR, dT, cgDx, cgDy, cgDz, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', nsmul_eq_mul, smul_eq_mul]
  dsimp only [cayleyQuad]; have : cayleyDenom p ^ 2 ≠ 0 := pow_ne_zero 2 hd0
  field_simp; dsimp only [cayleyDenom, cayleyR, cayleyTau]; ring

end CayleyHeisenberg

/-! ### 5. Oriented Contact Three-Forms, Plane-Field Homotopies, and Tight/Overtwisted Separation -/

section EliashbergAndGiroux

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

variable (I) in
/-- A contact one-form $\alpha$ on an oriented three-manifold $(Y, \omega_{\mathrm{vol}})$ is
**positively oriented** if $\alpha \wedge d\alpha = f\,\omega_{\mathrm{vol}}$ for a strictly
positive smooth function $f \in C^\infty(Y, \mathbb{R}_{>0})$. -/
@[expose] def IsPositiveContactThreeForm (ω_vol : SmoothForm I Y ℝ 3)
    (α : SmoothForm I Y ℝ 1) : Prop :=
  α.IsContactForm ∧
    ∃ f : C^∞⟮I, Y; ℝ⟯, (∀ y : Y, 0 < f y) ∧
      SmoothForm.wedge α (mextDerivₗ I 1 α) = SmoothForm.funSMulₗ f ω_vol

/-- Equivalence characterization of `ContactThreeManifold.IsPositiveContactThreeForm`. -/
@[simp, grind =]
theorem isPositiveContactThreeForm_iff {ω_vol : SmoothForm I Y ℝ 3} {α : SmoothForm I Y ℝ 1} :
    IsPositiveContactThreeForm I ω_vol α ↔
      α.IsContactForm ∧
        ∃ f : C^∞⟮I, Y; ℝ⟯, (∀ y : Y, 0 < f y) ∧
          SmoothForm.wedge α (mextDerivₗ I 1 α) = SmoothForm.funSMulₗ f ω_vol := Iff.rfl

variable (I) in
/-- Two nowhere-vanishing one-forms $\eta_0, \eta_1 \in \Omega^1(Y)$ define **homotopic cooriented
plane fields** if they are joined by a smooth family $H \in \Omega^1(\mathbb{R} \times Y)$ whose
time slices $\eta_t = \iota_t^* H$ are nowhere-vanishing for all $t \in [0, 1]$. -/
@[expose] def IsHomotopicPlaneField (η₀ η₁ : SmoothForm I Y ℝ 1) : Prop :=
  ∃ H : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × Y) ℝ 1,
    SmoothForm.mpullback (Prod.mk (0 : ℝ)) (contMDiff_const.prodMk contMDiff_id) H = η₀ ∧
    SmoothForm.mpullback (Prod.mk (1 : ℝ)) (contMDiff_const.prodMk contMDiff_id) H = η₁ ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : Y,
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) H).1 y ≠ 0

/-- Equivalence characterization of `ContactThreeManifold.IsHomotopicPlaneField`. -/
@[simp, grind =]
theorem isHomotopicPlaneField_iff {η₀ η₁ : SmoothForm I Y ℝ 1} :
    IsHomotopicPlaneField I η₀ η₁ ↔
      ∃ H : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × Y) ℝ 1,
        SmoothForm.mpullback (Prod.mk (0 : ℝ)) (contMDiff_const.prodMk contMDiff_id) H = η₀ ∧
        SmoothForm.mpullback (Prod.mk (1 : ℝ)) (contMDiff_const.prodMk contMDiff_id) H = η₁ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : Y,
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) H).1 y ≠ 0 :=
  Iff.rfl

/-- **Failure of contactomorphism between tight and overtwisted contact three-manifolds**: no tight
contact three-manifold $(Y, \alpha)$ is contactomorphic to an overtwisted contact three-manifold
$(Y', \beta)$. -/
theorem not_isContactomorphism_tight_overtwisted [Nonempty Y]
    {E' H' Y' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Y'] [ChartedSpace H' Y']
    [IsManifold I' ∞ Y'] {α : SmoothForm I Y ℝ 1} {β : SmoothForm I' Y' ℝ 1}
    (ht : IsTight I α) (hot : IsOvertwisted I' β) (Φ : Y ≃ₘ⟮I, I'⟯ Y') :
    ¬ Φ.IsContactomorphism α β := fun hΦ ↦
  (isTight_iff.mp ((isTight_contactomorphism_iff hΦ).mp ht)).2.2 hot

end EliashbergAndGiroux

end ContactThreeManifold
