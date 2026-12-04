module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.HormanderSubelliptic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Regularized Multiplier Operators, Cutoff Helpers, and Uniform Bounds

This file supplies the local cutoff algebra, smooth spanning-coefficient construction via matrix
adjugates, fixed-`τ` regularized Sobolev lifts, and uniform-in-`τ` commutator bounds for the
Hörmander Sobolev bootstrap (`HormanderBootstrap`).

## Main declarations

* `Hormander.schwartzMul`, `Hormander.smulLeftCLM_comp_eq`, `Hormander.smulLeftCLM_sub_fun`:
  Schwartz-multiplier algebra on tempered distributions.
* `Hormander.exists_schwartz_cutoff_ball`, `Hormander.exists_spanning_coeffs`:
  ball cutoffs and smooth Cramér/adjugate spanning coefficients.
* `Hormander.besselLiftToH0`, `Hormander.besselPotential_besselReg`,
  `Hormander.besselReg_fixed_mem`: fixed-`τ` regularized Bessel lifts.
* `Hormander.exists_uniform_cutoff_besselReg_bound`,
  `Hormander.exists_uniform_vfCutoffComm_bound`,
  `Hormander.exists_uniform_vfCutoffDoubleComm_bound`,
  `Hormander.exists_uniform_smulCutoffComm_bound`,
  `Hormander.exists_uniform_besselReg_comm_bound`: uniform-in-`τ` bounds on localized
  regularizers and their vector-field / multiplier commutators.
-/

public section
noncomputable section

open scoped SchwartzMap TemperedDistribution FourierTransform ContDiff LineDeriv
open scoped Topology BesselPotentialSpace
open MeasureTheory Set Filter TopologicalSpace TemperedDistribution

namespace Hormander

variable {n : ℕ} {κ : Type*} [Fintype κ]

/-! ### Section 1: Cutoff, Support, and Spanning-Coefficient Helpers -/

/-- Pointwise product of two complex Schwartz functions as a Schwartz function. -/
def schwartzMul (f g : 𝓢(Rn n, ℂ)) : 𝓢(Rn n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (f : Rn n → ℂ) g

theorem schwartzMul_apply (f g : 𝓢(Rn n, ℂ)) (x : Rn n) :
    schwartzMul f g x = f x * g x := by
  simp only [schwartzMul, SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth, smul_eq_mul]

theorem smulLeftCLM_comp_eq (f g : 𝓢(Rn n, ℂ)) (u : 𝓢'(Rn n, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (f : Rn n → ℂ)
        (TemperedDistribution.smulLeftCLM ℂ (g : Rn n → ℂ) u) =
      TemperedDistribution.smulLeftCLM ℂ (schwartzMul f g : Rn n → ℂ) u := by
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply]
  congr 1
  ext x
  simp only [SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (schwartzMul f g).hasTemperateGrowth,
    schwartzMul_apply, smul_eq_mul]
  ring

theorem smulLeftCLM_congr_fun {f g : 𝓢(Rn n, ℂ)} (h : ∀ x, f x = g x)
    (u : 𝓢'(Rn n, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (f : Rn n → ℂ) u =
      TemperedDistribution.smulLeftCLM ℂ (g : Rn n → ℂ) u := by
  have heq : f = g := by ext x; exact h x
  rw [heq]

theorem smulLeftCLM_zero_fun {f : 𝓢(Rn n, ℂ)} (hf : ∀ x, f x = 0)
    (u : 𝓢'(Rn n, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (f : Rn n → ℂ) u = 0 := by
  have heq : f = 0 := by ext x; exact hf x
  rw [heq]
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply]
  have h0 : SchwartzMap.smulLeftCLM ℂ ((0 : 𝓢(Rn n, ℂ)) : Rn n → ℂ) φ = 0 := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (0 : 𝓢(Rn n, ℂ)).hasTemperateGrowth]
    simp
  rw [h0, map_zero]; rfl

theorem smulLeftCLM_sub_fun (f g : 𝓢(Rn n, ℂ)) (u : 𝓢'(Rn n, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ ((f - g : 𝓢(Rn n, ℂ)) : Rn n → ℂ) u =
      TemperedDistribution.smulLeftCLM ℂ (f : Rn n → ℂ) u -
        TemperedDistribution.smulLeftCLM ℂ (g : Rn n → ℂ) u := by
  ext φ
  rw [sub_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, ← map_sub]
  congr 1
  ext x
  rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply (f - g).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth, sub_apply]
  simp only [smul_eq_mul]; ring

theorem smulLeftCLM_eq_self_of_mul_eq {f g : 𝓢(Rn n, ℂ)} {u : 𝓢'(Rn n, ℂ)}
    (hfg : ∀ x, f x * g x = g x)
    (hu : TemperedDistribution.smulLeftCLM ℂ (g : Rn n → ℂ) u = u) :
    TemperedDistribution.smulLeftCLM ℂ (f : Rn n → ℂ) u = u := by
  calc TemperedDistribution.smulLeftCLM ℂ (f : Rn n → ℂ) u
      = TemperedDistribution.smulLeftCLM ℂ (f : Rn n → ℂ)
          (TemperedDistribution.smulLeftCLM ℂ (g : Rn n → ℂ) u) := by rw [hu]
    _ = TemperedDistribution.smulLeftCLM ℂ (schwartzMul f g : Rn n → ℂ) u :=
          smulLeftCLM_comp_eq f g u
    _ = TemperedDistribution.smulLeftCLM ℂ (g : Rn n → ℂ) u :=
          smulLeftCLM_congr_fun (fun x ↦ by rw [schwartzMul_apply, hfg x]) u
    _ = u := hu

theorem mul_eq_right_of_tsupport_subset_one {f g : 𝓢(Rn n, ℂ)}
    (h : tsupport (g : Rn n → ℂ) ⊆ (f : Rn n → ℂ) ⁻¹' {1}) (x : Rn n) :
    f x * g x = g x := by
  by_cases hg : g x = 0
  · simp [hg]
  · have h1 : f x = 1 := h (subset_tsupport _ hg)
    simp [h1]

theorem tsupport_vfOpSchwartz_subset (V : SmoothCompactVF n) (ψ : 𝓢(Rn n, ℂ)) :
    tsupport (V.vfOpSchwartz ψ : Rn n → ℂ) ⊆ tsupport (ψ : Rn n → ℂ) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  by_contra hnot
  have hopen : IsOpen (tsupport (ψ : Rn n → ℂ))ᶜ := (isClosed_tsupport _).isOpen_compl
  have hev : (ψ : Rn n → ℂ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hopen.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hfd : fderiv ℝ (ψ : Rn n → ℂ) x = 0 := by
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hval : V.vfOpSchwartz ψ x = 0 := by
    rw [V.vfOpSchwartz_apply_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfd]
    simp
  exact hx hval

theorem vfOpSchwartz_eq_zero_of_interior_eq_one (V : SmoothCompactVF n)
    {ψ : 𝓢(Rn n, ℂ)} {x : Rn n} (hx : x ∈ interior ((ψ : Rn n → ℂ) ⁻¹' {1})) :
    V.vfOpSchwartz ψ x = 0 := by
  have hev : (ψ : Rn n → ℂ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact interior_subset hy
  have hfd : fderiv ℝ (ψ : Rn n → ℂ) x = 0 := by
    rw [hev.fderiv_eq, fderiv_const_apply]
  rw [V.vfOpSchwartz_apply_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfd]
  simp

theorem smulLeftCLM_vfOpTD_eq_self_of_interior {φ₀' φ₀'' : 𝓢(Rn n, ℂ)}
    {w : 𝓢'(Rn n, ℂ)}
    (hsub : tsupport (φ₀' : Rn n → ℂ) ⊆ interior ((φ₀'' : Rn n → ℂ) ⁻¹' {1}))
    (hw : TemperedDistribution.smulLeftCLM ℂ (φ₀' : Rn n → ℂ) w = w)
    (V : SmoothCompactVF n) :
    TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) (V.vfOpTD w) = V.vfOpTD w := by
  have hφw : TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) w = w :=
    smulLeftCLM_eq_self_of_mul_eq
      (mul_eq_right_of_tsupport_subset_one (hsub.trans interior_subset)) hw
  have hprod0 : ∀ x, schwartzMul (V.vfOpSchwartz φ₀'') φ₀' x = 0 := fun x ↦ by
    rw [schwartzMul_apply]
    by_cases hx : φ₀' x = 0
    · simp [hx]
    · rw [vfOpSchwartz_eq_zero_of_interior_eq_one V (hsub (subset_tsupport _ hx)), zero_mul]
  have hVφw :
      TemperedDistribution.smulLeftCLM ℂ (V.vfOpSchwartz φ₀'' : Rn n → ℂ) w = 0 := by
    rw [← hw, smulLeftCLM_comp_eq]
    exact smulLeftCLM_zero_fun hprod0 w
  have hleib := V.vfOpTD_smulLeftCLM φ₀'' w
  rw [hφw, hVφw, zero_add] at hleib
  exact hleib.symm

theorem smulLeftCLM_sumOfSquaresTD_eq_self_of_interior (X₀ : SmoothCompactVF n)
    (X : κ → SmoothCompactVF n) (c : 𝓢(Rn n, ℂ)) {φ₀' φ₀'' : 𝓢(Rn n, ℂ)}
    {w : 𝓢'(Rn n, ℂ)}
    (hsub : tsupport (φ₀' : Rn n → ℂ) ⊆ interior ((φ₀'' : Rn n → ℂ) ⁻¹' {1}))
    (hw : TemperedDistribution.smulLeftCLM ℂ (φ₀' : Rn n → ℂ) w = w) :
    TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) (sumOfSquaresTD X₀ X c w) =
      sumOfSquaresTD X₀ X c w := by
  have hφw : TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) w = w :=
    smulLeftCLM_eq_self_of_mul_eq
      (mul_eq_right_of_tsupport_subset_one (hsub.trans interior_subset)) hw
  have hV2 (V : SmoothCompactVF n) :
      TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) (V.vfOpTD (V.vfOpTD w)) =
        V.vfOpTD (V.vfOpTD w) := by
    have hV1 := smulLeftCLM_vfOpTD_eq_self_of_interior hsub hw V
    have hleib := V.vfOpTD_smulLeftCLM φ₀'' (V.vfOpTD w)
    rw [hV1] at hleib
    have hprod0 : ∀ x, schwartzMul (V.vfOpSchwartz φ₀'') φ₀' x = 0 := fun x ↦ by
      rw [schwartzMul_apply]
      by_cases hx : φ₀' x = 0
      · simp [hx]
      · rw [vfOpSchwartz_eq_zero_of_interior_eq_one V (hsub (subset_tsupport _ hx)), zero_mul]
    have hprod0' :
        ∀ x, schwartzMul (V.vfOpSchwartz (V.vfOpSchwartz φ₀'')) φ₀' x = 0 := fun x ↦ by
      rw [schwartzMul_apply]
      by_cases hx : φ₀' x = 0
      · simp [hx]
      · have hxint := hsub (subset_tsupport _ hx)
        have hev : (V.vfOpSchwartz φ₀'' : Rn n → ℂ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
          filter_upwards [isOpen_interior.mem_nhds hxint] with y hy
          exact vfOpSchwartz_eq_zero_of_interior_eq_one V hy
        have hfd : fderiv ℝ (V.vfOpSchwartz φ₀'' : Rn n → ℂ) x = 0 := by
          rw [hev.fderiv_eq, fderiv_const_apply]
        have hval : V.vfOpSchwartz (V.vfOpSchwartz φ₀'') x = 0 := by
          rw [V.vfOpSchwartz_apply_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfd]; simp
        rw [hval, zero_mul]
    have hvan : TemperedDistribution.smulLeftCLM ℂ (V.vfOpSchwartz φ₀'' : Rn n → ℂ)
        (V.vfOpTD w) = 0 := by
      have h1 := V.vfOpTD_smulLeftCLM (V.vfOpSchwartz φ₀'') w
      have h2 :
          TemperedDistribution.smulLeftCLM ℂ (V.vfOpSchwartz φ₀'' : Rn n → ℂ) w = 0 := by
        rw [← hw, smulLeftCLM_comp_eq]; exact smulLeftCLM_zero_fun hprod0 w
      have h3 : TemperedDistribution.smulLeftCLM ℂ
          (V.vfOpSchwartz (V.vfOpSchwartz φ₀'') : Rn n → ℂ) w = 0 := by
        rw [← hw, smulLeftCLM_comp_eq]; exact smulLeftCLM_zero_fun hprod0' w
      rw [h2, map_zero, h3, zero_add] at h1
      exact h1.symm
    rw [hvan, zero_add] at hleib
    exact hleib.symm
  have hc : TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ)
      (TemperedDistribution.smulLeftCLM ℂ (c : Rn n → ℂ) w) =
      TemperedDistribution.smulLeftCLM ℂ (c : Rn n → ℂ) w := by
    have hcomm : ∀ x, schwartzMul φ₀'' c x = schwartzMul c φ₀'' x := fun x ↦ by
      rw [schwartzMul_apply, schwartzMul_apply, mul_comm]
    rw [smulLeftCLM_comp_eq, smulLeftCLM_congr_fun hcomm, ← smulLeftCLM_comp_eq, hφw]
  rw [sumOfSquaresTD_apply, map_add, map_add, map_sum,
    smulLeftCLM_vfOpTD_eq_self_of_interior hsub hw X₀, hc]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ hV2 (X j)

theorem disjoint_tsupport_sub_of_open_one {φ₀'' χ ψ : 𝓢(Rn n, ℂ)} {U : Set (Rn n)}
    (hUo : IsOpen U)
    (hφ : U ⊆ (φ₀'' : Rn n → ℂ) ⁻¹' {1})
    (hχ : U ⊆ (χ : Rn n → ℂ) ⁻¹' {1})
    (hψ : tsupport (ψ : Rn n → ℂ) ⊆ U) :
    Disjoint (tsupport (ψ : Rn n → ℂ))
      (tsupport ((φ₀'' - χ : 𝓢(Rn n, ℂ)) : Rn n → ℂ)) := by
  have hsub : tsupport ((φ₀'' - χ : 𝓢(Rn n, ℂ)) : Rn n → ℂ) ⊆ Uᶜ := by
    refine closure_minimal (fun x hx hxU ↦ ?_) hUo.isClosed_compl
    have h1 : φ₀'' x = 1 := hφ hxU
    have h2 : χ x = 1 := hχ hxU
    exact hx (by rw [sub_apply, h1, h2, sub_self])
  exact disjoint_left.2 fun x hxψ hxsub ↦ hsub hxsub (hψ hxψ)

/-- Smooth compactly supported Schwartz cutoff equal to `1` on a neighborhood of
`Metric.closedBall x₀ r₁` and supported inside `Metric.ball x₀ r₂`. -/
theorem exists_schwartz_cutoff_ball (x₀ : Rn n) {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    ∃ ψ : 𝓢(Rn n, ℂ),
      HasCompactSupport (ψ : Rn n → ℂ) ∧
      Metric.closedBall x₀ r₁ ⊆ interior ((ψ : Rn n → ℂ) ⁻¹' {1}) ∧
      tsupport (ψ : Rn n → ℂ) ⊆ Metric.ball x₀ r₂ := by
  obtain ⟨ψr, hψr_sm, -, hψr_one, hψr_cpt, hψr_supp⟩ :=
    (isCompact_closedBall x₀ r₁).exists_contDiff_cutoff Metric.isOpen_ball
      (Metric.closedBall_subset_ball hr)
  let ψ : 𝓢(Rn n, ℂ) :=
    (hψr_cpt.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hψr_sm)
  have hψ_coe : ∀ x, ψ x = (ψr x : ℂ) := fun _ ↦ rfl
  refine ⟨ψ, ?_, ?_, ?_⟩
  · exact hψr_cpt.comp_left Complex.ofReal_zero
  · refine hψr_one.trans (interior_mono fun x hx ↦ ?_)
    change ψ x = 1
    rw [hψ_coe, hx, Complex.ofReal_one]
  · refine (closure_mono fun x hx ↦ ?_).trans hψr_supp
    intro h0
    exact hx (by rw [hψ_coe, h0, Complex.ofReal_zero])

private lemma contDiff_matrix_det {A : Rn n → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x ↦ A x i j)) :
    ContDiff ℝ ∞ (fun x ↦ (A x).det) := by
  have heq : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin n, A x (σ i) i := by
    ext x; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiff.sum fun σ _ ↦
    ContDiff.const_smul _ (contDiff_prod fun i _ ↦ hA (σ i) i)

/-- Smooth compactly supported spanning coefficients `a k m` solving
`ψ(x) δ_{ik} = ∑_m a_{k, m}(x) (W_m(x))_i` on `ℝⁿ` from nonvanishing determinant on
`Metric.ball x₀ R`. -/
theorem exists_spanning_coeffs (W : Fin n → SmoothCompactVF n) {x₀ : Rn n} {R : ℝ}
    (hdet : ∀ x ∈ Metric.ball x₀ R,
      (Matrix.of fun m i : Fin n ↦ (W m).toFun x i).det ≠ 0)
    (ψ : 𝓢(Rn n, ℂ)) (hψ_cpt : HasCompactSupport (ψ : Rn n → ℂ))
    (hψ_supp : tsupport (ψ : Rn n → ℂ) ⊆ Metric.ball x₀ R) :
    ∃ a : Fin n → Fin n → 𝓢(Rn n, ℂ),
      ∀ (k i : Fin n) (x : Rn n),
        (if i = k then ψ x else 0) = ∑ m : Fin n, a k m x * ((W m).toFun x i : ℂ) := by
  let A : Rn n → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ Matrix.of fun m i : Fin n ↦ (W m).toFun x i
  have hA_sm : ∀ m i : Fin n, ContDiff ℝ ∞ (fun x ↦ A x m i) := fun m i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (W m).smooth
  have hdet_sm : ContDiff ℝ ∞ (fun x ↦ (A x).det) := contDiff_matrix_det hA_sm
  have hadj_sm : ∀ k m : Fin n, ContDiff ℝ ∞ (fun x ↦ (A x).adjugate k m) := fun k m ↦ by
    have heq : (fun x ↦ (A x).adjugate k m) =
        fun x ↦ ((A x).updateRow m (Pi.single k (1 : ℝ))).det :=
      funext fun x ↦ Matrix.adjugate_apply (A x) k m
    rw [heq]
    refine contDiff_matrix_det fun r c ↦ ?_
    by_cases hrm : r = m
    · subst hrm
      have : (fun x : Rn n ↦ (A x).updateRow r (Pi.single k (1 : ℝ)) r c) =
          fun _ ↦ (Pi.single k (1 : ℝ) : Fin n → ℝ) c :=
        funext fun x ↦ by simp [Matrix.updateRow_self]
      rw [this]; exact contDiff_const
    · have : (fun x ↦ (A x).updateRow m (Pi.single k (1 : ℝ)) r c) = fun x ↦ A x r c :=
        funext fun x ↦ by simp [Matrix.updateRow_ne hrm]
      rw [this]; exact hA_sm r c
  let u : Fin n → Fin n → Rn n → ℂ :=
    fun k m x ↦ (((A x).adjugate k m / (A x).det : ℝ) : ℂ)
  have hu_sm (k m : Fin n) : ContDiffOn ℝ ∞ (u k m) (Metric.ball x₀ R) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hadj_sm k m).contDiffOn.div hdet_sm.contDiffOn fun x hx ↦ hdet x hx)
  have ha_sm (k m : Fin n) : ContDiff ℝ ∞ (fun x ↦ ψ x * u k m x) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball x₀ R
    · exact (ψ.smooth ⊤).contDiffAt.mul
        ((hu_sm k m).contDiffAt (Metric.isOpen_ball.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hnot : z ∉ tsupport (ψ : Rn n → ℂ) := fun h ↦ hz (hψ_supp h)
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have ha_cpt (k m : Fin n) : HasCompactSupport (fun x ↦ ψ x * u k m x) := hψ_cpt.mul_right
  refine ⟨fun k m ↦ (ha_cpt k m).toSchwartzMap (ha_sm k m), fun k i x ↦ ?_⟩
  by_cases hx : x ∈ Metric.ball x₀ R
  · have hmul :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M k i) (Matrix.adjugate_mul (A x))
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at hmul
    have hdet0 : (A x).det ≠ 0 := hdet x hx
    have hsum_real : ∑ m : Fin n, ((A x).adjugate k m / (A x).det) * A x m i =
        if i = k then (1 : ℝ) else 0 := by
      have h1 : ∑ m : Fin n, ((A x).adjugate k m / (A x).det) * A x m i =
          (∑ m : Fin n, (A x).adjugate k m * A x m i) / (A x).det := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [h1, hmul]
      by_cases hik : i = k
      · subst hik; simp [div_self hdet0]
      · have hki : k ≠ i := Ne.symm hik
        simp [hik, hki]
    have hsum_c :
        ∑ m : Fin n, ((ha_cpt k m).toSchwartzMap (ha_sm k m)) x * ((W m).toFun x i : ℂ) =
          ψ x * (((∑ m : Fin n, ((A x).adjugate k m / (A x).det) * A x m i : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change (ψ x * (((A x).adjugate k m / (A x).det : ℝ) : ℂ)) * ((W m).toFun x i : ℂ) = _
      rw [Complex.ofReal_mul]
      change (ψ x * (((A x).adjugate k m / (A x).det : ℝ) : ℂ)) * ((A x m i : ℝ) : ℂ) = _
      ring
    rw [hsum_c, hsum_real]
    split_ifs <;> simp
  · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ_supp h)
    have hR :
        ∑ m : Fin n, ((ha_cpt k m).toSchwartzMap (ha_sm k m)) x * ((W m).toFun x i : ℂ) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        change (ψ x * u k m x) * ((W m).toFun x i : ℂ) = 0
        simp [hψ0]
    rw [hR]
    split_ifs <;> simp [hψ0]

/-! ### Section 2: Multiplier Bounds, Regularized Lifts, and Uniform `H^t` Estimates -/

private lemma multiplierBound_mono_const {m : Rn n → ℂ} {s C₁ C₂ : ℝ} {k : ℕ}
    (hm : MultiplierBound m s k C₁) (hC : C₁ ≤ C₂) :
    MultiplierBound m s k C₂ :=
  ⟨hm.nonneg.trans hC, hm.hasTemperateGrowth, fun ξ ↦
    (hm.deriv_le ξ).trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩

theorem exists_multiplierBound_besselRegWeight_common (s : ℝ) (M K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ K, ∀ τ ∈ Icc (0 : ℝ) 1,
      MultiplierBound (besselRegWeight (E := Rn n) s M τ) s k C := by
  have heach : ∀ k : ℕ, ∃ C : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1,
      MultiplierBound (besselRegWeight (E := Rn n) s M τ) s k C :=
    fun k ↦ exists_multiplierBound_besselRegWeight s M k
  choose Ck hCk using heach
  let C : ℝ := ∑ k ∈ Finset.range (K + 1), max (Ck k) 0
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
  refine ⟨C, hC0, fun k hk τ hτ ↦ ?_⟩
  have hle : Ck k ≤ C := (le_max_left _ _).trans <|
    Finset.single_le_sum (fun j _ ↦ le_max_right (Ck j) 0)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  exact multiplierBound_mono_const (hCk k τ hτ) hle

/-- Lift an element `v ∈ H^ε(ℝⁿ, ℂ)` to `Λ^ε v ∈ H^0(ℝⁿ, ℂ)` with identical
norm. -/
def besselLiftToH0 {ε : ℝ} (v : H^{ε}(Rn n, ℂ)) : H^{0}(Rn n, ℂ) where
  toDistr := TemperedDistribution.besselPotential (Rn n) ℂ ε v.toDistr
  toLp := v.toLp
  bessel_toDistr_eq_toLp := by
    rw [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply,
      v.bessel_toDistr_eq_toLp]

theorem toDistr_besselLiftToH0 {ε : ℝ} (v : H^{ε}(Rn n, ℂ)) :
    (besselLiftToH0 v).toDistr =
      TemperedDistribution.besselPotential (Rn n) ℂ ε v.toDistr := by
  rfl

theorem norm_besselLiftToH0 {ε : ℝ} (v : H^{ε}(Rn n, ℂ)) :
    ‖besselLiftToH0 v‖ = ‖v‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq]; rfl

theorem besselPotential_besselReg (s₁ s₂ : ℝ) (M : ℕ) (τ : ℝ) (u : 𝓢'(Rn n, ℂ)) :
    TemperedDistribution.besselPotential (Rn n) ℂ s₁
        (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s₂ M τ) u) =
      TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight (s₁ + s₂) M τ) u := by
  rw [TemperedDistribution.besselPotential,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (besselRegWeight_hasTemperateGrowth s₂ M τ) (by fun_prop)]
  congr 2
  ext ξ
  simpa only [Pi.mul_apply, mul_comm] using besselRegWeight_mul_besselWeight s₁ s₂ M τ ξ

theorem besselReg_fixed_mem (s r₀ t : ℝ) (M : ℕ) (hM : s - r₀ + t ≤ M)
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) {u : 𝓢'(Rn n, ℂ)} (hu : MemSobolev r₀ 2 u) :
    ∃ z : H^{t}(Rn n, ℂ),
      z.toDistr = TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ) u := by
  have hm := multiplierBound_besselRegWeight_fixed (E := Rn n) s M hτ.1 hτ.2
  have hord : t ≤ r₀ - (s - M) + (0 : ℕ) := by simp only [Nat.cast_zero, add_zero]; linarith
  refine ⟨BesselPotentialSpace.inclusion hord
      (iterCommCLM hm r₀ ![] hu.toBesselPotentialSpace), ?_⟩
  rw [BesselPotentialSpace.toDistr_inclusion, toDistr_iterCommCLM_zero,
    MemSobolev.toBesselPotentialSpace_toDistr]

theorem memSobolev_vfOpTD {r : ℝ} {u : 𝓢'(Rn n, ℂ)} (hu : MemSobolev r 2 u)
    (V : SmoothCompactVF n) : MemSobolev (r - 1) 2 (V.vfOpTD u) := by
  have h := (V.vfOpCLM r hu.toBesselPotentialSpace).memSobolev_toDistr
  rwa [V.toDistr_vfOpCLM, MemSobolev.toBesselPotentialSpace_toDistr] at h

theorem memSobolev_sumOfSquaresTD (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) {r : ℝ} {u : 𝓢'(Rn n, ℂ)} (hu : MemSobolev r 2 u) :
    MemSobolev (r - 2) 2 (sumOfSquaresTD X₀ X c u) := by
  have h := (sumOfSquaresCLM X₀ X c r hu.toBesselPotentialSpace).memSobolev_toDistr
  rwa [toDistr_sumOfSquaresCLM, MemSobolev.toBesselPotentialSpace_toDistr] at h

theorem memSobolev_smulLeftCLM {r : ℝ} (g : 𝓢(Rn n, ℂ)) {u : 𝓢'(Rn n, ℂ)}
    (hu : MemSobolev r 2 u) :
    MemSobolev r 2 (TemperedDistribution.smulLeftCLM ℂ (g : Rn n → ℂ) u) := by
  have h := (BesselPotentialSpace.smulLeftCLM r g hu.toBesselPotentialSpace).memSobolev_toDistr
  rwa [BesselPotentialSpace.toDistr_smulLeftCLM, MemSobolev.toBesselPotentialSpace_toDistr] at h

/-- Uniform-in-`τ` `H^0` bound on `M_ψ L_{s, τ} u` when `M_χ u ∈ H^s` and `ψ` is
disjoint from `φ₀'' - χ`. -/
theorem exists_uniform_cutoff_besselReg_bound (s r₀ : ℝ) (M : ℕ)
    {u : 𝓢'(Rn n, ℂ)} (hu₀ : MemSobolev r₀ 2 u)
    {φ₀'' χ ψ : 𝓢(Rn n, ℂ)}
    (hψ_cpt : HasCompactSupport (ψ : Rn n → ℂ))
    (hu_supp : TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) u = u)
    (hu_loc : MemSobolev s 2 (TemperedDistribution.smulLeftCLM ℂ (χ : Rn n → ℂ) u))
    (hdisj : Disjoint (tsupport (ψ : Rn n → ℂ))
      (tsupport ((φ₀'' - χ : 𝓢(Rn n, ℂ)) : Rn n → ℂ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∃ z : H^{0}(Rn n, ℂ), ‖z‖ ≤ K ∧
        z.toDistr = TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)
          (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ) u) := by
  obtain ⟨k, B, hB0, hB⟩ := exists_disjoint_smoothing_bound hψ_cpt hdisj s 0 r₀
  obtain ⟨C, hC0, hC⟩ := exists_multiplierBound_besselRegWeight_common (n := n) s M k
  let Mψ : ℝ := ‖BesselPotentialSpace.smulLeftCLM (E := Rn n) (F := ℂ) 0 ψ‖
  let K : ℝ :=
    Mψ * C * ‖hu_loc.toBesselPotentialSpace‖ + C * B * ‖hu₀.toBesselPotentialSpace‖
  have hK0 : 0 ≤ K := add_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hC0) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hC0 hB0) (norm_nonneg _))
  refine ⟨K, hK0, fun τ hτ ↦ ?_⟩
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have hm0 := hC 0 (Nat.zero_le k) τ hτ'
  have hmk := hC k le_rfl τ hτ'
  have hord0 : (0 : ℝ) ≤ s - s + (0 : ℕ) := by simp
  let w₀ : H^{s - s + (0 : ℕ)}(Rn n, ℂ) := iterCommCLM hm0 s ![] hu_loc.toBesselPotentialSpace
  let w₁ : H^{0}(Rn n, ℂ) := BesselPotentialSpace.inclusion hord0 w₀
  let z₁ : H^{0}(Rn n, ℂ) := BesselPotentialSpace.smulLeftCLM 0 ψ w₁
  obtain ⟨L, hL_norm, hL_distr⟩ := hB hmk
  let z₂ : H^{0}(Rn n, ℂ) := L hu₀.toBesselPotentialSpace
  refine ⟨z₁ + z₂, ?_, ?_⟩
  · have hz₁ : ‖z₁‖ ≤ Mψ * C * ‖hu_loc.toBesselPotentialSpace‖ := by
      have h1 : ‖z₁‖ ≤ Mψ * ‖w₁‖ :=
        ContinuousLinearMap.le_opNorm
          (BesselPotentialSpace.smulLeftCLM (E := Rn n) (F := ℂ) 0 ψ) w₁
      have h2 : ‖w₁‖ ≤ 1 * ‖w₀‖ :=
        (ContinuousLinearMap.le_opNorm (BesselPotentialSpace.inclusion hord0) w₀).trans
          (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le hord0)
            (norm_nonneg _))
      have h3 : ‖w₀‖ ≤ C * ‖hu_loc.toBesselPotentialSpace‖ :=
        (ContinuousLinearMap.le_opNorm (iterCommCLM hm0 s ![]) _).trans
          (mul_le_mul_of_nonneg_right (norm_iterCommCLM_zero_le hm0 s) (norm_nonneg _))
      calc ‖z₁‖ ≤ Mψ * (1 * (C * ‖hu_loc.toBesselPotentialSpace‖)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
              zero_le_one)) (norm_nonneg _))
        _ = Mψ * C * ‖hu_loc.toBesselPotentialSpace‖ := by ring
    have hz₂ : ‖z₂‖ ≤ C * B * ‖hu₀.toBesselPotentialSpace‖ :=
      (ContinuousLinearMap.le_opNorm L _).trans
        (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))
    exact (norm_add_le z₁ z₂).trans (add_le_add hz₁ hz₂)
  · rw [BesselPotentialSpace.toDistr_add]
    have hd1 : z₁.toDistr = TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)
        (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
          (TemperedDistribution.smulLeftCLM ℂ (χ : Rn n → ℂ) u)) := by
      simp only [z₁, w₁, w₀, BesselPotentialSpace.toDistr_smulLeftCLM,
        BesselPotentialSpace.toDistr_inclusion, toDistr_iterCommCLM_zero,
        MemSobolev.toBesselPotentialSpace_toDistr]
    have hd2 : z₂.toDistr = TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)
        (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
          (TemperedDistribution.smulLeftCLM ℂ
            ((φ₀'' - χ : 𝓢(Rn n, ℂ)) : Rn n → ℂ) u)) := by
      rw [show z₂.toDistr = _ from hL_distr hu₀.toBesselPotentialSpace,
        MemSobolev.toBesselPotentialSpace_toDistr]
    rw [hd1, hd2, ← map_add, ← map_add, smulLeftCLM_sub_fun, add_sub_cancel, hu_supp]

/-- Uniform-in-`τ` `H^0` bound on `[V, M_ψ L_{s, τ}] u`. -/
theorem exists_uniform_vfCutoffComm_bound (V : SmoothCompactVF n) (s r₀ : ℝ) (M : ℕ)
    {u : 𝓢'(Rn n, ℂ)} (hu₀ : MemSobolev r₀ 2 u)
    {φ₀'' χ ψ : 𝓢(Rn n, ℂ)}
    (hψ_cpt : HasCompactSupport (ψ : Rn n → ℂ))
    (hu_supp : TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) u = u)
    (hu_loc : MemSobolev s 2 (TemperedDistribution.smulLeftCLM ℂ (χ : Rn n → ℂ) u))
    (hdisj : Disjoint (tsupport (ψ : Rn n → ℂ))
      (tsupport ((φ₀'' - χ : 𝓢(Rn n, ℂ)) : Rn n → ℂ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∃ z : H^{0}(Rn n, ℂ), ‖z‖ ≤ K ∧
        z.toDistr = V.vfOpTD (TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)
            (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ) u)) -
          TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)
            (TemperedDistribution.fourierMultiplierCLM ℂ
              (besselRegWeight s M τ) (V.vfOpTD u)) := by
  let η : 𝓢(Rn n, ℂ) := φ₀'' - χ
  have hdisj_Vη :
      Disjoint (tsupport (ψ : Rn n → ℂ)) (tsupport (V.vfOpSchwartz η : Rn n → ℂ)) :=
    hdisj.mono_right (tsupport_vfOpSchwartz_subset V η)
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_vfCutoffCommCLM V ψ s s
  obtain ⟨k₁, D₁, hD₁0, hD₁⟩ := exists_disjoint_smoothing_bound hψ_cpt hdisj s 1 r₀
  obtain ⟨k₂, D₂, hD₂0, hD₂⟩ :=
    exists_disjoint_smoothing_bound hψ_cpt hdisj_Vη s 0 r₀
  obtain ⟨k₃, D₃, hD₃0, hD₃⟩ :=
    exists_disjoint_smoothing_bound hψ_cpt hdisj s 0 (r₀ - 1)
  let Kmax : ℕ := max 1 (max k₁ (max k₂ k₃))
  obtain ⟨C, hC0, hC⟩ := exists_multiplierBound_besselRegWeight_common (n := n) s M Kmax
  have hVu₀ : MemSobolev (r₀ - 1) 2 (V.vfOpTD u) := memSobolev_vfOpTD hu₀ V
  let M_V : ℝ := ‖V.vfOpCLM 1‖
  let K : ℝ := C * B₁ * ‖hu_loc.toBesselPotentialSpace‖ +
    M_V * (C * D₁ * ‖hu₀.toBesselPotentialSpace‖) +
    C * D₂ * ‖hu₀.toBesselPotentialSpace‖ +
    C * D₃ * ‖hVu₀.toBesselPotentialSpace‖
  have hK0 : 0 ≤ K := add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg hC0 hB₁0) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hC0 hD₁0) (norm_nonneg _))))
    (mul_nonneg (mul_nonneg hC0 hD₂0) (norm_nonneg _)))
    (mul_nonneg (mul_nonneg hC0 hD₃0) (norm_nonneg _))
  refine ⟨K, hK0, fun τ hτ ↦ ?_⟩
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have hm0 := hC 0 (Nat.zero_le _) τ hτ'
  have hm1 := hC 1 (by omega) τ hτ'
  have hmk1 := hC k₁ (by omega) τ hτ'
  have hmk2 := hC k₂ (by omega) τ hτ'
  have hmk3 := hC k₃ (by omega) τ hτ'
  obtain ⟨L₁, hL₁_norm, hL₁_distr⟩ := hB₁ hm0 hm1
  obtain ⟨L₂, hL₂_norm, hL₂_distr⟩ := hD₁ hmk1
  obtain ⟨L₃, hL₃_norm, hL₃_distr⟩ := hD₂ hmk2
  obtain ⟨L₄, hL₄_norm, hL₄_distr⟩ := hD₃ hmk3
  have hss : (0 : ℝ) ≤ s - s := by simp
  have h10 : (0 : ℝ) ≤ 1 - 1 := by simp
  let z₁ : H^{0}(Rn n, ℂ) :=
    BesselPotentialSpace.inclusion hss (L₁ hu_loc.toBesselPotentialSpace)
  let z₂ : H^{0}(Rn n, ℂ) :=
    BesselPotentialSpace.inclusion h10 (V.vfOpCLM 1 (L₂ hu₀.toBesselPotentialSpace))
  let z₃ : H^{0}(Rn n, ℂ) := L₃ hu₀.toBesselPotentialSpace
  let z₄ : H^{0}(Rn n, ℂ) := L₄ hVu₀.toBesselPotentialSpace
  refine ⟨z₁ + z₂ - z₃ - z₄, ?_, ?_⟩
  · have hz₁ : ‖z₁‖ ≤ C * B₁ * ‖hu_loc.toBesselPotentialSpace‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le hss)
          (norm_nonneg _))).trans (by
            rw [one_mul]
            exact (ContinuousLinearMap.le_opNorm L₁ _).trans
              (mul_le_mul_of_nonneg_right hL₁_norm (norm_nonneg _)))
    have hz₂ : ‖z₂‖ ≤ M_V * (C * D₁ * ‖hu₀.toBesselPotentialSpace‖) :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le h10)
          (norm_nonneg _))).trans (by
            rw [one_mul]
            refine (ContinuousLinearMap.le_opNorm (V.vfOpCLM 1) _).trans ?_
            exact mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm L₂ _).trans
                (mul_le_mul_of_nonneg_right hL₂_norm (norm_nonneg _))) (norm_nonneg _))
    have hz₃ : ‖z₃‖ ≤ C * D₂ * ‖hu₀.toBesselPotentialSpace‖ :=
      (ContinuousLinearMap.le_opNorm L₃ _).trans
        (mul_le_mul_of_nonneg_right hL₃_norm (norm_nonneg _))
    have hz₄ : ‖z₄‖ ≤ C * D₃ * ‖hVu₀.toBesselPotentialSpace‖ :=
      (ContinuousLinearMap.le_opNorm L₄ _).trans
        (mul_le_mul_of_nonneg_right hL₄_norm (norm_nonneg _))
    calc ‖z₁ + z₂ - z₃ - z₄‖
        ≤ ‖z₁ + z₂ - z₃‖ + ‖z₄‖ := norm_sub_le _ _
      _ ≤ (‖z₁ + z₂‖ + ‖z₃‖) + ‖z₄‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖z₁‖ + ‖z₂‖) + ‖z₃‖) + ‖z₄‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ K := by dsimp only [K]; linarith only [hz₁, hz₂, hz₃, hz₄]
  · simp only [BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_add,
      z₁, z₂, z₃, z₄, BesselPotentialSpace.toDistr_inclusion, V.toDistr_vfOpCLM,
      hL₁_distr, hL₂_distr, hL₃_distr, hL₄_distr, MemSobolev.toBesselPotentialSpace_toDistr]
    have hsplit : u = TemperedDistribution.smulLeftCLM ℂ (χ : Rn n → ℂ) u +
        TemperedDistribution.smulLeftCLM ℂ (η : Rn n → ℂ) u := by
      dsimp only [η]; rw [smulLeftCLM_sub_fun, add_sub_cancel, hu_supp]
    conv_rhs => rw [hsplit]
    simp only [map_add, V.vfOpTD_smulLeftCLM η u]
    abel

/-- Uniform-in-`τ` `H^0` bound on `[V, [V, M_ψ L_{s, τ}]] u`. -/
theorem exists_uniform_vfCutoffDoubleComm_bound (V : SmoothCompactVF n) (s r₀ : ℝ)
    (M : ℕ) {u : 𝓢'(Rn n, ℂ)} (hu₀ : MemSobolev r₀ 2 u)
    {φ₀'' χ ψ : 𝓢(Rn n, ℂ)}
    (hψ_cpt : HasCompactSupport (ψ : Rn n → ℂ))
    (hu_supp : TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) u = u)
    (hu_loc : MemSobolev s 2 (TemperedDistribution.smulLeftCLM ℂ (χ : Rn n → ℂ) u))
    (hdisj : Disjoint (tsupport (ψ : Rn n → ℂ))
      (tsupport ((φ₀'' - χ : 𝓢(Rn n, ℂ)) : Rn n → ℂ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∃ z : H^{0}(Rn n, ℂ), ‖z‖ ≤ K ∧
        z.toDistr =
          let A : 𝓢'(Rn n, ℂ) →L[ℂ] 𝓢'(Rn n, ℂ) :=
            (TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)).comp
              (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ))
          V.vfOpTD (V.vfOpTD (A u) - A (V.vfOpTD u)) -
            (V.vfOpTD (A (V.vfOpTD u)) - A (V.vfOpTD (V.vfOpTD u))) := by
  let η : 𝓢(Rn n, ℂ) := φ₀'' - χ
  let Vη : 𝓢(Rn n, ℂ) := V.vfOpSchwartz η
  let V2η : 𝓢(Rn n, ℂ) := V.vfOpSchwartz Vη
  have hdisj1 : Disjoint (tsupport (ψ : Rn n → ℂ)) (tsupport (Vη : Rn n → ℂ)) :=
    hdisj.mono_right (tsupport_vfOpSchwartz_subset V η)
  have hdisj2 : Disjoint (tsupport (ψ : Rn n → ℂ)) (tsupport (V2η : Rn n → ℂ)) :=
    hdisj1.mono_right (tsupport_vfOpSchwartz_subset V Vη)
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_vfCutoffDoubleCommCLM V V ψ s s
  obtain ⟨k₁, D₁, hD₁0, hD₁⟩ := exists_disjoint_smoothing_bound hψ_cpt hdisj s 2 r₀
  obtain ⟨k₂, D₂, hD₂0, hD₂⟩ := exists_disjoint_smoothing_bound hψ_cpt hdisj1 s 1 r₀
  obtain ⟨k₃, D₃, hD₃0, hD₃⟩ :=
    exists_disjoint_smoothing_bound hψ_cpt hdisj s 1 (r₀ - 1)
  obtain ⟨k₄, D₄, hD₄0, hD₄⟩ := exists_disjoint_smoothing_bound hψ_cpt hdisj2 s 0 r₀
  obtain ⟨k₅, D₅, hD₅0, hD₅⟩ :=
    exists_disjoint_smoothing_bound hψ_cpt hdisj1 s 0 (r₀ - 1)
  obtain ⟨k₆, D₆, hD₆0, hD₆⟩ :=
    exists_disjoint_smoothing_bound hψ_cpt hdisj s 0 (r₀ - 2)
  let Kmax : ℕ := max 2 (max k₁ (max k₂ (max k₃ (max k₄ (max k₅ k₆)))))
  obtain ⟨C, hC0, hC⟩ := exists_multiplierBound_besselRegWeight_common (n := n) s M Kmax
  have hVu₀ : MemSobolev (r₀ - 1) 2 (V.vfOpTD u) := memSobolev_vfOpTD hu₀ V
  have hV2u₀ : MemSobolev (r₀ - 2) 2 (V.vfOpTD (V.vfOpTD u)) := by
    have h := memSobolev_vfOpTD hVu₀ V
    rwa [show r₀ - 1 - 1 = r₀ - 2 by ring] at h
  let M_V1 : ℝ := ‖V.vfOpCLM 1‖
  let M_V2 : ℝ := ‖V.vfOpCLM 2‖
  let K : ℝ := C * B₂ * ‖hu_loc.toBesselPotentialSpace‖ +
    M_V1 * M_V2 * (C * D₁ * ‖hu₀.toBesselPotentialSpace‖) +
    2 * M_V1 * (C * D₂ * ‖hu₀.toBesselPotentialSpace‖) +
    2 * M_V1 * (C * D₃ * ‖hVu₀.toBesselPotentialSpace‖) +
    C * D₄ * ‖hu₀.toBesselPotentialSpace‖ +
    2 * (C * D₅ * ‖hVu₀.toBesselPotentialSpace‖) +
    C * D₆ * ‖hV2u₀.toBesselPotentialSpace‖
  have hK0 : 0 ≤ K := by
    dsimp only [K]
    have h0 := norm_nonneg hu_loc.toBesselPotentialSpace
    have h1 := norm_nonneg hu₀.toBesselPotentialSpace
    have h2 := norm_nonneg hVu₀.toBesselPotentialSpace
    have h3 := norm_nonneg hV2u₀.toBesselPotentialSpace
    have hv1 : 0 ≤ M_V1 := norm_nonneg _
    have hv2 : 0 ≤ M_V2 := norm_nonneg _
    positivity
  refine ⟨K, hK0, fun τ hτ ↦ ?_⟩
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have hm0 := hC 0 (Nat.zero_le _) τ hτ'
  have hm1 := hC 1 (by omega) τ hτ'
  have hm2 := hC 2 (by omega) τ hτ'
  have hmk1 := hC k₁ (by omega) τ hτ'
  have hmk2 := hC k₂ (by omega) τ hτ'
  have hmk3 := hC k₃ (by omega) τ hτ'
  have hmk4 := hC k₄ (by omega) τ hτ'
  have hmk5 := hC k₅ (by omega) τ hτ'
  have hmk6 := hC k₆ (by omega) τ hτ'
  obtain ⟨L₀, hL₀_norm, hL₀_distr⟩ := hB₂ hm0 hm1 hm2
  obtain ⟨L₁, hL₁_norm, hL₁_distr⟩ := hD₁ hmk1
  obtain ⟨L₂, hL₂_norm, hL₂_distr⟩ := hD₂ hmk2
  obtain ⟨L₃, hL₃_norm, hL₃_distr⟩ := hD₃ hmk3
  obtain ⟨L₄, hL₄_norm, hL₄_distr⟩ := hD₄ hmk4
  obtain ⟨L₅, hL₅_norm, hL₅_distr⟩ := hD₅ hmk5
  obtain ⟨L₆, hL₆_norm, hL₆_distr⟩ := hD₆ hmk6
  have hss : (0 : ℝ) ≤ s - s := by simp
  have h10 : (0 : ℝ) ≤ 1 - 1 := by simp
  have h21 : (1 : ℝ) ≤ 2 - 1 := by norm_num
  let z₀ : H^{0}(Rn n, ℂ) :=
    BesselPotentialSpace.inclusion hss (L₀ hu_loc.toBesselPotentialSpace)
  let z₁ : H^{0}(Rn n, ℂ) := BesselPotentialSpace.inclusion h10
    (V.vfOpCLM 1 (BesselPotentialSpace.inclusion h21
      (V.vfOpCLM 2 (L₁ hu₀.toBesselPotentialSpace))))
  let z₂ : H^{0}(Rn n, ℂ) :=
    BesselPotentialSpace.inclusion h10 (V.vfOpCLM 1 (L₂ hu₀.toBesselPotentialSpace))
  let z₃ : H^{0}(Rn n, ℂ) :=
    BesselPotentialSpace.inclusion h10 (V.vfOpCLM 1 (L₃ hVu₀.toBesselPotentialSpace))
  let z₄ : H^{0}(Rn n, ℂ) := L₄ hu₀.toBesselPotentialSpace
  let z₅ : H^{0}(Rn n, ℂ) := L₅ hVu₀.toBesselPotentialSpace
  let z₆ : H^{0}(Rn n, ℂ) := L₆ hV2u₀.toBesselPotentialSpace
  let zSum : H^{0}(Rn n, ℂ) :=
    z₀ + z₁ - (2 : ℂ) • z₂ - (2 : ℂ) • z₃ + z₄ + (2 : ℂ) • z₅ + z₆
  refine ⟨zSum, ?_, ?_⟩
  · have hz₀ : ‖z₀‖ ≤ C * B₂ * ‖hu_loc.toBesselPotentialSpace‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le hss)
          (norm_nonneg _))).trans (by
            rw [one_mul]
            exact (ContinuousLinearMap.le_opNorm L₀ _).trans
              (mul_le_mul_of_nonneg_right hL₀_norm (norm_nonneg _)))
    have hz₁ : ‖z₁‖ ≤ M_V1 * M_V2 * (C * D₁ * ‖hu₀.toBesselPotentialSpace‖) := by
      have h_a : ‖V.vfOpCLM 2 (L₁ hu₀.toBesselPotentialSpace)‖ ≤
          M_V2 * (C * D₁ * ‖hu₀.toBesselPotentialSpace‖) :=
        (ContinuousLinearMap.le_opNorm (V.vfOpCLM 2) _).trans
          (mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm L₁ _).trans
              (mul_le_mul_of_nonneg_right hL₁_norm (norm_nonneg _))) (norm_nonneg _))
      have h_b : ‖BesselPotentialSpace.inclusion h21
            (V.vfOpCLM 2 (L₁ hu₀.toBesselPotentialSpace))‖ ≤
          M_V2 * (C * D₁ * ‖hu₀.toBesselPotentialSpace‖) :=
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le h21)
            (norm_nonneg _))).trans (by rw [one_mul]; exact h_a)
      have h_c : ‖V.vfOpCLM 1 (BesselPotentialSpace.inclusion h21
            (V.vfOpCLM 2 (L₁ hu₀.toBesselPotentialSpace)))‖ ≤
          M_V1 * (M_V2 * (C * D₁ * ‖hu₀.toBesselPotentialSpace‖)) :=
        (ContinuousLinearMap.le_opNorm (V.vfOpCLM 1) _).trans
          (mul_le_mul_of_nonneg_left h_b (norm_nonneg _))
      have h_d : ‖z₁‖ ≤ M_V1 * (M_V2 * (C * D₁ * ‖hu₀.toBesselPotentialSpace‖)) :=
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le h10)
            (norm_nonneg _))).trans (by rw [one_mul]; exact h_c)
      linarith only [h_d, show M_V1 * (M_V2 * (C * D₁ * ‖hu₀.toBesselPotentialSpace‖)) =
        M_V1 * M_V2 * (C * D₁ * ‖hu₀.toBesselPotentialSpace‖) by ring]
    have hz₂ : ‖z₂‖ ≤ M_V1 * (C * D₂ * ‖hu₀.toBesselPotentialSpace‖) :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le h10)
          (norm_nonneg _))).trans (by
            rw [one_mul]
            exact (ContinuousLinearMap.le_opNorm (V.vfOpCLM 1) _).trans
              (mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.le_opNorm L₂ _).trans
                  (mul_le_mul_of_nonneg_right hL₂_norm (norm_nonneg _))) (norm_nonneg _)))
    have hz₃ : ‖z₃‖ ≤ M_V1 * (C * D₃ * ‖hVu₀.toBesselPotentialSpace‖) :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le h10)
          (norm_nonneg _))).trans (by
            rw [one_mul]
            exact (ContinuousLinearMap.le_opNorm (V.vfOpCLM 1) _).trans
              (mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.le_opNorm L₃ _).trans
                  (mul_le_mul_of_nonneg_right hL₃_norm (norm_nonneg _))) (norm_nonneg _)))
    have hz₄ : ‖z₄‖ ≤ C * D₄ * ‖hu₀.toBesselPotentialSpace‖ :=
      (ContinuousLinearMap.le_opNorm L₄ _).trans
        (mul_le_mul_of_nonneg_right hL₄_norm (norm_nonneg _))
    have hz₅ : ‖z₅‖ ≤ C * D₅ * ‖hVu₀.toBesselPotentialSpace‖ :=
      (ContinuousLinearMap.le_opNorm L₅ _).trans
        (mul_le_mul_of_nonneg_right hL₅_norm (norm_nonneg _))
    have hz₆ : ‖z₆‖ ≤ C * D₆ * ‖hV2u₀.toBesselPotentialSpace‖ :=
      (ContinuousLinearMap.le_opNorm L₆ _).trans
        (mul_le_mul_of_nonneg_right hL₆_norm (norm_nonneg _))
    have h2n (x : H^{0}(Rn n, ℂ)) : ‖(2 : ℂ) • x‖ = 2 * ‖x‖ := by
      rw [norm_smul, Complex.norm_ofNat]
    have htri : ‖zSum‖ ≤
        ‖z₀‖ + ‖z₁‖ + 2 * ‖z₂‖ + 2 * ‖z₃‖ + ‖z₄‖ + 2 * ‖z₅‖ + ‖z₆‖ := by
      dsimp only [zSum]
      have t1 := norm_add_le
        (z₀ + z₁ - (2 : ℂ) • z₂ - (2 : ℂ) • z₃ + z₄ + (2 : ℂ) • z₅) z₆
      have t2 := norm_add_le
        (z₀ + z₁ - (2 : ℂ) • z₂ - (2 : ℂ) • z₃ + z₄) ((2 : ℂ) • z₅)
      have t3 := norm_add_le (z₀ + z₁ - (2 : ℂ) • z₂ - (2 : ℂ) • z₃) z₄
      have t4 := norm_sub_le (z₀ + z₁ - (2 : ℂ) • z₂) ((2 : ℂ) • z₃)
      have t5 := norm_sub_le (z₀ + z₁) ((2 : ℂ) • z₂)
      have t6 := norm_add_le z₀ z₁
      rw [h2n z₂] at t5; rw [h2n z₃] at t4; rw [h2n z₅] at t2
      linarith only [t1, t2, t3, t4, t5, t6]
    dsimp only [K]
    linarith only [htri, hz₀, hz₁, hz₂, hz₃, hz₄, hz₅, hz₆]
  · dsimp only [zSum]
    simp only [BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_sub,
      BesselPotentialSpace.toDistr_smul, z₀, z₁, z₂, z₃, z₄, z₅, z₆,
      BesselPotentialSpace.toDistr_inclusion, V.toDistr_vfOpCLM,
      hL₀_distr, hL₁_distr, hL₂_distr, hL₃_distr, hL₄_distr, hL₅_distr, hL₆_distr,
      MemSobolev.toBesselPotentialSpace_toDistr, ContinuousLinearMap.comp_apply]
    have hsplit : u = TemperedDistribution.smulLeftCLM ℂ (χ : Rn n → ℂ) u +
        TemperedDistribution.smulLeftCLM ℂ (η : Rn n → ℂ) u := by
      dsimp only [η]; rw [smulLeftCLM_sub_fun, add_sub_cancel, hu_supp]
    conv_rhs => rw [hsplit]
    simp only [map_add, map_sub, V.vfOpTD_smulLeftCLM η u,
      V.vfOpTD_smulLeftCLM (V.vfOpSchwartz η) u, V.vfOpTD_smulLeftCLM η (V.vfOpTD u)]
    have h2 : ∀ x : 𝓢'(Rn n, ℂ), (2 : ℂ) • x = x + x := fun x ↦ by
      ext φ; simp [two_mul]
    simp only [h2, Vη, V2η, η]
    abel

/-- Uniform-in-`τ` `H^0` bound on `[M_g, M_ψ L_{s, τ}] u`. -/
theorem exists_uniform_smulCutoffComm_bound (g : 𝓢(Rn n, ℂ)) (s r₀ : ℝ) (M : ℕ)
    {u : 𝓢'(Rn n, ℂ)} (hu₀ : MemSobolev r₀ 2 u)
    {φ₀'' χ ψ : 𝓢(Rn n, ℂ)}
    (hψ_cpt : HasCompactSupport (ψ : Rn n → ℂ))
    (hu_supp : TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) u = u)
    (hu_loc : MemSobolev s 2 (TemperedDistribution.smulLeftCLM ℂ (χ : Rn n → ℂ) u))
    (hdisj : Disjoint (tsupport (ψ : Rn n → ℂ))
      (tsupport ((φ₀'' - χ : 𝓢(Rn n, ℂ)) : Rn n → ℂ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∃ z : H^{0}(Rn n, ℂ), ‖z‖ ≤ K ∧
        z.toDistr =
          TemperedDistribution.smulLeftCLM ℂ (g : Rn n → ℂ)
            (TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)
              (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ) u)) -
          TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)
            (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
              (TemperedDistribution.smulLeftCLM ℂ (g : Rn n → ℂ) u)) := by
  let η : 𝓢(Rn n, ℂ) := φ₀'' - χ
  let gη : 𝓢(Rn n, ℂ) := schwartzMul g η
  have hdisj_gη : Disjoint (tsupport (ψ : Rn n → ℂ)) (tsupport (gη : Rn n → ℂ)) := by
    refine hdisj.mono_right (closure_minimal (fun x hx ↦ ?_) isClosed_closure)
    apply subset_tsupport
    intro h0
    exact hx (by rw [schwartzMul_apply, h0, mul_zero])
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_norm_iterCommCLM_le (E := Rn n) 1 s s ![g]
  obtain ⟨k₁, D₁, hD₁0, hD₁⟩ := exists_disjoint_smoothing_bound hψ_cpt hdisj s 0 r₀
  obtain ⟨k₂, D₂, hD₂0, hD₂⟩ :=
    exists_disjoint_smoothing_bound hψ_cpt hdisj_gη s 0 r₀
  let Kmax : ℕ := max 1 (max k₁ k₂)
  obtain ⟨C, hC0, hC⟩ := exists_multiplierBound_besselRegWeight_common (n := n) s M Kmax
  let Mψ : ℝ := ‖BesselPotentialSpace.smulLeftCLM (E := Rn n) (F := ℂ) 0 ψ‖
  let Mg : ℝ := ‖BesselPotentialSpace.smulLeftCLM (E := Rn n) (F := ℂ) 0 g‖
  let K : ℝ := Mψ * (C * B₁ * ‖hu_loc.toBesselPotentialSpace‖) +
    Mg * (C * D₁ * ‖hu₀.toBesselPotentialSpace‖) +
    C * D₂ * ‖hu₀.toBesselPotentialSpace‖
  have hK0 : 0 ≤ K := add_nonneg (add_nonneg
    (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hC0 hB₁0) (norm_nonneg _)))
    (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hC0 hD₁0) (norm_nonneg _))))
    (mul_nonneg (mul_nonneg hC0 hD₂0) (norm_nonneg _))
  refine ⟨K, hK0, fun τ hτ ↦ ?_⟩
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have hm1 := hC 1 (by omega) τ hτ'
  have hmk1 := hC k₁ (by omega) τ hτ'
  have hmk2 := hC k₂ (by omega) τ hτ'
  obtain ⟨L₁, hL₁_norm, hL₁_distr⟩ := hD₁ hmk1
  obtain ⟨L₂, hL₂_norm, hL₂_distr⟩ := hD₂ hmk2
  have hord : (0 : ℝ) ≤ s - s + (1 : ℕ) := by simp
  let z₁ : H^{0}(Rn n, ℂ) :=
    -(BesselPotentialSpace.smulLeftCLM 0 ψ
        (BesselPotentialSpace.inclusion hord
          (iterCommCLM hm1 s ![g] hu_loc.toBesselPotentialSpace)))
  let z₂ : H^{0}(Rn n, ℂ) :=
    BesselPotentialSpace.smulLeftCLM 0 g (L₁ hu₀.toBesselPotentialSpace)
  let z₃ : H^{0}(Rn n, ℂ) := L₂ hu₀.toBesselPotentialSpace
  refine ⟨z₁ + z₂ - z₃, ?_, ?_⟩
  · have hz₁ : ‖z₁‖ ≤ Mψ * (C * B₁ * ‖hu_loc.toBesselPotentialSpace‖) := by
      dsimp only [z₁]
      rw [norm_neg]
      refine (ContinuousLinearMap.le_opNorm
        (BesselPotentialSpace.smulLeftCLM (E := Rn n) (F := ℂ) 0 ψ) _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le hord)
          (norm_nonneg _))).trans ?_
      rw [one_mul]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hB₁ hm1) (norm_nonneg _))
    have hz₂ : ‖z₂‖ ≤ Mg * (C * D₁ * ‖hu₀.toBesselPotentialSpace‖) :=
      (ContinuousLinearMap.le_opNorm (BesselPotentialSpace.smulLeftCLM 0 g) _).trans
        (mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm L₁ _).trans
            (mul_le_mul_of_nonneg_right hL₁_norm (norm_nonneg _))) (norm_nonneg _))
    have hz₃ : ‖z₃‖ ≤ C * D₂ * ‖hu₀.toBesselPotentialSpace‖ :=
      (ContinuousLinearMap.le_opNorm L₂ _).trans
        (mul_le_mul_of_nonneg_right hL₂_norm (norm_nonneg _))
    calc ‖z₁ + z₂ - z₃‖ ≤ ‖z₁ + z₂‖ + ‖z₃‖ := norm_sub_le _ _
      _ ≤ (‖z₁‖ + ‖z₂‖) + ‖z₃‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ K := by dsimp only [K]; linarith only [hz₁, hz₂, hz₃]
  · simp only [BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_add,
      BesselPotentialSpace.toDistr_neg, z₁, z₂, z₃,
      BesselPotentialSpace.toDistr_smulLeftCLM, BesselPotentialSpace.toDistr_inclusion,
      toDistr_iterCommCLM_one, hL₁_distr, hL₂_distr, MemSobolev.toBesselPotentialSpace_toDistr]
    have hcomm_gψ (v : 𝓢'(Rn n, ℂ)) :
        TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)
            (TemperedDistribution.smulLeftCLM ℂ (g : Rn n → ℂ) v) =
          TemperedDistribution.smulLeftCLM ℂ (g : Rn n → ℂ)
            (TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ) v) := by
      rw [smulLeftCLM_comp_eq, smulLeftCLM_comp_eq]
      exact smulLeftCLM_congr_fun (fun x ↦ by simp only [schwartzMul_apply, mul_comm]) v
    have hsplit : u = TemperedDistribution.smulLeftCLM ℂ (χ : Rn n → ℂ) u +
        TemperedDistribution.smulLeftCLM ℂ (η : Rn n → ℂ) u := by
      dsimp only [η]; rw [smulLeftCLM_sub_fun, add_sub_cancel, hu_supp]
    conv_rhs => rw [hsplit]
    simp only [map_add, map_sub, hcomm_gψ, gη, ← smulLeftCLM_comp_eq g η u]
    abel

/-- Uniform-in-`τ` `H^t` bound on `[L_{s, τ}, M_ψ] u` when `M_χ u ∈ H^{s + t - 1}`. -/
theorem exists_uniform_besselReg_comm_bound (s r₀ t : ℝ) (M : ℕ)
    {u : 𝓢'(Rn n, ℂ)} (hu₀ : MemSobolev r₀ 2 u)
    {φ₀'' χ ψ : 𝓢(Rn n, ℂ)}
    (hψ_cpt : HasCompactSupport (ψ : Rn n → ℂ))
    (hu_supp : TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) u = u)
    (hu_loc : MemSobolev (s + t - 1) 2 (TemperedDistribution.smulLeftCLM ℂ (χ : Rn n → ℂ) u))
    (hdisj : Disjoint (tsupport (ψ : Rn n → ℂ))
      (tsupport ((φ₀'' - χ : 𝓢(Rn n, ℂ)) : Rn n → ℂ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∃ z : H^{t}(Rn n, ℂ), ‖z‖ ≤ K ∧
        z.toDistr =
          TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
              (TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ) u) -
            TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)
              (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ) u) := by
  let η : 𝓢(Rn n, ℂ) := φ₀'' - χ
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_norm_iterCommCLM_le (E := Rn n) 1 s (s + t - 1) ![ψ]
  obtain ⟨k, D, hD0, hD⟩ := exists_disjoint_smoothing_bound hψ_cpt hdisj s t r₀
  obtain ⟨C, hC0, hC⟩ := exists_multiplierBound_besselRegWeight_common (n := n) s M (max 1 k)
  let K : ℝ :=
    C * B₁ * ‖hu_loc.toBesselPotentialSpace‖ + C * D * ‖hu₀.toBesselPotentialSpace‖
  have hK0 : 0 ≤ K := add_nonneg (mul_nonneg (mul_nonneg hC0 hB₁0) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hC0 hD0) (norm_nonneg _))
  refine ⟨K, hK0, fun τ hτ ↦ ?_⟩
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have hm1 := hC 1 (le_max_left _ _) τ hτ'
  have hmk := hC k (le_max_right _ _) τ hτ'
  obtain ⟨L, hL_norm, hL_distr⟩ := hD hmk
  have hord : t ≤ (s + t - 1) - s + (1 : ℕ) := by simp; linarith
  let z₁ : H^{t}(Rn n, ℂ) :=
    BesselPotentialSpace.inclusion hord
      (iterCommCLM hm1 (s + t - 1) ![ψ] hu_loc.toBesselPotentialSpace)
  let z₂ : H^{t}(Rn n, ℂ) := L hu₀.toBesselPotentialSpace
  refine ⟨z₁ - z₂, ?_, ?_⟩
  · have hz₁ : ‖z₁‖ ≤ C * B₁ * ‖hu_loc.toBesselPotentialSpace‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le hord)
          (norm_nonneg _))).trans (by
            rw [one_mul]
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hB₁ hm1) (norm_nonneg _)))
    have hz₂ : ‖z₂‖ ≤ C * D * ‖hu₀.toBesselPotentialSpace‖ :=
      (ContinuousLinearMap.le_opNorm L _).trans
        (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))
    exact (norm_sub_le z₁ z₂).trans (add_le_add hz₁ hz₂)
  · simp only [BesselPotentialSpace.toDistr_sub, z₁, z₂,
      BesselPotentialSpace.toDistr_inclusion, toDistr_iterCommCLM_one, hL_distr,
      MemSobolev.toBesselPotentialSpace_toDistr]
    have hψη0 : TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)
        (TemperedDistribution.smulLeftCLM ℂ (η : Rn n → ℂ) u) = 0 := by
      rw [smulLeftCLM_comp_eq]
      refine smulLeftCLM_zero_fun (fun x ↦ ?_) u
      rw [schwartzMul_apply]
      by_cases h1 : ψ x = 0
      · simp [h1]
      · by_cases h2 : η x = 0
        · simp [h2]
        · exact False.elim (disjoint_left.1 hdisj (subset_tsupport _ h1) (subset_tsupport _ h2))
    have hsplit : u = TemperedDistribution.smulLeftCLM ℂ (χ : Rn n → ℂ) u +
        TemperedDistribution.smulLeftCLM ℂ (η : Rn n → ℂ) u := by
      dsimp only [η]; rw [smulLeftCLM_sub_fun, add_sub_cancel, hu_supp]
    conv_rhs => rw [hsplit]
    simp only [map_add, hψη0, add_zero]
    abel

end Hormander
