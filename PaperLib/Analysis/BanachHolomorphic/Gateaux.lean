module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.Analysis.Complex.WeaklyHolomorphic
import TauCeti.Analysis.Normed.Group.LocallyBounded

/-!
# Gâteaux Holomorphy, Cauchy--Taylor Estimates, and the Vitali Holomorphy Criterion

This module develops Gâteaux holomorphy for mappings $f : E \to F$ between complex normed spaces:

1. **Gâteaux holomorphy and directional derivatives (`Complex.IsGateauxHolomorphicOn`,
   `Complex.gateauxDeriv`)**: complex differentiability along every affine line $z \mapsto x + z h$
   at $z = 0$ on an open domain $U \subseteq E$, together with homogeneity
   $D_G f(x)(c h) = c\,D_G f(x)(h)$ and slice differentiation formulas.
2. **Cauchy and Taylor estimates (`Complex.IsGateauxHolomorphicOn.norm_gateauxDeriv_le`,
   `Complex.IsGateauxHolomorphicOn.norm_sub_sub_gateauxDeriv_le`)**: reducing to $1$-dimensional
   scalar slices via Hahn--Banach duality yields the sharp estimates
   $\|D_G f(x_0)(h)\| \le (M / r) \|h\|$ and
   $\|f(x_0 + h) - f(x_0) - D_G f(x_0)(h)\| \le \frac{M}{r(r - \|h\|)} \|h\|^2$
   whenever $\|f\| \le M$ on $B_E(x_0, r) \subseteq U$ (with no completeness assumption on $F$).
3. **Local norm-boundedness upgrades Gâteaux holomorphy to Fréchet holomorphy
   (`Complex.IsLocallyNormBoundedOn`,
   `Complex.IsGateauxHolomorphicOn.differentiableOn_of_locallyNormBounded`,
   `Complex.gateauxDeriv_eq_fderiv`)**: local norm-boundedness and the Taylor estimate imply
   continuity of $f$ on $U$; Osgood's lemma on $2$-dimensional polydiscs composed with dual
   functionals yields additivity of $D_G f(x_0)$, and the Cauchy--Taylor estimates produce Fréchet
   differentiability on $U$.
4. **Vitali holomorphy criterion (`Complex.differentiableOn_of_tendsto_isGateauxHolomorphicOn`)**:
   a pointwise convergent, locally uniformly bounded sequence of Gâteaux holomorphic maps into a
   complex Banach space converges to a Fréchet holomorphic map on $U$.

## Main declarations

- `Complex.IsGateauxHolomorphicOn`, `Complex.isGateauxHolomorphicOn_def`,
  `Complex.isGateauxHolomorphicOn_iff`, `Complex.IsGateauxHolomorphicOn.isOpen`,
  `Complex.IsGateauxHolomorphicOn.differentiableAt_slice`,
  `Complex.IsGateauxHolomorphicOn.differentiableOn_slice`,
  `Complex.IsGateauxHolomorphicOn.mono`, `Complex.IsGateauxHolomorphicOn.congr`,
  `DifferentiableOn.isGateauxHolomorphicOn`, `LinearMap.isGateauxHolomorphicOn`.
- `Complex.gateauxDeriv`, `Complex.gateauxDeriv_def`, `Complex.gateauxDeriv_zero`,
  `Complex.IsGateauxHolomorphicOn.hasDerivAt_slice`,
  `Complex.IsGateauxHolomorphicOn.hasDerivAt_slice_of_mem`,
  `Complex.IsGateauxHolomorphicOn.gateauxDeriv_smul`, `Complex.gateauxDeriv_eq_fderiv`.
- `Complex.IsGateauxHolomorphicOn.norm_gateauxDeriv_le`,
  `Complex.IsGateauxHolomorphicOn.norm_sub_sub_gateauxDeriv_le`.
- `Complex.IsLocallyNormBoundedOn`, `Complex.isLocallyNormBoundedOn_def`,
  `Complex.isLocallyNormBoundedOn_iff`, `Complex.IsLocallyNormBoundedOn.mono`,
  `Complex.IsLocallyNormBoundedOn.of_forall_norm_le`, `ContinuousOn.isLocallyNormBoundedOn`,
  `Complex.IsGateauxHolomorphicOn.continuousOn_of_locallyNormBounded`,
  `Complex.IsGateauxHolomorphicOn.gateauxDeriv_add_of_locallyNormBounded`,
  `Complex.IsGateauxHolomorphicOn.differentiableOn_of_locallyNormBounded`,
  `Complex.IsGateauxHolomorphicOn.gateauxDeriv_eq_fderiv_of_locallyNormBounded`,
  `Complex.differentiableOn_iff_isGateauxHolomorphicOn_and_isLocallyNormBoundedOn`.
- `Complex.differentiableOn_of_tendsto_isGateauxHolomorphicOn`,
  `Complex.isGateauxHolomorphicOn_of_tendsto_isGateauxHolomorphicOn`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped BigOperators

/-! ### Part 1: Gâteaux holomorphy and directional derivatives -/

section GateauxDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace Complex

/-- A map `f : E → F` between complex normed spaces is **Gâteaux holomorphic** on `U : Set E`
if `U` is open and every complex line slice `z ↦ f (x + z • h)` through `x ∈ U` is complex
differentiable at `0`. -/
def IsGateauxHolomorphicOn (f : E → F) (U : Set E) : Prop :=
  IsOpen U ∧ ∀ x ∈ U, ∀ h : E, DifferentiableAt ℂ (fun z : ℂ ↦ f (x + z • h)) 0

/-- Definitional unfolding of `Complex.IsGateauxHolomorphicOn`. -/
theorem isGateauxHolomorphicOn_def (f : E → F) (U : Set E) :
    IsGateauxHolomorphicOn f U =
      (IsOpen U ∧ ∀ x ∈ U, ∀ h : E, DifferentiableAt ℂ (fun z : ℂ ↦ f (x + z • h)) 0) :=
  rfl

/-- Characterization of `Complex.IsGateauxHolomorphicOn`. -/
@[simp, grind =]
theorem isGateauxHolomorphicOn_iff {f : E → F} {U : Set E} :
    IsGateauxHolomorphicOn f U ↔
      IsOpen U ∧ ∀ x ∈ U, ∀ h : E, DifferentiableAt ℂ (fun z : ℂ ↦ f (x + z • h)) 0 :=
  Iff.rfl

/-- The domain of a Gâteaux holomorphic map is open. -/
theorem IsGateauxHolomorphicOn.isOpen {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) : IsOpen U :=
  hf.1

/-- On a Gâteaux holomorphic domain, every slice `z ↦ f (x + z • h)` is differentiable at `0`. -/
theorem IsGateauxHolomorphicOn.differentiableAt_slice_zero {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) {x : E} (hx : x ∈ U) (h : E) :
    DifferentiableAt ℂ (fun z : ℂ ↦ f (x + z • h)) 0 :=
  hf.2 x hx h

/-- On a Gâteaux holomorphic domain, every slice `z ↦ f (x + z • h)` is complex differentiable at
every `z : ℂ` for which `x + z • h ∈ U`. -/
theorem IsGateauxHolomorphicOn.differentiableAt_slice {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) {x h : E} {z : ℂ} (hz : x + z • h ∈ U) :
    DifferentiableAt ℂ (fun ζ : ℂ ↦ f (x + ζ • h)) z := by
  have hd := (hf.2 (x + z • h) hz h).hasDerivAt
  have hcomp := hd.scomp_of_eq z ((hasDerivAt_id z).sub_const z) (sub_self z).symm
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ζ ↦ ?_)).differentiableAt
  dsimp only [Function.comp_apply, id_eq]
  rw [sub_smul, add_assoc, add_sub_cancel]

/-- On a Gâteaux holomorphic domain `U`, the slice `z ↦ f (x + z • h)` is complex differentiable on
the open preimage `{z : ℂ | x + z • h ∈ U}`. -/
theorem IsGateauxHolomorphicOn.differentiableOn_slice {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) (x h : E) :
    DifferentiableOn ℂ (fun z : ℂ ↦ f (x + z • h)) {z : ℂ | x + z • h ∈ U} :=
  fun _ hz ↦ (hf.differentiableAt_slice hz).differentiableWithinAt

/-- Restricting a Gâteaux holomorphic map to a smaller open set preserves Gâteaux holomorphy. -/
theorem IsGateauxHolomorphicOn.mono {f : E → F} {U V : Set E}
    (hf : IsGateauxHolomorphicOn f U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsGateauxHolomorphicOn f V :=
  ⟨hV, fun x hx h ↦ hf.2 x (hVU hx) h⟩

/-- Gâteaux holomorphy is preserved by agreement on `U`. -/
theorem IsGateauxHolomorphicOn.congr {f₁ f₂ : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f₁ U) (heq : Set.EqOn f₁ f₂ U) :
    IsGateauxHolomorphicOn f₂ U := by
  refine ⟨hf.1, fun x hx h ↦ ?_⟩
  have hnhds : {z : ℂ | x + z • h ∈ U} ∈ 𝓝 (0 : ℂ) :=
    (hf.1.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
      (by simpa using hx)
  refine (hf.2 x hx h).congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with z hz
  exact (heq hz).symm

/-- The **Gâteaux directional derivative** of `f : E → F` at `x` in direction `h`, defined as the
complex derivative of the slice `z ↦ f (x + z • h)` at `z = 0`. -/
def gateauxDeriv (f : E → F) (x h : E) : F :=
  deriv (fun z : ℂ ↦ f (x + z • h)) 0

/-- Definitional formula for `Complex.gateauxDeriv`. -/
theorem gateauxDeriv_def (f : E → F) (x h : E) :
    gateauxDeriv f x h = deriv (fun z : ℂ ↦ f (x + z • h)) 0 :=
  rfl

/-- The Gâteaux directional derivative in the zero direction vanishes. -/
@[simp, grind =]
theorem gateauxDeriv_zero (f : E → F) (x : E) : gateauxDeriv f x 0 = 0 := by
  simp [gateauxDeriv_def]

/-- Along a Gâteaux holomorphic map, the slice `z ↦ f (x + z • h)` has derivative
`gateauxDeriv f x h` at `0`. -/
theorem IsGateauxHolomorphicOn.hasDerivAt_slice {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) {x : E} (hx : x ∈ U) (h : E) :
    HasDerivAt (fun z : ℂ ↦ f (x + z • h)) (gateauxDeriv f x h) 0 :=
  (hf.2 x hx h).hasDerivAt

/-- Along a Gâteaux holomorphic map, the slice `ζ ↦ f (x + ζ • h)` has derivative
`gateauxDeriv f (x + z • h) h` at any `z : ℂ` with `x + z • h ∈ U`. -/
theorem IsGateauxHolomorphicOn.hasDerivAt_slice_of_mem {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) {x h : E} {z : ℂ} (hz : x + z • h ∈ U) :
    HasDerivAt (fun ζ : ℂ ↦ f (x + ζ • h)) (gateauxDeriv f (x + z • h) h) z := by
  have h0 := hf.hasDerivAt_slice hz h
  have hcomp := h0.scomp_of_eq z ((hasDerivAt_id z).sub_const z) (sub_self z).symm
  rw [one_smul] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]
  rw [sub_smul, add_assoc, add_sub_cancel]

/-- Complex homogeneity of the Gâteaux derivative in the direction argument:
`gateauxDeriv f x (c • h) = c • gateauxDeriv f x h`. -/
theorem IsGateauxHolomorphicOn.gateauxDeriv_smul {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) {x : E} (hx : x ∈ U) (c : ℂ) (h : E) :
    gateauxDeriv f x (c • h) = c • gateauxDeriv f x h := by
  have hslice := hf.hasDerivAt_slice hx h
  have hline : HasDerivAt (fun z : ℂ ↦ c * z) c 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
  have hcomp := hslice.scomp_of_eq 0 hline (mul_zero c).symm
  have heq : (fun z : ℂ ↦ f (x + (c * z) • h)) = fun z : ℂ ↦ f (x + z • (c • h)) := by
    ext z
    rw [smul_smul, mul_comm c z]
  change HasDerivAt (fun z : ℂ ↦ f (x + (c * z) • h)) (c • gateauxDeriv f x h) 0 at hcomp
  rw [heq] at hcomp
  exact hcomp.deriv

/-- At any Fréchet differentiable point `x`, the Gâteaux directional derivative agrees with
`fderiv ℂ f x h`. -/
theorem gateauxDeriv_eq_fderiv {f : E → F} {x : E} (hf : DifferentiableAt ℂ f x) (h : E) :
    gateauxDeriv f x h = fderiv ℂ f x h := by
  have hline : HasDerivAt (fun z : ℂ ↦ x + z • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const h).const_add x
  have h0 : x = x + (0 : ℂ) • h := by simp
  have hcomp : HasDerivAt (fun z : ℂ ↦ f (x + z • h)) (fderiv ℂ f x h) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0
  exact hcomp.deriv

end Complex

/-- Every complex Fréchet differentiable map on an open set `U` is Gâteaux holomorphic on `U`. -/
theorem DifferentiableOn.isGateauxHolomorphicOn {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : Complex.IsGateauxHolomorphicOn f U := by
  refine ⟨hU, fun x hx h ↦ ?_⟩
  have hfx : DifferentiableAt ℂ f x := hf.differentiableAt (hU.mem_nhds hx)
  have hline : HasDerivAt (fun z : ℂ ↦ x + z • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const h).const_add x
  have h0 : x = x + (0 : ℂ) • h := by simp
  exact (hfx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0).differentiableAt

/-- Every `ℂ`-linear map `L : E →ₗ[ℂ] F` (even without continuity) is Gâteaux holomorphic on any
open subset `U`. -/
theorem LinearMap.isGateauxHolomorphicOn (L : E →ₗ[ℂ] F) {U : Set E} (hU : IsOpen U) :
    Complex.IsGateauxHolomorphicOn L U := by
  refine ⟨hU, fun x _ h ↦ ?_⟩
  have heq : (fun z : ℂ ↦ L (x + z • h)) = fun z : ℂ ↦ L x + z • L h := by
    ext z
    simp [map_add, map_smul]
  rw [heq]
  exact (differentiableAt_const (L x)).add (differentiableAt_id.smul_const (L h))

end GateauxDefs

/-! ### Part 2: Cauchy and Taylor estimates for Gâteaux holomorphic maps -/

section CauchyTaylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace Complex

private lemma slice_differentiableOn_ball {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) {x₀ h : E} {r : ℝ} (hsub : Metric.ball x₀ r ⊆ U)
    (hh : h ≠ 0) :
    DifferentiableOn ℂ (fun z : ℂ ↦ f (x₀ + z • h)) (Metric.ball (0 : ℂ) (r / ‖h‖)) := by
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  intro z hz
  rw [mem_ball_zero_iff, lt_div_iff₀ hh_pos] at hz
  have hmem : x₀ + z • h ∈ Metric.ball x₀ r := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_smul] using hz
  exact (hf.differentiableAt_slice (hsub hmem)).differentiableWithinAt

/-- **Cauchy derivative estimate for Gâteaux holomorphic maps**: if `f : E → F` is Gâteaux
holomorphic on `U`, `Metric.ball x₀ r ⊆ U` (`0 < r`), and `‖f x‖ ≤ M` for all
`x ∈ Metric.ball x₀ r`, then `‖gateauxDeriv f x₀ h‖ ≤ (M / r) * ‖h‖`. -/
theorem IsGateauxHolomorphicOn.norm_gateauxDeriv_le {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) {x₀ : E} {r M : ℝ} (hr : 0 < r)
    (hsub : Metric.ball x₀ r ⊆ U) (hbound : ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M) (h : E) :
    ‖gateauxDeriv f x₀ h‖ ≤ (M / r) * ‖h‖ := by
  have hx₀ : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hbound x₀ hx₀)
  by_cases hh : h = 0
  · subst hh
    simp
  by_cases hdv : gateauxDeriv f x₀ h = 0
  · rw [hdv, norm_zero]
    positivity
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hρ_pos : 0 < r / ‖h‖ := div_pos hr hh_pos
  obtain ⟨φ, hφ_norm, hφ_apply⟩ := exists_dual_vector ℂ (gateauxDeriv f x₀ h)
    (norm_ne_zero_iff.mpr hdv)
  let g : ℂ → ℂ := fun z ↦ φ (f (x₀ + z • h))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (r / ‖h‖)) :=
    φ.differentiable.comp_differentiableOn (slice_differentiableOn_ball hf hsub hh)
  have hg_deriv0 : deriv g 0 = (‖gateauxDeriv f x₀ h‖ : ℂ) := by
    have hslice := hf.hasDerivAt_slice (hsub hx₀) h
    have hg0 : HasDerivAt g (φ (gateauxDeriv f x₀ h)) 0 := φ.hasFDerivAt.comp_hasDerivAt 0 hslice
    rw [hg0.deriv, hφ_apply]
    rfl
  have hnorm_deriv0 : ‖deriv g 0‖ = ‖gateauxDeriv f x₀ h‖ := by
    rw [hg_deriv0, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hle_R : ∀ R : ℝ, 0 < R → R < r / ‖h‖ → ‖gateauxDeriv f x₀ h‖ ≤ M / R := by
    intro R hR hR_lt
    have hcl_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) (r / ‖h‖) :=
      Metric.closedBall_subset_ball hR_lt
    have hd_cl : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R) :=
      (hg_diff.mono hcl_sub).diffContOnCl_ball Subset.rfl
    have hsp : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖g z‖ ≤ M := by
      intro z hz
      have hmem : x₀ + z • h ∈ Metric.ball x₀ r := by
        have hzb : z ∈ Metric.ball (0 : ℂ) (r / ‖h‖) := hcl_sub (Metric.sphere_subset_closedBall hz)
        rw [mem_ball_zero_iff, lt_div_iff₀ hh_pos] at hzb
        simpa [Metric.mem_ball, dist_eq_norm, norm_smul] using hzb
      calc ‖g z‖ ≤ ‖φ‖ * ‖f (x₀ + z • h)‖ := φ.le_opNorm _
        _ = ‖f (x₀ + z • h)‖ := by rw [hφ_norm, one_mul]
        _ ≤ M := hbound _ hmem
    rw [← hnorm_deriv0]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd_cl hsp
  have hbound_rho : ‖gateauxDeriv f x₀ h‖ ≤ M / (r / ‖h‖) := by
    have htend : Tendsto (fun R : ℝ ↦ M / R) (𝓝[<] (r / ‖h‖)) (𝓝 (M / (r / ‖h‖))) :=
      (tendsto_const_nhds.div tendsto_id hρ_pos.ne').mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hρ_pos] with R hR
    exact hle_R R hR.1 hR.2
  refine hbound_rho.trans_eq ?_
  rw [div_div_eq_mul_div]
  ring

/-- **Quadratic Taylor remainder estimate for Gâteaux holomorphic maps**: if `f : E → F` is
Gâteaux holomorphic on `U`, `Metric.ball x₀ r ⊆ U`, `‖f x‖ ≤ M` for all `x ∈ Metric.ball x₀ r`,
and `‖h‖ < r`, then
`‖f (x₀ + h) - f x₀ - gateauxDeriv f x₀ h‖ ≤ M / (r * (r - ‖h‖)) * ‖h‖ ^ 2`. -/
theorem IsGateauxHolomorphicOn.norm_sub_sub_gateauxDeriv_le {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) {x₀ h : E} {r M : ℝ}
    (hsub : Metric.ball x₀ r ⊆ U) (hbound : ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M)
    (hh : ‖h‖ < r) :
    ‖f (x₀ + h) - f x₀ - gateauxDeriv f x₀ h‖ ≤ M / (r * (r - ‖h‖)) * ‖h‖ ^ 2 := by
  have hr : 0 < r := (norm_nonneg h).trans_lt hh
  have hx₀ : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hbound x₀ hx₀)
  by_cases hh0 : h = 0
  · subst hh0
    simp
  set v : F := f (x₀ + h) - f x₀ - gateauxDeriv f x₀ h
  by_cases hv : v = 0
  · change ‖v‖ ≤ _
    rw [hv, norm_zero]
    have hsub_pos : 0 < r - ‖h‖ := sub_pos.mpr hh
    positivity
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  set ρ : ℝ := r / ‖h‖
  have hρ_gt : 1 < ρ := (one_lt_div hh_pos).mpr hh
  obtain ⟨φ, hφ_norm, hφ_apply⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
  let g : ℂ → ℂ := fun z ↦ φ (f (x₀ + z • h))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) ρ) :=
    φ.differentiable.comp_differentiableOn (slice_differentiableOn_ball hf hsub hh0)
  have hg_deriv0 : deriv g 0 = φ (gateauxDeriv f x₀ h) := by
    have hslice := hf.hasDerivAt_slice (hsub hx₀) h
    exact (φ.hasFDerivAt.comp_hasDerivAt 0 hslice).deriv
  have hv_eq : (‖v‖ : ℂ) = g 1 - g 0 - deriv g 0 := by
    have hφv : φ v = (‖v‖ : ℂ) := hφ_apply
    rw [← hφv]
    simp only [v, g, map_sub, one_smul, zero_smul, add_zero, hg_deriv0]
  have h1_ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    simpa [mem_ball_zero_iff] using hρ_gt
  have htaylor := Complex.hasSum_taylorSeries_on_ball hg_diff h1_ball
  simp only [sub_zero, one_pow, one_smul] at htaylor
  have hsum2 : HasSum (fun m : ℕ ↦ (((m + 2).factorial : ℂ)⁻¹ * iteratedDeriv (m + 2) g 0))
      (g 1 - g 0 - deriv g 0) := by
    have hsplit := (hasSum_nat_add_iff' 2).mpr htaylor
    simpa [Finset.sum_range_succ, Nat.factorial_zero, Nat.factorial_one, iteratedDeriv_zero,
      iteratedDeriv_one, sub_sub] using hsplit
  have hnorm_v : ‖v‖ = ‖g 1 - g 0 - deriv g 0‖ := by
    rw [← hv_eq, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v)]
  have hle_R : ∀ R : ℝ, 1 < R → R < ρ → ‖v‖ ≤ M / (R * (R - 1)) := by
    intro R hR1 hR_lt
    have hR0 : 0 < R := zero_lt_one.trans hR1
    have hcl_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) ρ :=
      Metric.closedBall_subset_ball hR_lt
    have hd_cl : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R) :=
      (hg_diff.mono hcl_sub).diffContOnCl_ball Subset.rfl
    have hsp : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖g z‖ ≤ M := by
      intro z hz
      have hmem : x₀ + z • h ∈ Metric.ball x₀ r := by
        have hzb : z ∈ Metric.ball (0 : ℂ) ρ := hcl_sub (Metric.sphere_subset_closedBall hz)
        rw [mem_ball_zero_iff] at hzb
        have hzb' : ‖z‖ * ‖h‖ < r := (lt_div_iff₀ hh_pos).mp hzb
        simpa [Metric.mem_ball, dist_eq_norm, norm_smul] using hzb'
      calc ‖g z‖ ≤ ‖φ‖ * ‖f (x₀ + z • h)‖ := φ.le_opNorm _
        _ = ‖f (x₀ + z • h)‖ := by rw [hφ_norm, one_mul]
        _ ≤ M := hbound _ hmem
    have hterm_le : ∀ m : ℕ,
        ‖((m + 2).factorial : ℂ)⁻¹ * iteratedDeriv (m + 2) g 0‖ ≤
          M * R⁻¹ ^ (m + 2) := by
      intro m
      have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (m + 2) hR0 hd_cl hsp
      have hfact_pos : (0 : ℝ) < ((m + 2).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (((m + 2).factorial : ℝ)⁻¹) * ‖iteratedDeriv (m + 2) g 0‖
          ≤ (((m + 2).factorial : ℝ)⁻¹) * (((m + 2).factorial : ℝ) * M / R ^ (m + 2)) := by
            gcongr
        _ = M * R⁻¹ ^ (m + 2) := by
            rw [inv_pow]
            field_simp [hfact_pos.ne']
    have hRinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
    have hgeom : HasSum (fun m : ℕ ↦ M * R⁻¹ ^ (m + 2)) (M / (R * (R - 1))) := by
      have h0 : HasSum (fun m : ℕ ↦ (R⁻¹ : ℝ) ^ m) (1 - R⁻¹)⁻¹ :=
        hasSum_geometric_of_lt_one (by positivity) hRinv_lt
      have h1 : HasSum (fun m : ℕ ↦ (M * R⁻¹ ^ 2) * (R⁻¹ : ℝ) ^ m)
          ((M * R⁻¹ ^ 2) * (1 - R⁻¹)⁻¹) := h0.mul_left (M * R⁻¹ ^ 2)
      have hfun : (fun m : ℕ ↦ (M * R⁻¹ ^ 2) * (R⁻¹ : ℝ) ^ m) =
          fun m : ℕ ↦ M * R⁻¹ ^ (m + 2) := by
        ext m
        rw [pow_add]
        ring
      have hval : (M * R⁻¹ ^ 2) * (1 - R⁻¹)⁻¹ = M / (R * (R - 1)) := by
        have hsub_ne : R - 1 ≠ 0 := (sub_pos.mpr hR1).ne'
        field_simp [hR0.ne', hsub_ne]
      rwa [hfun, hval] at h1
    have hlim_lhs : Tendsto (fun N : ℕ ↦ ‖∑ m ∈ Finset.range N,
        ((m + 2).factorial : ℂ)⁻¹ * iteratedDeriv (m + 2) g 0‖) atTop
        (𝓝 ‖g 1 - g 0 - deriv g 0‖) := hsum2.tendsto_sum_nat.norm
    have hlim_rhs : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, M * R⁻¹ ^ (m + 2)) atTop
        (𝓝 (M / (R * (R - 1)))) := hgeom.tendsto_sum_nat
    rw [hnorm_v]
    refine le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun N ↦ ?_
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ hterm_le m)
  have hrho_eq : M / (ρ * (ρ - 1)) = M / (r * (r - ‖h‖)) * ‖h‖ ^ 2 := by
    have hr_ne : r ≠ 0 := hr.ne'
    have hsub_ne : r - ‖h‖ ≠ 0 := (sub_pos.mpr hh).ne'
    have hrho_sub : ρ - 1 ≠ 0 := (sub_pos.mpr hρ_gt).ne'
    dsimp only [ρ]
    field_simp [hr_ne, hh_pos.ne', hsub_ne, hrho_sub]
  change ‖v‖ ≤ M / (r * (r - ‖h‖)) * ‖h‖ ^ 2
  rw [← hrho_eq]
  have hden_ne : ρ * (ρ - 1) ≠ 0 :=
    mul_ne_zero (zero_lt_one.trans hρ_gt).ne' (sub_pos.mpr hρ_gt).ne'
  have htend : Tendsto (fun R : ℝ ↦ M / (R * (R - 1))) (𝓝[<] ρ) (𝓝 (M / (ρ * (ρ - 1)))) :=
    (tendsto_const_nhds.div (tendsto_id.mul (tendsto_id.sub_const 1)) hden_ne).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hρ_gt] with R hR
  exact hle_R R hR.1 hR.2

end Complex

end CauchyTaylor

/-! ### Part 3: Local boundedness and Fréchet holomorphy -/

section LocalBoundedAndFrechet

namespace Complex

section IsLocallyNormBoundedDefs

variable {E F : Type*} [PseudoMetricSpace E] [Norm F]

/-- A map `f : E → F` is **locally norm-bounded** on `U : Set E` if every `x₀ ∈ U` has a ball
`Metric.ball x₀ r` on whose intersection with `U` the norm `‖f x‖` is bounded. -/
def IsLocallyNormBoundedOn (f : E → F) (U : Set E) : Prop :=
  ∀ x₀ ∈ U, ∃ r > 0, ∃ M, ∀ x ∈ Metric.ball x₀ r ∩ U, ‖f x‖ ≤ M

/-- Definitional unfolding of `Complex.IsLocallyNormBoundedOn`. -/
theorem isLocallyNormBoundedOn_def (f : E → F) (U : Set E) :
    IsLocallyNormBoundedOn f U =
      (∀ x₀ ∈ U, ∃ r > 0, ∃ M, ∀ x ∈ Metric.ball x₀ r ∩ U, ‖f x‖ ≤ M) :=
  rfl

/-- Characterization of `Complex.IsLocallyNormBoundedOn`. -/
@[simp, grind =]
theorem isLocallyNormBoundedOn_iff {f : E → F} {U : Set E} :
    IsLocallyNormBoundedOn f U ↔
      ∀ x₀ ∈ U, ∃ r > 0, ∃ M, ∀ x ∈ Metric.ball x₀ r ∩ U, ‖f x‖ ≤ M :=
  Iff.rfl

/-- Local norm-boundedness is inherited by subsets. -/
theorem IsLocallyNormBoundedOn.mono {f : E → F} {U V : Set E}
    (hf : IsLocallyNormBoundedOn f U) (hVU : V ⊆ U) : IsLocallyNormBoundedOn f V := by
  intro x₀ hx₀
  obtain ⟨r, hr, M, hM⟩ := hf x₀ (hVU hx₀)
  exact ⟨r, hr, M, fun x hx ↦ hM x ⟨hx.1, hVU hx.2⟩⟩

/-- Every globally bounded map on `U` is locally norm-bounded on `U`. -/
theorem IsLocallyNormBoundedOn.of_forall_norm_le {f : E → F} {U : Set E} {M : ℝ}
    (hM : ∀ x ∈ U, ‖f x‖ ≤ M) : IsLocallyNormBoundedOn f U :=
  fun _ _ ↦ ⟨1, zero_lt_one, M, fun x hx ↦ hM x hx.2⟩

end IsLocallyNormBoundedDefs

section IsLocallyNormBoundedCont

variable {E F : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup F]

/-- On an open set `U`, every continuous map is locally norm-bounded. -/
theorem _root_.ContinuousOn.isLocallyNormBoundedOn {f : E → F} {U : Set E} (hf : ContinuousOn f U)
    (hU : IsOpen U) : IsLocallyNormBoundedOn f U := by
  intro x₀ hx₀
  have hcont : ContinuousAt f x₀ := hf.continuousAt (hU.mem_nhds hx₀)
  have hnhds : {x : E | ‖f x‖ < ‖f x₀‖ + 1} ∈ 𝓝 x₀ :=
    hcont.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  exact ⟨r, hr, ‖f x₀‖ + 1, fun x hx ↦ (hball hx.1).le⟩

end IsLocallyNormBoundedCont

section IsLocallyNormBoundedOpen

variable {E F : Type*} [PseudoMetricSpace E] [Norm F]

/-- On an open set, `IsLocallyNormBoundedOn` gives a ball wholly contained in `U` on which `f` is
bounded. -/
private lemma IsLocallyNormBoundedOn.exists_ball_subset_norm_le {f : E → F} {U : Set E}
    (hU : IsOpen U) (hbdd : IsLocallyNormBoundedOn f U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, ∃ M : ℝ, Metric.ball x₀ r ⊆ U ∧ ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M := by
  obtain ⟨r₁, hr₁, hU₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨r₂, hr₂, M, hM⟩ := hbdd x₀ hx₀
  let r := min r₁ r₂
  refine ⟨r, lt_min hr₁ hr₂, M, (Metric.ball_subset_ball (min_le_left _ _)).trans hU₁, ?_⟩
  intro x hx
  exact hM x ⟨Metric.ball_subset_ball (min_le_right _ _) hx,
    hU₁ (Metric.ball_subset_ball (min_le_left _ _) hx)⟩

end IsLocallyNormBoundedOpen

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A Gâteaux holomorphic and locally norm-bounded map on an open set `U` is continuous on `U`. -/
theorem IsGateauxHolomorphicOn.continuousOn_of_locallyNormBounded {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) (hbdd : IsLocallyNormBoundedOn f U) :
    ContinuousOn f U := by
  refine fun x₀ hx₀ ↦ ContinuousAt.continuousWithinAt ?_
  obtain ⟨r, hr, M, hsub, hM⟩ := hbdd.exists_ball_subset_norm_le hf.1 hx₀
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (Metric.mem_ball_self hr))
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ : ℝ := min (r / 2) (ε * r / (2 * (2 * M + 1)))
  have hδ : 0 < δ := lt_min (half_pos hr) (by positivity)
  refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  set h : E := y - x₀
  have hh_lt_half : ‖h‖ < r / 2 := hy.trans_le (min_le_left _ _)
  have hh_lt_r : ‖h‖ < r := hh_lt_half.trans (half_lt_self hr)
  have hr_sub : r / 2 < r - ‖h‖ := by linarith
  have htaylor := hf.norm_sub_sub_gateauxDeriv_le hsub hM hh_lt_r
  have hcauchy := hf.norm_gateauxDeriv_le hr hsub hM h
  have h1 : M / (r * (r - ‖h‖)) * ‖h‖ ^ 2 ≤ (2 * M / r ^ 2) * ‖h‖ ^ 2 := by
    have hden : r * (r / 2) ≤ r * (r - ‖h‖) := by gcongr
    have hdiv : M / (r * (r - ‖h‖)) ≤ M / (r * (r / 2)) :=
      div_le_div_of_nonneg_left hM_nn (by positivity) hden
    have heq : M / (r * (r / 2)) = 2 * M / r ^ 2 := by
      field_simp [hr.ne']
    exact (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)).trans_eq (by rw [heq])
  have h2 : (2 * M / r ^ 2) * ‖h‖ ^ 2 ≤ (M / r) * ‖h‖ := by
    have h_le : 2 * ‖h‖ ≤ r := by linarith
    have hmul := mul_le_mul_of_nonneg_left h_le (by positivity : 0 ≤ M * ‖h‖ / r ^ 2)
    calc (2 * M / r ^ 2) * ‖h‖ ^ 2 = (M * ‖h‖ / r ^ 2) * (2 * ‖h‖) := by ring
      _ ≤ (M * ‖h‖ / r ^ 2) * r := hmul
      _ = (M / r) * ‖h‖ := by field_simp [hr.ne']
  have h3 : (2 * M / r) * ‖h‖ < ε := by
    have hle : ‖h‖ < ε * r / (2 * (2 * M + 1)) := hy.trans_le (min_le_right _ _)
    have hmul : (2 * M / r) * ‖h‖ ≤ ((2 * M + 1) / r) * ‖h‖ := by
      gcongr; linarith
    have hlt : ((2 * M + 1) / r) * ‖h‖ < ((2 * M + 1) / r) * (ε * r / (2 * (2 * M + 1))) :=
      mul_lt_mul_of_pos_left hle (by positivity)
    have hval : ((2 * M + 1) / r) * (ε * r / (2 * (2 * M + 1))) = ε / 2 := by
      have h2m : (2 * M + 1) ≠ 0 := by positivity
      field_simp [hr.ne', h2m]
    linarith [hmul.trans_lt (hlt.trans_eq hval)]
  calc ‖f y - f x₀‖ = ‖(f (x₀ + h) - f x₀ - gateauxDeriv f x₀ h) + gateauxDeriv f x₀ h‖ := by
        simp [h]
    _ ≤ ‖f (x₀ + h) - f x₀ - gateauxDeriv f x₀ h‖ + ‖gateauxDeriv f x₀ h‖ := norm_add_le _ _
    _ ≤ M / (r * (r - ‖h‖)) * ‖h‖ ^ 2 + (M / r) * ‖h‖ := add_le_add htaylor hcauchy
    _ ≤ (M / r) * ‖h‖ + (M / r) * ‖h‖ := add_le_add (h1.trans h2) le_rfl
    _ = (2 * M / r) * ‖h‖ := by ring
    _ < ε := h3

/-- For a Gâteaux holomorphic and locally norm-bounded map on an open set `U`, `gateauxDeriv f x₀`
is additive in the direction argument. -/
theorem IsGateauxHolomorphicOn.gateauxDeriv_add_of_locallyNormBounded {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) (hbdd : IsLocallyNormBoundedOn f U) {x₀ : E} (hx₀ : x₀ ∈ U)
    (h₁ h₂ : E) :
    gateauxDeriv f x₀ (h₁ + h₂) = gateauxDeriv f x₀ h₁ + gateauxDeriv f x₀ h₂ := by
  have hcont : ContinuousOn f U := hf.continuousOn_of_locallyNormBounded hbdd
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ ↦ ?_
  let L : (Fin 2 → ℂ) → E := fun t ↦ x₀ + t 0 • h₁ + t 1 • h₂
  let S : Set (Fin 2 → ℂ) := L ⁻¹' U
  have hL_cont : Continuous L :=
    (continuous_const.add ((continuous_apply 0).smul continuous_const)).add
      ((continuous_apply 1).smul continuous_const)
  have hS_open : IsOpen S := hf.1.preimage hL_cont
  have h0S : (0 : Fin 2 → ℂ) ∈ S := by simpa [S, L] using hx₀
  let G : (Fin 2 → ℂ) → ℂ := fun t ↦ φ (f (L t))
  have hG_cont : ContinuousOn G S :=
    φ.continuous.comp_continuousOn (hcont.comp hL_cont.continuousOn (mapsTo_preimage _ _))
  have hG_sep : ∀ t ∈ S, ∀ i : Fin 2,
      DifferentiableAt ℂ (fun ζ : ℂ ↦ G (Function.update t i ζ)) (t i) := by
    intro t ht i
    fin_cases i
    · dsimp
      have heq : (fun ζ : ℂ ↦ G (Function.update t 0 ζ)) =
          fun ζ : ℂ ↦ φ (f ((x₀ + t 1 • h₂) + ζ • h₁)) := by
        ext ζ
        simp only [G, L, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        abel_nf
      have hmem : (x₀ + t 1 • h₂) + t 0 • h₁ ∈ U := by
        simpa [S, L, add_assoc, add_comm, add_left_comm] using ht
      rw [heq]
      exact φ.differentiableAt.comp (t 0) (hf.differentiableAt_slice hmem)
    · dsimp
      have heq : (fun ζ : ℂ ↦ G (Function.update t 1 ζ)) =
          fun ζ : ℂ ↦ φ (f ((x₀ + t 0 • h₁) + ζ • h₂)) := by
        ext ζ
        simp only [G, L, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      have hmem : (x₀ + t 0 • h₁) + t 1 • h₂ ∈ U := by simpa [S, L] using ht
      rw [heq]
      exact φ.differentiableAt.comp (t 1) (hf.differentiableAt_slice hmem)
  have hG_diff : DifferentiableAt ℂ G 0 :=
    (hG_cont.analyticAt_of_differentiableAt_update (hS_open.mem_nhds h0S) hG_sep).differentiableAt
  let e₀ : Fin 2 → ℂ := ![1, 0]
  let e₁ : Fin 2 → ℂ := ![0, 1]
  let e₀₁ : Fin 2 → ℂ := ![1, 1]
  have hesum : e₀₁ = e₀ + e₁ := by ext i; fin_cases i <;> simp [e₀, e₁, e₀₁]
  have hf_e0 : fderiv ℂ G 0 e₀ = φ (gateauxDeriv f x₀ h₁) := by
    let ι : ℂ →L[ℂ] (Fin 2 → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight e₀
    have hι0 : (0 : Fin 2 → ℂ) = ι 0 := (map_zero ι).symm
    have hcomp : HasDerivAt (G ∘ ι) (fderiv ℂ G 0 (ι 1)) 0 :=
      hG_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 ι.hasDerivAt hι0
    have hι1 : ι 1 = e₀ := by simp [ι]
    rw [hι1] at hcomp
    have hG_eq : G ∘ ι = fun z : ℂ ↦ φ (f (x₀ + z • h₁)) := by
      ext z
      simp [G, L, ι, e₀]
    have h2 : HasDerivAt (fun z : ℂ ↦ φ (f (x₀ + z • h₁))) (φ (gateauxDeriv f x₀ h₁)) 0 :=
      φ.hasFDerivAt.comp_hasDerivAt 0 (hf.hasDerivAt_slice hx₀ h₁)
    rw [hG_eq] at hcomp
    exact hcomp.unique h2
  have hf_e1 : fderiv ℂ G 0 e₁ = φ (gateauxDeriv f x₀ h₂) := by
    let ι : ℂ →L[ℂ] (Fin 2 → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight e₁
    have hι0 : (0 : Fin 2 → ℂ) = ι 0 := (map_zero ι).symm
    have hcomp : HasDerivAt (G ∘ ι) (fderiv ℂ G 0 (ι 1)) 0 :=
      hG_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 ι.hasDerivAt hι0
    have hι1 : ι 1 = e₁ := by simp [ι]
    rw [hι1] at hcomp
    have hG_eq : G ∘ ι = fun z : ℂ ↦ φ (f (x₀ + z • h₂)) := by
      ext z
      simp [G, L, ι, e₁]
    have h2 : HasDerivAt (fun z : ℂ ↦ φ (f (x₀ + z • h₂))) (φ (gateauxDeriv f x₀ h₂)) 0 :=
      φ.hasFDerivAt.comp_hasDerivAt 0 (hf.hasDerivAt_slice hx₀ h₂)
    rw [hG_eq] at hcomp
    exact hcomp.unique h2
  have hf_e01 : fderiv ℂ G 0 e₀₁ = φ (gateauxDeriv f x₀ (h₁ + h₂)) := by
    let ι : ℂ →L[ℂ] (Fin 2 → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight e₀₁
    have hι0 : (0 : Fin 2 → ℂ) = ι 0 := (map_zero ι).symm
    have hcomp : HasDerivAt (G ∘ ι) (fderiv ℂ G 0 (ι 1)) 0 :=
      hG_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 ι.hasDerivAt hι0
    have hι1 : ι 1 = e₀₁ := by simp [ι]
    rw [hι1] at hcomp
    have hG_eq : G ∘ ι = fun z : ℂ ↦ φ (f (x₀ + z • (h₁ + h₂))) := by
      ext z
      simp only [Function.comp_apply, G, L, ι, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul, mul_one, e₀₁,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_add]
      rw [add_assoc]
    have h2 : HasDerivAt (fun z : ℂ ↦ φ (f (x₀ + z • (h₁ + h₂))))
        (φ (gateauxDeriv f x₀ (h₁ + h₂))) 0 :=
      φ.hasFDerivAt.comp_hasDerivAt 0 (hf.hasDerivAt_slice hx₀ (h₁ + h₂))
    rw [hG_eq] at hcomp
    exact hcomp.unique h2
  rw [map_add, ← hf_e0, ← hf_e1, ← hf_e01, hesum, map_add]

/-- **Gâteaux holomorphy plus local norm-boundedness implies Fréchet holomorphy**: if `f : E → F`
is Gâteaux holomorphic and locally norm-bounded on `U`, then `f` is complex Fréchet differentiable
on `U` (with no finite-dimensionality assumption on `E` and no completeness assumption on `F`). -/
theorem IsGateauxHolomorphicOn.differentiableOn_of_locallyNormBounded {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) (hbdd : IsLocallyNormBoundedOn f U) :
    DifferentiableOn ℂ f U := by
  intro x₀ hx₀
  obtain ⟨r, hr, M, hsub, hM⟩ := hbdd.exists_ball_subset_norm_le hf.1 hx₀
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (Metric.mem_ball_self hr))
  let L₀ : E →ₗ[ℂ] F :=
    { toFun := gateauxDeriv f x₀
      map_add' := hf.gateauxDeriv_add_of_locallyNormBounded hbdd hx₀
      map_smul' := hf.gateauxDeriv_smul hx₀ }
  let L : E →L[ℂ] F := L₀.mkContinuous (M / r) fun h ↦ by
    simpa [L₀] using hf.norm_gateauxDeriv_le hr hsub hM h
  have hdiff : HasFDerivAt f L x₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let δ : ℝ := min (r / 2) (c * r ^ 2 / (2 * (M + 1)))
    have hδ : 0 < δ := lt_min (half_pos hr) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
    rw [mem_ball_zero_iff] at hh
    have hh_r : ‖h‖ < r := hh.trans_le ((min_le_left _ _).trans (half_lt_self hr).le)
    have hh_half : ‖h‖ < r / 2 := hh.trans_le (min_le_left _ _)
    have hr_sub : r / 2 < r - ‖h‖ := by linarith
    have htaylor := hf.norm_sub_sub_gateauxDeriv_le hsub hM hh_r
    have h1 : M / (r * (r - ‖h‖)) * ‖h‖ ^ 2 ≤ (2 * M / r ^ 2) * ‖h‖ ^ 2 := by
      have hden : r * (r / 2) ≤ r * (r - ‖h‖) := by gcongr
      have hdiv : M / (r * (r - ‖h‖)) ≤ M / (r * (r / 2)) :=
        div_le_div_of_nonneg_left hM_nn (by positivity) hden
      have heq : M / (r * (r / 2)) = 2 * M / r ^ 2 := by field_simp [hr.ne']
      exact (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)).trans_eq (by rw [heq])
    have h2 : (2 * M / r ^ 2) * ‖h‖ ≤ c := by
      have h_le : ‖h‖ ≤ c * r ^ 2 / (2 * (M + 1)) := (hh.trans_le (min_le_right _ _)).le
      have hmul : (2 * M / r ^ 2) * ‖h‖ ≤ (2 * (M + 1) / r ^ 2) * ‖h‖ := by
        gcongr; linarith
      have hle2 : (2 * (M + 1) / r ^ 2) * ‖h‖ ≤
          (2 * (M + 1) / r ^ 2) * (c * r ^ 2 / (2 * (M + 1))) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)
      have hval : (2 * (M + 1) / r ^ 2) * (c * r ^ 2 / (2 * (M + 1))) = c := by
        have hm : 2 * (M + 1) ≠ 0 := by positivity
        field_simp [hr.ne', hm]
      exact (hmul.trans hle2).trans_eq hval
    calc ‖f (x₀ + h) - f x₀ - L h‖
        = ‖f (x₀ + h) - f x₀ - gateauxDeriv f x₀ h‖ := rfl
      _ ≤ (2 * M / r ^ 2) * ‖h‖ ^ 2 := htaylor.trans h1
      _ = ((2 * M / r ^ 2) * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  exact hdiff.differentiableAt.differentiableWithinAt

/-- Under Gâteaux holomorphy and local norm-boundedness on `U`, `gateauxDeriv f x h` coincides
with `fderiv ℂ f x h` at every `x ∈ U`. -/
theorem IsGateauxHolomorphicOn.gateauxDeriv_eq_fderiv_of_locallyNormBounded {f : E → F} {U : Set E}
    (hf : IsGateauxHolomorphicOn f U) (hbdd : IsLocallyNormBoundedOn f U) {x : E} (hx : x ∈ U)
    (h : E) : gateauxDeriv f x h = fderiv ℂ f x h :=
  gateauxDeriv_eq_fderiv
    ((hf.differentiableOn_of_locallyNormBounded hbdd).differentiableAt (hf.1.mem_nhds hx)) h

/-- Characterization of complex Fréchet holomorphy on an open set `U` as Gâteaux holomorphy
together with local norm-boundedness. -/
theorem differentiableOn_iff_isGateauxHolomorphicOn_and_isLocallyNormBoundedOn {f : E → F}
    {U : Set E} (hU : IsOpen U) :
    DifferentiableOn ℂ f U ↔ IsGateauxHolomorphicOn f U ∧ IsLocallyNormBoundedOn f U :=
  ⟨fun hf ↦ ⟨hf.isGateauxHolomorphicOn hU, hf.continuousOn.isLocallyNormBoundedOn hU⟩,
    fun ⟨hf, hbdd⟩ ↦ hf.differentiableOn_of_locallyNormBounded hbdd⟩

end Complex

end LocalBoundedAndFrechet

/-! ### Part 4: Vitali holomorphy criterion -/

section VitaliCriterion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace Complex

/-- A pointwise convergent, locally uniformly bounded sequence of Gâteaux holomorphic maps into a
complex Banach space `F` has a Gâteaux holomorphic limit. -/
theorem isGateauxHolomorphicOn_of_tendsto_isGateauxHolomorphicOn {f_n : ℕ → E → F} {f : E → F}
    {U : Set E} (hf_n : ∀ n, IsGateauxHolomorphicOn (f_n n) U)
    (hbdd : ∀ x₀ ∈ U, ∃ r > 0, ∃ M, ∀ n, ∀ x ∈ Metric.ball x₀ r ∩ U, ‖f_n n x‖ ≤ M)
    (htend : ∀ x ∈ U, Tendsto (fun n ↦ f_n n x) atTop (𝓝 (f x))) :
    IsGateauxHolomorphicOn f U := by
  have hU : IsOpen U := (hf_n 0).1
  refine ⟨hU, fun x₀ hx₀ h ↦ ?_⟩
  by_cases hh : h = 0
  · subst hh
    have hconst : (fun z : ℂ ↦ f (x₀ + z • (0 : E))) = fun _ ↦ f x₀ := by ext; simp
    rw [hconst]
    exact differentiableAt_const _
  obtain ⟨r₁, hr₁, hU₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨r₂, hr₂, M, hM⟩ := hbdd x₀ hx₀
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hsub : Metric.ball x₀ r ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hU₁
  have hM' : ∀ n, ∀ x ∈ Metric.ball x₀ r, ‖f_n n x‖ ≤ M := fun n x hx ↦
    hM n x ⟨Metric.ball_subset_ball (min_le_right _ _) hx, hsub hx⟩
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  let δ : ℝ := r / ‖h‖
  have hδ : 0 < δ := div_pos hr hh_pos
  have hslice_mem : ∀ z ∈ Metric.ball (0 : ℂ) δ, x₀ + z • h ∈ Metric.ball x₀ r := fun z hz ↦ by
    rw [mem_ball_zero_iff, lt_div_iff₀ hh_pos] at hz
    simpa [Metric.mem_ball, dist_eq_norm, norm_smul] using hz
  have hweak : ∀ φ : StrongDual ℂ F,
      DifferentiableOn ℂ (fun z : ℂ ↦ φ (f (x₀ + z • h))) (Metric.ball (0 : ℂ) δ) := by
    intro φ
    let g_n : ℕ → ℂ → ℂ := fun n z ↦ φ (f_n n (x₀ + z • h))
    let g : ℂ → ℂ := fun z ↦ φ (f (x₀ + z • h))
    have hg_diff : ∀ n, DifferentiableOn ℂ (g_n n) (Metric.ball (0 : ℂ) δ) := fun n z hz ↦
      (φ.differentiableAt.comp z
        ((hf_n n).differentiableAt_slice (hsub (hslice_mem z hz)))).differentiableWithinAt
    have hg_bdd : TauCeti.IsLocallyBoundedOn g_n (Metric.ball (0 : ℂ) δ) :=
      TauCeti.isLocallyBoundedOn_of_forall_norm_le fun n z hz ↦
        (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM' n _ (hslice_mem z hz))
          (norm_nonneg _))
    have hg_tend : ∀ z ∈ Metric.ball (0 : ℂ) δ, Tendsto (fun n ↦ g_n n z) atTop (𝓝 (g z)) :=
      fun z hz ↦ (φ.continuous.tendsto _).comp (htend _ (hsub (hslice_mem z hz)))
    have hloc : TendstoLocallyUniformlyOn g_n g atTop (Metric.ball (0 : ℂ) δ) :=
      TauCeti.tendstoLocallyUniformlyOn_of_isLocallyBoundedOn_of_forall_tendsto
        Metric.isOpen_ball hg_diff hg_bdd hg_tend
    exact hloc.differentiableOn (Eventually.of_forall hg_diff) Metric.isOpen_ball
  have hdiff_ball : DifferentiableOn ℂ (fun z : ℂ ↦ f (x₀ + z • h)) (Metric.ball (0 : ℂ) δ) :=
    TauCeti.differentiableOn_of_forall_dual hweak Metric.isOpen_ball
  exact hdiff_ball.differentiableAt (Metric.ball_mem_nhds 0 hδ)

/-- **Vitali holomorphy criterion**: if `(f_n : ℕ → E → F)` is a sequence of Gâteaux holomorphic
maps on `U` that is locally uniformly bounded on `U` and converges pointwise on `U` to `f`, where
`F` is a complex Banach space, then `f` is complex Fréchet differentiable on `U`. -/
theorem differentiableOn_of_tendsto_isGateauxHolomorphicOn {f_n : ℕ → E → F} {f : E → F}
    {U : Set E} (hf_n : ∀ n, IsGateauxHolomorphicOn (f_n n) U)
    (hbdd : ∀ x₀ ∈ U, ∃ r > 0, ∃ M, ∀ n, ∀ x ∈ Metric.ball x₀ r ∩ U, ‖f_n n x‖ ≤ M)
    (htend : ∀ x ∈ U, Tendsto (fun n ↦ f_n n x) atTop (𝓝 (f x))) :
    DifferentiableOn ℂ f U := by
  have hg : IsGateauxHolomorphicOn f U :=
    isGateauxHolomorphicOn_of_tendsto_isGateauxHolomorphicOn hf_n hbdd htend
  have hf_bdd : IsLocallyNormBoundedOn f U := by
    intro x₀ hx₀
    obtain ⟨r, hr, M, hM⟩ := hbdd x₀ hx₀
    refine ⟨r, hr, M, fun x hx ↦ ?_⟩
    exact le_of_tendsto ((htend x hx.2).norm) (Eventually.of_forall fun n ↦ hM n x hx)
  exact hg.differentiableOn_of_locallyNormBounded hf_bdd

end Complex

end VitaliCriterion

end
