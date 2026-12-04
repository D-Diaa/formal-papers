module

public import PaperLib.Geometry.Finsler.ManifoldAlphaBeta

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Homothetic Zermelo Randers Normal-Tube Correspondence

Local implicit-function correspondence between Riemannian normal-distance tubes and Zermelo Randers
normal-distance tubes under homothetic wind fields `W` (`IsHomotheticFieldWith I (-2 * k₀) W`,
`‖W x₀‖ < 1`) on smooth boundaryless finite-dimensional Riemannian manifolds `(M, I)`:

1. **Homothetic time reparametrization**: `homotheticTimeReparam` (`s(τ) = ∫₀^τ exp(2 k₀ u) du`)
   and its domain-guarded inverse `homotheticTimeReparamInv` on `{s | 0 < 1 + 2 k₀ s}`, with
   derivative, integral, monotonicity, `C^∞`, and composition laws.
2. **Bidirectional local tube existence (`\label{thm:randers-homothetic-tube}`)**:
   - `exists_randers_eikonal_of_riemannian_eikonal`: from a local `C^k` (`2 ≤ k`) Riemannian
     eikonal tube `d_h` (`‖∇ d_h‖ = 1`) around `x₀ ∈ S`, constructs matched open tubes
     `U_h', U_F ⊆ U_h` and a `C^k` Randers eikonal function `d_F` (`F*(d d_F) = 1`) solving
     `d_h (flowOf W (-d_F y) y) = homotheticTimeReparam k₀ (d_F y)` with
     `{y ∈ U_F | d_F y = τ} = flowOf W τ '' {x ∈ U_h' | d_h x = homotheticTimeReparam k₀ τ}`.
   - `exists_riemannian_eikonal_of_randers_eikonal`: converse construction from a local `C^k`
     Randers eikonal tube `d_F` (`F*(d d_F) = 1`) via the implicit arrival time
     `d_F (flowOf W τ x) = τ` and `d_h x = homotheticTimeReparam k₀ (τ_F x)`.
3. **Domain-authentic witnesses**: Euclidean positive tube-construction witness on `ℝ²`
   (`randers_eikonal_hyperplane_euclideanTwo_witness`) and range-bound sharpness witness
   `not_exists_homotheticTimeReparam_eq_neg_one`.

## Main declarations

- `FinslerGeometry.homotheticTimeReparam`, `FinslerGeometry.homotheticTimeReparamInv`,
  `FinslerGeometry.hasDerivAt_homotheticTimeReparam`,
  `FinslerGeometry.homotheticTimeReparam_eq_integral`,
  `FinslerGeometry.strictMono_homotheticTimeReparam`,
  `FinslerGeometry.contDiff_homotheticTimeReparam`,
  `FinslerGeometry.homotheticTimeReparamInv_comp`,
  `FinslerGeometry.homotheticTimeReparam_comp_inv`,
  `FinslerGeometry.contDiffAt_homotheticTimeReparamInv`.
- `FinslerGeometry.exists_randers_eikonal_of_riemannian_eikonal`,
  `FinslerGeometry.exists_riemannian_eikonal_of_randers_eikonal`.
- `FinslerGeometry.randers_eikonal_hyperplane_euclideanTwo_witness`,
  `FinslerGeometry.not_exists_homotheticTimeReparam_eq_neg_one`.
-/

@[expose] public section

open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace FinslerGeometry

/-! ### 1. Homothetic Time Reparametrization -/

section HomotheticTimeReparam

/-- **Homothetic flow time reparametrization** `s(τ) = ∫₀^τ exp(2 k₀ u) du`:
equals `τ` for `k₀ = 0` and `(exp(2 k₀ τ) - 1) / (2 k₀)` for `k₀ ≠ 0`. -/
def homotheticTimeReparam (k₀ τ : ℝ) : ℝ :=
  if k₀ = 0 then τ else (Real.exp (2 * k₀ * τ) - 1) / (2 * k₀)

theorem homotheticTimeReparam_def (k₀ τ : ℝ) :
    homotheticTimeReparam k₀ τ = if k₀ = 0 then τ else (Real.exp (2 * k₀ * τ) - 1) / (2 * k₀) :=
  rfl

@[simp, grind =]
theorem homotheticTimeReparam_zero (k₀ : ℝ) : homotheticTimeReparam k₀ 0 = 0 := by
  rw [homotheticTimeReparam_def]; split_ifs <;> simp

@[simp, grind =]
theorem homotheticTimeReparam_of_zero (τ : ℝ) : homotheticTimeReparam 0 τ = τ := by
  simp [homotheticTimeReparam_def]

/-- Derivative law `s'(τ) = exp(2 k₀ τ)` for all `k₀, τ ∈ ℝ`. -/
theorem hasDerivAt_homotheticTimeReparam (k₀ τ : ℝ) :
    HasDerivAt (homotheticTimeReparam k₀) (Real.exp (2 * k₀ * τ)) τ := by
  rw [show homotheticTimeReparam k₀ =
      fun u ↦ if k₀ = 0 then u else (Real.exp (2 * k₀ * u) - 1) / (2 * k₀) from
    funext (homotheticTimeReparam_def k₀)]
  by_cases hk : k₀ = 0
  · subst hk; simp only [ite_true, mul_zero, zero_mul, Real.exp_zero]; exact hasDerivAt_id τ
  · simp only [hk, ite_false]
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * k₀ * u) (2 * k₀) τ := by
      simpa only [mul_one, id] using (hasDerivAt_id τ).const_mul (2 * k₀)
    have h2 : HasDerivAt (fun u ↦ (Real.exp (2 * k₀ * u) - 1) / (2 * k₀))
        (Real.exp (2 * k₀ * τ) * (2 * k₀) / (2 * k₀)) τ :=
      ((h1.exp).sub_const 1).div_const (2 * k₀)
    have h2k : 2 * k₀ ≠ 0 := mul_ne_zero two_ne_zero hk
    rwa [mul_div_cancel_right₀ _ h2k] at h2

/-- Integral representation `s(τ) = ∫ u in 0..τ, exp(2 k₀ u)`. -/
theorem homotheticTimeReparam_eq_integral (k₀ τ : ℝ) :
    homotheticTimeReparam k₀ τ = ∫ u in (0 : ℝ)..τ, Real.exp (2 * k₀ * u) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_homotheticTimeReparam k₀ u)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 τ)
  rw [homotheticTimeReparam_zero, sub_zero] at h
  exact h.symm

/-- `homotheticTimeReparam k₀` is strictly increasing for every `k₀ ∈ ℝ`. -/
theorem strictMono_homotheticTimeReparam (k₀ : ℝ) : StrictMono (homotheticTimeReparam k₀) :=
  strictMono_of_deriv_pos fun τ ↦ by
    rw [(hasDerivAt_homotheticTimeReparam k₀ τ).deriv]; exact Real.exp_pos _

/-- `homotheticTimeReparam k₀` is `C^∞` for every `k₀ ∈ ℝ`. -/
theorem contDiff_homotheticTimeReparam (k₀ : ℝ) : ContDiff ℝ ∞ (homotheticTimeReparam k₀) := by
  rw [show homotheticTimeReparam k₀ =
      fun u ↦ if k₀ = 0 then u else (Real.exp (2 * k₀ * u) - 1) / (2 * k₀) from
    funext (homotheticTimeReparam_def k₀)]
  by_cases hk : k₀ = 0
  · subst hk; simp only [ite_true]; exact contDiff_id
  · simp only [hk, ite_false]
    exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const _

/-- Inverse of `homotheticTimeReparam k₀` on `{s | 0 < 1 + 2 k₀ s}`:
equals `s` for `k₀ = 0` and `log(1 + 2 k₀ s) / (2 k₀)` for `k₀ ≠ 0`. -/
def homotheticTimeReparamInv (k₀ s : ℝ) : ℝ :=
  if k₀ = 0 then s else Real.log (1 + 2 * k₀ * s) / (2 * k₀)

theorem homotheticTimeReparamInv_def (k₀ s : ℝ) :
    homotheticTimeReparamInv k₀ s =
      if k₀ = 0 then s else Real.log (1 + 2 * k₀ * s) / (2 * k₀) := rfl

@[simp, grind =]
theorem homotheticTimeReparamInv_zero (k₀ : ℝ) : homotheticTimeReparamInv k₀ 0 = 0 := by
  rw [homotheticTimeReparamInv_def]; split_ifs <;> simp

/-- For every `k₀` and `τ`, `homotheticTimeReparam k₀ τ` lies strictly inside the positivity domain
`0 < 1 + 2 * k₀ * s` of `homotheticTimeReparamInv k₀`. -/
theorem one_add_two_mul_homotheticTimeReparam_pos (k₀ τ : ℝ) :
    0 < 1 + 2 * k₀ * homotheticTimeReparam k₀ τ := by
  rw [homotheticTimeReparam_def]
  by_cases hk : k₀ = 0
  · subst hk; norm_num
  · simp only [hk, ite_false]
    have h2k : 2 * k₀ ≠ 0 := mul_ne_zero two_ne_zero hk
    rw [mul_div_cancel₀ _ h2k, add_sub_cancel]
    exact Real.exp_pos _

@[simp, grind =]
theorem homotheticTimeReparamInv_comp (k₀ τ : ℝ) :
    homotheticTimeReparamInv k₀ (homotheticTimeReparam k₀ τ) = τ := by
  rw [homotheticTimeReparamInv_def, homotheticTimeReparam_def]
  by_cases hk : k₀ = 0
  · subst hk; simp
  · simp only [hk, ite_false]
    have h2k : 2 * k₀ ≠ 0 := mul_ne_zero two_ne_zero hk
    rw [mul_div_cancel₀ _ h2k, add_sub_cancel, Real.log_exp, mul_div_cancel_left₀ _ h2k]

/-- Right-inverse identity `homotheticTimeReparam k₀ (homotheticTimeReparamInv k₀ s) = s` on the
positivity domain `0 < 1 + 2 k₀ s`. -/
theorem homotheticTimeReparam_comp_inv {k₀ s : ℝ} (hs : 0 < 1 + 2 * k₀ * s) :
    homotheticTimeReparam k₀ (homotheticTimeReparamInv k₀ s) = s := by
  rw [homotheticTimeReparam_def, homotheticTimeReparamInv_def]
  by_cases hk : k₀ = 0
  · subst hk; simp
  · simp only [hk, ite_false]
    have h2k : 2 * k₀ ≠ 0 := mul_ne_zero two_ne_zero hk
    rw [mul_div_cancel₀ _ h2k, Real.exp_log hs, add_sub_cancel_left, mul_div_cancel_left₀ _ h2k]

/-- Smoothness (`C^∞`) of `homotheticTimeReparamInv k₀` at every `s` with `0 < 1 + 2 k₀ s`. -/
theorem contDiffAt_homotheticTimeReparamInv {k₀ s : ℝ} (hs : 0 < 1 + 2 * k₀ * s) :
    ContDiffAt ℝ ∞ (homotheticTimeReparamInv k₀) s := by
  rw [show homotheticTimeReparamInv k₀ =
      fun u ↦ if k₀ = 0 then u else Real.log (1 + 2 * k₀ * u) / (2 * k₀) from
    funext (homotheticTimeReparamInv_def k₀)]
  by_cases hk : k₀ = 0
  · subst hk; simp only [ite_true]; exact contDiffAt_id
  · simp only [hk, ite_false]
    have hlin : ContDiffAt ℝ ∞ (fun u ↦ 1 + 2 * k₀ * u) s :=
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    exact ((Real.contDiffAt_log.2 hs.ne').comp s hlin).div_const (2 * k₀)

end HomotheticTimeReparam

/-! ### 2. Manifold Implicit-Time and Homothetic Flow Differential Helpers -/

section ImplicitAndFlowHelpers

private lemma isInvertible_clm_real_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  set c := L 1
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun r ↦ r * c
      invFun := fun r ↦ r * c⁻¹
      map_add' := fun a b ↦ add_mul a b c
      map_smul' := fun a b ↦ by simp [mul_assoc]
      left_inv := fun r ↦ by dsimp only; rw [mul_assoc, mul_inv_cancel₀ hL, mul_one]
      right_inv := fun r ↦ by dsimp only; rw [mul_assoc, inv_mul_cancel₀ hL, mul_one]
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.mul continuous_const }
  refine ⟨e, ContinuousLinearMap.ext fun r ↦ ?_⟩
  change r * c = L r
  simpa only [smul_eq_mul, mul_one] using (L.map_smul r (1 : ℝ)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- **Chart-level `C^k` implicit-time existence on a smooth boundaryless manifold**: if
`G : ℝ × M → ℝ` is `C^k` (`1 ≤ k`, `k : ℕ∞`) in local coordinates `(z, τ) ↦ G(τ, φ⁻¹(z))` on an
open neighborhood of `(φ x₀, 0)`, vanishes at `(0, x₀)`, and has nonzero partial `τ`-derivative at
`(0, x₀)`, then there exist an open neighborhood `V` of `x₀`, `δ > 0`, and `σ : M → ℝ` which is
`C^k` on `V`, vanishes at `x₀`, maps `V` into `Ioo (-δ) δ`, and uniquely solves `G (τ, z) = 0` for
`z ∈ V` and `τ ∈ Ioo (-δ) δ`. -/
private lemma exists_implicit_time_on_manifold {k : ℕ∞} (hk : 1 ≤ k) {x₀ : M}
    {O : Set (ℝ × M)} (hO : IsOpen O) (hx₀O : ((0 : ℝ), x₀) ∈ O)
    {G : ℝ × M → ℝ}
    (hG_cd : ∀ q : E × ℝ, q.1 ∈ (extChartAt I x₀).target →
      (q.2, (extChartAt I x₀).symm q.1) ∈ O →
      ContDiffAt ℝ k (fun p : E × ℝ ↦ G (p.2, (extChartAt I x₀).symm p.1)) q)
    (hG0 : G (0, x₀) = 0)
    {c₀ : ℝ} (hG_deriv : HasDerivAt (fun τ ↦ G (τ, x₀)) c₀ 0) (hc₀ : c₀ ≠ 0) :
    ∃ (V : Set M) (δ : ℝ) (σ : M → ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ 0 < δ ∧
      (∀ z ∈ V, ∀ τ ∈ Ioo (-δ) δ, (τ, z) ∈ O) ∧
      ContMDiffOn I 𝓘(ℝ) k σ V ∧
      σ x₀ = 0 ∧
      (∀ z ∈ V, σ z ∈ Ioo (-δ) δ) ∧
      (∀ z ∈ V, G (σ z, z) = 0) ∧
      (∀ z ∈ V, ∀ τ ∈ Ioo (-δ) δ, G (τ, z) = 0 ↔ σ z = τ) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let φ := extChartAt I x₀
  let z₀ : E := φ x₀
  have h1_le_k : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hk_top : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : k ≤ ⊤)
  have hk_ne : (k : ℕ∞ω) ≠ 0 := by
    intro h0; rw [h0] at h1_le_k; exact not_le_of_gt zero_lt_one h1_le_k
  have hz₀_tgt : z₀ ∈ φ.target := mem_extChartAt_target x₀
  have hφ_tgt_open : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hx₀_symm : φ.symm z₀ = x₀ := φ.left_inv (mem_extChartAt_source x₀)
  let f : E × ℝ → ℝ := fun p ↦ G (p.2, φ.symm p.1)
  let OE : Set (E × ℝ) := {p | p.1 ∈ φ.target ∧ (p.2, φ.symm p.1) ∈ O}
  have hOE_open : IsOpen OE := by
    have hsymm_cont : ContinuousOn (fun p : E × ℝ ↦ (p.2, φ.symm p.1))
        {p : E × ℝ | p.1 ∈ φ.target} :=
      continuousOn_snd.prodMk
        ((continuousOn_extChartAt_symm x₀).comp continuousOn_fst fun p hp ↦ hp)
    exact hsymm_cont.isOpen_inter_preimage (hφ_tgt_open.preimage continuous_fst) hO
  have hz₀_OE : (z₀, (0 : ℝ)) ∈ OE := ⟨hz₀_tgt, by simpa only [hx₀_symm] using hx₀O⟩
  have hf_z₀ : ContDiffAt ℝ k f (z₀, 0) := hG_cd (z₀, 0) hz₀_OE.1 hz₀_OE.2
  have hf0 : f (z₀, 0) = 0 := by dsimp only [f]; rw [hx₀_symm, hG0]
  have hf_part_z₀ : fderiv ℝ f (z₀, 0) (0, 1) = c₀ := by
    have hcomp : HasDerivAt (fun τ : ℝ ↦ f (z₀, τ)) (fderiv ℝ f (z₀, 0) (0, 1)) 0 :=
      (hf_z₀.differentiableAt hk_ne).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) z₀).prodMk (hasDerivAt_id (0 : ℝ)))
    have hfun : (fun τ : ℝ ↦ f (z₀, τ)) = fun τ ↦ G (τ, x₀) := by
      funext τ; dsimp only [f]; rw [hx₀_symm]
    rw [hfun] at hcomp
    exact hcomp.unique hG_deriv
  have hpart_cont : ContinuousAt (fun p : E × ℝ ↦ fderiv ℝ f p (0, 1)) (z₀, 0) := by
    have hf1_on : ContDiffOn ℝ 1 f OE := fun p hp ↦
      ((hG_cd p hp.1 hp.2).of_le h1_le_k).contDiffWithinAt
    have hdf_cont : ContinuousOn (fderiv ℝ f) OE :=
      (hf1_on.continuousOn_fderivWithin hOE_open.uniqueDiffOn le_rfl).congr fun p hp ↦ by
        rw [fderivWithin_of_isOpen hOE_open hp]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).continuous.comp_continuousOn
      hdf_cont).continuousAt (hOE_open.mem_nhds hz₀_OE)
  have hpart_ev : ∀ᶠ p in 𝓝 (z₀, (0 : ℝ)), p ∈ OE ∧ fderiv ℝ f p (0, 1) ≠ 0 :=
    Filter.inter_mem (hOE_open.mem_nhds hz₀_OE)
      (hpart_cont.eventually (isOpen_compl_singleton.mem_nhds
        (show fderiv ℝ f (z₀, 0) (0, 1) ≠ 0 by rw [hf_part_z₀]; exact hc₀)))
  have hinv_z₀ : (fderiv ℝ f (z₀, 0) ∘L .inr ℝ E ℝ).IsInvertible :=
    isInvertible_clm_real_of_apply_one_ne_zero (by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hf_part_z₀]
        using hc₀)
  let ψ : E → ℝ := hf_z₀.implicitFunction hk_ne hinv_z₀
  have hψ_z₀ : ψ z₀ = 0 := hf_z₀.implicitFunction_apply_self hk_ne hinv_z₀
  have hψ_cd_z₀ : ContDiffAt ℝ k ψ z₀ := hf_z₀.contDiffAt_implicitFunction hk_ne hinv_z₀
  have heq_iff_ev := hf_z₀.eventually_apply_eq_iff_implicitFunction hk_ne hinv_z₀
  have hcomb_ev : ∀ᶠ p in 𝓝 (z₀, (0 : ℝ)),
      (p ∈ OE ∧ fderiv ℝ f p (0, 1) ≠ 0) ∧ (f p = 0 ↔ ψ p.1 = p.2) := by
    filter_upwards [hpart_ev, heq_iff_ev] with p hp1 hp2
    rw [hf0] at hp2
    exact ⟨hp1, hp2⟩
  obtain ⟨U_z, U_τ, hUz_open, hz₀_Uz, hUτ_open, h0_Uτ, hbox⟩ :=
    mem_nhds_prod_iff'.mp hcomb_ev
  obtain ⟨δ, hδ_pos, hIoo_sub⟩ : ∃ δ > 0, Ioo (-δ) δ ⊆ U_τ := by
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hUτ_open 0 h0_Uτ
    refine ⟨δ, hδ_pos, fun τ hτ ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hτ
  have hψ_mem_ev : ∀ᶠ z in 𝓝 z₀, z ∈ U_z ∩ φ.target ∧ ψ z ∈ Ioo (-δ) δ :=
    Filter.inter_mem ((hUz_open.inter hφ_tgt_open).mem_nhds ⟨hz₀_Uz, hz₀_tgt⟩)
      (hψ_cd_z₀.continuousAt.eventually
        (isOpen_Ioo.mem_nhds (by rw [hψ_z₀]; exact ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩)))
  obtain ⟨W_z, hWz_sub, hWz_open, hz₀_Wz⟩ := mem_nhds_iff.mp hψ_mem_ev
  have hψ_cd_on : ∀ z ∈ W_z, ContDiffAt ℝ k ψ z := by
    intro z₁ hz₁
    obtain ⟨⟨hz₁_Uz, _⟩, hψz₁_Ioo⟩ := hWz_sub hz₁
    have hp₁ := hbox (mk_mem_prod hz₁_Uz (hIoo_sub hψz₁_Ioo))
    have hf_z₁ : ContDiffAt ℝ k f (z₁, ψ z₁) := hG_cd (z₁, ψ z₁) hp₁.1.1.1 hp₁.1.1.2
    have hinv_z₁ : (fderiv ℝ f (z₁, ψ z₁) ∘L .inr ℝ E ℝ).IsInvertible :=
      isInvertible_clm_real_of_apply_one_ne_zero (by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hp₁.1.2)
    let ψ₁ : E → ℝ := hf_z₁.implicitFunction hk_ne hinv_z₁
    have hψ₁_self : ψ₁ z₁ = ψ z₁ := hf_z₁.implicitFunction_apply_self hk_ne hinv_z₁
    have hψ₁_cd : ContDiffAt ℝ k ψ₁ z₁ := hf_z₁.contDiffAt_implicitFunction hk_ne hinv_z₁
    have hfz₁_zero : f (z₁, ψ z₁) = 0 := hp₁.2.mpr rfl
    have hψ₁_eq_ev : ψ =ᶠ[𝓝 z₁] ψ₁ := by
      have h1 := hf_z₁.eventually_apply_implicitFunction hk_ne hinv_z₁
      have h2 := hψ₁_cd.continuousAt.eventually
        (isOpen_Ioo.mem_nhds (hψ₁_self.symm ▸ hψz₁_Ioo))
      filter_upwards [hWz_open.mem_nhds hz₁, h1, h2] with z hz hf_eq hψ₁_mem
      have hp := hbox (mk_mem_prod (hWz_sub hz).1.1 (hIoo_sub hψ₁_mem))
      rw [hfz₁_zero] at hf_eq
      exact hp.2.mp hf_eq
    exact hψ₁_cd.congr_of_eventuallyEq hψ₁_eq_ev
  let V : Set M := φ.source ∩ φ ⁻¹' W_z
  have hV_open : IsOpen V :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) hWz_open
  have hx₀_V : x₀ ∈ V := ⟨mem_extChartAt_source x₀, hz₀_Wz⟩
  let σ : M → ℝ := ψ ∘ φ
  have hσ_cd : ContMDiffOn I 𝓘(ℝ) k σ V := by
    intro z hz
    have hφ_md : ContMDiffAt I 𝓘(ℝ, E) k φ z := by
      have hx_chart : z ∈ (chartAt H x₀).source := extChartAt_source I x₀ ▸ hz.1
      exact (contMDiffAt_extChartAt' (I := I) (n := ∞) hx_chart).of_le hk_top
    exact ((hψ_cd_on (φ z) hz.2).contMDiffAt.comp z hφ_md).contMDiffWithinAt
  refine ⟨V, δ, σ, hV_open, hx₀_V, hδ_pos, ?_, hσ_cd, hψ_z₀, ?_, ?_, ?_⟩
  · intro z hz τ hτ
    have hp := hbox (mk_mem_prod (hWz_sub hz.2).1.1 (hIoo_sub hτ))
    have hO_mem := hp.1.1.2
    dsimp only at hO_mem
    rwa [φ.left_inv hz.1] at hO_mem
  · intro z hz
    exact (hWz_sub hz.2).2
  · intro z hz
    have hψ_mem := (hWz_sub hz.2).2
    have hp := hbox (mk_mem_prod (hWz_sub hz.2).1.1 (hIoo_sub hψ_mem))
    have hf_zero : f (φ z, ψ (φ z)) = 0 := hp.2.mpr rfl
    dsimp only [f, σ, Function.comp_apply] at hf_zero ⊢
    rwa [φ.left_inv hz.1] at hf_zero
  · intro z hz τ hτ
    have hp := hbox (mk_mem_prod (hWz_sub hz.2).1.1 (hIoo_sub hτ))
    have hiff := hp.2
    dsimp only [f, σ, Function.comp_apply] at hiff ⊢
    rwa [φ.left_inv hz.1] at hiff

/-- Differential of `z' ↦ flowOf W (σ z') z'` at `z` in terms of `mfderiv I I (flowOf W (σ z)) z`:
sends `u` to `d(φ_{σ z})_z (u + dσ_z(u) • W z)`. -/
private lemma mfderiv_flowOf_time_self {W : Π x : M, TangentSpace I x} (hW : CMDiff 1 (T% W))
    {σ : M → ℝ} {z : M} (hσ : MDifferentiableAt I 𝓘(ℝ) σ z) (hz : (σ z, z) ∈ flowDomain W)
    (u : TangentSpace I z) :
    mfderiv I I (fun z' ↦ flowOf W (σ z') z') z u =
      mfderiv I I (flowOf W (σ z)) z (u + (mvfderiv I σ z u) • W z) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hΦ_md : MDifferentiableAt (𝓘(ℝ).prod I) I (fun q : ℝ × M ↦ flowOf W q.1 q.2) (σ z, z) :=
    (contMDiffAt_flowOf_comp le_rfl hW contMDiffAt_fst contMDiffAt_snd hz).mdifferentiableAt
      one_ne_zero
  have hpair_has : HasMFDerivAt I (𝓘(ℝ).prod I) (fun z' : M ↦ (σ z', z')) z
      ((mfderiv I 𝓘(ℝ) σ z).prod (ContinuousLinearMap.id ℝ (TangentSpace I z))) :=
    hσ.hasMFDerivAt.prodMk (hasMFDerivAt_id z)
  have hcomp := (HasMFDerivAt.comp (I := I) (I' := 𝓘(ℝ).prod I) (I'' := I)
    (g := fun q : ℝ × M ↦ flowOf W q.1 q.2) (f := fun z' : M ↦ (σ z', z'))
    z hΦ_md.hasMFDerivAt hpair_has).mfderiv
  have happ := DFunLike.congr_fun hcomp u
  change mfderiv I I (fun z' ↦ flowOf W (σ z') z') z u =
    mfderiv (𝓘(ℝ).prod I) I (fun q : ℝ × M ↦ flowOf W q.1 (id q.2)) (σ z, z)
      (mvfderiv I σ z u, u) at happ
  rw [happ, mfderiv_flowOf_comp_apply hW contMDiffAt_id hz (mvfderiv I σ z u, u)]
  dsimp only [id_eq]
  rw [mfderiv_id, ContinuousLinearMap.id_apply, ← mfderiv_flowOf_apply_self hW hz,
    ← map_smul, ← map_add, add_comm]

section CovectorScaling

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Operator-norm scaling of a pulled-back covector along a homothetic flow:
`‖ξ ∘ d(flowOf W t)_z‖ = exp(c t) * ‖ξ‖`. -/
private lemma opNorm_comp_mfderiv_flowOf {c t : ℝ} {W : Π x : M, TangentSpace I x} {z : M}
    (hW : IsHomotheticFieldWith I c W) (ht : (t, z) ∈ flowDomain W)
    (ξ : TangentSpace I (flowOf W t z) →L[ℝ] ℝ) :
    ‖ξ.comp (mfderiv I I (flowOf W t) z)‖ = Real.exp (c * t) * ‖ξ‖ := by
  let y := flowOf W t z
  let A : TangentSpace I z →L[ℝ] TangentSpace I y := mfderiv I I (flowOf W t) z
  have hnorm_A : ∀ v : TangentSpace I z, ‖A v‖ = Real.exp (c * t) * ‖v‖ :=
    fun v ↦ hW.norm_mfderiv_flowOf ht v
  have hinj_A : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 := hnorm_A v
    rw [hv, norm_zero] at h0
    exact norm_eq_zero.1 ((mul_eq_zero.1 h0.symm).resolve_left (Real.exp_pos _).ne')
  have hfin_eq : Module.finrank ℝ (TangentSpace I z) = Module.finrank ℝ (TangentSpace I y) := by
    rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]
  have hsurj_A : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).1 hinj_A
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg ξ))
      fun v ↦ ?_) ?_
  · calc
      ‖(ξ.comp A) v‖ = ‖ξ (A v)‖ := rfl
      _ ≤ ‖ξ‖ * ‖A v‖ := ξ.le_opNorm (A v)
      _ = (Real.exp (c * t) * ‖ξ‖) * ‖v‖ := by rw [hnorm_A v]; ring
  · have hbound_ξ : ‖ξ‖ ≤ Real.exp (-(c * t)) * ‖ξ.comp A‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun w ↦ ?_
      obtain ⟨v, rfl⟩ := hsurj_A w
      have hv_norm : ‖v‖ = Real.exp (-(c * t)) * ‖A v‖ := by
        rw [hnorm_A v, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      calc
        ‖ξ (A v)‖ = ‖(ξ.comp A) v‖ := rfl
        _ ≤ ‖ξ.comp A‖ * ‖v‖ := (ξ.comp A).le_opNorm v
        _ = (Real.exp (-(c * t)) * ‖ξ.comp A‖) * ‖A v‖ := by rw [hv_norm]; ring
    calc
      Real.exp (c * t) * ‖ξ‖ ≤ Real.exp (c * t) * (Real.exp (-(c * t)) * ‖ξ.comp A‖) :=
        mul_le_mul_of_nonneg_left hbound_ξ (Real.exp_pos _).le
      _ = ‖ξ.comp A‖ := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end CovectorScaling

end ImplicitAndFlowHelpers

/-! ### 3. Bidirectional Homothetic Randers Normal-Tube Correspondence -/

section RandersTubeCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma continuous_norm_homotheticField {c : ℝ} {W : Π x : M, TangentSpace I x}
    (hW : IsHomotheticFieldWith I c W) : Continuous (fun y : M ↦ ‖W y‖) := by
  have hsq : ContMDiff I 𝓘(ℝ) ∞ (fun y : M ↦ inner ℝ (W y) (W y)) :=
    fun y ↦ ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun z : M ↦ TangentSpace I z)
      (b := id) (hW.contMDiff y) (hW.contMDiff y)
  have hfun : (fun y : M ↦ ‖W y‖) = fun y ↦ Real.sqrt (inner ℝ (W y) (W y)) :=
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]
  exact Real.continuous_sqrt.comp hsq.continuous

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
private lemma exists_implicit_randers_time_nhd {k : ℕ∞} (hk : 2 ≤ k) {k₀ : ℝ}
    {W : Π x : M, TangentSpace I x} (hW : IsHomotheticFieldWith I (-2 * k₀) W)
    {U_h : Set M} {d_h : M → ℝ} {x₀ : M}
    (hUh : IsOpen U_h) (hx₀ : x₀ ∈ U_h) (hW_lt : ‖W x₀‖ < 1)
    (hd_h : ContMDiffOn I 𝓘(ℝ) k d_h U_h)
    (htrans_h : IsRiemannianTransnormalOn I U_h d_h (fun _ ↦ 1))
    (hzero_h : d_h x₀ = 0) :
    ∃ (V₀ : Set M) (δ : ℝ) (d_F : M → ℝ),
      IsOpen V₀ ∧ x₀ ∈ V₀ ∧ 0 < δ ∧
      (∀ y ∈ V₀, ∀ τ ∈ Ioo (-δ) δ, (-τ, y) ∈ flowDomain W ∧ flowOf W (-τ) y ∈ U_h) ∧
      ContMDiffOn I 𝓘(ℝ) k d_F V₀ ∧ d_F x₀ = 0 ∧ (∀ y ∈ V₀, d_F y ∈ Ioo (-δ) δ) ∧
      (∀ y ∈ V₀, d_h (flowOf W (-d_F y) y) = homotheticTimeReparam k₀ (d_F y)) ∧
      (∀ y ∈ V₀, ∀ τ ∈ Ioo (-δ) δ,
        d_h (flowOf W (-τ) y) - homotheticTimeReparam k₀ τ = 0 ↔ d_F y = τ) ∧
      0 < 1 + mvfderiv I d_h x₀ (W x₀) ∧
      ∀ y ∈ V₀,
        (mvfderiv I d_h (flowOf W (-d_F y) y)).comp (mfderiv I I (flowOf W (-d_F y)) y) =
          (Real.exp (2 * k₀ * d_F y) +
            mvfderiv I d_h (flowOf W (-d_F y) y) (W (flowOf W (-d_F y) y))) •
            mvfderiv I d_F y := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hk_top : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : k ≤ ⊤)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I k M := IsManifold.of_le (n := ∞) hk_top
  have hk1 : 1 ≤ k := le_trans one_le_two hk
  have hk1_top : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk1
  have hW1 : CMDiff 1 (T% W) := hW.contMDiff.of_le (by simp)
  have hWk : CMDiff k (T% W) := hW.contMDiff.of_le hk_top
  let O₁ : Set (ℝ × M) := {p | (-p.1, p.2) ∈ flowDomain W ∧ flowOf W (-p.1) p.2 ∈ U_h}
  have hO₁_open : IsOpen O₁ := by
    have hdom_neg : IsOpen {p : ℝ × M | (-p.1, p.2) ∈ flowDomain W} :=
      (isOpen_flowDomain hW1).preimage (continuous_fst.neg.prodMk continuous_snd)
    have hflow_cont : ContinuousOn (fun p : ℝ × M ↦ flowOf W (-p.1) p.2)
        {p : ℝ × M | (-p.1, p.2) ∈ flowDomain W} :=
      (contMDiffOn_flowOf le_rfl hW1).continuousOn.comp
        (continuous_fst.neg.prodMk continuous_snd).continuousOn fun p hp ↦ hp
    exact hflow_cont.isOpen_inter_preimage hdom_neg hUh
  have hx₀_O₁ : ((0 : ℝ), x₀) ∈ O₁ :=
    ⟨by simpa only [neg_zero] using mem_flowDomain_zero hW1 x₀,
      by simpa only [neg_zero, flowOf_zero] using hx₀⟩
  let G₁ : ℝ × M → ℝ := fun p ↦ d_h (flowOf W (-p.1) p.2) - homotheticTimeReparam k₀ p.1
  have hG₁_cd : ∀ q : E × ℝ, q.1 ∈ (extChartAt I x₀).target →
      (q.2, (extChartAt I x₀).symm q.1) ∈ O₁ →
      ContDiffAt ℝ k (fun p : E × ℝ ↦ G₁ (p.2, (extChartAt I x₀).symm p.1)) q := by
    intro q hq_tgt hq_O₁
    have hsymm_q : ContMDiffAt 𝓘(ℝ, E × ℝ) I k
        (fun p : E × ℝ ↦ (extChartAt I x₀).symm p.1) q :=
      (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hq_tgt)).of_le hk_top).comp q
        (contMDiff_iff_contDiff.2 contDiff_fst).contMDiffAt
    have hflow_q : ContMDiffAt 𝓘(ℝ, E × ℝ) I k
        (fun p : E × ℝ ↦ flowOf W (-p.2) ((extChartAt I x₀).symm p.1)) q :=
      contMDiffAt_flowOf_comp hk1 hWk
        (contMDiff_iff_contDiff.2 contDiff_snd.neg).contMDiffAt hsymm_q hq_O₁.1
    have hdh_q : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ) k
        (fun p : E × ℝ ↦ d_h (flowOf W (-p.2) ((extChartAt I x₀).symm p.1))) q :=
      (hd_h.contMDiffAt (hUh.mem_nhds hq_O₁.2)).comp q hflow_q
    exact contMDiffAt_iff_contDiffAt.mp hdh_q |>.sub
      (((contDiff_homotheticTimeReparam k₀).contDiffAt.of_le hk_top).comp q contDiffAt_snd)
  have hG₁_zero : G₁ (0, x₀) = 0 := by
    simp only [G₁, neg_zero, flowOf_zero, hzero_h, homotheticTimeReparam_zero, sub_self]
  have hdh_md : ∀ x ∈ U_h, MDifferentiableAt I 𝓘(ℝ) d_h x := fun x hx ↦
    ((hd_h.contMDiffAt (hUh.mem_nhds hx)).of_le hk1_top).mdifferentiableAt one_ne_zero
  have hξ_h_norm : ∀ x ∈ U_h, ‖mvfderiv I d_h x‖ = 1 := fun x hx ↦ by
    have hnorm := ((isRiemannianTransnormalOn_iff_norm_mgradient U_h d_h _).1 htrans_h x hx).2
    rwa [mgradient_def, LinearIsometryEquiv.norm_map] at hnorm
  have hα_x₀_pos : 0 < 1 + mvfderiv I d_h x₀ (W x₀) := by
    have hle := (mvfderiv I d_h x₀).le_opNorm (W x₀)
    rw [Real.norm_eq_abs, hξ_h_norm x₀ hx₀, one_mul] at hle
    linarith [(abs_le.mp hle).1]
  have hG₁_deriv : HasDerivAt (fun τ ↦ G₁ (τ, x₀)) (-(1 + mvfderiv I d_h x₀ (W x₀))) 0 := by
    have hflow0 : HasDerivAt (fun s ↦ d_h (flowOf W s x₀)) (mvfderiv I d_h x₀ (W x₀)) 0 :=
      (hasDerivAt_comp_flowOf hW1 (mem_flowDomain_zero hW1 x₀)
        (by simpa only [flowOf_zero] using hdh_md x₀ hx₀)).congr_deriv
        (congrArg (fun p : M ↦ mvfderiv I d_h p (W p)) (flowOf_zero W x₀))
    have hneg0 : HasDerivAt (fun τ : ℝ ↦ d_h (flowOf W (-τ) x₀))
        (-mvfderiv I d_h x₀ (W x₀)) 0 := by
      have hc := HasDerivAt.comp (0 : ℝ) (by simpa only [neg_zero] using hflow0)
        (hasDerivAt_neg (0 : ℝ))
      exact hc.congr_deriv (by ring)
    exact (hneg0.sub (hasDerivAt_homotheticTimeReparam k₀ 0)).congr_deriv
      (by simp only [mul_zero, Real.exp_zero]; ring)
  obtain ⟨V₀, δ, d_F, hV₀_open, hx₀_V₀, hδ_pos, hV₀_O₁, hd_F_cd, hd_F_x₀, hd_F_Ioo,
    hd_F_eq, hd_F_uniq⟩ :=
    exists_implicit_time_on_manifold hk1 hO₁_open hx₀_O₁ hG₁_cd hG₁_zero hG₁_deriv
      (neg_ne_zero.2 hα_x₀_pos.ne')
  have hd_F_rel : ∀ y ∈ V₀,
      d_h (flowOf W (-d_F y) y) = homotheticTimeReparam k₀ (d_F y) := fun y hy ↦
    sub_eq_zero.mp (hd_F_eq y hy)
  have hd_F_md : ∀ y ∈ V₀, MDifferentiableAt I 𝓘(ℝ) d_F y := fun y hy ↦
    ((hd_F_cd.contMDiffAt (hV₀_open.mem_nhds hy)).of_le hk1_top).mdifferentiableAt one_ne_zero
  refine ⟨V₀, δ, d_F, hV₀_open, hx₀_V₀, hδ_pos, hV₀_O₁, hd_F_cd, hd_F_x₀, hd_F_Ioo,
    hd_F_rel, hd_F_uniq, hα_x₀_pos, fun y hy ↦ ?_⟩
  have hyO₁ := hV₀_O₁ y hy (d_F y) (hd_F_Ioo y hy)
  set x := flowOf W (-d_F y) y
  have hψ_md : MDifferentiableAt I I (fun y' ↦ flowOf W (-d_F y') y') y :=
    (contMDiffAt_flowOf_comp le_rfl hW1
      (((hd_F_cd.contMDiffAt (hV₀_open.mem_nhds hy)).of_le hk1_top).neg) contMDiffAt_id
      hyO₁.1).mdifferentiableAt one_ne_zero
  have hlhs_eq : (fun y' ↦ d_h (flowOf W (-d_F y') y')) =ᶠ[𝓝 y]
      fun y' ↦ homotheticTimeReparam k₀ (d_F y') :=
    Filter.eventually_of_mem (hV₀_open.mem_nhds hy) hd_F_rel
  ext u
  have hlhs : mvfderiv I (fun y' ↦ d_h (flowOf W (-d_F y') y')) y u =
      mvfderiv I d_h x (mfderiv I I (flowOf W (-d_F y)) y
        (u + (mvfderiv I (fun y' ↦ -d_F y') y u) • W y)) :=
    (mvfderiv_comp_apply_of_eq (f := fun y' ↦ flowOf W (-d_F y') y') y (hdh_md x hyO₁.2) hψ_md
      rfl u).trans
      (congrArg (mvfderiv I d_h x)
        (mfderiv_flowOf_time_self (σ := fun y' ↦ -d_F y') hW1 (hd_F_md y hy).neg hyO₁.1 u))
  have hrhs : mvfderiv I (fun y' ↦ homotheticTimeReparam k₀ (d_F y')) y u =
      Real.exp (2 * k₀ * d_F y) * mvfderiv I d_F y u := by
    have hd_s := DFunLike.congr_fun
      (mvfderiv_scalar_comp (φ := homotheticTimeReparam k₀) (hd_F_md y hy)
        (hasDerivAt_homotheticTimeReparam k₀ (d_F y)).differentiableAt) u
    rw [(hasDerivAt_homotheticTimeReparam k₀ (d_F y)).deriv, smul_apply, smul_eq_mul] at hd_s
    exact hd_s
  have heq_u : mvfderiv I (fun y' ↦ d_h (flowOf W (-d_F y') y')) y u =
      mvfderiv I (fun y' ↦ homotheticTimeReparam k₀ (d_F y')) y u := by
    rw [hlhs_eq.mvfderiv_eq]
  rw [hlhs, hrhs, show (fun y' ↦ -d_F y') = -d_F from rfl, mvfderiv_neg, neg_apply, neg_smul,
    ← sub_eq_add_neg, map_sub, map_smul, mfderiv_flowOf_apply_self hW1 hyO₁.1, map_sub, map_smul,
    smul_eq_mul] at heq_u
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  linarith

private lemma randers_eikonal_and_orient_on_nhd {k : ℕ∞} (hk : 2 ≤ k) {k₀ : ℝ}
    {W : Π x : M, TangentSpace I x} (hW : IsHomotheticFieldWith I (-2 * k₀) W)
    {U_h V₀ : Set M} {d_h d_F : M → ℝ} {x₀ : M} {δ : ℝ}
    (hUh : IsOpen U_h) (hV₀_open : IsOpen V₀) (hx₀ : x₀ ∈ U_h) (hx₀_V₀ : x₀ ∈ V₀)
    (hW_lt : ‖W x₀‖ < 1) (hd_h : ContMDiffOn I 𝓘(ℝ) k d_h U_h)
    (htrans_h : IsRiemannianTransnormalOn I U_h d_h (fun _ ↦ 1))
    (hd_F_cd : ContMDiffOn I 𝓘(ℝ) k d_F V₀) (hd_F_x₀ : d_F x₀ = 0)
    (hd_F_Ioo : ∀ y ∈ V₀, d_F y ∈ Ioo (-δ) δ)
    (hV₀_O₁ : ∀ y ∈ V₀, ∀ τ ∈ Ioo (-δ) δ, (-τ, y) ∈ flowDomain W ∧ flowOf W (-τ) y ∈ U_h)
    (hα_x₀_pos : 0 < 1 + mvfderiv I d_h x₀ (W x₀))
    (hpull_cov : ∀ y ∈ V₀,
      (mvfderiv I d_h (flowOf W (-d_F y) y)).comp (mfderiv I I (flowOf W (-d_F y)) y) =
        (Real.exp (2 * k₀ * d_F y) +
          mvfderiv I d_h (flowOf W (-d_F y) y) (W (flowOf W (-d_F y) y))) •
          mvfderiv I d_F y) :
    ∃ V₁ : Set M,
      IsOpen V₁ ∧ x₀ ∈ V₁ ∧ V₁ ⊆ V₀ ∧ V₁ ⊆ U_h ∧ (∀ y ∈ V₁, ‖W y‖ < 1) ∧
      ContinuousOn (fun y ↦ flowOf W (-d_F y) y) V₁ ∧
      0 < inner ℝ (mgradient I d_h x₀) (mgradient I d_F x₀) ∧
      ∀ y ∈ V₁, fiberDualNorm (manifoldRandersNavMetric I W y) (mvfderiv I d_F y) = 1 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hk_top : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : k ≤ ⊤)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I k M := IsManifold.of_le (n := ∞) hk_top
  have hk1_top : (1 : ℕ∞ω) ≤ k := by exact_mod_cast (le_trans one_le_two hk)
  have hW1 : CMDiff 1 (T% W) := hW.contMDiff.of_le (by simp)
  have hdh_md : ∀ x ∈ U_h, MDifferentiableAt I 𝓘(ℝ) d_h x := fun x hx ↦
    ((hd_h.contMDiffAt (hUh.mem_nhds hx)).of_le hk1_top).mdifferentiableAt one_ne_zero
  have hξ_h_norm : ∀ x ∈ U_h, ‖mvfderiv I d_h x‖ = 1 := fun x hx ↦ by
    have hnorm := ((isRiemannianTransnormalOn_iff_norm_mgradient U_h d_h _).1 htrans_h x hx).2
    rwa [mgradient_def, LinearIsometryEquiv.norm_map] at hnorm
  let α_fun : M → ℝ := fun y ↦
    Real.exp (2 * k₀ * d_F y) + mvfderiv I d_h (flowOf W (-d_F y) y) (W (flowOf W (-d_F y) y))
  have hα_x₀ : α_fun x₀ = 1 + mvfderiv I d_h x₀ (W x₀) := by
    dsimp only [α_fun]
    have hp : flowOf W (-d_F x₀) x₀ = x₀ := by rw [hd_F_x₀, neg_zero, flowOf_zero]
    rw [congrArg (fun p : M ↦ mvfderiv I d_h p (W p)) hp, hd_F_x₀, mul_zero, Real.exp_zero]
  have hflow_V₀_cont : ContinuousOn (fun y ↦ flowOf W (-d_F y) y) V₀ :=
    fun y hy ↦ (contMDiffAt_flowOf_comp le_rfl hW1
      (((hd_F_cd.contMDiffAt (hV₀_open.mem_nhds hy)).of_le hk1_top).neg) contMDiffAt_id
      (hV₀_O₁ y hy (d_F y) (hd_F_Ioo y hy)).1).continuousAt.continuousWithinAt
  have hα_cont : ContinuousOn α_fun V₀ := by
    let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hdh_W_cont : ContinuousOn (fun x ↦ mvfderiv I d_h x (W x)) U_h := fun x hx ↦ by
      have h2 : (2 : ℕ∞ω) ≤ (k : ℕ∞ω) := by
        simpa using (show ((2 : ℕ∞) : ℕ∞ω) ≤ (k : ℕ∞ω) by exact_mod_cast hk)
      have hdh2 : ContMDiffAt I 𝓘(ℝ) ((1 : ℕ∞ω) + 1) d_h x := by
        simpa only [one_add_one_eq_two] using (hd_h.contMDiffAt (hUh.mem_nhds hx)).of_le h2
      have hin : ContMDiffAt I 𝓘(ℝ) 1 (fun z ↦ inner ℝ (mgradient I d_h z) (W z)) x :=
        ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun z : M ↦ TangentSpace I z) (b := id)
          (contMDiffAt_mgradient (I := I) (n := 1) hdh2) (hW1 x)
      rw [show (fun z ↦ mvfderiv I d_h z (W z)) = fun z ↦ inner ℝ (mgradient I d_h z) (W z) from
        funext fun z ↦ (inner_mgradient (f := d_h) (W z)).symm]
      exact hin.continuousAt.continuousWithinAt
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_continuousOn
      hd_F_cd.continuousOn).add (hdh_W_cont.comp hflow_V₀_cont
        fun y hy ↦ (hV₀_O₁ y hy (d_F y) (hd_F_Ioo y hy)).2)
  let V₁ : Set M := (V₀ ∩ U_h) ∩ {y | ‖W y‖ < 1} ∩ (V₀ ∩ α_fun ⁻¹' Ioi 0)
  have hV₁_open : IsOpen V₁ :=
    ((hV₀_open.inter hUh).inter (isOpen_lt (continuous_norm_homotheticField hW) continuous_const))
      |>.inter (hα_cont.isOpen_inter_preimage hV₀_open isOpen_Ioi)
  have hx₀_V₁ : x₀ ∈ V₁ :=
    ⟨⟨⟨hx₀_V₀, hx₀⟩, hW_lt⟩, ⟨hx₀_V₀, by rw [mem_preimage, mem_Ioi, hα_x₀]; exact hα_x₀_pos⟩⟩
  have horient : 0 < inner ℝ (mgradient I d_h x₀) (mgradient I d_F x₀) := by
    have hp0 : (mvfderiv I d_h (flowOf W (-d_F x₀) x₀)).comp
        (mfderiv I I (flowOf W (-d_F x₀)) x₀) = α_fun x₀ • mvfderiv I d_F x₀ :=
      hpull_cov x₀ hx₀_V₀
    have ht0 : -d_F x₀ = 0 := by rw [hd_F_x₀, neg_zero]
    have hflow0_md : MDifferentiableAt I I (flowOf W 0) x₀ :=
      (contMDiffAt_flowOf_comp le_rfl hW1 contMDiffAt_const contMDiffAt_id
        (mem_flowDomain_zero hW1 x₀)).mdifferentiableAt one_ne_zero
    have hcomp0 : (mvfderiv I d_h (flowOf W 0 x₀)).comp (mfderiv I I (flowOf W 0) x₀) =
        mvfderiv I d_h x₀ := by
      rw [← mvfderiv_comp_of_eq (hdh_md x₀ hx₀) hflow0_md (flowOf_zero W x₀),
        show d_h ∘ flowOf W 0 = d_h from funext fun z ↦ by simp]
    have hmv0 : mvfderiv I d_h x₀ = α_fun x₀ • mvfderiv I d_F x₀ :=
      hcomp0.symm.trans ((congrArg (fun t : ℝ ↦
        (mvfderiv I d_h (flowOf W t x₀)).comp (mfderiv I I (flowOf W t) x₀)) ht0).symm.trans hp0)
    have hg0 : mgradient I d_h x₀ = α_fun x₀ • mgradient I d_F x₀ :=
      (eq_mgradient_iff.2 fun v ↦ by
        rw [hmv0, smul_apply, smul_eq_mul, real_inner_smul_left, inner_mgradient]).symm
    have hpos_gF : 0 < ‖mgradient I d_F x₀‖ := by
      refine norm_pos_iff.2 ((mgradient_eq_zero_iff (I := I)).not.2 fun h0 ↦ ?_)
      rw [h0, smul_zero] at hmv0
      have h1 := hξ_h_norm x₀ hx₀; rw [hmv0, norm_zero] at h1; exact zero_ne_one h1
    rw [hg0, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_pos (hα_x₀ ▸ hα_x₀_pos) (sq_pos_of_pos hpos_gF)
  refine ⟨V₁, hV₁_open, hx₀_V₁, fun _ hy ↦ hy.1.1.1, fun _ hy ↦ hy.1.1.2, fun _ hy ↦ hy.1.2,
    hflow_V₀_cont.mono fun _ hy ↦ hy.1.1.1, horient, fun y hy ↦ ?_⟩
  have hy_V₀ : y ∈ V₀ := hy.1.1.1
  have hyW_lt : ‖W y‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg (W y))).mpr hy.1.2
  have hα_pos : 0 < α_fun y := hy.2.2
  have hyO₁ := hV₀_O₁ y hy_V₀ (d_F y) (hd_F_Ioo y hy_V₀)
  set x := flowOf W (-d_F y) y
  have hpull : (mvfderiv I d_h x).comp (mfderiv I I (flowOf W (-d_F y)) y) =
      α_fun y • mvfderiv I d_F y := hpull_cov y hy_V₀
  have hnorm_eq : Real.exp (2 * k₀ * d_F y) = α_fun y * ‖mvfderiv I d_F y‖ := by
    have hnorm_pull : ‖(mvfderiv I d_h x).comp (mfderiv I I (flowOf W (-d_F y)) y)‖ =
        Real.exp (2 * k₀ * d_F y) := by
      rw [opNorm_comp_mfderiv_flowOf hW hyO₁.1 (mvfderiv I d_h x), hξ_h_norm x hyO₁.2, mul_one,
        show -2 * k₀ * -d_F y = 2 * k₀ * d_F y by ring]
    rw [← hnorm_pull, hpull, norm_smul, Real.norm_of_nonneg hα_pos.le]
  have heval_W : mvfderiv I d_h x (W x) = α_fun y * mvfderiv I d_F y (W y) := by
    simpa only [ContinuousLinearMap.comp_apply, mfderiv_flowOf_apply_self hW1 hyO₁.1,
      smul_apply, smul_eq_mul] using DFunLike.congr_fun hpull (W y)
  have hsum : α_fun y * 1 = α_fun y * (‖mvfderiv I d_F y‖ + mvfderiv I d_F y (W y)) := by
    calc
      α_fun y * 1 = Real.exp (2 * k₀ * d_F y) + mvfderiv I d_h x (W x) := mul_one _
      _ = α_fun y * (‖mvfderiv I d_F y‖ + mvfderiv I d_F y (W y)) := by
        rw [hnorm_eq, heval_W]; ring
  rw [fiberDualNorm_manifoldRandersNavMetric hyW_lt]
  exact (mul_left_cancel₀ hα_pos.ne' hsum).symm

/-- **From Riemannian eikonal tube to Zermelo Randers eikonal tube**: around any `x₀ ∈ S ∩ U_h`
with sub-unit homothetic wind `‖W x₀‖ < 1` (`IsHomotheticFieldWith I (-2 * k₀) W`), a local `C^k`
(`2 ≤ k`) Riemannian eikonal function `d_h` (`‖∇ d_h‖ = 1`) induces matched open neighborhoods
`U_h', U_F ⊆ U_h` of `x₀` and a `C^k` Randers eikonal function `d_F` (`F*(d d_F) = 1`) whose
level sets satisfy `{y ∈ U_F | d_F y = τ} = flowOf W τ '' {x ∈ U_h' | d_h x = s(τ)}`. -/
theorem exists_randers_eikonal_of_riemannian_eikonal {k : ℕ∞} (hk : 2 ≤ k) {k₀ : ℝ}
    {W : Π x : M, TangentSpace I x} (hW : IsHomotheticFieldWith I (-2 * k₀) W)
    {S U_h : Set M} {d_h : M → ℝ} {x₀ : M}
    (hUh : IsOpen U_h) (hx₀ : x₀ ∈ U_h) (hW_lt : ‖W x₀‖ < 1)
    (hd_h : ContMDiffOn I 𝓘(ℝ) k d_h U_h)
    (htrans_h : IsRiemannianTransnormalOn I U_h d_h (fun _ ↦ 1))
    (hzero_h : d_h x₀ = 0)
    (hlevel_h : S ∩ U_h = {x ∈ U_h | d_h x = 0}) :
    ∃ (U_h' U_F : Set M) (d_F : M → ℝ),
      IsOpen U_h' ∧ IsOpen U_F ∧ U_h' ⊆ U_h ∧ U_F ⊆ U_h ∧ x₀ ∈ U_h' ∧ x₀ ∈ U_F ∧
      ContMDiffOn I 𝓘(ℝ) k d_F U_F ∧
      d_F x₀ = 0 ∧
      S ∩ U_F = {y ∈ U_F | d_F y = 0} ∧
      (∀ y ∈ U_F, ‖W y‖ < 1) ∧
      0 < inner ℝ (mgradient I d_h x₀) (mgradient I d_F x₀) ∧
      IsFinslerTransnormalOn I
        (fun y ↦ fiberDualNorm (manifoldRandersNavMetric I W y)) U_F d_F (fun _ ↦ 1) ∧
      (∀ τ, ∀ x ∈ U_h', d_h x = homotheticTimeReparam k₀ τ → (τ, x) ∈ flowDomain W) ∧
      (∀ s, (∃ x ∈ U_h', d_h x = s) → ∃ τ, homotheticTimeReparam k₀ τ = s) ∧
      (∀ τ, {y ∈ U_F | d_F y = τ} =
        flowOf W τ '' {x ∈ U_h' | d_h x = homotheticTimeReparam k₀ τ}) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hW1 : CMDiff 1 (T% W) := hW.contMDiff.of_le (by simp)
  obtain ⟨V₀, δ, d_F, hV₀_open, hx₀_V₀, hδ_pos, hV₀_O₁, hd_F_cd, hd_F_x₀, hd_F_Ioo,
    hd_F_rel, hd_F_uniq, hα_x₀_pos, hpull_cov⟩ :=
    exists_implicit_randers_time_nhd hk hW hUh hx₀ hW_lt hd_h htrans_h hzero_h
  obtain ⟨V₁, hV₁_open, hx₀_V₁, hV₁_V₀, hV₁_Uh, hV₁_W, hflow_V₁_cont, horient, heik_V₁⟩ :=
    randers_eikonal_and_orient_on_nhd hk hW hUh hV₀_open hx₀ hx₀_V₀ hW_lt hd_h htrans_h
      hd_F_cd hd_F_x₀ hd_F_Ioo hV₀_O₁ hα_x₀_pos hpull_cov
  let τ_of_h : M → ℝ := fun x ↦ homotheticTimeReparamInv k₀ (d_h x)
  let W_pos : Set M := U_h ∩ (fun x ↦ 1 + 2 * k₀ * d_h x) ⁻¹' Ioi 0
  have hW_pos_open : IsOpen W_pos :=
    ((continuous_const.add (continuous_const.mul continuous_id)).comp_continuousOn
      hd_h.continuousOn).isOpen_inter_preimage hUh isOpen_Ioi
  have hτ_cont : ContinuousOn τ_of_h W_pos := fun x hx ↦
    (contDiffAt_homotheticTimeReparamInv hx.2).continuousAt.comp_continuousWithinAt
      (hd_h.continuousOn.mono inter_subset_left x hx)
  let W_dom : Set M :=
    (W_pos ∩ τ_of_h ⁻¹' Ioo (-δ) δ) ∩ (W_pos ∩ (fun x ↦ (τ_of_h x, x)) ⁻¹' flowDomain W)
  have hW_dom_open : IsOpen W_dom :=
    (hτ_cont.isOpen_inter_preimage hW_pos_open isOpen_Ioo).inter
      ((hτ_cont.prodMk continuousOn_id).isOpen_inter_preimage hW_pos_open (isOpen_flowDomain hW1))
  have hflow_h_cont : ContinuousOn (fun x ↦ flowOf W (τ_of_h x) x) W_dom :=
    (contMDiffOn_flowOf le_rfl hW1).continuousOn.comp
      ((hτ_cont.mono (inter_subset_left.trans inter_subset_left)).prodMk continuousOn_id)
      fun _ hx ↦ hx.2.2
  let U_h' : Set M := W_dom ∩ (fun x ↦ flowOf W (τ_of_h x) x) ⁻¹' V₁
  have hUh'_open : IsOpen U_h' := hflow_h_cont.isOpen_inter_preimage hW_dom_open hV₁_open
  have hUh'_sub : U_h' ⊆ U_h := fun _ hx ↦ hx.1.1.1.1
  have hx₀_Uh' : x₀ ∈ U_h' := by
    have hx₀_Wpos : x₀ ∈ W_pos := ⟨hx₀, by simp [hzero_h]⟩
    have hτ0 : τ_of_h x₀ = 0 := by simp [τ_of_h, hzero_h]
    refine ⟨⟨⟨hx₀_Wpos, by rw [mem_preimage, hτ0]; exact ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩⟩,
      ⟨hx₀_Wpos, by rw [mem_preimage, hτ0]; exact mem_flowDomain_zero hW1 x₀⟩⟩, ?_⟩
    rw [mem_preimage, hτ0, flowOf_zero]
    exact hx₀_V₁
  let U_F : Set M := V₁ ∩ (fun y ↦ flowOf W (-d_F y) y) ⁻¹' U_h'
  have hUF_open : IsOpen U_F := hflow_V₁_cont.isOpen_inter_preimage hV₁_open hUh'_open
  have hUF_sub : U_F ⊆ U_h := fun _ hy ↦ hV₁_Uh hy.1
  have hx₀_UF : x₀ ∈ U_F :=
    ⟨hx₀_V₁, by rw [mem_preimage, hd_F_x₀, neg_zero, flowOf_zero]; exact hx₀_Uh'⟩
  refine ⟨U_h', U_F, d_F, hUh'_open, hUF_open, hUh'_sub, hUF_sub, hx₀_Uh', hx₀_UF,
    hd_F_cd.mono fun _ hy ↦ hV₁_V₀ hy.1, hd_F_x₀, ?_, fun _ hy ↦ hV₁_W _ hy.1, horient,
    (isFinslerTransnormalOn_iff _ U_F d_F _).mpr fun y hy ↦ ⟨zero_lt_one, heik_V₁ y hy.1⟩,
    ?_, ?_, ?_⟩
  · ext y
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hyS, hyUF⟩ ↦ ⟨hyUF, ?_⟩, fun ⟨hyUF, hdy0⟩ ↦ ⟨?_, hyUF⟩⟩
    · have hy_h0 : d_h y = 0 := by
        have hm : y ∈ S ∩ U_h := ⟨hyS, hUF_sub hyUF⟩
        rw [hlevel_h] at hm; exact hm.2
      exact (hd_F_uniq y (hV₁_V₀ hyUF.1) 0 ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩).mp (by simp [hy_h0])
    · have hrel0 := hd_F_rel y (hV₁_V₀ hyUF.1)
      rw [hdy0, neg_zero, flowOf_zero, homotheticTimeReparam_zero] at hrel0
      have hm : y ∈ {x ∈ U_h | d_h x = 0} := ⟨hUF_sub hyUF, hrel0⟩
      rw [← hlevel_h] at hm; exact hm.1
  · intro τ x hx hdx
    have hτ_eq : τ_of_h x = τ := by dsimp only [τ_of_h]; rw [hdx, homotheticTimeReparamInv_comp]
    have hdom := hx.1.2.2
    rwa [mem_preimage, hτ_eq] at hdom
  · rintro s ⟨x, hx, rfl⟩
    exact ⟨τ_of_h x, homotheticTimeReparam_comp_inv hx.1.1.1.2⟩
  · intro τ
    ext y
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hyUF, rfl⟩
      set x := flowOf W (-d_F y) y
      have hdom_neg : (-d_F y, y) ∈ flowDomain W :=
        (hV₀_O₁ y (hV₁_V₀ hyUF.1) (d_F y) (hd_F_Ioo y (hV₁_V₀ hyUF.1))).1
      have hback : flowOf W (d_F y) x = y := by
        simpa only [neg_neg] using flowOf_neg_flowOf hW1 hdom_neg
      exact ⟨x, ⟨hyUF.2, hd_F_rel y (hV₁_V₀ hyUF.1)⟩, hback⟩
    · rintro ⟨x, ⟨hxUh', hdx⟩, rfl⟩
      have hτ_eq : τ_of_h x = τ := by dsimp only [τ_of_h]; rw [hdx, homotheticTimeReparamInv_comp]
      have hτ_Ioo : τ ∈ Ioo (-δ) δ := by
        have hm := hxUh'.1.1.2; rwa [mem_preimage, hτ_eq] at hm
      have hdom_x : (τ, x) ∈ flowDomain W := by
        have hm := hxUh'.1.2.2; rwa [mem_preimage, hτ_eq] at hm
      have hy_V₁ : flowOf W τ x ∈ V₁ := by have hm := hxUh'.2; rwa [mem_preimage, hτ_eq] at hm
      have hback : flowOf W (-τ) (flowOf W τ x) = x := flowOf_neg_flowOf hW1 hdom_x
      have hdFy : d_F (flowOf W τ x) = τ :=
        (hd_F_uniq (flowOf W τ x) (hV₁_V₀ hy_V₁) τ hτ_Ioo).mp (by rw [hback, hdx, sub_self])
      exact ⟨⟨hy_V₁, by rw [mem_preimage, hdFy, hback]; exact hxUh'⟩, hdFy⟩

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
private lemma exists_implicit_riemannian_time_nhd {k : ℕ∞} (hk : 2 ≤ k)
    {W : Π x : M, TangentSpace I x} (hW : CMDiff ∞ (T% W))
    {U_F : Set M} {d_F : M → ℝ} {x₀ : M}
    (hUF : IsOpen U_F) (hx₀ : x₀ ∈ U_F) (hW_lt : ‖W x₀‖ < 1)
    (hd_F : ContMDiffOn I 𝓘(ℝ) k d_F U_F)
    (htrans_F : IsFinslerTransnormalOn I
      (fun y ↦ fiberDualNorm (manifoldRandersNavMetric I W y)) U_F d_F (fun _ ↦ 1))
    (hzero_F : d_F x₀ = 0)
    (hW_cont : Continuous (fun y : M ↦ ‖W y‖)) :
    ∃ (V₀ : Set M) (δ : ℝ) (τ_F : M → ℝ),
      IsOpen V₀ ∧ x₀ ∈ V₀ ∧ 0 < δ ∧
      (∀ x ∈ V₀, ∀ τ ∈ Ioo (-δ) δ, (τ, x) ∈ flowDomain W ∧ flowOf W τ x ∈ U_F ∩ {y | ‖W y‖ < 1}) ∧
      ContMDiffOn I 𝓘(ℝ) k τ_F V₀ ∧ τ_F x₀ = 0 ∧ (∀ x ∈ V₀, τ_F x ∈ Ioo (-δ) δ) ∧
      (∀ x ∈ V₀, d_F (flowOf W (τ_F x) x) = τ_F x) ∧
      (∀ x ∈ V₀, ∀ τ ∈ Ioo (-δ) δ, d_F (flowOf W τ x) - τ = 0 ↔ τ_F x = τ) ∧
      (∀ y ∈ U_F ∩ {y | ‖W y‖ < 1}, 0 < ‖mvfderiv I d_F y‖) ∧
      ∀ x ∈ V₀, (mvfderiv I d_F (flowOf W (τ_F x) x)).comp (mfderiv I I (flowOf W (τ_F x)) x) =
        ‖mvfderiv I d_F (flowOf W (τ_F x) x)‖ • mvfderiv I τ_F x := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hk_top : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : k ≤ ⊤)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I k M := IsManifold.of_le (n := ∞) hk_top
  have hk1 : 1 ≤ k := le_trans one_le_two hk
  have hk1_top : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk1
  have hW1 : CMDiff 1 (T% W) := hW.of_le (by simp)
  have hWk : CMDiff k (T% W) := hW.of_le hk_top
  let U_F0 : Set M := U_F ∩ {y | ‖W y‖ < 1}
  have hUF0_open : IsOpen U_F0 := hUF.inter (isOpen_lt hW_cont continuous_const)
  have hx₀_UF0 : x₀ ∈ U_F0 := ⟨hx₀, hW_lt⟩
  let O₂ : Set (ℝ × M) := {p | (p.1, p.2) ∈ flowDomain W ∧ flowOf W p.1 p.2 ∈ U_F0}
  have hO₂_open : IsOpen O₂ :=
    (contMDiffOn_flowOf le_rfl hW1).continuousOn.isOpen_inter_preimage
      (isOpen_flowDomain hW1) hUF0_open
  have hx₀_O₂ : ((0 : ℝ), x₀) ∈ O₂ :=
    ⟨mem_flowDomain_zero hW1 x₀, by simpa only [flowOf_zero] using hx₀_UF0⟩
  let G₂ : ℝ × M → ℝ := fun p ↦ d_F (flowOf W p.1 p.2) - p.1
  have hG₂_cd : ∀ q : E × ℝ, q.1 ∈ (extChartAt I x₀).target →
      (q.2, (extChartAt I x₀).symm q.1) ∈ O₂ →
      ContDiffAt ℝ k (fun p : E × ℝ ↦ G₂ (p.2, (extChartAt I x₀).symm p.1)) q := by
    intro q hq_tgt hq_O₂
    have hsymm_q : ContMDiffAt 𝓘(ℝ, E × ℝ) I k
        (fun p : E × ℝ ↦ (extChartAt I x₀).symm p.1) q :=
      (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hq_tgt)).of_le hk_top).comp q
        (contMDiff_iff_contDiff.2 contDiff_fst).contMDiffAt
    have hflow_q : ContMDiffAt 𝓘(ℝ, E × ℝ) I k
        (fun p : E × ℝ ↦ flowOf W p.2 ((extChartAt I x₀).symm p.1)) q :=
      contMDiffAt_flowOf_comp hk1 hWk
        (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffAt hsymm_q hq_O₂.1
    have hdF_q : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ) k
        (fun p : E × ℝ ↦ d_F (flowOf W p.2 ((extChartAt I x₀).symm p.1))) q :=
      (hd_F.contMDiffAt (hUF.mem_nhds hq_O₂.2.1)).comp q hflow_q
    exact contMDiffAt_iff_contDiffAt.mp hdF_q |>.sub contDiffAt_snd
  have hG₂_zero : G₂ (0, x₀) = 0 := by simp only [G₂, flowOf_zero, hzero_F, sub_self]
  have hdF_md : ∀ y ∈ U_F, MDifferentiableAt I 𝓘(ℝ) d_F y := fun y hy ↦
    ((hd_F.contMDiffAt (hUF.mem_nhds hy)).of_le hk1_top).mdifferentiableAt one_ne_zero
  have heik_UF0 : ∀ y ∈ U_F0,
      ‖mvfderiv I d_F y‖ + mvfderiv I d_F y (W y) = 1 ∧ 0 < ‖mvfderiv I d_F y‖ := by
    intro y hy
    have hW_sq : ‖W y‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg (W y))).mpr hy.2
    have hd := ((isFinslerTransnormalOn_iff _ U_F d_F _).mp htrans_F y hy.1).2
    change fiberDualNorm (manifoldRandersNavMetric I W y) (mvfderiv I d_F y) = 1 at hd
    have hne : mvfderiv I d_F y ≠ 0 :=
      (fiberDualNorm_mvfderiv_pos_iff (isFiberMinkowskiNorm_manifoldRandersNavMetric hW_sq) d_F).mp
        (hd ▸ zero_lt_one)
    rw [fiberDualNorm_manifoldRandersNavMetric hW_sq] at hd
    exact ⟨hd, norm_pos_iff.2 hne⟩
  have hG₂_deriv : HasDerivAt (fun τ ↦ G₂ (τ, x₀)) (-‖mvfderiv I d_F x₀‖) 0 := by
    have hflow0 : HasDerivAt (fun s ↦ d_F (flowOf W s x₀)) (mvfderiv I d_F x₀ (W x₀)) 0 :=
      (hasDerivAt_comp_flowOf hW1 (mem_flowDomain_zero hW1 x₀)
        (by simpa only [flowOf_zero] using hdF_md x₀ hx₀)).congr_deriv
        (congrArg (fun p : M ↦ mvfderiv I d_F p (W p)) (flowOf_zero W x₀))
    exact (hflow0.sub (hasDerivAt_id 0)).congr_deriv (by linarith [(heik_UF0 x₀ hx₀_UF0).1])
  obtain ⟨V₀, δ, τ_F, hV₀_open, hx₀_V₀, hδ_pos, hV₀_O₂, hτ_F_cd, hτ_F_x₀, hτ_F_Ioo,
    hτ_F_eq, hτ_F_uniq⟩ :=
    exists_implicit_time_on_manifold hk1 hO₂_open hx₀_O₂ hG₂_cd hG₂_zero hG₂_deriv
      (neg_ne_zero.2 (heik_UF0 x₀ hx₀_UF0).2.ne')
  have hτ_F_rel : ∀ x ∈ V₀, d_F (flowOf W (τ_F x) x) = τ_F x := fun x hx ↦
    sub_eq_zero.mp (hτ_F_eq x hx)
  have hτ_F_md : ∀ x ∈ V₀, MDifferentiableAt I 𝓘(ℝ) τ_F x := fun x hx ↦
    ((hτ_F_cd.contMDiffAt (hV₀_open.mem_nhds hx)).of_le hk1_top).mdifferentiableAt one_ne_zero
  refine ⟨V₀, δ, τ_F, hV₀_open, hx₀_V₀, hδ_pos, hV₀_O₂, hτ_F_cd, hτ_F_x₀, hτ_F_Ioo,
    hτ_F_rel, hτ_F_uniq, fun y hy ↦ (heik_UF0 y hy).2, fun x hx ↦ ?_⟩
  have hxO₂ := hV₀_O₂ x hx (τ_F x) (hτ_F_Ioo x hx)
  set y := flowOf W (τ_F x) x
  have hψ_md : MDifferentiableAt I I (fun x' ↦ flowOf W (τ_F x') x') x :=
    (contMDiffAt_flowOf_comp le_rfl hW1
      ((hτ_F_cd.contMDiffAt (hV₀_open.mem_nhds hx)).of_le hk1_top) contMDiffAt_id
      hxO₂.1).mdifferentiableAt one_ne_zero
  have hlhs_eq : (fun x' ↦ d_F (flowOf W (τ_F x') x')) =ᶠ[𝓝 x] τ_F :=
    Filter.eventually_of_mem (hV₀_open.mem_nhds hx) hτ_F_rel
  ext u
  have hlhs : mvfderiv I (fun x' ↦ d_F (flowOf W (τ_F x') x')) x u =
      mvfderiv I d_F y (mfderiv I I (flowOf W (τ_F x)) x (u + (mvfderiv I τ_F x u) • W x)) :=
    (mvfderiv_comp_apply_of_eq (f := fun x' ↦ flowOf W (τ_F x') x') x (hdF_md y hxO₂.2.1) hψ_md
      rfl u).trans
      (congrArg (mvfderiv I d_F y) (mfderiv_flowOf_time_self hW1 (hτ_F_md x hx) hxO₂.1 u))
  have heq_u : mvfderiv I (fun x' ↦ d_F (flowOf W (τ_F x') x')) x u = mvfderiv I τ_F x u := by
    rw [hlhs_eq.mvfderiv_eq]
  rw [hlhs, map_add, map_smul, mfderiv_flowOf_apply_self hW1 hxO₂.1, map_add, map_smul,
    smul_eq_mul] at heq_u
  have hmul := congrArg ((mvfderiv I τ_F x u) * ·) (heik_UF0 y hxO₂.2).1
  rw [mul_add, mul_one] at hmul
  dsimp only [y] at hmul heq_u
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  linarith

/-- **From Zermelo Randers eikonal tube to Riemannian eikonal tube**: around any `x₀ ∈ S ∩ U_F`
with sub-unit homothetic wind `‖W x₀‖ < 1` (`IsHomotheticFieldWith I (-2 * k₀) W`), a local `C^k`
(`2 ≤ k`) Randers eikonal function `d_F` (`F*(d d_F) = 1`) induces matched open neighborhoods
`U_h, U_F' ⊆ U_F` of `x₀` and a `C^k` Riemannian eikonal function `d_h` (`‖∇ d_h‖ = 1`) whose
level sets satisfy `{y ∈ U_F' | d_F y = τ} = flowOf W τ '' {x ∈ U_h | d_h x = s(τ)}`. -/
theorem exists_riemannian_eikonal_of_randers_eikonal {k : ℕ∞} (hk : 2 ≤ k) {k₀ : ℝ}
    {W : Π x : M, TangentSpace I x} (hW : IsHomotheticFieldWith I (-2 * k₀) W)
    {S U_F : Set M} {d_F : M → ℝ} {x₀ : M}
    (hUF : IsOpen U_F) (hx₀ : x₀ ∈ U_F) (hW_lt : ‖W x₀‖ < 1)
    (hd_F : ContMDiffOn I 𝓘(ℝ) k d_F U_F)
    (htrans_F : IsFinslerTransnormalOn I
      (fun y ↦ fiberDualNorm (manifoldRandersNavMetric I W y)) U_F d_F (fun _ ↦ 1))
    (hzero_F : d_F x₀ = 0)
    (hlevel_F : S ∩ U_F = {y ∈ U_F | d_F y = 0}) :
    ∃ (U_h U_F' : Set M) (d_h : M → ℝ),
      IsOpen U_h ∧ IsOpen U_F' ∧ U_h ⊆ U_F ∧ U_F' ⊆ U_F ∧ x₀ ∈ U_h ∧ x₀ ∈ U_F' ∧
      ContMDiffOn I 𝓘(ℝ) k d_h U_h ∧
      d_h x₀ = 0 ∧
      S ∩ U_h = {x ∈ U_h | d_h x = 0} ∧
      (∀ y ∈ U_F', ‖W y‖ < 1) ∧
      0 < inner ℝ (mgradient I d_h x₀) (mgradient I d_F x₀) ∧
      IsRiemannianTransnormalOn I U_h d_h (fun _ ↦ 1) ∧
      (∀ τ, ∀ x ∈ U_h, d_h x = homotheticTimeReparam k₀ τ → (τ, x) ∈ flowDomain W) ∧
      (∀ s, (∃ x ∈ U_h, d_h x = s) → ∃ τ, homotheticTimeReparam k₀ τ = s) ∧
      (∀ τ, {y ∈ U_F' | d_F y = τ} =
        flowOf W τ '' {x ∈ U_h | d_h x = homotheticTimeReparam k₀ τ}) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hk_top : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : k ≤ ⊤)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I k M := IsManifold.of_le (n := ∞) hk_top
  have hk1_top : (1 : ℕ∞ω) ≤ k := by exact_mod_cast (le_trans one_le_two hk)
  have hW1 : CMDiff 1 (T% W) := hW.contMDiff.of_le (by simp)
  let U_F0 : Set M := U_F ∩ {y | ‖W y‖ < 1}
  have hUF0_open : IsOpen U_F0 :=
    hUF.inter (isOpen_lt (continuous_norm_homotheticField hW) continuous_const)
  have hx₀_UF0 : x₀ ∈ U_F0 := ⟨hx₀, hW_lt⟩
  obtain ⟨V₀, δ, τ_F, hV₀_open, hx₀_V₀, hδ_pos, hV₀_O₂, hτ_F_cd, hτ_F_x₀, hτ_F_Ioo,
    hτ_F_rel, hτ_F_uniq, hpos_UF0, hpull_cov⟩ :=
    exists_implicit_riemannian_time_nhd hk hW.contMDiff hUF hx₀ hW_lt hd_F htrans_F hzero_F
      (continuous_norm_homotheticField hW)
  have hτ_F_md : ∀ x ∈ V₀, MDifferentiableAt I 𝓘(ℝ) τ_F x := fun x hx ↦
    ((hτ_F_cd.contMDiffAt (hV₀_open.mem_nhds hx)).of_le hk1_top).mdifferentiableAt one_ne_zero
  let d_h : M → ℝ := fun x ↦ homotheticTimeReparam k₀ (τ_F x)
  have hd_h_cd : ContMDiffOn I 𝓘(ℝ) k d_h V₀ :=
    ((contDiff_homotheticTimeReparam k₀).of_le hk_top).contMDiff.comp_contMDiffOn hτ_F_cd
  have hd_h_x₀ : d_h x₀ = 0 := by simp [d_h, hτ_F_x₀]
  have hdh_mv : ∀ x ∈ V₀,
      mvfderiv I d_h x = Real.exp (2 * k₀ * τ_F x) • mvfderiv I τ_F x := fun x hx ↦ by
    have hd_s := mvfderiv_scalar_comp (φ := homotheticTimeReparam k₀) (hτ_F_md x hx)
      (hasDerivAt_homotheticTimeReparam k₀ (τ_F x)).differentiableAt
    rwa [(hasDerivAt_homotheticTimeReparam k₀ (τ_F x)).deriv] at hd_s
  have heik_V₀ : ∀ x ∈ V₀, ‖mgradient I d_h x‖ = 1 := fun x hx ↦ by
    have hxO₂ := hV₀_O₂ x hx (τ_F x) (hτ_F_Ioo x hx)
    set y := flowOf W (τ_F x) x
    have hξy_pos : 0 < ‖mvfderiv I d_F y‖ := hpos_UF0 y hxO₂.2
    have hnorm_pull := opNorm_comp_mfderiv_flowOf hW hxO₂.1 (mvfderiv I d_F y)
    rw [hpull_cov x hx, norm_smul, Real.norm_of_nonneg hξy_pos.le,
      mul_comm ‖mvfderiv I d_F y‖] at hnorm_pull
    have hnorm_τ : ‖mvfderiv I τ_F x‖ = Real.exp (-2 * k₀ * τ_F x) :=
      mul_right_cancel₀ hξy_pos.ne' hnorm_pull
    rw [mgradient_def, LinearIsometryEquiv.norm_map, hdh_mv x hx, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, hnorm_τ, ← Real.exp_add,
      show 2 * k₀ * τ_F x + -2 * k₀ * τ_F x = 0 by ring, Real.exp_zero]
  have horient : 0 < inner ℝ (mgradient I d_h x₀) (mgradient I d_F x₀) := by
    have hp0 := hpull_cov x₀ hx₀_V₀
    have hm_dh0 : mvfderiv I d_h x₀ = mvfderiv I τ_F x₀ := by
      rw [hdh_mv x₀ hx₀_V₀, hτ_F_x₀, mul_zero, Real.exp_zero, one_smul]
    have hdF_md0 : MDifferentiableAt I 𝓘(ℝ) d_F x₀ :=
      ((hd_F.contMDiffAt (hUF.mem_nhds hx₀)).of_le hk1_top).mdifferentiableAt one_ne_zero
    have hflow0_md : MDifferentiableAt I I (flowOf W 0) x₀ :=
      (contMDiffAt_flowOf_comp le_rfl hW1 contMDiffAt_const contMDiffAt_id
        (mem_flowDomain_zero hW1 x₀)).mdifferentiableAt one_ne_zero
    have hcomp0 : (mvfderiv I d_F (flowOf W 0 x₀)).comp (mfderiv I I (flowOf W 0) x₀) =
        mvfderiv I d_F x₀ := by
      rw [← mvfderiv_comp_of_eq hdF_md0 hflow0_md (flowOf_zero W x₀),
        show d_F ∘ flowOf W 0 = d_F from funext fun z ↦ by simp]
    have hnorm0 : ‖mvfderiv I d_F (flowOf W (τ_F x₀) x₀)‖ = ‖mvfderiv I d_F x₀‖ :=
      congrArg (fun p : M ↦ ‖mvfderiv I d_F p‖) (by rw [hτ_F_x₀, flowOf_zero])
    have hmv0 : mvfderiv I d_F x₀ = ‖mvfderiv I d_F x₀‖ • mvfderiv I d_h x₀ := by
      have hp0' := (congrArg (fun t : ℝ ↦
        (mvfderiv I d_F (flowOf W t x₀)).comp (mfderiv I I (flowOf W t) x₀)) hτ_F_x₀).symm.trans hp0
      rw [hnorm0, ← hm_dh0] at hp0'
      exact hcomp0.symm.trans hp0'
    have hg0 : mgradient I d_F x₀ = ‖mvfderiv I d_F x₀‖ • mgradient I d_h x₀ :=
      (eq_mgradient_iff.2 fun v ↦ by
        rw [real_inner_smul_left, inner_mgradient, ← smul_eq_mul, ← smul_apply]
        exact (DFunLike.congr_fun hmv0 v).symm).symm
    rw [hg0, real_inner_smul_right, real_inner_self_eq_norm_sq, heik_V₀ x₀ hx₀_V₀, one_pow,
      mul_one]
    exact hpos_UF0 x₀ hx₀_UF0
  let V₁ : Set M := V₀ ∩ U_F0
  have hV₁_open : IsOpen V₁ := hV₀_open.inter hUF0_open
  have hx₀_V₁ : x₀ ∈ V₁ := ⟨hx₀_V₀, hx₀_UF0⟩
  have hdF_cont : ContinuousOn d_F U_F0 := hd_F.continuousOn.mono inter_subset_left
  let W_dom : Set M :=
    (U_F0 ∩ d_F ⁻¹' Ioo (-δ) δ) ∩ (U_F0 ∩ (fun y ↦ (-d_F y, y)) ⁻¹' flowDomain W)
  have hW_dom_open : IsOpen W_dom :=
    (hdF_cont.isOpen_inter_preimage hUF0_open isOpen_Ioo).inter
      ((hdF_cont.neg.prodMk continuousOn_id).isOpen_inter_preimage hUF0_open
        (isOpen_flowDomain hW1))
  have hflow_F_cont : ContinuousOn (fun y ↦ flowOf W (-d_F y) y) W_dom :=
    (contMDiffOn_flowOf le_rfl hW1).continuousOn.comp
      ((hdF_cont.mono (inter_subset_left.trans inter_subset_left)).neg.prodMk continuousOn_id)
      fun _ hy ↦ hy.2.2
  let U_F' : Set M := W_dom ∩ (fun y ↦ flowOf W (-d_F y) y) ⁻¹' V₁
  have hUF'_open : IsOpen U_F' := hflow_F_cont.isOpen_inter_preimage hW_dom_open hV₁_open
  have hUF'_sub : U_F' ⊆ U_F := fun _ hy ↦ hy.1.1.1.1
  have hx₀_UF' : x₀ ∈ U_F' :=
    ⟨⟨⟨hx₀_UF0, by rw [mem_preimage, hzero_F]; exact ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩⟩,
      ⟨hx₀_UF0, by rw [mem_preimage, hzero_F, neg_zero]; exact mem_flowDomain_zero hW1 x₀⟩⟩,
      by rw [mem_preimage, hzero_F, neg_zero, flowOf_zero]; exact hx₀_V₁⟩
  have hflow_V₁_cont : ContinuousOn (fun x ↦ flowOf W (τ_F x) x) V₁ :=
    fun x hx ↦ (contMDiffAt_flowOf_comp le_rfl hW1
      ((hτ_F_cd.contMDiffAt (hV₀_open.mem_nhds hx.1)).of_le hk1_top) contMDiffAt_id
      (hV₀_O₂ x hx.1 (τ_F x) (hτ_F_Ioo x hx.1)).1).continuousAt.continuousWithinAt
  let U_h : Set M := V₁ ∩ (fun x ↦ flowOf W (τ_F x) x) ⁻¹' U_F'
  have hUh_open : IsOpen U_h := hflow_V₁_cont.isOpen_inter_preimage hV₁_open hUF'_open
  have hUh_sub : U_h ⊆ U_F := fun _ hx ↦ hx.1.2.1
  have hx₀_Uh : x₀ ∈ U_h := ⟨hx₀_V₁, by rw [mem_preimage, hτ_F_x₀, flowOf_zero]; exact hx₀_UF'⟩
  refine ⟨U_h, U_F', d_h, hUh_open, hUF'_open, hUh_sub, hUF'_sub, hx₀_Uh, hx₀_UF',
    hd_h_cd.mono fun _ hx ↦ hx.1.1, hd_h_x₀, ?_, fun _ hy ↦ hy.1.1.1.2, horient,
    (isRiemannianTransnormalOn_iff_norm_mgradient U_h d_h _).mpr
      fun x hx ↦ ⟨zero_lt_one, heik_V₀ x hx.1.1⟩, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hxS, hxUh⟩ ↦ ⟨hxUh, ?_⟩, fun ⟨hxUh, hdx0⟩ ↦ ⟨?_, hxUh⟩⟩
    · have hdFx0 : d_F x = 0 := by
        have hm : x ∈ S ∩ U_F := ⟨hxS, hUh_sub hxUh⟩; rw [hlevel_F] at hm; exact hm.2
      have hτ0 := (hτ_F_uniq x hxUh.1.1 0 ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩).mp (by simp [hdFx0])
      simp [d_h, hτ0]
    · have hτ0 : τ_F x = 0 :=
        (strictMono_homotheticTimeReparam k₀).injective
          (hdx0.trans (homotheticTimeReparam_zero k₀).symm)
      have hrel0 := hτ_F_rel x hxUh.1.1
      rw [hτ0, flowOf_zero] at hrel0
      have hm : x ∈ {y ∈ U_F | d_F y = 0} := ⟨hUh_sub hxUh, hrel0⟩
      rw [← hlevel_F] at hm; exact hm.1
  · intro τ x hx hdx
    rw [← (strictMono_homotheticTimeReparam k₀).injective hdx]
    exact (hV₀_O₂ x hx.1.1 (τ_F x) (hτ_F_Ioo x hx.1.1)).1
  · rintro s ⟨x, _, rfl⟩; exact ⟨τ_F x, rfl⟩
  · intro τ
    ext y
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hyUF', rfl⟩
      set x := flowOf W (-d_F y) y
      have hback : flowOf W (d_F y) x = y := by
        simpa only [neg_neg] using flowOf_neg_flowOf hW1 hyUF'.1.2.2
      have hτx : τ_F x = d_F y :=
        (hτ_F_uniq x hyUF'.2.1 (d_F y) hyUF'.1.1.2).mp (by rw [hback, sub_self])
      have hx_Uh : x ∈ U_h := ⟨hyUF'.2, by rw [mem_preimage, hτx, hback]; exact hyUF'⟩
      exact ⟨x, ⟨hx_Uh, by simp only [d_h, hτx]⟩, hback⟩
    · rintro ⟨x, ⟨hxUh, hdx⟩, rfl⟩
      have hτ_eq : τ_F x = τ := (strictMono_homotheticTimeReparam k₀).injective hdx
      have hy_UF' : flowOf W τ x ∈ U_F' := by have hm := hxUh.2; rwa [mem_preimage, hτ_eq] at hm
      have hdFy : d_F (flowOf W τ x) = τ := by have hr := hτ_F_rel x hxUh.1.1; rwa [hτ_eq] at hr
      exact ⟨hy_UF', hdFy⟩

end RandersTubeCorrespondence

/-! ### 4. Domain-Authentic Witnesses -/

section Witnesses

local notation3 "E2" => EuclideanSpace ℝ (Fin 2)
local notation3 "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-- **Positive witness (Randers tube construction on `ℝ²`)**: for the hyperplane `{x₀ = 0}` in
`EuclideanSpace ℝ (Fin 2)` under homothetic radial wind `W(x) = (-1 / 2) x` (`k₀ = 1 / 4`),
`exists_randers_eikonal_of_riemannian_eikonal` produces matched open neighborhoods `U_h', U_F` of
`0` and a smooth Randers eikonal function `d_F` whose slices are images under `flowOf W τ` of the
hyperplanes `{d_h = homotheticTimeReparam (1 / 4) τ}`. -/
theorem randers_eikonal_hyperplane_euclideanTwo_witness :
    let W : Π x : E2, TangentSpace I2 x := fun x ↦
      (tangentSpaceCastModel I2 x).symm ((-2 * (1 / 4 : ℝ)) • x)
    let d_h : E2 → ℝ := fun x ↦ inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) x
    let S : Set E2 := {x | d_h x = 0}
    ∃ (U_h' U_F : Set E2) (d_F : E2 → ℝ),
      IsOpen U_h' ∧ IsOpen U_F ∧ (0 : E2) ∈ U_h' ∧ (0 : E2) ∈ U_F ∧
      ContMDiffOn I2 𝓘(ℝ) ∞ d_F U_F ∧ d_F 0 = 0 ∧
      S ∩ U_F = {y ∈ U_F | d_F y = 0} ∧
      IsFinslerTransnormalOn I2
        (fun y ↦ fiberDualNorm (manifoldRandersNavMetric I2 W y)) U_F d_F (fun _ ↦ 1) ∧
      ∀ τ, {y ∈ U_F | d_F y = τ} =
        flowOf W τ '' {x ∈ U_h' | d_h x = homotheticTimeReparam (1 / 4) τ} := by
  intro W d_h S
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hhom : IsHomotheticFieldWith I2 (-2 * (1 / 4 : ℝ)) W := by
    have h1 := isHomotheticFieldWith_euclideanRadial.const_smul (-2 * (1 / 4 : ℝ))
    rw [mul_one] at h1
    rwa [show (-2 * (1 / 4 : ℝ)) • (fun x : E2 ↦ (tangentSpaceCastModel I2 x).symm x) = W from
      funext fun x ↦ by dsimp only [W, Pi.smul_apply]; rw [map_smul]] at h1
  have hW0_lt : ‖W 0‖ < 1 := by
    rw [norm_tangentSpace_vectorSpace]
    simp [W]
  have hdh_sm : ContMDiffOn I2 𝓘(ℝ) ∞ d_h univ :=
    (innerSL ℝ e₀).contDiff.contMDiff.contMDiffOn
  have hdh_apply : ∀ (x : E2) (v : TangentSpace I2 x),
      mvfderiv I2 d_h x v = inner ℝ e₀ (NormedSpace.fromTangentSpace x v) := fun x v ↦ by
    have hd : d_h = ⇑(innerSL ℝ e₀) := rfl
    rw [mvfderiv_eq_fderiv, hd, (innerSL ℝ e₀).hasFDerivAt.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]
  have hgrad_dh : ∀ x : E2, mgradient I2 d_h x = (NormedSpace.fromTangentSpace x).symm e₀ :=
    fun x ↦ (eq_mgradient_iff.2 fun v ↦ by
      rw [hdh_apply x v, inner_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply]).symm
  have htrans_h : IsRiemannianTransnormalOn I2 univ d_h (fun _ ↦ 1) :=
    (isRiemannianTransnormalOn_iff_norm_mgradient univ d_h _).2 fun x _ ↦ ⟨zero_lt_one, by
      rw [hgrad_dh x, norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
        he₀_norm]⟩
  obtain ⟨U_h', U_F, d_F, hUh'_o, hUF_o, _, _, h0_Uh', h0_UF, hdF_sm, hdF0, hlev, _, _,
    htrans_F, _, _, hslices⟩ :=
    exists_randers_eikonal_of_riemannian_eikonal (S := S) (le_top : (2 : ℕ∞) ≤ ⊤) hhom isOpen_univ
      (mem_univ (0 : E2)) hW0_lt hdh_sm htrans_h (by simp [d_h])
      (by ext x; simp only [S, mem_inter_iff, mem_univ, and_true, true_and, mem_ofPred_eq])
  exact ⟨U_h', U_F, d_F, hUh'_o, hUF_o, h0_Uh', h0_UF, hdF_sm, hdF0, hlev, htrans_F, hslices⟩

/-- **Sharpness witness (`0 < 1 + 2 k₀ s` range bound)**: for `k₀ = 1 / 2`, `homotheticTimeReparam`
never attains `-1` (`1 + 2 (1 / 2) (-1) = 0`), showing that the positivity condition
`0 < 1 + 2 k₀ d_h(x)` in `homotheticTimeReparam_comp_inv` and the localized tube `U_h'` is sharp. -/
theorem not_exists_homotheticTimeReparam_eq_neg_one :
    ¬ ∃ τ : ℝ, homotheticTimeReparam (1 / 2) τ = -1 := by
  rintro ⟨τ, hτ⟩
  have hpos := one_add_two_mul_homotheticTimeReparam_pos (1 / 2) τ
  rw [hτ] at hpos
  norm_num at hpos

end Witnesses

end FinslerGeometry

end
