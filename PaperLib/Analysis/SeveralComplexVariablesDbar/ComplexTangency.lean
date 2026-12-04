/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BumpingInduction
public import PaperLib.Analysis.SeveralComplexVariablesDbar.TangentialFlatness
public import PaperLib.Analysis.SeveralComplexVariablesDbar.SegreVariety

/-!
# Complex-Tangency Progress Theorems (`ℂ²` and `ℂ³` Rank-1)

This module proves that whenever a real-analytic pseudoconvex graph hypersurface
`M = {graphDefFn φ = 0}` in `ℂ²` (`m = 0`) or `ℂ³` (`m = 1`) contains no nonconstant
holomorphic curve near `0` (`NoHoloCurveOn ρ₀ φ`), the vanishing ideal of its Levi-degeneracy
locus has a nonvanishing complex-tangency invariant off `{0}`:

1. `exists_pos_quadFormF_dim0` (`ℂ²`): if `{leviScalar φ = 0}` is non-isolated at `0`, then
   `0 < (quadFormF φ F q e10 e10).re` arbitrarily close to `0` on `{leviScalar φ = 0} \ {0}`.
2. `exists_pos_psiRank1_dim1` (`ℂ³`, Rank-1): if `{leviDet φ = 0} ∩ {leviTrace φ > 0}`
   accumulates at `0`, then `0 < psiRank1 φ F q` arbitrarily close to `0` on
   `{leviDet φ = 0} \ {0}`.

The Rank-0 companion theorem `exists_pos_detQuadFormF_dim1` lives in `RankZeroTangency.lean`.
-/

@[expose] public section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate

namespace Complex

/-! ### Section 1: Multiplier Transfer, Graph-Lift Calculus, and Reduced Levi Helpers -/

section TangencyHelpers

/-- Any real-analytic function at `0` vanishing near `0` on `{G = 0} ∩ W` is an analytic
combination of generators `F` of `vanishingIdealOn G W`. -/
theorem exists_fcomb_of_mem_vanishingIdealOn_gen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℕ} {G : E → ℝ} {W : Set E}
    {F : Fin s → E → ℝ} (hF : ∀ ℓ, AnalyticAt ℝ (F ℓ) 0)
    (hgen : Ideal.span (Set.range fun ℓ ↦ TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ)) =
      vanishingIdealOn G W)
    {h : E → ℝ} (hh : AnalyticAt ℝ h 0)
    (hvan : ∀ᶠ x in 𝓝 (0 : E), G x = 0 → x ∈ W → h x = 0) :
    ∃ (a : Fin s → E → ℝ), (∀ ℓ, AnalyticAt ℝ (a ℓ) 0) ∧
      h =ᶠ[𝓝 (0 : E)] fun x ↦ ∑ ℓ : Fin s, a ℓ x * F ℓ x := by
  have hmem : TauCeti.analyticGerms.ofAnalyticAt h hh ∈
      Ideal.span (Set.range fun ℓ ↦ TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ)) := by
    rw [hgen]; exact (mem_vanishingIdealOn_iff hh).mpr hvan
  rw [Ideal.span, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨c, hc⟩ := hmem
  choose a ha ha_eq using fun ℓ : Fin s ↦ TauCeti.analyticGerms.exists_ofAnalyticAt (c ℓ)
  refine ⟨a, ha, ?_⟩
  have hgerm : TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ ∑ ℓ : Fin s, a ℓ x * F ℓ x)
      (Finset.analyticAt_fun_sum _ fun ℓ _ ↦ (ha ℓ).mul (hF ℓ)) =
      TauCeti.analyticGerms.ofAnalyticAt h hh := by
    rw [← hc, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    apply Subtype.ext
    simp only [TauCeti.analyticGerms.coe_ofAnalyticAt]
    have hsum_germ :
        ((∑ ℓ : Fin s, c ℓ • TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ) :
          TauCeti.analyticGerms ℝ (0 : E)) : Germ (𝓝 (0 : E)) ℝ) =
        ∑ ℓ : Fin s, ((c ℓ • TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ) :
          TauCeti.analyticGerms ℝ (0 : E)) : Germ (𝓝 (0 : E)) ℝ) :=
      map_sum (TauCeti.analyticGerms ℝ (0 : E)).subtype _ _
    rw [hsum_germ]
    have hterm : ∀ ℓ : Fin s,
        ((c ℓ • TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ) :
          TauCeti.analyticGerms ℝ (0 : E)) : Germ (𝓝 (0 : E)) ℝ) =
        ((fun x ↦ a ℓ x * F ℓ x) : Germ (𝓝 (0 : E)) ℝ) := fun ℓ ↦ by
      rw [smul_eq_mul, ← ha_eq ℓ, ← TauCeti.analyticGerms.ofAnalyticAt_mul,
        TauCeti.analyticGerms.coe_ofAnalyticAt]
      rfl
    simp_rw [hterm]
    clear hterm hsum_germ hc
    induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
    | empty => simp; rfl
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, ← ih, ← Germ.coe_add]
      exact Germ.coe_eq.2 (.of_forall fun x ↦ by simp [Finset.sum_insert hi])
  exact (TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.mp hgerm).symm

/-- **Multiplier Transfer**: if `F` generates `vanishingIdealOn G univ`, `μ` vanishes on
`{G = 0} \ W` near `0`, and `F_W` lies in `vanishingIdealOn G W`, then near `0` on
`{G = 0} ∩ W ∩ {μ ≠ 0}`, any vector killed by every `fderiv ℝ (F ℓ)` is killed by every
`fderiv ℝ (F_W j)`. -/
theorem fderiv_eq_zero_of_multiplier_vanishingIdeal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s t : ℕ} {G μ : E → ℝ} {W : Set E}
    (hμ : AnalyticAt ℝ μ 0)
    (hμ_van : ∀ᶠ x in 𝓝 (0 : E), G x = 0 → x ∉ W → μ x = 0)
    {F : Fin s → E → ℝ} (hF : ∀ ℓ, AnalyticAt ℝ (F ℓ) 0)
    (hgen : Ideal.span (Set.range fun ℓ ↦ TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ)) =
      vanishingIdealOn G univ)
    {F_W : Fin t → E → ℝ} (hFW : ∀ j, AnalyticAt ℝ (F_W j) 0)
    (hFW_van : ∀ j, ∀ᶠ x in 𝓝 (0 : E), G x = 0 → x ∈ W → F_W j x = 0) :
    ∀ᶠ x in 𝓝 (0 : E), G x = 0 → x ∈ W → μ x ≠ 0 →
      ∀ v : E, (∀ ℓ : Fin s, fderiv ℝ (F ℓ) x v = 0) →
        ∀ j : Fin t, fderiv ℝ (F_W j) x v = 0 := by
  have hF_van : ∀ ℓ : Fin s, ∀ᶠ x in 𝓝 (0 : E), G x = 0 → F ℓ x = 0 := fun ℓ ↦ by
    have hmem :
        TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ) ∈ vanishingIdealOn G univ := by
      rw [← hgen]; exact Ideal.subset_span ⟨ℓ, rfl⟩
    filter_upwards [(mem_vanishingIdealOn_iff (hF ℓ)).mp hmem] with x hx hG
    exact hx hG (mem_univ x)
  have hsingle : ∀ j : Fin t, ∀ᶠ x in 𝓝 (0 : E), G x = 0 → x ∈ W → μ x ≠ 0 →
      ∀ v : E, (∀ ℓ : Fin s, fderiv ℝ (F ℓ) x v = 0) →
        fderiv ℝ (F_W j) x v = 0 := fun j ↦ by
    have hprod_van :
        ∀ᶠ x in 𝓝 (0 : E), G x = 0 → x ∈ (univ : Set E) → (μ * F_W j) x = 0 := by
      filter_upwards [hμ_van, hFW_van j] with x hμx hFWx hG _
      by_cases hxW : x ∈ W
      · simp [Pi.mul_apply, hFWx hG hxW]
      · simp [Pi.mul_apply, hμx hG hxW]
    obtain ⟨a, ha, heq⟩ := exists_fcomb_of_mem_vanishingIdealOn_gen hF hgen
      (hμ.mul (hFW j)) hprod_van
    have hall_a : ∀ᶠ x in 𝓝 (0 : E), ∀ ℓ : Fin s, AnalyticAt ℝ (a ℓ) x :=
      Filter.eventually_all.mpr fun ℓ ↦ (ha ℓ).eventually_analyticAt
    have hall_F : ∀ᶠ x in 𝓝 (0 : E), ∀ ℓ : Fin s, AnalyticAt ℝ (F ℓ) x :=
      Filter.eventually_all.mpr fun ℓ ↦ (hF ℓ).eventually_analyticAt
    have hall_Fvan : ∀ᶠ x in 𝓝 (0 : E), ∀ ℓ : Fin s, G x = 0 → F ℓ x = 0 :=
      Filter.eventually_all.mpr hF_van
    filter_upwards [heq.eventually_nhds, hμ.eventually_analyticAt, (hFW j).eventually_analyticAt,
      hFW_van j, hall_a, hall_F, hall_Fvan]
      with x hEq_x hμx hFWx hFWv hax hFx hFv hG hxW hμne v hv
    have hd_lhs : HasFDerivAt (fun y ↦ μ y * F_W j y)
        (μ x • fderiv ℝ (F_W j) x + F_W j x • fderiv ℝ μ x) x :=
      hμx.differentiableAt.hasFDerivAt.mul hFWx.differentiableAt.hasFDerivAt
    have hd_rhs : HasFDerivAt (fun y ↦ ∑ ℓ : Fin s, a ℓ y * F ℓ y)
        (∑ ℓ : Fin s,
          (a ℓ x • fderiv ℝ (F ℓ) x + F ℓ x • fderiv ℝ (a ℓ) x)) x :=
      HasFDerivAt.fun_sum fun ℓ _ ↦
        (hax ℓ).differentiableAt.hasFDerivAt.mul (hFx ℓ).differentiableAt.hasFDerivAt
    have hEq_ev : (fun y ↦ μ y * F_W j y) =ᶠ[𝓝 x]
        fun y ↦ ∑ ℓ : Fin s, a ℓ y * F ℓ y := hEq_x
    have hfd_eq := hEq_ev.fderiv_eq (𝕜 := ℝ)
    rw [hd_lhs.fderiv, hd_rhs.fderiv] at hfd_eq
    have hval := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hfd_eq
    simp only [add_apply, smul_apply, smul_eq_mul,
      sum_apply, hFWv hG hxW, zero_mul, add_zero] at hval
    have hsum0 : ∑ ℓ : Fin s,
        (a ℓ x * fderiv ℝ (F ℓ) x v + F ℓ x * fderiv ℝ (a ℓ) x v) = 0 :=
      Finset.sum_eq_zero fun ℓ _ ↦ by simp [hv ℓ, hFv ℓ hG]
    rw [hsum0] at hval
    exact (mul_eq_zero.mp hval).resolve_left hμne
  filter_upwards [Filter.eventually_all.mpr hsingle] with x hx hG hxW hμne v hv j
  exact hx j hG hxW hμne v hv

/-- Vanishing of `cdiff (f ∘ imTailCLM m) (liftZeroCLM m q) u` implies `fderiv ℝ f q` kills both
`imTailCLM m u` and `imTailCLM m (I • u)`. -/
theorem fderiv_imTail_eq_zero_of_cdiff_eq_zero {m : ℕ}
    {f : (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ}
    {q : ℝ × EuclideanSpace ℂ (Fin (m + 1))} (hf : DifferentiableAt ℝ f q)
    {u : EuclideanSpace ℂ (Fin (m + 2))}
    (hcd : cdiff (fun z ↦ f (imTailCLM m z)) (liftZeroCLM m q) u = 0) :
    fderiv ℝ f q (imTailCLM m u) = 0 ∧ fderiv ℝ f q (imTailCLM m (I • u)) = 0 := by
  have hcomp : HasFDerivAt (fun z ↦ f (imTailCLM m z))
      ((fderiv ℝ f q).comp (imTailCLM m)) (liftZeroCLM m q) := by
    have h1 : DifferentiableAt ℝ f (imTailCLM m (liftZeroCLM m q)) := by
      rwa [imTailCLM_liftZeroCLM]
    have hcomp0 := h1.hasFDerivAt.comp (liftZeroCLM m q) (imTailCLM m).hasFDerivAt
    rw [imTailCLM_liftZeroCLM] at hcomp0
    exact hcomp0
  rw [cdiff_apply, hcomp.fderiv] at hcd
  have hre := congrArg Complex.re hcd
  have him := congrArg Complex.im hcd
  simp only [ContinuousLinearMap.comp_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re,
    Complex.sub_im, Complex.mul_im, one_mul, zero_add, zero_sub, neg_eq_zero,
    Complex.zero_im] at hre him
  exact ⟨hre, him⟩

/-- A continuous linear left inverse `proj (γ u - γ 0) = u` on `ball 0 η` gives
`proj (Dγ u w) = w`, injectivity of `Dγ u`, and explicit inversion `Dγ u (proj v) = v` on
`range (Dγ u)`. -/
theorem fderiv_left_inv_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {η : ℝ} {γ : (Fin d → ℝ) → E} {proj : E →L[ℝ] (Fin d → ℝ)}
    (hγ : AnalyticOnNhd ℝ γ (ball 0 η))
    (hproj : ∀ u ∈ ball (0 : Fin d → ℝ) η, proj (γ u - γ 0) = u)
    {u : Fin d → ℝ} (hu : u ∈ ball (0 : Fin d → ℝ) η) :
    (∀ w : Fin d → ℝ, proj (fderiv ℝ γ u w) = w) ∧
    Function.Injective (fderiv ℝ γ u) ∧
    (∀ v : E, (∃ w : Fin d → ℝ, fderiv ℝ γ u w = v) →
      fderiv ℝ γ u (proj v) = v) := by
  have hev : (fun x ↦ proj (γ x - γ 0)) =ᶠ[𝓝 u] id := by
    filter_upwards [isOpen_ball.mem_nhds hu] with x hx
    exact hproj x hx
  have hd : HasFDerivAt (fun x ↦ proj (γ x - γ 0)) (proj.comp (fderiv ℝ γ u)) u :=
    proj.hasFDerivAt.comp u ((hγ u hu).differentiableAt.hasFDerivAt.sub_const (γ 0))
  have hcomp_id : proj.comp (fderiv ℝ γ u) = ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    have := hev.fderiv_eq (𝕜 := ℝ)
    rw [hd.fderiv, fderiv_id] at this
    exact this
  have hleft : ∀ w : Fin d → ℝ, proj (fderiv ℝ γ u w) = w := fun w ↦ by
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) ↦ L w) hcomp_id
  refine ⟨hleft, fun w₁ w₂ h ↦ by rw [← hleft w₁, ← hleft w₂, h], ?_⟩
  rintro v ⟨w, rfl⟩
  rw [hleft w]

/-- Coordinate `0` of `e10` equals `1`. -/
theorem e10_ofLp_zero : e10.ofLp 0 = 1 := by
  change (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)).ofLp 0 = 1; simp

/-- Coordinate `0` of `e11` equals `1`. -/
theorem e11_ofLp_zero : e11.ofLp 0 = 1 := by
  change (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp 0 = 1; simp

/-- Coordinate `1` of `e11` equals `0`. -/
theorem e11_ofLp_one : e11.ofLp 1 = 0 := by
  change (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp 1 = 0; simp

/-- Coordinate `0` of `e21` equals `0`. -/
theorem e21_ofLp_zero : e21.ofLp 0 = 0 := by
  change (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp 0 = 0; simp

/-- Coordinate `1` of `e21` equals `1`. -/
theorem e21_ofLp_one : e21.ofLp 1 = 1 := by
  change (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp 1 = 1; simp

/-- Explicit formula for `graphLift`. -/
theorem graphLift_eq {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :
    graphLift φ q = liftZeroCLM m q - (φ q : ℂ) • EuclideanSpace.single 0 1 := rfl

/-- Explicit formula for `normalCoeff`. -/
theorem normalCoeff_eq {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :
    normalCoeff φ q = cdiff (graphDefFn φ) (liftZeroCLM m q) (EuclideanSpace.single 0 1) := rfl

/-- `graphLift φ` is differentiable at every point `q ∈ ball 0 (ρ / 2)`. -/
private lemma differentiableAt_graphLift_of_mem_ball_half {m : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {q : ℝ × EuclideanSpace ℂ (Fin (m + 1))} (hq : q ∈ ball 0 (ρ / 2)) :
    0 < ρ ∧ DifferentiableAt ℝ (graphLift φ) q := by
  have hρ : 0 < ρ := by have := mem_ball_zero_iff.mp hq; linarith [norm_nonneg q]
  have hφd : DifferentiableAt ℝ φ q :=
    (hφ q (ball_subset_ball (by linarith) hq)).differentiableAt
  exact ⟨hρ, (liftZeroCLM m).differentiableAt.sub
    ((Complex.ofRealCLM.differentiableAt.comp q hφd).smul (differentiableAt_const _))⟩

/-- Lifting tangent vectors from `γ` to `graphLift φ ∘ γ` preserves `tangLift` and
`I • tangLift`. -/
theorem fderiv_graphLift_comp_apply {m d : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {γ : (Fin d → ℝ) → ℝ × EuclideanSpace ℂ (Fin (m + 1))} {u : Fin d → ℝ}
    (hγu : DifferentiableAt ℝ γ u) (hqu : γ u ∈ ball 0 (ρ / 2))
    {w : Fin d → ℝ} {v' : EuclideanSpace ℂ (Fin (m + 1))}
    (hw : fderiv ℝ γ u w = imTailCLM m (tangLift φ (γ u) v')) :
    fderiv ℝ (fun x ↦ graphLift φ (γ x)) u w = tangLift φ (γ u) v' := by
  have hgl_d := (differentiableAt_graphLift_of_mem_ball_half hφ hqu).2
  have hcomp : HasFDerivAt (fun x ↦ graphLift φ (γ x))
      ((fderiv ℝ (graphLift φ) (γ u)).comp (fderiv ℝ γ u)) u :=
    hgl_d.hasFDerivAt.comp u hγu.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hw]
  exact fderiv_graphLift_tangLift hφ hqu v'

/-- `I •`-version of `fderiv_graphLift_comp_apply`. -/
theorem fderiv_graphLift_comp_I_apply {m d : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {γ : (Fin d → ℝ) → ℝ × EuclideanSpace ℂ (Fin (m + 1))} {u : Fin d → ℝ}
    (hγu : DifferentiableAt ℝ γ u) (hqu : γ u ∈ ball 0 (ρ / 2))
    {w : Fin d → ℝ} {v' : EuclideanSpace ℂ (Fin (m + 1))}
    (hw : fderiv ℝ γ u w = imTailCLM m (I • tangLift φ (γ u) v')) :
    fderiv ℝ (fun x ↦ graphLift φ (γ x)) u w = I • tangLift φ (γ u) v' := by
  rw [← map_smul] at hw ⊢
  exact fderiv_graphLift_comp_apply hφ hγu hqu hw

/-- `imTailCLM m` recovers `fderiv ℝ γ u w` from `fderiv ℝ (graphLift φ ∘ γ) u w`. -/
theorem imTailCLM_fderiv_graphLift_comp {m d : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {γ : (Fin d → ℝ) → ℝ × EuclideanSpace ℂ (Fin (m + 1))} {u : Fin d → ℝ}
    (hγu : DifferentiableAt ℝ γ u) (hqu : γ u ∈ ball 0 (ρ / 2)) (w : Fin d → ℝ) :
    imTailCLM m (fderiv ℝ (fun x ↦ graphLift φ (γ x)) u w) = fderiv ℝ γ u w := by
  have hgl_d := (differentiableAt_graphLift_of_mem_ball_half hφ hqu).2
  have hcomp : HasFDerivAt (fun x ↦ imTailCLM m (graphLift φ (γ x)))
      ((imTailCLM m).comp (fderiv ℝ (fun x ↦ graphLift φ (γ x)) u)) u :=
    (imTailCLM m).hasFDerivAt.comp u (hgl_d.comp u hγu).hasFDerivAt
  have heq : (fun x ↦ imTailCLM m (graphLift φ (γ x))) = γ :=
    funext fun x ↦ imTailCLM_graphLift φ (γ x)
  rw [heq] at hcomp
  simpa [ContinuousLinearMap.comp_apply] using
    congrArg (fun L : (Fin d → ℝ) →L[ℝ] (ℝ × EuclideanSpace ℂ (Fin (m + 1))) ↦ L w)
      hcomp.fderiv.symm

/-- Every vector tangent to `graphLift φ ∘ γ` is killed by `fderiv ℝ (graphDefFn φ)`. -/
theorem fderiv_graphDefFn_comp_graphLift_eq_zero {m d : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {γ : (Fin d → ℝ) → ℝ × EuclideanSpace ℂ (Fin (m + 1))} {u : Fin d → ℝ}
    (hγu : DifferentiableAt ℝ γ u) (hqu : γ u ∈ ball 0 (ρ / 2)) (w : Fin d → ℝ) :
    fderiv ℝ (graphDefFn φ) (graphLift φ (γ u))
      (fderiv ℝ (fun x ↦ graphLift φ (γ x)) u w) = 0 := by
  obtain ⟨hρ, hgl_d⟩ := differentiableAt_graphLift_of_mem_ball_half hφ hqu
  have hr_d : DifferentiableAt ℝ (graphDefFn φ) (graphLift φ (γ u)) := by
    have hqρ : imTailCLM m (graphLift φ (γ u)) ∈ ball 0 ρ := by
      rw [imTailCLM_graphLift]; exact ball_subset_ball (by linarith) hqu
    exact ((Complex.reCLM.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 2))).restrictScalars ℝ)).analyticAt _ |>.add
      ((hφ _ hqρ).comp ((imTailCLM m).analyticAt _))).differentiableAt
  have hglγ_d : DifferentiableAt ℝ (fun x ↦ graphLift φ (γ x)) u := hgl_d.comp u hγu
  have hcomp : HasFDerivAt (fun x ↦ graphDefFn φ (graphLift φ (γ x)))
      ((fderiv ℝ (graphDefFn φ) (graphLift φ (γ u))).comp
        (fderiv ℝ (fun x ↦ graphLift φ (γ x)) u)) u :=
    HasFDerivAt.comp (f := fun x ↦ graphLift φ (γ x)) (g := graphDefFn φ) u
      hr_d.hasFDerivAt hglγ_d.hasFDerivAt
  have heq : (fun x ↦ graphDefFn φ (graphLift φ (γ x))) = fun _ ↦ (0 : ℝ) :=
    funext fun x ↦ graphDefFn_graphLift φ (γ x)
  rw [heq] at hcomp
  have h0 := hcomp.fderiv
  rw [fderiv_const_apply] at h0
  simpa [ContinuousLinearMap.comp_apply] using
    congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L w) h0.symm

/-- Real-analyticity of `graphLift φ` on `ball 0 ρ`. -/
theorem analyticOnNhd_graphLift {m : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ)) :
    AnalyticOnNhd ℝ (graphLift φ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ) :=
  fun q hq ↦ ((liftZeroCLM m).analyticAt q).sub
    (((Complex.ofRealCLM.analyticAt _).comp (hφ q hq)).smul analyticAt_const)

/-- Real-analyticity of `q ↦ tangLift φ q v'` for fixed `v'` on `ball 0 (ρ / 2)`. -/
theorem analyticOnNhd_tangLift_fixed {m : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (v' : EuclideanSpace ℂ (Fin (m + 1))) :
    AnalyticOnNhd ℝ (fun q ↦ tangLift φ q v')
      (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2)) := by
  intro q hq
  have hr_an : AnalyticAt ℝ (graphDefFn φ) (liftZeroCLM m q) :=
    analyticOnNhd_graphDefFn hφ _ (liftZeroCLM_mem_ball hq)
  have ha0_an : AnalyticAt ℝ (normalCoeff φ) q :=
    (analyticAt_cdiff_apply hr_an (EuclideanSpace.single 0 1)).comp ((liftZeroCLM m).analyticAt q)
  have ha0_ne : normalCoeff φ q ≠ 0 := by
    intro h0; have := one_le_norm_normalCoeff hφ hq; rw [h0, norm_zero] at this; linarith
  have hcd_an : AnalyticAt ℝ
      (fun p ↦ cdiff (graphDefFn φ) (liftZeroCLM m p) (tailEmb m v')) q :=
    (analyticAt_cdiff_apply hr_an (tailEmb m v')).comp ((liftZeroCLM m).analyticAt q)
  have hsm : AnalyticAt ℝ (fun p ↦ ((normalCoeff φ p)⁻¹ *
      cdiff (graphDefFn φ) (liftZeroCLM m p) (tailEmb m v')) •
        EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)) q :=
    (((ContinuousLinearMap.id ℂ ℂ).smulRight
      (EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ))).restrictScalars ℝ).analyticAt _ |>.comp
        ((ha0_an.inv ha0_ne).mul hcd_an)
  have hsub : AnalyticAt ℝ (fun p ↦ tailEmb m v' - ((normalCoeff φ p)⁻¹ *
      cdiff (graphDefFn φ) (liftZeroCLM m p) (tailEmb m v')) •
        EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)) q :=
    analyticAt_const.sub hsm
  simpa only [tangLift_apply] using hsub

/-- Real-analyticity of `p ↦ tangLift φ p (v' p)` when `v'` is real-analytic at `q`. -/
theorem analyticAt_tangLift_comp {m : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {q : ℝ × EuclideanSpace ℂ (Fin (m + 1))} (hq : q ∈ ball 0 (ρ / 2))
    {v' : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → EuclideanSpace ℂ (Fin (m + 1))}
    (hv' : AnalyticAt ℝ v' q) :
    AnalyticAt ℝ (fun p ↦ tangLift φ p (v' p)) q := by
  have heq : (fun p ↦ tangLift φ p (v' p)) = fun p ↦
      ∑ j : Fin (m + 1), (v' p).ofLp j • tangLift φ p (EuclideanSpace.single j 1) := by
    funext p
    have hv_sum :
        v' p = ∑ j : Fin (m + 1), (v' p).ofLp j • EuclideanSpace.single j (1 : ℂ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hv_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  rw [heq]
  exact Finset.analyticAt_fun_sum _ fun j _ ↦
    ((((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).analyticAt _).comp hv').smul
      (analyticOnNhd_tangLift_fixed hφ (EuclideanSpace.single j 1) q hq)

/-- Real-analyticity of `leviNull₁ φ` on `ball 0 (ρ / 2)`. -/
theorem analyticOnNhd_leviNull₁ {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ)) :
    AnalyticOnNhd ℝ (leviNull₁ φ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2)) :=
  fun q hq ↦ ((analyticOnNhd_redLevi hφ e11 e21 q hq).neg.smul analyticAt_const).add
    (((Complex.ofRealCLM.comp Complex.reCLM).analyticAt _ |>.comp
      (analyticOnNhd_redLevi hφ e11 e11 q hq)).smul analyticAt_const)

/-- Real-analyticity of `leviNull₂ φ` on `ball 0 (ρ / 2)`. -/
theorem analyticOnNhd_leviNull₂ {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ)) :
    AnalyticOnNhd ℝ (leviNull₂ φ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2)) :=
  fun q hq ↦ (((Complex.ofRealCLM.comp Complex.reCLM).analyticAt _ |>.comp
      (analyticOnNhd_redLevi hφ e21 e21 q hq)).smul analyticAt_const).add
    (((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp
      (analyticOnNhd_redLevi hφ e11 e21 q hq)).neg.smul analyticAt_const)

/-- When `leviDet φ q = 0`, `leviNull₁ φ q` lies in the left kernel of `redLevi φ q`. -/
theorem redLevi_leviNull₁_eq_zero {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    {q : ℝ × EuclideanSpace ℂ (Fin 2)} (hq : q ∈ ball 0 (ρ / 2))
    (hdet : leviDet φ q = 0) (w' : EuclideanSpace ℂ (Fin 2)) :
    redLevi φ q (leviNull₁ φ q) w' = 0 := by
  have hr_c2 : ContDiffAt ℝ 2 (graphDefFn φ) (liftZeroCLM 1 q) :=
    (analyticOnNhd_graphDefFn hφ _ (liftZeroCLM_mem_ball hq)).contDiffAt.of_le le_top
  have hsymm := TauCeti.isSymm_leviForm hr_c2
  have h21 : redLevi φ q e21 e11 = conj (redLevi φ q e11 e21) :=
    (hsymm.eq (tangLift φ q e11) (tangLift φ q e21)).symm
  have h00 : redLevi φ q e11 e11 = ((redLevi φ q e11 e11).re : ℂ) := by
    rw [redLevi_apply, TauCeti.leviForm_apply_self hr_c2]; simp
  have h11 : redLevi φ q e21 e21 = ((redLevi φ q e21 e21).re : ℂ) := by
    rw [redLevi_apply, TauCeti.leviForm_apply_self hr_c2]; simp
  have hdetC : ((redLevi φ q e11 e11).re : ℂ) * ((redLevi φ q e21 e21).re : ℂ) -
      conj (redLevi φ q e11 e21) * redLevi φ q e11 e21 = 0 := by
    rw [mul_comm (conj _), Complex.mul_conj]
    exact_mod_cast hdet
  have hbasis : ∀ b : EuclideanSpace ℂ (Fin 2), b = e11 ∨ b = e21 →
      redLevi φ q (leviNull₁ φ q) b = 0 := by
    intro b hb
    rw [redLevi_apply, leviNull₁_eq, map_add, map_smul, map_smul]
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, map_neg, Complex.conj_ofReal]
    rcases hb with rfl | rfl
    · change -conj (redLevi φ q e11 e21) * redLevi φ q e11 e11 +
        ((redLevi φ q e11 e11).re : ℂ) * redLevi φ q e21 e11 = 0
      rw [h00, h21, Complex.ofReal_re]; ring
    · change -conj (redLevi φ q e11 e21) * redLevi φ q e11 e21 +
        ((redLevi φ q e11 e11).re : ℂ) * redLevi φ q e21 e21 = 0
      rw [h11]; linear_combination hdetC
  rw [redLevi_apply]
  conv_lhs => rw [eq_coord_e11_add_e21 w', map_add, map_smul, map_smul]
  simp only [map_add, map_smul, smul_eq_mul]
  change w'.ofLp 0 * redLevi φ q (leviNull₁ φ q) e11 +
    w'.ofLp 1 * redLevi φ q (leviNull₁ φ q) e21 = 0
  rw [hbasis e11 (Or.inl rfl), hbasis e21 (Or.inr rfl)]
  ring

/-- When `leviDet φ q = 0`, `leviNull₂ φ q` lies in the left kernel of `redLevi φ q`. -/
theorem redLevi_leviNull₂_eq_zero {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    {q : ℝ × EuclideanSpace ℂ (Fin 2)} (hq : q ∈ ball 0 (ρ / 2))
    (hdet : leviDet φ q = 0) (w' : EuclideanSpace ℂ (Fin 2)) :
    redLevi φ q (leviNull₂ φ q) w' = 0 := by
  have hr_c2 : ContDiffAt ℝ 2 (graphDefFn φ) (liftZeroCLM 1 q) :=
    (analyticOnNhd_graphDefFn hφ _ (liftZeroCLM_mem_ball hq)).contDiffAt.of_le le_top
  have hsymm := TauCeti.isSymm_leviForm hr_c2
  have h21 : redLevi φ q e21 e11 = conj (redLevi φ q e11 e21) :=
    (hsymm.eq (tangLift φ q e11) (tangLift φ q e21)).symm
  have h00 : redLevi φ q e11 e11 = ((redLevi φ q e11 e11).re : ℂ) := by
    rw [redLevi_apply, TauCeti.leviForm_apply_self hr_c2]; simp
  have h11 : redLevi φ q e21 e21 = ((redLevi φ q e21 e21).re : ℂ) := by
    rw [redLevi_apply, TauCeti.leviForm_apply_self hr_c2]; simp
  have hdetC : ((redLevi φ q e11 e11).re : ℂ) * ((redLevi φ q e21 e21).re : ℂ) -
      redLevi φ q e11 e21 * conj (redLevi φ q e11 e21) = 0 := by
    rw [Complex.mul_conj]
    exact_mod_cast hdet
  have hbasis : ∀ b : EuclideanSpace ℂ (Fin 2), b = e11 ∨ b = e21 →
      redLevi φ q (leviNull₂ φ q) b = 0 := by
    intro b hb
    rw [redLevi_apply, leviNull₂_eq, map_add, map_smul, map_smul]
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj]
    rcases hb with rfl | rfl
    · change ((redLevi φ q e21 e21).re : ℂ) * redLevi φ q e11 e11 +
        (-redLevi φ q e11 e21) * redLevi φ q e21 e11 = 0
      rw [h00, h21]; linear_combination hdetC
    · change ((redLevi φ q e21 e21).re : ℂ) * redLevi φ q e11 e21 +
        (-redLevi φ q e11 e21) * redLevi φ q e21 e21 = 0
      rw [h11, Complex.ofReal_re]; ring
  rw [redLevi_apply]
  conv_lhs => rw [eq_coord_e11_add_e21 w', map_add, map_smul, map_smul]
  simp only [map_add, map_smul, smul_eq_mul]
  change w'.ofLp 0 * redLevi φ q (leviNull₂ φ q) e11 +
    w'.ofLp 1 * redLevi φ q (leviNull₂ φ q) e21 = 0
  rw [hbasis e11 (Or.inl rfl), hbasis e21 (Or.inr rfl)]
  ring

/-- Two-vector version of `leviForm_graphDefFn_eq_redLevi`. -/
theorem leviForm_graphDefFn_eq_redLevi_two {m : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {w : EuclideanSpace ℂ (Fin (m + 2))}
    (hq : imTailCLM m w ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2))
    {v₁ v₂ : EuclideanSpace ℂ (Fin (m + 2))}
    (hv₁ : cdiff (graphDefFn φ) w v₁ = 0) (hv₂ : cdiff (graphDefFn φ) w v₂ = 0) :
    TauCeti.leviForm (graphDefFn φ) w v₁ v₂ =
      redLevi φ (imTailCLM m w) (euclideanTail v₁) (euclideanTail v₂) := by
  have hL : TauCeti.leviForm (graphDefFn φ) w =
      TauCeti.leviForm (graphDefFn φ) (liftZeroCLM m (imTailCLM m w)) := by
    conv_lhs => rw [eq_liftZero_add_re_single_zero w]
    exact leviForm_graphDefFn_add_real_single_zero _ _
  conv_lhs => rw [hL, eq_tangLift_of_cdiff_eq_zero hφ hq hv₁,
    eq_tangLift_of_cdiff_eq_zero hφ hq hv₂]
  rfl

/-- If `redLevi φ q` is positive semidefinite and `leviTrace φ q = 0`, then `redLevi φ q`
vanishes identically. -/
theorem redLevi_eq_zero_of_trace_eq_zero {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    {q : ℝ × EuclideanSpace ℂ (Fin 2)} (hq : q ∈ ball 0 (ρ / 2))
    (hpsd : ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ q v' v').re)
    (htr : leviTrace φ q = 0) (v' w' : EuclideanSpace ℂ (Fin 2)) :
    redLevi φ q v' w' = 0 := by
  have hr_c2 : ContDiffAt ℝ 2 (graphDefFn φ) (liftZeroCLM 1 q) :=
    (analyticOnNhd_graphDefFn hφ _ (liftZeroCLM_mem_ball hq)).contDiffAt.of_le le_top
  have hsymm := TauCeti.isSymm_leviForm hr_c2
  have h00_nn : 0 ≤ (redLevi φ q e11 e11).re := hpsd e11
  have h11_nn : 0 ≤ (redLevi φ q e21 e21).re := hpsd e21
  rw [leviTrace_eq] at htr
  have h00_re : (redLevi φ q e11 e11).re = 0 := by linarith
  have h11_re : (redLevi φ q e21 e21).re = 0 := by linarith
  have hdet_nn : 0 ≤ leviDet φ q := (redLevi_psd_2x2 hφ hq hpsd).2
  rw [leviDet_eq, h00_re, h11_re, zero_mul, zero_sub] at hdet_nn
  have h01_ns : Complex.normSq (redLevi φ q e11 e21) = 0 :=
    le_antisymm (by linarith) (Complex.normSq_nonneg _)
  have h01 : redLevi φ q e11 e21 = 0 := Complex.normSq_eq_zero.mp h01_ns
  have h10 : redLevi φ q e21 e11 = 0 := by
    rw [show redLevi φ q e21 e11 = conj (redLevi φ q e11 e21) from
      (hsymm.eq (tangLift φ q e11) (tangLift φ q e21)).symm, h01, map_zero]
  have h00 : redLevi φ q e11 e11 = 0 :=
    Complex.ext (by simpa using h00_re)
      (by rw [redLevi_apply, TauCeti.leviForm_apply_self hr_c2, Complex.ofReal_im, Complex.zero_im])
  have h11 : redLevi φ q e21 e21 = 0 :=
    Complex.ext (by simpa using h11_re)
      (by rw [redLevi_apply, TauCeti.leviForm_apply_self hr_c2, Complex.ofReal_im, Complex.zero_im])
  have hv_exp : tangLift φ q v' =
      v'.ofLp 0 • tangLift φ q e11 + v'.ofLp 1 • tangLift φ q e21 := by
    conv_lhs => rw [eq_coord_e11_add_e21 v']
    rw [map_add, map_smul, map_smul]
  have hw_exp : tangLift φ q w' =
      w'.ofLp 0 • tangLift φ q e11 + w'.ofLp 1 • tangLift φ q e21 := by
    conv_lhs => rw [eq_coord_e11_add_e21 w']
    rw [map_add, map_smul, map_smul]
  rw [redLevi_apply, hv_exp, hw_exp]
  simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    RingHom.id_apply, smul_eq_mul, ← redLevi_apply, h00, h01, h10, h11, mul_zero, add_zero]

/-- When `φ (0, 0) = 0`, `graphLift φ` maps a small ball around `0` into `ball 0 ρ₀`. -/
theorem graphLift_mem_ball_eventually {m : ℕ} {ρ ρ₀ : ℝ} (hρ : 0 < ρ) (hρ₀ : 0 < ρ₀)
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hφ0 : φ (0, 0) = 0) :
    ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))),
      graphLift φ q ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ₀ := by
  have hgl0 : graphLift φ (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) = 0 := by
    rw [graphLift_eq, map_zero, show (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) = (0, 0) from rfl,
      hφ0]
    simp
  exact (analyticOnNhd_graphLift hφ 0 (mem_ball_self hρ)).continuousAt.eventually
    (by rw [hgl0]; exact ball_mem_nhds 0 hρ₀)

end TangencyHelpers

/-! ### Section 2: `ℂ²` (`m = 0`) Complex-Tangency Progress Theorem -/

section Dim0Progress

/-- **Diederich–Fornæss `ℂ²` Complex-Tangency Progress**: if `M = {graphDefFn φ = 0} ⊆ ℂ²`
contains no nonconstant holomorphic curve near `0`, `F` generates
`vanishingIdealOn (leviScalar φ) univ`, and `{leviScalar φ = 0}` is not isolated at `0`, then
`0 < (quadFormF φ F q e10 e10).re` occurs arbitrarily close to `0` on
`{leviScalar φ = 0} \ {0}`. -/
theorem exists_pos_quadFormF_dim0 {s : ℕ} {ρ ρ₀ : ℝ} (hρ : 0 < ρ) (hρ₀ : 0 < ρ₀)
    {φ : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ))
    (hφ0 : φ (0, 0) = 0)
    (hno : NoHoloCurveOn ρ₀ φ)
    {F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 1)) → ℝ}
    (hF : ∀ ℓ, AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ))
    (hgen : Ideal.span (Set.range fun ℓ ↦
      TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ 0 (mem_ball_self hρ))) =
      vanishingIdealOn (leviScalar φ) univ)
    (hnot_iso : ¬ ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)),
      leviScalar φ q = 0 → q = 0) :
    ∀ r > 0, ∃ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) r,
      leviScalar φ q = 0 ∧ q ≠ 0 ∧ 0 < (quadFormF φ F q e10 e10).re := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨r₁, hr₁, hQ_le0⟩ := hcontra
  let W : Set (ℝ × EuclideanSpace ℂ (Fin 1)) := ({0}ᶜ)
  have hW_open : IsOpen W := isOpen_compl_singleton
  have hacc : (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ∈
      closure ({q | leviScalar φ q = 0} ∩ W) := by
    rw [Metric.mem_closure_iff]
    intro r hr
    by_contra hnone
    push Not at hnone
    apply hnot_iso
    filter_upwards [ball_mem_nhds (0 : ℝ × EuclideanSpace ℂ (Fin 1)) hr] with q hq hZ
    by_contra hq0
    have hmem : q ∈ {x | leviScalar φ x = 0} ∩ W := ⟨hZ, hq0⟩
    have hge := hnone q hmem
    rw [dist_comm] at hge
    exact not_le_of_gt (mem_ball.mp hq) hge
  obtain ⟨t, F_W, hFW, hFW_gen⟩ :=
    exists_fin_generators_vanishingIdealOn (leviScalar φ) W
  have hFW_van : ∀ j : Fin t, ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)),
      leviScalar φ q = 0 → q ∈ W → F_W j q = 0 := fun j ↦ by
    have hmem : TauCeti.analyticGerms.ofAnalyticAt (F_W j) (hFW j) ∈
        vanishingIdealOn (leviScalar φ) W := by
      rw [← hFW_gen]; exact Ideal.subset_span ⟨j, rfl⟩
    exact (mem_vanishingIdealOn_iff (hFW j)).mp hmem
  have hμ_van : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 1)),
      leviScalar φ q = 0 → q ∉ W → radSq q = 0 :=
    Filter.Eventually.of_forall fun q _ hq ↦ by
      have hq0 : q = 0 := by simpa [W] using hq
      subst hq0; simp [radSq_eq]
  have htrans := fderiv_eq_zero_of_multiplier_vanishingIdeal
    (analyticOnNhd_radSq 0 0 (mem_univ _)) hμ_van
    (fun ℓ ↦ hF ℓ 0 (mem_ball_self hρ)) hgen hFW hFW_van
  have hgl_ev := graphLift_mem_ball_eventually hρ hρ₀ hφ hφ0
  have hρ_half : 0 < ρ / 2 := half_pos hρ
  obtain ⟨r, hr, hr_prop⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (ball_mem_nhds (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (lt_min hr₁ hρ_half))
      (htrans.and hgl_ev))
  obtain ⟨d, η, γ, proj, _, hη, hγ_an, hγ_mem, _, hproj_inv, hrange⟩ :=
    exists_regular_submanifold_of_vanishingIdealOn
      (analyticOnNhd_leviScalar hφ 0 (mem_ball_self hρ_half)) hW_open hacc hFW hFW_gen hr
  let X : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun u ↦ proj (imTailCLM 0 (tangLift φ (γ u) e10))
  let Y : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun u ↦ proj (imTailCLM 0 (I • tangLift φ (γ u) e10))
  let γ_M : (Fin d → ℝ) → EuclideanSpace ℂ (Fin 2) := fun u ↦ graphLift φ (γ u)
  have hγ_half : ∀ u ∈ ball (0 : Fin d → ℝ) η, γ u ∈ ball 0 (ρ / 2) := fun u hu ↦
    ball_subset_ball (min_le_right _ _) (hr_prop (γ u) (hγ_mem u hu).2).1
  have hγX : ∀ u ∈ ball (0 : Fin d → ℝ) η,
      fderiv ℝ γ u (X u) = imTailCLM 0 (tangLift φ (γ u) e10) := by
    intro u hu
    obtain ⟨⟨hZ, hqW⟩, hqr⟩ := hγ_mem u hu
    obtain ⟨hq_min, htr_u, _⟩ := hr_prop (γ u) hqr
    have hq_r1 : γ u ∈ ball 0 r₁ := ball_subset_ball (min_le_left _ _) hq_min
    have hq_half : γ u ∈ ball 0 (ρ / 2) := ball_subset_ball (min_le_right _ _) hq_min
    have hq_ρ : γ u ∈ ball 0 ρ := ball_subset_ball (by linarith) hq_half
    have hQ0 : (quadFormF φ F (γ u) e10 e10).re = 0 :=
      le_antisymm (hQ_le0 (γ u) hq_r1 hZ hqW) (re_quadFormF_self_nonneg φ F (γ u) e10)
    rw [re_quadFormF_self] at hQ0
    have hcd0 : ∀ ℓ : Fin s,
        cdiff (fun z ↦ F ℓ (imTailCLM 0 z)) (liftZeroCLM 0 (γ u))
          (tangLift φ (γ u) e10) = 0 := by
      intro ℓ
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hQ0 ℓ
        (Finset.mem_univ ℓ)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hF_kill : ∀ ℓ : Fin s,
        fderiv ℝ (F ℓ) (γ u) (imTailCLM 0 (tangLift φ (γ u) e10)) = 0 :=
      fun ℓ ↦ (fderiv_imTail_eq_zero_of_cdiff_eq_zero (hF ℓ (γ u) hq_ρ).differentiableAt
        (hcd0 ℓ)).1
    have hrad_ne : radSq (γ u) ≠ 0 := by
      intro h0
      have hns := (norm_sq_le_radSq_and_le (γ u)).1
      rw [h0] at hns
      exact hqW (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hns (sq_nonneg _))))
    have hFW_kill := htr_u hZ hqW hrad_ne _ hF_kill
    exact (fderiv_left_inv_of_comp hγ_an hproj_inv hu).2.2 _ ((hrange u hu _).mpr hFW_kill)
  have hγY : ∀ u ∈ ball (0 : Fin d → ℝ) η,
      fderiv ℝ γ u (Y u) = imTailCLM 0 (I • tangLift φ (γ u) e10) := by
    intro u hu
    obtain ⟨⟨hZ, hqW⟩, hqr⟩ := hγ_mem u hu
    obtain ⟨hq_min, htr_u, _⟩ := hr_prop (γ u) hqr
    have hq_r1 : γ u ∈ ball 0 r₁ := ball_subset_ball (min_le_left _ _) hq_min
    have hq_half : γ u ∈ ball 0 (ρ / 2) := ball_subset_ball (min_le_right _ _) hq_min
    have hq_ρ : γ u ∈ ball 0 ρ := ball_subset_ball (by linarith) hq_half
    have hQ0 : (quadFormF φ F (γ u) e10 e10).re = 0 :=
      le_antisymm (hQ_le0 (γ u) hq_r1 hZ hqW) (re_quadFormF_self_nonneg φ F (γ u) e10)
    rw [re_quadFormF_self] at hQ0
    have hcd0 : ∀ ℓ : Fin s,
        cdiff (fun z ↦ F ℓ (imTailCLM 0 z)) (liftZeroCLM 0 (γ u))
          (tangLift φ (γ u) e10) = 0 := by
      intro ℓ
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hQ0 ℓ
        (Finset.mem_univ ℓ)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hF_kill : ∀ ℓ : Fin s,
        fderiv ℝ (F ℓ) (γ u) (imTailCLM 0 (I • tangLift φ (γ u) e10)) = 0 :=
      fun ℓ ↦ (fderiv_imTail_eq_zero_of_cdiff_eq_zero (hF ℓ (γ u) hq_ρ).differentiableAt
        (hcd0 ℓ)).2
    have hrad_ne : radSq (γ u) ≠ 0 := by
      intro h0
      have hns := (norm_sq_le_radSq_and_le (γ u)).1
      rw [h0] at hns
      exact hqW (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hns (sq_nonneg _))))
    have hFW_kill := htr_u hZ hqW hrad_ne _ hF_kill
    exact (fderiv_left_inv_of_comp hγ_an hproj_inv hu).2.2 _ ((hrange u hu _).mpr hFW_kill)
  have hγM_an : AnalyticOnNhd ℝ γ_M (ball 0 η) := fun u hu ↦
    (analyticOnNhd_graphLift hφ (γ u) (ball_subset_ball (by linarith) (hγ_half u hu))).comp
      (hγ_an u hu)
  have hX_an : AnalyticOnNhd ℝ X (ball 0 η) := fun u hu ↦
    ((proj.comp (imTailCLM 0)).analyticAt _).comp
      ((analyticOnNhd_tangLift_fixed hφ e10 (γ u) (hγ_half u hu)).comp (hγ_an u hu))
  have hY_an : AnalyticOnNhd ℝ Y (ball 0 η) := fun u hu ↦
    ((proj.comp (imTailCLM 0)).analyticAt _).comp
      ((((I : ℂ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 2))).analyticAt _).comp
        ((analyticOnNhd_tangLift_fixed hφ e10 (γ u) (hγ_half u hu)).comp (hγ_an u hu)))
  have hγMX : ∀ u ∈ ball (0 : Fin d → ℝ) η,
      fderiv ℝ γ_M u (X u) = tangLift φ (γ u) e10 := fun u hu ↦
    fderiv_graphLift_comp_apply hφ (hγ_an u hu).differentiableAt (hγ_half u hu) (hγX u hu)
  have hγMY : ∀ u ∈ ball (0 : Fin d → ℝ) η,
      fderiv ℝ γ_M u (Y u) = I • tangLift φ (γ u) e10 := fun u hu ↦
    fderiv_graphLift_comp_I_apply hφ (hγ_an u hu).differentiableAt (hγ_half u hu) (hγY u hu)
  have hJ : ∀ u ∈ ball (0 : Fin d → ℝ) η,
      fderiv ℝ γ_M u (Y u) = I • fderiv ℝ γ_M u (X u) := fun u hu ↦ by
    rw [hγMX u hu, hγMY u hu]
  have hX0 : fderiv ℝ γ_M 0 (X 0) ≠ 0 := by
    rw [hγMX 0 (mem_ball_self hη)]
    intro h0
    have ht := congrArg euclideanTail h0
    simp only [tangLift_apply, euclideanTail_sub, euclideanTail_tailEmb, euclideanTail_smul,
      euclideanTail_single_zero, smul_zero, sub_zero, euclideanTail_zero] at ht
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v.ofLp 0) ht
    rw [e10_ofLp_zero, PiLp.zero_apply] at h1
    exact one_ne_zero h1
  have hinv : ∀ u ∈ ball (0 : Fin d → ℝ) η,
      ∃ α β : ℝ, lieBracket X Y u = α • X u + β • Y u := by
    intro u hu
    have hr_cd : ContDiffAt ℝ 2 (graphDefFn φ) (γ_M u) := by
      have hqρ : imTailCLM 0 (γ_M u) ∈ ball 0 ρ := by
        rw [imTailCLM_graphLift]; exact ball_subset_ball (by linarith) (hγ_half u hu)
      exact (((Complex.reCLM.comp
        ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).restrictScalars ℝ)).analyticAt _).add
        ((hφ _ hqρ).comp ((imTailCLM 0).analyticAt _))).contDiffAt (n := 2)
    have hXr : ∀ᶠ x in 𝓝 u,
        fderiv ℝ (graphDefFn φ) (γ_M x) (I • fderiv ℝ γ_M x (X x)) = 0 := by
      filter_upwards [isOpen_ball.mem_nhds hu] with x hx
      rw [hγMX x hx]
      have hcd := cdiff_graphDefFn_tangLift hφ (w := γ_M x)
        (by rw [imTailCLM_graphLift]; exact hγ_half x hx) e10
      rw [imTailCLM_graphLift] at hcd
      have := congrArg Complex.im hcd
      simp only [cdiff_apply, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, zero_add, zero_sub, neg_eq_zero, Complex.zero_im] at this
      exact this
    have hYr : ∀ᶠ x in 𝓝 u,
        fderiv ℝ (graphDefFn φ) (γ_M x) (I • fderiv ℝ γ_M x (Y x)) = 0 := by
      filter_upwards [isOpen_ball.mem_nhds hu] with x hx
      rw [hγMY x hx, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
      have hcd := cdiff_graphDefFn_tangLift hφ (w := γ_M x)
        (by rw [imTailCLM_graphLift]; exact hγ_half x hx) e10
      rw [imTailCLM_graphLift] at hcd
      have hre : fderiv ℝ (graphDefFn φ) (γ_M x) (tangLift φ (γ x) e10) = 0 := by
        simpa [cdiff_apply] using congrArg Complex.re hcd
      rw [hre, neg_zero]
    have hcart := cartan_cdiff_submanifold_bracket ((hγM_an u hu).contDiffAt (n := 2)) hr_cd
      (hX_an u hu).differentiableAt (hY_an u hu).differentiableAt hXr hYr
    have hbr_I :
        fderiv ℝ (graphDefFn φ) (γ_M u) (I • fderiv ℝ γ_M u (lieBracket X Y u)) = 0 := by
      rw [hcart, hγMX u hu, hγMY u hu, map_smul, smul_eq_mul, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      have hcdX : cdiff (graphDefFn φ) (γ_M u) (tangLift φ (γ u) e10) = 0 := by
        have h := cdiff_graphDefFn_tangLift hφ (w := γ_M u)
          (by rw [imTailCLM_graphLift]; exact hγ_half u hu) e10
        rwa [imTailCLM_graphLift] at h
      have hL := leviForm_graphDefFn_eq_redLevi hφ
        (by rw [imTailCLM_graphLift]; exact hγ_half u hu) hcdX
      have htail : euclideanTail (tangLift φ (γ u) e10) = e10 := by
        simp [tangLift_apply, euclideanTail_sub, euclideanTail_tailEmb, euclideanTail_smul,
          euclideanTail_single_zero]
      rw [hL, imTailCLM_graphLift, htail]
      have hZ : leviScalar φ (γ u) = 0 := (hγ_mem u hu).1.1
      rw [leviScalar_eq] at hZ
      linarith
    have hbr_re : fderiv ℝ (graphDefFn φ) (γ_M u) (fderiv ℝ γ_M u (lieBracket X Y u)) = 0 :=
      fderiv_graphDefFn_comp_graphLift_eq_zero hφ (hγ_an u hu).differentiableAt (hγ_half u hu) _
    have hcd_br : cdiff (graphDefFn φ) (γ_M u) (fderiv ℝ γ_M u (lieBracket X Y u)) = 0 := by
      rw [cdiff_apply, hbr_re, hbr_I]; simp
    have hlift := eq_tangLift_of_cdiff_eq_zero hφ
      (by rw [imTailCLM_graphLift]; exact hγ_half u hu) hcd_br
    rw [imTailCLM_graphLift] at hlift
    set c : ℂ := (euclideanTail (fderiv ℝ γ_M u (lieBracket X Y u))).ofLp 0
    have hv_eq : euclideanTail (fderiv ℝ γ_M u (lieBracket X Y u)) = c • e10 := by
      ext j; fin_cases j; simp [c, e10_ofLp_zero, PiLp.smul_apply]
    refine ⟨c.re, c.im, ?_⟩
    have hM_eq : fderiv ℝ γ_M u (lieBracket X Y u) =
        fderiv ℝ γ_M u (c.re • X u + c.im • Y u) := by
      rw [map_add, map_smul, map_smul, hγMX u hu, hγMY u hu, hlift, hv_eq, map_smul]
      conv_lhs =>
        rw [show c = ((c.re : ℝ) : ℂ) + ((c.im : ℝ) : ℂ) * I from (Complex.re_add_im c).symm]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    have hγ_eq :
        fderiv ℝ γ u (lieBracket X Y u) = fderiv ℝ γ u (c.re • X u + c.im • Y u) := by
      have h1 := imTailCLM_fderiv_graphLift_comp hφ (hγ_an u hu).differentiableAt (hγ_half u hu)
        (lieBracket X Y u)
      have h2 := imTailCLM_fderiv_graphLift_comp hφ (hγ_an u hu).differentiableAt (hγ_half u hu)
        (c.re • X u + c.im • Y u)
      rw [← h1, ← h2, hM_eq]
    exact (fderiv_left_inv_of_comp hγ_an hproj_inv hu).2.1 hγ_eq
  obtain ⟨ε, σ, hε, hσ_an, _, hσ_img, ⟨ζ, hζ, hσ_ne⟩⟩ :=
    exists_holoCurve_of_involutive_2d hη
      (fun u hu ↦ ((hγM_an u hu).contDiffAt (n := 2)).contDiffWithinAt)
      (fun u hu ↦ ((hX_an u hu).contDiffAt (n := 1)).contDiffWithinAt)
      (fun u hu ↦ ((hY_an u hu).contDiffAt (n := 1)).contDiffWithinAt) hJ hX0 hinv
  have hconst := hno ε σ hε hσ_an fun t ht ↦ by
    obtain ⟨u, hu, htu⟩ := hσ_img t ht
    rw [htu]
    exact ⟨(hr_prop (γ u) (hγ_mem u hu).2).2.2, graphDefFn_graphLift φ (γ u)⟩
  exact hσ_ne (hconst ζ hζ)

end Dim0Progress

/-! ### Section 3: `ℂ³` (`m = 1`) Rank-1 Complex-Tangency Progress Theorem -/

section Dim1Rank1Progress

/-- **Diederich–Fornæss `ℂ³` Rank-1 Complex-Tangency Progress**: if `M = {graphDefFn φ = 0}` in
`ℂ³` is pseudoconvex with no nonconstant holomorphic curve near `0`, `F` generates
`vanishingIdealOn (leviDet φ) univ`, and `{leviDet φ = 0} ∩ {leviTrace φ > 0} \ {0}`
accumulates at `0`, then `0 < psiRank1 φ F q` occurs arbitrarily close to `0` on
`{leviDet φ = 0} \ {0}`. -/
theorem exists_pos_psiRank1_dim1 {s : ℕ} {ρ ρ₀ : ℝ} (hρ : 0 < ρ) (hρ₀ : 0 < ρ₀)
    {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hφ0 : φ (0, 0) = 0)
    (hφ_levi : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
      ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ q v' v').re)
    (hno : NoHoloCurveOn ρ₀ φ)
    {F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ}
    (hF : ∀ ℓ, AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hgen : Ideal.span (Set.range fun ℓ ↦
      TauCeti.analyticGerms.ofAnalyticAt (F ℓ) (hF ℓ 0 (mem_ball_self hρ))) =
      vanishingIdealOn (leviDet φ) univ)
    (hacc : (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ∈
      closure ({q | leviDet φ q = 0} ∩ ({q | 0 < leviTrace φ q} ∩ ({0}ᶜ)))) :
    ∀ r > 0, ∃ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) r,
      leviDet φ q = 0 ∧ q ≠ 0 ∧ 0 < psiRank1 φ F q := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨r₁, hr₁, hPsi_le0⟩ := hcontra
  have hρ_half : 0 < ρ / 2 := half_pos hρ
  let W : Set (ℝ × EuclideanSpace ℂ (Fin 2)) :=
    ball 0 (ρ / 2) ∩ ({q | 0 < leviTrace φ q} ∩ ({0}ᶜ))
  have hW_open : IsOpen W := by
    rw [Metric.isOpen_iff]
    intro q ⟨hq_b, hq_tr, hq_ne⟩
    have hcont : ContinuousAt (leviTrace φ) q := (analyticOnNhd_leviTrace hφ q hq_b).continuousAt
    have hnhd : W ∈ 𝓝 q :=
      inter_mem (isOpen_ball.mem_nhds hq_b)
        (inter_mem (hcont.eventually (isOpen_Ioi.mem_nhds hq_tr))
          (isOpen_compl_singleton.mem_nhds hq_ne))
    exact Metric.mem_nhds_iff.mp hnhd
  have hacc_W : (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ∈
      closure ({q | leviDet φ q = 0} ∩ W) := by
    rw [Metric.mem_closure_iff] at hacc ⊢
    intro r hr
    obtain ⟨q, ⟨hdet, htr, hne⟩, hq_d⟩ := hacc (min r (ρ / 2)) (lt_min hr hρ_half)
    have hq_b : q ∈ ball 0 (ρ / 2) := by
      rw [mem_ball, dist_comm]; exact hq_d.trans_le (min_le_right _ _)
    exact ⟨q, ⟨hdet, hq_b, htr, hne⟩, hq_d.trans_le (min_le_left _ _)⟩
  obtain ⟨t, F_W, hFW, hFW_gen⟩ := exists_fin_generators_vanishingIdealOn (leviDet φ) W
  have hFW_van : ∀ j : Fin t, ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)),
      leviDet φ q = 0 → q ∈ W → F_W j q = 0 := fun j ↦ by
    have hmem : TauCeti.analyticGerms.ofAnalyticAt (F_W j) (hFW j) ∈
        vanishingIdealOn (leviDet φ) W := by
      rw [← hFW_gen]; exact Ideal.subset_span ⟨j, rfl⟩
    exact (mem_vanishingIdealOn_iff (hFW j)).mp hmem
  let μ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ := fun q ↦ radSq q * leviTrace φ q
  have hμ_an : AnalyticAt ℝ μ 0 :=
    (analyticOnNhd_radSq 1 0 (mem_univ _)).mul
      (analyticOnNhd_leviTrace hφ 0 (mem_ball_self hρ_half))
  have hμ_van : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin 2)),
      leviDet φ q = 0 → q ∉ W → μ q = 0 := by
    filter_upwards [ball_mem_nhds (0 : ℝ × EuclideanSpace ℂ (Fin 2)) hρ_half] with q hq _ hqW
    by_cases hq0 : q = 0
    · subst hq0; simp [μ, radSq_eq]
    · have htr_nn : 0 ≤ leviTrace φ q := (redLevi_psd_2x2 hφ hq (hφ_levi q hq)).1
      have htr_le : leviTrace φ q ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hqW ⟨hq, hpos, hq0⟩
      have htr0 : leviTrace φ q = 0 := le_antisymm htr_le htr_nn
      simp only [μ, htr0, mul_zero]
  have htrans := fderiv_eq_zero_of_multiplier_vanishingIdeal hμ_an hμ_van
    (fun ℓ ↦ hF ℓ 0 (mem_ball_self hρ)) hgen hFW hFW_van
  have hgl_ev := graphLift_mem_ball_eventually hρ hρ₀ hφ hφ0
  obtain ⟨r, hr, hr_prop⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (ball_mem_nhds (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (lt_min hr₁ hρ_half))
      (htrans.and hgl_ev))
  obtain ⟨d, η, γ, proj, _, hη, hγ_an, hγ_mem, _, hproj_inv, hrange⟩ :=
    exists_regular_submanifold_of_vanishingIdealOn
      (analyticOnNhd_leviDet hφ 0 (mem_ball_self hρ_half)) hW_open hacc_W hFW hFW_gen hr
  -- Choose `v' = leviNull₁ φ` or `leviNull₂ φ` so `v' (γ 0) ≠ 0`.
  have hq0_tr : 0 < leviTrace φ (γ 0) := (hγ_mem 0 (mem_ball_self hη)).1.2.2.1
  have hex_v' : ∃ v' : ℝ × EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
      AnalyticOnNhd ℝ v' (ball 0 (ρ / 2)) ∧
      v' (γ 0) ≠ 0 ∧
      (∀ q ∈ ball 0 (ρ / 2), leviDet φ q = 0 →
        ∀ w' : EuclideanSpace ℂ (Fin 2), redLevi φ q (v' q) w' = 0) ∧
      (∀ q ∈ ball 0 r₁, leviDet φ q = 0 → q ≠ 0 →
        (quadFormF φ F q (v' q) (v' q)).re = 0) := by
    rw [leviTrace_eq] at hq0_tr
    by_cases h00 : (redLevi φ (γ 0) e11 e11).re ≠ 0
    · refine ⟨leviNull₁ φ, analyticOnNhd_leviNull₁ hφ, ?_,
        fun q hq hdet w' ↦ redLevi_leviNull₁_eq_zero hφ hq hdet w', fun q hq hdet hne ↦ ?_⟩
      · intro h0
        have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v.ofLp 1).re) h0
        have hval : (leviNull₁ φ (γ 0)).ofLp 1 = ((redLevi φ (γ 0) e11 e11).re : ℂ) := by
          rw [leviNull₁_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
            smul_eq_mul, smul_eq_mul, e11_ofLp_one, e21_ofLp_one, mul_zero, zero_add, mul_one]
        rw [hval, Complex.ofReal_re] at h1
        exact h00 h1
      · have hle := hPsi_le0 q hq hdet hne
        rw [psiRank1_eq] at hle
        linarith [re_quadFormF_self_nonneg φ F q (leviNull₁ φ q),
          re_quadFormF_self_nonneg φ F q (leviNull₂ φ q)]
    · push Not at h00
      have h11 : (redLevi φ (γ 0) e21 e21).re ≠ 0 := by linarith
      refine ⟨leviNull₂ φ, analyticOnNhd_leviNull₂ hφ, ?_,
        fun q hq hdet w' ↦ redLevi_leviNull₂_eq_zero hφ hq hdet w', fun q hq hdet hne ↦ ?_⟩
      · intro h0
        have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v.ofLp 0).re) h0
        have hval : (leviNull₂ φ (γ 0)).ofLp 0 = ((redLevi φ (γ 0) e21 e21).re : ℂ) := by
          rw [leviNull₂_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
            smul_eq_mul, smul_eq_mul, e11_ofLp_zero, e21_ofLp_zero, mul_zero, add_zero, mul_one]
        rw [hval, Complex.ofReal_re] at h1
        exact h11 h1
      · have hle := hPsi_le0 q hq hdet hne
        rw [psiRank1_eq] at hle
        linarith [re_quadFormF_self_nonneg φ F q (leviNull₁ φ q),
          re_quadFormF_self_nonneg φ F q (leviNull₂ φ q)]
  obtain ⟨v', hv'_an, hv'0, hv'_ker, hv'_Q0⟩ := hex_v'
  have hv'_comp_cont : ContinuousAt (fun u ↦ v' (γ u)) 0 :=
    (hv'_an (γ 0) (hγ_mem 0 (mem_ball_self hη)).1.2.1).continuousAt.comp
      (hγ_an 0 (mem_ball_self hη)).continuousAt
  obtain ⟨η₁, hη₁, hη₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (ball_mem_nhds (0 : Fin d → ℝ) hη) (hv'_comp_cont.eventually_ne hv'0))
  let X : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun u ↦ proj (imTailCLM 1 (tangLift φ (γ u) (v' (γ u))))
  let Y : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun u ↦ proj (imTailCLM 1 (I • tangLift φ (γ u) (v' (γ u))))
  let γ_M : (Fin d → ℝ) → EuclideanSpace ℂ (Fin 3) := fun u ↦ graphLift φ (γ u)
  have hγ_half : ∀ u ∈ ball (0 : Fin d → ℝ) η₁, γ u ∈ ball 0 (ρ / 2) := fun u hu ↦
    (hγ_mem u (hη₁_prop u hu).1).1.2.1
  have hγX : ∀ u ∈ ball (0 : Fin d → ℝ) η₁,
      fderiv ℝ γ u (X u) = imTailCLM 1 (tangLift φ (γ u) (v' (γ u))) := by
    intro u hu
    have huη : u ∈ ball 0 η := (hη₁_prop u hu).1
    obtain ⟨⟨hdet, hq_half, hq_tr, hq_ne⟩, hqr⟩ := hγ_mem u huη
    obtain ⟨hq_min, htr_u, _⟩ := hr_prop (γ u) hqr
    have hq_r1 : γ u ∈ ball 0 r₁ := ball_subset_ball (min_le_left _ _) hq_min
    have hq_ρ : γ u ∈ ball 0 ρ := ball_subset_ball (by linarith) hq_half
    have hQ0 : (quadFormF φ F (γ u) (v' (γ u)) (v' (γ u))).re = 0 :=
      hv'_Q0 (γ u) hq_r1 hdet hq_ne
    rw [re_quadFormF_self] at hQ0
    have hcd0 : ∀ ℓ : Fin s, cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 (γ u))
        (tangLift φ (γ u) (v' (γ u))) = 0 := fun ℓ ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hQ0 ℓ
          (Finset.mem_univ ℓ)))
    have hF_kill : ∀ ℓ : Fin s,
        fderiv ℝ (F ℓ) (γ u) (imTailCLM 1 (tangLift φ (γ u) (v' (γ u)))) = 0 :=
      fun ℓ ↦ (fderiv_imTail_eq_zero_of_cdiff_eq_zero (hF ℓ (γ u) hq_ρ).differentiableAt
        (hcd0 ℓ)).1
    have hrad_ne : radSq (γ u) ≠ 0 := by
      intro h0
      have hns := (norm_sq_le_radSq_and_le (γ u)).1
      rw [h0] at hns
      exact hq_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hns (sq_nonneg _))))
    have hμ_ne : μ (γ u) ≠ 0 := mul_ne_zero hrad_ne hq_tr.ne'
    have hFW_kill := htr_u hdet ⟨hq_half, hq_tr, hq_ne⟩ hμ_ne _ hF_kill
    exact (fderiv_left_inv_of_comp hγ_an hproj_inv huη).2.2 _ ((hrange u huη _).mpr hFW_kill)
  have hγY : ∀ u ∈ ball (0 : Fin d → ℝ) η₁,
      fderiv ℝ γ u (Y u) = imTailCLM 1 (I • tangLift φ (γ u) (v' (γ u))) := by
    intro u hu
    have huη : u ∈ ball 0 η := (hη₁_prop u hu).1
    obtain ⟨⟨hdet, hq_half, hq_tr, hq_ne⟩, hqr⟩ := hγ_mem u huη
    obtain ⟨hq_min, htr_u, _⟩ := hr_prop (γ u) hqr
    have hq_r1 : γ u ∈ ball 0 r₁ := ball_subset_ball (min_le_left _ _) hq_min
    have hq_ρ : γ u ∈ ball 0 ρ := ball_subset_ball (by linarith) hq_half
    have hQ0 : (quadFormF φ F (γ u) (v' (γ u)) (v' (γ u))).re = 0 :=
      hv'_Q0 (γ u) hq_r1 hdet hq_ne
    rw [re_quadFormF_self] at hQ0
    have hcd0 : ∀ ℓ : Fin s, cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 (γ u))
        (tangLift φ (γ u) (v' (γ u))) = 0 := fun ℓ ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hQ0 ℓ
          (Finset.mem_univ ℓ)))
    have hF_kill : ∀ ℓ : Fin s,
        fderiv ℝ (F ℓ) (γ u) (imTailCLM 1 (I • tangLift φ (γ u) (v' (γ u)))) = 0 :=
      fun ℓ ↦ (fderiv_imTail_eq_zero_of_cdiff_eq_zero (hF ℓ (γ u) hq_ρ).differentiableAt
        (hcd0 ℓ)).2
    have hrad_ne : radSq (γ u) ≠ 0 := by
      intro h0
      have hns := (norm_sq_le_radSq_and_le (γ u)).1
      rw [h0] at hns
      exact hq_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hns (sq_nonneg _))))
    have hμ_ne : μ (γ u) ≠ 0 := mul_ne_zero hrad_ne hq_tr.ne'
    have hFW_kill := htr_u hdet ⟨hq_half, hq_tr, hq_ne⟩ hμ_ne _ hF_kill
    exact (fderiv_left_inv_of_comp hγ_an hproj_inv huη).2.2 _ ((hrange u huη _).mpr hFW_kill)
  have hγM_an : AnalyticOnNhd ℝ γ_M (ball 0 η₁) := fun u hu ↦
    (analyticOnNhd_graphLift hφ (γ u) (ball_subset_ball (by linarith) (hγ_half u hu))).comp
      (hγ_an u (hη₁_prop u hu).1)
  have hX_an : AnalyticOnNhd ℝ X (ball 0 η₁) := fun u hu ↦
    ((proj.comp (imTailCLM 1)).analyticAt _).comp
      ((analyticAt_tangLift_comp hφ (hγ_half u hu) (hv'_an (γ u) (hγ_half u hu))).comp
        (hγ_an u (hη₁_prop u hu).1))
  have hY_an : AnalyticOnNhd ℝ Y (ball 0 η₁) := fun u hu ↦
    ((proj.comp (imTailCLM 1)).analyticAt _).comp
      ((((I : ℂ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 3))).analyticAt _).comp
        ((analyticAt_tangLift_comp hφ (hγ_half u hu) (hv'_an (γ u) (hγ_half u hu))).comp
          (hγ_an u (hη₁_prop u hu).1)))
  have hγMX : ∀ u ∈ ball (0 : Fin d → ℝ) η₁,
      fderiv ℝ γ_M u (X u) = tangLift φ (γ u) (v' (γ u)) := fun u hu ↦
    fderiv_graphLift_comp_apply hφ (hγ_an u (hη₁_prop u hu).1).differentiableAt
      (hγ_half u hu) (hγX u hu)
  have hγMY : ∀ u ∈ ball (0 : Fin d → ℝ) η₁,
      fderiv ℝ γ_M u (Y u) = I • tangLift φ (γ u) (v' (γ u)) := fun u hu ↦
    fderiv_graphLift_comp_I_apply hφ (hγ_an u (hη₁_prop u hu).1).differentiableAt
      (hγ_half u hu) (hγY u hu)
  have hJ : ∀ u ∈ ball (0 : Fin d → ℝ) η₁,
      fderiv ℝ γ_M u (Y u) = I • fderiv ℝ γ_M u (X u) := fun u hu ↦ by
    rw [hγMX u hu, hγMY u hu]
  have hX0 : fderiv ℝ γ_M 0 (X 0) ≠ 0 := by
    rw [hγMX 0 (mem_ball_self hη₁)]
    intro h0
    have ht := congrArg euclideanTail h0
    simp only [tangLift_apply, euclideanTail_sub, euclideanTail_tailEmb, euclideanTail_smul,
      euclideanTail_single_zero, smul_zero, sub_zero, euclideanTail_zero] at ht
    exact hv'0 ht
  have hinv : ∀ u ∈ ball (0 : Fin d → ℝ) η₁,
      ∃ α β : ℝ, lieBracket X Y u = α • X u + β • Y u := fun u hu ↦
    rank1_null_bracket_mem_span hρ hφ hφ_levi
      (fun x hx ↦ ((hγ_an x (hη₁_prop x hx).1).contDiffAt (n := 2)).contDiffWithinAt)
      hγ_half (fun x hx ↦ (hγ_mem x (hη₁_prop x hx).1).1.1)
      (fun q hq ↦ ((hv'_an q hq).contDiffAt (n := 1)).contDiffWithinAt)
      hv'_ker
      (fun x hx ↦ ((hX_an x hx).contDiffAt (n := 1)).contDiffWithinAt)
      (fun x hx ↦ ((hY_an x hx).contDiffAt (n := 1)).contDiffWithinAt)
      hγX hγY hu (hη₁_prop u hu).2 (hγ_mem u (hη₁_prop u hu).1).1.2.2.1
      (fderiv_left_inv_of_comp hγ_an hproj_inv (hη₁_prop u hu).1).2.1
  obtain ⟨ε, σ, hε, hσ_an, _, hσ_img, ⟨ζ, hζ, hσ_ne⟩⟩ :=
    exists_holoCurve_of_involutive_2d hη₁
      (fun u hu ↦ ((hγM_an u hu).contDiffAt (n := 2)).contDiffWithinAt)
      (fun u hu ↦ ((hX_an u hu).contDiffAt (n := 1)).contDiffWithinAt)
      (fun u hu ↦ ((hY_an u hu).contDiffAt (n := 1)).contDiffWithinAt) hJ hX0 hinv
  have hconst := hno ε σ hε hσ_an fun t ht ↦ by
    obtain ⟨u, hu, htu⟩ := hσ_img t ht
    rw [htu]
    exact ⟨(hr_prop (γ u) (hγ_mem u (hη₁_prop u hu).1).2).2.2,
      graphDefFn_graphLift φ (γ u)⟩
  exact hσ_ne (hconst ζ hζ)

end Dim1Rank1Progress

end Complex
