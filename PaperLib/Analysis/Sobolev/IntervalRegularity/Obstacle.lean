module

public import PaperLib.Analysis.Sobolev.IntervalRegularity.Gluing

import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# One-Dimensional Unilateral Obstacle Regularity in `W^{2,∞}` and Complementarity

This module establishes the main one-dimensional unilateral obstacle regularity theorem in
`W^{2,∞}(a, b)` and its complementarity and zero-contact-measure corollaries on canonical
`TauCeti.W1p` and `TauCeti.Wkp` carriers, proved under standard Lean axioms:

1. **One-dimensional unilateral obstacle regularity in `W^{2,∞}(a, b)`**:
   for `a < b`, `k > 0`, `z ∈ L^∞(a, b)` with `|z| ≤ M` a.e., and `y ∈ H¹(a, b) = W^{1,2}(a, b)`
   whose continuous representative `ỹ` satisfies `ỹ ≤ 0` on `[a, b]` and the unilateral
   variational inequality `∫_{(a, b)} (k y' ξ' + z ξ) ≥ 0` for all `ξ ∈ H¹_0(a, b)` with
   `ξ̃ ≤ 0` on `{t ∈ (a, b) : ỹ(t) = 0}`, the function `y` lifts to an element
   `v ∈ W^{2,∞}(a, b)` with exact weak second derivative `v'' = (z / k) · 1_{ỹ < 0}` a.e.,
   `‖v''‖_{L^∞} ≤ M / k`, `k v'' = z` a.e. on `{ỹ < 0}`, and `C¹([a, b])` canonical
   representative with `(M / k)`-Lipschitz derivative.
2. **Obstacle complementarity and contact-set vanishing**:
   under the same hypotheses, the `W^{2,∞}` lift `v` satisfies the complementarity inequality
   `-k v'' + z ≤ 0` a.e. on `(a, b)`, hence `z ≤ 0` a.e. on the interior contact set
   `{t ∈ (a, b) : ỹ(t) = 0}`. Consequently, whenever `z > 0` a.e. on `{ỹ = 0}`, the contact set
   has Lebesgue measure zero and the full Euler--Lagrange equation `k v'' = z` holds a.e. on
   `(a, b)`.

## Main declarations

All four public theorems live in `namespace PaperLib.Analysis.Sobolev.IntervalRegularity`:

* `exists_two_top_of_unilateral_obstacle_vi`:
  one-dimensional unilateral obstacle `W^{2,∞}(a, b)` regularity theorem with exact formula
  `v'' = (z / k) · 1_{ỹ < 0}`, `L^∞` bound `M / k`, and `C^{1,1}([a, b])` regularity.
* `ae_neg_mul_iteratedGradient_add_le_zero_of_unilateral_obstacle_vi`:
  pointwise a.e. complementarity inequality `-k v'' + z ≤ 0` on `(a, b)`.
* `ae_le_zero_on_contact_set_of_unilateral_obstacle_vi`:
  `z ≤ 0` a.e. on the contact set `{t ∈ (a, b) : ỹ(t) = 0}`.
* `volume_contact_set_eq_zero_and_ae_eq_of_pos_on_contact_set`:
  if `0 < z` a.e. on `{ỹ = 0}`, then the contact set has measure zero and `k v'' = z` a.e. on
  `(a, b)`.

## References

* H. Brézis and G. Stampacchia, *Sur la régularité de la solution d'inéquations elliptiques*,
  Bull. Soc. Math. France **79** (1968), 153–180, DOI `10.24033/bsmf.1663`.
* G. Stampacchia, *Le problème de Dirichlet pour les équations elliptiques du second ordre à
  coefficients discontinus*, Ann. Inst. Fourier **15** (1965), 189–257, DOI `10.5802/aif.204`.
* D. Kinderlehrer and G. Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, Society for Industrial and Applied Mathematics, 2000,
  DOI `10.1137/1.9780898719451`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, DOI `10.1007/978-0-387-70914-7`.
-/

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Interval NNReal Topology

local instance instIsFiniteMeasureIooObstacle (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-! ### Section 1: Auxiliary Helpers for Unilateral Obstacle Regularity -/

section ObstacleHelpers

/-- On `(a, b)`, the canonical continuous representative of an embedded test function
`W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ p φ` agrees everywhere on `[a, b]` with `φ`. -/
private lemma intervalRepresentativeL_ofTestFunctionₗ {a b : ℝ} (hab : a < b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (t : Icc a b) :
    W1p.intervalRepresentativeL hab
        (W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ p φ) t = φ t.1 := by
  let w : C(Icc a b, ℝ) := ⟨fun s ↦ φ s.1, φ.continuous.comp continuous_subtype_val⟩
  have hw : W1p.intervalRepresentativeL hab
      (W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ p φ) = w := by
    refine (W1p.intervalRepresentativeL_eq_iff hab _ w).2 ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
        (p := p) φ,
      ae_restrict_mem measurableSet_Ioo] with x hx hxab
    change W1p.value _ x = φ (projIcc a b hab.le x)
    rw [hx, congrArg Subtype.val (projIcc_of_mem hab.le (Ioo_subset_Icc_self hxab))]
  exact DFunLike.congr_fun hw t

/-- Helper: rewrite `∫ (∂_1 θ) • w` as `∫_{(a, b)} w * θ'`. -/
private lemma obstacle_integral_lineDeriv_eq {a b : ℝ} (w : ℝ → ℝ)
    (θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∫ x, lineDeriv ℝ (θ : ℝ → ℝ) x 1 • w x ∂volume =
      ∫ x in Ioo a b, w x * deriv (θ : ℝ → ℝ) x := by
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) (w := w) θ 1]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp [mul_comm]

/-- Helper: rewrite `∫ θ • w` as `∫_{(a, b)} w * θ`. -/
private lemma obstacle_integral_smul_eq {a b : ℝ} (w : ℝ → ℝ)
    (θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∫ x, (θ : ℝ → ℝ) x • w x ∂volume = ∫ x in Ioo a b, w x * (θ : ℝ → ℝ) x := by
  rw [← setIntegral_smul_eq_integral_smul (w := w) θ]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp [mul_comm]

/-- For a function `v` continuous on `[c, d]` (`c < d`), the right averages
`δ⁻¹ ∫ c..(c + δ), v` converge to `v c` as `δ → 0⁺`. -/
private lemma tendsto_inv_mul_integral_right {c d : ℝ} (hcd : c < d) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc c d)) :
    Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ s in c..(c + δ), v s) (𝓝[>] 0) (𝓝 (v c)) := by
  obtain ⟨H, -, hHderiv, hHinc⟩ := TauCeti.intervalIntegral.exists_continuous_primitive_Icc hv
  have hslope : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (H (c + δ) - H c)) (𝓝[>] 0) (𝓝 (v c)) := by
    simpa only [slope_def_field, div_eq_inv_mul, smul_eq_mul, vadd_eq_add, add_comm] using
      (hHderiv c (left_mem_Icc.2 hcd.le)).tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hcd)] with δ hδ
  have hcdδ : c + δ ∈ Icc c d := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  rw [hHinc c (left_mem_Icc.2 hcd.le) (c + δ) hcdδ]

/-- For a function `v` continuous on `[c, d]` (`c < d`), the left averages
`δ⁻¹ ∫ (d - δ)..d, v` converge to `v d` as `δ → 0⁺`. -/
private lemma tendsto_inv_mul_integral_left {c d : ℝ} (hcd : c < d) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc c d)) :
    Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ s in (d - δ)..d, v s) (𝓝[>] 0) (𝓝 (v d)) := by
  obtain ⟨H, -, hHderiv, hHinc⟩ := TauCeti.intervalIntegral.exists_continuous_primitive_Icc hv
  have hslope : Tendsto (fun δ : ℝ ↦ (-δ)⁻¹ * (H (d + (-δ)) - H d)) (𝓝[>] 0) (𝓝 (v d)) := by
    have hL := (hHderiv d (right_mem_Icc.2 hcd.le)).tendsto_slope_zero_left
    have hneg : Tendsto (fun δ : ℝ ↦ -δ) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        exact neg_lt_zero.2 hδ
    simpa only [Function.comp_def, slope_def_field, div_eq_inv_mul, smul_eq_mul, vadd_eq_add,
      add_comm] using hL.comp hneg
  refine hslope.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hcd)] with δ hδ
  have hddδ : d - δ ∈ Icc c d := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  rw [show d + -δ = d - δ from sub_eq_add_neg d δ, ← neg_sub (H d) (H (d - δ)),
    inv_neg, neg_mul_neg, hHinc (d - δ) hddδ d (right_mem_Icc.2 hcd.le)]

/-- On a maximal open component `(c, d)` of `{t ∈ (a, b) : ỹ(t) < 0}`, a unilateral obstacle VI
solution `y ∈ W^{1,2}(a, b)` satisfies the weak elliptic equation on `(c, d)`. -/
private lemma obstacle_weak_elliptic_on_component {a b k c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hdb : d ≤ b) {z : ℝ → ℝ}
    {y : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hneg : ∀ x ∈ Ioo c d, W1p.intervalRepresentativeL hab y (projIcc a b hab.le x) < 0)
    (hvi : ∀ ξ ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∀ t : Icc a b, t.1 ∈ Ioo a b → W1p.intervalRepresentativeL hab y t = 0 →
        W1p.intervalRepresentativeL hab ξ t ≤ 0) →
      0 ≤ ∫ x in Ioo a b, (k * W1p.gradient y x * W1p.gradient ξ x + z x * W1p.value ξ x))
    (θ : 𝓓((⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∫ x in Ioo c d,
        (k * W1p.gradient
            (W1p.restrictL (show (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from
              Ioo_subset_Ioo hac hdb) y) x * deriv (θ : ℝ → ℝ) x +
          z x * θ x) = 0 := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let Ωcd : Opens ℝ := ⟨Ioo c d, isOpen_Ioo⟩
  have hsub : Ωcd ≤ Ω := Ioo_subset_Ioo hac hdb
  let θbar : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ θ
  have hθbar_coe : (θbar : ℝ → ℝ) = θ := by
    have hle : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) ≤ Ω := hsub
    simp [θbar, TestFunction.monoCLM_apply, hle]
  have hsign : ∀ (s : ℝ), ∀ t : Icc a b, t.1 ∈ Ioo a b →
      W1p.intervalRepresentativeL hab y t = 0 →
      W1p.intervalRepresentativeL hab (W1p.ofTestFunctionₗ volume Ω 2 (s • θbar)) t ≤ 0 := by
    intro s t _ hy0
    rw [intervalRepresentativeL_ofTestFunctionₗ hab]
    have hnot : t.1 ∉ Ioo c d := fun htcd ↦ by
      have hlt := hneg t.1 htcd
      rw [projIcc_of_mem hab.le t.2] at hlt
      exact hlt.ne hy0
    have hzero : (θ : ℝ → ℝ) t.1 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (θ.tsupport_subset hm)
    have hsval : ((s • θbar : 𝓓(Ω, ℝ)) : ℝ → ℝ) t.1 = s * (θ : ℝ → ℝ) t.1 := by
      change s * (θbar : ℝ → ℝ) t.1 = s * (θ : ℝ → ℝ) t.1
      rw [hθbar_coe]
    rw [hsval, hzero, mul_zero]
  have hpair_eq : ∀ (s : ℝ),
      ∫ x in Ioo a b,
          (k * W1p.gradient y x * W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (s • θbar)) x +
            z x * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 (s • θbar)) x) =
        s * ∫ x in Ioo c d,
          (k * W1p.gradient (W1p.restrictL hsub y) x * deriv (θ : ℝ → ℝ) x + z x * θ x) := by
    intro s
    have h1 : (fun x ↦ k * W1p.gradient y x *
          W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (s • θbar)) x +
          z x * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 (s • θbar)) x)
        =ᵐ[volume.restrict (Ioo a b)]
        (Ioo c d).indicator (fun x ↦
          s * (k * W1p.gradient y x * deriv (θ : ℝ → ℝ) x + z x * (θ : ℝ → ℝ) x)) := by
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) (s • θbar),
        gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 (s • θbar)] with x hv hg
      rw [W1p.gradient_ofTestFunctionₗ] at *
      have hcoe_s : ((s • θbar : 𝓓(Ω, ℝ)) : ℝ → ℝ) = fun r ↦ s * (θ : ℝ → ℝ) r := by
        ext r; change s * (θbar : ℝ → ℝ) r = s * (θ : ℝ → ℝ) r; rw [hθbar_coe]
      have hderiv_s : deriv ((s • θbar : 𝓓(Ω, ℝ)) : ℝ → ℝ) x = s * deriv (θ : ℝ → ℝ) x := by
        rw [hcoe_s, deriv_const_mul_field]
      rw [hv, hg, gradient_eq_deriv', hderiv_s, hcoe_s]
      by_cases hxcd : x ∈ Ioo c d
      · rw [indicator_of_mem hxcd]; ring
      · rw [indicator_of_notMem hxcd]
        have hθ0 : (θ : ℝ → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hxcd (θ.tsupport_subset hm)
        have hdθ0 : deriv (θ : ℝ → ℝ) x = 0 := by
          have := fderiv_of_notMem_tsupport ℝ (f := (θ : ℝ → ℝ))
            fun hm ↦ hxcd (θ.tsupport_subset hm)
          rw [← fderiv_apply_one_eq_deriv, this, zero_apply]
        dsimp only
        rw [hθ0, hdθ0]; ring
    rw [integral_congr_ae h1, MeasureTheory.integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo hac hdb),
      MeasureTheory.integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae hsub y] with x hx
    rw [hx]
  have hpos := hvi _ (W1p.ofTestFunctionₗ_mem_w1p0Submodule ((1 : ℝ) • θbar)) (hsign 1)
  have hneg' := hvi _ (W1p.ofTestFunctionₗ_mem_w1p0Submodule ((-1 : ℝ) • θbar)) (hsign (-1))
  rw [hpair_eq 1, one_mul] at hpos
  rw [hpair_eq (-1)] at hneg'
  linarith

/-- Testing the unilateral VI against the negated tent `-W1p0.tent` centered at `p ∈ (a, b)`
yields `0 ≤ -k * δ⁻¹ * ∫_{p - δ}^p y' + k * δ⁻¹ * ∫_p^{p + δ} y' + 2 * M * δ`. -/
private lemma obstacle_neg_tent_ineq {a b k M p δ : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hL : a ≤ p - δ) (hR : p + δ ≤ b)
    {z : ℝ → ℝ} (hz : MemLp z ⊤ (volume.restrict (Ioo a b)))
    (hz_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), |z x| ≤ M)
    {y : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hvi : ∀ ξ ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∀ t : Icc a b, t.1 ∈ Ioo a b → W1p.intervalRepresentativeL hab y t = 0 →
        W1p.intervalRepresentativeL hab ξ t ≤ 0) →
      0 ≤ ∫ x in Ioo a b, (k * W1p.gradient y x * W1p.gradient ξ x + z x * W1p.value ξ x)) :
    0 ≤ -k * (δ⁻¹ * ∫ x in (p - δ)..p, W1p.gradient y x) +
      k * (δ⁻¹ * ∫ x in p..(p + δ), W1p.gradient y x) + 2 * M * δ := by
  let T := W1p0.tent (a := a) (b := b) (c := p) (p := 2) ENNReal.ofNat_ne_top hδ hL hR
  let ξ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := -T.1
  have hξ_mem : ξ ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Submodule.neg_mem _ T.2
  have hξ_nonpos : ∀ t : Icc a b, t.1 ∈ Ioo a b →
      W1p.intervalRepresentativeL hab y t = 0 → W1p.intervalRepresentativeL hab ξ t ≤ 0 := by
    intro t _ _
    change W1p.intervalRepresentativeL hab (-T.1) t ≤ 0
    rw [map_neg, ContinuousMap.neg_apply, neg_nonpos]
    exact W1p0.intervalRepresentativeL_tent_nonneg ENNReal.ofNat_ne_top hδ hL hR t
  have hvi_ξ := hvi ξ hξ_mem hξ_nonpos
  have h1int : IntegrableOn (fun x ↦ k * W1p.gradient y x * W1p.gradient ξ x) (Ioo a b) volume :=
    ((Lp.memLp (W1p.gradient y)).const_mul k).integrable_mul (Lp.memLp (W1p.gradient ξ))
  have h2int : IntegrableOn (fun x ↦ z x * W1p.value ξ x) (Ioo a b) volume :=
    (hz.mono_exponent (p := 2) le_top).integrable_mul (Lp.memLp (W1p.value ξ))
  rw [integral_add h1int h2int] at hvi_ξ
  have hgrad_ξ : (W1p.gradient ξ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ -W1p.gradient T.1 x := by
    have h : W1p.gradient ξ = -W1p.gradient T.1 := by
      change W1p.gradient (-T.1) = -W1p.gradient T.1
      rw [← W1p.gradientL_apply, map_neg, W1p.gradientL_apply]
    rw [h]; exact Lp.coeFn_neg (W1p.gradient T.1)
  have hval_ξ : (W1p.value ξ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ -W1p.value T.1 x := by
    have h : W1p.value ξ = -W1p.value T.1 := by
      change W1p.value (-T.1) = -W1p.value T.1
      rw [← W1p.valueL_apply, map_neg, W1p.valueL_apply]
    rw [h]; exact Lp.coeFn_neg (W1p.value T.1)
  have hterm1 : ∫ x in Ioo a b, k * W1p.gradient y x * W1p.gradient ξ x =
      -k * (δ⁻¹ * ∫ x in (p - δ)..p, W1p.gradient y x) +
        k * (δ⁻¹ * ∫ x in p..(p + δ), W1p.gradient y x) := by
    have hrew : (fun x ↦ k * W1p.gradient y x * W1p.gradient ξ x)
        =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ (-k) * (W1p.gradient y x * W1p.gradient T.1 x) := by
      filter_upwards [hgrad_ξ] with x hx; rw [hx]; ring
    have hg_sub : IntegrableOn (W1p.gradient y : ℝ → ℝ) (Ioo (p - δ) (p + δ)) volume :=
      IntegrableOn.mono_set ((Lp.memLp (W1p.gradient y)).integrable one_le_two)
        (Ioo_subset_Ioo hL hR)
    rw [integral_congr_ae hrew, MeasureTheory.integral_const_mul,
      W1p0.setIntegral_mul_gradient_tent (p := 2) ENNReal.ofNat_ne_top hδ hL hR hg_sub]
    ring
  have hterm2_abs : |∫ x in Ioo a b, z x * W1p.value ξ x| ≤ 2 * M * δ := by
    have hrew : (fun x ↦ z x * W1p.value ξ x) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ -(z x * W1p.value T.1 x) := by
      filter_upwards [hval_ξ] with x hx; rw [hx]; ring
    rw [integral_congr_ae hrew, MeasureTheory.integral_neg, abs_neg]
    exact W1p0.abs_setIntegral_mul_value_tent_le (p := 2) ENNReal.ofNat_ne_top hδ hL hR hM
      hz_bound
  have hterm2_le : ∫ x in Ioo a b, z x * W1p.value ξ x ≤ 2 * M * δ :=
    (le_abs_self _).trans hterm2_abs
  linarith

/-- On a maximal component `(c, d)` of `{ỹ < 0}` with interior left endpoint `a < c`, the
continuous derivative `v` of `y|_{(c, d)}` vanishes at `c`. -/
private lemma obstacle_deriv_eq_zero_at_left_endpoint {a b k M c d : ℝ} (hab : a < b) (hk : 0 < k)
    (hM : 0 ≤ M) (hac : a < c) (hcd : c < d) (hdb : d ≤ b)
    {z : ℝ → ℝ} (hz : MemLp z ⊤ (volume.restrict (Ioo a b)))
    (hz_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), |z x| ≤ M)
    {y : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hnonpos : ∀ t : Icc a b, W1p.intervalRepresentativeL hab y t ≤ 0)
    (hyc : W1p.intervalRepresentativeL hab y ⟨c, hac.le, hcd.le.trans hdb⟩ = 0)
    (hneg : ∀ x ∈ Ioo c d, W1p.intervalRepresentativeL hab y (projIcc a b hab.le x) < 0)
    (hvi : ∀ ξ ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∀ t : Icc a b, t.1 ∈ Ioo a b → W1p.intervalRepresentativeL hab y t = 0 →
        W1p.intervalRepresentativeL hab ξ t ≤ 0) →
      0 ≤ ∫ x in Ioo a b, (k * W1p.gradient y x * W1p.gradient ξ x + z x * W1p.value ξ x))
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc c d))
    (hv_ae : (W1p.gradient y : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c d)] v) :
    v c = 0 := by
  have hle : v c ≤ 0 := by
    refine le_of_tendsto (tendsto_inv_mul_integral_right hcd hv_cont) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hcd)] with δ hδ
    have hcdδ_Ioo : c + δ ∈ Ioo c d := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    have hcdδ_Icc : c + δ ∈ Icc a b := ⟨by linarith [hac, hδ.1], by linarith [hδ.2, hdb]⟩
    have hint : ∫ s in c..(c + δ), v s = ∫ s in c..(c + δ), W1p.gradient y s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hv_ae] with s hs hsI
      rw [uIoc_of_le (by linarith [hδ.1] : c ≤ c + δ)] at hsI
      exact (hs ⟨hsI.1, hsI.2.trans_lt (by linarith [hδ.2])⟩).symm
    rw [hint, W1p.integral_gradient_eq_intervalRepresentativeL_sub hab y
      ⟨c, hac.le, hcd.le.trans hdb⟩ ⟨c + δ, hcdδ_Icc⟩, hyc, sub_zero]
    have hlt := hneg (c + δ) hcdδ_Ioo
    rw [projIcc_of_mem hab.le hcdδ_Icc] at hlt
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hδ.1.le) hlt.le
  have hge : 0 ≤ v c := by
    have hlim : Tendsto (fun δ : ℝ ↦ k * (δ⁻¹ * ∫ s in c..(c + δ), v s) + 2 * M * δ)
        (𝓝[>] 0) (𝓝 (k * v c)) := by
      have h1 := (tendsto_inv_mul_integral_right hcd hv_cont).const_mul k
      have h2 : Tendsto (fun δ : ℝ ↦ 2 * M * δ) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
        simpa only [mul_zero, id_eq] using
          ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul (2 * M))
      simpa only [add_zero] using h1.add h2
    have hkv_ge : 0 ≤ k * v c := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hac) (sub_pos.2 hcd))] with δ hδ
      have hL : a ≤ c - δ := by linarith [(lt_min_iff.1 hδ.2).1]
      have hR : c + δ ≤ b := by linarith [(lt_min_iff.1 hδ.2).2, hdb]
      have hineq := obstacle_neg_tent_ineq hab hM hδ.1 hL hR hz hz_bound hvi
      have hleft_nonpos : -k * (δ⁻¹ * ∫ s in (c - δ)..c, W1p.gradient y s) ≤ 0 := by
        have hcm_Icc : c - δ ∈ Icc a b := ⟨hL, by linarith [hδ.1, hcd, hdb]⟩
        rw [W1p.integral_gradient_eq_intervalRepresentativeL_sub hab y
          ⟨c - δ, hcm_Icc⟩ ⟨c, hac.le, hcd.le.trans hdb⟩, hyc, zero_sub]
        have h1 : 0 ≤ k * δ⁻¹ := mul_nonneg hk.le (inv_nonneg.2 hδ.1.le)
        have h2 : W1p.intervalRepresentativeL hab y ⟨c - δ, hcm_Icc⟩ ≤ 0 := hnonpos _
        nlinarith
      have hright_eq : ∫ s in c..(c + δ), W1p.gradient y s = ∫ s in c..(c + δ), v s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hv_ae] with s hs hsI
        rw [uIoc_of_le (by linarith [hδ.1] : c ≤ c + δ)] at hsI
        exact hs ⟨hsI.1, hsI.2.trans_lt (by linarith [(lt_min_iff.1 hδ.2).2])⟩
      rw [hright_eq] at hineq
      linarith
    exact nonneg_of_mul_nonneg_right hkv_ge hk
  exact le_antisymm hle hge

/-- On a maximal component `(c, d)` of `{ỹ < 0}` with interior right endpoint `d < b`, the
continuous derivative `v` of `y|_{(c, d)}` vanishes at `d`. -/
private lemma obstacle_deriv_eq_zero_at_right_endpoint {a b k M c d : ℝ} (hab : a < b) (hk : 0 < k)
    (hM : 0 ≤ M) (hac : a ≤ c) (hcd : c < d) (hdb : d < b)
    {z : ℝ → ℝ} (hz : MemLp z ⊤ (volume.restrict (Ioo a b)))
    (hz_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), |z x| ≤ M)
    {y : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hnonpos : ∀ t : Icc a b, W1p.intervalRepresentativeL hab y t ≤ 0)
    (hyd : W1p.intervalRepresentativeL hab y ⟨d, hac.trans hcd.le, hdb.le⟩ = 0)
    (hneg : ∀ x ∈ Ioo c d, W1p.intervalRepresentativeL hab y (projIcc a b hab.le x) < 0)
    (hvi : ∀ ξ ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∀ t : Icc a b, t.1 ∈ Ioo a b → W1p.intervalRepresentativeL hab y t = 0 →
        W1p.intervalRepresentativeL hab ξ t ≤ 0) →
      0 ≤ ∫ x in Ioo a b, (k * W1p.gradient y x * W1p.gradient ξ x + z x * W1p.value ξ x))
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc c d))
    (hv_ae : (W1p.gradient y : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c d)] v) :
    v d = 0 := by
  have hge : 0 ≤ v d := by
    refine ge_of_tendsto (tendsto_inv_mul_integral_left hcd hv_cont) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hcd)] with δ hδ
    have hdm_Ioo : d - δ ∈ Ioo c d := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    have hdm_Icc : d - δ ∈ Icc a b := ⟨by linarith [hac, hδ.2], by linarith [hδ.1, hdb]⟩
    have hint : ∫ s in (d - δ)..d, v s = ∫ s in (d - δ)..d, W1p.gradient y s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hv_ae, volume.ae_ne d]
        with s hs hsd hsI
      rw [uIoc_of_le (by linarith [hδ.1])] at hsI
      exact (hs ⟨(by linarith [hδ.2] : c < d - δ).trans hsI.1, lt_of_le_of_ne hsI.2 hsd⟩).symm
    rw [hint, W1p.integral_gradient_eq_intervalRepresentativeL_sub hab y
      ⟨d - δ, hdm_Icc⟩ ⟨d, hac.trans hcd.le, hdb.le⟩, hyd, zero_sub]
    have hlt := hneg (d - δ) hdm_Ioo
    rw [projIcc_of_mem hab.le hdm_Icc] at hlt
    exact mul_nonneg (inv_nonneg.2 hδ.1.le) (neg_nonneg.2 hlt.le)
  have hle : v d ≤ 0 := by
    have hlim : Tendsto (fun δ : ℝ ↦ -k * (δ⁻¹ * ∫ s in (d - δ)..d, v s) + 2 * M * δ)
        (𝓝[>] 0) (𝓝 (-k * v d)) := by
      have h1 := (tendsto_inv_mul_integral_left hcd hv_cont).const_mul (-k)
      have h2 : Tendsto (fun δ : ℝ ↦ 2 * M * δ) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
        simpa only [mul_zero, id_eq] using
          ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul (2 * M))
      simpa only [add_zero] using h1.add h2
    have hkv_ge : 0 ≤ -k * v d := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hcd) (sub_pos.2 hdb))] with δ hδ
      have hL : a ≤ d - δ := by linarith [(lt_min_iff.1 hδ.2).1, hac]
      have hR : d + δ ≤ b := by linarith [(lt_min_iff.1 hδ.2).2]
      have hineq := obstacle_neg_tent_ineq hab hM hδ.1 hL hR hz hz_bound hvi
      have hright_nonpos : k * (δ⁻¹ * ∫ s in d..(d + δ), W1p.gradient y s) ≤ 0 := by
        have hdp_Icc : d + δ ∈ Icc a b := ⟨by linarith [hac, hcd, hδ.1], hR⟩
        rw [W1p.integral_gradient_eq_intervalRepresentativeL_sub hab y
          ⟨d, hac.trans hcd.le, hdb.le⟩ ⟨d + δ, hdp_Icc⟩, hyd, sub_zero]
        have h1 : 0 ≤ k * δ⁻¹ := mul_nonneg hk.le (inv_nonneg.2 hδ.1.le)
        have h2 : W1p.intervalRepresentativeL hab y ⟨d + δ, hdp_Icc⟩ ≤ 0 := hnonpos _
        nlinarith
      have hleft_eq : ∫ s in (d - δ)..d, W1p.gradient y s = ∫ s in (d - δ)..d, v s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hv_ae, volume.ae_ne d]
          with s hs hsd hsI
        rw [uIoc_of_le (by linarith [hδ.1])] at hsI
        exact hs ⟨(by linarith [(lt_min_iff.1 hδ.2).1] : c < d - δ).trans hsI.1,
          lt_of_le_of_ne hsI.2 hsd⟩
      rw [hleft_eq] at hineq
      linarith
    have hpos : 0 ≤ k * (-v d) := by linarith
    have hneg_ge : 0 ≤ -v d := nonneg_of_mul_nonneg_right hpos hk
    linarith
  exact le_antisymm hle hge

/-- On each maximal component `(c, d)` of `{t ∈ (a, b) : ỹ(t) < 0}`, integration by parts against
any global test function `θ ∈ C_c^∞(a, b)` has zero boundary terms, leaving
`∫ c..d, y' * θ' = -∫ c..d, (z / k) * θ`. -/
private lemma obstacle_component_ibp {a b k M : ℝ} (hab : a < b) (hk : 0 < k) (hM : 0 ≤ M)
    {z : ℝ → ℝ} (hz : MemLp z ⊤ (volume.restrict (Ioo a b)))
    (hz_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), |z x| ≤ M)
    {y : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hnonpos : ∀ t : Icc a b, W1p.intervalRepresentativeL hab y t ≤ 0)
    (hvi : ∀ ξ ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∀ t : Icc a b, t.1 ∈ Ioo a b → W1p.intervalRepresentativeL hab y t = 0 →
        W1p.intervalRepresentativeL hab ξ t ≤ 0) →
      0 ≤ ∫ x in Ioo a b, (k * W1p.gradient y x * W1p.gradient ξ x + z x * W1p.value ξ x))
    {p : ℝ × ℝ}
    (hp : p ∈ openIntervalComponents
      {t ∈ Ioo a b | W1p.intervalRepresentativeL hab y (projIcc a b hab.le t) < 0})
    (θ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∫ x in p.1..p.2, W1p.gradient y x * deriv (θ : ℝ → ℝ) x =
      -∫ x in p.1..p.2, (z x / k) * θ x := by
  let U : Set ℝ := {t ∈ Ioo a b | W1p.intervalRepresentativeL hab y (projIcc a b hab.le t) < 0}
  have hUsub : U ⊆ Ioo a b := fun _ ht ↦ ht.1
  obtain ⟨hac, hcd, hdb, hleft_bd, hright_bd⟩ := openIntervalComponents_subset_Icc hUsub hp
  have hneg : ∀ x ∈ Ioo p.1 p.2, W1p.intervalRepresentativeL hab y (projIcc a b hab.le x) < 0 :=
    fun x hx ↦ ((mem_openIntervalComponents_iff.1 hp).2.1 hx).2
  have hsub : (⟨Ioo p.1 p.2, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ :=
    Ioo_subset_Ioo hac hdb
  let u := W1p.restrictL hsub y
  have hz_cd : MemLp z ⊤ (volume.restrict (Ioo p.1 p.2)) :=
    hz.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl)
  have hell : ∀ φ : 𝓓((⟨Ioo p.1 p.2, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ∫ x in Ioo p.1 p.2, (k * W1p.gradient u x * deriv (φ : ℝ → ℝ) x + z x * φ x) = 0 :=
    obstacle_weak_elliptic_on_component hab hac hdb hneg hvi
  obtain ⟨vcd, -, hvcd_grad, hkvcd_ae, -, hvcd_C1, -, -⟩ :=
    Wkp.exists_two_top_of_weak_elliptic_Ioo hcd hk hz_cd hell
  set V : ℝ → ℝ :=
    derivWithin (fun s ↦ W1p.intervalRepresentativeL hcd u (projIcc p.1 p.2 hcd.le s))
      (Icc p.1 p.2)
  have hV_cont : ContinuousOn V (Icc p.1 p.2) :=
    (hvcd_C1.derivWithin (m := 0) (uniqueDiffOn_Icc hcd) (by simp)).continuousOn
  have hV_ae_u : (W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo p.1 p.2)] V := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).2
        ((W1p.ae_hasDerivAt_intervalRepresentativeL hcd u).mono fun x hx hxIoo ↦
          hx (uIoc_of_le hcd.le ▸ Ioo_subset_Ioc_self hxIoo)),
      ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    have hdx : V x = W1p.gradient u x := by
      dsimp only [V]
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hxIoo.1 hxIoo.2)]
      exact hx.deriv
    exact hdx.symm
  have hV_ae_y : (W1p.gradient y : ℝ → ℝ) =ᵐ[volume.restrict (Ioo p.1 p.2)] V :=
    (W1p.gradient_restrictL_ae hsub y).symm.trans hV_ae_u
  have hθV_left : (θ : ℝ → ℝ) p.1 * V p.1 = 0 := by
    rcases eq_or_lt_of_le hac with hEq | hlt
    · have h0 : (θ : ℝ → ℝ) p.1 = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ (θ.tsupport_subset hm).1.ne hEq
      rw [h0, zero_mul]
    · have hbd := hleft_bd hlt
      have hyc : W1p.intervalRepresentativeL hab y ⟨p.1, hac, hcd.le.trans hdb⟩ = 0 := by
        have hle0 := hnonpos ⟨p.1, hac, hcd.le.trans hdb⟩
        have hge0 : ¬ W1p.intervalRepresentativeL hab y ⟨p.1, hac, hcd.le.trans hdb⟩ < 0 := by
          intro hlt0
          refine hbd.2 ⟨hbd.1, ?_⟩
          rwa [projIcc_of_mem hab.le ⟨hac, hcd.le.trans hdb⟩]
        linarith
      have hVc := obstacle_deriv_eq_zero_at_left_endpoint hab hk hM hlt hcd hdb hz hz_bound
        hnonpos hyc hneg hvi hV_cont hV_ae_y
      rw [hVc, mul_zero]
  have hθV_right : (θ : ℝ → ℝ) p.2 * V p.2 = 0 := by
    rcases eq_or_lt_of_le hdb with hEq | hlt
    · have h0 : (θ : ℝ → ℝ) p.2 = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ (θ.tsupport_subset hm).2.ne hEq
      rw [h0, zero_mul]
    · have hbd := hright_bd hlt
      have hyd : W1p.intervalRepresentativeL hab y ⟨p.2, hac.trans hcd.le, hdb⟩ = 0 := by
        have hle0 := hnonpos ⟨p.2, hac.trans hcd.le, hdb⟩
        have hge0 : ¬ W1p.intervalRepresentativeL hab y ⟨p.2, hac.trans hcd.le, hdb⟩ < 0 := by
          intro hlt0
          refine hbd.2 ⟨hbd.1, ?_⟩
          rwa [projIcc_of_mem hab.le ⟨hac.trans hcd.le, hdb⟩]
        linarith
      have hVd := obstacle_deriv_eq_zero_at_right_endpoint hab hk hM hac hcd hlt hz hz_bound
        hnonpos hyd hneg hvi hV_cont hV_ae_y
      rw [hVd, mul_zero]
  have hzk_int : IntegrableOn (fun x ↦ z x / k) (Ioo p.1 p.2) volume := by
    have hzk : MemLp (fun x ↦ z x / k) ⊤ (volume.restrict (Ioo p.1 p.2)) := by
      simpa only [div_eq_inv_mul] using hz_cd.const_mul k⁻¹
    exact hzk.integrable le_top
  have hw_V : HasWeakLineDerivOn volume ⟨Ioo p.1 p.2, isOpen_Ioo⟩ V (fun x ↦ z x / k) 1 := by
    refine ((Wkp.hasWeakLineDerivOn_gradient_lowerOrder vcd).congr_ae
      (hvcd_grad.trans hV_ae_u)).congr_ae_deriv ?_
    filter_upwards [hkvcd_ae] with x hx
    exact (eq_div_iff hk.ne').mpr (by linarith)
  have hibp := hw_V.integral_deriv_smul_eq_sub hzk_int hV_cont EventuallyEq.rfl hcd.le
    (θ.contDiff.of_le (by simp))
  simp only [smul_eq_mul, hθV_right, hθV_left, sub_self, zero_sub] at hibp
  have hlhs : ∫ x in p.1..p.2, W1p.gradient y x * deriv (θ : ℝ → ℝ) x =
      ∫ x in p.1..p.2, deriv (θ : ℝ → ℝ) x * V x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hV_ae_y, volume.ae_ne p.2]
      with x hx hxp2 hxI
    rw [uIoc_of_le hcd.le] at hxI
    rw [hx ⟨hxI.1, lt_of_le_of_ne hxI.2 hxp2⟩, mul_comm]
  have hrhs : ∫ x in p.1..p.2, (z x / k) * (θ : ℝ → ℝ) x =
      ∫ x in p.1..p.2, (θ : ℝ → ℝ) x * (z x / k) :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hlhs, hrhs, hibp]

end ObstacleHelpers

/-! ### Section 2: One-Dimensional Unilateral Obstacle Regularity in `W^{2,∞}` -/

section UnilateralObstacleRegularity

namespace PaperLib.Analysis.Sobolev.IntervalRegularity

/-- **One-dimensional unilateral obstacle regularity in `W^{2,∞}(a, b)`.**
Let `a < b`, `k > 0`, `M : ℝ`, and `z ∈ L^∞(a, b)` with `|z| ≤ M` a.e. Suppose `y ∈ W^{1,2}(a, b)`
has nonpositive continuous representative `ỹ ≤ 0` on `[a, b]` and satisfies the unilateral
variational inequality
`0 ≤ ∫ x in Ioo a b, (k * y' x * ξ' x + z x * ξ x)`
for every `ξ ∈ W^{1,2}_0(a, b)` whose continuous representative satisfies `ξ̃(t) ≤ 0` at every
interior contact point `t ∈ (a, b)` with `ỹ(t) = 0`. Then `y` lifts to an element
`v ∈ W^{2,∞}(a, b)` satisfying:
1. `Wkp.value 2 v =ᵐ W1p.value y` and `W1p.gradient (Wkp.lowerOrder 1 v) =ᵐ W1p.gradient y`;
2. exact weak second derivative
   `v''(x)(1) = {t ∈ Ioo a b | ỹ(t) < 0}.indicator (fun s ↦ z s / k) x` a.e. on `(a, b)`
   (in particular `k * v''(x)(1) = z x` a.e. on `{t ∈ (a, b) | ỹ(t) < 0}`);
3. `‖Wkp.iteratedGradient 1 v‖ ≤ M / k`;
4. the canonical continuous representative of `y` belongs to `C¹([a, b])` with
   `(M / k)`-Lipschitz derivative agreeing a.e. with `W1p.gradient y`. -/
public theorem exists_two_top_of_unilateral_obstacle_vi {a b k M : ℝ} (hab : a < b) (hk : 0 < k)
    {z : ℝ → ℝ} (hz : MemLp z ⊤ (volume.restrict (Ioo a b)))
    (hz_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), |z x| ≤ M)
    {y : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hnonpos : ∀ t : Icc a b, W1p.intervalRepresentativeL hab y t ≤ 0)
    (hvi : ∀ ξ ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∀ t : Icc a b, t.1 ∈ Ioo a b → W1p.intervalRepresentativeL hab y t = 0 →
        W1p.intervalRepresentativeL hab ξ t ≤ 0) →
      0 ≤ ∫ x in Ioo a b, (k * W1p.gradient y x * W1p.gradient ξ x + z x * W1p.value ξ x)) :
    ∃ v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ 2,
      Wkp.value 2 v =ᵐ[volume.restrict (Ioo a b)] W1p.value y ∧
      (W1p.gradient (Wkp.lowerOrder 1 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        W1p.gradient y ∧
      ‖Wkp.iteratedGradient 1 v‖ ≤ M / k ∧
      (∀ᵐ x ∂volume.restrict (Ioo a b),
        Wkp.iteratedGradient 1 v x 1 =
          {t ∈ Ioo a b | W1p.intervalRepresentativeL hab y (projIcc a b hab.le t) < 0}.indicator
            (fun s ↦ z s / k) x) ∧
      (∀ᵐ x ∂volume.restrict (Ioo a b),
        W1p.intervalRepresentativeL hab y (projIcc a b hab.le x) < 0 →
          k * Wkp.iteratedGradient 1 v x 1 = z x) ∧
      ContDiffOn ℝ 1
        (fun s ↦ W1p.intervalRepresentativeL hab y (projIcc a b hab.le s)) (Icc a b) ∧
      LipschitzOnWith (M / k).toNNReal
        (derivWithin (fun s ↦ W1p.intervalRepresentativeL hab y (projIcc a b hab.le s))
          (Icc a b)) (Icc a b) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hM : 0 ≤ M := by
    have hne : (ae (volume.restrict (Ioo a b))).NeBot :=
      ae_restrict_neBot.2
        (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne')
    obtain ⟨x, hx⟩ := hz_bound.exists
    exact (abs_nonneg (z x)).trans hx
  let F : ℝ → ℝ := fun t ↦ W1p.intervalRepresentativeL hab y (projIcc a b hab.le t)
  have hFcont : Continuous F :=
    (W1p.intervalRepresentativeL hab y).continuous.comp continuous_projIcc
  let U : Set ℝ := {t ∈ Ioo a b | F t < 0}
  have hUopen : IsOpen U := isOpen_Ioo.inter (isOpen_lt hFcont continuous_const)
  have hUsub : U ⊆ Ioo a b := fun _ ht ↦ ht.1
  have hgrad_zero_off_U : ∀ᵐ x ∂volume.restrict (Ioo a b), x ∉ U → W1p.gradient y x = 0 := by
    filter_upwards [W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top y 0,
      W1p.value_ae_eq_intervalRepresentativeL hab y,
      ae_restrict_mem measurableSet_Ioo] with x hstamp hval hxab hxnotU
    have hF0 : F x = 0 := by
      have hle : F x ≤ 0 := hnonpos (projIcc a b hab.le x)
      have hge : ¬ F x < 0 := fun hlt ↦ hxnotU ⟨hxab, hlt⟩
      linarith
    exact hstamp (hval.trans hF0)
  let g : ℝ → ℝ := U.indicator (fun s ↦ z s / k)
  have hg_memLp : MemLp g ⊤ (volume.restrict (Ioo a b)) := by
    have hzk : MemLp (fun s ↦ z s / k) ⊤ (volume.restrict (Ioo a b)) := by
      simpa only [div_eq_inv_mul] using hz.const_mul k⁻¹
    exact hzk.indicator hUopen.measurableSet.nullMeasurableSet
  have hg_ae_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), |g x| ≤ M / k := by
    filter_upwards [hz_bound] with x hx
    dsimp only [g]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, abs_div, abs_of_pos hk]
      exact div_le_div_of_nonneg_right hx hk.le
    · rw [indicator_of_notMem hxU, abs_zero]
      exact div_nonneg hM hk.le
  have hweak_id : ∀ θ : 𝓓(Ω, ℝ),
      ∫ x in Ioo a b, W1p.gradient y x * deriv (θ : ℝ → ℝ) x =
        -∫ x in Ioo a b, g x * θ x := fun θ ↦ by
    have hgdθ_int : IntegrableOn (fun x ↦ W1p.gradient y x * deriv (θ : ℝ → ℝ) x)
        (Ioo a b) volume := by
      have hc : Continuous (deriv (θ : ℝ → ℝ)) :=
        (θ.contDiff.of_le (by simp)).continuous_deriv le_rfl
      obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support θ.hasCompactSupport.deriv
      have hgu_int : IntegrableOn (W1p.gradient y : ℝ → ℝ) (Ioo a b) volume :=
        (Lp.memLp (W1p.gradient y)).integrable one_le_two
      refine (hgu_int.norm.const_mul (max B 0)).mono'
        ((Lp.aestronglyMeasurable (W1p.gradient y)).mul hc.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((by simpa [Real.norm_eq_abs] using hB x : ‖deriv (θ : ℝ → ℝ) x‖ ≤ B).trans
          (le_max_left B 0))
        (norm_nonneg _)
    have hzkθ_int : IntegrableOn (fun x ↦ (z x / k) * (θ : ℝ → ℝ) x) (Ioo a b) volume := by
      have hzk : MemLp (fun s ↦ z s / k) ⊤ (volume.restrict (Ioo a b)) := by
        simpa only [div_eq_inv_mul] using hz.const_mul k⁻¹
      exact hzk.integrable_mul (memLp_testFunction (mu := volume) (Omega := Ω) 1 θ)
    have hlhs_U : ∫ x in Ioo a b, W1p.gradient y x * deriv (θ : ℝ → ℝ) x =
        ∫ x in U, W1p.gradient y x * deriv (θ : ℝ → ℝ) x := by
      have hae : (fun x ↦ W1p.gradient y x * deriv (θ : ℝ → ℝ) x)
          =ᵐ[volume.restrict (Ioo a b)]
          U.indicator (fun x ↦ W1p.gradient y x * deriv (θ : ℝ → ℝ) x) := by
        filter_upwards [hgrad_zero_off_U] with x hx
        by_cases hxU : x ∈ U
        · rw [indicator_of_mem hxU]
        · rw [indicator_of_notMem hxU, hx hxU, zero_mul]
      rw [integral_congr_ae hae, MeasureTheory.integral_indicator hUopen.measurableSet,
        Measure.restrict_restrict_of_subset hUsub]
    have hrhs_U : ∫ x in Ioo a b, g x * (θ : ℝ → ℝ) x =
        ∫ x in U, (z x / k) * (θ : ℝ → ℝ) x := by
      have hae : (fun x ↦ g x * (θ : ℝ → ℝ) x) =
          U.indicator (fun x ↦ (z x / k) * (θ : ℝ → ℝ) x) := by
        ext x; dsimp only [g]
        by_cases hxU : x ∈ U <;> simp [hxU]
      rw [hae, MeasureTheory.integral_indicator hUopen.measurableSet,
        Measure.restrict_restrict_of_subset hUsub]
    rw [hlhs_U, hrhs_U,
      setIntegral_eq_tsum_openIntervalComponents hUopen hUsub (hgdθ_int.mono_set hUsub),
      setIntegral_eq_tsum_openIntervalComponents hUopen hUsub (hzkθ_int.mono_set hUsub),
      ← tsum_neg]
    congr 1
    ext ⟨p, hp⟩
    exact obstacle_component_ibp hab hk hM hz hz_bound hnonpos hvi hp θ
  have hbound : ∀ θ : 𝓓(Ω, ℝ),
      |∫ x in Ioo a b, W1p.gradient y x * deriv (θ : ℝ → ℝ) x| ≤
        (M / k) * ∫ x in Ioo a b, |(θ : ℝ → ℝ) x| := fun θ ↦ by
    rw [hweak_id θ, abs_neg]
    have hθ_int : IntegrableOn (fun x ↦ |(θ : ℝ → ℝ) x|) (Ioo a b) volume :=
      ((memLp_testFunction (mu := volume) (Omega := Ω) 1 θ).integrable le_rfl).abs
    have hpt : ∀ᵐ x ∂volume.restrict (Ioo a b),
        |g x * (θ : ℝ → ℝ) x| ≤ (M / k) * |(θ : ℝ → ℝ) x| := by
      filter_upwards [hg_ae_bound] with x hx
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    have hint_abs : IntegrableOn (fun x ↦ |g x * (θ : ℝ → ℝ) x|) (Ioo a b) volume :=
      (hθ_int.const_mul (M / k)).mono'
        (continuous_abs.comp_aestronglyMeasurable
          (hg_memLp.aestronglyMeasurable.mul θ.continuous.aestronglyMeasurable))
        (hpt.mono fun x hx ↦ by rwa [Real.norm_eq_abs, abs_abs])
    calc |∫ x in Ioo a b, g x * (θ : ℝ → ℝ) x|
        ≤ ∫ x in Ioo a b, |g x * (θ : ℝ → ℝ) x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Ioo a b, (M / k) * |(θ : ℝ → ℝ) x| :=
          integral_mono_ae hint_abs (hθ_int.const_mul (M / k)) hpt
      _ = (M / k) * ∫ x in Ioo a b, |(θ : ℝ → ℝ) x| := MeasureTheory.integral_const_mul _ _
  obtain ⟨v, hv_val, hv_grad, hv_norm, hC1, hLip, -⟩ :=
    Wkp.exists_two_top_of_abs_integral_gradient_mul_deriv_le hab y (div_nonneg hM hk.le) hbound
  have hw_g : HasWeakLineDerivOn volume Ω (W1p.gradient y) g 1 :=
    hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, Lp.locallyIntegrableOn (W1p.gradient y) one_le_two,
        IntegrableOn.locallyIntegrableOn (hg_memLp.integrable le_top), fun θ ↦ by
          rw [obstacle_integral_lineDeriv_eq, obstacle_integral_smul_eq]
          exact hweak_id θ⟩
  have hv_d2_ae : (fun x ↦ Wkp.iteratedGradient 1 v x 1) =ᵐ[volume.restrict (Ioo a b)] g :=
    ((Wkp.hasWeakLineDerivOn_gradient_lowerOrder v).congr_ae hv_grad).ae_eq hw_g
  have hnoncontact : ∀ᵐ x ∂volume.restrict (Ioo a b),
      W1p.intervalRepresentativeL hab y (projIcc a b hab.le x) < 0 →
        k * Wkp.iteratedGradient 1 v x 1 = z x := by
    filter_upwards [hv_d2_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxab hlt
    have hxU : x ∈ U := ⟨hxab, hlt⟩
    have hgx : g x = z x / k := indicator_of_mem hxU (fun s ↦ z s / k)
    rw [hx, hgx, mul_div_cancel₀ _ hk.ne']
  exact ⟨v, hv_val, hv_grad, hv_norm, hv_d2_ae, hnoncontact, hC1, hLip⟩

end PaperLib.Analysis.Sobolev.IntervalRegularity

end UnilateralObstacleRegularity

/-! ### Section 3: Obstacle Complementarity and Zero-Measure Contact-Set Corollary -/

section ObstacleComplementarity

namespace PaperLib.Analysis.Sobolev.IntervalRegularity

/-- **Pointwise a.e. complementarity inequality for a `W^{2,∞}` lift of a unilateral obstacle VI
solution.** Under the hypotheses of
`PaperLib.Analysis.Sobolev.IntervalRegularity.exists_two_top_of_unilateral_obstacle_vi`, any
`v ∈ W^{2,∞}(a, b)` whose weak first derivative agrees a.e. with `W1p.gradient y` satisfies
`-k * v''(x)(1) + z x ≤ 0` almost everywhere on `(a, b)`. -/
public theorem ae_neg_mul_iteratedGradient_add_le_zero_of_unilateral_obstacle_vi
    {a b k : ℝ} (hab : a < b) {z : ℝ → ℝ}
    (hz : MemLp z ⊤ (volume.restrict (Ioo a b)))
    {y : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hvi : ∀ ξ ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∀ t : Icc a b, t.1 ∈ Ioo a b → W1p.intervalRepresentativeL hab y t = 0 →
        W1p.intervalRepresentativeL hab ξ t ≤ 0) →
      0 ≤ ∫ x in Ioo a b, (k * W1p.gradient y x * W1p.gradient ξ x + z x * W1p.value ξ x))
    {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ 2}
    (hv_grad : (W1p.gradient (Wkp.lowerOrder 1 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      W1p.gradient y) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), -k * Wkp.iteratedGradient 1 v x 1 + z x ≤ 0 := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hloc : LocallyIntegrableOn (fun x ↦ k * Wkp.iteratedGradient 1 v x 1 - z x)
      (Ioo a b) volume := by
    have hv2 : MemLp (fun x ↦ Wkp.iteratedGradient 1 v x 1) ⊤ (volume.restrict (Ioo a b)) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_memLp' (Lp.memLp (Wkp.iteratedGradient 1 v))
    exact IntegrableOn.locallyIntegrableOn (((hv2.const_mul k).sub hz).integrable le_top)
  have hnonneg : ∀ᵐ x ∂volume.restrict (Ioo a b),
      0 ≤ k * Wkp.iteratedGradient 1 v x 1 - z x := by
    refine ae_nonneg_Ioo_of_forall_setIntegral_mul_nonneg hloc fun ψ hψ ↦ ?_
    let ξ : W1p volume Ω 2 := W1p.ofTestFunctionₗ volume Ω 2 (-ψ)
    have hξ_mem : ξ ∈ w1p0Submodule volume Ω 2 := W1p.ofTestFunctionₗ_mem_w1p0Submodule (-ψ)
    have hξ_nonpos : ∀ t : Icc a b, t.1 ∈ Ioo a b →
        W1p.intervalRepresentativeL hab y t = 0 → W1p.intervalRepresentativeL hab ξ t ≤ 0 := by
      intro t _ _
      rw [intervalRepresentativeL_ofTestFunctionₗ hab]
      change -(ψ : ℝ → ℝ) t.1 ≤ 0
      exact neg_nonpos.2 (hψ t.1)
    have hvi_ξ := hvi ξ hξ_mem hξ_nonpos
    have hw := (Wkp.hasWeakLineDerivOn_gradient_lowerOrder v).congr_ae hv_grad
    have hibp := hw.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    rw [obstacle_integral_lineDeriv_eq, obstacle_integral_smul_eq] at hibp
    have h1int : IntegrableOn (fun x ↦ k * W1p.gradient y x * W1p.gradient ξ x)
        (Ioo a b) volume :=
      ((Lp.memLp (W1p.gradient y)).const_mul k).integrable_mul (Lp.memLp (W1p.gradient ξ))
    have h2int : IntegrableOn (fun x ↦ z x * W1p.value ξ x) (Ioo a b) volume :=
      (hz.mono_exponent (p := 2) le_top).integrable_mul (Lp.memLp (W1p.value ξ))
    rw [integral_add h1int h2int] at hvi_ξ
    have hterm1 : ∫ x in Ioo a b, k * W1p.gradient y x * W1p.gradient ξ x =
        ∫ x in Ioo a b, (ψ : ℝ → ℝ) x * (k * Wkp.iteratedGradient 1 v x 1) := by
      have hae : (fun x ↦ k * W1p.gradient y x * W1p.gradient ξ x)
          =ᵐ[volume.restrict (Ioo a b)]
          fun x ↦ (-k) * (W1p.gradient y x * deriv (ψ : ℝ → ℝ) x) := by
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 (-ψ)]
          with x hg
        dsimp only [ξ]
        rw [W1p.gradient_ofTestFunctionₗ, hg, gradient_eq_deriv']
        have hd : deriv ((-ψ : 𝓓(Ω, ℝ)) : ℝ → ℝ) x = -deriv (ψ : ℝ → ℝ) x := by
          change deriv (fun r ↦ -(ψ : ℝ → ℝ) r) x = -deriv (ψ : ℝ → ℝ) x
          exact deriv.neg
        rw [hd]; ring
      rw [integral_congr_ae hae, MeasureTheory.integral_const_mul, hibp]
      have hcomm : ∫ x in Ioo a b, (ψ : ℝ → ℝ) x * (k * Wkp.iteratedGradient 1 v x 1) =
          k * ∫ x in Ioo a b, Wkp.iteratedGradient 1 v x 1 * (ψ : ℝ → ℝ) x := by
        rw [← MeasureTheory.integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
      rw [hcomm]; ring
    have hterm2 : ∫ x in Ioo a b, z x * W1p.value ξ x =
        -∫ x in Ioo a b, (ψ : ℝ → ℝ) x * z x := by
      have hae : (fun x ↦ z x * W1p.value ξ x) =ᵐ[volume.restrict (Ioo a b)]
          fun x ↦ -((ψ : ℝ → ℝ) x * z x) := by
        filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) (-ψ)]
          with x hv
        dsimp only [ξ]
        rw [hv]
        change z x * (-(ψ : ℝ → ℝ) x) = -((ψ : ℝ → ℝ) x * z x)
        ring
      rw [integral_congr_ae hae, MeasureTheory.integral_neg]
    have hsub_int : ∫ x in Ioo a b, (ψ : ℝ → ℝ) x * (k * Wkp.iteratedGradient 1 v x 1 - z x) =
        (∫ x in Ioo a b, (ψ : ℝ → ℝ) x * (k * Wkp.iteratedGradient 1 v x 1)) -
          ∫ x in Ioo a b, (ψ : ℝ → ℝ) x * z x := by
      have hint_a : IntegrableOn (fun x ↦ (ψ : ℝ → ℝ) x * (k * Wkp.iteratedGradient 1 v x 1))
          (Ioo a b) volume := by
        have hv2 : MemLp (fun x ↦ k * Wkp.iteratedGradient 1 v x 1) ⊤
            (volume.restrict (Ioo a b)) :=
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_memLp'
            (Lp.memLp (Wkp.iteratedGradient 1 v))).const_mul k
        have hψ1 : MemLp (ψ : ℝ → ℝ) 1 (volume.restrict (Ioo a b)) :=
          memLp_testFunction (mu := volume) (Omega := Ω) 1 ψ
        exact (hψ1.integrable_mul hv2)
      have hint_b : IntegrableOn (fun x ↦ (ψ : ℝ → ℝ) x * z x) (Ioo a b) volume := by
        have hψ1 : MemLp (ψ : ℝ → ℝ) 1 (volume.restrict (Ioo a b)) :=
          memLp_testFunction (mu := volume) (Omega := Ω) 1 ψ
        exact (hψ1.integrable_mul hz)
      rw [← integral_sub hint_a hint_b]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
    rw [hsub_int]
    linarith
  filter_upwards [hnonneg] with x hx
  linarith

/-- **Sign of the forcing term on the contact set.** Under the hypotheses of
`PaperLib.Analysis.Sobolev.IntervalRegularity.exists_two_top_of_unilateral_obstacle_vi`,
`z x ≤ 0` holds almost everywhere on the interior contact set `{x ∈ (a, b) : ỹ(x) = 0}`. -/
public theorem ae_le_zero_on_contact_set_of_unilateral_obstacle_vi
    {a b k M : ℝ} (hab : a < b) (hk : 0 < k)
    {z : ℝ → ℝ} (hz : MemLp z ⊤ (volume.restrict (Ioo a b)))
    (hz_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), |z x| ≤ M)
    {y : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hnonpos : ∀ t : Icc a b, W1p.intervalRepresentativeL hab y t ≤ 0)
    (hvi : ∀ ξ ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∀ t : Icc a b, t.1 ∈ Ioo a b → W1p.intervalRepresentativeL hab y t = 0 →
        W1p.intervalRepresentativeL hab ξ t ≤ 0) →
      0 ≤ ∫ x in Ioo a b, (k * W1p.gradient y x * W1p.gradient ξ x + z x * W1p.value ξ x)) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      W1p.intervalRepresentativeL hab y (projIcc a b hab.le x) = 0 → z x ≤ 0 := by
  obtain ⟨v, -, hv_grad, -, hv_formula, -, -, -⟩ :=
    exists_two_top_of_unilateral_obstacle_vi hab hk hz hz_bound hnonpos hvi
  have hcomp :=
    ae_neg_mul_iteratedGradient_add_le_zero_of_unilateral_obstacle_vi hab hz hvi hv_grad
  filter_upwards [hv_formula, hcomp] with x hx_form hx_comp hy0
  have hnot : x ∉ {t ∈ Ioo a b | W1p.intervalRepresentativeL hab y (projIcc a b hab.le t) < 0} :=
    fun h ↦ h.2.ne hy0
  rw [indicator_of_notMem hnot] at hx_form
  rw [hx_form] at hx_comp
  linarith

/-- **Zero-measure contact set and full Euler--Lagrange equation.**
Under the hypotheses of
`PaperLib.Analysis.Sobolev.IntervalRegularity.exists_two_top_of_unilateral_obstacle_vi`,
if `0 < z x` almost everywhere on the contact set `{x ∈ (a, b) : ỹ(x) = 0}`, then the contact set
has Lebesgue measure zero and every `W^{2,∞}` lift `v` of `y` satisfies the full Euler--Lagrange
equation `k * v''(x)(1) = z x` almost everywhere on `(a, b)`. -/
public theorem volume_contact_set_eq_zero_and_ae_eq_of_pos_on_contact_set
    {a b k M : ℝ} (hab : a < b) (hk : 0 < k)
    {z : ℝ → ℝ} (hz : MemLp z ⊤ (volume.restrict (Ioo a b)))
    (hz_bound : ∀ᵐ x ∂volume.restrict (Ioo a b), |z x| ≤ M)
    {y : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hnonpos : ∀ t : Icc a b, W1p.intervalRepresentativeL hab y t ≤ 0)
    (hvi : ∀ ξ ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∀ t : Icc a b, t.1 ∈ Ioo a b → W1p.intervalRepresentativeL hab y t = 0 →
        W1p.intervalRepresentativeL hab ξ t ≤ 0) →
      0 ≤ ∫ x in Ioo a b, (k * W1p.gradient y x * W1p.gradient ξ x + z x * W1p.value ξ x))
    (hz_pos : ∀ᵐ x ∂volume.restrict (Ioo a b),
      W1p.intervalRepresentativeL hab y (projIcc a b hab.le x) = 0 → 0 < z x)
    {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ 2}
    (hv_val : Wkp.value 2 v =ᵐ[volume.restrict (Ioo a b)] W1p.value y) :
    volume {x ∈ Ioo a b | W1p.intervalRepresentativeL hab y (projIcc a b hab.le x) = 0} = 0 ∧
      (∀ᵐ x ∂volume.restrict (Ioo a b), k * Wkp.iteratedGradient 1 v x 1 = z x) := by
  obtain ⟨v₀, hv₀_val, -, -, -, hv₀_noncontact, -, -⟩ :=
    exists_two_top_of_unilateral_obstacle_vi hab hk hz hz_bound hnonpos hvi
  have hv_eq : v = v₀ := by
    apply Wkp.ext 2; apply Lp.ext
    exact hv_val.trans hv₀_val.symm
  subst hv_eq
  have hz_le :=
    ae_le_zero_on_contact_set_of_unilateral_obstacle_vi hab hk hz hz_bound hnonpos hvi
  have hae_not_zero : ∀ᵐ x ∂volume.restrict (Ioo a b),
      W1p.intervalRepresentativeL hab y (projIcc a b hab.le x) ≠ 0 := by
    filter_upwards [hz_le, hz_pos] with x hle hpos hy0
    exact (hpos hy0).not_ge (hle hy0)
  have hvol : volume {x ∈ Ioo a b |
      W1p.intervalRepresentativeL hab y (projIcc a b hab.le x) = 0} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae_not_zero] with x hx hxmem
    exact hx hxmem.1 hxmem.2
  have hEL : ∀ᵐ x ∂volume.restrict (Ioo a b), k * Wkp.iteratedGradient 1 v x 1 = z x := by
    filter_upwards [hae_not_zero, hv₀_noncontact] with x hne hnc
    have hlt : W1p.intervalRepresentativeL hab y (projIcc a b hab.le x) < 0 :=
      lt_of_le_of_ne (hnonpos (projIcc a b hab.le x)) hne
    exact hnc hlt
  exact ⟨hvol, hEL⟩

end PaperLib.Analysis.Sobolev.IntervalRegularity

end ObstacleComplementarity

end
