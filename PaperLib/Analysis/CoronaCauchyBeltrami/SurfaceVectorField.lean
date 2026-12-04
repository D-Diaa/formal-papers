module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.Orientation.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.SurfacePoincareHopf
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import TauCeti.AlgebraicTopology.Singular.ReducedRelative
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Configuration
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

/-!
# Nowhere-Vanishing Smooth Vector Fields on Closed Surfaces of Zero Euler Characteristic

This module proves the Hopf converse for closed oriented smooth surfaces: if `M` is a compact,
connected, orientable, Hausdorff smooth surface with rational Euler characteristic `χ(M) = 0`,
then `M` admits a smooth nowhere-vanishing tangent vector field.

## Proof outline

1. Choose a coordinate ball `U = φ⁻¹(B(c, 2r))` over which the tangent bundle trivialization `e`
   reads the manifold orientation as a constant orientation `oE` of `ℝ²`.
2. Choose a Morse function `f₀` on `M` and use configuration homogeneity
   (`TauCeti.exists_diffeotopy_final_comp_eq_of_isPreconnected`) to move all critical points into
   `φ⁻¹(B(c, r))`, obtaining a Morse function `f` whose Riemannian gradient `V = ∇f` vanishes only
   inside `φ⁻¹(B(c, r))`.
3. By `Manifold.sectionIndex_mgradient_eq_neg_one_pow_morseIndex` and
   `Manifold.sum_morseIndex_eq_surfaceEulerChar`, the sum of local indices of `V` equals `χ(M) = 0`.
4. Passing to the trivialization fiber coordinate `σ : U → ℝ²`, the local degree of `σ` at `0`
   vanishes, so `σ_* : H₂(U, U \ K; ℤ) → H₂(ℝ², ℝ² \ {0}; ℤ)` vanishes on the fundamental class
   (hence on the entire group, since `H₂(U, U \ K; ℤ) ≅ H₂(U, U \ {p₀}; ℤ) ≅ ℤ`).
5. Since `U` is contractible, the connecting isomorphism gives `H₁(A; ℤ) → H₁(S¹; ℤ)` is zero
   on the annulus `A = {y | r < ‖y - c‖ < 2r}`. By the Hurewicz isomorphism and `π₁(S¹) ≅ ℤ`,
   the induced map on `π₁` is trivial, so the covering lifting criterion yields a continuous—and
   via `Complex.log`, `C^∞`—angle lift `θ : A → ℝ`.
6. Radially blending `θ` and the norm to a constant vector inside `B(c, (4/3)r)` and back to `V`
   outside `B(c, (5/3)r)` yields a global `C^∞` nowhere-vanishing vector field `X` on `M`.

## Main declarations

- `Manifold.exists_nowhereZero_vectorField_of_eulerChar_eq_zero`: every closed connected
  orientable smooth surface with `χ(M) = 0` admits a `C^∞` nowhere-vanishing vector field.
-/

public section

noncomputable section

open Bundle CategoryTheory Filter Metric Set Topology TauCeti
open scoped ContDiff Manifold

namespace Manifold

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma finrank_E2 : Module.finrank ℝ E2 = 1 + 1 := by
  simp [E2]

/-! ### Part 1: Complex–Euclidean identification and annulus topology -/

/-- Linear isometry equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` via `x ↦ x 0 + i x 1`. -/
private def e2ToC : E2 ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  map_add' _ _ := Complex.ext rfl rfl
  map_smul' _ _ := Complex.ext (by simp [Complex.real_smul]) (by simp [Complex.real_smul])
  invFun z := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := Complex.ext rfl rfl
  norm_map' x := by
    change ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖x‖
    have hsq : ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq]
    nlinarith [norm_nonneg (⟨x 0, x 1⟩ : ℂ), norm_nonneg x]

private lemma e2ToC_norm (x : E2) : ‖e2ToC x‖ = ‖x‖ :=
  e2ToC.norm_map x

private lemma e2ToC_symm_one : e2ToC.symm 1 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  apply e2ToC.injective
  rw [e2ToC.apply_symm_apply]
  exact Complex.ext (by simp [e2ToC]) (by simp [e2ToC])

private lemma norm_single_zero : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))]

/-- The open annulus `{y : E2 | r < ‖y - c‖ ∧ ‖y - c‖ < 2 * r}`. -/
private def annulus (c : E2) (r : ℝ) : Set E2 :=
  {y : E2 | r < ‖y - c‖ ∧ ‖y - c‖ < 2 * r}

private lemma isOpen_annulus (c : E2) (r : ℝ) : IsOpen (annulus c r) := by
  have h1 : IsOpen {y : E2 | r < ‖y - c‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have h2 : IsOpen {y : E2 | ‖y - c‖ < 2 * r} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  exact h1.inter h2

private lemma pathConnectedSpace_annulus (c : E2) {r : ℝ} (hr : 0 < r) :
    PathConnectedSpace (annulus c r) := by
  let _ : PathConnectedSpace (Ioo r (2 * r)) :=
    (isPathConnected_iff_pathConnectedSpace).mp
      ((convex_Ioo r (2 * r)).isPathConnected ⟨(3 / 2) * r, by constructor <;> linarith⟩)
  let Φ : Ioo r (2 * r) × ℝ → annulus c r := fun p ↦
    ⟨c + p.1.1 • e2ToC.symm (Complex.exp ((p.2 : ℂ) * Complex.I)), by
      have hnorm : ‖p.1.1 • e2ToC.symm (Complex.exp ((p.2 : ℂ) * Complex.I))‖ = p.1.1 := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt (lt_trans hr p.1.2.1)),
          e2ToC.symm.norm_map, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by rw [add_sub_cancel_left, hnorm]; exact p.1.2.1,
        by rw [add_sub_cancel_left, hnorm]; exact p.1.2.2⟩⟩
  have hΦ_cont : Continuous Φ := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_const.add ?_
    refine continuous_subtype_val.comp continuous_fst |>.smul ?_
    exact e2ToC.symm.continuous.comp
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨y, hy⟩
    refine ⟨(⟨‖y - c‖, hy⟩, Complex.arg (e2ToC (y - c))), ?_⟩
    apply Subtype.ext
    change c + ‖y - c‖ • e2ToC.symm (Complex.exp ((Complex.arg (e2ToC (y - c)) : ℂ) * Complex.I)) =
      y
    have hmul : ‖y - c‖ • e2ToC.symm (Complex.exp ((Complex.arg (e2ToC (y - c)) : ℂ) * Complex.I)) =
        y - c := by
      apply e2ToC.injective
      rw [map_smul, e2ToC.apply_symm_apply, Complex.real_smul, ← e2ToC_norm (y - c)]
      exact Complex.norm_mul_exp_arg_mul_I (e2ToC (y - c))
    rw [hmul, add_sub_cancel]
  exact hΦ_surj.pathConnectedSpace hΦ_cont

/-! ### Part 2: Smooth angle lifting on an annulus from vanishing `H₁` map -/

/-- If a smooth nowhere-vanishing map `v : E2 → E2` on `annulus c r` induces the zero map on
integral first singular homology `H₁(annulus c r; ℤ) → H₁(S¹; ℤ)` after normalization to `Circle`,
then it admits a smooth angle lift `θ : E2 → ℝ` on `annulus c r`. -/
private lemma exists_smooth_angle_lift_of_homologyMap_eq_zero
    {c : E2} {r : ℝ} (hr : 0 < r) {v : E2 → E2}
    (hv_smooth : ContDiffOn ℝ ∞ v (annulus c r))
    (hv_ne : ∀ y ∈ annulus c r, v y ≠ 0)
    (f : C(annulus c r, Circle))
    (hf_eq : ∀ y : annulus c r, (f y : ℂ) = (‖v y.1‖⁻¹ : ℝ) • e2ToC (v y.1))
    (hH1 : HomologicalComplex.homologyMap ((singularChains ℤ).map (TopCat.ofHom f)) 1 = 0) :
    ∃ θ : E2 → ℝ, ContDiffOn ℝ ∞ θ (annulus c r) ∧
      ∀ y ∈ annulus c r, (‖v y‖ : ℝ) • e2ToC.symm (Circle.exp (θ y) : ℂ) = v y := by
  classical
  let _ : PathConnectedSpace (annulus c r) := pathConnectedSpace_annulus c hr
  let _ : LocallyPathConnectedSpace (annulus c r) := (isOpen_annulus c r).locallyPathConnectedSpace
  let a₀ : annulus c r := ⟨c + ((3 / 2) * r) • EuclideanSpace.single 0 1, by
    have hnorm : ‖((3 / 2) * r) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = (3 / 2) * r := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_single_zero, mul_one]
    exact ⟨by rw [add_sub_cancel_left, hnorm]; linarith,
      by rw [add_sub_cancel_left, hnorm]; linarith⟩⟩
  -- Step 1: `f` induces the trivial homomorphism on `π₁`.
  have hpi1 : ∀ g : FundamentalGroup (annulus c r) a₀, FundamentalGroup.map f a₀ g = 1 := by
    intro g
    have hhur := HurewiczOne.homologyMap_hurewiczHomologyAddEquiv
      (f := TopCat.ofHom f) (x := a₀) (Additive.ofMul (Group.Abelianization.of g))
    rw [hH1] at hhur
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, TopCat.hom_ofHom, toMul_ofMul,
      Group.Abelianization.map_of] at hhur
    have hab : Group.Abelianization.of (FundamentalGroup.map f a₀ g) = 1 := by
      have h0 : Additive.ofMul (Group.Abelianization.of (FundamentalGroup.map f a₀ g)) = 0 :=
        (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of Circle) (f a₀)).injective
          (by rw [map_zero]; exact hhur.symm)
      exact Additive.ofMul.injective h0
    let φCircle := (Circle.fundamentalGroupMulEquiv (f a₀)).toMonoidHom
    have hmul : φCircle (FundamentalGroup.map f a₀ g) = 1 := by
      calc φCircle (FundamentalGroup.map f a₀ g)
          = Group.Abelianization.lift φCircle
              (Group.Abelianization.of (FundamentalGroup.map f a₀ g)) :=
            (Group.Abelianization.lift_apply_of φCircle _).symm
        _ = Group.Abelianization.lift φCircle 1 := by rw [hab]
        _ = 1 := map_one _
    exact (Circle.fundamentalGroupMulEquiv (f a₀)).injective (by simpa [φCircle] using hmul)
  -- Step 2: Lift `f` continuously through `Circle.exp : ℝ → Circle`.
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (f a₀)
  have hrange : (FundamentalGroup.map f a₀).range ≤
      (FundamentalGroup.mapOfEq ⟨Circle.exp, Circle.isCoveringMap_exp.continuous⟩ ht₀).range := by
    rintro y ⟨g, rfl⟩
    rw [hpi1 g]
    exact one_mem _
  obtain ⟨θ₀, ⟨_, hθ₀_lift⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le ht₀ hrange
  let θ : E2 → ℝ := fun y ↦ if hy : y ∈ annulus c r then θ₀ ⟨y, hy⟩ else 0
  have hθ_exp : ∀ y (hy : y ∈ annulus c r), Circle.exp (θ y) = f ⟨y, hy⟩ := fun y hy ↦ by
    simp only [θ, dite_eq_left hy]
    exact congrFun hθ₀_lift ⟨y, hy⟩
  -- Step 3: Prove `θ` is `C^∞` on `annulus c r` using `Complex.log` near each point.
  have hθ_smooth : ContDiffOn ℝ ∞ θ (annulus c r) := by
    intro y₀ hy₀
    refine (ContDiffAt.contDiffWithinAt ?_)
    have hAnn_nhds : annulus c r ∈ 𝓝 y₀ := (isOpen_annulus c r).mem_nhds hy₀
    have hv_at : ContDiffAt ℝ ∞ v y₀ := (hv_smooth y₀ hy₀).contDiffAt hAnn_nhds
    have hv₀_ne : v y₀ ≠ 0 := hv_ne y₀ hy₀
    let u : E2 → ℂ := fun y ↦ (‖v y‖⁻¹ : ℝ) • e2ToC (v y)
    have hu_at : ContDiffAt ℝ ∞ u y₀ := by
      have hnorm : ContDiffAt ℝ ∞ (fun y ↦ ‖v y‖) y₀ := hv_at.norm ℝ hv₀_ne
      have hinv : ContDiffAt ℝ ∞ (fun y ↦ ‖v y‖⁻¹) y₀ := hnorm.inv (norm_ne_zero_iff.mpr hv₀_ne)
      exact hinv.smul (e2ToC.toContinuousLinearEquiv.contDiff.contDiffAt.comp y₀ hv_at)
    let rot : ℂ := Complex.exp (-(θ y₀ : ℂ) * Complex.I)
    let g : E2 → ℝ := fun y ↦ θ y₀ + (Complex.log (rot * u y)).im
    have hrot_u0 : rot * u y₀ = 1 := by
      have hu0 : u y₀ = Complex.exp ((θ y₀ : ℂ) * Complex.I) := by
        rw [← Circle.coe_exp, hθ_exp y₀ hy₀, hf_eq ⟨y₀, hy₀⟩]
      rw [hu0, ← Complex.exp_add]
      have hzero : -(θ y₀ : ℂ) * Complex.I + (θ y₀ : ℂ) * Complex.I = 0 := by ring
      rw [hzero, Complex.exp_zero]
    have hg_at : ContDiffAt ℝ ∞ g y₀ := by
      have hru_at : ContDiffAt ℝ ∞ (fun y ↦ rot * u y) y₀ := contDiffAt_const.mul hu_at
      have hlog_at : ContDiffAt ℝ ∞ Complex.log (rot * u y₀) := by
        rw [hrot_u0]
        exact (Complex.contDiffAt_log Complex.one_mem_slitPlane (n := (∞ : ℕ∞ω))).restrict_scalars ℝ
      have hlog_comp : ContDiffAt ℝ ∞ (Complex.log ∘ fun y ↦ rot * u y) y₀ :=
        hlog_at.comp y₀ hru_at
      have him_comp : ContDiffAt ℝ ∞ (fun y ↦ (Complex.log (rot * u y)).im) y₀ :=
        show ContDiffAt ℝ ∞ (Complex.imCLM ∘ (Complex.log ∘ fun y ↦ rot * u y)) y₀ from
          Complex.imCLM.contDiff.contDiffAt.comp y₀ hlog_comp
      exact contDiffAt_const.add him_comp
    have hθ_cont_at : ContinuousAt θ y₀ := by
      have hcont_sub : ContinuousAt (θ ∘ Subtype.val) ⟨y₀, hy₀⟩ :=
        θ₀.continuous.continuousAt.congr (Filter.Eventually.of_forall fun y ↦ by
          simp only [Function.comp_apply, θ, dite_eq_left y.2])
      exact ((isOpen_annulus c r).isOpenEmbedding_subtypeVal).continuousAt_iff.mp hcont_sub
    have hev_lt : ∀ᶠ y in 𝓝 y₀, |θ y - θ y₀| < Real.pi := by
      have hdist : ∀ᶠ y in 𝓝 y₀, dist (θ y) (θ y₀) < Real.pi :=
        (hθ_cont_at.tendsto).eventually (Metric.ball_mem_nhds (θ y₀) Real.pi_pos)
      exact hdist.mono fun y hy ↦ by simpa [Real.dist_eq] using hy
    have hev_eq : θ =ᶠ[𝓝 y₀] g := by
      filter_upwards [hAnn_nhds, hev_lt] with y hy hlt
      have huy : u y = Complex.exp ((θ y : ℂ) * Complex.I) := by
        rw [← Circle.coe_exp, hθ_exp y hy, hf_eq ⟨y, hy⟩]
      have hexp : rot * u y = Complex.exp (((θ y - θ y₀ : ℝ) : ℂ) * Complex.I) := by
        rw [huy, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have him_gt : -Real.pi < (((θ y - θ y₀ : ℝ) : ℂ) * Complex.I).im := by
        simp [(abs_lt.mp hlt).1]
      have him_le : (((θ y - θ y₀ : ℝ) : ℂ) * Complex.I).im ≤ Real.pi := by
        simp [le_of_lt (abs_lt.mp hlt).2]
      have hlog : Complex.log (rot * u y) = ((θ y - θ y₀ : ℝ) : ℂ) * Complex.I := by
        rw [hexp]
        exact Complex.log_exp him_gt him_le
      simp only [g, hlog, Complex.mul_I_im, Complex.ofReal_re]
      ring
    exact hg_at.congr_of_eventuallyEq hev_eq
  refine ⟨θ, hθ_smooth, fun y hy ↦ ?_⟩
  have hnorm_ne : ‖v y‖ ≠ 0 := norm_ne_zero_iff.mpr (hv_ne y hy)
  rw [hθ_exp y hy, hf_eq ⟨y, hy⟩, map_smul, e2ToC.symm_apply_apply, smul_smul,
    mul_inv_cancel₀ hnorm_ne, one_smul]

/-! ### Part 3: Smooth radial blending inside a coordinate ball -/

/-- Given a smooth nowhere-vanishing vector field `v` on `annulus c r` together with a smooth
angle lift `θ` on `annulus c r`, produce a smooth nowhere-vanishing vector field `w` on
`Metric.ball c (2 * r)` that equals `v` whenever `(5 / 3) * r ≤ ‖y - c‖ < 2 * r`. -/
private lemma exists_nowhereZero_extension_on_ball
    {c : E2} {r : ℝ} (hr : 0 < r) {v : E2 → E2} {θ : E2 → ℝ}
    (hv_smooth : ContDiffOn ℝ ∞ v (annulus c r))
    (hv_ne : ∀ y ∈ annulus c r, v y ≠ 0)
    (hθ_smooth : ContDiffOn ℝ ∞ θ (annulus c r))
    (hθ_eq : ∀ y ∈ annulus c r, (‖v y‖ : ℝ) • e2ToC.symm (Circle.exp (θ y) : ℂ) = v y) :
    ∃ w : E2 → E2, ContDiffOn ℝ ∞ w (Metric.ball c (2 * r)) ∧
      (∀ y ∈ Metric.ball c (2 * r), w y ≠ 0) ∧
      (∀ y ∈ Metric.ball c (2 * r), (5 / 3) * r ≤ ‖y - c‖ → w y = v y) := by
  let r₁ : ℝ := (4 / 3) * r
  let r₂ : ℝ := (5 / 3) * r
  have hr₁₂ : 0 < r₂ - r₁ := by dsimp only [r₁, r₂]; linarith
  let ρ : E2 → ℝ := fun y ↦ Real.smoothTransition ((‖y - c‖ - r₁) / (r₂ - r₁))
  let e₀ : E2 := EuclideanSpace.single 0 1
  let wAnn : E2 → E2 := fun y ↦
    ((1 - ρ y) + ρ y * ‖v y‖) • e2ToC.symm (Complex.exp (((ρ y * θ y : ℝ) : ℂ) * Complex.I))
  let w : E2 → E2 := fun y ↦ if ‖y - c‖ ≤ r then e₀ else wAnn y
  have hρ_zero : ∀ y : E2, ‖y - c‖ ≤ r₁ → ρ y = 0 := fun y hy ↦ by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (le_of_lt hr₁₂)
  have hρ_one : ∀ y : E2, r₂ ≤ ‖y - c‖ → ρ y = 1 := fun y hy ↦ by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hr₁₂]
    linarith
  have hw_inner : ∀ y : E2, ‖y - c‖ < r₁ → w y = e₀ := fun y hy ↦ by
    by_cases hle : ‖y - c‖ ≤ r
    · simp [w, hle]
    · simp only [w, ite_eq_right hle, wAnn, hρ_zero y (le_of_lt hy), sub_zero, zero_mul, add_zero,
        one_smul, Complex.ofReal_zero, Complex.exp_zero, e2ToC_symm_one]
      rfl
  have hw_ann : ∀ y ∈ annulus c r, w y = wAnn y := fun y hy ↦ by
    simp [w, not_le.mpr hy.1]
  have hw_smooth : ContDiffOn ℝ ∞ w (Metric.ball c (2 * r)) := by
    intro y₀ hy₀
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hlt : ‖y₀ - c‖ < r₁
    · have hball_nhds : Metric.ball c r₁ ∈ 𝓝 y₀ :=
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
      have hev : w =ᶠ[𝓝 y₀] fun _ ↦ e₀ := by
        filter_upwards [hball_nhds] with y hy
        exact hw_inner y (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hy₀_ann : y₀ ∈ annulus c r :=
        ⟨by dsimp only [r₁] at hlt; linarith, by simpa [Metric.mem_ball, dist_eq_norm] using hy₀⟩
      have hAnn_nhds : annulus c r ∈ 𝓝 y₀ := (isOpen_annulus c r).mem_nhds hy₀_ann
      have hv_at : ContDiffAt ℝ ∞ v y₀ := (hv_smooth y₀ hy₀_ann).contDiffAt hAnn_nhds
      have hθ_at : ContDiffAt ℝ ∞ θ y₀ := (hθ_smooth y₀ hy₀_ann).contDiffAt hAnn_nhds
      have hsub_ne : y₀ - c ≠ 0 := by
        intro h0
        have : ‖y₀ - c‖ = 0 := by rw [h0, norm_zero]
        linarith [hy₀_ann.1]
      have hnorm_y : ContDiffAt ℝ ∞ (fun y ↦ ‖y - c‖) y₀ :=
        (contDiffAt_id.sub contDiffAt_const).norm ℝ hsub_ne
      have hρ_at : ContDiffAt ℝ ∞ ρ y₀ := by
        have hlin : ContDiffAt ℝ ∞ (fun y ↦ (‖y - c‖ - r₁) / (r₂ - r₁)) y₀ :=
          (hnorm_y.sub contDiffAt_const).div_const (r₂ - r₁)
        have htr : ContDiffAt ℝ ∞ Real.smoothTransition ((‖y₀ - c‖ - r₁) / (r₂ - r₁)) :=
          Real.smoothTransition.contDiffAt (n := (⊤ : ℕ∞))
        exact htr.comp y₀ hlin
      have hnorm_v : ContDiffAt ℝ ∞ (fun y ↦ ‖v y‖) y₀ := hv_at.norm ℝ (hv_ne y₀ hy₀_ann)
      have hrad_at : ContDiffAt ℝ ∞ (fun y ↦ (1 - ρ y) + ρ y * ‖v y‖) y₀ :=
        (contDiffAt_const.sub hρ_at).add (hρ_at.mul hnorm_v)
      have hdir_at : ContDiffAt ℝ ∞
          (fun y ↦ e2ToC.symm (Complex.exp (((ρ y * θ y : ℝ) : ℂ) * Complex.I))) y₀ := by
        have harg : ContDiffAt ℝ ∞ (fun y ↦ ((ρ y * θ y : ℝ) : ℂ) * Complex.I) y₀ :=
          (Complex.ofRealCLM.contDiff.contDiffAt.comp y₀ (hρ_at.mul hθ_at)).mul contDiffAt_const
        have hexp : ContDiffAt ℝ ∞
            (fun y ↦ Complex.exp (((ρ y * θ y : ℝ) : ℂ) * Complex.I)) y₀ :=
          ((Complex.contDiff_exp (𝕜 := ℂ) (n := (∞ : ℕ∞ω))).restrict_scalars ℝ).contDiffAt.comp
            y₀ harg
        exact e2ToC.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y₀ hexp
      have hwAnn_at : ContDiffAt ℝ ∞ wAnn y₀ := hrad_at.smul hdir_at
      have hev : w =ᶠ[𝓝 y₀] wAnn := by
        filter_upwards [hAnn_nhds] with y hy
        exact hw_ann y hy
      exact hwAnn_at.congr_of_eventuallyEq hev
  have hw_ne : ∀ y ∈ Metric.ball c (2 * r), w y ≠ 0 := by
    intro y hy
    by_cases hle : ‖y - c‖ ≤ r
    · rw [show w y = e₀ by simp [w, hle]]
      intro h0
      have h1 : (e₀ : E2) 0 = 0 := by rw [h0]; rfl
      simp [e₀] at h1
    · have hy_ann : y ∈ annulus c r :=
        ⟨lt_of_not_ge hle, by simpa [Metric.mem_ball, dist_eq_norm] using hy⟩
      rw [hw_ann y hy_ann]
      have hρ0 : 0 ≤ ρ y := Real.smoothTransition.nonneg _
      have hρ1 : ρ y ≤ 1 := Real.smoothTransition.le_one _
      have hnv : 0 < ‖v y‖ := norm_pos_iff.mpr (hv_ne y hy_ann)
      have hcoef : 0 < (1 - ρ y) + ρ y * ‖v y‖ := by
        rcases eq_or_lt_of_le hρ0 with h0 | hpos
        · rw [← h0]; linarith
        · nlinarith
      have hdir_ne : e2ToC.symm (Complex.exp (((ρ y * θ y : ℝ) : ℂ) * Complex.I)) ≠ 0 := by
        intro h0
        have h1 : ‖e2ToC.symm (Complex.exp (((ρ y * θ y : ℝ) : ℂ) * Complex.I))‖ = 1 := by
          rw [e2ToC.symm.norm_map, Complex.norm_exp_ofReal_mul_I]
        rw [h0, norm_zero] at h1
        norm_num at h1
      exact smul_ne_zero hcoef.ne' hdir_ne
  have hw_outer : ∀ y ∈ Metric.ball c (2 * r), r₂ ≤ ‖y - c‖ → w y = v y := by
    intro y hy hr₂
    have hy_ann : y ∈ annulus c r :=
      ⟨by dsimp only [r₂] at hr₂; linarith, by simpa [Metric.mem_ball, dist_eq_norm] using hy⟩
    rw [hw_ann y hy_ann]
    simp only [wAnn, hρ_one y hr₂, sub_self, one_mul, zero_add]
    simpa [Circle.coe_exp] using hθ_eq y hy_ann
  exact ⟨w, hw_smooth, hw_ne, hw_outer⟩

/-! ### Part 4: Vanishing total index forces trivial `H₁` map on the annulus -/

/-- If `V` is a continuous tangent vector field on an oriented surface `M` whose zeros are finite,
lie inside `φ.symm '' ball c r`, and have vanishing total section index inside a coordinate ball
`U = φ.symm '' ball c (2 * r)` where the tangent trivialization `e` has constant orientation `oE`,
then the normalized fiber-coordinate map `annulus c r → Circle` induces the zero map on `H₁(·; ℤ)`.
-/
private lemma homologyMap_annulus_eq_zero_of_sum_sectionIndex_eq_zero
    {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    (o : TauCeti.Manifold.Orientation (𝓡 2) M (Fin 2))
    {p₀ : M} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (chartAt E2 p₀ p₀) (2 * r) ⊆ (chartAt E2 p₀).target)
    (hUe : (chartAt E2 p₀).symm '' Metric.ball (chartAt E2 p₀ p₀) (2 * r) ⊆
      (trivializationAt E2 (TangentSpace (𝓡 2)) p₀).baseSet)
    {oE : _root_.Orientation ℝ E2 (Fin 2)}
    (hoE : ∀ x (hx : x ∈ (chartAt E2 p₀).symm '' Metric.ball (chartAt E2 p₀ p₀) (2 * r)),
      (trivializationAt E2 (TangentSpace (𝓡 2)) p₀).mapOrientation (Fin 2) (hUe hx)
        (o.toVectorBundleOrientation x) = oE)
    {V : ∀ x : M, TangentSpace (𝓡 2) x}
    (hV_cont : Continuous (T% V))
    (hZ_fin : {x : M | V x = 0}.Finite)
    (hZ_sub : {x : M | V x = 0} ⊆ (chartAt E2 p₀).symm '' Metric.ball (chartAt E2 p₀ p₀) r)
    (hsum : ∑ z ∈ hZ_fin.toFinset,
      o.toVectorBundleOrientation.sectionIndex finrank_E2
        (o.toHomologicalOrientation finrank_E2) hV_cont z = 0)
    (f : C(annulus (chartAt E2 p₀ p₀) r, Circle))
    (hf_eq : ∀ y : annulus (chartAt E2 p₀ p₀) r,
      (f y : ℂ) =
        (‖((trivializationAt E2 (TangentSpace (𝓡 2)) p₀)
            (TotalSpace.mk' E2 ((chartAt E2 p₀).symm y.1)
              (V ((chartAt E2 p₀).symm y.1)))).2‖⁻¹ : ℝ) •
          e2ToC (((trivializationAt E2 (TangentSpace (𝓡 2)) p₀)
            (TotalSpace.mk' E2 ((chartAt E2 p₀).symm y.1)
              (V ((chartAt E2 p₀).symm y.1)))).2)) :
    HomologicalComplex.homologyMap ((singularChains ℤ).map (TopCat.ofHom f)) 1 = 0 := by
  classical
  let φ := chartAt E2 p₀
  let c : E2 := φ p₀
  let e := trivializationAt E2 (TangentSpace (𝓡 2)) p₀
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hball_open_sub : Metric.ball c (2 * r) ⊆ φ.target :=
    Metric.ball_subset_closedBall.trans hball
  let U : Set M := φ.symm '' Metric.ball c (2 * r)
  have hU_open : IsOpen U := φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball hball_open_sub
  let Uo : TopologicalSpace.Opens M := ⟨U, hU_open⟩
  have hp₀U : p₀ ∈ U := ⟨c, Metric.mem_ball_self (by linarith), φ.left_inv (mem_chart_source E2 p₀)⟩
  let p₀' : Uo := ⟨p₀, hp₀U⟩
  have hU_src : U ⊆ φ.source := by
    rintro x ⟨y, hy, rfl⟩
    exact φ.map_target (hball_open_sub hy)
  -- Homeomorphism `Uo ≃ₜ Metric.ball c (2 * r)` and global chart `ψ` on `Uo`.
  have heBall_mem : ∀ x : Uo, φ x.1 ∈ Metric.ball c (2 * r) := fun x ↦ by
    rcases x.2 with ⟨y, hy, hyx⟩
    rwa [← hyx, φ.right_inv (hball_open_sub hy)]
  let eBall : Uo ≃ₜ Metric.ball c (2 * r) :=
    { toFun := fun x ↦ ⟨φ x.1, heBall_mem x⟩
      invFun := fun y ↦ ⟨φ.symm y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (φ.left_inv (hU_src x.2))
      right_inv := fun y ↦ Subtype.ext (φ.right_inv (hball_open_sub y.2))
      continuous_toFun := Continuous.subtype_mk
        ((φ.continuousOn.mono hU_src).comp_continuous continuous_subtype_val fun x ↦ x.2)
        heBall_mem
      continuous_invFun := Continuous.subtype_mk
        ((φ.continuousOn_symm.mono hball_open_sub).comp_continuous continuous_subtype_val
          fun y ↦ y.2) (fun y ↦ ⟨y.1, y.2, rfl⟩) }
  let _ : ContractibleSpace (Metric.ball c (2 * r)) :=
    (convex_ball c (2 * r)).contractibleSpace ⟨c, Metric.mem_ball_self (by linarith)⟩
  let _ : ContractibleSpace Uo := eBall.toHomotopyEquiv.contractibleSpace
  -- Fiber-coordinate continuous map `σ : Uo → E2`.
  let σ : C(Uo, E2) :=
    ⟨fun x ↦ (e (TotalSpace.mk' E2 x.1 (V x.1))).2,
      continuous_snd.comp
        ((e.continuousOn.comp_continuous (hV_cont.comp continuous_subtype_val)
          fun x ↦ by rw [e.source_eq]; exact hUe x.2))⟩
  have hσ_zero_iff : ∀ x : Uo, σ x = 0 ↔ V x.1 = 0 := fun x ↦ by
    have hx := hUe x.2
    have hlin := e.linear ℝ hx
    constructor
    · intro h0
      have hsymm : e.symm x.1 (σ x) = V x.1 := e.symm_apply_apply_mk hx (V x.1)
      rw [h0, ← e.symmL_apply (R := ℝ) hx, map_zero] at hsymm
      exact hsymm.symm
    · intro h0
      change (e (TotalSpace.mk' E2 x.1 (V x.1))).2 = 0
      rw [h0]
      exact hlin.map_zero
  -- Orientations on `Uo` and `E2`.
  let oM : HomologicalOrientation M E2 (1 + 1) := o.toHomologicalOrientation finrank_E2
  let oU : HomologicalOrientation Uo E2 (1 + 1) := oM.comap hU_open.isOpenEmbedding_subtypeVal
  let oE2 : HomologicalOrientation E2 E2 (1 + 1) :=
    HomologicalOrientation.ofSimplyConnectedSpace 0 (oE.localOrientation finrank_E2)
  have hoE2_zero : oE2 0 = oE.localOrientation finrank_E2 :=
    HomologicalOrientation.ofSimplyConnectedSpace_apply_self 0 (oE.localOrientation finrank_E2)
  -- Fibre `S = σ ⁻¹' {0}` is finite and corresponds bijectively to `Z = {x | V x = 0}`.
  let Z : Set M := {x : M | V x = 0}
  have hZU : Z ⊆ U :=
    hZ_sub.trans (Set.image_mono (Metric.ball_subset_ball (by linarith)))
  let S : Set Uo := σ ⁻¹' ({0} : Set E2)
  have hS_eq : S = (Subtype.val : Uo → M) ⁻¹' Z := by
    ext x
    simp [S, Z, hσ_zero_iff]
  have hS_fin : S.Finite := by
    rw [hS_eq]
    exact hZ_fin.preimage Subtype.val_injective.injOn
  -- Match `oU.localIndex oE2 σ x` with `sectionIndex V x.1` for every `x ∈ S`.
  have hidx_eq : ∀ x ∈ S,
      oU.localIndex oE2 σ x =
        o.toVectorBundleOrientation.sectionIndex finrank_E2 oM hV_cont x.1 := by
    intro x hxS
    have hxZ : V x.1 = 0 := (hσ_zero_iff x).mp hxS
    let W : Set M := U \ (Z \ {x.1})
    have hW_open : IsOpen W := hU_open.sdiff (hZ_fin.sdiff.isClosed)
    have hxW : x.1 ∈ W := ⟨x.2, fun h ↦ h.2 rfl⟩
    have hWU : W ⊆ U := sdiff_subset
    have hW_iso : ∀ y ∈ W, V y = 0 → y = x.1 := fun y hy h0 ↦
      by_contra fun hne ↦ hy.2 ⟨h0, hne⟩
    let W' : Set Uo := (Subtype.val : Uo → M) ⁻¹' W
    have hW'_open : IsOpen W' := hW_open.preimage continuous_subtype_val
    have hxW' : x ∈ W' := hxW
    have hW'_iso : ∀ y ∈ W', σ y = 0 → y = x := fun y hy h0 ↦
      Subtype.ext (hW_iso y.1 hy ((hσ_zero_iff y).mp h0))
    let iWU : C(W, Uo) := ⟨fun y ↦ ⟨y.1, hWU y.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩
    let σW : C(W, E2) := σ.comp iWU
    have hσW_pre : σW ⁻¹' ({0} : Set E2) ⊆ ({⟨x.1, hxW⟩} : Set W) := by
      intro y hy
      have hy0 : σ (iWU y) = 0 := by simpa [σW] using hy
      exact Subtype.ext (hW_iso y.1 y.2 ((hσ_zero_iff (iWU y)).mp hy0))
    have hsec := VectorBundleOrientation.localHomologyMap_eq_sectionIndex_smul
      o.toVectorBundleOrientation finrank_E2 oM hV_cont e hW_open hxW hW_iso (hWU.trans hUe)
      (fun y hy ↦ hoE y (hWU hy)) σW (fun _ ↦ rfl) hσW_pre
    -- Compare the `W`-excision and `W'`-excision orientations via the homeomorphism `W ≃ₜ W'`.
    let jWW' : C(W, W') :=
      ⟨fun y ↦ ⟨⟨y.1, hWU y.2⟩, y.2⟩,
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _⟩
    have hj_pre : jWW' ⁻¹' ({⟨x, hxW'⟩} : Set W') ⊆ ({⟨x.1, hxW⟩} : Set W) := by
      intro y hy
      exact Subtype.ext (congrArg (fun z : W' ↦ z.1.1) hy)
    have hj_orient :
        localHomologyMap R jWW' hj_pre (1 + 1)
            ((hW_open.isOpenEmbedding_subtypeVal.localOrientationEquiv
              ⟨x.1, hxW⟩ (1 + 1)).symm (oM x.1)).val =
          ((hW'_open.isOpenEmbedding_subtypeVal.localOrientationEquiv
            ⟨x, hxW'⟩ (1 + 1)).symm (oU x)).val := by
      have hinj1 := (ConcreteCategory.bijective_of_isIso
        (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) R
          hW'_open.isOpenEmbedding_subtypeVal ⟨x, hxW'⟩ (1 + 1)).hom).1
      have hinj2 := (ConcreteCategory.bijective_of_isIso
        (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) R
          hU_open.isOpenEmbedding_subtypeVal x (1 + 1)).hom).1
      apply hinj1
      apply hinj2
      rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyIsoOfIsOpenEmbedding_hom]
      have hiU_pre : (⟨Subtype.val, continuous_subtype_val⟩ : C(Uo, M)) ⁻¹' {x.1} ⊆ {x} := by
        intro z hz; exact Subtype.ext (Set.mem_singleton_iff.mp hz)
      have hiW'_pre : (⟨Subtype.val, continuous_subtype_val⟩ : C(W', Uo)) ⁻¹' {x} ⊆ {⟨x, hxW'⟩} :=
        by intro z hz; exact Subtype.ext (Set.mem_singleton_iff.mp hz)
      have hRHS :
          localHomologyMap R ⟨Subtype.val, continuous_subtype_val⟩ hiU_pre (1 + 1)
              (localHomologyMap R ⟨Subtype.val, continuous_subtype_val⟩ hiW'_pre (1 + 1)
                ((hW'_open.isOpenEmbedding_subtypeVal.localOrientationEquiv
                  ⟨x, hxW'⟩ (1 + 1)).symm (oU x)).val) = (oM x.1).val := by
        rw [hW'_open.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
            ⟨x, hxW'⟩ (oU x) hiW'_pre, HomologicalOrientation.comap_apply]
        exact hU_open.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
          x (oM x.1) hiU_pre
      refine Eq.trans ?_ hRHS.symm
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        localHomologyMap_comp, localHomologyMap_comp]
      have hcomp_eq :
          (⟨Subtype.val, hU_open.isOpenEmbedding_subtypeVal.continuous⟩ : C(Uo, M)).comp
              ((⟨Subtype.val, hW'_open.isOpenEmbedding_subtypeVal.continuous⟩ : C(W', Uo)).comp
                jWW') =
            (⟨Subtype.val, continuous_subtype_val⟩ : C(W, M)) := by
        ext y; rfl
      refine (ConcreteCategory.congr_hom ?_ _).trans
        (hW_open.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
          ⟨x.1, hxW⟩ (oM x.1) (fun z hz ↦ Subtype.ext (by simpa using hz)))
      congr 1
    have hcomp_σ : (σ.restrict W').comp jWW' = σW := by ext y; rfl
    rw [oU.localIndex_eq_iff oE2 finrank_E2 σ hxS hW'_open hxW' hW'_iso, hoE2_zero]
    rw [← hj_orient]
    have hσW'_pre : (σ.restrict W') ⁻¹' ({0} : Set E2) ⊆ {⟨x, hxW'⟩} := by
      intro z hz; exact Subtype.ext (hW'_iso z.1 z.2 (by simpa using hz))
    have hcomp_map :
        (localHomologyMap R (σ.restrict W') hσW'_pre (1 + 1))
          ((localHomologyMap R jWW' hj_pre (1 + 1))
            ((hW_open.isOpenEmbedding_subtypeVal.localOrientationEquiv
              ⟨x.1, hxW⟩ (1 + 1)).symm (oM x.1)).val) =
        (localHomologyMap R σW hσW_pre (1 + 1))
          ((hW_open.isOpenEmbedding_subtypeVal.localOrientationEquiv
            ⟨x.1, hxW⟩ (1 + 1)).symm (oM x.1)).val := by
      rw [← ConcreteCategory.comp_apply, localHomologyMap_comp]
      have hcomp_pre : ((σ.restrict W').comp jWW') ⁻¹' ({0} : Set E2) ⊆ {⟨x.1, hxW⟩} := by
        intro y hy; exact hj_pre (hσW'_pre hy)
      have hmap_eq :
          localHomologyMap R ((σ.restrict W').comp jWW') hcomp_pre (1 + 1) =
            localHomologyMap R σW hσW_pre (1 + 1) := by
        congr 1
      exact ConcreteCategory.congr_hom hmap_eq _
    exact hcomp_map.trans hsec
  -- Step 1: Total local degree of `σ` at `0` vanishes.
  have hdeg : oU.localDegree oE2 finrank_E2 σ 0 = 0 := by
    rw [oU.localDegree_eq_sum_localIndex oE2 finrank_E2 finrank_E2 σ hS_fin]
    have hsum_eq : ∑ x ∈ hS_fin.toFinset, oU.localIndex oE2 σ x =
        ∑ z ∈ hZ_fin.toFinset,
          o.toVectorBundleOrientation.sectionIndex finrank_E2 oM hV_cont z := by
      refine Finset.sum_bij (fun x _ ↦ x.1)
        (fun x hx ↦ hZ_fin.mem_toFinset.mpr ((hσ_zero_iff x).mp (hS_fin.mem_toFinset.mp hx)))
        (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
        (fun z hz ↦ ⟨⟨z, hZU (hZ_fin.mem_toFinset.mp hz)⟩,
          hS_fin.mem_toFinset.mpr ((hσ_zero_iff _).mpr (hZ_fin.mem_toFinset.mp hz)), rfl⟩)
        (fun x hx ↦ hidx_eq x (hS_fin.mem_toFinset.mp hx))
    rw [hsum_eq, hsum]
  have hmap_S : localHomologyMap R σ (subset_refl S) (1 + 1)
      (oU.fundamentalClassOn finrank_E2 hS_fin.isCompact) = 0 := by
    have h := (oU.localDegree_eq_iff oE2 finrank_E2 finrank_E2 σ hS_fin.isCompact).mp hdeg
    simpa only [zero_smul] using h
  -- Step 2: Build the global chart `ψ : OpenPartialHomeomorph Uo E2` and compact ball `K`.
  let ψ : OpenPartialHomeomorph Uo E2 :=
    { toFun := fun x ↦ φ x.1
      invFun := fun y ↦
        if hy : y ∈ Metric.ball c (2 * r) then eBall.symm ⟨y, hy⟩ else p₀'
      source := Set.univ
      target := Metric.ball c (2 * r)
      map_source' := fun x _ ↦ (eBall x).2
      map_target' := fun _ _ ↦ Set.mem_univ _
      left_inv' := fun x _ ↦ by
        have hmem : φ x.1 ∈ Metric.ball c (2 * r) := (eBall x).2
        simp only [dite_eq_left hmem]
        exact eBall.symm_apply_apply x
      right_inv' := fun y hy ↦ by
        simp only [dite_eq_left hy]
        exact φ.right_inv (hball_open_sub hy)
      open_source := isOpen_univ
      open_target := Metric.isOpen_ball
      continuousOn_toFun := (continuous_subtype_val.comp eBall.continuous).continuousOn
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact eBall.symm.continuous.congr fun y ↦ by
          rw [Set.domRestrict_apply, dite_eq_left y.2] }
  have hcb_sub : Metric.closedBall c r ⊆ ψ.target := Metric.closedBall_subset_ball (by linarith)
  let K : Set Uo := ψ.symm '' Metric.closedBall c r
  have hK_comp : IsCompact K :=
    (isCompact_closedBall c r).image_of_continuousOn (ψ.continuousOn_symm.mono hcb_sub)
  have hψp₀ : ψ p₀' = c := rfl
  have hp₀_cb : ψ p₀' ∈ Metric.closedBall c r := by
    rw [hψp₀]
    exact Metric.mem_closedBall_self (le_of_lt hr)
  have hp₀K : p₀' ∈ K := ⟨ψ p₀', hp₀_cb, ψ.left_inv (Set.mem_univ p₀')⟩
  have hSK : S ⊆ K := by
    intro x hxS
    have hxZ : x.1 ∈ Z := (hσ_zero_iff x).mp hxS
    rcases hZ_sub hxZ with ⟨y, hy_ball, hyx⟩
    have hy_cb : y ∈ Metric.closedBall c r := Metric.ball_subset_closedBall hy_ball
    have hy_2r : y ∈ Metric.ball c (2 * r) := hcb_sub hy_cb
    refine ⟨y, hy_cb, ?_⟩
    change (if hy : y ∈ Metric.ball c (2 * r) then eBall.symm ⟨y, hy⟩ else p₀') = x
    rw [dite_eq_left hy_2r]
    exact Subtype.ext hyx
  -- Step 3: `localHomologyMap R σ hSK 2` vanishes on ALL of `H₂(Uo, Uo \ K; R)`.
  have hmap_K_fund :
      localHomologyMap R σ hSK (1 + 1) (oU.fundamentalClassOn finrank_E2 hK_comp) = 0 := by
    have hres := oU.localHomologyRestriction_fundamentalClassOn_of_subset finrank_E2 hK_comp
      hS_fin.isCompact hSK
    rw [← hmap_S, ← hres, ← ConcreteCategory.comp_apply,
      localHomologyRestriction_comp_localHomologyMap]
  have hiso_K : IsIso (localHomologyRestriction R (singleton_subset_iff.mpr hp₀K) (1 + 1)) :=
    isIso_localHomologyRestriction_symm_image R ψ ((convex_closedBall c r).starConvex hp₀_cb)
      (isCompact_closedBall c r) hcb_sub (Set.mem_univ p₀') hp₀_cb (1 + 1)
  have hmap_K_zero : localHomologyMap R σ hSK (1 + 1) = 0 := by
    ext γ
    have hres_γ := (isLocalOrientation_iff _ _ _).1 (oU p₀').property
      (localHomologyRestriction R (singleton_subset_iff.mpr hp₀K) (1 + 1) γ)
    rcases hres_γ with ⟨k, hk⟩
    have hγ_eq : γ = k • oU.fundamentalClassOn finrank_E2 hK_comp := by
      apply (ConcreteCategory.bijective_of_isIso
        (localHomologyRestriction R (singleton_subset_iff.mpr hp₀K) (1 + 1))).1
      rw [map_zsmul, oU.localHomologyRestriction_fundamentalClassOn finrank_E2 hK_comp hp₀K, hk]
    simp only [hγ_eq, map_zsmul, hmap_K_fund, zsmul_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  -- Step 4: Transfer vanishing from `H₂(Uo, Uo \ K; R)` to `H₁(Uo \ K; R)` via `δ`.
  let P_dom : TopPair := TopPair.ofSubset (X := TopCat.of Uo) (Kᶜ : Set Uo)
  let P_cod : TopPair := TopPair.ofSubset (X := TopCat.of E2) (({0} : Set E2)ᶜ)
  let mapPair : P_dom ⟶ P_cod :=
    TopPair.ofSubsetMap (TopCat.ofHom σ)
      ((mapsTo_preimage (σ : Uo → E2) ({0} : Set E2)ᶜ).mono_left (compl_subset_compl.mpr hSK))
  have hPair_zero : TopPair.singularHomologyMap mapPair R (1 + 1) = 0 := by
    simpa only [localHomologyMap_def] using hmap_K_zero
  have hred_zero : (reducedSingularHomologyFunctor R 1).map (TopPair.Hom.snd mapPair) = 0 := by
    have hnat := TopPair.reducedSingularHomologyδ_naturality (R := R) mapPair 1
    rw [hPair_zero, Limits.zero_comp] at hnat
    let _ : ContractibleSpace P_dom.fst := ‹ContractibleSpace Uo›
    have _ : IsIso (P_dom.reducedSingularHomologyδ R 1) :=
      TopPair.isIso_reducedSingularHomologyδ_of_contractibleSpace P_dom R 1
    exact (cancel_epi (P_dom.reducedSingularHomologyδ R 1)).mp (by simpa using hnat)
  have hH1_R_zero :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map
        (TopPair.Hom.snd mapPair) = 0 := by
    have hnat := (reducedSingularHomologySuccIso R 0).hom.naturality (TopPair.Hom.snd mapPair)
    rw [hred_zero, Limits.zero_comp] at hnat
    exact (cancel_epi ((reducedSingularHomologySuccIso R 0).hom.app P_dom.snd)).mp
      (by simpa using hnat.symm)
  -- Step 5: Change coefficients `R = ULift ℤ ≅ ℤ` to get vanishing on `singularChains ℤ`.
  let eCoeff : R ≅ ModuleCat.of ℤ ℤ :=
    { hom := ModuleCat.ofHom
        { toFun := ULift.down, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      inv := ModuleCat.ofHom
        { toFun := ULift.up, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let eH := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso eCoeff
  have hH1_Z_zero :
      HomologicalComplex.homologyMap ((singularChains ℤ).map (TopPair.Hom.snd mapPair)) 1 = 0 := by
    change ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopPair.Hom.snd mapPair) = 0
    have hnat := eH.hom.naturality (TopPair.Hom.snd mapPair)
    have h0 : eH.hom.app P_dom.snd ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).map (TopPair.Hom.snd mapPair) =
        eH.hom.app P_dom.snd ≫ 0 := by
      rw [← hnat, hH1_R_zero, Limits.zero_comp, Limits.comp_zero]
    have _ : IsIso (eH.hom.app P_dom.snd) := (eH.app P_dom.snd).isIso_hom
    exact (cancel_epi (eH.hom.app P_dom.snd)).mp h0
  -- Step 6: Factor `f : C(annulus c r, Circle)` through `TopPair.Hom.snd mapPair`.
  have hgIn_mem1 : ∀ y : annulus c r, φ.symm y.1 ∈ U := fun y ↦
    ⟨y.1, Metric.mem_ball.mpr (by simpa [dist_eq_norm] using y.2.2), rfl⟩
  have hgIn_mem2 : ∀ y : annulus c r, (⟨φ.symm y.1, hgIn_mem1 y⟩ : Uo) ∈ Kᶜ := fun y ↦ by
    rintro ⟨z, hz_cb, hzx⟩
    have hz_2r : z ∈ Metric.ball c (2 * r) := hcb_sub hz_cb
    have hzy : φ.symm z = φ.symm y.1 := by
      have h1 := congrArg Subtype.val hzx
      change (if hz : z ∈ Metric.ball c (2 * r) then
        eBall.symm ⟨z, hz⟩ else p₀').1 = φ.symm y.1 at h1
      rw [dite_eq_left hz_2r] at h1
      exact h1
    have hzeq : z = y.1 := by
      have h2 := congrArg φ hzy
      rwa [φ.right_inv (hball_open_sub hz_2r),
        φ.right_inv (hball_open_sub (Metric.mem_ball.mpr
          (by simpa [dist_eq_norm] using y.2.2)))] at h2
    have hle : ‖y.1 - c‖ ≤ r := by
      rw [← hzeq]
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz_cb
    linarith [y.2.1]
  let gIn : C(annulus c r, P_dom.snd) :=
    ⟨fun y ↦ ⟨⟨φ.symm y.1, hgIn_mem1 y⟩, hgIn_mem2 y⟩,
      Continuous.subtype_mk
        (Continuous.subtype_mk
          ((φ.continuousOn_symm.mono hball_open_sub).comp_continuous continuous_subtype_val
            fun y ↦ Metric.mem_ball.mpr (by simpa [dist_eq_norm] using y.2.2)) hgIn_mem1)
        hgIn_mem2⟩
  have hgOut_mem : ∀ w : P_cod.snd, (‖w.1‖⁻¹ : ℝ) • e2ToC w.1 ∈ Submonoid.unitSphere ℂ := fun w ↦ by
    have hne : w.1 ≠ 0 := w.2
    have hnorm : ‖(‖w.1‖⁻¹ : ℝ) • e2ToC w.1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        e2ToC_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    exact mem_sphere_zero_iff_norm.mpr hnorm
  let gOut : C(P_cod.snd, Circle) :=
    ⟨fun w ↦ ⟨(‖w.1‖⁻¹ : ℝ) • e2ToC w.1, hgOut_mem w⟩,
      Continuous.subtype_mk
        (((continuous_subtype_val.norm.inv₀ fun w ↦ norm_ne_zero_iff.mpr w.2).smul
          (e2ToC.continuous.comp continuous_subtype_val))) hgOut_mem⟩
  let gInHom : TopCat.of ↥(annulus c r) ⟶ P_dom.snd :=
    TopCat.ofHom (X := TopCat.of ↥(annulus c r)) (Y := P_dom.snd) gIn
  let gOutHom : P_cod.snd ⟶ TopCat.of Circle :=
    TopCat.ofHom (X := P_cod.snd) (Y := TopCat.of Circle) gOut
  have hfac : TopCat.ofHom f = gInHom ≫ TopPair.Hom.snd mapPair ≫ gOutHom := by
    refine TopCat.ext fun y ↦ Subtype.ext ?_
    have hval := hf_eq y
    change (f y : ℂ) = (gOut (TopPair.Hom.snd mapPair (gIn y)) : ℂ)
    rw [hval]
    have harg : (TopPair.Hom.snd mapPair (gIn y) : ↥(({0} : Set E2)ᶜ)).1 =
        (e (TotalSpace.mk' E2 (φ.symm y.1) (V (φ.symm y.1)))).2 :=
      TopPair.ofSubsetMap_snd_apply _ _ (gIn y)
    change _ = (‖(TopPair.Hom.snd mapPair (gIn y) : ↥(({0} : Set E2)ᶜ)).1‖⁻¹ : ℝ) •
      e2ToC (TopPair.Hom.snd mapPair (gIn y) : ↥(({0} : Set E2)ᶜ)).1
    rw [harg]
  rw [hfac, Functor.map_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, hH1_Z_zero, Limits.zero_comp, Limits.comp_zero]

/-! ### Part 5: Main theorem -/

private lemma trivializationAt_mapOrientation_eq
    {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
    (o : TauCeti.Manifold.Orientation (𝓡 2) M (Fin 2)) (p₀ : M) :
    (trivializationAt E2 (TangentSpace (𝓡 2)) p₀).mapOrientation (Fin 2)
      (FiberBundle.mem_baseSet_trivializationAt' p₀) (o.toVectorBundleOrientation p₀) =
      o.orientationAt p₀ := by
  induction o using TauCeti.Manifold.Orientation.inductionOn with
  | _ l =>
    rw [TauCeti.Manifold.Orientation.toVectorBundleOrientation_mk,
      TauCeti.Manifold.Orientation.orientationAt_mk,
      TauCeti.Manifold.OrientationLift.toVectorBundleOrientation_apply,
      l.mapOrientation_orientationAt (mem_chart_source E2 p₀), l.orientationAt_eq]

/-- **Hopf converse for closed surfaces**: every compact, connected, orientable, Hausdorff smooth
surface with vanishing rational Euler characteristic `χ(M) = 0` admits a global `C^∞`
nowhere-vanishing tangent vector field. -/
theorem exists_nowhereZero_vectorField_of_eulerChar_eq_zero
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hO : TauCeti.Orientable (𝓡 2) M)
    (hchi : (TauCeti.bettiNumber ℚ M 0 : ℤ) - (TauCeti.bettiNumber ℚ M 1 : ℤ) +
      (TauCeti.bettiNumber ℚ M 2 : ℤ) = 0) :
    ∃ X : ∀ x : M, TangentSpace (𝓡 2) x,
      CMDiff ∞ (T% X) ∧ ∀ x : M, X x ≠ 0 := by
  classical
  let _ : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) M := by simpa using ‹IsManifold (𝓡 2) ∞ M›
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E2 M
  obtain ⟨⟨o'⟩⟩ := hO
  let o : TauCeti.Manifold.Orientation (𝓡 2) M (Fin 2) :=
    cast (by rw [finrank_E2]) o'
  obtain ⟨p₀⟩ : Nonempty M := inferInstance
  let φ := chartAt E2 p₀
  let c : E2 := φ p₀
  let e := trivializationAt E2 (TangentSpace (𝓡 2)) p₀
  let oE : _root_.Orientation ℝ E2 (Fin 2) := o.orientationAt p₀
  have hp₀e : p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p₀
  have hp₀φ : p₀ ∈ φ.source := mem_chart_source E2 p₀
  -- Step 1: Choose `r > 0` so `U = φ⁻¹(B(c, 2r))` lies in `e.baseSet` with orientation `oE`.
  have he_orient_p₀ : e.mapOrientation (Fin 2) hp₀e (o.toVectorBundleOrientation p₀) = oE :=
    trivializationAt_mapOrientation_eq o p₀
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ E2 := by simp
  have hev_orient : ∀ᶠ x in 𝓝 p₀,
      ∀ hx : x ∈ e.baseSet, e.mapOrientation (Fin 2) hx (o.toVectorBundleOrientation x) = oE := by
    filter_upwards [o.toVectorBundleOrientation.eventually_mapOrientation_eq hcard e hp₀e] with
      x hx hxe
    rw [hx hxe, he_orient_p₀]
  obtain ⟨W₀, hW₀_prop, hW₀_open, hp₀W₀⟩ := eventually_nhds_iff.mp hev_orient
  let W₁ : Set M := W₀ ∩ e.baseSet ∩ φ.source
  have hW₁_open : IsOpen W₁ := (hW₀_open.inter e.open_baseSet).inter φ.open_source
  have hp₀W₁ : p₀ ∈ W₁ := ⟨⟨hp₀W₀, hp₀e⟩, hp₀φ⟩
  have hφW₁_open : IsOpen (φ '' W₁) :=
    φ.isOpen_image_of_subset_source hW₁_open (fun _ hx ↦ hx.2)
  have hcφW₁ : c ∈ φ '' W₁ := ⟨p₀, hp₀W₁, rfl⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hφW₁_open c hcφW₁
  let r : ℝ := δ / 3
  have hr : 0 < r := by dsimp only [r]; linarith
  have hcb_sub_δ : Metric.closedBall c (2 * r) ⊆ Metric.ball c δ :=
    Metric.closedBall_subset_ball (by dsimp only [r]; linarith)
  have hball_target : Metric.closedBall c (2 * r) ⊆ φ.target :=
    hcb_sub_δ.trans (hδ_sub.trans (Set.image_subset_iff.mpr fun x hx ↦ φ.map_source hx.2))
  have hball_open_target : Metric.ball c (2 * r) ⊆ φ.target :=
    Metric.ball_subset_closedBall.trans hball_target
  let U : Set M := φ.symm '' Metric.ball c (2 * r)
  have hU_open : IsOpen U :=
    φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball hball_open_target
  have hU_sub_W₁ : U ⊆ W₁ := by
    rintro x ⟨y, hy, rfl⟩
    have hyφW₁ : y ∈ φ '' W₁ := hδ_sub (hcb_sub_δ (Metric.ball_subset_closedBall hy))
    rcases hyφW₁ with ⟨z, hzW₁, rfl⟩
    rwa [φ.left_inv hzW₁.2]
  have hUe : U ⊆ e.baseSet := hU_sub_W₁.trans fun _ hx ↦ hx.1.2
  have hUφ : U ⊆ φ.source := hU_sub_W₁.trans fun _ hx ↦ hx.2
  have hoE : ∀ x (hx : x ∈ U),
      e.mapOrientation (Fin 2) (hUe hx) (o.toVectorBundleOrientation x) = oE :=
    fun x hx ↦ hW₀_prop x (hU_sub_W₁ hx).1.1 (hUe hx)
  -- Step 2: Take a Morse function `f₀` and move all its critical points into `φ⁻¹(B(c, r))`.
  obtain ⟨f₀, hf₀⟩ := TauCeti.exists_isMorse (I := 𝓡 2) (M := M)
  let Z₀ : Finset M := hf₀.finite_criticalPoints.toFinset
  let eIdx : Fin Z₀.card ≃ Z₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe Z₀)).symm
  let pts₀ : Fin Z₀.card → M := fun i ↦ (eIdx i).1
  have hpts₀_inj : Function.Injective pts₀ := fun i j h ↦ eIdx.injective (Subtype.ext h)
  let pts₁ : Fin Z₀.card → M := fun i ↦
    φ.symm (c + (((i.1 : ℝ) / ((Z₀.card : ℝ) + 1)) * (r / 2)) • EuclideanSpace.single 0 1)
  have hpts₁_ball : ∀ i : Fin Z₀.card,
      c + (((i.1 : ℝ) / ((Z₀.card : ℝ) + 1)) * (r / 2)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
        ∈ Metric.ball c r := by
    intro i
    have hcoeff_nonneg : 0 ≤ ((i.1 : ℝ) / ((Z₀.card : ℝ) + 1)) * (r / 2) := by positivity
    have hdiv_lt : (i.1 : ℝ) / ((Z₀.card : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      have hi : (i.1 : ℝ) < (Z₀.card : ℝ) := Nat.cast_lt.mpr i.2
      linarith
    have hnorm :
        ‖(((i.1 : ℝ) / ((Z₀.card : ℝ) + 1)) * (r / 2)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖
          < r := by
      rw [norm_smul, Real.norm_of_nonneg hcoeff_nonneg, norm_single_zero, mul_one]
      nlinarith
    simpa [Metric.mem_ball, dist_eq_norm] using hnorm
  have hpts₁_inj : Function.Injective pts₁ := by
    intro i j h
    have hti : c + (((i.1 : ℝ) / ((Z₀.card : ℝ) + 1)) * (r / 2)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ φ.target :=
      hball_open_target (Metric.ball_subset_ball (by linarith) (hpts₁_ball i))
    have htj : c + (((j.1 : ℝ) / ((Z₀.card : ℝ) + 1)) * (r / 2)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ φ.target :=
      hball_open_target (Metric.ball_subset_ball (by linarith) (hpts₁_ball j))
    have h2 : c + (((i.1 : ℝ) / ((Z₀.card : ℝ) + 1)) * (r / 2)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
        c + (((j.1 : ℝ) / ((Z₀.card : ℝ) + 1)) * (r / 2)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      have hφ := congrArg φ h
      rwa [φ.right_inv hti, φ.right_inv htj] at hφ
    have hcoord := congrArg (fun v : E2 ↦ (v - c) 0) h2
    have hsingle0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
    simp only [add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul, hsingle0, mul_one] at hcoord
    have hden_ne : ((Z₀.card : ℝ) + 1) ≠ 0 := by positivity
    have hnat : (i.1 : ℝ) = (j.1 : ℝ) := by
      have hdiv : (i.1 : ℝ) / ((Z₀.card : ℝ) + 1) = (j.1 : ℝ) / ((Z₀.card : ℝ) + 1) :=
        mul_right_cancel₀ (by linarith : r / 2 ≠ 0) hcoord
      exact (div_left_inj₀ hden_ne).mp hdiv
    exact Fin.ext (Nat.cast_injective hnat)
  have hdim : (1 : Cardinal) < Module.rank ℝ E2 := by
    have hrk : Module.rank ℝ E2 = 2 := by
      rw [← Module.finrank_eq_rank, finrank_E2]
      norm_num
    rw [hrk]
    norm_num
  obtain ⟨Φ, _, _, _, _, hΦ_comp⟩ := TauCeti.exists_diffeotopy_final_comp_eq_of_isPreconnected
    (E := E2) (M := M) (n := (∞ : ℕ∞ω)) (m := (⊤ : ℕ∞)) hdim (by simp) (by simp)
    isOpen_univ isPreconnected_univ hpts₀_inj hpts₁_inj
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)
  let f : M → ℝ := f₀ ∘ Φ.final.symm
  have hΦ_ldiff : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Φ.final.symm : M → M) :=
    Φ.final.symm.isLocalDiffeomorph
  have hf_morse : IsMorse (𝓡 2) f := by
    refine isMorse_iff.mpr ⟨hf₀.contMDiff.comp Φ.final.symm.contMDiff, fun x hx ↦ ?_⟩
    have hx' : x ∈ criticalPoints (𝓡 2) f :=
      mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.mpr hx
    have hx₀ : Φ.final.symm x ∈ criticalPoints (𝓡 2) f₀ :=
      ((hΦ_ldiff x).mem_criticalPoints_comp_iff (by simp)).mp hx'
    exact ((hΦ_ldiff x).isManifoldNondegenerateCriticalPoint_comp_iff (by simp)).mpr
      (hf₀.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero (mem_criticalPoints.mp hx₀))
  have hcrit_sub : criticalPoints (𝓡 2) f ⊆ φ.symm '' Metric.ball c r := by
    intro x hx
    have hx₀ : Φ.final.symm x ∈ criticalPoints (𝓡 2) f₀ :=
      ((hΦ_ldiff x).mem_criticalPoints_comp_iff (by simp)).mp hx
    let i : Fin Z₀.card :=
      eIdx.symm ⟨Φ.final.symm x, hf₀.finite_criticalPoints.mem_toFinset.mpr hx₀⟩
    have hpt : pts₀ i = Φ.final.symm x := by
      simp [pts₀, i]
    have hx_eq : x = pts₁ i := by
      have h1 := congrFun hΦ_comp i
      simp only [Function.comp_apply, hpt, Diffeomorph.apply_symm_apply] at h1
      exact h1
    rw [hx_eq]
    exact ⟨_, hpts₁_ball i, rfl⟩
  -- Step 3: Take a smooth Riemannian metric and gradient `V = ∇f`; its total section index is 0.
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := 𝓡 2) (n := (⊤ : ℕ∞)) (B := M)
    (F := E2) (E := fun x : M ↦ TangentSpace (𝓡 2) x)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
  let V : ∀ x : M, TangentSpace (𝓡 2) x := Manifold.mgradient (𝓡 2) f
  have hV_smooth : CMDiff ∞ (T% V) :=
    Manifold.contMDiff_mgradient (n := ∞) (by simpa using hf_morse.contMDiff)
  have hV_cont : Continuous (T% V) := hV_smooth.continuous
  have hZ_eq : {x : M | V x = 0} = criticalPoints (𝓡 2) f := by
    ext x
    exact Manifold.mgradient_eq_zero_iff.trans mem_criticalPoints.symm
  have hZ_fin : {x : M | V x = 0}.Finite := hZ_eq ▸ hf_morse.finite_criticalPoints
  have hZ_sub : {x : M | V x = 0} ⊆ φ.symm '' Metric.ball c r := hZ_eq ▸ hcrit_sub
  have hsum_zero :
      ∑ z ∈ hZ_fin.toFinset,
        o.toVectorBundleOrientation.sectionIndex finrank_E2
          (o.toHomologicalOrientation finrank_E2) hV_cont z = 0 := by
    have hfinset : hZ_fin.toFinset = hf_morse.finite_criticalPoints.toFinset := by
      ext z
      simp [hZ_eq]
    rw [hfinset]
    have hcongr :
        ∑ z ∈ hf_morse.finite_criticalPoints.toFinset,
            o.toVectorBundleOrientation.sectionIndex finrank_E2
              (o.toHomologicalOrientation finrank_E2) hV_cont z =
          ∑ z ∈ hf_morse.finite_criticalPoints.toFinset,
            (-1 : ℤ) ^ manifoldMorseIndex (𝓡 2) f z :=
      Finset.sum_congr rfl fun z hz ↦
        sectionIndex_mgradient_eq_neg_one_pow_morseIndex o hf_morse hV_cont
          (hf_morse.finite_criticalPoints.mem_toFinset.mp hz)
    rw [hcongr, sum_morseIndex_eq_surfaceEulerChar hf_morse, hchi]
  -- Step 4: Express `V` in `e` over `annulus c r` and obtain a smooth angle lift.
  let v : E2 → E2 := fun y ↦ (e (TotalSpace.mk' E2 (φ.symm y) (V (φ.symm y)))).2
  have hv_smooth : ContDiffOn ℝ ∞ v (annulus c r) := by
    intro y₀ hy₀
    refine ContDiffAt.contDiffWithinAt ?_
    have hy₀_ball : y₀ ∈ Metric.ball c (2 * r) :=
      Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hy₀.2)
    have hφy₀U : φ.symm y₀ ∈ U := ⟨y₀, hy₀_ball, rfl⟩
    have hsec : ContMDiffAt (𝓡 2) 𝓘(ℝ, E2) ∞
        (fun x ↦ (e (TotalSpace.mk' E2 x (V x))).2) (φ.symm y₀) :=
      (e.contMDiffAt_section_iff (hUe hφy₀U)).mp (hV_smooth (φ.symm y₀))
    have hφsymm : ContMDiffAt 𝓘(ℝ, E2) (𝓡 2) ∞ φ.symm y₀ :=
      (contMDiffOn_chart_symm (H := E2) (I := 𝓡 2) (x := p₀)).contMDiffAt
        (φ.open_target.mem_nhds (hball_open_target hy₀_ball))
    exact (hsec.comp y₀ hφsymm).contDiffAt
  have hv_ne : ∀ y ∈ annulus c r, v y ≠ 0 := by
    intro y hy h0
    have hy_ball : y ∈ Metric.ball c (2 * r) :=
      Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hy.2)
    have hφyU : φ.symm y ∈ U := ⟨y, hy_ball, rfl⟩
    have hV0 : V (φ.symm y) = 0 := by
      have hsymm := e.symm_apply_apply_mk (hUe hφyU) (V (φ.symm y))
      have h0' : (e (TotalSpace.mk' E2 (φ.symm y) (V (φ.symm y)))).2 = 0 := h0
      rw [h0', ← e.symmL_apply (R := ℝ) (hUe hφyU), map_zero] at hsymm
      exact hsymm.symm
    rcases hZ_sub hV0 with ⟨z, hz_ball, hzy⟩
    have hz_t : z ∈ φ.target := hball_open_target (Metric.ball_subset_ball (by linarith) hz_ball)
    have hy_t : y ∈ φ.target := hball_open_target hy_ball
    have hzeq : z = y := by
      have h1 := congrArg φ hzy
      rwa [φ.right_inv hz_t, φ.right_inv hy_t] at h1
    rw [hzeq] at hz_ball
    have hlt : ‖y - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
    linarith [hy.1]
  have hfAnn_mem : ∀ y : annulus c r, (‖v y.1‖⁻¹ : ℝ) • e2ToC (v y.1) ∈ Submonoid.unitSphere ℂ := by
    intro y
    have hnorm : ‖(‖v y.1‖⁻¹ : ℝ) • e2ToC (v y.1)‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        e2ToC_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne y.1 y.2))]
    exact mem_sphere_zero_iff_norm.mpr hnorm
  let fAnn : C(annulus c r, Circle) :=
    ⟨fun y ↦ ⟨(‖v y.1‖⁻¹ : ℝ) • e2ToC (v y.1), hfAnn_mem y⟩,
      Continuous.subtype_mk
        (((hv_smooth.continuousOn.comp_continuous continuous_subtype_val fun y ↦ y.2).norm.inv₀
            fun y ↦ norm_ne_zero_iff.mpr (hv_ne y.1 y.2)).smul
          (e2ToC.continuous.comp
            (hv_smooth.continuousOn.comp_continuous continuous_subtype_val fun y ↦ y.2)))
        hfAnn_mem⟩
  have hH1_zero :
      HomologicalComplex.homologyMap ((singularChains ℤ).map (TopCat.ofHom fAnn)) 1 = 0 :=
    homologyMap_annulus_eq_zero_of_sum_sectionIndex_eq_zero o hr hball_target hUe hoE hV_cont
      hZ_fin hZ_sub hsum_zero fAnn (fun _ ↦ rfl)
  obtain ⟨θ, hθ_smooth, hθ_eq⟩ :=
    exists_smooth_angle_lift_of_homologyMap_eq_zero hr hv_smooth hv_ne fAnn (fun _ ↦ rfl) hH1_zero
  -- Step 5: Radially blend `v` to a nowhere-zero smooth field `w` on `B(c, 2r)` and glue.
  obtain ⟨w, hw_smooth, hw_ne, hw_outer⟩ :=
    exists_nowhereZero_extension_on_ball hr hv_smooth hv_ne hθ_smooth hθ_eq
  let X : ∀ x : M, TangentSpace (𝓡 2) x := fun x ↦
    if x ∈ U then e.symm x (w (φ x)) else V x
  -- Show `X` agrees with `V` outside the compact set `K₂ = φ⁻¹(closedBall c ((5/3)r))`.
  let K₂ : Set M := φ.symm '' Metric.closedBall c ((5 / 3) * r)
  have hK₂_sub_target : Metric.closedBall c ((5 / 3) * r) ⊆ φ.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball_target
  have hK₂_closed : IsClosed K₂ :=
    ((isCompact_closedBall c ((5 / 3) * r)).image_of_continuousOn
      (φ.continuousOn_symm.mono hK₂_sub_target)).isClosed
  have hX_eq_V : ∀ x ∈ K₂ᶜ, X x = V x := by
    intro x hx
    by_cases hxU : x ∈ U
    · simp only [X, ite_eq_left hxU]
      rcases hxU with ⟨y, hy_ball, rfl⟩
      have hy_t : y ∈ φ.target := hball_open_target hy_ball
      have hφy : φ (φ.symm y) = y := φ.right_inv hy_t
      have hge : (5 / 3) * r ≤ ‖y - c‖ := by
        by_contra hlt
        apply hx
        exact ⟨y, Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using le_of_not_ge hlt), rfl⟩
      rw [hφy, hw_outer y hy_ball hge]
      exact e.symm_apply_apply_mk (hUe ⟨y, hy_ball, rfl⟩) (V (φ.symm y))
    · simp [X, ite_eq_right hxU]
  have hX_ne : ∀ x : M, X x ≠ 0 := by
    intro x
    by_cases hxU : x ∈ U
    · simp only [X, ite_eq_left hxU]
      rcases hxU with ⟨y, hy_ball, rfl⟩
      have hφy : φ (φ.symm y) = y := φ.right_inv (hball_open_target hy_ball)
      rw [hφy]
      intro h0
      have h1 := congrArg (fun u : TangentSpace (𝓡 2) (φ.symm y) ↦
        (e (TotalSpace.mk' E2 (φ.symm y) u)).2) h0
      have hlin := e.linear ℝ (hUe ⟨y, hy_ball, rfl⟩)
      rw [congrArg Prod.snd (e.apply_mk_symm (hUe ⟨y, hy_ball, rfl⟩) (w y)), hlin.map_zero] at h1
      exact hw_ne y hy_ball h1
    · simp only [X, ite_eq_right hxU]
      intro h0
      exact hxU (hZ_sub h0 |> fun ⟨y, hy, h⟩ ↦ ⟨y, Metric.ball_subset_ball (by linarith) hy, h⟩)
  have hX_smooth : CMDiff ∞ (T% X) := by
    intro x
    by_cases hxU : x ∈ U
    · rw [e.contMDiffAt_section_iff (hUe hxU)]
      have hU_nhds : U ∈ 𝓝 x := hU_open.mem_nhds hxU
      have hev : (fun z ↦ (e (TotalSpace.mk' E2 z (X z))).2) =ᶠ[𝓝 x] (fun z ↦ w (φ z)) := by
        filter_upwards [hU_nhds] with z hz
        simp only [X, ite_eq_left hz]
        exact congrArg Prod.snd (e.apply_mk_symm (hUe hz) (w (φ z)))
      have hφx_ball : φ x ∈ Metric.ball c (2 * r) := by
        rcases hxU with ⟨y, hy, rfl⟩
        rwa [φ.right_inv (hball_open_target hy)]
      have hw_at : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ w (φ x) :=
        ((hw_smooth (φ x) hφx_ball).contDiffAt (Metric.isOpen_ball.mem_nhds hφx_ball)).contMDiffAt
      have hφ_at : ContMDiffAt (𝓡 2) 𝓘(ℝ, E2) ∞ φ x :=
        (contMDiffOn_chart (H := E2) (I := 𝓡 2) (x := p₀)).contMDiffAt
          (φ.open_source.mem_nhds (hUφ hxU))
      exact (hw_at.comp x hφ_at).congr_of_eventuallyEq hev
    · have hxK₂ : x ∈ K₂ᶜ := by
        intro hmem
        apply hxU
        rcases hmem with ⟨y, hy_cb, rfl⟩
        exact ⟨y, Metric.closedBall_subset_ball (by linarith) hy_cb, rfl⟩
      have hev : (T% X) =ᶠ[𝓝 x] (T% V) := by
        filter_upwards [hK₂_closed.isOpen_compl.mem_nhds hxK₂] with z hz
        exact congrArg (TotalSpace.mk' E2 z) (hX_eq_V z hz)
      exact (hV_smooth x).congr_of_eventuallyEq hev
  exact ⟨X, hX_smooth, hX_ne⟩

end Manifold

