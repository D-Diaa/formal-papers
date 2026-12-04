module

public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian

import Mathlib.Analysis.Normed.Affine.MazurUlam
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Pointwise Fractional Laplacian on Locally `C^{1,1}` Functions

For a real normed space `E` and (for fractional integral calculus) a finite-dimensional real inner
product space `E` with fractional order `0 < s < 1`, this module develops the pointwise theory of
`TauCeti.RealFracSobolev.fracLaplacianPointwise` on locally `C^{1,1}` functions in `L_s(E)`:

1. **Local `C^{1,1}` regularity (`MeasureTheory.IsLocC11On`)**: functions differentiable on `Ω`
   whose Fr\'echet derivative `fderiv ℝ u` is locally Lipschitz on balls inside `Ω`, with algebraic
   closure, containment of `C^2` functions on open sets, isometry invariance (Mazur--Ulam), and the
   quadratic second-difference estimate `|u(x + h) + u(x - h) - 2 u(x)| ≤ 2 L ‖h‖²`.
2. **Integrability and Cauchy principal value equivalence**: for `u ∈ C^{1,1}_{\mathrm{loc}}(Ω)
   ∩ L_s(E)` (`0 < s < 1`) and `x ∈ Ω`, the symmetric second-difference kernel is integrable and
   `fracLaplacianPointwise s u x` equals the Cauchy principal value
   `lim_{ε → 0⁺} c_{n, 2s} ∫_{B(x, ε)ᶜ} (u(x) - u(y)) / ‖x - y‖^{n + 2s} dy`.
3. **Linearity, symmetries, scaling, exterior formula, and global minimum principle**: additivity,
   scalar linearity, translation/isometry equivariance, `r^{2s}` scaling homogeneity, the exterior
   kernel formula on vanishing balls, and the global strong minimum principle.

## Main declarations

* `MeasureTheory.IsLocC11On`, `MeasureTheory.isLocC11On_iff`, `MeasureTheory.isLocC11On_const`,
  `MeasureTheory.IsLocC11On.isOpen`, `MeasureTheory.IsLocC11On.mono`,
  `MeasureTheory.IsLocC11On.add`, `MeasureTheory.IsLocC11On.sub`, `MeasureTheory.IsLocC11On.neg`,
  `MeasureTheory.IsLocC11On.const_mul`, `MeasureTheory.IsLocC11On.mul`,
  `MeasureTheory.IsLocC11On.continuousOn`, `MeasureTheory.IsLocC11On.of_contDiffOn_two`,
  `MeasureTheory.IsLocC11On.comp_isometryEquiv`,
  `MeasureTheory.abs_second_diff_le_of_lipschitzOn_fderiv`.
* `MeasureTheory.integrable_second_diff_of_isLocC11On`,
  `MeasureTheory.integrableOn_diff_compl_closedBall`,
  `MeasureTheory.tendsto_cauchyPV_fracLaplacianPointwise`.
* `MeasureTheory.fracLaplacianPointwise_add`, `MeasureTheory.fracLaplacianPointwise_sub`,
  `MeasureTheory.fracLaplacianPointwise_neg`, `MeasureTheory.fracLaplacianPointwise_const_mul`,
  `MeasureTheory.fracLaplacianPointwise_const`,
  `MeasureTheory.fracLaplacianPointwise_comp_add_right`,
  `MeasureTheory.fracLaplacianPointwise_comp_sub_right`,
  `MeasureTheory.fracLaplacianPointwise_comp_linearIsometryEquiv`,
  `MeasureTheory.fracLaplacianPointwise_comp_isometryEquiv`,
  `MeasureTheory.fracLaplacianPointwise_comp_smul`,
  `MeasureTheory.fracLaplacianPointwise_comp_inv_smul`,
  `MeasureTheory.fracLaplacianPointwise_eq_exterior_of_eq_zero_on_ball`,
  `MeasureTheory.fracLaplacianPointwise_nonpos_of_le`,
  `MeasureTheory.ae_eq_of_fracLaplacianPointwise_eq_zero_of_le`.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Metric Set TauCeti.RealFracSobolev
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ENNReal InnerProductSpace NNReal Pointwise Real Topology

section LocC11

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local `C^{1,1}` regularity of `u : E → ℝ` on a set `Ω`: `u` is Fr\'echet differentiable on `Ω`
and every `x ∈ Ω` admits an open ball `ball x r ⊆ Ω` on which `fderiv ℝ u` is Lipschitz. -/
def IsLocC11On (u : E → ℝ) (Ω : Set E) : Prop :=
  DifferentiableOn ℝ u Ω ∧
    ∀ x ∈ Ω, ∃ r > 0, ∃ L : ℝ≥0, ball x r ⊆ Ω ∧ LipschitzOnWith L (fderiv ℝ u) (ball x r)

@[simp, grind =]
theorem isLocC11On_iff (u : E → ℝ) (Ω : Set E) :
    IsLocC11On u Ω ↔
      DifferentiableOn ℝ u Ω ∧
        ∀ x ∈ Ω, ∃ r > 0, ∃ L : ℝ≥0, ball x r ⊆ Ω ∧ LipschitzOnWith L (fderiv ℝ u) (ball x r) :=
  Iff.rfl

/-- Any set `Ω` carrying a locally `C^{1,1}` function is open. -/
theorem IsLocC11On.isOpen {u : E → ℝ} {Ω : Set E} (hu : IsLocC11On u Ω) : IsOpen Ω :=
  Metric.isOpen_iff.mpr fun x hx ↦ let ⟨r, hr, _, hball, _⟩ := hu.2 x hx; ⟨r, hr, hball⟩

private theorem IsLocC11On.differentiableAt {u : E → ℝ} {Ω : Set E} (hu : IsLocC11On u Ω)
    {x : E} (hx : x ∈ Ω) : DifferentiableAt ℝ u x :=
  hu.1.differentiableAt (hu.isOpen.mem_nhds hx)

/-- Every locally `C^{1,1}` function on `Ω` is continuous on `Ω`. -/
theorem IsLocC11On.continuousOn {u : E → ℝ} {Ω : Set E} (hu : IsLocC11On u Ω) :
    ContinuousOn u Ω := hu.1.continuousOn

omit [NormedSpace ℝ E] in
private theorem lipschitzOnWith_congr {F : Type*} [PseudoMetricSpace F] {s : Set E} {L : ℝ≥0}
    {f g : E → F} (hf : LipschitzOnWith L f s) (hfg : EqOn f g s) : LipschitzOnWith L g s :=
  LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
    rw [← hfg hy, ← hfg hz]; exact hf.dist_le_mul y hy z hz

/-- Every constant function is locally `C^{1,1}` on any open set `Ω`. -/
theorem isLocC11On_const {Ω : Set E} (hΩ : IsOpen Ω) (c : ℝ) : IsLocC11On (fun _ : E ↦ c) Ω :=
  ⟨differentiableOn_const c, fun x hx ↦
    let ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    ⟨r, hr, 0, hball, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩⟩

/-- Restriction of a locally `C^{1,1}` function to an open subset `Ω' ⊆ Ω`. -/
theorem IsLocC11On.mono {u : E → ℝ} {Ω Ω' : Set E} (hu : IsLocC11On u Ω)
    (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) : IsLocC11On u Ω' := by
  refine ⟨hu.1.mono hsub, fun x hx ↦ ?_⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hΩ' x hx
  obtain ⟨r₂, hr₂, L, _, hlip⟩ := hu.2 x (hsub hx)
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, L, (ball_subset_ball (min_le_left r₁ r₂)).trans hball₁,
    hlip.mono (ball_subset_ball (min_le_right r₁ r₂))⟩

/-- Closure of `IsLocC11On` under pointwise negation. -/
theorem IsLocC11On.neg {u : E → ℝ} {Ω : Set E} (hu : IsLocC11On u Ω) : IsLocC11On (-u) Ω := by
  refine ⟨hu.1.neg, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, L, hball, hlip⟩ := hu.2 x hx
  exact ⟨r, hr, L, hball, lipschitzOnWith_congr hlip.neg fun _ _ ↦ fderiv_neg.symm⟩

/-- Closure of `IsLocC11On` under scalar multiplication. -/
theorem IsLocC11On.const_mul {u : E → ℝ} {Ω : Set E} (hu : IsLocC11On u Ω) (c : ℝ) :
    IsLocC11On (fun y ↦ c * u y) Ω := by
  refine ⟨hu.1.const_mul c, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, L, hball, hlip⟩ := hu.2 x hx
  refine ⟨r, hr, ‖c‖₊ * L, hball, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [fderiv_const_mul (hu.differentiableAt (hball hy)),
    fderiv_const_mul (hu.differentiableAt (hball hz)), dist_eq_norm, ← smul_sub, norm_smul]
  have hd := hlip.dist_le_mul y hy z hz; rw [dist_eq_norm] at hd
  calc ‖c‖ * ‖fderiv ℝ u y - fderiv ℝ u z‖ ≤ ‖c‖ * ((L : ℝ) * dist y z) :=
        mul_le_mul_of_nonneg_left hd (norm_nonneg c)
    _ = ((‖c‖₊ * L : ℝ≥0) : ℝ) * dist y z := by push_cast; ring

/-- Closure of `IsLocC11On` under pointwise addition. -/
theorem IsLocC11On.add {u v : E → ℝ} {Ω : Set E} (hu : IsLocC11On u Ω) (hv : IsLocC11On v Ω) :
    IsLocC11On (u + v) Ω := by
  refine ⟨hu.1.add hv.1, fun x hx ↦ ?_⟩
  obtain ⟨r₁, hr₁, L₁, hball₁, hlip₁⟩ := hu.2 x hx
  obtain ⟨r₂, hr₂, L₂, hball₂, hlip₂⟩ := hv.2 x hx
  set r : ℝ := min r₁ r₂
  have hsub₁ : ball x r ⊆ ball x r₁ := ball_subset_ball (min_le_left r₁ r₂)
  have hsub₂ : ball x r ⊆ ball x r₂ := ball_subset_ball (min_le_right r₁ r₂)
  exact ⟨r, lt_min hr₁ hr₂, L₁ + L₂, hsub₁.trans hball₁,
    lipschitzOnWith_congr ((hlip₁.mono hsub₁).add (hlip₂.mono hsub₂)) fun y hy ↦
      (fderiv_add (hu.differentiableAt (hball₁ (hsub₁ hy)))
        (hv.differentiableAt (hball₂ (hsub₂ hy)))).symm⟩

/-- Closure of `IsLocC11On` under pointwise subtraction. -/
theorem IsLocC11On.sub {u v : E → ℝ} {Ω : Set E} (hu : IsLocC11On u Ω) (hv : IsLocC11On v Ω) :
    IsLocC11On (u - v) Ω := by simpa only [sub_eq_add_neg] using hu.add hv.neg

omit [NormedSpace ℝ E] in
private theorem nnnorm_le_on_ball_of_lipschitzOn {F : Type*} [NormedAddCommGroup F]
    {f : E → F} {x : E} {r : ℝ} {L : ℝ≥0} (hr : 0 < r) (hlip : LipschitzOnWith L f (ball x r))
    {y : E} (hy : y ∈ ball x r) : ‖f y‖₊ ≤ ‖f x‖₊ + L * ⟨r, hr.le⟩ := by
  have hd : dist (f y) (f x) ≤ (L : ℝ) * dist y x := hlip.dist_le_mul y hy x (mem_ball_self hr)
  have hdx : dist y x ≤ r := (mem_ball.mp hy).le
  have htri : ‖f y‖ ≤ ‖f x‖ + dist (f y) (f x) := by
    rw [dist_eq_norm]; calc ‖f y‖ = ‖f x + (f y - f x)‖ := by abel_nf
      _ ≤ ‖f x‖ + ‖f y - f x‖ := norm_add_le _ _
  change (‖f y‖ : ℝ) ≤ (‖f x‖ : ℝ) + (L : ℝ) * r; nlinarith [L.coe_nonneg]

private theorem lipschitzOnWith_smul_of_bounds {s : Set E} {a : E → ℝ} {F : E → E →L[ℝ] ℝ}
    {Ba La BF LF : ℝ≥0} (ha_bd : ∀ y ∈ s, ‖a y‖₊ ≤ Ba) (ha_lip : LipschitzOnWith La a s)
    (hF_bd : ∀ y ∈ s, ‖F y‖₊ ≤ BF) (hF_lip : LipschitzOnWith LF F s) :
    LipschitzOnWith (Ba * LF + La * BF) (fun y ↦ a y • F y) s := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  have h1 : ‖a y • (F y - F z)‖ ≤ (Ba : ℝ) * ((LF : ℝ) * dist y z) := by
    rw [norm_smul]; exact mul_le_mul (ha_bd y hy)
      (by simpa [dist_eq_norm] using hF_lip.dist_le_mul y hy z hz) (norm_nonneg _) Ba.coe_nonneg
  have h2 : ‖(a y - a z) • F z‖ ≤ ((La : ℝ) * dist y z) * (BF : ℝ) := by
    rw [norm_smul]; exact mul_le_mul (by simpa [dist_eq_norm] using ha_lip.dist_le_mul y hy z hz)
      (hF_bd z hz) (norm_nonneg _) (mul_nonneg La.coe_nonneg dist_nonneg)
  rw [dist_eq_norm, show a y • F y - a z • F z = a y • (F y - F z) + (a y - a z) • F z by
    rw [smul_sub, sub_smul]; abel]
  calc ‖a y • (F y - F z) + (a y - a z) • F z‖
      ≤ ‖a y • (F y - F z)‖ + ‖(a y - a z) • F z‖ := norm_add_le _ _
    _ ≤ (Ba : ℝ) * ((LF : ℝ) * dist y z) + ((La : ℝ) * dist y z) * (BF : ℝ) := add_le_add h1 h2
    _ = ((Ba * LF + La * BF : ℝ≥0) : ℝ) * dist y z := by push_cast; ring

/-- Closure of `IsLocC11On` under pointwise multiplication. -/
theorem IsLocC11On.mul {u v : E → ℝ} {Ω : Set E} (hu : IsLocC11On u Ω) (hv : IsLocC11On v Ω) :
    IsLocC11On (u * v) Ω := by
  refine ⟨hu.1.mul hv.1, fun x hx ↦ ?_⟩
  obtain ⟨r₁, hr₁, L₁, hball₁, hlip₁⟩ := hu.2 x hx
  obtain ⟨r₂, hr₂, L₂, hball₂, hlip₂⟩ := hv.2 x hx
  set r : ℝ := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
  have hball : ball x r ⊆ Ω := (ball_subset_ball (min_le_left r₁ r₂)).trans hball₁
  have hlip₁' := hlip₁.mono (ball_subset_ball (min_le_left r₁ r₂))
  have hlip₂' := hlip₂.mono (ball_subset_ball (min_le_right r₁ r₂))
  let rNN : ℝ≥0 := ⟨r, hr.le⟩
  let M₁ : ℝ≥0 := ‖fderiv ℝ u x‖₊ + L₁ * rNN; let M₂ : ℝ≥0 := ‖fderiv ℝ v x‖₊ + L₂ * rNN
  have hbd_du : ∀ y ∈ ball x r, ‖fderiv ℝ u y‖₊ ≤ M₁ := fun _ ↦
    nnnorm_le_on_ball_of_lipschitzOn hr hlip₁'
  have hbd_dv : ∀ y ∈ ball x r, ‖fderiv ℝ v y‖₊ ≤ M₂ := fun _ ↦
    nnnorm_le_on_ball_of_lipschitzOn hr hlip₂'
  have hlip_u := (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun _ hy ↦ hu.differentiableAt (hball hy)) hbd_du
  have hlip_v := (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun _ hy ↦ hv.differentiableAt (hball hy)) hbd_dv
  exact ⟨r, hr, ((‖u x‖₊ + M₁ * rNN) * L₂ + M₁ * M₂) + ((‖v x‖₊ + M₂ * rNN) * L₁ + M₂ * M₁), hball,
    lipschitzOnWith_congr
      ((lipschitzOnWith_smul_of_bounds (fun _ ↦ nnnorm_le_on_ball_of_lipschitzOn hr hlip_u)
          hlip_u hbd_dv hlip₂').add
        (lipschitzOnWith_smul_of_bounds (fun _ ↦ nnnorm_le_on_ball_of_lipschitzOn hr hlip_v)
          hlip_v hbd_du hlip₁')) fun y hy ↦
      (((hu.differentiableAt (hball hy)).hasFDerivAt.mul
        (hv.differentiableAt (hball hy)).hasFDerivAt).fderiv).symm⟩

/-- Every `C^2` function on an open set `Ω` is locally `C^{1,1}` on `Ω`. -/
theorem IsLocC11On.of_contDiffOn_two {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) : IsLocC11On u Ω := by
  refine ⟨hu.differentiableOn (by norm_num), fun x hx ↦ ?_⟩
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hfd2 := hfd.continuousOn_fderiv_of_isOpen hΩ le_rfl
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hΩ x hx
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    Metric.continuousAt_iff.mp (hfd2.continuousAt (hΩ.mem_nhds hx)) 1 zero_lt_one
  set r : ℝ := min r₁ r₂
  have hball : ball x r ⊆ Ω := (ball_subset_ball (min_le_left r₁ r₂)).trans hball₁
  refine ⟨r, lt_min hr₁ hr₂, ‖fderiv ℝ (fderiv ℝ u) x‖₊ + 1, hball,
    (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun _ hy ↦ (hfd.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds (hball hy)))
      fun y hy ↦ ?_⟩
  have hy2 : ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ < 1 := by
    simpa only [dist_eq_norm] using hball₂ (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right r₁ r₂))
  change (‖fderiv ℝ (fderiv ℝ u) y‖ : ℝ) ≤ (‖fderiv ℝ (fderiv ℝ u) x‖ : ℝ) + 1
  calc ‖fderiv ℝ (fderiv ℝ u) y‖
      = ‖fderiv ℝ (fderiv ℝ u) x + (fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x)‖ := by
        abel_nf
    _ ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ + ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ :=
        norm_add_le _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ + 1 := by linarith

/-- Local `C^{1,1}` regularity is invariant under composition with a surjective isometry
`e : E ≃ᵢ E` (via the Mazur--Ulam theorem). -/
theorem IsLocC11On.comp_isometryEquiv {u : E → ℝ} {Ω : Set E} (e : E ≃ᵢ E)
    (hu : IsLocC11On u Ω) : IsLocC11On (u ∘ e) (e ⁻¹' Ω) := by
  let A : E ≃ₗᵢ[ℝ] E := e.toRealLinearIsometryEquiv
  let AL : E →L[ℝ] E := A.toLinearIsometry.toContinuousLinearMap
  have he_fderiv : ∀ y : E, HasFDerivAt e AL y := fun y ↦ by
    have hfun : (e : E → E) = fun z ↦ AL z + e 0 := by ext z; simp [AL, A]
    rw [hfun]; simpa using AL.hasFDerivAt.add_const (e 0)
  refine ⟨fun y hy ↦ ((hu.differentiableAt hy).hasFDerivAt.comp y
    (he_fderiv y)).differentiableAt.differentiableWithinAt, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, L, hball, hlip⟩ := hu.2 (e x) hx
  have hball_pre : ball x r ⊆ e ⁻¹' Ω := fun y hy ↦
    hball (by rw [mem_ball, e.dist_eq]; exact mem_ball.mp hy)
  refine ⟨r, hr, L, hball_pre, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hfy : fderiv ℝ (u ∘ e) y = (fderiv ℝ u (e y)).comp AL :=
    ((hu.differentiableAt (hball_pre hy)).hasFDerivAt.comp y (he_fderiv y)).fderiv
  have hfz : fderiv ℝ (u ∘ e) z = (fderiv ℝ u (e z)).comp AL :=
    ((hu.differentiableAt (hball_pre hz)).hasFDerivAt.comp z (he_fderiv z)).fderiv
  have hAnorm : ‖AL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [AL]
  rw [dist_eq_norm, hfy, hfz, ← ContinuousLinearMap.sub_comp]
  calc ‖(fderiv ℝ u (e y) - fderiv ℝ u (e z)).comp AL‖
      ≤ ‖fderiv ℝ u (e y) - fderiv ℝ u (e z)‖ * ‖AL‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ u (e y) - fderiv ℝ u (e z)‖ * 1 :=
        mul_le_mul_of_nonneg_left hAnorm (norm_nonneg _)
    _ = dist (fderiv ℝ u (e y)) (fderiv ℝ u (e z)) := by rw [mul_one, dist_eq_norm]
    _ ≤ (L : ℝ) * dist (e y) (e z) := hlip.dist_le_mul (e y)
        (by rw [mem_ball, e.dist_eq]; exact mem_ball.mp hy) (e z)
        (by rw [mem_ball, e.dist_eq]; exact mem_ball.mp hz)
    _ = (L : ℝ) * dist y z := by rw [e.dist_eq]

/-- **Quadratic second-difference bound**: if `u` is differentiable on `ball x r` and `fderiv ℝ u`
is `L`-Lipschitz on `ball x r`, then `|u (x + h) + u (x - h) - 2 * u x| ≤ 2 * L * ‖h‖ ^ 2` for
every `‖h‖ < r`. -/
theorem abs_second_diff_le_of_lipschitzOn_fderiv {u : E → ℝ} {x : E} {r : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (hdiff : DifferentiableOn ℝ u (ball x r))
    (hlip : LipschitzOnWith L (fderiv ℝ u) (ball x r)) {h : E} (hh : ‖h‖ < r) :
    |u (x + h) + u (x - h) - 2 * u x| ≤ (2 * (L : ℝ)) * ‖h‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ u (x + t • h) + u (x - t • h) - 2 * u x
  let g' : ℝ → ℝ := fun t ↦ (fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)) h
  have hmem_pos : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ ball x r := fun t ht ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    rcases eq_or_lt_of_le ht.1 with rfl | _
    · simpa using hr
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) ht.2) hh
  have hmem_neg : ∀ t ∈ Icc (0 : ℝ) 1, x - t • h ∈ ball x r := fun t ht ↦ by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) ht.2) hh
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ x + τ • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 : HasDerivAt (fun τ : ℝ ↦ x - τ • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub x
    have hf1 := (hdiff.differentiableAt (isOpen_ball.mem_nhds (hmem_pos t ht))).hasFDerivAt
      |>.comp_hasDerivAt t h1
    have hf2 : HasDerivAt (fun τ : ℝ ↦ u (x - τ • h)) (-(fderiv ℝ u (x - t • h) h)) t := by
      simpa [Function.comp_def] using
        (hdiff.differentiableAt (isOpen_ball.mem_nhds (hmem_neg t ht))).hasFDerivAt
          |>.comp_hasDerivAt t h2
    exact ((hf1.add hf2).sub_const (2 * u x)).hasDerivWithinAt.congr_deriv
      (by simp [g', sub_eq_add_neg])
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ (2 * (L : ℝ)) * ‖h‖ ^ 2 := fun t ht ↦ by
    have hlip_t : ‖fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)‖ ≤
        (L : ℝ) * ‖(x + t • h) - (x - t • h)‖ := by
      simpa only [dist_eq_norm] using
        hlip.dist_le_mul (x + t • h) (hmem_pos t ht) (x - t • h) (hmem_neg t ht)
    have hdist : ‖(x + t • h) - (x - t • h)‖ ≤ 2 * ‖h‖ := by
      have heq : (x + t • h) - (x - t • h) = (2 * t) • h := by
        calc (x + t • h) - (x - t • h) = t • h + t • h := by abel
          _ = (2 * t) • h := by rw [← add_smul]; ring_nf
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]; nlinarith [ht.2, norm_nonneg h]
    calc ‖g' t‖ ≤ ‖fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ ((L : ℝ) * ‖(x + t • h) - (x - t • h)‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hlip_t (norm_nonneg h)
      _ ≤ ((L : ℝ) * (2 * ‖h‖)) * ‖h‖ := by gcongr
      _ = (2 * (L : ℝ)) * ‖h‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hg1 : g 1 = u (x + h) + u (x - h) - 2 * u x := by simp [g]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs] at hmvt
  simpa using hmvt

end LocC11

section CauchyPV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem measurePreserving_sub_left_volume (x : E) :
    MeasurePreserving (fun h : E ↦ x - h) volume volume := by
  have hfun : (fun h : E ↦ x - h) = (fun z : E ↦ x + z) ∘ (fun h : E ↦ -h) := by
    ext h; simp [sub_eq_add_neg]
  rw [hfun]
  exact (measurePreserving_add_left (volume : Measure E) x).comp (Measure.measurePreserving_neg _)

private theorem integrableOn_add_sub_shift {f : E → ℝ} {S₀ Sx : Set E} {x : E} {α : ℝ}
    (hS₀ : MeasurableSet S₀) (hpre_add : (fun h : E ↦ x + h) ⁻¹' Sx = S₀)
    (hpre_sub : (fun h : E ↦ x - h) ⁻¹' Sx = S₀)
    (hf : IntegrableOn (fun y : E ↦ f y / ‖x - y‖ ^ α) Sx volume) :
    IntegrableOn (fun h : E ↦ f (x + h) / ‖h‖ ^ α) S₀ volume ∧
    IntegrableOn (fun h : E ↦ f (x - h) / ‖h‖ ^ α) S₀ volume ∧
    ∫ y in Sx, f y / ‖x - y‖ ^ α = ∫ h in S₀, f (x + h) / ‖h‖ ^ α ∧
    ∫ y in Sx, f y / ‖x - y‖ ^ α = ∫ h in S₀, f (x - h) / ‖h‖ ^ α := by
  have h1 := ((measurePreserving_add_left (volume : Measure E) x).integrableOn_comp_preimage
    (MeasurableEquiv.addLeft x).measurableEmbedding).mpr hf
  have h2 := ((measurePreserving_sub_left_volume x).integrableOn_comp_preimage
    (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hf
  have h3 := (measurePreserving_add_left (volume : Measure E) x).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding (fun y : E ↦ f y / ‖x - y‖ ^ α) Sx
  have h4 := (measurePreserving_sub_left_volume x).setIntegral_preimage_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding (fun y : E ↦ f y / ‖x - y‖ ^ α) Sx
  rw [hpre_add] at h1 h3; rw [hpre_sub] at h2 h4
  refine ⟨h1.congr_fun (fun _ _ ↦ by simp [sub_add_cancel_left, norm_neg]) hS₀,
    h2.congr_fun (fun _ _ ↦ by simp [sub_sub_cancel]) hS₀,
    h3.symm.trans (setIntegral_congr_fun hS₀ fun _ _ ↦ by simp [sub_add_cancel_left, norm_neg]),
    h4.symm.trans (setIntegral_congr_fun hS₀ fun _ _ ↦ by simp [sub_sub_cancel])⟩

/-- **Integrability of the symmetric second-difference kernel**: if `0 < s < 1`, `u` is locally
`C^{1,1}` on `Ω` and belongs to `L_s(E)`, and `x ∈ Ω`, then
`h ↦ (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ (n + 2s)` is integrable on `E`. -/
theorem integrable_second_diff_of_isLocC11On {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} {u : E → ℝ} (hu_c11 : IsLocC11On u Ω) (hu_ls : MemWeightedLs s u)
    {x : E} (hx : x ∈ Ω) :
    Integrable (fun h : E ↦
      (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα_pos : 0 < α := by positivity
  obtain ⟨r, hr, L, hball, hlip⟩ := hu_c11.2 x hx
  have hm_all : AEStronglyMeasurable
      (fun h : E ↦ (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α) volume :=
    ((((hu_ls.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_left volume x)).add
      (hu_ls.aestronglyMeasurable.comp_measurePreserving (measurePreserving_sub_left_volume x))).sub
      aestronglyMeasurable_const).mul
      (measurable_norm.pow_const α).inv.aestronglyMeasurable).congr
      (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  have hint_ball : IntegrableOn (fun h : E ↦ (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α)
      (ball (0 : E) r) volume := by
    refine ((TauCeti.integrableOn_norm_rpow_ball (mu := (volume : Measure E))
      (s := 2 - α) (by dsimp only [α]; linarith)).const_mul (2 * (L : ℝ))).mono' hm_all.restrict
      ((ae_restrict_iff' isOpen_ball.measurableSet).mpr (.of_forall fun h hh ↦ ?_))
    have hsec := abs_second_diff_le_of_lipschitzOn_fderiv hr (hu_c11.1.mono hball) hlip
      (by simpa [mem_ball, dist_zero_right] using hh)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) α)]
    by_cases h0 : h = 0
    · subst h0; simp only [norm_zero, Real.zero_rpow hα_pos.ne', div_zero]; positivity
    · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr h0
      calc |u (x + h) + u (x - h) - 2 * u x| / ‖h‖ ^ α
          ≤ ((2 * (L : ℝ)) * ‖h‖ ^ 2) / ‖h‖ ^ α := by gcongr
        _ = (2 * (L : ℝ)) * (‖h‖ ^ (2 : ℝ) / ‖h‖ ^ α) := by rw [Real.rpow_two]; ring
        _ = (2 * (L : ℝ)) * ‖h‖ ^ (2 - α) := by rw [← Real.rpow_sub hnp]
  have hpre_add : (fun h : E ↦ x + h) ⁻¹' (ball x r)ᶜ = (ball (0 : E) r)ᶜ := by
    ext h; simp [mem_ball, dist_eq_norm]
  have hpre_sub : (fun h : E ↦ x - h) ⁻¹' (ball x r)ᶜ = (ball (0 : E) r)ᶜ := by
    ext h; simp [mem_ball, dist_eq_norm]
  obtain ⟨hint_pos, hint_neg, _, _⟩ := integrableOn_add_sub_shift
    isOpen_ball.isClosed_compl.measurableSet hpre_add hpre_sub
    (integrableOn_exterior_fracKernel hs₀ isOpen_ball hu_ls (mem_ball_self hr))
  obtain ⟨hint_const, _, _, _⟩ := integrableOn_add_sub_shift
    isOpen_ball.isClosed_compl.measurableSet hpre_add hpre_sub
    (integrableOn_exterior_fracKernel hs₀ isOpen_ball (memWeightedLs_const hs₀ (2 * u x))
      (mem_ball_self hr))
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) r)]
  exact hint_ball.union (((hint_pos.add hint_neg).sub hint_const).congr_fun
    (fun _ _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
    isOpen_ball.isClosed_compl.measurableSet)

/-- Exterior integrability of `(u x - u y) / ‖x - y‖^{n + 2s}` on `(closedBall x ε)ᶜ` for every
`u ∈ L_s(E)` (`s > 0`) and `ε > 0`. -/
theorem integrableOn_diff_compl_closedBall {s : ℝ} (hs₀ : 0 < s)
    {u : E → ℝ} (hu_ls : MemWeightedLs s u) (x : E) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y : E ↦
      (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) (closedBall x ε)ᶜ volume :=
  (integrableOn_exterior_fracKernel hs₀ isOpen_ball
    ((memWeightedLs_const hs₀ (u x)).sub hu_ls) (mem_ball_self hε)).mono_set
    (compl_subset_compl.mpr ball_subset_closedBall)

private theorem truncated_cauchyPV_eq_second_diff {s : ℝ} (hs₀ : 0 < s)
    {u : E → ℝ} (hu_ls : MemWeightedLs s u) (x : E) {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
      ∫ y in (closedBall x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) =
      -(MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2) *
        ∫ h in (closedBall (0 : E) ε)ᶜ,
          (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hpre_add : (fun h : E ↦ x + h) ⁻¹' (closedBall x ε)ᶜ = (closedBall (0 : E) ε)ᶜ := by
    ext h; simp [mem_closedBall, dist_eq_norm]
  have hpre_sub : (fun h : E ↦ x - h) ⁻¹' (closedBall x ε)ᶜ = (closedBall (0 : E) ε)ᶜ := by
    ext h; simp [mem_closedBall, dist_eq_norm]
  obtain ⟨hint_pos, hint_neg, heq_pos, heq_neg⟩ := integrableOn_add_sub_shift
    (f := fun y ↦ u x - u y) isClosed_closedBall.isOpen_compl.measurableSet hpre_add hpre_sub
    (integrableOn_diff_compl_closedBall hs₀ hu_ls x hε)
  have hsum : 2 * ∫ y in (closedBall x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ α =
      -(∫ h in (closedBall (0 : E) ε)ᶜ, (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α) := by
    calc 2 * ∫ y in (closedBall x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ α
        = (∫ y in (closedBall x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ α) +
            ∫ y in (closedBall x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ α := two_mul _
      _ = (∫ h in (closedBall (0 : E) ε)ᶜ, (u x - u (x + h)) / ‖h‖ ^ α) +
            ∫ h in (closedBall (0 : E) ε)ᶜ, (u x - u (x - h)) / ‖h‖ ^ α :=
            congrArg₂ (· + ·) heq_pos heq_neg
      _ = ∫ h in (closedBall (0 : E) ε)ᶜ,
            ((u x - u (x + h)) / ‖h‖ ^ α + (u x - u (x - h)) / ‖h‖ ^ α) :=
            (integral_add hint_pos hint_neg).symm
      _ = -(∫ h in (closedBall (0 : E) ε)ᶜ, (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α) := by
            rw [← integral_neg]
            exact setIntegral_congr_fun isClosed_closedBall.isOpen_compl.measurableSet fun _ _ ↦ by
              ring
  have hdiv : ∫ y in (closedBall x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ α =
      -(∫ h in (closedBall (0 : E) ε)ᶜ, (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α) / 2 := by
    linarith
  rw [hdiv]; ring

/-- **Cauchy principal value equivalence on `C^{1,1}_{\mathrm{loc}}(Ω) ∩ L_s(E)`**: for `0 < s < 1`,
`u` locally `C^{1,1}` on `Ω` and in `L_s(E)`, and `x ∈ Ω`, the truncated principal-value integrals
converge to `fracLaplacianPointwise s u x` as `ε → 0⁺`. -/
theorem tendsto_cauchyPV_fracLaplacianPointwise [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} {u : E → ℝ} (hu_c11 : IsLocC11On u Ω) (hu_ls : MemWeightedLs s u)
    {x : E} (hx : x ∈ Ω) :
    Tendsto (fun ε : ℝ ↦
      MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
        ∫ y in (closedBall x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      (nhdsWithin 0 (Ioi 0)) (nhds (fracLaplacianPointwise s u x)) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set c : ℝ := MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s)
  set F : E → ℝ := fun h ↦ (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α
  have hint_F : Integrable F volume := integrable_second_diff_of_isLocC11On hs₀ hs₁ hu_c11 hu_ls hx
  have htend_int : Tendsto (fun ε : ℝ ↦ ∫ h in (closedBall (0 : E) ε)ᶜ, F h)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ h : E, F h)) := by
    simp_rw [← integral_indicator isClosed_closedBall.isOpen_compl.measurableSet]
    refine tendsto_integral_filter_of_dominated_convergence (fun h ↦ ‖F h‖)
      (.of_forall fun _ ↦
        hint_F.aestronglyMeasurable.indicator isClosed_closedBall.isOpen_compl.measurableSet)
      (.of_forall fun _ ↦ .of_forall fun h ↦ by
        rw [norm_indicator_eq_indicator_norm]; exact indicator_le_self' (fun _ _ ↦ norm_nonneg _) h)
      hint_F.norm ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with h hh
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hh)] with ε hε
    exact (indicator_of_mem (by simpa [mem_closedBall, dist_zero_right] using hε.2) F).symm
  rw [fracLaplacianPointwise_def]
  refine (htend_int.const_mul (-(c / 2))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (truncated_cauchyPV_eq_second_diff hs₀ hu_ls x hε).symm

end CauchyPV

section PointwiseProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Additivity of `fracLaplacianPointwise` when both second-difference integrands are integrable. -/
theorem fracLaplacianPointwise_add {s : ℝ} {u v : E → ℝ} {x : E}
    (hu : Integrable (fun h : E ↦
      (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume)
    (hv : Integrable (fun h : E ↦
      (v (x + h) + v (x - h) - 2 * v x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume) :
    fracLaplacianPointwise s (u + v) x =
      fracLaplacianPointwise s u x + fracLaplacianPointwise s v x := by
  rw [fracLaplacianPointwise_def, fracLaplacianPointwise_def, fracLaplacianPointwise_def,
    ← mul_add, ← integral_add hu hv]
  congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)

/-- Subtractivity of `fracLaplacianPointwise` when both second-difference integrands are
integrable. -/
theorem fracLaplacianPointwise_sub {s : ℝ} {u v : E → ℝ} {x : E}
    (hu : Integrable (fun h : E ↦
      (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume)
    (hv : Integrable (fun h : E ↦
      (v (x + h) + v (x - h) - 2 * v x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume) :
    fracLaplacianPointwise s (u - v) x =
      fracLaplacianPointwise s u x - fracLaplacianPointwise s v x := by
  rw [fracLaplacianPointwise_def, fracLaplacianPointwise_def, fracLaplacianPointwise_def,
    ← mul_sub, ← integral_sub hu hv]
  congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)

/-- Negation invariance of `fracLaplacianPointwise`. -/
@[simp]
theorem fracLaplacianPointwise_neg (s : ℝ) (u : E → ℝ) (x : E) :
    fracLaplacianPointwise s (-u) x = -fracLaplacianPointwise s u x := by
  rw [fracLaplacianPointwise_def, fracLaplacianPointwise_def, ← mul_neg, ← integral_neg]
  congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by simp only [Pi.neg_apply]; ring)

/-- Scalar homogeneity of `fracLaplacianPointwise`. -/
theorem fracLaplacianPointwise_const_mul (s c : ℝ) (u : E → ℝ) (x : E) :
    fracLaplacianPointwise s (fun y ↦ c * u y) x = c * fracLaplacianPointwise s u x := by
  rw [fracLaplacianPointwise_def, fracLaplacianPointwise_def]
  have hfun : (fun h : E ↦
      (c * u (x + h) + c * u (x - h) - 2 * (c * u x)) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
      fun h : E ↦ c * ((u (x + h) + u (x - h) - 2 * u x) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by ext h; ring
  rw [hfun, integral_const_mul]; ring

/-- Constant functions have vanishing pointwise fractional Laplacian. -/
@[simp]
theorem fracLaplacianPointwise_const (s c : ℝ) (x : E) :
    fracLaplacianPointwise s (fun _ : E ↦ c) x = 0 := by
  rw [fracLaplacianPointwise_def]
  have hzero : (fun h : E ↦ (c + c - 2 * c) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
      fun _ ↦ 0 := by ext h; ring_nf
  rw [hzero, integral_zero, mul_zero]

/-- Right-translation equivariance of `fracLaplacianPointwise`. -/
theorem fracLaplacianPointwise_comp_add_right (s : ℝ) (u : E → ℝ) (a x : E) :
    fracLaplacianPointwise s (fun y ↦ u (y + a)) x = fracLaplacianPointwise s u (x + a) := by
  rw [fracLaplacianPointwise_def, fracLaplacianPointwise_def]; congr 1
  refine integral_congr_ae (.of_forall fun h ↦ ?_); dsimp only
  rw [show x + h + a = x + a + h by abel, show x - h + a = x + a - h by abel]

/-- Right-subtraction equivariance of `fracLaplacianPointwise`. -/
theorem fracLaplacianPointwise_comp_sub_right (s : ℝ) (u : E → ℝ) (a x : E) :
    fracLaplacianPointwise s (fun y ↦ u (y - a)) x = fracLaplacianPointwise s u (x - a) := by
  simpa only [sub_eq_add_neg] using fracLaplacianPointwise_comp_add_right s u (-a) x

/-- Linear isometry equivariance of `fracLaplacianPointwise`. -/
theorem fracLaplacianPointwise_comp_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E) (s : ℝ)
    (u : E → ℝ) (x : E) :
    fracLaplacianPointwise s (u ∘ e) x = fracLaplacianPointwise s u (e x) := by
  rw [fracLaplacianPointwise_def, fracLaplacianPointwise_def]; congr 1
  rw [← MeasureTheory.integral_comp e (fun h : E ↦
    (u (e x + h) + u (e x - h) - 2 * u (e x)) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    simp only [Function.comp_apply, map_add, map_sub, LinearIsometryEquiv.norm_map])

/-- Full Euclidean isometry equivariance of `fracLaplacianPointwise` (via Mazur--Ulam). -/
theorem fracLaplacianPointwise_comp_isometryEquiv (e : E ≃ᵢ E) (s : ℝ) (u : E → ℝ) (x : E) :
    fracLaplacianPointwise s (u ∘ e) x = fracLaplacianPointwise s u (e x) := by
  let A : E ≃ₗᵢ[ℝ] E := e.toRealLinearIsometryEquiv
  have hfun : u ∘ e = (fun z ↦ u (z + e 0)) ∘ A := by ext y; simp [A]
  rw [hfun, fracLaplacianPointwise_comp_linearIsometryEquiv A,
    fracLaplacianPointwise_comp_add_right]
  simp [A]

/-- Scaling homogeneity of `fracLaplacianPointwise`: dilating by `r > 0` pulls out `r ^ (2 * s)`. -/
theorem fracLaplacianPointwise_comp_smul (s : ℝ) {r : ℝ} (hr : 0 < r) (u : E → ℝ) (x : E) :
    fracLaplacianPointwise s (fun y ↦ u (r • y)) x =
      r ^ (2 * s) * fracLaplacianPointwise s u (r • x) := by
  set n : ℕ := Module.finrank ℝ E; set α : ℝ := (n : ℝ) + 2 * s
  rw [fracLaplacianPointwise_def, fracLaplacianPointwise_def]
  set F : E → ℝ := fun y ↦ (u (r • x + y) + u (r • x - y) - 2 * u (r • x)) / ‖y‖ ^ α
  have hfun : (fun h : E ↦ (u (r • (x + h)) + u (r • (x - h)) - 2 * u (r • x)) / ‖h‖ ^ α) =
      fun h ↦ r ^ α * F (r • h) := by
    ext h; dsimp only [F]
    rw [smul_add, smul_sub, norm_smul, Real.norm_of_nonneg hr.le,
      Real.mul_rpow hr.le (norm_nonneg h)]
    have hrp : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'; field_simp [hrp]
  rw [hfun, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume F r (hR := hr.le),
    smul_eq_mul]
  have hpow : r ^ α * (r ^ n)⁻¹ = r ^ (2 * s) := by
    dsimp only [α]; rw [Real.rpow_add hr, Real.rpow_natCast]
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'; field_simp [hrn]
  calc -(MeasureTheory.fractionalKernelConst n (2 * s) / 2) * (r ^ α * ((r ^ n)⁻¹ * ∫ y : E, F y))
      = (r ^ α * (r ^ n)⁻¹) * (-(MeasureTheory.fractionalKernelConst n (2 * s) / 2) *
          ∫ y : E, F y) := by ring
    _ = r ^ (2 * s) * (-(MeasureTheory.fractionalKernelConst n (2 * s) / 2) *
          ∫ y : E, F y) := by rw [hpow]

/-- Inverse scaling homogeneity of `fracLaplacianPointwise`: dilating by `r⁻¹` (`r > 0`) pulls
out `r ^ (-2 * s)`. -/
theorem fracLaplacianPointwise_comp_inv_smul (s : ℝ) {r : ℝ} (hr : 0 < r) (u : E → ℝ) (x : E) :
    fracLaplacianPointwise s (fun y ↦ u (r⁻¹ • y)) x =
      r ^ (-2 * s) * fracLaplacianPointwise s u (r⁻¹ • x) := by
  rw [fracLaplacianPointwise_comp_smul s (inv_pos.mpr hr) u x, Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le, neg_mul]

/-- **Exterior kernel formula on a vanishing ball**: if `u ∈ L_s(E)` (`s > 0`) vanishes identically
on `ball x r` (`r > 0`), then `y ↦ u y / ‖x - y‖^{n + 2s}` is integrable on `(ball x r)ᶜ` and
`fracLaplacianPointwise s u x = -c_{n, 2s} ∫_{(ball x r)ᶜ} u y / ‖x - y‖^{n + 2s}`. -/
theorem fracLaplacianPointwise_eq_exterior_of_eq_zero_on_ball {s : ℝ} (hs₀ : 0 < s)
    {u : E → ℝ} (hu_ls : MemWeightedLs s u) {x : E} {r : ℝ} (hr : 0 < r)
    (hu_zero : ∀ y ∈ ball x r, u y = 0) :
    IntegrableOn (fun y : E ↦ u y / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      (ball x r)ᶜ volume ∧
      fracLaplacianPointwise s u x =
        -MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
          ∫ y in (ball x r)ᶜ, u y / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set f : E → ℝ := fun y ↦ u y / ‖x - y‖ ^ α
  have hint_ext : IntegrableOn f (ball x r)ᶜ volume :=
    integrableOn_exterior_fracKernel hs₀ isOpen_ball hu_ls (mem_ball_self hr)
  refine ⟨hint_ext, ?_⟩
  have hux : u x = 0 := hu_zero x (mem_ball_self hr)
  have hf_ind : (ball x r)ᶜ.indicator f = f := by
    ext y; by_cases hy : y ∈ (ball x r)ᶜ
    · simp [hy]
    · rw [mem_compl_iff, not_not] at hy; simp [f, hy, hu_zero y hy]
  have hint_all : Integrable f volume :=
    hf_ind ▸ (integrable_indicator_iff isOpen_ball.isClosed_compl.measurableSet).mpr hint_ext
  have heq_set : ∫ y : E, f y = ∫ y in (ball x r)ᶜ, f y :=
    calc ∫ y : E, f y = ∫ y : E, (ball x r)ᶜ.indicator f y := by rw [hf_ind]
      _ = ∫ y in (ball x r)ᶜ, f y := integral_indicator isOpen_ball.isClosed_compl.measurableSet
  have hsplit : ∫ h : E, (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α =
      2 * ∫ y in (ball x r)ᶜ, f y := by
    have hfun : (fun h : E ↦ (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ α) =
        fun h ↦ f (x + h) + f (x - h) := by
      ext h; simp [f, hux, sub_add_cancel_left, norm_neg, sub_sub_cancel, add_div]
    rw [hfun, integral_add (hint_all.comp_add_left x) (hint_all.comp_sub_left x),
      integral_add_left_eq_self f x, integral_sub_left_eq_self f volume x, two_mul, heq_set]
  rw [fracLaplacianPointwise_def, hsplit]; ring

/-- **Global minimum principle**: if `0 < s < 1` and `u` attains a global minimum at `x`, then
`fracLaplacianPointwise s u x ≤ 0`. -/
theorem fracLaplacianPointwise_nonpos_of_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {u : E → ℝ} {x : E} (hmin : ∀ y : E, u x ≤ u y) :
    fracLaplacianPointwise s u x ≤ 0 := by
  rw [fracLaplacianPointwise_def]
  have hc := MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E)
    (by linarith : 0 < 2 * s) (by linarith)
  have hint_nn : 0 ≤ ∫ h : E, (u (x + h) + u (x - h) - 2 * u x) /
      ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) :=
    integral_nonneg fun h ↦ div_nonneg (by linarith [hmin (x + h), hmin (x - h)])
      (Real.rpow_nonneg (norm_nonneg h) _)
  nlinarith

/-- **Global strong minimum principle (rigidity)**: if `0 < s < 1`, `u` attains a global minimum
at `x` with integrable second-difference kernel, and `fracLaplacianPointwise s u x = 0`, then
`u y = u x` almost everywhere on `E`. -/
theorem ae_eq_of_fracLaplacianPointwise_eq_zero_of_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {u : E → ℝ} {x : E}
    (hint : Integrable (fun h : E ↦
      (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume)
    (hmin : ∀ y : E, u x ≤ u y) (hzero : fracLaplacianPointwise s u x = 0) :
    ∀ᵐ y ∂volume, u y = u x := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact .of_forall fun y ↦ by rw [Subsingleton.elim y x]
  have hc := MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E)
    (by linarith : 0 < 2 * s) (by linarith)
  rw [fracLaplacianPointwise_def] at hzero
  have hint_zero : ∫ h : E, (u (x + h) + u (x - h) - 2 * u x) /
      ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (by linarith)
  have hnn : 0 ≤ᵐ[volume] fun h : E ↦
      (u (x + h) + u (x - h) - 2 * u x) / ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) :=
    .of_forall fun h ↦ div_nonneg (by linarith [hmin (x + h), hmin (x - h)])
      (Real.rpow_nonneg (norm_nonneg h) _)
  have hae_add : ∀ᵐ h : E ∂volume, u (x + h) = u x := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hint_zero,
      compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with h hh hne
    have hden : 0 < ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _
    have hnum := (div_eq_zero_iff.mp hh).resolve_right hden.ne'
    linarith [hmin (x + h), hmin (x - h)]
  filter_upwards [(measurePreserving_add_left (volume : Measure E) (-x)).quasiMeasurePreserving.ae
    hae_add] with y hy
  simpa only [add_neg_cancel_left] using hy

end PointwiseProperties

end MeasureTheory
