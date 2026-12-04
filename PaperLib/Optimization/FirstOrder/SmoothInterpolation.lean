module

public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Data.Fintype.Basic

/-!
# Smooth Strongly Convex Interpolation and Composite Minimizers in Hilbert Spaces

Reusable variational-analytic and first-order optimization theory on complete real Hilbert spaces
under standard Lean axioms:

- The extended-real smooth strongly convex function class
  `Optimization.IsSmoothStronglyConvexProper` ($\mathcal{F}_{\mu, L}(H)$) unifying $\Gamma_0(H)$ at
  $(\mu, L) = (0, \infty)$ with finite $\mu$-strongly convex $L$-smooth potentials for $L < \infty$,
  together with quadratic norm-square members.
- The extended-real curvature coefficient `Optimization.interpCurvatureCoeff` and the co-coercive
  smooth strongly convex interpolation residual `Optimization.smoothInterpResidual`, together with
  pointwise nonnegativity (`Optimization.smoothInterpResidual_nonneg`).
- The Taylor–Hendrickx–Glineur necessary and sufficient interpolation theorem
  (`Optimization.exists_isSmoothStronglyConvexProper_interpolating_iff`) characterizing when a
  finite family of triplets $(x_i, F_i, u_i)_{i \in J}$ admits an interpolating function in
  $\mathcal{F}_{\mu, L}(H)$ for $0 \le \mu$ and $\mu < L \le \infty$.
- Forward-backward contraction (`Optimization.contractingWith_proximalOp_sub_inv_smul_gradient`),
  Fermat subdifferential optimality
  (`Optimization.isMinOn_composite_iff_neg_gradient_mem_subdifferential`), and existence and
  uniqueness of global composite minimizers (`Optimization.existsUnique_isMinOn_composite`) for
  $\min_{x \in H} f(x) + g(x)$ with $0 < \mu < L$ and $g \in \Gamma_0(H)$.

## Main declarations

- **Function class $\mathcal{F}_{\mu, L}(H)$**: `Optimization.IsSmoothStronglyConvexProper`,
  `Optimization.isSmoothStronglyConvexProper_def`, `Optimization.isSmoothStronglyConvexProper_iff`,
  `Optimization.isSmoothStronglyConvexProper_zero_top_iff`,
  `Optimization.isSmoothStronglyConvexProper_coe_iff`,
  `Optimization.isSmoothStronglyConvexProper_half_mul_norm_sub_sq`,
  `Optimization.isSmoothStronglyConvexProper_half_mul_norm_sq`.
- **Curvature coefficient & interpolation residual**: `Optimization.interpCurvatureCoeff`,
  `Optimization.interpCurvatureCoeff_def`, `Optimization.interpCurvatureCoeff_top`,
  `Optimization.interpCurvatureCoeff_coe`, `Optimization.interpCurvatureCoeff_nonneg`,
  `Optimization.smoothInterpResidual`, `Optimization.smoothInterpResidual_def`,
  `Optimization.smoothInterpResidual_apply`, `Optimization.smoothInterpResidual_self`,
  `Optimization.smoothInterpResidual_nonneg`.
- **Smooth strongly convex interpolation**:
  `Optimization.exists_isSmoothStronglyConvexProper_interpolating_iff`.
- **Composite minimization**:
  `Optimization.contractingWith_proximalOp_sub_inv_smul_gradient`,
  `Optimization.isMinOn_composite_iff_neg_gradient_mem_subdifferential`,
  `Optimization.existsUnique_isMinOn_composite`.

## Source correspondence

- A. B. Taylor, J. M. Hendrickx, and F. Glineur (2017), *Smooth strongly convex interpolation and
  exact worst-case performance of first-order methods*, Mathematical Programming 161(1–2),
  307–345, Theorem 4.
- H. H. Bauschke and P. L. Combettes (2017), *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., Springer.
- Y. Nesterov (2018), *Lectures on Convex Optimization*, 2nd ed., Springer.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Optimization

/-! ### Smooth strongly convex proper function class -/

section FunctionClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The class $\mathcal{F}_{\mu, L}(H)$ of proper, lower-semicontinuous, $\mu$-strongly convex
extended-real potentials $h : H \to \overline{\mathbb{R}}$ on a real Hilbert space $H$, with
$L \ne -\infty$, that whenever $L \ne \infty$ are everywhere finite and Fréchet differentiable
with $L$-Lipschitz gradient. -/
def IsSmoothStronglyConvexProper (μ : ℝ) (L : EReal) (h : H → EReal) : Prop :=
  L ≠ ⊥ ∧
    VariationalAnalysis.IsProperPotential h ∧
    LowerSemicontinuous h ∧
    VariationalAnalysis.IsStronglyConvexWith μ h ∧
    (L ≠ ⊤ → (∀ x, h x ≠ ⊤) ∧ Differentiable ℝ (fun x ↦ (h x).toReal) ∧
      ∀ x y : H,
        ‖gradient (fun z ↦ (h z).toReal) x - gradient (fun z ↦ (h z).toReal) y‖ ≤
          L.toReal * ‖x - y‖)

theorem isSmoothStronglyConvexProper_def (μ : ℝ) (L : EReal) (h : H → EReal) :
    IsSmoothStronglyConvexProper μ L h =
      (L ≠ ⊥ ∧
        VariationalAnalysis.IsProperPotential h ∧
        LowerSemicontinuous h ∧
        VariationalAnalysis.IsStronglyConvexWith μ h ∧
        (L ≠ ⊤ → (∀ x, h x ≠ ⊤) ∧ Differentiable ℝ (fun x ↦ (h x).toReal) ∧
          ∀ x y : H,
            ‖gradient (fun z ↦ (h z).toReal) x - gradient (fun z ↦ (h z).toReal) y‖ ≤
              L.toReal * ‖x - y‖)) := by
  rfl

@[grind =] theorem isSmoothStronglyConvexProper_iff {μ : ℝ} {L : EReal} {h : H → EReal} :
    IsSmoothStronglyConvexProper μ L h ↔
      L ≠ ⊥ ∧
        VariationalAnalysis.IsProperPotential h ∧
        LowerSemicontinuous h ∧
        VariationalAnalysis.IsStronglyConvexWith μ h ∧
        (L ≠ ⊤ → (∀ x, h x ≠ ⊤) ∧ Differentiable ℝ (fun x ↦ (h x).toReal) ∧
          ∀ x y : H,
            ‖gradient (fun z ↦ (h z).toReal) x - gradient (fun z ↦ (h z).toReal) y‖ ≤
              L.toReal * ‖x - y‖) := Iff.rfl

/-- At $(\mu, L) = (0, \infty)$, the class $\mathcal{F}_{0, \infty}(H)$ coincides with the class
$\Gamma_0(H)$ of proper, lower-semicontinuous, convex extended-real potentials. -/
@[simp, grind =] theorem isSmoothStronglyConvexProper_zero_top_iff {h : H → EReal} :
    IsSmoothStronglyConvexProper 0 ⊤ h ↔ VariationalAnalysis.InGamma0 h := by
  simp [isSmoothStronglyConvexProper_iff, VariationalAnalysis.inGamma0_iff]

/-- For a real-valued potential $f : H \to \mathbb{R}$ and finite smoothness parameter
$L_0 \in \mathbb{R}$, membership of $x \mapsto (f(x) : \overline{\mathbb{R}})$ in
$\mathcal{F}_{\mu, L_0}(H)$ is equivalent to $\mu$-strong convexity, Fréchet differentiability,
and $L_0$-Lipschitz continuity of $\nabla f$. -/
@[simp] theorem isSmoothStronglyConvexProper_coe_iff {μ L₀ : ℝ} {f : H → ℝ} :
    IsSmoothStronglyConvexProper μ (L₀ : EReal) (fun x ↦ (f x : EReal)) ↔
      StrongConvexOn Set.univ μ f ∧ Differentiable ℝ f ∧
        ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L₀ * ‖x - y‖ := by
  rw [isSmoothStronglyConvexProper_iff, VariationalAnalysis.isStronglyConvexWith_coe_iff]
  refine ⟨fun ⟨_, _, _, hsc, hsm⟩ ↦ ?_, fun ⟨hsc, hdiff, hlip⟩ ↦ ?_⟩
  · obtain ⟨_, hdiff, hlip⟩ := hsm (EReal.coe_ne_top L₀)
    simpa [EReal.toReal_coe] using ⟨hsc, hdiff, hlip⟩
  · refine ⟨EReal.coe_ne_bot L₀, ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp hdiff.continuous).lowerSemicontinuous, hsc,
      fun _ ↦ ⟨fun _ ↦ EReal.coe_ne_top _, ?_, ?_⟩⟩
    · simpa [EReal.toReal_coe] using hdiff
    · simpa [EReal.toReal_coe] using hlip

private lemma toDual_eq_innerSL (v : H) :
    InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w
  rfl

private lemma hasGradientAt_iff_hasFDerivAt_innerSL {f : H → ℝ} {v x : H} :
    HasGradientAt f v x ↔ HasFDerivAt f (innerSL ℝ v) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]

private lemma hasFDerivAt_innerSL_gradient {f : H → ℝ} (hf : Differentiable ℝ f) (x : H) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf x).hasGradientAt

omit [CompleteSpace H] in
private lemma strongConvexOn_convexOn {μ : ℝ} {f : H → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ) :
    ConvexOn ℝ Set.univ f :=
  hf.convexOn fun r ↦ by positivity

private lemma hasGradientAt_half_mul_norm_sub_sq (c : ℝ) (a x : H) :
    HasGradientAt (fun z : H ↦ c / 2 * ‖z - a‖ ^ 2) (c • (x - a)) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hbase : HasFDerivAt (fun y : H ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ (x - a)) (x - a) :=
    TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - a)
  have hsub : HasFDerivAt (fun z : H ↦ z - a) (ContinuousLinearMap.id ℝ H) x :=
    (hasFDerivAt_id x).sub_const a
  have hmul := (hbase.comp x hsub).const_mul c
  convert hmul using 1
  · ext z
    simp only [Function.comp_apply]
    ring
  · ext v
    simp

private lemma hasGradientAt_half_mul_norm_sq (c : ℝ) (x : H) :
    HasGradientAt (fun z : H ↦ c / 2 * ‖z‖ ^ 2) (c • x) x := by
  simpa using hasGradientAt_half_mul_norm_sub_sq c (0 : H) x

omit [CompleteSpace H] in
private lemma strongConvexOn_half_mul_norm_sub_sq {μ c : ℝ} (hc : μ ≤ c) (a : H) :
    StrongConvexOn Set.univ μ (fun x : H ↦ c / 2 * ‖x - a‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hquad : ConvexOn ℝ Set.univ (fun x : H ↦ (c - μ) / 2 * ‖x‖ ^ 2) :=
    TauCeti.convexOn_half_mul_norm_sq (sub_nonneg.mpr hc)
  have haff : ConvexOn ℝ Set.univ (fun x : H ↦ -(c * ⟪a, x⟫_ℝ) + c / 2 * ‖a‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ t s _ _ hts ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_right, inner_smul_right]
    have h1 : (t + s) * (c / 2 * ‖a‖ ^ 2) = c / 2 * ‖a‖ ^ 2 := by rw [hts, one_mul]
    linarith
  convert hquad.add haff using 1
  ext x
  simp only [Pi.add_apply]
  rw [norm_sub_sq_real, real_inner_comm]
  ring

/-- Shifted quadratic norm-square potentials $x \mapsto \frac{c}{2}\|x - a\|^2$ belong to
$\mathcal{F}_{\mu, L}(H)$ whenever $0 \le c$, $\mu \le c$, and $(c : \overline{\mathbb{R}}) \le L$.
-/
theorem isSmoothStronglyConvexProper_half_mul_norm_sub_sq {μ c : ℝ} {L : EReal}
    (hc₀ : 0 ≤ c) (hc : μ ≤ c) (hcL : (c : EReal) ≤ L) (a : H) :
    IsSmoothStronglyConvexProper μ L (fun x : H ↦ ((c / 2 * ‖x - a‖ ^ 2 : ℝ) : EReal)) := by
  set f : H → ℝ := fun x ↦ c / 2 * ‖x - a‖ ^ 2
  have hgrad : ∀ x : H, HasGradientAt f (c • (x - a)) x := hasGradientAt_half_mul_norm_sub_sq c a
  have hdiff : Differentiable ℝ f := fun x ↦ (hgrad x).differentiableAt
  have hsc : StrongConvexOn Set.univ μ f := strongConvexOn_half_mul_norm_sub_sq hc a
  rcases eq_or_ne L ⊤ with rfl | hL_top
  · refine ⟨top_ne_bot, ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp hdiff.continuous).lowerSemicontinuous,
      VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hsc, fun h ↦ (h rfl).elim⟩
  · have hL_bot : L ≠ ⊥ := fun hbot ↦ by
      rw [hbot] at hcL
      exact EReal.coe_ne_bot c (le_bot_iff.mp hcL)
    have hL_eq : L = (L.toReal : EReal) := (EReal.coe_toReal hL_top hL_bot).symm
    have hc_le : c ≤ L.toReal := EReal.coe_le_coe_iff.mp (hL_eq ▸ hcL)
    rw [hL_eq, isSmoothStronglyConvexProper_coe_iff]
    refine ⟨hsc, hdiff, fun x y ↦ ?_⟩
    rw [(hgrad x).gradient, (hgrad y).gradient, ← smul_sub,
      show (x - a) - (y - a) = x - y by abel, norm_smul, Real.norm_of_nonneg hc₀]
    exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)

/-- Centered quadratic norm-square potentials $x \mapsto \frac{c}{2}\|x\|^2$ belong to
$\mathcal{F}_{\mu, L}(H)$ whenever $0 \le c$, $\mu \le c$, and $(c : \overline{\mathbb{R}}) \le L$.
-/
theorem isSmoothStronglyConvexProper_half_mul_norm_sq {μ c : ℝ} {L : EReal}
    (hc₀ : 0 ≤ c) (hc : μ ≤ c) (hcL : (c : EReal) ≤ L) :
    IsSmoothStronglyConvexProper μ L (fun x : H ↦ ((c / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  simpa using isSmoothStronglyConvexProper_half_mul_norm_sub_sq (H := H) hc₀ hc hcL 0

end FunctionClass

/-! ### Curvature coefficient and smooth interpolation residual -/

section Residual

/-- Extended-real interpolation curvature coefficient
$\kappa(\mu, L) = \frac{1}{2(L - \mu)}$ for finite $L$ and $0$ at $L = \infty$. -/
noncomputable def interpCurvatureCoeff (μ : ℝ) (L : EReal) : ℝ :=
  if L = ⊤ then 0 else 1 / (2 * (L.toReal - μ))

theorem interpCurvatureCoeff_def (μ : ℝ) (L : EReal) :
    interpCurvatureCoeff μ L = if L = ⊤ then 0 else 1 / (2 * (L.toReal - μ)) := by
  rfl

@[simp, grind =] theorem interpCurvatureCoeff_top (μ : ℝ) :
    interpCurvatureCoeff μ ⊤ = 0 := by
  simp [interpCurvatureCoeff_def]

@[simp, grind =] theorem interpCurvatureCoeff_coe (μ L₀ : ℝ) :
    interpCurvatureCoeff μ (L₀ : EReal) = 1 / (2 * (L₀ - μ)) := by
  simp [interpCurvatureCoeff_def]

/-- Nonnegativity of `interpCurvatureCoeff μ L` whenever $(\mu : \overline{\mathbb{R}}) < L$. -/
theorem interpCurvatureCoeff_nonneg {μ : ℝ} {L : EReal} (hμL : (μ : EReal) < L) :
    0 ≤ interpCurvatureCoeff μ L := by
  rcases eq_or_ne L ⊤ with rfl | hL_top
  · simp
  · have hL_bot : L ≠ ⊥ := fun hbot ↦ not_lt_bot (hbot ▸ hμL)
    have hlt : μ < L.toReal :=
      EReal.coe_lt_coe_iff.mp ((EReal.coe_toReal hL_top hL_bot).symm ▸ hμL)
    rw [interpCurvatureCoeff_def, ite_eq_right_iff.mpr fun h ↦ (hL_top h).elim]
    have : 0 < L.toReal - μ := sub_pos.mpr hlt
    positivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The co-coercive smooth strongly convex interpolation residual
$\mathcal{I}_f(x, y) = f(x) - f(y) - \langle \nabla f(y), x - y \rangle - \frac{\mu}{2}\|x - y\|^2
- \frac{1}{2(L - \mu)}\|\nabla f(x) - \nabla f(y) - \mu(x - y)\|^2$. -/
noncomputable def smoothInterpResidual (μ L : ℝ) (f : H → ℝ) (x y : H) : ℝ :=
  f x - f y - ⟪gradient f y, x - y⟫_ℝ - μ / 2 * ‖x - y‖ ^ 2 -
    1 / (2 * (L - μ)) * ‖gradient f x - gradient f y - μ • (x - y)‖ ^ 2

theorem smoothInterpResidual_def (μ L : ℝ) (f : H → ℝ) :
    smoothInterpResidual μ L f = fun x y ↦
      f x - f y - ⟪gradient f y, x - y⟫_ℝ - μ / 2 * ‖x - y‖ ^ 2 -
        1 / (2 * (L - μ)) * ‖gradient f x - gradient f y - μ • (x - y)‖ ^ 2 := by
  rfl

@[simp, grind =] theorem smoothInterpResidual_apply (μ L : ℝ) (f : H → ℝ) (x y : H) :
    smoothInterpResidual μ L f x y =
      f x - f y - ⟪gradient f y, x - y⟫_ℝ - μ / 2 * ‖x - y‖ ^ 2 -
        1 / (2 * (L - μ)) * ‖gradient f x - gradient f y - μ • (x - y)‖ ^ 2 := by
  rfl

theorem smoothInterpResidual_self (μ L : ℝ) (f : H → ℝ) (x : H) :
    smoothInterpResidual μ L f x x = 0 := by
  simp

/-- Pointwise nonnegativity of the smooth strongly convex interpolation residual for every
differentiable $\mu$-strongly convex function $f : H \to \mathbb{R}$ with $L$-Lipschitz gradient
($0 \le \mu < L$). -/
theorem smoothInterpResidual_nonneg {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) {f : H → ℝ}
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) (x y : H) :
    0 ≤ smoothInterpResidual μ L f x y := by
  have hL : 0 ≤ L := hμ.trans hμL.le
  have hLμ : 0 < L - μ := sub_pos.mpr hμL
  have hLip_f : TauCeti.HasLipschitzGrad L f (gradient f) :=
    ⟨hL, hasFDerivAt_innerSL_gradient hf_diff, hf_lip⟩
  have hψ_conv : ConvexOn ℝ Set.univ (fun z : H ↦ (L / 2) * ‖z‖ ^ 2 - f z) := by
    have hsm := VariationalAnalysis.isStronglySmoothWith_of_hasLipschitzGrad
      (f := fun z ↦ (f z : EReal)) (fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩)
      (by simpa using hLip_f)
    simpa using (VariationalAnalysis.isStronglySmoothWith_iff.mp hsm).2
  set fTil : H → ℝ := fun z ↦ f z - μ / 2 * ‖z‖ ^ 2
  set gTil : H → H := fun z ↦ gradient f z - μ • z
  have hfTil_conv : ConvexOn ℝ Set.univ fTil := strongConvexOn_iff_convex.mp hf_sc
  have hgTil : ∀ z : H, HasFDerivAt fTil (innerSL ℝ (gTil z)) z := fun z ↦ by
    have h1 := hasFDerivAt_innerSL_gradient hf_diff z
    have h2 := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_half_mul_norm_sq μ z)
    convert h1.fun_sub h2 using 1
    exact map_sub (innerSL ℝ) (gradient f z) (μ • z)
  have hψ_fderiv : HasFDerivAt (fun z : H ↦ (L / 2) * ‖z‖ ^ 2 - f z)
      (innerSL ℝ (L • x - gradient f x)) x := by
    have h1 := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_half_mul_norm_sq L x)
    have h2 := hasFDerivAt_innerSL_gradient hf_diff x
    convert h1.fun_sub h2 using 1
    exact map_sub (innerSL ℝ) (L • x) (gradient f x)
  set d : H := gTil x - gTil y
  set w : H := x - (L - μ)⁻¹ • d
  have hdesc_raw :=
    hψ_conv.add_inner_le_of_hasFDerivAt (g := fun z ↦ L • z - gradient f z) hψ_fderiv w
  have hdesc : fTil w ≤ fTil x + ⟪gTil x, w - x⟫_ℝ + (L - μ) / 2 * ‖w - x‖ ^ 2 := by
    have hnorm_wx : ‖w‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, w - x⟫_ℝ = ‖w - x‖ ^ 2 := by
      rw [show w = x + (w - x) by abel, norm_add_sq_real]
      have : x + (w - x) - x = w - x := by abel
      rw [this]
      ring
    have hinner_L : ⟪L • x - gradient f x, w - x⟫_ℝ =
        L * ⟪x, w - x⟫_ℝ - ⟪gTil x, w - x⟫_ℝ - μ * ⟪x, w - x⟫_ℝ := by
      dsimp only [gTil]
      rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      ring
    have hnorm_L : (L / 2) * (‖w‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, w - x⟫_ℝ) = (L / 2) * ‖w - x‖ ^ 2 :=
      congrArg ((L / 2) * ·) hnorm_wx
    have hnorm_μ : (μ / 2) * (‖w‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, w - x⟫_ℝ) = (μ / 2) * ‖w - x‖ ^ 2 :=
      congrArg ((μ / 2) * ·) hnorm_wx
    dsimp only [fTil]
    linarith [hdesc_raw, hinner_L, hnorm_L, hnorm_μ]
  have hlower := hfTil_conv.add_inner_le_of_hasFDerivAt (hgTil y) w
  have hwx : w - x = -((L - μ)⁻¹ • d) := by
    dsimp only [w]
    abel
  have hwy : w - y = (x - y) - (L - μ)⁻¹ • d := by
    dsimp only [w]
    abel
  have hcomb : fTil y + ⟪gTil y, x - y⟫_ℝ + 1 / (2 * (L - μ)) * ‖d‖ ^ 2 ≤ fTil x := by
    rw [hwx, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hLμ.le)] at hdesc
    rw [hwy, inner_sub_right, inner_smul_right] at hlower
    have hdiff_inner : ⟪gTil x, d⟫_ℝ - ⟪gTil y, d⟫_ℝ = ‖d‖ ^ 2 := by
      rw [← inner_sub_left]
      exact real_inner_self_eq_norm_sq d
    have hquad_id : -((L - μ)⁻¹ * ⟪gTil x, d⟫_ℝ) + (L - μ)⁻¹ * ⟪gTil y, d⟫_ℝ +
        (L - μ) / 2 * ((L - μ)⁻¹ * ‖d‖) ^ 2 = -(1 / (2 * (L - μ)) * ‖d‖ ^ 2) := by
      have : ⟪gTil x, d⟫_ℝ = ⟪gTil y, d⟫_ℝ + ‖d‖ ^ 2 := by linarith [hdiff_inner]
      rw [this]
      field_simp [hLμ.ne']
      ring
    linarith [hlower, hdesc, hquad_id]
  have hd_eq : d = gradient f x - gradient f y - μ • (x - y) := by
    dsimp only [d, gTil]
    module
  have hshift_id : fTil x - fTil y - ⟪gTil y, x - y⟫_ℝ =
      f x - f y - ⟪gradient f y, x - y⟫_ℝ - μ / 2 * ‖x - y‖ ^ 2 := by
    dsimp only [fTil, gTil]
    have hnorm_xy : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - ‖y‖ ^ 2 - 2 * ⟪y, x - y⟫_ℝ := by
      rw [show x = y + (x - y) by abel, norm_add_sq_real]
      have : y + (x - y) - y = x - y := by abel
      rw [this]
      ring
    rw [inner_sub_left, inner_smul_left, hnorm_xy]
    simp only [conj_trivial]
    ring
  rw [smoothInterpResidual_apply, ← hd_eq]
  linarith [hcomb, hshift_id]

end Residual

/-! ### Taylor–Hendrickx–Glineur smooth strongly convex interpolation -/

section Interpolation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma exists_max_affine_interpolating {J : Type*} [Finite J] [Nonempty J]
    (y : J → H) (c : J → ℝ) (v : J → H)
    (hc : ∀ i j : J, c j + ⟪v j, y i - y j⟫_ℝ ≤ c i) :
    ∃ φ₀ : H → ℝ,
      Continuous φ₀ ∧
      ConvexOn ℝ Set.univ φ₀ ∧
      VariationalAnalysis.InGamma0 (fun z ↦ (φ₀ z : EReal)) ∧
      (∀ i : J, φ₀ (y i) = c i) ∧
      (∀ i : J, v i ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ₀ z : EReal)) (y i)) := by
  cases nonempty_fintype J
  let φ₀ : H → ℝ := fun z ↦
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ c j + ⟪v j, z - y j⟫_ℝ)
  have hcont : Continuous φ₀ := by
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ ?_
    fun_prop
  have hconv : ConvexOn ℝ Set.univ φ₀ := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    simp only [φ₀, smul_eq_mul, Finset.sup'_le_iff]
    intro j _
    have hlin : c j + ⟪v j, (a • z₁ + b • z₂) - y j⟫_ℝ =
        a * (c j + ⟪v j, z₁ - y j⟫_ℝ) + b * (c j + ⟪v j, z₂ - y j⟫_ℝ) := by
      have hsub : (a • z₁ + b • z₂) - y j = a • (z₁ - y j) + b • (z₂ - y j) := by
        calc (a • z₁ + b • z₂) - y j = (a • z₁ + b • z₂) - (a + b) • y j := by rw [hab, one_smul]
          _ = a • (z₁ - y j) + b • (z₂ - y j) := by module
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
      linear_combination c j * hab.symm
    rw [hlin]
    have h₁ : c j + ⟪v j, z₁ - y j⟫_ℝ ≤ φ₀ z₁ :=
      Finset.le_sup' (fun k ↦ c k + ⟪v k, z₁ - y k⟫_ℝ) (Finset.mem_univ j)
    have h₂ : c j + ⟪v j, z₂ - y j⟫_ℝ ≤ φ₀ z₂ :=
      Finset.le_sup' (fun k ↦ c k + ⟪v k, z₂ - y k⟫_ℝ) (Finset.mem_univ j)
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
  have hgamma : VariationalAnalysis.InGamma0 (fun z ↦ (φ₀ z : EReal)) := by
    refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, ?_⟩
    convert hconv.convex_epigraph using 1
    ext ⟨z, r⟩
    simp [Set.mem_ofPred_eq]
  have heval : ∀ i : J, φ₀ (y i) = c i := fun i ↦ by
    apply le_antisymm
    · simp only [φ₀, Finset.sup'_le_iff]
      intro j _
      exact hc i j
    · have hle := Finset.le_sup' (fun k ↦ c k + ⟪v k, y i - y k⟫_ℝ) (Finset.mem_univ i)
      rw [sub_self, inner_zero_right, add_zero] at hle
      exact hle
  have hsub : ∀ i : J,
      v i ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ₀ z : EReal)) (y i) := fun i ↦ by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [heval i, innerₗ_apply_apply, real_inner_comm]
    exact Finset.le_sup' (fun k ↦ c k + ⟪v k, z - y k⟫_ℝ) (Finset.mem_univ i)
  exact ⟨φ₀, hcont, hconv, hgamma, heval, hsub⟩

/-- Necessary and sufficient pairwise interpolation condition for the existence of a potential
$h \in \mathcal{F}_{\mu, L}(H)$ interpolating a finite family of triplets
$(x_i, F_i, u_i)_{i \in J}$ with $h(x_i) = F_i$ and $u_i \in \partial h(x_i)$, for $0 \le \mu$
and $\mu < L \le \infty$. -/
theorem exists_isSmoothStronglyConvexProper_interpolating_iff
    {J : Type*} [Finite J] {μ : ℝ} {L : EReal} (hμ : 0 ≤ μ) (hμL : (μ : EReal) < L)
    (x : J → H) (F : J → ℝ) (u : J → H) :
    (∃ h : H → EReal, IsSmoothStronglyConvexProper μ L h ∧
      ∀ i : J, h (x i) = (F i : EReal) ∧
        u i ∈ TauCeti.subdifferential (innerₗ H) h (x i)) ↔
    ∀ i j : J,
      F j + ⟪u j, x i - x j⟫_ℝ + μ / 2 * ‖x i - x j‖ ^ 2 +
        interpCurvatureCoeff μ L * ‖u i - u j - μ • (x i - x j)‖ ^ 2 ≤ F i := by
  constructor
  · rintro ⟨h, hh, hinterp⟩ i j
    rw [isSmoothStronglyConvexProper_iff] at hh
    obtain ⟨hL_bot, hh_prop, _, hh_sc, hh_sm⟩ := hh
    obtain ⟨hxi, hui⟩ := hinterp i
    obtain ⟨hxj, huj⟩ := hinterp j
    rcases eq_or_ne L ⊤ with rfl | hL_top
    · have hle := hh_sc.toReal_add_inner_add_sq_le huj (hxi ▸ EReal.coe_ne_top _)
      rw [hxj, hxi, EReal.toReal_coe, EReal.toReal_coe, real_inner_comm] at hle
      simpa using hle
    · set L₀ : ℝ := L.toReal
      have hL_eq : L = (L₀ : EReal) := (EReal.coe_toReal hL_top hL_bot).symm
      have hμL₀ : μ < L₀ := EReal.coe_lt_coe_iff.mp (hL_eq ▸ hμL)
      obtain ⟨hfin, hdiff, hlip⟩ := hh_sm hL_top
      set f : H → ℝ := fun z ↦ (h z).toReal
      have hh_coe : h = fun z ↦ (f z : EReal) :=
        funext fun z ↦ (EReal.coe_toReal (hfin z) (hh_prop.ne_bot z)).symm
      have hf_sc : StrongConvexOn Set.univ μ f :=
        VariationalAnalysis.isStronglyConvexWith_coe_iff.mp (hh_coe ▸ hh_sc)
      have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn hf_sc hμ
      have hui_eq : u i = gradient f (x i) :=
        (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf_conv
          (hasFDerivAt_innerSL_gradient hdiff (x i))).mp (hh_coe ▸ hui)
      have huj_eq : u j = gradient f (x j) :=
        (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf_conv
          (hasFDerivAt_innerSL_gradient hdiff (x j))).mp (hh_coe ▸ huj)
      have hfxi : f (x i) = F i := by simp [f, hxi]
      have hfxj : f (x j) = F j := by simp [f, hxj]
      have hres := smoothInterpResidual_nonneg hμ hμL₀ hf_sc hdiff hlip (x i) (x j)
      rw [smoothInterpResidual_apply, hfxi, hfxj, ← hui_eq, ← huj_eq] at hres
      rw [hL_eq, interpCurvatureCoeff_coe]
      linarith
  · intro hpair
    by_cases hJ : Nonempty J
    · set FTil : J → ℝ := fun i ↦ F i - μ / 2 * ‖x i‖ ^ 2
      set uTil : J → H := fun i ↦ u i - μ • x i
      have hshift_pair : ∀ i j : J,
          FTil j + ⟪uTil j, x i - x j⟫_ℝ +
            interpCurvatureCoeff μ L * ‖uTil i - uTil j‖ ^ 2 ≤ FTil i := fun i j ↦ by
        have hp := hpair i j
        have hu_diff : uTil i - uTil j = u i - u j - μ • (x i - x j) := by
          dsimp only [uTil]
          module
        have hnorm_ij : ‖x i - x j‖ ^ 2 = ‖x i‖ ^ 2 - ‖x j‖ ^ 2 - 2 * ⟪x j, x i - x j⟫_ℝ := by
          rw [show x i = x j + (x i - x j) by abel, norm_add_sq_real]
          have : x j + (x i - x j) - x j = x i - x j := by abel
          rw [this]
          ring
        have hnorm_μ : μ / 2 * ‖x i - x j‖ ^ 2 =
            μ / 2 * ‖x i‖ ^ 2 - μ / 2 * ‖x j‖ ^ 2 - μ * ⟪x j, x i - x j⟫_ℝ := by
          linear_combination (μ / 2) * hnorm_ij
        have hinner_u : ⟪uTil j, x i - x j⟫_ℝ = ⟪u j, x i - x j⟫_ℝ - μ * ⟪x j, x i - x j⟫_ℝ := by
          dsimp only [uTil]
          rw [inner_sub_left, inner_smul_left]
          simp only [conj_trivial]
        rw [hu_diff]
        dsimp only [FTil]
        linarith [hp, hnorm_μ, hinner_u]
      rcases eq_or_ne L ⊤ with rfl | hL_top
      · have hc_top : ∀ i j : J, FTil j + ⟪uTil j, x i - x j⟫_ℝ ≤ FTil i := fun i j ↦ by
          simpa using hshift_pair i j
        obtain ⟨hTil₀, hcont, hconv, _, heval, hsub⟩ :=
          exists_max_affine_interpolating x FTil uTil hc_top
        let f : H → ℝ := fun z ↦ hTil₀ z + μ / 2 * ‖z‖ ^ 2
        refine ⟨fun z ↦ (f z : EReal), ?_, fun i ↦ ?_⟩
        · rw [isSmoothStronglyConvexProper_iff]
          have hf_cont : Continuous f :=
            hcont.add (continuous_const.mul (continuous_norm.pow 2))
          have hf_sc : StrongConvexOn Set.univ μ f := by
            rw [strongConvexOn_iff_convex]
            convert hconv using 1
            ext z
            dsimp only [f]
            ring
          exact ⟨top_ne_bot, ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
            (continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous,
            VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hf_sc,
            fun h ↦ (h rfl).elim⟩
        · refine ⟨?_, ?_⟩
          · dsimp only [f, FTil] at heval ⊢
            rw [heval i]
            congr 1
            ring
          · rw [TauCeti.mem_subdifferential_coe_iff]
            intro z
            have hsub_i := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) hTil₀).mp (hsub i) z
            rw [innerₗ_apply_apply] at hsub_i ⊢
            have hq : μ / 2 * ‖x i‖ ^ 2 + ⟪z - x i, μ • x i⟫_ℝ ≤ μ / 2 * ‖z‖ ^ 2 := by
              have hid : ‖z‖ ^ 2 - ‖x i‖ ^ 2 - 2 * ⟪z - x i, x i⟫_ℝ = ‖z - x i‖ ^ 2 := by
                rw [show z = x i + (z - x i) by abel, norm_add_sq_real]
                have : x i + (z - x i) - x i = z - x i := by abel
                rw [this, real_inner_comm]
                ring
              have hid_μ : μ / 2 * ‖z‖ ^ 2 - μ / 2 * ‖x i‖ ^ 2 - μ * ⟪z - x i, x i⟫_ℝ =
                  μ / 2 * ‖z - x i‖ ^ 2 := by
                linear_combination (μ / 2) * hid
              have hnn : 0 ≤ μ / 2 * ‖z - x i‖ ^ 2 := by positivity
              rw [inner_smul_right]
              linarith
            have hu_eq : ⟪z - x i, u i⟫_ℝ = ⟪z - x i, uTil i⟫_ℝ + ⟪z - x i, μ • x i⟫_ℝ := by
              rw [← inner_add_right]
              congr 1
              dsimp only [uTil]
              abel
            dsimp only [f]
            linarith
      · have hL_bot : L ≠ ⊥ := fun hbot ↦ not_lt_bot (hbot ▸ hμL)
        set L₀ : ℝ := L.toReal
        have hL_eq : L = (L₀ : EReal) := (EReal.coe_toReal hL_top hL_bot).symm
        have hμL₀ : μ < L₀ := EReal.coe_lt_coe_iff.mp (hL_eq ▸ hμL)
        set LTil : ℝ := L₀ - μ
        have hLTil : 0 < LTil := sub_pos.mpr hμL₀
        set y : J → H := fun j ↦ x j - LTil⁻¹ • uTil j
        set c : J → ℝ := fun j ↦ FTil j - 1 / (2 * LTil) * ‖uTil j‖ ^ 2
        have hc_fin : ∀ i j : J, c j + ⟪uTil j, y i - y j⟫_ℝ ≤ c i := fun i j ↦ by
          have hp := hshift_pair i j
          rw [hL_eq, interpCurvatureCoeff_coe] at hp
          have hy_diff : y i - y j = (x i - x j) - LTil⁻¹ • (uTil i - uTil j) := by
            dsimp only [y]
            module
          have hnorm_u : ‖uTil i - uTil j‖ ^ 2 =
              ‖uTil i‖ ^ 2 - ‖uTil j‖ ^ 2 - 2 * ⟪uTil j, uTil i - uTil j⟫_ℝ := by
            rw [show uTil i = uTil j + (uTil i - uTil j) by abel, norm_add_sq_real]
            have : uTil j + (uTil i - uTil j) - uTil j = uTil i - uTil j := by abel
            rw [this]
            ring
          have hnorm_u' : 1 / (2 * (L₀ - μ)) * ‖uTil i - uTil j‖ ^ 2 =
              1 / (2 * (L₀ - μ)) * ‖uTil i‖ ^ 2 - 1 / (2 * (L₀ - μ)) * ‖uTil j‖ ^ 2 -
                (L₀ - μ)⁻¹ * ⟪uTil j, uTil i - uTil j⟫_ℝ := by
            have h1 := congrArg (1 / (2 * (L₀ - μ)) * ·) hnorm_u
            have h2 : 1 / (2 * (L₀ - μ)) * (2 * ⟪uTil j, uTil i - uTil j⟫_ℝ) =
                (L₀ - μ)⁻¹ * ⟪uTil j, uTil i - uTil j⟫_ℝ := by
              have hne : L₀ - μ ≠ 0 := hLTil.ne'
              field_simp [hne]
            linarith [h1, h2]
          rw [hy_diff, inner_sub_right, inner_smul_right]
          dsimp only [c, LTil] at hp ⊢
          linarith [hp, hnorm_u']
        obtain ⟨φ₀, _, _, hΦ, heval_c, hsub_c⟩ := exists_max_affine_interpolating y c uTil hc_fin
        set Φ : H → EReal := fun z ↦ (φ₀ z : EReal)
        let τ : ℝ≥0 := ⟨LTil⁻¹, inv_nonneg.mpr hLTil.le⟩
        have hτ : 0 < τ := Subtype.mk_lt_mk.mpr (inv_pos.mpr hLTil)
        have hτ_inv : (τ : ℝ)⁻¹ = LTil := inv_inv LTil
        have hy_prox : ∀ i : J, y i = VariationalAnalysis.proximalOp Φ τ (x i) := fun i ↦ by
          rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hΦ.isProperPotential
            hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ]
          have hxy : x i - y i = LTil⁻¹ • uTil i := by
            dsimp only [y]
            abel
          rw [hxy, hτ_inv, smul_smul, mul_inv_cancel₀ hLTil.ne', one_smul]
          exact hsub_c i
        set hTil : H → ℝ := fun z ↦ (TauCeti.moreauYosida Φ τ z).toReal
        set f : H → ℝ := fun z ↦ hTil z + μ / 2 * ‖z‖ ^ 2
        have hgrad_f : ∀ z : H,
            HasGradientAt f ((τ : ℝ)⁻¹ • (z - VariationalAnalysis.proximalOp Φ τ z) + μ • z) z :=
          fun z ↦ by
            rw [hasGradientAt_iff_hasFDerivAt_innerSL]
            have h1 := hasGradientAt_iff_hasFDerivAt_innerSL.mp
              (VariationalAnalysis.hasGradientAt_toReal_moreauYosida hΦ.isProperPotential
                hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ z)
            have h2 := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_half_mul_norm_sq μ z)
            convert h1.fun_add h2 using 1
            exact map_add (innerSL ℝ) _ _
        have hf_diff : Differentiable ℝ f := fun z ↦ (hgrad_f z).differentiableAt
        have hf_sc : StrongConvexOn Set.univ μ f := by
          rw [strongConvexOn_iff_convex]
          have hhTil_conv := VariationalAnalysis.convexOn_toReal_moreauYosida
            hΦ.isProperPotential hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ
          convert hhTil_conv using 1
          ext z
          dsimp only [f]
          ring
        have hf_lip : ∀ z w : H, ‖gradient f z - gradient f w‖ ≤ L₀ * ‖z - w‖ := fun z w ↦ by
          have hlip_M := (VariationalAnalysis.lipschitzWith_gradient_toReal_moreauYosida
            hΦ.isProperPotential hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ)
          have hM_zw : ‖gradient hTil z - gradient hTil w‖ ≤ (τ⁻¹ : ℝ≥0) * ‖z - w‖ := by
            simpa [dist_eq_norm] using hlip_M.dist_le_mul z w
          have hτ_coe : ((τ⁻¹ : ℝ≥0) : ℝ) = LTil := by
            rw [NNReal.coe_inv]
            exact hτ_inv
          rw [hτ_coe] at hM_zw
          have hgz : gradient f z = gradient hTil z + μ • z := by
            rw [(hgrad_f z).gradient, VariationalAnalysis.gradient_toReal_moreauYosida
              hΦ.isProperPotential hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ z]
          have hgw : gradient f w = gradient hTil w + μ • w := by
            rw [(hgrad_f w).gradient, VariationalAnalysis.gradient_toReal_moreauYosida
              hΦ.isProperPotential hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ w]
          calc ‖gradient f z - gradient f w‖
              = ‖(gradient hTil z - gradient hTil w) + μ • (z - w)‖ := by
                rw [hgz, hgw]
                congr 1
                module
            _ ≤ ‖gradient hTil z - gradient hTil w‖ + ‖μ • (z - w)‖ := norm_add_le _ _
            _ = ‖gradient hTil z - gradient hTil w‖ + μ * ‖z - w‖ := by
                rw [norm_smul, Real.norm_of_nonneg hμ]
            _ ≤ LTil * ‖z - w‖ + μ * ‖z - w‖ := by gcongr
            _ = L₀ * ‖z - w‖ := by
                dsimp only [LTil]
                ring
        refine ⟨fun z ↦ (f z : EReal), ?_, fun i ↦ ?_⟩
        · rw [hL_eq, isSmoothStronglyConvexProper_coe_iff]
          exact ⟨hf_sc, hf_diff, hf_lip⟩
        · have hxy_i : x i - VariationalAnalysis.proximalOp Φ τ (x i) = LTil⁻¹ • uTil i := by
            rw [← hy_prox i]
            dsimp only [y]
            abel
          refine ⟨?_, ?_⟩
          · have hM_val := VariationalAnalysis.toReal_moreauYosida_eq hΦ.isProperPotential
              hΦ.convex_epigraph hΦ.lowerSemicontinuous hτ (x i)
            have hΦ_yi : (Φ (VariationalAnalysis.proximalOp Φ τ (x i))).toReal = c i := by
              rw [← hy_prox i]
              simp [Φ, heval_c i]
            have hnorm_term : ‖x i - VariationalAnalysis.proximalOp Φ τ (x i)‖ ^ 2 / (2 * (τ : ℝ)) =
                1 / (2 * LTil) * ‖uTil i‖ ^ 2 := by
              rw [hxy_i, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLTil.le)]
              change (LTil⁻¹ * ‖uTil i‖) ^ 2 / (2 * LTil⁻¹) = 1 / (2 * LTil) * ‖uTil i‖ ^ 2
              field_simp [hLTil.ne']
            have hf_xi : f (x i) = F i := by
              dsimp only [f, hTil, c, FTil] at hM_val hΦ_yi ⊢
              linarith
            simp [hf_xi]
          · have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn hf_sc hμ
            rw [TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf_conv
              (hasFDerivAt_innerSL_gradient hf_diff (x i))]
            rw [(hgrad_f (x i)).gradient, hxy_i, hτ_inv, smul_smul, mul_inv_cancel₀ hLTil.ne',
              one_smul]
            dsimp only [uTil]
            abel
    · refine ⟨fun z : H ↦ ((μ / 2 * ‖z‖ ^ 2 : ℝ) : EReal),
        isSmoothStronglyConvexProper_half_mul_norm_sq hμ le_rfl hμL.le,
        fun i ↦ False.elim (hJ ⟨i⟩)⟩

end Interpolation

/-! ### Composite minimizer existence, uniqueness, and subdifferential optimality -/

section CompositeMinimizer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Contraction property of the forward-backward proximal-gradient operator
$T(x) = \mathrm{prox}_{L^{-1} g}(x - L^{-1} \nabla f(x))$ with contraction factor $1 - \mu / L$
whenever $0 < \mu < L$, $f$ is differentiable and $\mu$-strongly convex with $L$-Lipschitz gradient,
and $g \in \Gamma_0(H)$. -/
theorem contractingWith_proximalOp_sub_inv_smul_gradient {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    {f : H → ℝ} (hf_sc : StrongConvexOn Set.univ μ f) (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    {g : H → EReal} (hg : VariationalAnalysis.InGamma0 g) :
    ContractingWith ⟨1 - μ / L, sub_nonneg.mpr ((div_le_one (hμ.trans hμL)).mpr hμL.le)⟩
      (fun x ↦ VariationalAnalysis.proximalOp g ⟨L⁻¹, inv_nonneg.mpr (hμ.trans hμL).le⟩
        (x - L⁻¹ • gradient f x)) := by
  have hL : 0 < L := hμ.trans hμL
  have hLμ : 0 < L - μ := sub_pos.mpr hμL
  have hk_nonneg : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL).mpr hμL.le)
  let τ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
  have hτ : 0 < τ := Subtype.mk_lt_mk.mpr (inv_pos.mpr hL)
  let K : ℝ≥0 := ⟨1 - μ / L, hk_nonneg⟩
  have hK_lt : K < 1 := Subtype.mk_lt_mk.mpr (sub_lt_self 1 (div_pos hμ hL))
  have hlip_step : LipschitzWith K (fun x : H ↦ x - L⁻¹ • gradient f x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(x - L⁻¹ • gradient f x) - (y - L⁻¹ • gradient f y)‖ ≤ (1 - μ / L) * ‖x - y‖
    have hres₁ := smoothInterpResidual_nonneg hμ.le hμL hf_sc hf_diff hf_lip x y
    have hres₂ := smoothInterpResidual_nonneg hμ.le hμL hf_sc hf_diff hf_lip y x
    set u : H := x - y
    set w : H := gradient f x - gradient f y - μ • u
    have hcoco : ‖w‖ ^ 2 ≤ (L - μ) * ⟪w, u⟫_ℝ := by
      have hw_rev : gradient f y - gradient f x - μ • (y - x) = -w := by
        dsimp only [w, u]
        module
      rw [smoothInterpResidual_apply] at hres₁ hres₂
      rw [hw_rev, norm_neg, norm_sub_rev y x] at hres₂
      have hsum_inner : -⟪gradient f y, x - y⟫_ℝ - ⟪gradient f x, y - x⟫_ℝ - μ * ‖x - y‖ ^ 2 =
          ⟪w, u⟫_ℝ := by
        dsimp only [w, u]
        rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left, inner_sub_left,
          inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [conj_trivial]
        ring
      have hdiv : 2 * (1 / (2 * (L - μ)) * ‖w‖ ^ 2) = (L - μ)⁻¹ * ‖w‖ ^ 2 := by
        field_simp [hLμ.ne']
      have hcomb : (L - μ)⁻¹ * ‖w‖ ^ 2 ≤ ⟪w, u⟫_ℝ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb hLμ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hLμ.ne', one_mul] at hmul
    have hwu_nonneg : 0 ≤ ⟪w, u⟫_ℝ := by
      have : 0 ≤ (L - μ) * ⟪w, u⟫_ℝ := (sq_nonneg ‖w‖).trans hcoco
      exact nonneg_of_mul_nonneg_right this hLμ
    have hstep_eq : (x - L⁻¹ • gradient f x) - (y - L⁻¹ • gradient f y) =
        (1 - μ / L) • u - L⁻¹ • w := by
      dsimp only [u, w]
      rw [show (1 - μ / L : ℝ) = 1 - L⁻¹ * μ by ring]
      module
    have hsq : ‖(x - L⁻¹ • gradient f x) - (y - L⁻¹ • gradient f y)‖ ^ 2 ≤
        ((1 - μ / L) * ‖u‖) ^ 2 := by
      rw [hstep_eq, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hk_nonneg,
        Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inner_smul_left, inner_smul_right,
        real_inner_comm w u]
      simp only [conj_trivial]
      have h1 : 1 - μ / L = (L - μ) * L⁻¹ := by field_simp [hL.ne']
      have h2 : L⁻¹ ^ 2 * ‖w‖ ^ 2 ≤ L⁻¹ ^ 2 * ((L - μ) * ⟪w, u⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hcoco (sq_nonneg _)
      have h3 : (L⁻¹ * ‖w‖) ^ 2 = L⁻¹ ^ 2 * ‖w‖ ^ 2 := by ring
      have h4 : 2 * ((1 - μ / L) * (L⁻¹ * ⟪w, u⟫_ℝ)) = 2 * L⁻¹ ^ 2 * (L - μ) * ⟪w, u⟫_ℝ := by
        rw [h1]
        ring
      have h5 : 0 ≤ L⁻¹ ^ 2 * (L - μ) * ⟪w, u⟫_ℝ := by positivity
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg hk_nonneg (norm_nonneg u))
  have hlip_prox : LipschitzWith 1 (VariationalAnalysis.proximalOp g τ) :=
    VariationalAnalysis.lipschitzWith_one_proximalOp hg.isProperPotential hg.convex_epigraph
      hg.lowerSemicontinuous hτ
  have hcomp : LipschitzWith K
      (fun x ↦ VariationalAnalysis.proximalOp g τ (x - L⁻¹ • gradient f x)) :=
    (one_mul K) ▸ hlip_prox.comp hlip_step
  exact ⟨hK_lt, hcomp⟩

/-- First-order Fermat optimality characterization for composite minimization: for convex
differentiable $f : H \to \mathbb{R}$ and $g \in \Gamma_0(H)$, a point $x^\star \in H$ globally
minimizes $x \mapsto f(x) + g(x)$ if and only if $-\nabla f(x^\star) \in \partial g(x^\star)$. -/
theorem isMinOn_composite_iff_neg_gradient_mem_subdifferential {f : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {g : H → EReal} (hg : VariationalAnalysis.InGamma0 g) {xStar : H} :
    IsMinOn (fun x ↦ (f x : EReal) + g x) Set.univ xStar ↔
      -gradient f xStar ∈ TauCeti.subdifferential (innerₗ H) g xStar := by
  constructor
  · intro hmin
    have hxStar_top : g xStar ≠ ⊤ := by
      obtain ⟨z₀, hz₀⟩ := hg.exists_ne_top
      intro htop
      have hle : (f xStar : EReal) + g xStar ≤ (f z₀ : EReal) + g z₀ := hmin (Set.mem_univ z₀)
      rw [htop, EReal.coe_add_top, top_le_iff] at hle
      exact EReal.add_ne_top (EReal.coe_ne_top _) hz₀ hle
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hg.ne_bot hxStar_top]
    intro y hy_top
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
    suffices hdir : (g xStar).toReal - (g y).toReal ≤ ⟪gradient f xStar, y - xStar⟫_ℝ by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set v : H := y - xStar
    have hv1_pos : 0 < ‖v‖ + 1 := by positivity
    have ho := (Asymptotics.isLittleO_iff.mp
      (hasGradientAt_iff_isLittleO_nhds_zero.mp (hf_diff xStar).hasGradientAt))
      (div_pos hε hv1_pos)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ho
    set t : ℝ := min (1 / 2) (δ / (2 * (‖v‖ + 1)))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_lt_one.le
    set xt : H := (1 - t) • xStar + t • y
    have hxt_eq : xt = xStar + t • v := by
      dsimp only [xt, v]
      module
    have hepi_x : g xStar ≤ (((g xStar).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hxStar_top (hg.ne_bot xStar)).ge
    have hepi_y : g y ≤ (((g y).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hy_top (hg.ne_bot y)).ge
    have hcomb := hg.convex_epigraph (x := (xStar, (g xStar).toReal))
      (y := (y, (g y).toReal)) hepi_x hepi_y h1t ht_pos.le (sub_add_cancel 1 t)
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    have hxt_top : g xt ≠ ⊤ := fun htop ↦
      EReal.coe_ne_top _ (top_le_iff.mp (htop ▸ hcomb))
    have hg_xt : (g xt).toReal ≤ (1 - t) * (g xStar).toReal + t * (g y).toReal := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hxt_top (hg.ne_bot xt)]
      exact hcomb
    have hmin_t : (f xStar : EReal) + g xStar ≤ (f xt : EReal) + g xt := hmin (Set.mem_univ xt)
    rw [← EReal.coe_toReal hxStar_top (hg.ne_bot xStar),
      ← EReal.coe_toReal hxt_top (hg.ne_bot xt), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hmin_t
    have hmul : t * ((g xStar).toReal - (g y).toReal) ≤ f (xStar + t • v) - f xStar := by
      rw [← hxt_eq]
      linarith
    have htv_lt : dist (t • v) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have ht_le : t ≤ δ / (2 * (‖v‖ + 1)) := min_le_right _ _
      have hv_lt : ‖v‖ < ‖v‖ + 1 := lt_add_one _
      calc t * ‖v‖ ≤ (δ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
            mul_le_mul ht_le hv_lt.le (norm_nonneg _) (by positivity)
        _ = δ / 2 := by
            field_simp [hv1_pos.ne']
        _ < δ := half_lt_self hδ
    have hrem := hball htv_lt
    rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right] at hrem
    have hrem_upper :
        f (xStar + t • v) - f xStar - t * ⟪gradient f xStar, v⟫_ℝ ≤ t * ε := by
      have h1 : f (xStar + t • v) - f xStar - t * ⟪gradient f xStar, v⟫_ℝ ≤
          (ε / (‖v‖ + 1)) * (t * ‖v‖) := (le_abs_self _).trans hrem
      have h2 : (ε / (‖v‖ + 1)) * (t * ‖v‖) ≤ (ε / (‖v‖ + 1)) * (t * (‖v‖ + 1)) := by
        gcongr
        linarith
      have h3 : (ε / (‖v‖ + 1)) * (t * (‖v‖ + 1)) = t * ε := by
        field_simp [hv1_pos.ne']
      linarith
    have hprod : t * ((g xStar).toReal - (g y).toReal) ≤
        t * (⟪gradient f xStar, v⟫_ℝ + ε) := by linarith
    exact le_of_mul_le_mul_left hprod ht_pos
  · intro hsub x _
    change (f xStar : EReal) + g xStar ≤ (f x : EReal) + g x
    have hxStar_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsub
    by_cases hx_top : g x = ⊤
    · rw [hx_top, EReal.coe_add_top]
      exact le_top
    · have hg_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hx_top
      rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hg_le
      have hf_le := hf_conv.add_inner_le_of_hasFDerivAt
        (hasFDerivAt_innerSL_gradient hf_diff xStar) x
      rw [← EReal.coe_toReal hxStar_top (hg.ne_bot xStar),
        ← EReal.coe_toReal hx_top (hg.ne_bot x), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith

/-- Existence and uniqueness of the global minimizer of the composite objective
$x \mapsto f(x) + g(x)$ on a complete real Hilbert space whenever $0 < \mu < L$, $f$ is
differentiable and $\mu$-strongly convex with $L$-Lipschitz gradient, and $g \in \Gamma_0(H)$. -/
theorem existsUnique_isMinOn_composite {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    {f : H → ℝ} (hf_sc : StrongConvexOn Set.univ μ f) (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    {g : H → EReal} (hg : VariationalAnalysis.InGamma0 g) :
    ∃! xStar : H, IsMinOn (fun x ↦ (f x : EReal) + g x) Set.univ xStar := by
  have hL : 0 < L := hμ.trans hμL
  let τ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
  have hτ : 0 < τ := Subtype.mk_lt_mk.mpr (inv_pos.mpr hL)
  set T : H → H := fun x ↦ VariationalAnalysis.proximalOp g τ (x - L⁻¹ • gradient f x)
  have hcontract := contractingWith_proximalOp_sub_inv_smul_gradient hμ hμL hf_sc hf_diff hf_lip hg
  have hfix_iff : ∀ xStar : H,
      IsMinOn (fun x ↦ (f x : EReal) + g x) Set.univ xStar ↔ Function.IsFixedPt T xStar := by
    intro xStar
    rw [isMinOn_composite_iff_neg_gradient_mem_subdifferential
        (strongConvexOn_convexOn hf_sc hμ.le) hf_diff hg,
      Function.IsFixedPt, eq_comm,
      VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hg.isProperPotential
        hg.convex_epigraph hg.lowerSemicontinuous hτ]
    have hstep : (τ : ℝ)⁻¹ • (xStar - L⁻¹ • gradient f xStar - xStar) = -gradient f xStar := by
      have hτ_inv : (τ : ℝ)⁻¹ = L := inv_inv L
      rw [hτ_inv, show xStar - L⁻¹ • gradient f xStar - xStar = -(L⁻¹ • gradient f xStar) by abel,
        smul_neg, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    rw [hstep]
  refine ⟨hcontract.fixedPoint T, (hfix_iff _).mpr hcontract.fixedPoint_isFixedPt, fun y hy ↦ ?_⟩
  exact hcontract.fixedPoint_unique ((hfix_iff y).mp hy)

end CompositeMinimizer

end Optimization
