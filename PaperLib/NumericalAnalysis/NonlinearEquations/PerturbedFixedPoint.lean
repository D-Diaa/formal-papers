module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Asymptotics.Arith

/-!
# Perturbed Sub-Problem Remainder Decomposition and Fréchet Linearization

This module develops the perturbation difference remainder operator and the lagged versus
remainder-corrected right-hand side operators arising in perturbed fixed-point and
predictor-corrector sub-problems:
1. **Perturbation difference remainder and lagged vs. remainder-corrected operators**:
   `perturbRemainder` ($\mathcal{R}_G(y^+, y) = G(y^+) - G(y)$), `uncorrectedPerturbRHS`
   ($\mathcal{U}_{a, F, G, \varepsilon}(y^+, y) = a + F(y^+) + \varepsilon \cdot G(y)$), and
   `correctedPerturbRHS`
   ($\mathcal{C}_{a, F, G, \varepsilon}(y^+, y) = a + F(y^+) + \varepsilon \cdot G(y) +
   \varepsilon \cdot \mathcal{R}_G(y^+, y)$).
2. **Algebraic cocycle, product splitting, and remainder-separated fixed points**: diagonal
   vanishing (`perturbRemainder_self`), antisymmetry (`perturbRemainder_anticomm`), additive
   cocycle transitivity (`perturbRemainder_trans`), product-space component splitting
   (`perturbRemainder_prod`), exact cancellation of the lagged reference state
   (`correctedPerturbRHS_eq`, `correctedPerturbRHS_sub_uncorrectedPerturbRHS`), equivalence with
   the perturbed fixed-point equation (`perturbed_fixedPoint_iff_correctedPerturbRHS`,
   `perturbed_fixedPoint_iff_remainder_sep`), and two-stage predictor-corrector defect evaluation
   (`add_perturbRemainder_of_uncorrected_eq`).
3. **Lipschitz bounds, uniform-continuity, and filter convergence**: norm estimates under
   `LipschitzWith` and real-constant Lipschitz bounds (`norm_perturbRemainder_le_of_lipschitzWith`,
   `norm_perturbRemainder_le_of_norm_sub_le`, `norm_corrected_sub_uncorrected_le`) and filter
   convergence to zero under uniform continuity, Lipschitz continuity, and pointwise continuity
   (`tendsto_perturbRemainder_of_uniformContinuous`, `tendsto_perturbRemainder_of_lipschitzWith`,
   `tendsto_perturbRemainder_nhds_zero`, `tendsto_perturbRemainder_of_tendsto_of_sub_tendsto_zero`,
   `tendsto_perturbRemainder_succ_atTop`).
4. **Fréchet derivative linearization and quadratic remainder**: additive decomposition into a
   continuous linear approximation plus linearization error (`perturbRemainder_eq_fderiv_add_sub`),
   equivalence between Fréchet differentiability and the little-$o$ remainder asymptotic
   (`hasFDerivAt_iff_perturbRemainder_isLittleO`, `HasFDerivAt.perturbRemainder_sub_isLittleO`,
   `HasFDerivAt.perturbRemainder_sub_isLittleO_norm`), and the exact quadratic remainder identity
   over commutative rings (`perturbRemainder_sq_sub_linear`).

## Main declarations

- `perturbRemainder`, `uncorrectedPerturbRHS`, `correctedPerturbRHS`: perturbation difference
  remainder and lagged versus remainder-corrected sub-problem right-hand side operators.
- `perturbRemainder_self`, `perturbRemainder_anticomm`, `perturbRemainder_trans`,
  `perturbRemainder_prod`, `correctedPerturbRHS_eq`, `perturbed_fixedPoint_iff_correctedPerturbRHS`,
  `perturbed_fixedPoint_iff_remainder_sep`, `correctedPerturbRHS_sub_uncorrectedPerturbRHS`,
  `add_perturbRemainder_of_uncorrected_eq`: algebraic cocycle, product, and fixed-point remainder
  identities.
- `norm_perturbRemainder_le_of_lipschitzWith`, `norm_perturbRemainder_le_of_norm_sub_le`,
  `norm_corrected_sub_uncorrected_le`, `tendsto_perturbRemainder_nhds_zero`,
  `tendsto_perturbRemainder_of_uniformContinuous`, `tendsto_perturbRemainder_of_lipschitzWith`,
  `tendsto_perturbRemainder_of_tendsto_of_sub_tendsto_zero`,
  `tendsto_perturbRemainder_succ_atTop`: Lipschitz norm bounds and filter convergence of
  perturbation remainders.
- `perturbRemainder_eq_fderiv_add_sub`, `hasFDerivAt_iff_perturbRemainder_isLittleO`,
  `HasFDerivAt.perturbRemainder_sub_isLittleO`, `HasFDerivAt.perturbRemainder_sub_isLittleO_norm`,
  `perturbRemainder_sq_sub_linear`: Fréchet derivative linearization and quadratic remainder
  identities.
-/

public section

section PerturbedRemainderAlgebra

/-- Perturbation difference remainder $\mathcal{R}_G(y^+, y) = G(y^+) - G(y)$ measuring the change
in a perturbation operator $G : X \to Y$ between a candidate state $y^+$ and a reference state
$y$. -/
@[expose]
def perturbRemainder {X Y : Type*} [AddCommGroup Y] (gOp : X → Y) (yPlus y : X) : Y :=
  gOp yPlus - gOp y

/-- Function-level unfolding of `perturbRemainder`. -/
lemma perturbRemainder_def {X Y : Type*} [AddCommGroup Y] (gOp : X → Y) :
    perturbRemainder gOp = fun yPlus y ↦ gOp yPlus - gOp y := rfl

/-- Pointwise evaluation of `perturbRemainder`: $\mathcal{R}_G(y^+, y) = G(y^+) - G(y)$. -/
@[simp, grind =]
lemma perturbRemainder_apply {X Y : Type*} [AddCommGroup Y] (gOp : X → Y) (yPlus y : X) :
    perturbRemainder gOp yPlus y = gOp yPlus - gOp y := rfl

/-- Diagonal vanishing $\mathcal{R}_G(y, y) = 0$ of `perturbRemainder`. -/
lemma perturbRemainder_self {X Y : Type*} [AddCommGroup Y] (gOp : X → Y) (y : X) :
    perturbRemainder gOp y y = 0 := sub_self (gOp y)

/-- Antisymmetry $\mathcal{R}_G(y, y^+) = -\mathcal{R}_G(y^+, y)$ of `perturbRemainder`. -/
lemma perturbRemainder_anticomm {X Y : Type*} [AddCommGroup Y] (gOp : X → Y) (yPlus y : X) :
    perturbRemainder gOp y yPlus = -perturbRemainder gOp yPlus y := (neg_sub _ _).symm

/-- Additive cocycle identity $\mathcal{R}_G(z, y) + \mathcal{R}_G(y, x) = \mathcal{R}_G(z, x)$ for
`perturbRemainder`. -/
lemma perturbRemainder_trans {X Y : Type*} [AddCommGroup Y] (gOp : X → Y) (z y x : X) :
    perturbRemainder gOp z y + perturbRemainder gOp y x = perturbRemainder gOp z x :=
  sub_add_sub_cancel _ _ _

/-- Product-space component splitting of `perturbRemainder` on $Y_1 \times Y_2$. -/
lemma perturbRemainder_prod {X Y₁ Y₂ : Type*} [AddCommGroup Y₁] [AddCommGroup Y₂]
    (g₁ : X → Y₁) (g₂ : X → Y₂) (yPlus y : X) :
    perturbRemainder (fun x ↦ (g₁ x, g₂ x)) yPlus y =
      (perturbRemainder g₁ yPlus y, perturbRemainder g₂ yPlus y) := rfl

/-- Uncorrected (lagged-perturbation) right-hand side
$\mathcal{U}_{a, F, G, \varepsilon}(y^+, y) = a + F(y^+) + \varepsilon \cdot G(y)$ of a perturbed
sub-problem with constant offset $a$, unperturbed operator $F$, perturbation operator $G$, and
perturbation parameter $\varepsilon$. -/
@[expose]
def uncorrectedPerturbRHS {R X : Type*} [AddCommGroup X] [SMul R X]
    (a : X) (fOp gOp : X → X) (ε : R) (yPlus y : X) : X :=
  a + fOp yPlus + ε • gOp y

/-- Function-level unfolding of `uncorrectedPerturbRHS`. -/
lemma uncorrectedPerturbRHS_def {R X : Type*} [AddCommGroup X] [SMul R X]
    (a : X) (fOp gOp : X → X) (ε : R) :
    uncorrectedPerturbRHS a fOp gOp ε = fun yPlus y ↦ a + fOp yPlus + ε • gOp y := rfl

/-- Pointwise evaluation of `uncorrectedPerturbRHS`. -/
@[simp, grind =]
lemma uncorrectedPerturbRHS_apply {R X : Type*} [AddCommGroup X] [SMul R X]
    (a : X) (fOp gOp : X → X) (ε : R) (yPlus y : X) :
    uncorrectedPerturbRHS a fOp gOp ε yPlus y = a + fOp yPlus + ε • gOp y := rfl

/-- Remainder-corrected right-hand side
$\mathcal{C}_{a, F, G, \varepsilon}(y^+, y) = a + F(y^+) + \varepsilon \cdot G(y) +
\varepsilon \cdot \mathcal{R}_G(y^+, y)$ separating the lagged perturbation evaluation $G(y)$ from
the difference remainder $\mathcal{R}_G(y^+, y) = G(y^+) - G(y)$. -/
@[expose]
def correctedPerturbRHS {R X : Type*} [AddCommGroup X] [SMul R X]
    (a : X) (fOp gOp : X → X) (ε : R) (yPlus y : X) : X :=
  a + fOp yPlus + ε • gOp y + ε • perturbRemainder gOp yPlus y

/-- Function-level unfolding of `correctedPerturbRHS`. -/
lemma correctedPerturbRHS_def {R X : Type*} [AddCommGroup X] [SMul R X]
    (a : X) (fOp gOp : X → X) (ε : R) :
    correctedPerturbRHS a fOp gOp ε =
      fun yPlus y ↦ a + fOp yPlus + ε • gOp y + ε • perturbRemainder gOp yPlus y := rfl

/-- Pointwise evaluation of `correctedPerturbRHS`. -/
@[simp, grind =]
lemma correctedPerturbRHS_apply {R X : Type*} [AddCommGroup X] [SMul R X]
    (a : X) (fOp gOp : X → X) (ε : R) (yPlus y : X) :
    correctedPerturbRHS a fOp gOp ε yPlus y =
      a + fOp yPlus + ε • gOp y + ε • perturbRemainder gOp yPlus y := rfl

/-- Algebraic cancellation of the lagged reference state $y$ inside `correctedPerturbRHS`:
$\mathcal{C}_{a, F, G, \varepsilon}(y^+, y) = a + F(y^+) + \varepsilon \cdot G(y^+)$. -/
theorem correctedPerturbRHS_eq {R X : Type*} [AddCommGroup X] [DistribSMul R X]
    (a : X) (fOp gOp : X → X) (ε : R) (yPlus y : X) :
    correctedPerturbRHS a fOp gOp ε yPlus y = a + fOp yPlus + ε • gOp yPlus := by
  simp only [correctedPerturbRHS_apply, perturbRemainder_apply, smul_sub, add_assoc]
  rw [add_sub_cancel]

/-- Equivalence between the perturbed fixed-point equation
$y^* = a + F(y^*) + \varepsilon \cdot G(y^*)$ and the remainder-corrected equation
$y^* = \mathcal{C}_{a, F, G, \varepsilon}(y^*, y)$ for any reference state $y \in X$. -/
theorem perturbed_fixedPoint_iff_correctedPerturbRHS {R X : Type*} [AddCommGroup X]
    [DistribSMul R X] (a : X) (fOp gOp : X → X) (ε : R) (yStar y : X) :
    yStar = a + fOp yStar + ε • gOp yStar ↔
      yStar = correctedPerturbRHS a fOp gOp ε yStar y := by
  rw [correctedPerturbRHS_eq]

/-- Remainder-separated characterization of a perturbed fixed point: for every reference state
$y \in X$, $y^* = a + F(y^*) + \varepsilon \cdot G(y^*)$ holds if and only if
$y^* = a + F(y^*) + \varepsilon \cdot G(y) + \varepsilon \cdot \mathcal{R}_G(y^*, y)$. -/
theorem perturbed_fixedPoint_iff_remainder_sep {R X : Type*} [AddCommGroup X] [DistribSMul R X]
    (a : X) (fOp gOp : X → X) (ε : R) (yStar y : X) :
    yStar = a + fOp yStar + ε • gOp yStar ↔
      yStar = a + fOp yStar + ε • gOp y + ε • perturbRemainder gOp yStar y :=
  perturbed_fixedPoint_iff_correctedPerturbRHS a fOp gOp ε yStar y

/-- Exact discrepancy between the remainder-corrected operator `correctedPerturbRHS` and the
uncorrected lagged operator `uncorrectedPerturbRHS`:
$\mathcal{C}_{a, F, G, \varepsilon}(y^+, y) - \mathcal{U}_{a, F, G, \varepsilon}(y^+, y) =
\varepsilon \cdot \mathcal{R}_G(y^+, y)$. -/
theorem correctedPerturbRHS_sub_uncorrectedPerturbRHS {R X : Type*} [AddCommGroup X] [SMul R X]
    (a : X) (fOp gOp : X → X) (ε : R) (yPlus y : X) :
    correctedPerturbRHS a fOp gOp ε yPlus y - uncorrectedPerturbRHS a fOp gOp ε yPlus y =
      ε • perturbRemainder gOp yPlus y :=
  add_sub_cancel_left (a + fOp yPlus + ε • gOp y) (ε • perturbRemainder gOp yPlus y)

/-- Two-stage predictor-corrector defect identity: if $y_{1/2}$ solves the uncorrected lagged
equation $y_{1/2} = \mathcal{U}_{a, F, G, \varepsilon}(y_{1/2}, y)$, then adding
$\varepsilon \cdot \mathcal{R}_G(y_{1/2}, y)$ evaluates the full perturbed operator
$a + F(y_{1/2}) + \varepsilon \cdot G(y_{1/2})$ at $y_{1/2}$. -/
theorem add_perturbRemainder_of_uncorrected_eq {R X : Type*} [AddCommGroup X] [DistribSMul R X]
    {a : X} {fOp gOp : X → X} {ε : R} {yHalf y : X}
    (h : yHalf = uncorrectedPerturbRHS a fOp gOp ε yHalf y) :
    yHalf + ε • perturbRemainder gOp yHalf y = a + fOp yHalf + ε • gOp yHalf := by
  calc
    yHalf + ε • perturbRemainder gOp yHalf y
      = uncorrectedPerturbRHS a fOp gOp ε yHalf y + ε • perturbRemainder gOp yHalf y := by
          rw [← h]
    _ = correctedPerturbRHS a fOp gOp ε yHalf y := rfl
    _ = a + fOp yHalf + ε • gOp yHalf := correctedPerturbRHS_eq a fOp gOp ε yHalf y

/-- Explicit quadratic Fréchet remainder identity over any commutative ring: for $G(x) = x^2$, the
difference $\mathcal{R}_G(y^+, y)$ minus its linearization $2 y^+ (y^+ - y)$ at $y^+$ equals
$-(y^+ - y)^2$. -/
theorem perturbRemainder_sq_sub_linear {R : Type*} [CommRing R] (yPlus y : R) :
    perturbRemainder (fun x : R ↦ x ^ 2) yPlus y - (2 * yPlus) * (yPlus - y) =
      -(yPlus - y) ^ 2 := by
  simp only [perturbRemainder_apply]
  ring

end PerturbedRemainderAlgebra

section PerturbedRemainderAnalysis

open Filter Asymptotics Topology

/-- Norm bound on `perturbRemainder` for a `LipschitzWith` perturbation map $G : E \to F$:
$\|\mathcal{R}_G(y^+, y)\| \le K \|y^+ - y\|$. -/
theorem norm_perturbRemainder_le_of_lipschitzWith {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {gOp : E → F} {K : NNReal} (hLip : LipschitzWith K gOp)
    (yPlus y : E) :
    ‖perturbRemainder gOp yPlus y‖ ≤ (K : ℝ) * ‖yPlus - y‖ :=
  hLip.norm_sub_le yPlus y

/-- Norm bound on `perturbRemainder` from a real-constant Lipschitz estimate
$\|G(u) - G(v)\| \le L \|u - v\|$. -/
theorem norm_perturbRemainder_le_of_norm_sub_le {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {gOp : E → F} {L : ℝ}
    (hLip : ∀ u v : E, ‖gOp u - gOp v‖ ≤ L * ‖u - v‖) (yPlus y : E) :
    ‖perturbRemainder gOp yPlus y‖ ≤ L * ‖yPlus - y‖ :=
  hLip yPlus y

/-- Norm bound on the discrepancy between `correctedPerturbRHS` and `uncorrectedPerturbRHS` under a
`LipschitzWith` bound on the perturbation map $G$:
$\|\mathcal{C}_{a, F, G, \varepsilon}(y^+, y) - \mathcal{U}_{a, F, G, \varepsilon}(y^+, y)\| \le
\|\varepsilon\| (K \|y^+ - y\|)$. -/
theorem norm_corrected_sub_uncorrected_le {R E : Type*} [SeminormedRing R]
    [SeminormedAddCommGroup E] [SMul R E] [NormSMulClass R E] (a : E) (fOp : E → E) {gOp : E → E}
    {K : NNReal} (hLip : LipschitzWith K gOp) (ε : R) (yPlus y : E) :
    ‖correctedPerturbRHS a fOp gOp ε yPlus y - uncorrectedPerturbRHS a fOp gOp ε yPlus y‖ ≤
      ‖ε‖ * ((K : ℝ) * ‖yPlus - y‖) := by
  rw [correctedPerturbRHS_sub_uncorrectedPerturbRHS, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_perturbRemainder_le_of_lipschitzWith hLip yPlus y)
    (norm_nonneg ε)

/-- If $G : X \to Y$ is continuous at $y^+$, then $\mathcal{R}_G(y^+, y) \to 0$ as $y \to y^+$. -/
theorem tendsto_perturbRemainder_nhds_zero {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [TopologicalSpace Y] [ContinuousSub Y] {gOp : X → Y} {yPlus : X}
    (hcont : ContinuousAt gOp yPlus) :
    Tendsto (fun y ↦ perturbRemainder gOp yPlus y) (𝓝 yPlus) (𝓝 0) := by
  simpa only [perturbRemainder_apply, sub_self] using
    (tendsto_const_nhds (x := gOp yPlus)).sub hcont.tendsto

/-- If $G : E \to F$ is uniformly continuous on seminormed additive groups, then
$u_k - v_k \to 0$ implies $\mathcal{R}_G(u_k, v_k) = G(u_k) - G(v_k) \to 0$ along any filter $l$. -/
theorem tendsto_perturbRemainder_of_uniformContinuous {α E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {gOp : E → F} {l : Filter α} {u v : α → E}
    (hG : UniformContinuous gOp) (huv : Tendsto (fun k ↦ u k - v k) l (𝓝 0)) :
    Tendsto (fun k ↦ perturbRemainder gOp (u k) (v k)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds] at huv ⊢
  intro ε hε
  obtain ⟨δ, hδ, hGδ⟩ := Metric.uniformContinuous_iff.mp hG ε hε
  filter_upwards [huv δ hδ] with k hk
  rw [perturbRemainder_apply, dist_zero_right, ← dist_eq_norm]
  apply hGδ
  rwa [dist_zero_right, ← dist_eq_norm] at hk

/-- If $G : E \to F$ is `LipschitzWith`, then $u_k - v_k \to 0$ implies
$\mathcal{R}_G(u_k, v_k) \to 0$ along any filter $l$. -/
theorem tendsto_perturbRemainder_of_lipschitzWith {α E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {gOp : E → F} {K : NNReal} {l : Filter α} {u v : α → E}
    (hLip : LipschitzWith K gOp) (huv : Tendsto (fun k ↦ u k - v k) l (𝓝 0)) :
    Tendsto (fun k ↦ perturbRemainder gOp (u k) (v k)) l (𝓝 0) :=
  tendsto_perturbRemainder_of_uniformContinuous hLip.uniformContinuous huv

/-- Pointwise continuity convergence of `perturbRemainder`: if $G$ is continuous at $y^*$,
$v_k \to y^*$, and $u_k - v_k \to 0$, then $\mathcal{R}_G(u_k, v_k) \to 0$. -/
theorem tendsto_perturbRemainder_of_tendsto_of_sub_tendsto_zero {α E F : Type*}
    [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
    [AddCommGroup F] [TopologicalSpace F] [ContinuousSub F]
    {gOp : E → F} {yStar : E} {l : Filter α} {u v : α → E}
    (hG : ContinuousAt gOp yStar) (hv : Tendsto v l (𝓝 yStar))
    (huv : Tendsto (fun k ↦ u k - v k) l (𝓝 0)) :
    Tendsto (fun k ↦ perturbRemainder gOp (u k) (v k)) l (𝓝 0) := by
  have hu : Tendsto u l (𝓝 yStar) := by
    have hsum : Tendsto (fun k ↦ u k - v k + v k) l (𝓝 (0 + yStar)) := huv.add hv
    simpa only [sub_add_cancel, zero_add] using hsum
  simpa only [perturbRemainder_apply, Function.comp_def, sub_self] using
    (hG.tendsto.comp hu).sub (hG.tendsto.comp hv)

/-- Successive-iterate convergence of `perturbRemainder`: if $y_k \to y^*$ as $k \to \infty$ and
$G$ is continuous at $y^*$, then $\mathcal{R}_G(y_{k+1}, y_k) \to 0$ as $k \to \infty$. -/
theorem tendsto_perturbRemainder_succ_atTop {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [TopologicalSpace Y] [ContinuousSub Y] {gOp : X → Y} {yStar : X} {ySeq : ℕ → X}
    (hG : ContinuousAt gOp yStar) (hy : Tendsto ySeq atTop (𝓝 yStar)) :
    Tendsto (fun k ↦ perturbRemainder gOp (ySeq (k + 1)) (ySeq k)) atTop (𝓝 0) := by
  have hy_succ : Tendsto (fun k ↦ ySeq (k + 1)) atTop (𝓝 yStar) :=
    hy.comp (tendsto_add_atTop_nat 1)
  simpa only [perturbRemainder_apply, Function.comp_def, sub_self] using
    (hG.tendsto.comp hy_succ).sub (hG.tendsto.comp hy)

/-- Decomposition of `perturbRemainder` into a continuous linear approximation $DG(y^+ - y)$ plus
the linearization error $\mathcal{R}_G(y^+, y) - DG(y^+ - y)$. -/
theorem perturbRemainder_eq_fderiv_add_sub {𝕜 E F : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]
    (gOp : E → F) (dG : E →L[𝕜] F) (yPlus y : E) :
    perturbRemainder gOp yPlus y =
      dG (yPlus - y) + (perturbRemainder gOp yPlus y - dG (yPlus - y)) :=
  (add_sub_cancel (dG (yPlus - y)) (perturbRemainder gOp yPlus y)).symm

/-- Fréchet differentiability of $G$ at $y^+$ with derivative $DG$ is equivalent to the asymptotic
linearization estimate $\mathcal{R}_G(y^+, y) - DG(y^+ - y) = o(y^+ - y)$ as $y \to y^+$. -/
theorem hasFDerivAt_iff_perturbRemainder_isLittleO {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {gOp : E → F} {dG : E →L[𝕜] F} {yPlus : E} :
    HasFDerivAt gOp dG yPlus ↔
      (fun y ↦ perturbRemainder gOp yPlus y - dG (yPlus - y)) =o[𝓝 yPlus]
        (fun y ↦ yPlus - y) := by
  rw [hasFDerivAt_iff_isLittleO, ← isLittleO_neg_left, ← isLittleO_neg_right]
  have h1 : (fun y ↦ -(gOp y - gOp yPlus - dG (y - yPlus))) =
      fun y ↦ perturbRemainder gOp yPlus y - dG (yPlus - y) := by
    ext y; rw [perturbRemainder_apply, map_sub, map_sub]; abel
  have h2 : (fun y ↦ -(y - yPlus)) = fun y ↦ yPlus - y := funext fun y ↦ neg_sub y yPlus
  rw [h1, h2]

/-- If $G : E \to F$ has Fréchet derivative $DG$ at $y^+$, then
$\mathcal{R}_G(y^+, y) - DG(y^+ - y) = o(y^+ - y)$ as $y \to y^+$. -/
theorem HasFDerivAt.perturbRemainder_sub_isLittleO {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {gOp : E → F} {dG : E →L[𝕜] F} {yPlus : E} (hG : HasFDerivAt gOp dG yPlus) :
    (fun y ↦ perturbRemainder gOp yPlus y - dG (yPlus - y)) =o[𝓝 yPlus] (fun y ↦ yPlus - y) :=
  hasFDerivAt_iff_perturbRemainder_isLittleO.mp hG

/-- Norm-form Fréchet linearization remainder: if $G : E \to F$ has Fréchet derivative $DG$ at
$y^+$, then $\mathcal{R}_G(y^+, y) - DG(y^+ - y) = o(\|y^+ - y\|)$ as $y \to y^+$. -/
theorem HasFDerivAt.perturbRemainder_sub_isLittleO_norm {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {gOp : E → F} {dG : E →L[𝕜] F} {yPlus : E} (hG : HasFDerivAt gOp dG yPlus) :
    (fun y ↦ perturbRemainder gOp yPlus y - dG (yPlus - y)) =o[𝓝 yPlus]
      (fun y ↦ ‖yPlus - y‖) :=
  hG.perturbRemainder_sub_isLittleO.norm_right

end PerturbedRemainderAnalysis
