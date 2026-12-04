/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Invariance of Domain Ball Inverse and Hadamard's Global Inverse Function Theorem

Develops quantitative local inversion on closed balls via Brouwer's invariance of domain and
Hadamard's global inverse function theorem on real Banach spaces via straight-segment path lifting
and straight-line homotopies:

1. **Compact-domain interior and frontier preservation**: for a continuous injective map
   $f : E \to F$ on a compact subset $K \subseteq E$ between finite-dimensional real normed spaces
   of equal dimension, $f(\mathrm{int}(K)) \subseteq \mathrm{int}(f(K))$
   (`PaperLib.Analysis.interior_image_subset_image_interior`) and
   $\partial(f(K)) \subseteq f(\partial K)$
   (`PaperLib.Analysis.frontier_image_subset_image_frontier`).
2. **Quantitative closed-ball local inverse theorem**: if $f : E \to F$ is continuous and
   $m$-coercive ($\|f(x) - f(y)\| \ge m \|x - y\|$, $m > 0$) on $\overline{B}(z, r)$ ($r > 0$),
   then $\overline{B}(f(z), r m) \subseteq f(\overline{B}(z, r))$
   (`PaperLib.Analysis.closedBall_subset_image_closedBall`), admitting an explicit
   $m^{-1}$-Lipschitz local inverse `PaperLib.Analysis.closedBallLocalInverse` on
   $\overline{B}(f(z), r m)$.
3. **Hadamard's global inverse function theorem**: for a $C^n$ map ($1 \le n$) between real Banach
   spaces whose Fréchet derivative $Df(x)$ is everywhere a continuous linear isomorphism with
   uniformly bounded inverse $\|(Df(x))^{-1}\| \le C$, straight segments lift uniquely with
   $C$-Lipschitz control (`PaperLib.Analysis.exists_segmentLift`,
   `PaperLib.Analysis.eqOn_segmentLift`), $f$ is surjective
   (`PaperLib.Analysis.surjective_of_norm_fderiv_symm_le`) and globally injective
   (`PaperLib.Analysis.injective_of_norm_fderiv_symm_le`), and $f$ promotes to a global
   homeomorphism `PaperLib.Analysis.hadamardHomeomorph` whose inverse is $C^n$, $C$-Lipschitz,
   and satisfies $D(f^{-1})(y) = (Df(f^{-1}(y)))^{-1}$.
4. **Non-degenerate positive and sharpness witnesses**: the nonlinear smooth planar shear map
   $f(x, y) = (x + \frac{1}{2}\sin y, y)$ on `EuclideanSpace ℝ (Fin 2)` and the real exponential
   $\exp : \mathbb{R} \to \mathbb{R}$ exhibiting necessity of the uniform inverse-derivative bound.

## Main declarations

* `PaperLib.Analysis.interior_image_subset_image_interior`,
  `PaperLib.Analysis.frontier_image_subset_image_frontier`
* `PaperLib.Analysis.closedBall_subset_image_closedBall`,
  `PaperLib.Analysis.closedBallLocalInverse`, `PaperLib.Analysis.closedBallLocalInverse_def`,
  `PaperLib.Analysis.closedBallLocalInverse_mem`,
  `PaperLib.Analysis.apply_closedBallLocalInverse`,
  `PaperLib.Analysis.closedBallLocalInverse_apply`,
  `PaperLib.Analysis.norm_closedBallLocalInverse_sub_le`,
  `PaperLib.Analysis.lipschitzOnWith_closedBallLocalInverse`,
  `PaperLib.Analysis.exists_closedBall_localInverse`
* `PaperLib.Analysis.exists_segmentLift`, `PaperLib.Analysis.eqOn_segmentLift`,
  `PaperLib.Analysis.existsUnique_segmentLift_Icc`,
  `PaperLib.Analysis.surjective_of_norm_fderiv_symm_le`,
  `PaperLib.Analysis.injective_of_norm_fderiv_symm_le`, `PaperLib.Analysis.hadamardHomeomorph`,
  `PaperLib.Analysis.coe_hadamardHomeomorph`, `PaperLib.Analysis.hadamardHomeomorph_apply`,
  `PaperLib.Analysis.apply_hadamardHomeomorph_symm`,
  `PaperLib.Analysis.hadamardHomeomorph_symm_apply`,
  `PaperLib.Analysis.hasFDerivAt_hadamardHomeomorph_symm`,
  `PaperLib.Analysis.contDiff_hadamardHomeomorph_symm`,
  `PaperLib.Analysis.norm_hadamardHomeomorph_symm_sub_le`,
  `PaperLib.Analysis.lipschitzWith_hadamardHomeomorph_symm`,
  `PaperLib.Analysis.exists_global_diffeomorph_of_fderiv_equiv`
* `PaperLib.Analysis.planarShearMap`, `PaperLib.Analysis.planarShearDeriv`,
  `PaperLib.Analysis.planarShearMap_not_continuousLinearMap`
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

namespace PaperLib.Analysis

private lemma dite_mem_eq {α : Sort*} {P : Prop} [Decidable P] (h : P) (f : P → α) (b : α) :
    (if hp : P then f hp else b) = f h := by
  split_ifs
  rfl

private lemma classical_dite_eq {α : Sort*} {P : Prop} (h : P) (f : P → α) (b : α) :
    @dite α P (Classical.propDecidable P) f (fun _ ↦ b) = f h := by
  by_cases hp : P
  · simp [hp]
  · exact absurd h hp

/-! ### Compact-Domain Interior and Frontier Preservation -/

section CompactInteriorFrontier

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- If $f : E \to F$ is continuous and injective on a subset $K \subseteq E$ between
finite-dimensional real normed spaces of equal dimension, then $f$ maps the interior of $K$ into
the interior of $f(K)$. -/
theorem interior_image_subset_image_interior
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) {K : Set E} {f : E → F}
    (hf : ContinuousOn f K) (hinj : Set.InjOn f K) :
    f '' interior K ⊆ interior (f '' K) :=
  interior_maximal (image_mono interior_subset)
    (isOpen_interior.image_of_continuousOn_of_injOn
      (hf.mono interior_subset) (hinj.mono interior_subset) hEF)

/-- If $f : E \to F$ is continuous and injective on a compact subset $K \subseteq E$ between
finite-dimensional real normed spaces of equal dimension, then the topological frontier of $f(K)$
is contained in the image of the topological frontier of $K$. -/
theorem frontier_image_subset_image_frontier
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ContinuousOn f K) (hinj : Set.InjOn f K) :
    frontier (f '' K) ⊆ f '' frontier K := by
  intro y hy
  have hclosed_img : IsClosed (f '' K) := (hK.image_of_continuousOn hf).isClosed
  rw [frontier, hclosed_img.closure_eq, Set.mem_sdiff] at hy
  obtain ⟨⟨x, hxK, rfl⟩, hy_nint⟩ := hy
  refine ⟨x, ⟨subset_closure hxK, fun hx_int ↦ ?_⟩, rfl⟩
  exact hy_nint (interior_image_subset_image_interior hEF hf hinj ⟨x, hx_int, rfl⟩)

end CompactInteriorFrontier

/-! ### Quantitative Closed-Ball Local Inverse Theorem -/

section ClosedBallLocalInverse

private lemma injOn_of_coercive {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {z : E} {r m : ℝ} (hm : 0 < m) {f : E → F}
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖) :
    Set.InjOn f (closedBall z r) := by
  intro x hx y hy hxy
  have hle : m * ‖x - y‖ ≤ 0 := by
    have h := hlip x hx y hy
    rwa [hxy, sub_self, norm_zero] at h
  have hnorm : ‖x - y‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Quantitative closed-ball image inclusion**: if $f : E \to F$ between finite-dimensional real
normed spaces of equal dimension is continuous on $\overline{B}(z, r)$ ($r > 0$) and satisfies
$m \|x - y\| \le \|f(x) - f(y)\|$ ($m > 0$) on $\overline{B}(z, r)$, then
$\overline{B}(f(z), r m) \subseteq f(\overline{B}(z, r))$. -/
theorem closedBall_subset_image_closedBall
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖) :
    closedBall (f z) (r * m) ⊆ f '' closedBall z r := by
  by_cases hF0 : Module.finrank ℝ F = 0
  · have hsub : Subsingleton F := Module.finrank_zero_iff.mp hF0
    intro y _
    exact ⟨z, mem_closedBall_self hr.le, Subsingleton.elim (f z) y⟩
  have hK : IsCompact (closedBall z r) := isCompact_closedBall z r
  have hinj : Set.InjOn f (closedBall z r) := injOn_of_coercive hm hlip
  have hrm_pos : 0 < r * m := mul_pos hr hm
  have hdisj : Disjoint (ball (f z) (r * m)) (frontier (f '' closedBall z r)) := by
    rw [disjoint_left]
    intro y hy_ball hy_fr
    obtain ⟨x, hx_fr, rfl⟩ := frontier_image_subset_image_frontier hEF hK hf hinj hy_fr
    have hx_sph : x ∈ sphere z r := frontier_closedBall_subset_sphere hx_fr
    have hx_cb : x ∈ closedBall z r := sphere_subset_closedBall hx_sph
    have hz_cb : z ∈ closedBall z r := mem_closedBall_self hr.le
    have hdist : r * m ≤ ‖f x - f z‖ := by
      calc r * m = m * ‖x - z‖ := by rw [mul_comm, ← dist_eq_norm, mem_sphere.mp hx_sph]
        _ ≤ ‖f x - f z‖ := hlip x hx_cb z hz_cb
    have hy_lt : ‖f x - f z‖ < r * m := by simpa [dist_eq_norm] using mem_ball.mp hy_ball
    exact lt_irrefl _ (hdist.trans_lt hy_lt)
  have hball_sub : ball (f z) (r * m) ⊆ f '' closedBall z r := by
    have hpre : IsPreconnected (ball (f z) (r * m)) := (convex_ball (f z) (r * m)).isPreconnected
    have hsub_union :
        ball (f z) (r * m) ⊆ interior (f '' closedBall z r) ∪ (closure (f '' closedBall z r))ᶜ := by
      intro y hy
      by_cases hy_cl : y ∈ closure (f '' closedBall z r)
      · left
        by_contra hy_int
        exact disjoint_left.mp hdisj hy ⟨hy_cl, hy_int⟩
      · exact Or.inr hy_cl
    have hdisj_uv : Disjoint (interior (f '' closedBall z r)) (closure (f '' closedBall z r))ᶜ :=
      disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
    have hne : (ball (f z) (r * m) ∩ interior (f '' closedBall z r)).Nonempty := by
      refine ⟨f z, mem_ball_self hrm_pos, ?_⟩
      have hz_int : z ∈ interior (closedBall z r) :=
        interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hr)
      exact interior_image_subset_image_interior hEF hf hinj ⟨z, hz_int, rfl⟩
    exact (hpre.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
      hdisj_uv hsub_union hne).trans interior_subset
  rw [← closure_ball (f z) hrm_pos.ne']
  exact closure_minimal hball_sub (hK.image_of_continuousOn hf).isClosed

/-- Local inverse of a coercive continuous map $f : E \to F$ on $\overline{B}(f(z), r m)$,
returning a preimage in $\overline{B}(z, r)$ for points in $\overline{B}(f(z), r m)$ and
defaulting to $z$ outside. -/
noncomputable def closedBallLocalInverse
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖) :
    F → E :=
  fun y ↦
    @dite E (y ∈ closedBall (f z) (r * m)) (Classical.propDecidable _)
      (fun hy ↦ (closedBall_subset_image_closedBall hEF hr hm hf hlip hy).choose)
      (fun _ ↦ z)

/-- Definitional unfolding of `PaperLib.Analysis.closedBallLocalInverse`. -/
theorem closedBallLocalInverse_def
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖) :
    closedBallLocalInverse hEF hr hm hf hlip =
      fun y ↦
        @dite E (y ∈ closedBall (f z) (r * m)) (Classical.propDecidable _)
          (fun hy ↦ (closedBall_subset_image_closedBall hEF hr hm hf hlip hy).choose)
          (fun _ ↦ z) := by
  rfl

/-- Points in $\overline{B}(f(z), r m)$ are mapped into $\overline{B}(z, r)$ by
`PaperLib.Analysis.closedBallLocalInverse`. -/
theorem closedBallLocalInverse_mem
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖)
    {y : F} (hy : y ∈ closedBall (f z) (r * m)) :
    closedBallLocalInverse hEF hr hm hf hlip y ∈ closedBall z r := by
  rw [closedBallLocalInverse_def]
  dsimp only
  rw [classical_dite_eq hy]
  exact (closedBall_subset_image_closedBall hEF hr hm hf hlip hy).choose_spec.1

/-- `PaperLib.Analysis.closedBallLocalInverse` is a right inverse to $f$ on
$\overline{B}(f(z), r m)$. -/
theorem apply_closedBallLocalInverse
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖)
    {y : F} (hy : y ∈ closedBall (f z) (r * m)) :
    f (closedBallLocalInverse hEF hr hm hf hlip y) = y := by
  rw [closedBallLocalInverse_def]
  dsimp only
  rw [classical_dite_eq hy]
  exact (closedBall_subset_image_closedBall hEF hr hm hf hlip hy).choose_spec.2

/-- `PaperLib.Analysis.closedBallLocalInverse` is a left inverse to $f$ for points
$x \in \overline{B}(z, r)$ whose image lies in $\overline{B}(f(z), r m)$. -/
@[simp]
theorem closedBallLocalInverse_apply
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖)
    {x : E} (hx : x ∈ closedBall z r) (hfx : f x ∈ closedBall (f z) (r * m)) :
    closedBallLocalInverse hEF hr hm hf hlip (f x) = x :=
  injOn_of_coercive hm hlip (closedBallLocalInverse_mem hEF hr hm hf hlip hfx) hx
    (apply_closedBallLocalInverse hEF hr hm hf hlip hfx)

/-- `PaperLib.Analysis.closedBallLocalInverse` is $m^{-1}$-Lipschitz on
$\overline{B}(f(z), r m)$. -/
theorem norm_closedBallLocalInverse_sub_le
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖)
    {y₁ y₂ : F} (hy₁ : y₁ ∈ closedBall (f z) (r * m)) (hy₂ : y₂ ∈ closedBall (f z) (r * m)) :
    ‖closedBallLocalInverse hEF hr hm hf hlip y₁ -
        closedBallLocalInverse hEF hr hm hf hlip y₂‖ ≤ m⁻¹ * ‖y₁ - y₂‖ := by
  have hx₁ := closedBallLocalInverse_mem hEF hr hm hf hlip hy₁
  have hx₂ := closedBallLocalInverse_mem hEF hr hm hf hlip hy₂
  have hcoerc := hlip _ hx₁ _ hx₂
  rw [apply_closedBallLocalInverse hEF hr hm hf hlip hy₁,
    apply_closedBallLocalInverse hEF hr hm hf hlip hy₂] at hcoerc
  calc ‖closedBallLocalInverse hEF hr hm hf hlip y₁ -
          closedBallLocalInverse hEF hr hm hf hlip y₂‖
      = m⁻¹ * (m * ‖closedBallLocalInverse hEF hr hm hf hlip y₁ -
          closedBallLocalInverse hEF hr hm hf hlip y₂‖) :=
        (inv_mul_cancel_left₀ hm.ne' _).symm
    _ ≤ m⁻¹ * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_left hcoerc (inv_nonneg.mpr hm.le)

/-- `LipschitzOnWith` form of the inverse Lipschitz estimate for
`PaperLib.Analysis.closedBallLocalInverse` on $\overline{B}(f(z), r m)$. -/
theorem lipschitzOnWith_closedBallLocalInverse
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖) :
    LipschitzOnWith m⁻¹.toNNReal
      (closedBallLocalInverse hEF hr hm hf hlip) (closedBall (f z) (r * m)) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  simp only [Real.coe_toNNReal m⁻¹ (inv_nonneg.mpr hm.le)]
  intro y₁ hy₁ y₂ hy₂
  exact norm_closedBallLocalInverse_sub_le hEF hr hm hf hlip hy₁ hy₂

/-- Existential form of the quantitative closed-ball local inverse theorem bundling the local
inverse map $g : F \to E$ together with range containment, right- and left-inverse identities,
and the $m^{-1}$-Lipschitz estimate on $\overline{B}(f(z), r m)$. -/
theorem exists_closedBall_localInverse
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    {z : E} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    {f : E → F} (hf : ContinuousOn f (closedBall z r))
    (hlip : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r, m * ‖x - y‖ ≤ ‖f x - f y‖) :
    ∃ g : F → E,
      (∀ y ∈ closedBall (f z) (r * m), g y ∈ closedBall z r) ∧
      (∀ y ∈ closedBall (f z) (r * m), f (g y) = y) ∧
      (∀ x ∈ closedBall z r, f x ∈ closedBall (f z) (r * m) → g (f x) = x) ∧
      (∀ y₁ ∈ closedBall (f z) (r * m), ∀ y₂ ∈ closedBall (f z) (r * m),
        ‖g y₁ - g y₂‖ ≤ m⁻¹ * ‖y₁ - y₂‖) :=
  ⟨closedBallLocalInverse hEF hr hm hf hlip,
    fun _ hy ↦ closedBallLocalInverse_mem hEF hr hm hf hlip hy,
    fun _ hy ↦ apply_closedBallLocalInverse hEF hr hm hf hlip hy,
    fun _ hx hfx ↦ closedBallLocalInverse_apply hEF hr hm hf hlip hx hfx,
    fun _ hy₁ _ hy₂ ↦ norm_closedBallLocalInverse_sub_le hEF hr hm hf hlip hy₁ hy₂⟩

end ClosedBallLocalInverse

/-! ### Hadamard's Global Inverse Function Theorem -/

private def IsSegLift {E F : Type*} [TopologicalSpace E] [AddCommGroup F] [Module ℝ F]
    (f : E → F) (x₀ : E) (y₁ : F) (τ : ℝ) (γ : ℝ → E) : Prop :=
  ContinuousOn γ (Icc 0 τ) ∧ γ 0 = x₀ ∧ ∀ t ∈ Icc 0 τ, f (γ t) = (1 - t) • f x₀ + t • y₁

private lemma isSegLift_mono {E F : Type*} [TopologicalSpace E] [AddCommGroup F] [Module ℝ F]
    {f : E → F} {x₀ : E} {y₁ : F} {τ₁ τ₂ : ℝ} (h12 : τ₁ ≤ τ₂)
    {γ : ℝ → E} (hγ : IsSegLift f x₀ y₁ τ₂ γ) : IsSegLift f x₀ y₁ τ₁ γ :=
  ⟨hγ.1.mono (Icc_subset_Icc_right h12), hγ.2.1,
    fun t ht ↦ hγ.2.2 t (Icc_subset_Icc_right h12 ht)⟩

private lemma hasDerivWithinAt_seg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y₀ y₁ : F) (s : ℝ) (S : Set ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ (1 - t) • y₀ + t • y₁) (y₁ - y₀) S s := by
  have hfun : (fun t : ℝ ↦ (1 - t) • y₀ + t • y₁) = AffineMap.lineMap y₀ y₁ := by
    ext t
    simp [AffineMap.lineMap_apply_module, sub_smul]
  exact hfun ▸ AffineMap.hasDerivWithinAt_lineMap

private lemma strictFDerivAt_chart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    (x : E) :
    HasStrictFDerivAt f (df x : E →L[ℝ] F) x := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  exact (hf.contDiffAt (x := x)).hasStrictFDerivAt
    ((hf.differentiable hn0 x).hasFDerivAt.congr_fderiv (hdf x).symm) hn0

section HadamardGlobalInverse

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def localChartAt
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    (x : E) : OpenPartialHomeomorph E F :=
  (strictFDerivAt_chart hn hf hdf x).toOpenPartialHomeomorph f

private lemma localChartAt_coe
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    (x : E) : (localChartAt hn hf hdf x : E → F) = f :=
  rfl

private lemma mem_localChartAt_source
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    (x : E) : x ∈ (localChartAt hn hf hdf x).source :=
  (strictFDerivAt_chart hn hf hdf x).mem_toOpenPartialHomeomorph_source

private lemma image_mem_localChartAt_target
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    (x : E) : f x ∈ (localChartAt hn hf hdf x).target :=
  (strictFDerivAt_chart hn hf hdf x).image_mem_toOpenPartialHomeomorph_target

private lemma hasStrictFDerivAt_localChartAt_symm
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    (x : E) :
    HasStrictFDerivAt (localChartAt hn hf hdf x).symm ((df x).symm : F →L[ℝ] E) (f x) :=
  (strictFDerivAt_chart hn hf hdf x).to_localInverse

private lemma contDiffAt_localChartAt_symm
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    (x : E) :
    ContDiffAt ℝ n (localChartAt hn hf hdf x).symm (f x) := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hfderiv : HasFDerivAt f (df x : E →L[ℝ] F) x :=
    (hf.differentiable hn0 x).hasFDerivAt.congr_fderiv (hdf x).symm
  exact (hf.contDiffAt (x := x)).to_localInverse hfderiv hn0

/-- Uniqueness of continuous path lifts along a $C^n$ map ($1 \le n$) with everywhere-invertible
Fréchet derivative on any closed interval $[a, b]$. -/
theorem eqOn_segmentLift
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {γ₁ γ₂ : ℝ → E}
    (hγ₁ : ContinuousOn γ₁ (Icc a b)) (hγ₂ : ContinuousOn γ₂ (Icc a b))
    (h0 : γ₁ t₀ = γ₂ t₀) (heq : ∀ t ∈ Icc a b, f (γ₁ t) = f (γ₂ t)) :
    Set.EqOn γ₁ γ₂ (Icc a b) := by
  have hpre : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_Icc a b).isPreconnected
  let U : Set (Icc a b) := {t : Icc a b | γ₁ t.1 = γ₂ t.1}
  have hU_closed : IsClosed U := isClosed_eq hγ₁.domRestrict hγ₂.domRestrict
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    let φ := localChartAt hn hf hdf (γ₁ t.1)
    have ht1 : γ₁ t.1 ∈ φ.source := mem_localChartAt_source hn hf hdf (γ₁ t.1)
    have ht2 : γ₂ t.1 ∈ φ.source := (ht : γ₁ t.1 = γ₂ t.1) ▸ ht1
    have h1 : (fun s : Icc a b ↦ γ₁ s.1) ⁻¹' φ.source ∈ 𝓝 t :=
      hγ₁.domRestrict.continuousAt (φ.open_source.mem_nhds ht1)
    have h2 : (fun s : Icc a b ↦ γ₂ s.1) ⁻¹' φ.source ∈ 𝓝 t :=
      hγ₂.domRestrict.continuousAt (φ.open_source.mem_nhds ht2)
    filter_upwards [h1, h2] with s hs1 hs2
    change γ₁ s.1 ∈ φ.source at hs1
    change γ₂ s.1 ∈ φ.source at hs2
    change γ₁ s.1 = γ₂ s.1
    rw [← φ.left_inv hs1, ← φ.left_inv hs2, localChartAt_coe, heq s.1 s.2]
  have hU_univ : U = univ := IsClopen.eq_univ ⟨hU_closed, hU_open⟩ ⟨⟨t₀, ht₀⟩, h0⟩
  intro t ht
  have htU : (⟨t, ht⟩ : Icc a b) ∈ U := hU_univ ▸ mem_univ _
  exact htU

private lemma norm_segmentLift_sub_le
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C)
    {x₀ : E} {y₁ : F} {τ : ℝ} {γ : ℝ → E}
    (hγ_cont : ContinuousOn γ (Icc 0 τ))
    (hγ_eq : ∀ t ∈ Icc 0 τ, f (γ t) = (1 - t) • f x₀ + t • y₁)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 τ) (hs₂ : s₂ ∈ Icc 0 τ) :
    ‖γ s₁ - γ s₂‖ ≤ C * ‖y₁ - f x₀‖ * |s₁ - s₂| := by
  let ℓ : ℝ → F := fun t ↦ (1 - t) • f x₀ + t • y₁
  have hderiv : ∀ s ∈ Icc 0 τ,
      HasDerivWithinAt γ (((df (γ s)).symm : F →L[ℝ] E) (y₁ - f x₀)) (Icc 0 τ) s := by
    intro s hs
    let φ := localChartAt hn hf hdf (γ s)
    have hpre : γ ⁻¹' φ.source ∈ 𝓝[Icc 0 τ] s :=
      (hγ_cont s hs).preimage_mem_nhdsWithin
        (φ.open_source.mem_nhds (mem_localChartAt_source hn hf hdf (γ s)))
    have hcoinc : ∀ᶠ u in 𝓝[Icc 0 τ] s, γ u = φ.symm (ℓ u) := by
      filter_upwards [hpre, self_mem_nhdsWithin] with u hu_src hu_Icc
      dsimp only [ℓ]
      rw [← hγ_eq u hu_Icc]
      exact (φ.left_inv hu_src).symm
    have hs_eq : γ s = φ.symm (ℓ s) := by
      dsimp only [ℓ]
      rw [← hγ_eq s hs]
      exact (φ.left_inv (mem_localChartAt_source hn hf hdf (γ s))).symm
    have hφ_symm : HasFDerivAt φ.symm ((df (γ s)).symm : F →L[ℝ] E) (ℓ s) := by
      dsimp only [ℓ]
      rw [← hγ_eq s hs]
      exact (hasStrictFDerivAt_localChartAt_symm hn hf hdf (γ s)).hasFDerivAt
    exact (hφ_symm.comp_hasDerivWithinAt s
      (hasDerivWithinAt_seg (f x₀) y₁ s (Icc 0 τ))).congr_of_eventuallyEq hcoinc hs_eq
  have hbound : ∀ s ∈ Icc 0 τ, ‖((df (γ s)).symm : F →L[ℝ] E) (y₁ - f x₀)‖ ≤ C * ‖y₁ - f x₀‖ :=
    fun s _ ↦ ((df (γ s)).symm : F →L[ℝ] E).le_opNorm (y₁ - f x₀) |>.trans
      (mul_le_mul_of_nonneg_right (hinv (γ s)) (norm_nonneg _))
  simpa [Real.norm_eq_abs] using
    (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hs₂ hs₁

private lemma isSegLift_extend
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {x₀ : E} {y₁ : F} {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ → E} (hγ : IsSegLift f x₀ y₁ τ γ) :
    ∃ δ > 0, ∀ τ' : ℝ, τ ≤ τ' → τ' < τ + δ → ∃ γ' : ℝ → E, IsSegLift f x₀ y₁ τ' γ' := by
  classical
  let ℓ : ℝ → F := fun t ↦ (1 - t) • f x₀ + t • y₁
  let φ := localChartAt hn hf hdf (γ τ)
  have hℓ_cont : Continuous ℓ := by fun_prop
  have hτ_tgt : ℓ τ ∈ φ.target := by
    dsimp only [ℓ]
    rw [← hγ.2.2 τ ⟨hτ, le_rfl⟩]
    exact image_mem_localChartAt_target hn hf hdf (γ τ)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (φ.open_target.preimage hℓ_cont) τ hτ_tgt
  refine ⟨δ, hδ, fun τ' hττ' hτ'_lt ↦ ?_⟩
  let γ' : ℝ → E := fun u ↦ if u ≤ τ then γ u else φ.symm (ℓ u)
  have hIcc_tgt : ∀ u ∈ Icc τ τ', ℓ u ∈ φ.target := fun u hu ↦ by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hagree : γ τ = φ.symm (ℓ τ) := by
    dsimp only [ℓ]
    rw [← hγ.2.2 τ ⟨hτ, le_rfl⟩]
    exact (φ.left_inv (mem_localChartAt_source hn hf hdf (γ τ))).symm
  have hγ'_cont : ContinuousOn γ' (Icc 0 τ') := by
    rw [(Icc_union_Icc_eq_Icc hτ hττ').symm,
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨hγ.1.congr fun u hu ↦ by simp [γ', hu.2],
      (φ.continuousOn_symm.comp hℓ_cont.continuousOn hIcc_tgt).congr fun u hu ↦ ?_⟩
    by_cases hle : u ≤ τ
    · obtain rfl : u = τ := le_antisymm hle hu.1
      simp [γ', hagree]
    · simp [γ', hle]
  have hγ'0 : γ' 0 = x₀ := by
    dsimp only [γ']
    split_ifs
    exact hγ.2.1
  refine ⟨γ', hγ'_cont, hγ'0, fun u hu ↦ ?_⟩
  by_cases hle : u ≤ τ
  · simp only [γ', hle, ↓reduceIte]
    exact hγ.2.2 u ⟨hu.1, hle⟩
  · simp only [γ', hle, ↓reduceIte]
    exact (congrFun (localChartAt_coe hn hf hdf (γ τ)) (φ.symm (ℓ u))).symm.trans
      (φ.right_inv (hIcc_tgt u ⟨le_of_not_ge hle, hu.2⟩))

private lemma isSegLift_limit
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C)
    {x₀ : E} {y₁ : F} {τ : ℝ} (hτ : 0 < τ)
    (hIco : ∀ s ∈ Ico 0 τ, ∃ γ : ℝ → E, IsSegLift f x₀ y₁ s γ) :
    ∃ γ : ℝ → E, IsSegLift f x₀ y₁ τ γ := by
  classical
  let ℓ : ℝ → F := fun t ↦ (1 - t) • f x₀ + t • y₁
  let γ₀ : ℝ → E := fun s ↦ if hs : s ∈ Ico 0 τ then (hIco s hs).choose s else x₀
  have hγ₀_agree : ∀ {s : ℝ} (hs : s ∈ Ico 0 τ) {m : ℝ} (hm : m ∈ Ico 0 τ) (hsm : s ≤ m),
      γ₀ s = (hIco m hm).choose s := by
    intro s hs m hm hsm
    have hspec_s := (hIco s hs).choose_spec
    have hspec_m := (hIco m hm).choose_spec
    have heq := eqOn_segmentLift hn hf hdf ⟨le_rfl, hs.1⟩ hspec_s.1
      (hspec_m.1.mono (Icc_subset_Icc_right hsm)) (hspec_s.2.1.trans hspec_m.2.1.symm)
      fun t ht ↦ (hspec_s.2.2 t ht).trans (hspec_m.2.2 t (Icc_subset_Icc_right hsm ht)).symm
    change (if h : s ∈ Ico 0 τ then (hIco s h).choose s else x₀) = (hIco m hm).choose s
    simp only [hs, ↓reduceDIte]
    exact heq ⟨hs.1, le_rfl⟩
  let K : ℝ≥0 := ⟨C * ‖y₁ - f x₀‖, mul_nonneg hC.le (norm_nonneg _)⟩
  have hlip : LipschitzOnWith K γ₀ (Ico 0 τ) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro s₁ hs₁ s₂ hs₂
    rcases le_total s₁ s₂ with h12 | h21
    · rw [hγ₀_agree hs₁ hs₂ h12, hγ₀_agree hs₂ hs₂ le_rfl]
      exact norm_segmentLift_sub_le hn hf hdf hinv (hIco s₂ hs₂).choose_spec.1
        (hIco s₂ hs₂).choose_spec.2.2 ⟨hs₁.1, h12⟩ ⟨hs₂.1, le_rfl⟩
    · rw [hγ₀_agree hs₁ hs₁ le_rfl, hγ₀_agree hs₂ hs₁ h21]
      exact norm_segmentLift_sub_le hn hf hdf hinv (hIco s₁ hs₁).choose_spec.1
        (hIco s₁ hs₁).choose_spec.2.2 ⟨hs₁.1, le_rfl⟩ ⟨hs₂.1, h21⟩
  have hle_filt : 𝓝[<] τ ≤ 𝓟 (Ico 0 τ) := le_principal_iff.2 (Ico_mem_nhdsLT hτ)
  have hne_filt : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ⟩
  obtain ⟨z, hz⟩ : ∃ z : E, Tendsto γ₀ (𝓝[<] τ) (𝓝 z) :=
    CompleteSpace.complete ((cauchy_nhds.mono' hne_filt inf_le_left).map_of_le
      hlip.uniformContinuousOn hle_filt)
  let γ : ℝ → E := Function.update γ₀ τ z
  have hγ_cont : ContinuousOn γ (Icc 0 τ) := by
    intro s hs
    rcases hs.2.lt_or_eq with hlt | rfl
    · have hnhds : Ico 0 τ =ᶠ[𝓝 s] Icc 0 τ :=
        eventuallyEqSet_iff.2 (eventually_of_mem (Iio_mem_nhds hlt) fun u (hu : u < τ) ↦
          ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, hu⟩⟩)
      have hmem : Ico 0 τ ∈ 𝓝[Icc 0 τ] s :=
        mem_nhdsWithin.2 ⟨Iio τ, isOpen_Iio, hlt, fun u hu ↦ ⟨hu.2.1, hu.1⟩⟩
      exact ((continuousWithinAt_congr_set hnhds).1
        (hlip.continuousOn s ⟨hs.1, hlt⟩)).congr_of_eventuallyEq
          (eventually_of_mem hmem fun u hu ↦ Function.update_of_ne hu.2.ne z γ₀)
          (Function.update_of_ne hlt.ne z γ₀)
    · rw [ContinuousWithinAt, ← insert_right_Ico hτ.le, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds _ _, ?_⟩
      simp only [γ, Function.update_self]
      rw [nhdsWithin_Ico_eq_nhdsLT hτ]
      exact hz.congr' (eventually_of_mem (Ioo_mem_nhdsLT hτ) fun u hu ↦
        (Function.update_of_ne hu.2.ne z γ₀).symm)
  refine ⟨γ, hγ_cont, ?_, fun s hs ↦ ?_⟩
  · have h0_mem : (0 : ℝ) ∈ Ico 0 τ := ⟨le_rfl, hτ⟩
    change Function.update γ₀ τ z 0 = x₀
    rw [Function.update_of_ne hτ.ne'.symm z γ₀, hγ₀_agree h0_mem h0_mem le_rfl]
    exact (hIco 0 h0_mem).choose_spec.2.1
  · rcases hs.2.lt_or_eq with hlt | hst
    · have hs_mem : s ∈ Ico 0 τ := ⟨hs.1, hlt⟩
      change f (Function.update γ₀ τ z s) = (1 - s) • f x₀ + s • y₁
      rw [Function.update_of_ne hlt.ne z γ₀, hγ₀_agree hs_mem hs_mem le_rfl]
      exact (hIco s hs_mem).choose_spec.2.2 s ⟨hs.1, le_rfl⟩
    · rw [hst]
      change f (Function.update γ₀ τ z τ) = (1 - τ) • f x₀ + τ • y₁
      rw [Function.update_self]
      have hf_lim : Tendsto (f ∘ γ₀) (𝓝[<] τ) (𝓝 (f z)) := (hf.continuous.tendsto z).comp hz
      have hℓ_cont : Continuous ℓ := by fun_prop
      have hℓ_lim : Tendsto ℓ (𝓝[<] τ) (𝓝 (ℓ τ)) := (hℓ_cont.tendsto τ).mono_left inf_le_left
      have hev : f ∘ γ₀ =ᶠ[𝓝[<] τ] ℓ := by
        filter_upwards [Ico_mem_nhdsLT hτ] with u hu
        change f (γ₀ u) = ℓ u
        rw [hγ₀_agree hu hu le_rfl]
        exact (hIco u hu).choose_spec.2.2 u ⟨hu.1, le_rfl⟩
      exact tendsto_nhds_unique hf_lim (hℓ_lim.congr' hev.symm)

/-- **Straight-segment path lifting**: under the hypotheses of Hadamard's global inverse function
theorem, for any initial point $x_0 \in E$ and target $y_1 \in F$, there exists a continuous path
$\gamma : \mathbb{R} \to E$ on $[0, 1]$ with $\gamma(0) = x_0$,
$f(\gamma(t)) = (1 - t) f(x_0) + t y_1$ for all $t \in [0, 1]$, and
$\|\gamma(t) - \gamma(s)\| \le C \|y_1 - f(x_0)\| |t - s|$ for all $s, t \in [0, 1]$. -/
theorem exists_segmentLift
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C)
    (x₀ : E) (y₁ : F) :
    ∃ γ : ℝ → E,
      ContinuousOn γ (Icc (0 : ℝ) 1) ∧
      γ 0 = x₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f (γ t) = (1 - t) • f x₀ + t • y₁) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖γ t - γ s‖ ≤ C * ‖y₁ - f x₀‖ * |t - s|) := by
  have hpre : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_Icc 0 1).isPreconnected
  let S : Set (Icc (0 : ℝ) 1) := {τ : Icc (0 : ℝ) 1 | ∃ γ : ℝ → E, IsSegLift f x₀ y₁ τ.1 γ}
  have h0S : (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ S :=
    ⟨fun _ ↦ x₀, continuousOn_const, rfl, fun t ht ↦ by
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      simp⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro τ ⟨γ, hγ⟩
    obtain ⟨δ, hδ, hext⟩ := isSegLift_extend hn hf hdf τ.2.1 hγ
    refine Filter.mem_of_superset (Metric.ball_mem_nhds τ hδ) fun τ' hτ' ↦ ?_
    have hdist : |τ'.1 - τ.1| < δ := by
      simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.1 hτ'
    rcases le_total τ'.1 τ.1 with hle | hge
    · exact ⟨γ, isSegLift_mono hle hγ⟩
    · exact hext τ'.1 hge (by linarith [abs_lt.1 hdist])
  have hS_closed : IsClosed S := by
    rw [isClosed_iff_clusterPt]
    intro τ hτ_cl
    rcases τ.2.1.eq_or_lt with h0 | hpos
    · have hτ0 : τ = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext h0.symm
      exact hτ0 ▸ h0S
    · have hIco : ∀ s ∈ Ico 0 τ.1, ∃ γ : ℝ → E, IsSegLift f x₀ y₁ s γ := fun s hs ↦ by
        have hopen : IsOpen {u : Icc (0 : ℝ) 1 | s < u.1} :=
          isOpen_Ioi.preimage continuous_subtype_val
        obtain ⟨τ₂, hτ₂_gt, hτ₂S⟩ :=
          clusterPt_principal_iff.1 hτ_cl {u : Icc (0 : ℝ) 1 | s < u.1} (hopen.mem_nhds hs.2)
        obtain ⟨γ₂, hγ₂⟩ := hτ₂S
        exact ⟨γ₂, isSegLift_mono (le_of_lt hτ₂_gt) hγ₂⟩
      exact isSegLift_limit hn hf hdf hC hinv hpos hIco
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨_, h0S⟩
  have h1S : (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) ∈ S := hS_univ ▸ mem_univ _
  obtain ⟨γ, hγ_cont, hγ0, hγ_eq⟩ := h1S
  exact ⟨γ, hγ_cont, hγ0, hγ_eq, fun s hs t ht ↦
    norm_segmentLift_sub_le hn hf hdf hinv hγ_cont hγ_eq ht hs⟩

/-- Subtype `ExistsUnique` form of straight-segment path lifting on $[0, 1]$. -/
theorem existsUnique_segmentLift_Icc
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C)
    (x₀ : E) (y₁ : F) :
    ∃! γ : Icc (0 : ℝ) 1 → E,
      Continuous γ ∧
      γ ⟨0, le_rfl, zero_le_one⟩ = x₀ ∧
      (∀ t : Icc (0 : ℝ) 1, f (γ t) = (1 - (t : ℝ)) • f x₀ + (t : ℝ) • y₁) ∧
      (∀ s t : Icc (0 : ℝ) 1,
        ‖γ t - γ s‖ ≤ C * ‖y₁ - f x₀‖ * |(t : ℝ) - (s : ℝ)|) := by
  obtain ⟨γ, hγ_cont, hγ0, hγ_eq, hγ_lip⟩ := exists_segmentLift hn hf hdf hC hinv x₀ y₁
  refine ⟨fun t ↦ γ t.1, ⟨continuousOn_iff_continuous_domRestrict.1 hγ_cont, hγ0,
    fun t ↦ hγ_eq t.1 t.2, fun s t ↦ hγ_lip s.1 s.2 t.1 t.2⟩, ?_⟩
  rintro γ' ⟨hγ'_cont, hγ'0, hγ'_eq, -⟩
  classical
  let extγ' : ℝ → E := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then γ' ⟨t, ht⟩ else x₀
  have hext_cont : ContinuousOn extγ' (Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hγ'_cont using 1
    ext t
    exact dite_mem_eq t.2 (fun ht ↦ γ' ⟨t, ht⟩) x₀
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have heq := eqOn_segmentLift hn hf hdf h0_mem hext_cont hγ_cont
    (by
      change (if ht : (0 : ℝ) ∈ Icc (0 : ℝ) 1 then γ' ⟨0, ht⟩ else x₀) = γ 0
      rw [dite_mem_eq h0_mem (fun ht ↦ γ' ⟨0, ht⟩) x₀, hγ'0, hγ0])
    fun t ht ↦ by
      change f (if hp : t ∈ Icc (0 : ℝ) 1 then γ' ⟨t, hp⟩ else x₀) = f (γ t)
      rw [dite_mem_eq ht (fun hp ↦ γ' ⟨t, hp⟩) x₀]
      exact (hγ'_eq ⟨t, ht⟩).trans (hγ_eq t ht).symm
  ext t
  have ht_eq := heq t.2
  change (if hp : (t : ℝ) ∈ Icc (0 : ℝ) 1 then γ' ⟨t, hp⟩ else x₀) = γ t at ht_eq
  rwa [dite_mem_eq t.2 (fun hp ↦ γ' ⟨t, hp⟩) x₀] at ht_eq

/-- Surjectivity part of Hadamard's global inverse function theorem: under the uniform
inverse-derivative bound $\|(Df(x))^{-1}\| \le C$, $f : E \to F$ is surjective. -/
theorem surjective_of_norm_fderiv_symm_le
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    Function.Surjective f := fun y ↦ by
  obtain ⟨γ, -, -, hγ_eq, -⟩ := exists_segmentLift hn hf hdf hC hinv 0 y
  refine ⟨γ 1, ?_⟩
  simpa using hγ_eq 1 ⟨zero_le_one, le_rfl⟩

/-- Global injectivity part of Hadamard's global inverse function theorem via straight-line
homotopy lifting and compactness of $[0, 1]$. -/
theorem injective_of_norm_fderiv_symm_le
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    Function.Injective f := by
  intro x₀ x₁ hfx
  let I : Set ℝ := Icc (0 : ℝ) 1
  have hpre : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.1 (convex_Icc 0 1).isPreconnected
  let α : ℝ → E := fun s ↦ (1 - s) • x₀ + s • x₁
  have hα_cont : Continuous α := by fun_prop
  let H : ℝ → ℝ → F := fun s t ↦ (1 - t) • f (α s) + t • f x₀
  have hH_cont : Continuous (fun p : ℝ × ℝ ↦ H p.1 p.2) := by
    change Continuous (fun p : ℝ × ℝ ↦ (1 - p.2) • f (α p.1) + p.2 • f x₀)
    have hf_cont : Continuous f := hf.continuous
    fun_prop
  have hG_ex : ∀ s : ℝ, ∃ γ : ℝ → E,
      ContinuousOn γ I ∧ γ 0 = α s ∧ (∀ t ∈ I, f (γ t) = H s t) ∧
      (∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖γ t₂ - γ t₁‖ ≤ C * ‖f x₀ - f (α s)‖ * |t₂ - t₁|) :=
    fun s ↦ exists_segmentLift hn hf hdf hC hinv (α s) (f x₀)
  let G : ℝ → ℝ → E := fun s ↦ (hG_ex s).choose
  have hG_cont : ∀ s, ContinuousOn (G s) I := fun s ↦ (hG_ex s).choose_spec.1
  have hG_zero : ∀ s, G s 0 = α s := fun s ↦ (hG_ex s).choose_spec.2.1
  have hG_eq : ∀ s, ∀ t ∈ I, f (G s t) = H s t := fun s ↦ (hG_ex s).choose_spec.2.2.1
  have hG_lip : ∀ s, ∀ t₁ ∈ I, ∀ t₂ ∈ I,
      ‖G s t₂ - G s t₁‖ ≤ C * ‖f x₀ - f (α s)‖ * |t₂ - t₁| :=
    fun s ↦ (hG_ex s).choose_spec.2.2.2
  let T : Set I := {t : I | ContinuousOn (fun s ↦ G s t.1) I}
  have h0T : (⟨0, le_rfl, zero_le_one⟩ : I) ∈ T := by
    change ContinuousOn (fun s ↦ G s 0) I
    simpa [hG_zero] using hα_cont.continuousOn
  have hT_closed : IsClosed T := by
    rw [isClosed_iff_clusterPt]
    intro t ht_cl
    change ContinuousOn (fun s ↦ G s t.1) I
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ s ∈ I, ‖f x₀ - f (α s)‖ ≤ M := by
      have hcont_norm : ContinuousOn (fun s ↦ ‖f x₀ - f (α s)‖) I :=
        (continuous_const.sub (hf.continuous.comp hα_cont)).norm.continuousOn
      obtain ⟨smax, -, hsmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hcont_norm
      exact ⟨‖f x₀ - f (α smax)‖, fun s hs ↦ hsmax hs⟩
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    have hdenom_pos : 0 < 3 * (C * M + 1) := by positivity
    obtain ⟨t', ht'_ball, ht'T⟩ := clusterPt_principal_iff.1 ht_cl
      (Metric.ball t (ε / (3 * (C * M + 1))))
      (Metric.ball_mem_nhds t (div_pos hε hdenom_pos))
    have htt' : |t.1 - t'.1| < ε / (3 * (C * M + 1)) := by
      rw [abs_sub_comm]
      simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.1 ht'_ball
    have hunif : ∀ u ∈ I, ‖G u t.1 - G u t'.1‖ ≤ ε / 3 := fun u hu ↦ by
      calc ‖G u t.1 - G u t'.1‖
          ≤ C * ‖f x₀ - f (α u)‖ * |t.1 - t'.1| := hG_lip u t'.1 t'.2 t.1 t.2
        _ ≤ C * M * |t.1 - t'.1| := by gcongr; exact hM u hu
        _ ≤ (C * M + 1) * |t.1 - t'.1| := by gcongr; linarith
        _ ≤ (C * M + 1) * (ε / (3 * (C * M + 1))) := by gcongr
        _ = ε / 3 := by field_simp [show C * M + 1 ≠ 0 by positivity]
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousOn_iff.1 ht'T s hs (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun s' hs' hs'_dist ↦ ?_⟩
    have hmid : ‖G s' t'.1 - G s t'.1‖ < ε / 3 := by
      simpa [dist_eq_norm] using hδ_cont s' hs' hs'_dist
    have h1 := hunif s' hs'
    have h2 : ‖G s t'.1 - G s t.1‖ ≤ ε / 3 := by
      rw [norm_sub_rev]
      exact hunif s hs
    rw [dist_eq_norm]
    calc ‖G s' t.1 - G s t.1‖
        = ‖(G s' t.1 - G s' t'.1) + (G s' t'.1 - G s t'.1) + (G s t'.1 - G s t.1)‖ := by
          congr 1; abel
      _ ≤ ‖G s' t.1 - G s' t'.1‖ + ‖G s' t'.1 - G s t'.1‖ + ‖G s t'.1 - G s t.1‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    have hloc_data : ∀ s ∈ I, ∃ δ > 0, ∃ η > 0,
        (∀ s' ∈ I, |s' - s| < δ → G s' t₀.1 ∈ (localChartAt hn hf hdf (G s t₀.1)).source) ∧
        (∀ s' ∈ I, ∀ t' ∈ I, |s' - s| < δ → |t' - t₀.1| < η →
          H s' t' ∈ (localChartAt hn hf hdf (G s t₀.1)).target) := by
      intro s hs
      let φ := localChartAt hn hf hdf (G s t₀.1)
      have hs_src : G s t₀.1 ∈ φ.source := mem_localChartAt_source hn hf hdf (G s t₀.1)
      obtain ⟨εs, hεs, hεs_src⟩ := Metric.isOpen_iff.1 φ.open_source (G s t₀.1) hs_src
      obtain ⟨δ₁, hδ₁, hδ₁_src⟩ := Metric.continuousWithinAt_iff.1 (ht₀ s hs) εs hεs
      have hst_tgt : H s t₀.1 ∈ φ.target := by
        rw [← hG_eq s t₀.1 t₀.2]
        exact image_mem_localChartAt_target hn hf hdf (G s t₀.1)
      obtain ⟨r₀, hr₀, hr₀_tgt⟩ := Metric.isOpen_iff.1
        (φ.open_target.preimage hH_cont) (s, t₀.1) hst_tgt
      refine ⟨min δ₁ r₀, lt_min hδ₁ hr₀, r₀, hr₀, fun s' hs' hss' ↦ ?_,
        fun s' _ t' _ hss' htt' ↦ ?_⟩
      · exact hεs_src (hδ₁_src hs' (by simpa [Real.dist_eq] using hss'.trans_le (min_le_left _ _)))
      · have hmem_ball : (s', t') ∈ Metric.ball (s, t₀.1) r₀ := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
          exact ⟨hss'.trans_le (min_le_right _ _), htt'⟩
        exact hr₀_tgt hmem_ball
    classical
    let δOf : I → ℝ := fun s ↦ (hloc_data s.1 s.2).choose
    let ηOf : I → ℝ := fun s ↦ (hloc_data s.1 s.2).choose_spec.2.choose
    have hδ_pos : ∀ s : I, 0 < δOf s := fun s ↦ (hloc_data s.1 s.2).choose_spec.1
    have hη_pos : ∀ s : I, 0 < ηOf s := fun s ↦ (hloc_data s.1 s.2).choose_spec.2.choose_spec.1
    have hcov : (univ : Set I) ⊆ ⋃ s : I, Metric.ball s (δOf s) := fun s _ ↦
      mem_iUnion.2 ⟨s, mem_ball_self (hδ_pos s)⟩
    have hcomp_I : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
    obtain ⟨Fcov, hFcov⟩ := isCompact_univ.elim_finite_subcover
      (fun s : I ↦ Metric.ball s (δOf s)) (fun s ↦ Metric.isOpen_ball) hcov
    have hFne : Fcov.Nonempty := by
      by_contra hFempty
      rw [Finset.not_nonempty_iff_eq_empty.1 hFempty] at hFcov
      simpa using hFcov (mem_univ ⟨0, le_rfl, zero_le_one⟩)
    let η : ℝ := Fcov.inf' hFne ηOf
    have hη : 0 < η := (Finset.lt_inf'_iff hFne).2 fun s _ ↦ hη_pos s
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hη) fun t₁ ht₁ ↦ ?_
    have ht₁_dist : |t₁.1 - t₀.1| < η := by
      simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.1 ht₁
    intro s hs
    obtain ⟨s₀, hs₀F, hs₀_ball⟩ := mem_iUnion₂.1 (hFcov (mem_univ ⟨s, hs⟩))
    let φ := localChartAt hn hf hdf (G s₀.1 t₀.1)
    have hspec := (hloc_data s₀.1 s₀.2).choose_spec.2.choose_spec.2
    have hη_le : η ≤ ηOf s₀ := Finset.inf'_le ηOf hs₀F
    let V : Set ℝ := Metric.ball s₀.1 (δOf s₀)
    have hV_nhds : V ∩ I ∈ 𝓝[I] s := by
      rw [inter_comm]
      exact inter_mem_nhdsWithin I (Metric.isOpen_ball.mem_nhds (by
        simpa [Subtype.dist_eq] using Metric.mem_ball.1 hs₀_ball))
    have hcoinc_V : EqOn (fun s' ↦ G s' t₁.1) (fun s' ↦ φ.symm (H s' t₁.1)) (V ∩ I) := by
      rintro s' ⟨hs'V, hs'I⟩
      have hs'_dist : |s' - s₀.1| < δOf s₀ := by
        simpa [V, Real.dist_eq] using Metric.mem_ball.1 hs'V
      have huIcc : uIcc t₀.1 t₁.1 ⊆ I := uIcc_subset_Icc t₀.2 t₁.2
      have hu_tgt : ∀ u ∈ uIcc t₀.1 t₁.1, H s' u ∈ φ.target := fun u hu ↦ by
        have hut₀ : |u - t₀.1| < ηOf s₀ := by
          have habs : |u - t₀.1| ≤ |t₁.1 - t₀.1| := by
            rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 (h1.trans h2))]
              linarith
            · rw [abs_of_nonpos (sub_nonpos.2 h2), abs_of_nonpos (sub_nonpos.2 (h1.trans h2))]
              linarith
          exact habs.trans_lt (ht₁_dist.trans_le hη_le)
        exact hspec.2 s' hs'I u (huIcc hu) hs'_dist hut₀
      obtain ⟨a, b, hab_eq⟩ : ∃ a b : ℝ, uIcc t₀.1 t₁.1 = Icc a b := by
        rcases le_total t₀.1 t₁.1 with hle | hle
        · exact ⟨t₀.1, t₁.1, uIcc_of_le hle⟩
        · exact ⟨t₁.1, t₀.1, uIcc_of_ge hle⟩
      have ht₀_ab : t₀.1 ∈ Icc a b := hab_eq ▸ left_mem_uIcc
      have ht₁_ab : t₁.1 ∈ Icc a b := hab_eq ▸ right_mem_uIcc
      have hab_sub : Icc a b ⊆ I := hab_eq ▸ huIcc
      have hHs'_cont : Continuous (fun u ↦ H s' u) :=
        hH_cont.comp (continuous_const.prodMk continuous_id)
      have heq_ab : EqOn (G s') (fun u ↦ φ.symm (H s' u)) (Icc a b) := by
        refine eqOn_segmentLift hn hf hdf ht₀_ab ((hG_cont s').mono hab_sub)
          (φ.continuousOn_symm.comp hHs'_cont.continuousOn (fun u hu ↦ hu_tgt u (hab_eq.symm ▸ hu)))
          ?_ (fun u hu ↦ ?_)
        · rw [← hG_eq s' t₀.1 t₀.2]
          exact (φ.left_inv (hspec.1 s' hs'I hs'_dist)).symm
        · exact (hG_eq s' u (hab_sub hu)).trans
            ((φ.right_inv (hu_tgt u (hab_eq.symm ▸ hu))).symm.trans
              (congrFun (localChartAt_coe hn hf hdf (G s₀.1 t₀.1)) _))
      exact heq_ab ht₁_ab
    have hs_mem_V : s ∈ V ∩ I := ⟨by
      simpa [V, Subtype.dist_eq] using Metric.mem_ball.1 hs₀_ball, hs⟩
    have hHs_cont : ContinuousWithinAt (fun s' ↦ H s' t₁.1) (V ∩ I) s :=
      (hH_cont.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
    have hφ_cont : ContinuousAt φ.symm (H s t₁.1) := by
      refine φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds ?_)
      have hs_dist : |s - s₀.1| < δOf s₀ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.1 hs₀_ball
      exact hspec.2 s hs t₁.1 t₁.2 hs_dist (ht₁_dist.trans_le hη_le)
    exact ((ContinuousAt.comp_continuousWithinAt (g := φ.symm) (f := fun s' ↦ H s' t₁.1)
      hφ_cont hHs_cont).mono_of_mem_nhdsWithin hV_nhds).congr_of_eventuallyEq
      (eventually_of_mem hV_nhds hcoinc_V) (hcoinc_V hs_mem_V)
  have hT_univ : T = univ := IsClopen.eq_univ ⟨hT_closed, hT_open⟩ ⟨_, h0T⟩
  have h1_mem : (⟨1, zero_le_one, le_rfl⟩ : I) ∈ T := hT_univ ▸ mem_univ _
  have h1_cont : ContinuousOn (fun s ↦ G s 1) I := h1_mem
  have hG01 : G 0 1 = x₀ := by
    have heq0 := eqOn_segmentLift hn hf hdf ⟨le_rfl, zero_le_one⟩ (hG_cont 0)
      (continuousOn_const (c := x₀)) (by simp [hG_zero, α]) (fun t ht ↦ by
        rw [hG_eq 0 t ht]
        simp [H, α, sub_smul])
    exact heq0 ⟨zero_le_one, le_rfl⟩
  have hG11 : G 1 1 = x₁ := by
    have heq1 := eqOn_segmentLift hn hf hdf ⟨le_rfl, zero_le_one⟩ (hG_cont 1)
      (continuousOn_const (c := x₁)) (by simp [hG_zero, α]) (fun t ht ↦ by
        rw [hG_eq 1 t ht]
        simp [H, α, hfx, sub_smul])
    exact heq1 ⟨zero_le_one, le_rfl⟩
  have heq_s1 : EqOn (fun s ↦ G s 1) (fun _ ↦ x₀) I :=
    eqOn_segmentLift hn hf hdf ⟨le_rfl, zero_le_one⟩ h1_cont (continuousOn_const (c := x₀)) hG01
      fun s _ ↦ by
        rw [hG_eq s 1 ⟨zero_le_one, le_rfl⟩]
        simp [H]
  calc x₀ = G 1 1 := (heq_s1 ⟨zero_le_one, le_rfl⟩).symm
    _ = x₁ := hG11

/-- **Hadamard's global inverse function theorem (bundled homeomorphism)**: if $E$ and $F$ are
real Banach spaces and $f : E \to F$ is of class $C^n$ ($1 \le n$) with everywhere-invertible
Fréchet derivative $Df(x) = df(x)$ satisfying $\|(df(x))^{-1}\| \le C$, then $f$ is a global
homeomorphism `E ≃ₜ F`. -/
noncomputable def hadamardHomeomorph
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    E ≃ₜ F :=
  let hinj := injective_of_norm_fderiv_symm_le hn hf hdf hC hinv
  let hsurj := surjective_of_norm_fderiv_symm_le hn hf hdf hC hinv
  let e₀ := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hlip_inv : LipschitzWith C.toNNReal e₀.symm := by
    rw [lipschitzWith_iff_norm_sub_le]
    simp only [Real.coe_toNNReal C hC.le]
    intro y₁ y₂
    obtain ⟨γ, -, hγ0, hγ_eq, hγ_lip⟩ :=
      exists_segmentLift hn hf hdf hC hinv (e₀.symm y₂) y₁
    have hγ1 : γ 1 = e₀.symm y₁ := by
      apply hinj
      have h1 := hγ_eq 1 ⟨zero_le_one, le_rfl⟩
      have hy1 : f (e₀.symm y₁) = y₁ := e₀.apply_symm_apply y₁
      simpa [hy1] using h1
    have hf2 : f (e₀.symm y₂) = y₂ := e₀.apply_symm_apply y₂
    have hdist := hγ_lip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    rw [hγ0, hγ1, hf2] at hdist
    simpa using hdist
  { toEquiv := e₀
    continuous_toFun := hf.continuous
    continuous_invFun := hlip_inv.continuous }

/-- Coercion of `PaperLib.Analysis.hadamardHomeomorph` to a function recovers $f$. -/
theorem coe_hadamardHomeomorph
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    (hadamardHomeomorph hn hf hdf hC hinv : E → F) = f := by
  rfl

/-- Pointwise evaluation of `PaperLib.Analysis.hadamardHomeomorph` recovers $f(x)$. -/
@[simp, grind =]
theorem hadamardHomeomorph_apply
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) (x : E) :
    hadamardHomeomorph hn hf hdf hC hinv x = f x := by
  rfl

/-- Right-inverse identity for `PaperLib.Analysis.hadamardHomeomorph`. -/
theorem apply_hadamardHomeomorph_symm
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) (y : F) :
    f ((hadamardHomeomorph hn hf hdf hC hinv).symm y) = y :=
  (hadamardHomeomorph hn hf hdf hC hinv).apply_symm_apply y

/-- Left-inverse identity for `PaperLib.Analysis.hadamardHomeomorph`. -/
@[simp]
theorem hadamardHomeomorph_symm_apply
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) (x : E) :
    (hadamardHomeomorph hn hf hdf hC hinv).symm (f x) = x :=
  (hadamardHomeomorph hn hf hdf hC hinv).symm_apply_apply x

private lemma hadamardHomeomorph_symm_eventuallyEq_localChart
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) (y : F) :
    (hadamardHomeomorph hn hf hdf hC hinv).symm =ᶠ[𝓝 y]
      (localChartAt hn hf hdf ((hadamardHomeomorph hn hf hdf hC hinv).symm y)).symm := by
  let e := hadamardHomeomorph hn hf hdf hC hinv
  let φ := localChartAt hn hf hdf (e.symm y)
  have hmem : e.symm ⁻¹' φ.source ∈ 𝓝 y :=
    e.continuous_invFun.continuousAt (φ.open_source.mem_nhds (mem_localChartAt_source hn hf hdf _))
  filter_upwards [hmem] with y' hy'
  have h1 := φ.left_inv hy'
  rw [localChartAt_coe, apply_hadamardHomeomorph_symm (f := f)] at h1
  exact h1.symm

/-- Fréchet derivative of the inverse of `PaperLib.Analysis.hadamardHomeomorph`: at every
$y \in F$, $D(e^{-1})(y) = (df(e^{-1}(y)))^{-1}$. -/
theorem hasFDerivAt_hadamardHomeomorph_symm
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) (y : F) :
    HasFDerivAt (hadamardHomeomorph hn hf hdf hC hinv).symm
      ((df ((hadamardHomeomorph hn hf hdf hC hinv).symm y)).symm : F →L[ℝ] E) y := by
  let e := hadamardHomeomorph hn hf hdf hC hinv
  have hchart := (hasStrictFDerivAt_localChartAt_symm hn hf hdf (e.symm y)).hasFDerivAt
  rw [apply_hadamardHomeomorph_symm (f := f)] at hchart
  exact hchart.congr_of_eventuallyEq
    (hadamardHomeomorph_symm_eventuallyEq_localChart hn hf hdf hC hinv y)

/-- Higher regularity of the inverse of `PaperLib.Analysis.hadamardHomeomorph`: if $f$ is of
class $C^n$ ($1 \le n$), then $e^{-1}$ is of class $C^n$. -/
theorem contDiff_hadamardHomeomorph_symm
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    ContDiff ℝ n (hadamardHomeomorph hn hf hdf hC hinv).symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let e := hadamardHomeomorph hn hf hdf hC hinv
  have hchart := contDiffAt_localChartAt_symm hn hf hdf (e.symm y)
  rw [apply_hadamardHomeomorph_symm (f := f)] at hchart
  exact hchart.congr_of_eventuallyEq
    (hadamardHomeomorph_symm_eventuallyEq_localChart hn hf hdf hC hinv y)

/-- Global $C$-Lipschitz inequality for the inverse of `PaperLib.Analysis.hadamardHomeomorph`. -/
theorem norm_hadamardHomeomorph_symm_sub_le
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) (y₁ y₂ : F) :
    ‖(hadamardHomeomorph hn hf hdf hC hinv).symm y₁ -
        (hadamardHomeomorph hn hf hdf hC hinv).symm y₂‖ ≤ C * ‖y₁ - y₂‖ := by
  let e := hadamardHomeomorph hn hf hdf hC hinv
  obtain ⟨γ, -, hγ0, hγ_eq, hγ_lip⟩ := exists_segmentLift hn hf hdf hC hinv (e.symm y₂) y₁
  have hγ1 : γ 1 = e.symm y₁ := by
    apply e.injective
    rw [hadamardHomeomorph_apply, hadamardHomeomorph_apply, apply_hadamardHomeomorph_symm (f := f)]
    simpa using hγ_eq 1 ⟨zero_le_one, le_rfl⟩
  have hy2 : f (e.symm y₂) = y₂ := apply_hadamardHomeomorph_symm hn hf hdf hC hinv y₂
  have hdist := hγ_lip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
  rw [hγ0, hγ1, hy2] at hdist
  simpa using hdist

/-- `LipschitzWith` formulation of the global $C$-Lipschitz property for the inverse of
`PaperLib.Analysis.hadamardHomeomorph`. -/
theorem lipschitzWith_hadamardHomeomorph_symm
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    LipschitzWith C.toNNReal (hadamardHomeomorph hn hf hdf hC hinv).symm := by
  rw [lipschitzWith_iff_norm_sub_le]
  simp only [Real.coe_toNNReal C hC.le]
  exact norm_hadamardHomeomorph_symm_sub_le hn hf hdf hC hinv

/-- Existential form of Hadamard's global inverse function theorem on real Banach spaces,
bundling the global homeomorphism $e : E \simeq_t F$ together with $\Uparrow e = f$,
$C^n$-regularity of $e^{-1}$, the pointwise derivative formula
$D(e^{-1})(y) = (df(e^{-1}(y)))^{-1}$, and the global $C$-Lipschitz bound on $e^{-1}$. -/
theorem exists_global_diffeomorph_of_fderiv_equiv
    {f : E → F} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    {df : E → (E ≃L[ℝ] F)} (hdf : ∀ x, (df x : E →L[ℝ] F) = fderiv ℝ f x)
    {C : ℝ} (hC : 0 < C) (hinv : ∀ x, ‖((df x).symm : F →L[ℝ] E)‖ ≤ C) :
    ∃ e : E ≃ₜ F,
      (⇑e = f) ∧
      ContDiff ℝ n e.symm ∧
      (∀ y, HasFDerivAt e.symm ((df (e.symm y)).symm : F →L[ℝ] E) y) ∧
      (∀ y₁ y₂, ‖e.symm y₁ - e.symm y₂‖ ≤ C * ‖y₁ - y₂‖) :=
  ⟨hadamardHomeomorph hn hf hdf hC hinv,
    rfl,
    contDiff_hadamardHomeomorph_symm hn hf hdf hC hinv,
    hasFDerivAt_hadamardHomeomorph_symm hn hf hdf hC hinv,
    norm_hadamardHomeomorph_symm_sub_le hn hf hdf hC hinv⟩

end HadamardGlobalInverse

/-! ### Non-Degenerate Positive and Sharpness Witnesses -/

section Witnesses

/-- Smooth nonlinear shear map $f(x, y) = (x + \frac{1}{2}\sin y, y)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarShearMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  p + ((1 / 2 : ℝ) * Real.sin (p 1)) • !₂[(1 : ℝ), 0]

/-- Pointwise Fréchet derivative of `PaperLib.Analysis.planarShearMap` as a continuous linear
equivalence on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarShearDeriv (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let fwd : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      (((1 / 2 : ℝ) * Real.cos (p 1)) • proj₁).smulRight e₀
  let inv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
      (((1 / 2 : ℝ) * Real.cos (p 1)) • proj₁).smulRight e₀
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun v ↦ by
      have he0 : e₀ 1 = 0 := rfl
      simp [fwd, inv, proj₁, he0])
    (fun w ↦ by
      have he0 : e₀ 1 = 0 := rfl
      simp [fwd, inv, proj₁, he0])

private lemma norm_e2Unit0 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  simp [EuclideanSpace.norm_eq]

private lemma planarShearDeriv_apply (p v : EuclideanSpace ℝ (Fin 2)) :
    planarShearDeriv p v =
      v + (((1 / 2 : ℝ) * Real.cos (p 1)) * v 1) • !₂[(1 : ℝ), 0] := by
  simp [planarShearDeriv]

private lemma planarShearDeriv_symm_apply (p w : EuclideanSpace ℝ (Fin 2)) :
    (planarShearDeriv p).symm w =
      w - (((1 / 2 : ℝ) * Real.cos (p 1)) * w 1) • !₂[(1 : ℝ), 0] := by
  simp [planarShearDeriv]

private lemma contDiff_planarShearMap : ContDiff ℝ ⊤ planarShearMap := by
  unfold planarShearMap
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p) := contDiff_id
  have hproj : ContDiff ℝ ⊤ proj₁ := proj₁.contDiff
  have hsin : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * Real.sin (proj₁ p)) :=
    contDiff_const.mul (Real.contDiff_sin.comp hproj)
  exact h1.add (hsin.smul contDiff_const)

private lemma fderiv_planarShearMap (p : EuclideanSpace ℝ (Fin 2)) :
    (planarShearDeriv p : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      fderiv ℝ planarShearMap p := by
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) p := hasFDerivAt_id p
  have hproj : HasFDerivAt proj₁ proj₁ p := proj₁.hasFDerivAt
  have hsin := (Real.hasDerivAt_sin (proj₁ p)).hasFDerivAt.comp p hproj
  have hmul := hsin.const_mul (1 / 2 : ℝ)
  have hsmul := hmul.smul_const e₀
  have hadd : HasFDerivAt planarShearMap _ p := h1.add hsmul
  rw [hadd.fderiv]
  ext v i
  fin_cases i <;> simp [planarShearDeriv_apply, proj₁, e₀, mul_assoc, mul_comm]

private lemma norm_planarShearDeriv_symm_le (p : EuclideanSpace ℝ (Fin 2)) :
    ‖((planarShearDeriv p).symm :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  rw [ContinuousLinearEquiv.coe_coe, planarShearDeriv_symm_apply]
  have hw1 : |w 1| ≤ ‖w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (1 : Fin 2)
  have hcos : |(1 / 2 : ℝ) * Real.cos (p 1)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  calc ‖w - (((1 / 2 : ℝ) * Real.cos (p 1)) * w 1) • !₂[(1 : ℝ), 0]‖
      ≤ ‖w‖ + ‖(((1 / 2 : ℝ) * Real.cos (p 1)) * w 1) • !₂[(1 : ℝ), 0]‖ := norm_sub_le _ _
    _ = ‖w‖ + |(1 / 2 : ℝ) * Real.cos (p 1)| * |w 1| *
          ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
    _ = ‖w‖ + |(1 / 2 : ℝ) * Real.cos (p 1)| * |w 1| := by rw [norm_e2Unit0, mul_one]
    _ ≤ ‖w‖ + (1 / 2 : ℝ) * ‖w‖ := by gcongr
    _ ≤ 2 * ‖w‖ := by linarith [norm_nonneg w]

/-- The map `PaperLib.Analysis.planarShearMap` is genuinely nonlinear on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem planarShearMap_not_continuousLinearMap :
    ¬ ∃ T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = planarShearMap := by
  rintro ⟨T, hT⟩
  let p : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.pi / 2]
  have hp0 : p 0 = 0 := rfl
  have hp1 : p 1 = Real.pi / 2 := rfl
  have h2p0 : ((2 : ℝ) • p) 0 = 0 := by simp [hp0]
  have h2p1 : ((2 : ℝ) • p) 1 = Real.pi := by simp [hp1]; ring
  have hlin : planarShearMap ((2 : ℝ) • p) = (2 : ℝ) • planarShearMap p := by
    rw [← hT, map_smul]
  have hcoord0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hlin
  simp [planarShearMap, h2p0, h2p1, hp1] at hcoord0

/-- Non-degenerate global diffeomorphism witness on `EuclideanSpace ℝ (Fin 2)`:
`PaperLib.Analysis.planarShearMap` is $C^\infty$ and nonlinear with $\|(Df(p))^{-1}\| \le 2$
everywhere, hence yields a global $C^\infty$ diffeomorphism with $2$-Lipschitz inverse. -/
private theorem planarShearMap_global_diffeomorph_witness :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      (⇑e = planarShearMap) ∧
      ContDiff ℝ ⊤ e.symm ∧
      (∀ y, HasFDerivAt e.symm ((planarShearDeriv (e.symm y)).symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) y) ∧
      (∀ y₁ y₂, ‖e.symm y₁ - e.symm y₂‖ ≤ 2 * ‖y₁ - y₂‖) :=
  exists_global_diffeomorph_of_fderiv_equiv (by simp) contDiff_planarShearMap
    fderiv_planarShearMap (by norm_num) norm_planarShearDeriv_symm_le

/-- Non-degenerate closed-ball local inverse witness on `EuclideanSpace ℝ (Fin 2)`:
`PaperLib.Analysis.planarShearMap` is $\frac{1}{2}$-coercive on $\overline{B}(0, 2)$, so its image
covers $\overline{B}(0, 1)$ and admits a $2$-Lipschitz local inverse on $\overline{B}(0, 1)$. -/
private theorem planarShearMap_closedBall_witness :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      planarShearMap '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ∧
    ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        g y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, planarShearMap (g y) = y) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
        planarShearMap x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        g (planarShearMap x) = x) ∧
      (∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖g y₁ - g y₂‖ ≤ 2 * ‖y₁ - y₂‖) := by
  have hcoerc : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
      ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
      (1 / 2 : ℝ) * ‖p - q‖ ≤ ‖planarShearMap p - planarShearMap q‖ := by
    intro p _ q _
    have hdiff : p - q = (planarShearMap p - planarShearMap q) -
        ((1 / 2 : ℝ) * (Real.sin (p 1) - Real.sin (q 1))) • !₂[(1 : ℝ), 0] := by
      ext i
      simp [planarShearMap]
      ring
    have hsin : |Real.sin (p 1) - Real.sin (q 1)| ≤ ‖p - q‖ := by
      have hpq1 : |(p - q) 1| ≤ ‖p - q‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) (1 : Fin 2)
      have hlip_sin : |Real.sin (p 1) - Real.sin (q 1)| ≤ |p 1 - q 1| := by
        have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t _ ↦ (Real.hasDerivAt_sin t).hasDerivWithinAt)
          (fun t _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one t)
          (mem_univ (q 1)) (mem_univ (p 1))
        simpa [Real.norm_eq_abs] using h
      exact hlip_sin.trans (by simpa using hpq1)
    have hle : ‖p - q‖ ≤ ‖planarShearMap p - planarShearMap q‖ + (1 / 2 : ℝ) * ‖p - q‖ := by
      calc ‖p - q‖
          = ‖(planarShearMap p - planarShearMap q) -
              ((1 / 2 : ℝ) * (Real.sin (p 1) - Real.sin (q 1))) • !₂[(1 : ℝ), 0]‖ := by
            rw [hdiff]
        _ ≤ ‖planarShearMap p - planarShearMap q‖ +
              ‖((1 / 2 : ℝ) * (Real.sin (p 1) - Real.sin (q 1))) • !₂[(1 : ℝ), 0]‖ :=
            norm_sub_le _ _
        _ = ‖planarShearMap p - planarShearMap q‖ +
              (1 / 2 : ℝ) * |Real.sin (p 1) - Real.sin (q 1)| *
                ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num), mul_assoc]
        _ = ‖planarShearMap p - planarShearMap q‖ +
              (1 / 2 : ℝ) * |Real.sin (p 1) - Real.sin (q 1)| := by rw [norm_e2Unit0, mul_one]
        _ ≤ ‖planarShearMap p - planarShearMap q‖ + (1 / 2 : ℝ) * ‖p - q‖ := by gcongr
    linarith
  have hf0 : planarShearMap (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i
    fin_cases i <;> simp [planarShearMap]
  have hrm : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have hsub := closedBall_subset_image_closedBall (E := EuclideanSpace ℝ (Fin 2))
    (F := EuclideanSpace ℝ (Fin 2)) rfl (by norm_num) (by norm_num)
    contDiff_planarShearMap.continuous.continuousOn hcoerc
  rw [hf0, hrm] at hsub
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_closedBall_localInverse
    (E := EuclideanSpace ℝ (Fin 2)) (F := EuclideanSpace ℝ (Fin 2))
    rfl (by norm_num) (by norm_num) contDiff_planarShearMap.continuous.continuousOn hcoerc
  rw [hf0, hrm] at hg1 hg2 hg3 hg4
  have hg4' : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖g y₁ - g y₂‖ ≤ 2 * ‖y₁ - y₂‖ := by
    simpa only [one_div, inv_inv] using hg4
  exact ⟨hsub, g, hg1, hg2, hg3, hg4'⟩

/-- Sharpness witness for Hadamard's global inverse function theorem: $\exp : \mathbb{R} \to
\mathbb{R}$ is $C^\infty$ with invertible derivative everywhere, yet has no uniform upper bound on
$\|(D\exp(x))^{-1}\|$ and fails surjectivity onto $-1$. -/
private theorem exp_sharpness_witness :
    ContDiff ℝ ⊤ Real.exp ∧
    (∃ df : ℝ → (ℝ ≃L[ℝ] ℝ),
      (∀ x, (df x : ℝ →L[ℝ] ℝ) = fderiv ℝ Real.exp x) ∧
      (∀ C : ℝ, ∃ x : ℝ, C < ‖((df x).symm : ℝ →L[ℝ] ℝ)‖)) ∧
    (-1 : ℝ) ∉ range Real.exp := by
  refine ⟨Real.contDiff_exp, ?_, ?_⟩
  · let df : ℝ → (ℝ ≃L[ℝ] ℝ) := fun x ↦
      ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp x) (Real.exp_pos x).ne')
    refine ⟨df, fun x ↦ ?_, fun C ↦ ?_⟩
    · rw [(Real.hasDerivAt_exp x).hasFDerivAt.fderiv]
      ext
      simp [df]
    · let y : ℝ := max C 0 + 1
      have hy_pos : 0 < y := by positivity
      refine ⟨-Real.log y, ?_⟩
      have hval : ((df (-Real.log y)).symm : ℝ →L[ℝ] ℝ) 1 = y := by
        rw [ContinuousLinearEquiv.coe_coe, (df (-Real.log y)).symm_apply_eq]
        simp [df, Real.exp_neg, Real.exp_log hy_pos, inv_mul_cancel₀ hy_pos.ne']
      have hnorm : y ≤ ‖((df (-Real.log y)).symm : ℝ →L[ℝ] ℝ)‖ := by
        calc y = ‖(((df (-Real.log y)).symm : ℝ →L[ℝ] ℝ) 1)‖ := by
              rw [hval, Real.norm_of_nonneg hy_pos.le]
          _ ≤ ‖((df (-Real.log y)).symm : ℝ →L[ℝ] ℝ)‖ * ‖(1 : ℝ)‖ :=
              ((df (-Real.log y)).symm : ℝ →L[ℝ] ℝ).le_opNorm 1
          _ = ‖((df (-Real.log y)).symm : ℝ →L[ℝ] ℝ)‖ := by simp
      have hCy : C < y := by linarith [le_max_left C 0]
      exact hCy.trans_le hnorm
  · rintro ⟨x, hx⟩
    linarith [Real.exp_pos x]

end Witnesses

end PaperLib.Analysis
