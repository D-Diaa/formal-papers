module

public import PaperLib.Analysis.Contour.HigherOrderPole
public import PaperLib.Analysis.Complex.SpectralCurve.DegreeTwo
public import Mathlib.Data.Finset.Sort

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Eynard–Orantin Topological Recursion on Local Spectral Curves and the Airy Curve

Textbook foundation for Eynard–Orantin topological recursion on arbitrary local spectral curves
with simple ramification points, proved under standard Lean axioms (`0` megatheorems):
- `LocalSpectralCurve`, `LocalSpectralCurve.kernelDenom`, `LocalSpectralCurve.recursionKernel`,
  `LocalSpectralCurve.shiftFiber`, `LocalSpectralCurve.scaleFiber`,
  `LocalSpectralCurve.bergmanInt_eventuallyEq_of_eq`.
- `eynardOrantinRecOp`, `eynardOrantinCorrelator`, `eynardOrantinFreeEnergy`,
  `eynardOrantinCorrelator_congr_of_data`, all-genera symplectic $P(x)\,dx$ gauge invariance, and
  Euler scaling homogeneity.
- `eynardOrantinCorrelator_zero_three`, `eynardOrantinCorrelator_zero_three_perm`,
  `dilaton_residue_zero_three`, `eynard_orantin_symmetry_dilaton`.
- `airySpectralCurve`, `eynardOrantinCorrelator_airy_zero_three`,
  `eynardOrantinCorrelator_airy_one_one`, `eynardOrantinCorrelator_airy_zero_four`, and
  `airy_dilaton_zero_four`.
-/

public section

noncomputable section

open Filter Topology Finset

namespace PaperLib.AlgebraicGeometry.ModuliCurveK3

/-! ### 1. Local Spectral Curves and Ramification Denominator Jets -/

section SpectralCurve

private lemma analyticAt_deriv_of_analyticAt {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (deriv f) a := by
  simpa using hf.iterated_deriv 1

private lemma eventually_differentiableAt_of_analyticAt {f : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ f z := by
  obtain ⟨U, hU_nhds, hU_an⟩ := hf.exists_mem_nhds_analyticOnNhd
  filter_upwards [hU_nhds] with z hz using (hU_an z hz).differentiableAt

private lemma iteratedDeriv_two_mul_apply {f g : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    iteratedDeriv 2 (fun z ↦ f z * g z) a =
      f a * iteratedDeriv 2 g a + 2 * deriv f a * deriv g a + iteratedDeriv 2 f a * g a := by
  rw [iteratedDeriv_fun_mul (hf.contDiffAt (n := 2)) (hg.contDiffAt (n := 2)),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.sub_zero,
    Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat, iteratedDeriv_zero, iteratedDeriv_one]
  ring

private lemma analyticAt_eventuallyEq_of_deriv_eventuallyEq {f₁ f₂ : ℂ → ℂ} {a : ℂ}
    (h₁ : AnalyticAt ℂ f₁ a) (h₂ : AnalyticAt ℂ f₂ a)
    (h0 : f₁ a = f₂ a) (hd : deriv f₁ =ᶠ[𝓝 a] deriv f₂) : f₁ =ᶠ[𝓝 a] f₂ := by
  have hiter : ∀ n : ℕ, iteratedDeriv n f₁ a = iteratedDeriv n f₂ a := by
    intro n
    cases n with
    | zero => simpa using h0
    | succ m =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      exact Filter.EventuallyEq.iteratedDeriv_eq m hd
  obtain ⟨r₁, hr₁⟩ := h₁.hasFPowerSeriesAt
  obtain ⟨r₂, hr₂⟩ := h₂.hasFPowerSeriesAt
  have hr : 0 < min r₁ r₂ := lt_min hr₁.r_pos hr₂.r_pos
  refine Filter.eventually_of_mem (Metric.eball_mem_nhds a hr) fun z hz ↦ ?_
  have hz' : z - a ∈ Metric.eball (0 : ℂ) (min r₁ r₂) := by
    simpa [Metric.mem_eball, edist_dist, dist_eq_norm] using hz
  have hs₁ := hr₁.hasSum (Metric.eball_subset_eball (min_le_left _ _) hz')
  have hs₂ := hr₂.hasSum (Metric.eball_subset_eball (min_le_right _ _) hz')
  have heq : (fun n ↦ (FormalMultilinearSeries.ofScalars ℂ
        fun k ↦ iteratedDeriv k f₁ a / k.factorial) n fun _ ↦ z - a) =
      (fun n ↦ (FormalMultilinearSeries.ofScalars ℂ
        fun k ↦ iteratedDeriv k f₂ a / k.factorial) n fun _ ↦ z - a) := by
    ext n; simp [hiter n]
  rw [add_sub_cancel] at hs₁ hs₂
  exact hs₁.unique (heq ▸ hs₂)

/-- **Local spectral curve** $\mathcal{S} = (\mathcal{R}, x, y, (\sigma_a)_{a \in \mathcal{R}},
B, \int B, \Phi)$ in a complex local chart with simple ramification points `ramPoints`, regular
fiber differentials $y'(a) \neq 0$, local Galois deck involutions `deckInv a` fixing $a$ with
derivative $-1$, symmetric Bergman bidifferential `bergman`, local antiderivative `bergmanInt`,
and primitive `primitivePhi` of $y\,dx$. -/
structure LocalSpectralCurve where
  /-- Finite set $\mathcal{R} \subset \mathbb{C}$ of simple ramification points of $x$. -/
  ramPoints : Finset ℂ
  /-- Base projection $x : \mathbb{C} \to \mathbb{C}$ in the local spectral chart. -/
  x : ℂ → ℂ
  /-- Fiber coordinate $y : \mathbb{C} \to \mathbb{C}$ defining the $1$-form $y\,dx$. -/
  y : ℂ → ℂ
  /-- Local Galois deck involution $\sigma_a$ near each ramification point $a \in \mathcal{R}$. -/
  deckInv : ℂ → ℂ → ℂ
  /-- Symmetric Bergman bidifferential kernel $B(z_1, z_2)$ in coordinate $dz_1\,dz_2$. -/
  bergman : ℂ → ℂ → ℂ
  /-- Local antiderivative $\int_a^z B(z_0, \cdot)$ vanishing at $z = a$. -/
  bergmanInt : ℂ → ℂ → ℂ → ℂ
  /-- Local primitive $\Phi(z)$ satisfying $\Phi'(z) = y(z)\,x'(z)$ near $\mathcal{R}$. -/
  primitivePhi : ℂ → ℂ
  analyticAt_x : ∀ a ∈ ramPoints, AnalyticAt ℂ x a
  analyticAt_y : ∀ a ∈ ramPoints, AnalyticAt ℂ y a
  deriv_x_eq_zero : ∀ a ∈ ramPoints, deriv x a = 0
  iteratedDeriv_two_x_ne_zero : ∀ a ∈ ramPoints, iteratedDeriv 2 x a ≠ 0
  deriv_y_ne_zero : ∀ a ∈ ramPoints, deriv y a ≠ 0
  analyticAt_deckInv : ∀ a ∈ ramPoints, AnalyticAt ℂ (deckInv a) a
  deckInv_fixed : ∀ a ∈ ramPoints, deckInv a a = a
  deriv_deckInv_self : ∀ a ∈ ramPoints, deriv (deckInv a) a = -1
  x_comp_deckInv : ∀ a ∈ ramPoints, (fun z ↦ x (deckInv a z)) =ᶠ[𝓝 a] x
  deckInv_involutive : ∀ a ∈ ramPoints, (fun z ↦ deckInv a (deckInv a z)) =ᶠ[𝓝 a] id
  bergman_symm : ∀ z₁ z₂ : ℂ, bergman z₁ z₂ = bergman z₂ z₁
  analyticAt_bergman_right : ∀ a ∈ ramPoints, ∀ z₀ : ℂ, z₀ ≠ a → AnalyticAt ℂ (bergman z₀) a
  analyticAt_bergmanInt : ∀ a ∈ ramPoints, ∀ z₀ : ℂ, z₀ ≠ a → AnalyticAt ℂ (bergmanInt a z₀) a
  bergmanInt_self : ∀ a ∈ ramPoints, ∀ z₀ : ℂ, bergmanInt a z₀ a = 0
  deriv_bergmanInt : ∀ a ∈ ramPoints, ∀ z₀ : ℂ, z₀ ≠ a →
    ∀ᶠ z in 𝓝 a, deriv (bergmanInt a z₀) z =
      bergman z₀ z - bergman z₀ (deckInv a z) * deriv (deckInv a) z
  analyticAt_primitivePhi : ∀ a ∈ ramPoints, AnalyticAt ℂ primitivePhi a
  deriv_primitivePhi : ∀ a ∈ ramPoints, ∀ᶠ z in 𝓝 a, deriv primitivePhi z = y z * deriv x z

namespace LocalSpectralCurve

/-- Analyticity of $z \mapsto B(z, z_1)$ at $a \in \mathcal{R}$ when $z_1 \neq a$. -/
theorem analyticAt_bergman_left (S : LocalSpectralCurve) {a : ℂ} (ha : a ∈ S.ramPoints)
    {z₁ : ℂ} (hz₁ : z₁ ≠ a) : AnalyticAt ℂ (fun z ↦ S.bergman z z₁) a := by
  rw [funext fun z ↦ S.bergman_symm z z₁]
  exact S.analyticAt_bergman_right a ha z₁ hz₁

/-- Analyticity of $z \mapsto B(\sigma_a(z), z_1)$ at $a \in \mathcal{R}$ when $z_1 \neq a$. -/
theorem analyticAt_bergman_deckInv (S : LocalSpectralCurve) {a : ℂ} (ha : a ∈ S.ramPoints)
    {z₁ : ℂ} (hz₁ : z₁ ≠ a) : AnalyticAt ℂ (fun z ↦ S.bergman (S.deckInv a z) z₁) a := by
  have hf : AnalyticAt ℂ (fun w ↦ S.bergman w z₁) (S.deckInv a a) := by
    rw [S.deckInv_fixed a ha]; exact S.analyticAt_bergman_left ha hz₁
  exact hf.comp (S.analyticAt_deckInv a ha)

/-- First derivative $\partial_z I_B(a, z_0, z)\big|_{z = a} = 2\,B(z_0, a)$ at a ramification
point $a \in \mathcal{R}$. -/
theorem deriv_bergmanInt_self (S : LocalSpectralCurve) {a : ℂ} (ha : a ∈ S.ramPoints)
    {z₀ : ℂ} (hz₀ : z₀ ≠ a) :
    deriv (S.bergmanInt a z₀) a = 2 * S.bergman z₀ a := by
  rw [(S.deriv_bergmanInt a ha z₀ hz₀).self_of_nhds, S.deckInv_fixed a ha,
    S.deriv_deckInv_self a ha]
  ring

/-- Vanishing $\Phi'(a) = 0$ of the primitive derivative at every ramification point. -/
@[simp, grind =]
theorem deriv_primitivePhi_eq_zero (S : LocalSpectralCurve) {a : ℂ} (ha : a ∈ S.ramPoints) :
    deriv S.primitivePhi a = 0 := by
  rw [(S.deriv_primitivePhi a ha).self_of_nhds, S.deriv_x_eq_zero a ha, mul_zero]

/-- **Spectral-curve recursion denominator**
$D_a(z) = 2\,(y(z) - y(\sigma_a(z)))\,x'(z)$ in $dz^2$. -/
@[expose] def kernelDenom (S : LocalSpectralCurve) (a z : ℂ) : ℂ :=
  2 * (S.y z - S.y (S.deckInv a z)) * deriv S.x z

/-- Analyticity of `S.kernelDenom a` at $a \in \mathcal{R}$. -/
theorem analyticAt_kernelDenom (S : LocalSpectralCurve) {a : ℂ} (ha : a ∈ S.ramPoints) :
    AnalyticAt ℂ (S.kernelDenom a) a := by
  have hy0 : AnalyticAt ℂ S.y (S.deckInv a a) := by
    rw [S.deckInv_fixed a ha]; exact S.analyticAt_y a ha
  have hyσ : AnalyticAt ℂ (fun z ↦ S.y (S.deckInv a z)) a := hy0.comp (S.analyticAt_deckInv a ha)
  exact (analyticAt_const.mul ((S.analyticAt_y a ha).sub hyσ)).mul
    (analyticAt_deriv_of_analyticAt (S.analyticAt_x a ha))

/-- `S.kernelDenom a` vanishes at $z = a$. -/
@[simp, grind =]
theorem kernelDenom_self (S : LocalSpectralCurve) {a : ℂ} (ha : a ∈ S.ramPoints) :
    S.kernelDenom a a = 0 := by
  simp [kernelDenom, S.deckInv_fixed a ha, S.deriv_x_eq_zero a ha]

/-- First derivative of `S.kernelDenom a` vanishes at $z = a$. -/
@[simp, grind =]
theorem deriv_kernelDenom_self (S : LocalSpectralCurve) {a : ℂ} (ha : a ∈ S.ramPoints) :
    deriv (S.kernelDenom a) a = 0 := by
  let u : ℂ → ℂ := fun z ↦ 2 * (S.y z - S.y (S.deckInv a z))
  let v : ℂ → ℂ := deriv S.x
  have hy0 : DifferentiableAt ℂ S.y (S.deckInv a a) := by
    rw [S.deckInv_fixed a ha]; exact (S.analyticAt_y a ha).differentiableAt
  have hyσ : DifferentiableAt ℂ (fun z ↦ S.y (S.deckInv a z)) a :=
    DifferentiableAt.comp a hy0 (S.analyticAt_deckInv a ha).differentiableAt
  have hu : DifferentiableAt ℂ u a :=
    (differentiableAt_const 2).mul ((S.analyticAt_y a ha).differentiableAt.sub hyσ)
  have hv : DifferentiableAt ℂ v a :=
    (analyticAt_deriv_of_analyticAt (S.analyticAt_x a ha)).differentiableAt
  change deriv (u * v) a = 0
  rw [(hu.hasDerivAt.mul hv.hasDerivAt).deriv]
  simp [u, v, S.deckInv_fixed a ha, S.deriv_x_eq_zero a ha]

/-- **Second derivative of the recursion denominator** at a simple ramification point:
$D_a''(a) = 8\,y'(a)\,x''(a)$. -/
theorem iteratedDeriv_two_kernelDenom_self (S : LocalSpectralCurve) {a : ℂ}
    (ha : a ∈ S.ramPoints) :
    iteratedDeriv 2 (S.kernelDenom a) a = 8 * deriv S.y a * iteratedDeriv 2 S.x a := by
  let u : ℂ → ℂ := fun z ↦ 2 * (S.y z - S.y (S.deckInv a z))
  let v : ℂ → ℂ := deriv S.x
  have hy0 : AnalyticAt ℂ S.y (S.deckInv a a) := by
    rw [S.deckInv_fixed a ha]; exact S.analyticAt_y a ha
  have hyσ_an : AnalyticAt ℂ (fun z ↦ S.y (S.deckInv a z)) a :=
    hy0.comp (S.analyticAt_deckInv a ha)
  have hu_an : AnalyticAt ℂ u a := analyticAt_const.mul ((S.analyticAt_y a ha).sub hyσ_an)
  have hv_an : AnalyticAt ℂ v a := analyticAt_deriv_of_analyticAt (S.analyticAt_x a ha)
  have hu0 : u a = 0 := by simp [u, S.deckInv_fixed a ha]
  have hv0 : v a = 0 := S.deriv_x_eq_zero a ha
  have hdu : deriv u a = 4 * deriv S.y a := by
    have hy0_d : HasDerivAt S.y (deriv S.y a) (S.deckInv a a) := by
      rw [S.deckInv_fixed a ha]; exact (S.analyticAt_y a ha).differentiableAt.hasDerivAt
    have hyσ_d : HasDerivAt (fun z ↦ S.y (S.deckInv a z))
        (deriv S.y a * deriv (S.deckInv a) a) a :=
      HasDerivAt.comp a hy0_d (S.analyticAt_deckInv a ha).differentiableAt.hasDerivAt
    have hud : HasDerivAt u (2 * (deriv S.y a - deriv S.y a * deriv (S.deckInv a) a)) a :=
      ((S.analyticAt_y a ha).differentiableAt.hasDerivAt.sub hyσ_d).const_mul 2
    rw [hud.deriv, S.deriv_deckInv_self a ha]; ring
  have hdv : deriv v a = iteratedDeriv 2 S.x a := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  change iteratedDeriv 2 (fun z ↦ u z * v z) a = _
  rw [iteratedDeriv_two_mul_apply hu_an hv_an, hu0, hv0, hdu, hdv]; ring

/-- Non-vanishing of $D_a''(a)$ at every simple ramification point $a \in \mathcal{R}$. -/
theorem iteratedDeriv_two_kernelDenom_ne_zero (S : LocalSpectralCurve) {a : ℂ}
    (ha : a ∈ S.ramPoints) : iteratedDeriv 2 (S.kernelDenom a) a ≠ 0 := by
  rw [S.iteratedDeriv_two_kernelDenom_self ha]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (S.deriv_y_ne_zero a ha))
    (S.iteratedDeriv_two_x_ne_zero a ha)

/-- **Eynard–Orantin recursion kernel**
$K_a(z_0, z) = \frac{\int_{w = \sigma_a(z)}^z B(z_0, w)\,dw}{2\,(y(z) - y(\sigma_a(z)))\,x'(z)}$. -/
@[expose] def recursionKernel (S : LocalSpectralCurve) (a z₀ z : ℂ) : ℂ :=
  S.bergmanInt a z₀ z / S.kernelDenom a z

/-- **Symplectic base-polynomial gauge shift** $\omega_{0, 1} \mapsto \omega_{0, 1} + P(x)\,dx$
(preserving $dx \wedge dy$), given an entire potential $Q$ with $Q' = P$. -/
@[expose] def shiftFiber (S : LocalSpectralCurve) (P Q : ℂ → ℂ)
    (hP : ∀ w : ℂ, AnalyticAt ℂ P w) (hQ : ∀ w : ℂ, HasDerivAt Q (P w) w) :
    LocalSpectralCurve where
  ramPoints := S.ramPoints
  x := S.x
  y z := S.y z + P (S.x z)
  deckInv := S.deckInv
  bergman := S.bergman
  bergmanInt := S.bergmanInt
  primitivePhi z := S.primitivePhi z + Q (S.x z)
  analyticAt_x := S.analyticAt_x
  analyticAt_y a ha := (S.analyticAt_y a ha).add ((hP (S.x a)).comp (S.analyticAt_x a ha))
  deriv_x_eq_zero := S.deriv_x_eq_zero
  iteratedDeriv_two_x_ne_zero := S.iteratedDeriv_two_x_ne_zero
  deriv_y_ne_zero a ha := by
    have hPx : HasDerivAt (fun z ↦ P (S.x z)) (deriv P (S.x a) * deriv S.x a) a :=
      HasDerivAt.comp a (hP (S.x a)).differentiableAt.hasDerivAt
        (S.analyticAt_x a ha).differentiableAt.hasDerivAt
    have hsum := (S.analyticAt_y a ha).differentiableAt.hasDerivAt.add hPx
    change deriv (S.y + fun z ↦ P (S.x z)) a ≠ 0
    rw [hsum.deriv, S.deriv_x_eq_zero a ha, mul_zero, add_zero]
    exact S.deriv_y_ne_zero a ha
  analyticAt_deckInv := S.analyticAt_deckInv
  deckInv_fixed := S.deckInv_fixed
  deriv_deckInv_self := S.deriv_deckInv_self
  x_comp_deckInv := S.x_comp_deckInv
  deckInv_involutive := S.deckInv_involutive
  bergman_symm := S.bergman_symm
  analyticAt_bergman_right := S.analyticAt_bergman_right
  analyticAt_bergmanInt := S.analyticAt_bergmanInt
  bergmanInt_self := S.bergmanInt_self
  deriv_bergmanInt := S.deriv_bergmanInt
  analyticAt_primitivePhi a ha := by
    have hQ_an : ∀ w : ℂ, AnalyticAt ℂ Q w := fun w ↦
      Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (Eventually.of_forall fun z ↦ (hQ z).differentiableAt) (hQ w).continuousAt
    exact (S.analyticAt_primitivePhi a ha).add ((hQ_an (S.x a)).comp (S.analyticAt_x a ha))
  deriv_primitivePhi a ha := by
    filter_upwards [S.deriv_primitivePhi a ha,
      eventually_differentiableAt_of_analyticAt (S.analyticAt_primitivePhi a ha),
      eventually_differentiableAt_of_analyticAt (S.analyticAt_x a ha)] with z hφz hφ_d hx_d
    have hQz : HasDerivAt (fun w ↦ Q (S.x w)) (P (S.x z) * deriv S.x z) z :=
      HasDerivAt.comp z (hQ (S.x z)) hx_d.hasDerivAt
    change deriv (S.primitivePhi + fun w ↦ Q (S.x w)) z = _
    rw [(hφ_d.hasDerivAt.add hQz).deriv, hφz, add_mul]

/-- Local invariance of `recursionKernel` on a neighborhood of $a \in \mathcal{R}$ under
`S.shiftFiber P Q hP hQ`. -/
theorem recursionKernel_shiftFiber_eventuallyEq (S : LocalSpectralCurve) (P Q : ℂ → ℂ)
    (hP : ∀ w : ℂ, AnalyticAt ℂ P w) (hQ : ∀ w : ℂ, HasDerivAt Q (P w) w)
    {a : ℂ} (ha : a ∈ S.ramPoints) (z₀ : ℂ) :
    (S.shiftFiber P Q hP hQ).recursionKernel a z₀ =ᶠ[𝓝 a] S.recursionKernel a z₀ := by
  filter_upwards [S.x_comp_deckInv a ha] with z hxz
  dsimp only [recursionKernel, kernelDenom, shiftFiber]
  rw [hxz, add_sub_add_right_eq_sub]

/-- **Symplectic fiber scaling** $(x, y) \mapsto (x, c\,y)$ by $c \in \mathbb{C}^\times$. -/
@[expose] def scaleFiber (S : LocalSpectralCurve) (c : ℂ) (hc : c ≠ 0) : LocalSpectralCurve where
  ramPoints := S.ramPoints
  x := S.x
  y z := c * S.y z
  deckInv := S.deckInv
  bergman := S.bergman
  bergmanInt := S.bergmanInt
  primitivePhi z := c * S.primitivePhi z
  analyticAt_x := S.analyticAt_x
  analyticAt_y a ha := analyticAt_const.mul (S.analyticAt_y a ha)
  deriv_x_eq_zero := S.deriv_x_eq_zero
  iteratedDeriv_two_x_ne_zero := S.iteratedDeriv_two_x_ne_zero
  deriv_y_ne_zero a ha := by
    rw [((S.analyticAt_y a ha).differentiableAt.hasDerivAt.const_mul c).deriv]
    exact mul_ne_zero hc (S.deriv_y_ne_zero a ha)
  analyticAt_deckInv := S.analyticAt_deckInv
  deckInv_fixed := S.deckInv_fixed
  deriv_deckInv_self := S.deriv_deckInv_self
  x_comp_deckInv := S.x_comp_deckInv
  deckInv_involutive := S.deckInv_involutive
  bergman_symm := S.bergman_symm
  analyticAt_bergman_right := S.analyticAt_bergman_right
  analyticAt_bergmanInt := S.analyticAt_bergmanInt
  bergmanInt_self := S.bergmanInt_self
  deriv_bergmanInt := S.deriv_bergmanInt
  analyticAt_primitivePhi a ha := analyticAt_const.mul (S.analyticAt_primitivePhi a ha)
  deriv_primitivePhi a ha := by
    filter_upwards [S.deriv_primitivePhi a ha,
      eventually_differentiableAt_of_analyticAt (S.analyticAt_primitivePhi a ha)] with z hφz hφ_d
    rw [(hφ_d.hasDerivAt.const_mul c).deriv, hφz, mul_assoc]

@[simp, grind =]
theorem recursionKernel_scaleFiber (S : LocalSpectralCurve) {c : ℂ} (hc : c ≠ 0)
    (a z₀ z : ℂ) :
    (S.scaleFiber c hc).recursionKernel a z₀ z = c⁻¹ * S.recursionKernel a z₀ z := by
  dsimp only [recursionKernel, kernelDenom, scaleFiber]
  rw [show 2 * (c * S.y z - c * S.y (S.deckInv a z)) * deriv S.x z =
      c * (2 * (S.y z - S.y (S.deckInv a z)) * deriv S.x z) by ring,
    div_mul_eq_div_div_swap, inv_mul_eq_div]

/-- Local uniqueness of `bergmanInt a z₀` near $a \in \mathcal{R}$ from `bergman` and `deckInv`:
any two local spectral curves sharing `deckInv a` and `bergman z₀` on a neighborhood of $a$ have
eventually equal `bergmanInt a z₀` near $a$ whenever $z_0 \neq a$. -/
theorem bergmanInt_eventuallyEq_of_eq {S₁ S₂ : LocalSpectralCurve}
    {a : ℂ} (ha₁ : a ∈ S₁.ramPoints) (ha₂ : a ∈ S₂.ramPoints)
    {z₀ : ℂ} (hz₀ : z₀ ≠ a)
    (hσ : S₁.deckInv a =ᶠ[𝓝 a] S₂.deckInv a)
    (hB : S₁.bergman z₀ =ᶠ[𝓝 a] S₂.bergman z₀) :
    S₁.bergmanInt a z₀ =ᶠ[𝓝 a] S₂.bergmanInt a z₀ := by
  refine analyticAt_eventuallyEq_of_deriv_eventuallyEq
    (S₁.analyticAt_bergmanInt a ha₁ z₀ hz₀)
    (S₂.analyticAt_bergmanInt a ha₂ z₀ hz₀)
    (by rw [S₁.bergmanInt_self a ha₁ z₀, S₂.bergmanInt_self a ha₂ z₀]) ?_
  have hBσ : (fun z ↦ S₁.bergman z₀ (S₁.deckInv a z)) =ᶠ[𝓝 a]
      fun z ↦ S₂.bergman z₀ (S₁.deckInv a z) := by
    have ht : Tendsto (S₁.deckInv a) (𝓝 a) (𝓝 a) := by
      simpa [S₁.deckInv_fixed a ha₁] using (S₁.analyticAt_deckInv a ha₁).continuousAt.tendsto
    exact ht.eventually hB
  filter_upwards [S₁.deriv_bergmanInt a ha₁ z₀ hz₀, S₂.deriv_bergmanInt a ha₂ z₀ hz₀,
    hσ, hσ.deriv, hB, hBσ] with z hd₁ hd₂ hσz hdσz hBz hBσz
  rw [hd₁, hd₂, hBz, ← hσz, hBσz, hdσz]

end LocalSpectralCurve

end SpectralCurve

/-! ### 2. Eynard–Orantin Correlators, Free Energies, and Symplectic Invariance -/

section TopologicalRecursion

private lemma split_rank_bounds {g n g₁ : ℕ} {J : Finset (Fin n)}
    (hg₁ : g₁ ∈ Finset.range (g + 1))
    (hnot : ¬ ((g₁ = 0 ∧ J = ∅) ∨ (g₁ = g ∧ J = Finset.univ)))
    (_hstab : 2 ≤ 2 * g + n) :
    (g₁, J.card + 1) ≠ (0, 1) ∧
      (g - g₁, (Finset.univ \ J).card + 1) ≠ (0, 1) ∧
      2 * g₁ + (J.card + 1) < 2 * g + (n + 1) ∧
      2 * (g - g₁) + ((Finset.univ \ J).card + 1) < 2 * g + (n + 1) := by
  have hg₁_le : g₁ ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg₁)
  have hcard : J.card + (Finset.univ \ J).card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
    rw [Finset.card_univ, Fintype.card_fin] at h; omega
  have hpos1 : ¬ (g₁ = 0 ∧ J.card = 0) := by
    rintro ⟨rfl, hc0⟩; exact hnot (Or.inl ⟨rfl, Finset.card_eq_zero.mp hc0⟩)
  have hpos2 : ¬ (g - g₁ = 0 ∧ (Finset.univ \ J).card = 0) := by
    rintro ⟨hg0, hc0⟩
    have hJ : J = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ J)
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc0))
    exact hnot (Or.inr ⟨by omega, hJ⟩)
  refine ⟨?_, ?_, by omega, by omega⟩
  · rintro h; rcases Prod.mk.inj h with ⟨rfl, hk⟩; exact hpos1 ⟨rfl, by omega⟩
  · rintro h; rcases Prod.mk.inj h with ⟨hg0, hk⟩; exact hpos2 ⟨hg0, by omega⟩

/-- **Eynard–Orantin quadratic/handle recursion integrand** at a ramification point $a \in
\mathcal{R}$ in coordinate $dz^2$, including the pullback Jacobian $\sigma_a'(z)$ on the sheet
argument $\sigma_a(z)$. -/
@[expose] def eynardOrantinRecOp (S : LocalSpectralCurve)
    (ω : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ) (g n : ℕ) (a z : ℂ) (zs : Fin n → ℂ) : ℂ :=
  ((if 1 ≤ g then ω (g - 1) (n + 2) (Fin.cons z (Fin.cons (S.deckInv a z) zs)) else 0) +
    ∑ g₁ ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
      if (g₁ = 0 ∧ J = ∅) ∨ (g₁ = g ∧ J = Finset.univ) then 0
      else ω g₁ (J.card + 1) (Fin.cons z (zs ∘ J.orderEmbOfFin rfl)) *
        ω (g - g₁) ((Finset.univ \ J).card + 1)
          (Fin.cons (S.deckInv a z) (zs ∘ (Finset.univ \ J).orderEmbOfFin rfl))) *
    deriv (S.deckInv a) z

/-- Strict Euler-characteristic congruence for `eynardOrantinRecOp`. -/
theorem eynardOrantinRecOp_congr {S : LocalSpectralCurve}
    {ω₁ ω₂ : ℕ → (k : ℕ) → (Fin k → ℂ) → ℂ} {g n : ℕ} (hstab : 2 ≤ 2 * g + n)
    (heq : ∀ g' k', 1 ≤ k' → (g', k') ≠ (0, 1) → 2 * g' + k' < 2 * g + (n + 1) →
      ∀ ws : Fin k' → ℂ, ω₁ g' k' ws = ω₂ g' k' ws)
    (a z : ℂ) (zs : Fin n → ℂ) :
    eynardOrantinRecOp S ω₁ g n a z zs = eynardOrantinRecOp S ω₂ g n a z zs := by
  dsimp only [eynardOrantinRecOp]
  congr 1; congr 1
  · split_ifs with hg1
    · have hne : (g - 1, n + 2) ≠ (0, 1) := fun h ↦ by rcases Prod.mk.inj h with ⟨_, hk⟩; omega
      exact heq (g - 1) (n + 2) (by omega) hne (by omega) _
    · rfl
  · refine Finset.sum_congr rfl fun g₁ hg₁ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs with hex
    · rfl
    · obtain ⟨hne1, hne2, hlt1, hlt2⟩ := split_rank_bounds hg₁ hex hstab
      rw [heq g₁ (J.card + 1) (by omega) hne1 hlt1 _,
        heq (g - g₁) ((Finset.univ \ J).card + 1) (by omega) hne2 hlt2 _]

/-- Single recursive step for Eynard–Orantin correlator coefficients on `S`. -/
private def eoStep (S : LocalSpectralCurve) (prev : ℕ → (m : ℕ) → (Fin m → ℂ) → ℂ) :
    ℕ → (m : ℕ) → (Fin m → ℂ) → ℂ
  | _, 0, _ => 0
  | g, n + 1, zs =>
    if g = 0 ∧ n = 0 then S.y (zs 0) * deriv S.x (zs 0)
    else if h01 : g = 0 ∧ n = 1 then S.bergman (zs 0) (zs ⟨1, by omega⟩)
    else
      ∑ a ∈ S.ramPoints, TauCeti.Contour.residue
        (fun z ↦ S.recursionKernel a (zs 0) z *
          eynardOrantinRecOp S prev g n a z (Fin.tail zs)) a

/-- Fuel-bounded strong-recursion family computing `eynardOrantinCorrelator` in `d` steps. -/
private def eoAux (S : LocalSpectralCurve) : ℕ → ℕ → (m : ℕ) → (Fin m → ℂ) → ℂ
  | 0, g, m, zs => eoStep S (fun _ _ _ ↦ 0) g m zs
  | d + 1, g, m, zs => eoStep S (eoAux S d) g m zs

private lemma eoAux_eq_of_le (S : LocalSpectralCurve) (d₁ : ℕ) :
    ∀ d₂ g m, 2 * g + m ≤ d₁ → 2 * g + m ≤ d₂ →
      ∀ zs : Fin m → ℂ, eoAux S d₁ g m zs = eoAux S d₂ g m zs := by
  induction d₁ with
  | zero =>
    intro d₂ g m h₁ _ _; obtain rfl : m = 0 := by omega
    cases d₂ <;> rfl
  | succ d₁ ih =>
    intro d₂ g m h₁ h₂ zs
    rcases m with _ | n
    · cases d₂ <;> rfl
    · rcases d₂ with _ | d₂
      · omega
      simp only [eoAux, eoStep]
      split_ifs with h00 h01
      · rfl
      · rfl
      · have hstab : 2 ≤ 2 * g + n := by omega
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hrec : ∀ z, eynardOrantinRecOp S (eoAux S d₁) g n a z (Fin.tail zs) =
            eynardOrantinRecOp S (eoAux S d₂) g n a z (Fin.tail zs) :=
          fun z ↦ eynardOrantinRecOp_congr hstab
            (fun g' k' _ _ hlt ws ↦ ih d₂ g' k' (by omega) (by omega) ws) a z (Fin.tail zs)
        simp_rw [hrec]

/-- **Eynard–Orantin topological recursion correlators** $W_{g, m}(z_0, \dots, z_{m-1})$ on a
`LocalSpectralCurve` $S$. -/
def eynardOrantinCorrelator (S : LocalSpectralCurve) (g m : ℕ) (zs : Fin m → ℂ) : ℂ :=
  eoAux S (2 * g + m) g m zs

@[simp, grind =]
theorem eynardOrantinCorrelator_zero_vars (S : LocalSpectralCurve) (g : ℕ) (zs : Fin 0 → ℂ) :
    eynardOrantinCorrelator S g 0 zs = 0 := by
  rw [eynardOrantinCorrelator]; cases g <;> rfl

@[simp, grind =]
theorem eynardOrantinCorrelator_zero_one (S : LocalSpectralCurve) (zs : Fin 1 → ℂ) :
    eynardOrantinCorrelator S 0 1 zs = S.y (zs 0) * deriv S.x (zs 0) := by
  simp [eynardOrantinCorrelator, eoAux, eoStep]

@[simp, grind =]
theorem eynardOrantinCorrelator_zero_two (S : LocalSpectralCurve) (zs : Fin 2 → ℂ) :
    eynardOrantinCorrelator S 0 2 zs = S.bergman (zs 0) (zs 1) := by
  simp [eynardOrantinCorrelator, eoAux, eoStep]

/-- Symmetry of the $(0, 2)$ Eynard–Orantin correlator. -/
theorem eynardOrantinCorrelator_zero_two_symm (S : LocalSpectralCurve) (z₁ z₂ : ℂ) :
    eynardOrantinCorrelator S 0 2 ![z₁, z₂] = eynardOrantinCorrelator S 0 2 ![z₂, z₁] := by
  simp [S.bergman_symm z₁ z₂]

/-- **Stable Eynard–Orantin residue recursion equation** for $2g - 2 + (n + 1) > 0$. -/
theorem eynardOrantinCorrelator_stable (S : LocalSpectralCurve) {g n : ℕ}
    (hstab : 2 ≤ 2 * g + n) (z₀ : ℂ) (zs : Fin n → ℂ) :
    eynardOrantinCorrelator S g (n + 1) (Fin.cons z₀ zs) =
      ∑ a ∈ S.ramPoints, TauCeti.Contour.residue
        (fun z ↦ S.recursionKernel a z₀ z *
          eynardOrantinRecOp S (eynardOrantinCorrelator S) g n a z zs) a := by
  rw [eynardOrantinCorrelator, show 2 * g + (n + 1) = (2 * g + n) + 1 by omega, eoAux, eoStep,
    ite_eq_right (by omega), dite_eq_right (by omega), Fin.cons_zero, Fin.tail_cons]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hrec : ∀ z, eynardOrantinRecOp S (eoAux S (2 * g + n)) g n a z zs =
      eynardOrantinRecOp S (eynardOrantinCorrelator S) g n a z zs :=
    fun z ↦ eynardOrantinRecOp_congr hstab
      (fun g' k' _ _ hlt ws ↦ eoAux_eq_of_le S (2 * g + n) (2 * g' + k') g' k' (by omega)
        le_rfl ws) a z zs
  simp_rw [hrec]

/-- **Eynard–Orantin symplectic invariants (free energies)** $F_g(\mathcal{S})$ for $g \ge 2$. -/
@[expose] def eynardOrantinFreeEnergy (S : LocalSpectralCurve) (g : ℕ) : ℂ :=
  if 2 ≤ g then
    (2 - 2 * (g : ℂ))⁻¹ * ∑ a ∈ S.ramPoints,
      TauCeti.Contour.residue (fun z ↦ S.primitivePhi z * eynardOrantinCorrelator S g 1 ![z]) a
  else 0

@[simp, grind =]
theorem eynardOrantinFreeEnergy_zero (S : LocalSpectralCurve) :
    eynardOrantinFreeEnergy S 0 = 0 := by simp [eynardOrantinFreeEnergy]

@[simp, grind =]
theorem eynardOrantinFreeEnergy_one (S : LocalSpectralCurve) :
    eynardOrantinFreeEnergy S 1 = 0 := by simp [eynardOrantinFreeEnergy]

/-- **All-genera symplectic gauge invariance** under $y(z) \mapsto y(z) + P(x(z))$ for
$(g, m) \neq (0, 1)$. -/
theorem eynardOrantinCorrelator_shiftFiber (S : LocalSpectralCurve) (P Q : ℂ → ℂ)
    (hP : ∀ w : ℂ, AnalyticAt ℂ P w) (hQ : ∀ w : ℂ, HasDerivAt Q (P w) w)
    {g m : ℕ} (hne : (g, m) ≠ (0, 1)) (zs : Fin m → ℂ) :
    eynardOrantinCorrelator (S.shiftFiber P Q hP hQ) g m zs = eynardOrantinCorrelator S g m zs := by
  suffices hall : ∀ N g m, 2 * g + m = N → (g, m) ≠ (0, 1) → ∀ zs : Fin m → ℂ,
      eynardOrantinCorrelator (S.shiftFiber P Q hP hQ) g m zs =
        eynardOrantinCorrelator S g m zs from
    hall (2 * g + m) g m rfl hne zs
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro g m hN hne' ws
    rcases m with _ | n
    · simp
    · by_cases h00 : g = 0 ∧ n = 0
      · rcases h00 with ⟨rfl, rfl⟩; exact absurd rfl hne'
      · by_cases h01 : g = 0 ∧ n = 1
        · rcases h01 with ⟨rfl, rfl⟩
          simp [LocalSpectralCurve.shiftFiber]
        · have hstab : 2 ≤ 2 * g + n := by omega
          rw [← Fin.cons_self_tail ws, eynardOrantinCorrelator_stable _ hstab,
            eynardOrantinCorrelator_stable _ hstab]
          refine Finset.sum_congr rfl fun a ha ↦ TauCeti.Contour.residue_congr_nhdsNE ?_
          filter_upwards [nhdsWithin_le_nhds
            (S.recursionKernel_shiftFiber_eventuallyEq P Q hP hQ ha (ws 0))] with z hKz
          rw [hKz]; congr 1
          exact eynardOrantinRecOp_congr hstab
            (fun g' k' _ hne'' hlt us ↦ ih (2 * g' + k') (by omega) g' k' rfl hne'' us)
            a z (Fin.tail ws)

/-- **All-genera Euler scaling homogeneity** of Eynard–Orantin correlators under
$(x, y) \mapsto (x, c\,y)$ ($c \in \mathbb{C}^\times$): for $m \ge 1$ and $(g, m) \neq (0, 1)$,
$\omega_{g, m}$ scales by $c^{2 - 2g - m}$. -/
theorem eynardOrantinCorrelator_scaleFiber (S : LocalSpectralCurve) {c : ℂ} (hc : c ≠ 0)
    {g m : ℕ} (hm : 1 ≤ m) (hne : (g, m) ≠ (0, 1)) (zs : Fin m → ℂ) :
    eynardOrantinCorrelator (S.scaleFiber c hc) g m zs =
      c ^ (2 - (2 * (g : ℤ) + (m : ℤ))) * eynardOrantinCorrelator S g m zs := by
  suffices hall : ∀ N g m, 2 * g + m = N → 1 ≤ m → (g, m) ≠ (0, 1) → ∀ zs : Fin m → ℂ,
      eynardOrantinCorrelator (S.scaleFiber c hc) g m zs =
        c ^ (2 - (2 * (g : ℤ) + (m : ℤ))) * eynardOrantinCorrelator S g m zs from
    hall (2 * g + m) g m rfl hm hne zs
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro g m hN hm' hne' ws
    rcases m with _ | n
    · omega
    · by_cases h00 : g = 0 ∧ n = 0
      · rcases h00 with ⟨rfl, rfl⟩; exact absurd rfl hne'
      · by_cases h01 : g = 0 ∧ n = 1
        · rcases h01 with ⟨rfl, rfl⟩
          simp [LocalSpectralCurve.scaleFiber]
        · have hstab : 2 ≤ 2 * g + n := by omega
          rw [← Fin.cons_self_tail ws, eynardOrantinCorrelator_stable _ hstab,
            eynardOrantinCorrelator_stable _ hstab, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hrec_scale : ∀ z,
              (S.scaleFiber c hc).recursionKernel a (ws 0) z *
                eynardOrantinRecOp (S.scaleFiber c hc)
                  (eynardOrantinCorrelator (S.scaleFiber c hc)) g n a z (Fin.tail ws) =
              c ^ (2 - (2 * (g : ℤ) + ((n + 1 : ℕ) : ℤ))) *
                (S.recursionKernel a (ws 0) z *
                  eynardOrantinRecOp S (eynardOrantinCorrelator S) g n a z (Fin.tail ws)) := by
            intro z
            rw [S.recursionKernel_scaleFiber hc]
            dsimp only [eynardOrantinRecOp]
            rw [show (S.scaleFiber c hc).deckInv = S.deckInv from rfl]
            have hhandle : (if 1 ≤ g then
                  eynardOrantinCorrelator (S.scaleFiber c hc) (g - 1) (n + 2)
                    (Fin.cons z (Fin.cons (S.deckInv a z) (Fin.tail ws)))
                else 0) =
                c ^ (3 - (2 * (g : ℤ) + ((n + 1 : ℕ) : ℤ))) *
                  (if 1 ≤ g then
                    eynardOrantinCorrelator S (g - 1) (n + 2)
                      (Fin.cons z (Fin.cons (S.deckInv a z) (Fin.tail ws)))
                  else 0) := by
              split_ifs with hg1
              · have hne_h : (g - 1, n + 2) ≠ (0, 1) := fun h ↦ by
                  rcases Prod.mk.inj h with ⟨_, hk⟩; omega
                rw [ih (2 * (g - 1) + (n + 2)) (by omega) (g - 1) (n + 2) rfl (by omega) hne_h]
                congr 2; omega
              · simp
            have hsplit : (∑ g₁ ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
                  if (g₁ = 0 ∧ J = ∅) ∨ (g₁ = g ∧ J = Finset.univ) then 0
                  else eynardOrantinCorrelator (S.scaleFiber c hc) g₁ (J.card + 1)
                      (Fin.cons z (Fin.tail ws ∘ J.orderEmbOfFin rfl)) *
                    eynardOrantinCorrelator (S.scaleFiber c hc) (g - g₁)
                      ((Finset.univ \ J).card + 1)
                      (Fin.cons (S.deckInv a z)
                        (Fin.tail ws ∘ (Finset.univ \ J).orderEmbOfFin rfl))) =
                c ^ (3 - (2 * (g : ℤ) + ((n + 1 : ℕ) : ℤ))) *
                  ∑ g₁ ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
                    if (g₁ = 0 ∧ J = ∅) ∨ (g₁ = g ∧ J = Finset.univ) then 0
                    else eynardOrantinCorrelator S g₁ (J.card + 1)
                        (Fin.cons z (Fin.tail ws ∘ J.orderEmbOfFin rfl)) *
                      eynardOrantinCorrelator S (g - g₁) ((Finset.univ \ J).card + 1)
                        (Fin.cons (S.deckInv a z)
                          (Fin.tail ws ∘ (Finset.univ \ J).orderEmbOfFin rfl)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g₁ hg₁ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ ?_
              split_ifs with hex
              · simp
              · obtain ⟨hne1, hne2, hlt1, hlt2⟩ := split_rank_bounds hg₁ hex hstab
                have hg₁_le : g₁ ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg₁)
                have hcard : J.card + (Finset.univ \ J).card = n := by
                  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
                  rw [Finset.card_univ, Fintype.card_fin] at h; omega
                let A₁ := eynardOrantinCorrelator S g₁ (J.card + 1)
                  (Fin.cons z (Fin.tail ws ∘ J.orderEmbOfFin rfl))
                let A₂ := eynardOrantinCorrelator S (g - g₁) ((Finset.univ \ J).card + 1)
                  (Fin.cons (S.deckInv a z)
                    (Fin.tail ws ∘ (Finset.univ \ J).orderEmbOfFin rfl))
                let e₁ : ℤ := 2 - (2 * (g₁ : ℤ) + ((J.card + 1 : ℕ) : ℤ))
                let e₂ : ℤ := 2 - (2 * ((g - g₁ : ℕ) : ℤ) + (((Finset.univ \ J).card + 1 : ℕ) : ℤ))
                rw [ih (2 * g₁ + (J.card + 1)) (by omega) g₁ (J.card + 1) rfl (by omega) hne1,
                  ih (2 * (g - g₁) + ((Finset.univ \ J).card + 1)) (by omega) (g - g₁)
                    ((Finset.univ \ J).card + 1) rfl (by omega) hne2]
                have hexp : e₁ + e₂ = 3 - (2 * (g : ℤ) + ((n + 1 : ℕ) : ℤ)) := by
                  dsimp [e₁, e₂]; omega
                change (c ^ e₁ * A₁) * (c ^ e₂ * A₂) =
                  c ^ (3 - (2 * (g : ℤ) + ((n + 1 : ℕ) : ℤ))) * (A₁ * A₂)
                calc (c ^ e₁ * A₁) * (c ^ e₂ * A₂)
                    = (c ^ e₁ * c ^ e₂) * (A₁ * A₂) := by ring
                  _ = c ^ (3 - (2 * (g : ℤ) + ((n + 1 : ℕ) : ℤ))) * (A₁ * A₂) := by
                    rw [← zpow_add₀ hc, hexp]
            rw [hhandle, hsplit, ← mul_add]
            have hc_pow : c ^ (2 - (2 * (g : ℤ) + ((n + 1 : ℕ) : ℤ))) =
                c⁻¹ * c ^ (3 - (2 * (g : ℤ) + ((n + 1 : ℕ) : ℤ))) := by
              rw [← zpow_neg_one, ← zpow_add₀ hc]; congr 1; omega
            rw [hc_pow]; ring
          simp_rw [hrec_scale]
          exact TauCeti.Contour.residue_const_mul _

/-- **Euler scaling homogeneity of free energies**: for $g \ge 2$,
$F_g(x, c\,y) = c^{2 - 2g} F_g(x, y)$. -/
theorem eynardOrantinFreeEnergy_scaleFiber (S : LocalSpectralCurve) {c : ℂ} (hc : c ≠ 0)
    {g : ℕ} (hg : 2 ≤ g) :
    eynardOrantinFreeEnergy (S.scaleFiber c hc) g =
      c ^ (2 - 2 * (g : ℤ)) * eynardOrantinFreeEnergy S g := by
  rw [eynardOrantinFreeEnergy, eynardOrantinFreeEnergy, ite_eq_left hg, ite_eq_left hg,
    show (S.scaleFiber c hc).ramPoints = S.ramPoints from rfl,
    show (S.scaleFiber c hc).primitivePhi = (fun z ↦ c * S.primitivePhi z) from rfl]
  have hne : (g, 1) ≠ (0, 1) := fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, _⟩; omega
  have hterm : ∀ a ∈ S.ramPoints,
      TauCeti.Contour.residue (fun z ↦ c * S.primitivePhi z *
          eynardOrantinCorrelator (S.scaleFiber c hc) g 1 ![z]) a =
        c ^ (2 - 2 * (g : ℤ)) * TauCeti.Contour.residue
          (fun z ↦ S.primitivePhi z * eynardOrantinCorrelator S g 1 ![z]) a := by
    intro a _
    have hfun : (fun z ↦ c * S.primitivePhi z *
          eynardOrantinCorrelator (S.scaleFiber c hc) g 1 ![z]) =
        fun z ↦ c ^ (2 - 2 * (g : ℤ)) *
          (S.primitivePhi z * eynardOrantinCorrelator S g 1 ![z]) := by
      ext z
      rw [eynardOrantinCorrelator_scaleFiber S hc le_rfl hne ![z]]
      have hexp : (1 : ℤ) + (2 - (2 * (g : ℤ) + 1)) = 2 - 2 * (g : ℤ) := by omega
      calc c * S.primitivePhi z * (c ^ (2 - (2 * (g : ℤ) + (1 : ℤ))) *
              eynardOrantinCorrelator S g 1 ![z])
          = (c ^ (1 : ℤ) * c ^ (2 - (2 * (g : ℤ) + 1))) *
              (S.primitivePhi z * eynardOrantinCorrelator S g 1 ![z]) := by rw [zpow_one]; ring
        _ = _ := by rw [← zpow_add₀ hc, hexp]
    rw [hfun, TauCeti.Contour.residue_const_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_left_comm]

/-- **Uniqueness of higher-order Eynard–Orantin correlators** from the spectral-curve data
`(ramPoints, x, y, deckInv, bergman)`: any two `LocalSpectralCurve`s sharing those fields
produce identical correlators away from `ramPoints`. -/
theorem eynardOrantinCorrelator_congr_of_data {S₁ S₂ : LocalSpectralCurve}
    (hram : S₁.ramPoints = S₂.ramPoints) (hx : S₁.x = S₂.x) (hy : S₁.y = S₂.y)
    (hσ : ∀ a ∈ S₁.ramPoints, S₁.deckInv a =ᶠ[𝓝 a] S₂.deckInv a)
    (hB : S₁.bergman = S₂.bergman) {g m : ℕ} {zs : Fin m → ℂ}
    (hzs : ∀ hm : 1 ≤ m, (g, m) ≠ (0, 1) → zs ⟨0, hm⟩ ∉ S₁.ramPoints) :
    eynardOrantinCorrelator S₁ g m zs = eynardOrantinCorrelator S₂ g m zs := by
  suffices hall : ∀ N g m, 2 * g + m = N → ∀ zs : Fin m → ℂ,
      (∀ hm : 1 ≤ m, (g, m) ≠ (0, 1) → zs ⟨0, hm⟩ ∉ S₁.ramPoints) →
      eynardOrantinCorrelator S₁ g m zs = eynardOrantinCorrelator S₂ g m zs from
    hall (2 * g + m) g m rfl zs hzs
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro g m hN ws hws
    rcases m with _ | n
    · simp
    · by_cases h00 : g = 0 ∧ n = 0
      · rcases h00 with ⟨rfl, rfl⟩; simp [hx, hy]
      · by_cases h01 : g = 0 ∧ n = 1
        · rcases h01 with ⟨rfl, rfl⟩; simp [hB]
        · have hstab : 2 ≤ 2 * g + n := by omega
          have hw0 : ws 0 ∉ S₁.ramPoints := hws (by omega) fun h ↦ by
            rcases Prod.mk.inj h with ⟨rfl, hn⟩; exact h00 ⟨rfl, by omega⟩
          rw [← Fin.cons_self_tail ws, eynardOrantinCorrelator_stable S₁ hstab,
            eynardOrantinCorrelator_stable S₂ hstab, ← hram]
          refine Finset.sum_congr rfl fun a ha₁ ↦ TauCeti.Contour.residue_congr_nhdsNE ?_
          have ha₂ : a ∈ S₂.ramPoints := hram ▸ ha₁
          have hBI := LocalSpectralCurve.bergmanInt_eventuallyEq_of_eq ha₁ ha₂
            (fun (h : ws 0 = a) ↦ hw0 (h ▸ ha₁)) (hσ a ha₁) (by rw [hB])
          have hK : S₁.recursionKernel a (ws 0) =ᶠ[𝓝 a] S₂.recursionKernel a (ws 0) := by
            filter_upwards [hBI, hσ a ha₁] with z hbz hσz
            dsimp only [LocalSpectralCurve.recursionKernel, LocalSpectralCurve.kernelDenom]
            rw [hbz, hx, hy, hσz]
          have hnot_ram : ∀ᶠ z in 𝓝[≠] a, z ∉ S₁.ramPoints := by
            have hopen : IsOpen ((S₁.ramPoints.erase a : Set ℂ)ᶜ) :=
              (S₁.ramPoints.erase a).finite_toSet.isClosed.isOpen_compl
            filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (by simp)),
              self_mem_nhdsWithin] with z hz hzne hz_in
            exact hz (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzne, hz_in⟩))
          have hσ_ne : ∀ᶠ z in 𝓝[≠] a, S₁.deckInv a z ≠ a := by
            filter_upwards [nhdsWithin_le_nhds (S₁.deckInv_involutive a ha₁),
              self_mem_nhdsWithin] with z hinv hzne hza
            exact hzne (calc z = S₁.deckInv a (S₁.deckInv a z) := hinv.symm
              _ = S₁.deckInv a a := by rw [hza]
              _ = a := S₁.deckInv_fixed a ha₁)
          have ht0 : Tendsto (S₁.deckInv a) (𝓝 a) (𝓝 a) := by
            simpa [S₁.deckInv_fixed a ha₁] using (S₁.analyticAt_deckInv a ha₁).continuousAt.tendsto
          have hσ_not_ram : ∀ᶠ z in 𝓝[≠] a, S₁.deckInv a z ∉ S₁.ramPoints :=
            (tendsto_nhdsWithin_iff.mpr ⟨ht0.mono_left nhdsWithin_le_nhds, hσ_ne⟩).eventually
              hnot_ram
          filter_upwards [nhdsWithin_le_nhds hK, nhdsWithin_le_nhds (hσ a ha₁),
            nhdsWithin_le_nhds (hσ a ha₁).deriv, hnot_ram, hσ_not_ram] with
              z hKz hσz hdσz hzram hσram
          rw [hKz]; congr 1; dsimp only [eynardOrantinRecOp]; rw [hσz, hdσz]
          congr 1; congr 1
          · split_ifs with hg1
            · exact ih (2 * (g - 1) + (n + 2)) (by omega) (g - 1) (n + 2) rfl _
                fun _ _ ↦ by simpa using hzram
            · rfl
          · refine Finset.sum_congr rfl fun g₁ hg₁ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
            split_ifs with hex
            · rfl
            · obtain ⟨_, _, hlt1, hlt2⟩ := split_rank_bounds hg₁ hex hstab
              rw [ih (2 * g₁ + (J.card + 1)) (by omega) g₁ (J.card + 1) rfl _
                  (fun _ _ ↦ by simpa using hzram),
                ih (2 * (g - g₁) + ((Finset.univ \ J).card + 1)) (by omega) (g - g₁)
                  ((Finset.univ \ J).card + 1) rfl _
                  (fun _ _ ↦ by simpa [hσz] using hσram)]

end TopologicalRecursion

/-! ### 3. Universal Genus-Zero Three-Point Rauch Formula, $S_3$ Symmetry, and Dilaton Vanishing -/

section ZeroThreeAndDilaton

private lemma correlator_singleton_eval (S : LocalSpectralCurve) (w : ℂ) {n : ℕ}
    (zs : Fin n → ℂ) {J : Finset (Fin n)} (k : Fin n) (hJ : J = {k}) :
    eynardOrantinCorrelator S 0 (J.card + 1) (Fin.cons w (zs ∘ J.orderEmbOfFin rfl)) =
      S.bergman w (zs k) := by
  subst hJ
  have hcard : ({k} : Finset (Fin n)).card = 1 := Finset.card_singleton k
  have he0 : ∀ i : Fin ({k} : Finset (Fin n)).card,
      ({k} : Finset (Fin n)).orderEmbOfFin rfl i = k := fun i ↦
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {k} rfl i)
  generalize ({k} : Finset (Fin n)).orderEmbOfFin rfl = emb at he0 ⊢
  revert emb he0
  rw [hcard]
  intro emb he0
  rw [eynardOrantinCorrelator_zero_two]
  simp [Function.comp_apply, he0]

private lemma finset_univ_fin2_subsets :
    (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by
  ext J
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
  · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
  · left; ext x; fin_cases x <;> simp [h0, h1]

private lemma eynardOrantinRecOp_zero_two (S : LocalSpectralCurve) (a z z₁ z₂ : ℂ) :
    eynardOrantinRecOp S (eynardOrantinCorrelator S) 0 2 a z ![z₁, z₂] =
      (S.bergman z z₁ * S.bergman (S.deckInv a z) z₂ +
        S.bergman z z₂ * S.bergman (S.deckInv a z) z₁) * deriv (S.deckInv a) z := by
  dsimp only [eynardOrantinRecOp]
  rw [ite_eq_right (by omega), zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
  congr 1
  rw [finset_univ_fin2_subsets]
  have h01_ne : ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {1} := by decide
  have h0u_ne : ({(0 : Fin 2)} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h1u_ne : ({(1 : Fin 2)} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have he0_ne : (∅ : Finset (Fin 2)) ≠ {0} := by decide
  have he1_ne : (∅ : Finset (Fin 2)) ≠ {1} := by decide
  have heu_ne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  rw [Finset.sum_insert (by simp [he0_ne, he1_ne, heu_ne]),
    Finset.sum_insert (by simp [h01_ne, h0u_ne]),
    Finset.sum_insert (by simp [h1u_ne]), Finset.sum_singleton]
  simp only [true_and, and_self, true_or, or_true, ↓reduceIte, zero_add, add_zero,
    he0_ne.symm, he1_ne.symm, h0u_ne, h1u_ne, or_self]
  have hs0 : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by ext x; fin_cases x <;> decide
  have hs1 : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by ext x; fin_cases x <;> decide
  rw [correlator_singleton_eval S z ![z₁, z₂] 0 rfl,
    correlator_singleton_eval S (S.deckInv a z) ![z₁, z₂] 1 hs0,
    correlator_singleton_eval S z ![z₁, z₂] 1 rfl,
    correlator_singleton_eval S (S.deckInv a z) ![z₁, z₂] 0 hs1]
  rfl

/-- **Universal genus-zero three-point Rauch residue formula**: away from $\mathcal{R}$,
$W_{0, 3}(z_0, z_1, z_2) = -\sum_{a \in \mathcal{R}} B(z_0, a) B(z_1, a) B(z_2, a) /
(x''(a) y'(a))$. -/
theorem eynardOrantinCorrelator_zero_three (S : LocalSpectralCurve) {z₀ z₁ z₂ : ℂ}
    (hz₀ : z₀ ∉ S.ramPoints) (hz₁ : z₁ ∉ S.ramPoints) (hz₂ : z₂ ∉ S.ramPoints) :
    eynardOrantinCorrelator S 0 3 ![z₀, z₁, z₂] =
      -∑ a ∈ S.ramPoints,
        S.bergman z₀ a * S.bergman z₁ a * S.bergman z₂ a /
          (iteratedDeriv 2 S.x a * deriv S.y a) := by
  rw [show (![z₀, z₁, z₂] : Fin 3 → ℂ) = Fin.cons z₀ ![z₁, z₂] from rfl,
    eynardOrantinCorrelator_stable S (by omega : 2 ≤ 2 * 0 + 2), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hz₀a : z₀ ≠ a := fun h ↦ hz₀ (h ▸ ha)
  have hz₁a : z₁ ≠ a := fun h ↦ hz₁ (h ▸ ha)
  have hz₂a : z₂ ≠ a := fun h ↦ hz₂ (h ▸ ha)
  let q : ℂ → ℂ := fun z ↦
    (S.bergman z z₁ * S.bergman (S.deckInv a z) z₂ +
      S.bergman z z₂ * S.bergman (S.deckInv a z) z₁) * deriv (S.deckInv a) z
  let g : ℂ → ℂ := fun z ↦ S.bergmanInt a z₀ z * q z
  have hq_an : AnalyticAt ℂ q a :=
    (((S.analyticAt_bergman_left ha hz₁a).mul (S.analyticAt_bergman_deckInv ha hz₂a)).add
      ((S.analyticAt_bergman_left ha hz₂a).mul (S.analyticAt_bergman_deckInv ha hz₁a))).mul
      (analyticAt_deriv_of_analyticAt (S.analyticAt_deckInv a ha))
  have hg_an : AnalyticAt ℂ g a := (S.analyticAt_bergmanInt a ha z₀ hz₀a).mul hq_an
  have hg0 : g a = 0 := by simp [g, S.bergmanInt_self a ha z₀]
  have hqa : q a = -(2 * S.bergman z₁ a * S.bergman z₂ a) := by
    simp only [q, S.deckInv_fixed a ha, S.deriv_deckInv_self a ha, S.bergman_symm a z₁,
      S.bergman_symm a z₂]; ring
  have hdg : deriv g a = -(4 * S.bergman z₀ a * S.bergman z₁ a * S.bergman z₂ a) := by
    have hd := (S.analyticAt_bergmanInt a ha z₀ hz₀a).differentiableAt.hasDerivAt.mul
      hq_an.differentiableAt.hasDerivAt
    change deriv (S.bergmanInt a z₀ * q) a = _
    rw [hd.deriv, S.bergmanInt_self a ha z₀, zero_mul, add_zero,
      S.deriv_bergmanInt_self ha hz₀a, hqa]; ring
  have hfun : (fun z ↦ S.recursionKernel a z₀ z *
      eynardOrantinRecOp S (eynardOrantinCorrelator S) 0 2 a z ![z₁, z₂]) =
      fun z ↦ g z / S.kernelDenom a z := by
    ext z
    rw [eynardOrantinRecOp_zero_two, LocalSpectralCurve.recursionKernel, div_mul_eq_mul_div]
  rw [hfun, TauCeti.Contour.residue_div_of_double_zero hg_an (S.analyticAt_kernelDenom ha)
    (S.kernelDenom_self ha) (S.deriv_kernelDenom_self ha)
    (S.iteratedDeriv_two_kernelDenom_ne_zero ha),
    hg0, hdg, S.iteratedDeriv_two_kernelDenom_self ha]
  have hx2 : iteratedDeriv 2 S.x a ≠ 0 := S.iteratedDeriv_two_x_ne_zero a ha
  have hy1 : deriv S.y a ≠ 0 := S.deriv_y_ne_zero a ha
  field_simp [hx2, hy1]; ring

/-- **Full $S_3$ permutation symmetry** of the genus-zero three-point correlator away from
$\mathcal{R}$. -/
theorem eynardOrantinCorrelator_zero_three_perm (S : LocalSpectralCurve) {zs : Fin 3 → ℂ}
    (hzs : ∀ i : Fin 3, zs i ∉ S.ramPoints) (π : Equiv.Perm (Fin 3)) :
    eynardOrantinCorrelator S 0 3 (zs ∘ π) = eynardOrantinCorrelator S 0 3 zs := by
  have hvec : ∀ ws : Fin 3 → ℂ, ws = ![ws 0, ws 1, ws 2] := fun ws ↦ by
    ext i; fin_cases i <;> rfl
  have hprod : ∀ ws : Fin 3 → ℂ, (∀ i, ws i ∉ S.ramPoints) →
      eynardOrantinCorrelator S 0 3 ws =
        -∑ a ∈ S.ramPoints, (∏ i : Fin 3, S.bergman (ws i) a) /
          (iteratedDeriv 2 S.x a * deriv S.y a) := by
    intro ws hws
    rw [hvec ws, eynardOrantinCorrelator_zero_three S (hws 0) (hws 1) (hws 2)]
    simp [Fin.prod_univ_three, mul_assoc]
  rw [hprod (zs ∘ π) (fun i ↦ hzs (π i)), hprod zs hzs]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show (∏ i : Fin 3, S.bergman ((zs ∘ π) i) a) = ∏ i : Fin 3, S.bergman (zs i) a from
    Equiv.prod_comp π (fun i ↦ S.bergman (zs i) a)]

/-- **Normalized diagonal double-pole predicate** for $B(z, a)$ at ramification points. -/
@[expose] def HasNormalizedBergmanPoles (S : LocalSpectralCurve) : Prop :=
  ∀ a ∈ S.ramPoints, ∃ reg : ℂ → ℂ, AnalyticAt ℂ reg a ∧
    (fun z ↦ S.bergman z a) =ᶠ[𝓝[≠] a] fun z ↦ 1 / (z - a) ^ 2 + reg z

private lemma residue_primitivePhi_mul_bergman_eq_zero (S : LocalSpectralCurve)
    (hB : HasNormalizedBergmanPoles S) {a b : ℂ} (ha : a ∈ S.ramPoints) (hb : b ∈ S.ramPoints) :
    TauCeti.Contour.residue (fun z ↦ S.primitivePhi z * S.bergman z b) a = 0 := by
  by_cases hab : a = b
  · subst hab
    obtain ⟨reg, hreg_an, hreg_eq⟩ := hB a ha
    let G : ℂ → ℂ := fun z ↦ S.primitivePhi z + (z - a) ^ 2 * (S.primitivePhi z * reg z)
    have hG_an : AnalyticAt ℂ G a :=
      (S.analyticAt_primitivePhi a ha).add (((analyticAt_id.sub analyticAt_const).pow 2).mul
        ((S.analyticAt_primitivePhi a ha).mul hreg_an))
    have hEq : (fun z ↦ (z - a) ^ 2 • (S.primitivePhi z * S.bergman z a)) =ᶠ[𝓝[≠] a] G := by
      filter_upwards [hreg_eq, self_mem_nhdsWithin] with z hz hzne
      have hsub : z - a ≠ 0 := sub_ne_zero.mpr hzne
      dsimp only [G]
      rw [smul_eq_mul, hz]; field_simp [hsub]
    rw [TauCeti.Contour.residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul (by decide : 1 ≤ 2)
      hG_an hEq, show (2 - 1 : ℕ) = 1 from rfl, Nat.factorial_one, Nat.cast_one, inv_one,
      one_smul, iteratedDeriv_one]
    let u : ℂ → ℂ := fun z ↦ (z - a) ^ 2
    let v : ℂ → ℂ := fun z ↦ S.primitivePhi z * reg z
    have hu : HasDerivAt u 0 a := by
      have h0 := ((hasDerivAt_id a).sub_const a).pow 2
      exact (show HasDerivAt u _ a from h0).congr_deriv (by dsimp; ring)
    have hv : DifferentiableAt ℂ v a :=
      ((S.analyticAt_primitivePhi a ha).mul hreg_an).differentiableAt
    have hdG := (S.analyticAt_primitivePhi a ha).differentiableAt.hasDerivAt.add
      (hu.mul hv.hasDerivAt)
    change deriv (S.primitivePhi + u * v) a = 0
    rw [hdG.deriv, S.deriv_primitivePhi_eq_zero ha]; simp [u]
  · exact TauCeti.Contour.residue_eq_zero_of_analyticAt
      ((S.analyticAt_primitivePhi a ha).mul (S.analyticAt_bergman_left ha (Ne.symm hab)))

/-- **Universal $(0, 3) \to (0, 2)$ dilaton residue identity** on any normalized
`LocalSpectralCurve`. -/
theorem dilaton_residue_zero_three (S : LocalSpectralCurve) (hB : HasNormalizedBergmanPoles S)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ S.ramPoints) (hz₂ : z₂ ∉ S.ramPoints) :
    -(∑ a ∈ S.ramPoints, TauCeti.Contour.residue
        (fun z ↦ S.primitivePhi z * eynardOrantinCorrelator S 0 3 ![z, z₁, z₂]) a) =
      ((2 * (0 : ℂ) - 2 + 2) * eynardOrantinCorrelator S 0 2 ![z₁, z₂]) := by
  have hrhs : (2 * (0 : ℂ) - 2 + 2) * eynardOrantinCorrelator S 0 2 ![z₁, z₂] = 0 := by ring
  rw [hrhs, neg_eq_zero]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have hopen : IsOpen ((S.ramPoints.erase a : Set ℂ)ᶜ) :=
    (S.ramPoints.erase a).finite_toSet.isClosed.isOpen_compl
  have ha_mem : a ∈ ((S.ramPoints.erase a : Set ℂ)ᶜ) := by simp
  have hnot_ram : ∀ᶠ z in 𝓝[≠] a, z ∉ S.ramPoints := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ha_mem),
      self_mem_nhdsWithin] with z hz hzne hz_in
    exact hz (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzne, hz_in⟩))
  let F : ℂ → ℂ → ℂ := fun b z ↦
    (-(S.bergman z₁ b * S.bergman z₂ b / (iteratedDeriv 2 S.x b * deriv S.y b))) *
      (S.primitivePhi z * S.bergman z b)
  have hcongr : (fun z ↦ S.primitivePhi z * eynardOrantinCorrelator S 0 3 ![z, z₁, z₂]) =ᶠ[𝓝[≠] a]
      ∑ b ∈ S.ramPoints, F b := by
    filter_upwards [hnot_ram] with z hz
    rw [Finset.sum_apply, eynardOrantinCorrelator_zero_three S hz hz₁ hz₂, mul_neg,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [F]; ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr]
  have hmero : ∀ b ∈ S.ramPoints, MeromorphicAt (F b) a := by
    intro b hb
    refine AnalyticAt.meromorphicAt analyticAt_const |>.mul
      ((S.analyticAt_primitivePhi a ha).meromorphicAt.mul ?_)
    by_cases hab : a = b
    · subst hab
      obtain ⟨reg, hreg_an, hreg_eq⟩ := hB a ha
      have hm := (PaperLib.Complex.SpectralCurve.meromorphicAt_bergmanKernel_left a a).add
        hreg_an.meromorphicAt
      have hbk : ((fun z ↦ PaperLib.Complex.SpectralCurve.bergmanKernel z a) + reg) =ᶠ[𝓝[≠] a]
          fun z ↦ 1 / (z - a) ^ 2 + reg z :=
        Eventually.of_forall fun z ↦ by simp [PaperLib.Complex.SpectralCurve.bergmanKernel_def]
      exact hm.congr (hbk.trans hreg_eq.symm)
    · exact (S.analyticAt_bergman_left ha (Ne.symm hab)).meromorphicAt
  rw [TauCeti.Contour.residue_sum S.ramPoints hmero]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  dsimp only [F]
  rw [TauCeti.Contour.residue_const_mul, residue_primitivePhi_mul_bergman_eq_zero S hB ha hb,
    mul_zero]

/-- **Main Symmetry and Dilaton Package (`eynard_orantin_symmetry_dilaton`)**. -/
theorem eynard_orantin_symmetry_dilaton (S : LocalSpectralCurve)
    (hB : HasNormalizedBergmanPoles S) :
    (∀ z₁ z₂ : ℂ,
      eynardOrantinCorrelator S 0 2 ![z₁, z₂] = eynardOrantinCorrelator S 0 2 ![z₂, z₁]) ∧
    (∀ {z₀ z₁ z₂ : ℂ}, z₀ ∉ S.ramPoints → z₁ ∉ S.ramPoints → z₂ ∉ S.ramPoints →
      eynardOrantinCorrelator S 0 3 ![z₀, z₁, z₂] =
        -∑ a ∈ S.ramPoints, S.bergman z₀ a * S.bergman z₁ a * S.bergman z₂ a /
          (iteratedDeriv 2 S.x a * deriv S.y a)) ∧
    (∀ {zs : Fin 3 → ℂ}, (∀ i : Fin 3, zs i ∉ S.ramPoints) → ∀ π : Equiv.Perm (Fin 3),
      eynardOrantinCorrelator S 0 3 (zs ∘ π) = eynardOrantinCorrelator S 0 3 zs) ∧
    (∀ {z₁ z₂ : ℂ}, z₁ ∉ S.ramPoints → z₂ ∉ S.ramPoints →
      -(∑ a ∈ S.ramPoints, TauCeti.Contour.residue
          (fun z ↦ S.primitivePhi z * eynardOrantinCorrelator S 0 3 ![z, z₁, z₂]) a) =
        (2 * (0 : ℂ) - 2 + 2) * eynardOrantinCorrelator S 0 2 ![z₁, z₂]) :=
  ⟨eynardOrantinCorrelator_zero_two_symm S,
    fun hz₀ hz₁ hz₂ ↦ eynardOrantinCorrelator_zero_three S hz₀ hz₁ hz₂,
    fun hzs π ↦ eynardOrantinCorrelator_zero_three_perm S hzs π,
    fun hz₁ hz₂ ↦ dilaton_residue_zero_three S hB hz₁ hz₂⟩

end ZeroThreeAndDilaton

/-! ### 4. The Airy Spectral Curve and Low-Degree Correlators -/

section AiryCurve

/-- **The Airy spectral curve** $x(z) = \frac{1}{2} z^2$, $y(z) = -z$ ($y^2 = 2x$), with
$\mathcal{R} = \{0\}$, $\sigma_0(z) = -z$, $B(z_1, z_2) = (z_1 - z_2)^{-2}$,
$I_B(0, z_0, z) = (z_0 - z)^{-1} - (z_0 + z)^{-1}$, and $\Phi(z) = -\frac{1}{3} z^3$. -/
@[expose] def airySpectralCurve : LocalSpectralCurve where
  ramPoints := {0}
  x z := z ^ 2 / 2
  y z := -z
  deckInv _ z := -z
  bergman := PaperLib.Complex.SpectralCurve.bergmanKernel
  bergmanInt _ z₀ z := 1 / (z₀ - z) - 1 / (z₀ + z)
  primitivePhi z := -(z ^ 3 / 3)
  analyticAt_x _ _ := (analyticAt_id.pow 2).div analyticAt_const two_ne_zero
  analyticAt_y _ _ := analyticAt_id.neg
  deriv_x_eq_zero a ha := by
    rw [Finset.mem_singleton.mp ha]; simp
  iteratedDeriv_two_x_ne_zero a ha := by
    rw [Finset.mem_singleton.mp ha, iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
    norm_num
  deriv_y_ne_zero a _ := by
    rw [(hasDerivAt_neg a).deriv]; norm_num
  analyticAt_deckInv _ _ := analyticAt_id.neg
  deckInv_fixed a ha := by rw [Finset.mem_singleton.mp ha, neg_zero]
  deriv_deckInv_self a _ := (hasDerivAt_neg a).deriv
  x_comp_deckInv _ _ := Eventually.of_forall fun _ ↦ by dsimp; ring
  deckInv_involutive _ _ := Eventually.of_forall fun z ↦ neg_neg z
  bergman_symm := PaperLib.Complex.SpectralCurve.bergmanKernel_comm
  analyticAt_bergman_right a ha z₀ hz₀ := by
    rw [Finset.mem_singleton.mp ha] at hz₀ ⊢
    exact PaperLib.Complex.SpectralCurve.analyticAt_bergmanKernel_right hz₀
  analyticAt_bergmanInt a ha z₀ hz₀ := by
    rw [Finset.mem_singleton.mp ha] at hz₀ ⊢
    exact (analyticAt_const.div (analyticAt_const.sub analyticAt_id) (by simpa using hz₀)).sub
      (analyticAt_const.div (analyticAt_const.add analyticAt_id) (by simpa using hz₀))
  bergmanInt_self a ha z₀ := by rw [Finset.mem_singleton.mp ha]; simp
  deriv_bergmanInt a ha z₀ hz₀ := by
    rw [Finset.mem_singleton.mp ha] at hz₀ ⊢
    have hsub_ne : ∀ᶠ z in 𝓝 (0 : ℂ), z₀ - z ≠ 0 :=
      (continuousAt_const.sub continuousAt_id).eventually_ne (by simpa using hz₀)
    have hadd_ne : ∀ᶠ z in 𝓝 (0 : ℂ), z₀ + z ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by simpa using hz₀)
    filter_upwards [hsub_ne, hadd_ne] with z hsub hadd
    have hsub_d : HasDerivAt (fun w : ℂ ↦ z₀ - w) (-1) z :=
      ((hasDerivAt_const z z₀).sub (hasDerivAt_id z)).congr_deriv (by ring)
    have hadd_d : HasDerivAt (fun w : ℂ ↦ z₀ + w) 1 z :=
      ((hasDerivAt_const z z₀).add (hasDerivAt_id z)).congr_deriv (by ring)
    have hd := (hsub_d.inv hsub).sub (hadd_d.inv hadd)
    have hfun : (fun w : ℂ ↦ 1 / (z₀ - w) - 1 / (z₀ + w)) =
        ((fun w : ℂ ↦ z₀ - w)⁻¹ - (fun w : ℂ ↦ z₀ + w)⁻¹) := by ext w; simp [one_div]
    have hneg_d : deriv (fun w : ℂ ↦ -w) z = -1 := (hasDerivAt_neg z).deriv
    rw [hfun, hd.deriv, hneg_d, PaperLib.Complex.SpectralCurve.bergmanKernel_def,
      PaperLib.Complex.SpectralCurve.bergmanKernel_def]
    simp only [sub_neg_eq_add]
    ring
  analyticAt_primitivePhi _ _ := ((analyticAt_id.pow 3).div analyticAt_const (by norm_num)).neg
  deriv_primitivePhi _ _ := Eventually.of_forall fun z ↦ by
    have hx : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z :=
      ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring)
    have hp : HasDerivAt (fun w : ℂ ↦ -(w ^ 3 / 3)) (-z ^ 2) z :=
      (((hasDerivAt_pow 3 z).div_const 3).neg).congr_deriv (by ring)
    rw [hp.deriv, hx.deriv]; ring

/-- `airySpectralCurve` has normalized diagonal Bergman poles ($reg \equiv 0$). -/
theorem hasNormalizedBergmanPoles_airySpectralCurve :
    HasNormalizedBergmanPoles airySpectralCurve := by
  intro a ha
  rw [show a = 0 from Finset.mem_singleton.mp ha]
  refine ⟨fun _ ↦ 0, analyticAt_const, Eventually.of_forall fun z ↦ ?_⟩
  simp [airySpectralCurve, PaperLib.Complex.SpectralCurve.bergmanKernel_def]

private lemma deriv_airy_x : deriv airySpectralCurve.x = id := by
  ext z
  have hx : HasDerivAt airySpectralCurve.x z z :=
    ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring)
  exact hx.deriv

private lemma iteratedDeriv_two_airy_x_zero : iteratedDeriv 2 airySpectralCurve.x 0 = 1 := by
  dsimp [airySpectralCurve]
  rw [iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]; norm_num

private lemma deriv_airy_y_zero : deriv airySpectralCurve.y 0 = -1 :=
  (hasDerivAt_neg (0 : ℂ)).deriv

private lemma airy_recursionKernel_apply {z₀ z : ℂ} (hz : z ≠ 0)
    (hsub : z₀ - z ≠ 0) (hadd : z₀ + z ≠ 0) :
    airySpectralCurve.recursionKernel 0 z₀ z = -(1 / (2 * z * (z₀ ^ 2 - z ^ 2))) := by
  dsimp only [LocalSpectralCurve.recursionKernel, LocalSpectralCurve.kernelDenom]
  rw [deriv_airy_x, id_eq]
  dsimp only [airySpectralCurve]
  have hden : z₀ ^ 2 - z ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero hadd hsub
  field_simp [hz, hsub, hadd, hden]; ring

/-- **Genus-$0$ $3$-point Airy correlator**: for $z_0, z_1, z_2 \neq 0$,
$W_{0, 3}^{\mathrm{Airy}}(z_0, z_1, z_2) = \frac{1}{z_0^2 z_1^2 z_2^2}$. -/
theorem eynardOrantinCorrelator_airy_zero_three {z₀ z₁ z₂ : ℂ}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    eynardOrantinCorrelator airySpectralCurve 0 3 ![z₀, z₁, z₂] =
      1 / (z₀ ^ 2 * z₁ ^ 2 * z₂ ^ 2) := by
  have hm₀ : z₀ ∉ airySpectralCurve.ramPoints := by simp [airySpectralCurve, hz₀]
  have hm₁ : z₁ ∉ airySpectralCurve.ramPoints := by simp [airySpectralCurve, hz₁]
  have hm₂ : z₂ ∉ airySpectralCurve.ramPoints := by simp [airySpectralCurve, hz₂]
  rw [eynardOrantinCorrelator_zero_three airySpectralCurve hm₀ hm₁ hm₂]
  change -(∑ a ∈ ({0} : Finset ℂ), _) = _
  rw [Finset.sum_singleton, iteratedDeriv_two_airy_x_zero, deriv_airy_y_zero]
  dsimp only [airySpectralCurve]
  rw [PaperLib.Complex.SpectralCurve.bergmanKernel_def,
    PaperLib.Complex.SpectralCurve.bergmanKernel_def,
    PaperLib.Complex.SpectralCurve.bergmanKernel_def]
  field_simp [hz₀, hz₁, hz₂]; ring

/-- **Genus-$1$ $1$-point Airy correlator**: for $z_0 \neq 0$,
$W_{1, 1}^{\mathrm{Airy}}(z_0) = \frac{1}{8\,z_0^4} = \frac{1}{24} \cdot \frac{3}{z_0^4}$. -/
theorem eynardOrantinCorrelator_airy_one_one {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    eynardOrantinCorrelator airySpectralCurve 1 1 ![z₀] = 1 / (8 * z₀ ^ 4) := by
  rw [show (![z₀] : Fin 1 → ℂ) = Fin.cons z₀ ![] from rfl,
    eynardOrantinCorrelator_stable airySpectralCurve (by omega : 2 ≤ 2 * 1 + 0)]
  change ∑ a ∈ ({0} : Finset ℂ), _ = _
  rw [Finset.sum_singleton]
  let G : ℂ → ℂ := fun z ↦ 1 / (8 * (z₀ ^ 2 - z ^ 2))
  have hden0 : 8 * (z₀ ^ 2 - (0 : ℂ) ^ 2) ≠ 0 := by simp [hz₀]
  have hG_an : AnalyticAt ℂ G 0 :=
    analyticAt_const.div (analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.pow 2))) hden0
  have hrec10 : ∀ z : ℂ, z ≠ 0 →
      eynardOrantinRecOp airySpectralCurve (eynardOrantinCorrelator airySpectralCurve) 1 0 0 z ![] =
        -(1 / (4 * z ^ 2)) := by
    intro z hz
    dsimp only [eynardOrantinRecOp]
    have huniv0 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext J; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty J
    rw [ite_eq_left le_rfl, Finset.range_add_one, Finset.range_one,
      Finset.sum_insert (by simp), Finset.sum_singleton, huniv0, Finset.sum_singleton,
      Finset.sum_singleton]
    have hemp_univ : (∅ : Finset (Fin 0)) = Finset.univ := by ext x; exact x.elim0
    simp only [hemp_univ, and_self, true_or, or_true, ↓reduceIte, add_zero, Nat.sub_self]
    have hd_inv : deriv (airySpectralCurve.deckInv 0) z = -1 := (hasDerivAt_neg z).deriv
    rw [eynardOrantinCorrelator_zero_two, hd_inv]
    dsimp only [airySpectralCurve]
    rw [PaperLib.Complex.SpectralCurve.bergmanKernel_def, Fin.cons_zero, Fin.cons_one,
      Fin.cons_zero]
    field_simp [hz]; ring
  have hEq : (fun z ↦ (z - 0) ^ 3 •
      (airySpectralCurve.recursionKernel 0 z₀ z *
        eynardOrantinRecOp airySpectralCurve (eynardOrantinCorrelator airySpectralCurve)
          1 0 0 z ![])) =ᶠ[𝓝[≠] 0] G := by
    have hsub_ne : ∀ᶠ z in 𝓝 (0 : ℂ), z₀ - z ≠ 0 :=
      (continuousAt_const.sub continuousAt_id).eventually_ne (by simpa using hz₀)
    have hadd_ne : ∀ᶠ z in 𝓝 (0 : ℂ), z₀ + z ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by simpa using hz₀)
    filter_upwards [nhdsWithin_le_nhds hsub_ne, nhdsWithin_le_nhds hadd_ne,
      self_mem_nhdsWithin] with z hsub hadd hzne
    have hz0 : z ≠ 0 := hzne
    have hden : z₀ ^ 2 - z ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero hadd hsub
    rw [smul_eq_mul, sub_zero, airy_recursionKernel_apply hz0 hsub hadd, hrec10 z hz0]
    dsimp only [G]; field_simp [hz0, hden]; ring
  rw [TauCeti.Contour.residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul (by decide : 1 ≤ 3)
    hG_an hEq, show (3 - 1 : ℕ) = 2 from rfl, show (Nat.factorial 2 : ℂ) = 2 by norm_num,
    smul_eq_mul]
  let q : ℂ → ℂ := fun z ↦ 8 * (z₀ ^ 2 - z ^ 2)
  have hq_an : AnalyticAt ℂ q 0 :=
    analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.pow 2))
  have hGq_eq : (fun z ↦ G z * q z) =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hq_an.continuousAt.eventually_ne hden0] with z hqz
    exact div_mul_cancel₀ 1 hqz
  have hdq0 : deriv q 0 = 0 := by simp [q]
  have hd2q0 : iteratedDeriv 2 q 0 = -16 := by
    dsimp only [q]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_sub (by decide),
      iteratedDeriv_neg, iteratedDeriv_fun_pow_zero]
    norm_num
  have hprod2 : iteratedDeriv 2 (fun z ↦ G z * q z) 0 = 0 := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq 2 hGq_eq, iteratedDeriv_const]; norm_num
  rw [iteratedDeriv_two_mul_apply hG_an hq_an, hdq0, hd2q0] at hprod2
  have hG0 : G 0 = 1 / (8 * z₀ ^ 2) := by simp [G]
  have hq0 : q 0 = 8 * z₀ ^ 2 := by simp [q]
  rw [hG0, hq0] at hprod2
  have hd2G : iteratedDeriv 2 G 0 = 1 / (4 * z₀ ^ 4) := by
    field_simp [hz₀] at hprod2 ⊢
    linear_combination hprod2 / 16
  rw [hd2G]; field_simp [hz₀]; ring

private lemma even_bergman_pair_jet {c : ℂ} (hc : c ≠ 0) :
    let g : ℂ → ℂ := fun z ↦ 1 / (z - c) ^ 2 + 1 / (z + c) ^ 2
    AnalyticAt ℂ g 0 ∧ g 0 = 2 / c ^ 2 ∧ deriv g 0 = 0 ∧ iteratedDeriv 2 g 0 = 12 / c ^ 4 := by
  have r_jet : ∀ u : ℂ, u ≠ 0 →
      AnalyticAt ℂ (fun z ↦ 1 / (z - u) ^ 2) 0 ∧
        (1 / ((0 : ℂ) - u) ^ 2) = 1 / u ^ 2 ∧
        deriv (fun z ↦ 1 / (z - u) ^ 2) 0 = 2 / u ^ 3 ∧
        iteratedDeriv 2 (fun z ↦ 1 / (z - u) ^ 2) 0 = 6 / u ^ 4 := by
    intro u hu
    let r : ℂ → ℂ := fun z ↦ 1 / (z - u) ^ 2
    let s : ℂ → ℂ := fun z ↦ (z - u) ^ 2
    have hs0_ne : s 0 ≠ 0 := pow_ne_zero 2 (by simpa using hu)
    have hr_an : AnalyticAt ℂ r 0 :=
      analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2) hs0_ne
    have hs_an : AnalyticAt ℂ s 0 := (analyticAt_id.sub analyticAt_const).pow 2
    have hrs : (fun z ↦ r z * s z) =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hs_an.continuousAt.eventually_ne hs0_ne] with z hsz
      exact div_mul_cancel₀ 1 hsz
    have hr0 : r 0 = 1 / u ^ 2 := by dsimp [r]; ring
    have hs0 : s 0 = u ^ 2 := by dsimp [s]; ring
    have hds0 : deriv s 0 = -(2 * u) := by
      have hd := ((hasDerivAt_id (0 : ℂ)).sub_const u).pow 2
      exact (show HasDerivAt s _ 0 from hd).congr_deriv (by dsimp; ring) |>.deriv
    have hd2s0 : iteratedDeriv 2 s 0 = 2 := by
      have hd1 : deriv s = fun z ↦ 2 * (z - u) := by
        ext z
        have hd := ((hasDerivAt_id z).sub_const u).pow 2
        exact (show HasDerivAt s _ z from hd).congr_deriv (by dsimp; ring) |>.deriv
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact (((hasDerivAt_id (0 : ℂ)).sub_const u).const_mul 2).congr_deriv (by ring)
        |>.deriv
    have hdr0 : deriv r 0 = 2 / u ^ 3 := by
      have h1 : deriv (fun z ↦ r z * s z) 0 = 0 := by
        rw [Filter.EventuallyEq.deriv_eq hrs, deriv_const]
      change deriv (r * s) 0 = 0 at h1
      rw [(hr_an.differentiableAt.hasDerivAt.mul hs_an.differentiableAt.hasDerivAt).deriv,
        hr0, hs0, hds0] at h1
      field_simp [hu] at h1 ⊢; linear_combination h1
    have hd2r0 : iteratedDeriv 2 r 0 = 6 / u ^ 4 := by
      have h2 : iteratedDeriv 2 (fun z ↦ r z * s z) 0 = 0 := by
        rw [Filter.EventuallyEq.iteratedDeriv_eq 2 hrs, iteratedDeriv_const]; norm_num
      rw [iteratedDeriv_two_mul_apply hr_an hs_an, hr0, hs0, hdr0, hds0, hd2s0] at h2
      field_simp [hu] at h2 ⊢; linear_combination h2
    exact ⟨hr_an, hr0, hdr0, hd2r0⟩
  obtain ⟨h1_an, _, h1_d1, h1_d2⟩ := r_jet c hc
  obtain ⟨h2_an, _, h2_d1, h2_d2⟩ := r_jet (-c) (neg_ne_zero.mpr hc)
  have hrew : (fun z : ℂ ↦ 1 / (z + c) ^ 2) = fun z : ℂ ↦ 1 / (z - -c) ^ 2 := by
    ext z; rw [sub_neg_eq_add]
  refine ⟨h1_an.add (hrew ▸ h2_an), ?_, ?_, ?_⟩
  · dsimp; field_simp [hc]; ring
  · change deriv ((fun z ↦ 1 / (z - c) ^ 2) + (fun z ↦ 1 / (z + c) ^ 2)) 0 = 0
    simp only [hrew]
    rw [(h1_an.differentiableAt.hasDerivAt.add h2_an.differentiableAt.hasDerivAt).deriv,
      h1_d1, h2_d1]
    field_simp [hc]; ring
  · have hrew2 : (fun z : ℂ ↦ 1 / (z - c) ^ 2 + 1 / (z + c) ^ 2) =
        fun z : ℂ ↦ 1 / (z - c) ^ 2 + 1 / (z - -c) ^ 2 := by
      ext z; rw [sub_neg_eq_add]
    change iteratedDeriv 2 (fun z ↦ 1 / (z - c) ^ 2 + 1 / (z + c) ^ 2) 0 = _
    rw [hrew2, iteratedDeriv_fun_add (h1_an.contDiffAt (n := 2)) (h2_an.contDiffAt (n := 2)),
      h1_d2, h2_d2]
    field_simp [hc]; ring

private lemma finset_univ_fin3_subsets :
    (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, Finset.univ} := by
  ext J
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h0 : (0 : Fin 3) ∈ J <;> by_cases h1 : (1 : Fin 3) ∈ J <;>
    by_cases h2 : (2 : Fin 3) ∈ J
  · right; right; right; right; right; right; right; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · left; ext x; fin_cases x <;> simp [h0, h1, h2]

private lemma correlator_airy_pair_eval {w z₁ z₂ z₃ : ℂ} (hw : w ≠ 0)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) {J : Finset (Fin 3)}
    (i j : Fin 3) (hij : i < j) (hJ : J = {i, j}) :
    eynardOrantinCorrelator airySpectralCurve 0 (J.card + 1)
      (Fin.cons w (![z₁, z₂, z₃] ∘ J.orderEmbOfFin rfl)) =
      1 / (w ^ 2 * (![z₁, z₂, z₃] i) ^ 2 * (![z₁, z₂, z₃] j) ^ 2) := by
  subst hJ
  have hcard : ({i, j} : Finset (Fin 3)).card = 2 := Finset.card_pair hij.ne
  have hpos : 0 < ({i, j} : Finset (Fin 3)).card := by rw [hcard]; decide
  have he0 : ({i, j} : Finset (Fin 3)).orderEmbOfFin rfl ⟨0, hpos⟩ = i := by
    rw [Finset.orderEmbOfFin_zero rfl hpos]
    refine le_antisymm (Finset.min'_le _ i (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact le_rfl
    · exact hij.le
  have he1 : ({i, j} : Finset (Fin 3)).orderEmbOfFin rfl
      ⟨({i, j} : Finset (Fin 3)).card - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ = j := by
    rw [Finset.orderEmbOfFin_last rfl hpos]
    refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ j (by simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hij.le
    · exact le_rfl
  generalize ({i, j} : Finset (Fin 3)).orderEmbOfFin rfl = emb at he0 he1 ⊢
  revert hpos emb he0 he1
  rw [hcard]
  intro _ emb he0 he1
  have htuple : Fin.cons w (![z₁, z₂, z₃] ∘ emb) = ![w, ![z₁, z₂, z₃] i, ![z₁, z₂, z₃] j] := by
    ext ⟨m, hm⟩
    match m, hm with
    | 0, _ => rfl
    | 1, _ => exact congrArg (![z₁, z₂, z₃]) he0
    | 2, _ => exact congrArg (![z₁, z₂, z₃]) he1
    | _ + 3, hm => omega
  have hi_ne : ![z₁, z₂, z₃] i ≠ 0 := by fin_cases i <;> assumption
  have hj_ne : ![z₁, z₂, z₃] j ≠ 0 := by fin_cases j <;> assumption
  rw [htuple, eynardOrantinCorrelator_airy_zero_three hw hi_ne hj_ne]

private lemma airy_split_pair_eval {z z₁ z₂ z₃ : ℂ} (hz : z ≠ 0)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) :
    eynardOrantinRecOp airySpectralCurve (eynardOrantinCorrelator airySpectralCurve)
        0 3 0 z ![z₁, z₂, z₃] =
      -((1 / (z ^ 2 * z₂ ^ 2 * z₃ ^ 2)) * (1 / (z - z₁) ^ 2 + 1 / (z + z₁) ^ 2) +
        (1 / (z ^ 2 * z₁ ^ 2 * z₃ ^ 2)) * (1 / (z - z₂) ^ 2 + 1 / (z + z₂) ^ 2) +
        (1 / (z ^ 2 * z₁ ^ 2 * z₂ ^ 2)) * (1 / (z - z₃) ^ 2 + 1 / (z + z₃) ^ 2)) := by
  have hz_neg : -z ≠ 0 := neg_ne_zero.mpr hz
  dsimp only [eynardOrantinRecOp]
  have hd_inv : deriv (airySpectralCurve.deckInv 0) z = -1 := (hasDerivAt_neg z).deriv
  rw [ite_eq_right (by omega), zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    hd_inv, finset_univ_fin3_subsets]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hs0 : (Finset.univ : Finset (Fin 3)) \ {0} = {1, 2} := by ext x; fin_cases x <;> decide
  have hs1 : (Finset.univ : Finset (Fin 3)) \ {1} = {0, 2} := by ext x; fin_cases x <;> decide
  have hs2 : (Finset.univ : Finset (Fin 3)) \ {2} = {0, 1} := by ext x; fin_cases x <;> decide
  have hs01 : (Finset.univ : Finset (Fin 3)) \ {0, 1} = {2} := by ext x; fin_cases x <;> decide
  have hs02 : (Finset.univ : Finset (Fin 3)) \ {0, 2} = {1} := by ext x; fin_cases x <;> decide
  have hs12 : (Finset.univ : Finset (Fin 3)) \ {1, 2} = {0} := by ext x; fin_cases x <;> decide
  have ne_s0 : ({(0 : Fin 3)} : Finset (Fin 3)) ≠ ∅ ∧
      ({(0 : Fin 3)} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have ne_s1 : ({(1 : Fin 3)} : Finset (Fin 3)) ≠ ∅ ∧
      ({(1 : Fin 3)} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have ne_s2 : ({(2 : Fin 3)} : Finset (Fin 3)) ≠ ∅ ∧
      ({(2 : Fin 3)} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have ne_p01 : ({(0 : Fin 3), 1} : Finset (Fin 3)) ≠ ∅ ∧
      ({(0 : Fin 3), 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have ne_p02 : ({(0 : Fin 3), 2} : Finset (Fin 3)) ≠ ∅ ∧
      ({(0 : Fin 3), 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have ne_p12 : ({(1 : Fin 3), 2} : Finset (Fin 3)) ≠ ∅ ∧
      ({(1 : Fin 3), 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  simp only [true_and, and_self, true_or, or_true, ↓reduceIte, zero_add, add_zero,
    ne_s0.1, ne_s0.2, ne_s1.1, ne_s1.2, ne_s2.1, ne_s2.2,
    ne_p01.1, ne_p01.2, ne_p02.1, ne_p02.2, ne_p12.1, ne_p12.2, or_self]
  have hd0z : airySpectralCurve.deckInv 0 z = -z := rfl
  rw [hd0z,
    correlator_singleton_eval airySpectralCurve z ![z₁, z₂, z₃] 0 rfl,
    correlator_airy_pair_eval hz_neg hz₁ hz₂ hz₃ 1 2 (by decide) hs0,
    correlator_singleton_eval airySpectralCurve z ![z₁, z₂, z₃] 1 rfl,
    correlator_airy_pair_eval hz_neg hz₁ hz₂ hz₃ 0 2 (by decide) hs1,
    correlator_singleton_eval airySpectralCurve z ![z₁, z₂, z₃] 2 rfl,
    correlator_airy_pair_eval hz_neg hz₁ hz₂ hz₃ 0 1 (by decide) hs2,
    correlator_airy_pair_eval hz hz₁ hz₂ hz₃ 0 1 (by decide) rfl,
    correlator_singleton_eval airySpectralCurve (-z) ![z₁, z₂, z₃] 2 hs01,
    correlator_airy_pair_eval hz hz₁ hz₂ hz₃ 0 2 (by decide) rfl,
    correlator_singleton_eval airySpectralCurve (-z) ![z₁, z₂, z₃] 1 hs02,
    correlator_airy_pair_eval hz hz₁ hz₂ hz₃ 1 2 (by decide) rfl,
    correlator_singleton_eval airySpectralCurve (-z) ![z₁, z₂, z₃] 0 hs12]
  have hv0 : (![z₁, z₂, z₃] : Fin 3 → ℂ) 0 = z₁ := rfl
  have hv1 : (![z₁, z₂, z₃] : Fin 3 → ℂ) 1 = z₂ := rfl
  have hv2 : (![z₁, z₂, z₃] : Fin 3 → ℂ) 2 = z₃ := rfl
  have hB : ∀ u v : ℂ, airySpectralCurve.bergman u v = 1 / (u - v) ^ 2 :=
    PaperLib.Complex.SpectralCurve.bergmanKernel_def
  have hneg_sq : ∀ w : ℂ, (-z - w) ^ 2 = (z + w) ^ 2 := fun _ ↦ by ring
  simp only [hv0, hv1, hv2, hB, neg_sq, hneg_sq]
  ring

/-- **Genus-$0$ $4$-point Airy correlator** ($S_4$-symmetric closed form), matching
$\langle \tau_1 \tau_0^3 \rangle_0 = 1$. -/
theorem eynardOrantinCorrelator_airy_zero_four {z₀ z₁ z₂ z₃ : ℂ}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) :
    eynardOrantinCorrelator airySpectralCurve 0 4 ![z₀, z₁, z₂, z₃] =
      3 / (z₀ ^ 2 * z₁ ^ 2 * z₂ ^ 2 * z₃ ^ 2) *
        (1 / z₀ ^ 2 + 1 / z₁ ^ 2 + 1 / z₂ ^ 2 + 1 / z₃ ^ 2) := by
  rw [show (![z₀, z₁, z₂, z₃] : Fin 4 → ℂ) = Fin.cons z₀ ![z₁, z₂, z₃] from rfl,
    eynardOrantinCorrelator_stable airySpectralCurve (by omega : 2 ≤ 2 * 0 + 3)]
  change ∑ a ∈ ({0} : Finset ℂ), _ = _
  rw [Finset.sum_singleton]
  let f : ℂ → ℂ := fun z ↦ 1 / (2 * (z₀ ^ 2 - z ^ 2))
  let g₁ : ℂ → ℂ := fun z ↦ 1 / (z - z₁) ^ 2 + 1 / (z + z₁) ^ 2
  let g₂ : ℂ → ℂ := fun z ↦ 1 / (z - z₂) ^ 2 + 1 / (z + z₂) ^ 2
  let g₃ : ℂ → ℂ := fun z ↦ 1 / (z - z₃) ^ 2 + 1 / (z + z₃) ^ 2
  let H : ℂ → ℂ := fun z ↦
    (1 / (z₂ ^ 2 * z₃ ^ 2)) * g₁ z + (1 / (z₁ ^ 2 * z₃ ^ 2)) * g₂ z +
      (1 / (z₁ ^ 2 * z₂ ^ 2)) * g₃ z
  let G : ℂ → ℂ := fun z ↦ f z * H z
  have hfden0 : 2 * (z₀ ^ 2 - (0 : ℂ) ^ 2) ≠ 0 := by simp [hz₀]
  have hf_an : AnalyticAt ℂ f 0 :=
    analyticAt_const.div (analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.pow 2))) hfden0
  obtain ⟨hg₁_an, hg₁_0, _, hg₁_d2⟩ := even_bergman_pair_jet hz₁
  obtain ⟨hg₂_an, hg₂_0, _, hg₂_d2⟩ := even_bergman_pair_jet hz₂
  obtain ⟨hg₃_an, hg₃_0, _, hg₃_d2⟩ := even_bergman_pair_jet hz₃
  have hH_an : AnalyticAt ℂ H 0 :=
    ((analyticAt_const.mul hg₁_an).add (analyticAt_const.mul hg₂_an)).add
      (analyticAt_const.mul hg₃_an)
  have hG_an : AnalyticAt ℂ G 0 := hf_an.mul hH_an
  have hEq : (fun z ↦ (z - 0) ^ 3 •
      (airySpectralCurve.recursionKernel 0 z₀ z *
        eynardOrantinRecOp airySpectralCurve (eynardOrantinCorrelator airySpectralCurve)
          0 3 0 z ![z₁, z₂, z₃])) =ᶠ[𝓝[≠] 0] G := by
    have hsub_ne : ∀ᶠ z in 𝓝 (0 : ℂ), z₀ - z ≠ 0 :=
      (continuousAt_const.sub continuousAt_id).eventually_ne (by simpa using hz₀)
    have hadd_ne : ∀ᶠ z in 𝓝 (0 : ℂ), z₀ + z ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by simpa using hz₀)
    filter_upwards [nhdsWithin_le_nhds hsub_ne, nhdsWithin_le_nhds hadd_ne,
      self_mem_nhdsWithin] with z hsub hadd hzne
    have hz0 : z ≠ 0 := hzne
    have hden : z₀ ^ 2 - z ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero hadd hsub
    rw [smul_eq_mul, sub_zero, airy_recursionKernel_apply hz0 hsub hadd,
      airy_split_pair_eval hz0 hz₁ hz₂ hz₃]
    change z ^ 3 * (-(1 / (2 * z * (z₀ ^ 2 - z ^ 2))) *
      -((1 / (z ^ 2 * z₂ ^ 2 * z₃ ^ 2)) * g₁ z + (1 / (z ^ 2 * z₁ ^ 2 * z₃ ^ 2)) * g₂ z +
        (1 / (z ^ 2 * z₁ ^ 2 * z₂ ^ 2)) * g₃ z)) = f z * H z
    dsimp only [f, H]
    field_simp [hz0, hden, hz₁, hz₂, hz₃]
  rw [TauCeti.Contour.residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul (by decide : 1 ≤ 3)
    hG_an hEq, show (3 - 1 : ℕ) = 2 from rfl, show (Nat.factorial 2 : ℂ) = 2 by norm_num,
    smul_eq_mul]
  let q : ℂ → ℂ := fun z ↦ 2 * (z₀ ^ 2 - z ^ 2)
  have hq_an : AnalyticAt ℂ q 0 :=
    analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.pow 2))
  have hfq_eq : (fun z ↦ f z * q z) =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hq_an.continuousAt.eventually_ne hfden0] with z hqz
    exact div_mul_cancel₀ 1 hqz
  have hdq0 : deriv q 0 = 0 := by simp [q]
  have hd2q0 : iteratedDeriv 2 q 0 = -4 := by
    dsimp only [q]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_sub (by decide),
      iteratedDeriv_neg, iteratedDeriv_fun_pow_zero]
    norm_num
  have hdf0 : deriv f 0 = 0 := by
    have h1 : deriv (fun z ↦ f z * q z) 0 = 0 := by
      rw [Filter.EventuallyEq.deriv_eq hfq_eq, deriv_const]
    change deriv (f * q) 0 = 0 at h1
    rw [(hf_an.differentiableAt.hasDerivAt.mul hq_an.differentiableAt.hasDerivAt).deriv,
      hdq0, mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hfden0
  have hf0 : f 0 = 1 / (2 * z₀ ^ 2) := by simp [f]
  have hq0 : q 0 = 2 * z₀ ^ 2 := by simp [q]
  have hd2f0 : iteratedDeriv 2 f 0 = 1 / z₀ ^ 4 := by
    have h2 : iteratedDeriv 2 (fun z ↦ f z * q z) 0 = 0 := by
      rw [Filter.EventuallyEq.iteratedDeriv_eq 2 hfq_eq, iteratedDeriv_const]; norm_num
    rw [iteratedDeriv_two_mul_apply hf_an hq_an, hf0, hq0, hdf0, hdq0, hd2q0] at h2
    field_simp [hz₀] at h2 ⊢
    linear_combination h2 / 4
  have hH0 : H 0 = (1 / (z₂ ^ 2 * z₃ ^ 2)) * (2 / z₁ ^ 2) +
      (1 / (z₁ ^ 2 * z₃ ^ 2)) * (2 / z₂ ^ 2) + (1 / (z₁ ^ 2 * z₂ ^ 2)) * (2 / z₃ ^ 2) := by
    dsimp only [H]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg _ hg₁_0) (congrArg _ hg₂_0)) (congrArg _ hg₃_0)
  have hd2H0 : iteratedDeriv 2 H 0 =
      (1 / (z₂ ^ 2 * z₃ ^ 2)) * (12 / z₁ ^ 4) +
        (1 / (z₁ ^ 2 * z₃ ^ 2)) * (12 / z₂ ^ 4) +
        (1 / (z₁ ^ 2 * z₂ ^ 2)) * (12 / z₃ ^ 4) := by
    have ha12 := iteratedDeriv_fun_add (x := (0 : ℂ))
      (f := fun z ↦ (1 / (z₂ ^ 2 * z₃ ^ 2)) * g₁ z)
      (g := fun z ↦ (1 / (z₁ ^ 2 * z₃ ^ 2)) * g₂ z)
      ((analyticAt_const.mul hg₁_an).contDiffAt (n := 2))
      ((analyticAt_const.mul hg₂_an).contDiffAt (n := 2))
    have ha123 := iteratedDeriv_fun_add (x := (0 : ℂ))
      (f := fun z ↦ (1 / (z₂ ^ 2 * z₃ ^ 2)) * g₁ z + (1 / (z₁ ^ 2 * z₃ ^ 2)) * g₂ z)
      (g := fun z ↦ (1 / (z₁ ^ 2 * z₂ ^ 2)) * g₃ z)
      (((analyticAt_const.mul hg₁_an).add (analyticAt_const.mul hg₂_an)).contDiffAt (n := 2))
      ((analyticAt_const.mul hg₃_an).contDiffAt (n := 2))
    dsimp only [H]
    rw [ha123, ha12, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, hg₁_d2, hg₂_d2, hg₃_d2]
  rw [show G = fun z ↦ f z * H z from rfl, iteratedDeriv_two_mul_apply hf_an hH_an,
    hdf0, mul_zero, zero_mul, add_zero, hf0, hd2f0, hH0, hd2H0]
  field_simp [hz₀, hz₁, hz₂, hz₃]; ring

/-- **Non-zero stable $(0, 4) \to (0, 3)$ dilaton equation on the Airy curve**. -/
theorem airy_dilaton_zero_four {z₁ z₂ z₃ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) :
    -(∑ a ∈ airySpectralCurve.ramPoints, TauCeti.Contour.residue
        (fun z ↦ airySpectralCurve.primitivePhi z *
          eynardOrantinCorrelator airySpectralCurve 0 4 ![z, z₁, z₂, z₃]) a) =
      (2 * (0 : ℂ) - 2 + 3) *
        eynardOrantinCorrelator airySpectralCurve 0 3 ![z₁, z₂, z₃] := by
  change -(∑ a ∈ ({0} : Finset ℂ), _) = _
  rw [Finset.sum_singleton, eynardOrantinCorrelator_airy_zero_three hz₁ hz₂ hz₃]
  let c₀ : ℂ := 1 / (z₁ ^ 2 * z₂ ^ 2 * z₃ ^ 2)
  let c₂ : ℂ := c₀ * (1 / z₁ ^ 2 + 1 / z₂ ^ 2 + 1 / z₃ ^ 2)
  let G : ℂ → ℂ := fun z ↦ -(c₀ + c₂ * z ^ 2)
  have hG_an : AnalyticAt ℂ G 0 :=
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))).neg
  have hEq : (fun z ↦ (z - 0) ^ 1 •
      (airySpectralCurve.primitivePhi z *
        eynardOrantinCorrelator airySpectralCurve 0 4 ![z, z₁, z₂, z₃])) =ᶠ[𝓝[≠] 0] G := by
    filter_upwards [self_mem_nhdsWithin] with z hzne
    have hz0 : z ≠ 0 := hzne
    rw [smul_eq_mul, pow_one, sub_zero, eynardOrantinCorrelator_airy_zero_four hz0 hz₁ hz₂ hz₃]
    dsimp only [airySpectralCurve, G, c₀, c₂]
    field_simp [hz0, hz₁, hz₂, hz₃]; ring
  rw [TauCeti.Contour.residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul le_rfl hG_an hEq]
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    iteratedDeriv_zero, G, c₀]
  ring

end AiryCurve

end PaperLib.AlgebraicGeometry.ModuliCurveK3

end
