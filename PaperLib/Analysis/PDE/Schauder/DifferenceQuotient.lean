module

public import PaperLib.Geometry.ComplexGeometricAnalysis.LocalHolderSpaces
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Difference Quotients and Local `C^{k, α}` Regularity

This module develops directional difference quotients
`diffQuotient h e f x = h⁻¹ • (f (x + h • e) - f x)`, auxiliary closure properties for the
canonical local Hölder–smoothness predicate `TauCeti.PDE.LocallyContDiffHolderOn`, and the
difference-quotient regularity upgrade theorem on Euclidean domains via Arzelà–Ascoli and uniform
limits of derivatives, proved solely under standard Lean axioms.

## Main declarations

* `PDE.Schauder.diffQuotient`: directional difference quotient `h⁻¹ • (f (x + h • e) - f x)`.
* `PDE.Schauder.locallyContDiffHolderOn_bilinear`, `PDE.Schauder.locallyContDiffHolderOn_mul`,
  `PDE.Schauder.locallyContDiffHolderOn_clm_apply`: closure of `LocallyContDiffHolderOn` under
  general bilinear operations on arbitrary real normed spaces.
* `PDE.Schauder.contDiffOn_succ_and_holderOnWith_of_diffQuotient_ball` and
  `PDE.Schauder.locallyContDiffHolderOn_succ_of_diffQuotient`: the difference-quotient
  regularity upgrade via Arzelà–Ascoli and uniform limits of derivatives.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped NNReal ContDiff BoundedContinuousFunction

namespace PDE.Schauder

open TauCeti.PDE

universe u v

/-! ### Difference Quotients and Algebraic / Calculus API -/

section DiffQuotient

section Algebraic

variable {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- The directional difference quotient `(f (x + h • e) - f x) / h` in direction `e` with
step `h`. -/
@[expose]
def diffQuotient (h : ℝ) (e : E) (f : E → F) (x : E) : F :=
  h⁻¹ • (f (x + h • e) - f x)

/-- Function-level unfolding identity for `diffQuotient`. -/
theorem diffQuotient_def (h : ℝ) (e : E) (f : E → F) :
    diffQuotient h e f = fun x => h⁻¹ • (f (x + h • e) - f x) :=
  rfl

/-- Pointwise evaluation of `diffQuotient`. -/
@[simp]
theorem diffQuotient_apply (h : ℝ) (e : E) (f : E → F) (x : E) :
    diffQuotient h e f x = h⁻¹ • (f (x + h • e) - f x) :=
  rfl

/-- The difference quotient with step `h = 0` vanishes identically. -/
theorem diffQuotient_zero_step (e : E) (f : E → F) (x : E) :
    diffQuotient 0 e f x = 0 := by
  simp [diffQuotient]

/-- The difference quotient of any constant function is zero. -/
theorem diffQuotient_const (h : ℝ) (e : E) (c : F) (x : E) :
    diffQuotient h e (fun _ => c) x = 0 := by
  simp [diffQuotient]

/-- Additivity of directional difference quotients. -/
theorem diffQuotient_add (h : ℝ) (e : E) (f g : E → F) (x : E) :
    diffQuotient h e (f + g) x = diffQuotient h e f x + diffQuotient h e g x := by
  simp only [diffQuotient_apply, Pi.add_apply, ← smul_add]
  congr 1
  abel

/-- Subtractivity of directional difference quotients. -/
theorem diffQuotient_sub (h : ℝ) (e : E) (f g : E → F) (x : E) :
    diffQuotient h e (f - g) x = diffQuotient h e f x - diffQuotient h e g x := by
  simp only [diffQuotient_apply, Pi.sub_apply, ← smul_sub]
  congr 1
  abel

/-- Negation commutes with directional difference quotients. -/
theorem diffQuotient_neg (h : ℝ) (e : E) (f : E → F) (x : E) :
    diffQuotient h e (-f) x = -diffQuotient h e f x := by
  simp only [diffQuotient_apply, Pi.neg_apply, ← smul_neg]
  congr 1
  abel

/-- Scalar homogeneity of directional difference quotients. -/
theorem diffQuotient_const_smul (h : ℝ) (e : E) (c : ℝ) (f : E → F) (x : E) :
    diffQuotient h e (c • f) x = c • diffQuotient h e f x := by
  simp only [diffQuotient_apply, Pi.smul_apply, ← smul_sub, smul_comm h⁻¹ c]

/-- Discrete product rule for directional difference quotients of pointwise products. -/
theorem diffQuotient_mul {A : Type v} [Ring A] [Module ℝ A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] (h : ℝ) (e : E) (f g : E → A) (x : E) :
    diffQuotient h e (fun y => f y * g y) x =
      f (x + h • e) * diffQuotient h e g x + diffQuotient h e f x * g x := by
  simp only [diffQuotient_apply, mul_smul_comm, smul_mul_assoc, ← smul_add]
  congr 1
  simp [mul_sub, sub_mul]

end Algebraic

section Calculus

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Discrete Leibniz rule for directional difference quotients of continuous linear map
evaluations. -/
theorem diffQuotient_clm_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : ℝ) (e : E) (L : E → F →L[ℝ] G) (b : E → F) (x : E) :
    diffQuotient h e (fun y => L y (b y)) x =
      L (x + h • e) (diffQuotient h e b x) + diffQuotient h e L x (b x) := by
  simp only [diffQuotient_apply, sub_apply, smul_apply, map_smul, map_sub, ← smul_add]
  congr 1
  abel

/-- A difference quotient `diffQuotient h e f` inherits `C^n` regularity on `V ⊆ U` whenever
the shifted set `V + h • e` remains inside `U`. -/
theorem contDiffOn_diffQuotient {n : ℕ∞ω} {U V : Set E} {f : E → F} (h : ℝ) (e : E)
    (hf : ContDiffOn ℝ n f U) (hVU : V ⊆ U) (hVshift : MapsTo (· + h • e) V U) :
    ContDiffOn ℝ n (diffQuotient h e f) V := by
  have h1 : ContDiffOn ℝ n (fun y => f (y + h • e)) V :=
    hf.comp (contDiffOn_id.add contDiffOn_const) hVshift
  have h2 : ContDiffOn ℝ n f V := hf.mono hVU
  simpa only [diffQuotient_def] using (h1.sub h2).const_smul h⁻¹

/-- Iterated Fréchet derivatives commute with directional difference quotients. -/
theorem iteratedFDeriv_diffQuotient {j : ℕ} {f : E → F} {h : ℝ} {e : E} {x : E}
    (hf₁ : ContDiffAt ℝ j f x) (hf₂ : ContDiffAt ℝ j f (x + h • e)) :
    iteratedFDeriv ℝ j (diffQuotient h e f) x = diffQuotient h e (iteratedFDeriv ℝ j f) x := by
  have hshift : ContDiffAt ℝ j (fun y => f (y + h • e)) x :=
    hf₂.comp x (contDiffAt_id.add contDiffAt_const)
  rw [diffQuotient_def, iteratedFDeriv_const_smul_apply' (hshift.sub hf₁),
    fun_iteratedFDeriv_sub_apply hshift hf₁, iteratedFDeriv_comp_add_right]
  rfl

/-- First Fréchet derivatives commute with directional difference quotients. -/
theorem fderiv_diffQuotient {f : E → F} {h : ℝ} {e : E} {x : E}
    (hf₁ : DifferentiableAt ℝ f x) (hf₂ : DifferentiableAt ℝ f (x + h • e)) :
    fderiv ℝ (diffQuotient h e f) x = diffQuotient h e (fderiv ℝ f) x := by
  have h1 : HasFDerivAt (fun y => f (y + h • e)) (fderiv ℝ f (x + h • e)) x := by
    simpa [Function.comp_def] using
      hf₂.hasFDerivAt.comp x ((hasFDerivAt_id x).add (hasFDerivAt_const (h • e) x))
  have h2 : HasFDerivAt (fun y => h⁻¹ • (f (y + h • e) - f y))
      (h⁻¹ • (fderiv ℝ f (x + h • e) - fderiv ℝ f x)) x :=
    (h1.sub hf₁.hasFDerivAt).const_smul h⁻¹
  rw [diffQuotient_def, h2.fderiv]
  rfl

/-- Second Fréchet derivatives commute with directional difference quotients. -/
theorem fderiv_fderiv_diffQuotient {f : E → F} {h : ℝ} {e : E} {x : E}
    (hf₁ : ContDiffAt ℝ 2 f x) (hf₂ : ContDiffAt ℝ 2 f (x + h • e)) :
    fderiv ℝ (fderiv ℝ (diffQuotient h e f)) x = diffQuotient h e (fderiv ℝ (fderiv ℝ f)) x := by
  have hD₁ : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf₁.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hD₂ : DifferentiableAt ℝ (fderiv ℝ f) (x + h • e) :=
    (hf₂.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hev : fderiv ℝ (diffQuotient h e f) =ᶠ[𝓝 x] diffQuotient h e (fderiv ℝ f) := by
    have h1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
      ((hf₁.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hy =>
        hy.differentiableAt one_ne_zero
    have h2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (y + h • e) :=
      (continuousAt_id.add continuousAt_const).eventually
        (((hf₂.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hy =>
          hy.differentiableAt one_ne_zero)
    filter_upwards [h1, h2] with y hy₁ hy₂
    exact fderiv_diffQuotient hy₁ hy₂
  rw [hev.fderiv_eq, fderiv_diffQuotient hD₁ hD₂]

/-- The directional difference quotient of a differentiable function converges to its directional
derivative as `h → 0` along `h ≠ 0`. -/
theorem tendsto_diffQuotient {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (e : E) :
    Tendsto (fun h => diffQuotient h e f x) (𝓝[≠] 0) (𝓝 (f' e)) := by
  have hline : HasDerivAt (fun t : ℝ => f (x + t • e)) (f' e) 0 := by
    have hg : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hf0 : HasFDerivAt f f' (x + (0 : ℝ) • e) := by simpa using hf
    simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hg
  simpa [diffQuotient_apply] using hasDerivAt_iff_tendsto_slope_zero.1 hline

/-- Mean-value norm bound for directional difference quotients. -/
theorem norm_diffQuotient_le {g : E → F} {h : ℝ} {e x : E} {M : ℝ}
    (hdiff : ∀ z ∈ segment ℝ x (x + h • e), DifferentiableAt ℝ g z)
    (hM : ∀ z ∈ segment ℝ x (x + h • e), ‖fderiv ℝ g z‖ ≤ M) :
    ‖diffQuotient h e g x‖ ≤ M * ‖e‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (left_mem_segment ℝ x (x + h • e)))
  rcases eq_or_ne h 0 with rfl | hh
  · simpa using mul_nonneg hM0 (norm_nonneg e)
  · have hmvt := (convex_segment x (x + h • e)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hdiff z hz).hasFDerivAt.hasFDerivWithinAt) hM
      (left_mem_segment ℝ x (x + h • e)) (right_mem_segment ℝ x (x + h • e))
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hmvt
    rw [diffQuotient_apply, norm_smul, Real.norm_eq_abs, abs_inv]
    calc |h|⁻¹ * ‖g (x + h • e) - g x‖
        ≤ |h|⁻¹ * (M * (|h| * ‖e‖)) := mul_le_mul_of_nonneg_left hmvt (by positivity)
      _ = M * ‖e‖ := by field_simp [abs_ne_zero.2 hh]

/-- Mean-value norm bound for iterated Fréchet derivatives of directional difference quotients. -/
theorem norm_iteratedFDeriv_diffQuotient_le {j : ℕ} {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ (j + 1) f U) {h : ℝ} {e x : E} (hseg : segment ℝ x (x + h • e) ⊆ U)
    {M : ℝ} (hM : ∀ z ∈ segment ℝ x (x + h • e), ‖iteratedFDeriv ℝ (j + 1) f z‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (diffQuotient h e f) x‖ ≤ M * ‖e‖ := by
  have hx : ContDiffAt ℝ j f x :=
    (hf.of_le (by exact_mod_cast Nat.le_succ j)).contDiffAt
      (hU.mem_nhds (hseg (left_mem_segment ℝ x (x + h • e))))
  have hxh : ContDiffAt ℝ j f (x + h • e) :=
    (hf.of_le (by exact_mod_cast Nat.le_succ j)).contDiffAt
      (hU.mem_nhds (hseg (right_mem_segment ℝ x (x + h • e))))
  rw [iteratedFDeriv_diffQuotient hx hxh]
  refine norm_diffQuotient_le (fun z hz => ?_) (fun z hz => ?_)
  · exact (hf.contDiffAt (hU.mem_nhds (hseg hz))).differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self j)
  · rw [norm_fderiv_iteratedFDeriv]
    exact hM z hz

/-- Uniform `α`-Hölder bound for directional difference quotients of a `C¹` function whose
derivative is `α`-Hölder on a set containing the shifted segments. -/
theorem holderOnWith_diffQuotient {U s t : Set E} (hU : IsOpen U) {g : E → F}
    (hg : ContDiffOn ℝ 1 g U) {H α : ℝ≥0} (hH : HolderOnWith H α (fderiv ℝ g) t)
    (htU : t ⊆ U) {h : ℝ} {e : E} (hst : ∀ x ∈ s, ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • (h • e) ∈ t) :
    HolderOnWith (H * ‖e‖₊) α (diffQuotient h e g) s := by
  rcases eq_or_ne h 0 with rfl | hh
  · exact HolderOnWith.of_dist_le fun x _ y _ => by
      simp only [diffQuotient_zero_step, dist_self]
      positivity
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  set φ : ℝ → F := fun τ => g (x + τ • (h • e)) - g (y + τ • (h • e))
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ
      (fderiv ℝ g (x + τ • (h • e)) (h • e) - fderiv ℝ g (y + τ • (h • e)) (h • e))
      (Icc 0 1) τ := by
    intro τ hτ
    have hline (z : E) : HasDerivAt (fun σ : ℝ => z + σ • (h • e)) (h • e) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (h • e)).const_add z
    have hdx : DifferentiableAt ℝ g (x + τ • (h • e)) :=
      (hg.contDiffAt (hU.mem_nhds (htU (hst x hx τ hτ)))).differentiableAt one_ne_zero
    have hdy : DifferentiableAt ℝ g (y + τ • (h • e)) :=
      (hg.contDiffAt (hU.mem_nhds (htU (hst y hy τ hτ)))).differentiableAt one_ne_zero
    exact ((hdx.hasFDerivAt.comp_hasDerivAt τ (hline x)).sub
      (hdy.hasFDerivAt.comp_hasDerivAt τ (hline y))).hasDerivWithinAt
  have hbound : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ g (x + τ • (h • e)) (h • e) - fderiv ℝ g (y + τ • (h • e)) (h • e)‖ ≤
        (H : ℝ) * dist x y ^ (α : ℝ) * (|h| * ‖e‖) := by
    intro τ hτ
    rw [← sub_apply]
    refine ((fderiv ℝ g (x + τ • (h • e)) - fderiv ℝ g (y + τ • (h • e))).le_opNorm (h • e)).trans
      ?_
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    have hdist := hH.dist_le (hst x hx τ hτ) (hst y hy τ hτ)
    have hdeq : dist (x + τ • (h • e)) (y + τ • (h • e)) = dist x y := dist_add_right _ _ _
    rw [hdeq] at hdist
    exact mul_le_mul_of_nonneg_right hdist (by positivity)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  have hφ : φ 1 - φ 0 = (g (x + h • e) - g x) - (g (y + h • e) - g y) := by
    simp only [φ, one_smul, zero_smul, add_zero]
    abel
  rw [hφ] at hmvt
  rw [dist_eq_norm, diffQuotient_apply, diffQuotient_apply, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_inv]
  calc |h|⁻¹ * ‖(g (x + h • e) - g x) - (g (y + h • e) - g y)‖
      ≤ |h|⁻¹ * ((H : ℝ) * dist x y ^ (α : ℝ) * (|h| * ‖e‖)) :=
        mul_le_mul_of_nonneg_left hmvt (by positivity)
    _ = ((H * ‖e‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        push_cast
        field_simp [abs_ne_zero.2 hh]

/-- Uniform `α`-Hölder bound for iterated Fréchet derivatives of directional difference
quotients. -/
theorem holderOnWith_iteratedFDeriv_diffQuotient {m : ℕ} {U s t : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ (m + 1) f U) {H α : ℝ≥0}
    (hH : HolderOnWith H α (iteratedFDeriv ℝ (m + 1) f) t) (htU : t ⊆ U) {h : ℝ} {e : E}
    (hst : ∀ x ∈ s, ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • (h • e) ∈ t) :
    HolderOnWith (H * ‖e‖₊) α (iteratedFDeriv ℝ m (diffQuotient h e f)) s := by
  have hg : ContDiffOn ℝ 1 (iteratedFDeriv ℝ m f) U := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.1 hU x hx
    have hcd : ContDiffOn ℝ (m + 1 : ℕ) f (ball x δ) := hf.mono hball
    have hcd1 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ m f) (ball x δ) := by
      intro z hz
      exact ((hcd.contDiffAt (isOpen_ball.mem_nhds hz)).iteratedFDeriv_right
        (by norm_cast; omega)).contDiffWithinAt
    exact ⟨ball x δ, isOpen_ball, mem_ball_self hδ0, hcd1.mono inter_subset_right⟩
  have hH' : HolderOnWith H α (fderiv ℝ (iteratedFDeriv ℝ m f)) t := fun x hx y hy => by
    simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      LinearIsometryEquiv.edist_map] using hH x hx y hy
  have hres := holderOnWith_diffQuotient hU hg hH' htU hst
  refine hres.congr fun x hx => ?_
  have hx0 : ContDiffAt ℝ m f x :=
    (hf.of_le (by exact_mod_cast Nat.le_succ m)).contDiffAt
      (hU.mem_nhds (htU (by simpa using hst x hx 0 (left_mem_Icc.2 zero_le_one))))
  have hx1 : ContDiffAt ℝ m f (x + h • e) :=
    (hf.of_le (by exact_mod_cast Nat.le_succ m)).contDiffAt
      (hU.mem_nhds (htU (by simpa using hst x hx 1 (right_mem_Icc.2 zero_le_one))))
  exact (iteratedFDeriv_diffQuotient hx0 hx1).symm

end Calculus

end DiffQuotient

/-! ### Local `C^{k, α}` Regularity -/

section LocalHolderContDiff

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local `C^{k, α}` regularity is preserved under precomposition and postcomposition with linear
isometry equivalences. -/
theorem locallyContDiffHolderOn_comp_linearIsometryEquiv
    {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {k : ℕ} {α : ℝ≥0} {f : E → F} {Ω : Set E}
    (hf : LocallyContDiffHolderOn k α f Ω)
    (e : E' ≃ₗᵢ[ℝ] E) (t : F ≃ₗᵢ[ℝ] F') :
    LocallyContDiffHolderOn k α (t ∘ f ∘ e) (e ⁻¹' Ω) := by
  refine ⟨t.contDiff.comp_contDiffOn (hf.1.comp e.contDiff.contDiffOn (mapsTo_preimage _ _)),
    fun K hKΩ hK => ?_⟩
  obtain ⟨H, hH⟩ := hf.2 (e '' K) (image_subset_iff.2 hKΩ) (hK.image e.continuous)
  exact ⟨H, (e.holderOnWith_iteratedFDeriv_comp t f k hH).mono (subset_preimage_image e K)⟩

private theorem locallyContDiffHolderOn_of_contDiffOn_succ_aux {k : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) f Ω) :
    LocallyContDiffHolderOn k α f Ω := by
  refine ⟨hf.of_le (by exact_mod_cast Nat.le_succ k), fun K hKΩ hK => ?_⟩
  have hloc : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0,
      HolderOnWith L α (iteratedFDeriv ℝ k f) (ball x r) := by
    intro x hx
    obtain ⟨R, hR0, hRΩ⟩ := Metric.isOpen_iff.1 hΩ x (hKΩ hx)
    have hcd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) f (ball x R) := hf.mono hRΩ
    have hcont_at : ∀ j ≤ k + 1, ∃ rj > 0, ∀ y ∈ ball x rj,
        ‖iteratedFDeriv ℝ j f y‖ ≤ ‖iteratedFDeriv ℝ j f x‖ + 1 := by
      intro j hj
      have hc : ContinuousAt (iteratedFDeriv ℝ j f) x :=
        ((hcd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR0))).continuousAt_iteratedFDeriv
          (by exact_mod_cast hj))
      obtain ⟨rj, hrj0, hrj⟩ := Metric.continuousAt_iff.1 hc 1 zero_lt_one
      refine ⟨rj, hrj0, fun y hy => ?_⟩
      have hdist := hrj hy
      rw [dist_eq_norm] at hdist
      linarith [norm_sub_norm_le (iteratedFDeriv ℝ j f y) (iteratedFDeriv ℝ j f x)]
    obtain ⟨r₁, hr₁0, hr₁⟩ := hcont_at k (Nat.le_succ k)
    obtain ⟨r₂, hr₂0, hr₂⟩ := hcont_at (k + 1) le_rfl
    set r : ℝ := min R (min r₁ r₂)
    have hr0 : 0 < r := lt_min hR0 (lt_min hr₁0 hr₂0)
    set M : ℝ := max (‖iteratedFDeriv ℝ k f x‖ + 1) (‖iteratedFDeriv ℝ (k + 1) f x‖ + 1)
    have hM0 : 0 ≤ M := le_max_of_le_left (by positivity)
    have hcd2 : ContDiffOn ℝ (k + 1) f (ball x r) := hcd.mono (ball_subset_ball (min_le_left _ _))
    refine ⟨r, hr0, M.toNNReal + 2 * M.toNNReal, ?_⟩
    exact hcd2.holderOnWith_iteratedFDeriv_of_lt isOpen_ball (convex_ball x r)
      (Nat.lt_succ_self k) hα
      (fun y hy => by
        rw [Real.coe_toNNReal _ hM0]
        exact (hr₁ y (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy)).trans
          (le_max_left _ _))
      (fun y hy => by
        rw [Real.coe_toNNReal _ hM0]
        exact (hr₂ y (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy)).trans
          (le_max_right _ _))
  obtain ⟨δ, hδ, L, -, hL, -⟩ := hK.exists_holderOnWith_thickening_and_norm_le hloc
  exact ⟨L, hL.mono (self_subset_thickening hδ K)⟩

private theorem locallyContDiffHolderOn_of_le_aux {j k : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω) (hjk : j ≤ k)
    (hf : LocallyContDiffHolderOn k α f Ω) :
    LocallyContDiffHolderOn j α f Ω := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact hf
  · have hcd : ContDiffOn ℝ ((j + 1 : ℕ) : ℕ∞ω) f Ω :=
      hf.1.of_le (by exact_mod_cast hlt)
    exact locallyContDiffHolderOn_of_contDiffOn_succ_aux hα hΩ hcd

/-- If `f` is locally `C^{k + 1, α}` on an open set `Ω`, then the directional derivative
`x ↦ fderiv ℝ f x v` is locally `C^{k, α}` on `Ω` for any vector `v`. -/
theorem locallyContDiffHolderOn_fderiv_apply {k : ℕ} {α : ℝ≥0} {f : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : LocallyContDiffHolderOn (k + 1) α f Ω) (v : E) :
    LocallyContDiffHolderOn k α (fun x => fderiv ℝ f x v) Ω :=
  ((locallyContDiffHolderOn_succ_iff_fderiv hΩ).1 hf).2.clm_comp hΩ
    (ContinuousLinearMap.apply ℝ F v)

/-- Negation preserves local `C^{k, α}` regularity. -/
theorem locallyContDiffHolderOn_neg {k : ℕ} {α : ℝ≥0} {f : E → F} {Ω : Set E}
    (hf : LocallyContDiffHolderOn k α f Ω) :
    LocallyContDiffHolderOn k α (-f) Ω := by
  refine ⟨hf.1.neg, fun K hKΩ hK => ?_⟩
  obtain ⟨H, hH⟩ := hf.2 K hKΩ hK
  refine ⟨H, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  simpa only [dist_eq_norm, iteratedFDeriv_neg_apply, neg_sub_neg, norm_sub_rev] using
    hH.dist_le hx hy

private theorem locallyContDiffHolderOn_bilinear_aux (k : ℕ) :
    ∀ {E A B G : Type u}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      (L : A →L[ℝ] B →L[ℝ] G) {α : ℝ≥0}, 0 < α → α ≤ 1 →
      ∀ {f : E → A} {g : E → B} {Ω : Set E}, IsOpen Ω →
      LocallyContDiffHolderOn k α f Ω → LocallyContDiffHolderOn k α g Ω →
      LocallyContDiffHolderOn k α (fun x => L (f x) (g x)) Ω := by
  induction k with
  | zero =>
    intro E A B G _ _ _ _ _ _ _ _ L α _ _ f g Ω _ hf hg
    refine ⟨L.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf.1 hg.1, fun K hKΩ hK => ?_⟩
    obtain ⟨Mf, hMf⟩ := hK.exists_bound_of_continuousOn (hf.1.continuousOn.mono hKΩ)
    obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn (hg.1.continuousOn.mono hKΩ)
    obtain ⟨Hf, hHf⟩ := hf.2 K hKΩ hK
    obtain ⟨Hg, hHg⟩ := hg.2 K hKΩ hK
    have hHf' := TauCeti.holderOnWith_iteratedFDeriv_zero_iff.1 hHf
    have hHg' := TauCeti.holderOnWith_iteratedFDeriv_zero_iff.1 hHg
    have hcomp := L.holderOnWith_comp₂ hHf' hHg' (Mf := Mf.toNNReal) (Mg := Mg.toNNReal)
      (fun x hx => (hMf x hx).trans (Real.le_coe_toNNReal Mf))
      (fun x hx => (hMg x hx).trans (Real.le_coe_toNNReal Mg))
    exact ⟨_, TauCeti.holderOnWith_iteratedFDeriv_zero_iff.2 hcomp⟩
  | succ k ih =>
    intro E A B G _ _ _ _ _ _ _ _ L α hα0 hα1 f g Ω hΩ hf hg
    have hcd : ContDiffOn ℝ (k + 1 : ℕ) (fun x => L (f x) (g x)) Ω :=
      L.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf.1 hg.1
    refine ⟨hcd, fun K hKΩ hK => ?_⟩
    have hf0 : LocallyContDiffHolderOn k α f Ω :=
      locallyContDiffHolderOn_of_le_aux hα1 hΩ (Nat.le_succ k) hf
    have hg0 : LocallyContDiffHolderOn k α g Ω :=
      locallyContDiffHolderOn_of_le_aux hα1 hΩ (Nat.le_succ k) hg
    have hf' : LocallyContDiffHolderOn k α (fderiv ℝ f) Ω :=
      ((locallyContDiffHolderOn_succ_iff_fderiv hΩ).1 hf).2
    have hg' : LocallyContDiffHolderOn k α (fderiv ℝ g) Ω :=
      ((locallyContDiffHolderOn_succ_iff_fderiv hΩ).1 hg).2
    have hR := ih (L.precompR E) hα0 hα1 hΩ hf0 hg'
    have hL := ih (L.precompL E) hα0 hα1 hΩ hf' hg0
    have hsum := hR.add hΩ hL
    have heq : EqOn (fderiv ℝ (fun x => L (f x) (g x)))
        ((fun x => L.precompR E (f x) (fderiv ℝ g x)) +
          (fun x => L.precompL E (fderiv ℝ f x) (g x))) Ω := fun x hx =>
      L.fderiv_of_bilinear ((hf.1.differentiableOn (by exact_mod_cast Nat.succ_ne_zero k)
        x hx).differentiableAt (hΩ.mem_nhds hx))
        ((hg.1.differentiableOn (by exact_mod_cast Nat.succ_ne_zero k)
          x hx).differentiableAt (hΩ.mem_nhds hx))
    have heqK : EqOn (iteratedFDeriv ℝ k (fderiv ℝ (fun x => L (f x) (g x))))
        (iteratedFDeriv ℝ k ((fun x => L.precompR E (f x) (fderiv ℝ g x)) +
          (fun x => L.precompL E (fderiv ℝ f x) (g x)))) K := by
      intro x hx
      have hev : fderiv ℝ (fun y => L (f y) (g y)) =ᶠ[𝓝 x]
          (fun y => L.precompR E (f y) (fderiv ℝ g y)) +
            (fun y => L.precompL E (fderiv ℝ f y) (g y)) := by
        filter_upwards [hΩ.mem_nhds (hKΩ hx)] with y hy
        exact heq hy
      exact (hev.iteratedFDeriv ℝ k).eq_of_nhds
    obtain ⟨H, hH⟩ := hsum.2 K hKΩ hK
    exact ⟨H, TauCeti.holderOnWith_iteratedFDeriv_succ_iff.2 (hH.congr heqK.symm)⟩

/-- Composition of two locally `C^{k, α}` functions with a continuous bilinear map preserves
local `C^{k, α}` regularity for `0 < α ≤ 1` on any real normed space. -/
theorem locallyContDiffHolderOn_bilinear.{uA, uB, uG}
    {A : Type uA} {B : Type uB} {G : Type uG}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : A →L[ℝ] B →L[ℝ] G) {k : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : E → A} {g : E → B} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : LocallyContDiffHolderOn k α f Ω) (hg : LocallyContDiffHolderOn k α g Ω) :
    LocallyContDiffHolderOn k α (fun x => L (f x) (g x)) Ω := by
  let isoE : ULift.{max uA uB uG, u} E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ulift ℝ E
  let isoA : ULift.{max u uB uG, uA} A ≃ₗᵢ[ℝ] A := LinearIsometryEquiv.ulift ℝ A
  let isoB : ULift.{max u uA uG, uB} B ≃ₗᵢ[ℝ] B := LinearIsometryEquiv.ulift ℝ B
  let isoG : ULift.{max u uA uB, uG} G ≃ₗᵢ[ℝ] G := LinearIsometryEquiv.ulift ℝ G
  let Lu : _ →L[ℝ] _ →L[ℝ] _ :=
    (ContinuousLinearMap.compL ℝ _ _ _ isoG.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (L.bilinearComp isoA.toContinuousLinearEquiv.toContinuousLinearMap
        isoB.toContinuousLinearEquiv.toContinuousLinearMap)
  have hfu := locallyContDiffHolderOn_comp_linearIsometryEquiv hf isoE isoA.symm
  have hgu := locallyContDiffHolderOn_comp_linearIsometryEquiv hg isoE isoB.symm
  have hres := locallyContDiffHolderOn_bilinear_aux k Lu hα0 hα1
    (isoE.continuous.isOpen_preimage Ω hΩ) hfu hgu
  have hback := locallyContDiffHolderOn_comp_linearIsometryEquiv hres isoE.symm isoG
  refine hback.congr_of_isOpen hΩ fun x _ => ?_
  simp [Lu, Function.comp_def]

/-- Pointwise multiplication in a normed `ℝ`-algebra preserves local `C^{k, α}` regularity for
`0 < α ≤ 1` on any real normed space. -/
theorem locallyContDiffHolderOn_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {k : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {f g : E → A} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : LocallyContDiffHolderOn k α f Ω)
    (hg : LocallyContDiffHolderOn k α g Ω) :
    LocallyContDiffHolderOn k α (fun x => f x * g x) Ω :=
  locallyContDiffHolderOn_bilinear (ContinuousLinearMap.mul ℝ A) hα0 hα1 hΩ hf hg

/-- Pointwise scalar multiplication by a real function preserves local `C^{k, α}` regularity for
`0 < α ≤ 1`. -/
theorem locallyContDiffHolderOn_smul {k : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {c : E → ℝ} {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hc : LocallyContDiffHolderOn k α c Ω) (hf : LocallyContDiffHolderOn k α f Ω) :
    LocallyContDiffHolderOn k α (fun x => c x • f x) Ω :=
  locallyContDiffHolderOn_bilinear
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hα0 hα1 hΩ hc hf

/-- Scalar multiplication by a constant preserves local `C^{k, α}` regularity for
`0 < α ≤ 1`. -/
theorem locallyContDiffHolderOn_const_smul {k : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (c : ℝ) {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω) (hf : LocallyContDiffHolderOn k α f Ω) :
    LocallyContDiffHolderOn k α (fun x => c • f x) Ω :=
  locallyContDiffHolderOn_smul hα0 hα1 hΩ (LocallyContDiffHolderOn.const c Ω) hf

/-- Pointwise evaluation of a locally `C^{k, α}` continuous linear map field on a locally
`C^{k, α}` vector field is locally `C^{k, α}` for `0 < α ≤ 1` on any real normed space. -/
theorem locallyContDiffHolderOn_clm_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {L : E → F →L[ℝ] G} {b : E → F}
    {Ω : Set E} (hΩ : IsOpen Ω) (hL : LocallyContDiffHolderOn k α L Ω)
    (hb : LocallyContDiffHolderOn k α b Ω) :
    LocallyContDiffHolderOn k α (fun x => L x (b x)) Ω :=
  locallyContDiffHolderOn_bilinear (ContinuousLinearMap.apply ℝ G).flip hα0 hα1 hΩ hL hb

end LocalHolderContDiff

/-! ### Difference-Quotient Regularity Upgrade Lemma -/

section Upgrade

private lemma finiteDimensional_continuousMultilinearMap (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (j : ℕ) :
    FiniteDimensional ℝ (E [×j]→L[ℝ] F) := by
  induction j with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
  | succ j ih =>
    have : FiniteDimensional ℝ (E →L[ℝ] (E [×j]→L[ℝ] F)) := inferInstance
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E)
      F).symm.toLinearEquiv.finiteDimensional

private lemma diffQuotient_tele_step {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {hseq : ℕ → ℝ} {e : E}
    {x₀ x : E} {r δ₁ ε t : ℝ} (hhpos : ∀ k, 0 < hseq k) (hε : 0 < ε)
    (hδ₁g : ∀ ⦃z : E⦄, dist z x < δ₁ → dist (g z) (g x) < ε / 4) (y : E) (k : ℕ)
    (hstay : ∀ j < Nat.floor (|t| / hseq k), y + (j : ℝ) • (hseq k • e) ∈ ball x₀ r ∧
      dist (y + (j : ℝ) • (hseq k • e)) x < δ₁)
    (hclose : ∀ w ∈ ball x₀ r, dist (diffQuotient (hseq k) e f w) (g w) < ε / 4) :
    ‖f (y + (Nat.floor (|t| / hseq k) : ℝ) • (hseq k • e)) - f y -
        ((Nat.floor (|t| / hseq k) : ℝ) * hseq k) • g x‖ ≤ (ε / 2) * |t| := by
  set N := Nat.floor (|t| / hseq k)
  have htele : f (y + (N : ℝ) • (hseq k • e)) - f y - ((N : ℝ) * hseq k) • g x =
      ∑ j ∈ Finset.range N, hseq k •
        (diffQuotient (hseq k) e f (y + (j : ℝ) • (hseq k • e)) - g x) := by
    have hterm (j : ℕ) : hseq k • (diffQuotient (hseq k) e f (y + (j : ℝ) • (hseq k • e)) - g x) =
        (f (y + ((j + 1 : ℕ) : ℝ) • (hseq k • e)) - f (y + (j : ℝ) • (hseq k • e))) -
          hseq k • g x := by
      rw [smul_sub, diffQuotient_apply, smul_inv_smul₀ (hhpos k).ne', add_assoc, Nat.cast_succ,
        add_smul, one_smul]
    have hsum : ∑ j ∈ Finset.range N,
        (f (y + ((j + 1 : ℕ) : ℝ) • (hseq k • e)) - f (y + (j : ℝ) • (hseq k • e))) =
        f (y + (N : ℝ) • (hseq k • e)) - f y := by
      rw [Finset.sum_range_sub (fun j => f (y + (j : ℝ) • (hseq k • e))) N]
      simp only [Nat.cast_zero, zero_smul, add_zero]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ]
    simp_rw [smul_smul]
  rw [htele]
  refine (norm_sum_le _ _).trans ?_
  have hbound : ∀ j ∈ Finset.range N,
      ‖hseq k • (diffQuotient (hseq k) e f (y + (j : ℝ) • (hseq k • e)) - g x)‖ ≤
        hseq k * (ε / 2) := by
    intro j hj
    obtain ⟨hyj, hdj⟩ := hstay j (Finset.mem_range.1 hj)
    rw [norm_smul, Real.norm_of_nonneg (hhpos k).le]
    refine mul_le_mul_of_nonneg_left ?_ (hhpos k).le
    have h1 := hclose _ hyj
    have h2 := hδ₁g hdj
    rw [dist_comm] at h2
    have htri := dist_triangle_right (diffQuotient (hseq k) e f (y + (j : ℝ) • (hseq k • e)))
      (g x) (g (y + (j : ℝ) • (hseq k • e)))
    rw [dist_eq_norm] at htri
    linarith
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  have hNk : (N : ℝ) * hseq k ≤ |t| :=
    (le_div_iff₀ (hhpos k)).1 (Nat.floor_le (div_nonneg (abs_nonneg t) (hhpos k).le))
  calc (N : ℝ) * hseq k * (ε / 2) ≤ |t| * (ε / 2) := by gcongr
    _ = (ε / 2) * |t| := mul_comm _ _

/-- If difference quotients `diffQuotient h e f` along a sequence `h_k > 0`, `h_k → 0` converge
uniformly on `ball x₀ r` to a continuous function `g`, and `f` is continuous on `ball x₀ r`, then
along the direction `e`, `t ↦ f (x + t • e)` is differentiable at `0` with derivative `g x`. -/
private lemma hasDerivAt_of_tendstoUniformlyOn_diffQuotient {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {hseq : ℕ → ℝ} {e : E} {x₀ x : E} {r : ℝ}
    (hf : ContinuousOn f (ball x₀ r)) (hg : ContinuousOn g (ball x₀ r)) (hx : x ∈ ball x₀ r)
    (hhpos : ∀ k, 0 < hseq k) (hhlim : Tendsto hseq atTop (𝓝 0))
    (hunif : TendstoUniformlyOn (fun k y => diffQuotient (hseq k) e f y) g atTop (ball x₀ r)) :
    HasDerivAt (fun t : ℝ => f (x + t • e)) (g x) 0 := by
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
  have hgcont : ContinuousAt g x := (hg x hx).continuousAt (isOpen_ball.mem_nhds hx)
  obtain ⟨δ₁, hδ₁, hδ₁g⟩ := Metric.continuousAt_iff.1 hgcont (ε / 4) (by positivity)
  set δ : ℝ := (min δ₀ δ₁) / (2 * (‖e‖ + 1))
  have hδ : 0 < δ := div_pos (lt_min hδ₀ hδ₁) (by positivity)
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [zero_smul, add_zero, sub_self, norm_zero, mul_zero, dist_self]; exact hε
  have hunif_ev : ∀ᶠ k in atTop,
      ∀ w ∈ ball x₀ r, dist (diffQuotient (hseq k) e f w) (g w) < ε / 4 :=
    (Metric.tendstoUniformlyOn_iff.1 hunif (ε / 4) (by positivity)).mono fun k hk w hw => by
      rw [dist_comm]; exact hk w hw
  have hNh : Tendsto (fun k => (Nat.floor (|t| / hseq k) : ℝ) * hseq k) atTop (𝓝 |t|) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := |t|)).sub hhlim)
      tendsto_const_nhds ?_ ?_
    · filter_upwards with k
      have hlt : |t| / hseq k - 1 < (Nat.floor (|t| / hseq k) : ℝ) := Nat.sub_one_lt_floor _
      have := mul_lt_mul_of_pos_right hlt (hhpos k)
      rw [sub_mul, div_mul_cancel₀ _ (hhpos k).ne', one_mul] at this
      exact this.le
    · filter_upwards with k
      exact (le_div_iff₀ (hhpos k)).1 (Nat.floor_le (div_nonneg (abs_nonneg t) (hhpos k).le))
  have hstay_prop : ∀ (y : E), dist y x + |t| * ‖e‖ < min δ₀ δ₁ →
      ∀ k j, j < Nat.floor (|t| / hseq k) →
        y + (j : ℝ) • (hseq k • e) ∈ ball x₀ r ∧ dist (y + (j : ℝ) • (hseq k • e)) x < δ₁ := by
    intro y hy k j hj
    have hj_le : (j : ℝ) * hseq k ≤ |t| :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (hhpos k).le).trans
        ((le_div_iff₀ (hhpos k)).1 (Nat.floor_le (div_nonneg (abs_nonneg t) (hhpos k).le)))
    have hdn : dist (y + (j : ℝ) • (hseq k • e)) y ≤ |t| * ‖e‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, smul_smul, norm_smul, Real.norm_of_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hhpos k).le)]
      exact mul_le_mul_of_nonneg_right hj_le (norm_nonneg e)
    have hd : dist (y + (j : ℝ) • (hseq k • e)) x < min δ₀ δ₁ :=
      (dist_triangle _ y x).trans_lt (by linarith)
    exact ⟨hball (mem_ball.2 (hd.trans_le (min_le_left _ _))), hd.trans_le (min_le_right _ _)⟩
  have h2t : 2 * |t| * ‖e‖ < min δ₀ δ₁ := by
    have h1 : 2 * |t| * (‖e‖ + 1) < min δ₀ δ₁ := by
      calc 2 * |t| * (‖e‖ + 1) = |t| * (2 * (‖e‖ + 1)) := by ring
        _ < δ * (2 * (‖e‖ + 1)) := mul_lt_mul_of_pos_right ht (by positivity)
        _ = min δ₀ δ₁ := by dsimp [δ]; field_simp
    exact (by nlinarith [abs_nonneg t] : 2 * |t| * ‖e‖ ≤ 2 * |t| * (‖e‖ + 1)).trans_lt h1
  have hxt_mem : x + t • e ∈ ball x₀ r := by
    refine hball (mem_ball.2 ?_)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    nlinarith [lt_min_iff.1 h2t, abs_nonneg t, norm_nonneg e]
  have hle_fin : ‖f (x + t • e) - f x - t • g x‖ ≤ (ε / 2) * |t| := by
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · have hdist_y : dist (x + t • e) x + |t| * ‖e‖ < min δ₀ δ₁ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; linarith
      have harg : Tendsto
          (fun k => (x + t • e) + (Nat.floor (|t| / hseq k) : ℝ) • (hseq k • e))
          atTop (𝓝 x) := by
        have heq : (fun k => (x + t • e) + (Nat.floor (|t| / hseq k) : ℝ) • (hseq k • e)) =
            fun k => (x + t • e) + ((Nat.floor (|t| / hseq k) : ℝ) * hseq k) • e := by
          funext k; simp only [smul_smul]
        rw [heq]
        conv_rhs => rw [show x = (x + t • e) + |t| • e by
          rw [abs_of_neg ht_neg, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]]
        exact tendsto_const_nhds.add (hNh.smul tendsto_const_nhds)
      have hfc : ContinuousAt f x := (hf x hx).continuousAt (isOpen_ball.mem_nhds hx)
      have hlim_y : Tendsto
          (fun k => f ((x + t • e) + (Nat.floor (|t| / hseq k) : ℝ) • (hseq k • e)) -
            f (x + t • e) - ((Nat.floor (|t| / hseq k) : ℝ) * hseq k) • g x)
          atTop (𝓝 (f x - f (x + t • e) - |t| • g x)) :=
        ((hfc.tendsto.comp harg).sub tendsto_const_nhds).sub (hNh.smul tendsto_const_nhds)
      have hle_neg := le_of_tendsto hlim_y.norm (hunif_ev.mono fun k hk =>
        diffQuotient_tele_step hhpos hε hδ₁g (x + t • e) k
          (hstay_prop (x + t • e) hdist_y k) hk)
      have heq_neg : -(f (x + t • e) - f x - t • g x) = f x - f (x + t • e) - |t| • g x := by
        rw [abs_of_neg ht_neg]; module
      simpa only [← heq_neg, norm_neg] using hle_neg
    · have hdist_x : dist x x + |t| * ‖e‖ < min δ₀ δ₁ := by
        rw [dist_self, zero_add]; nlinarith [abs_nonneg t, norm_nonneg e]
      have harg : Tendsto
          (fun k => x + (Nat.floor (|t| / hseq k) : ℝ) • (hseq k • e))
          atTop (𝓝 (x + t • e)) := by
        have heq : (fun k => x + (Nat.floor (|t| / hseq k) : ℝ) • (hseq k • e)) =
            fun k => x + ((Nat.floor (|t| / hseq k) : ℝ) * hseq k) • e := by
          funext k; simp only [smul_smul]
        rw [heq]
        conv_rhs => rw [show x + t • e = x + |t| • e by rw [abs_of_pos ht_pos]]
        exact tendsto_const_nhds.add (hNh.smul tendsto_const_nhds)
      have hfc : ContinuousAt f (x + t • e) :=
        (hf (x + t • e) hxt_mem).continuousAt (isOpen_ball.mem_nhds hxt_mem)
      have hlim_t : Tendsto (fun k => (Nat.floor (|t| / hseq k) : ℝ) * hseq k) atTop (𝓝 t) := by
        simpa only [abs_of_pos ht_pos] using hNh
      have hlim_x : Tendsto
          (fun k => f (x + (Nat.floor (|t| / hseq k) : ℝ) • (hseq k • e)) -
            f x - ((Nat.floor (|t| / hseq k) : ℝ) * hseq k) • g x)
          atTop (𝓝 (f (x + t • e) - f x - t • g x)) :=
        ((hfc.tendsto.comp harg).sub tendsto_const_nhds).sub (hlim_t.smul tendsto_const_nhds)
      exact le_of_tendsto hlim_x.norm (hunif_ev.mono fun k hk =>
        diffQuotient_tele_step hhpos hε hδ₁g x k (hstay_prop x hdist_x k) hk)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity), sub_zero, zero_smul, add_zero,
    Real.norm_eq_abs]
  calc |t|⁻¹ * ‖f (x + t • e) - f x - t • g x‖
      ≤ |t|⁻¹ * ((ε / 2) * |t|) := mul_le_mul_of_nonneg_left hle_fin (by positivity)
    _ = ε / 2 := by field_simp [abs_ne_zero.2 ht0]
    _ < ε := half_lt_self hε

/-- Continuous directional derivatives along all standard basis vectors on an open set imply
Fréchet differentiability on that open set. -/
private lemma hasFDerivAt_of_continuousOn_basis_hasDerivAt {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → F} {G : Fin d → EuclideanSpace ℝ (Fin d) → F}
    (hGcont : ∀ i, ContinuousOn (G i) U)
    (hGderiv : ∀ x ∈ U, ∀ i, HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single i 1))
      (G i x) 0) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    HasFDerivAt f
      (∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (G i x)) x := by
  set L : EuclideanSpace ℝ (Fin d) →L[ℝ] F :=
    ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (G i x)
  rcases eq_or_ne d 0 with rfl | hd
  · have heq : f = fun _ => f x := funext fun y => congrArg f (Subsingleton.elim y x)
    rw [heq]
    simpa only [L, Finset.univ_eq_empty, Finset.sum_empty] using hasFDerivAt_const (f x) x
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hUδ⟩ := Metric.isOpen_iff.1 hU x hx
  have hGε : ∀ i : Fin d, ∃ δi > 0, ∀ z ∈ ball x δi, ‖G i z - G i x‖ < ε / (2 * (d + 1)) := by
    intro i
    have hcont := (hGcont i x hx).continuousAt (hU.mem_nhds hx)
    obtain ⟨δi, hδi, hballi⟩ := Metric.continuousAt_iff.1 hcont (ε / (2 * (d + 1))) (by positivity)
    exact ⟨δi, hδi, fun z hz => by simpa only [dist_eq_norm] using hballi hz⟩
  choose δi hδi_pos hδi_bound using hGε
  set δ : ℝ := min δ₀ (Finset.univ.inf' hne δi)
  have hδ : 0 < δ := lt_min hδ₀ ((Finset.lt_inf'_iff hne).2 fun i _ => hδi_pos i)
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun y hy => ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · simp only [sub_self, norm_zero, map_zero, mul_zero, dist_self]
    exact hε
  set w : EuclideanSpace ℝ (Fin d) := y - x
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  have hw_lt : ‖w‖ < δ := by simpa only [w, dist_eq_norm] using hy
  let p : ℕ → EuclideanSpace ℝ (Fin d) := fun k =>
    x + ∑ i : Fin d, (if i.1 < k then w i else 0) • EuclideanSpace.single i 1
  have hp0 : p 0 = x := by
    simp only [p, Nat.not_lt_zero, ↓reduceIte, zero_smul, Finset.sum_const_zero, add_zero]
  have hpd : p d = y := by
    have hsum : ∑ i : Fin d, (if i.1 < d then w i else 0) • EuclideanSpace.single i 1 = w := by
      ext j
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      rw [Finset.sum_eq_single j]
      · simp only [j.isLt, ↓reduceIte, mul_one]
      · intro i _ hij
        simp only [hij.symm, ↓reduceIte, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [show p d = x + ∑ i : Fin d, (if i.1 < d then w i else 0) • EuclideanSpace.single i 1 from
      rfl, hsum]
    exact add_sub_cancel x y
  have hbasis_coeff : ∀ (P : Fin d → Prop) [DecidablePred P] (j : Fin d),
      (∑ i : Fin d, (if P i then w i else 0) * if j = i then 1 else 0) =
        if P j then w j else 0 := by
    intro P _ j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hj'
      exact absurd (Finset.mem_univ j) hj'
  have hstep_norm : ∀ k (hk : k < d) (s : ℝ),
      |s| ≤ |w ⟨k, hk⟩| →
      ‖p k + s • EuclideanSpace.single ⟨k, hk⟩ 1 - x‖ ≤ ‖w‖ := by
    intro k hk s hs
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : ((p k + s • EuclideanSpace.single (⟨k, hk⟩ : Fin d) 1 - x :
          EuclideanSpace ℝ (Fin d)) j) =
        if j.1 < k then w j else if j = ⟨k, hk⟩ then s else 0 := by
      dsimp only [p]
      rw [add_assoc, add_sub_cancel_left, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum]
      simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      rw [hbasis_coeff (fun i => i.1 < k) j]
      by_cases h2 : j = ⟨k, hk⟩
      · subst h2; simp
      · simp [h2]
    rw [hj]
    split_ifs with h1 h2
    · exact le_rfl
    · subst h2
      simpa only [sq_abs] using sq_le_sq' (neg_le_of_abs_le hs) (le_of_abs_le hs)
    · rw [zero_pow two_ne_zero]
      exact sq_nonneg _
  have hstep_diff : ∀ k (hk : k < d),
      ‖f (p (k + 1)) - f (p k) - w ⟨k, hk⟩ • G ⟨k, hk⟩ x‖ ≤
        (ε / (2 * (d + 1))) * ‖w‖ := by
    intro k hk
    have hpk_succ : p (k + 1) = p k + w ⟨k, hk⟩ • EuclideanSpace.single ⟨k, hk⟩ 1 := by
      ext j
      dsimp only [p]
      rw [add_assoc, PiLp.add_apply, PiLp.add_apply]
      congr 1
      rw [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_sum]
      simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      rw [hbasis_coeff (fun i => i.1 < k + 1) j, hbasis_coeff (fun i => i.1 < k) j]
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk; simp
      · have hne : j.1 ≠ k := fun h => hjk (Fin.ext h)
        have hlt : (j.1 < k + 1) ↔ (j.1 < k) := by omega
        simp [hlt, hjk]
    set φ : ℝ → F := fun s =>
      f (p k + s • EuclideanSpace.single ⟨k, hk⟩ 1) - s • G ⟨k, hk⟩ x
    set I : Set ℝ := segment ℝ 0 (w ⟨k, hk⟩)
    have hI_mem : ∀ s ∈ I, p k + s • EuclideanSpace.single ⟨k, hk⟩ 1 ∈ ball x δ := by
      intro s hs
      have hs' : |s| ≤ |w ⟨k, hk⟩| := by
        simpa [Real.dist_eq, sub_zero] using segment_subset_closedBall_left (0 : ℝ) (w ⟨k, hk⟩) hs
      rw [mem_ball, dist_eq_norm]
      exact (hstep_norm k hk s hs').trans_lt hw_lt
    have hφ_deriv : ∀ s ∈ I, HasDerivWithinAt φ
        (G ⟨k, hk⟩ (p k + s • EuclideanSpace.single ⟨k, hk⟩ 1) - G ⟨k, hk⟩ x) I s := by
      intro s hs
      have hmemU : p k + s • EuclideanSpace.single ⟨k, hk⟩ 1 ∈ U :=
        hUδ (mem_ball.2 ((mem_ball.1 (hI_mem s hs)).trans_le (min_le_left _ _)))
      have hd0 := hGderiv _ hmemU ⟨k, hk⟩
      have hd1 : HasDerivAt (fun t : ℝ => f (p k + t • EuclideanSpace.single ⟨k, hk⟩ 1))
          (G ⟨k, hk⟩ (p k + s • EuclideanSpace.single ⟨k, hk⟩ 1)) s := by
        have hcomp := hd0.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
        simpa [Function.comp_def, add_assoc, ← add_smul] using hcomp
      have hd2 : HasDerivAt (fun t : ℝ => t • G ⟨k, hk⟩ x) (G ⟨k, hk⟩ x) s := by
        simpa using (hasDerivAt_id s).smul_const (G ⟨k, hk⟩ x)
      exact (hd1.sub hd2).hasDerivWithinAt
    have hφ_bound : ∀ s ∈ I,
        ‖G ⟨k, hk⟩ (p k + s • EuclideanSpace.single ⟨k, hk⟩ 1) - G ⟨k, hk⟩ x‖ ≤
          ε / (2 * (d + 1)) := by
      intro s hs
      have hmemi : p k + s • EuclideanSpace.single ⟨k, hk⟩ 1 ∈ ball x (δi ⟨k, hk⟩) := by
        refine mem_ball.2 ((mem_ball.1 (hI_mem s hs)).trans_le ?_)
        exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ _))
      exact (hδi_bound ⟨k, hk⟩ _ hmemi).le
    have hmvt := (convex_segment (0 : ℝ) (w ⟨k, hk⟩)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv hφ_bound (left_mem_segment ℝ 0 (w ⟨k, hk⟩))
      (right_mem_segment ℝ 0 (w ⟨k, hk⟩))
    have hφ_sub : φ (w ⟨k, hk⟩) - φ 0 =
        f (p (k + 1)) - f (p k) - w ⟨k, hk⟩ • G ⟨k, hk⟩ x := by
      simp only [φ, zero_smul, add_zero, hpk_succ]
      abel
    rw [hφ_sub, sub_zero, Real.norm_eq_abs] at hmvt
    have hw_coord : |w ⟨k, hk⟩| ≤ ‖w‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w ⟨k, hk⟩
    exact hmvt.trans (mul_le_mul_of_nonneg_left hw_coord (by positivity))
  have hL_eq : L w = ∑ k ∈ Finset.range d,
      (if hk : k < d then w ⟨k, hk⟩ • G ⟨k, hk⟩ x else 0) := by
    simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
    rw [Finset.sum_fin_eq_sum_range]
  have htele : f y - f x - L w = ∑ k ∈ Finset.range d,
      (f (p (k + 1)) - f (p k) -
        (if hk : k < d then w ⟨k, hk⟩ • G ⟨k, hk⟩ x else 0)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => f (p k)) d, hp0, hpd, hL_eq]
  have hnorm_le : ‖f y - f x - L (y - x)‖ ≤ (ε / 2) * ‖w‖ := by
    rw [show y - x = w from rfl, htele]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (ε / (2 * (d + 1))) * ‖w‖) fun k hk => ?_).trans ?_
    · have hk' : k < d := Finset.mem_range.1 hk
      split_ifs
      exact hstep_diff k hk'
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h1 : (d : ℝ) / (2 * ((d : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc (d : ℝ) * (ε / (2 * (d + 1)) * ‖w‖) = ((d : ℝ) / (2 * (d + 1))) * ε * ‖w‖ := by ring
        _ ≤ (1 / 2) * ε * ‖w‖ := by gcongr
        _ = (ε / 2) * ‖w‖ := by ring
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  calc ‖y - x‖⁻¹ * ‖f y - f x - L (y - x)‖
      ≤ ‖w‖⁻¹ * ((ε / 2) * ‖w‖) := mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = ε / 2 := by field_simp [hw_pos.ne']
    _ < ε := half_lt_self hε

/-- Extract a subsequence of difference quotients along `hseq k → 0` whose iterated derivatives
through order `m` converge uniformly on `closedBall x₀ r`. -/
private lemma diffQuotient_subseq_converges {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} {α M H : ℝ≥0} (hα : 0 < α) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r h₀ : ℝ} (_hr : 0 < r) (hh₀ : 0 < h₀)
    (hKU : closedBall x₀ r ⊆ U) {f : EuclideanSpace ℝ (Fin d) → F}
    {e : EuclideanSpace ℝ (Fin d)}
    (hcd : ∀ h, 0 < h → h ≤ h₀ → ContDiffOn ℝ m (diffQuotient h e f) U)
    (hM : ∀ h, 0 < h → h ≤ h₀ → ∀ j ≤ m, ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ j (diffQuotient h e f) x‖ ≤ M)
    (hH : ∀ h, 0 < h → h ≤ h₀ →
      HolderOnWith H α (iteratedFDeriv ℝ m (diffQuotient h e f)) (closedBall x₀ r)) :
    ∃ (hseq : ℕ → ℝ) (G : ∀ j : Fin (m + 1), EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) [×j.1]→L[ℝ] F)),
      (∀ k, 0 < hseq k) ∧ (∀ k, hseq k ≤ h₀) ∧ Tendsto hseq atTop (𝓝 0) ∧
      (∀ j : Fin (m + 1), ContinuousOn (G j) (closedBall x₀ r)) ∧
      (∀ j : Fin (m + 1), TendstoUniformlyOn
        (fun k x => iteratedFDeriv ℝ j.1 (diffQuotient (hseq k) e f) x)
        (G j) atTop (closedBall x₀ r)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let K : Set E := closedBall x₀ r
  let P := ∀ j : Fin (m + 1), (E [×j.1]→L[ℝ] F)
  let _ : ∀ j : Fin (m + 1), FiniteDimensional ℝ (E [×j.1]→L[ℝ] F) := fun j =>
    finiteDimensional_continuousMultilinearMap E F j.1
  let _ : FiniteDimensional ℝ P := Module.Finite.pi
  let _ : ProperSpace P := FiniteDimensional.proper ℝ P
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall x₀ r)
  let h0 : ℕ → ℝ := fun k => h₀ / (k + 1 : ℝ)
  have hh0_pos : ∀ k, 0 < h0 k := fun k => div_pos hh₀ (by positivity)
  have hh0_le : ∀ k, h0 k ≤ h₀ := fun k => div_le_self hh₀.le (by linarith)
  have hh0_lim : Tendsto h0 atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Fk : ℕ → K →ᵇ P := fun k =>
    { toFun := fun x j => iteratedFDeriv ℝ j.1 (diffQuotient (h0 k) e f) x.1
      continuous_toFun := continuous_pi fun j => by
        have hcont : ContinuousOn (iteratedFDeriv ℝ j.1 (diffQuotient (h0 k) e f)) U := by
          have hj : (j.1 : ℕ∞ω) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.2
          have h := (hcd (h0 k) (hh0_pos k) (hh0_le k)).continuousOn_iteratedFDerivWithin hj
            hU.uniqueDiffOn
          exact h.congr fun x hx => (iteratedFDerivWithin_of_isOpen j.1 hU hx).symm
        exact (hcont.mono hKU).domRestrict
      map_bounded' := ⟨2 * M, fun x y => by
        refine (dist_le_norm_add_norm _ _).trans ?_
        have hnx : ‖fun j : Fin (m + 1) =>
            iteratedFDeriv ℝ j.1 (diffQuotient (h0 k) e f) x.1‖ ≤ M :=
          (pi_norm_le_iff_of_nonneg M.coe_nonneg).2 fun j =>
            hM (h0 k) (hh0_pos k) (hh0_le k) j.1 (Nat.le_of_lt_succ j.2) x.1 x.2
        have hny : ‖fun j : Fin (m + 1) =>
            iteratedFDeriv ℝ j.1 (diffQuotient (h0 k) e f) y.1‖ ≤ M :=
          (pi_norm_le_iff_of_nonneg M.coe_nonneg).2 fun j =>
            hM (h0 k) (hh0_pos k) (hh0_le k) j.1 (Nat.le_of_lt_succ j.2) y.1 y.2
        linarith⟩ }
  have hin_ball : ∀ (g : K →ᵇ P) (x : K), g ∈ Set.range Fk → g x ∈ closedBall (0 : P) M := by
    rintro _ x ⟨k, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg M.coe_nonneg).2 fun j =>
      hM (h0 k) (hh0_pos k) (hh0_le k) j.1 (Nat.le_of_lt_succ j.2) x.1 x.2
  have hequi : Equicontinuous ((↑) : Set.range Fk → K → P) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hcont_pow : ContinuousAt (fun t : ℝ => (H : ℝ) * t ^ (α : ℝ)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr α.coe_nonneg))
    have hpow0 : (H : ℝ) * (0 : ℝ) ^ (α : ℝ) = 0 := by
      simp [Real.zero_rpow (NNReal.coe_pos.2 hα).ne']
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.1 hcont_pow (ε / 2) (by positivity)
    set δ : ℝ := min δ₁ (ε / (2 * (M + 1)))
    have hδ : 0 < δ := lt_min hδ₁ (div_pos hε (by positivity))
    refine ⟨δ, hδ, ?_⟩
    rintro y hy ⟨_, k, rfl⟩
    rw [dist_pi_lt_iff hε]
    intro j
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.2) with hj_eq | hj_lt
    · -- Top order `j = m`: use uniform `α`-Hölder bound on `K`.
      obtain rfl : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hj_eq
      have hHol := hH (h0 k) (hh0_pos k) (hh0_le k)
      have hdist := hHol.dist_le x.2 y.2
      have hxy : dist x.1 y.1 < δ₁ := by
        change dist x y < δ₁
        rw [dist_comm]
        exact hy.trans_le (min_le_left _ _)
      have hbound : (H : ℝ) * dist x.1 y.1 ^ (α : ℝ) < ε / 2 := by
        have hlt := hball₁ (x := dist x.1 y.1)
          (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hxy)
        rw [hpow0, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
        exact hlt
      exact (hdist.trans_lt hbound).trans (half_lt_self hε)
    · -- Lower order `j < m`: Lipschitz with constant `M` on the convex compact ball `K`.
      have hcdj := hcd (h0 k) (hh0_pos k) (hh0_le k)
      have hdiff : ∀ z ∈ K, DifferentiableAt ℝ
          (iteratedFDeriv ℝ j.1 (diffQuotient (h0 k) e f)) z := fun z hz =>
        (hcdj.contDiffAt (hU.mem_nhds (hKU hz))).differentiableAt_iteratedFDeriv
          (by exact_mod_cast hj_lt)
      have hder : ∀ z ∈ K,
          ‖fderiv ℝ (iteratedFDeriv ℝ j.1 (diffQuotient (h0 k) e f)) z‖ ≤ M := fun z hz => by
        rw [norm_fderiv_iteratedFDeriv]
        exact hM (h0 k) (hh0_pos k) (hh0_le k) (j.1 + 1) hj_lt z hz
      have hmvt := (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => (hdiff z hz).hasFDerivAt.hasFDerivWithinAt) hder y.2 x.2
      rw [← dist_eq_norm, ← dist_eq_norm] at hmvt
      have hxy : dist x.1 y.1 < ε / (2 * (M + 1)) := by
        change dist x y < ε / (2 * (M + 1))
        rw [dist_comm]
        exact hy.trans_le (min_le_right _ _)
      calc dist (Fk k x j) (Fk k y j) ≤ M * dist x.1 y.1 := hmvt
        _ ≤ (M + 1) * dist x.1 y.1 := by gcongr; linarith
        _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hxy (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  have hcomp : IsCompact (closure (Set.range Fk)) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : P) M) (isCompact_closedBall 0 M)
      (Set.range Fk) hin_ball hequi
  obtain ⟨L, -, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun k => subset_closure (Set.mem_range_self k))
  let hseq : ℕ → ℝ := fun k => h0 (φ k)
  let G : ∀ j : Fin (m + 1), E → (E [×j.1]→L[ℝ] F) := fun j x =>
    if hx : x ∈ K then L ⟨x, hx⟩ j else 0
  refine ⟨hseq, G, fun k => hh0_pos (φ k), fun k => hh0_le (φ k),
    hh0_lim.comp hφ_mono.tendsto_atTop, fun j => ?_, fun j => ?_⟩
  · have hLcont : Continuous (fun x : K => L x j) := (continuous_apply j).comp L.continuous
    exact continuousOn_iff_continuous_domRestrict.2
      (hLcont.congr fun x => by
        dsimp only [Set.domRestrict, G]
        split_ifs with h
        · rfl
        · exact absurd x.2 h)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hφ_lim ε hε
    refine eventually_atTop.2 ⟨N, fun k hk x hx => ?_⟩
    have hdist : dist (Fk (φ k)) L < ε := hN k hk
    have hpt : dist (Fk (φ k) ⟨x, hx⟩ j) (L ⟨x, hx⟩ j) ≤ dist (Fk (φ k)) L := by
      have h1 : dist (Fk (φ k) ⟨x, hx⟩ j) (L ⟨x, hx⟩ j) ≤ dist (Fk (φ k) ⟨x, hx⟩) (L ⟨x, hx⟩) :=
        dist_le_pi_dist (Fk (φ k) ⟨x, hx⟩) (L ⟨x, hx⟩) j
      exact h1.trans (BoundedContinuousFunction.dist_coe_le_dist _)
    have heq : G j x = L ⟨x, hx⟩ j := by
      dsimp only [G]
      split_ifs with h
      · rfl
      · exact absurd hx h
    rw [heq, dist_comm]
    exact hpt.trans_lt hdist

private lemma diffQuotient_coord_limit {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} {α M H : ℝ≥0} (hα : 0 < α) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r h₀ : ℝ} (hr : 0 < r) (hh₀ : 0 < h₀)
    (hKU : closedBall x₀ r ⊆ U) {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiffOn ℝ m f U) (i : Fin d)
    (hcd : ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ContDiffOn ℝ m (diffQuotient h (EuclideanSpace.single i 1) f) U)
    (hM : ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ j ≤ m, ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ j (diffQuotient h (EuclideanSpace.single i 1) f) x‖ ≤ M)
    (hH : ∀ h : ℝ, 0 < h → h ≤ h₀ →
      HolderOnWith H α (iteratedFDeriv ℝ m
        (diffQuotient h (EuclideanSpace.single i 1) f)) (closedBall x₀ r)) :
    ∃ (Gi : EuclideanSpace ℝ (Fin d) → F)
      (gmi : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) [×m]→L[ℝ] F)),
      ContinuousOn Gi (ball x₀ r) ∧
      (∀ x ∈ ball x₀ r,
        HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single i 1)) (Gi x) 0) ∧
      ContDiffOn ℝ m Gi (ball x₀ r) ∧
      (∀ x ∈ ball x₀ r, iteratedFDeriv ℝ m Gi x = gmi x) ∧
      (∀ x ∈ ball x₀ r, ‖gmi x‖ ≤ M) ∧
      HolderOnWith H α gmi (ball x₀ r) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set E := ball x₀ r
  have hBK : B ⊆ closedBall x₀ r := ball_subset_closedBall
  have hBU : B ⊆ U := hBK.trans hKU
  obtain ⟨hseq, G, hhpos, hhle, hhlim, hGcont, hGunif⟩ :=
    diffQuotient_subseq_converges hα hU hr hh₀ hKU hcd hM hH
  let Gi : E → F := fun x =>
    (continuousMultilinearCurryFin0 ℝ E F) (G ⟨0, Nat.succ_pos m⟩ x)
  have hGi_cont : ContinuousOn Gi B :=
    (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn
      ((hGcont ⟨0, Nat.succ_pos m⟩).mono hBK)
  have hGi_unif : TendstoUniformlyOn
      (fun k x => diffQuotient (hseq k) (EuclideanSpace.single i 1) f x) Gi atTop B := by
    have h0 := ((continuousMultilinearCurryFin0 ℝ E F).isometry.uniformContinuous
      |>.comp_tendstoUniformlyOn ((hGunif ⟨0, Nat.succ_pos m⟩).mono hBK))
    rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
    intro ε hε
    filter_upwards [h0 ε hε] with k hk x hx
    have hkx := hk x hx
    change dist (Gi x) ((continuousMultilinearCurryFin0 ℝ E F)
      (iteratedFDeriv ℝ 0 (diffQuotient (hseq k) (EuclideanSpace.single i 1) f) x)) < ε at hkx
    rw [iteratedFDeriv_zero_eq_comp] at hkx
    simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using hkx
  have hGi_deriv : ∀ x ∈ B,
      HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single i 1)) (Gi x) 0 := fun x hx =>
    hasDerivAt_of_tendstoUniformlyOn_diffQuotient (hf.continuousOn.mono hBU) hGi_cont hx
      hhpos hhlim hGi_unif
  let p : E → FormalMultilinearSeries ℝ E F := fun x j =>
    if hj : j < m + 1 then G ⟨j, hj⟩ x else 0
  have hp_series : HasFTaylorSeriesUpToOn m Gi p B := by
    constructor
    · intro x _
      dsimp only [p, Gi]
      have hlt0 : 0 < m + 1 := Nat.succ_pos m
      have hp0 : (if hj : 0 < m + 1 then G ⟨0, hj⟩ x else 0) = G ⟨0, hlt0⟩ x := by
        split_ifs; rfl
      rw [hp0, ContinuousMultilinearMap.curry0_apply, continuousMultilinearCurryFin0_apply]
    · intro j hj x hx
      have hj' : j < m := by exact_mod_cast hj
      have hlt : j < m + 1 := Nat.lt_succ_of_lt hj'
      have hlt1 : j + 1 < m + 1 := Nat.succ_lt_succ hj'
      have hfun : (fun y => p y j) = G ⟨j, hlt⟩ := by
        funext y; dsimp only [p]; split_ifs; rfl
      have hderiv : ∀ k (y : E), y ∈ B →
          HasFDerivAt (fun z => iteratedFDeriv ℝ j (diffQuotient (hseq k)
            (EuclideanSpace.single i 1) f) z)
            ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F)
              (iteratedFDeriv ℝ (j + 1) (diffQuotient (hseq k)
                (EuclideanSpace.single i 1) f) y)) y := by
        intro k y hy
        have hcd_k := hcd (hseq k) (hhpos k) (hhle k)
        have hdiff := (hcd_k.contDiffAt (hU.mem_nhds (hBU hy))).differentiableAt_iteratedFDeriv
          (by exact_mod_cast hj')
        simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
          LinearIsometryEquiv.apply_symm_apply] using hdiff.hasFDerivAt
      have hlim_deriv : TendstoUniformlyOn
          (fun k y => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F)
            (iteratedFDeriv ℝ (j + 1) (diffQuotient (hseq k)
              (EuclideanSpace.single i 1) f) y))
          (fun y => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F)
            (G ⟨j + 1, hlt1⟩ y)) atTop B :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E)
          F).isometry.uniformContinuous.comp_tendstoUniformlyOn
            ((hGunif ⟨j + 1, hlt1⟩).mono hBK)
      have hlim_val : ∀ y ∈ B, Tendsto
          (fun k => iteratedFDeriv ℝ j (diffQuotient (hseq k)
            (EuclideanSpace.single i 1) f) y) atTop (𝓝 (G ⟨j, hlt⟩ y)) := fun y hy =>
        ((hGunif ⟨j, hlt⟩).tendsto_at (hBK hy))
      have hd := hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hlim_deriv hderiv hlim_val hx
      have hp_succ : p x (j + 1) = G ⟨j + 1, hlt1⟩ x := by
        dsimp only [p]; split_ifs; rfl
      rw [hfun, hp_succ]
      exact hd.hasFDerivWithinAt
    · intro j hj
      have hj' : j ≤ m := by exact_mod_cast hj
      have hlt : j < m + 1 := Nat.lt_succ_of_le hj'
      have hfun : (fun y => p y j) = G ⟨j, hlt⟩ := by
        funext y; dsimp only [p]; split_ifs; rfl
      rw [hfun]
      exact (hGcont ⟨j, hlt⟩).mono hBK
  have hGi_cd : ContDiffOn ℝ m Gi B := hp_series.contDiffOn
  have hGi_iter : ∀ x ∈ B, iteratedFDeriv ℝ m Gi x = G ⟨m, Nat.lt_succ_self m⟩ x := by
    intro x hx
    rw [← iteratedFDerivWithin_of_isOpen m isOpen_ball hx]
    have heq := (hp_series.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl
      isOpen_ball.uniqueDiffOn hx).symm
    rw [heq]
    dsimp only [p]
    have hltm : m < m + 1 := Nat.lt_succ_self m
    split_ifs; rfl
  have hgm_bound : ∀ x ∈ B, ‖G ⟨m, Nat.lt_succ_self m⟩ x‖ ≤ M := by
    intro x hx
    have hlim := ((hGunif ⟨m, Nat.lt_succ_self m⟩).tendsto_at (hBK hx)).norm
    refine le_of_tendsto hlim (eventually_atTop.2 ⟨0, fun k _ => ?_⟩)
    exact hM (hseq k) (hhpos k) (hhle k) m le_rfl x (hBK hx)
  have hgm_hol : HolderOnWith H α (G ⟨m, Nat.lt_succ_self m⟩) B :=
    HolderOnWith.of_tendsto (l := (atTop : Filter ℕ))
      (u := fun k x => iteratedFDeriv ℝ m (diffQuotient (hseq k) (EuclideanSpace.single i 1) f) x)
      (fun x hx => (hGunif ⟨m, Nat.lt_succ_self m⟩).tendsto_at (hBK hx))
      (eventually_atTop.2 ⟨0, fun k _ => (hH (hseq k) (hhpos k) (hhle k)).mono hBK⟩)
  exact ⟨Gi, G ⟨m, Nat.lt_succ_self m⟩, hGi_cont, hGi_deriv, hGi_cd, hGi_iter, hgm_bound,
    hgm_hol⟩

private lemma contDiffOn_succ_of_basis_hasDerivAt {d m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsOpen B) {f : EuclideanSpace ℝ (Fin d) → F}
    {Gi : Fin d → EuclideanSpace ℝ (Fin d) → F}
    (hGi_cont : ∀ i, ContinuousOn (Gi i) B)
    (hGi_deriv : ∀ i, ∀ x ∈ B,
      HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single i 1)) (Gi i x) 0)
    (hGi_cd : ∀ i, ContDiffOn ℝ m (Gi i) B) :
    ContDiffOn ℝ (m + 1 : ℕ) f B ∧
      ∀ i : Fin d, EqOn (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) (Gi i) B := by
  have hf_fderiv : ∀ x ∈ B, HasFDerivAt f
      (∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (Gi i x)) x :=
    fun x hx => hasFDerivAt_of_continuousOn_basis_hasDerivAt hB hGi_cont
      (fun x hx i => hGi_deriv i x hx) hx
  have hf_diff : DifferentiableOn ℝ f B := fun x hx =>
    (hf_fderiv x hx).differentiableAt.differentiableWithinAt
  have hf_deriv_eq : ∀ x ∈ B, ∀ y : EuclideanSpace ℝ (Fin d),
      fderiv ℝ f x y = ∑ i : Fin d, y i • Gi i x := fun x hx y => by
    rw [(hf_fderiv x hx).fderiv]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
  have hf_deriv_single : ∀ i : Fin d,
      EqOn (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) (Gi i) B := by
    intro i x hx; dsimp only; rw [hf_deriv_eq x hx, Finset.sum_eq_single i]
    · simp only [PiLp.single_apply, ↓reduceIte, one_smul]
    · intro j _ hji; simp only [PiLp.single_apply, hji, ↓reduceIte, zero_smul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨?_, hf_deriv_single⟩
  rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 by norm_cast]
  refine (contDiffOn_succ_iff_fderiv_apply hB.uniqueDiffOn).2
    ⟨hf_diff, fun h => absurd h WithTop.coe_ne_top, fun y => ?_⟩
  have heq : EqOn (fun x => fderivWithin ℝ f B x y)
      (fun x => ∑ i : Fin d, y i • Gi i x) B := fun x hx => by
    dsimp only; rw [fderivWithin_of_isOpen hB hx, hf_deriv_eq x hx y]
  exact (ContDiffOn.sum fun i _ => ((hGi_cd i).const_smul (y i))).congr heq

private lemma norm_sum_smul_init_le {d m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Fin d → (EuclideanSpace ℝ (Fin d) [×m]→L[ℝ] F)} {C : ℝ}
    (hL : ∀ i, ‖L i‖ ≤ C) (v : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    ‖∑ i : Fin d, (v (Fin.last m) i) • L i (Fin.init v)‖ ≤ (d * C) * ∏ j, ‖v j‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin d, ‖(v (Fin.last m) i) • L i (Fin.init v)‖
      ≤ ∑ _i : Fin d, ‖v (Fin.last m)‖ * (C * ∏ j, ‖Fin.init v j‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hvi : |v (Fin.last m) i| ≤ ‖v (Fin.last m)‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v (Fin.last m)) i
        have hgi : ‖L i (Fin.init v)‖ ≤ C * ∏ j, ‖Fin.init v j‖ :=
          (L i).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hL i)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        exact mul_le_mul hvi hgi (norm_nonneg _) (norm_nonneg _)
    _ = (d * C : ℝ) * ∏ j : Fin (m + 1), ‖v j‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Fin.prod_univ_castSucc]; simp only [Fin.init, Fin.last]; ring

/-- **Difference-Quotient Regularity Upgrade on a Ball.** If `f` is `C^m` on an open set `U`
containing `closedBall x₀ r` (`r > 0`) and for every standard basis vector `eᵢ`, the difference
quotients `diffQuotient h eᵢ f` (`0 < h ≤ h₀`) are `C^m` on `U` with uniform `C^{m,α}` bounds
`M, H` on `closedBall x₀ r`, then `f` is `C^{m+1}` on `ball x₀ r` with `‖D^{m+1} f‖ ≤ d * M`
and `HolderOnWith (d * H) α (iteratedFDeriv ℝ (m + 1) f) (ball x₀ r)`. -/
theorem contDiffOn_succ_and_holderOnWith_of_diffQuotient_ball {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} {α M H : ℝ≥0} (hα : 0 < α) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r h₀ : ℝ} (hr : 0 < r) (hh₀ : 0 < h₀)
    (hKU : closedBall x₀ r ⊆ U) {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiffOn ℝ m f U)
    (hcd : ∀ (i : Fin d) (h : ℝ), 0 < h → h ≤ h₀ →
      ContDiffOn ℝ m (diffQuotient h (EuclideanSpace.single i 1) f) U)
    (hM : ∀ (i : Fin d) (h : ℝ), 0 < h → h ≤ h₀ → ∀ j ≤ m, ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ j (diffQuotient h (EuclideanSpace.single i 1) f) x‖ ≤ M)
    (hH : ∀ (i : Fin d) (h : ℝ), 0 < h → h ≤ h₀ →
      HolderOnWith H α (iteratedFDeriv ℝ m
        (diffQuotient h (EuclideanSpace.single i 1) f)) (closedBall x₀ r)) :
    ContDiffOn ℝ (m + 1 : ℕ) f (ball x₀ r) ∧
      (∀ x ∈ ball x₀ r, ‖iteratedFDeriv ℝ (m + 1) f x‖ ≤ d * M) ∧
      HolderOnWith (d * H) α (iteratedFDeriv ℝ (m + 1) f) (ball x₀ r) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set E := ball x₀ r
  have hcoord : ∀ i : Fin d, ∃ (Gi : E → F) (gmi : E → (E [×m]→L[ℝ] F)),
      ContinuousOn Gi B ∧
      (∀ x ∈ B, HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single i 1)) (Gi x) 0) ∧
      ContDiffOn ℝ m Gi B ∧ (∀ x ∈ B, iteratedFDeriv ℝ m Gi x = gmi x) ∧
      (∀ x ∈ B, ‖gmi x‖ ≤ M) ∧ HolderOnWith H α gmi B :=
    fun i => diffQuotient_coord_limit hα hU hr hh₀ hKU hf i (hcd i) (hM i) (hH i)
  choose Gi gmi hGi_cont hGi_deriv hGi_cd hGi_iter hgm_bound hgm_hol using hcoord
  obtain ⟨hf_succ, hf_deriv_single⟩ :=
    contDiffOn_succ_of_basis_hasDerivAt isOpen_ball hGi_cont hGi_deriv hGi_cd
  have hm_eval (x : E) (hx : x ∈ B) (v : Fin (m + 1) → E) :
      iteratedFDeriv ℝ (m + 1) f x v =
        ∑ i : Fin d, (v (Fin.last m) i) • (gmi i x (Fin.init v)) := by
    have hcd_x : ContDiffAt ℝ (m + 1) f x := hf_succ.contDiffAt (isOpen_ball.mem_nhds hx)
    have heq_f (i : Fin d) :
        iteratedFDeriv ℝ m (fun z => fderiv ℝ f z (EuclideanSpace.single i 1)) x (Fin.init v) =
          gmi i x (Fin.init v) := by
      have hev : (fun z => fderiv ℝ f z (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] Gi i :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun z hz => hf_deriv_single i hz
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, hGi_iter i x hx]
    have hlast : v (Fin.last m) = ∑ i : Fin d, (v (Fin.last m) i) • EuclideanSpace.single i 1 := by
      ext j; rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one]
      · intro i _ hij; simp only [hij.symm, ↓reduceIte, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hmap : iteratedFDeriv ℝ (m + 1) f x v =
        (iteratedFDeriv ℝ m (fderiv ℝ f) x (Fin.init v)) (v (Fin.last m)) := by
      rw [iteratedFDeriv_succ_apply_right]
    conv_lhs => rw [hmap, hlast, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; congr 1
    rw [← heq_f i, hcd_x.iteratedFDeriv_fderiv_apply_eq_iteratedFDeriv_snoc
      (EuclideanSpace.single i 1) (Fin.init v),
      iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  refine ⟨hf_succ, fun x hx => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  · refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [hm_eval x hx v]
    exact norm_sum_smul_init_le (fun i => hgm_bound i x hx) v
  · rw [dist_eq_norm]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [sub_apply, hm_eval x hx v, hm_eval y hy v, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub, ← sub_apply]
    refine (norm_sum_smul_init_le (C := (H : ℝ) * dist x y ^ (α : ℝ))
      (L := fun i => gmi i x - gmi i y)
      (fun i => by rw [← dist_eq_norm]; exact (hgm_hol i).dist_le hx hy) v).trans_eq ?_
    push_cast
    ring

/-- **Difference-Quotient Regularity Upgrade on an Open Domain.** If `f` is `C^m` on an open set
`Ω ⊆ EuclideanSpace ℝ (Fin d)` and on every compact `K ⊆ Ω` the difference quotients along the
standard basis vectors have uniform `C^{m,α}` bounds for small positive steps, then `f` is
locally `C^{m+1,α}` on `Ω`. -/
theorem locallyContDiffHolderOn_succ_of_diffQuotient {d m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {α : ℝ≥0} (hα : 0 < α) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ m f Ω)
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ h₀ > 0, ∃ M H : ℝ≥0,
      (∀ (i : Fin d) (h : ℝ), 0 < h → h ≤ h₀ →
        (∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (diffQuotient h (EuclideanSpace.single i 1) f) x‖ ≤
          M) ∧
        HolderOnWith H α (iteratedFDeriv ℝ m
          (diffQuotient h (EuclideanSpace.single i 1) f)) K)) :
    LocallyContDiffHolderOn (m + 1) α f Ω := by
  have hlocal : ∀ x ∈ Ω, ∃ r > 0, ∃ Hx : ℝ≥0,
      ContDiffOn ℝ (m + 1 : ℕ) f (ball x r) ∧
      HolderOnWith Hx α (iteratedFDeriv ℝ (m + 1) f) (ball x r) := by
    intro x hx
    obtain ⟨R, hR0, hRΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
    set r : ℝ := R / 4
    have hr0 : 0 < r := by positivity
    have hK_sub : closedBall x (2 * r) ⊆ Ω :=
      (closedBall_subset_ball (by simp only [r]; linarith)).trans hRΩ
    obtain ⟨h₀, hh₀, M, H, hMH⟩ := hbdd (closedBall x r)
      ((closedBall_subset_closedBall (by linarith)).trans hK_sub) (isCompact_closedBall x r)
    set h₁ : ℝ := min h₀ (r / 2)
    have hh₁ : 0 < h₁ := lt_min hh₀ (by positivity)
    have hU_sub : ball x (3 / 2 * r) ⊆ Ω :=
      (ball_subset_ball (by simp only [r]; linarith)).trans hRΩ
    have hcd : ∀ (i : Fin d) (h : ℝ), 0 < h → h ≤ h₁ →
        ContDiffOn ℝ m (diffQuotient h (EuclideanSpace.single i 1) f) (ball x (3 / 2 * r)) := by
      intro i h hh0 hhh1
      refine contDiffOn_diffQuotient h _ hf hU_sub fun y hy => hRΩ ?_
      rw [mem_ball] at hy ⊢
      have hsingle : ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ ≤ 1 := by
        rw [PiLp.norm_single, norm_one]
      have hle : ‖h • EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ ≤ r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hh0.le]
        exact (mul_le_mul_of_nonneg_left hsingle hh0.le).trans
          (by simpa only [mul_one] using hhh1.trans (min_le_right _ _))
      calc dist (y + h • EuclideanSpace.single i 1) x
          ≤ dist (y + h • EuclideanSpace.single i 1) y + dist y x := dist_triangle _ _ _
        _ = ‖h • EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ + dist y x := by
            rw [dist_eq_norm, add_sub_cancel_left]
        _ < r / 2 + 3 / 2 * r := add_lt_add_of_le_of_lt hle hy
        _ < R := by simp only [r]; linarith
    obtain ⟨hcd_ball, -, hhol_ball⟩ := contDiffOn_succ_and_holderOnWith_of_diffQuotient_ball
      hα isOpen_ball hr0 hh₁ (closedBall_subset_ball (by linarith)) (hf.mono hU_sub) hcd
      (fun i h hh0 hhh1 => (hMH i h hh0 (hhh1.trans (min_le_left _ _))).1)
      (fun i h hh0 hhh1 => (hMH i h hh0 (hhh1.trans (min_le_left _ _))).2)
    exact ⟨r, hr0, d * H, hcd_ball, hhol_ball⟩
  refine ⟨contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun K hKΩ hK => ?_⟩
  · obtain ⟨r, hr0, -, hcd_ball, -⟩ := hlocal x hx
    exact ⟨ball x r, isOpen_ball, mem_ball_self hr0, hcd_ball.mono inter_subset_right⟩
  · have hloc_K : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0,
        HolderOnWith L α (iteratedFDeriv ℝ (m + 1) f) (ball x r) := fun x hx => by
      obtain ⟨r, hr0, L, -, hL⟩ := hlocal x (hKΩ hx)
      exact ⟨r, hr0, L, hL⟩
    obtain ⟨δ, hδ, L, -, hL, -⟩ := hK.exists_holderOnWith_thickening_and_norm_le hloc_K
    exact ⟨L, hL.mono (self_subset_thickening hδ K)⟩

end Upgrade

end PDE.Schauder

end
