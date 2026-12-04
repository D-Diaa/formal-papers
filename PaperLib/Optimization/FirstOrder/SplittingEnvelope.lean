/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Forward–Backward and Douglas–Rachford Envelopes in Hilbert Spaces

Real-valued forward–backward (`FB`) and Douglas–Rachford (`DR`) splitting envelopes associated with
a structured composite objective $F(x) = f(x) + g(x)$ on a real Hilbert space $H$, where
$f : H \to \mathbb{R}$ is differentiable with $L$-Lipschitz gradient $\nabla f : H \to H$ and
$g : H \to \overline{\mathbb{R}}$ is proper, lower semicontinuous, and convex:

1. **Operators and envelopes**: forward–backward step
   $p_\mu(x) = \mathrm{prox}_{\mu g}(x - \mu \nabla f(x))$ (`Optimization.fbStep`), generalized
   gradient mapping $G_\mu(x) = \mu^{-1}(x - p_\mu(x))$ (`Optimization.fbGradMap`), quadratic
   majorant $J_\mu(x, y)$ (`Optimization.fbMajorant`), forward–backward envelope
   $\mathcal{F}_\mu(x)$ (`Optimization.fbEnvelope`), and Douglas–Rachford envelope
   $\mathcal{D}_\mu(z) = \mathcal{F}_\mu(\mathrm{prox}_{\mu f}(z))$ (`Optimization.drEnvelope`).
2. **Quadratic-majorant representation, sandwich bounds, and differentiability**:
   representation $\mathcal{F}_\mu(x) = F(p_\mu(x)) - \mu\langle \nabla f(x), G_\mu(x)\rangle +
   \frac{\mu}{2}\|G_\mu(x)\|^2$ (`Optimization.fbEnvelope_eq_sub_inner_add_norm_sq`), sandwich
   inequalities $F(p_\mu(x)) \le \mathcal{F}_\mu(x) \le F(x)$
   (`Optimization.compositeObj_fbStep_le_fbEnvelope`, `Optimization.fbEnvelope_le_compositeObj`),
   and gradient formula $\nabla \mathcal{F}_\mu(x) = (I - \mu \nabla^2 f(x)) G_\mu(x)$
   (`Optimization.hasGradientAt_fbEnvelope`).
3. **Convex quadratic smooth component**: when
   $f(x) = \frac{1}{2}\langle Q x, x\rangle + \langle q, x\rangle$ for a bounded symmetric
   operator $Q$ satisfying $m I \preceq Q \preceq L I$ ($0 \le m \le L$, $0 < \mu < 1/L$), exact
   strong convexity and smoothness constants $\tilde{m}, \tilde{L}$ of both $\mathcal{F}_\mu$ and
   $\mathcal{D}_\mu$ (`Optimization.fbEnvelope_quadratic_strongConvexOn`,
   `Optimization.fbEnvelope_quadratic_hasLipschitzGrad`,
   `Optimization.drEnvelope_quadratic_strongConvexOn`,
   `Optimization.drEnvelope_quadratic_hasLipschitzGrad`).
4. **Non-vacuity and sharpness witnesses**: concrete calculations on $\mathbb{R}$ verifying exact
   values and tightness of the smoothness and strong convexity constants.

## Main declarations

- `Optimization.fbStep`, `Optimization.fbGradMap`, `Optimization.fbMajorant`,
  `Optimization.fbEnvelope`, `Optimization.drEnvelope`.
- `Optimization.fbEnvelope_eq_sub_inner_add_norm_sq`,
  `Optimization.compositeObj_fbStep_le_fbEnvelope`, `Optimization.fbEnvelope_le_compositeObj`,
  `Optimization.hasGradientAt_fbEnvelope`.
- `Optimization.fbEnvelope_quadratic_strongConvexOn`,
  `Optimization.fbEnvelope_quadratic_hasLipschitzGrad`,
  `Optimization.drEnvelope_quadratic_strongConvexOn`,
  `Optimization.drEnvelope_quadratic_hasLipschitzGrad`.
- `Optimization.exists_nontrivial_fbEnvelope_real`,
  `Optimization.not_strongConvexOn_fbEnvelope_quadratic_of_gt`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Optimization

/-! ### Definitions of FB and DR Envelopes -/

section EnvelopeDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward–backward proximal-gradient step
$p_\mu(x) = \mathrm{prox}_{\mu g}(x - \mu \nabla f(x))$. -/
@[expose] def fbStep (g : H → EReal) (gradF : H → H) (μ : ℝ) (x : H) : H :=
  VariationalAnalysis.proximalOp g μ.toNNReal (x - μ • gradF x)

/-- Definitional unfolding of `Optimization.fbStep`. -/
theorem fbStep_def (g : H → EReal) (gradF : H → H) (μ : ℝ) (x : H) :
    fbStep g gradF μ x = VariationalAnalysis.proximalOp g μ.toNNReal (x - μ • gradF x) := rfl

/-- Generalized gradient mapping $G_\mu(x) = \mu^{-1}(x - p_\mu(x))$ (and $0$ when $\mu \le 0$). -/
@[expose] def fbGradMap (g : H → EReal) (gradF : H → H) (μ : ℝ) (x : H) : H :=
  if μ ≤ 0 then 0 else μ⁻¹ • (x - fbStep g gradF μ x)

/-- Definitional unfolding of `Optimization.fbGradMap`. -/
theorem fbGradMap_def (g : H → EReal) (gradF : H → H) (μ : ℝ) (x : H) :
    fbGradMap g gradF μ x = if μ ≤ 0 then 0 else μ⁻¹ • (x - fbStep g gradF μ x) := rfl

/-- Evaluation of `Optimization.fbGradMap` for `0 < μ`. -/
@[simp]
theorem fbGradMap_of_pos (g : H → EReal) (gradF : H → H) {μ : ℝ} (hμ : 0 < μ) (x : H) :
    fbGradMap g gradF μ x = μ⁻¹ • (x - fbStep g gradF μ x) := by
  rw [fbGradMap_def]
  exact ite_eq_right_iff.2 fun h ↦ absurd hμ (not_lt.2 h)

/-- Relation `fbStep g gradF μ x = x - μ • fbGradMap g gradF μ x` for `0 < μ`. -/
theorem fbStep_eq_sub_smul_fbGradMap (g : H → EReal) (gradF : H → H) {μ : ℝ} (hμ : 0 < μ)
    (x : H) : fbStep g gradF μ x = x - μ • fbGradMap g gradF μ x := by
  rw [fbGradMap_of_pos g gradF hμ x, smul_inv_smul₀ hμ.ne', sub_sub_cancel]

/-- Forward–backward quadratic majorant
$J_\mu(x, y) = f(x) + g(y) + \frac{1}{2\mu}\|y - (x - \mu\nabla f(x))\|^2
- \frac{\mu}{2}\|\nabla f(x)\|^2$. -/
@[expose] def fbMajorant (f : H → ℝ) (g : H → EReal) (gradF : H → H) (μ : ℝ) (x y : H) : ℝ :=
  f x + (g y).toReal + ‖y - (x - μ • gradF x)‖ ^ 2 / (2 * μ) - (μ / 2) * ‖gradF x‖ ^ 2

/-- Definitional unfolding of `Optimization.fbMajorant`. -/
@[simp]
theorem fbMajorant_def (f : H → ℝ) (g : H → EReal) (gradF : H → H) (μ : ℝ) (x y : H) :
    fbMajorant f g gradF μ x y =
      f x + (g y).toReal + ‖y - (x - μ • gradF x)‖ ^ 2 / (2 * μ) - (μ / 2) * ‖gradF x‖ ^ 2 := rfl

/-- Real-valued forward–backward envelope
$\mathcal{F}_\mu(x) = f(x) + \mathcal{M}_{\mu g}(x - \mu \nabla f(x))
- \frac{\mu}{2}\|\nabla f(x)\|^2$. -/
@[expose] def fbEnvelope (f : H → ℝ) (g : H → EReal) (gradF : H → H) (μ : ℝ) (x : H) : ℝ :=
  f x + (TauCeti.moreauYosida g μ.toNNReal (x - μ • gradF x)).toReal - (μ / 2) * ‖gradF x‖ ^ 2

/-- Definitional unfolding of `Optimization.fbEnvelope`. -/
@[simp]
theorem fbEnvelope_def (f : H → ℝ) (g : H → EReal) (gradF : H → H) (μ : ℝ) (x : H) :
    fbEnvelope f g gradF μ x =
      f x + (TauCeti.moreauYosida g μ.toNNReal (x - μ • gradF x)).toReal -
        (μ / 2) * ‖gradF x‖ ^ 2 := rfl

/-- Real-valued Douglas–Rachford envelope
$\mathcal{D}_\mu(z) = \mathcal{F}_\mu(\mathrm{prox}_{\mu f}(z))$. -/
@[expose] def drEnvelope (f : H → ℝ) (g : H → EReal) (gradF : H → H) (μ : ℝ) (z : H) : ℝ :=
  fbEnvelope f g gradF μ (VariationalAnalysis.proximalOp (fun x ↦ (f x : EReal)) μ.toNNReal z)

/-- Definitional unfolding of `Optimization.drEnvelope`. -/
@[simp]
theorem drEnvelope_def (f : H → ℝ) (g : H → EReal) (gradF : H → H) (μ : ℝ) (z : H) :
    drEnvelope f g gradF μ z =
      fbEnvelope f g gradF μ
        (VariationalAnalysis.proximalOp (fun x ↦ (f x : EReal)) μ.toNNReal z) := rfl

end EnvelopeDefs

/-! ### Representation, Sandwich Inequalities, and Differentiability -/

section EnvelopeCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toNNReal_pos {μ : ℝ} (hμ : 0 < μ) : (0 : ℝ≥0) < μ.toNNReal :=
  Real.toNNReal_pos.2 hμ

private lemma coe_toNNReal_of_pos {μ : ℝ} (hμ : 0 < μ) : (μ.toNNReal : ℝ) = μ :=
  Real.coe_toNNReal μ hμ.le

/-- `fbEnvelope f g gradF μ x` equals `fbMajorant f g gradF μ x (fbStep g gradF μ x)`. -/
theorem fbEnvelope_eq_fbMajorant_fbStep (f : H → ℝ) {g : H → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (gradF : H → H) {μ : ℝ} (hμ : 0 < μ) (x : H) :
    fbEnvelope f g gradF μ x = fbMajorant f g gradF μ x (fbStep g gradF μ x) := by
  have hτ : (0 : ℝ≥0) < μ.toNNReal := toNNReal_pos hμ
  rw [fbEnvelope_def, fbMajorant_def, fbStep_def,
    VariationalAnalysis.toReal_moreauYosida_eq hg_prop hg_conv hg_lsc hτ,
    coe_toNNReal_of_pos hμ, norm_sub_rev]
  ring

/-- Equivalent representation of the forward–backward envelope in terms of `fbStep` and
`fbGradMap`:
$\mathcal{F}_\mu(x) = f(x) + g(p_\mu(x)) - \mu \langle \nabla f(x), G_\mu(x)\rangle
+ \frac{\mu}{2}\|G_\mu(x)\|^2$. -/
theorem fbEnvelope_eq_sub_inner_add_norm_sq (f : H → ℝ) {g : H → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (gradF : H → H) {μ : ℝ} (hμ : 0 < μ) (x : H) :
    fbEnvelope f g gradF μ x =
      f x + (g (fbStep g gradF μ x)).toReal -
        μ * ⟪gradF x, fbGradMap g gradF μ x⟫ + (μ / 2) * ‖fbGradMap g gradF μ x‖ ^ 2 := by
  rw [fbEnvelope_eq_fbMajorant_fbStep f hg_prop hg_conv hg_lsc gradF hμ x, fbMajorant_def]
  have hp : fbStep g gradF μ x = x - μ • fbGradMap g gradF μ x :=
    fbStep_eq_sub_smul_fbGradMap g gradF hμ x
  have hdiff : fbStep g gradF μ x - (x - μ • gradF x) =
      μ • (gradF x - fbGradMap g gradF μ x) := by
    rw [hp, smul_sub]; abel
  have hnorm : ‖fbStep g gradF μ x - (x - μ • gradF x)‖ ^ 2 =
      μ ^ 2 * (‖gradF x‖ ^ 2 - 2 * ⟪gradF x, fbGradMap g gradF μ x⟫ +
        ‖fbGradMap g gradF μ x‖ ^ 2) := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow, norm_sub_sq_real]
  rw [hnorm]
  field_simp [hμ.ne']
  ring

/-- Subdifferential inclusion $G_\mu(x) - \nabla f(x) \in \partial g(p_\mu(x))$. -/
theorem fbGradMap_sub_mem_subdifferential {g : H → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (gradF : H → H) {μ : ℝ} (hμ : 0 < μ) (x : H) :
    fbGradMap g gradF μ x - gradF x ∈
      TauCeti.subdifferential (innerₗ H) g (fbStep g gradF μ x) := by
  have hτ : (0 : ℝ≥0) < μ.toNNReal := toNNReal_pos hμ
  have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    hg_prop hg_conv hg_lsc hτ (x - μ • gradF x)
  rw [coe_toNNReal_of_pos hμ, ← fbStep_def] at hsub
  have heq : μ⁻¹ • ((x - μ • gradF x) - fbStep g gradF μ x) =
      fbGradMap g gradF μ x - gradF x := by
    rw [fbGradMap_of_pos g gradF hμ x, sub_right_comm, smul_sub, inv_smul_smul₀ hμ.ne']
  rwa [heq] at hsub

/-- Lower sandwich inequality $F(p_\mu(x)) \le \mathcal{F}_\mu(x)$ whenever $0 < \mu$ and
$\mu L \le 1$. -/
theorem compositeObj_fbStep_le_fbEnvelope {L μ : ℝ} {f : H → ℝ} {g : H → EReal} {gradF : H → H}
    (hLip : TauCeti.HasLipschitzGrad L f gradF)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hμ : 0 < μ) (hμL : μ * L ≤ 1) (x : H) :
    TauCeti.compositeObj f g (fbStep g gradF μ x) ≤ fbEnvelope f g gradF μ x := by
  rw [fbEnvelope_eq_fbMajorant_fbStep f hg_prop hg_conv hg_lsc gradF hμ x, fbMajorant_def,
    TauCeti.compositeObj_def]
  set p := fbStep g gradF μ x
  have hdesc := hLip.apply_le_add_inner_add_div_norm_sq x p
  have hnorm : ‖p - (x - μ • gradF x)‖ ^ 2 =
      ‖p - x‖ ^ 2 + 2 * μ * ⟪gradF x, p - x⟫ + μ ^ 2 * ‖gradF x‖ ^ 2 := by
    have hrew : p - (x - μ • gradF x) = (p - x) + μ • gradF x := by abel
    rw [hrew, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow,
      real_inner_comm]
    ring
  rw [hnorm]
  have hL_mul : L * μ ≤ 1 := by linarith [mul_comm μ L]
  have hsq_le : L / 2 * ‖p - x‖ ^ 2 ≤ ‖p - x‖ ^ 2 / (2 * μ) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ zero_lt_two (by positivity)]
    nlinarith [sq_nonneg ‖p - x‖]
  have hcancel : f x + (g p).toReal +
      (‖p - x‖ ^ 2 + 2 * μ * ⟪gradF x, p - x⟫ + μ ^ 2 * ‖gradF x‖ ^ 2) / (2 * μ) -
      μ / 2 * ‖gradF x‖ ^ 2 =
      f x + ⟪gradF x, p - x⟫ + ‖p - x‖ ^ 2 / (2 * μ) + (g p).toReal := by
    field_simp [hμ.ne']; ring
  linarith

omit [CompleteSpace H] in
/-- Upper sandwich inequality $\mathcal{F}_\mu(x) \le F(x)$ at any point $x \in \mathrm{dom}(g)$
when $0 < \mu$. -/
theorem fbEnvelope_le_compositeObj (f : H → ℝ) {g : H → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (gradF : H → H) {μ : ℝ} (hμ : 0 < μ) {x : H} (hx : g x ≠ ⊤) :
    fbEnvelope f g gradF μ x ≤ TauCeti.compositeObj f g x := by
  have hτ : (0 : ℝ≥0) < μ.toNNReal := toNNReal_pos hμ
  rw [fbEnvelope_def, TauCeti.compositeObj_def]
  have hbot : TauCeti.moreauYosida g μ.toNNReal (x - μ • gradF x) ≠ ⊥ :=
    VariationalAnalysis.moreauYosida_ne_bot hg_prop hg_conv hg_lsc hτ _
  have hsub : TauCeti.moreauYosida g μ.toNNReal (x - μ • gradF x) ≤
      g x + ((‖(x - μ • gradF x) - x‖ ^ 2 / (2 * μ) : ℝ) : EReal) := by
    have h0 := TauCeti.moreauYosida_le g μ.toNNReal (x := x - μ • gradF x) (y := x)
      (edist_ne_top _ _)
    rwa [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, coe_toNNReal_of_pos hμ]
      at h0
  have hreal : (TauCeti.moreauYosida g μ.toNNReal (x - μ • gradF x)).toReal ≤
      (g x).toReal + ‖(x - μ • gradF x) - x‖ ^ 2 / (2 * μ) := by
    have h_eq : g x + ((‖(x - μ • gradF x) - x‖ ^ 2 / (2 * μ) : ℝ) : EReal) =
        (((g x).toReal + ‖(x - μ • gradF x) - x‖ ^ 2 / (2 * μ) : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hx (hg_prop.ne_bot x)]
      exact (EReal.coe_add _ _).symm
    rw [h_eq] at hsub
    exact (EReal.toReal_le_toReal hsub hbot (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)
  have hnorm : ‖(x - μ • gradF x) - x‖ ^ 2 / (2 * μ) = (μ / 2) * ‖gradF x‖ ^ 2 := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow]
    field_simp [hμ.ne']
  linarith

/-- Gradient formula for the forward–backward envelope: if $f$ has gradient $\nabla f$ at $x$ and
$\nabla f$ has symmetric Fréchet derivative $H_f$ at $x$, then
$\nabla \mathcal{F}_\mu(x) = (I - \mu H_f) G_\mu(x)$. -/
theorem hasGradientAt_fbEnvelope {f : H → ℝ} {g : H → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {gradF : H → H} {Hf : H →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {x : H}
    (hf_grad : HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hgrad_deriv : HasFDerivAt gradF Hf x) (hHf_symm : (Hf : H →ₗ[ℝ] H).IsSymmetric) :
    HasGradientAt (fbEnvelope f g gradF μ)
      ((ContinuousLinearMap.id ℝ H - μ • Hf) (fbGradMap g gradF μ x)) x := by
  have hτ : (0 : ℝ≥0) < μ.toNNReal := toNNReal_pos hμ
  let u : H → H := fun z ↦ z - μ • gradF z
  have hu : HasFDerivAt u (ContinuousLinearMap.id ℝ H - μ • Hf) x :=
    (hasFDerivAt_id x).sub (hgrad_deriv.const_smul μ)
  have hm_grad := VariationalAnalysis.hasGradientAt_toReal_moreauYosida
    hg_prop hg_conv hg_lsc hτ (u x)
  have hm_comp : HasFDerivAt
      (fun z ↦ (TauCeti.moreauYosida g μ.toNNReal (u z)).toReal)
      ((innerSL ℝ ((μ.toNNReal : ℝ)⁻¹ •
        (u x - VariationalAnalysis.proximalOp g μ.toNNReal (u x)))).comp
        (ContinuousLinearMap.id ℝ H - μ • Hf)) x :=
    hm_grad.hasFDerivAt.comp x hu
  have hnorm_deriv : HasFDerivAt (fun z ↦ (μ / 2) * ‖gradF z‖ ^ 2)
      ((μ / 2) • ((2 : ℕ) • (innerSL ℝ (gradF x)).comp Hf)) x :=
    hgrad_deriv.norm_sq.const_smul (μ / 2)
  have htot := (hf_grad.add hm_comp).sub hnorm_deriv
  rw [hasGradientAt_iff_hasFDerivAt]
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hHf_symm' : ∀ a b : H, ⟪Hf a, b⟫ = ⟪a, Hf b⟫ := fun a b ↦ hHf_symm a b
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hsymm_v : ⟪gradF x, Hf v⟫ = ⟪Hf (gradF x), v⟫ := (hHf_symm' (gradF x) v).symm
  have hsymm_w : ∀ w : H, ⟪w, v - μ • Hf v⟫ = ⟪w - μ • Hf w, v⟫ := fun w ↦ by
    simp only [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
      RCLike.conj_to_real]
    rw [hHf_symm' w v]
  rw [hsymm_w, hsymm_v, coe_toNNReal_of_pos hμ]
  have hgm : μ⁻¹ • (u x - VariationalAnalysis.proximalOp g μ.toNNReal (u x)) =
      fbGradMap g gradF μ x - gradF x := by
    dsimp only [u]
    rw [fbGradMap_of_pos g gradF hμ x, fbStep_def, sub_right_comm, smul_sub, inv_smul_smul₀ hμ.ne']
  rw [hgm, map_sub]
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  ring

end EnvelopeCalculus

/-! ### Smoothness and Strong Convexity Constants for Convex Quadratic Smooth Part -/

section QuadraticModuli

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma quad_hasFDerivAt (Q : H →L[ℝ] H) (hQ : (Q : H →ₗ[ℝ] H).IsSymmetric) (q x : H) :
    HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ⟪Q z, z⟫ + ⟪q, z⟫) (innerSL ℝ (Q x + q)) x := by
  have hbil : HasFDerivAt (fun z ↦ ⟪Q z, z⟫) (innerSL ℝ (Q x + Q x)) x := by
    have h0 := HasFDerivAt.inner (𝕜 := ℝ) Q.hasFDerivAt (hasFDerivAt_id x)
    refine h0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, inner_add_left]
    have hQv : ⟪Q v, x⟫ = ⟪v, Q x⟫ := hQ v x
    rw [id_eq, hQv, real_inner_comm v (Q x)]
  have hlin : HasFDerivAt (fun z ↦ ⟪q, z⟫) (innerSL ℝ q) x := by
    simpa using (innerSL ℝ q).hasFDerivAt
  refine ((hbil.const_smul (1 / 2 : ℝ)).add hlin).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, innerSL_apply_apply, inner_add_left, smul_eq_mul]
  ring

omit [CompleteSpace H] in
private lemma symmetric_opNorm_le {T : H →L[ℝ] H} (hT : (T : H →ₗ[ℝ] H).IsSymmetric)
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ v : H, |⟪T v, v⟫| ≤ c * ‖v‖ ^ 2) : ‖T‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound T hc fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    by_cases hTv : T v = 0
    · rw [hTv, norm_zero]
      exact mul_nonneg hc hv_pos.le
    · have hTv_pos : 0 < ‖T v‖ := norm_pos_iff.2 hTv
      let t : ℝ := Real.sqrt (‖T v‖ / ‖v‖)
      have ht_pos : 0 < t := Real.sqrt_pos.2 (div_pos hTv_pos hv_pos)
      have ht_sq : t ^ 2 = ‖T v‖ / ‖v‖ := Real.sq_sqrt (div_nonneg hTv_pos.le hv_pos.le)
      have hpol : 4 * ‖T v‖ ^ 2 = ⟪T (t • v + t⁻¹ • T v), t • v + t⁻¹ • T v⟫ -
          ⟪T (t • v - t⁻¹ • T v), t • v - t⁻¹ • T v⟫ := by
        have hTv_symm : ⟪T (T v), v⟫ = ⟪T v, T v⟫ := hT (T v) v
        simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
          inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real]
        rw [hTv_symm, real_inner_self_eq_norm_sq]
        field_simp [ht_pos.ne']
        ring
      have h1 := (abs_le.1 (hbound (t • v + t⁻¹ • T v))).2
      have h2 := (abs_le.1 (hbound (t • v - t⁻¹ • T v))).1
      have hpar : ‖t • v + t⁻¹ • T v‖ ^ 2 + ‖t • v - t⁻¹ • T v‖ ^ 2 =
          2 * (‖t • v‖ ^ 2 + ‖t⁻¹ • T v‖ ^ 2) := by
        rw [norm_add_sq_real, norm_sub_sq_real]; ring
      have h4 : 4 * ‖T v‖ ^ 2 ≤ 2 * c * (t ^ 2 * ‖v‖ ^ 2 + t⁻¹ ^ 2 * ‖T v‖ ^ 2) := by
        have hsum_norm : ‖t • v‖ ^ 2 + ‖t⁻¹ • T v‖ ^ 2 =
            t ^ 2 * ‖v‖ ^ 2 + t⁻¹ ^ 2 * ‖T v‖ ^ 2 := by
          simp [norm_smul, Real.norm_of_nonneg ht_pos.le,
            Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le), mul_pow]
        nlinarith
      have hsub : t ^ 2 * ‖v‖ ^ 2 + t⁻¹ ^ 2 * ‖T v‖ ^ 2 = 2 * ‖T v‖ * ‖v‖ := by
        rw [inv_pow, ht_sq]
        field_simp [hv_pos.ne', hTv_pos.ne']
        ring
      rw [hsub] at h4
      nlinarith

private lemma affine_nonneg_of_endpoints {A C m L lam : ℝ}
    (hm : m ≤ lam) (hL : lam ≤ L) (hBm : 0 ≤ A * m + C) (hBL : 0 ≤ A * L + C) :
    0 ≤ A * lam + C := by
  rcases eq_or_lt_of_le (hm.trans hL) with hEq | hLt
  · have hml : lam = m := by linarith
    rwa [hml]
  · have hcomb : (L - m) * (A * lam + C) =
        (L - lam) * (A * m + C) + (lam - m) * (A * L + C) := by ring
    have hnonneg : 0 ≤ (L - m) * (A * lam + C) := by
      rw [hcomb]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hL) hBm) (mul_nonneg (sub_nonneg.2 hm) hBL)
    exact nonneg_of_mul_nonneg_right hnonneg (sub_pos.2 hLt)

omit [CompleteSpace H] in
private lemma convexOn_of_monotone_grad {ψ : H → ℝ} {g : H → H}
    (hderiv : ∀ x : H, HasFDerivAt ψ (innerSL ℝ (g x)) x)
    (hmono : ∀ x y : H, 0 ≤ ⟪g x - g y, x - y⟫) : ConvexOn ℝ Set.univ ψ := by
  have hsup : ∀ x y : H, ψ x + ⟪g x, y - x⟫ ≤ ψ y := by
    intro x y
    let γ : ℝ → H := fun t ↦ x + t • (y - x)
    let φ : ℝ → ℝ := fun t ↦ ψ (γ t) - (ψ x + t * ⟪g x, y - x⟫)
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (⟪g (γ t) - g x, y - x⟫) t := by
      intro t _
      have hγ : HasDerivAt γ (y - x) t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      have h1 := (hderiv (γ t)).comp_hasDerivAt t hγ
      have h2 : HasDerivAt (fun s : ℝ ↦ ψ x + s * ⟪g x, y - x⟫) ⟪g x, y - x⟫ t := by
        simpa using ((hasDerivAt_id t).mul_const _).const_add (ψ x)
      refine (h1.sub h2).congr_deriv ?_
      simp [innerSL_apply_apply, inner_sub_left]
    have hφ_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ ⟪g (γ t) - g x, y - x⟫ := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp [γ]
      · have hγ_sub : γ t - x = t • (y - x) := by simp [γ]
        have hm := hmono (γ t) x
        rw [hγ_sub, inner_smul_right] at hm
        exact nonneg_of_mul_nonneg_right hm ht_pos
    have hint : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Icc
    have hφ_mono : MonotoneOn φ (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [hint] at ht
          exact (hφ_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [hint] at ht
          rw [(hφ_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
          exact hφ_nonneg t ⟨ht.1.le, ht.2⟩)
    have h01 := hφ_mono (Set.left_mem_Icc.2 zero_le_one)
      (Set.right_mem_Icc.2 zero_le_one) zero_le_one
    simp only [φ, γ, zero_smul, add_zero, zero_mul, sub_self, one_smul, add_sub_cancel,
      one_mul] at h01
    linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z : H := a • x + b • y
  have h1 := hsup z x
  have h2 := hsup z y
  have hcomb : a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫ = 0 := by
    have hlin : a • (x - z) + b • (y - z) = 0 := by
      dsimp only [z]
      calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
          = (a • x + b • y) - (a + b) • (a • x + b • y) := by module
        _ = 0 := by rw [hab, one_smul, sub_self]
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hlin, inner_zero_right]
  have h1a := mul_le_mul_of_nonneg_left h1 ha
  have h2b := mul_le_mul_of_nonneg_left h2 hb
  have hsum : a * ψ z + b * ψ z = ψ z := by linear_combination ψ z * hab
  simp only [smul_eq_mul]
  linarith

private lemma quad_prox_affine {f : H → ℝ} {Q : H →L[ℝ] H} {q : H} {m L μ : ℝ}
    (hm0 : 0 ≤ m) (hμ : 0 < μ)
    (hQ_symm : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hQ_bound : ∀ v : H, m * ‖v‖ ^ 2 ≤ ⟪Q v, v⟫ ∧ ⟪Q v, v⟫ ≤ L * ‖v‖ ^ 2)
    (hf : ∀ x : H, f x = (1 / 2 : ℝ) * ⟪Q x, x⟫ + ⟪q, x⟫) :
    let P : H → H := fun z ↦ VariationalAnalysis.proximalOp (fun x ↦ (f x : EReal)) μ.toNNReal z
    ∀ z₁ z₂ : H, z₁ - z₂ = (P z₁ - P z₂) + μ • Q (P z₁ - P z₂) := by
  intro P z₁ z₂
  let gradF : H → H := fun x ↦ Q x + q
  have hf_prop : VariationalAnalysis.IsProperPotential (fun x ↦ (f x : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hf_grad : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradF x)) x := fun x ↦ by
    have heq : f = fun z ↦ (1 / 2 : ℝ) * ⟪Q z, z⟫ + ⟪q, z⟫ := funext hf
    rw [heq]; exact quad_hasFDerivAt Q hQ_symm q x
  have hf_conv : ConvexOn ℝ Set.univ f :=
    convexOn_of_monotone_grad hf_grad fun x y ↦ by
      have hid : ⟪gradF x - gradF y, x - y⟫ = ⟪Q (x - y), x - y⟫ := by
        dsimp only [gradF]; simp [map_sub]
      rw [hid]; nlinarith [(hQ_bound (x - y)).1, sq_nonneg ‖x - y‖]
  have hf_lsc : LowerSemicontinuous (fun x ↦ (f x : EReal)) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous
      (continuous_iff_continuousAt.2 fun x ↦ (hf_grad x).continuousAt).lowerSemicontinuous
      (fun _ _ h ↦ EReal.coe_le_coe_iff.2 h)
  have hf_epi : Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ p.2} := by
    simpa using hf_conv.convex_epigraph
  have hτ : (0 : ℝ≥0) < μ.toNNReal := toNNReal_pos hμ
  have hs1 := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    hf_prop hf_epi hf_lsc hτ z₁
  have hs2 := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    hf_prop hf_epi hf_lsc hτ z₂
  rw [coe_toNNReal_of_pos hμ,
    TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf_conv (hf_grad _)] at hs1 hs2
  have heq1 : z₁ - P z₁ = μ • gradF (P z₁) := by rw [← smul_inv_smul₀ hμ.ne' (z₁ - P z₁), hs1]
  have heq2 : z₂ - P z₂ = μ • gradF (P z₂) := by rw [← smul_inv_smul₀ hμ.ne' (z₂ - P z₂), hs2]
  dsimp only [P, gradF] at heq1 heq2 ⊢
  calc z₁ - z₂ = (VariationalAnalysis.proximalOp (fun x ↦ (f x : EReal)) μ.toNNReal z₁ -
          VariationalAnalysis.proximalOp (fun x ↦ (f x : EReal)) μ.toNNReal z₂) +
          ((z₁ - VariationalAnalysis.proximalOp (fun x ↦ (f x : EReal)) μ.toNNReal z₁) -
          (z₂ - VariationalAnalysis.proximalOp (fun x ↦ (f x : EReal)) μ.toNNReal z₂)) := by abel
    _ = _ := by rw [heq1, heq2, ← smul_sub, add_sub_add_right_eq_sub, map_sub]

omit [CompleteSpace H] in
private lemma quad_op_norm_sq_le {Q : H →L[ℝ] H} {m L : ℝ}
    (hm0 : 0 ≤ m) (hmL : m ≤ L) (hQ_symm : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hQ_bound : ∀ v : H, m * ‖v‖ ^ 2 ≤ ⟪Q v, v⟫ ∧ ⟪Q v, v⟫ ≤ L * ‖v‖ ^ 2) (d : H) :
    ‖Q d‖ ^ 2 ≤ (m + L) * ⟪Q d, d⟫ - m * L * ‖d‖ ^ 2 := by
  have hQ_symm' : ∀ a b : H, ⟪Q a, b⟫ = ⟪a, Q b⟫ := fun a b ↦ hQ_symm a b
  let T : H →L[ℝ] H := Q - m • ContinuousLinearMap.id ℝ H
  have hT_symm : (T : H →ₗ[ℝ] H).IsSymmetric := fun a b ↦ by
    change ⟪Q a - m • a, b⟫ = ⟪a, Q b - m • b⟫
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [hQ_symm' a b, real_inner_comm b a]
  have hT_bound : ∀ v : H, 0 ≤ ⟪T v, v⟫ ∧ ⟪T v, v⟫ ≤ (L - m) * ‖v‖ ^ 2 := fun v ↦ by
    have hTv : ⟪T v, v⟫ = ⟪Q v, v⟫ - m * ‖v‖ ^ 2 := by
      simp [T, inner_sub_left, inner_smul_left]
    rw [hTv]
    exact ⟨by linarith [(hQ_bound v).1], by linarith [(hQ_bound v).2]⟩
  have hT_norm_sq : ‖T d‖ ^ 2 ≤ (L - m) * ⟪T d, d⟫ := by
    rcases eq_or_lt_of_le (sub_nonneg.2 hmL) with hLm | hLm
    · have hTd0 : ⟪T d, d⟫ = 0 := le_antisymm (by nlinarith [(hT_bound d).2]) (hT_bound d).1
      have hTT0 : ⟪T (T d), T d⟫ ≤ 0 := by nlinarith [(hT_bound (T d)).2]
      by_contra hpos_T
      have hpos_T' : (L - m) * ⟪T d, d⟫ < ‖T d‖ ^ 2 := not_le.mp hpos_T
      have hTd_sq_pos : 0 < ‖T d‖ ^ 2 := by nlinarith
      let t : ℝ := 1 / ‖T d‖ ^ 2
      have ht_pos : 0 < t := one_div_pos.2 hTd_sq_pos
      have h0 := (hT_bound (d - t • T d)).1
      have hexp_t : ⟪T (d - t • T d), d - t • T d⟫ =
          ⟪T d, d⟫ - 2 * t * ⟪T d, T d⟫ + t ^ 2 * ⟪T (T d), T d⟫ := by
        have hTTd : ⟪T (T d), d⟫ = ⟪T d, T d⟫ := hT_symm (T d) d
        simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real]
        rw [hTTd]
        ring
      rw [hexp_t, real_inner_self_eq_norm_sq, hTd0] at h0
      have ht_cancel : t * ‖T d‖ ^ 2 = 1 := one_div_mul_cancel hTd_sq_pos.ne'
      nlinarith [sq_nonneg t]
    · let t : ℝ := (L - m)⁻¹
      have ht_pos : 0 < t := inv_pos.2 hLm
      have h0 := (hT_bound (d - t • T d)).1
      have hexp_t : ⟪T (d - t • T d), d - t • T d⟫ =
          ⟪T d, d⟫ - 2 * t * ⟪T d, T d⟫ + t ^ 2 * ⟪T (T d), T d⟫ := by
        have hTTd : ⟪T (T d), d⟫ = ⟪T d, T d⟫ := hT_symm (T d) d
        simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real]
        rw [hTTd]
        ring
      rw [hexp_t, real_inner_self_eq_norm_sq] at h0
      have hTT_le : ⟪T (T d), T d⟫ ≤ (L - m) * ‖T d‖ ^ 2 := (hT_bound (T d)).2
      have h_inv : t ^ 2 * ((L - m) * ‖T d‖ ^ 2) = t * ‖T d‖ ^ 2 := by
        dsimp only [t]; rw [sq, mul_assoc, inv_mul_cancel_left₀ hLm.ne']
      have h_le_inv : t * ‖T d‖ ^ 2 ≤ ⟪T d, d⟫ := by
        nlinarith [sq_nonneg t]
      have hmul := mul_le_mul_of_nonneg_left h_le_inv hLm.le
      dsimp only [t] at hmul
      rwa [mul_inv_cancel_left₀ hLm.ne'] at hmul
  have hTd_norm : ‖T d‖ ^ 2 = ‖Q d‖ ^ 2 - 2 * m * ⟪Q d, d⟫ + m ^ 2 * ‖d‖ ^ 2 := by
    change ‖Q d - m • d‖ ^ 2 = _
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hm0]
    ring
  have hTd_inn : ⟪T d, d⟫ = ⟪Q d, d⟫ - m * ‖d‖ ^ 2 := by
    simp [T, inner_sub_left, inner_smul_left]
  rw [hTd_norm, hTd_inn] at hT_norm_sq
  linarith [show (L - m) * (⟪Q d, d⟫ - m * ‖d‖ ^ 2) =
    (L - m) * ⟪Q d, d⟫ - m * (L - m) * ‖d‖ ^ 2 by ring]

private lemma fb_grad_quad_inner_ge {g : H → EReal} {Q : H →L[ℝ] H} {q : H} {μ : ℝ}
    (hμ : 0 < μ) (hQ_symm : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (x y : H) :
    ⟪Q (x - y), x - y⟫ - μ * ‖Q (x - y)‖ ^ 2 ≤
      ⟪(ContinuousLinearMap.id ℝ H - μ • Q) (fbGradMap g (fun z ↦ Q z + q) μ x) -
        (ContinuousLinearMap.id ℝ H - μ • Q) (fbGradMap g (fun z ↦ Q z + q) μ y), x - y⟫ := by
  let gradF : H → H := fun z ↦ Q z + q
  let H_fb : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - μ • Q
  let d : H := x - y
  let ux : H := x - μ • gradF x
  let uy : H := y - μ • gradF y
  have hud : ux - uy = H_fb d := by
    dsimp only [ux, uy, gradF, H_fb, d]
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]
    rw [map_sub Q x y]
    module
  have hτ : (0 : ℝ≥0) < μ.toNNReal := toNNReal_pos hμ
  have hfirm := VariationalAnalysis.isFirmlyNonexpansive_id_sub_proximalOp
    hg_prop hg_conv hg_lsc hτ ux uy
  let p : H := VariationalAnalysis.proximalOp g μ.toNNReal ux -
    VariationalAnalysis.proximalOp g μ.toNNReal uy
  let w : H := (ux - VariationalAnalysis.proximalOp g μ.toNNReal ux) -
    (uy - VariationalAnalysis.proximalOp g μ.toNNReal uy)
  have hpw : p + w = H_fb d := by
    dsimp only [p, w]; rw [← hud]; abel
  have hw_bound : ‖w‖ ^ 2 ≤ ⟪w, H_fb d⟫ := by
    have hfirm' : ‖w‖ ^ 2 + ‖p‖ ^ 2 ≤ ‖H_fb d‖ ^ 2 := by
      dsimp only [p, w] at hfirm ⊢
      simp only [sub_sub_cancel] at hfirm
      rw [← hud]
      exact hfirm
    have hexp : ‖H_fb d‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, w⟫ + ‖w‖ ^ 2 := by
      rw [← hpw, norm_add_sq_real]
    have hpw_nonneg : 0 ≤ ⟪p, w⟫ := by linarith
    calc ‖w‖ ^ 2 ≤ ⟪p, w⟫ + ‖w‖ ^ 2 := le_add_of_nonneg_left hpw_nonneg
      _ = ⟪w, p + w⟫ := by rw [inner_add_right, real_inner_comm p w, real_inner_self_eq_norm_sq]
      _ = ⟪w, H_fb d⟫ := by rw [hpw]
  have hG_diff : μ • (fbGradMap g gradF μ x - fbGradMap g gradF μ y) = μ • Q d + w := by
    rw [fbGradMap_of_pos g gradF hμ x, fbGradMap_of_pos g gradF hμ y,
      ← smul_sub, smul_inv_smul₀ hμ.ne', fbStep_def, fbStep_def]
    dsimp only [w, ux, uy, gradF, d]
    rw [map_sub Q x y]
    module
  have hQ_symm' : ∀ a b : H, ⟪Q a, b⟫ = ⟪a, Q b⟫ := fun a b ↦ hQ_symm a b
  have hH_symm : (H_fb : H →ₗ[ℝ] H).IsSymmetric := fun a b ↦ by
    change ⟪a - μ • Q a, b⟫ = ⟪a, b - μ • Q b⟫
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [hQ_symm' a b]
  have hinner_eq : ⟪H_fb (fbGradMap g gradF μ x) - H_fb (fbGradMap g gradF μ y), d⟫ =
      ⟪H_fb (Q d), d⟫ + μ⁻¹ * ⟪w, H_fb d⟫ := by
    have hQ_comm : H_fb (Q d) = Q (H_fb d) := by
      simp only [H_fb, sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul]
    have h1 : H_fb (fbGradMap g gradF μ x) - H_fb (fbGradMap g gradF μ y) =
        H_fb (Q d) + μ⁻¹ • H_fb w := by
      rw [← map_sub, ← inv_smul_smul₀ hμ.ne' (fbGradMap g gradF μ x - fbGradMap g gradF μ y),
        map_smul, hG_diff, map_add, map_smul, smul_add, smul_smul,
        inv_mul_cancel₀ hμ.ne', one_smul]
    have hHw : ⟪H_fb w, d⟫ = ⟪w, H_fb d⟫ := hH_symm w d
    have hHQd : ⟪H_fb (Q d), d⟫ = ⟪Q d, H_fb d⟫ := hH_symm (Q d) d
    rw [h1, inner_add_left, inner_smul_left, RCLike.conj_to_real, hHw, hHQd]
  have hexp : ⟪H_fb (Q d), d⟫ = ⟪Q d, d⟫ - μ * ‖Q d‖ ^ 2 := by
    have hQQ : ⟪Q (Q d), d⟫ = ⟪Q d, Q d⟫ := hQ_symm' (Q d) d
    simp only [H_fb, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rw [hQQ, real_inner_self_eq_norm_sq]
  have hw_nonneg : 0 ≤ μ⁻¹ * ⟪w, H_fb d⟫ :=
    mul_nonneg (inv_nonneg.2 hμ.le) ((sq_nonneg ‖w‖).trans hw_bound)
  change ⟪Q d, d⟫ - μ * ‖Q d‖ ^ 2 ≤ ⟪H_fb (fbGradMap g gradF μ x) - H_fb (fbGradMap g gradF μ y), d⟫
  linarith

omit [CompleteSpace H] in
private lemma strongConvexOn_of_monotone_grad {ψ : H → ℝ} {g : H → H} {c : ℝ}
    (hderiv : ∀ x : H, HasFDerivAt ψ (innerSL ℝ (g x)) x)
    (hmono : ∀ x y : H, c * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫) :
    StrongConvexOn Set.univ c ψ := by
  refine strongConvexOn_iff_convex.2
    (convexOn_of_monotone_grad (g := fun x ↦ g x - c • x) (fun z ↦ ?_) (fun x y ↦ ?_))
  · have hnorm_d : HasFDerivAt (fun w : H ↦ c / 2 * ‖w‖ ^ 2) (innerSL ℝ (c • z)) z := by
      have hq : (fun w : H ↦ c / 2 * ‖w‖ ^ 2) =
          fun w : H ↦ (1 / 2 : ℝ) * ⟪(c • ContinuousLinearMap.id ℝ H) w, w⟫ + ⟪(0 : H), w⟫ :=
        funext fun w ↦ by
          simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, inner_zero_left, add_zero]
          ring
      rw [hq]
      have hsymm : ((c • ContinuousLinearMap.id ℝ H : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric :=
        fun a b ↦ by
          simp only [ContinuousLinearMap.coe_coe, smul_apply,
            ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real]
      simpa [smul_zero, add_zero] using
        quad_hasFDerivAt (c • ContinuousLinearMap.id ℝ H) hsymm 0 z
    refine ((hderiv z).sub hnorm_d).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [innerSL_apply_apply]
  · have hexp : ⟪(g x - c • x) - (g y - c • y), x - y⟫ =
        ⟪g x - g y, x - y⟫ - c * ‖x - y‖ ^ 2 := by
      simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      have hxy : c * ⟪x, x - y⟫ - c * ⟪y, x - y⟫ = c * ‖x - y‖ ^ 2 := by
        rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
    rw [hexp]; linarith [hmono x y]

/-- Strong convexity constant $\tilde{m} = \min\{(1 - \mu m)m, (1 - \mu L)L\}$ of the
forward–backward envelope $\mathcal{F}_\mu$ when $f(x) = \frac{1}{2}\langle Q x, x\rangle +
\langle q, x\rangle$ with $m I \preceq Q \preceq L I$ and $\mu \in (0, 1/L)$. -/
theorem fbEnvelope_quadratic_strongConvexOn {f : H → ℝ} {g : H → EReal}
    {Q : H →L[ℝ] H} {q : H} {m L μ : ℝ}
    (hm0 : 0 ≤ m) (hmL : m ≤ L) (hμ : 0 < μ) (_hμL : μ * L < 1)
    (hQ_symm : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hQ_bound : ∀ v : H, m * ‖v‖ ^ 2 ≤ ⟪Q v, v⟫ ∧ ⟪Q v, v⟫ ≤ L * ‖v‖ ^ 2)
    (hf : ∀ x : H, f x = (1 / 2 : ℝ) * ⟪Q x, x⟫ + ⟪q, x⟫)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g) :
    StrongConvexOn Set.univ (min ((1 - μ * m) * m) ((1 - μ * L) * L))
      (fbEnvelope f g (fun x ↦ Q x + q) μ) := by
  let gradF : H → H := fun x ↦ Q x + q
  let H_fb : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - μ • Q
  let mT : ℝ := min ((1 - μ * m) * m) ((1 - μ * L) * L)
  have hgrad_f : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradF x)) x := fun x ↦ by
    have heq : f = fun z ↦ (1 / 2 : ℝ) * ⟪Q z, z⟫ + ⟪q, z⟫ := funext hf
    rw [heq]; exact quad_hasFDerivAt Q hQ_symm q x
  have hfb_grad : ∀ x : H,
      HasFDerivAt (fbEnvelope f g gradF μ) (innerSL ℝ (H_fb (fbGradMap g gradF μ x))) x :=
    fun x ↦ (hasGradientAt_fbEnvelope hg_prop hg_conv hg_lsc hμ (hgrad_f x)
      (Q.hasFDerivAt.add_const q) hQ_symm).hasFDerivAt
  refine strongConvexOn_of_monotone_grad hfb_grad fun x y ↦ ?_
  let d : H := x - y
  have hfb_ge := fb_grad_quad_inner_ge (q := q) hμ hQ_symm hg_prop hg_conv hg_lsc x y
  by_cases hd0 : d = 0
  · have hxy : x = y := sub_eq_zero.1 hd0
    simp [hxy]
  · have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hd0)
    let lam : ℝ := ⟪Q d, d⟫ / ‖d‖ ^ 2
    have hlam_eq : ⟪Q d, d⟫ = lam * ‖d‖ ^ 2 := (div_mul_cancel₀ _ hd_pos.ne').symm
    have hlam_m : m ≤ lam := (le_div_iff₀ hd_pos).2 (hQ_bound d).1
    have hlam_L : lam ≤ L := (div_le_iff₀ hd_pos).2 (hQ_bound d).2
    have hquad_le := quad_op_norm_sq_le hm0 hmL hQ_symm hQ_bound d
    have haff : 0 ≤ (1 - μ * (m + L)) * lam + (μ * m * L - mT) := by
      refine affine_nonneg_of_endpoints hlam_m hlam_L ?_ ?_
      · have h0 : mT ≤ (1 - μ * m) * m := min_le_left _ _
        linarith [show (1 - μ * (m + L)) * m + (μ * m * L - mT) = (1 - μ * m) * m - mT by ring]
      · have h0 : mT ≤ (1 - μ * L) * L := min_le_right _ _
        linarith [show (1 - μ * (m + L)) * L + (μ * m * L - mT) = (1 - μ * L) * L - mT by ring]
    have hstep : mT * ‖d‖ ^ 2 ≤ ⟪Q d, d⟫ - μ * ‖Q d‖ ^ 2 := by
      have h0 : 0 ≤ ((1 - μ * (m + L)) * lam + (μ * m * L - mT)) * ‖d‖ ^ 2 :=
        mul_nonneg haff hd_pos.le
      calc mT * ‖d‖ ^ 2
          ≤ mT * ‖d‖ ^ 2 + ((1 - μ * (m + L)) * lam + (μ * m * L - mT)) * ‖d‖ ^ 2 :=
            le_add_of_nonneg_right h0
        _ = (1 - μ * (m + L)) * (lam * ‖d‖ ^ 2) + μ * m * L * ‖d‖ ^ 2 := by ring
        _ = (1 - μ * (m + L)) * ⟪Q d, d⟫ + μ * m * L * ‖d‖ ^ 2 := by rw [← hlam_eq]
        _ = ⟪Q d, d⟫ - μ * ((m + L) * ⟪Q d, d⟫ - m * L * ‖d‖ ^ 2) := by ring
        _ ≤ ⟪Q d, d⟫ - μ * ‖Q d‖ ^ 2 := by gcongr
    exact hstep.trans hfb_ge

/-- Strong convexity of the Douglas–Rachford envelope $\mathcal{D}_\mu(z) =
\mathcal{F}_\mu(\mathrm{prox}_{\mu f}(z))$ with constant
$\tilde{m} = \min\left\{\frac{(1 - \mu m)m}{(1 + \mu m)^2},\,
\frac{(1 - \mu L)L}{(1 + \mu L)^2}\right\}$ for convex quadratic $f$. -/
theorem drEnvelope_quadratic_strongConvexOn {f : H → ℝ} {g : H → EReal}
    {Q : H →L[ℝ] H} {q : H} {m L μ : ℝ}
    (hm0 : 0 ≤ m) (hmL : m ≤ L) (hμ : 0 < μ) (hμL : μ * L < 1)
    (hQ_symm : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hQ_bound : ∀ v : H, m * ‖v‖ ^ 2 ≤ ⟪Q v, v⟫ ∧ ⟪Q v, v⟫ ≤ L * ‖v‖ ^ 2)
    (hf : ∀ x : H, f x = (1 / 2 : ℝ) * ⟪Q x, x⟫ + ⟪q, x⟫)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g) :
    StrongConvexOn Set.univ
      (min ((1 - μ * m) * m / (1 + μ * m) ^ 2) ((1 - μ * L) * L / (1 + μ * L) ^ 2))
      (drEnvelope f g (fun x ↦ Q x + q) μ) := by
  let gradF : H → H := fun x ↦ Q x + q
  let mT : ℝ := min ((1 - μ * m) * m / (1 + μ * m) ^ 2) ((1 - μ * L) * L / (1 + μ * L) ^ 2)
  have hL0 : 0 ≤ L := hm0.trans hmL
  have h1m : 0 < 1 - μ * m := by nlinarith
  have h1pm : 0 < 1 + μ * m := by positivity
  have h1pL : 0 < 1 + μ * L := by positivity
  have hmT_nonneg : 0 ≤ mT := le_min
    (div_nonneg (mul_nonneg h1m.le hm0) (sq_nonneg _))
    (div_nonneg (mul_nonneg (by nlinarith) hL0) (sq_nonneg _))
  let P : H → H := fun z ↦ VariationalAnalysis.proximalOp (fun x ↦ (f x : EReal)) μ.toNNReal z
  have hP_aff := quad_prox_affine hm0 hμ hQ_symm hQ_bound hf
  have h_inj : ∀ u v : H, u + μ • Q u = v + μ • Q v → u = v := fun u v huv ↦ by
    have h0 : (u - v) + μ • Q (u - v) = 0 := by
      calc (u - v) + μ • Q (u - v) = (u - v) + (μ • Q u - μ • Q v) := by
            rw [map_sub Q u v, smul_sub]
        _ = (u + μ • Q u) - (v + μ • Q v) := by abel
        _ = 0 := sub_eq_zero.2 huv
    have hinner : ⟪(u - v) + μ • Q (u - v), u - v⟫ = 0 := by rw [h0, inner_zero_left]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq] at hinner
    have hQpos : 0 ≤ ⟪Q (u - v), u - v⟫ :=
      (mul_nonneg hm0 (sq_nonneg _)).trans (hQ_bound (u - v)).1
    have hnorm0 : ‖u - v‖ ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0))
  let P_lin : H →ₗ[ℝ] H :=
    { toFun := fun z ↦ P z - P 0
      map_add' := fun z₁ z₂ ↦ by
        refine h_inj _ _ ?_
        have h1 := hP_aff (z₁ + z₂) 0
        have h2 := hP_aff z₁ 0
        have h3 := hP_aff z₂ 0
        simp only [sub_zero] at h1 h2 h3
        rw [map_add Q, smul_add]
        calc P (z₁ + z₂) - P 0 + μ • Q (P (z₁ + z₂) - P 0)
            = z₁ + z₂ := h1.symm
          _ = (P z₁ - P 0 + μ • Q (P z₁ - P 0)) + (P z₂ - P 0 + μ • Q (P z₂ - P 0)) := by
              conv_lhs => rw [h2, h3]
          _ = P z₁ - P 0 + (P z₂ - P 0) + (μ • Q (P z₁ - P 0) + μ • Q (P z₂ - P 0)) := by abel
      map_smul' := fun c z ↦ by
        refine h_inj _ _ ?_
        have h1 := hP_aff (c • z) 0
        have h2 := hP_aff z 0
        simp only [sub_zero, RingHom.id_apply] at h1 h2 ⊢
        rw [map_smul Q, smul_smul, mul_comm μ c, ← smul_smul, ← smul_add, ← h2, ← h1] }
  have hP_lin_id : ∀ z : H, P_lin z + μ • Q (P_lin z) = z := fun z ↦ by
    have h0 := hP_aff z 0; simpa [P_lin] using h0.symm
  have hP_lin_bound : ∀ z : H, ‖P_lin z‖ ≤ (1 + μ * m)⁻¹ * ‖z‖ := fun z ↦ by
    have hinner : ⟪z, P_lin z⟫ = ‖P_lin z‖ ^ 2 + μ * ⟪Q (P_lin z), P_lin z⟫ := by
      calc ⟪z, P_lin z⟫ = ⟪P_lin z + μ • Q (P_lin z), P_lin z⟫ := by rw [hP_lin_id z]
        _ = ‖P_lin z‖ ^ 2 + μ * ⟪Q (P_lin z), P_lin z⟫ := by
            simp [inner_add_left, inner_smul_left]
    have hlower : (1 + μ * m) * ‖P_lin z‖ ^ 2 ≤ ⟪z, P_lin z⟫ := by
      nlinarith [(hQ_bound (P_lin z)).1, sq_nonneg ‖P_lin z‖]
    have hcs : ⟪z, P_lin z⟫ ≤ ‖z‖ * ‖P_lin z‖ := real_inner_le_norm z (P_lin z)
    by_cases hp0 : P_lin z = 0
    · rw [hp0, norm_zero]; positivity
    · have hp_pos : 0 < ‖P_lin z‖ := norm_pos_iff.2 hp0
      have hmul : (1 + μ * m) * ‖P_lin z‖ ≤ ‖z‖ := by nlinarith
      rwa [inv_mul_eq_div, le_div_iff₀' h1pm]
  let P_clm : H →L[ℝ] H := P_lin.mkContinuous (1 + μ * m)⁻¹ hP_lin_bound
  have hP_symm : P_lin.IsSymmetric := fun u v ↦ by
    have hu := hP_lin_id u
    have hv := hP_lin_id v
    have hQ_uv : ⟪Q (P_lin u), P_lin v⟫ = ⟪P_lin u, Q (P_lin v)⟫ := hQ_symm (P_lin u) (P_lin v)
    calc ⟪P_lin u, v⟫ = ⟪P_lin u, P_lin v + μ • Q (P_lin v)⟫ := by rw [hv]
      _ = ⟪P_lin u, P_lin v⟫ + μ * ⟪P_lin u, Q (P_lin v)⟫ := by
          simp only [inner_add_right, inner_smul_right]
      _ = ⟪P_lin u, P_lin v⟫ + μ * ⟪Q (P_lin u), P_lin v⟫ := by rw [← hQ_uv]
      _ = ⟪P_lin u + μ • Q (P_lin u), P_lin v⟫ := by
          simp [inner_add_left, inner_smul_left]
      _ = ⟪u, P_lin v⟫ := by rw [hu]
  have hP_hasFDeriv : ∀ z : H, HasFDerivAt P P_clm z := fun z ↦ by
    have heq : P = fun w ↦ P_clm w + P 0 := funext fun w ↦ by simp [P_clm, P_lin]
    rw [heq]; exact P_clm.hasFDerivAt.add_const (P 0)
  let H_fb : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - μ • Q
  let H_dr : H →L[ℝ] H := P_clm.comp H_fb
  have hgrad_f : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradF x)) x := fun x ↦ by
    have heq : f = fun z ↦ (1 / 2 : ℝ) * ⟪Q z, z⟫ + ⟪q, z⟫ := funext hf
    rw [heq]; exact quad_hasFDerivAt Q hQ_symm q x
  have hfb_grad : ∀ x : H,
      HasFDerivAt (fbEnvelope f g gradF μ) (innerSL ℝ (H_fb (fbGradMap g gradF μ x))) x :=
    fun x ↦ (hasGradientAt_fbEnvelope hg_prop hg_conv hg_lsc hμ (hgrad_f x)
      (Q.hasFDerivAt.add_const q) hQ_symm).hasFDerivAt
  have hdr_deriv : ∀ z : H,
      HasFDerivAt (drEnvelope f g gradF μ) (innerSL ℝ (H_dr (fbGradMap g gradF μ (P z)))) z := by
    intro z
    have hcomp := (hfb_grad (P z)).comp z (hP_hasFDeriv z)
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    change ⟪H_fb (fbGradMap g gradF μ (P z)), P_lin v⟫ =
      ⟪P_lin (H_fb (fbGradMap g gradF μ (P z))), v⟫
    exact (hP_symm _ _).symm
  refine strongConvexOn_of_monotone_grad hdr_deriv fun z₁ z₂ ↦ ?_
  let d : H := z₁ - z₂
  let dx : H := P z₁ - P z₂
  have hdx_eq : dx = P_lin d := by
    have hsub : P z₁ - P z₂ = P_lin (z₁ - z₂) := by
      rw [map_sub]; change P z₁ - P z₂ = (P z₁ - P 0) - (P z₂ - P 0); abel
    exact hsub
  have hd_eq : d = dx + μ • Q dx := by rw [hdx_eq]; exact (hP_lin_id d).symm
  have hinner_dr : ⟪H_dr (fbGradMap g gradF μ (P z₁)) -
      H_dr (fbGradMap g gradF μ (P z₂)), d⟫ =
      ⟪H_fb (fbGradMap g gradF μ (P z₁)) - H_fb (fbGradMap g gradF μ (P z₂)), dx⟫ := by
    change ⟪P_clm (H_fb (fbGradMap g gradF μ (P z₁))) -
        P_clm (H_fb (fbGradMap g gradF μ (P z₂))), d⟫ =
      ⟪H_fb (fbGradMap g gradF μ (P z₁)) - H_fb (fbGradMap g gradF μ (P z₂)), dx⟫
    rw [← map_sub, hdx_eq]
    exact hP_symm _ _
  rw [hinner_dr]
  have hfb_ge := fb_grad_quad_inner_ge (q := q) hμ hQ_symm hg_prop hg_conv hg_lsc (P z₁) (P z₂)
  have hd_norm_sq : ‖d‖ ^ 2 = ‖dx‖ ^ 2 + 2 * μ * ⟪Q dx, dx⟫ + μ ^ 2 * ‖Q dx‖ ^ 2 := by
    rw [hd_eq, norm_add_sq_real, inner_smul_right, real_inner_comm (Q dx) dx, norm_smul,
      Real.norm_of_nonneg hμ.le]
    ring
  by_cases hdx0 : dx = 0
  · have hd0 : d = 0 := by rw [hd_eq, hdx0, map_zero, smul_zero, add_zero]
    change mT * ‖d‖ ^ 2 ≤ ⟪H_fb (fbGradMap g gradF μ (P z₁)) -
      H_fb (fbGradMap g gradF μ (P z₂)), dx⟫
    rw [hd0, hdx0]
    simp
  · have hdx_pos : 0 < ‖dx‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hdx0)
    let lam : ℝ := ⟪Q dx, dx⟫ / ‖dx‖ ^ 2
    have hlam_eq : ⟪Q dx, dx⟫ = lam * ‖dx‖ ^ 2 := (div_mul_cancel₀ _ hdx_pos.ne').symm
    have hlam_m : m ≤ lam := (le_div_iff₀ hdx_pos).2 (hQ_bound dx).1
    have hlam_L : lam ≤ L := (div_le_iff₀ hdx_pos).2 (hQ_bound dx).2
    have hquad_le := quad_op_norm_sq_le hm0 hmL hQ_symm hQ_bound dx
    have hcoef_nonneg : 0 ≤ μ * (1 + μ * mT) :=
      mul_nonneg hμ.le (add_nonneg zero_le_one (mul_nonneg hμ.le hmT_nonneg))
    have haff : 0 ≤ ((1 - 2 * μ * mT) - μ * (1 + μ * mT) * (m + L)) * lam +
        (μ * (1 + μ * mT) * m * L - mT) := by
      refine affine_nonneg_of_endpoints hlam_m hlam_L ?_ ?_
      · have h0 : mT * (1 + μ * m) ^ 2 ≤ (1 - μ * m) * m :=
          (le_div_iff₀ (sq_pos_of_pos h1pm)).1 (min_le_left _ _)
        linarith [show ((1 - 2 * μ * mT) - μ * (1 + μ * mT) * (m + L)) * m +
            (μ * (1 + μ * mT) * m * L - mT) =
            (1 - μ * m) * m - mT * (1 + μ * m) ^ 2 by ring]
      · have h0 : mT * (1 + μ * L) ^ 2 ≤ (1 - μ * L) * L :=
          (le_div_iff₀ (sq_pos_of_pos h1pL)).1 (min_le_right _ _)
        linarith [show ((1 - 2 * μ * mT) - μ * (1 + μ * mT) * (m + L)) * L +
            (μ * (1 + μ * mT) * m * L - mT) =
            (1 - μ * L) * L - mT * (1 + μ * L) ^ 2 by ring]
    have hstep : mT * ‖d‖ ^ 2 ≤ ⟪Q dx, dx⟫ - μ * ‖Q dx‖ ^ 2 := by
      have h2 : μ * (1 + μ * mT) * ‖Q dx‖ ^ 2 ≤
          μ * (1 + μ * mT) * ((m + L) * ⟪Q dx, dx⟫ - m * L * ‖dx‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hquad_le hcoef_nonneg
      have hA : 0 ≤ μ * (1 + μ * mT) * ((m + L) * ⟪Q dx, dx⟫ - m * L * ‖dx‖ ^ 2) -
          μ * (1 + μ * mT) * ‖Q dx‖ ^ 2 := sub_nonneg.2 h2
      have hB : 0 ≤ (((1 - 2 * μ * mT) - μ * (1 + μ * mT) * (m + L)) * lam +
          (μ * (1 + μ * mT) * m * L - mT)) * ‖dx‖ ^ 2 := mul_nonneg haff hdx_pos.le
      calc mT * ‖d‖ ^ 2
          = mT * (‖dx‖ ^ 2 + 2 * μ * ⟪Q dx, dx⟫ + μ ^ 2 * ‖Q dx‖ ^ 2) := by rw [hd_norm_sq]
        _ ≤ mT * (‖dx‖ ^ 2 + 2 * μ * ⟪Q dx, dx⟫ + μ ^ 2 * ‖Q dx‖ ^ 2) +
              (μ * (1 + μ * mT) * ((m + L) * ⟪Q dx, dx⟫ - m * L * ‖dx‖ ^ 2) -
                μ * (1 + μ * mT) * ‖Q dx‖ ^ 2) +
              (((1 - 2 * μ * mT) - μ * (1 + μ * mT) * (m + L)) * lam +
                (μ * (1 + μ * mT) * m * L - mT)) * ‖dx‖ ^ 2 := by linarith
        _ = ⟪Q dx, dx⟫ - μ * ‖Q dx‖ ^ 2 := by rw [hlam_eq]; ring
    exact hstep.trans hfb_ge

/-- Smoothness constant $\tilde{L} = 2(1 - \mu m)/\mu$ of the forward–backward envelope
$\mathcal{F}_\mu$ when $f(x) = \frac{1}{2}\langle Q x, x\rangle + \langle q, x\rangle$ with
$m I \preceq Q \preceq L I$ and $\mu \in (0, 1/L)$. -/
theorem fbEnvelope_quadratic_hasLipschitzGrad {f : H → ℝ} {g : H → EReal}
    {Q : H →L[ℝ] H} {q : H} {m L μ : ℝ}
    (hm0 : 0 ≤ m) (hmL : m ≤ L) (hμ : 0 < μ) (hμL : μ * L < 1)
    (hQ_symm : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hQ_bound : ∀ v : H, m * ‖v‖ ^ 2 ≤ ⟪Q v, v⟫ ∧ ⟪Q v, v⟫ ≤ L * ‖v‖ ^ 2)
    (hf : ∀ x : H, f x = (1 / 2 : ℝ) * ⟪Q x, x⟫ + ⟪q, x⟫)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g) :
    TauCeti.HasLipschitzGrad (2 * (1 - μ * m) / μ) (fbEnvelope f g (fun x ↦ Q x + q) μ)
      (fun x ↦ (ContinuousLinearMap.id ℝ H - μ • Q) (fbGradMap g (fun z ↦ Q z + q) μ x)) := by
  let gradF : H → H := fun x ↦ Q x + q
  let H_fb : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - μ • Q
  have h1m : 0 < 1 - μ * m := by nlinarith
  have hH_symm : (H_fb : H →ₗ[ℝ] H).IsSymmetric := fun a b ↦ by
    change ⟪a - μ • Q a, b⟫ = ⟪a, b - μ • Q b⟫
    have hQab : ⟪Q a, b⟫ = ⟪a, Q b⟫ := hQ_symm a b
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [hQab]
  have hH_norm : ‖H_fb‖ ≤ 1 - μ * m := by
    refine symmetric_opNorm_le hH_symm h1m.le fun v ↦ abs_le.2 ⟨?_, ?_⟩
    · have hexp : ⟪H_fb v, v⟫ = ‖v‖ ^ 2 - μ * ⟪Q v, v⟫ := by
        simp [H_fb, inner_sub_left, inner_smul_left]
      rw [hexp]; nlinarith [(hQ_bound v).2, sq_nonneg ‖v‖]
    · have hexp : ⟪H_fb v, v⟫ = ‖v‖ ^ 2 - μ * ⟪Q v, v⟫ := by
        simp [H_fb, inner_sub_left, inner_smul_left]
      rw [hexp]; nlinarith [(hQ_bound v).1, sq_nonneg ‖v‖]
  refine ⟨div_nonneg (mul_nonneg zero_le_two h1m.le) hμ.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have heq : f = fun z ↦ (1 / 2 : ℝ) * ⟪Q z, z⟫ + ⟪q, z⟫ := funext hf
    exact (hasGradientAt_fbEnvelope hg_prop hg_conv hg_lsc hμ
      (heq ▸ quad_hasFDerivAt Q hQ_symm q x) (Q.hasFDerivAt.add_const q)
      hQ_symm).hasFDerivAt
  · have hτ : (0 : ℝ≥0) < μ.toNNReal := toNNReal_pos hμ
    have hlip_p := VariationalAnalysis.lipschitzWith_one_proximalOp hg_prop hg_conv hg_lsc hτ
    let ux : H := x - μ • gradF x
    let uy : H := y - μ • gradF y
    have hud : ux - uy = H_fb (x - y) := by
      dsimp only [ux, uy, gradF, H_fb]
      simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]
      rw [map_sub Q x y]
      module
    have hp_dist : ‖fbStep g gradF μ x - fbStep g gradF μ y‖ ≤ ‖x - y‖ := by
      rw [fbStep_def, fbStep_def, ← dist_eq_norm, ← dist_eq_norm]
      calc dist (VariationalAnalysis.proximalOp g μ.toNNReal ux)
              (VariationalAnalysis.proximalOp g μ.toNNReal uy)
          ≤ (1 : ℝ≥0) * dist ux uy := hlip_p.dist_le_mul ux uy
        _ = ‖H_fb (x - y)‖ := by simp only [NNReal.coe_one, one_mul, dist_eq_norm, hud]
        _ ≤ ‖H_fb‖ * ‖x - y‖ := H_fb.le_opNorm (x - y)
        _ ≤ (1 - μ * m) * ‖x - y‖ := mul_le_mul_of_nonneg_right hH_norm (norm_nonneg _)
        _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
        _ = dist x y := by rw [one_mul, dist_eq_norm]
    have hG_norm : ‖fbGradMap g gradF μ x - fbGradMap g gradF μ y‖ ≤ 2 / μ * ‖x - y‖ := by
      rw [fbGradMap_of_pos g gradF hμ x, fbGradMap_of_pos g gradF hμ y, ← smul_sub,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ.le)]
      have hsub : ‖(x - fbStep g gradF μ x) - (y - fbStep g gradF μ y)‖ ≤ 2 * ‖x - y‖ := by
        have hrew : (x - fbStep g gradF μ x) - (y - fbStep g gradF μ y) =
            (x - y) - (fbStep g gradF μ x - fbStep g gradF μ y) := by abel
        rw [hrew]
        linarith [norm_sub_le (x - y) (fbStep g gradF μ x - fbStep g gradF μ y)]
      calc μ⁻¹ * ‖(x - fbStep g gradF μ x) - (y - fbStep g gradF μ y)‖
          ≤ μ⁻¹ * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 hμ.le)
        _ = 2 / μ * ‖x - y‖ := by ring
    rw [← map_sub]
    calc ‖H_fb (fbGradMap g gradF μ x - fbGradMap g gradF μ y)‖
        ≤ ‖H_fb‖ * ‖fbGradMap g gradF μ x - fbGradMap g gradF μ y‖ := H_fb.le_opNorm _
      _ ≤ (1 - μ * m) * (2 / μ * ‖x - y‖) :=
          mul_le_mul hH_norm hG_norm (norm_nonneg _) h1m.le
      _ = 2 * (1 - μ * m) / μ * ‖x - y‖ := by ring

/-- Smoothness constant $\tilde{L} = \frac{1 - \mu m}{\mu(1 + \mu m)^2}$ of the Douglas–Rachford
envelope $\mathcal{D}_\mu(z)$ for convex quadratic $f$ with $m I \preceq Q \preceq L I$ and
$\mu \in (0, 1/L)$. -/
theorem drEnvelope_quadratic_hasLipschitzGrad {f : H → ℝ} {g : H → EReal}
    {Q : H →L[ℝ] H} {q : H} {m L μ : ℝ}
    (hm0 : 0 ≤ m) (hmL : m ≤ L) (hμ : 0 < μ) (hμL : μ * L < 1)
    (hQ_symm : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hQ_bound : ∀ v : H, m * ‖v‖ ^ 2 ≤ ⟪Q v, v⟫ ∧ ⟪Q v, v⟫ ≤ L * ‖v‖ ^ 2)
    (hf : ∀ x : H, f x = (1 / 2 : ℝ) * ⟪Q x, x⟫ + ⟪q, x⟫)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g) :
    TauCeti.HasLipschitzGrad ((1 - μ * m) / (μ * (1 + μ * m) ^ 2))
      (drEnvelope f g (fun x ↦ Q x + q) μ)
      (fun z ↦ gradient (drEnvelope f g (fun x ↦ Q x + q) μ) z) := by
  let gradF : H → H := fun x ↦ Q x + q
  let P : H → H := fun z ↦ VariationalAnalysis.proximalOp (fun x ↦ (f x : EReal)) μ.toNNReal z
  have hfb_lip := fbEnvelope_quadratic_hasLipschitzGrad hm0 hmL hμ hμL hQ_symm hQ_bound hf
    hg_prop hg_conv hg_lsc
  have h1m : 0 < 1 - μ * m := by nlinarith
  have h1pm : 0 < 1 + μ * m := by positivity
  have hP_aff := quad_prox_affine hm0 hμ hQ_symm hQ_bound hf
  have h_inj : ∀ u v : H, u + μ • Q u = v + μ • Q v → u = v := fun u v huv ↦ by
    have h0 : (u - v) + μ • Q (u - v) = 0 := by
      calc (u - v) + μ • Q (u - v) = (u - v) + (μ • Q u - μ • Q v) := by
            rw [map_sub Q u v, smul_sub]
        _ = (u + μ • Q u) - (v + μ • Q v) := by abel
        _ = 0 := sub_eq_zero.2 huv
    have hinner : ⟪(u - v) + μ • Q (u - v), u - v⟫ = 0 := by rw [h0, inner_zero_left]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq] at hinner
    have hQpos : 0 ≤ ⟪Q (u - v), u - v⟫ :=
      (mul_nonneg hm0 (sq_nonneg _)).trans (hQ_bound (u - v)).1
    have hnorm0 : ‖u - v‖ ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0))
  let P_lin : H →ₗ[ℝ] H :=
    { toFun := fun z ↦ P z - P 0
      map_add' := fun z₁ z₂ ↦ by
        refine h_inj _ _ ?_
        have h1 := hP_aff (z₁ + z₂) 0
        have h2 := hP_aff z₁ 0
        have h3 := hP_aff z₂ 0
        simp only [sub_zero] at h1 h2 h3
        rw [map_add Q, smul_add]
        calc P (z₁ + z₂) - P 0 + μ • Q (P (z₁ + z₂) - P 0)
            = z₁ + z₂ := h1.symm
          _ = (P z₁ - P 0 + μ • Q (P z₁ - P 0)) + (P z₂ - P 0 + μ • Q (P z₂ - P 0)) := by
              conv_lhs => rw [h2, h3]
          _ = P z₁ - P 0 + (P z₂ - P 0) + (μ • Q (P z₁ - P 0) + μ • Q (P z₂ - P 0)) := by abel
      map_smul' := fun c z ↦ by
        refine h_inj _ _ ?_
        have h1 := hP_aff (c • z) 0
        have h2 := hP_aff z 0
        simp only [sub_zero, RingHom.id_apply] at h1 h2 ⊢
        rw [map_smul Q, smul_smul, mul_comm μ c, ← smul_smul, ← smul_add, ← h2, ← h1] }
  have hP_lin_id : ∀ z : H, P_lin z + μ • Q (P_lin z) = z := fun z ↦ by
    have h0 := hP_aff z 0; simpa [P_lin] using h0.symm
  have hP_lin_bound : ∀ z : H, ‖P_lin z‖ ≤ (1 + μ * m)⁻¹ * ‖z‖ := fun z ↦ by
    have hinner : ⟪z, P_lin z⟫ = ‖P_lin z‖ ^ 2 + μ * ⟪Q (P_lin z), P_lin z⟫ := by
      calc ⟪z, P_lin z⟫ = ⟪P_lin z + μ • Q (P_lin z), P_lin z⟫ := by rw [hP_lin_id z]
        _ = ‖P_lin z‖ ^ 2 + μ * ⟪Q (P_lin z), P_lin z⟫ := by
            simp [inner_add_left, inner_smul_left]
    have hlower : (1 + μ * m) * ‖P_lin z‖ ^ 2 ≤ ⟪z, P_lin z⟫ := by
      nlinarith [(hQ_bound (P_lin z)).1, sq_nonneg ‖P_lin z‖]
    have hcs : ⟪z, P_lin z⟫ ≤ ‖z‖ * ‖P_lin z‖ := real_inner_le_norm z (P_lin z)
    by_cases hp0 : P_lin z = 0
    · rw [hp0, norm_zero]; positivity
    · have hp_pos : 0 < ‖P_lin z‖ := norm_pos_iff.2 hp0
      have hmul : (1 + μ * m) * ‖P_lin z‖ ≤ ‖z‖ := by nlinarith
      rwa [inv_mul_eq_div, le_div_iff₀' h1pm]
  let P_clm : H →L[ℝ] H := P_lin.mkContinuous (1 + μ * m)⁻¹ hP_lin_bound
  have hP_symm : P_lin.IsSymmetric := fun u v ↦ by
    have hu := hP_lin_id u
    have hv := hP_lin_id v
    have hQ_uv : ⟪Q (P_lin u), P_lin v⟫ = ⟪P_lin u, Q (P_lin v)⟫ := hQ_symm (P_lin u) (P_lin v)
    calc ⟪P_lin u, v⟫ = ⟪P_lin u, P_lin v + μ • Q (P_lin v)⟫ := by rw [hv]
      _ = ⟪P_lin u, P_lin v⟫ + μ * ⟪P_lin u, Q (P_lin v)⟫ := by
          simp only [inner_add_right, inner_smul_right]
      _ = ⟪P_lin u, P_lin v⟫ + μ * ⟪Q (P_lin u), P_lin v⟫ := by rw [← hQ_uv]
      _ = ⟪P_lin u + μ • Q (P_lin u), P_lin v⟫ := by
          simp [inner_add_left, inner_smul_left]
      _ = ⟪u, P_lin v⟫ := by rw [hu]
  have hP_hasFDeriv : ∀ z : H, HasFDerivAt P P_clm z := fun z ↦ by
    have heq : P = fun w ↦ P_clm w + P 0 := funext fun w ↦ by simp [P_clm, P_lin]
    rw [heq]; exact P_clm.hasFDerivAt.add_const (P 0)
  let H_fb : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - μ • Q
  let H_dr : H →L[ℝ] H := P_clm.comp H_fb
  have hH_dr_apply : ∀ w : H, H_dr w = (2 : ℝ) • P_clm w - w := fun w ↦ by
    change P_lin (w - μ • Q w) = (2 : ℝ) • P_lin w - w
    have h1 := hP_lin_id w
    have hQ_comm : P_lin (Q w) = Q (P_lin w) := by
      refine h_inj _ _ ?_
      have hQw := hP_lin_id (Q w)
      have hw := congrArg Q (hP_lin_id w)
      rw [map_add Q, map_smul Q] at hw
      calc P_lin (Q w) + μ • Q (P_lin (Q w)) = Q w := hQw
        _ = Q (P_lin w + μ • Q (P_lin w)) := by rw [h1]
        _ = Q (P_lin w) + μ • Q (Q (P_lin w)) := by rw [map_add Q, map_smul Q]
    rw [map_sub, map_smul, hQ_comm]
    have hmu : μ • Q (P_lin w) = w - P_lin w := eq_sub_of_add_eq' h1
    rw [hmu]; module
  have hH_dr_symm : (H_dr : H →ₗ[ℝ] H).IsSymmetric := fun u v ↦ by
    change ⟪H_dr u, v⟫ = ⟪u, H_dr v⟫
    rw [hH_dr_apply u, hH_dr_apply v]
    change ⟪(2 : ℝ) • P_lin u - u, v⟫ = ⟪u, (2 : ℝ) • P_lin v - v⟫
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [hP_symm u v]
  have hH_dr_norm : ‖H_dr‖ ≤ (1 - μ * m) / (1 + μ * m) := by
    refine symmetric_opNorm_le hH_dr_symm (div_nonneg h1m.le h1pm.le) fun v ↦ ?_
    have hPv_bound : 0 ≤ ⟪P_lin v, v⟫ ∧ ⟪P_lin v, v⟫ ≤ (1 + μ * m)⁻¹ * ‖v‖ ^ 2 := by
      have hid := hP_lin_id v
      have hpos : 0 ≤ ⟪P_lin v, v⟫ := by
        calc 0 ≤ ‖P_lin v‖ ^ 2 + μ * ⟪Q (P_lin v), P_lin v⟫ := by
              nlinarith [(hQ_bound (P_lin v)).1, sq_nonneg ‖P_lin v‖]
          _ = ⟪P_lin v + μ • Q (P_lin v), P_lin v⟫ := by
              simp [inner_add_left, inner_smul_left]
          _ = ⟪v, P_lin v⟫ := by rw [hid]
          _ = ⟪P_lin v, v⟫ := real_inner_comm _ _
      have hupp : (1 + μ * m) * ⟪P_lin v, v⟫ ≤ ‖v‖ ^ 2 := by
        have hcs : ⟪P_lin v, v⟫ ^ 2 ≤ ‖P_lin v‖ ^ 2 * ‖v‖ ^ 2 := by
          have h0 := real_inner_mul_inner_self_le (P_lin v) v
          rw [← sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h0
          exact h0
        have hquad : (1 + μ * m) * ‖P_lin v‖ ^ 2 ≤ ⟪P_lin v, v⟫ := by
          have hid2 : ⟪P_lin v, v⟫ = ‖P_lin v‖ ^ 2 + μ * ⟪Q (P_lin v), P_lin v⟫ := by
            calc ⟪P_lin v, v⟫ = ⟪v, P_lin v⟫ := real_inner_comm _ _
              _ = ⟪P_lin v + μ • Q (P_lin v), P_lin v⟫ := by rw [hid]
              _ = ‖P_lin v‖ ^ 2 + μ * ⟪Q (P_lin v), P_lin v⟫ := by
                  simp [inner_add_left, inner_smul_left]
          nlinarith [(hQ_bound (P_lin v)).1, sq_nonneg ‖P_lin v‖]
        have hstep1 : (1 + μ * m) * ⟪P_lin v, v⟫ ^ 2 ≤ (1 + μ * m) * (‖P_lin v‖ ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs h1pm.le
        have hstep2 : (1 + μ * m) * (‖P_lin v‖ ^ 2 * ‖v‖ ^ 2) ≤ ⟪P_lin v, v⟫ * ‖v‖ ^ 2 := by
          calc (1 + μ * m) * (‖P_lin v‖ ^ 2 * ‖v‖ ^ 2)
              = ((1 + μ * m) * ‖P_lin v‖ ^ 2) * ‖v‖ ^ 2 := by ring
            _ ≤ ⟪P_lin v, v⟫ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hquad (sq_nonneg ‖v‖)
        nlinarith [sq_nonneg ‖v‖, sq_nonneg ⟪P_lin v, v⟫]
      exact ⟨hpos, by rwa [inv_mul_eq_div, le_div_iff₀' h1pm]⟩
    have hexp : ⟪H_dr v, v⟫ = 2 * ⟪P_lin v, v⟫ - ‖v‖ ^ 2 := by
      rw [hH_dr_apply v]
      simp [P_clm, inner_sub_left, inner_smul_left]
    rw [hexp, abs_le]
    refine ⟨?_, ?_⟩
    · have hL0 : 0 ≤ L := hm0.trans hmL
      have hQ_norm : ‖Q‖ ≤ L := by
        refine symmetric_opNorm_le hQ_symm hL0 fun w ↦ abs_le.2 ⟨?_, (hQ_bound w).2⟩
        nlinarith [(hQ_bound w).1, sq_nonneg ‖w‖]
      let u : H := P_lin v
      have hv_eq : v = u + μ • Q u := (hP_lin_id v).symm
      have hnonneg : 0 ≤ 2 * ⟪u, v⟫ - ‖v‖ ^ 2 := by
        have h1 : 2 * ⟪u, v⟫ - ‖v‖ ^ 2 = ‖u‖ ^ 2 - μ ^ 2 * ‖Q u‖ ^ 2 := by
          rw [hv_eq, inner_add_right, inner_smul_right, norm_add_sq_real, inner_smul_right,
            real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg hμ.le]
          ring
        have h2 : μ * ‖Q u‖ ≤ 1 * ‖u‖ := by
          calc μ * ‖Q u‖ ≤ μ * (‖Q‖ * ‖u‖) := mul_le_mul_of_nonneg_left (Q.le_opNorm u) hμ.le
            _ ≤ μ * (L * ‖u‖) := by gcongr
            _ = (μ * L) * ‖u‖ := by ring
            _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hμL.le (norm_nonneg u)
        have h3 : μ ^ 2 * ‖Q u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
          have := pow_le_pow_left₀ (mul_nonneg hμ.le (norm_nonneg _)) h2 2
          simpa [mul_pow] using this
        linarith
      have hneg : -((1 - μ * m) / (1 + μ * m) * ‖v‖ ^ 2) ≤ 0 :=
        neg_nonpos.2 (mul_nonneg (div_nonneg h1m.le h1pm.le) (sq_nonneg ‖v‖))
      exact hneg.trans hnonneg
    · have h1 : 2 * ((1 + μ * m)⁻¹ * ‖v‖ ^ 2) - ‖v‖ ^ 2 = (1 - μ * m) / (1 + μ * m) * ‖v‖ ^ 2 := by
        field_simp [h1pm.ne']; ring
      linarith [hPv_bound.2]
  have hdr_grad : ∀ z : H,
      HasGradientAt (drEnvelope f g gradF μ) (H_dr (fbGradMap g gradF μ (P z))) z := by
    intro z
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp := (hfb_lip.hasFDerivAt (P z)).comp z (hP_hasFDeriv z)
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    change ⟪H_fb (fbGradMap g gradF μ (P z)), P_lin v⟫ =
      ⟪P_lin (H_fb (fbGradMap g gradF μ (P z))), v⟫
    exact (hP_symm _ _).symm
  refine ⟨div_nonneg h1m.le (mul_nonneg hμ.le (sq_nonneg _)), fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · have hg := hdr_grad z
    change HasFDerivAt (drEnvelope f g gradF μ) (innerSL ℝ (gradient (drEnvelope f g gradF μ) z)) z
    rw [hg.gradient]
    exact hg.hasFDerivAt
  · change ‖gradient (drEnvelope f g gradF μ) z₁ - gradient (drEnvelope f g gradF μ) z₂‖ ≤ _
    rw [(hdr_grad z₁).gradient, (hdr_grad z₂).gradient]
    have hτ : (0 : ℝ≥0) < μ.toNNReal := toNNReal_pos hμ
    have hfirm := VariationalAnalysis.isFirmlyNonexpansive_proximalOp hg_prop hg_conv hg_lsc hτ
    let T := VariationalAnalysis.proximalOp g μ.toNNReal
    let R_T : H → H := fun u ↦ (2 : ℝ) • T u - u
    have hRT_lip : ∀ u₁ u₂ : H, ‖R_T u₁ - R_T u₂‖ ≤ ‖u₁ - u₂‖ := by
      intro u₁ u₂
      have hf12 := hfirm u₁ u₂
      have hexp : ‖R_T u₁ - R_T u₂‖ ^ 2 =
          4 * ‖T u₁ - T u₂‖ ^ 2 - 4 * ⟪T u₁ - T u₂, u₁ - u₂⟫ + ‖u₁ - u₂‖ ^ 2 := by
        have hrew : R_T u₁ - R_T u₂ = (2 : ℝ) • (T u₁ - T u₂) - (u₁ - u₂) := by
          dsimp only [R_T]; module
        rw [hrew, norm_sub_sq_real, inner_smul_left, norm_smul, Real.norm_of_nonneg zero_le_two,
          RCLike.conj_to_real]
        ring
      have hf_exp : ‖u₁ - T u₁ - (u₂ - T u₂)‖ ^ 2 =
          ‖u₁ - u₂‖ ^ 2 - 2 * ⟪T u₁ - T u₂, u₁ - u₂⟫ + ‖T u₁ - T u₂‖ ^ 2 := by
        have hrew : u₁ - T u₁ - (u₂ - T u₂) = (u₁ - u₂) - (T u₁ - T u₂) := by abel
        rw [hrew, norm_sub_sq_real, real_inner_comm]
      have hf12' : ‖T u₁ - T u₂‖ ^ 2 + ‖u₁ - T u₁ - (u₂ - T u₂)‖ ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 := hf12
      have hsq : ‖R_T u₁ - R_T u₂‖ ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (R_T u₁ - R_T u₂), norm_nonneg (u₁ - u₂)]
    have hP_clm_eq : ∀ w : H, P_clm w = P_lin w := fun _ ↦ rfl
    have hPx_lin : ∀ a b : H, P a - P b = P_clm (a - b) := by
      intro a b
      rw [hP_clm_eq, map_sub]
      change P a - P b = (P a - P 0) - (P b - P 0)
      abel
    let x₁ := P z₁
    let x₂ := P z₂
    let u₁ := x₁ - μ • gradF x₁
    let u₂ := x₂ - μ • gradF x₂
    have hu_eq : u₁ - u₂ = H_dr (z₁ - z₂) := by
      have hPx : x₁ - x₂ = P_clm (z₁ - z₂) := hPx_lin z₁ z₂
      have hHfb : u₁ - u₂ = H_fb (x₁ - x₂) := by
        dsimp only [u₁, u₂, gradF, H_fb]
        simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]
        rw [map_sub Q x₁ x₂]
        module
      rw [hHfb, hPx, hH_dr_apply (z₁ - z₂)]
      simp only [H_fb, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
      rw [hP_clm_eq (z₁ - z₂)]
      have hmu := eq_sub_of_add_eq' (hP_lin_id (z₁ - z₂))
      rw [hmu]; module
    have hT_split : T u₁ - T u₂ = (1 / 2 : ℝ) • (u₁ - u₂) + (1 / 2 : ℝ) • (R_T u₁ - R_T u₂) := by
      dsimp only [R_T]; module
    have hdiff : μ • (H_dr (fbGradMap g gradF μ x₁) - H_dr (fbGradMap g gradF μ x₂)) =
        (1 / 2 : ℝ) • H_dr (z₁ - z₂) - (1 / 2 : ℝ) • H_dr (R_T u₁ - R_T u₂) := by
      rw [fbGradMap_of_pos g gradF hμ x₁, fbGradMap_of_pos g gradF hμ x₂,
        ← map_sub, ← smul_sub, ← map_smul, smul_inv_smul₀ hμ.ne', fbStep_def, fbStep_def,
        show (x₁ - T u₁) - (x₂ - T u₂) = (x₁ - x₂) - (T u₁ - T u₂) by abel,
        map_sub, hT_split, hu_eq, map_add, map_smul, map_smul]
      have hP_half : H_dr (x₁ - x₂) - (1 / 2 : ℝ) • H_dr (H_dr (z₁ - z₂)) =
          (1 / 2 : ℝ) • H_dr (z₁ - z₂) := by
        have hPx : x₁ - x₂ = P_clm (z₁ - z₂) := hPx_lin z₁ z₂
        rw [hPx, hH_dr_apply (P_clm (z₁ - z₂)), hH_dr_apply (z₁ - z₂),
          hH_dr_apply ((2 : ℝ) • P_clm (z₁ - z₂) - (z₁ - z₂))]
        simp only [map_sub, map_smul]
        module
      rw [← sub_sub, hP_half]
    have hmul_norm : μ * ‖H_dr (fbGradMap g gradF μ x₁) - H_dr (fbGradMap g gradF μ x₂)‖ ≤
        (1 - μ * m) / (1 + μ * m) ^ 2 * ‖z₁ - z₂‖ := by
      have h1 : ‖μ • (H_dr (fbGradMap g gradF μ x₁) - H_dr (fbGradMap g gradF μ x₂))‖ =
          μ * ‖H_dr (fbGradMap g gradF μ x₁) - H_dr (fbGradMap g gradF μ x₂)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hμ.le]
      rw [← h1, hdiff]
      have hbound1 : ‖(1 / 2 : ℝ) • H_dr (z₁ - z₂)‖ ≤
          (1 / 2 : ℝ) * ((1 - μ * m) / (1 + μ * m)) * ‖z₁ - z₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_assoc]
        gcongr
        exact (H_dr.le_opNorm _).trans (mul_le_mul_of_nonneg_right hH_dr_norm (norm_nonneg _))
      have hbound2 : ‖(1 / 2 : ℝ) • H_dr (R_T u₁ - R_T u₂)‖ ≤
          (1 / 2 : ℝ) * ((1 - μ * m) / (1 + μ * m)) ^ 2 * ‖z₁ - z₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        have hstep1 : ‖H_dr (R_T u₁ - R_T u₂)‖ ≤
            (1 - μ * m) / (1 + μ * m) * ‖R_T u₁ - R_T u₂‖ :=
          (H_dr.le_opNorm _).trans (mul_le_mul_of_nonneg_right hH_dr_norm (norm_nonneg _))
        have hstep2 : ‖R_T u₁ - R_T u₂‖ ≤ (1 - μ * m) / (1 + μ * m) * ‖z₁ - z₂‖ := by
          refine (hRT_lip u₁ u₂).trans ?_
          rw [hu_eq]
          exact (H_dr.le_opNorm _).trans (mul_le_mul_of_nonneg_right hH_dr_norm (norm_nonneg _))
        have hcomb : ‖H_dr (R_T u₁ - R_T u₂)‖ ≤
            (1 - μ * m) / (1 + μ * m) * ((1 - μ * m) / (1 + μ * m) * ‖z₁ - z₂‖) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (div_nonneg h1m.le h1pm.le))
        calc (1 / 2 : ℝ) * ‖H_dr (R_T u₁ - R_T u₂)‖
            ≤ (1 / 2 : ℝ) * ((1 - μ * m) / (1 + μ * m) *
                ((1 - μ * m) / (1 + μ * m) * ‖z₁ - z₂‖)) :=
              mul_le_mul_of_nonneg_left hcomb (by norm_num)
          _ = (1 / 2 : ℝ) * ((1 - μ * m) / (1 + μ * m)) ^ 2 * ‖z₁ - z₂‖ := by ring
      have hsum_eq : (1 / 2 : ℝ) * ((1 - μ * m) / (1 + μ * m)) +
          (1 / 2 : ℝ) * ((1 - μ * m) / (1 + μ * m)) ^ 2 =
          (1 - μ * m) / (1 + μ * m) ^ 2 := by
        field_simp [h1pm.ne']; ring
      calc ‖(1 / 2 : ℝ) • H_dr (z₁ - z₂) - (1 / 2 : ℝ) • H_dr (R_T u₁ - R_T u₂)‖
          ≤ ‖(1 / 2 : ℝ) • H_dr (z₁ - z₂)‖ + ‖(1 / 2 : ℝ) • H_dr (R_T u₁ - R_T u₂)‖ :=
            norm_sub_le _ _
        _ ≤ ((1 / 2 : ℝ) * ((1 - μ * m) / (1 + μ * m)) +
              (1 / 2 : ℝ) * ((1 - μ * m) / (1 + μ * m)) ^ 2) * ‖z₁ - z₂‖ := by linarith
        _ = (1 - μ * m) / (1 + μ * m) ^ 2 * ‖z₁ - z₂‖ := by rw [hsum_eq]
    have hdiv_eq : (1 - μ * m) / (μ * (1 + μ * m) ^ 2) * ‖z₁ - z₂‖ =
        ((1 - μ * m) / (1 + μ * m) ^ 2 * ‖z₁ - z₂‖) / μ := by
      field_simp [hμ.ne', h1pm.ne']
    rw [hdiv_eq, le_div_iff₀' hμ]
    exact hmul_norm

end QuadraticModuli

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-trivial evaluation on $\mathbb{R}$: for $f(x) = \frac{1}{2}x^2$, $g \equiv 0$, and
$\mu = \frac{1}{2}$, $\mathcal{F}_{1/2}(x) = \frac{1}{4}x^2$ and
$\mathcal{D}_{1/2}(z) = \frac{1}{9}z^2$, so $\mathcal{F}_{1/2}(2) = 1$ and
$\mathcal{D}_{1/2}(3) = 1$. -/
theorem exists_nontrivial_fbEnvelope_real :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let gradF : ℝ → ℝ := fun x ↦ x
    fbEnvelope f (0 : ℝ → EReal) gradF (1 / 2) 2 = 1 ∧
      drEnvelope f (0 : ℝ → EReal) gradF (1 / 2) 3 = 1 := by
  dsimp only
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
  let gradF : ℝ → ℝ := fun x ↦ x
  have hτ : (0 : ℝ≥0) < (1 / 2 : ℝ).toNNReal := toNNReal_pos (by norm_num)
  have hm0 : ∀ v : ℝ, (TauCeti.moreauYosida (0 : ℝ → EReal) (1 / 2 : ℝ).toNNReal v).toReal = 0 := by
    intro v
    have heq : TauCeti.moreauYosida (0 : ℝ → EReal) (1 / 2 : ℝ).toNNReal v = 0 := by
      refine le_antisymm ?_ ?_
      · simpa using TauCeti.moreauYosida_le_self (0 : ℝ → EReal) (1 / 2 : ℝ).toNNReal v
      · refine TauCeti.le_moreauYosida_iff.2 fun y _ ↦ ?_
        simp only [Pi.zero_apply, zero_add, EReal.coe_ennreal_nonneg]
    rw [heq]; simp
  have hprox_f : VariationalAnalysis.proximalOp (fun x : ℝ ↦ (f x : EReal))
      (1 / 2 : ℝ).toNNReal 3 = 2 := by
    have hprop : VariationalAnalysis.IsProperPotential (fun x : ℝ ↦ (f x : EReal)) :=
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
    have hf_grad : ∀ x : ℝ, HasFDerivAt f (innerSL ℝ (gradF x)) x := fun x ↦ by
      have hq : f = fun z : ℝ ↦ (1 / 2 : ℝ) * ⟪ContinuousLinearMap.id ℝ ℝ z, z⟫ + ⟪(0 : ℝ), z⟫ :=
        funext fun z ↦ by simp [f]
      rw [hq]
      simpa [gradF] using quad_hasFDerivAt (ContinuousLinearMap.id ℝ ℝ)
        (fun a b ↦ by simp [mul_comm]) (0 : ℝ) x
    have hf_conv : ConvexOn ℝ Set.univ f := by
      simpa [f] using TauCeti.convexOn_half_mul_norm_sq (H := ℝ) (by norm_num : (0 : ℝ) ≤ 1)
    have hf_epi : Convex ℝ {p : ℝ × ℝ | (f p.1 : EReal) ≤ p.2} := by
      simpa using hf_conv.convex_epigraph
    have hf_lsc : LowerSemicontinuous (fun x : ℝ ↦ (f x : EReal)) :=
      continuous_coe_real_ereal.comp_lowerSemicontinuous
        (by fun_prop : Continuous f).lowerSemicontinuous (fun _ _ h ↦ EReal.coe_le_coe_iff.2 h)
    symm
    refine (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
      hprop hf_epi hf_lsc hτ).2 ?_
    rw [coe_toNNReal_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf_conv (hf_grad 2)]
    dsimp only [gradF]; norm_num
  have hfb2 : fbEnvelope f (0 : ℝ → EReal) gradF (1 / 2) 2 = 1 := by
    rw [fbEnvelope_def, hm0]
    dsimp only [f, gradF]
    simp only [add_zero, Real.norm_eq_abs]
    norm_num
  refine ⟨hfb2, ?_⟩
  rw [drEnvelope_def]
  exact (congrArg (fbEnvelope f (0 : ℝ → EReal) gradF (1 / 2)) hprox_f).trans hfb2

/-- Sharpness of the strong convexity constant $\tilde{m} = (1 - \mu m) m$: for
$f(x) = \frac{1}{2}x^2$ ($m = L = 1$), $g \equiv 0$, and $\mu = \frac{1}{2}$,
$\mathcal{F}_{1/2}(x) = \frac{1}{4}x^2$ is not $m'$-strongly convex for any $m' > \frac{1}{2}$. -/
theorem not_strongConvexOn_fbEnvelope_quadratic_of_gt {m' : ℝ} (hm' : 1 / 2 < m') :
    ¬ StrongConvexOn Set.univ m'
      (fbEnvelope (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (0 : ℝ → EReal) (fun x : ℝ ↦ x) (1 / 2)) := by
  have hm0 : ∀ v : ℝ, (TauCeti.moreauYosida (0 : ℝ → EReal) (1 / 2 : ℝ).toNNReal v).toReal = 0 := by
    intro v
    have heq : TauCeti.moreauYosida (0 : ℝ → EReal) (1 / 2 : ℝ).toNNReal v = 0 := by
      refine le_antisymm ?_ ?_
      · simpa using TauCeti.moreauYosida_le_self (0 : ℝ → EReal) (1 / 2 : ℝ).toNNReal v
      · refine TauCeti.le_moreauYosida_iff.2 fun y _ ↦ ?_
        simp only [Pi.zero_apply, zero_add, EReal.coe_ennreal_nonneg]
    rw [heq]; simp
  have hformula : fbEnvelope (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (0 : ℝ → EReal)
      (fun x : ℝ ↦ x) (1 / 2) = fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2 := by
    ext x
    rw [fbEnvelope_def, hm0]
    simp only [add_zero, Real.norm_eq_abs, sq_abs]
    ring
  rw [hformula]
  intro hsc
  have h2 := hsc.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at h2
  linarith

end Witnesses

end Optimization
