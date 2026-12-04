/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NormedSpace.DualityMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.ConjExponents
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Smooth Strictly Convex Norms, Legendre Duality, and Smooth Approximations

This module develops four interconnected tools for smooth convex geometry in normed spaces:

1. **Strict convexity, $C^1$ Fréchet differentiability, and Legendre duality of
   $h_p(x) = \|x\|^p / p$**: for $1 < p < \infty$, $h_p$ is strictly convex on any strictly convex
   real normed space; on a finite-dimensional smooth real normed space, `NormedSpace.dualityMapP p`
   is norm-continuous and $h_p$ is $C^1$ Fréchet differentiable everywhere with derivative
   `dualityMapP p`; when the space is also strictly convex, `NormedSpace.invDualityMapP p p'`
   provides the continuous inverse of `dualityMapP p` and characterizes equality in the
   Fenchel--Young inequality $v(x) \le \|x\|^p / p + \|v\|^{p'} / p'$.
2. **Renorming carrier `NormedSpace.WithCore`**: a type-copy carrying an explicit
   `NormedSpace.NormCore E` (bundling a norm function and its `NormedSpace.Core ℝ E` axioms)
   together with its canonical `NormedAddCommGroup`, `NormedSpace ℝ`, `FiniteDimensional ℝ`, and
   `ContinuousLinearEquiv` transfer API.
3. **Monotone $C^\infty$ strictly convex norm approximation in finite dimension**: every
   finite-dimensional real normed space admits an increasing sequence of smooth, strictly convex,
   $C^\infty$-off-the-origin norms converging monotonically and uniformly on the unit sphere to the
   ambient norm.
4. **Smooth bounded $1$-Lipschitz distance-generating families on separable spaces**: every
   separable real normed space admits a countable family of $C^\infty$, bounded, $1$-Lipschitz
   functions whose oscillation supremum recovers the metric distance everywhere.

## Main declarations

* `NormedSpace.strictConvexOn_norm_rpow_div`: strict convexity of $x \mapsto \|x\|^p / p$ for
  $1 < p$ on a strictly convex real normed space.
* `NormedSpace.continuous_dualityMapP`, `NormedSpace.hasFDerivAt_norm_rpow_div`,
  `NormedSpace.contDiff_one_norm_rpow_div`: norm-continuity of `dualityMapP p` and $C^1$ Fréchet
  differentiability of $x \mapsto \|x\|^p / p$ on finite-dimensional smooth spaces.
* `NormedSpace.isSmoothNorm_strongDual`, `NormedSpace.strictConvexSpace_strongDual`,
  `NormedSpace.invDualityMapP`: finite-dimensional Šmulian--Klee duality and the inverse
  $p$-duality map.
* `NormedSpace.dualityMapP_invDualityMapP`, `NormedSpace.invDualityMapP_dualityMapP`,
  `NormedSpace.apply_invDualityMapP`, `NormedSpace.norm_invDualityMapP`,
  `NormedSpace.norm_invDualityMapP_rpow`, `NormedSpace.continuous_invDualityMapP`,
  `NormedSpace.hasFDerivAt_dual_norm_rpow_div`, `NormedSpace.apply_le_norm_rpow_div_add`,
  `NormedSpace.apply_eq_norm_rpow_div_add_iff`,
  `NormedSpace.apply_eq_norm_rpow_div_add_iff_inv`: Legendre duality and Fenchel--Young equality
  characterizations.
* `NormedSpace.NormCore`, `NormedSpace.NormCore.ofNormedSpace`, `NormedSpace.WithCore`,
  `NormedSpace.WithCore.toWithCore`, `NormedSpace.WithCore.ofWithCore`,
  `NormedSpace.WithCore.linearEquiv`, `NormedSpace.WithCore.continuousLinearEquiv`: renorming
  carrier for an explicit norm on `E`.
* `NormedSpace.exists_monotone_smooth_strictConvex_norm_approx`: monotone approximation of any
  finite-dimensional real norm by smooth, strictly convex norms that are $C^\infty$ away from `0`.
* `NormedSpace.exists_seq_contDiff_bounded_lipschitzOne_dist_eq_iSup`: countable $C^\infty$
  bounded $1$-Lipschitz distance-generating family on separable real normed spaces.
* `NormedSpace.contDiff_one_norm_rpow_div_euclidean_fin_two`,
  `NormedSpace.invDualityMapP_euclidean_fin_two_eq`,
  `NormedSpace.not_strictConvexSpace_pi_fin_two`,
  `NormedSpace.exists_monotone_smooth_strictConvex_norm_approx_pi_fin_two`: nontrivial positive and
  negative witnesses.
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace NormedSpace

/-! ### Strict convexity, $C^1$ Fréchet differentiability, and Legendre duality of `‖x‖ ^ p / p` -/

section StrictConvexPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

/-- On a strictly convex real normed space, the function `x ↦ ‖x‖ ^ p / p` is strictly convex on
`Set.univ` for every `1 < p`. -/
theorem strictConvexOn_norm_rpow_div {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ p / p) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hr := (TauCeti.strictConvexOn_norm_rpow (E := E) hp).2
    (mem_univ x) (mem_univ y) hxy ha hb hab
  simp only [smul_eq_mul] at hr ⊢
  have hdiv := div_lt_div_of_pos_right hr hp_pos
  rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
  exact hdiv

end StrictConvexPower

section Subgradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fenchel--Young inequality** for conjugate $p$-powers of the norm:
`v x ≤ ‖x‖ ^ p / p + ‖v‖ ^ p' / p'`. -/
theorem apply_le_norm_rpow_div_add {p p' : ℝ} (hp : p.HolderConjugate p')
    (x : E) (v : StrongDual ℝ E) :
    v x ≤ ‖x‖ ^ p / p + ‖v‖ ^ p' / p' := by
  calc
    v x ≤ ‖v x‖ := le_abs_self _
    _ ≤ ‖v‖ * ‖x‖ := v.le_opNorm x
    _ = ‖x‖ * ‖v‖ := mul_comm _ _
    _ ≤ ‖x‖ ^ p / p + ‖v‖ ^ p' / p' :=
      Real.young_inequality_of_nonneg (norm_nonneg x) (norm_nonneg v) hp

private lemma subgradient_le_norm_rpow_div [IsSmoothNorm E] {p : ℝ} (hp : 1 < p) (x y : E) :
    ‖x‖ ^ p / p + dualityMapP p x (y - x) ≤ ‖y‖ ^ p / p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hy := apply_le_norm_rpow_div_add hpq y (dualityMapP p x)
  rw [norm_dualityMapP hp, ← Real.rpow_mul (norm_nonneg x),
    mul_div_cancel₀ p (sub_ne_zero.mpr hp.ne')] at hy
  have hdiv : ‖x‖ ^ p / (p / (p - 1)) = (p - 1) / p * ‖x‖ ^ p := by
    field_simp [hp_pos.ne', (sub_pos.mpr hp).ne']
  rw [hdiv] at hy
  rw [map_sub, dualityMapP_apply_self hp]
  have halg : ‖x‖ ^ p / p - ‖x‖ ^ p + (p - 1) / p * ‖x‖ ^ p = 0 := by
    field_simp [hp_pos.ne']; ring
  linarith

/-- **Fenchel--Young equality characterization (primal form)**: on a smooth real normed space,
`v x = ‖x‖ ^ p / p + ‖v‖ ^ p' / p'` holds if and only if `v = dualityMapP p x`. -/
theorem apply_eq_norm_rpow_div_add_iff [IsSmoothNorm E] {p p' : ℝ}
    (hp : p.HolderConjugate p') (x : E) (v : StrongDual ℝ E) :
    v x = ‖x‖ ^ p / p + ‖v‖ ^ p' / p' ↔ v = dualityMapP p x := by
  constructor
  · intro heq
    have hle1 : v x ≤ ‖x‖ * ‖v‖ := by
      calc
        v x ≤ ‖v x‖ := le_abs_self _
        _ ≤ ‖v‖ * ‖x‖ := v.le_opNorm x
        _ = ‖x‖ * ‖v‖ := mul_comm _ _
    have hle2 := Real.young_inequality_of_nonneg (norm_nonneg x) (norm_nonneg v) hp
    have hpow_eq : ‖x‖ ^ p = ‖v‖ ^ p' :=
      (Real.young_inequality_eq_iff_of_nonneg (norm_nonneg x) (norm_nonneg v) hp).mp
        (le_antisymm hle2 (heq ▸ hle1))
    have hnorm_v : ‖v‖ = ‖x‖ ^ (p - 1) := by
      have h1 := congrArg (· ^ (1 / p')) hpow_eq.symm
      rw [← Real.rpow_mul (norm_nonneg v), mul_one_div_cancel hp.symm.ne_zero, Real.rpow_one,
        ← Real.rpow_mul (norm_nonneg x)] at h1
      have hexp : p * (1 / p') = p - 1 := by
        have hmul := hp.mul_eq_add
        field_simp [hp.symm.ne_zero]; linarith
      rwa [hexp] at h1
    have hvx : v x = ‖x‖ ^ p := by
      rw [heq, ← hpow_eq]
      calc
        ‖x‖ ^ p / p + ‖x‖ ^ p / p' = ‖x‖ ^ p * (p⁻¹ + p'⁻¹) := by ring
        _ = ‖x‖ ^ p * 1 := by rw [hp.inv_add_inv_eq_one]
        _ = ‖x‖ ^ p := mul_one _
    exact eq_dualityMapP_of_mem_dualitySetP hp.lt
      ((mem_dualitySetP_iff_of_one_lt hp.lt).mpr ⟨hvx, hnorm_v⟩)
  · rintro rfl
    rw [dualityMapP_apply_self hp.lt, norm_dualityMapP hp.lt, ← Real.rpow_mul (norm_nonneg x)]
    have hexp : (p - 1) * p' = p := by have hmul := hp.mul_eq_add; linarith
    rw [hexp]
    calc
      ‖x‖ ^ p = ‖x‖ ^ p * (p⁻¹ + p'⁻¹) := by rw [hp.inv_add_inv_eq_one, mul_one]
      _ = ‖x‖ ^ p / p + ‖x‖ ^ p / p' := by ring

end Subgradient

section FiniteDimSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma strongDual_toWeakDual_continuous_of_finiteDimensional :
    Continuous (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) := by
  let b := Module.finBasis ℝ E
  let eval : WeakDual ℝ E → Fin (Module.finrank ℝ E) → ℝ := fun f i ↦ f (b i)
  have heval_cont : Continuous eval := continuous_pi fun i ↦ WeakDual.eval_continuous (b i)
  let recon : (Fin (Module.finrank ℝ E) → ℝ) →ₗ[ℝ] StrongDual ℝ E :=
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap (b.constr ℝ v)
      map_add' := fun v w ↦ by
        ext x
        simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.constr_apply_fintype,
          Module.Basis.equivFun_apply, Pi.add_apply, smul_eq_mul, add_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      map_smul' := fun c v ↦ by
        ext x
        simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.constr_apply_fintype,
          Module.Basis.equivFun_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_apply]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hfun : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E) : WeakDual ℝ E → StrongDual ℝ E) =
      recon ∘ eval := by
    funext f
    apply ContinuousLinearMap.ext
    intro x
    change f x = b.constr ℝ (fun i ↦ f (b i)) x
    conv_lhs => rw [(b.sum_repr x).symm]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Module.Basis.constr_apply_fintype,
      Module.Basis.equivFun_apply]
  rw [hfun]
  exact recon.continuous_of_finiteDimensional.comp heval_cont

/-- On a finite-dimensional smooth real normed space, the $p$-duality map `dualityMapP p` is
norm-continuous for every `1 < p`. -/
theorem continuous_dualityMapP [IsSmoothNorm E] {p : ℝ} (hp : 1 < p) :
    Continuous (dualityMapP (E := E) p) :=
  strongDual_toWeakDual_continuous_of_finiteDimensional.comp
    (continuous_toWeakDual_dualityMapP (E := E) hp)

/-- On a finite-dimensional smooth real normed space, `x ↦ ‖x‖ ^ p / p` (`1 < p`) is Fréchet
differentiable everywhere with derivative `dualityMapP p x`. -/
theorem hasFDerivAt_norm_rpow_div [IsSmoothNorm E] {p : ℝ} (hp : 1 < p) (x : E) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ p / p) (dualityMapP p x) x := by
  refine HasFDerivAt.of_isLittleO (Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_)
  have hcont : ContinuousAt (dualityMapP (E := E) p) x := (continuous_dualityMapP hp).continuousAt
  have hclose : ∀ᶠ y in 𝓝 x, ‖dualityMapP p y - dualityMapP p x‖ < ε :=
    (hcont.sub continuousAt_const).norm.tendsto.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hclose] with y hy
  have hlo := subgradient_le_norm_rpow_div hp x y
  have hhi := subgradient_le_norm_rpow_div hp y x
  have hneg : dualityMapP p y (x - y) = -dualityMapP p y (y - x) := by rw [← map_neg, neg_sub]
  rw [hneg] at hhi
  have hdiff : (dualityMapP p y - dualityMapP p x) (y - x) ≤ ε * ‖y - x‖ := by
    calc
      (dualityMapP p y - dualityMapP p x) (y - x)
          ≤ ‖(dualityMapP p y - dualityMapP p x) (y - x)‖ := le_abs_self _
      _ ≤ ‖dualityMapP p y - dualityMapP p x‖ * ‖y - x‖ :=
            (dualityMapP p y - dualityMapP p x).le_opNorm (y - x)
      _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)
  rw [sub_apply] at hdiff
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [norm_nonneg (y - x)], by linarith⟩

/-- On a finite-dimensional smooth real normed space, `x ↦ ‖x‖ ^ p / p` (`1 < p`) is continuously
Fréchet differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_one_norm_rpow_div [IsSmoothNorm E] {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun y : E ↦ ‖y‖ ^ p / p) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_norm_rpow_div hp x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (fun y : E ↦ ‖y‖ ^ p / p) = dualityMapP (E := E) p :=
    funext fun x ↦ (hasFDerivAt_norm_rpow_div hp x).fderiv
  rw [hfderiv]
  exact continuous_dualityMapP hp

/-- On a finite-dimensional strictly convex real normed space, the continuous dual has a smooth
norm. -/
theorem isSmoothNorm_strongDual [StrictConvexSpace ℝ E] :
    IsSmoothNorm (StrongDual ℝ E) :=
  (strictConvexSpace_iff_isSmoothNorm_strongDual (𝕜 := ℝ)
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional).mp ‹_›

/-- On a finite-dimensional smooth real normed space, the continuous dual is strictly convex. -/
theorem strictConvexSpace_strongDual [IsSmoothNorm E] :
    StrictConvexSpace ℝ (StrongDual ℝ E) :=
  (isSmoothNorm_iff_strictConvexSpace_strongDual (𝕜 := ℝ)
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional).mp ‹_›

/-- The inverse $p$-duality map on a finite-dimensional strictly convex real normed space, sending
`v : StrongDual ℝ E` to the unique `x : E` whose canonical image in `E**` is `dualityMapP p' v`. -/
noncomputable def invDualityMapP [StrictConvexSpace ℝ E] (_p p' : ℝ) (v : StrongDual ℝ E) : E :=
  let _ : IsSmoothNorm (StrongDual ℝ E) := isSmoothNorm_strongDual
  (LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ (E := E))
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional).symm
    (dualityMapP p' v)

/-- Defining formula for `NormedSpace.invDualityMapP`. -/
theorem invDualityMapP_def [StrictConvexSpace ℝ E] (p p' : ℝ) (v : StrongDual ℝ E) :
    let _ : IsSmoothNorm (StrongDual ℝ E) := isSmoothNorm_strongDual
    invDualityMapP p p' v =
      (LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ (E := E))
        TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional).symm
        (dualityMapP p' v) := by
  rfl

private lemma inclusionInDoubleDual_invDualityMapP [StrictConvexSpace ℝ E] (p p' : ℝ)
    (v : StrongDual ℝ E) :
    let _ : IsSmoothNorm (StrongDual ℝ E) := isSmoothNorm_strongDual
    inclusionInDoubleDual ℝ E (invDualityMapP p p' v) = dualityMapP p' v := by
  let _ : IsSmoothNorm (StrongDual ℝ E) := isSmoothNorm_strongDual
  let e := LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ (E := E))
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  change e (e.symm (dualityMapP p' v)) = dualityMapP p' v
  exact e.apply_symm_apply _

/-- Evaluating `v` at `invDualityMapP p p' v` yields `‖v‖ ^ p'`. -/
@[simp, grind =]
theorem apply_invDualityMapP [StrictConvexSpace ℝ E] {p p' : ℝ} (hp : p.HolderConjugate p')
    (v : StrongDual ℝ E) :
    v (invDualityMapP p p' v) = ‖v‖ ^ p' := by
  let _ : IsSmoothNorm (StrongDual ℝ E) := isSmoothNorm_strongDual
  have hev := DFunLike.congr_fun (inclusionInDoubleDual_invDualityMapP p p' v) v
  change v (invDualityMapP p p' v) = dualityMapP p' v v at hev
  rw [hev, dualityMapP_apply_self hp.symm.lt]

/-- Norm identity `‖invDualityMapP p p' v‖ = ‖v‖ ^ (p' - 1)`. -/
@[simp, grind =]
theorem norm_invDualityMapP [StrictConvexSpace ℝ E] {p p' : ℝ} (hp : p.HolderConjugate p')
    (v : StrongDual ℝ E) :
    ‖invDualityMapP p p' v‖ = ‖v‖ ^ (p' - 1) := by
  let _ : IsSmoothNorm (StrongDual ℝ E) := isSmoothNorm_strongDual
  let e := LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ (E := E))
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  change ‖e.symm (dualityMapP p' v)‖ = ‖v‖ ^ (p' - 1)
  rw [e.symm.norm_map, norm_dualityMapP hp.symm.lt]

/-- Power-norm identity `‖invDualityMapP p p' v‖ ^ p = ‖v‖ ^ p'`. -/
@[grind =]
theorem norm_invDualityMapP_rpow [StrictConvexSpace ℝ E] {p p' : ℝ} (hp : p.HolderConjugate p')
    (v : StrongDual ℝ E) :
    ‖invDualityMapP p p' v‖ ^ p = ‖v‖ ^ p' := by
  rw [norm_invDualityMapP hp, ← Real.rpow_mul (norm_nonneg v)]
  have hexp : (p' - 1) * p = p' := by have hmul := hp.mul_eq_add; linarith
  rw [hexp]

/-- `invDualityMapP p p'` maps `0` to `0`. -/
@[simp, grind =]
theorem invDualityMapP_zero [StrictConvexSpace ℝ E] (p p' : ℝ) :
    invDualityMapP p p' (0 : StrongDual ℝ E) = 0 := by
  let _ : IsSmoothNorm (StrongDual ℝ E) := isSmoothNorm_strongDual
  rw [invDualityMapP_def, dualityMapP_zero, map_zero]

/-- `invDualityMapP p p'` is continuous on `StrongDual ℝ E`. -/
theorem continuous_invDualityMapP [StrictConvexSpace ℝ E] {p p' : ℝ}
    (hp : p.HolderConjugate p') :
    Continuous (invDualityMapP (E := E) p p') := by
  let _ : IsSmoothNorm (StrongDual ℝ E) := isSmoothNorm_strongDual
  let e := LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ (E := E))
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hfun : invDualityMapP (E := E) p p' = fun v ↦ e.symm (dualityMapP p' v) := rfl
  rw [hfun]
  exact e.symm.continuous.comp (continuous_dualityMapP hp.symm.lt)

/-- On a finite-dimensional smooth strictly convex real normed space, `dualityMapP p` is left
inverse to `invDualityMapP p p'`. -/
@[simp, grind =]
theorem dualityMapP_invDualityMapP [StrictConvexSpace ℝ E] [IsSmoothNorm E]
    {p p' : ℝ} (hp : p.HolderConjugate p') (v : StrongDual ℝ E) :
    dualityMapP p (invDualityMapP p p' v) = v := by
  symm
  refine eq_dualityMapP_of_mem_dualitySetP hp.lt
    ((mem_dualitySetP_iff_of_one_lt hp.lt).mpr ⟨?_, ?_⟩)
  · rw [apply_invDualityMapP hp, norm_invDualityMapP_rpow hp]
  · rw [norm_invDualityMapP hp, ← Real.rpow_mul (norm_nonneg v)]
    have hexp : (p' - 1) * (p - 1) = 1 := by have hmul := hp.mul_eq_add; nlinarith
    rw [hexp, Real.rpow_one]

/-- On a finite-dimensional smooth strictly convex real normed space, `invDualityMapP p p'` is left
inverse to `dualityMapP p`. -/
@[simp, grind =]
theorem invDualityMapP_dualityMapP [StrictConvexSpace ℝ E] [IsSmoothNorm E]
    {p p' : ℝ} (hp : p.HolderConjugate p') (x : E) :
    invDualityMapP p p' (dualityMapP p x) = x :=
  dualityMapP_injective hp.lt (dualityMapP_invDualityMapP hp (dualityMapP p x))

/-- Fréchet differentiability of the dual power functional `v ↦ ‖v‖ ^ p' / p'`, with derivative
given by evaluation at `invDualityMapP p p' v`. -/
theorem hasFDerivAt_dual_norm_rpow_div [StrictConvexSpace ℝ E] {p p' : ℝ}
    (hp : p.HolderConjugate p') (v : StrongDual ℝ E) :
    HasFDerivAt (fun w : StrongDual ℝ E ↦ ‖w‖ ^ p' / p')
      (inclusionInDoubleDual ℝ E (invDualityMapP p p' v)) v := by
  let _ : IsSmoothNorm (StrongDual ℝ E) := isSmoothNorm_strongDual
  rw [inclusionInDoubleDual_invDualityMapP p p' v]
  exact hasFDerivAt_norm_rpow_div hp.symm.lt v

/-- **Fenchel--Young equality characterization (dual form)**: on a finite-dimensional smooth
strictly convex space, `v x = ‖x‖ ^ p / p + ‖v‖ ^ p' / p'` holds if and only if
`x = invDualityMapP p p' v`. -/
theorem apply_eq_norm_rpow_div_add_iff_inv [StrictConvexSpace ℝ E] [IsSmoothNorm E]
    {p p' : ℝ} (hp : p.HolderConjugate p') (x : E) (v : StrongDual ℝ E) :
    v x = ‖x‖ ^ p / p + ‖v‖ ^ p' / p' ↔ x = invDualityMapP p p' v := by
  rw [apply_eq_norm_rpow_div_add_iff hp]
  exact ⟨fun h ↦ h ▸ (invDualityMapP_dualityMapP hp x).symm,
    fun h ↦ h ▸ (dualityMapP_invDualityMapP hp v).symm⟩

end FiniteDimSmooth

/-! ### Renorming carrier `NormedSpace.WithCore` -/

section WithCore

/-- A bundled norm specification on a real vector space `E`, pairing a real-valued function `norm`
with its norm axioms. -/
structure NormCore (E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- The norm function on `E`. -/
  norm : E → ℝ
  /-- Nonnegativity of `norm`. -/
  norm_nonneg : ∀ x : E, 0 ≤ norm x
  /-- Definiteness of `norm`. -/
  norm_eq_zero_iff : ∀ x : E, norm x = 0 ↔ x = 0
  /-- Absolute homogeneity of `norm`. -/
  norm_smul : ∀ (r : ℝ) (x : E), norm (r • x) = ‖r‖ * norm x
  /-- Triangle inequality for `norm`. -/
  norm_triangle : ∀ x y : E, norm (x + y) ≤ norm x + norm y

/-- The canonical `NormCore E` extracted from an existing `NormedSpace ℝ E` structure. -/
@[expose] def NormCore.ofNormedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormCore E where
  norm := fun x : E ↦ ‖x‖
  norm_nonneg := _root_.norm_nonneg
  norm_eq_zero_iff _ := norm_eq_zero
  norm_smul := _root_.norm_smul
  norm_triangle := norm_add_le

@[simp, grind =]
theorem NormCore.ofNormedSpace_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    (NormCore.ofNormedSpace E).norm x = ‖x‖ := rfl

/-- Type-copy of a real vector space `E` endowed with the norm specified by `c : NormCore E`. -/
structure WithCore {E : Type*} [AddCommGroup E] [Module ℝ E] (c : NormCore E) where
  /-- Unwrap an element of `WithCore c` to the underlying vector in `E`. -/
  ofWithCore : E

namespace WithCore

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {c : NormCore E}

/-- Wrap an element of `E` into `WithCore c`. -/
@[expose] def toWithCore (c : NormCore E) (x : E) : WithCore c := ⟨x⟩

@[simp, grind =]
theorem ofWithCore_toWithCore (c : NormCore E) (x : E) : (toWithCore c x).ofWithCore = x := rfl

@[simp, grind =]
theorem toWithCore_ofWithCore (x : WithCore c) : toWithCore c x.ofWithCore = x := rfl

/-- Extensionality for `WithCore c`. -/
@[ext]
theorem ext {x y : WithCore c} (h : x.ofWithCore = y.ofWithCore) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup (WithCore c) where
  add x y := ⟨x.ofWithCore + y.ofWithCore⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul n x := ⟨n • x.ofWithCore⟩
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  neg x := ⟨-x.ofWithCore⟩
  sub x y := ⟨x.ofWithCore - y.ofWithCore⟩
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  zsmul z x := ⟨z • x.ofWithCore⟩
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)

instance : Module ℝ (WithCore c) where
  smul r x := ⟨r • x.ofWithCore⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp, grind =]
theorem ofWithCore_zero : (0 : WithCore c).ofWithCore = 0 := rfl

@[simp, grind =]
theorem ofWithCore_add (x y : WithCore c) :
    (x + y).ofWithCore = x.ofWithCore + y.ofWithCore := rfl

@[simp, grind =]
theorem ofWithCore_sub (x y : WithCore c) :
    (x - y).ofWithCore = x.ofWithCore - y.ofWithCore := rfl

@[simp, grind =]
theorem ofWithCore_neg (x : WithCore c) : (-x).ofWithCore = -x.ofWithCore := rfl

@[simp, grind =]
theorem ofWithCore_smul (r : ℝ) (x : WithCore c) :
    (r • x).ofWithCore = r • x.ofWithCore := rfl

@[simp, grind =]
theorem toWithCore_zero (c : NormCore E) : toWithCore c 0 = 0 := rfl

@[simp, grind =]
theorem toWithCore_add (c : NormCore E) (x y : E) :
    toWithCore c (x + y) = toWithCore c x + toWithCore c y := rfl

@[simp, grind =]
theorem toWithCore_sub (c : NormCore E) (x y : E) :
    toWithCore c (x - y) = toWithCore c x - toWithCore c y := rfl

@[simp, grind =]
theorem toWithCore_neg (c : NormCore E) (x : E) :
    toWithCore c (-x) = -toWithCore c x := rfl

@[simp, grind =]
theorem toWithCore_smul (c : NormCore E) (r : ℝ) (x : E) :
    toWithCore c (r • x) = r • toWithCore c x := rfl

noncomputable instance : NormedAddCommGroup (WithCore c) :=
  let _ : Norm (WithCore c) := ⟨fun x ↦ c.norm x.ofWithCore⟩
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun x ↦ c.norm_nonneg x.ofWithCore
      norm_smul := fun r x ↦ c.norm_smul r x.ofWithCore
      norm_triangle := fun x y ↦ c.norm_triangle x.ofWithCore y.ofWithCore
      norm_eq_zero_iff := fun x ↦ by
        change c.norm x.ofWithCore = 0 ↔ x = 0
        rw [c.norm_eq_zero_iff]
        exact ⟨fun h ↦ ext h, fun h ↦ congrArg ofWithCore h⟩ }

noncomputable instance : NormedSpace ℝ (WithCore c) where
  norm_smul_le r x := (c.norm_smul r x.ofWithCore).le

@[simp, grind =]
theorem norm_def (x : WithCore c) : ‖x‖ = c.norm x.ofWithCore := rfl

@[simp, grind =]
theorem norm_toWithCore (c : NormCore E) (x : E) : ‖toWithCore c x‖ = c.norm x := rfl

/-- The canonical `ℝ`-linear equivalence between `WithCore c` and `E`. -/
@[expose] def linearEquiv (c : NormCore E) : WithCore c ≃ₗ[ℝ] E where
  toFun := ofWithCore
  invFun := toWithCore c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem linearEquiv_apply (c : NormCore E) (x : WithCore c) :
    linearEquiv c x = x.ofWithCore := rfl

@[simp, grind =]
theorem linearEquiv_symm_apply (c : NormCore E) (x : E) :
    (linearEquiv c).symm x = toWithCore c x := rfl

instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ (WithCore c) :=
  (linearEquiv c).symm.finiteDimensional

instance [Nontrivial E] : Nontrivial (WithCore c) :=
  (linearEquiv c).symm.injective.nontrivial

instance [Subsingleton E] : Subsingleton (WithCore c) :=
  (linearEquiv c).injective.subsingleton

/-- On a finite-dimensional real normed space `E`, the identity between `WithCore c` and `E` is a
continuous linear equivalence. -/
@[expose] noncomputable def continuousLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (c : NormCore F) : WithCore c ≃L[ℝ] F :=
  (linearEquiv c).toContinuousLinearEquiv

@[simp, grind =]
theorem continuousLinearEquiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (c : NormCore F) (x : WithCore c) :
    continuousLinearEquiv c x = x.ofWithCore := rfl

@[simp, grind =]
theorem continuousLinearEquiv_symm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (c : NormCore F) (x : F) :
    (continuousLinearEquiv c).symm x = toWithCore c x := rfl

end WithCore

end WithCore

/-! ### Monotone $C^\infty$ strictly convex norm approximation in finite dimension -/

section MonotoneSmoothApprox

private lemma weight_eq (j : ℕ) : (1 / (2 : ℝ) ^ (j + 2)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
  rw [pow_add, one_div_pow]; ring

private lemma even_pow_nonneg_real (m : ℕ) (t : ℝ) : 0 ≤ t ^ (2 * m) :=
  Even.pow_nonneg (even_two_mul m) t

private lemma even_pow_eq_abs (m : ℕ) (t : ℝ) : t ^ (2 * m) = |t| ^ (2 * m) := by
  rw [pow_mul, pow_mul, sq_abs]

private lemma tsum_inv_two_pow_add_two :
    ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) = 1 / 2 := by
  have hgeom : HasSum (fun j : ℕ ↦ ((1 / 2 : ℝ) ^ j)) 2 := by
    simpa [one_div] using hasSum_geometric_two
  have hscaled := hgeom.mul_left (1 / 4 : ℝ)
  have heq : (fun j : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j) =
      fun j : ℕ ↦ (1 / (2 : ℝ) ^ (j + 2)) := funext fun j ↦ (weight_eq j).symm
  rw [heq] at hscaled
  rw [hscaled.tsum_eq]
  norm_num

private lemma summable_weight_dual_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → StrongDual ℝ E) (hu : ∀ j, ‖u j‖ ≤ 1) (m : ℕ) (x : E) :
    Summable (fun j : ℕ ↦ (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m)) := by
  have hgeom : Summable (fun j : ℕ ↦ ((1 / 4 : ℝ) * ‖x‖ ^ (2 * m)) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_two).mul_left _
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (by positivity) (even_pow_nonneg_real m _))
    (fun j ↦ ?_) hgeom
  have habs : |u j x| ≤ ‖x‖ :=
    ((u j).le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right (hu j) (norm_nonneg x))
  have hpow : (u j x) ^ (2 * m) ≤ ‖x‖ ^ (2 * m) := by
    rw [even_pow_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs _
  rw [weight_eq]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) j]

private lemma contDiff_tsum_dual_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → StrongDual ℝ E) (hu : ∀ j, ‖u j‖ ≤ 1) (m : ℕ) :
    ContDiff ℝ ⊤ (fun x : E ↦ ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m)) := by
  let M : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin (2 * m) ↦ E) ℝ := fun j ↦
    (1 / (2 : ℝ) ^ (j + 2)) •
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin (2 * m)) (1 : ℝ)).compContinuousLinearMap
        (fun _ ↦ u j)
  have hM_norm : ∀ j, ‖M j‖ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    dsimp only [M]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), weight_eq]
    have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin (2 * m)) (1 : ℝ)) (fun _ ↦ u j)
    rw [ContinuousMultilinearMap.norm_mkPiRing, norm_one, one_mul] at hcomp
    have hprod : (∏ _i : Fin (2 * m), ‖u j‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ _root_.norm_nonneg _) (fun _ _ ↦ hu j)
    exact mul_le_of_le_one_right (by positivity) (hcomp.trans hprod)
  have hsumM : Summable M :=
    Summable.of_norm_bounded ((summable_geometric_two).mul_left (1 / 4 : ℝ)) hM_norm
  let S : ContinuousMultilinearMap ℝ (fun _ : Fin (2 * m) ↦ E) ℝ := ∑' j, M j
  have hS_apply : (fun x : E ↦ S (fun _ ↦ x)) =
      fun x : E ↦ ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m) := by
    funext x
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (2 * m) ↦ E) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (2 * m) ↦ E) ℝ (fun _ ↦ x)
    have hhas : HasSum (fun j ↦ ev (M j)) (ev S) := hsumM.hasSum.map ev ev.continuous
    have heval : ∀ j, ev (M j) = (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m) := fun j ↦ by
      simp [ev, M, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Fintype.card_fin]
    simpa [ev, heval] using hhas.tsum_eq.symm
  rw [← hS_apply]
  exact S.contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)

private lemma contDiff_smoothPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (u : ℕ → StrongDual ℝ E) (hu : ∀ j, ‖u j‖ ≤ 1) (m : ℕ) :
    ContDiff ℝ ⊤ (fun x : E ↦
      (1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m) +
        ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m)) := by
  have heuc : (fun x : E ↦ (1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m) +
        ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m)) =
      fun x : E ↦ (1 / 2 : ℝ) * (α ^ 2 * ⟪e x, e x⟫_ℝ) ^ m +
        ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m) := by
    funext x
    rw [real_inner_self_eq_norm_sq, ← mul_pow, pow_mul]
  rw [heuc]
  exact (contDiff_const.mul ((contDiff_const.mul (e.contDiff.inner ℝ e.contDiff)).pow m)).add
    (contDiff_tsum_dual_pow u hu m)

private lemma smoothPoly_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 < α)
    (u : ℕ → StrongDual ℝ E) (hu : ∀ j, ‖u j‖ ≤ 1) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂)
    (x : E) :
    ((1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m₁) +
        ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m₁)) ^ (1 / (2 * (m₁ : ℝ))) ≤
      ((1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m₂) +
        ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m₂)) ^ (1 / (2 * (m₂ : ℝ))) := by
  have hm₁_pos : (0 : ℝ) < 2 * (m₁ : ℝ) := by positivity
  have hm₂_pos : (0 : ℝ) < 2 * (m₂ : ℝ) := by
    have : 1 ≤ m₂ := hm₁.trans hm
    positivity
  let q : ℝ := (2 * (m₂ : ℝ)) / (2 * (m₁ : ℝ))
  have hq_ge : 1 ≤ q := (one_le_div hm₁_pos).mpr (by exact_mod_cast Nat.mul_le_mul_left 2 hm)
  let P₁ : ℝ := (1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m₁) +
    ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m₁)
  let P₂ : ℝ := (1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m₂) +
    ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m₂)
  have hP₁_nn : 0 ≤ P₁ := add_nonneg (by positivity)
    (tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (even_pow_nonneg_real m₁ _))
  have hpow_le : P₁ ^ q ≤ P₂ := by
    have hrpow_id : ∀ t : ℝ, 0 ≤ t → (t ^ (2 * m₁)) ^ q = t ^ (2 * m₂) := fun t ht ↦ by
      rw [← Real.rpow_natCast t (2 * m₁), ← Real.rpow_mul ht]
      have hmul : ((2 * m₁ : ℕ) : ℝ) * q = ((2 * m₂ : ℕ) : ℝ) := by
        dsimp only [q]; push_cast; exact mul_div_cancel₀ _ hm₁_pos.ne'
      rw [hmul, Real.rpow_natCast]
    have hsum1 := summable_weight_dual_pow u hu m₁ x
    have hsum2 := summable_weight_dual_pow u hu m₂ x
    have hfinite : ∀ N : ℕ,
        ((1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m₁) +
          ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m₁)) ^ q ≤ P₂ := by
      intro N
      let W : ℝ := (1 / 2 : ℝ) + ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2))
      have hW_pos : 0 < W := add_pos_of_pos_of_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hW_le : W ≤ 1 := by
        have htail : ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) ≤
            ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) :=
          (((summable_geometric_two).mul_left (1 / 4 : ℝ)).congr
            fun j ↦ (weight_eq j).symm).sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
        rw [tsum_inv_two_pow_add_two] at htail
        change (1 / 2 : ℝ) + ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) ≤ 1
        linarith
      let w : Fin (N + 1) → ℝ := Fin.cons ((1 / 2 : ℝ) / W)
        (fun i : Fin N ↦ (1 / (2 : ℝ) ^ ((i : ℕ) + 2)) / W)
      let f : Fin (N + 1) → ℝ := Fin.cons ((α * ‖e x‖) ^ (2 * m₁))
        (fun i : Fin N ↦ (u i x) ^ (2 * m₁))
      have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ w i := fun i _ ↦
        Fin.cases (div_nonneg (by norm_num) hW_pos.le)
          (fun _ ↦ div_nonneg (by positivity) hW_pos.le) i
      have hw_sum : ∑ i : Fin (N + 1), w i = 1 := by
        rw [Fin.sum_univ_succ]
        simp only [w, Fin.cons_zero, Fin.cons_succ,
          Fin.sum_univ_eq_sum_range (fun j ↦ (1 / (2 : ℝ) ^ (j + 2)) / W),
          ← Finset.sum_div, ← add_div]
        exact div_self hW_pos.ne'
      have hf_mem : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))), f i ∈ Set.Ici (0 : ℝ) := fun i _ ↦
        Fin.cases (pow_nonneg (mul_nonneg hα.le (norm_nonneg _)) _)
          (fun _ ↦ even_pow_nonneg_real m₁ _) i
      have hjensen := (convexOn_rpow hq_ge).map_sum_le hw_nn hw_sum hf_mem
      have hsum_wf : ∑ i : Fin (N + 1), w i • f i =
          ((1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m₁) +
            ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m₁)) / W := by
        rw [Fin.sum_univ_succ]
        simp only [smul_eq_mul, w, f, Fin.cons_zero, Fin.cons_succ]
        rw [div_mul_eq_mul_div, ← Fin.sum_univ_eq_sum_range]
        simp_rw [div_mul_eq_mul_div]
        rw [← Finset.sum_div, ← add_div]
      have hsum_wfq : ∑ i : Fin (N + 1), w i • (f i) ^ q =
          ((1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m₂) +
            ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m₂)) / W := by
        rw [Fin.sum_univ_succ]
        have hf0 : (f 0) ^ q = (α * ‖e x‖) ^ (2 * m₂) :=
          hrpow_id (α * ‖e x‖) (mul_nonneg hα.le (norm_nonneg _))
        have hfs : ∀ i : Fin N, (f i.succ) ^ q = (u i x) ^ (2 * m₂) := fun i ↦ by
          dsimp only [f]; rw [Fin.cons_succ, even_pow_eq_abs m₁, even_pow_eq_abs m₂]
          exact hrpow_id |u i x| (abs_nonneg _)
        simp only [smul_eq_mul, hf0, hfs, w, Fin.cons_zero, Fin.cons_succ]
        rw [div_mul_eq_mul_div, ← Fin.sum_univ_eq_sum_range]
        simp_rw [div_mul_eq_mul_div]
        rw [← Finset.sum_div, ← add_div]
      have hnum1_nn : 0 ≤ (1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m₁) +
          ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m₁) :=
        add_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (even_pow_nonneg_real m₁ _))
      have hnum2_nn : 0 ≤ (1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m₂) +
          ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m₂) :=
        add_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (even_pow_nonneg_real m₂ _))
      rw [hsum_wf, hsum_wfq, Real.div_rpow hnum1_nn hW_pos.le] at hjensen
      have hWq_le : W ^ q ≤ W := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hW_pos hW_le hq_ge
      have hmul := mul_le_mul_of_nonneg_right hjensen (Real.rpow_nonneg hW_pos.le q)
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hW_pos q).ne'] at hmul
      have hstep :
          ((1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m₁) +
              ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m₁)) ^ q ≤
          (1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m₂) +
            ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m₂) :=
        hmul.trans ((mul_le_mul_of_nonneg_left hWq_le (div_nonneg hnum2_nn hW_pos.le)).trans_eq
          (div_mul_cancel₀ _ hW_pos.ne'))
      have htsum_ge : (1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m₂) +
            ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m₂) ≤ P₂ :=
        add_le_add_right (hsum2.sum_le_tsum (Finset.range N)
          fun _ _ ↦ mul_nonneg (by positivity) (even_pow_nonneg_real m₂ _)) _
      exact hstep.trans htsum_ge
    exact le_of_tendsto ((tendsto_const_nhds.add hsum1.hasSum.tendsto_sum_nat).rpow_const
      (Or.inr (by positivity))) (Eventually.of_forall hfinite)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hP₁_nn q) hpow_le
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (m₂ : ℝ)))
  rw [← Real.rpow_mul hP₁_nn] at hrpow
  have hexp : q * (1 / (2 * (m₂ : ℝ))) = 1 / (2 * (m₁ : ℝ)) := by
    dsimp only [q]
    have hm₁_ne : (m₁ : ℝ) ≠ 0 := by positivity
    have hm₂_ne : (m₂ : ℝ) ≠ 0 := by
      have : 1 ≤ m₂ := hm₁.trans hm
      positivity
    field_simp [hm₁_ne, hm₂_ne]
  rwa [hexp] at hrpow

private lemma smoothPoly_triangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 < α)
    (u : ℕ → StrongDual ℝ E) (hu : ∀ j, ‖u j‖ ≤ 1) {m : ℕ} (hm : 1 ≤ m) (x y : E) :
    ((1 / 2 : ℝ) * (α * ‖e (x + y)‖) ^ (2 * m) +
        ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j (x + y)) ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) ≤
      ((1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m) +
        ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) +
      ((1 / 2 : ℝ) * (α * ‖e y‖) ^ (2 * m) +
        ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j y) ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) := by
  have hp_ge : (1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hp_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hsum_xy := summable_weight_dual_pow u hu m (x + y)
  let Px : ℝ := (1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * m) +
    ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * m)
  let Py : ℝ := (1 / 2 : ℝ) * (α * ‖e y‖) ^ (2 * m) +
    ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j y) ^ (2 * m)
  have hpow_w : ∀ (w t : ℝ), 0 ≤ w → 0 ≤ t →
      (w ^ (1 / (2 * (m : ℝ))) * t) ^ (2 * (m : ℝ)) = w * t ^ (2 * m) := fun w t hw ht ↦ by
    rw [Real.mul_rpow (Real.rpow_nonneg hw _) ht, ← Real.rpow_mul hw,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hfinite : ∀ N : ℕ,
      ((1 / 2 : ℝ) * (α * ‖e (x + y)‖) ^ (2 * m) +
        ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) * (u j (x + y)) ^ (2 * m)) ^
          (1 / (2 * (m : ℝ))) ≤
      Px ^ (1 / (2 * (m : ℝ))) + Py ^ (1 / (2 * (m : ℝ))) := by
    intro N
    let a : Fin (N + 1) → ℝ := Fin.cons ((1 / 2 : ℝ) ^ (1 / (2 * (m : ℝ))) * (α * ‖e x‖))
      (fun i : Fin N ↦ (1 / (2 : ℝ) ^ ((i : ℕ) + 2)) ^ (1 / (2 * (m : ℝ))) * |u i x|)
    let b : Fin (N + 1) → ℝ := Fin.cons ((1 / 2 : ℝ) ^ (1 / (2 * (m : ℝ))) * (α * ‖e y‖))
      (fun i : Fin N ↦ (1 / (2 : ℝ) ^ ((i : ℕ) + 2)) ^ (1 / (2 * (m : ℝ))) * |u i y|)
    have ha_nn : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ a i := fun i _ ↦
      Fin.cases (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity))
        (fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)) i
    have hb_nn : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ b i := fun i _ ↦
      Fin.cases (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity))
        (fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)) i
    have hmink := Real.Lp_add_le_of_nonneg (s := (Finset.univ : Finset (Fin (N + 1))))
      hp_ge ha_nn hb_nn
    have hlhs_le :
        (1 / 2 : ℝ) * (α * ‖e (x + y)‖) ^ (2 * m) +
          ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) * (u j (x + y)) ^ (2 * m) ≤
        ∑ i : Fin (N + 1), (a i + b i) ^ (2 * (m : ℝ)) := by
      rw [Fin.sum_univ_succ]
      simp only [a, b, Fin.cons_zero, Fin.cons_succ]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦
        ((1 / (2 : ℝ) ^ (j + 2)) ^ (1 / (2 * (m : ℝ))) * |u j x| +
          (1 / (2 : ℝ) ^ (j + 2)) ^ (1 / (2 * (m : ℝ))) * |u j y|) ^ (2 * (m : ℝ)))]
      refine add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ ?_)
      · rw [← mul_add, hpow_w (1 / 2) _ (by norm_num) (by positivity)]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by norm_num)
        rw [map_add, ← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hα.le
      · rw [← mul_add, hpow_w _ _ (by positivity) (by positivity), even_pow_eq_abs, map_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) _)
          (by positivity)
    have hsum_le : ∀ (z : E) (f : Fin (N + 1) → ℝ),
        f 0 = (1 / 2 : ℝ) ^ (1 / (2 * (m : ℝ))) * (α * ‖e z‖) →
        (∀ i : Fin N, f i.succ = (1 / (2 : ℝ) ^ ((i : ℕ) + 2)) ^ (1 / (2 * (m : ℝ))) * |u i z|) →
        ∑ i : Fin (N + 1), f i ^ (2 * (m : ℝ)) ≤
          (1 / 2 : ℝ) * (α * ‖e z‖) ^ (2 * m) +
            ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j z) ^ (2 * m) := fun z f hf0 hfs ↦ by
      rw [Fin.sum_univ_succ, hf0, hpow_w _ _ (by norm_num) (by positivity)]
      have h1 : ∑ i : Fin N, f i.succ ^ (2 * (m : ℝ)) =
          ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) * (u j z) ^ (2 * m) := by
        simp_rw [hfs]
        rw [Fin.sum_univ_eq_sum_range (fun j ↦
          ((1 / (2 : ℝ) ^ (j + 2)) ^ (1 / (2 * (m : ℝ))) * |u j z|) ^ (2 * (m : ℝ)))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpow_w _ _ (by positivity) (abs_nonneg _), ← even_pow_eq_abs]
      rw [h1]
      exact add_le_add_right ((summable_weight_dual_pow u hu m z).sum_le_tsum (Finset.range N)
        fun _ _ ↦ mul_nonneg (by positivity) (even_pow_nonneg_real m _)) _
    have hsum_a : ∑ i : Fin (N + 1), a i ^ (2 * (m : ℝ)) ≤ Px := hsum_le x a rfl (fun _ ↦ rfl)
    have hsum_b : ∑ i : Fin (N + 1), b i ^ (2 * (m : ℝ)) ≤ Py := hsum_le y b rfl (fun _ ↦ rfl)
    have hnn_lhs : 0 ≤ (1 / 2 : ℝ) * (α * ‖e (x + y)‖) ^ (2 * m) +
        ∑ j ∈ Finset.range N, (1 / (2 : ℝ) ^ (j + 2)) * (u j (x + y)) ^ (2 * m) :=
      add_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (even_pow_nonneg_real m _))
    have hnn_a : 0 ≤ ∑ i : Fin (N + 1), a i ^ (2 * (m : ℝ)) :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha_nn i (Finset.mem_univ _)) _
    have hnn_b : 0 ≤ ∑ i : Fin (N + 1), b i ^ (2 * (m : ℝ)) :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hb_nn i (Finset.mem_univ _)) _
    exact (Real.rpow_le_rpow hnn_lhs hlhs_le (by positivity)).trans
      (hmink.trans (add_le_add
        (Real.rpow_le_rpow hnn_a hsum_a (by positivity))
        (Real.rpow_le_rpow hnn_b hsum_b (by positivity))))
  exact le_of_tendsto ((tendsto_const_nhds.add hsum_xy.hasSum.tendsto_sum_nat).rpow_const
    (Or.inr (by positivity))) (Eventually.of_forall hfinite)

private lemma smoothApprox_strictConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 < α)
    (u : ℕ → StrongDual ℝ E) (hu : ∀ j, ‖u j‖ ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    (c : NormCore E)
    (hc : ∀ z : E, c.norm z = ((1 / 2 : ℝ) * (α * ‖e z‖) ^ (2 * m) +
      ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j z) ^ (2 * m)) ^ (1 / (2 * (m : ℝ)))) :
    StrictConvexSpace ℝ (WithCore c) := by
  have hp_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h2m_gt : (1 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (show 1 < 2 * m by omega)
  refine StrictConvexSpace.of_norm_combo_lt_one fun x y hx hy hxy ↦ ?_
  refine ⟨1 / 2, 1 / 2, by norm_num, ?_⟩
  let a : ℝ := 1 / 2
  let b : ℝ := 1 / 2
  have ha : 0 < a := by norm_num
  have hb : 0 < b := by norm_num
  have hab : a + b = 1 := by norm_num
  have hx_le : c.norm x.ofWithCore ≤ 1 := by simpa using hx.le
  have hy_le : c.norm y.ofWithCore ≤ 1 := by simpa using hy.le
  have he_ne : e x.ofWithCore ≠ e y.ofWithCore :=
    fun h ↦ hxy (WithCore.ext (e.injective h))
  change c.norm (a • x.ofWithCore + b • y.ofWithCore) < 1
  rw [hc]
  have hP_nn : ∀ z : E, 0 ≤ (1 / 2 : ℝ) * (α * ‖e z‖) ^ (2 * m) +
      ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j z) ^ (2 * m) := fun z ↦
    add_nonneg (by positivity)
      (tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (even_pow_nonneg_real m _))
  have hP_le_one : ∀ z : E, c.norm z ≤ 1 →
      (1 / 2 : ℝ) * (α * ‖e z‖) ^ (2 * m) +
        ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j z) ^ (2 * m) ≤ 1 := fun z hz ↦ by
    rw [hc] at hz
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hP_nn z) _) hz hp_pos.le
    rw [← Real.rpow_mul (hP_nn z), one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      Real.one_rpow] at hpow
    exact hpow
  have hPx := hP_le_one x.ofWithCore hx_le
  have hPy := hP_le_one y.ofWithCore hy_le
  have heuc_strict :
      ‖e (a • x.ofWithCore + b • y.ofWithCore)‖ ^ (2 * m) <
        a * ‖e x.ofWithCore‖ ^ (2 * m) + b * ‖e y.ofWithCore‖ ^ (2 * m) := by
    have hsc := (TauCeti.strictConvexOn_norm_rpow (E := EuclideanSpace ℝ (Fin d)) h2m_gt).2
      (mem_univ (e x.ofWithCore)) (mem_univ (e y.ofWithCore)) he_ne ha hb hab
    simp only [smul_eq_mul, show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast] at hsc
    simpa [map_add, map_smul] using hsc
  have hterm1 :
      (1 / 2 : ℝ) * (α * ‖e (a • x.ofWithCore + b • y.ofWithCore)‖) ^ (2 * m) <
        a * ((1 / 2 : ℝ) * (α * ‖e x.ofWithCore‖) ^ (2 * m)) +
          b * ((1 / 2 : ℝ) * (α * ‖e y.ofWithCore‖) ^ (2 * m)) := by
    have hmul := mul_lt_mul_of_pos_left heuc_strict (by positivity : 0 < (1 / 2 : ℝ) * α ^ (2 * m))
    simp only [mul_pow]; linarith
  have hterm2 :
      ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j (a • x.ofWithCore + b • y.ofWithCore)) ^ (2 * m) ≤
        a * (∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x.ofWithCore) ^ (2 * m)) +
          b * (∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j y.ofWithCore) ^ (2 * m)) := by
    have hsum_xy := summable_weight_dual_pow u hu m (a • x.ofWithCore + b • y.ofWithCore)
    have hsum_x := summable_weight_dual_pow u hu m x.ofWithCore
    have hsum_y := summable_weight_dual_pow u hu m y.ofWithCore
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hsum_x.mul_left a).tsum_add (hsum_y.mul_left b)]
    refine hsum_xy.tsum_le_tsum (fun j ↦ ?_) ((hsum_x.mul_left a).add (hsum_y.mul_left b))
    have hconv : (u j (a • x.ofWithCore + b • y.ofWithCore)) ^ (2 * m) ≤
        a * (u j x.ofWithCore) ^ (2 * m) + b * (u j y.ofWithCore) ^ (2 * m) := by
      have hc := (TauCeti.convexOn_norm_rpow (E := ℝ) h2m_gt.le).2
        (mem_univ (u j x.ofWithCore)) (mem_univ (u j y.ofWithCore)) ha.le hb.le hab
      simp only [smul_eq_mul, Real.norm_eq_abs,
        show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
        ← even_pow_eq_abs] at hc
      simpa [map_add, map_smul] using hc
    have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ (1 / (2 : ℝ) ^ (j + 2)))
    linarith
  have hcomb : a * ((1 / 2 : ℝ) * (α * ‖e x.ofWithCore‖) ^ (2 * m) +
      ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x.ofWithCore) ^ (2 * m)) +
    b * ((1 / 2 : ℝ) * (α * ‖e y.ofWithCore‖) ^ (2 * m) +
      ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j y.ofWithCore) ^ (2 * m)) ≤ 1 := by
    calc
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hPx ha.le)
          (mul_le_mul_of_nonneg_left hPy hb.le)
      _ = 1 := by linarith
  exact Real.rpow_lt_one (hP_nn _) (by linarith) (by positivity)

private lemma isSmoothNorm_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (c : NormCore E) (hC : ContDiffOn ℝ ⊤ c.norm ({0}ᶜ)) :
    IsSmoothNorm (WithCore c) := by
  rw [isSmoothNorm_iff]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [TauCeti.dualitySet_zero]
    exact Set.subsingleton_singleton
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [dualitySet_subsingleton_iff_exists_hasDerivAt hx_pos]
    have hx0 : x.ofWithCore ≠ 0 := fun h ↦ hx (WithCore.ext h)
    have hdiff : DifferentiableAt ℝ c.norm x.ofWithCore :=
      (hC.contDiffAt (isOpen_compl_singleton.mem_nhds hx0)).differentiableAt (by simp)
    let L : StrongDual ℝ E := fderiv ℝ c.norm x.ofWithCore
    let g : StrongDual ℝ (WithCore c) :=
      L.comp (WithCore.continuousLinearEquiv c).toContinuousLinearMap
    refine ⟨g, fun y ↦ ?_⟩
    have hline : HasDerivAt (fun t : ℝ ↦ x.ofWithCore + t • y.ofWithCore) y.ofWithCore 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y.ofWithCore).const_add x.ofWithCore
    have hfd : HasFDerivAt c.norm L (x.ofWithCore + (0 : ℝ) • y.ofWithCore) := by
      simpa using hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ c.norm (x.ofWithCore + t • y.ofWithCore))
        (L y.ofWithCore) 0 := hfd.comp_hasDerivAt (0 : ℝ) hline
    exact hcomp

private lemma exists_dense_seq_closedBall_strongDual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ u : ℕ → StrongDual ℝ E, (∀ j, ‖u j‖ ≤ 1) ∧
      ∀ v : StrongDual ℝ E, ‖v‖ ≤ 1 → ∀ ε > 0, ∃ j, ‖u j - v‖ < ε := by
  let S : Set (StrongDual ℝ E) := Metric.closedBall 0 1
  have hS_ne : Nonempty S := ⟨⟨0, by simp [S]⟩⟩
  have : TopologicalSpace.SeparableSpace S := inferInstance
  obtain ⟨u₀, hu₀⟩ := TopologicalSpace.exists_dense_seq S
  refine ⟨fun j ↦ (u₀ j).1, fun j ↦ ?_, fun v hv ε hε ↦ ?_⟩
  · exact mem_closedBall_zero_iff.mp (u₀ j).2
  · let v' : S := ⟨v, mem_closedBall_zero_iff.mpr hv⟩
    obtain ⟨y, ⟨j, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hu₀ v') ε hε
    exact ⟨j, by simpa [Subtype.dist_eq, dist_eq_norm, dist_comm] using hy⟩

private lemma smoothPoly_tendsto_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 < α)
    (u : ℕ → StrongDual ℝ E) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hd : ∀ v : StrongDual ℝ E, ‖v‖ ≤ 1 → ∀ ε > 0, ∃ j, ‖u j - v‖ < ε)
    (ν : ℕ → E → ℝ)
    (hν_def : ∀ k x, ν k x = ((1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * (k + 1)) +
      ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * (k + 1))) ^
        (1 / (2 * ((k + 1 : ℕ) : ℝ))))
    (hν_le : ∀ k x, ν k x ≤ ‖x‖) (hν_zero : ∀ k, ν k 0 = 0) (x : E) :
    Tendsto (fun k ↦ ν k x) atTop (𝓝 ‖x‖) := by
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun k ↦ ν k 0) = fun _ ↦ (0 : ℝ) := funext hν_zero
    rw [h0, norm_zero]; exact tendsto_const_nhds
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨v, hv_norm, hvx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    have hvx' : v x = ‖x‖ := by simpa using hvx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨j, hj⟩ := hd v hv_norm.le (ε / (2 * ‖x‖)) (by positivity)
    have huj_ge : ‖x‖ - ε / 2 ≤ |u j x| := by
      have hdiff : |u j x - v x| ≤ ‖u j - v‖ * ‖x‖ := by
        simpa [sub_apply] using (u j - v).le_opNorm x
      have hlt : ‖u j - v‖ * ‖x‖ < ε / 2 := by
        have := mul_lt_mul_of_pos_right hj hxn
        have hsimp : ε / (2 * ‖x‖) * ‖x‖ = ε / 2 := by field_simp [hxn.ne']
        linarith
      linarith [(abs_lt.mp (hvx' ▸ hdiff.trans_lt hlt)).1, le_abs_self (u j x)]
    have hlim_w :
        Tendsto (fun k : ℕ ↦ (1 / (2 : ℝ) ^ (j + 2)) ^ (1 / (2 * ((k + 1 : ℕ) : ℝ))))
          atTop (𝓝 1) := by
      have hnat : Tendsto (fun k : ℕ ↦ (2 * ((k + 1 : ℕ) : ℝ))) atTop atTop := by
        have : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [Nat.cast_add, Nat.cast_one] using this.const_mul_atTop zero_lt_two
      have hzero : Tendsto (fun k : ℕ ↦ (1 / (2 * ((k + 1 : ℕ) : ℝ)))) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp hnat).congr fun k ↦ by simp [one_div]
      simpa [Real.rpow_zero] using
        Tendsto.rpow tendsto_const_nhds hzero (Or.inl (by positivity))
    have hlim_prod :
        Tendsto (fun k : ℕ ↦
          (1 / (2 : ℝ) ^ (j + 2)) ^ (1 / (2 * ((k + 1 : ℕ) : ℝ))) * |u j x|)
          atTop (𝓝 |u j x|) := by simpa using hlim_w.mul_const |u j x|
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_prod) (ε / 2) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hterm_le :
        (1 / (2 : ℝ) ^ (j + 2)) ^ (1 / (2 * ((k + 1 : ℕ) : ℝ))) * |u j x| ≤ ν k x := by
      rw [hν_def]
      have hle_P : (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * (k + 1)) ≤
          (1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * (k + 1)) +
            ∑' i : ℕ, (1 / (2 : ℝ) ^ (i + 2)) * (u i x) ^ (2 * (k + 1)) := by
        have hle_tsum := (summable_weight_dual_pow u hu (k + 1) x).le_tsum j
          (fun _ _ ↦ mul_nonneg (by positivity) (even_pow_nonneg_real (k + 1) _))
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * (k + 1)) by positivity]
      have hr := Real.rpow_le_rpow
        (mul_nonneg (by positivity) (even_pow_nonneg_real (k + 1) _)) hle_P
        (by positivity : (0 : ℝ) ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)))
      rw [Real.mul_rpow (by positivity) (even_pow_nonneg_real (k + 1) _)] at hr
      have hev : ((u j x) ^ (2 * (k + 1))) ^ (1 / (2 * ((k + 1 : ℕ) : ℝ))) = |u j x| := by
        rw [even_pow_eq_abs, ← Real.rpow_natCast |u j x| (2 * (k + 1)),
          ← Real.rpow_mul (abs_nonneg _)]
        have hexp : ((2 * (k + 1) : ℕ) : ℝ) * (1 / (2 * ((k + 1 : ℕ) : ℝ))) = 1 := by
          push_cast; exact mul_one_div_cancel (by positivity)
        rw [hexp, Real.rpow_one]
      rwa [hev] at hr
    have hclose := hN k hk
    rw [Real.dist_eq, abs_lt] at hclose ⊢
    exact ⟨by linarith [hν_le k x], by linarith [hν_le k x]⟩

private lemma monotone_sphere_sInf_tendsto_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (ν : ℕ → E → ℝ)
    (hcont : ∀ k, Continuous (ν k)) (hmono : ∀ k x, ν k x ≤ ν (k + 1) x)
    (hpos : ∀ k x, x ≠ 0 → 0 < ν k x) (hle : ∀ k x, ν k x ≤ ‖x‖)
    (hsmul : ∀ k (r : ℝ) (x : E), ν k (r • x) = ‖r‖ * ν k x)
    (htend : ∀ x, Tendsto (fun k ↦ ν k x) atTop (𝓝 ‖x‖)) :
    ∃ lam : ℕ → ℝ, (∀ k, 0 < lam k ∧ lam k ≤ 1) ∧ Tendsto lam atTop (𝓝 1) ∧
      ∀ k x, lam k * ‖x‖ ≤ ν k x := by
  let S : Set E := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere (0 : E) 1
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hS_ne : S.Nonempty := ⟨‖x₀‖⁻¹ • x₀, by
    simp [S, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]⟩
  let lam : ℕ → ℝ := fun k ↦ sInf (ν k '' S)
  have hlam_min : ∀ k, ∃ x ∈ S, ν k x = lam k := fun k ↦ by
    obtain ⟨x, hxS, hxmin⟩ := hS_comp.exists_isMinOn hS_ne (hcont k).continuousOn
    have hleast : IsLeast (ν k '' S) (ν k x) :=
      ⟨⟨x, hxS, rfl⟩, by rintro _ ⟨y, hyS, rfl⟩; exact hxmin hyS⟩
    exact ⟨x, hxS, hleast.csInf_eq.symm⟩
  have hlam_pos_le : ∀ k, 0 < lam k ∧ lam k ≤ 1 := fun k ↦ by
    obtain ⟨x, hxS, hx_eq⟩ := hlam_min k
    have hx_norm : ‖x‖ = 1 := by simpa [S] using hxS
    exact ⟨hx_eq ▸ hpos k x (norm_ne_zero_iff.mp (by rw [hx_norm]; norm_num)),
      hx_eq ▸ hx_norm ▸ hle k x⟩
  have hlam_mul : ∀ k x, lam k * ‖x‖ ≤ ν k x := fun k x ↦ by
    by_cases hx : x = 0
    · subst hx; have h0 := hsmul k 0 0; simp at h0; simp [h0]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hle_s : lam k ≤ ν k (‖x‖⁻¹ • x) :=
        csInf_le (hS_comp.image (hcont k)).bddBelow
          ⟨_, by simp [S, norm_smul, inv_mul_cancel₀ hxn.ne'], rfl⟩
      rw [hsmul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le)] at hle_s
      have hmul := mul_le_mul_of_nonneg_right hle_s hxn.le
      have hsimp : ‖x‖⁻¹ * ν k x * ‖x‖ = ν k x := by field_simp [hxn.ne']
      linarith
  have hmono_le : ∀ j k x, j ≤ k → ν j x ≤ ν k x := fun j k x hjk ↦ by
    induction hjk with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (hmono m x)
  have hlam_tend : Tendsto lam atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let U : ℕ → Set E := fun k ↦ {x : E | 1 - ε / 2 < ν k x}
    have hU_cover : S ⊆ ⋃ k : ℕ, U k := fun x hxS ↦ by
      have ht := htend x; rw [show ‖x‖ = 1 by simpa [S] using hxS] at ht
      obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp ht) (ε / 2) (by positivity)
      have hkk := hk k le_rfl; rw [Real.dist_eq, abs_lt] at hkk
      exact Set.mem_iUnion.mpr ⟨k, by dsimp [U]; linarith⟩
    obtain ⟨F, hF⟩ := hS_comp.elim_finite_subcover U
      (fun k ↦ isOpen_lt continuous_const (hcont k)) hU_cover
    refine ⟨F.sup id, fun k hk ↦ ?_⟩
    obtain ⟨x, hxS, hx_eq⟩ := hlam_min k
    have hmem := hF hxS
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨j, hjF, hjx⟩ := hmem
    have hlam_gt : 1 - ε / 2 < lam k :=
      hx_eq ▸ lt_of_lt_of_le hjx (hmono_le j k x ((Finset.le_sup (f := id) hjF).trans hk))
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [(hlam_pos_le k).2]⟩
  exact ⟨lam, hlam_pos_le, hlam_tend, hlam_mul⟩

/-- **Monotone $C^\infty$ strictly convex norm approximation in finite dimension**:
every finite-dimensional real normed space `E` admits an increasing sequence of norms `c k` and
factors `lam k ∈ (0, 1]` with `lam k → 1` such that:
1. each renorming `WithCore (c k)` is strictly convex and smooth, and `(c k).norm` is $C^\infty$ on
   `{0}ᶜ`;
2. `(c k).norm x ≤ (c (k + 1)).norm x` for all `k` and `x`;
3. `lam k * ‖x‖ ≤ (c k).norm x ≤ ‖x‖` for all `k` and `x`;
4. `(c k).norm x → ‖x‖` as `k → ∞` for every `x`. -/
theorem exists_monotone_smooth_strictConvex_norm_approx (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ (c : ℕ → NormCore E) (lam : ℕ → ℝ),
      (∀ k, StrictConvexSpace ℝ (WithCore (c k)) ∧ IsSmoothNorm (WithCore (c k)) ∧
        ContDiffOn ℝ ⊤ (c k).norm ({0}ᶜ)) ∧
      (∀ k x, (c k).norm x ≤ (c (k + 1)).norm x) ∧
      (∀ k, 0 < lam k ∧ lam k ≤ 1) ∧
      Tendsto lam atTop (𝓝 1) ∧
      (∀ k x, lam k * ‖x‖ ≤ (c k).norm x ∧ (c k).norm x ≤ ‖x‖) ∧
      (∀ x, Tendsto (fun k ↦ (c k).norm x) atTop (𝓝 ‖x‖)) := by
  by_cases hsub : Subsingleton E
  · refine ⟨fun _ ↦ NormCore.ofNormedSpace E, fun _ ↦ 1, ?_, fun _ _ ↦ le_rfl,
      fun _ ↦ ⟨zero_lt_one, le_rfl⟩, tendsto_const_nhds,
      fun _ _ ↦ ⟨by simp, le_rfl⟩, fun x ↦ by simp⟩
    intro k
    refine ⟨StrictConvexSpace.of_norm_add_ne_two fun x y _ _ hxy _ ↦
        hxy (Subsingleton.elim x y), ?_, ?_⟩
    · rw [isSmoothNorm_iff]; intro x f₁ _ f₂ _; ext y; simp [Subsingleton.elim y 0]
    · have hemp : ({(0 : E)}ᶜ : Set E) = ∅ := by ext x; simp [Subsingleton.elim x 0]
      rw [hemp]; exact contDiffOn_empty
  · rw [not_subsingleton_iff_nontrivial] at hsub
    let d := Module.finrank ℝ E
    obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (𝕜 := ℝ) (E := E) (F := EuclideanSpace ℝ (Fin d)) finrank_euclideanSpace_fin.symm
    let α : ℝ := (‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1)⁻¹
    have hα_pos : 0 < α := inv_pos.mpr (by positivity)
    have hα_le : ∀ x : E, α * ‖e x‖ ≤ ‖x‖ := fun x ↦ by
      have hop := (e : E →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm x
      have hden : 0 < ‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1 := by positivity
      calc
        α * ‖e x‖ ≤ α * ((‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1) * ‖x‖) := by
          refine mul_le_mul_of_nonneg_left (hop.trans ?_) hα_pos.le; gcongr; linarith
        _ = ‖x‖ := by dsimp only [α]; field_simp [hden.ne']
    obtain ⟨u, hu_norm, hu_dense⟩ := exists_dense_seq_closedBall_strongDual (E := E)
    let P : ℕ → E → ℝ := fun k x ↦
      (1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * (k + 1)) +
        ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * (k + 1))
    let ν : ℕ → E → ℝ := fun k x ↦ P k x ^ (1 / (2 * ((k + 1 : ℕ) : ℝ)))
    have hP_nn : ∀ k x, 0 ≤ P k x := fun k x ↦
      add_nonneg (by positivity)
        (tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (even_pow_nonneg_real (k + 1) _))
    have hP_pos : ∀ k x, x ≠ 0 → 0 < P k x := fun k x hx ↦
      add_pos_of_pos_of_nonneg
        (by have : 0 < ‖e x‖ := norm_pos_iff.mpr fun h ↦ hx (e.injective (by simpa using h))
            positivity)
        (tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (even_pow_nonneg_real (k + 1) _))
    have hP_zero : ∀ k, P k 0 = 0 := fun k ↦ by
      simp [P, zero_pow (show 2 * (k + 1) ≠ 0 by omega)]
    have hν_eq_zero : ∀ k x, ν k x = 0 ↔ x = 0 := fun k x ↦
      ⟨fun h ↦ by by_contra hx; exact (Real.rpow_pos_of_pos (hP_pos k x hx) _).ne' h,
        fun h ↦ by subst h; dsimp only [ν]; rw [hP_zero, Real.zero_rpow (by positivity)]⟩
    have hν_smul : ∀ k (r : ℝ) (x : E), ν k (r • x) = ‖r‖ * ν k x := fun k r x ↦ by
      dsimp only [ν, P]
      have h1 : (α * ‖e (r • x)‖) ^ (2 * (k + 1)) =
          |r| ^ (2 * (k + 1)) * (α * ‖e x‖) ^ (2 * (k + 1)) := by
        rw [map_smul, norm_smul, Real.norm_eq_abs]; ring
      have h2 : ∀ j, (1 / (2 : ℝ) ^ (j + 2)) * (u j (r • x)) ^ (2 * (k + 1)) =
          |r| ^ (2 * (k + 1)) * ((1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * (k + 1))) := fun j ↦ by
        rw [map_smul, smul_eq_mul, mul_pow, even_pow_eq_abs (k + 1) r]; ring
      simp_rw [h1, h2, tsum_mul_left]
      have hfac : (1 / 2 : ℝ) * (|r| ^ (2 * (k + 1)) * (α * ‖e x‖) ^ (2 * (k + 1))) +
          |r| ^ (2 * (k + 1)) * ∑' j : ℕ, (1 / (2 : ℝ) ^ (j + 2)) * (u j x) ^ (2 * (k + 1)) =
          |r| ^ (2 * (k + 1)) * P k x := by dsimp only [P]; ring
      rw [hfac, Real.mul_rpow (pow_nonneg (abs_nonneg r) _) (hP_nn k x),
        ← Real.rpow_natCast |r| (2 * (k + 1)), ← Real.rpow_mul (abs_nonneg r),
        show ((2 * (k + 1) : ℕ) : ℝ) * (1 / (2 * ((k + 1 : ℕ) : ℝ))) = 1 by
          push_cast; exact mul_one_div_cancel (by positivity), Real.rpow_one, Real.norm_eq_abs]
    have hν_tri : ∀ k x y, ν k (x + y) ≤ ν k x + ν k y := fun k x y ↦
      smoothPoly_triangle e hα_pos u hu_norm (Nat.succ_le_succ (Nat.zero_le k)) x y
    let c : ℕ → NormCore E := fun k ↦
      ⟨ν k, fun x ↦ Real.rpow_nonneg (hP_nn k x) _, hν_eq_zero k, hν_smul k, hν_tri k⟩
    have hν_le_norm : ∀ k x, ν k x ≤ ‖x‖ := fun k x ↦ by
      have hP_le : P k x ≤ ‖x‖ ^ (2 * (k + 1)) := by
        have h1 : (1 / 2 : ℝ) * (α * ‖e x‖) ^ (2 * (k + 1)) ≤ (1 / 2 : ℝ) * ‖x‖ ^ (2 * (k + 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hα_le x) _) (by norm_num)
        have hsum_w : Summable (fun j : ℕ ↦ (1 / (2 : ℝ) ^ (j + 2)) * ‖x‖ ^ (2 * (k + 1))) :=
          (((summable_geometric_two).mul_left (1 / 4 : ℝ)).mul_right _).congr
            fun j ↦ by rw [weight_eq]
        have h2 := (summable_weight_dual_pow u hu_norm (k + 1) x).tsum_le_tsum (fun j ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [even_pow_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (((u j).le_opNorm x).trans
              (by simpa using mul_le_mul_of_nonneg_right (hu_norm j) (norm_nonneg x))) _) hsum_w
        rw [tsum_mul_right, tsum_inv_two_pow_add_two] at h2
        dsimp only [P]; linarith
      have hr := Real.rpow_le_rpow (hP_nn k x) hP_le
        (by positivity : (0 : ℝ) ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)))
      rw [← Real.rpow_natCast ‖x‖ (2 * (k + 1)), ← Real.rpow_mul (norm_nonneg x),
        show ((2 * (k + 1) : ℕ) : ℝ) * (1 / (2 * ((k + 1 : ℕ) : ℝ))) = 1 by
          push_cast; exact mul_one_div_cancel (by positivity), Real.rpow_one] at hr
      exact hr
    have hν_mono : ∀ k x, ν k x ≤ ν (k + 1) x := fun k x ↦
      smoothPoly_mono e hα_pos u hu_norm (Nat.succ_le_succ (Nat.zero_le k))
        (Nat.le_succ (k + 1)) x
    have hν_contDiff : ∀ k, ContDiffOn ℝ ⊤ (ν k) ({0}ᶜ) := fun k ↦
      (contDiff_smoothPoly e α u hu_norm (k + 1)).contDiffOn.rpow_const_of_ne
        fun x hx ↦ (hP_pos k x hx).ne'
    have hν_cont : ∀ k, Continuous (ν k) := fun k ↦ by
      refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
      have h1 : ν k y - ν k x ≤ ν k (y - x) := by
        have := hν_tri k x (y - x); rw [add_sub_cancel] at this; linarith
      have h2 : ν k x - ν k y ≤ ν k (y - x) := by
        have := hν_tri k y (x - y); rw [add_sub_cancel] at this
        have hneg : ν k (x - y) = ν k (y - x) := by simpa [neg_sub] using hν_smul k (-1) (y - x)
        linarith
      rw [Real.dist_eq, abs_lt]
      have hle : ν k (y - x) < ε :=
        (hν_le_norm k (y - x)).trans_lt (by simpa [dist_eq_norm] using hy)
      exact ⟨by linarith, by linarith⟩
    have hν_tendsto : ∀ x : E, Tendsto (fun k ↦ ν k x) atTop (𝓝 ‖x‖) := fun x ↦
      smoothPoly_tendsto_norm e hα_pos u hu_norm hu_dense ν (fun _ _ ↦ rfl)
        hν_le_norm (fun k ↦ (hν_eq_zero k 0).mpr rfl) x
    obtain ⟨lam, hlam_pos_le, hlam_tendsto, hlam_mul_le⟩ :=
      monotone_sphere_sInf_tendsto_one ν hν_cont hν_mono
        (fun k x hx ↦ Real.rpow_pos_of_pos (hP_pos k x hx) _) hν_le_norm hν_smul hν_tendsto
    refine ⟨c, lam, fun k ↦ ?_, hν_mono, hlam_pos_le, hlam_tendsto,
      fun k x ↦ ⟨hlam_mul_le k x, hν_le_norm k x⟩, hν_tendsto⟩
    exact ⟨smoothApprox_strictConvex e hα_pos u hu_norm
        (Nat.succ_le_succ (Nat.zero_le k)) (c k) (fun _ ↦ rfl),
      isSmoothNorm_of_contDiffOn (c k) (hν_contDiff k), hν_contDiff k⟩

end MonotoneSmoothApprox

/-! ### Smooth bounded `1`-Lipschitz distance-generating family on separable spaces -/

section SmoothLipschitzFamily

private lemma exists_smooth_bounded_lipschitzOne_arctan (M : ℕ) :
    let R : ℝ := (M : ℝ) + 1
    let θ : ℝ → ℝ := fun t ↦ R * Real.arctan (t / R)
    ContDiff ℝ ⊤ θ ∧ Bornology.IsBounded (Set.range θ) ∧ LipschitzWith 1 θ ∧
      ∀ a b : ℝ,
        |a - b| / (1 + (max |a| |b| / R) ^ 2) ≤ |θ a - θ b| := by
  intro R θ
  have hR_pos : 0 < R := by positivity
  have hderiv : ∀ t : ℝ, HasDerivAt θ (1 / (1 + (t / R) ^ 2)) t := fun t ↦ by
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / R) (1 / R) t := (hasDerivAt_id t).div_const R
    have hcomp := (Real.hasDerivAt_arctan (t / R)).comp t hdiv
    have hmul : HasDerivAt θ (R * (1 / (1 + (t / R) ^ 2) * (1 / R))) t := hcomp.const_mul R
    have heq : R * (1 / (1 + (t / R) ^ 2) * (1 / R)) = 1 / (1 + (t / R) ^ 2) := by
      field_simp [hR_pos.ne']
    rwa [heq] at hmul
  have hcd : ContDiff ℝ ⊤ θ :=
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const R))
  have hbdd : Bornology.IsBounded (Set.range θ) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨R * (Real.pi / 2), ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hR_pos]
    refine mul_le_mul_of_nonneg_left ?_ hR_pos.le
    exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hlip : LipschitzWith 1 θ := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
    rw [(hderiv t).deriv]
    have hle : ‖(1 : ℝ) / (1 + (t / R) ^ 2)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (t / R)]) (by positivity)
    exact_mod_cast hle
  have hlower_lt : ∀ a b : ℝ, a < b →
      (b - a) / (1 + (max |a| |b| / R) ^ 2) ≤ θ b - θ a := fun a b hlt ↦ by
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope θ (fun t ↦ 1 / (1 + (t / R) ^ 2)) hlt
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
    have hc_abs : |c| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hc.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, hc.2]⟩
    have hden_le : 1 + (c / R) ^ 2 ≤ 1 + (max |a| |b| / R) ^ 2 := by
      have h1 : |c| / R ≤ max |a| |b| / R := div_le_div_of_nonneg_right hc_abs hR_pos.le
      rw [div_pow, ← sq_abs c, ← div_pow]
      exact add_le_add_right (pow_le_pow_left₀ (by positivity) h1 2) 1
    have hslope : 1 / (1 + (max |a| |b| / R) ^ 2) ≤ (θ b - θ a) / (b - a) :=
      hmv ▸ one_div_le_one_div_of_le (by positivity) hden_le
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hmul := mul_le_mul_of_nonneg_right hslope hba.le
    rwa [div_mul_cancel₀ _ hba.ne', one_div_mul_eq_div] at hmul
  have hlower : ∀ a b : ℝ, |a - b| / (1 + (max |a| |b| / R) ^ 2) ≤ |θ a - θ b| := fun a b ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · rw [abs_sub_comm a b, abs_sub_comm (θ a) (θ b), abs_of_pos (sub_pos.mpr hlt)]
      exact (hlower_lt a b hlt).trans (le_abs_self _)
    · simp
    · rw [abs_of_pos (sub_pos.mpr hgt), max_comm |a| |b|]
      exact (hlower_lt b a hgt).trans (le_abs_self _)
  exact ⟨hcd, hbdd, hlip, hlower⟩

/-- **Smooth bounded $1$-Lipschitz distance-generating family**: on any separable real normed
space `E`, there exists a countable sequence `φ : ℕ → E → ℝ` of $C^\infty$, bounded, $1$-Lipschitz
functions whose oscillation supremum recovers the metric distance everywhere:
`dist x y = ⨆ k, |φ k x - φ k y|`. -/
theorem exists_seq_contDiff_bounded_lipschitzOne_dist_eq_iSup (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E] :
    ∃ φ : ℕ → E → ℝ,
      (∀ k, ContDiff ℝ ⊤ (φ k) ∧ Bornology.IsBounded (Set.range (φ k)) ∧
        LipschitzWith 1 (φ k)) ∧
      ∀ x y : E, BddAbove (Set.range fun k ↦ |φ k x - φ k y|) ∧
        dist x y = ⨆ k, |φ k x - φ k y| := by
  by_cases hsub : Subsingleton E
  · refine ⟨fun _ _ ↦ 0, fun _ ↦ ⟨contDiff_const,
      (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩,
      (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩, fun x y ↦ ?_⟩
    rw [Subsingleton.elim x y, dist_self]
    exact ⟨⟨0, by rintro _ ⟨_, rfl⟩; simp⟩, by simp⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq E
    have hchoose : ∀ n : ℕ, ∃ u : StrongDual ℝ E, ‖u‖ ≤ 1 ∧ u (d n) = ‖d n‖ := fun n ↦ by
      obtain ⟨u, hun, hux⟩ := exists_dual_vector'' ℝ (d n)
      exact ⟨u, hun, by simpa using hux⟩
    choose u hu_norm hu_val using hchoose
    let θ : ℕ → ℝ → ℝ := fun M t ↦ ((M : ℝ) + 1) * Real.arctan (t / ((M : ℝ) + 1))
    let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    let φ : ℕ → E → ℝ := fun k ↦ θ (e k).2 ∘ u (e k).1
    have hφ_lip : ∀ k, LipschitzWith 1 (φ k) := fun k ↦ by
      have hu_lip : LipschitzWith 1 (u (e k).1) :=
        LipschitzWith.of_dist_le_mul fun a b ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          calc
            ‖u (e k).1 (a - b)‖ ≤ ‖u (e k).1‖ * ‖a - b‖ := (u (e k).1).le_opNorm _
            _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right (hu_norm _) (norm_nonneg _)
            _ = (1 : ℝ≥0) * ‖a - b‖ := by simp
      simpa [φ] using (exists_smooth_bounded_lipschitzOne_arctan (e k).2).2.2.1.comp hu_lip
    refine ⟨φ, fun k ↦ ⟨(exists_smooth_bounded_lipschitzOne_arctan (e k).2).1.comp
        (u (e k).1).contDiff,
      (exists_smooth_bounded_lipschitzOne_arctan (e k).2).2.1.subset
        (Set.range_comp_subset_range _ _), hφ_lip k⟩, fun x y ↦ ?_⟩
    have hle_dist : ∀ k, |φ k x - φ k y| ≤ dist x y := fun k ↦ by
      simpa [Real.dist_eq] using (hφ_lip k).dist_le_mul x y
    have hbdd : BddAbove (Set.range fun k ↦ |φ k x - φ k y|) :=
      ⟨dist x y, by rintro _ ⟨k, rfl⟩; exact hle_dist k⟩
    refine ⟨hbdd, le_antisymm ?_ (ciSup_le hle_dist)⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨w, ⟨n, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp (hd_dense (x - y)) (ε / 4) (by positivity)
    have hdist_xy : ‖(x - y) - d n‖ < ε / 4 := by simpa [dist_eq_norm, dist_comm] using hw
    have htri : dist x y ≤ |u n (x - y)| + ε / 2 := by
      rw [dist_eq_norm]
      have h1 : ‖x - y‖ ≤ ‖d n‖ + ‖(x - y) - d n‖ := by
        have := norm_add_le (d n) ((x - y) - d n)
        simpa [add_sub_cancel] using this
      have h2 : |u n (d n) - u n (x - y)| ≤ ‖(x - y) - d n‖ := by
        rw [← map_sub, ← Real.norm_eq_abs]
        exact ((u n).le_opNorm _).trans
          (by simpa [norm_sub_rev] using mul_le_mul_of_nonneg_right (hu_norm n) (norm_nonneg _))
      have h3 : ‖d n‖ - u n (x - y) ≤ ‖(x - y) - d n‖ := by
        rw [← hu_val n]; exact (le_abs_self _).trans h2
      linarith [le_abs_self (u n (x - y))]
    have hlim_ratio :
        Tendsto (fun M : ℕ ↦
          |u n x - u n y| / (1 + (max |u n x| |u n y| / ((M : ℝ) + 1)) ^ 2))
          atTop (𝓝 |u n x - u n y|) := by
      have hinv : Tendsto (fun M : ℕ ↦ max |u n x| |u n y| / ((M : ℝ) + 1)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun M : ℕ ↦ (M : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp hnat).const_mul (max |u n x| |u n y|)
      have hden : Tendsto (fun M : ℕ ↦ 1 + (max |u n x| |u n y| / ((M : ℝ) + 1)) ^ 2)
          atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (hinv.pow 2)
      have hq : Tendsto (fun M : ℕ ↦
          |u n x - u n y| / (1 + (max |u n x| |u n y| / ((M : ℝ) + 1)) ^ 2))
          atTop (𝓝 (|u n x - u n y| / 1)) :=
        tendsto_const_nhds.div hden one_ne_zero
      simpa using hq
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim_ratio) (ε / 2) (by positivity)
    have hM0 := hM M le_rfl
    rw [Real.dist_eq, abs_lt] at hM0
    let k : ℕ := e.symm (n, M)
    have hlow := (exists_smooth_bounded_lipschitzOne_arctan M).2.2.2 (u n x) (u n y)
    have hφk : |φ k x - φ k y| = |θ M (u n x) - θ M (u n y)| := by
      dsimp only [φ, Function.comp_apply, k]
      rw [Equiv.apply_symm_apply]
    have hsub : |u n (x - y)| = |u n x - u n y| := by rw [map_sub]
    have hsup_ge : |φ k x - φ k y| ≤ ⨆ j, |φ j x - φ j y| := le_ciSup hbdd k
    linarith

end SmoothLipschitzFamily

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `x ↦ ‖x‖ ^ 3 / 3` is `ContDiff ℝ 1`. -/
theorem contDiff_one_norm_rpow_div_euclidean_fin_two :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (3 : ℝ) / (3 : ℝ)) :=
  contDiff_one_norm_rpow_div (by norm_num : (1 : ℝ) < 3)

/-- Explicit formula for `invDualityMapP 2 2` on `EuclideanSpace ℝ (Fin 2)`: it agrees with the
inverse Fréchet--Riesz isometry `(InnerProductSpace.toDual ℝ _).symm`. -/
theorem invDualityMapP_euclidean_fin_two_eq
    (v : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    invDualityMapP 2 2 v = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm v := by
  have hp : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  apply dualityMapP_injective hp.lt
  rw [dualityMapP_invDualityMapP hp, InnerProductSpace.dualityMapP_two_eq_toDual,
    LinearIsometryEquiv.apply_symm_apply]

/-- Negative witness on `Fin 2 → ℝ`: the supremum norm is not strictly convex. -/
theorem not_strictConvexSpace_pi_fin_two : ¬ StrictConvexSpace ℝ (Fin 2 → ℝ) := by
  intro hsc
  let x : Fin 2 → ℝ := fun _ ↦ 1
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by
    rw [Pi.norm_def]
    have h1 : (Finset.univ.sup fun i : Fin 2 ↦ ‖y i‖₊) = (1 : NNReal) :=
      le_antisymm (Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [y])
        (le_trans (by simp [y]) (Finset.le_sup (f := fun i : Fin 2 ↦ ‖y i‖₊) (Finset.mem_univ 0)))
    simp [h1]
  have hxy : x ≠ y := fun h ↦ by have := congrFun h 1; simp [x, y] at this
  have hadd : ‖x + y‖ = ‖x‖ + ‖y‖ := by
    refine le_antisymm (norm_add_le x y) ?_
    rw [hx, hy]
    have h0 : (1 : ℝ) + 1 = ‖(x + y) 0‖ := by simp [x, y]; norm_num
    rw [h0]; exact norm_le_pi_norm (x + y) 0
  exact hxy (eq_of_norm_eq_of_norm_add_eq (hx.trans hy.symm) hadd)

/-- Concrete application witness: although `Fin 2 → ℝ` is neither smooth nor strictly convex, it
admits a monotone approximating sequence of smooth, strictly convex norms that are $C^\infty$ away
from `0`. -/
theorem exists_monotone_smooth_strictConvex_norm_approx_pi_fin_two :
    (¬ IsSmoothNorm (Fin 2 → ℝ) ∧ ¬ StrictConvexSpace ℝ (Fin 2 → ℝ)) ∧
    ∃ (c : ℕ → NormCore (Fin 2 → ℝ)) (lam : ℕ → ℝ),
      (∀ k, StrictConvexSpace ℝ (WithCore (c k)) ∧ IsSmoothNorm (WithCore (c k)) ∧
        ContDiffOn ℝ ⊤ (c k).norm ({0}ᶜ)) ∧
      (∀ k x, (c k).norm x ≤ (c (k + 1)).norm x) ∧
      (∀ k, 0 < lam k ∧ lam k ≤ 1) ∧
      Tendsto lam atTop (𝓝 1) ∧
      (∀ k x, lam k * ‖x‖ ≤ (c k).norm x ∧ (c k).norm x ≤ ‖x‖) ∧
      (∀ x, Tendsto (fun k ↦ (c k).norm x) atTop (𝓝 ‖x‖)) :=
  ⟨⟨not_isSmoothNorm_pi_fin_two, not_strictConvexSpace_pi_fin_two⟩,
    exists_monotone_smooth_strictConvex_norm_approx (Fin 2 → ℝ)⟩

end Witnesses

end NormedSpace
