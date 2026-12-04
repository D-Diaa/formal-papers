/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.ProximalBundle.Subdifferential

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Positivity
import PaperLib.Optimization.Convex.FenchelRockafellar

/-!
# Inexact Proximal Sets, Approximate-Subdifferential Characterization, and Ensemble Averaging

Hilbert-space variational analysis for $\varepsilon$-inexact proximal steps:

1. **Inexact proximal sets** (`PaperLib.Optimization.inexactProxSet`): the $\varepsilon$-sublevel
   set of the quadratically regularized objective
   $x \mapsto \varphi(x) + \frac{1}{2\tau}\|x - y\|^2$, with definitional and `@[simp, grind =]`
   membership characterizations, tolerance monotonicity, zero-tolerance identification with
   `TauCeti.moreauYosidaResolvent`, global pointwise and resolvent comparisons, and real-valued
   coercion specialization.
2. **Schmidt–Le Roux–Bach approximate-subdifferential characterization** (see
`PaperLib.Optimization.exists_norm_le_sqrt_mul_and_mem_approxSubdifferential_of_mem_inexactProxSet`
   and `PaperLib.Optimization.exists_norm_le_sqrt_mul_and_mem_approxSubdifferential_coe`): every
   point $x \in \mathrm{prox}_{\tau \varphi}^\varepsilon(y)$ admits a perturbation $p$ with
   $\|p\| \le \sqrt{2 \tau \varepsilon}$ such that
   $\tau^{-1}(y - x - p) \in \partial_\varepsilon \varphi(x)$, proved via Fenchel–Rockafellar
   dual attainment (`TauCeti.exists_fenchelDual_attainment`).
3. **Multi-agent / ensemble proximal averaging**
   (`PaperLib.Optimization.average_proximalMap_mem_inexactProxSet` and
   `PaperLib.Optimization.average_proximalMap_mem_inexactProxSet_finiteDimensional`):
   the average of individual proximal steps at heterogeneous centers $v_i$ belongs to the inexact
   proximal set at the average center $\bar{v}$ with explicit tolerance and dispersion bounds.
4. **Minimal-norm distance projection** (`PaperLib.Optimization.setMinNorm`,
   `PaperLib.Optimization.exists_mem_norm_eq_setMinNorm`,
   `PaperLib.Optimization.exists_norm_add_eq_setMinNorm_vadd_approxSubdifferential`):
   attainment of the minimal norm on nonempty closed convex subsets and translated
   $\varepsilon$-subdifferentials.
5. **Nontrivial witness and sharpness**
   (`PaperLib.Optimization.exists_nontrivial_mem_inexactProxSet_not_resolvent`): strict separation
   between inexact proximal sets and exact resolvents on any nontrivial Hilbert space.

## Main definitions

- `PaperLib.Optimization.inexactProxSet`: the $\varepsilon$-inexact proximal sublevel set of an
  extended-real functional.
- `PaperLib.Optimization.setMinNorm`: minimal norm $\inf_{v \in K} \|v\|$ of a subset $K$.

## Main results

- `PaperLib.Optimization.inexactProxSet_def`, `PaperLib.Optimization.mem_inexactProxSet_iff`,
  `PaperLib.Optimization.inexactProxSet_mono`, `PaperLib.Optimization.inexactProxSet_zero`,
  `PaperLib.Optimization.mem_inexactProxSet_iff_forall_le`,
  `PaperLib.Optimization.mem_inexactProxSet_iff_of_mem_moreauYosidaResolvent`,
  `PaperLib.Optimization.mem_inexactProxSet_coe_iff`.
- `PaperLib.Optimization.convex_epigraph_coe_of_convexOn`.
- Approximate-subdifferential characterization of inexact proximal steps:
`PaperLib.Optimization.exists_norm_le_sqrt_mul_and_mem_approxSubdifferential_of_mem_inexactProxSet`,
  `PaperLib.Optimization.exists_norm_le_sqrt_mul_and_mem_approxSubdifferential_coe`.
- `PaperLib.Optimization.average_proximalMap_mem_inexactProxSet`,
  `PaperLib.Optimization.average_proximalMap_mem_inexactProxSet_finiteDimensional`.
- `PaperLib.Optimization.setMinNorm_def`, `PaperLib.Optimization.setMinNorm_nonneg`,
  `PaperLib.Optimization.setMinNorm_le_norm_of_mem`,
  `PaperLib.Optimization.exists_mem_norm_eq_setMinNorm`,
  `PaperLib.Optimization.exists_norm_add_eq_setMinNorm_vadd_approxSubdifferential`.
- `PaperLib.Optimization.exists_nontrivial_mem_inexactProxSet_not_resolvent`.

## References

- M. V. Solodov and B. F. Svaiter, *A Unified Framework for Some Inexact Proximal Point
  Algorithms*, Numerical Functional Analysis and Optimization (2001),
  DOI: `10.1081/nfa-100108320`.
- A. D. Ioffe, *Approximate subdifferentials and applications II*, Mathematika (1986),
  DOI: `10.1112/s0025579300013930`.
- W. de Oliveira, C. Sagastizábal, and C. Lemaréchal, *Convex proximal bundle methods in depth:
  a unified analysis for inexact oracles*, Mathematical Programming (2014),
  DOI: `10.1007/s10107-014-0809-6`.
- J.-B. Hiriart-Urruty and C. Lemaréchal, *Fundamentals of Convex Analysis*, Springer (2001),
  DOI: `10.1007/978-3-642-56468-0`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer (2017), DOI: `10.1007/978-3-319-48311-5`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace PaperLib.Optimization

/-! ### Inexact proximal sets and basic characterizations -/

section InexactProxSet

/-- The $\varepsilon$-inexact proximal set of `φ : H → EReal` at center `y` with step size
`τ : ℝ≥0`: all points `x` whose quadratically penalized objective
`φ x + ‖x - y‖ ^ 2 / (2 * τ)` lies within `ε` of the Moreau–Yosida value `TauCeti.moreauYosida`. -/
def inexactProxSet {H : Type*} [SeminormedAddCommGroup H]
    (φ : H → EReal) (τ : ℝ≥0) (ε : ℝ) (y : H) : Set H :=
  {x | φ x + ((‖x - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
    TauCeti.moreauYosida φ τ y + (ε : EReal)}

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Definitional set-comprehension of `inexactProxSet`. -/
theorem inexactProxSet_def (φ : H → EReal) (τ : ℝ≥0) (ε : ℝ) (y : H) :
    inexactProxSet φ τ ε y =
      {x | φ x + ((‖x - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
        TauCeti.moreauYosida φ τ y + (ε : EReal)} := by
  rfl

/-- Membership characterization of `inexactProxSet`. -/
@[simp, grind =]
theorem mem_inexactProxSet_iff {φ : H → EReal} {τ : ℝ≥0} {ε : ℝ} {y x : H} :
    x ∈ inexactProxSet φ τ ε y ↔
      φ x + ((‖x - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
        TauCeti.moreauYosida φ τ y + (ε : EReal) := by
  exact Iff.rfl

/-- Tolerance monotonicity: enlarging `ε` enlarges `inexactProxSet φ τ ε y`. -/
theorem inexactProxSet_mono {φ : H → EReal} {τ : ℝ≥0} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (y : H) :
    inexactProxSet φ τ ε₁ y ⊆ inexactProxSet φ τ ε₂ y :=
  fun _ hx ↦ hx.trans (add_le_add_right (EReal.coe_le_coe_iff.2 hε) _)

private lemma coe_edist_sq_div_eq_norm_sq_div {τ : ℝ≥0} (hτ : 0 < τ) (y x : H) :
    ((edist y x ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) =
      ((‖x - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ y x, dist_eq_norm, norm_sub_rev]

private lemma le_add_coe_iff (a b : EReal) (ε : ℝ) :
    a ≤ b + (ε : EReal) ↔ a - (ε : EReal) ≤ b := by
  induction a <;> induction b <;> simp [← EReal.coe_add, ← EReal.coe_sub]

/-- At zero tolerance `ε = 0` with `0 < τ`, `inexactProxSet φ τ 0 y` coincides with the exact
Moreau–Yosida resolvent `TauCeti.moreauYosidaResolvent φ τ y`. -/
theorem inexactProxSet_zero {φ : H → EReal} {τ : ℝ≥0} (hτ : 0 < τ) (y : H) :
    inexactProxSet φ τ 0 y = TauCeti.moreauYosidaResolvent φ τ y := by
  ext x
  rw [mem_inexactProxSet_iff, EReal.coe_zero, add_zero,
    TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida,
    coe_edist_sq_div_eq_norm_sq_div hτ y x]
  have hle : TauCeti.moreauYosida φ τ y ≤
      φ x + ((‖x - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    simpa only [coe_edist_sq_div_eq_norm_sq_div hτ y x] using
      TauCeti.moreauYosida_le φ τ (edist_ne_top y x)
  exact ⟨fun hx ↦ ⟨edist_ne_top y x, le_antisymm hx hle⟩, fun hx ↦ hx.2.le⟩

/-- Pointwise variational characterization of `inexactProxSet φ τ ε y` for `0 < τ`. -/
theorem mem_inexactProxSet_iff_forall_le {φ : H → EReal} {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ} {y x : H} :
    x ∈ inexactProxSet φ τ ε y ↔
      ∀ z : H, φ x + ((‖x - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
        φ z + ((‖z - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) + (ε : EReal) := by
  rw [mem_inexactProxSet_iff, le_add_coe_iff, TauCeti.moreauYosida_eq_iInf, le_iInf_iff]
  refine forall_congr' fun z ↦ ?_
  rw [coe_edist_sq_div_eq_norm_sq_div hτ y z, ← le_add_coe_iff]

/-- Resolvent-anchor characterization of `inexactProxSet φ τ ε y` when `0 < τ` and
`z ∈ TauCeti.moreauYosidaResolvent φ τ y`. -/
theorem mem_inexactProxSet_iff_of_mem_moreauYosidaResolvent {φ : H → EReal} {τ : ℝ≥0}
    (hτ : 0 < τ) {ε : ℝ} {y z x : H} (hz : z ∈ TauCeti.moreauYosidaResolvent φ τ y) :
    x ∈ inexactProxSet φ τ ε y ↔
      φ x + ((‖x - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
        φ z + ((‖z - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) + (ε : EReal) := by
  have hz_eq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hz).2
  rw [coe_edist_sq_div_eq_norm_sq_div hτ y z] at hz_eq
  rw [mem_inexactProxSet_iff, hz_eq]

/-- Real-valued specialization of `mem_inexactProxSet_iff_forall_le` for `h : H → ℝ` and
`0 < τ`. -/
theorem mem_inexactProxSet_coe_iff (h : H → ℝ) {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ} {y x : H} :
    x ∈ inexactProxSet (fun z ↦ (h z : EReal)) τ ε y ↔
      ∀ z : H, h x + ‖x - y‖ ^ 2 / (2 * (τ : ℝ)) ≤
        h z + ‖z - y‖ ^ 2 / (2 * (τ : ℝ)) + ε := by
  rw [mem_inexactProxSet_iff_forall_le hτ]
  refine forall_congr' fun z ↦ ?_
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]

end InexactProxSet

/-! ### Epigraph convexity and Schmidt–Le Roux–Bach subdifferential characterization -/

/-- The real epigraph `{p : E × ℝ | (h p.1 : EReal) ≤ p.2}` of a convex real-valued function
`h : E → ℝ` on `Set.univ` is convex. -/
theorem convex_epigraph_coe_of_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} (hconv : ConvexOn ℝ Set.univ h) :
    Convex ℝ {p : E × ℝ | (h p.1 : EReal) ≤ p.2} := by
  convert hconv.convex_epigraph using 1
  ext ⟨x, r⟩
  simp [EReal.coe_le_coe_iff]

private lemma convexOn_shift_norm_sq_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) (τ : ℝ≥0) :
    ConvexOn ℝ Set.univ (fun z : H ↦ ‖x + z - y‖ ^ 2 / (2 * (τ : ℝ))) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb : x + (a • z₁ + b • z₂) - y = a • (x + z₁ - y) + b • (x + z₂ - y) := by
    calc x + (a • z₁ + b • z₂) - y
        = (a + b) • (x - y) + (a • z₁ + b • z₂) := by rw [hab, one_smul]; abel
      _ = a • (x + z₁ - y) + b • (x + z₂ - y) := by module
  have htri : ‖x + (a • z₁ + b • z₂) - y‖ ≤ a * ‖x + z₁ - y‖ + b * ‖x + z₂ - y‖ :=
    hcomb ▸ (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖x + (a • z₁ + b • z₂) - y‖ ^ 2 ≤
      a * ‖x + z₁ - y‖ ^ 2 + b * ‖x + z₂ - y‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : a * ‖x + z₁ - y‖ ^ 2 + b * ‖x + z₂ - y‖ ^ 2 -
        (a * ‖x + z₁ - y‖ + b * ‖x + z₂ - y‖) ^ 2 =
        a * b * (‖x + z₁ - y‖ - ‖x + z₂ - y‖) ^ 2 := by
      conv_lhs =>
        rw [← mul_one (a * ‖x + z₁ - y‖ ^ 2), ← mul_one (b * ‖x + z₂ - y‖ ^ 2), ← hab]
      ring
    nlinarith [sq_nonneg (‖x + z₁ - y‖ - ‖x + z₂ - y‖), mul_nonneg ha hb]
  calc ‖x + (a • z₁ + b • z₂) - y‖ ^ 2 / (2 * (τ : ℝ))
      ≤ (a * ‖x + z₁ - y‖ ^ 2 + b * ‖x + z₂ - y‖ ^ 2) / (2 * (τ : ℝ)) := by gcongr
    _ = a * (‖x + z₁ - y‖ ^ 2 / (2 * (τ : ℝ))) + b * (‖x + z₂ - y‖ ^ 2 / (2 * (τ : ℝ))) := by
        ring

private lemma eq_coe_of_ne_top_ne_bot {z : EReal} (htop : z ≠ ⊤) (hbot : z ≠ ⊥) :
    ∃ r : ℝ, z = r :=
  ⟨z.toReal, (EReal.coe_toReal htop hbot).symm⟩

/-- **Schmidt–Le Roux–Bach approximate-subdifferential characterization** of inexact proximal
steps: for proper `φ : H → EReal` with convex real epigraph on a Hilbert space `H`, if
`x ∈ inexactProxSet φ τ ε y` (`0 < τ`), then there exists `p : H` with
`‖p‖ ≤ Real.sqrt (2 * τ * ε)` and
`(τ : ℝ)⁻¹ • (y - x - p) ∈ TauCeti.epsSubdifferential (innerₗ H) φ ε x`. -/
theorem exists_norm_le_sqrt_mul_and_mem_approxSubdifferential_of_mem_inexactProxSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ} {y x : H}
    (hx : x ∈ inexactProxSet φ τ ε y) :
    ∃ p : H, ‖p‖ ≤ Real.sqrt (2 * (τ : ℝ) * ε) ∧
      (τ : ℝ)⁻¹ • (y - x - p) ∈ TauCeti.epsSubdifferential (innerₗ H) φ ε x := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hx_mem := mem_inexactProxSet_iff.1 hx
  have hmy_top : TauCeti.moreauYosida φ τ y ≠ ⊤ := TauCeti.moreauYosida_ne_top_of_isProper hφ hτ y
  have hmy_bot : TauCeti.moreauYosida φ τ y ≠ ⊥ := fun hbot ↦ by
    rw [hbot, EReal.bot_add, le_bot_iff, EReal.add_eq_bot_iff] at hx_mem
    exact hx_mem.elim (hφ.ne_bot x) (EReal.coe_ne_bot _)
  have hx_top : φ x ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_add_coe, top_le_iff] at hx_mem
    exact EReal.add_ne_top hmy_top (EReal.coe_ne_top ε) hx_mem
  set hx_real : ℝ := (φ x).toReal
  have hx_coe : (hx_real : EReal) = φ x := EReal.coe_toReal hx_top (hφ.ne_bot x)
  let f₁ : H → EReal := fun z ↦ φ (x + z)
  let f₂ : H → EReal := fun z ↦ ((‖x + z - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)
  let A : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  have hf₁_conv : Convex ℝ {q : H × ℝ | f₁ q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, f₁] at hq₁ hq₂ ⊢
    have hcomb := hconv (x := (x + q₁.1, q₁.2)) (y := (x + q₂.1, q₂.2)) hq₁ hq₂ ha hb hab
    have hfst : a • (x + q₁.1) + b • (x + q₂.1) = x + (a • q₁.1 + b • q₂.1) := by
      calc a • (x + q₁.1) + b • (x + q₂.1)
          = (a + b) • x + (a • q₁.1 + b • q₂.1) := by module
        _ = x + (a • q₁.1 + b • q₂.1) := by rw [hab, one_smul]
    simpa only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, hfst] using hcomb
  have hf₂_conv : Convex ℝ {q : H × ℝ | f₂ q.1 ≤ q.2} :=
    convex_epigraph_coe_of_convexOn (convexOn_shift_norm_sq_div x y τ)
  have hq : TauCeti.HasFenchelQualification f₁ f₂ A := by
    refine TauCeti.hasFenchelQualification_iff.2 ⟨fun z ↦ hφ.ne_bot (x + z),
      fun _ ↦ EReal.coe_ne_bot _, 0, Metric.ball (0 : H) 1,
      (‖x - y‖ + 1) ^ 2 / (2 * (τ : ℝ)), Metric.ball_mem_nhds 0 zero_lt_one, ?_, fun z hz ↦ ?_⟩
    · simpa [f₁] using hx_top
    · have hz_norm : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le
      have htri : ‖x + z - y‖ ≤ ‖x - y‖ + 1 := by
        calc ‖x + z - y‖ = ‖(x - y) + z‖ := by rw [add_sub_right_comm]
          _ ≤ ‖x - y‖ + ‖z‖ := norm_add_le _ _
          _ ≤ ‖x - y‖ + 1 := by gcongr
      refine EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right ?_ (by positivity))
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hp_eq : TauCeti.fenchelPrimalVal f₁ f₂ A = TauCeti.moreauYosida φ τ y := by
    rw [TauCeti.fenchelPrimalVal_def, TauCeti.moreauYosida_eq_iInf]
    refine (iInf_congr fun z ↦ ?_).trans ((Equiv.addLeft x).iInf_comp
      (g := fun u ↦ φ u + ((edist y u ^ 2 / (2 * τ) : ℝ≥0∞) : EReal)))
    simp only [Equiv.coe_addLeft, A, ContinuousLinearMap.id_apply, f₁, f₂]
    rw [coe_edist_sq_div_eq_norm_sq_div hτ y (x + z)]
  have hp_bot : TauCeti.fenchelPrimalVal f₁ f₂ A ≠ ⊥ := hp_eq ▸ hmy_bot
  obtain ⟨yStar, _, hdual⟩ := TauCeti.exists_fenchelDual_attainment hf₁_conv hf₂_conv hq hp_bot
  rw [hp_eq] at hdual
  set w : H := (InnerProductSpace.toDual ℝ H).symm yStar
  have hw_apply (u : H) : yStar u = ⟪w, u⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
  set p : H := (τ : ℝ) • w - (x - y)
  have hc₁_bot : TauCeti.fenchelConjugate TauCeti.strongDualPairing f₁ (-yStar.comp A) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing (x := 0)
      (by simpa [f₁] using hx_top) (-yStar.comp A)
  have hc₂_bot : TauCeti.fenchelConjugate TauCeti.strongDualPairing f₂ yStar ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing (x := p)
      (EReal.coe_ne_top (‖x + p - y‖ ^ 2 / (2 * (τ : ℝ)))) yStar
  have hsum_top : TauCeti.fenchelConjugate TauCeti.strongDualPairing f₁ (-yStar.comp A) +
      TauCeti.fenchelConjugate TauCeti.strongDualPairing f₂ yStar ≠ ⊤ := by
    intro htop
    rw [htop] at hdual
    exact hmy_bot hdual
  have hc₁_top : TauCeti.fenchelConjugate TauCeti.strongDualPairing f₁ (-yStar.comp A) ≠ ⊤ :=
    fun htop ↦ hsum_top (htop ▸ EReal.top_add_of_ne_bot hc₂_bot)
  have hc₂_top : TauCeti.fenchelConjugate TauCeti.strongDualPairing f₂ yStar ≠ ⊤ :=
    fun htop ↦ hsum_top (htop ▸ EReal.add_top_of_ne_bot hc₁_bot)
  obtain ⟨s₁, hs₁⟩ := eq_coe_of_ne_top_ne_bot hc₁_top hc₁_bot
  obtain ⟨s₂, hs₂⟩ := eq_coe_of_ne_top_ne_bot hc₂_top hc₂_bot
  have hsum_le : s₁ + s₂ ≤ -hx_real - ‖x - y‖ ^ 2 / (2 * (τ : ℝ)) + ε := by
    have hle := hx_mem
    rw [← hx_coe, hdual, hs₁, hs₂, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith
  have hfy₁_zero :=
    TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f₁ 0 (-yStar.comp A)
  rw [TauCeti.strongDualPairing_apply, map_zero, EReal.coe_zero, zero_sub, hs₁,
    show f₁ 0 = (hx_real : EReal) by simpa [f₁] using hx_coe.symm, ← EReal.coe_neg,
    EReal.coe_le_coe_iff] at hfy₁_zero
  have hfy₂_p := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f₂ p yStar
  have hxp : x + p - y = (τ : ℝ) • w := by simp only [p]; abel
  have hf₂p : f₂ p = (((τ : ℝ) * ‖w‖ ^ 2 / 2 : ℝ) : EReal) := by
    simp only [f₂, hxp, norm_smul, Real.norm_of_nonneg hτ'.le, mul_pow, EReal.coe_eq_coe_iff]
    field_simp
  have hyp : yStar p = (τ : ℝ) * ‖w‖ ^ 2 - ⟪w, x - y⟫_ℝ := by
    rw [hw_apply]
    simp only [p, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [TauCeti.strongDualPairing_apply, hf₂p, hyp, hs₂, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hfy₂_p
  have hp_sq : ‖p‖ ^ 2 / (2 * (τ : ℝ)) - ‖x - y‖ ^ 2 / (2 * (τ : ℝ)) =
      (τ : ℝ) * ‖w‖ ^ 2 - ⟪w, x - y⟫_ℝ - (τ : ℝ) * ‖w‖ ^ 2 / 2 := by
    simp only [p]
    rw [norm_sub_sq_real ((τ : ℝ) • w) (x - y), real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg hτ'.le, mul_pow]
    field_simp
    ring
  refine ⟨p, ?_, ?_⟩
  · have hp_div : ‖p‖ ^ 2 / (2 * (τ : ℝ)) ≤ ε := by linarith
    have hp_mul : ‖p‖ ^ 2 ≤ ε * (2 * (τ : ℝ)) := (div_le_iff₀ (by positivity)).1 hp_div
    exact Real.le_sqrt_of_sq_le (by linarith)
  · have hw_eq : (τ : ℝ)⁻¹ • (y - x - p) = -w := by
      have hsub : y - x - p = (τ : ℝ) • (-w) := by simp only [p]; module
      rw [hsub, smul_smul, inv_mul_cancel₀ hτ'.ne', one_smul]
    rw [hw_eq, TauCeti.mem_epsSubdifferential_iff_forall_toReal_add_sub_le
      (innerₗ H) hφ.ne_bot hx_top]
    intro u hu_top
    have hfy₂_zero := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f₂ 0 yStar
    rw [TauCeti.strongDualPairing_apply, map_zero, EReal.coe_zero, zero_sub, hs₂,
      show f₂ 0 = ((‖x - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) by simp [f₂], ← EReal.coe_neg,
      EReal.coe_le_coe_iff] at hfy₂_zero
    have hfy₁_u :=
      TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f₁ (u - x) (-yStar.comp A)
    have hf₁u : f₁ (u - x) = ((φ u).toReal : EReal) := by
      simp only [f₁, add_sub_cancel]
      exact (EReal.coe_toReal hu_top (hφ.ne_bot u)).symm
    have hpair : (-yStar.comp A) (u - x) = innerₗ H (u - x) (-w) := by
      simp only [neg_apply, ContinuousLinearMap.comp_apply, A,
        ContinuousLinearMap.id_apply, hw_apply, innerₗ_apply_apply, inner_neg_right,
        real_inner_comm w (u - x)]
    rw [TauCeti.strongDualPairing_apply, hpair, hf₁u, hs₁, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hfy₁_u
    change hx_real + innerₗ H (u - x) (-w) - ε ≤ (φ u).toReal
    linarith

/-- Real-valued specialization of
`exists_norm_le_sqrt_mul_and_mem_approxSubdifferential_of_mem_inexactProxSet` for `h : H → ℝ`
with `ConvexOn ℝ Set.univ h`. -/
theorem exists_norm_le_sqrt_mul_and_mem_approxSubdifferential_coe
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ} {y x : H}
    (hx : x ∈ inexactProxSet (fun z ↦ (h z : EReal)) τ ε y) :
    ∃ p : H, ‖p‖ ≤ Real.sqrt (2 * (τ : ℝ) * ε) ∧
      (τ : ℝ)⁻¹ • (y - x - p) ∈
        TauCeti.epsSubdifferential (innerₗ H) (fun z ↦ (h z : EReal)) ε x :=
  exists_norm_le_sqrt_mul_and_mem_approxSubdifferential_of_mem_inexactProxSet
    (TauCeti.isProper_coe h) (convex_epigraph_coe_of_convexOn hconv) hτ hx

/-! ### Multi-agent / ensemble proximal averaging error bounds -/

private lemma lowerSemicontinuous_coe {H : Type*} [TopologicalSpace H] {h : H → ℝ}
    (hlsc : LowerSemicontinuous h) : LowerSemicontinuous (fun z ↦ (h z : EReal)) := by
  intro x c hc
  induction c with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact False.elim (not_top_lt hc)
  | coe r =>
    filter_upwards [hlsc x r (EReal.coe_lt_coe_iff.1 hc)] with z hz
    exact EReal.coe_lt_coe_iff.2 hz

/-- **Ensemble proximal averaging lemma**: for a lower semicontinuous convex function `h : H → ℝ`
with subgradients bounded in norm by `G`, the average `xBar` of individual proximal steps at
`v : ι → H` belongs to `inexactProxSet (fun u ↦ (h u : EReal)) τ eps vBar` with explicit error
and dispersion estimates. -/
theorem average_proximalMap_mem_inexactProxSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h) (hlsc : LowerSemicontinuous h)
    {G : ℝ}
    (hG : ∀ u g, g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) u → ‖g‖ ≤ G)
    (hsub : ∀ u, ∃ g, g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) u)
    {τ : ℝ≥0} (hτ : 0 < τ) (v : ι → H) :
    let m : ℝ := (Fintype.card ι : ℝ)
    let vBar : H := m⁻¹ • ∑ i, v i
    let xBar : H := m⁻¹ • ∑ i, TauCeti.proximalMap (fun z ↦ (h z : EReal)) τ (v i)
    let z : H := TauCeti.proximalMap (fun z ↦ (h z : EReal)) τ vBar
    let eps : ℝ :=
      ‖xBar - z‖ * (G + (τ : ℝ)⁻¹ * ‖z - vBar‖) + ‖xBar - z‖ ^ 2 / (2 * (τ : ℝ))
    0 ≤ eps ∧
      xBar ∈ inexactProxSet (fun u ↦ (h u : EReal)) τ eps vBar ∧
      eps ≤ 2 * G * ‖xBar - z‖ + ‖xBar - z‖ ^ 2 / (2 * (τ : ℝ)) ∧
      ‖xBar - z‖ ≤ m⁻¹ * ∑ i, ‖v i - vBar‖ ∧
      eps ≤ 2 * G * (m⁻¹ * ∑ i, ‖v i - vBar‖) +
        (m⁻¹ * ∑ i, ‖v i - vBar‖) ^ 2 / (2 * (τ : ℝ)) := by
  intro m vBar xBar z eps
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hm_pos : 0 < m := Nat.cast_pos.2 Fintype.card_pos
  let φ : H → EReal := fun u ↦ (h u : EReal)
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe h
  have hconvφ : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2} := convex_epigraph_coe_of_convexOn hconv
  have hlscφ : LowerSemicontinuous φ := lowerSemicontinuous_coe hlsc
  obtain ⟨g₀, hg₀⟩ := hsub z
  have hG_nonneg : 0 ≤ G := (norm_nonneg g₀).trans (hG z g₀ hg₀)
  have heps_nonneg : 0 ≤ eps := by dsimp only [eps]; positivity
  have hz_grad_mem : (τ : ℝ)⁻¹ • (vBar - z) ∈ TauCeti.subdifferential (innerₗ H) φ z :=
    TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconvφ hlscφ hτ vBar
  have hz_grad_le : (τ : ℝ)⁻¹ * ‖z - vBar‖ ≤ G := by
    have hle := hG z ((τ : ℝ)⁻¹ • (vBar - z)) hz_grad_mem
    rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ'.le), norm_sub_rev] at hle
  have heps_le_xz : eps ≤ 2 * G * ‖xBar - z‖ + ‖xBar - z‖ ^ 2 / (2 * (τ : ℝ)) := by
    dsimp only [eps]
    have hmul : ‖xBar - z‖ * (G + (τ : ℝ)⁻¹ * ‖z - vBar‖) ≤ ‖xBar - z‖ * (2 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    linarith
  have hxz_le_disp : ‖xBar - z‖ ≤ m⁻¹ * ∑ i, ‖v i - vBar‖ := by
    have hz_avg : z = m⁻¹ • ∑ _i : ι, z := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
    have hdiff : xBar - z = m⁻¹ • ∑ i, (TauCeti.proximalMap φ τ (v i) - z) := by
      calc xBar - z
          = m⁻¹ • ∑ i, TauCeti.proximalMap φ τ (v i) - m⁻¹ • ∑ _i : ι, z := by
              rw [← hz_avg]
        _ = m⁻¹ • (∑ i, TauCeti.proximalMap φ τ (v i) - ∑ _i : ι, z) := by
              rw [smul_sub]
        _ = m⁻¹ • ∑ i, (TauCeti.proximalMap φ τ (v i) - z) := by
              rw [Finset.sum_sub_distrib]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hm_pos.le)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hlip := (TauCeti.lipschitzWith_proximalMap hφ hconvφ hlscφ hτ).dist_le_mul (v i) vBar
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hlip
  refine ⟨heps_nonneg, ?_, heps_le_xz, hxz_le_disp, ?_⟩
  · rw [mem_inexactProxSet_coe_iff h hτ]
    intro u
    obtain ⟨gx, hgx⟩ := hsub xBar
    have hgx_ineq := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) h).1 hgx z
    rw [innerₗ_apply_apply] at hgx_ineq
    have hinner_gx : h xBar - h z ≤ ‖xBar - z‖ * G := by
      have hcs : ⟪xBar - z, gx⟫_ℝ ≤ ‖xBar - z‖ * ‖gx‖ := real_inner_le_norm _ _
      have hneg : -⟪z - xBar, gx⟫_ℝ = ⟪xBar - z, gx⟫_ℝ := by
        rw [← inner_neg_left, neg_sub]
      have hmul : ‖xBar - z‖ * ‖gx‖ ≤ ‖xBar - z‖ * G :=
        mul_le_mul_of_nonneg_left (hG xBar gx hgx) (norm_nonneg _)
      linarith
    have hnorm_diff : (‖xBar - vBar‖ ^ 2 - ‖z - vBar‖ ^ 2) / (2 * (τ : ℝ)) ≤
        ‖xBar - z‖ * ((τ : ℝ)⁻¹ * ‖z - vBar‖) + ‖xBar - z‖ ^ 2 / (2 * (τ : ℝ)) := by
      have hexp : ‖xBar - vBar‖ ^ 2 =
          ‖z - vBar‖ ^ 2 + 2 * ⟪z - vBar, xBar - z⟫_ℝ + ‖xBar - z‖ ^ 2 := by
        rw [show xBar - vBar = (z - vBar) + (xBar - z) by abel,
          norm_add_sq_real (z - vBar) (xBar - z)]
      have hdiv : (‖xBar - vBar‖ ^ 2 - ‖z - vBar‖ ^ 2) / (2 * (τ : ℝ)) =
          (τ : ℝ)⁻¹ * ⟪z - vBar, xBar - z⟫_ℝ + ‖xBar - z‖ ^ 2 / (2 * (τ : ℝ)) := by
        rw [hexp]
        field_simp
        ring
      have hcs : ⟪z - vBar, xBar - z⟫_ℝ ≤ ‖z - vBar‖ * ‖xBar - z‖ := real_inner_le_norm _ _
      have hmul : (τ : ℝ)⁻¹ * ⟪z - vBar, xBar - z⟫_ℝ ≤
          ‖xBar - z‖ * ((τ : ℝ)⁻¹ * ‖z - vBar‖) := by
        have h1 := mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hτ'.le)
        linarith
      linarith
    have hz_min : h z + ‖z - vBar‖ ^ 2 / (2 * (τ : ℝ)) ≤
        h u + ‖u - vBar‖ ^ 2 / (2 * (τ : ℝ)) := by
      have hle := TauCeti.moreauEnvelope_add_div_le_toReal_add_div
        hφ hconvφ hlscφ hτ vBar (EReal.coe_ne_top (h u))
      have henv := TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconvφ hlscφ hτ vBar
      change TauCeti.moreauEnvelope φ τ vBar + ‖u - z‖ ^ 2 / (2 * (τ : ℝ)) ≤
        h u + ‖vBar - u‖ ^ 2 / (2 * (τ : ℝ)) at hle
      change TauCeti.moreauEnvelope φ τ vBar = h z + ‖vBar - z‖ ^ 2 / (2 * (τ : ℝ)) at henv
      rw [henv, norm_sub_rev vBar z] at hle
      rw [norm_sub_rev vBar u] at hle
      linarith [show (0 : ℝ) ≤ ‖u - z‖ ^ 2 / (2 * (τ : ℝ)) by positivity]
    have hsplit : h xBar + ‖xBar - vBar‖ ^ 2 / (2 * (τ : ℝ)) =
        (h z + ‖z - vBar‖ ^ 2 / (2 * (τ : ℝ))) + (h xBar - h z) +
          (‖xBar - vBar‖ ^ 2 - ‖z - vBar‖ ^ 2) / (2 * (τ : ℝ)) := by
      ring
    dsimp only [eps]
    linarith
  · set d : ℝ := m⁻¹ * ∑ i, ‖v i - vBar‖
    have hmul : 2 * G * ‖xBar - z‖ ≤ 2 * G * d :=
      mul_le_mul_of_nonneg_left hxz_le_disp (by positivity)
    have hsq : ‖xBar - z‖ ^ 2 / (2 * (τ : ℝ)) ≤ d ^ 2 / (2 * (τ : ℝ)) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxz_le_disp 2) (by positivity)
    linarith

private lemma exists_mem_subdifferential_of_continuous_convexOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h) (hcont : Continuous h) (u : H) :
    ∃ g, g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) u := by
  classical
  let g₁ : H → EReal := fun z ↦ if z = u then (0 : EReal) else ⊤
  let g₂ : H → EReal := fun z ↦ (h z : EReal)
  let A : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  have hg₁_bot : ∀ z, g₁ z ≠ ⊥ := fun z ↦ by by_cases hz : z = u <;> simp [g₁, hz]
  have hg₁_conv : Convex ℝ {q : H × ℝ | g₁ q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, g₁] at hq₁ hq₂ ⊢
    by_cases h1 : q₁.1 = u <;> by_cases h2 : q₂.1 = u
    · have hcomb : a • q₁.1 + b • q₂.1 = u := by
        rw [h1, h2, ← add_smul, hab, one_smul]
      simp only [h1, ↓reduceIte, EReal.coe_nonneg] at hq₁
      simp only [h2, ↓reduceIte, EReal.coe_nonneg] at hq₂
      simp only [hcomb, ↓reduceIte, EReal.coe_nonneg]
      positivity
    · simp [h2] at hq₂
    · simp [h1] at hq₁
    · simp [h1] at hq₁
  have hg₂_conv : Convex ℝ {q : H × ℝ | g₂ q.1 ≤ q.2} := convex_epigraph_coe_of_convexOn hconv
  have hq : TauCeti.HasFenchelQualification g₁ g₂ A := by
    refine TauCeti.hasFenchelQualification_iff.2 ⟨hg₁_bot, fun z ↦ EReal.coe_ne_bot (h z),
      u, {z : H | h z < h u + 1}, h u + 1, ?_, ?_, fun z hz ↦ ?_⟩
    · exact (hcont.continuousAt (x := u)).preimage_mem_nhds (Iio_mem_nhds (lt_add_one (h u)))
    · simp [g₁]
    · have hz' : h z < h u + 1 := by simpa only [Set.mem_ofPred_eq] using hz
      exact EReal.coe_le_coe_iff.2 hz'.le
  have hp_eq : TauCeti.fenchelPrimalVal g₁ g₂ A = (h u : EReal) := by
    refine le_antisymm ?_ (TauCeti.le_fenchelPrimalVal_iff.2 fun z ↦ ?_)
    · have hle := TauCeti.fenchelPrimalVal_le g₁ g₂ A u
      simpa [g₁, g₂, A] using hle
    · by_cases hz : z = u
      · subst hz; simp [g₁, g₂, A]
      · simp [g₁, g₂, A, hz]
  have hp_bot : TauCeti.fenchelPrimalVal g₁ g₂ A ≠ ⊥ := hp_eq ▸ EReal.coe_ne_bot (h u)
  obtain ⟨yStar, _, hdual⟩ := TauCeti.exists_fenchelDual_attainment hg₁_conv hg₂_conv hq hp_bot
  rw [hp_eq] at hdual
  have hc₁ : TauCeti.fenchelConjugate TauCeti.strongDualPairing g₁ (-yStar.comp A) =
      ((-yStar u : ℝ) : EReal) := by
    refine le_antisymm (TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun z ↦ ?_) ?_
    · by_cases hz : z = u
      · subst hz; simp [g₁, A]
      · simp [g₁, hz]
    · have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing g₁ u (-yStar.comp A)
      simpa [g₁, A] using hsub
  rw [hc₁] at hdual
  have hc₂ : TauCeti.fenchelConjugate TauCeti.strongDualPairing g₂ yStar =
      ((yStar u - h u : ℝ) : EReal) := by
    have hc₂_bot : TauCeti.fenchelConjugate TauCeti.strongDualPairing g₂ yStar ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing (x := u)
        (EReal.coe_ne_top (h u)) yStar
    have hc₂_top : TauCeti.fenchelConjugate TauCeti.strongDualPairing g₂ yStar ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_add_top, EReal.neg_top] at hdual
      exact EReal.coe_ne_bot (h u) hdual
    obtain ⟨s₂, hs₂⟩ := eq_coe_of_ne_top_ne_bot hc₂_top hc₂_bot
    rw [hs₂, ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_eq_coe_iff] at hdual
    rw [hs₂, EReal.coe_eq_coe_iff]
    linarith
  set g : H := (InnerProductSpace.toDual ℝ H).symm yStar
  refine ⟨g, (TauCeti.mem_subdifferential_coe_iff (innerₗ H) h).2 fun z ↦ ?_⟩
  have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing g₂ z yStar
  rw [TauCeti.strongDualPairing_apply, hc₂, show g₂ z = (h z : EReal) from rfl,
    ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
  have hg_apply : innerₗ H (z - u) g = yStar z - yStar u := by
    rw [innerₗ_apply_apply, real_inner_comm]
    change ⟪(InnerProductSpace.toDual ℝ H).symm yStar, z - u⟫_ℝ = yStar z - yStar u
    rw [InnerProductSpace.toDual_symm_apply, map_sub]
  linarith

/-- Finite-dimensional specialization of `average_proximalMap_mem_inexactProxSet`: in finite
dimensions, continuity and global subdifferentiability of `h : H → ℝ` follow automatically from
`ConvexOn ℝ Set.univ h`. -/
theorem average_proximalMap_mem_inexactProxSet_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    {G : ℝ}
    (hG : ∀ u g, g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) u → ‖g‖ ≤ G)
    {τ : ℝ≥0} (hτ : 0 < τ) (v : ι → H) :
    let m : ℝ := (Fintype.card ι : ℝ)
    let vBar : H := m⁻¹ • ∑ i, v i
    let xBar : H := m⁻¹ • ∑ i, TauCeti.proximalMap (fun z ↦ (h z : EReal)) τ (v i)
    let z : H := TauCeti.proximalMap (fun z ↦ (h z : EReal)) τ vBar
    let eps : ℝ :=
      ‖xBar - z‖ * (G + (τ : ℝ)⁻¹ * ‖z - vBar‖) + ‖xBar - z‖ ^ 2 / (2 * (τ : ℝ))
    0 ≤ eps ∧
      xBar ∈ inexactProxSet (fun u ↦ (h u : EReal)) τ eps vBar ∧
      eps ≤ 2 * G * ‖xBar - z‖ + ‖xBar - z‖ ^ 2 / (2 * (τ : ℝ)) ∧
      ‖xBar - z‖ ≤ m⁻¹ * ∑ i, ‖v i - vBar‖ ∧
      eps ≤ 2 * G * (m⁻¹ * ∑ i, ‖v i - vBar‖) +
        (m⁻¹ * ∑ i, ‖v i - vBar‖) ^ 2 / (2 * (τ : ℝ)) := by
  have hcont : Continuous h := hconv.locallyLipschitz.continuous
  exact average_proximalMap_mem_inexactProxSet hconv hcont.lowerSemicontinuous hG
    (exists_mem_subdifferential_of_continuous_convexOn hconv hcont) hτ v

/-! ### Minimal-norm distance on closed convex sets and translated subdifferentials -/

/-- Minimal norm `inf_{v ∈ K} ‖v‖` of a subset `K` in a seminormed additive group, defined as
`Metric.infDist 0 K`. -/
def setMinNorm {E : Type*} [SeminormedAddCommGroup E] (K : Set E) : ℝ :=
  Metric.infDist (0 : E) K

/-- Definitional unfolding of `setMinNorm`. -/
theorem setMinNorm_def {E : Type*} [SeminormedAddCommGroup E] (K : Set E) :
    setMinNorm K = Metric.infDist (0 : E) K := by
  rfl

/-- `setMinNorm K` is always nonnegative. -/
theorem setMinNorm_nonneg {E : Type*} [SeminormedAddCommGroup E] (K : Set E) :
    0 ≤ setMinNorm K :=
  Metric.infDist_nonneg

/-- Every element `v ∈ K` bounds `setMinNorm K` from above by `‖v‖`. -/
theorem setMinNorm_le_norm_of_mem {E : Type*} [SeminormedAddCommGroup E]
    {K : Set E} {v : E} (hv : v ∈ K) :
    setMinNorm K ≤ ‖v‖ := by
  rw [setMinNorm_def, ← dist_zero_left v]
  exact Metric.infDist_le_dist_of_mem hv

/-- Every nonempty closed convex subset `K` of a Hilbert space `H` contains an element `v ∈ K`
attaining `‖v‖ = setMinNorm K`. -/
theorem exists_mem_norm_eq_setMinNorm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K) :
    ∃ v ∈ K, ‖v‖ = setMinNorm K := by
  obtain ⟨v, hvK, hv_eq⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv 0
  refine ⟨v, hvK, ?_⟩
  rw [setMinNorm_def, Metric.infDist_eq_iInf]
  simpa [dist_eq_norm] using hv_eq

/-- For any `w ∈ TauCeti.epsSubdifferential (innerₗ H) φ ε x` in a Hilbert space `H`, the
translated set `g +ᵥ TauCeti.epsSubdifferential (innerₗ H) φ ε x` attains its minimal norm at
some `g + d` with `d ∈ TauCeti.epsSubdifferential (innerₗ H) φ ε x`, and its minimal norm is at
most `‖g + w‖`. -/
theorem exists_norm_add_eq_setMinNorm_vadd_approxSubdifferential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ε : ℝ} {φ : H → EReal} {x g w : H}
    (hw : w ∈ TauCeti.epsSubdifferential (innerₗ H) φ ε x) :
    (∃ d ∈ TauCeti.epsSubdifferential (innerₗ H) φ ε x,
      ‖g + d‖ = setMinNorm (g +ᵥ TauCeti.epsSubdifferential (innerₗ H) φ ε x)) ∧
      setMinNorm (g +ᵥ TauCeti.epsSubdifferential (innerₗ H) φ ε x) ≤ ‖g + w‖ := by
  set S : Set H := TauCeti.epsSubdifferential (innerₗ H) φ ε x
  have hS_closed : IsClosed S := TauCeti.isClosed_epsSubdifferential (innerₗ H)
    (fun z ↦ continuous_inner.comp (continuous_const.prodMk continuous_id)) φ ε x
  have hS_conv : Convex ℝ S := TauCeti.convex_epsSubdifferential (innerₗ H) φ ε x
  have hK_ne : (g +ᵥ S).Nonempty := ⟨g + w, Set.vadd_mem_vadd_set hw⟩
  have hK_closed : IsClosed (g +ᵥ S) := by
    have himg : Homeomorph.addLeft g '' S = g +ᵥ S := by
      ext v
      simp only [Set.mem_image, Homeomorph.coe_addLeft, Set.mem_vadd_set, vadd_eq_add]
    rw [← himg]
    exact (Homeomorph.addLeft g).isClosed_image.2 hS_closed
  have hK_conv : Convex ℝ (g +ᵥ S) := hS_conv.vadd g
  obtain ⟨v, hvK, hv_norm⟩ := exists_mem_norm_eq_setMinNorm hK_ne hK_closed hK_conv
  obtain ⟨d, hdS, rfl⟩ := Set.mem_vadd_set.1 hvK
  rw [vadd_eq_add] at hv_norm
  exact ⟨⟨d, hdS, hv_norm⟩, setMinNorm_le_norm_of_mem (Set.vadd_mem_vadd_set hw)⟩

/-! ### Nontrivial witness and sharpness -/

/-- On any nontrivial Hilbert space `H` and any `0 < τ : ℝ≥0`, there exist a proper lower
semicontinuous convex functional `φ : H → EReal`, `0 < ε`, `y : H`, and `x : H` such that
`x ∈ inexactProxSet φ τ ε y`, `x ∉ TauCeti.moreauYosidaResolvent φ τ y`,
`x ≠ TauCeti.proximalMap φ τ y`, and `x ∉ inexactProxSet φ τ ε' y` for every `ε' < ε`. -/
theorem exists_nontrivial_mem_inexactProxSet_not_resolvent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ (φ : H → EReal) (ε : ℝ) (y x : H),
      TauCeti.IsProper φ ∧ Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2} ∧ LowerSemicontinuous φ ∧
        0 < ε ∧ x ∈ inexactProxSet φ τ ε y ∧
        x ∉ TauCeti.moreauYosidaResolvent φ τ y ∧
        x ≠ TauCeti.proximalMap φ τ y ∧
        (∀ ε' : ℝ, ε' < ε → x ∉ inexactProxSet φ τ ε' y) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  let y : H := ‖u‖⁻¹ • u
  have hy_norm : ‖y‖ = 1 := by
    simp [y, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy_norm
  let φ : H → EReal := fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)
  let ε : ℝ := 1 / (2 * (τ : ℝ)) - 1 / (2 * (1 + (τ : ℝ)))
  have hε_eq : ε = 1 / (2 * (τ : ℝ) * (1 + (τ : ℝ))) := by
    dsimp only [ε]
    field_simp
    ring
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hmem : (0 : H) ∈ inexactProxSet φ τ ε y := by
    rw [mem_inexactProxSet_iff, TauCeti.moreauYosida_half_norm_sq]
    simp only [φ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      EReal.coe_zero, zero_sub, norm_neg, hy_norm, one_pow, zero_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    simp only [ε]
    linarith
  have hnot_res : (0 : H) ∉ TauCeti.moreauYosidaResolvent φ τ y := by
    rw [TauCeti.moreauYosidaResolvent_half_norm_sq, mem_singleton_iff]
    intro h0
    rcases smul_eq_zero.1 h0.symm with hinv | hy
    · have h1τ : (0 : ℝ) < 1 + (τ : ℝ) := by positivity
      exact h1τ.ne' (inv_eq_zero.1 hinv)
    · exact hy0 hy
  have hne_prox : (0 : H) ≠ TauCeti.proximalMap φ τ y := by
    rw [TauCeti.proximalMap_half_norm_sq]
    exact fun h0 ↦ hnot_res (by
      rw [TauCeti.moreauYosidaResolvent_half_norm_sq, mem_singleton_iff, h0])
  refine ⟨φ, ε, y, 0, TauCeti.isProper_half_norm_sq,
    TauCeti.convex_epigraph_half_norm_sq, TauCeti.lowerSemicontinuous_half_norm_sq,
    hε_pos, hmem, hnot_res, hne_prox, fun ε' hε' hmem' ↦ ?_⟩
  rw [mem_inexactProxSet_iff, TauCeti.moreauYosida_half_norm_sq] at hmem'
  simp only [φ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    EReal.coe_zero, zero_sub, norm_neg, hy_norm, one_pow, zero_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hmem'
  dsimp only [ε] at hε'
  linarith

end PaperLib.Optimization

end

end
