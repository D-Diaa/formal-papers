/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachUniversality.C0Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import TauCeti.Analysis.Normed.Module.Dual.Adjoint
public import TauCeti.Analysis.Normed.Module.Dual.Quotient

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Metric Quotients and Subspace Duality of $c_0$

Develops metric quotient operators between normed spaces over a scalar field $\mathbb{K}$
satisfying `RCLike 𝕜` and applies them to the canonical isometric identification of the strong
dual of an arbitrary submodule of $c_0$ with a quotient of $\ell^1$.

1. **Metric quotient operators (`ContinuousLinearMap.IsMetricQuotient`)**: contractions
   $T : E \to_{\mathrm{L}}[\mathbb{K}] F$ with $B_F(0, 1) \subseteq T(B_E(0, 1))$, their
   surjectivity, isometric precomposition $T^* : F^* \to E^*$, the Banach--Schauder
   metric-quotient criterion on a Banach domain $E$, and the induced linear isometry
   $E / \ker T \simeq_{\mathrm{li}}[\mathbb{K}] F$ together with its converse.
2. **Subspace duality of $c_0$ (`NormedSpace.JohnsonSzankowski`)**: for any family
   $(G_m)_{m \in \mathbb{N}}$ of finite-dimensional real normed spaces and any submodule
   $W \le c_0((G_m^*))$, the restriction map $\ell^1((G_m)) \to_{\mathrm{L}}[\mathbb{R}] W^*$
   is a metric quotient with kernel $W^\perp$, inducing
   $\ell^1((G_m)) / W^\perp \simeq_{\mathrm{li}}[\mathbb{R}] W^*$, and specializing to scalar
   $c_0(\mathbb{N}, \mathbb{R})$ gives
   $\ell^1(\mathbb{N}, \mathbb{R}) / W^\perp \simeq_{\mathrm{li}}[\mathbb{R}] W^*$.

## Main declarations

- `ContinuousLinearMap.IsMetricQuotient`, `ContinuousLinearMap.isMetricQuotient_def`,
  `ContinuousLinearMap.isMetricQuotient_iff`, `ContinuousLinearMap.IsMetricQuotient.surjective`,
  `ContinuousLinearMap.IsMetricQuotient.opNorm_le_one`,
  `ContinuousLinearMap.IsMetricQuotient.isometry_precomp`,
  `ContinuousLinearMap.isMetricQuotient_of_opNorm_le_one_of_norm_le_precomp`,
  `ContinuousLinearMap.IsMetricQuotient.quotientIso`,
  `ContinuousLinearMap.isMetricQuotient_of_quotientIso`.
- `NormedSpace.JohnsonSzankowski.c0SumSubmoduleDualMap`,
  `NormedSpace.JohnsonSzankowski.ker_c0SumSubmoduleDualMap`,
  `NormedSpace.JohnsonSzankowski.isMetricQuotient_c0SumSubmoduleDualMap`,
  `NormedSpace.JohnsonSzankowski.closedSubmoduleC0SumDualEquiv`.
- `NormedSpace.JohnsonSzankowski.c0RealDualEquiv`, `NormedSpace.JohnsonSzankowski.c0Annihilator`,
  `NormedSpace.JohnsonSzankowski.c0SubmoduleDualMap`,
  `NormedSpace.JohnsonSzankowski.ker_c0SubmoduleDualMap`,
  `NormedSpace.JohnsonSzankowski.isMetricQuotient_c0SubmoduleDualMap`,
  `NormedSpace.JohnsonSzankowski.closedSubmoduleC0DualEquiv`,
  `NormedSpace.JohnsonSzankowski.closedSubmoduleC0DualEquiv_apply_mk`.
-/

public section

open Filter Metric Set Topology

namespace ContinuousLinearMap

section MetricQuotient

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous linear map $T : E \to_{\mathrm{L}}[\mathbb{K}] F$ is a *metric quotient* if it
has operator norm at most $1$ and maps the open unit ball of $E$ onto the open unit ball of $F$.
-/
def IsMetricQuotient (T : E →L[𝕜] F) : Prop :=
  Metric.ball (0 : F) 1 ⊆ T '' Metric.ball (0 : E) 1 ∧ ‖T‖ ≤ 1

/-- Definitional unfolding of `ContinuousLinearMap.IsMetricQuotient`. -/
theorem isMetricQuotient_def (T : E →L[𝕜] F) :
    IsMetricQuotient T ↔ Metric.ball (0 : F) 1 ⊆ T '' Metric.ball (0 : E) 1 ∧ ‖T‖ ≤ 1 := by
  dsimp only [IsMetricQuotient]
  rfl

/-- A continuous linear map $T : E \to_{\mathrm{L}}[\mathbb{K}] F$ is a metric quotient if and
only if $\|T\| \le 1$ and every $y \in F$ has a preimage of norm strictly less than $\|y\| + r$
for every $r > 0$. -/
@[simp]
theorem isMetricQuotient_iff (T : E →L[𝕜] F) :
    IsMetricQuotient T ↔
      ‖T‖ ≤ 1 ∧ ∀ (y : F) {r : ℝ}, 0 < r → ∃ x : E, T x = y ∧ ‖x‖ < ‖y‖ + r := by
  constructor
  · rintro ⟨hball, hnorm⟩
    refine ⟨hnorm, fun y {r} hr ↦ ?_⟩
    set s : ℝ := ‖y‖ + r
    have hs : 0 < s := by positivity
    have hs_ne : (s : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hs.ne'
    have hy_ball : (s : 𝕜)⁻¹ • y ∈ Metric.ball (0 : F) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hs,
        inv_mul_lt_one₀ hs]
      dsimp only [s]
      linarith
    obtain ⟨u, hu_ball, hu_eq⟩ := hball hy_ball
    rw [mem_ball_zero_iff] at hu_ball
    refine ⟨(s : 𝕜) • u, ?_, ?_⟩
    · rw [map_smul, hu_eq, smul_inv_smul₀ hs_ne]
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hs]
      calc s * ‖u‖ < s * 1 := mul_lt_mul_of_pos_left hu_ball hs
        _ = ‖y‖ + r := mul_one s
  · rintro ⟨hnorm, hlift⟩
    refine ⟨fun y hy ↦ ?_, hnorm⟩
    rw [mem_ball_zero_iff] at hy
    obtain ⟨x, rfl, hx⟩ := hlift y (sub_pos.mpr hy)
    refine ⟨x, mem_ball_zero_iff.mpr ?_, rfl⟩
    linarith

/-- A metric quotient operator has operator norm at most $1$. -/
theorem IsMetricQuotient.opNorm_le_one {T : E →L[𝕜] F} (hT : IsMetricQuotient T) : ‖T‖ ≤ 1 :=
  hT.2

/-- A metric quotient operator maps the open unit ball of the domain onto the open unit ball of
the codomain. -/
theorem IsMetricQuotient.ball_subset {T : E →L[𝕜] F} (hT : IsMetricQuotient T) :
    Metric.ball (0 : F) 1 ⊆ T '' Metric.ball (0 : E) 1 :=
  hT.1

/-- Every point $y$ in the codomain of a metric quotient operator $T$ admits a preimage $x$ with
$\|x\| < \|y\| + r$ for any $r > 0$. -/
theorem IsMetricQuotient.exists_preimage_norm_lt {T : E →L[𝕜] F} (hT : IsMetricQuotient T)
    (y : F) {r : ℝ} (hr : 0 < r) :
    ∃ x : E, T x = y ∧ ‖x‖ < ‖y‖ + r :=
  ((isMetricQuotient_iff T).mp hT).2 y hr

/-- Every metric quotient operator is surjective. -/
theorem IsMetricQuotient.surjective {T : E →L[𝕜] F} (hT : IsMetricQuotient T) :
    Function.Surjective T := fun y ↦
  let ⟨x, hx, _⟩ := hT.exists_preimage_norm_lt y zero_lt_one
  ⟨x, hx⟩

/-- The dual (precomposition) operator $T^* : F^* \to_{\mathrm{L}}[\mathbb{K}] E^*$ of a metric
quotient $T : E \to_{\mathrm{L}}[\mathbb{K}] F$ is a linear isometry. -/
theorem IsMetricQuotient.isometry_precomp {T : E →L[𝕜] F} (hT : IsMetricQuotient T) :
    Isometry (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun g ↦ ?_
  change ‖g.comp T‖ = ‖g‖
  have hle : ‖g.comp T‖ ≤ ‖g‖ :=
    (opNorm_comp_le g T).trans (mul_le_of_le_one_right (norm_nonneg g) hT.opNorm_le_one)
  refine le_antisymm hle (opNorm_le_bound g (norm_nonneg _) fun y ↦ ?_)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hg1 : 0 < ‖g‖ + 1 := by positivity
  obtain ⟨x, rfl, hx⟩ := hT.exists_preimage_norm_lt y (div_pos hε hg1)
  calc ‖g (T x)‖ = ‖(g.comp T) x‖ := rfl
    _ ≤ ‖g.comp T‖ * ‖x‖ := (g.comp T).le_opNorm x
    _ ≤ ‖g.comp T‖ * (‖T x‖ + ε / (‖g‖ + 1)) :=
        mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)
    _ = ‖g.comp T‖ * ‖T x‖ + ‖g.comp T‖ * (ε / (‖g‖ + 1)) := mul_add _ _ _
    _ ≤ ‖g.comp T‖ * ‖T x‖ + ‖g‖ * (ε / (‖g‖ + 1)) := by gcongr
    _ ≤ ‖g.comp T‖ * ‖T x‖ + ε := by
        gcongr
        rw [mul_div_assoc', div_le_iff₀ hg1]
        nlinarith [norm_nonneg g]

/-- **Banach--Schauder metric quotient criterion.** If $E$ is a Banach space and
$T : E \to_{\mathrm{L}}[\mathbb{K}] F$ satisfies $\|T\| \le 1$ and
$\|g\| \le \|T^* g\|$ for every $g \in F^*$, then $T$ is a metric quotient. -/
theorem isMetricQuotient_of_opNorm_le_one_of_norm_le_precomp [CompleteSpace E]
    (T : E →L[𝕜] F) (hnorm : ‖T‖ ≤ 1)
    (hadj : ∀ g : StrongDual 𝕜 F, ‖g‖ ≤ ‖ContinuousLinearMap.precomp 𝕜 T g‖) :
    IsMetricQuotient T := by
  have hK : ∀ g : StrongDual 𝕜 F, ‖g‖ ≤ (1 : NNReal) * ‖g.comp T‖ := fun g ↦ by
    simpa using hadj g
  have hcl : ∀ z : F, z ∈ closure (T '' Metric.closedBall (0 : E) ‖z‖) := fun z ↦ by
    simpa using T.mem_closure_image_closedBall_of_norm_le_norm_comp hK z
  rw [isMetricQuotient_iff]
  refine ⟨hnorm, fun y {r} hr ↦ ?_⟩
  set δ : ℝ := r / 4
  have hδ : 0 < δ := by positivity
  have hstep : ∀ (n : ℕ) (z : F),
      ∃ u : E, ‖u‖ ≤ ‖z‖ ∧ ‖z - T u‖ < δ * ((1 : ℝ) / 2) ^ n := fun n z ↦ by
    obtain ⟨_, ⟨u, hu, rfl⟩, hzu⟩ :=
      Metric.mem_closure_iff.mp (hcl z) (δ * ((1 : ℝ) / 2) ^ n) (by positivity)
    rw [mem_closedBall_zero_iff] at hu
    rw [dist_eq_norm] at hzu
    exact ⟨u, hu, hzu⟩
  choose step hstep_norm hstep_err using hstep
  let rem : ℕ → F := Nat.rec y (fun n z ↦ z - T (step n z))
  let seq : ℕ → E := fun n ↦ step n (rem n)
  have hrem_bound : ∀ n : ℕ, ‖rem (n + 1)‖ ≤ δ * ((1 : ℝ) / 2) ^ n := fun n ↦
    (hstep_err n (rem n)).le
  have hseq_bound : ∀ n : ℕ, ‖seq (n + 1)‖ ≤ δ * ((1 : ℝ) / 2) ^ n := fun n ↦
    (hstep_norm (n + 1) (rem (n + 1))).trans (hrem_bound n)
  have hsum_shift : Summable (fun n ↦ ‖seq (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hseq_bound
      (summable_geometric_two.mul_left δ)
  have hsum_norm : Summable (fun n ↦ ‖seq n‖) := (summable_nat_add_iff 1).mp hsum_shift
  have hsum : Summable seq := hsum_norm.of_norm
  let x : E := ∑' n, seq n
  have htele : ∀ N : ℕ, T (∑ i ∈ Finset.range N, seq i) = y - rem N := by
    intro N
    induction N with
    | zero => simp [rem]
    | succ N ih =>
      rw [Finset.sum_range_succ, map_add, ih]
      change y - rem N + T (seq N) = y - (rem N - T (seq N))
      abel
  have hlim1 : Tendsto (fun N ↦ T (∑ i ∈ Finset.range N, seq i)) atTop (𝓝 (T x)) :=
    (T.continuous.tendsto x).comp hsum.hasSum.tendsto_sum_nat
  have hrem_tendsto : Tendsto rem atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hrem_bound ?_
    rw [← mul_zero δ]
    exact tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hlim2 : Tendsto (fun N ↦ y - rem N) atTop (𝓝 (y - 0)) :=
    tendsto_const_nhds.sub hrem_tendsto
  simp only [htele, sub_zero] at hlim1 hlim2
  refine ⟨x, tendsto_nhds_unique hlim1 hlim2, ?_⟩
  have hx_le : ‖x‖ ≤ ∑' n, ‖seq n‖ := norm_tsum_le_tsum_norm hsum_norm
  have hsplit : ∑' n, ‖seq n‖ = ‖seq 0‖ + ∑' n, ‖seq (n + 1)‖ :=
    (hsum_norm.sum_add_tsum_nat_add 1).symm.trans (by simp)
  have hseq0 : ‖seq 0‖ ≤ ‖y‖ := hstep_norm 0 y
  have htail : ∑' n, ‖seq (n + 1)‖ ≤ 2 * δ := by
    calc ∑' n, ‖seq (n + 1)‖
        ≤ ∑' n, δ * ((1 : ℝ) / 2) ^ n :=
          hsum_shift.tsum_le_tsum hseq_bound (summable_geometric_two.mul_left δ)
      _ = δ * ∑' n, ((1 : ℝ) / 2) ^ n := tsum_mul_left
      _ = 2 * δ := by rw [tsum_geometric_two, mul_comm]
  have hr_gt : ‖y‖ + 2 * δ < ‖y‖ + r := by dsimp only [δ]; linarith
  linarith

/-- A metric quotient $T : E \to_{\mathrm{L}}[\mathbb{K}] F$ descends to a canonical linear
isometry equivalence $E / \ker T \simeq_{\mathrm{li}}[\mathbb{K}] F$. -/
noncomputable def IsMetricQuotient.quotientIso {T : E →L[𝕜] F} (hT : IsMetricQuotient T) :
    (E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F)) ≃ₗᵢ[𝕜] F := by
  have : IsClosed (LinearMap.ker (T : E →ₗ[𝕜] F) : Set E) := isClosed_ker T
  let Tq : E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F) →L[𝕜] F :=
    (LinearMap.ker (T : E →ₗ[𝕜] F)).liftQL T le_rfl
  have hTq_norm : ‖Tq‖ ≤ 1 := by
    rw [(LinearMap.ker (T : E →ₗ[𝕜] F)).norm_liftQL T le_rfl]
    exact hT.opNorm_le_one
  have hnorm_eq : ∀ q : E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F), ‖Tq q‖ = ‖q‖ := by
    intro q
    refine le_antisymm ?_ ?_
    · calc ‖Tq q‖ ≤ ‖Tq‖ * ‖q‖ := Tq.le_opNorm q
        _ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right hTq_norm (norm_nonneg q)
        _ = ‖q‖ := one_mul _
    · refine le_of_forall_pos_le_add fun r hr ↦ ?_
      obtain ⟨x, hx_eq, hx_lt⟩ := hT.exists_preimage_norm_lt (Tq q) hr
      have hmk_eq : (LinearMap.ker (T : E →ₗ[𝕜] F)).mkQ x = q := by
        obtain ⟨x₀, rfl⟩ := (LinearMap.ker (T : E →ₗ[𝕜] F)).mkQ_surjective q
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        change T (x - x₀) = 0
        rw [map_sub, sub_eq_zero]
        exact hx_eq
      calc ‖q‖ = ‖(LinearMap.ker (T : E →ₗ[𝕜] F)).mkQ x‖ := by rw [hmk_eq]
        _ ≤ ‖x‖ := Submodule.Quotient.norm_mk_le (LinearMap.ker (T : E →ₗ[𝕜] F)) x
        _ ≤ ‖Tq q‖ + r := hx_lt.le
  have hsurj : Function.Surjective Tq := fun y ↦
    let ⟨x, hx⟩ := hT.surjective y
    ⟨(LinearMap.ker (T : E →ₗ[𝕜] F)).mkQ x, hx⟩
  exact LinearIsometryEquiv.ofSurjective
    ({ toLinearMap := Tq.toLinearMap
       norm_map' := hnorm_eq } : (E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F)) →ₗᵢ[𝕜] F) fun y ↦ by
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨x, hx⟩

/-- Evaluation of `IsMetricQuotient.quotientIso` on a quotient class $[x]$. -/
@[simp]
theorem IsMetricQuotient.quotientIso_apply_mk {T : E →L[𝕜] F} (hT : IsMetricQuotient T) (x : E) :
    hT.quotientIso (Submodule.Quotient.mk x) = T x := by
  dsimp only [IsMetricQuotient.quotientIso]
  rfl

/-- Converse to `IsMetricQuotient.quotientIso`: if $T : E \to_{\mathrm{L}}[\mathbb{K}] F$
induces a linear isometry equivalence $E / \ker T \simeq_{\mathrm{li}}[\mathbb{K}] F$, then $T$ is
a metric quotient. -/
theorem isMetricQuotient_of_quotientIso (T : E →L[𝕜] F)
    (e : (E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F)) ≃ₗᵢ[𝕜] F)
    (he : ∀ x : E, e (Submodule.Quotient.mk x) = T x) :
    IsMetricQuotient T := by
  rw [isMetricQuotient_iff]
  refine ⟨opNorm_le_bound T zero_le_one fun x ↦ ?_, fun y {r} hr ↦ ?_⟩
  · rw [one_mul, ← he x, LinearIsometryEquiv.norm_map]
    exact Submodule.Quotient.norm_mk_le (LinearMap.ker (T : E →ₗ[𝕜] F)) x
  · obtain ⟨x, hx_mk, hx_lt⟩ := Submodule.Quotient.norm_mk_lt (e.symm y) hr
    refine ⟨x, ?_, ?_⟩
    · rw [← he x, hx_mk, LinearIsometryEquiv.apply_symm_apply]
    · rwa [LinearIsometryEquiv.norm_map] at hx_lt

/-- A continuous linear map $T : E \to_{\mathrm{L}}[\mathbb{K}] F$ is a metric quotient if and
only if its quotient descent $E / \ker T \to F$ is a linear isometry equivalence. -/
theorem isMetricQuotient_iff_exists_quotientIso (T : E →L[𝕜] F) :
    IsMetricQuotient T ↔
      ∃ e : (E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F)) ≃ₗᵢ[𝕜] F,
        ∀ x : E, e (Submodule.Quotient.mk x) = T x :=
  ⟨fun hT ↦ ⟨hT.quotientIso, hT.quotientIso_apply_mk⟩,
    fun ⟨e, he⟩ ↦ isMetricQuotient_of_quotientIso T e he⟩

end MetricQuotient

end ContinuousLinearMap

namespace NormedSpace

namespace JohnsonSzankowski

section SubspaceDuality

/-- Transporting a quotient space along a submodule equality preserves quotient norms isometrically.
-/
private noncomputable def quotientIsoOfSubmoduleEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Submodule ℝ E} (hS : S₁ = S₂) :
    (E ⧸ S₁) ≃ₗᵢ[ℝ] (E ⧸ S₂) where
  toLinearEquiv := Submodule.quotEquivOfEq S₁ S₂ hS
  norm_map' q := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S₁ q
    change ‖S₂.mkQL x‖ = ‖S₁.mkQL x‖
    rw [Submodule.norm_mkQL_apply, Submodule.norm_mkQL_apply, hS]

/-- Restriction of a dual linear isometry equivalence `e : X ≃ₗᵢ[ℝ] StrongDual ℝ E` to a submodule
`W : Submodule ℝ E` is a metric quotient onto `StrongDual ℝ W`. -/
private theorem isMetricQuotient_precomp_subtypeL_comp
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : X ≃ₗᵢ[ℝ] StrongDual ℝ E) (W : Submodule ℝ E) :
    ContinuousLinearMap.IsMetricQuotient
      ((ContinuousLinearMap.precomp ℝ W.subtypeL).comp
        e.toContinuousLinearEquiv.toContinuousLinearMap) := by
  rw [ContinuousLinearMap.isMetricQuotient_iff]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_, fun φ {r} hr ↦ ?_⟩
  · rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun w ↦ ?_
    change ‖e z w.1‖ ≤ ‖z‖ * ‖w‖
    calc ‖e z w.1‖ ≤ ‖e z‖ * ‖w.1‖ := (e z).le_opNorm w.1
      _ = ‖z‖ * ‖w‖ := by rw [e.norm_map z]; rfl
  · obtain ⟨ψ, hψ_ext, hψ_norm⟩ := exists_extension_norm_eq W φ
    refine ⟨e.symm ψ, ?_, ?_⟩
    · ext w
      change e (e.symm ψ) w.1 = φ w
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hψ_ext w
    · rw [LinearIsometryEquiv.norm_map, hψ_norm]
      linarith

section BlockC0

variable (G : ℕ → Type) [∀ m, NormedAddCommGroup (G m)] [∀ m, NormedSpace ℝ (G m)]
  [∀ m, FiniteDimensional ℝ (G m)]

/-- Restriction operator $\ell^1((G_m)) \to_{\mathrm{L}}[\mathbb{R}] W^*$ sending
$z \in \ell^1((G_m))$ to the restriction of `c0SumDualEquiv G z` to a submodule
$W \le c_0((G_m^*))$. -/
noncomputable def c0SumSubmoduleDualMap
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))) :
    lp G 1 →L[ℝ] StrongDual ℝ W :=
  (ContinuousLinearMap.precomp ℝ W.subtypeL).comp
    (c0SumDualEquiv G).toContinuousLinearEquiv.toContinuousLinearMap

/-- Evaluation of `c0SumSubmoduleDualMap G W` on $z \in \ell^1((G_m))$ and $w \in W$. -/
@[simp]
theorem c0SumSubmoduleDualMap_apply
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    (z : lp G 1) (w : W) :
    c0SumSubmoduleDualMap G W z w = lpOnePairing G z w.1 := by
  dsimp only [c0SumSubmoduleDualMap]
  rfl

/-- The kernel of `c0SumSubmoduleDualMap G W` is `annihilatorSubmodule G W`. -/
theorem ker_c0SumSubmoduleDualMap
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))) :
    LinearMap.ker (c0SumSubmoduleDualMap G W : lp G 1 →ₗ[ℝ] StrongDual ℝ W) =
      annihilatorSubmodule G W := by
  ext z
  rw [LinearMap.mem_ker, mem_annihilatorSubmodule]
  exact ⟨fun hz x hx ↦ DFunLike.congr_fun hz ⟨x, hx⟩, fun hz ↦ by ext w; exact hz w.1 w.2⟩

/-- The restriction operator `c0SumSubmoduleDualMap G W` is a metric quotient onto $W^*$. -/
theorem isMetricQuotient_c0SumSubmoduleDualMap
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))) :
    ContinuousLinearMap.IsMetricQuotient (c0SumSubmoduleDualMap G W) :=
  isMetricQuotient_precomp_subtypeL_comp (c0SumDualEquiv G) W

/-- Canonical linear isometry equivalence
$\ell^1((G_m)) / W^\perp \simeq_{\mathrm{li}}[\mathbb{R}] W^*$ for any submodule
$W \le c_0((G_m^*))$. -/
noncomputable def closedSubmoduleC0SumDualEquiv
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))) :
    (lp G 1 ⧸ annihilatorSubmodule G W) ≃ₗᵢ[ℝ] StrongDual ℝ W :=
  (quotientIsoOfSubmoduleEq (ker_c0SumSubmoduleDualMap G W).symm).trans
    (isMetricQuotient_c0SumSubmoduleDualMap G W).quotientIso

/-- Evaluation of `closedSubmoduleC0SumDualEquiv G W` on a quotient class $[z]$. -/
@[simp]
theorem closedSubmoduleC0SumDualEquiv_apply_mk
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    (z : lp G 1) (w : W) :
    closedSubmoduleC0SumDualEquiv G W (Submodule.Quotient.mk z) w = lpOnePairing G z w.1 := by
  dsimp only [closedSubmoduleC0SumDualEquiv, quotientIsoOfSubmoduleEq,
    ContinuousLinearMap.IsMetricQuotient.quotientIso]
  rfl

end BlockC0

section ScalarC0

/-- Canonical linear isometry equivalence `StrongDual ℝ ℝ ≃ₗᵢ[ℝ] ℝ` given by evaluation at `1`.
-/
private noncomputable def strongDualRealEquiv : StrongDual ℝ ℝ ≃ₗᵢ[ℝ] ℝ where
  toFun f := f 1
  invFun r := r • ContinuousLinearMap.id ℝ ℝ
  left_inv f := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change (f 1) * x = f x
    have hx : f x = x * f 1 := by simpa [smul_eq_mul] using f.map_smul x (1 : ℝ)
    rw [hx, mul_comm]
  right_inv r := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    refine le_antisymm ?_ (ContinuousLinearMap.opNorm_le_bound f (norm_nonneg _) fun x ↦ ?_)
    · simpa using f.le_opNorm (1 : ℝ)
    · have hx : f x = x * f 1 := by simpa [smul_eq_mul] using f.map_smul x (1 : ℝ)
      rw [hx, Real.norm_eq_abs, abs_mul, mul_comm]
      rfl

/-- Coordinatewise map on `c0Sum` induced by a linear isometry equivalence. -/
private noncomputable def c0SumMapOfIsometry
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (x : c0Sum (fun _ : ℕ ↦ E₁)) : c0Sum (fun _ : ℕ ↦ E₂) :=
  ⟨⟨fun m ↦ e (x.1 m), memℓp_infty (by
    refine ⟨‖x.1‖, ?_⟩
    rintro _ ⟨m, rfl⟩
    calc ‖e (x.1 m)‖ = ‖x.1 m‖ := e.norm_map (x.1 m)
      _ ≤ ‖x.1‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 m)⟩, by
    have hx2 : Tendsto (fun m ↦ ‖x.1 m‖) atTop (𝓝 0) := x.2
    change Tendsto (fun m ↦ ‖e (x.1 m)‖) atTop (𝓝 0)
    simpa only [e.norm_map] using hx2⟩

/-- Coordinatewise linear isometry equivalence
`c0Sum (fun _ : ℕ ↦ StrongDual ℝ ℝ) ≃ₗᵢ[ℝ] c0Sum (fun _ : ℕ ↦ ℝ)`. -/
private noncomputable def c0RealSubspaceEquiv :
    c0Sum (fun _ : ℕ ↦ StrongDual ℝ ℝ) ≃ₗᵢ[ℝ] c0Sum (fun _ : ℕ ↦ ℝ) where
  toFun := c0SumMapOfIsometry strongDualRealEquiv
  invFun := c0SumMapOfIsometry strongDualRealEquiv.symm
  left_inv x := Subtype.ext (lp.ext (funext fun m ↦ by
    dsimp only [c0SumMapOfIsometry]
    exact strongDualRealEquiv.symm_apply_apply (x.1 m)))
  right_inv y := Subtype.ext (lp.ext (funext fun m ↦ by
    dsimp only [c0SumMapOfIsometry]
    exact strongDualRealEquiv.apply_symm_apply (y.1 m)))
  map_add' x y := Subtype.ext (lp.ext (funext fun m ↦ by
    dsimp only [c0SumMapOfIsometry]
    exact strongDualRealEquiv.map_add (x.1 m) (y.1 m)))
  map_smul' c x := Subtype.ext (lp.ext (funext fun m ↦ by
    dsimp only [c0SumMapOfIsometry]
    exact strongDualRealEquiv.map_smul c (x.1 m)))
  norm_map' x := by
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le (norm_nonneg x.1) fun m ↦ ?_
      change ‖strongDualRealEquiv (x.1 m)‖ ≤ ‖x.1‖
      calc ‖strongDualRealEquiv (x.1 m)‖ = ‖x.1 m‖ := strongDualRealEquiv.norm_map (x.1 m)
        _ ≤ ‖x.1‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 m
    · refine lp.norm_le_of_forall_le (norm_nonneg _) fun m ↦ ?_
      change ‖x.1 m‖ ≤ ‖(c0SumMapOfIsometry strongDualRealEquiv x).1‖
      rw [← strongDualRealEquiv.norm_map (x.1 m)]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero
        (c0SumMapOfIsometry strongDualRealEquiv x).1 m

/-- Precomposing a functional with a linear isometry equivalence preserves its operator norm. -/
private theorem opNorm_comp_linearIsometryEquiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (φ : StrongDual ℝ E₂) (e : E₁ ≃ₗᵢ[ℝ] E₂) :
    ‖φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖φ‖ := by
  let f := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hf : ‖f‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound f zero_le_one fun x ↦ by
    rw [one_mul]; exact (e.norm_map x).le
  refine le_antisymm ?_ (ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg _) fun y ↦ ?_)
  · exact (φ.opNorm_comp_le f).trans
      (by simpa using mul_le_of_le_one_right (norm_nonneg φ) hf)
  · have hy : φ y = (φ.comp f) (e.symm y) := by simp [f]
    rw [hy]
    calc ‖(φ.comp f) (e.symm y)‖ ≤ ‖φ.comp f‖ * ‖e.symm y‖ := (φ.comp f).le_opNorm _
      _ = ‖φ.comp f‖ * ‖y‖ := by rw [e.symm.norm_map]

/-- Canonical linear isometry equivalence
$\ell^1(\mathbb{N}, \mathbb{R}) \simeq_{\mathrm{li}}[\mathbb{R}] c_0(\mathbb{N}, \mathbb{R})^*$.
-/
noncomputable def c0RealDualEquiv :
    lp (fun _ : ℕ ↦ ℝ) 1 ≃ₗᵢ[ℝ] StrongDual ℝ (c0Sum (fun _ : ℕ ↦ ℝ)) where
  toLinearEquiv :=
    (c0SumDualEquiv (fun _ : ℕ ↦ ℝ)).toLinearEquiv.trans
      { toFun := fun φ ↦
          φ.comp c0RealSubspaceEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
        invFun := fun ψ ↦
          ψ.comp c0RealSubspaceEquiv.toContinuousLinearEquiv.toContinuousLinearMap
        left_inv := fun φ ↦ by ext x; simp
        right_inv := fun ψ ↦ by ext y; simp
        map_add' := fun _ _ ↦ by ext y; rfl
        map_smul' := fun _ _ ↦ by ext y; rfl }
  norm_map' z :=
    (opNorm_comp_linearIsometryEquiv _ c0RealSubspaceEquiv.symm).trans
      ((c0SumDualEquiv (fun _ : ℕ ↦ ℝ)).norm_map z)

/-- Evaluation of `c0RealDualEquiv z` on $x \in c_0(\mathbb{N}, \mathbb{R})$. -/
@[simp]
theorem c0RealDualEquiv_apply (z : lp (fun _ : ℕ ↦ ℝ) 1) (x : c0Sum (fun _ : ℕ ↦ ℝ)) :
    c0RealDualEquiv z x = ∑' m, x.1 m * z m := by
  change (lpOnePairing (fun _ : ℕ ↦ ℝ) z (c0RealSubspaceEquiv.symm x)) = ∑' m, x.1 m * z m
  rw [lpOnePairing_apply]
  refine tsum_congr fun m ↦ ?_
  dsimp only [c0RealSubspaceEquiv, c0SumMapOfIsometry, strongDualRealEquiv]
  rfl

/-- The annihilator submodule in $\ell^1(\mathbb{N}, \mathbb{R})$ of a submodule
$W \le c_0(\mathbb{N}, \mathbb{R})$. -/
def c0Annihilator (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ))) :
    Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1) where
  carrier := {z : lp (fun _ : ℕ ↦ ℝ) 1 | ∀ x ∈ W, c0RealDualEquiv z x = 0}
  zero_mem' x _ := by simp
  add_mem' {z w} hz hw x hx := by simp [map_add, hz x hx, hw x hx]
  smul_mem' c {z} hz x hx := by simp [map_smul, hz x hx]

/-- Membership characterization for `c0Annihilator`. -/
@[simp]
theorem mem_c0Annihilator {W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ))}
    {z : lp (fun _ : ℕ ↦ ℝ) 1} :
    z ∈ c0Annihilator W ↔ ∀ x ∈ W, c0RealDualEquiv z x = 0 := by
  dsimp only [c0Annihilator]
  rfl

/-- Restriction operator $\ell^1(\mathbb{N}, \mathbb{R}) \to_{\mathrm{L}}[\mathbb{R}] W^*$ sending
$z \in \ell^1(\mathbb{N}, \mathbb{R})$ to the restriction of `c0RealDualEquiv z` to
$W \le c_0(\mathbb{N}, \mathbb{R})$. -/
noncomputable def c0SubmoduleDualMap (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ))) :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] StrongDual ℝ W :=
  (ContinuousLinearMap.precomp ℝ W.subtypeL).comp
    c0RealDualEquiv.toContinuousLinearEquiv.toContinuousLinearMap

/-- Evaluation of `c0SubmoduleDualMap W` on $z \in \ell^1(\mathbb{N}, \mathbb{R})$ and $w \in W$.
-/
@[simp]
theorem c0SubmoduleDualMap_apply (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ)))
    (z : lp (fun _ : ℕ ↦ ℝ) 1) (w : W) :
    c0SubmoduleDualMap W z w = c0RealDualEquiv z w.1 := by
  dsimp only [c0SubmoduleDualMap]
  rfl

/-- The kernel of `c0SubmoduleDualMap W` is `c0Annihilator W`. -/
theorem ker_c0SubmoduleDualMap (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ))) :
    LinearMap.ker (c0SubmoduleDualMap W : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] StrongDual ℝ W) =
      c0Annihilator W := by
  ext z
  rw [LinearMap.mem_ker, mem_c0Annihilator]
  exact ⟨fun hz x hx ↦ DFunLike.congr_fun hz ⟨x, hx⟩, fun hz ↦ by ext w; exact hz w.1 w.2⟩

/-- The restriction operator `c0SubmoduleDualMap W` is a metric quotient onto $W^*$. -/
theorem isMetricQuotient_c0SubmoduleDualMap (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ))) :
    ContinuousLinearMap.IsMetricQuotient (c0SubmoduleDualMap W) :=
  isMetricQuotient_precomp_subtypeL_comp c0RealDualEquiv W

/-- Canonical linear isometry equivalence
$\ell^1(\mathbb{N}, \mathbb{R}) / W^\perp \simeq_{\mathrm{li}}[\mathbb{R}] W^*$ for any
submodule $W \le c_0(\mathbb{N}, \mathbb{R})$. -/
noncomputable def closedSubmoduleC0DualEquiv (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ))) :
    (lp (fun _ : ℕ ↦ ℝ) 1 ⧸ c0Annihilator W) ≃ₗᵢ[ℝ] StrongDual ℝ W :=
  (quotientIsoOfSubmoduleEq (ker_c0SubmoduleDualMap W).symm).trans
    (isMetricQuotient_c0SubmoduleDualMap W).quotientIso

/-- Evaluation of `closedSubmoduleC0DualEquiv W` on a quotient class $[z]$. -/
@[simp]
theorem closedSubmoduleC0DualEquiv_apply_mk (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ)))
    (z : lp (fun _ : ℕ ↦ ℝ) 1) (w : W) :
    closedSubmoduleC0DualEquiv W (Submodule.Quotient.mk z) w = c0RealDualEquiv z w.1 := by
  dsimp only [closedSubmoduleC0DualEquiv, quotientIsoOfSubmoduleEq,
    ContinuousLinearMap.IsMetricQuotient.quotientIso]
  rfl

end ScalarC0

end SubspaceDuality

end JohnsonSzankowski

end NormedSpace
