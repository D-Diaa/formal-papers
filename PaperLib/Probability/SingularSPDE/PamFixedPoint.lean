module

public import PaperLib.Probability.SingularSPDE.PamParacontrol

/-!
# Paracontrolled Picard Operators and Contraction Estimate for 2D PAM

Solution-pair regularity and boundedness predicates, Duhamel-integral continuity helpers,
paracontrolled Picard operators, free heat-semigroup bounds, and the universal contraction
estimate for the linear Picard operator of the 2D Parabolic Anderson Model on $\mathbb{T}^2$.

## Main definitions

- `ProbabilityTheory.IsPamBoundedPair`: quantitative $\mathcal{C}^\alpha$, time-Hölder, and
  weighted $\mathcal{C}^{2\alpha}$ remainder bounds for a paracontrolled pair $(u, u^\sharp)$.
- `ProbabilityTheory.IsPamRegPair`: continuity regularity predicate on $(0, T_0]$ for
  paracontrolled pairs.
- `ProbabilityTheory.pamPicardLin`, `ProbabilityTheory.pamPicardLinSharp`: linear Duhamel and
  remainder parts of the PAM Picard map.
- `ProbabilityTheory.pamPicardMap`, `ProbabilityTheory.pamPicardSharp`: full paracontrolled
  PAM Picard map on the solution and remainder components.

## Main results

- `ProbabilityTheory.pamPieces_cont_and_hasDuhamel`: continuity, Duhamel integrability, and
  splitting for the components of the renormalized product.
- `ProbabilityTheory.exists_heat_boundedPair_const`: quantitative `IsPamBoundedPair` and
  `IsPamRegPair` bounds for the free heat evolution $(e^{t\Delta} u_0, e^{t\Delta} u_0)$.
- `ProbabilityTheory.exists_pamPicardLin_contraction_const`: universal contraction bound for
  the linear Picard operator $(\mathcal{L}, \mathcal{L}^\sharp)$ on short time intervals.
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ContDiff

namespace ProbabilityTheory

/-! ### Section 1: Continuity Helpers, Solution Pair Predicates, and Picard Operators -/

section FixedPointBasics

/-- A Besov distribution with zero Besov norm vanishes identically. -/
theorem eq_zero_of_torusBesovNorm_eq_zero {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β : ℝ} {u : TorusDistribution 2}
    (hu : MemTorusBesovHolder χ ϱ β u) (h0 : torusBesovNorm χ ϱ β u = 0) : u = 0 := by
  ext k
  obtain ⟨Ck, _, hval⟩ := norm_val_le_of_memTorusBesovHolder hLP β k
  have h := hval u hu
  rw [h0, mul_zero] at h
  exact norm_le_zero_iff.mp h

/-- Sum of two Besov-continuous trajectories is Besov-continuous. -/
theorem IsContOnTorusBesov.add {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {β : ℝ} {s : Set ℝ}
    {u v : ℝ → TorusDistribution 2}
    (hu : IsContOnTorusBesov χ ϱ β s u) (hv : IsContOnTorusBesov χ ϱ β s v) :
    IsContOnTorusBesov χ ϱ β s (fun t ↦ u t + v t) := by
  refine ⟨fun t ht ↦ (hu.1 t ht).add (hv.1 t ht), fun t₀ ht₀ ↦ ?_⟩
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    (by simpa only [add_zero] using (hu.2 t₀ ht₀).add (hv.2 t₀ ht₀))
  have heq : (u t + v t) - (u t₀ + v t₀) = (u t - u t₀) + (v t - v t₀) := by abel
  rw [heq]
  exact torusBesovNorm_add_le β ((hu.1 t ht).sub (hu.1 t₀ ht₀)) ((hv.1 t ht).sub (hv.1 t₀ ht₀))

/-- Difference of two Besov-continuous trajectories is Besov-continuous. -/
theorem IsContOnTorusBesov.sub {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {β : ℝ} {s : Set ℝ}
    {u v : ℝ → TorusDistribution 2}
    (hu : IsContOnTorusBesov χ ϱ β s u) (hv : IsContOnTorusBesov χ ϱ β s v) :
    IsContOnTorusBesov χ ϱ β s (fun t ↦ u t - v t) := by
  refine ⟨fun t ht ↦ (hu.1 t ht).sub (hv.1 t ht), fun t₀ ht₀ ↦ ?_⟩
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    (by simpa only [add_zero] using (hu.2 t₀ ht₀).add (hv.2 t₀ ht₀))
  have heq : (u t - v t) - (u t₀ - v t₀) = (u t - u t₀) - (v t - v t₀) := by abel
  rw [heq]
  exact torusBesovNorm_sub_le β ((hu.1 t ht).sub (hu.1 t₀ ht₀)) ((hv.1 t ht).sub (hv.1 t₀ ht₀))

/-- Congruence of `IsContOnTorusBesov` under equality on the time set. -/
theorem IsContOnTorusBesov.congr {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {β : ℝ} {s : Set ℝ}
    {u v : ℝ → TorusDistribution 2}
    (hu : IsContOnTorusBesov χ ϱ β s u) (heq : Set.EqOn u v s) :
    IsContOnTorusBesov χ ϱ β s v := by
  refine ⟨fun t ht ↦ heq ht ▸ hu.1 t ht, fun t₀ ht₀ ↦ ?_⟩
  refine (hu.2 t₀ ht₀).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
  rw [heq ht, heq ht₀]

/-- Zero-`sSup` quantitative bound predicate for paracontrolled PAM solution pairs $(u, u^\sharp)$
on $[0, T_0]$: $\mathcal{C}^\alpha$ boundedness, $\mathcal{C}^{\alpha/2}_t L^\infty$ regularity, and
weighted $t^{\alpha/2} \mathcal{C}^{2\alpha}$ remainder boundedness. -/
def IsPamBoundedPair (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (α T₀ B : ℝ)
    (u uSharp : ℝ → TorusDistribution 2) : Prop :=
  (∀ t ∈ Set.Icc 0 T₀, MemTorusBesovHolder χ ϱ α (u t) ∧ torusBesovNorm χ ϱ α (u t) ≤ B) ∧
  (∀ s ∈ Set.Icc 0 T₀, ∀ t ∈ Set.Icc 0 T₀, ∀ y : UnitAddTorus (Fin 2),
    ‖torusContinuousRep χ ϱ (u t - u s) y‖ ≤ B * |t - s| ^ (α / 2)) ∧
  (∀ t ∈ Set.Ioc 0 T₀, MemTorusBesovHolder χ ϱ (2 * α) (uSharp t) ∧
    t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (uSharp t) ≤ B)

theorem IsPamBoundedPair.mono_B {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {α T₀ B₁ B₂ : ℝ}
    (hB : B₁ ≤ B₂) {u uSharp : ℝ → TorusDistribution 2}
    (h : IsPamBoundedPair χ ϱ α T₀ B₁ u uSharp) :
    IsPamBoundedPair χ ϱ α T₀ B₂ u uSharp :=
  ⟨fun t ht ↦ ⟨(h.1 t ht).1, (h.1 t ht).2.trans hB⟩,
   fun s hs t ht y ↦ (h.2.1 s hs t ht y).trans
     (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (abs_nonneg _) _)),
   fun t ht ↦ ⟨(h.2.2 t ht).1, (h.2.2 t ht).2.trans hB⟩⟩

theorem IsPamBoundedPair.add {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {α T₀ B₁ B₂ : ℝ}
    (hα0 : 0 < α) {u₁ u₁S u₂ u₂S : ℝ → TorusDistribution 2}
    (h₁ : IsPamBoundedPair χ ϱ α T₀ B₁ u₁ u₁S) (h₂ : IsPamBoundedPair χ ϱ α T₀ B₂ u₂ u₂S) :
    IsPamBoundedPair χ ϱ α T₀ (B₁ + B₂) (fun t ↦ u₁ t + u₂ t) (fun t ↦ u₁S t + u₂S t) := by
  refine ⟨fun t ht ↦ ⟨(h₁.1 t ht).1.add (h₂.1 t ht).1, ?_⟩,
    fun s hs t ht y ↦ ?_, fun t ht ↦ ⟨(h₁.2.2 t ht).1.add (h₂.2.2 t ht).1, ?_⟩⟩
  · exact (torusBesovNorm_add_le α (h₁.1 t ht).1 (h₂.1 t ht).1).trans
      (add_le_add (h₁.1 t ht).2 (h₂.1 t ht).2)
  · have heq : (u₁ t + u₂ t) - (u₁ s + u₂ s) = (u₁ t - u₁ s) + (u₂ t - u₂ s) := by abel
    rw [heq, torusContinuousRep_add hα0 ((h₁.1 t ht).1.sub (h₁.1 s hs).1)
      ((h₂.1 t ht).1.sub (h₂.1 s hs).1)]
    exact (norm_add_le _ _).trans
      ((add_le_add (h₁.2.1 s hs t ht y) (h₂.2.1 s hs t ht y)).trans_eq (by ring))
  · have ht0 : 0 ≤ t ^ (α / 2) := Real.rpow_nonneg ht.1.le _
    have htri := mul_le_mul_of_nonneg_left
      (torusBesovNorm_add_le (2 * α) (h₁.2.2 t ht).1 (h₂.2.2 t ht).1) ht0
    linarith [(h₁.2.2 t ht).2, (h₂.2.2 t ht).2]

theorem IsPamBoundedPair.sub {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {α T₀ B₁ B₂ : ℝ}
    (hα0 : 0 < α) {u₁ u₁S u₂ u₂S : ℝ → TorusDistribution 2}
    (h₁ : IsPamBoundedPair χ ϱ α T₀ B₁ u₁ u₁S) (h₂ : IsPamBoundedPair χ ϱ α T₀ B₂ u₂ u₂S) :
    IsPamBoundedPair χ ϱ α T₀ (B₁ + B₂) (fun t ↦ u₁ t - u₂ t) (fun t ↦ u₁S t - u₂S t) := by
  refine ⟨fun t ht ↦ ⟨(h₁.1 t ht).1.sub (h₂.1 t ht).1, ?_⟩,
    fun s hs t ht y ↦ ?_, fun t ht ↦ ⟨(h₁.2.2 t ht).1.sub (h₂.2.2 t ht).1, ?_⟩⟩
  · exact (torusBesovNorm_sub_le α (h₁.1 t ht).1 (h₂.1 t ht).1).trans
      (add_le_add (h₁.1 t ht).2 (h₂.1 t ht).2)
  · have heq : (u₁ t - u₂ t) - (u₁ s - u₂ s) = (u₁ t - u₁ s) - (u₂ t - u₂ s) := by abel
    rw [heq, torusContinuousRep_sub hα0 ((h₁.1 t ht).1.sub (h₁.1 s hs).1)
      ((h₂.1 t ht).1.sub (h₂.1 s hs).1)]
    exact (norm_sub_le _ _).trans
      ((add_le_add (h₁.2.1 s hs t ht y) (h₂.2.1 s hs t ht y)).trans_eq (by ring))
  · have ht0 : 0 ≤ t ^ (α / 2) := Real.rpow_nonneg ht.1.le _
    have htri := mul_le_mul_of_nonneg_left
      (torusBesovNorm_sub_le (2 * α) (h₁.2.2 t ht).1 (h₂.2.2 t ht).1) ht0
    linarith [(h₁.2.2 t ht).2, (h₂.2.2 t ht).2]

/-- Minimal continuity regularity on $(0, T_0]$ required for the PAM Duhamel integrals and
Picard iteration: $u \in C((0, T_0]; \mathcal{C}^\alpha)$ and
$u^\sharp \in C((0, T_0]; \mathcal{C}^{(\alpha + 2)/2})$. -/
def IsPamRegPair (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (α T₀ : ℝ)
    (u uSharp : ℝ → TorusDistribution 2) : Prop :=
  IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T₀) u ∧
  IsContOnTorusBesov χ ϱ ((α + 2) / 2) (Set.Ioc 0 T₀) uSharp

theorem IsPamRegPair.add {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {α T₀ : ℝ}
    {u₁ u₁S u₂ u₂S : ℝ → TorusDistribution 2}
    (h₁ : IsPamRegPair χ ϱ α T₀ u₁ u₁S) (h₂ : IsPamRegPair χ ϱ α T₀ u₂ u₂S) :
    IsPamRegPair χ ϱ α T₀ (fun t ↦ u₁ t + u₂ t) (fun t ↦ u₁S t + u₂S t) :=
  ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

theorem IsPamRegPair.sub {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ} {α T₀ : ℝ}
    {u₁ u₁S u₂ u₂S : ℝ → TorusDistribution 2}
    (h₁ : IsPamRegPair χ ϱ α T₀ u₁ u₁S) (h₂ : IsPamRegPair χ ϱ α T₀ u₂ u₂S) :
    IsPamRegPair χ ϱ α T₀ (fun t ↦ u₁ t - u₂ t) (fun t ↦ u₁S t - u₂S t) :=
  ⟨h₁.1.sub h₂.1, h₁.2.sub h₂.2⟩

/-- **Interpolation continuity**: any trajectory continuous in $\mathcal{C}^\alpha$ on $(0, T_0]$
with weighted $t^{\alpha/2} \mathcal{C}^{2\alpha}$ bound is automatically continuous in
$\mathcal{C}^{(\alpha + 2)/2}$ on $(0, T_0]$. -/
theorem isContOnTorusBesov_mid_of_alpha_and_weighted {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α T₀ B : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hB : 0 ≤ B)
    {v : ℝ → TorusDistribution 2}
    (hcont : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T₀) v)
    (hbd : ∀ t ∈ Set.Ioc 0 T₀, MemTorusBesovHolder χ ϱ (2 * α) (v t) ∧
      t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (v t) ≤ B) :
    IsContOnTorusBesov χ ϱ ((α + 2) / 2) (Set.Ioc 0 T₀) v := by
  have hα0 : 0 < α := by linarith
  let θ : ℝ := (2 - α) / (2 * α)
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hβ_eq : (α + 2) / 2 = (1 - θ) * α + θ * (2 * α) := by
    dsimp only [θ]; field_simp [hα0.ne']; ring
  refine ⟨fun t ht ↦ (hbd t ht).1.mono (by linarith), fun t₀ ht₀ ↦ ?_⟩
  let K : ℝ := (2 * B * (t₀ / 2) ^ (-(α / 2))) ^ θ
  have hU : Set.Ioi (t₀ / 2) ∈ 𝓝[Set.Ioc 0 T₀] t₀ :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith [ht₀.1])))
  have htend : Tendsto (fun t : ℝ ↦ (torusBesovNorm χ ϱ α (v t - v t₀)) ^ (1 - θ) * K)
      (𝓝[Set.Ioc 0 T₀] t₀) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (torusBesovNorm χ ϱ α (v t - v t₀)) ^ (1 - θ))
        (𝓝[Set.Ioc 0 T₀] t₀) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const h1θ.le).continuousAt (x := (0 : ℝ))
      simpa only [Function.comp_def, Real.zero_rpow h1θ.ne'] using hc.tendsto.comp (hcont.2 t₀ ht₀)
    simpa only [zero_mul] using h1.mul_const K
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _) ?_ htend
  filter_upwards [self_mem_nhdsWithin, hU] with t ht ht_gt
  have hgt : t₀ / 2 < t := ht_gt
  have hint := torusBesovNorm_interp hθ0.le hθ1.le hβ_eq
    ((hcont.1 t ht).sub (hcont.1 t₀ ht₀)) ((hbd t ht).1.sub (hbd t₀ ht₀).1)
  have hnorm_le : ∀ s ∈ Set.Ioc 0 T₀, t₀ / 2 ≤ s →
      torusBesovNorm χ ϱ (2 * α) (v s) ≤ B * (t₀ / 2) ^ (-(α / 2)) := fun s hs hslo ↦ by
    have h1 : torusBesovNorm χ ϱ (2 * α) (v s) ≤ B * s ^ (-(α / 2)) := by
      have hmul := mul_le_mul_of_nonneg_right (hbd s hs).2 (Real.rpow_nonneg hs.1.le (-(α / 2)))
      rw [mul_assoc, mul_comm (torusBesovNorm _ _ _ _), ← mul_assoc, ← Real.rpow_add hs.1,
        add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      exact hmul
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos ht₀.1) hslo (by linarith)) hB)
  have h2α_bd : torusBesovNorm χ ϱ (2 * α) (v t - v t₀) ≤ 2 * B * (t₀ / 2) ^ (-(α / 2)) := by
    have htri := torusBesovNorm_sub_le (2 * α) (hbd t ht).1 (hbd t₀ ht₀).1
    have ht1 := hnorm_le t ht hgt.le
    have ht2 := hnorm_le t₀ ht₀ (by linarith [ht₀.1])
    linarith
  exact hint.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (torusBesovNorm_nonneg _ _ _ _) h2α_bd hθ0.le)
    (Real.rpow_nonneg (torusBesovNorm_nonneg _ _ _ _) _))

/-- Linear Duhamel part of the PAM Picard map:
$L_{\xi, \Xi}(u, u^\sharp)(t) := I(u \diamond \widehat{\xi})(t)$. -/
noncomputable def pamPicardLin (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ Ξ : TorusDistribution 2) (u uSharp : ℝ → TorusDistribution 2) (t : ℝ) :
    TorusDistribution 2 :=
  torusDuhamelIntegral
    (fun s ↦ pamRenormalizedProduct χ ϱ (torusBesselInv ξ) ξ Ξ (u s) (u s) (uSharp s)) t

/-- Full PAM Picard map on the solution component:
$\Phi_1(u, u^\sharp)(t) := e^{t\Delta} u_0 + I(u \diamond \widehat{\xi})(t)$. -/
noncomputable def pamPicardMap (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u₀ ξ Ξ : TorusDistribution 2) (u uSharp : ℝ → TorusDistribution 2) (t : ℝ) :
    TorusDistribution 2 :=
  torusHeatSemigroup t u₀ + pamPicardLin χ ϱ ξ Ξ u uSharp t

/-- Linear remainder part of the PAM Picard map:
$L^\sharp_{\xi, \Xi}(u, u^\sharp)(t) := I(u \diamond \widehat{\xi})(t) - u(t) \prec X$. -/
noncomputable def pamPicardLinSharp (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ Ξ : TorusDistribution 2) (u uSharp : ℝ → TorusDistribution 2) (t : ℝ) :
    TorusDistribution 2 :=
  pamPicardLin χ ϱ ξ Ξ u uSharp t - torusParaproduct χ ϱ (u t) (torusBesselInv ξ)

/-- Full PAM Picard map on the paracontrolled remainder component:
$\Phi_2(u, u^\sharp)(t) := e^{t\Delta} u_0 + I(u \diamond \widehat{\xi})(t) - u(t) \prec X$. -/
noncomputable def pamPicardSharp (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u₀ ξ Ξ : TorusDistribution 2) (u uSharp : ℝ → TorusDistribution 2) (t : ℝ) :
    TorusDistribution 2 :=
  torusHeatSemigroup t u₀ + pamPicardLinSharp χ ϱ ξ Ξ u uSharp t

@[simp] theorem pamPicardLin_zero_time (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ Ξ : TorusDistribution 2) (u uSharp : ℝ → TorusDistribution 2) :
    pamPicardLin χ ϱ ξ Ξ u uSharp 0 = 0 := torusDuhamelIntegral_zero_time _

@[simp] theorem pamPicardMap_zero_time (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u₀ ξ Ξ : TorusDistribution 2) (u uSharp : ℝ → TorusDistribution 2) :
    pamPicardMap χ ϱ u₀ ξ Ξ u uSharp 0 = u₀ := by
  simp [pamPicardMap]

theorem pamPicardLin_apply (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ Ξ : TorusDistribution 2) (u uSharp : ℝ → TorusDistribution 2) (t : ℝ) :
    pamPicardLin χ ϱ ξ Ξ u uSharp t =
      torusDuhamelIntegral
        (fun s ↦ pamRenormalizedProduct χ ϱ (torusBesselInv ξ) ξ Ξ (u s) (u s) (uSharp s)) t :=
  rfl

theorem pamPicardMap_apply (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u₀ ξ Ξ : TorusDistribution 2) (u uSharp : ℝ → TorusDistribution 2) (t : ℝ) :
    pamPicardMap χ ϱ u₀ ξ Ξ u uSharp t =
      torusHeatSemigroup t u₀ + pamPicardLin χ ϱ ξ Ξ u uSharp t := rfl

theorem pamPicardLinSharp_apply (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ Ξ : TorusDistribution 2) (u uSharp : ℝ → TorusDistribution 2) (t : ℝ) :
    pamPicardLinSharp χ ϱ ξ Ξ u uSharp t =
      pamPicardLin χ ϱ ξ Ξ u uSharp t - torusParaproduct χ ϱ (u t) (torusBesselInv ξ) := rfl

theorem pamPicardSharp_apply (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u₀ ξ Ξ : TorusDistribution 2) (u uSharp : ℝ → TorusDistribution 2) (t : ℝ) :
    pamPicardSharp χ ϱ u₀ ξ Ξ u uSharp t =
      torusHeatSemigroup t u₀ + pamPicardLinSharp χ ϱ ξ Ξ u uSharp t := rfl

/-- **Continuity, existence (`HasTorusDuhamelIntegral`), and splitting** for the three pieces
$u \prec \xi$, $\mathrm{Rem}_1(u)$, and $u^\sharp \circ \xi$ of `pamRenormalizedProduct` on
$[0, T_0]$ and on every shifted interval $[s, s + \tau] \subseteq [0, T_0]$. -/
theorem pamPieces_cont_and_hasDuhamel {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T₀ M M_s : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT₀ : 0 < T₀) (hM : 0 ≤ M) (hMs : 0 ≤ M_s)
    {ξ Ξ : TorusDistribution 2} (hE : IsPamEnhancedNoise χ ϱ α ξ Ξ)
    {u uSharp : ℝ → TorusDistribution 2}
    (hreg : IsPamRegPair χ ϱ α T₀ u uSharp)
    (hu_bd : ∀ t ∈ Set.Icc 0 T₀, MemTorusBesovHolder χ ϱ α (u t) ∧ torusBesovNorm χ ϱ α (u t) ≤ M)
    (huS_bd : ∀ t ∈ Set.Ioc 0 T₀, MemTorusBesovHolder χ ϱ (2 * α) (uSharp t) ∧
      t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (uSharp t) ≤ M_s) :
    let X := torusBesselInv ξ
    IsContOnTorusBesov χ ϱ (α - 2) (Set.Ioc 0 T₀) (fun s ↦ torusParaproduct χ ϱ (u s) ξ) ∧
    IsContOnTorusBesov χ ϱ (2 * α - 2) (Set.Ioc 0 T₀) (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) ∧
    IsContOnTorusBesov χ ϱ ((3 * α - 2) / 2) (Set.Ioc 0 T₀)
      (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) ∧
    (∀ t ∈ Set.Icc 0 T₀,
      HasTorusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t ∧
      HasTorusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t ∧
      HasTorusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t ∧
      HasTorusDuhamelIntegral
        (fun s ↦ pamRenormalizedProduct χ ϱ X ξ Ξ (u s) (u s) (uSharp s)) t ∧
      pamPicardLin χ ϱ ξ Ξ u uSharp t =
        torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t +
        torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t +
        torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t) ∧
    (∀ s ∈ Set.Icc 0 T₀, ∀ τ : ℝ, 0 ≤ τ → s + τ ≤ T₀ →
      HasTorusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) ξ) τ ∧
      HasTorusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ X ξ Ξ (u (s + r))) τ ∧
      HasTorusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uSharp (s + r)) ξ) τ ∧
      HasTorusDuhamelIntegral
        (fun r ↦ pamRenormalizedProduct χ ϱ X ξ Ξ (u (s + r)) (u (s + r)) (uSharp (s + r))) τ ∧
      torusDuhamelIntegral
        (fun r ↦ pamRenormalizedProduct χ ϱ X ξ Ξ (u (s + r)) (u (s + r)) (uSharp (s + r))) τ =
        torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) ξ) τ +
        torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ X ξ Ξ (u (s + r))) τ +
        torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uSharp (s + r)) ξ) τ) ∧
    IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T₀) (pamPicardLin χ ϱ ξ Ξ u uSharp) := by
  intro X
  have hα0 : 0 < α := by linarith
  have hξ := hE.1
  have hX : MemTorusBesovHolder χ ϱ α X := hE.2.1
  have hΞ := hE.2.2
  obtain ⟨Cp, hCp, hPara⟩ := exists_paraproduct_pos_const hLP hα0 (α - 2)
  obtain ⟨Cr, hCr, hRem⟩ := exists_pamRem₁_const hLP hα_lo hα_hi
  obtain ⟨Cres1, hCres1, hRes1⟩ := exists_resonant_const hLP
    (by linarith : 0 < (α + 2) / 2 + (α - 2))
  obtain ⟨Cres2, hCres2, hRes2⟩ := exists_resonant_const hLP
    (by linarith : 0 < 2 * α + (α - 2))
  have hβmid : (α + 2) / 2 + (α - 2) = (3 * α - 2) / 2 := by ring
  have hβhi : 2 * α + (α - 2) = 3 * α - 2 := by ring
  -- Piece 1: `u ≺ ξ` continuous and bounded in `C^(α - 2)`
  have hc1 : IsContOnTorusBesov χ ϱ (α - 2) (Set.Ioc 0 T₀)
      (fun s ↦ torusParaproduct χ ϱ (u s) ξ) := by
    refine ⟨fun s hs ↦ (hPara (hreg.1.1 s hs) hξ).1, fun s₀ hs₀ ↦ ?_⟩
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_)
      (by simpa only [mul_zero] using
        ((hreg.1.2 s₀ hs₀).const_mul (Cp * torusBesovNorm χ ϱ (α - 2) ξ)))
    rw [← torusParaproduct_sub_left hLP (hreg.1.1 s hs) (hreg.1.1 s₀ hs₀) hξ]
    exact (hPara ((hreg.1.1 s hs).sub (hreg.1.1 s₀ hs₀)) hξ).2.trans_eq (by ring)
  let M1 : ℝ := Cp * M * torusBesovNorm χ ϱ (α - 2) ξ
  have hM1 : 0 ≤ M1 := mul_nonneg (mul_nonneg hCp.le hM) (torusBesovNorm_nonneg _ _ _ _)
  have hb1 : ∀ s ∈ Set.Ioc 0 T₀,
      torusBesovNorm χ ϱ (α - 2) (torusParaproduct χ ϱ (u s) ξ) ≤ M1 * s ^ (-(0 : ℝ)) := by
    intro s hs; simp only [neg_zero, Real.rpow_zero, mul_one]
    have h := (hPara (hu_bd s ⟨hs.1.le, hs.2⟩).1 hξ).2
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hu_bd s ⟨hs.1.le, hs.2⟩).2 hCp.le)
      (torusBesovNorm_nonneg _ _ _ _))
  -- Piece 2: `pamRem₁ u` continuous and bounded in `C^(2α - 2)`
  let K_noise : ℝ := torusBesovNorm χ ϱ (α - 2) ξ +
    torusBesovNorm χ ϱ α X * torusBesovNorm χ ϱ (α - 2) ξ + torusBesovNorm χ ϱ (2 * α - 2) Ξ
  have hK_noise : 0 ≤ K_noise := by
    have := torusBesovNorm_nonneg χ ϱ (α - 2) ξ
    have := torusBesovNorm_nonneg χ ϱ α X
    have := torusBesovNorm_nonneg χ ϱ (2 * α - 2) Ξ
    positivity
  have hc2 : IsContOnTorusBesov χ ϱ (2 * α - 2) (Set.Ioc 0 T₀)
      (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) := by
    refine ⟨fun s hs ↦ (hRem hX hξ hΞ (hreg.1.1 s hs)).1, fun s₀ hs₀ ↦ ?_⟩
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_)
      (by simpa only [mul_zero] using ((hreg.1.2 s₀ hs₀).const_mul (Cr * K_noise)))
    rw [← pamRem₁_sub_u hLP hα_lo hα_hi hX hξ hΞ (hreg.1.1 s hs) (hreg.1.1 s₀ hs₀)]
    exact (hRem hX hξ hΞ ((hreg.1.1 s hs).sub (hreg.1.1 s₀ hs₀))).2.trans_eq (by ring)
  let M2 : ℝ := Cr * M * K_noise
  have hM2 : 0 ≤ M2 := mul_nonneg (mul_nonneg hCr.le hM) hK_noise
  have hb2 : ∀ s ∈ Set.Ioc 0 T₀,
      torusBesovNorm χ ϱ (2 * α - 2) (pamRem₁ χ ϱ X ξ Ξ (u s)) ≤ M2 * s ^ (-(0 : ℝ)) := by
    intro s hs; simp only [neg_zero, Real.rpow_zero, mul_one]
    exact (hRem hX hξ hΞ (hu_bd s ⟨hs.1.le, hs.2⟩).1).2.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hu_bd s ⟨hs.1.le, hs.2⟩).2 hCr.le) hK_noise)
  -- Piece 3: `uSharp ∘ ξ` continuous and weighted-bounded in `C^((3α - 2)/2)`
  have hc3 : IsContOnTorusBesov χ ϱ ((3 * α - 2) / 2) (Set.Ioc 0 T₀)
      (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) := by
    refine ⟨fun s hs ↦ by simpa only [hβmid] using (hRes1 (hreg.2.1 s hs) hξ).2.1, fun s₀ hs₀ ↦ ?_⟩
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_)
      (by simpa only [mul_zero] using
        ((hreg.2.2 s₀ hs₀).const_mul (Cres1 * torusBesovNorm χ ϱ (α - 2) ξ)))
    rw [← torusResonant_sub_left hLP (by linarith : 0 < (α + 2) / 2 + (α - 2))
      (hreg.2.1 s hs) (hreg.2.1 s₀ hs₀) hξ]
    have h := (hRes1 ((hreg.2.1 s hs).sub (hreg.2.1 s₀ hs₀)) hξ).2.2
    rw [hβmid] at h
    exact h.trans_eq (by ring)
  let M3 : ℝ := (2 : ℝ) ^ ((3 * α - 2) / 2) * Cres2 * M_s * torusBesovNorm χ ϱ (α - 2) ξ
  have hM3 : 0 ≤ M3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCres2.le) hMs)
      (torusBesovNorm_nonneg _ _ _ _)
  have hb3 : ∀ s ∈ Set.Ioc 0 T₀,
      torusBesovNorm χ ϱ ((3 * α - 2) / 2) (torusResonant χ ϱ (uSharp s) ξ) ≤
        M3 * s ^ (-(α / 2)) := by
    intro s hs
    have hres := hRes2 (huS_bd s hs).1 hξ
    rw [hβhi] at hres
    have hle := torusBesovNorm_le_of_le (by linarith : (3 * α - 2) / 2 ≤ 3 * α - 2) hres.2.1
    rw [show (3 * α - 2) - (3 * α - 2) / 2 = (3 * α - 2) / 2 by ring] at hle
    have huS_le : torusBesovNorm χ ϱ (2 * α) (uSharp s) ≤ M_s * s ^ (-(α / 2)) := by
      have hmul := mul_le_mul_of_nonneg_right (huS_bd s hs).2 (Real.rpow_nonneg hs.1.le (-(α / 2)))
      rw [mul_assoc, mul_comm (torusBesovNorm _ _ _ _), ← mul_assoc, ← Real.rpow_add hs.1,
        add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      exact hmul
    calc torusBesovNorm χ ϱ ((3 * α - 2) / 2) (torusResonant χ ϱ (uSharp s) ξ)
        ≤ (2 : ℝ) ^ ((3 * α - 2) / 2) *
            (Cres2 * torusBesovNorm χ ϱ (2 * α) (uSharp s) *
              torusBesovNorm χ ϱ (α - 2) ξ) :=
          hle.trans (mul_le_mul_of_nonneg_left hres.2.2 (by positivity))
      _ ≤ (2 : ℝ) ^ ((3 * α - 2) / 2) *
            (Cres2 * (M_s * s ^ (-(α / 2))) * torusBesovNorm χ ϱ (α - 2) ξ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huS_le hCres2.le)
              (torusBesovNorm_nonneg _ _ _ _)) (by positivity)
      _ = M3 * s ^ (-(α / 2)) := by dsimp only [M3]; ring
  -- Existence & splitting on `[0, t]`
  have hhas_t : ∀ t ∈ Set.Icc 0 T₀,
      HasTorusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t ∧
      HasTorusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t ∧
      HasTorusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t ∧
      HasTorusDuhamelIntegral
        (fun s ↦ pamRenormalizedProduct χ ϱ X ξ Ξ (u s) (u s) (uSharp s)) t ∧
      pamPicardLin χ ϱ ξ Ξ u uSharp t =
        torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t +
        torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t +
        torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t := by
    intro t ht
    have hh1 := hasTorusDuhamelIntegral_of_cont_weighted hLP zero_lt_one ht.1 hM1
      (hc1.mono_set (Set.Ioc_subset_Ioc_right ht.2)) (fun s hs ↦ hb1 s ⟨hs.1, hs.2.trans ht.2⟩)
    have hh2 := hasTorusDuhamelIntegral_of_cont_weighted hLP zero_lt_one ht.1 hM2
      (hc2.mono_set (Set.Ioc_subset_Ioc_right ht.2)) (fun s hs ↦ hb2 s ⟨hs.1, hs.2.trans ht.2⟩)
    have hh3 := hasTorusDuhamelIntegral_of_cont_weighted hLP (by linarith : α / 2 < 1) ht.1 hM3
      (hc3.mono_set (Set.Ioc_subset_Ioc_right ht.2)) (fun s hs ↦ hb3 s ⟨hs.1, hs.2.trans ht.2⟩)
    have hsplit : ∀ s : ℝ, pamRenormalizedProduct χ ϱ X ξ Ξ (u s) (u s) (uSharp s) =
        torusParaproduct χ ϱ (u s) ξ + pamRem₁ χ ϱ X ξ Ξ (u s) +
          torusResonant χ ϱ (uSharp s) ξ := fun s ↦ pamRenormalizedProduct_eq_split χ ϱ X ξ Ξ _ _
    have hh_sum := hasTorusDuhamelIntegral_add (hasTorusDuhamelIntegral_add hh1 hh2) hh3
    have hh_all : HasTorusDuhamelIntegral
        (fun s ↦ pamRenormalizedProduct χ ϱ X ξ Ξ (u s) (u s) (uSharp s)) t :=
      hasTorusDuhamelIntegral_congr (fun s _ ↦ (hsplit s).symm) hh_sum
    refine ⟨hh1, hh2, hh3, hh_all, ?_⟩
    dsimp only [pamPicardLin]
    rw [← torusDuhamelIntegral_congr (fun s _ ↦ (hsplit s).symm) hh_sum,
      torusDuhamelIntegral_add (hasTorusDuhamelIntegral_add hh1 hh2) hh3,
      torusDuhamelIntegral_add hh1 hh2]
  -- Existence & splitting on shifted intervals `[s, s + τ]`
  have hhas_sh : ∀ s ∈ Set.Icc 0 T₀, ∀ τ : ℝ, 0 ≤ τ → s + τ ≤ T₀ →
      HasTorusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) ξ) τ ∧
      HasTorusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ X ξ Ξ (u (s + r))) τ ∧
      HasTorusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uSharp (s + r)) ξ) τ ∧
      HasTorusDuhamelIntegral
        (fun r ↦ pamRenormalizedProduct χ ϱ X ξ Ξ (u (s + r)) (u (s + r)) (uSharp (s + r))) τ ∧
      torusDuhamelIntegral
        (fun r ↦ pamRenormalizedProduct χ ϱ X ξ Ξ (u (s + r)) (u (s + r)) (uSharp (s + r))) τ =
        torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) ξ) τ +
        torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ X ξ Ξ (u (s + r))) τ +
        torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uSharp (s + r)) ξ) τ := by
    intro s hs τ hτ hsτ
    have hh1 := hasTorusDuhamelIntegral_shift hLP le_rfl zero_lt_one hs.1 hτ hM1
      (hc1.mono_set (Set.Ioc_subset_Ioc_right hsτ)) (fun r hr ↦ hb1 r ⟨hr.1, hr.2.trans hsτ⟩)
    have hh2 := hasTorusDuhamelIntegral_shift hLP le_rfl zero_lt_one hs.1 hτ hM2
      (hc2.mono_set (Set.Ioc_subset_Ioc_right hsτ)) (fun r hr ↦ hb2 r ⟨hr.1, hr.2.trans hsτ⟩)
    have hh3 := hasTorusDuhamelIntegral_shift hLP (by linarith : 0 ≤ α / 2)
      (by linarith : α / 2 < 1) hs.1 hτ hM3
      (hc3.mono_set (Set.Ioc_subset_Ioc_right hsτ)) (fun r hr ↦ hb3 r ⟨hr.1, hr.2.trans hsτ⟩)
    have hsplit : ∀ r : ℝ,
        pamRenormalizedProduct χ ϱ X ξ Ξ (u (s + r)) (u (s + r)) (uSharp (s + r)) =
          torusParaproduct χ ϱ (u (s + r)) ξ + pamRem₁ χ ϱ X ξ Ξ (u (s + r)) +
            torusResonant χ ϱ (uSharp (s + r)) ξ := fun r ↦
      pamRenormalizedProduct_eq_split χ ϱ X ξ Ξ _ _
    have hh_sum := hasTorusDuhamelIntegral_add (hasTorusDuhamelIntegral_add hh1 hh2) hh3
    have hh_all := hasTorusDuhamelIntegral_congr (fun r _ ↦ (hsplit r).symm) hh_sum
    refine ⟨hh1, hh2, hh3, hh_all, ?_⟩
    rw [← torusDuhamelIntegral_congr (fun r _ ↦ (hsplit r).symm) hh_sum,
      torusDuhamelIntegral_add (hasTorusDuhamelIntegral_add hh1 hh2) hh3,
      torusDuhamelIntegral_add hh1 hh2]
  -- Continuity of `pamPicardLin` in `C^α` on `(0, T₀]`
  have hcont_lin : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T₀) (pamPicardLin χ ϱ ξ Ξ u uSharp) := by
    have hI1 : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T₀)
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ)) := by
      simpa only [show α - 2 + 2 = α by ring] using
        isContOnTorusBesov_duhamel_Ioc_gain2 hLP le_rfl zero_lt_one hT₀ hM1 hc1 hb1
    have hI2 : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T₀)
        (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s))) := by
      simpa only [show (2 * α - 2) + (2 - α) = α by ring] using
        isContOnTorusBesov_duhamel_Ioc_weighted hLP le_rfl zero_lt_one (by linarith : 0 ≤ 2 - α)
          (by linarith : 2 - α < 2) hT₀ hM2 hc2 hb2
    have hI3 : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T₀)
        (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ)) := by
      simpa only [show (3 * α - 2) / 2 + (2 - α) / 2 = α by ring] using
        isContOnTorusBesov_duhamel_Ioc_weighted hLP (by linarith : 0 ≤ α / 2)
          (by linarith : α / 2 < 1) (by linarith : 0 ≤ (2 - α) / 2)
          (by linarith : (2 - α) / 2 < 2) hT₀ hM3 hc3 hb3
    exact ((hI1.add hI2).add hI3).congr fun t ht ↦ (hhas_t t ⟨ht.1.le, ht.2⟩).2.2.2.2.symm
  exact ⟨hc1, hc2, hc3, hhas_t, hhas_sh, hcont_lin⟩

/-- Linearity of `pamPicardLin` and `pamPicardLinSharp` in $(u, u^\sharp)$ for fixed noise. -/
theorem pamPicardLin_sub {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T₀ M₁ Ms₁ M₂ Ms₂ : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT₀ : 0 < T₀)
    (hM₁ : 0 ≤ M₁) (hMs₁ : 0 ≤ Ms₁) (hM₂ : 0 ≤ M₂) (hMs₂ : 0 ≤ Ms₂)
    {ξ Ξ : TorusDistribution 2} (hE : IsPamEnhancedNoise χ ϱ α ξ Ξ)
    {u₁ u₁S u₂ u₂S : ℝ → TorusDistribution 2}
    (hr₁ : IsPamRegPair χ ϱ α T₀ u₁ u₁S) (hr₂ : IsPamRegPair χ ϱ α T₀ u₂ u₂S)
    (hb₁ : ∀ t ∈ Set.Icc 0 T₀, MemTorusBesovHolder χ ϱ α (u₁ t) ∧ torusBesovNorm χ ϱ α (u₁ t) ≤ M₁)
    (hbS₁ : ∀ t ∈ Set.Ioc 0 T₀, MemTorusBesovHolder χ ϱ (2 * α) (u₁S t) ∧
      t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (u₁S t) ≤ Ms₁)
    (hb₂ : ∀ t ∈ Set.Icc 0 T₀, MemTorusBesovHolder χ ϱ α (u₂ t) ∧ torusBesovNorm χ ϱ α (u₂ t) ≤ M₂)
    (hbS₂ : ∀ t ∈ Set.Ioc 0 T₀, MemTorusBesovHolder χ ϱ (2 * α) (u₂S t) ∧
      t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) (u₂S t) ≤ Ms₂) :
    ∀ t ∈ Set.Icc 0 T₀,
      pamPicardLin χ ϱ ξ Ξ u₁ u₁S t - pamPicardLin χ ϱ ξ Ξ u₂ u₂S t =
        pamPicardLin χ ϱ ξ Ξ (fun s ↦ u₁ s - u₂ s) (fun s ↦ u₁S s - u₂S s) t ∧
      pamPicardLinSharp χ ϱ ξ Ξ u₁ u₁S t - pamPicardLinSharp χ ϱ ξ Ξ u₂ u₂S t =
        pamPicardLinSharp χ ϱ ξ Ξ (fun s ↦ u₁ s - u₂ s) (fun s ↦ u₁S s - u₂S s) t := by
  intro t ht
  have hp1 := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₀ hM₁ hMs₁ hE hr₁ hb₁ hbS₁
  have hp2 := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₀ hM₂ hMs₂ hE hr₂ hb₂ hbS₂
  have h1 := (hp1.2.2.2.1 t ht).2.2.2.1
  have h2 := (hp2.2.2.2.1 t ht).2.2.2.1
  have heq : Set.EqOn
      (fun s ↦ pamRenormalizedProduct χ ϱ (torusBesselInv ξ) ξ Ξ (u₁ s) (u₁ s) (u₁S s) -
        pamRenormalizedProduct χ ϱ (torusBesselInv ξ) ξ Ξ (u₂ s) (u₂ s) (u₂S s))
      (fun s ↦ pamRenormalizedProduct χ ϱ (torusBesselInv ξ) ξ Ξ
        (u₁ s - u₂ s) (u₁ s - u₂ s) (u₁S s - u₂S s)) (Set.Ioc 0 t) := fun s hs ↦ by
    have hsT : s ∈ Set.Ioc 0 T₀ := ⟨hs.1, hs.2.trans ht.2⟩
    have hsC : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht.2⟩
    dsimp only
    simp_rw [pamRenormalizedProduct_eq_split]
    rw [torusParaproduct_sub_left hLP (hb₁ s hsC).1 (hb₂ s hsC).1 hE.1,
      pamRem₁_sub_u hLP hα_lo hα_hi hE.2.1 hE.1 hE.2.2 (hb₁ s hsC).1 (hb₂ s hsC).1,
      torusResonant_sub_left hLP (by linarith : 0 < 2 * α + (α - 2))
        (hbS₁ s hsT).1 (hbS₂ s hsT).1 hE.1]
    abel
  have hlin : pamPicardLin χ ϱ ξ Ξ u₁ u₁S t - pamPicardLin χ ϱ ξ Ξ u₂ u₂S t =
      pamPicardLin χ ϱ ξ Ξ (fun s ↦ u₁ s - u₂ s) (fun s ↦ u₁S s - u₂S s) t := by
    dsimp only [pamPicardLin]
    rw [← torusDuhamelIntegral_sub h1 h2]
    exact torusDuhamelIntegral_congr heq (hasTorusDuhamelIntegral_sub h1 h2)
  refine ⟨hlin, ?_⟩
  dsimp only [pamPicardLinSharp]
  rw [torusParaproduct_sub_left hLP (hb₁ t ht).1 (hb₂ t ht).1 hE.2.1, ← hlin]
  abel

end FixedPointBasics

/-! ### Section 2: Heat Initial Bound and Universal Contraction Estimate -/

section ContractionEstimate

/-- Quantitative `IsPamBoundedPair` and `IsPamRegPair` bounds for the free heat evolution
$(e^{t\Delta} u_0, e^{t\Delta} u_0)$ on any $[0, T_0] \subseteq [0, T]$. -/
theorem exists_heat_boundedPair_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T) :
    ∃ C_h : ℝ, 0 < C_h ∧ ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ T →
      ∀ {u₀ : TorusDistribution 2}, MemTorusBesovHolder χ ϱ α u₀ →
        IsPamBoundedPair χ ϱ α T₀ (C_h * torusBesovNorm χ ϱ α u₀)
          (fun t ↦ torusHeatSemigroup t u₀) (fun t ↦ torusHeatSemigroup t u₀) ∧
        IsPamRegPair χ ϱ α T₀
          (fun t ↦ torusHeatSemigroup t u₀) (fun t ↦ torusHeatSemigroup t u₀) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨Cs, hCs, hSelf⟩ := exists_heat_self_bound_const
  obtain ⟨Cht, hCht, hHt⟩ := exists_heat_time_holder_rep_const hα0 hα_hi
  obtain ⟨Csm, hCsm, hSm⟩ := exists_heat_smoothing_const (γ := α) hα0.le hT
  let C_h : ℝ := max (max Cs Cht) Csm
  have hCh : 0 < C_h := lt_of_lt_of_le hCs ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C_h, hCh, fun {T₀} hT₀ hT₀T {u₀} hu₀ ↦ ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro t ht
    have h := hSelf hLP α ht.1 hu₀
    refine ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (torusBesovNorm_nonneg _ _ _ _))⟩
  · intro s hs t ht y
    have hle : Cht ≤ C_h := (le_max_right _ _).trans (le_max_left _ _)
    have hrpow_nn : 0 ≤ |t - s| ^ (α / 2) := Real.rpow_nonneg (abs_nonneg (t - s)) (α / 2)
    have hmul_le : Cht * |t - s| ^ (α / 2) * torusBesovNorm χ ϱ α u₀ ≤
        C_h * torusBesovNorm χ ϱ α u₀ * |t - s| ^ (α / 2) := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle hrpow_nn) (torusBesovNorm_nonneg χ ϱ α u₀)
      linarith
    rcases le_total s t with hst | hts
    · have h := hHt hLP hs.1 hst hu₀ y
      rw [← abs_of_nonneg (sub_nonneg.mpr hst)] at h
      exact h.trans hmul_le
    · have h1 := hSelf hLP α ht.1 hu₀
      have h2 := hSelf hLP α hs.1 hu₀
      rw [torusContinuousRep_sub hα0 h1.1 h2.1 y, norm_sub_rev,
        ← torusContinuousRep_sub hα0 h2.1 h1.1 y]
      have h := hHt hLP ht.1 hts hu₀ y
      have habs : s - t = |t - s| := by rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
      rw [habs] at h
      exact h.trans hmul_le
  · intro t ht
    have h := hSm hLP α ht.1 (ht.2.trans hT₀T) hu₀
    rw [show α + α = 2 * α by ring] at h
    refine ⟨h.1, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left h.2 (Real.rpow_nonneg ht.1.le (α / 2))
    have hcancel : t ^ (α / 2) * (Csm * t ^ (-(α / 2)) * torusBesovNorm χ ϱ α u₀) =
        Csm * torusBesovNorm χ ϱ α u₀ := by
      rw [show t ^ (α / 2) * (Csm * t ^ (-(α / 2)) * torusBesovNorm χ ϱ α u₀) =
        Csm * (t ^ (α / 2) * t ^ (-(α / 2))) * torusBesovNorm χ ϱ α u₀ by ring,
        ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [hcancel] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (torusBesovNorm_nonneg _ _ _ _))
  · simpa only [add_zero] using isContOnTorusBesov_heat_Ioc hLP (γ := 0) le_rfl hT₀ hu₀
  · simpa only [show α + (2 - α) / 2 = (α + 2) / 2 by ring] using
      isContOnTorusBesov_heat_Ioc hLP (γ := (2 - α) / 2) (by linarith) hT₀ hu₀

private lemma pamRem₁_bound_of_radius {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α R B Crem : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hCrem : 0 ≤ Crem)
    {ξ Ξ u : TorusDistribution 2}
    (bξ : torusBesovNorm χ ϱ (α - 2) ξ ≤ R)
    (bX : torusBesovNorm χ ϱ α (torusBesselInv ξ) ≤ R)
    (bΞ : torusBesovNorm χ ϱ (2 * α - 2) Ξ ≤ R)
    (hu : torusBesovNorm χ ϱ α u ≤ B)
    (hrm : torusBesovNorm χ ϱ (2 * α - 2) (pamRem₁ χ ϱ (torusBesselInv ξ) ξ Ξ u) ≤
      Crem * torusBesovNorm χ ϱ α u *
        (torusBesovNorm χ ϱ (α - 2) ξ +
          torusBesovNorm χ ϱ α (torusBesselInv ξ) * torusBesovNorm χ ϱ (α - 2) ξ +
          torusBesovNorm χ ϱ (2 * α - 2) Ξ)) :
    torusBesovNorm χ ϱ (2 * α - 2) (pamRem₁ χ ϱ (torusBesselInv ξ) ξ Ξ u) ≤
      Crem * B * (2 * R + R ^ 2) := by
  have hfac_nn : 0 ≤ torusBesovNorm χ ϱ (α - 2) ξ +
      torusBesovNorm χ ϱ α (torusBesselInv ξ) * torusBesovNorm χ ϱ (α - 2) ξ +
      torusBesovNorm χ ϱ (2 * α - 2) Ξ :=
    add_nonneg (add_nonneg (torusBesovNorm_nonneg _ _ _ _)
      (mul_nonneg (torusBesovNorm_nonneg _ _ _ _) (torusBesovNorm_nonneg _ _ _ _)))
      (torusBesovNorm_nonneg _ _ _ _)
  have hfac : torusBesovNorm χ ϱ (α - 2) ξ +
      torusBesovNorm χ ϱ α (torusBesselInv ξ) * torusBesovNorm χ ϱ (α - 2) ξ +
      torusBesovNorm χ ϱ (2 * α - 2) Ξ ≤ 2 * R + R ^ 2 := by
    have hm := mul_le_mul bX bξ (torusBesovNorm_nonneg _ _ _ _) hR
    nlinarith
  exact hrm.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hCrem) hfac hfac_nn (by positivity))

private theorem exists_pamPicardLin_besov_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T R : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T) (hR : 0 ≤ R) :
    ∃ C1_init C1_con : ℝ, 0 < C1_init ∧ 0 < C1_con ∧
      ∀ {T₀ B : ℝ}, 0 < T₀ → T₀ ≤ min T 1 → 0 ≤ B →
        ∀ {ξ Ξ : TorusDistribution 2}, IsPamEnhancedNoise χ ϱ α ξ Ξ →
          torusBesovNorm χ ϱ (α - 2) ξ ≤ R →
          torusBesovNorm χ ϱ α (torusBesselInv ξ) ≤ R →
          torusBesovNorm χ ϱ (2 * α - 2) Ξ ≤ R →
          ∀ {u uSharp : ℝ → TorusDistribution 2},
            IsPamRegPair χ ϱ α T₀ u uSharp →
            IsPamBoundedPair χ ϱ α T₀ B u uSharp →
              ∀ t ∈ Set.Icc 0 T₀,
                MemTorusBesovHolder χ ϱ α (pamPicardLin χ ϱ ξ Ξ u uSharp t) ∧
                torusBesovNorm χ ϱ α (pamPicardLin χ ϱ ξ Ξ u uSharp t) ≤
                  C1_init * torusBesovNorm χ ϱ α (u 0) +
                    C1_con * T₀ ^ (min (α / 4) (1 - α)) * B := by
  have hα0 : 0 < α := by linarith
  obtain ⟨Cg2, hCg2, hG2⟩ := exists_duhamel_schauder_gain2_const
  obtain ⟨Cw2, hCw2, hW2⟩ := exists_duhamel_schauder_weighted_const
    (γ := 0) (δ := 2 - α) (T := T) zero_lt_one (by linarith) (by linarith) hT
  obtain ⟨Cw3, hCw3, hW3⟩ := exists_duhamel_schauder_weighted_const
    (γ := α / 2) (δ := 2 - 2 * α) (T := T) (by linarith) (by linarith) (by linarith) hT
  obtain ⟨Cp, hCp, hPara⟩ := exists_paraproduct_pos_const hLP hα0 (α - 2)
  obtain ⟨Crep, hCrep, hRep⟩ := exists_paraproduct_rep_bound_const hLP (α - 2)
  obtain ⟨Crem, hCrem, hRem⟩ := exists_pamRem₁_const hLP hα_lo hα_hi
  obtain ⟨Cres, hCres, hRes⟩ := exists_resonant_const hLP (α := 2 * α) (β := α - 2) (by linarith)
  let θ : ℝ := min (α / 4) (1 - α)
  let C1_init : ℝ := 2 * Cg2 * Cp * R + 1
  let C1_con : ℝ :=
    2 * Cg2 * Crep * R + Cw2 * Crem * (2 * R + R ^ 2) + Cw3 * Cres * R + 1
  refine ⟨C1_init, C1_con, by positivity, by positivity,
    fun {T₀ B} hT₀ hT₀m hB {ξ Ξ} hE bξ bX bΞ {u uSharp} hr hbd t ht ↦ ?_⟩
  have hT₀T : T₀ ≤ T := hT₀m.trans (min_le_left _ _)
  have hT₀1 : T₀ ≤ 1 := hT₀m.trans (min_le_right _ _)
  have hθ_le : θ ≤ α / 2 := (min_le_left _ _).trans (by linarith)
  have hT₀_pow : T₀ ^ (α / 2) ≤ T₀ ^ θ := Real.rpow_le_rpow_of_exponent_ge hT₀ hT₀1 hθ_le
  have hT₀_θ_nn : 0 ≤ T₀ ^ θ := Real.rpow_nonneg hT₀.le θ
  have hu0_nn : 0 ≤ torusBesovNorm χ ϱ α (u 0) := torusBesovNorm_nonneg _ _ _ _
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · simp only [pamPicardLin, torusDuhamelIntegral_zero_time]
    refine ⟨MemTorusBesovHolder.zero χ ϱ α, ?_⟩
    rw [torusBesovNorm_zero]
    positivity
  have htT : t ≤ T := ht.2.trans hT₀T
  have ht1 : t ≤ 1 := ht.2.trans hT₀1
  have ht_pow : t ^ (α / 2) ≤ T₀ ^ θ :=
    (Real.rpow_le_rpow ht.1 ht.2 (by linarith)).trans hT₀_pow
  let X := torusBesselInv ξ
  have hpcs := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₀ hB hB hE hr hbd.1 hbd.2.2
  have hht := hpcs.2.2.2.1 t ht
  -- Piece 1: split `I(u ≺ ξ)(t) = I(u(0) ≺ ξ)(t) + I((u - u(0)) ≺ ξ)(t)`
  have hu0_mem : MemTorusBesovHolder χ ϱ α (u 0) := (hbd.1 0 ⟨le_rfl, hT₀.le⟩).1
  have hp0 := hPara hu0_mem hE.1
  have hhas_0 : HasTorusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u 0) ξ) t :=
    hasTorusDuhamelIntegral_const hLP ht.1 hp0.1
  have hhas_d : HasTorusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s - u 0) ξ) t := by
    refine hasTorusDuhamelIntegral_congr (fun s hs ↦ ?_) (hasTorusDuhamelIntegral_sub hht.1 hhas_0)
    exact (torusParaproduct_sub_left hLP (hbd.1 s ⟨hs.1.le, hs.2.trans ht.2⟩).1 hu0_mem hE.1).symm
  have hsplit1 : torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t =
      torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u 0) ξ) t +
      torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s - u 0) ξ) t := by
    have hsub := torusDuhamelIntegral_sub hht.1 hhas_0
    have hcon := torusDuhamelIntegral_congr (fun s hs ↦
      (torusParaproduct_sub_left hLP (hbd.1 s ⟨hs.1.le, hs.2.trans ht.2⟩).1 hu0_mem hE.1).symm)
      (hasTorusDuhamelIntegral_sub hht.1 hhas_0)
    rw [← hcon, hsub]; abel
  have hI1a : MemTorusBesovHolder χ ϱ α
        (torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u 0) ξ) t) ∧
      torusBesovNorm χ ϱ α
        (torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u 0) ξ) t) ≤
        2 * Cg2 * Cp * R * torusBesovNorm χ ϱ α (u 0) := by
    have hg := hG2 hLP (α - 2) ht.1 (by positivity : 0 ≤ Cp * R * torusBesovNorm χ ϱ α (u 0))
      hhas_0 fun _ _ ↦ ⟨hp0.1, hp0.2.trans (by
        have h1 := mul_le_mul_of_nonneg_left bξ
          (mul_nonneg hCp.le (torusBesovNorm_nonneg χ ϱ α (u 0)))
        linarith)⟩
    rw [show α - 2 + 2 = α by ring] at hg
    refine ⟨hg.1, hg.2.trans ?_⟩
    have hnn : 0 ≤ Cp * R * torusBesovNorm χ ϱ α (u 0) := by positivity
    have hm := mul_le_mul_of_nonneg_right (by nlinarith : Cg2 * (t + 1) ≤ 2 * Cg2) hnn
    linarith
  have hI1b : MemTorusBesovHolder χ ϱ α
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s - u 0) ξ) t) ∧
      torusBesovNorm χ ϱ α
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s - u 0) ξ) t) ≤
        2 * Cg2 * Crep * R * T₀ ^ θ * B := by
    have hbd_d : ∀ s ∈ Set.Ioc 0 t,
        MemTorusBesovHolder χ ϱ (α - 2) (torusParaproduct χ ϱ (u s - u 0) ξ) ∧
        torusBesovNorm χ ϱ (α - 2) (torusParaproduct χ ϱ (u s - u 0) ξ) ≤
          Crep * (B * T₀ ^ θ) * R := fun s hs ↦ by
      have hsC : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hrp := hRep hα0 ((hbd.1 s hsC).1.sub hu0_mem) hE.1 fun y ↦ by
        have hh := hbd.2.1 0 ⟨le_rfl, hT₀.le⟩ s hsC y
        rw [sub_zero, abs_of_nonneg hs.1.le] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow hs.1.le (hs.2.trans ht.2) (by linarith)).trans hT₀_pow) hB)
      refine ⟨hrp.1, hrp.2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left bξ (by positivity)
    have hg := hG2 hLP (α - 2) ht.1 (by positivity : 0 ≤ Crep * (B * T₀ ^ θ) * R) hhas_d hbd_d
    rw [show α - 2 + 2 = α by ring] at hg
    refine ⟨hg.1, hg.2.trans ?_⟩
    have hnn : 0 ≤ Crep * (B * T₀ ^ θ) * R := by positivity
    have hm := mul_le_mul_of_nonneg_right (by nlinarith : Cg2 * (t + 1) ≤ 2 * Cg2) hnn
    linarith
  -- Piece 2: `I(pamRem₁(u))(t)` via `hW2` (`γ = 0, δ = 2 - α`)
  have hI2 : MemTorusBesovHolder χ ϱ α
        (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t) ∧
      torusBesovNorm χ ϱ α
        (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ X ξ Ξ (u s)) t) ≤
        Cw2 * Crem * (2 * R + R ^ 2) * T₀ ^ θ * B := by
    have hbd2 : ∀ s ∈ Set.Ioc 0 t,
        MemTorusBesovHolder χ ϱ (2 * α - 2) (pamRem₁ χ ϱ X ξ Ξ (u s)) ∧
        torusBesovNorm χ ϱ (2 * α - 2) (pamRem₁ χ ϱ X ξ Ξ (u s)) ≤
          (Crem * B * (2 * R + R ^ 2)) * s ^ (-(0 : ℝ)) := fun s hs ↦ by
      have hsC : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hrm := hRem hE.2.1 hE.1 hE.2.2 (hbd.1 s hsC).1
      refine ⟨hrm.1, ?_⟩
      rw [neg_zero, Real.rpow_zero, mul_one]
      exact pamRem₁_bound_of_radius hR hB hCrem.le bξ bX bΞ (hbd.1 s hsC).2 hrm.2
    have hw := hW2 hLP (2 * α - 2) htpos htT (by positivity) hht.2.1 hbd2
    rw [show (2 * α - 2) + (2 - α) = α by ring,
      show 1 - (0 : ℝ) - (2 - α) / 2 = α / 2 by ring] at hw
    refine ⟨hw.1, hw.2.trans ?_⟩
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht_pow hCw2.le)
      (by positivity : 0 ≤ Crem * B * (2 * R + R ^ 2))
    linarith
  -- Piece 3: `I(uSharp ∘ ξ)(t)` via `hW3` (`γ = α / 2, δ = 2 - 2α`)
  have hI3 : MemTorusBesovHolder χ ϱ α
        (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t) ∧
      torusBesovNorm χ ϱ α
        (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t) ≤
        Cw3 * Cres * R * T₀ ^ θ * B := by
    have hbd3 : ∀ s ∈ Set.Ioc 0 t,
        MemTorusBesovHolder χ ϱ (3 * α - 2) (torusResonant χ ϱ (uSharp s) ξ) ∧
        torusBesovNorm χ ϱ (3 * α - 2) (torusResonant χ ϱ (uSharp s) ξ) ≤
          (Cres * B * R) * s ^ (-(α / 2)) := fun s hs ↦ by
      have hsT : s ∈ Set.Ioc 0 T₀ := ⟨hs.1, hs.2.trans ht.2⟩
      have hres := hRes (hbd.2.2 s hsT).1 hE.1
      rw [show 2 * α + (α - 2) = 3 * α - 2 by ring] at hres
      have huS_le : torusBesovNorm χ ϱ (2 * α) (uSharp s) ≤ B * s ^ (-(α / 2)) := by
        have hm := mul_le_mul_of_nonneg_right (hbd.2.2 s hsT).2
          (Real.rpow_nonneg hs.1.le (-(α / 2)))
        rw [mul_assoc, mul_comm (torusBesovNorm _ _ _ _), ← mul_assoc, ← Real.rpow_add hs.1,
          add_neg_cancel, Real.rpow_zero, one_mul] at hm
        exact hm
      refine ⟨hres.2.1, hres.2.2.trans ?_⟩
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left huS_le hCres.le) bξ
        (torusBesovNorm_nonneg _ _ _ _)
        (mul_nonneg hCres.le (mul_nonneg hB (Real.rpow_nonneg hs.1.le _)))
      linarith
    have hw := hW3 hLP (3 * α - 2) htpos htT (by positivity) hht.2.2.1 hbd3
    rw [show (3 * α - 2) + (2 - 2 * α) = α by ring,
      show 1 - α / 2 - (2 - 2 * α) / 2 = α / 2 by ring] at hw
    refine ⟨hw.1, hw.2.trans ?_⟩
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht_pow hCw3.le) (by positivity : 0 ≤ Cres * B * R)
    linarith
  -- Combine Pieces 1a, 1b, 2, 3
  have hI1_mem : MemTorusBesovHolder χ ϱ α
      (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t) := by
    rw [hsplit1]; exact hI1a.1.add hI1b.1
  have hmem : MemTorusBesovHolder χ ϱ α (pamPicardLin χ ϱ ξ Ξ u uSharp t) := by
    rw [hht.2.2.2.2]; exact (hI1_mem.add hI2.1).add hI3.1
  refine ⟨hmem, ?_⟩
  rw [hht.2.2.2.2]
  have htri1 := torusBesovNorm_add_le α (hI1_mem.add hI2.1) hI3.1
  have htri2 := torusBesovNorm_add_le α hI1_mem hI2.1
  have htri3 : torusBesovNorm χ ϱ α
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t) ≤
      torusBesovNorm χ ϱ α (torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u 0) ξ) t) +
      torusBesovNorm χ ϱ α
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s - u 0) ξ) t) := by
    rw [hsplit1]; exact torusBesovNorm_add_le α hI1a.1 hI1b.1
  have hpad : 0 ≤ 1 * torusBesovNorm χ ϱ α (u 0) + 1 * T₀ ^ θ * B := by positivity
  dsimp only [C1_init, C1_con]
  linarith [hI1a.2, hI1b.2, hI2.2, hI3.2]

private theorem exists_pamPicardLin_holder_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T R : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T) (hR : 0 ≤ R) :
    ∃ C2_init C2_con : ℝ, 0 < C2_init ∧ 0 < C2_con ∧
      ∀ {T₀ B : ℝ}, 0 < T₀ → T₀ ≤ min T 1 → 0 ≤ B →
        ∀ {ξ Ξ : TorusDistribution 2}, IsPamEnhancedNoise χ ϱ α ξ Ξ →
          torusBesovNorm χ ϱ (α - 2) ξ ≤ R →
          torusBesovNorm χ ϱ α (torusBesselInv ξ) ≤ R →
          torusBesovNorm χ ϱ (2 * α - 2) Ξ ≤ R →
          ∀ {u uSharp : ℝ → TorusDistribution 2},
            IsPamRegPair χ ϱ α T₀ u uSharp →
            IsPamBoundedPair χ ϱ α T₀ B u uSharp →
              ∀ s ∈ Set.Icc 0 T₀, ∀ t ∈ Set.Icc 0 T₀, ∀ y : UnitAddTorus (Fin 2),
                ‖torusContinuousRep χ ϱ
                    (pamPicardLin χ ϱ ξ Ξ u uSharp t - pamPicardLin χ ϱ ξ Ξ u uSharp s) y‖ ≤
                  (C2_init * torusBesovNorm χ ϱ α (u 0) +
                    C2_con * T₀ ^ (min (α / 4) (1 - α)) * B) * |t - s| ^ (α / 2) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨C1_init, C1_con, hC1_init, hC1_con, hB1⟩ :=
    exists_pamPicardLin_besov_const hLP hα_lo hα_hi hT hR
  obtain ⟨Cs, hCs, hSelf⟩ := exists_heat_self_bound_const
  obtain ⟨Cht, hCht, hHt⟩ := exists_heat_time_holder_rep_const hα0 hα_hi
  obtain ⟨Cg2, hCg2, hG2⟩ := exists_duhamel_schauder_gain2_const
  obtain ⟨Cdt, hCdt, hDt⟩ := exists_duhamel_time_holder_rep_const hα0 hα_hi hT
  obtain ⟨Cw2, hCw2, hW2⟩ := exists_duhamel_schauder_weighted_const
    (γ := 0) (δ := 2 - 3 * α / 2) (T := T) zero_lt_one (by linarith) (by linarith) hT
  obtain ⟨Cw3, hCw3, hW3⟩ := exists_duhamel_schauder_weighted_const
    (γ := α / 2) (δ := 0) (T := T) (by linarith) le_rfl (by norm_num) hT
  obtain ⟨Cp, hCp, hPara⟩ := exists_paraproduct_pos_const hLP hα0 (α - 2)
  obtain ⟨Crep, hCrep, hRep⟩ := exists_paraproduct_rep_bound_const hLP (α - 2)
  obtain ⟨Crem, hCrem, hRem⟩ := exists_pamRem₁_const hLP hα_lo hα_hi
  obtain ⟨Cres, hCres, hRes⟩ := exists_resonant_const hLP (α := 2 * α) (β := α - 2) (by linarith)
  have hr2 : (2 : ℝ) ^ (-(α / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr3 : (2 : ℝ) ^ (-(3 * α - 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let K2 : ℝ := (2 : ℝ) ^ (α / 2) + (1 - (2 : ℝ) ^ (-(α / 2)))⁻¹
  let K3 : ℝ := (2 : ℝ) ^ (3 * α - 2) + (1 - (2 : ℝ) ^ (-(3 * α - 2)))⁻¹
  have hK2 : 0 < K2 := add_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hr2))
  have hK3 : 0 < K3 := add_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hr3))
  let θ : ℝ := min (α / 4) (1 - α)
  let C2_init : ℝ := Cht * C1_init + Cdt * Cp * R + 1
  let C2_con : ℝ :=
    Cht * C1_con + Cdt * Crep * R + K2 * Cw2 * Crem * (2 * R + R ^ 2) + K3 * Cw3 * Cres * R + 1
  refine ⟨C2_init, C2_con, by positivity, by positivity,
    fun {T₀ B} hT₀ hT₀m hB {ξ Ξ} hE bξ bX bΞ {u uSharp} hr hbd ↦ ?_⟩
  have hT₀T : T₀ ≤ T := hT₀m.trans (min_le_left _ _)
  have hT₀1 : T₀ ≤ 1 := hT₀m.trans (min_le_right _ _)
  have hT₀_θ_nn : 0 ≤ T₀ ^ θ := Real.rpow_nonneg hT₀.le θ
  have hT₀_a2 : T₀ ^ (α / 2) ≤ T₀ ^ θ :=
    Real.rpow_le_rpow_of_exponent_ge hT₀ hT₀1 ((min_le_left _ _).trans (by linarith))
  have hT₀_a4 : T₀ ^ (α / 4) ≤ T₀ ^ θ :=
    Real.rpow_le_rpow_of_exponent_ge hT₀ hT₀1 (min_le_left _ _)
  have hT₀_1a : T₀ ^ (1 - α) ≤ T₀ ^ θ :=
    Real.rpow_le_rpow_of_exponent_ge hT₀ hT₀1 (min_le_right _ _)
  let L := pamPicardLin χ ϱ ξ Ξ u uSharp
  let M_tot : ℝ := C2_init * torusBesovNorm χ ϱ α (u 0) + C2_con * T₀ ^ θ * B
  have hM_tot : 0 ≤ M_tot := by
    have := torusBesovNorm_nonneg χ ϱ α (u 0); positivity
  let X := torusBesselInv ξ
  let β₀ : ℝ := min (α / 2) (3 * α - 2)
  have hβ₀ : 0 < β₀ := lt_min (by linarith) (by linarith)
  have hpcs := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₀ hB hB hE hr hbd.1 hbd.2.2
  have hle : ∀ s ∈ Set.Icc 0 T₀, ∀ t ∈ Set.Icc 0 T₀, s ≤ t → ∀ y : UnitAddTorus (Fin 2),
      ‖torusContinuousRep χ ϱ (L t - L s) y‖ ≤ M_tot * (t - s) ^ (α / 2) := by
    intro s hs t ht hst y
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp only [sub_self, torusContinuousRep_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg hM_tot (Real.rpow_nonneg le_rfl _)
    let τ : ℝ := t - s
    have hτ : 0 < τ := sub_pos.mpr hlt
    have hsτ : s + τ = t := add_sub_cancel s t
    have hτT₀ : τ ≤ T₀ := by linarith [hs.1, ht.2]
    have hτT : τ ≤ T := hτT₀.trans hT₀T
    have hsh := hpcs.2.2.2.2.1 s hs τ hτ.le (by linarith [ht.2])
    have hhas_t := (hpcs.2.2.2.1 t ht).2.2.2.1
    have hhas_s := (hpcs.2.2.2.1 s hs).2.2.2.1
    have hadd_t : L t - L s =
        (torusHeatSemigroup τ (L s) - L s) +
        torusDuhamelIntegral (fun r ↦ pamRenormalizedProduct χ ϱ X ξ Ξ
          (u (s + r)) (u (s + r)) (uSharp (s + r))) τ := by
      have hcat := torusDuhamelIntegral_add_time hs.1 hτ.le
        (hsτ.symm ▸ hhas_t) hhas_s hsh.2.2.2.1
      dsimp only [L, pamPicardLin]
      rw [← hsτ, hcat]; abel
    have hLs := hB1 hT₀ hT₀m hB hE bξ bX bΞ hr hbd s hs
    -- Term A: `(e^{τΔ} - I) L(s)`
    have hA_mem : MemTorusBesovHolder χ ϱ β₀ (torusHeatSemigroup τ (L s) - L s) :=
      ((hSelf hLP α hτ.le hLs.1).1.sub hLs.1).mono ((min_le_left _ _).trans (by linarith))
    have hA_bd : ‖torusContinuousRep χ ϱ (torusHeatSemigroup τ (L s) - L s) y‖ ≤
        Cht * (C1_init * torusBesovNorm χ ϱ α (u 0) + C1_con * T₀ ^ θ * B) * τ ^ (α / 2) := by
      have h1 := hHt hLP le_rfl hτ.le hLs.1 y
      rw [torusHeatSemigroup_zero, sub_zero] at h1
      have h2 := mul_le_mul_of_nonneg_left hLs.2
        (mul_nonneg hCht.le (Real.rpow_nonneg hτ.le (α / 2)))
      linarith
    -- Term B1: `I(r ↦ u(s + r) ≺ ξ)(τ)` split into `u(0)` + `(u(s + r) - u(0))`
    have hu0_mem : MemTorusBesovHolder χ ϱ α (u 0) := (hbd.1 0 ⟨le_rfl, hT₀.le⟩).1
    have hp0 := hPara hu0_mem hE.1
    have hhas_0 : HasTorusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u 0) ξ) τ :=
      hasTorusDuhamelIntegral_const hLP hτ.le hp0.1
    have hhas_d : HasTorusDuhamelIntegral
        (fun r ↦ torusParaproduct χ ϱ (u (s + r) - u 0) ξ) τ := by
      refine hasTorusDuhamelIntegral_congr (fun r hr ↦ ?_)
        (hasTorusDuhamelIntegral_sub hsh.1 hhas_0)
      have hsr : s + r ∈ Set.Icc 0 T₀ := ⟨by linarith [hs.1, hr.1], by linarith [hr.2, ht.2]⟩
      exact (torusParaproduct_sub_left hLP (hbd.1 _ hsr).1 hu0_mem hE.1).symm
    have hsplitB1 : torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) ξ) τ =
        torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u 0) ξ) τ +
        torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r) - u 0) ξ) τ := by
      have hsub := torusDuhamelIntegral_sub hsh.1 hhas_0
      have hcon := torusDuhamelIntegral_congr (fun r hr ↦ by
        have hsr : s + r ∈ Set.Icc 0 T₀ := ⟨by linarith [hs.1, hr.1], by linarith [hr.2, ht.2]⟩
        exact (torusParaproduct_sub_left hLP (hbd.1 _ hsr).1 hu0_mem hE.1).symm)
        (hasTorusDuhamelIntegral_sub hsh.1 hhas_0)
      rw [← hcon, hsub]; abel
    have hbd_0 : ∀ r ∈ Set.Ioc 0 τ,
        MemTorusBesovHolder χ ϱ (α - 2) (torusParaproduct χ ϱ (u 0) ξ) ∧
        torusBesovNorm χ ϱ (α - 2) (torusParaproduct χ ϱ (u 0) ξ) ≤
          Cp * R * torusBesovNorm χ ϱ α (u 0) := fun _ _ ↦ ⟨hp0.1, hp0.2.trans (by
      have h1 := mul_le_mul_of_nonneg_left bξ
        (mul_nonneg hCp.le (torusBesovNorm_nonneg χ ϱ α (u 0)))
      linarith)⟩
    have hbd_d : ∀ r ∈ Set.Ioc 0 τ,
        MemTorusBesovHolder χ ϱ (α - 2) (torusParaproduct χ ϱ (u (s + r) - u 0) ξ) ∧
        torusBesovNorm χ ϱ (α - 2) (torusParaproduct χ ϱ (u (s + r) - u 0) ξ) ≤
          Crep * (B * T₀ ^ θ) * R := fun r hr ↦ by
      have hsr : s + r ∈ Set.Icc 0 T₀ := ⟨by linarith [hs.1, hr.1], by linarith [hr.2, ht.2]⟩
      have hrp := hRep hα0 ((hbd.1 _ hsr).1.sub hu0_mem) hE.1 fun z ↦ by
        have hh := hbd.2.1 0 ⟨le_rfl, hT₀.le⟩ (s + r) hsr z
        rw [sub_zero, abs_of_nonneg hsr.1] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow hsr.1 hsr.2 (by linarith)).trans hT₀_a2) hB)
      exact ⟨hrp.1, hrp.2.trans (mul_le_mul_of_nonneg_left bξ (by positivity))⟩
    have hB1a_mem : MemTorusBesovHolder χ ϱ α
        (torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u 0) ξ) τ) := by
      have hu0_nn : 0 ≤ torusBesovNorm χ ϱ α (u 0) := torusBesovNorm_nonneg _ _ _ _
      have h := (hG2 hLP (α - 2) hτ.le (by positivity) hhas_0 hbd_0).1
      rwa [show α - 2 + 2 = α by ring] at h
    have hB1b_mem : MemTorusBesovHolder χ ϱ α
        (torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r) - u 0) ξ) τ) := by
      have h := (hG2 hLP (α - 2) hτ.le (by positivity) hhas_d hbd_d).1
      rwa [show α - 2 + 2 = α by ring] at h
    have hB1_mem : MemTorusBesovHolder χ ϱ β₀
        (torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) ξ) τ) := by
      rw [hsplitB1]
      exact (hB1a_mem.add hB1b_mem).mono ((min_le_left _ _).trans (by linarith))
    have hB1_bd : ‖torusContinuousRep χ ϱ
          (torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r)) ξ) τ) y‖ ≤
        (Cdt * Cp * R * torusBesovNorm χ ϱ α (u 0) + Cdt * Crep * R * T₀ ^ θ * B) *
          τ ^ (α / 2) := by
      have hu0_nn : 0 ≤ torusBesovNorm χ ϱ α (u 0) := torusBesovNorm_nonneg _ _ _ _
      rw [hsplitB1, torusContinuousRep_add hα0 hB1a_mem hB1b_mem y]
      have ha := hDt hLP hτ.le hτT (by positivity) hhas_0 hbd_0 y
      have hb := hDt hLP hτ.le hτT (by positivity) hhas_d hbd_d y
      have htri := norm_add_le
        (torusContinuousRep χ ϱ
          (torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u 0) ξ) τ) y)
        (torusContinuousRep χ ϱ
          (torusDuhamelIntegral (fun r ↦ torusParaproduct χ ϱ (u (s + r) - u 0) ξ) τ) y)
      linarith
    -- Term B2: `I(r ↦ pamRem₁(u(s + r)))(τ)` in `C^{α/2}` via `hW2`
    have hB2_w := hW2 hLP (2 * α - 2) hτ hτT (by positivity : 0 ≤ Crem * B * (2 * R + R ^ 2))
      hsh.2.1 fun r hr ↦ by
        have hsr : s + r ∈ Set.Icc 0 T₀ := ⟨by linarith [hs.1, hr.1], by linarith [hr.2, ht.2]⟩
        have hrm := hRem hE.2.1 hE.1 hE.2.2 (hbd.1 _ hsr).1
        refine ⟨hrm.1, ?_⟩
        rw [neg_zero, Real.rpow_zero, mul_one]
        exact pamRem₁_bound_of_radius hR hB hCrem.le bξ bX bΞ (hbd.1 _ hsr).2 hrm.2
    rw [show (2 * α - 2) + (2 - 3 * α / 2) = α / 2 by ring,
      show 1 - (0 : ℝ) - (2 - 3 * α / 2) / 2 = 3 * α / 4 by ring] at hB2_w
    have hB2_mem : MemTorusBesovHolder χ ϱ β₀
        (torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ X ξ Ξ (u (s + r))) τ) :=
      hB2_w.1.mono (min_le_left _ _)
    have hB2_bd : ‖torusContinuousRep χ ϱ
          (torusDuhamelIntegral (fun r ↦ pamRem₁ χ ϱ X ξ Ξ (u (s + r))) τ) y‖ ≤
        K2 * Cw2 * Crem * (2 * R + R ^ 2) * T₀ ^ θ * B * τ ^ (α / 2) := by
      have hrp := norm_torusContinuousRep_le (by linarith : 0 < α / 2) hB2_w.1 y
      have hτ_split : τ ^ (3 * α / 4) ≤ T₀ ^ θ * τ ^ (α / 2) := by
        rw [show 3 * α / 4 = α / 4 + α / 2 by ring, Real.rpow_add hτ]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow hτ.le hτT₀ (by linarith)).trans hT₀_a4)
          (Real.rpow_nonneg hτ.le _)
      have h1 := hrp.trans (mul_le_mul_of_nonneg_left hB2_w.2 hK2.le)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hτ_split hCw2.le)
          (by positivity : 0 ≤ Crem * B * (2 * R + R ^ 2))) hK2.le
      linarith
    -- Term B3: `I(r ↦ uSharp(s + r) ∘ ξ)(τ)` in `C^{3α - 2}` via `hW3`
    have hB3_w := hW3 hLP (3 * α - 2) hτ hτT (by positivity : 0 ≤ Cres * B * R)
      hsh.2.2.1 fun r hr ↦ by
        have hsr : s + r ∈ Set.Ioc 0 T₀ := ⟨by linarith [hs.1, hr.1], by linarith [hr.2, ht.2]⟩
        have hres := hRes (hbd.2.2 _ hsr).1 hE.1
        rw [show 2 * α + (α - 2) = 3 * α - 2 by ring] at hres
        have huS_le : torusBesovNorm χ ϱ (2 * α) (uSharp (s + r)) ≤ B * r ^ (-(α / 2)) := by
          have hm := mul_le_mul_of_nonneg_right (hbd.2.2 _ hsr).2
            (Real.rpow_nonneg hsr.1.le (-(α / 2)))
          rw [mul_assoc, mul_comm (torusBesovNorm _ _ _ _), ← mul_assoc, ← Real.rpow_add hsr.1,
            add_neg_cancel, Real.rpow_zero, one_mul] at hm
          exact hm.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr.1 (by linarith [hs.1]) (by linarith)) hB)
        refine ⟨hres.2.1, hres.2.2.trans ?_⟩
        have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left huS_le hCres.le) bξ
          (torusBesovNorm_nonneg _ _ _ _)
          (mul_nonneg hCres.le (mul_nonneg hB (Real.rpow_nonneg hr.1.le _)))
        linarith
    rw [add_zero, show 1 - α / 2 - (0 : ℝ) / 2 = 1 - α / 2 by ring] at hB3_w
    have hB3_mem : MemTorusBesovHolder χ ϱ β₀
        (torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uSharp (s + r)) ξ) τ) :=
      hB3_w.1.mono (min_le_right _ _)
    have hB3_bd : ‖torusContinuousRep χ ϱ
          (torusDuhamelIntegral (fun r ↦ torusResonant χ ϱ (uSharp (s + r)) ξ) τ) y‖ ≤
        K3 * Cw3 * Cres * R * T₀ ^ θ * B * τ ^ (α / 2) := by
      have hrp := norm_torusContinuousRep_le (by linarith : 0 < 3 * α - 2) hB3_w.1 y
      have hτ_split : τ ^ (1 - α / 2) ≤ T₀ ^ θ * τ ^ (α / 2) := by
        rw [show 1 - α / 2 = (1 - α) + α / 2 by ring, Real.rpow_add hτ]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow hτ.le hτT₀ (by linarith)).trans hT₀_1a)
          (Real.rpow_nonneg hτ.le _)
      have h1 := hrp.trans (mul_le_mul_of_nonneg_left hB3_w.2 hK3.le)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hτ_split hCw3.le)
          (by positivity : 0 ≤ Cres * B * R)) hK3.le
      linarith
    -- Combine A + B1 + B2 + B3
    have hB_mem : MemTorusBesovHolder χ ϱ β₀
        (torusDuhamelIntegral (fun r ↦ pamRenormalizedProduct χ ϱ X ξ Ξ
          (u (s + r)) (u (s + r)) (uSharp (s + r))) τ) := by
      rw [hsh.2.2.2.2]; exact (hB1_mem.add hB2_mem).add hB3_mem
    rw [hadd_t, torusContinuousRep_add hβ₀ hA_mem hB_mem y, hsh.2.2.2.2,
      torusContinuousRep_add hβ₀ (hB1_mem.add hB2_mem) hB3_mem y,
      torusContinuousRep_add hβ₀ hB1_mem hB2_mem y]
    have htri4 : ∀ z₁ z₂ z₃ z₄ : ℂ, ‖z₁ + (z₂ + z₃ + z₄)‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ :=
      fun z₁ z₂ z₃ z₄ ↦ by
        have h1 := norm_add_le z₁ (z₂ + z₃ + z₄)
        have h2 := norm_add_le (z₂ + z₃) z₄
        have h3 := norm_add_le z₂ z₃
        linarith only [h1, h2, h3]
    refine (htri4 _ _ _ _).trans ?_
    have hpad : 0 ≤ (1 * torusBesovNorm χ ϱ α (u 0) + 1 * T₀ ^ θ * B) * τ ^ (α / 2) := by
      have := torusBesovNorm_nonneg χ ϱ α (u 0)
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hτ.le _)
    have hsum := add_le_add (add_le_add (add_le_add hA_bd hB1_bd) hB2_bd) hB3_bd
    refine hsum.trans ?_
    dsimp only [M_tot, C2_init, C2_con]
    linarith only [hpad]
  intro s hs t ht y
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hle s hs t ht hst y
  · have hLt := (hB1 hT₀ hT₀m hB hE bξ bX bΞ hr hbd t ht).1
    have hLs := (hB1 hT₀ hT₀m hB hE bξ bX bΞ hr hbd s hs).1
    rw [torusContinuousRep_sub hα0 hLt hLs y, norm_sub_rev,
      ← torusContinuousRep_sub hα0 hLs hLt y,
      show |t - s| = s - t by rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]]
    exact hle t ht s hs hts y

private theorem exists_pamPicardLinSharp_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T R : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T) (hR : 0 ≤ R) :
    ∃ C3_init C3_con : ℝ, 0 < C3_init ∧ 0 < C3_con ∧
      ∀ {T₀ B : ℝ}, 0 < T₀ → T₀ ≤ min T 1 → 0 ≤ B →
        ∀ {ξ Ξ : TorusDistribution 2}, IsPamEnhancedNoise χ ϱ α ξ Ξ →
          torusBesovNorm χ ϱ (α - 2) ξ ≤ R →
          torusBesovNorm χ ϱ α (torusBesselInv ξ) ≤ R →
          torusBesovNorm χ ϱ (2 * α - 2) Ξ ≤ R →
          ∀ {u uSharp : ℝ → TorusDistribution 2},
            IsPamRegPair χ ϱ α T₀ u uSharp →
            IsPamBoundedPair χ ϱ α T₀ B u uSharp →
              ∀ t ∈ Set.Ioc 0 T₀,
                MemTorusBesovHolder χ ϱ (2 * α) (pamPicardLinSharp χ ϱ ξ Ξ u uSharp t) ∧
                t ^ (α / 2) *
                    torusBesovNorm χ ϱ (2 * α) (pamPicardLinSharp χ ϱ ξ Ξ u uSharp t) ≤
                  C3_init * torusBesovNorm χ ϱ α (u 0) +
                    C3_con * T₀ ^ (min (α / 4) (1 - α)) * B := by
  have hα0 : 0 < α := by linarith
  obtain ⟨Ccomm, hCcomm, hComm⟩ := exists_duhamel_paraproduct_comm_const hLP hα0 hα_hi hT
  obtain ⟨Cg2, hCg2, hG2⟩ := exists_duhamel_schauder_gain2_const
  obtain ⟨Cw3, hCw3, hW3⟩ := exists_duhamel_schauder_weighted_const
    (γ := α / 2) (δ := 2 - α) (T := T) (by linarith) (by linarith) (by linarith) hT
  obtain ⟨Crem, hCrem, hRem⟩ := exists_pamRem₁_const hLP hα_lo hα_hi
  obtain ⟨Cres, hCres, hRes⟩ := exists_resonant_const hLP (α := 2 * α) (β := α - 2) (by linarith)
  let θ : ℝ := min (α / 4) (1 - α)
  let C3_init : ℝ := Ccomm * R + 1
  let C3_con : ℝ := 3 * Ccomm * R + 2 * Cg2 * Crem * (2 * R + R ^ 2) + Cw3 * Cres * R + 1
  have hC3_init : 0 < C3_init := by positivity
  have hC3_con : 0 < C3_con := by positivity
  refine ⟨C3_init, C3_con, hC3_init, hC3_con, ?_⟩
  intro T₀ B hT₀ hT₀m hB ξ Ξ hE bξ bX bΞ u uSharp hr hbd t ht
  have hT₀T : T₀ ≤ T := hT₀m.trans (min_le_left _ _)
  have hT₀1 : T₀ ≤ 1 := hT₀m.trans (min_le_right _ _)
  have htT : t ≤ T := ht.2.trans hT₀T
  have ht1 : t ≤ 1 := ht.2.trans hT₀1
  have hθ_le : θ ≤ α / 2 := (min_le_left _ _).trans (by linarith)
  have hT₀_pow : T₀ ^ (α / 2) ≤ T₀ ^ θ := Real.rpow_le_rpow_of_exponent_ge hT₀ hT₀1 hθ_le
  have ht_pow : t ^ (α / 2) ≤ T₀ ^ θ :=
    (Real.rpow_le_rpow ht.1.le ht.2 (by linarith)).trans hT₀_pow
  have ht_nn : 0 ≤ t ^ (α / 2) := Real.rpow_nonneg ht.1.le _
  have hT₀_θ_nn : 0 ≤ T₀ ^ θ := Real.rpow_nonneg hT₀.le _
  have hpcs := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₀ hB hB hE hr hbd.1 hbd.2.2
  have hht := hpcs.2.2.2.1 t ⟨ht.1.le, ht.2⟩
  have hsplit : pamPicardLinSharp χ ϱ ξ Ξ u uSharp t =
      (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t -
        torusParaproduct χ ϱ (u t) (torusBesselInv ξ)) +
      torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ (torusBesselInv ξ) ξ Ξ (u s)) t +
      torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t := by
    rw [pamPicardLinSharp_apply, hht.2.2.2.2, add_sub_right_comm, add_sub_right_comm]
  -- Piece 1: commutator `I(u ≺ ξ)(t) - u(t) ≺ X`
  have h1 := hComm ht.1 htT hB hB hE.1 hE.2.1
    (fun s hs ↦ hbd.1 s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs y ↦ by
      have hh := hbd.2.1 t ⟨ht.1.le, ht.2⟩ s ⟨hs.1, hs.2.trans ht.2⟩ y
      have habs : |s - t| = t - s := by rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      rwa [habs] at hh) hht.1
  have h1_bd : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t -
          torusParaproduct χ ϱ (u t) (torusBesselInv ξ)) ≤
      Ccomm * R * torusBesovNorm χ ϱ α (u 0) + 3 * Ccomm * R * T₀ ^ θ * B := by
    have h0 : torusBesovNorm χ ϱ α (u 0) * torusBesovNorm χ ϱ α (torusBesselInv ξ) ≤
        torusBesovNorm χ ϱ α (u 0) * R :=
      mul_le_mul_of_nonneg_left bX (torusBesovNorm_nonneg _ _ _ _)
    have h_in : (B + B) * torusBesovNorm χ ϱ α (torusBesselInv ξ) +
        B * torusBesovNorm χ ϱ (α - 2) ξ ≤ 3 * R * B := by
      have hm1 := mul_le_mul_of_nonneg_left bX (by linarith only [hB] : 0 ≤ B + B)
      have hm2 := mul_le_mul_of_nonneg_left bξ hB
      linarith only [hm1, hm2]
    have h_t : t ^ (α / 2) *
        ((B + B) * torusBesovNorm χ ϱ α (torusBesselInv ξ) +
          B * torusBesovNorm χ ϱ (α - 2) ξ) ≤
        T₀ ^ θ * (3 * R * B) :=
      mul_le_mul ht_pow h_in
        (add_nonneg (mul_nonneg (by linarith only [hB]) (torusBesovNorm_nonneg _ _ _ _))
          (mul_nonneg hB (torusBesovNorm_nonneg _ _ _ _))) hT₀_θ_nn
    have hcomb := mul_le_mul_of_nonneg_left (add_le_add h0 h_t) hCcomm.le
    exact (h1.2.trans hcomb).trans_eq (by ring)
  -- Piece 2: `I(pamRem₁(u))(t)` in `C^{2α}` via `hG2`
  have h2_g := hG2 hLP (2 * α - 2) ht.1.le (by positivity : 0 ≤ Crem * B * (2 * R + R ^ 2))
    hht.2.1 fun s hs ↦ by
      have hsC : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hrm := hRem hE.2.1 hE.1 hE.2.2 (hbd.1 s hsC).1
      exact ⟨hrm.1, pamRem₁_bound_of_radius hR hB hCrem.le bξ bX bΞ (hbd.1 s hsC).2 hrm.2⟩
  rw [show (2 * α - 2) + 2 = 2 * α by ring] at h2_g
  have h2_bd : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
        (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ (torusBesselInv ξ) ξ Ξ (u s)) t) ≤
      2 * Cg2 * Crem * (2 * R + R ^ 2) * T₀ ^ θ * B := by
    have hnn : 0 ≤ Crem * B * (2 * R + R ^ 2) := by positivity
    have hle2 : torusBesovNorm χ ϱ (2 * α)
          (torusDuhamelIntegral (fun s ↦ pamRem₁ χ ϱ (torusBesselInv ξ) ξ Ξ (u s)) t) ≤
        2 * Cg2 * (Crem * B * (2 * R + R ^ 2)) :=
      h2_g.2.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hCg2, ht1]) hnn)
    exact (mul_le_mul ht_pow hle2 (torusBesovNorm_nonneg _ _ _ _) hT₀_θ_nn).trans_eq (by ring)
  -- Piece 3: `I(uSharp ∘ ξ)(t)` in `C^{2α}` via `hW3` (`γ = α / 2, δ = 2 - α`)
  have h3_w := hW3 hLP (3 * α - 2) ht.1 htT (by positivity : 0 ≤ Cres * B * R)
    hht.2.2.1 fun s hs ↦ by
      have hsT : s ∈ Set.Ioc 0 T₀ := ⟨hs.1, hs.2.trans ht.2⟩
      have hres := hRes (hbd.2.2 s hsT).1 hE.1
      rw [show 2 * α + (α - 2) = 3 * α - 2 by ring] at hres
      have huS_le : torusBesovNorm χ ϱ (2 * α) (uSharp s) ≤ B * s ^ (-(α / 2)) := by
        have hm := mul_le_mul_of_nonneg_right (hbd.2.2 s hsT).2
          (Real.rpow_nonneg hs.1.le (-(α / 2)))
        rw [mul_assoc, mul_comm (torusBesovNorm _ _ _ _), ← mul_assoc, ← Real.rpow_add hs.1,
          add_neg_cancel, Real.rpow_zero, one_mul] at hm
        exact hm
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left huS_le hCres.le) bξ
        (torusBesovNorm_nonneg _ _ _ _)
        (mul_nonneg hCres.le (mul_nonneg hB (Real.rpow_nonneg hs.1.le _)))
      exact ⟨hres.2.1, hres.2.2.trans (hm1.trans_eq (by ring))⟩
  rw [show (3 * α - 2) + (2 - α) = 2 * α by ring,
    show 1 - α / 2 - (2 - α) / 2 = 0 by ring, Real.rpow_zero, mul_one] at h3_w
  have h3_bd : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
        (torusDuhamelIntegral (fun s ↦ torusResonant χ ϱ (uSharp s) ξ) t) ≤
      Cw3 * Cres * R * T₀ ^ θ * B :=
    (mul_le_mul ht_pow h3_w.2 (torusBesovNorm_nonneg _ _ _ _) hT₀_θ_nn).trans_eq (by ring)
  -- Combine all 3 pieces
  rw [hsplit]
  constructor
  · exact (h1.1.add h2_g.1).add h3_w.1
  · have htri1 := torusBesovNorm_add_le (2 * α) (h1.1.add h2_g.1) h3_w.1
    have htri2 := torusBesovNorm_add_le (2 * α) h1.1 h2_g.1
    have htri := htri1.trans (add_le_add htri2 le_rfl)
    have hmul := mul_le_mul_of_nonneg_left htri ht_nn
    rw [mul_add, mul_add] at hmul
    have hsum := hmul.trans (add_le_add (add_le_add h1_bd h2_bd) h3_bd)
    have hpad : 0 ≤ 1 * torusBesovNorm χ ϱ α (u 0) + 1 * T₀ ^ θ * B := by
      have := torusBesovNorm_nonneg χ ϱ α (u 0); positivity
    have hfin : (Ccomm * R * torusBesovNorm χ ϱ α (u 0) + 3 * Ccomm * R * T₀ ^ θ * B) +
          2 * Cg2 * Crem * (2 * R + R ^ 2) * T₀ ^ θ * B + Cw3 * Cres * R * T₀ ^ θ * B ≤
        C3_init * torusBesovNorm χ ϱ α (u 0) + C3_con * T₀ ^ θ * B := by
      dsimp only [C3_init, C3_con]
      linarith only [hpad]
    exact hsum.trans hfin

/-- **Universal GIP contraction bound for the linear Picard operator**:
for every noise radius $R \ge 0$, there exist $C_{\mathrm{init}}, C_{\mathrm{con}} > 0$ such that
on any $0 < T_0 \le \min(T, 1)$, if $(u, u^\sharp)$ is regular and $B$-bounded, then
$(\mathcal{L}(u, u^\sharp), \mathcal{L}^\sharp(u, u^\sharp))$ is regular and bounded by
$C_{\mathrm{init}}\|u(0)\|_{\mathcal{C}^\alpha} +
C_{\mathrm{con}} T_0^{\min(\alpha/4, 1-\alpha)} B$. -/
theorem exists_pamPicardLin_contraction_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T R : ℝ}
    (hα_lo : 2 / 3 < α) (hα_hi : α < 1) (hT : 0 < T) (hR : 0 ≤ R) :
    ∃ C_init C_con : ℝ, 0 < C_init ∧ 0 < C_con ∧
      ∀ {T₀ B : ℝ}, 0 < T₀ → T₀ ≤ min T 1 → 0 ≤ B →
        ∀ {ξ Ξ : TorusDistribution 2}, IsPamEnhancedNoise χ ϱ α ξ Ξ →
          torusBesovNorm χ ϱ (α - 2) ξ ≤ R →
          torusBesovNorm χ ϱ α (torusBesselInv ξ) ≤ R →
          torusBesovNorm χ ϱ (2 * α - 2) Ξ ≤ R →
          ∀ {u uSharp : ℝ → TorusDistribution 2},
            IsPamRegPair χ ϱ α T₀ u uSharp →
            IsPamBoundedPair χ ϱ α T₀ B u uSharp →
              IsPamBoundedPair χ ϱ α T₀
                (C_init * torusBesovNorm χ ϱ α (u 0) +
                  C_con * T₀ ^ (min (α / 4) (1 - α)) * B)
                (pamPicardLin χ ϱ ξ Ξ u uSharp) (pamPicardLinSharp χ ϱ ξ Ξ u uSharp) ∧
              IsPamRegPair χ ϱ α T₀
                (pamPicardLin χ ϱ ξ Ξ u uSharp) (pamPicardLinSharp χ ϱ ξ Ξ u uSharp) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨C1_i, C1_c, hC1_i, hC1_c, hB1⟩ :=
    exists_pamPicardLin_besov_const hLP hα_lo hα_hi hT hR
  obtain ⟨C2_i, C2_c, hC2_i, hC2_c, hB2⟩ :=
    exists_pamPicardLin_holder_const hLP hα_lo hα_hi hT hR
  obtain ⟨C3_i, C3_c, hC3_i, hC3_c, hB3⟩ :=
    exists_pamPicardLinSharp_const hLP hα_lo hα_hi hT hR
  obtain ⟨Cpα, hCpα, hParaα⟩ := exists_paraproduct_pos_const hLP hα0 α
  let C_init : ℝ := max (max C1_i C2_i) C3_i
  let C_con : ℝ := max (max C1_c C2_c) C3_c
  have hCi : 0 < C_init := lt_of_lt_of_le hC1_i ((le_max_left _ _).trans (le_max_left _ _))
  have hCc : 0 < C_con := lt_of_lt_of_le hC1_c ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C_init, C_con, hCi, hCc,
    fun {T₀ B} hT₀ hT₀m hB {ξ Ξ} hE bξ bX bΞ {u uSharp} hr hbd ↦ ?_⟩
  let θ : ℝ := min (α / 4) (1 - α)
  let B' : ℝ := C_init * torusBesovNorm χ ϱ α (u 0) + C_con * T₀ ^ θ * B
  have hT₀_θ_nn : 0 ≤ T₀ ^ θ := Real.rpow_nonneg hT₀.le θ
  have hu0_nn : 0 ≤ torusBesovNorm χ ϱ α (u 0) := torusBesovNorm_nonneg _ _ _ _
  have hB'_nn : 0 ≤ B' := by positivity
  have h1 := hB1 hT₀ hT₀m hB hE bξ bX bΞ hr hbd
  have h2 := hB2 hT₀ hT₀m hB hE bξ bX bΞ hr hbd
  have h3 := hB3 hT₀ hT₀m hB hE bξ bX bΞ hr hbd
  have hbd_out : IsPamBoundedPair χ ϱ α T₀ B'
      (pamPicardLin χ ϱ ξ Ξ u uSharp) (pamPicardLinSharp χ ϱ ξ Ξ u uSharp) := by
    refine ⟨fun t ht ↦ ⟨(h1 t ht).1, (h1 t ht).2.trans ?_⟩,
      fun s hs t ht y ↦ (h2 s hs t ht y).trans ?_,
      fun t ht ↦ ⟨(h3 t ht).1, (h3 t ht).2.trans ?_⟩⟩
    · exact add_le_add
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hu0_nn)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hT₀_θ_nn) hB)
    · refine mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hu0_nn)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hT₀_θ_nn) hB))
        (Real.rpow_nonneg (abs_nonneg _) _)
    · exact add_le_add
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hu0_nn)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hT₀_θ_nn) hB)
  have hpcs := pamPieces_cont_and_hasDuhamel hLP hα_lo hα_hi hT₀ hB hB hE hr hbd.1 hbd.2.2
  have hcont_uX : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T₀)
      (fun t ↦ torusParaproduct χ ϱ (u t) (torusBesselInv ξ)) := by
    refine ⟨fun t ht ↦ (hParaα (hr.1.1 t ht) hE.2.1).1, fun t₀ ht₀ ↦ ?_⟩
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
      (by simpa only [mul_zero] using
        ((hr.1.2 t₀ ht₀).const_mul (Cpα * torusBesovNorm χ ϱ α (torusBesselInv ξ))))
    dsimp only
    rw [← torusParaproduct_sub_left hLP (hr.1.1 t ht) (hr.1.1 t₀ ht₀) hE.2.1]
    have hp := (hParaα ((hr.1.1 t ht).sub (hr.1.1 t₀ ht₀)) hE.2.1).2
    linarith
  have hcont_sh_α : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T₀)
      (pamPicardLinSharp χ ϱ ξ Ξ u uSharp) := hpcs.2.2.2.2.2.sub hcont_uX
  exact ⟨hbd_out, hpcs.2.2.2.2.2,
    isContOnTorusBesov_mid_of_alpha_and_weighted hα_lo hα_hi hB'_nn hcont_sh_α hbd_out.2.2⟩

end ContractionEstimate

end ProbabilityTheory
