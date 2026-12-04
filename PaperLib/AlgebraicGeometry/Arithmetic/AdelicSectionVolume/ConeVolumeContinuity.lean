module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Instances.Rat
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cone Perturbation Bounds, Local Lipschitz Continuity, and Real Extension of Arithmetic Volume

This module establishes the convex-cone continuity theory of arithmetic volume functionals on
real vector spaces and finite-dimensional real Picard spaces (Moriwaki, *Continuity of volumes on
arithmetic varieties*, J. Algebraic Geom. 18 (2009), 407–457):

1. **Arithmetic Volume Functionals on Convex Cones** (`IsArithmeticVolumeFunctional`):
   nonnegative, positively $(d+1)$-homogeneous, $C$-monotone functionals on any real vector space
   $V$ ordered by a convex effective cone $C \subseteq V$.
2. **Moriwaki Cone Perturbation Bounds** (`moriwaki_perturbation_bounds`,
   `abs_vol_add_smul_sub_le`): bilateral perturbation bounds
   $(1 - |\varepsilon|/\delta)^{d+1} \mathrm{vol}(x) \le \mathrm{vol}(x + \varepsilon v) \le
   (1 + |\varepsilon|/\delta)^{d+1} \mathrm{vol}(x)$ and explicit directional Lipschitz estimates.
3. **Local Lipschitz Continuity on Normed Cones**
   (`lipschitzOnWith_closedBall_of_isArithmeticVolumeFunctional`, `continuousAt_of_mem_interior`,
   `continuousOn_interior`): any arithmetic volume functional on a seminormed real vector space is
   Lipschitz continuous on every closed ball strictly inside the effective cone $C$.
4. **Unique Continuous Extension from $\mathbb{Q}^k$ to $\mathbb{R}^k$**
   (`IsRationalArithmeticVolume`, `realVolExtension`, `realVolExtension_ratToReal`,
   `realVolExtension_homog`, `realVolExtension_mono`,
   `lipschitzOnWith_realVolExtension_closedBall`, `continuousOn_realVolExtension_interior`,
   `eq_realVolExtension_of_continuousOn`): unique locally Lipschitz continuous extension of
   rational arithmetic volume to the interior of the real effective cone.
-/

public section

open Filter Topology
open scoped NNReal

namespace PaperLib.AlgebraicGeometry.AdelicSectionVolume

/-! ### Section 1: Cone Perturbation Bounds and Local Lipschitz Continuity -/

section ConeContinuity

private lemma pow_one_add_sub_one_le (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) ^ (n + 1) - 1 ≤ ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n * u := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    have h1u : 1 + u ≤ 2 := by linarith
    have hpow_nonneg : 0 ≤ (1 + u) ^ (k + 1) - 1 := by
      have : (1 : ℝ) ≤ (1 + u) ^ (k + 1) := one_le_pow₀ (by linarith)
      linarith
    have hstep : (1 + u) ^ (k + 2) - 1 = (1 + u) * ((1 + u) ^ (k + 1) - 1) + u := by ring
    rw [hstep]
    have h2 : (1 + u) * ((1 + u) ^ (k + 1) - 1) ≤
        2 * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * u) :=
      mul_le_mul h1u ih hpow_nonneg (by positivity)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have hpow2 : 2 * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * u) =
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * u := by
      rw [pow_succ]; ring
    have hu_le : u ≤ (2 : ℝ) ^ (k + 1) * u := le_mul_of_one_le_left hu0 h3
    have hcast : ((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * u =
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * u + (2 : ℝ) ^ (k + 1) * u := by
      push_cast; ring
    linarith

private lemma one_sub_pow_one_sub_le (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - (1 - u) ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * u := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    have h1u0 : 0 ≤ 1 - u := by linarith
    have h1u1 : 1 - u ≤ 1 := by linarith
    have hpow_le : (1 - u) ^ (k + 1) ≤ 1 := pow_le_one₀ h1u0 h1u1
    have hstep : 1 - (1 - u) ^ (k + 2) = (1 - u) * (1 - (1 - u) ^ (k + 1)) + u := by ring
    rw [hstep]
    have h2 : (1 - u) * (1 - (1 - u) ^ (k + 1)) ≤ 1 * (((k + 1 : ℕ) : ℝ) * u) :=
      mul_le_mul h1u1 ih (by linarith) zero_le_one
    have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- Axiomatization of an arithmetic volume functional of relative dimension $d$ on a real vector
space $V$ ordered by a convex effective cone $C \subseteq V$: nonnegative, positively
$(d+1)$-homogeneous, and $C$-monotone. -/
structure IsArithmeticVolumeFunctional (d : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : ConvexCone ℝ V) (vol : V → ℝ) : Prop where
  /-- Nonnegativity of arithmetic volume. -/
  nonneg : ∀ x : V, 0 ≤ vol x
  /-- Positive $(d+1)$-homogeneity: $\mathrm{vol}(t x) = t^{d+1} \mathrm{vol}(x)$ for $t \ge 0$. -/
  homog : ∀ {t : ℝ}, 0 ≤ t → ∀ x : V, vol (t • x) = t ^ (d + 1) * vol x
  /-- Monotonicity with respect to the effective cone $C$. -/
  mono : ∀ {x y : V}, y - x ∈ C → vol x ≤ vol y

theorem IsArithmeticVolumeFunctional.vol_zero {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : ConvexCone ℝ V} {vol : V → ℝ} (hvol : IsArithmeticVolumeFunctional d C vol) :
    vol 0 = 0 := by
  have h := hvol.homog (le_refl (0 : ℝ)) (0 : V)
  simpa using h

/-- **Moriwaki Cone Perturbation Bounds**: if $x - \delta a \in C$ ($\delta > 0$) and
$a \pm v \in C$, then for all $|\varepsilon| \le \delta$,
$(1 - |\varepsilon|/\delta)^{d+1} \mathrm{vol}(x) \le \mathrm{vol}(x + \varepsilon v) \le
(1 + |\varepsilon|/\delta)^{d+1} \mathrm{vol}(x)$. -/
theorem moriwaki_perturbation_bounds {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : ConvexCone ℝ V} {vol : V → ℝ} (hvol : IsArithmeticVolumeFunctional d C vol)
    {x a v : V} {δ ε : ℝ} (hδ : 0 < δ) (hdom : x - δ • a ∈ C)
    (hplus : a + v ∈ C) (hminus : a - v ∈ C) (hε : |ε| ≤ δ) :
    (1 - |ε| / δ) ^ (d + 1) * vol x ≤ vol (x + ε • v) ∧
      vol (x + ε • v) ≤ (1 + |ε| / δ) ^ (d + 1) * vol x := by
  by_cases hε0 : ε = 0
  · subst hε0
    simp
  have habs_pos : 0 < |ε| := abs_pos.mpr hε0
  have hratio_pos : 0 < |ε| / δ := div_pos habs_pos hδ
  have hscale_x : (|ε| / δ) • x - |ε| • a ∈ C := by
    have h1 := C.smul_mem hratio_pos hdom
    have heq : (|ε| / δ) • (x - δ • a) = (|ε| / δ) • x - |ε| • a := by
      rw [smul_sub, smul_smul, div_mul_cancel₀ _ (ne_of_gt hδ)]
    rwa [← heq]
  have hdir_pos : |ε| • a + ε • v ∈ C := by
    rcases lt_or_gt_of_ne hε0 with hneg | hpos
    · have h1 := C.smul_mem habs_pos hminus
      have heq : |ε| • (a - v) = |ε| • a + ε • v := by
        rw [smul_sub, abs_of_neg hneg, neg_smul, neg_smul, sub_neg_eq_add]
      rwa [← heq]
    · have h1 := C.smul_mem habs_pos hplus
      have heq : |ε| • (a + v) = |ε| • a + ε • v := by
        rw [smul_add, abs_of_pos hpos]
      rwa [← heq]
  have hdir_neg : |ε| • a - ε • v ∈ C := by
    rcases lt_or_gt_of_ne hε0 with hneg | hpos
    · have h1 := C.smul_mem habs_pos hplus
      have heq : |ε| • (a + v) = |ε| • a - ε • v := by
        rw [smul_add, abs_of_neg hneg, neg_smul, neg_smul, sub_eq_add_neg]
      rwa [← heq]
    · have h1 := C.smul_mem habs_pos hminus
      have heq : |ε| • (a - v) = |ε| • a - ε • v := by
        rw [smul_sub, abs_of_pos hpos]
      rwa [← heq]
  constructor
  · have hdiff : (x + ε • v) - (1 - |ε| / δ) • x ∈ C := by
      have h1 := C.add_mem hscale_x hdir_pos
      have heq : ((|ε| / δ) • x - |ε| • a) + (|ε| • a + ε • v) =
          (x + ε • v) - (1 - |ε| / δ) • x := by
        rw [sub_smul, one_smul]
        abel
      rwa [← heq]
    have hnonneg : 0 ≤ 1 - |ε| / δ := sub_nonneg.mpr ((div_le_one hδ).mpr hε)
    rw [← hvol.homog hnonneg x]
    exact hvol.mono hdiff
  · have hdiff : (1 + |ε| / δ) • x - (x + ε • v) ∈ C := by
      have h1 := C.add_mem hscale_x hdir_neg
      have heq : ((|ε| / δ) • x - |ε| • a) + (|ε| • a - ε • v) =
          (1 + |ε| / δ) • x - (x + ε • v) := by
        rw [add_smul, one_smul]
        abel
      rwa [← heq]
    have hnonneg : 0 ≤ 1 + |ε| / δ := by positivity
    rw [← hvol.homog hnonneg x]
    exact hvol.mono hdiff

/-- Quantitative directional Lipschitz bound derived from `moriwaki_perturbation_bounds`:
$|\mathrm{vol}(x + \varepsilon v) - \mathrm{vol}(x)| \le
  \frac{(d+1) 2^d}{\delta} \mathrm{vol}(x) |\varepsilon|$ for $|\varepsilon| \le \delta$. -/
theorem abs_vol_add_smul_sub_le {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : ConvexCone ℝ V} {vol : V → ℝ} (hvol : IsArithmeticVolumeFunctional d C vol)
    {x a v : V} {δ ε : ℝ} (hδ : 0 < δ) (hdom : x - δ • a ∈ C)
    (hplus : a + v ∈ C) (hminus : a - v ∈ C) (hε : |ε| ≤ δ) :
    |vol (x + ε • v) - vol x| ≤ (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d / δ) * vol x * |ε| := by
  obtain ⟨hlo, hhi⟩ := moriwaki_perturbation_bounds hvol hδ hdom hplus hminus hε
  set u : ℝ := |ε| / δ
  have hu0 : 0 ≤ u := div_nonneg (abs_nonneg ε) (le_of_lt hδ)
  have hu1 : u ≤ 1 := (div_le_one hδ).mpr hε
  have hvol_nonneg : 0 ≤ vol x := hvol.nonneg x
  have hup : vol (x + ε • v) - vol x ≤ (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d / δ) * vol x * |ε| := by
    have : vol (x + ε • v) - vol x ≤ ((1 + u) ^ (d + 1) - 1) * vol x := by linarith
    have h2 : ((1 + u) ^ (d + 1) - 1) * vol x ≤
        (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * u) * vol x :=
      mul_le_mul_of_nonneg_right (pow_one_add_sub_one_le d hu0 hu1) hvol_nonneg
    have h3 : (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * u) * vol x =
        (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d / δ) * vol x * |ε| := by
      simp only [u]; ring
    linarith
  have hdown : -(vol (x + ε • v) - vol x) ≤
      (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d / δ) * vol x * |ε| := by
    have : vol x - vol (x + ε • v) ≤ (1 - (1 - u) ^ (d + 1)) * vol x := by linarith
    have h2 : (1 - (1 - u) ^ (d + 1)) * vol x ≤ (((d + 1 : ℕ) : ℝ) * u) * vol x :=
      mul_le_mul_of_nonneg_right (one_sub_pow_one_sub_le d hu0 hu1) hvol_nonneg
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have h3 : (((d + 1 : ℕ) : ℝ) * u) * vol x ≤
        (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * u) * vol x := by
      have hinner : ((d + 1 : ℕ) : ℝ) * u ≤ ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * u := by
        calc
          ((d + 1 : ℕ) : ℝ) * u = ((d + 1 : ℕ) : ℝ) * 1 * u := by ring
          _ ≤ ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * u :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h2pow (Nat.cast_nonneg _)) hu0
      exact mul_le_mul_of_nonneg_right hinner hvol_nonneg
    have h4 : (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * u) * vol x =
        (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d / δ) * vol x * |ε| := by
      simp only [u]; ring
    linarith
  exact abs_le.mpr ⟨by linarith, hup⟩

section NormedCone

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform upper bound on `vol` over `closedBall x₀ (r / 4)` when `ball x₀ r ⊆ C`. -/
theorem vol_le_on_closedBall {d : ℕ} {C : ConvexCone ℝ V} {vol : V → ℝ}
    (hvol : IsArithmeticVolumeFunctional d C vol) {x₀ : V} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (C : Set V)) {x : V} (hx : x ∈ Metric.closedBall x₀ (r / 4)) :
    vol x ≤ (2 : ℝ) ^ (d + 1) * vol x₀ := by
  have hmem : (2 : ℝ) • x₀ - x ∈ C := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : ((2 : ℝ) • x₀ - x) - x₀ = -(x - x₀) := by
      rw [two_smul]
      abel
    rw [hsub, norm_neg]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    linarith
  rw [← hvol.homog (by norm_num : (0 : ℝ) ≤ 2) x₀]
  exact hvol.mono hmem

/-- **Local Lipschitz Continuity Theorem on the Interior of the Effective Cone**: if
`ball x₀ r ⊆ C` with $r > 0$, then any arithmetic volume functional `vol` is Lipschitz continuous
on `closedBall x₀ (r / 4)` with explicit Lipschitz constant
$K = \frac{(d + 1) 2^{2d+2} \mathrm{vol}(x_0)}{r}$. -/
theorem lipschitzOnWith_closedBall_of_isArithmeticVolumeFunctional {d : ℕ} {C : ConvexCone ℝ V}
    {vol : V → ℝ} (hvol : IsArithmeticVolumeFunctional d C vol) {x₀ : V} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (C : Set V)) :
    LipschitzOnWith
      (Real.toNNReal ((((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * d + 2) * vol x₀) / r))
      vol (Metric.closedBall x₀ (r / 4)) := by
  set Kreal : ℝ := (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * d + 2) * vol x₀) / r with hKreal_def
  have hK_nonneg : 0 ≤ Kreal :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hvol.nonneg x₀))
      (le_of_lt hr)
  have hstep : ∀ x ∈ Metric.closedBall x₀ (r / 4), ∀ y ∈ Metric.closedBall x₀ (r / 4),
      vol y - vol x ≤ Kreal * dist y x := by
    intro x hx y hy
    by_cases hdist : dist y x = 0
    · have hdiff_mem : ∀ ε : ℝ, 0 < ε → (1 + ε) • x - y ∈ C := by
        intro ε hε
        have hu : x - ε⁻¹ • (y - x) ∈ C := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm]
          have hnorm : ‖(x - ε⁻¹ • (y - x)) - x₀‖ ≤ ‖x - x₀‖ + ‖ε⁻¹ • (y - x)‖ := by
            have heq : (x - ε⁻¹ • (y - x)) - x₀ = (x - x₀) - ε⁻¹ • (y - x) := by abel
            rw [heq]
            exact norm_sub_le _ _
          have hyx0 : ‖y - x‖ = 0 := by rwa [← dist_eq_norm]
          rw [norm_smul, hyx0, mul_zero, add_zero] at hnorm
          rw [Metric.mem_closedBall, dist_eq_norm] at hx
          linarith
        have h1 := C.smul_mem hε hu
        have heq : ε • (x - ε⁻¹ • (y - x)) = (1 + ε) • x - y := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt hε), one_smul, add_smul, one_smul]
          abel
        rwa [← heq]
      have hle_all : ∀ ε : ℝ, 0 < ε → vol y ≤ (1 + ε) ^ (d + 1) * vol x := by
        intro ε hε
        rw [← hvol.homog (by linarith) x]
        exact hvol.mono (hdiff_mem ε hε)
      have hvy_le : vol y ≤ vol x := by
        have hcont : Continuous (fun ε : ℝ ↦ (1 + ε) ^ (d + 1) * vol x) := by fun_prop
        have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        have ht : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (d + 1) * vol x)
            atTop (𝓝 (vol x)) := by
          simpa [Function.comp_def] using (hcont.tendsto 0).comp h0
        have hev : ∀ᶠ n : ℕ in atTop,
            vol y ≤ (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (d + 1) * vol x :=
          Filter.Eventually.of_forall fun n ↦ hle_all (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
        exact ge_of_tendsto ht hev
      rw [hdist, mul_zero]
      linarith
    · have hd_pos : 0 < dist y x := lt_of_le_of_ne dist_nonneg (Ne.symm hdist)
      have hd_le : dist y x ≤ r / 2 := by
        calc
          dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
          _ = dist y x₀ + dist x x₀ := by rw [dist_comm x₀ x]
          _ ≤ r / 4 + r / 4 := add_le_add hy hx
          _ = r / 2 := by ring
      set t : ℝ := 2 / r * dist y x with ht_def
      have ht_pos : 0 < t := mul_pos (div_pos two_pos hr) hd_pos
      have ht_le1 : t ≤ 1 := by
        rw [ht_def]
        have : 2 / r * dist y x ≤ 2 / r * (r / 2) :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
        have hr_ne : r ≠ 0 := ne_of_gt hr
        have hsimp : 2 / r * (r / 2) = 1 := by field_simp [hr_ne]
        linarith
      have hu_mem : x - t⁻¹ • (y - x) ∈ C := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have heq : (x - t⁻¹ • (y - x)) - x₀ = (x - x₀) - t⁻¹ • (y - x) := by abel
        rw [heq]
        have h1 : ‖(x - x₀) - t⁻¹ • (y - x)‖ ≤ ‖x - x₀‖ + ‖t⁻¹ • (y - x)‖ := norm_sub_le _ _
        have h2 : ‖t⁻¹ • (y - x)‖ = r / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), ← dist_eq_norm, ht_def]
          have hr_ne : r ≠ 0 := ne_of_gt hr
          field_simp [hr_ne, ne_of_gt hd_pos]
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        linarith
      have hdiff_mem : (1 + t) • x - y ∈ C := by
        have h1 := C.smul_mem ht_pos hu_mem
        have heq : t • (x - t⁻¹ • (y - x)) = (1 + t) • x - y := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul, add_smul, one_smul]
          abel
        rwa [← heq]
      have hvy_le : vol y ≤ (1 + t) ^ (d + 1) * vol x := by
        rw [← hvol.homog (by linarith) x]
        exact hvol.mono hdiff_mem
      have hvx_le : vol x ≤ (2 : ℝ) ^ (d + 1) * vol x₀ :=
        vol_le_on_closedBall hvol hr hball hx
      calc
        vol y - vol x ≤ ((1 + t) ^ (d + 1) - 1) * vol x := by linarith
        _ ≤ (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * t) * vol x :=
              mul_le_mul_of_nonneg_right (pow_one_add_sub_one_le d (le_of_lt ht_pos) ht_le1)
                (hvol.nonneg x)
        _ ≤ (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * t) * ((2 : ℝ) ^ (d + 1) * vol x₀) :=
              mul_le_mul_of_nonneg_left hvx_le (by positivity)
        _ = Kreal * dist y x := by
              rw [ht_def, hKreal_def]
              have hpow : (2 : ℝ) ^ (2 * d + 2) = (2 : ℝ) ^ d * 2 * (2 : ℝ) ^ (d + 1) := by
                rw [show 2 * d + 2 = d + 1 + (d + 1) by omega, pow_add, pow_succ]
              rw [hpow]
              ring
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.coe_toNNReal Kreal hK_nonneg, Real.dist_eq]
  have h1 := hstep y hy x hx
  have h2 := hstep x hx y hy
  rw [dist_comm y x] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Continuity of an arithmetic volume functional at every interior point of the effective cone. -/
theorem continuousAt_of_mem_interior {d : ℕ} {C : ConvexCone ℝ V} {vol : V → ℝ}
    (hvol : IsArithmeticVolumeFunctional d C vol) {x₀ : V}
    (hx₀ : x₀ ∈ interior (C : Set V)) :
    ContinuousAt vol x₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hballC : Metric.ball x₀ r ⊆ (C : Set V) := Set.Subset.trans hball interior_subset
  have hlip := lipschitzOnWith_closedBall_of_isArithmeticVolumeFunctional hvol hr hballC
  have hnhds : Metric.closedBall x₀ (r / 4) ∈ 𝓝 x₀ :=
    Metric.closedBall_mem_nhds x₀ (by positivity)
  exact hlip.continuousOn.continuousAt hnhds

/-- Continuity of an arithmetic volume functional on the entire interior of the effective cone. -/
theorem continuousOn_interior {d : ℕ} {C : ConvexCone ℝ V} {vol : V → ℝ}
    (hvol : IsArithmeticVolumeFunctional d C vol) :
    ContinuousOn vol (interior (C : Set V)) :=
  fun _ hx ↦ (continuousAt_of_mem_interior hvol hx).continuousWithinAt

end NormedCone

end ConeContinuity

/-! ### Section 2: Unique Continuous Extension from $\mathbb{Q}^k$ to the Real Big Cone -/

section RationalExtension

/-- Canonical coordinatewise embedding $\mathbb{Q}^k \hookrightarrow \mathbb{R}^k$. -/
def ratToReal (k : ℕ) : (Fin k → ℚ) → (Fin k → ℝ) :=
  fun q i ↦ (q i : ℝ)

@[simp]
theorem ratToReal_apply (k : ℕ) (q : Fin k → ℚ) (i : Fin k) :
    ratToReal k q i = (q i : ℝ) := by
  rfl

@[simp]
theorem ratToReal_zero (k : ℕ) : ratToReal k 0 = 0 := by
  ext i; simp [ratToReal]

@[simp]
theorem ratToReal_add (k : ℕ) (p q : Fin k → ℚ) :
    ratToReal k (p + q) = ratToReal k p + ratToReal k q := by
  ext i; simp [ratToReal]

@[simp]
theorem ratToReal_sub (k : ℕ) (p q : Fin k → ℚ) :
    ratToReal k (p - q) = ratToReal k p - ratToReal k q := by
  ext i; simp [ratToReal]

@[simp]
theorem ratToReal_smul (k : ℕ) (t : ℚ) (q : Fin k → ℚ) :
    ratToReal k (t • q) = (t : ℝ) • ratToReal k q := by
  ext i; simp [ratToReal]

theorem denseRange_ratToReal (k : ℕ) : DenseRange (ratToReal k) := by
  have h : ratToReal k = Pi.map (fun _ : Fin k ↦ (Rat.cast : ℚ → ℝ)) := by
    ext q i; rfl
  rw [h]
  exact DenseRange.piMap (fun _ ↦ Rat.denseRange_cast)

private lemma comap_ratToReal_nhds_neBot (k : ℕ) (x : Fin k → ℝ) :
    (Filter.comap (ratToReal k) (𝓝 x)).NeBot := by
  rw [Filter.comap_neBot_iff]
  intro t ht
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
  have hne : (Metric.ball x r ∩ Set.range (ratToReal k)).Nonempty :=
    (denseRange_ratToReal k).inter_open_nonempty (Metric.ball x r) Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self hr⟩
  obtain ⟨y, hy_ball, q, rfl⟩ := hne
  exact ⟨q, hball hy_ball⟩

/-- A rational arithmetic volume functional `volQ : (Fin k → ℚ) → ℝ` of relative dimension $d$
ordered by a real convex cone $C \subseteq \mathbb{R}^k$: nonnegative, positively
$(d+1)$-homogeneous over $\mathbb{Q}_{\ge 0}$, and $C$-monotone on rational points. -/
structure IsRationalArithmeticVolume (d k : ℕ) (C : ConvexCone ℝ (Fin k → ℝ))
    (volQ : (Fin k → ℚ) → ℝ) : Prop where
  /-- Nonnegativity on $\mathbb{Q}^k$. -/
  nonneg : ∀ q : Fin k → ℚ, 0 ≤ volQ q
  /-- Positive $(d+1)$-homogeneity for rational scalars $t \ge 0$. -/
  homog : ∀ {t : ℚ}, 0 ≤ t → ∀ q : Fin k → ℚ, volQ (t • q) = (t : ℝ) ^ (d + 1) * volQ q
  /-- Monotonicity with respect to $C$ on rational points. -/
  mono : ∀ {q₁ q₂ : Fin k → ℚ}, ratToReal k (q₂ - q₁) ∈ C → volQ q₁ ≤ volQ q₂

/-- Continuous extension of a rational volume functional `volQ : (Fin k → ℚ) → ℝ` to
$\mathbb{R}^k$ via the filter limit along rational approximations. -/
noncomputable def realVolExtension {k : ℕ} (volQ : (Fin k → ℚ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  limUnder (Filter.comap (ratToReal k) (𝓝 x)) volQ

theorem realVolExtension_def {k : ℕ} (volQ : (Fin k → ℚ) → ℝ) (x : Fin k → ℝ) :
    realVolExtension volQ x = limUnder (Filter.comap (ratToReal k) (𝓝 x)) volQ := by
  rfl

private lemma exists_rat_sup_norm (k : ℕ) (q : Fin k → ℚ) :
    ∃ s : ℚ, 0 ≤ s ∧ (s : ℝ) = ‖ratToReal k q‖ := by
  by_cases hk : Nonempty (Fin k)
  · obtain ⟨i₀⟩ := hk
    have hfin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    set s : ℚ := Finset.univ.sup' hfin (fun i : Fin k ↦ |q i|) with hs_def
    have hs0 : 0 ≤ s :=
      le_trans (abs_nonneg (q i₀)) (Finset.le_sup' (fun j : Fin k ↦ |q j|) (Finset.mem_univ i₀))
    refine ⟨s, hs0, ?_⟩
    apply le_antisymm
    · obtain ⟨j, _, hjeq⟩ := Finset.exists_mem_eq_sup' hfin (fun i : Fin k ↦ |q i|)
      have hcast : (s : ℝ) = |(q j : ℝ)| := by
        rw [hs_def, hjeq, Rat.cast_abs]
      rw [hcast, ← Real.norm_eq_abs, ← ratToReal_apply k q j]
      exact norm_le_pi_norm (ratToReal k q) j
    · rw [pi_norm_le_iff_of_nonneg (by exact_mod_cast hs0)]
      intro i
      rw [ratToReal_apply, Real.norm_eq_abs, ← Rat.cast_abs]
      exact_mod_cast Finset.le_sup' (fun j : Fin k ↦ |q j|) (Finset.mem_univ i)
  · have : IsEmpty (Fin k) := not_nonempty_iff.mp hk
    refine ⟨0, le_refl 0, ?_⟩
    have h0 : ratToReal k q = 0 := Subsingleton.elim _ _
    rw [Rat.cast_zero, h0, norm_zero]

/-- Quantitative Lipschitz estimate for a rational arithmetic volume functional on rational points
inside a ball strictly contained in the effective cone $C$. -/
theorem lipschitz_rat_on_ball {d k : ℕ} {C : ConvexCone ℝ (Fin k → ℝ)}
    {volQ : (Fin k → ℚ) → ℝ} (hvol : IsRationalArithmeticVolume d k C volQ)
    {x₀ : Fin k → ℝ} {r : ℝ} (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ (C : Set (Fin k → ℝ))) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ q₁ q₂ : Fin k → ℚ,
        ratToReal k q₁ ∈ Metric.closedBall x₀ (r / 8) →
        ratToReal k q₂ ∈ Metric.closedBall x₀ (r / 8) →
        |volQ q₂ - volQ q₁| ≤ K * dist (ratToReal k q₂) (ratToReal k q₁) := by
  obtain ⟨rQ, hrQ_lo, hrQ_hi⟩ := exists_rat_btwn (show r / 2 < r by linarith)
  have hrQ_pos : (0 : ℚ) < rQ := by exact_mod_cast lt_trans (by positivity : (0 : ℝ) < r / 2) hrQ_lo
  have hne : (Metric.ball x₀ (r / 8) ∩ Set.range (ratToReal k)).Nonempty :=
    (denseRange_ratToReal k).inter_open_nonempty _ Metric.isOpen_ball
      ⟨x₀, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨y₀, hy₀_ball, q₀, hq₀_eq⟩ := hne
  rw [← hq₀_eq] at hy₀_ball
  set K : ℝ := (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * d + 2) * volQ q₀) / (rQ : ℝ) with hK_def
  have hK_nonneg : 0 ≤ K :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hvol.nonneg q₀))
      (by exact_mod_cast le_of_lt hrQ_pos)
  refine ⟨K, hK_nonneg, ?_⟩
  have hstep : ∀ q₁ q₂ : Fin k → ℚ,
      ratToReal k q₁ ∈ Metric.closedBall x₀ (r / 8) →
      ratToReal k q₂ ∈ Metric.closedBall x₀ (r / 8) →
      volQ q₂ - volQ q₁ ≤ K * dist (ratToReal k q₂) (ratToReal k q₁) := by
    intro q₁ q₂ hq₁ hq₂
    by_cases heq : q₂ = q₁
    · subst heq; simp
    have hd_pos : 0 < dist (ratToReal k q₂) (ratToReal k q₁) := by
      rw [dist_pos]
      intro h
      apply heq
      ext i
      have hi := congrFun h i
      simp only [ratToReal_apply] at hi
      exact Rat.cast_injective hi
    have hq₁_bound : volQ q₁ ≤ (2 : ℝ) ^ (d + 1) * volQ q₀ := by
      have hmem : ratToReal k ((2 : ℚ) • q₀ - q₁) ∈ C := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, ratToReal_sub, ratToReal_smul]
        have heq2 : ((2 : ℚ) : ℝ) • ratToReal k q₀ - ratToReal k q₁ - x₀ =
            (2 : ℝ) • (ratToReal k q₀ - x₀) - (ratToReal k q₁ - x₀) := by
          norm_num; rw [two_smul, two_smul]; abel
        rw [heq2]
        have h1 : ‖(2 : ℝ) • (ratToReal k q₀ - x₀) - (ratToReal k q₁ - x₀)‖ ≤
            ‖(2 : ℝ) • (ratToReal k q₀ - x₀)‖ + ‖ratToReal k q₁ - x₀‖ := norm_sub_le _ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos] at h1
        rw [Metric.mem_ball, dist_eq_norm] at hy₀_ball
        rw [Metric.mem_closedBall, dist_eq_norm] at hq₁
        linarith
      have h2 := hvol.mono hmem
      rwa [hvol.homog (by norm_num : (0 : ℚ) ≤ 2) q₀, Rat.cast_ofNat] at h2
    obtain ⟨s, hs0, hs_eq⟩ := exists_rat_sup_norm k (q₂ - q₁)
    have hs_dist : (s : ℝ) = dist (ratToReal k q₂) (ratToReal k q₁) := by
      rw [hs_eq, ratToReal_sub, ← dist_eq_norm]
    have hs_pos : (0 : ℚ) < s := by exact_mod_cast (hs_dist.symm ▸ hd_pos)
    have hd_le : dist (ratToReal k q₂) (ratToReal k q₁) ≤ r / 4 := by
      calc
        dist (ratToReal k q₂) (ratToReal k q₁)
            ≤ dist (ratToReal k q₂) x₀ + dist x₀ (ratToReal k q₁) := dist_triangle _ _ _
        _ = dist (ratToReal k q₂) x₀ + dist (ratToReal k q₁) x₀ := by rw [dist_comm x₀]
        _ ≤ r / 8 + r / 8 := add_le_add hq₂ hq₁
        _ = r / 4 := by ring
    set t : ℚ := (2 / rQ) * s with ht_def
    have ht_pos : (0 : ℚ) < t := mul_pos (div_pos (by norm_num) hrQ_pos) hs_pos
    have ht_rpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    have ht_real : (t : ℝ) = 2 / (rQ : ℝ) * dist (ratToReal k q₂) (ratToReal k q₁) := by
      rw [ht_def, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, hs_dist]
    have ht_le1 : (t : ℝ) ≤ 1 := by
      rw [ht_real]
      have hrQ_rpos : (0 : ℝ) < (rQ : ℝ) := by exact_mod_cast hrQ_pos
      have h1 : 2 / (rQ : ℝ) * dist (ratToReal k q₂) (ratToReal k q₁) ≤
          2 / (rQ : ℝ) * (r / 4) :=
        mul_le_mul_of_nonneg_left hd_le (by positivity)
      have h2 : 2 / (rQ : ℝ) * (r / 4) = r / (2 * (rQ : ℝ)) := by
        field_simp [ne_of_gt hrQ_rpos]
        ring
      have h3 : r / (2 * (rQ : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    have hu_mem : ratToReal k (q₁ - t⁻¹ • (q₂ - q₁)) ∈ C := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, ratToReal_sub, ratToReal_smul, ratToReal_sub]
      have heq3 : ratToReal k q₁ - ((t⁻¹ : ℚ) : ℝ) • (ratToReal k q₂ - ratToReal k q₁) - x₀ =
          (ratToReal k q₁ - x₀) - (t : ℝ)⁻¹ • (ratToReal k q₂ - ratToReal k q₁) := by
        rw [Rat.cast_inv]; abel
      rw [heq3]
      have h1 : ‖(ratToReal k q₁ - x₀) - (t : ℝ)⁻¹ • (ratToReal k q₂ - ratToReal k q₁)‖ ≤
          ‖ratToReal k q₁ - x₀‖ + ‖(t : ℝ)⁻¹ • (ratToReal k q₂ - ratToReal k q₁)‖ :=
        norm_sub_le _ _
      have h2 : ‖(t : ℝ)⁻¹ • (ratToReal k q₂ - ratToReal k q₁)‖ = (rQ : ℝ) / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_rpos), ← dist_eq_norm, ht_real]
        have hrQ_ne : (rQ : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hrQ_pos
        field_simp [hrQ_ne, ne_of_gt hd_pos]
      rw [Metric.mem_closedBall, dist_eq_norm] at hq₁
      linarith
    have hdiff_mem : ratToReal k ((1 + t) • q₁ - q₂) ∈ C := by
      have h1 := C.smul_mem ht_rpos hu_mem
      have heq3 : (t : ℝ) • ratToReal k (q₁ - t⁻¹ • (q₂ - q₁)) =
          ratToReal k ((1 + t) • q₁ - q₂) := by
        rw [← ratToReal_smul]
        congr 1
        rw [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul, add_smul, one_smul]
        abel
      rwa [← heq3]
    have hv2_le : volQ q₂ ≤ (1 + (t : ℝ)) ^ (d + 1) * volQ q₁ := by
      have h1 := hvol.mono hdiff_mem
      rwa [hvol.homog (by exact_mod_cast (show (0 : ℝ) ≤ 1 + (t : ℝ) by linarith)) q₁,
        Rat.cast_add, Rat.cast_one] at h1
    calc
      volQ q₂ - volQ q₁ ≤ ((1 + (t : ℝ)) ^ (d + 1) - 1) * volQ q₁ := by linarith
      _ ≤ (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * (t : ℝ)) * volQ q₁ :=
            mul_le_mul_of_nonneg_right (pow_one_add_sub_one_le d (le_of_lt ht_rpos) ht_le1)
              (hvol.nonneg q₁)
      _ ≤ (((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d * (t : ℝ)) * ((2 : ℝ) ^ (d + 1) * volQ q₀) :=
            mul_le_mul_of_nonneg_left hq₁_bound (by positivity)
      _ = K * dist (ratToReal k q₂) (ratToReal k q₁) := by
            rw [ht_real, hK_def]
            have hpow : (2 : ℝ) ^ (2 * d + 2) = (2 : ℝ) ^ d * 2 * (2 : ℝ) ^ (d + 1) := by
              rw [show 2 * d + 2 = d + 1 + (d + 1) by omega, pow_add, pow_succ]
            rw [hpow]
            ring
  intro q₁ q₂ hq₁ hq₂
  have h1 := hstep q₁ q₂ hq₁ hq₂
  have h2 := hstep q₂ q₁ hq₂ hq₁
  rw [dist_comm (ratToReal k q₁) (ratToReal k q₂)] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Convergence of the rational volume `volQ` to `realVolExtension volQ x` along rational
approximations to any interior point $x \in \mathrm{int}(C)$. -/
theorem tendsto_volQ_realVolExtension {d k : ℕ} {C : ConvexCone ℝ (Fin k → ℝ)}
    {volQ : (Fin k → ℚ) → ℝ} (hvol : IsRationalArithmeticVolume d k C volQ)
    {x : Fin k → ℝ} (hx : x ∈ interior (C : Set (Fin k → ℝ))) :
    Tendsto volQ (Filter.comap (ratToReal k) (𝓝 x)) (𝓝 (realVolExtension volQ x)) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hballC : Metric.ball x r ⊆ (C : Set (Fin k → ℝ)) := Set.Subset.trans hball interior_subset
  obtain ⟨K, hK0, hlip⟩ := lipschitz_rat_on_ball hvol hr hballC
  have hne : (Filter.comap (ratToReal k) (𝓝 x)).NeBot := comap_ratToReal_nhds_neBot k x
  have hcauchy : Cauchy (Filter.map volQ (Filter.comap (ratToReal k) (𝓝 x))) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.NeBot.map hne _, fun ε hε ↦ ?_⟩
    set δ : ℝ := min (r / 8) (ε / (2 * (K + 1)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hε (by positivity))
    refine ⟨volQ '' (ratToReal k ⁻¹' Metric.closedBall x δ), ?_, ?_⟩
    · rw [Filter.mem_map]
      apply Filter.mem_of_superset (Filter.preimage_mem_comap (Metric.closedBall_mem_nhds x hδ_pos))
      intro q hq
      exact ⟨q, hq, rfl⟩
    · rintro y₁ ⟨q₁, hq₁, rfl⟩ y₂ ⟨q₂, hq₂, rfl⟩
      have hq₁' : ratToReal k q₁ ∈ Metric.closedBall x (r / 8) :=
        Metric.closedBall_subset_closedBall (min_le_left _ _) hq₁
      have hq₂' : ratToReal k q₂ ∈ Metric.closedBall x (r / 8) :=
        Metric.closedBall_subset_closedBall (min_le_left _ _) hq₂
      have hdist_le : dist (ratToReal k q₂) (ratToReal k q₁) ≤ 2 * δ := by
        calc
          dist (ratToReal k q₂) (ratToReal k q₁)
              ≤ dist (ratToReal k q₂) x + dist x (ratToReal k q₁) := dist_triangle _ _ _
          _ = dist (ratToReal k q₂) x + dist (ratToReal k q₁) x := by rw [dist_comm x]
          _ ≤ δ + δ := add_le_add hq₂ hq₁
          _ = 2 * δ := by ring
      rw [Real.dist_eq, abs_sub_comm]
      calc
        |volQ q₂ - volQ q₁|
            ≤ K * dist (ratToReal k q₂) (ratToReal k q₁) := hlip q₁ q₂ hq₁' hq₂'
        _ ≤ K * (2 * δ) := mul_le_mul_of_nonneg_left hdist_le hK0
        _ ≤ K * (2 * (ε / (2 * (K + 1)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two) hK0
        _ = (K / (K + 1)) * ε := by
              have hne' : K + 1 ≠ 0 := by linarith
              field_simp [hne']
        _ < 1 * ε := by
              apply mul_lt_mul_of_pos_right _ hε
              rw [div_lt_one (by linarith)]
              linarith
        _ = ε := one_mul ε
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  exact tendsto_nhds_limUnder ⟨L, hL⟩

/-- Agreement of `realVolExtension volQ` with `volQ` at every rational interior point of $C$. -/
theorem realVolExtension_ratToReal {d k : ℕ} {C : ConvexCone ℝ (Fin k → ℝ)}
    {volQ : (Fin k → ℚ) → ℝ} (hvol : IsRationalArithmeticVolume d k C volQ)
    {q : Fin k → ℚ} (hq : ratToReal k q ∈ interior (C : Set (Fin k → ℝ))) :
    realVolExtension volQ (ratToReal k q) = volQ q := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (ratToReal k q) hq
  have hballC : Metric.ball (ratToReal k q) r ⊆ (C : Set (Fin k → ℝ)) :=
    Set.Subset.trans hball interior_subset
  obtain ⟨K, hK0, hlip⟩ := lipschitz_rat_on_ball hvol hr hballC
  have hne : (Filter.comap (ratToReal k) (𝓝 (ratToReal k q))).NeBot :=
    comap_ratToReal_nhds_neBot k (ratToReal k q)
  have ht_q : Tendsto volQ (Filter.comap (ratToReal k) (𝓝 (ratToReal k q))) (𝓝 (volQ q)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := min (r / 8) (ε / (K + 1))
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hε (by positivity))
    apply Filter.mem_of_superset
      (Filter.preimage_mem_comap (Metric.closedBall_mem_nhds (ratToReal k q) hδ_pos))
    intro p hp
    have hp' : ratToReal k p ∈ Metric.closedBall (ratToReal k q) (r / 8) :=
      Metric.closedBall_subset_closedBall (min_le_left _ _) hp
    have hq' : ratToReal k q ∈ Metric.closedBall (ratToReal k q) (r / 8) :=
      Metric.mem_closedBall_self (by positivity)
    change dist (volQ p) (volQ q) < ε
    rw [Real.dist_eq]
    calc
      |volQ p - volQ q| ≤ K * dist (ratToReal k p) (ratToReal k q) := hlip q p hq' hp'
      _ ≤ K * δ := mul_le_mul_of_nonneg_left hp hK0
      _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK0
      _ = (K / (K + 1)) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hε
      _ = ε := one_mul ε
  exact tendsto_nhds_unique (tendsto_volQ_realVolExtension hvol hq) ht_q

/-- Nonnegativity of `realVolExtension volQ` on `interior C`. -/
theorem realVolExtension_nonneg {d k : ℕ} {C : ConvexCone ℝ (Fin k → ℝ)}
    {volQ : (Fin k → ℚ) → ℝ} (hvol : IsRationalArithmeticVolume d k C volQ)
    {x : Fin k → ℝ} (hx : x ∈ interior (C : Set (Fin k → ℝ))) :
    0 ≤ realVolExtension volQ x := by
  have _ : (Filter.comap (ratToReal k) (𝓝 x)).NeBot := comap_ratToReal_nhds_neBot k x
  exact ge_of_tendsto (tendsto_volQ_realVolExtension hvol hx)
    (Filter.Eventually.of_forall hvol.nonneg)

/-- Local Lipschitz continuity of `realVolExtension volQ` on `closedBall x₀ (r / 8)` whenever
`ball x₀ r ⊆ C`. -/
theorem lipschitzOnWith_realVolExtension_closedBall {d k : ℕ} {C : ConvexCone ℝ (Fin k → ℝ)}
    {volQ : (Fin k → ℚ) → ℝ} (hvol : IsRationalArithmeticVolume d k C volQ)
    {x₀ : Fin k → ℝ} {r : ℝ} (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ (C : Set (Fin k → ℝ))) :
    ∃ K : ℝ≥0, LipschitzOnWith K (realVolExtension volQ) (Metric.closedBall x₀ (r / 8)) := by
  obtain ⟨Kreal, hK0, hlip⟩ := lipschitz_rat_on_ball hvol hr hball
  refine ⟨Real.toNNReal Kreal, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.coe_toNNReal Kreal hK0, Real.dist_eq]
  have hx_int : x ∈ interior (C : Set (Fin k → ℝ)) := by
    have hsub : Metric.ball x₀ r ⊆ interior (C : Set (Fin k → ℝ)) :=
      interior_maximal hball Metric.isOpen_ball
    exact hsub (Metric.closedBall_subset_ball (by linarith) hx)
  have hy_int : y ∈ interior (C : Set (Fin k → ℝ)) := by
    have hsub : Metric.ball x₀ r ⊆ interior (C : Set (Fin k → ℝ)) :=
      interior_maximal hball Metric.isOpen_ball
    exact hsub (Metric.closedBall_subset_ball (by linarith) hy)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hx_tend := tendsto_volQ_realVolExtension hvol hx_int
  have hy_tend := tendsto_volQ_realVolExtension hvol hy_int
  rw [Metric.tendsto_nhds] at hx_tend hy_tend
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨Ux, hUx_nhds, hUx_sub⟩ := Filter.mem_comap.mp (hx_tend (ε / 3) hε3)
  obtain ⟨Uy, hUy_nhds, hUy_sub⟩ := Filter.mem_comap.mp (hy_tend (ε / 3) hε3)
  obtain ⟨δx, hδx_pos, hδx_sub⟩ := Metric.mem_nhds_iff.mp hUx_nhds
  obtain ⟨δy, hδy_pos, hδy_sub⟩ := Metric.mem_nhds_iff.mp hUy_nhds
  set η : ℝ := min (min δx δy) (ε / (6 * (Kreal + 1)))
  have hη_pos : 0 < η := lt_min (lt_min hδx_pos hδy_pos) (div_pos hε (by positivity))
  have hpick : ∀ z ∈ Metric.closedBall x₀ (r / 8),
      ∃ q : Fin k → ℚ,
        ratToReal k q ∈ Metric.ball z η ∧ ratToReal k q ∈ Metric.closedBall x₀ (r / 8) := by
    intro z hz
    set θ : ℝ := min (1 / 2) (η / (r + 1)) with hθ_def
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hη_pos (by positivity))
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set z' : Fin k → ℝ := x₀ + (1 - θ) • (z - x₀) with hz'_def
    have hz'_in1 : z' ∈ Metric.ball x₀ (r / 8) := by
      rw [Metric.mem_ball, dist_eq_norm, hz'_def, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have h1 : (1 - θ) * ‖z - x₀‖ ≤ (1 - θ) * (r / 8) :=
        mul_le_mul_of_nonneg_left hz (by linarith)
      nlinarith
    have hz'_in2 : z' ∈ Metric.ball z η := by
      rw [Metric.mem_ball, dist_eq_norm, hz'_def]
      have heq : x₀ + (1 - θ) • (z - x₀) - z = (-θ) • (z - x₀) := by
        rw [sub_smul, one_smul, neg_smul]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hθ_pos]
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have h1 : θ * ‖z - x₀‖ ≤ (η / (r + 1)) * (r / 8) :=
        mul_le_mul (min_le_right _ _) hz (norm_nonneg _) (by positivity)
      have h2 : (η / (r + 1)) * (r / 8) < η := by
        have hr1 : r + 1 ≠ 0 := by linarith
        have : r / (8 * (r + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        have hrew : (η / (r + 1)) * (r / 8) = η * (r / (8 * (r + 1))) := by
          field_simp [hr1]
        rw [hrew]
        calc
          η * (r / (8 * (r + 1))) < η * 1 := mul_lt_mul_of_pos_left this hη_pos
          _ = η := mul_one η
      linarith
    have hne := (denseRange_ratToReal k).inter_open_nonempty
      (Metric.ball z η ∩ Metric.ball x₀ (r / 8))
      (Metric.isOpen_ball.inter Metric.isOpen_ball)
      ⟨z', hz'_in2, hz'_in1⟩
    obtain ⟨w, ⟨hw1, hw2⟩, q, rfl⟩ := hne
    exact ⟨q, hw1, Metric.ball_subset_closedBall hw2⟩
  obtain ⟨qx, hqx_ball, hqx_cb⟩ := hpick x hx
  obtain ⟨qy, hqy_ball, hqy_cb⟩ := hpick y hy
  have hqx_val : |volQ qx - realVolExtension volQ x| < ε / 3 := by
    rw [← Real.dist_eq]
    exact hUx_sub (hδx_sub (Metric.ball_subset_ball
      (le_trans (min_le_left _ _) (min_le_left _ _)) hqx_ball))
  have hqy_val : |volQ qy - realVolExtension volQ y| < ε / 3 := by
    rw [← Real.dist_eq]
    exact hUy_sub (hδy_sub (Metric.ball_subset_ball
      (le_trans (min_le_left _ _) (min_le_right _ _)) hqy_ball))
  have hdist_q : dist (ratToReal k qx) (ratToReal k qy) ≤ dist x y + 2 * η := by
    have h1 := dist_triangle (ratToReal k qx) x (ratToReal k qy)
    have h2 := dist_triangle x y (ratToReal k qy)
    rw [Metric.mem_ball] at hqx_ball hqy_ball
    rw [dist_comm y (ratToReal k qy)] at h2
    linarith
  have hK2η : Kreal * (2 * η) ≤ ε / 3 := by
    have h1 : η ≤ ε / (6 * (Kreal + 1)) := min_le_right _ _
    have h2 : Kreal * (2 * η) ≤ Kreal * (2 * (ε / (6 * (Kreal + 1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 zero_le_two) hK0
    have h3 : Kreal * (2 * (ε / (6 * (Kreal + 1)))) = (Kreal / (Kreal + 1)) * (ε / 3) := by
      have hne : Kreal + 1 ≠ 0 := by linarith
      field_simp [hne]
      ring
    have h4 : (Kreal / (Kreal + 1)) * (ε / 3) ≤ 1 * (ε / 3) :=
      mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
    linarith
  have htri : |realVolExtension volQ x - realVolExtension volQ y| ≤
      |volQ qx - realVolExtension volQ x| + |volQ qx - volQ qy| +
        |volQ qy - realVolExtension volQ y| := by
    have heq : realVolExtension volQ x - realVolExtension volQ y =
        -(volQ qx - realVolExtension volQ x) + (volQ qx - volQ qy) +
          (volQ qy - realVolExtension volQ y) := by ring
    rw [heq]
    have h1 := abs_add_le
      (-(volQ qx - realVolExtension volQ x) + (volQ qx - volQ qy))
      (volQ qy - realVolExtension volQ y)
    have h2 := abs_add_le (-(volQ qx - realVolExtension volQ x)) (volQ qx - volQ qy)
    rw [abs_neg] at h2
    linarith
  have hlip_xy := hlip qy qx hqy_cb hqx_cb
  have hmul_le : Kreal * dist (ratToReal k qx) (ratToReal k qy) ≤
      Kreal * (dist x y + 2 * η) := mul_le_mul_of_nonneg_left hdist_q hK0
  linarith

/-- Continuity of `realVolExtension volQ` on the entire interior of the effective cone $C$. -/
theorem continuousOn_realVolExtension_interior {d k : ℕ} {C : ConvexCone ℝ (Fin k → ℝ)}
    {volQ : (Fin k → ℚ) → ℝ} (hvol : IsRationalArithmeticVolume d k C volQ) :
    ContinuousOn (realVolExtension volQ) (interior (C : Set (Fin k → ℝ))) := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hballC : Metric.ball x r ⊆ (C : Set (Fin k → ℝ)) := Set.Subset.trans hball interior_subset
  obtain ⟨K, hlip⟩ := lipschitzOnWith_realVolExtension_closedBall hvol hr hballC
  exact (hlip.continuousOn.continuousAt
    (Metric.closedBall_mem_nhds x (by positivity))).continuousWithinAt

/-- Positive $(d+1)$-homogeneity of `realVolExtension volQ` on the interior of $C$:
for every $x \in \mathrm{int}(C)$ and $t > 0$,
$\mathrm{realVolExtension}(t x) = t^{d+1} \mathrm{realVolExtension}(x)$. -/
theorem realVolExtension_homog {d k : ℕ} {C : ConvexCone ℝ (Fin k → ℝ)}
    {volQ : (Fin k → ℚ) → ℝ} (hvol : IsRationalArithmeticVolume d k C volQ)
    {x : Fin k → ℝ} (hx : x ∈ interior (C : Set (Fin k → ℝ))) {t : ℝ} (ht : 0 < t) :
    realVolExtension volQ (t • x) = t ^ (d + 1) * realVolExtension volQ x := by
  have htx : t • x ∈ interior (C : Set (Fin k → ℝ)) := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hball_t : Metric.ball (t • x) (t * r) ⊆ (C : Set (Fin k → ℝ)) := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hu : t⁻¹ • y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have heq : t⁻¹ • y - x = t⁻¹ • (y - t • x) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
        calc
          t⁻¹ * ‖y - t • x‖ < t⁻¹ * (t * r) := mul_lt_mul_of_pos_left hy (inv_pos.mpr ht)
          _ = r := by field_simp [ne_of_gt ht]
      have h1 := C.smul_mem ht (interior_subset (hball hu))
      rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul] at h1
    exact interior_maximal hball_t Metric.isOpen_ball (Metric.mem_ball_self (mul_pos ht hr))
  have ht_seq : ∃ tq : ℕ → ℚ, (∀ n, (0 : ℚ) < tq n) ∧
      Tendsto (fun n ↦ (tq n : ℝ)) atTop (𝓝 t) := by
    have hex : ∀ n : ℕ, ∃ q : ℚ, max (t / 2) (t - 1 / ((n + 1 : ℕ) : ℝ)) < (q : ℝ) ∧
        (q : ℝ) < t + 1 / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
      apply exists_rat_btwn
      apply max_lt
      · linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity]
      · linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity]
    choose tq htq_lo htq_hi using hex
    refine ⟨tq, fun n ↦ ?_, ?_⟩
    · have : (0 : ℝ) < (tq n : ℝ) :=
        lt_trans (by positivity : (0 : ℝ) < t / 2) (lt_of_le_of_lt (le_max_left _ _) (htq_lo n))
      exact_mod_cast this
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ ↦ t - 1 / ((n + 1 : ℕ) : ℝ))
        (h := fun n : ℕ ↦ t + 1 / ((n + 1 : ℕ) : ℝ)) ?_ ?_ ?_ ?_
      · have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using tendsto_const_nhds.sub h0
      · have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using tendsto_const_nhds.add h0
      · filter_upwards with n
        exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) (htq_lo n))
      · filter_upwards with n
        exact le_of_lt (htq_hi n)
  have hx_seq : ∃ q : ℕ → (Fin k → ℚ), Tendsto (fun n ↦ ratToReal k (q n)) atTop (𝓝 x) := by
    have hex : ∀ n : ℕ, ∃ q : Fin k → ℚ,
        ratToReal k q ∈ Metric.ball x (1 / ((n + 1 : ℕ) : ℝ)) := fun n ↦ by
      have hne := (denseRange_ratToReal k).inter_open_nonempty
        (Metric.ball x (1 / ((n + 1 : ℕ) : ℝ))) Metric.isOpen_ball
        ⟨x, Metric.mem_ball_self (by positivity)⟩
      obtain ⟨y, hy, q, rfl⟩ := hne
      exact ⟨q, hy⟩
    choose q hq using hex
    refine ⟨q, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : dist (ratToReal k (q n)) x < 1 / ((n + 1 : ℕ) : ℝ) := hq n
    have h2 : 1 / ((n + 1 : ℕ) : ℝ) < ε := by
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hn_pos]
      have hN' : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast; linarith
      have : 1 / ε < ((n + 1 : ℕ) : ℝ) := lt_trans hN hN'
      rwa [div_lt_iff₀ hε, mul_comm] at this
    exact lt_trans h1 h2
  obtain ⟨tq, htq_pos, htq_tend⟩ := ht_seq
  obtain ⟨q, hq_tend⟩ := hx_seq
  have hprod_tend : Tendsto (fun n ↦ ratToReal k (tq n • q n)) atTop (𝓝 (t • x)) := by
    have h1 := htq_tend.smul hq_tend
    simpa [ratToReal_smul] using h1
  have hL : Tendsto (fun n ↦ volQ (tq n • q n)) atTop (𝓝 (realVolExtension volQ (t • x))) :=
    (tendsto_volQ_realVolExtension hvol htx).comp (Filter.tendsto_comap_iff.mpr hprod_tend)
  have hR : Tendsto (fun n ↦ volQ (tq n • q n)) atTop
      (𝓝 (t ^ (d + 1) * realVolExtension volQ x)) := by
    have hvol_q : Tendsto (fun n ↦ volQ (q n)) atTop (𝓝 (realVolExtension volQ x)) :=
      (tendsto_volQ_realVolExtension hvol hx).comp (Filter.tendsto_comap_iff.mpr hq_tend)
    have hpow := (htq_tend.pow (d + 1)).mul hvol_q
    refine hpow.congr fun n ↦ ?_
    exact (hvol.homog (le_of_lt (htq_pos n)) (q n)).symm
  exact tendsto_nhds_unique hL hR

/-- Monotonicity of `realVolExtension volQ` on `interior C`: if $x, y \in \mathrm{int}(C)$ and
$y - x \in C$, then $\mathrm{realVolExtension}(x) \le \mathrm{realVolExtension}(y)$. -/
theorem realVolExtension_mono {d k : ℕ} {C : ConvexCone ℝ (Fin k → ℝ)}
    {volQ : (Fin k → ℚ) → ℝ} (hvol : IsRationalArithmeticVolume d k C volQ)
    {x y : Fin k → ℝ} (hx : x ∈ interior (C : Set (Fin k → ℝ)))
    (hy : y ∈ interior (C : Set (Fin k → ℝ))) (hdiff : y - x ∈ C) :
    realVolExtension volQ x ≤ realVolExtension volQ y := by
  have hstep : ∀ ε : ℝ, 0 < ε →
      realVolExtension volQ x ≤ (1 + ε) ^ (d + 1) * realVolExtension volQ y := by
    intro ε hε
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    have hballC : Metric.ball y r ⊆ (C : Set (Fin k → ℝ)) := Set.Subset.trans hball interior_subset
    have hdiff_int : (1 + ε) • y - x ∈ interior (C : Set (Fin k → ℝ)) := by
      have hsub : Metric.ball ((1 + ε) • y - x) (ε * r) ⊆ (C : Set (Fin k → ℝ)) := by
        intro z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        set w : Fin k → ℝ := y + ε⁻¹ • (z - ((1 + ε) • y - x)) with hw_def
        have hw_mem : w ∈ C := by
          apply hballC
          rw [Metric.mem_ball, dist_eq_norm, hw_def, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
          calc
            ε⁻¹ * ‖z - ((1 + ε) • y - x)‖ < ε⁻¹ * (ε * r) :=
              mul_lt_mul_of_pos_left hz (inv_pos.mpr hε)
            _ = r := by field_simp [ne_of_gt hε]
        have h1 := C.add_mem hdiff (C.smul_mem hε hw_mem)
        have heq : (y - x) + ε • w = z := by
          rw [hw_def, smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hε), one_smul, add_smul,
            one_smul]
          abel
        rwa [← heq]
      exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (mul_pos hε hr))
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hdiff_int
    have h1y_int : (1 + ε) • y ∈ interior (C : Set (Fin k → ℝ)) := by
      have hsub : Metric.ball ((1 + ε) • y) ((1 + ε) * r) ⊆ (C : Set (Fin k → ℝ)) := by
        intro z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hu : (1 + ε)⁻¹ • z ∈ Metric.ball y r := by
          rw [Metric.mem_ball, dist_eq_norm]
          have heq : (1 + ε)⁻¹ • z - y = (1 + ε)⁻¹ • (z - (1 + ε) • y) := by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
          rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
          calc
            (1 + ε)⁻¹ * ‖z - (1 + ε) • y‖ < (1 + ε)⁻¹ * ((1 + ε) * r) :=
              mul_lt_mul_of_pos_left hz (inv_pos.mpr (by linarith))
            _ = r := by field_simp [show 1 + ε ≠ 0 by linarith]
        have h1 := C.smul_mem (show 0 < 1 + ε by linarith) (hballC hu)
        rwa [smul_smul, mul_inv_cancel₀ (by linarith), one_smul] at h1
      exact interior_maximal hsub Metric.isOpen_ball
        (Metric.mem_ball_self (mul_pos (by linarith) hr))
    rw [← realVolExtension_homog hvol hy (by linarith)]
    apply le_of_forall_pos_le_add
    intro η hη
    have hx_tend := tendsto_volQ_realVolExtension hvol hx
    have h1y_tend := tendsto_volQ_realVolExtension hvol h1y_int
    rw [Metric.tendsto_nhds] at hx_tend h1y_tend
    obtain ⟨Ux, hUx_nhds, hUx_sub⟩ := Filter.mem_comap.mp (hx_tend (η / 2) (by positivity))
    obtain ⟨Uy, hUy_nhds, hUy_sub⟩ := Filter.mem_comap.mp (h1y_tend (η / 2) (by positivity))
    obtain ⟨δx, hδx_pos, hδx_sub⟩ := Metric.mem_nhds_iff.mp hUx_nhds
    obtain ⟨δy, hδy_pos, hδy_sub⟩ := Metric.mem_nhds_iff.mp hUy_nhds
    set δ : ℝ := min (min δx δy) (ρ / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min hδx_pos hδy_pos) (by positivity)
    have hne_x := (denseRange_ratToReal k).inter_open_nonempty
      (Metric.ball x δ) Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ_pos⟩
    have hne_y := (denseRange_ratToReal k).inter_open_nonempty
      (Metric.ball ((1 + ε) • y) δ) Metric.isOpen_ball ⟨(1 + ε) • y, Metric.mem_ball_self hδ_pos⟩
    obtain ⟨_, hqx_ball, qx, rfl⟩ := hne_x
    obtain ⟨_, hqy_ball, qy, rfl⟩ := hne_y
    have hqx_val : |volQ qx - realVolExtension volQ x| < η / 2 := by
      rw [← Real.dist_eq]
      exact hUx_sub (hδx_sub (Metric.ball_subset_ball
        (le_trans (min_le_left _ _) (min_le_left _ _)) hqx_ball))
    have hqy_val : |volQ qy - realVolExtension volQ ((1 + ε) • y)| < η / 2 := by
      rw [← Real.dist_eq]
      exact hUy_sub (hδy_sub (Metric.ball_subset_ball
        (le_trans (min_le_left _ _) (min_le_right _ _)) hqy_ball))
    have hq_diff : ratToReal k (qy - qx) ∈ C := by
      apply interior_subset
      apply hρ_ball
      rw [Metric.mem_ball, dist_eq_norm, ratToReal_sub]
      have heq : ratToReal k qy - ratToReal k qx - ((1 + ε) • y - x) =
          (ratToReal k qy - (1 + ε) • y) - (ratToReal k qx - x) := by abel
      rw [heq]
      have h1 := norm_sub_le (ratToReal k qy - (1 + ε) • y) (ratToReal k qx - x)
      rw [Metric.mem_ball, dist_eq_norm] at hqx_ball hqy_ball
      have hδ_le : δ ≤ ρ / 2 := min_le_right _ _
      linarith
    have hmono_q := hvol.mono hq_diff
    rw [abs_lt] at hqx_val hqy_val
    linarith
  have hcont : Continuous (fun ε : ℝ ↦ (1 + ε) ^ (d + 1) * realVolExtension volQ y) := by fun_prop
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R :=
      ℝ)).comp (tendsto_add_atTop_nat 1))
  have ht : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (d + 1) * realVolExtension volQ y)
      atTop (𝓝 (realVolExtension volQ y)) := by
    simpa [Function.comp_def] using (hcont.tendsto 0).comp h0
  exact ge_of_tendsto ht
    (Filter.Eventually.of_forall fun n ↦ hstep (1 / ((n + 1 : ℕ) : ℝ)) (by positivity))

/-- **Uniqueness of Continuous Extension**: any function $f : \mathbb{R}^k \to \mathbb{R}$
continuous on $\mathrm{int}(C)$ that agrees with `volQ` on all rational points in $\mathrm{int}(C)$
coincides with `realVolExtension volQ` on all of $\mathrm{int}(C)$. -/
theorem eq_realVolExtension_of_continuousOn {d k : ℕ} {C : ConvexCone ℝ (Fin k → ℝ)}
    {volQ : (Fin k → ℚ) → ℝ} (hvol : IsRationalArithmeticVolume d k C volQ)
    {f : (Fin k → ℝ) → ℝ} (hf_cont : ContinuousOn f (interior (C : Set (Fin k → ℝ))))
    (hf_eq : ∀ q : Fin k → ℚ, ratToReal k q ∈ interior (C : Set (Fin k → ℝ)) →
      f (ratToReal k q) = volQ q)
    {x : Fin k → ℝ} (hx : x ∈ interior (C : Set (Fin k → ℝ))) :
    f x = realVolExtension volQ x := by
  have _ : (Filter.comap (ratToReal k) (𝓝 x)).NeBot := comap_ratToReal_nhds_neBot k x
  have hf_at : ContinuousAt f x := hf_cont.continuousAt (isOpen_interior.mem_nhds hx)
  have hf_tend : Tendsto (fun q : Fin k → ℚ ↦ f (ratToReal k q))
      (Filter.comap (ratToReal k) (𝓝 x)) (𝓝 (f x)) :=
    hf_at.tendsto.comp Filter.tendsto_comap
  have hcongr : (fun q : Fin k → ℚ ↦ f (ratToReal k q)) =ᶠ[Filter.comap (ratToReal k) (𝓝 x)]
      volQ := by
    apply Filter.mem_of_superset (Filter.preimage_mem_comap (isOpen_interior.mem_nhds hx))
    intro q hq
    exact hf_eq q hq
  exact tendsto_nhds_unique (hf_tend.congr' hcongr) (tendsto_volQ_realVolExtension hvol hx)

end RationalExtension

/-! ### Non-Degenerate Witness for `IsArithmeticVolumeFunctional` -/

section NonDegenerateWitness

/-- The closed positive quadrant cone $\{x \in \mathbb{R}^2 : x_0 \ge 0 \wedge x_1 \ge 0\}$. -/
def posQuadrantCone : ConvexCone ℝ (Fin 2 → ℝ) where
  carrier := {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}
  smul_mem' _ hc _ hx := ⟨mul_nonneg (le_of_lt hc) hx.1, mul_nonneg (le_of_lt hc) hx.2⟩
  add_mem' _ hx _ hy := ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2 hy.2⟩

@[simp, grind =]
theorem mem_posQuadrantCone_iff (x : Fin 2 → ℝ) :
    x ∈ posQuadrantCone ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by rfl

/-- The point $(1, 1)$ lies in the interior of `posQuadrantCone`. -/
theorem unitVec_mem_interior_posQuadrantCone :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ interior (posQuadrantCone : Set (Fin 2 → ℝ)) := by
  have hsub : Metric.ball (fun _ : Fin 2 ↦ (1 : ℝ)) (1 / 2 : ℝ) ⊆
      (posQuadrantCone : Set (Fin 2 → ℝ)) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h0 : ‖y 0 - 1‖ < 1 / 2 := lt_of_le_of_lt (norm_le_pi_norm (y - fun _ ↦ 1) 0) hy
    have h1 : ‖y 1 - 1‖ < 1 / 2 := lt_of_le_of_lt (norm_le_pi_norm (y - fun _ ↦ 1) 1) hy
    rw [Real.norm_eq_abs, abs_lt] at h0 h1
    exact ⟨by linarith, by linarith⟩
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))

/-- Concrete non-degenerate witness for `IsArithmeticVolumeFunctional`: the Weil volume functional
$(x_0, x_1) \mapsto 2 \max(x_0, 0) \max(x_1, 0)$ in relative dimension $d = 1$ on
`posQuadrantCone`. -/
theorem isArithmeticVolumeFunctional_posQuadrantWitness :
    IsArithmeticVolumeFunctional 1 posQuadrantCone
      (fun x : Fin 2 → ℝ ↦ 2 * max (x 0) 0 * max (x 1) 0) where
  nonneg x := by positivity
  homog {t} ht x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show max (t * x 0) 0 = t * max (x 0) 0 by
          simpa [mul_zero] using (mul_max_of_nonneg (x 0) 0 ht).symm,
        show max (t * x 1) 0 = t * max (x 1) 0 by
          simpa [mul_zero] using (mul_max_of_nonneg (x 1) 0 ht).symm]
    ring
  mono {x y} hxy := by
    have h0 : x 0 ≤ y 0 := sub_nonneg.mp hxy.1
    have h1 : x 1 ≤ y 1 := sub_nonneg.mp hxy.2
    have hm0 : max (x 0) 0 ≤ max (y 0) 0 := max_le_max_right 0 h0
    have hm1 : max (x 1) 0 ≤ max (y 1) 0 := max_le_max_right 0 h1
    gcongr

/-- Strict positivity of the quadrant volume functional at the interior point $(1, 1)$. -/
theorem posQuadrantWitness_unitVec_pos :
    0 < (fun x : Fin 2 → ℝ ↦ 2 * max (x 0) 0 * max (x 1) 0) (fun _ ↦ 1) := by
  norm_num

end NonDegenerateWitness

end PaperLib.AlgebraicGeometry.AdelicSectionVolume
