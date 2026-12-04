/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.MetricCone

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Polar Development of Euclidean Metric Cones and Flat Cylinder Rolling

This module develops the universal-cover polar developing map of punctured $2$-dimensional
Euclidean metric cones `Metric.MetricCone (AddCircle α)` into the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`, together with sharp non-overlap criteria and flat-cylinder rolling
local isometries. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Polar covering and planar developing maps**:
   - `PaperLib.Metric.conePolarProj α`: polar covering map
     $(\theta, r) \mapsto \mathrm{ray}([\theta], r)$ from $\mathbb{R} \times (0, \infty)$ onto the
     punctured cone of angle $\alpha$.
   - `PaperLib.Metric.conePolarDevelop`: planar polar map
     $(\theta, r) \mapsto (r \cos\theta, r \sin\theta)$, with exact norm identity, continuity,
     fiber characterizations modulo $2\pi\mathbb{Z}$ and $\alpha\mathbb{Z}$, and local isometry
     compatibility `PaperLib.Metric.dist_conePolarDevelop_eq_dist_conePolarProj`.
2. **Sharp non-overlap criteria for cone developments**:
   - `PaperLib.Metric.conePolarDevelop_injOn_of_ceil_mul_le_two_pi`: any open lifted domain
     $U \subseteq \mathbb{R} \times (0, \infty)$ of angular oscillation $\le \phi_{\max}$ with
     $\lceil \phi_{\max} / \alpha \rceil \alpha \le 2\pi$ ($\alpha > 0$) develops injectively into
     $\mathbb{R}^2$.
   - `PaperLib.Metric.conePolarDevelop_injOn_of_dvd_two_pi`: when $m \alpha = 2\pi$ for a positive
     integer $m \ge 1$, every domain $S \subseteq \mathbb{R} \times (0, \infty)$ embedding
     injectively into the cone develops injectively into $\mathbb{R}^2$, regardless of spiral
     winding count.
   - `PaperLib.Metric.exists_open_conePolarInjOn_not_developInjOn`: explicit open spiral band on
     the cone of angle $3\pi / 2$ ($2 \cdot (3\pi / 2) = 3\pi > 2\pi$) embedding injectively on
     the cone while self-overlapping under `PaperLib.Metric.conePolarDevelop`.
3. **Flat cylinder rolling**:
   - `PaperLib.Metric.cylinderRollProj`: universal-cover rolling projection from
     `EuclideanSpace ℝ (Fin 2)` onto `WithLp 2 (AddCircle L × ℝ)`, proving continuity,
     surjectivity, and exact Euclidean distance preservation whenever $|x_0 - y_0| \le L / 2$
     (in particular on balls of radius $L / 4$).

## Main definitions

- `PaperLib.Metric.conePolarProj`: polar covering projection from $\mathbb{R} \times (0, \infty)$
  onto `Metric.MetricCone (AddCircle α)`.
- `PaperLib.Metric.conePolarDevelop`: planar polar developing map
  $(\theta, r) \mapsto (r \cos \theta, r \sin \theta)$.
- `PaperLib.Metric.cylinderRollProj`: flat-cylinder universal-cover rolling projection onto
  `WithLp 2 (AddCircle L × ℝ)`.

## Main results

- `PaperLib.Metric.norm_conePolarDevelop`, `PaperLib.Metric.continuous_conePolarDevelop`,
  `PaperLib.Metric.conePolarDevelop_eq_iff`, `PaperLib.Metric.conePolarProj_eq_iff`,
  `PaperLib.Metric.dist_conePolarDevelop_eq_dist_conePolarProj`: radial norm, continuity, fiber
  characterizations, and local isometry compatibility.
- `PaperLib.Metric.conePolarDevelop_injOn_of_ceil_mul_le_two_pi`,
  `PaperLib.Metric.conePolarDevelop_injOn_of_dvd_two_pi`,
  `PaperLib.Metric.exists_open_conePolarInjOn_not_developInjOn`: sharp non-overlap criteria and
  spiral overlap counterexample at $\alpha = 3\pi / 2$.
- `PaperLib.Metric.continuous_cylinderRollProj`, `PaperLib.Metric.surjective_cylinderRollProj`,
  `PaperLib.Metric.dist_cylinderRollProj_eq_of_le_half`: continuity, surjectivity, and local
  isometry of flat-cylinder rolling.

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften **319**, Springer-Verlag, Berlin (1999), Chapter I.5,
  ISBN 978-3-540-64324-1, doi:10.1007/978-3-662-12494-9.
* D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics **33**, American Mathematical Society, Providence, RI (2001), Chapter 3.6,
  ISBN 978-0-8218-2129-9, doi:10.1090/gsm/033.
-/

public section

open Set Topology

namespace PaperLib.Metric

open _root_.Metric

/-! ### 1. Polar Universal Cover and Planar Developing Map -/

section PolarMaps

/-- Polar covering map $(\theta, r) \mapsto \mathrm{ray}([\theta], r)$ from the universal polar
half-plane $\mathbb{R} \times (0, \infty)$ into `Metric.MetricCone (AddCircle α)`. -/
@[expose]
def conePolarProj (α : ℝ) (z : ℝ × Ioi (0 : ℝ)) : MetricCone (AddCircle α) :=
  .ray (z.1 : AddCircle α) z.2.1 (mem_Ioi.mp z.2.2)

/-- Definitional formula for `PaperLib.Metric.conePolarProj`. -/
theorem conePolarProj_def (α : ℝ) (z : ℝ × Ioi (0 : ℝ)) :
    conePolarProj α z = .ray (z.1 : AddCircle α) z.2.1 (mem_Ioi.mp z.2.2) := by
  rfl

/-- The radial coordinate of `PaperLib.Metric.conePolarProj α z` equals `z.2.1`. -/
@[simp, grind =]
theorem rad_conePolarProj (α : ℝ) (z : ℝ × Ioi (0 : ℝ)) :
    (conePolarProj α z).rad = z.2.1 := by
  rfl

/-- `PaperLib.Metric.conePolarProj α z` never equals the cone vertex. -/
@[simp]
theorem conePolarProj_ne_vertex (α : ℝ) (z : ℝ × Ioi (0 : ℝ)) :
    conePolarProj α z ≠ .vertex :=
  MetricCone.ray_ne_vertex _ _ _

/-- Euclidean planar polar developing map $(\theta, r) \mapsto (r \cos\theta, r \sin\theta)$ on
$\mathbb{R} \times (0, \infty)$. -/
@[expose]
noncomputable def conePolarDevelop (z : ℝ × Ioi (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.2.1 * Real.cos z.1, z.2.1 * Real.sin z.1]

/-- Definitional formula for `PaperLib.Metric.conePolarDevelop`. -/
theorem conePolarDevelop_def (z : ℝ × Ioi (0 : ℝ)) :
    conePolarDevelop z = WithLp.toLp 2 ![z.2.1 * Real.cos z.1, z.2.1 * Real.sin z.1] := by
  rfl

/-- First Euclidean coordinate of `PaperLib.Metric.conePolarDevelop z`. -/
@[simp, grind =]
theorem conePolarDevelop_apply_zero (z : ℝ × Ioi (0 : ℝ)) :
    conePolarDevelop z 0 = z.2.1 * Real.cos z.1 := by
  rfl

/-- Second Euclidean coordinate of `PaperLib.Metric.conePolarDevelop z`. -/
@[simp, grind =]
theorem conePolarDevelop_apply_one (z : ℝ × Ioi (0 : ℝ)) :
    conePolarDevelop z 1 = z.2.1 * Real.sin z.1 := by
  rfl

/-- `PaperLib.Metric.conePolarDevelop` preserves radial norm: `‖conePolarDevelop (θ, r)‖ = r`. -/
@[simp, grind =]
theorem norm_conePolarDevelop (z : ℝ × Ioi (0 : ℝ)) :
    ‖conePolarDevelop z‖ = z.2.1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [conePolarDevelop_apply_zero, conePolarDevelop_apply_one, Real.norm_eq_abs, sq_abs]
  have hsq : (z.2.1 * Real.cos z.1) ^ 2 + (z.2.1 * Real.sin z.1) ^ 2 = z.2.1 ^ 2 := by
    linear_combination z.2.1 ^ 2 * Real.sin_sq_add_cos_sq z.1
  rw [hsq, Real.sqrt_sq (mem_Ioi.mp z.2.2).le]

/-- Continuity of the planar polar developing map `PaperLib.Metric.conePolarDevelop`. -/
@[fun_prop]
theorem continuous_conePolarDevelop : Continuous conePolarDevelop := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (continuous_subtype_val.comp continuous_snd).mul
      (Real.continuous_cos.comp continuous_fst)
  · exact (continuous_subtype_val.comp continuous_snd).mul
      (Real.continuous_sin.comp continuous_fst)

/-- Exact fiber characterization for `PaperLib.Metric.conePolarDevelop`: two polar points have
equal planar developments if and only if they have the same radius and their angles differ by an
integer multiple of $2\pi$. -/
theorem conePolarDevelop_eq_iff {z₁ z₂ : ℝ × Ioi (0 : ℝ)} :
    conePolarDevelop z₁ = conePolarDevelop z₂ ↔
      z₁.2 = z₂.2 ∧ ∃ m : ℤ, z₁.1 - z₂.1 = m * (2 * Real.pi) := by
  constructor
  · intro h
    have hr_val : z₁.2.1 = z₂.2.1 := by
      simpa only [norm_conePolarDevelop] using congrArg norm h
    have hr : z₁.2 = z₂.2 := Subtype.ext hr_val
    have hc0 : z₁.2.1 * Real.cos z₁.1 = z₂.2.1 * Real.cos z₂.1 := by
      simpa only [conePolarDevelop_apply_zero] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hs0 : z₁.2.1 * Real.sin z₁.1 = z₂.2.1 * Real.sin z₂.1 := by
      simpa only [conePolarDevelop_apply_one] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [← hr_val] at hc0 hs0
    have hpos : 0 < z₁.2.1 := mem_Ioi.mp z₁.2.2
    have hcos : Real.cos z₁.1 = Real.cos z₂.1 := mul_left_cancel₀ hpos.ne' hc0
    have hsin : Real.sin z₁.1 = Real.sin z₂.1 := mul_left_cancel₀ hpos.ne' hs0
    have hexp : Complex.exp (z₁.1 * Complex.I) = Complex.exp (z₂.1 * Complex.I) := by
      apply Complex.ext
      · simpa [Complex.exp_ofReal_mul_I_re] using hcos
      · simpa [Complex.exp_ofReal_mul_I_im] using hsin
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him : z₁.1 = z₂.1 + m * (2 * Real.pi) := by
      have him0 := congrArg Complex.im hm
      simpa [Complex.add_im, Complex.mul_im] using him0
    exact ⟨hr, m, by linarith⟩
  · rintro ⟨hr, m, hm⟩
    have hθ : z₁.1 = z₂.1 + m * (2 * Real.pi) := by linarith
    ext i
    fin_cases i
    · simp [hr, hθ, Real.cos_add_int_mul_two_pi]
    · simp [hr, hθ, Real.sin_add_int_mul_two_pi]

/-- Exact fiber characterization for `PaperLib.Metric.conePolarProj α`: two polar points map to the
same cone point if and only if they have the same radius and their angles differ by an integer
multiple of $\alpha$. -/
theorem conePolarProj_eq_iff {α : ℝ} {z₁ z₂ : ℝ × Ioi (0 : ℝ)} :
    conePolarProj α z₁ = conePolarProj α z₂ ↔
      z₁.2 = z₂.2 ∧ ∃ k : ℤ, z₁.1 - z₂.1 = k * α := by
  rw [conePolarProj_def, conePolarProj_def, MetricCone.ray_inj]
  constructor
  · rintro ⟨hdir, hrad⟩
    have hsub : ((z₁.1 - z₂.1 : ℝ) : AddCircle α) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact hdir
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq_zero_iff (z₁.1 - z₂.1)).mp hsub)
    rw [zsmul_eq_mul] at hk
    exact ⟨Subtype.ext hrad, k, hk.symm⟩
  · rintro ⟨hrad, k, hk⟩
    refine ⟨?_, congrArg Subtype.val hrad⟩
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨k, by rw [zsmul_eq_mul]; exact hk.symm⟩

/-- **Local isometry compatibility between `conePolarDevelop` and `conePolarProj α`**: for
$\alpha > 0$, whenever $|z_1.1 - z_2.1| \le \min(\alpha / 2, \pi)$, the planar Euclidean distance
between `conePolarDevelop z₁` and `conePolarDevelop z₂` equals the intrinsic cone distance between
`conePolarProj α z₁` and `conePolarProj α z₂`. -/
theorem dist_conePolarDevelop_eq_dist_conePolarProj {α : ℝ} (hα : 0 < α)
    {z₁ z₂ : ℝ × Ioi (0 : ℝ)} (hθ : |z₁.1 - z₂.1| ≤ min (α / 2) Real.pi) :
    dist (conePolarDevelop z₁) (conePolarDevelop z₂) =
      dist (conePolarProj α z₁) (conePolarProj α z₂) := by
  have : Fact (0 < α) := ⟨hα⟩
  have hle_half : |z₁.1 - z₂.1| ≤ α / 2 := hθ.trans (min_le_left _ _)
  have hle_pi : |z₁.1 - z₂.1| ≤ Real.pi := hθ.trans (min_le_right _ _)
  have hnorm_circle : dist (z₁.1 : AddCircle α) (z₂.1 : AddCircle α) = |z₁.1 - z₂.1| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    exact (AddCircle.norm_coe_eq_abs_iff (p := α) hα.ne').mpr (by rwa [abs_of_pos hα])
  have hcone_ang : coneAngle (z₁.1 : AddCircle α) (z₂.1 : AddCircle α) = |z₁.1 - z₂.1| := by
    rw [coneAngle_def, hnorm_circle, min_eq_left hle_pi]
  change dist (conePolarDevelop z₁) (conePolarDevelop z₂) =
    coneDist (.ray (z₁.1 : AddCircle α) z₁.2.1 (mem_Ioi.mp z₁.2.2))
      (.ray (z₂.1 : AddCircle α) z₂.2.1 (mem_Ioi.mp z₂.2.2))
  rw [coneDist_ray_ray, hcone_ang, Real.cos_abs, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [conePolarDevelop_apply_zero, conePolarDevelop_apply_one, Real.dist_eq, sq_abs,
    Real.cos_sub]
  linear_combination
    z₁.2.1 ^ 2 * Real.sin_sq_add_cos_sq z₁.1 + z₂.2.1 ^ 2 * Real.sin_sq_add_cos_sq z₂.1

end PolarMaps

/-! ### 2. Sharp Non-Overlap Criteria and Spiral Overlap Counterexample -/

section NonOverlap

/-- **Cone spiral non-overlap theorem**: let $\alpha > 0$ and let $U \subseteq \mathbb{R} \times
(0, \infty)$ be an open lifted domain of angular oscillation bounded by $\phi_{\max}$
($|z_1.1 - z_2.1| \le \phi_{\max}$ for all $z_1, z_2 \in U$). If
$(\lceil \phi_{\max} / \alpha \rceil : \mathbb{R}) \cdot \alpha \le 2\pi$, then `conePolarDevelop`
is injective on $U$. -/
theorem conePolarDevelop_injOn_of_ceil_mul_le_two_pi {α φmax : ℝ} (hα : 0 < α)
    {U : Set (ℝ × Ioi (0 : ℝ))} (hU : IsOpen U)
    (hosc : ∀ z₁ ∈ U, ∀ z₂ ∈ U, |z₁.1 - z₂.1| ≤ φmax)
    (hceil : (Nat.ceil (φmax / α) : ℝ) * α ≤ 2 * Real.pi) :
    Set.InjOn conePolarDevelop U := by
  -- Step 1: Bound the angular oscillation by `2 * π` and reduce by symmetry to `z₂.1 ≤ z₁.1`.
  have hφ_le : φmax ≤ 2 * Real.pi := by
    have h1 : φmax / α ≤ (Nat.ceil (φmax / α) : ℝ) := Nat.le_ceil (φmax / α)
    have h2 : (φmax / α) * α ≤ (Nat.ceil (φmax / α) : ℝ) * α :=
      mul_le_mul_of_nonneg_right h1 hα.le
    rw [div_mul_cancel₀ φmax hα.ne'] at h2
    exact h2.trans hceil
  intro z₁ hz₁ z₂ hz₂ hdev
  wlog hcmp : z₂.1 ≤ z₁.1 generalizing z₁ z₂ with hsymm
  · exact (hsymm hz₂ hz₁ hdev.symm (le_of_not_ge hcmp)).symm
  -- Step 2: Any collision gives `z₁.1 - z₂.1 = 2 * π * m`; if `m ≠ 0`, `|z₁.1 - z₂.1| = 2 * π`.
  obtain ⟨hr, m, hm⟩ := conePolarDevelop_eq_iff.mp hdev
  by_cases hm0 : m = 0
  · refine Prod.ext ?_ hr
    rw [hm0, Int.cast_zero, zero_mul] at hm
    linarith
  · exfalso
    have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
      exact_mod_cast h1
    have hge_2pi : 2 * Real.pi ≤ |z₁.1 - z₂.1| := by
      rw [hm, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      nlinarith [Real.pi_pos]
    have hle_φ : |z₁.1 - z₂.1| ≤ 2 * Real.pi := (hosc z₁ hz₁ z₂ hz₂).trans hφ_le
    have habs_eq : |z₁.1 - z₂.1| = 2 * Real.pi := le_antisymm hle_φ hge_2pi
    have hdiff : z₁.1 - z₂.1 = 2 * Real.pi := by
      rwa [abs_of_nonneg (sub_nonneg.mpr hcmp)] at habs_eq
    -- Step 3: Perturb `z₁` outward in the open set `U` to exceed the `2 * π` oscillation bound.
    obtain ⟨δ, hδ_pos, hball⟩ := isOpen_iff.mp hU z₁ hz₁
    let z' : ℝ × Ioi (0 : ℝ) := (z₁.1 + δ / 2, z₁.2)
    have hz' : z' ∈ U := by
      apply hball
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · simp only [z', Real.dist_eq]
        rw [show z₁.1 + δ / 2 - z₁.1 = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      · simpa [z'] using hδ_pos
    have hbad := hosc z' hz' z₂ hz₂
    have hgt : 2 * Real.pi < |z'.1 - z₂.1| := by
      dsimp [z']
      rw [abs_of_pos (by linarith [half_pos hδ_pos])]
      linarith [half_pos hδ_pos]
    linarith

/-- **Cone divisor non-overlap theorem**: if $\alpha$ evenly divides $2\pi$ ($m \alpha = 2\pi$ for
some integer $m \ge 1$), then any subset $S \subseteq \mathbb{R} \times (0, \infty)$ that projects
injectively to `MetricCone (AddCircle α)` develops injectively into $\mathbb{R}^2$, regardless of
how many times $S$ spirals around the cone apex. -/
theorem conePolarDevelop_injOn_of_dvd_two_pi {α : ℝ}
    (hdvd : ∃ m : ℕ, 0 < m ∧ (m : ℝ) * α = 2 * Real.pi)
    {S : Set (ℝ × Ioi (0 : ℝ))} (hinj : Set.InjOn (conePolarProj α) S) :
    Set.InjOn conePolarDevelop S := by
  rcases hdvd with ⟨m, _, hm_eq⟩
  intro z₁ hz₁ z₂ hz₂ hdev
  obtain ⟨hr, n, hn⟩ := conePolarDevelop_eq_iff.mp hdev
  apply hinj hz₁ hz₂
  refine conePolarProj_eq_iff.mpr ⟨hr, n * (m : ℤ), ?_⟩
  push_cast
  rw [mul_assoc, hm_eq]
  exact hn

private lemma cos_add_sin_gt_one_fifth_on_window {θ : ℝ}
    (h1 : -(1 / 10 : ℝ) < θ) (h2 : θ < Real.pi / 2 + 1 / 10) :
    (1 / 5 : ℝ) < Real.cos θ + Real.sin θ := by
  rcases lt_or_ge θ 0 with hneg | hnonneg
  · have hsin : -(1 / 10 : ℝ) < Real.sin θ := by
      have hθ := Real.abs_sin_le_abs (x := θ)
      rw [abs_of_neg hneg] at hθ
      linarith [(abs_le.mp hθ).1]
    have hcos : (1 / 2 : ℝ) ≤ Real.cos θ := by
      rw [← Real.cos_neg θ, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
    linarith
  · rcases le_or_gt θ (Real.pi / 2) with hmid | hhi
    · have hc0 : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hmid⟩
      have hs0 : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hnonneg (by linarith [Real.pi_pos])
      have hsq := Real.sin_sq_add_cos_sq θ
      nlinarith
    · set u := θ - Real.pi / 2
      have hu0 : 0 < u := by dsimp [u]; linarith
      have hu1 : u < 1 / 10 := by dsimp [u]; linarith
      have hθ_eq : θ = u + Real.pi / 2 := by dsimp [u]; ring
      rw [hθ_eq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      have hsin_u : Real.sin u < 1 / 10 := by
        have hθ := Real.abs_sin_le_abs (x := u)
        rw [abs_of_pos hu0] at hθ
        linarith [(abs_le.mp hθ).2]
      have hcos_u : (1 / 2 : ℝ) ≤ Real.cos u := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hu0.le
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
      linarith

/-- **Sharpness of `conePolarDevelop_injOn_of_ceil_mul_le_two_pi`**: on the cone of angle
$\alpha = 3\pi / 2$ (where $2 \alpha = 3\pi > 2\pi$ and $\alpha \nmid 2\pi$), there exists a
nonempty open spiral band $U \subseteq \mathbb{R} \times (0, \infty)$ that embeds injectively into
`MetricCone (AddCircle (3 * Real.pi / 2))` without overlap on the cone, yet self-overlaps in
$\mathbb{R}^2$ under `conePolarDevelop`. -/
theorem exists_open_conePolarInjOn_not_developInjOn :
    ∃ U : Set (ℝ × Ioi (0 : ℝ)),
      IsOpen U ∧ U.Nonempty ∧
      Set.InjOn (conePolarProj (3 * Real.pi / 2)) U ∧
      ¬ Set.InjOn conePolarDevelop U := by
  -- Step 1: Define the open spiral band `U` and witness `(0, 2), (2π, 2) ∈ U`.
  let U : Set (ℝ × Ioi (0 : ℝ)) :=
    {z | z.1 ∈ Ioo (-(1 / 10 : ℝ)) (2 * Real.pi + 1 / 10) ∧
      |z.2.1 - (2 + Real.sin z.1)| < 1 / 10}
  have hopen : IsOpen U := by
    have hfst : Continuous (fun z : ℝ × Ioi (0 : ℝ) ↦ z.1) := continuous_fst
    have hsnd : Continuous (fun z : ℝ × Ioi (0 : ℝ) ↦ z.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have h1 : IsOpen {z : ℝ × Ioi (0 : ℝ) | z.1 ∈ Ioo (-(1 / 10 : ℝ)) (2 * Real.pi + 1 / 10)} :=
      isOpen_Ioo.preimage hfst
    have h2 : IsOpen {z : ℝ × Ioi (0 : ℝ) | |z.2.1 - (2 + Real.sin z.1)| < 1 / 10} :=
      isOpen_lt
        (continuous_abs.comp (hsnd.sub (continuous_const.add (Real.continuous_sin.comp hfst))))
        continuous_const
    exact h1.inter h2
  let p₀ : ℝ × Ioi (0 : ℝ) := (0, ⟨2, mem_Ioi.mpr two_pos⟩)
  let p₁ : ℝ × Ioi (0 : ℝ) := (2 * Real.pi, ⟨2, mem_Ioi.mpr two_pos⟩)
  have hp₀ : p₀ ∈ U := by
    refine ⟨⟨by norm_num, by linarith [Real.pi_pos]⟩, ?_⟩
    norm_num [p₀]
  have hp₁ : p₁ ∈ U := by
    refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    norm_num [p₁]
  refine ⟨U, hopen, ⟨p₀, hp₀⟩, ?_, ?_⟩
  · -- Step 2: Prove `conePolarProj (3 * π / 2)` is injective on `U` via radial separation.
    intro z₁ hz₁ z₂ hz₂ hproj
    wlog hcmp : z₂.1 ≤ z₁.1 generalizing z₁ z₂ with hsymm
    · exact (hsymm hz₂ hz₁ hproj.symm (le_of_not_ge hcmp)).symm
    obtain ⟨hr, k, hk⟩ := conePolarProj_eq_iff.mp hproj
    by_cases hk0 : k = 0
    · refine Prod.ext ?_ hr
      rw [hk0, Int.cast_zero, zero_mul] at hk
      linarith
    · exfalso
      have hspan : z₁.1 - z₂.1 < 3 * Real.pi := by
        linarith [hz₁.1.2, hz₂.1.1, Real.pi_gt_three]
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by
        have hprod : (0 : ℝ) ≤ (k : ℝ) * (3 * Real.pi / 2) := by
          rw [← hk]
          exact sub_nonneg.mpr hcmp
        exact nonneg_of_mul_nonneg_left hprod (by positivity)
      have hk_lt_two : (k : ℝ) < 2 := by
        nlinarith [Real.pi_pos]
      have hk_int_nonneg : 0 ≤ k := by exact_mod_cast hk_nonneg
      have hk_int_lt : k < 2 := by exact_mod_cast hk_lt_two
      have hk_eq_one : k = 1 := by omega
      subst hk_eq_one
      have hz₁_eq : z₁.1 = z₂.1 + 3 * Real.pi / 2 := by
        rw [Int.cast_one, one_mul] at hk
        linarith
      have hrad_diff : |Real.sin z₁.1 - Real.sin z₂.1| < 1 / 5 := by
        have h1 := hz₁.2
        have h2 := hz₂.2
        have hr_val : z₁.2.1 = z₂.2.1 := congrArg Subtype.val hr
        rw [hr_val] at h1
        have htri : |Real.sin z₁.1 - Real.sin z₂.1| ≤
            |z₂.2.1 - (2 + Real.sin z₂.1)| + |z₂.2.1 - (2 + Real.sin z₁.1)| := by
          rw [abs_sub_comm z₂.2.1 (2 + Real.sin z₁.1)]
          calc |Real.sin z₁.1 - Real.sin z₂.1|
            _ = |(z₂.2.1 - (2 + Real.sin z₂.1)) + ((2 + Real.sin z₁.1) - z₂.2.1)| := by ring_nf
            _ ≤ |z₂.2.1 - (2 + Real.sin z₂.1)| + |(2 + Real.sin z₁.1) - z₂.2.1| := abs_add_le _ _
        linarith
      have shift_sin : Real.sin (z₂.1 + 3 * Real.pi / 2) = -Real.cos z₂.1 := by
        rw [show z₂.1 + 3 * Real.pi / 2 = (z₂.1 + Real.pi) + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two, Real.cos_add_pi]
      have hz₂_hi : z₂.1 < Real.pi / 2 + 1 / 10 := by linarith [hz₁.1.2]
      have hcs := cos_add_sin_gt_one_fifth_on_window hz₂.1.1 hz₂_hi
      rw [hz₁_eq, shift_sin] at hrad_diff
      have hpos_sum : |(-Real.cos z₂.1) - Real.sin z₂.1| = Real.cos z₂.1 + Real.sin z₂.1 := by
        rw [show (-Real.cos z₂.1) - Real.sin z₂.1 = -(Real.cos z₂.1 + Real.sin z₂.1) by ring,
          abs_neg, abs_of_pos (by linarith)]
      linarith
  · -- Step 3: Show `conePolarDevelop` fails injectivity on `{p₀, p₁} ⊆ U`.
    intro hinj
    have heq : conePolarDevelop p₀ = conePolarDevelop p₁ := by
      refine conePolarDevelop_eq_iff.mpr ⟨rfl, -1, ?_⟩
      simp [p₀, p₁]
    have hp_eq := hinj hp₀ hp₁ heq
    have h0 : (0 : ℝ) = 2 * Real.pi := congrArg Prod.fst hp_eq
    linarith [Real.pi_pos]

end NonOverlap

/-! ### 3. Universal-Cover Rolling of the Flat Cylinder `WithLp 2 (AddCircle L × ℝ)` -/

section CylinderRolling

/-- Rolling universal-cover projection $(x_0, x_1) \mapsto ([x_0], x_1)$ from the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` onto the flat Euclidean cylinder `WithLp 2 (AddCircle L × ℝ)`. -/
@[expose]
def cylinderRollProj (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : WithLp 2 (AddCircle L × ℝ) :=
  WithLp.toLp 2 ((x 0 : AddCircle L), x 1)

/-- Definitional formula for `PaperLib.Metric.cylinderRollProj`. -/
theorem cylinderRollProj_def (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cylinderRollProj L x = WithLp.toLp 2 ((x 0 : AddCircle L), x 1) := by
  rfl

/-- Angular component of `PaperLib.Metric.cylinderRollProj`. -/
@[simp, grind =]
theorem cylinderRollProj_fst (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    WithLp.fst (cylinderRollProj L x) = (x 0 : AddCircle L) := by
  rfl

/-- Axial component of `PaperLib.Metric.cylinderRollProj`. -/
@[simp, grind =]
theorem cylinderRollProj_snd (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    WithLp.snd (cylinderRollProj L x) = x 1 := by
  rfl

/-- Continuity of the flat-cylinder rolling projection `PaperLib.Metric.cylinderRollProj L`. -/
@[fun_prop]
theorem continuous_cylinderRollProj (L : ℝ) : Continuous (cylinderRollProj L) := by
  refine (WithLp.prod_continuous_toLp 2 (AddCircle L) ℝ).comp ?_
  exact ((QuotientAddGroup.continuous_mk.comp
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).prodMk
    ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)))

/-- Surjectivity of the flat-cylinder rolling projection `PaperLib.Metric.cylinderRollProj L`. -/
theorem surjective_cylinderRollProj (L : ℝ) : Function.Surjective (cylinderRollProj L) := by
  intro y
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (WithLp.ofLp y).1
  refine ⟨WithLp.toLp 2 ![θ, (WithLp.ofLp y).2], ?_⟩
  exact (WithLp.ofLp_injective 2) (Prod.ext hθ rfl)

/-- **Local Euclidean isometry of flat-cylinder rolling**: for $L > 0$, whenever two planar points
$x, y \in \mathbb{R}^2$ have horizontal separation $|x_0 - y_0| \le L / 2$ (in particular whenever
`dist x y ≤ L / 2`), `PaperLib.Metric.cylinderRollProj L` preserves their exact Euclidean
distance. -/
theorem dist_cylinderRollProj_eq_of_le_half {L : ℝ} (hL : 0 < L)
    {x y : EuclideanSpace ℝ (Fin 2)} (hdx : |x 0 - y 0| ≤ L / 2) :
    dist (cylinderRollProj L x) (cylinderRollProj L y) = dist x y := by
  have : Fact (0 < L) := ⟨hL⟩
  have hcirc : ‖(x 0 : AddCircle L) - (y 0 : AddCircle L)‖ = |x 0 - y 0| := by
    rw [← QuotientAddGroup.mk_sub]
    exact (AddCircle.norm_coe_eq_abs_iff (p := L) hL.ne').mpr (by rwa [abs_of_pos hL])
  rw [dist_eq_norm, WithLp.prod_norm_eq_of_L2, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  have hfst : WithLp.fst (cylinderRollProj L x - cylinderRollProj L y) =
      (x 0 : AddCircle L) - (y 0 : AddCircle L) := rfl
  have hsnd : WithLp.snd (cylinderRollProj L x - cylinderRollProj L y) = x 1 - y 1 := rfl
  rw [hfst, hsnd, hcirc]
  simp only [Real.norm_eq_abs, Real.dist_eq, sq_abs]

end CylinderRolling

end PaperLib.Metric
