/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.Positivity

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic Section Volumes, Maruyama Pushdowns, Serrano Formulas, and Dual VMRT Obstructions

This module develops normalized asymptotic section-volume calculus, DVR ample-twist limits,
surface Segre cubic volume bounds, Maruyama elementary transformation pushdown formulas, Serrano's
relative tangent class on fibred surfaces, and Kim–Kim–Lee / Hwang–Ramanathan total dual VMRT
obstructions for Grothendieck projectivized vector bundles $\Pi : \mathbb{P}(E) \to X$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.ProjectiveBundle.HasNormalizedVolumeLimit`: relational
  $d$-dimensional normalized asymptotic volume limit $h(m) / (m^d / d!) \to v$.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.p1SectionDim`: global section count
  $h^0(\mathbb{P}^1, \mathcal{O}(d)) = \max(d + 1, 0)$ in $\mathbb{R}$.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.surfaceRankTwoSegreCoeff`: asymptotic
  Hirzebruch–Riemann–Roch / Segre cubic coefficient $\frac{1}{6}(c_1^2 - c_2)$.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.serranoRelTangentClass`: Serrano's relative tangent
  divisor class $T_{S/B} := -K_S + f^* K_B + (E_0 + M_{\mathrm{mult}})$ on a fibred surface.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.IsDominatingDualVMRTFamily`: curve-divisor duality
  predicate for a finite dominating family of total dual VMRT divisors and minimal rational curve
  lifts.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.prodDotPair`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.quadrantBoundaryLift`: bilinear dot-product pairing
  and boundary rational curve lifts on $\mathbb{R} \times \mathbb{R}$.

## Main results

* `PaperLib.AlgebraicGeometry.ProjectiveBundle.HasNormalizedVolumeLimit.unique`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.HasNormalizedVolumeLimit.mul_choose`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.HasNormalizedVolumeLimit.le_of_eventually_le`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.hasNormalizedVolumeLimit_p1SectionDim`: uniqueness,
  linearity, Künneth binomial scaling, eventual monotonicity, and $\mathbb{P}^1$ section-count
  volume limits.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.mem_closure_of_forall_succ_smul_add_mem_closure`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.le_volume_of_surface_segre`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.volume_pos_of_surface_segre`: DVR ample-twist
  closure limits and surface Segre cubic volume lower bounds.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.exists_pos_lt_of_pow_growth`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.maruyama_roof_pullback_smul`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.maruyama_pushdown_twisted`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.maruyama_mem_eff_of_twisted`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.maruyama_mem_eff_of_vanishing_section`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.maruyama_exists_pos_mem_eff_of_pow_growth`:
  polynomial-growth pigeonhole existence and Maruyama elementary transformation effective pushdowns.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.zeta_sub_pullback_serranoRelTangentClass`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.serranoRelTangentClass_halphen_eq`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.blowup_p1Bundle_dualVMRT_eq`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.blowup_p1Bundle_dualVMRT_finset_eq`: Serrano
  fibration, conic bundle, Halphen multiple-fiber, and $\mathbb{P}^1$-bundle blow-up identities.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.not_mem_interior_closure_of_sum_dualVMRT_eq`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.not_mem_interior_closure_of_sum_dualVMRT_eq_smul`:
  total dual VMRT non-bigness obstructions.
* `PaperLib.AlgebraicGeometry.ProjectiveBundle.hasNormalizedVolumeLimit_p1ProdSectionDim`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.isDominatingDualVMRTFamily_quadrantBoundary`,
  `PaperLib.AlgebraicGeometry.ProjectiveBundle.not_isDominatingDualVMRTFamily_quadrantDiag`:
  Künneth volume and positive/negative quadrant dual VMRT witnesses.

## References

* M. Maruyama, *Elementary transformations in the theory of algebraic vector bundles* (1982),
  Lecture Notes in Mathematics 961, 241-266, §§1–2.
* F. Serrano, *Isotrivial fibred surfaces* (1996), Annali di Matematica Pura ed Applicata (4) 171,
  63-81, §1.
* S. Boucksom, J.-P. Demailly, M. Păun, and T. Peternell, *The pseudo-effective cone of a compact
  Kähler manifold and varieties of negative Kodaira dimension* (2013), Journal of Algebraic Geometry
  22(2), 201-248, Theorem 0.2.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, Ch. II §7;
  Ch. III §5; Ch. V §§2–3, ISBN 0-387-90244-9, MR463157.
* R. Lazarsfeld, *Positivity in Algebraic Geometry. I. Classical Setting: Line Bundles and Linear
  Series* (2004), Ergebnisse der Mathematik und ihrer Grenzgebiete. 3. Folge 48, Ch. 2, §§2.2–2.3,
  ISBN 3-540-22533-1.

## Tags

projective bundle, asymptotic volume, Maruyama elementary transformation, Serrano formula,
dual VMRT
-/

public section

open Set Filter AlgebraicGeometry.ProjectiveBundle

namespace PaperLib.AlgebraicGeometry.ProjectiveBundle

/-! ### 1. Normalized volume limits, DVR specialization, and surface Segre bounds -/

section NormalizedVolumeAndSegre

/-- Relational normalized asymptotic volume limit $h(m) / (m^d / d!) \to v$ as $m \to \infty$. -/
def HasNormalizedVolumeLimit (d : ℕ) (h : ℕ → ℝ) (v : ℝ) : Prop :=
  Filter.Tendsto (fun m : ℕ ↦ h m / ((m : ℝ) ^ d / (Nat.factorial d : ℝ))) Filter.atTop (nhds v)

/-- Unfolding characterization of `HasNormalizedVolumeLimit` as a `Filter.Tendsto` limit. -/
@[grind =]
lemma hasNormalizedVolumeLimit_iff (d : ℕ) (h : ℕ → ℝ) (v : ℝ) :
    HasNormalizedVolumeLimit d h v ↔
      Filter.Tendsto (fun m : ℕ ↦ h m / ((m : ℝ) ^ d / (Nat.factorial d : ℝ)))
        Filter.atTop (nhds v) := Iff.rfl

/-- Uniqueness of normalized asymptotic volume limits in $\mathbb{R}$. -/
theorem HasNormalizedVolumeLimit.unique {d : ℕ} {h : ℕ → ℝ} {v₁ v₂ : ℝ}
    (hv₁ : HasNormalizedVolumeLimit d h v₁) (hv₂ : HasNormalizedVolumeLimit d h v₂) : v₁ = v₂ :=
  tendsto_nhds_unique hv₁ hv₂

/-- The identically zero sequence has normalized volume limit $0$ in every dimension $d$. -/
theorem HasNormalizedVolumeLimit.zero (d : ℕ) : HasNormalizedVolumeLimit d (fun _ ↦ 0) 0 := by
  simp [HasNormalizedVolumeLimit]

/-- Addition of sequences adds normalized volume limits in dimension $d$. -/
theorem HasNormalizedVolumeLimit.add {d : ℕ} {h₁ h₂ : ℕ → ℝ} {v₁ v₂ : ℝ}
    (hv₁ : HasNormalizedVolumeLimit d h₁ v₁) (hv₂ : HasNormalizedVolumeLimit d h₂ v₂) :
    HasNormalizedVolumeLimit d (fun m ↦ h₁ m + h₂ m) (v₁ + v₂) :=
  (Filter.Tendsto.add hv₁ hv₂).congr fun m ↦ (add_div (h₁ m) (h₂ m) _).symm

/-- Subtraction of sequences subtracts normalized volume limits in dimension $d$. -/
theorem HasNormalizedVolumeLimit.sub {d : ℕ} {h₁ h₂ : ℕ → ℝ} {v₁ v₂ : ℝ}
    (hv₁ : HasNormalizedVolumeLimit d h₁ v₁) (hv₂ : HasNormalizedVolumeLimit d h₂ v₂) :
    HasNormalizedVolumeLimit d (fun m ↦ h₁ m - h₂ m) (v₁ - v₂) :=
  (Filter.Tendsto.sub hv₁ hv₂).congr fun m ↦ (sub_div (h₁ m) (h₂ m) _).symm

/-- Scalar multiplication scales normalized volume limits in dimension $d$. -/
theorem HasNormalizedVolumeLimit.const_mul {d : ℕ} {h : ℕ → ℝ} {v : ℝ} (c : ℝ)
    (hv : HasNormalizedVolumeLimit d h v) : HasNormalizedVolumeLimit d (fun m ↦ c * h m) (c * v) :=
  (Filter.Tendsto.mul tendsto_const_nhds hv).congr fun m ↦ (mul_div_assoc c (h m) _).symm

/-- **Künneth Binomial Product Formula**: if $h_1, h_2$ have normalized volume limits $v_1, v_2$
in dimensions $d_1, d_2$, then $h_1 \cdot h_2$ has normalized volume limit
$\binom{d_1 + d_2}{d_1} v_1 v_2$ in dimension $d_1 + d_2$. -/
theorem HasNormalizedVolumeLimit.mul_choose {d₁ d₂ : ℕ} {h₁ h₂ : ℕ → ℝ} {v₁ v₂ : ℝ}
    (hv₁ : HasNormalizedVolumeLimit d₁ h₁ v₁) (hv₂ : HasNormalizedVolumeLimit d₂ h₂ v₂) :
    HasNormalizedVolumeLimit (d₁ + d₂) (fun m ↦ h₁ m * h₂ m)
      (((d₁ + d₂).choose d₁ : ℝ) * v₁ * v₂) := by
  refine ((Filter.Tendsto.mul tendsto_const_nhds hv₁).mul hv₂).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hfact₁ : (Nat.factorial d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d₁)
  have hfact₂ : (Nat.factorial d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d₂)
  have hfact₁₂ : (Nat.factorial (d₁ + d₂) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d₁ + d₂))
  have hchoose : ((d₁ + d₂).choose d₁ : ℝ) * (Nat.factorial d₁ : ℝ) * (Nat.factorial d₂ : ℝ) =
      (Nat.factorial (d₁ + d₂) : ℝ) := by
    have hnat := Nat.add_choose_mul_factorial_mul_factorial d₂ d₁
    rw [add_comm d₂ d₁] at hnat
    exact_mod_cast (by linarith : (d₁ + d₂).choose d₁ * d₁.factorial * d₂.factorial =
      (d₁ + d₂).factorial)
  rw [pow_add]; field_simp
  linear_combination (h₁ m * h₂ m) * hchoose

/-- **Eventual Monotonicity of Volume Limits**: if $h_1(m) \le h_2(m)$ eventually, then
$v_1 \le v_2$. -/
theorem HasNormalizedVolumeLimit.le_of_eventually_le {d : ℕ} {h₁ h₂ : ℕ → ℝ} {v₁ v₂ : ℝ}
    (hv₁ : HasNormalizedVolumeLimit d h₁ v₁) (hv₂ : HasNormalizedVolumeLimit d h₂ v₂)
    (hle : ∀ᶠ m in Filter.atTop, h₁ m ≤ h₂ m) : v₁ ≤ v₂ :=
  le_of_tendsto_of_tendsto hv₁ hv₂
    (hle.mono fun _ hm ↦ div_le_div_of_nonneg_right hm (by positivity))

/-- **Strict Positivity Transfer**: if $h_1(m) \le h_2(m)$ eventually and $0 < v_1$, then
$0 < v_2$. -/
theorem HasNormalizedVolumeLimit.pos_of_eventually_le {d : ℕ} {h₁ h₂ : ℕ → ℝ} {v₁ v₂ : ℝ}
    (hv₁ : HasNormalizedVolumeLimit d h₁ v₁) (hv₂ : HasNormalizedVolumeLimit d h₂ v₂)
    (hle : ∀ᶠ m in Filter.atTop, h₁ m ≤ h₂ m) (hpos : 0 < v₁) : 0 < v₂ :=
  lt_of_lt_of_le hpos (hv₁.le_of_eventually_le hv₂ hle)

/-- Global section dimension $h^0(\mathbb{P}^1, \mathcal{O}(d)) = \max(d + 1, 0)$ in
$\mathbb{R}$. -/
noncomputable def p1SectionDim (d : ℤ) : ℝ := max ((d : ℝ) + 1) 0

/-- Unfolding lemma for `p1SectionDim`: `p1SectionDim d = max ((d : ℝ) + 1) 0`. -/
@[grind =]
lemma p1SectionDim_apply (d : ℤ) : p1SectionDim d = max ((d : ℝ) + 1) 0 := by rfl

/-- For $d \ge 0$, $h^0(\mathbb{P}^1, \mathcal{O}(d)) = d + 1$. -/
lemma p1SectionDim_of_nonneg {d : ℤ} (hd : 0 ≤ d) : p1SectionDim d = (d : ℝ) + 1 := by
  have hd_cast : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact max_eq_left (by linarith)

/-- For $d < 0$, $h^0(\mathbb{P}^1, \mathcal{O}(d)) = 0$. -/
lemma p1SectionDim_of_neg {d : ℤ} (hd : d < 0) : p1SectionDim d = 0 := by
  have hd_cast : (d : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hd
  exact max_eq_right (by linarith)

/-- For every $d \in \mathbb{Z}$, $m \mapsto h^0(\mathbb{P}^1, \mathcal{O}(m d))$ has
$1$-dimensional normalized volume limit $\max(d, 0)$. -/
theorem hasNormalizedVolumeLimit_p1SectionDim (d : ℤ) :
    HasNormalizedVolumeLimit 1 (fun m : ℕ ↦ p1SectionDim ((m : ℤ) * d)) (max (d : ℝ) 0) := by
  by_cases hd : 0 ≤ d
  · rw [max_eq_left (by exact_mod_cast hd : (0 : ℝ) ≤ (d : ℝ))]
    have htend : Tendsto (fun m : ℕ ↦ (d : ℝ) + (m : ℝ)⁻¹) atTop (nhds (d : ℝ)) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    rw [p1SectionDim_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hd)]
    simp only [Int.cast_mul, Int.cast_natCast, pow_one, Nat.factorial_one, Nat.cast_one,
      div_one]
    field_simp
  · have hd_lt : d < 0 := lt_of_not_ge hd
    rw [max_eq_right (le_of_lt (by exact_mod_cast hd_lt : (d : ℝ) < 0))]
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    rw [p1SectionDim_of_neg (mul_neg_of_pos_of_neg hm_pos hd_lt), zero_div]

/-- **DVR Ample-Twist Closure Limit**: if $(n + 1) \cdot z + y \in \overline{\mathrm{eff}}$ for
all $n \in \mathbb{N}$, letting $n \to \infty$ yields $z \in \overline{\mathrm{eff}}$. -/
theorem mem_closure_of_forall_succ_smul_add_mem_closure {E : Type*}
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (eff : ConvexCone ℝ E) {z y : E}
    (h : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) • z + y ∈ closure (eff : Set E)) :
    z ∈ closure (eff : Set E) := by
  have hseq : ∀ n : ℕ, z + (((n : ℝ) + 1)⁻¹) • y ∈ closure (eff : Set E) := fun n ↦ by
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmem := eff.closure.smul_mem hpos (h n)
    rw [ConvexCone.mem_closure, smul_add, inv_smul_smul₀ hne] at hmem
    simpa [Nat.cast_add, Nat.cast_one] using hmem
  have htend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp [Nat.cast_add]
  have htend : Tendsto (fun n : ℕ ↦ z + (((n : ℝ) + 1)⁻¹) • y) atTop (nhds z) := by
    simpa using (tendsto_const_nhds (x := z)).add (htend_inv.smul (tendsto_const_nhds (x := y)))
  exact isClosed_closure.mem_of_tendsto htend (Eventually.of_forall hseq)

/-- Asymptotic Hirzebruch–Riemann–Roch / Segre cubic coefficient $\frac{1}{6}(c_1^2 - c_2)$. -/
noncomputable def surfaceRankTwoSegreCoeff (c1Sq c2 : ℝ) : ℝ := (c1Sq - c2) / 6

/-- Unfolding lemma for `surfaceRankTwoSegreCoeff`:
`surfaceRankTwoSegreCoeff c1Sq c2 = (c1Sq - c2) / 6`. -/
@[grind =]
lemma surfaceRankTwoSegreCoeff_apply (c1Sq c2 : ℝ) :
    surfaceRankTwoSegreCoeff c1Sq c2 = (c1Sq - c2) / 6 := by rfl

/-- $\frac{1}{6}(c_1^2 - c_2) > 0$ if and only if $c_2 < c_1^2$. -/
theorem surfaceRankTwoSegreCoeff_pos_iff (c1Sq c2 : ℝ) :
    0 < surfaceRankTwoSegreCoeff c1Sq c2 ↔ c2 < c1Sq := by
  rw [surfaceRankTwoSegreCoeff_apply]; constructor <;> intro h <;> linarith

/-- **Quantitative Surface Segre Volume Lower Bound**: if $\chi(m)$ has $3$-dimensional normalized
volume limit $c_1^2 - c_2$, $h_2(m)$ has limit $0$, $h_W^0(m)$ has limit $v$, and eventually
$\chi(m) \le h_0(m) + h_2(m)$ and $h_0(m) \le h_W^0(m)$, then $c_1^2 - c_2 \le v$. -/
theorem le_volume_of_surface_segre {c1Sq c2 v : ℝ} {chiZ h0Z h2Z h0W : ℕ → ℝ}
    (hChiLim : HasNormalizedVolumeLimit 3 chiZ (c1Sq - c2))
    (hH2Lim : HasNormalizedVolumeLimit 3 h2Z 0)
    (hVolLim : HasNormalizedVolumeLimit 3 h0W v)
    (hEuler : ∀ᶠ m : ℕ in Filter.atTop, chiZ m ≤ h0Z m + h2Z m)
    (hSubsheaf : ∀ᶠ m : ℕ in Filter.atTop, h0Z m ≤ h0W m) : c1Sq - c2 ≤ v := by
  have hDiff : HasNormalizedVolumeLimit 3 (fun m ↦ chiZ m - h2Z m) (c1Sq - c2) := by
    simpa using hChiLim.sub hH2Lim
  refine hDiff.le_of_eventually_le hVolLim ?_
  filter_upwards [hEuler, hSubsheaf] with m hmE hmS; linarith

/-- Under `le_volume_of_surface_segre`, $c_2 < c_1^2$ implies $0 < v$. -/
theorem volume_pos_of_surface_segre {c1Sq c2 v : ℝ} (hSegre : c2 < c1Sq)
    {chiZ h0Z h2Z h0W : ℕ → ℝ}
    (hChiLim : HasNormalizedVolumeLimit 3 chiZ (c1Sq - c2))
    (hH2Lim : HasNormalizedVolumeLimit 3 h2Z 0)
    (hVolLim : HasNormalizedVolumeLimit 3 h0W v)
    (hEuler : ∀ᶠ m : ℕ in Filter.atTop, chiZ m ≤ h0Z m + h2Z m)
    (hSubsheaf : ∀ᶠ m : ℕ in Filter.atTop, h0Z m ≤ h0W m) : 0 < v := by
  have hpos := (surfaceRankTwoSegreCoeff_pos_iff c1Sq c2).mpr hSegre
  have hle := le_volume_of_surface_segre hChiLim hH2Lim hVolLim hEuler hSubsheaf
  rw [surfaceRankTwoSegreCoeff_apply] at hpos; linarith

end NormalizedVolumeAndSegre

/-! ### 2. Maruyama elementary transformation, Serrano formulas, and dual VMRT obstructions -/

section MaruyamaElementaryTransformation

/-- Dimension-count pigeonhole lemma: if $1 \le n$, $0 < c$, $c \cdot k^n \le h(k)$ eventually, and
$r(k) \le C \cdot k^{n-1}$ eventually, then there exists $k > 0$ with $r(k) < h(k)$. -/
theorem exists_pos_lt_of_pow_growth {h r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) {c C : ℝ} (hc : 0 < c)
    (hh : ∀ᶠ k : ℕ in Filter.atTop, c * (k : ℝ) ^ n ≤ h k)
    (hr : ∀ᶠ k : ℕ in Filter.atTop, r k ≤ C * (k : ℝ) ^ (n - 1)) :
    ∃ k : ℕ, 0 < k ∧ r k < h k := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hh
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hr
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (C / c)
  let k := max (max N₁ N₂) (max N₃ 1)
  have hk_pos : 0 < k :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₃ 1) (le_max_right _ _))
  have hkN₃ : C / c < (k : ℝ) :=
    lt_of_lt_of_le hN₃ (Nat.cast_le.mpr (le_trans (le_max_left N₃ 1) (le_max_right _ _)))
  have hpow_pos : (0 : ℝ) < (k : ℝ) ^ (n - 1) := pow_pos (Nat.cast_pos.mpr hk_pos) _
  have hCc : C < c * (k : ℝ) := by linarith [(div_lt_iff₀ hc).mp hkN₃]
  have hpow_eq : (k : ℝ) ^ n = (k : ℝ) * (k : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  refine ⟨k, hk_pos, ?_⟩
  calc r k ≤ C * (k : ℝ) ^ (n - 1) := hN₂ k (le_trans (le_max_right N₁ N₂) (le_max_left _ _))
    _ < (c * (k : ℝ)) * (k : ℝ) ^ (n - 1) := mul_lt_mul_of_pos_right hCc hpow_pos
    _ = c * (k : ℝ) ^ n := by rw [mul_assoc, ← hpow_eq]
    _ ≤ h k := hN₁ k (le_trans (le_max_left N₁ N₂) (le_max_left _ _))

variable {EZ EWZ EX EWX ERoof : Type*}
  [AddCommGroup EZ] [AddCommGroup EWZ] [AddCommGroup EX] [AddCommGroup EWX] [AddCommGroup ERoof]
  [Module ℝ EZ] [Module ℝ EWZ] [Module ℝ EX] [Module ℝ EWX] [Module ℝ ERoof]
  {pullZ : EZ →ₗ[ℝ] EWZ} {pullX : EX →ₗ[ℝ] EWX} {basePull : EZ →ₗ[ℝ] EX}
  {roofPullZ : EWZ →ₗ[ℝ] ERoof} {roofPullX : EWX →ₗ[ℝ] ERoof} {roofPushX : ERoof →ₗ[ℝ] EWX}
  {ξ : EWZ} {ζ : EWX} {excDiv : EX} {roofG : ERoof} {D : EZ}

/-- **Maruyama Roof Pullback Identity**: $\beta^* \widetilde{f}^*(k(\xi + \Lambda^* D)) =
\alpha^*(k\zeta + k\Pi^*(f^* D)) + k G$. -/
theorem maruyama_roof_pullback_smul (hZeta : roofPullZ ξ = roofPullX ζ + roofG)
    (hBase : roofPullZ (pullZ D) = roofPullX (pullX (basePull D))) (k : ℝ) :
    roofPullZ (k • twistedTautological pullZ ξ D) =
      roofPullX (k • ζ + k • pullX (basePull D)) + k • roofG := by
  simp only [twistedTautological_apply, map_smul, map_add, hZeta, hBase, smul_add]; abel

/-- **Maruyama Twisted Pushdown Identity**: $\alpha_* \beta^* \widetilde{f}^*(\xi + \Lambda^* D) =
\zeta + \Pi^*(f^* D) + \Pi^* E$. -/
theorem maruyama_pushdown_twisted (hRetr : Function.LeftInverse roofPushX roofPullX)
    (hZeta : roofPullZ ξ = roofPullX ζ + roofG)
    (hBase : roofPullZ (pullZ D) = roofPullX (pullX (basePull D)))
    (hPushG : roofPushX roofG = pullX excDiv) :
    roofPushX (roofPullZ (twistedTautological pullZ ξ D)) =
      ζ + pullX (basePull D) + pullX excDiv := by
  have h1 := maruyama_roof_pullback_smul hZeta hBase 1
  simp only [one_smul] at h1
  rw [h1, map_add, hRetr _, hPushG]

/-- **Maruyama Effective Pushdown**: if $\rho^*$ and $\alpha_*$ preserve effective cones and
$\xi + \Lambda^* D \in \mathrm{eff}_{W_Z}$, then
$\zeta + \Pi^*(f^* D) + \Pi^* E \in \mathrm{eff}_{W_X}$. -/
theorem maruyama_mem_eff_of_twisted
    {effWZ : ConvexCone ℝ EWZ} {effRoof : ConvexCone ℝ ERoof} {effWX : ConvexCone ℝ EWX}
    (hPullEff : Set.MapsTo roofPullZ (effWZ : Set EWZ) (effRoof : Set ERoof))
    (hPushEff : Set.MapsTo roofPushX (effRoof : Set ERoof) (effWX : Set EWX))
    (hRetr : Function.LeftInverse roofPushX roofPullX)
    (hZeta : roofPullZ ξ = roofPullX ζ + roofG)
    (hBase : roofPullZ (pullZ D) = roofPullX (pullX (basePull D)))
    (hPushG : roofPushX roofG = pullX excDiv)
    (hMem : twistedTautological pullZ ξ D ∈ effWZ) :
    ζ + pullX (basePull D) + pullX excDiv ∈ effWX := by
  rw [← maruyama_pushdown_twisted hRetr hZeta hBase hPushG]
  exact hPushEff (hPullEff hMem)

/-- **Maruyama Vanishing-Section Effective Pushdown**: if
$\beta^* \widetilde{f}^*(k(\xi + \Lambda^* D)) - G \in \mathrm{eff}_{\widehat{W}}$, then
$k\zeta + k\Pi^*(f^* D) + (k - 1)\Pi^* E \in \mathrm{eff}_{W_X}$. -/
theorem maruyama_mem_eff_of_vanishing_section
    {effRoof : ConvexCone ℝ ERoof} {effWX : ConvexCone ℝ EWX} {k : ℝ}
    (hPushEff : Set.MapsTo roofPushX (effRoof : Set ERoof) (effWX : Set EWX))
    (hRetr : Function.LeftInverse roofPushX roofPullX)
    (hZeta : roofPullZ ξ = roofPullX ζ + roofG)
    (hBase : roofPullZ (pullZ D) = roofPullX (pullX (basePull D)))
    (hPushG : roofPushX roofG = pullX excDiv)
    (hVanish : roofPullZ (k • twistedTautological pullZ ξ D) - roofG ∈ effRoof) :
    k • ζ + k • pullX (basePull D) + (k - 1) • pullX excDiv ∈ effWX := by
  have hident : roofPushX (roofPullZ (k • twistedTautological pullZ ξ D) - roofG) =
      k • ζ + k • pullX (basePull D) + (k - 1) • pullX excDiv := by
    rw [maruyama_roof_pullback_smul hZeta hBase k]
    have hsub : roofPullX (k • ζ + k • pullX (basePull D)) + k • roofG - roofG =
        roofPullX (k • ζ + k • pullX (basePull D)) + (k - 1) • roofG := by
      rw [sub_smul, one_smul]; abel
    rw [hsub, map_add, hRetr _, map_smul, hPushG]
  rw [← hident]; exact hPushEff hVanish

/-- Combined polynomial-growth and Maruyama pushdown theorem producing $k > 0$ with
$k\zeta + k\Pi^*(f^* D) + (k - 1)\Pi^* E \in \mathrm{eff}_{W_X}$. -/
theorem maruyama_exists_pos_mem_eff_of_pow_growth
    {effRoof : ConvexCone ℝ ERoof} {effWX : ConvexCone ℝ EWX}
    (hPushEff : Set.MapsTo roofPushX (effRoof : Set ERoof) (effWX : Set EWX))
    (hRetr : Function.LeftInverse roofPushX roofPullX)
    (hZeta : roofPullZ ξ = roofPullX ζ + roofG)
    (hBase : roofPullZ (pullZ D) = roofPullX (pullX (basePull D)))
    (hPushG : roofPushX roofG = pullX excDiv)
    {h r : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) {c C : ℝ} (hc : 0 < c)
    (hh : ∀ᶠ m : ℕ in Filter.atTop, c * (m : ℝ) ^ n ≤ h m)
    (hr : ∀ᶠ m : ℕ in Filter.atTop, r m ≤ C * (m : ℝ) ^ (n - 1))
    (hLift : ∀ k : ℕ, 0 < k → r k < h k →
      roofPullZ ((k : ℝ) • twistedTautological pullZ ξ D) - roofG ∈ effRoof) :
    ∃ k : ℕ, 0 < k ∧
      (k : ℝ) • ζ + (k : ℝ) • pullX (basePull D) + ((k : ℝ) - 1) • pullX excDiv ∈ effWX := by
  obtain ⟨k, hk, hrlt⟩ := exists_pos_lt_of_pow_growth hn hc hh hr
  exact ⟨k, hk, maruyama_mem_eff_of_vanishing_section hPushEff hRetr hZeta hBase hPushG
    (hLift k hk hrlt)⟩

end MaruyamaElementaryTransformation

section SerranoFibrationAndBlowup

variable {N1B N1S EW : Type*} [AddCommMonoid N1B] [AddCommGroup N1S] [AddCommGroup EW]
  [Module ℝ N1B] [Module ℝ N1S] [Module ℝ EW]

/-- Serrano's relative tangent divisor class $T_{S/B} := -K_S + f^* K_B + (E_0 + M_{\mathrm{mult}})$
for a surface fibration $f : S \to B$. -/
def serranoRelTangentClass (fPull : N1B →ₗ[ℝ] N1S) (kS : N1S) (kB : N1B)
    (e0 mMult : N1S) : N1S := -kS + fPull kB + (e0 + mMult)

/-- Unfolding lemma for `serranoRelTangentClass`. -/
@[grind =]
lemma serranoRelTangentClass_apply (fPull : N1B →ₗ[ℝ] N1S) (kS : N1S) (kB : N1B)
    (e0 mMult : N1S) :
    serranoRelTangentClass fPull kS kB e0 mMult = -kS + fPull kB + (e0 + mMult) := by rfl

/-- Expansion $\zeta - \Pi^* T_{S/B} = \zeta + \Pi^*(K_S - f^* K_B - E_0 - M_{\mathrm{mult}})$. -/
theorem zeta_sub_pullback_serranoRelTangentClass (pullback : N1S →ₗ[ℝ] EW)
    (fPull : N1B →ₗ[ℝ] N1S) (ζ : EW) (kS : N1S) (kB : N1B) (e0 mMult : N1S) :
    ζ - pullback (serranoRelTangentClass fPull kS kB e0 mMult) =
      ζ + pullback (kS - fPull kB - e0 - mMult) := by
  rw [serranoRelTangentClass_apply, sub_eq_add_neg, ← map_neg]; congr 2; abel

/-- Conic bundle specialization over $\mathbb{P}^1$ ($f^* K_B = -2\ell$, $E_0 = M_{\mathrm{mult}} =
0$): $\zeta - \Pi^* T_{S/B} = \zeta + \Pi^*(K_S + 2\ell)$. -/
theorem zeta_sub_pullback_serranoRelTangentClass_conicBundle (pullback : N1S →ₗ[ℝ] EW)
    (fPull : N1B →ₗ[ℝ] N1S) (ζ : EW) (kS : N1S) (kB : N1B) {fiberClass : N1S}
    (hKB : fPull kB = -(2 : ℝ) • fiberClass) :
    ζ - pullback (serranoRelTangentClass fPull kS kB 0 0) =
      ζ + pullback (kS + (2 : ℝ) • fiberClass) := by
  rw [zeta_sub_pullback_serranoRelTangentClass, hKB, neg_smul, sub_neg_eq_add, sub_zero, sub_zero]

/-- **Halphen Multiple-Fiber Cancellation**: if $-K_S = F_{\mathrm{gen}} - (m - 1) F_1$,
$f^* K_B = -2 F_{\mathrm{gen}}$, and $M_{\mathrm{mult}} = (m - 1) F_1$, then
$T_{S/B} = -F_{\mathrm{gen}} + E_0$. -/
theorem serranoRelTangentClass_halphen_eq (fPull : N1B →ₗ[ℝ] N1S)
    {kS genFiber multFiber e0 mMult : N1S} {kB : N1B} {m : ℝ}
    (hAntiK : -kS = genFiber - (m - 1) • multFiber) (hKB : fPull kB = -(2 : ℝ) • genFiber)
    (hMult : mMult = (m - 1) • multFiber) :
    serranoRelTangentClass fPull kS kB e0 mMult = -genFiber + e0 := by
  rw [serranoRelTangentClass_apply, hAntiK, hKB, hMult]
  have htwo : -(2 : ℝ) • genFiber = -genFiber - genFiber := by
    rw [neg_smul, two_smul ℝ genFiber, neg_add_rev, sub_eq_add_neg]
  rw [htwo]; abel

/-- **Halphen Foliation Divisor Formula**: under `serranoRelTangentClass_halphen_eq`,
$\zeta - \Pi^* T_{S/B} = \zeta + \Pi^*(F_{\mathrm{gen}} - E_0)$. -/
theorem zeta_sub_pullback_serranoRelTangentClass_halphen_eq (pullback : N1S →ₗ[ℝ] EW)
    (fPull : N1B →ₗ[ℝ] N1S) (ζ : EW)
    {kS genFiber multFiber e0 mMult : N1S} {kB : N1B} {m : ℝ}
    (hAntiK : -kS = genFiber - (m - 1) • multFiber) (hKB : fPull kB = -(2 : ℝ) • genFiber)
    (hMult : mMult = (m - 1) • multFiber) :
    ζ - pullback (serranoRelTangentClass fPull kS kB e0 mMult) =
      ζ + pullback (genFiber - e0) := by
  rw [serranoRelTangentClass_halphen_eq fPull hAntiK hKB hMult, sub_eq_add_neg, ← map_neg]
  congr 2; abel

/-- Blow-up total dual VMRT identity on a $\mathbb{P}^1$-bundle blow-up. -/
theorem blowup_p1Bundle_dualVMRT_eq {ι : Type*} [Fintype ι]
    (pullback : N1S →ₗ[ℝ] EW) (ζ : EW) (pullKZB : N1S) (E : ι → N1S) (singCoeff : ι → ℝ) :
    ζ + pullback ((pullKZB + ∑ i, E i) - ∑ i, (1 + singCoeff i) • E i) =
      ζ + pullback pullKZB - ∑ i, singCoeff i • pullback (E i) := by
  have hsum : (pullKZB + ∑ i, E i) - ∑ i, (1 + singCoeff i) • E i =
      pullKZB - ∑ i, singCoeff i • E i := by
    simp only [add_smul, one_smul, Finset.sum_add_distrib]; abel
  rw [hsum, map_sub, map_sum]; simp only [map_smul]; abel

/-- Finite-subset specialization of `blowup_p1Bundle_dualVMRT_eq` over `Sing : Finset ι`. -/
theorem blowup_p1Bundle_dualVMRT_finset_eq {ι : Type*} [Fintype ι]
    (pullback : N1S →ₗ[ℝ] EW) (ζ : EW) (pullKZB : N1S) (E : ι → N1S) (Sing : Finset ι) :
    ζ + pullback ((pullKZB + ∑ i, E i) - (∑ i, E i + ∑ j ∈ Sing, E j)) =
      ζ + pullback pullKZB - ∑ j ∈ Sing, pullback (E j) := by
  have hcancel : (pullKZB + ∑ i, E i) - (∑ i, E i + ∑ j ∈ Sing, E j) =
      pullKZB - ∑ j ∈ Sing, E j := by abel
  rw [hcancel, map_sub, map_sum]; abel

end SerranoFibrationAndBlowup

section TotalDualVMRTObstruction

variable {EX EW NSub1X NSub1W ι : Type*}
  [AddCommGroup EX] [AddCommGroup EW] [AddCommGroup NSub1X] [AddCommGroup NSub1W]
  [Module ℝ EX] [Module ℝ EW] [Module ℝ NSub1X] [Module ℝ NSub1W]
  [TopologicalSpace EX] [TopologicalSpace EW] [Fintype ι]

/-- Curve-divisor duality predicate for a finite family $(\breve{\mathcal{C}}_i,
\widetilde{C}_i)_{i \in \iota}$ of dominating total dual VMRT divisors and minimal rational curve
lifts on $\Pi : \mathbb{P}(E) \to X$. -/
def IsDominatingDualVMRTFamily
    (effX : ConvexCone ℝ EX) (ampW effW : ConvexCone ℝ EW) (movX : PointedCone ℝ NSub1X)
    (pairX : EX →ₗ[ℝ] NSub1X →ₗ[ℝ] ℝ) (pairW : EW →ₗ[ℝ] NSub1W →ₗ[ℝ] ℝ)
    (pullback : EX →ₗ[ℝ] EW) (curvePush : NSub1W →ₗ[ℝ] NSub1X)
    (ζ : EW) (dualVMRT : ι → EW) (liftCurve : ι → NSub1W) : Prop :=
  IsOpen (ampW : Set EW) ∧ (∃ A₀ : EW, A₀ ∈ ampW) ∧
  (ampW : Set EW) ⊆ closure (effW : Set EW) ∧
  Continuous pullback ∧ Set.MapsTo pullback (effX : Set EX) (effW : Set EW) ∧
  (∀ (D : EX) (γ : NSub1W), pairW (pullback D) γ = pairX D (curvePush γ)) ∧
  (∀ D ∈ closure (effX : Set EX), ∀ C ∈ movX, 0 ≤ pairX D C) ∧
  (∀ A ∈ ampW, -A ∉ closure (effW : Set EW)) ∧
  (∀ i : ι, dualVMRT i ∈ effW) ∧ (∀ i : ι, curvePush (liftCurve i) ∈ movX) ∧
  (∀ i : ι, pairW ζ (liftCurve i) ≤ 0) ∧ (∀ A ∈ ampW, ∀ i : ι, 0 < pairW A (liftCurve i)) ∧
  (∀ i j : ι, j ≠ i → 0 ≤ pairW (dualVMRT j) (liftCurve i)) ∧
  (∀ E ∈ effW, ∃ (m : ι → ℝ) (E' : EW),
    (∀ i, 0 ≤ m i) ∧ E' ∈ effW ∧ E = (∑ i, m i • dualVMRT i) + E' ∧
      ∀ i, 0 ≤ pairW E' (liftCurve i))

/-- Unfolding characterization of `IsDominatingDualVMRTFamily` as its conjunction of cone,
pullback, pairing, and stripping axioms. -/
@[grind =]
lemma isDominatingDualVMRTFamily_iff
    (effX : ConvexCone ℝ EX) (ampW effW : ConvexCone ℝ EW) (movX : PointedCone ℝ NSub1X)
    (pairX : EX →ₗ[ℝ] NSub1X →ₗ[ℝ] ℝ) (pairW : EW →ₗ[ℝ] NSub1W →ₗ[ℝ] ℝ)
    (pullback : EX →ₗ[ℝ] EW) (curvePush : NSub1W →ₗ[ℝ] NSub1X)
    (ζ : EW) (dualVMRT : ι → EW) (liftCurve : ι → NSub1W) :
    IsDominatingDualVMRTFamily effX ampW effW movX pairX pairW pullback curvePush ζ dualVMRT
      liftCurve ↔
      IsOpen (ampW : Set EW) ∧ (∃ A₀ : EW, A₀ ∈ ampW) ∧
      (ampW : Set EW) ⊆ closure (effW : Set EW) ∧
      Continuous pullback ∧ Set.MapsTo pullback (effX : Set EX) (effW : Set EW) ∧
      (∀ (D : EX) (γ : NSub1W), pairW (pullback D) γ = pairX D (curvePush γ)) ∧
      (∀ D ∈ closure (effX : Set EX), ∀ C ∈ movX, 0 ≤ pairX D C) ∧
      (∀ A ∈ ampW, -A ∉ closure (effW : Set EW)) ∧
      (∀ i : ι, dualVMRT i ∈ effW) ∧ (∀ i : ι, curvePush (liftCurve i) ∈ movX) ∧
      (∀ i : ι, pairW ζ (liftCurve i) ≤ 0) ∧ (∀ A ∈ ampW, ∀ i : ι, 0 < pairW A (liftCurve i)) ∧
      (∀ i j : ι, j ≠ i → 0 ≤ pairW (dualVMRT j) (liftCurve i)) ∧
      (∀ E ∈ effW, ∃ (m : ι → ℝ) (E' : EW),
        (∀ i, 0 ≤ m i) ∧ E' ∈ effW ∧ E = (∑ i, m i • dualVMRT i) + E' ∧
          ∀ i, 0 ≤ pairW E' (liftCurve i)) := Iff.rfl

private lemma mem_closure_sum_nonneg_smul_add [IsTopologicalAddGroup EW] [ContinuousConstSMul ℝ EW]
    (effW : ConvexCone ℝ EW) {v : ι → EW} (hv : ∀ i, v i ∈ closure (effW : Set EW))
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {R : EW} (hR : R ∈ closure (effW : Set EW)) :
    (∑ i, w i • v i) + R ∈ closure (effW : Set EW) := by
  classical
  have hsum : ∀ s : Finset ι, (∑ i ∈ s, w i • v i) + R ∈ closure (effW : Set EW) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hR
    | insert a s has ih =>
      rw [Finset.sum_insert has, add_assoc]
      rcases eq_or_lt_of_le (hw a) with ha0 | hapos
      · rw [← ha0, zero_smul, zero_add]; exact ih
      · exact effW.closure.add_mem (effW.closure.smul_mem hapos (hv a)) ih
  exact hsum Finset.univ

/-- **Kim–Kim–Lee / Hwang–Ramanathan Total Dual VMRT Obstruction**: if `IsDominatingDualVMRTFamily`
holds and $\sum_{i \in \iota} a_i \breve{\mathcal{C}}_i = k \zeta + \Pi^* D$ for $a_i \ge 0$
(some $a_{i_0} > 0$), $k > 0$, and $D \in \overline{\mathrm{eff}_X}$, then
$\zeta \notin \mathrm{int}(\overline{\mathrm{eff}_W})$. -/
theorem not_mem_interior_closure_of_sum_dualVMRT_eq
    [IsTopologicalAddGroup EW] [ContinuousSMul ℝ EW]
    {effX : ConvexCone ℝ EX} {ampW effW : ConvexCone ℝ EW} {movX : PointedCone ℝ NSub1X}
    {pairX : EX →ₗ[ℝ] NSub1X →ₗ[ℝ] ℝ} {pairW : EW →ₗ[ℝ] NSub1W →ₗ[ℝ] ℝ}
    {pullback : EX →ₗ[ℝ] EW} {curvePush : NSub1W →ₗ[ℝ] NSub1X}
    {ζ : EW} {dualVMRT : ι → EW} {liftCurve : ι → NSub1W}
    (hFam : IsDominatingDualVMRTFamily effX ampW effW movX pairX pairW pullback curvePush ζ
      dualVMRT liftCurve)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (ha_pos : ∃ i₀, 0 < a i₀)
    {k : ℝ} (hk : 0 < k) {D : EX} (hD : D ∈ closure (effX : Set EX))
    (hEq : ∑ i, a i • dualVMRT i = k • ζ + pullback D) :
    ζ ∉ interior (closure (effW : Set EW)) := by
  classical
  rcases hFam with ⟨hOpenW, hAmpW, hSubW, hCont, hMaps, hProj, hBDPP, hSalient, hDualEff, hMov,
    hZetaLe, hAmpPos, hOffDiag, hStrip⟩
  intro hBig
  -- Step 1: Decompose k • ζ as effective plus ample, then strip dual VMRT components.
  obtain ⟨E, hE, A, hA, hkEA⟩ :=
    (mem_interior_closure_iff_exists_add_mem_ample hOpenW hSubW hAmpW (k • ζ)).mp
      (smul_mem_interior_convexCone effW.closure hk hBig)
  obtain ⟨m, Erem, hm_nonneg, hErem_eff, hE_eq, hErem_nonneg⟩ := hStrip E hE
  -- Step 2: Select the minimal ratio ν = min_{a i > 0} (m i / a i) ≥ 0.
  let Spos : Finset ι := Finset.univ.filter fun i ↦ 0 < a i
  obtain ⟨i₀, hi₀⟩ := ha_pos
  obtain ⟨imin, himin_mem, himin_le⟩ := Spos.exists_min_image (fun i ↦ m i / a i)
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have haimin_pos : 0 < a imin := (Finset.mem_filter.mp himin_mem).2
  set ν := m imin / a imin
  have hν_nonneg : 0 ≤ ν := div_nonneg (hm_nonneg imin) (le_of_lt haimin_pos)
  have hcoeff_nonneg : ∀ i : ι, 0 ≤ m i - ν * a i := fun i ↦ by
    by_cases hi : 0 < a i
    · linarith [(le_div_iff₀ hi).mp (himin_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))]
    · simp [le_antisymm (not_lt.mp hi) (ha i), hm_nonneg i]
  -- Step 3: If ν ≥ 1, express -A in closure effW, contradicting salience.
  by_cases hν1 : 1 ≤ ν
  · have hma_nonneg : ∀ i : ι, 0 ≤ m i - a i := fun i ↦ by
      linarith [hcoeff_nonneg i, le_mul_of_one_le_left (ha i) hν1]
    have hNegA_eq : -A = (∑ i, (m i - a i) • dualVMRT i) + (Erem + pullback D) := by
      have hsum_split : ∑ i, m i • dualVMRT i =
          (∑ i, a i • dualVMRT i) + ∑ i, (m i - a i) • dualVMRT i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_smul, add_sub_cancel]
      rw [hEq] at hsum_split
      have hk2 : k • ζ = (k • ζ + pullback D + ∑ i, (m i - a i) • dualVMRT i) + Erem + A := by
        rw [← hsum_split, ← hE_eq, ← hkEA]
      refine (eq_neg_of_add_eq_zero_right ?_).symm
      calc A + ((∑ i, (m i - a i) • dualVMRT i) + (Erem + pullback D))
          = (k • ζ + pullback D + ∑ i, (m i - a i) • dualVMRT i + Erem + A) - k • ζ := by abel
        _ = k • ζ - k • ζ := by rw [← hk2]
        _ = 0 := sub_self _
    have hRem_peff : Erem + pullback D ∈ closure (effW : Set EW) :=
      effW.closure.add_mem (subset_closure hErem_eff)
        (pullback_mem_closure_of_mapsTo hCont hMaps hD)
    rw [← SetLike.mem_coe] at hA
    exact hSalient A hA (hNegA_eq ▸
      mem_closure_sum_nonneg_smul_add effW (fun i ↦ subset_closure (hDualEff i)) hma_nonneg
        hRem_peff)
  -- Step 4: If ν < 1, pair the residual relation with liftCurve imin to get 0 < 0.
  · have h1ν_nonneg : 0 ≤ (1 - ν) * k := mul_nonneg (by linarith) (le_of_lt hk)
    have hm_imin : m imin - ν * a imin = 0 := by
      dsimp [ν]; rw [div_mul_cancel₀ (m imin) haimin_pos.ne', sub_self]
    have hRel : ((1 - ν) * k) • ζ =
        ν • pullback D + (∑ i, (m i - ν * a i) • dualVMRT i) + Erem + A := by
      have hνEq : ∑ i, (ν * a i) • dualVMRT i = (ν * k) • ζ + ν • pullback D := by
        simpa [Finset.smul_sum, mul_smul, smul_add] using congrArg (fun x ↦ ν • x) hEq
      have hsum_diff : ∑ i, m i • dualVMRT i =
          (∑ i, (ν * a i) • dualVMRT i) + ∑ i, (m i - ν * a i) • dualVMRT i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_smul, add_sub_cancel]
      rw [hνEq] at hsum_diff
      have hk_expand : k • ζ =
          (ν * k) • ζ + ν • pullback D + (∑ i, (m i - ν * a i) • dualVMRT i) + Erem + A := by
        rw [hkEA, hE_eq, hsum_diff]
      calc ((1 - ν) * k) • ζ = k • ζ - (ν * k) • ζ := by rw [sub_mul, one_mul, sub_smul]
        _ = ν • pullback D + (∑ i, (m i - ν * a i) • dualVMRT i) + Erem + A := by
            conv_lhs => rw [hk_expand]
            abel
    set γ := liftCurve imin
    have hLHS_le : pairW (((1 - ν) * k) • ζ) γ ≤ 0 := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos h1ν_nonneg (hZetaLe imin)
    have hD_nonneg : 0 ≤ pairW (ν • pullback D) γ := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hProj D γ]
      exact mul_nonneg hν_nonneg (hBDPP D hD (curvePush γ) (hMov imin))
    have hSum_nonneg : 0 ≤ pairW (∑ i, (m i - ν * a i) • dualVMRT i) γ := by
      rw [show pairW (∑ i, (m i - ν * a i) • dualVMRT i) γ =
        ∑ i, pairW ((m i - ν * a i) • dualVMRT i) γ from map_sum (pairW.flip γ) _ _]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases hj : j = imin
      · subst hj; simp [hm_imin]
      · exact mul_nonneg (hcoeff_nonneg j) (hOffDiag imin j hj)
    have hRHS_pos : 0 < pairW
        (ν • pullback D + (∑ i, (m i - ν * a i) • dualVMRT i) + Erem + A) γ := by
      simp only [map_add, LinearMap.add_apply]
      linarith [hErem_nonneg imin, hAmpPos A hA imin]
    rw [hRel] at hLHS_le; linarith

/-- Specialization of `not_mem_interior_closure_of_sum_dualVMRT_eq` when $D = 0$. -/
theorem not_mem_interior_closure_of_sum_dualVMRT_eq_smul
    [IsTopologicalAddGroup EW] [ContinuousSMul ℝ EW]
    {effX : ConvexCone ℝ EX} {ampW effW : ConvexCone ℝ EW} {movX : PointedCone ℝ NSub1X}
    {pairX : EX →ₗ[ℝ] NSub1X →ₗ[ℝ] ℝ} {pairW : EW →ₗ[ℝ] NSub1W →ₗ[ℝ] ℝ}
    {pullback : EX →ₗ[ℝ] EW} {curvePush : NSub1W →ₗ[ℝ] NSub1X}
    {ζ : EW} {dualVMRT : ι → EW} {liftCurve : ι → NSub1W}
    (hFam : IsDominatingDualVMRTFamily effX ampW effW movX pairX pairW pullback curvePush ζ
      dualVMRT liftCurve) (hZero : (0 : EX) ∈ closure (effX : Set EX))
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (ha_pos : ∃ i₀, 0 < a i₀)
    {k : ℝ} (hk : 0 < k) (hEq : ∑ i, a i • dualVMRT i = k • ζ) :
    ζ ∉ interior (closure (effW : Set EW)) := by
  refine not_mem_interior_closure_of_sum_dualVMRT_eq hFam ha ha_pos hk hZero ?_
  simpa using hEq

end TotalDualVMRTObstruction

/-! ### 3. Künneth volume and quadrant dual VMRT witnesses -/

section VolumeAndDualVMRTWitnesses

/-- Künneth $2$-dimensional normalized volume limit $2 \max(d_1, 0) \max(d_2, 0)$ on
$\mathbb{P}^1 \times \mathbb{P}^1$. -/
theorem hasNormalizedVolumeLimit_p1ProdSectionDim (d : ℤ × ℤ) :
    HasNormalizedVolumeLimit 2
      (fun m : ℕ ↦ p1SectionDim ((m : ℤ) * d.1) * p1SectionDim ((m : ℤ) * d.2))
      (2 * max (d.1 : ℝ) 0 * max (d.2 : ℝ) 0) := by
  have hprod := (hasNormalizedVolumeLimit_p1SectionDim d.1).mul_choose
    (hasNormalizedVolumeLimit_p1SectionDim d.2)
  have hchoose : ((1 + 1).choose 1 : ℝ) = 2 := by norm_num
  rwa [hchoose] at hprod

/-- Künneth section-volume witness: bidegree $(1, 1)$ has $2$-dimensional volume limit $2$. -/
theorem hasNormalizedVolumeLimit_splitZeta_one :
    HasNormalizedVolumeLimit 2 (fun m : ℕ ↦ p1SectionDim (m : ℤ) * p1SectionDim (m : ℤ)) 2 := by
  simpa using hasNormalizedVolumeLimit_p1ProdSectionDim (1, 1)

/-- Non-tautology witness for `HasNormalizedVolumeLimit` on bidegree $(1, 1)$. -/
theorem not_hasNormalizedVolumeLimit_splitZeta_one_zero :
    ¬ HasNormalizedVolumeLimit 2 (fun m : ℕ ↦ p1SectionDim (m : ℤ) * p1SectionDim (m : ℤ)) 0 := by
  intro h0; have heq := hasNormalizedVolumeLimit_splitZeta_one.unique h0; norm_num at heq

/-- Standard bilinear dot-product pairing on $\mathbb{R} \times \mathbb{R}$. -/
def prodDotPair : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun d :=
    { toFun := fun c ↦ d.1 * c.1 + d.2 * c.2
      map_add' := fun c₁ c₂ ↦ by dsimp; ring
      map_smul' := fun r c ↦ by dsimp; ring }
  map_add' d₁ d₂ := LinearMap.ext fun c ↦ by dsimp; ring
  map_smul' r d := LinearMap.ext fun c ↦ by dsimp; ring

/-- Evaluation of `prodDotPair` on pairs: `prodDotPair d c = d.1 * c.1 + d.2 * c.2`. -/
@[simp, grind =] lemma prodDotPair_apply (d c : ℝ × ℝ) :
    prodDotPair d c = d.1 * c.1 + d.2 * c.2 := by rfl

/-- Distinct horizontal rational curve lifts $\widetilde{C}_0 = (1, 0)$ and
$\widetilde{C}_1 = (2, 0)$ indexed by `Fin 2`. -/
def quadrantBoundaryLift (i : Fin 2) : ℝ × ℝ := ((i.1 : ℝ) + 1, 0)

/-- Unfolding lemma for `quadrantBoundaryLift`:
`quadrantBoundaryLift i = ((i.1 : ℝ) + 1, 0)`. -/
@[grind =] lemma quadrantBoundaryLift_apply (i : Fin 2) :
    quadrantBoundaryLift i = ((i.1 : ℝ) + 1, 0) := by rfl

/-- Positive nontrivial witness for `IsDominatingDualVMRTFamily` over `Fin 2` on `splitZeta 0`. -/
theorem isDominatingDualVMRTFamily_quadrantBoundary :
    IsDominatingDualVMRTFamily nonnegHalfLineCone quadrantAmpleCone quadrantEffectiveCone
      (PointedCone.hull ℝ {(1 : ℝ)}) (LinearMap.mul ℝ ℝ) prodDotPair
      (LinearMap.inl ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) (splitZeta 0)
      (fun _ : Fin 2 ↦ splitZeta 0) quadrantBoundaryLift := by
  refine ⟨isOpen_quadrantAmpleCone, ⟨(1, 1), by simp⟩, ?_, continuous_id.prodMk continuous_const,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ hp
    rw [SetLike.mem_coe, mem_quadrantAmpleCone_iff] at hp
    exact subset_closure (mem_quadrantEffectiveCone_iff (x, y) |>.mpr ⟨hp.1.le, hp.2.le⟩)
  · intro x hx
    rw [SetLike.mem_coe, mem_nonnegHalfLineCone_iff] at hx
    exact (mem_quadrantEffectiveCone_iff (x, 0)).mpr ⟨hx, le_rfl⟩
  · intro D γ; simp
  · intro D hD C hC
    rw [closure_nonnegHalfLineCone, SetLike.mem_coe, mem_nonnegHalfLineCone_iff] at hD
    have hC_nonneg : 0 ≤ C := by
      refine Submodule.span_induction (fun y hy ↦ ?_) le_rfl
        (fun _ _ _ _ h₁ h₂ ↦ add_nonneg h₁ h₂) (fun r _ _ h₁ ↦ mul_nonneg r.2 h₁) hC
      rcases Set.mem_singleton_iff.mp hy with rfl; exact zero_le_one
    exact mul_nonneg hD hC_nonneg
  · rintro ⟨a, b⟩ hA hneg
    rw [mem_quadrantAmpleCone_iff] at hA
    rw [closure_quadrantEffectiveCone, SetLike.mem_coe, mem_quadrantEffectiveCone_iff] at hneg
    dsimp at hA hneg; linarith [hA.1, hneg.1]
  · intro _; simp
  · intro i
    have h1 : (1 : ℝ) ∈ PointedCone.hull ℝ {(1 : ℝ)} :=
      PointedCone.subset_hull (Set.mem_singleton (1 : ℝ))
    fin_cases i
    · simp [quadrantBoundaryLift_apply]
    · simp only [Fin.mk_one, quadrantBoundaryLift_apply, Fin.val_one, Nat.cast_one,
        LinearMap.fst_apply]
      exact Submodule.add_mem _ h1 h1
  · intro _; simp [quadrantBoundaryLift_apply]
  · rintro ⟨a, b⟩ hA i
    rw [mem_quadrantAmpleCone_iff] at hA
    simp only [prodDotPair_apply, quadrantBoundaryLift_apply, mul_zero, add_zero]
    exact mul_pos hA.1 (by positivity)
  · intro _ _ _; simp [quadrantBoundaryLift_apply]
  · rintro ⟨e₁, e₂⟩ he
    rw [mem_quadrantEffectiveCone_iff] at he
    refine ⟨fun i ↦ if i = 0 then e₂ else 0, (e₁, 0), ?_,
      (mem_quadrantEffectiveCone_iff _).mpr ⟨he.1, le_rfl⟩, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [he.2]
    · ext <;> simp
    · intro i
      simp only [prodDotPair_apply, quadrantBoundaryLift_apply, zero_mul, add_zero]
      exact mul_nonneg he.1 (by positivity)

/-- Kim–Kim–Lee linear relation
$\breve{\mathcal{C}}_0 + \breve{\mathcal{C}}_1 = 2\zeta_0 + \Pi^*(0)$
for the boundary total dual VMRT family on `splitZeta 0`. -/
theorem quadrantBoundary_sum_dualVMRT_eq :
    (∑ _ : Fin 2, (1 : ℝ) • splitZeta 0) =
      (2 : ℝ) • splitZeta 0 + (LinearMap.inl ℝ ℝ ℝ) 0 := by
  ext <;> norm_num

/-- Non-tautology witness for `IsDominatingDualVMRTFamily`: diagonal curve lifts $(1, 1)$ violate
$(\zeta \cdot \widetilde{C}_i)_W \le 0$. -/
theorem not_isDominatingDualVMRTFamily_quadrantDiag :
    ¬ IsDominatingDualVMRTFamily nonnegHalfLineCone quadrantAmpleCone quadrantEffectiveCone
      (PointedCone.hull ℝ {(1 : ℝ)}) (LinearMap.mul ℝ ℝ) prodDotPair
      (LinearMap.inl ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) (splitZeta 0)
      (fun _ : Fin 2 ↦ splitZeta 0) (fun _ : Fin 2 ↦ (1, 1)) := by
  intro hFam
  have hle : prodDotPair (splitZeta 0) (1, 1) ≤ 0 := hFam.2.2.2.2.2.2.2.2.2.2.1 0
  norm_num at hle

end VolumeAndDualVMRTWitnesses

end PaperLib.AlgebraicGeometry.ProjectiveBundle

end
