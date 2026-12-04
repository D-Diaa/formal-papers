module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sharp Gårding Coercivity, Fefferman–Phong Gain, and Paradifferential Energy Forms

Log-convex Sobolev Hilbert scales, Gårding lower bounds with fractional or integer gain
(Lax–Nirenberg sharp Gårding at $\sigma = 1$ and Fefferman–Phong at $\sigma = 2$), Friedrichs
sum-of-squares positivity, strict elliptic Gårding coercivity via log-convex interpolation, shifted
Lax–Milgram stability, dyadic Hilbert realizations on `lp (fun _ : ℕ ↦ ℂ) 2`, and symmetrized
Duhamel–Grönwall energy bounds for skew-principal evolution equations.

## Main declarations

- `Microlocal.SobolevEnergyScale`, `Microlocal.HasGardingLowerBoundWith`,
  `Microlocal.HasGardingLowerBound`, `Microlocal.HasSharpGarding`, `Microlocal.HasFeffermanPhong`.
- `Microlocal.re_inner_ge_sum_sq_sub_of_remainder`,
  `Microlocal.SobolevEnergyScale.exists_strict_elliptic_garding_coercivity`,
  `Microlocal.shiftedOp`, `Microlocal.norm_embed_le_shiftedOp`, `Microlocal.injective_shiftedOp`.
- `Microlocal.dyadicEmbed`, `Microlocal.dyadicSobolevSeminorm`, `Microlocal.dyadicEnergyScale`,
  `Microlocal.dyadicMultiplierOp`, `Microlocal.hasGardingLowerBound_dyadicMultiplierOp`,
  `Microlocal.not_hasGardingLowerBound_neg_dyadicPow`,
  `Microlocal.not_hasGardingLowerBoundWith_neg_dyadicPow`,
  `Microlocal.not_hasSharpGarding_neg_dyadicPow`.
- `Microlocal.norm_sq_le_duhamel_of_skew_evolution_within`,
  `Microlocal.norm_sq_le_gronwall_of_skew_evolution_within`,
  `Microlocal.norm_sq_le_duhamel_of_skew_evolution`,
  `Microlocal.norm_sq_le_gronwall_of_skew_evolution`.
-/

@[expose] public section

open scoped ENNReal

namespace Microlocal

/-! ### Log-Convex Sobolev Hilbert Scales and Gårding Gain -/

/-- Log-convex Sobolev energy scale on a core `Core` embedded injectively in `H`, with real-indexed
$\mathbb{C}$-seminorms obeying pivot compatibility, monotonicity, duality, and interpolation. -/
@[ext]
structure SobolevEnergyScale (Core H : Type*) [AddCommGroup Core] [Module ℂ Core]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- Injective $\mathbb{C}$-linear embedding $\iota : \mathrm{Core} \to H$ of the smooth core. -/
  embed : Core →ₗ[ℂ] H
  /-- Real-indexed family of Sobolev $\mathbb{C}$-seminorms $(\|\cdot\|_s)_{s \in \mathbb{R}}$. -/
  sobolevNorm : ℝ → Seminorm ℂ Core
  /-- Injectivity of the core embedding $\iota$. -/
  embed_injective : Function.Injective embed
  /-- Pivot compatibility $\|u\|_0 = \|\iota(u)\|_H$ for all $u \in \mathrm{Core}$. -/
  sobolevNorm_zero : ∀ u : Core, sobolevNorm 0 u = ‖embed u‖
  /-- Order monotonicity $\|u\|_{s_1} \le \|u\|_{s_2}$ whenever $s_1 \le s_2$. -/
  sobolevNorm_mono : ∀ ⦃s₁ s₂ : ℝ⦄, s₁ ≤ s₂ → sobolevNorm s₁ ≤ sobolevNorm s₂
  /-- Duality pairing $|\langle \iota(u), \iota(v)\rangle_H| \le \|u\|_s \|v\|_{-s}$. -/
  norm_inner_le_dual :
    ∀ (s : ℝ) (u v : Core), ‖inner ℂ (embed u) (embed v)‖ ≤ sobolevNorm s u * sobolevNorm (-s) v
  /-- Log-convex interpolation $\|u\|_{(1-\theta)s_0 + \theta s_1} \le \|u\|_{s_0}^{1-\theta}
  \|u\|_{s_1}^\theta$ for $\theta \in [0, 1]$. -/
  sobolevNorm_interp :
    ∀ (s₀ s₁ θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∀ u : Core,
      sobolevNorm ((1 - θ) * s₀ + θ * s₁) u ≤ sobolevNorm s₀ u ^ (1 - θ) * sobolevNorm s₁ u ^ θ

section ScaleAPI

variable {Core H : Type*} [AddCommGroup Core] [Module ℂ Core]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Simplification rule $\|u\|_0 = \|\iota(u)\|_H$ for the pivot Sobolev seminorm. -/
@[simp, grind =] lemma SobolevEnergyScale.sobolevNorm_zero_apply (E : SobolevEnergyScale Core H)
    (u : Core) : E.sobolevNorm 0 u = ‖E.embed u‖ := E.sobolevNorm_zero u

/-- Zero-kernel characterization $\iota(u) = 0 \iff u = 0$ of the injective core embedding. -/
@[simp, grind =] lemma SobolevEnergyScale.embed_eq_zero_iff (E : SobolevEnergyScale Core H)
    {u : Core} : E.embed u = 0 ↔ u = 0 :=
  ⟨fun h ↦ E.embed_injective (h.trans E.embed.map_zero.symm), fun h ↦ by simp [h]⟩

/-- Nonnegativity of each Sobolev seminorm $\|u\|_s \ge 0$. -/
theorem SobolevEnergyScale.sobolevNorm_nonneg (E : SobolevEnergyScale Core H) (s : ℝ) (u : Core) :
    0 ≤ E.sobolevNorm s u := apply_nonneg (E.sobolevNorm s) u

/-- Pointwise monotonicity $\|u\|_{s_1} \le \|u\|_{s_2}$ for $s_1 \le s_2$. -/
theorem SobolevEnergyScale.sobolevNorm_le_sobolevNorm (E : SobolevEnergyScale Core H)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (u : Core) : E.sobolevNorm s₁ u ≤ E.sobolevNorm s₂ u :=
  E.sobolevNorm_mono hs u

/-- Squared pointwise monotonicity $\|u\|_{s_1}^2 \le \|u\|_{s_2}^2$ for $s_1 \le s_2$. -/
theorem SobolevEnergyScale.sobolevNorm_sq_le_sobolevNorm_sq (E : SobolevEnergyScale Core H)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (u : Core) : E.sobolevNorm s₁ u ^ 2 ≤ E.sobolevNorm s₂ u ^ 2 :=
  pow_le_pow_left₀ (E.sobolevNorm_nonneg s₁ u) (E.sobolevNorm_le_sobolevNorm hs u) 2

/-- Real-part duality bound $|\mathrm{Re}\,\langle \iota(u), \iota(v)\rangle_H| \le
\|u\|_s \|v\|_{-s}$. -/
theorem SobolevEnergyScale.abs_re_inner_le_dual (E : SobolevEnergyScale Core H)
    (s : ℝ) (u v : Core) :
    |(inner ℂ (E.embed u) (E.embed v)).re| ≤ E.sobolevNorm s u * E.sobolevNorm (-s) v :=
  (Complex.abs_re_le_norm _).trans (E.norm_inner_le_dual s u v)

/-- Squared log-convex interpolation
$\|u\|_{(1-\theta)s_0 + \theta s_1}^2 \le (\|u\|_{s_0}^2)^{1-\theta} (\|u\|_{s_1}^2)^\theta$ for
$\theta \in [0, 1]$. -/
theorem SobolevEnergyScale.sobolevNorm_sq_interp (E : SobolevEnergyScale Core H)
    (s₀ s₁ θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (u : Core) :
    E.sobolevNorm ((1 - θ) * s₀ + θ * s₁) u ^ 2 ≤
      (E.sobolevNorm s₀ u ^ 2) ^ (1 - θ) * (E.sobolevNorm s₁ u ^ 2) ^ θ := by
  set a : ℝ := E.sobolevNorm s₀ u; set b : ℝ := E.sobolevNorm s₁ u
  have ha : 0 ≤ a := E.sobolevNorm_nonneg s₀ u; have hb : 0 ≤ b := E.sobolevNorm_nonneg s₁ u
  refine (pow_le_pow_left₀ (E.sobolevNorm_nonneg _ u)
    (E.sobolevNorm_interp s₀ s₁ θ hθ₀ hθ₁ u) 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (a ^ (1 - θ)) 2, ← Real.rpow_natCast (b ^ θ) 2,
    ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← Real.rpow_natCast a 2, ← Real.rpow_natCast b 2,
    ← Real.rpow_mul ha, ← Real.rpow_mul hb]
  ring_nf

/-- Quantitative Gårding lower bound $0 \le C$ and $\mathrm{Re}\,\langle \iota(u), P u\rangle_H \ge
-C \|u\|_{(m-\sigma)/2}^2$ on `Core`. -/
def HasGardingLowerBoundWith (E : SobolevEnergyScale Core H) (m σ C : ℝ)
    (P : Core →ₗ[ℂ] H) : Prop :=
  0 ≤ C ∧ ∀ u : Core, -C * E.sobolevNorm ((m - σ) / 2) u ^ 2 ≤ (inner ℂ (E.embed u) (P u)).re

/-- Definitional unfolding of `HasGardingLowerBoundWith`. -/
lemma hasGardingLowerBoundWith_def (E : SobolevEnergyScale Core H) (m σ C : ℝ)
    (P : Core →ₗ[ℂ] H) : HasGardingLowerBoundWith E m σ C P =
      (0 ≤ C ∧ ∀ u, -C * E.sobolevNorm ((m - σ) / 2) u ^ 2 ≤ (inner ℂ (E.embed u) (P u)).re) := rfl

/-- Equivalence expanding `HasGardingLowerBoundWith` into its nonnegativity and quadratic-form
inequality. -/
@[simp, grind =] lemma hasGardingLowerBoundWith_iff (E : SobolevEnergyScale Core H) (m σ C : ℝ)
    (P : Core →ₗ[ℂ] H) : HasGardingLowerBoundWith E m σ C P ↔
      0 ≤ C ∧ ∀ u, -C * E.sobolevNorm ((m - σ) / 2) u ^ 2 ≤ (inner ℂ (E.embed u) (P u)).re :=
  Iff.rfl

/-- Gårding lower bound of order `m` with gain `σ`: $\exists C \ge 0$,
$\mathrm{Re}\,\langle \iota(u), P u\rangle_H \ge -C \|u\|_{(m-\sigma)/2}^2$ on `Core`. -/
def HasGardingLowerBound (E : SobolevEnergyScale Core H) (m σ : ℝ) (P : Core →ₗ[ℂ] H) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : Core, -C * E.sobolevNorm ((m - σ) / 2) u ^ 2 ≤ (inner ℂ (E.embed u) (P u)).re

/-- Definitional unfolding of `HasGardingLowerBound`. -/
lemma hasGardingLowerBound_def (E : SobolevEnergyScale Core H) (m σ : ℝ) (P : Core →ₗ[ℂ] H) :
    HasGardingLowerBound E m σ P = ∃ C : ℝ, 0 ≤ C ∧
      ∀ u, -C * E.sobolevNorm ((m - σ) / 2) u ^ 2 ≤ (inner ℂ (E.embed u) (P u)).re := rfl

/-- Equivalence expanding `HasGardingLowerBound` into the existence of a nonnegative Gårding
constant. -/
@[simp, grind =] lemma hasGardingLowerBound_iff (E : SobolevEnergyScale Core H) (m σ : ℝ)
    (P : Core →ₗ[ℂ] H) : HasGardingLowerBound E m σ P ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ u, -C * E.sobolevNorm ((m - σ) / 2) u ^ 2 ≤ (inner ℂ (E.embed u) (P u)).re := Iff.rfl

/-- Equivalence between `HasGardingLowerBound` and `∃ C, HasGardingLowerBoundWith`. -/
theorem hasGardingLowerBound_iff_exists_with (E : SobolevEnergyScale Core H) (m σ : ℝ)
    (P : Core →ₗ[ℂ] H) :
    HasGardingLowerBound E m σ P ↔ ∃ C : ℝ, HasGardingLowerBoundWith E m σ C P := Iff.rfl

/-- Lax–Nirenberg sharp Gårding inequality of order `m` ($\sigma = 1$ gain). -/
def HasSharpGarding (E : SobolevEnergyScale Core H) (m : ℝ) (P : Core →ₗ[ℂ] H) : Prop :=
  HasGardingLowerBound E m 1 P

/-- Definitional unfolding of `HasSharpGarding` as `HasGardingLowerBound` with gain `1`. -/
lemma hasSharpGarding_def (E : SobolevEnergyScale Core H) (m : ℝ) (P : Core →ₗ[ℂ] H) :
    HasSharpGarding E m P = HasGardingLowerBound E m 1 P := rfl

/-- Equivalence characterizing `HasSharpGarding` as `HasGardingLowerBound` at gain $\sigma = 1$. -/
@[simp, grind =] lemma hasSharpGarding_iff (E : SobolevEnergyScale Core H) (m : ℝ)
    (P : Core →ₗ[ℂ] H) : HasSharpGarding E m P ↔ HasGardingLowerBound E m 1 P := Iff.rfl

/-- Fefferman–Phong inequality of order `m` ($\sigma = 2$ gain). -/
def HasFeffermanPhong (E : SobolevEnergyScale Core H) (m : ℝ) (P : Core →ₗ[ℂ] H) : Prop :=
  HasGardingLowerBound E m 2 P

/-- Definitional unfolding of `HasFeffermanPhong` as `HasGardingLowerBound` with gain `2`. -/
lemma hasFeffermanPhong_def (E : SobolevEnergyScale Core H) (m : ℝ) (P : Core →ₗ[ℂ] H) :
    HasFeffermanPhong E m P = HasGardingLowerBound E m 2 P := rfl

/-- Equivalence characterizing `HasFeffermanPhong` as `HasGardingLowerBound` at gain
$\sigma = 2$. -/
@[simp, grind =] lemma hasFeffermanPhong_iff (E : SobolevEnergyScale Core H) (m : ℝ)
    (P : Core →ₗ[ℂ] H) : HasFeffermanPhong E m P ↔ HasGardingLowerBound E m 2 P := Iff.rfl

/-- Every quantitative bound `HasGardingLowerBoundWith` witnesses `HasGardingLowerBound`. -/
theorem HasGardingLowerBoundWith.hasGardingLowerBound {E : SobolevEnergyScale Core H}
    {m σ C : ℝ} {P : Core →ₗ[ℂ] H} (h : HasGardingLowerBoundWith E m σ C P) :
    HasGardingLowerBound E m σ P := ⟨C, h.1, h.2⟩

/-- Zero operator satisfies `HasGardingLowerBoundWith` with constant `0`. -/
theorem hasGardingLowerBoundWith_zero (E : SobolevEnergyScale Core H) (m σ : ℝ) :
    HasGardingLowerBoundWith E m σ 0 (0 : Core →ₗ[ℂ] H) := ⟨le_rfl, fun _ ↦ by simp⟩

/-- Zero operator satisfies `HasGardingLowerBound` for every order `m` and gain `σ`. -/
theorem hasGardingLowerBound_zero (E : SobolevEnergyScale Core H) (m σ : ℝ) :
    HasGardingLowerBound E m σ (0 : Core →ₗ[ℂ] H) := ⟨0, le_rfl, fun _ ↦ by simp⟩

/-- Pointwise nonnegative real quadratic form implies `HasGardingLowerBoundWith` with `C = 0`. -/
theorem hasGardingLowerBoundWith_of_re_inner_nonneg {E : SobolevEnergyScale Core H}
    {m σ : ℝ} {P : Core →ₗ[ℂ] H} (hP : ∀ u : Core, 0 ≤ (inner ℂ (E.embed u) (P u)).re) :
    HasGardingLowerBoundWith E m σ 0 P := ⟨le_rfl, fun u ↦ by simpa using hP u⟩

/-- Any operator with pointwise nonnegative real quadratic form satisfies `HasGardingLowerBound`. -/
theorem hasGardingLowerBound_of_re_inner_nonneg {E : SobolevEnergyScale Core H}
    {m σ : ℝ} {P : Core →ₗ[ℂ] H} (hP : ∀ u : Core, 0 ≤ (inner ℂ (E.embed u) (P u)).re) :
    HasGardingLowerBound E m σ P :=
  (hasGardingLowerBoundWith_of_re_inner_nonneg hP).hasGardingLowerBound

/-- The core embedding $\iota$ satisfies `HasGardingLowerBound` for every order and gain. -/
theorem hasGardingLowerBound_embed (E : SobolevEnergyScale Core H) (m σ : ℝ) :
    HasGardingLowerBound E m σ E.embed :=
  hasGardingLowerBound_of_re_inner_nonneg fun u ↦ by
    rw [show (inner ℂ (E.embed u) (E.embed u)).re = ‖E.embed u‖ ^ 2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) (E.embed u)]
    exact sq_nonneg _

/-- Monotonicity of `HasGardingLowerBoundWith` in constant `C` and decreasing gain $\sigma$. -/
theorem HasGardingLowerBoundWith.mono {E : SobolevEnergyScale Core H}
    {m σ₁ σ₂ C₁ C₂ : ℝ} {P : Core →ₗ[ℂ] H}
    (h : HasGardingLowerBoundWith E m σ₂ C₁ P) (hσ : σ₁ ≤ σ₂) (hC : C₁ ≤ C₂) :
    HasGardingLowerBoundWith E m σ₁ C₂ P := by
  refine ⟨h.1.trans hC, fun u ↦ ?_⟩
  have hmul : C₁ * E.sobolevNorm ((m - σ₂) / 2) u ^ 2 ≤ C₂ * E.sobolevNorm ((m - σ₁) / 2) u ^ 2 :=
    (mul_le_mul_of_nonneg_left (E.sobolevNorm_sq_le_sobolevNorm_sq (by linarith) u) h.1).trans
      (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  linarith [h.2 u]

/-- Gain monotonicity: `HasGardingLowerBound` at gain $\sigma_2$ implies gain $\sigma_1 \le
\sigma_2$. -/
theorem HasGardingLowerBound.mono_gain {E : SobolevEnergyScale Core H}
    {m σ₁ σ₂ : ℝ} {P : Core →ₗ[ℂ] H}
    (h : HasGardingLowerBound E m σ₂ P) (hσ : σ₁ ≤ σ₂) : HasGardingLowerBound E m σ₁ P := by
  rcases h with ⟨C, hC, hP⟩
  exact (HasGardingLowerBoundWith.mono ⟨hC, hP⟩ hσ le_rfl).hasGardingLowerBound

/-- Order monotonicity of `HasGardingLowerBound` for $m_1 \le m_2$. -/
theorem HasGardingLowerBound.mono_order {E : SobolevEnergyScale Core H}
    {m₁ m₂ σ : ℝ} {P : Core →ₗ[ℂ] H}
    (h : HasGardingLowerBound E m₁ σ P) (hm : m₁ ≤ m₂) : HasGardingLowerBound E m₂ σ P := by
  rcases h with ⟨C, hC, hP⟩
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hsq := E.sobolevNorm_sq_le_sobolevNorm_sq (s₁ := (m₁ - σ) / 2) (s₂ := (m₂ - σ) / 2)
    (by linarith) u
  linarith [hP u, mul_le_mul_of_nonneg_left hsq hC]

/-- Addition closure for quantitative Gårding lower bounds. -/
theorem HasGardingLowerBoundWith.add {E : SobolevEnergyScale Core H}
    {m σ C₁ C₂ : ℝ} {P₁ P₂ : Core →ₗ[ℂ] H}
    (h₁ : HasGardingLowerBoundWith E m σ C₁ P₁) (h₂ : HasGardingLowerBoundWith E m σ C₂ P₂) :
    HasGardingLowerBoundWith E m σ (C₁ + C₂) (P₁ + P₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun u ↦ ?_⟩
  rw [LinearMap.add_apply, inner_add_right, Complex.add_re]
  linarith [h₁.2 u, h₂.2 u]

/-- Addition closure for `HasGardingLowerBound`. -/
theorem HasGardingLowerBound.add {E : SobolevEnergyScale Core H}
    {m σ : ℝ} {P₁ P₂ : Core →ₗ[ℂ] H}
    (h₁ : HasGardingLowerBound E m σ P₁) (h₂ : HasGardingLowerBound E m σ P₂) :
    HasGardingLowerBound E m σ (P₁ + P₂) := by
  rcases h₁ with ⟨C₁, hC₁, hP₁⟩; rcases h₂ with ⟨C₂, hC₂, hP₂⟩
  exact (HasGardingLowerBoundWith.add ⟨hC₁, hP₁⟩ ⟨hC₂, hP₂⟩).hasGardingLowerBound

/-- Nonnegative real scalar multiplication closure for `HasGardingLowerBoundWith`. -/
theorem HasGardingLowerBoundWith.smul_of_nonneg {E : SobolevEnergyScale Core H}
    {m σ C a : ℝ} {P : Core →ₗ[ℂ] H} (ha : 0 ≤ a) (h : HasGardingLowerBoundWith E m σ C P) :
    HasGardingLowerBoundWith E m σ (a * C) ((a : ℂ) • P) := by
  refine ⟨mul_nonneg ha h.1, fun u ↦ ?_⟩
  rw [LinearMap.smul_apply, inner_smul_right,
    show ((a : ℂ) * inner ℂ (E.embed u) (P u)).re = a * (inner ℂ (E.embed u) (P u)).re by simp]
  linarith [mul_le_mul_of_nonneg_left (h.2 u) ha]

/-- Nonnegative real scalar multiplication closure for `HasGardingLowerBound`. -/
theorem HasGardingLowerBound.smul_of_nonneg {E : SobolevEnergyScale Core H}
    {m σ a : ℝ} {P : Core →ₗ[ℂ] H} (ha : 0 ≤ a) (h : HasGardingLowerBound E m σ P) :
    HasGardingLowerBound E m σ ((a : ℂ) • P) := by
  rcases h with ⟨C, hC, hP⟩
  exact (HasGardingLowerBoundWith.smul_of_nonneg ha ⟨hC, hP⟩).hasGardingLowerBound

/-- Fefferman–Phong gain ($\sigma = 2$) implies Lax–Nirenberg sharp Gårding ($\sigma = 1$). -/
theorem HasFeffermanPhong.hasSharpGarding {E : SobolevEnergyScale Core H}
    {m : ℝ} {P : Core →ₗ[ℂ] H} (h : HasFeffermanPhong E m P) : HasSharpGarding E m P :=
  HasGardingLowerBound.mono_gain h (by norm_num)
end ScaleAPI

/-! ### Friedrichs Sum-of-Squares Positivity, Strict Elliptic Coercivity, and Lax–Milgram Shifts -/

section CoercivityAndShifts

variable {Core H : Type*} [AddCommGroup Core] [Module ℂ Core]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Friedrichs sum-of-squares lower bound**: if $\mathrm{Re}\,\langle \iota(u), P u\rangle_H =
\sum_{k \in s} \|A_k u\|_H^2 + \mathrm{Re}\,\langle \iota(u), \iota(R u)\rangle_H$ with remainder
$\|R u\|_{-(m-\sigma)/2} \le C_R \|u\|_{(m-\sigma)/2}$, then
$\mathrm{Re}\,\langle \iota(u), P u\rangle_H \ge \sum_{k \in s} \|A_k u\|_H^2 -
C_R \|u\|_{(m-\sigma)/2}^2$. -/
theorem re_inner_ge_sum_sq_sub_of_remainder {ι : Type*} (E : SobolevEnergyScale Core H)
    {m σ C_R : ℝ} {P : Core →ₗ[ℂ] H} (s : Finset ι) (A : ι → (Core →ₗ[ℂ] H))
    (R : Core →ₗ[ℂ] Core)
    (hR : ∀ u : Core, E.sobolevNorm (-(m - σ) / 2) (R u) ≤ C_R * E.sobolevNorm ((m - σ) / 2) u)
    (hdecomp : ∀ u : Core,
      (inner ℂ (E.embed u) (P u)).re =
        (∑ k ∈ s, ‖A k u‖ ^ 2) + (inner ℂ (E.embed u) (E.embed (R u))).re)
    (u : Core) :
    (∑ k ∈ s, ‖A k u‖ ^ 2) - C_R * E.sobolevNorm ((m - σ) / 2) u ^ 2 ≤
      (inner ℂ (E.embed u) (P u)).re := by
  have hdual := E.abs_re_inner_le_dual ((m - σ) / 2) u (R u)
  rw [show -((m - σ) / 2) = -(m - σ) / 2 by ring] at hdual
  have hrem : |(inner ℂ (E.embed u) (E.embed (R u))).re| ≤
      C_R * E.sobolevNorm ((m - σ) / 2) u ^ 2 :=
    (hdual.trans (mul_le_mul_of_nonneg_left (hR u) (E.sobolevNorm_nonneg _ u))).trans_eq (by ring)
  linarith [hdecomp u, neg_abs_le (inner ℂ (E.embed u) (E.embed (R u))).re, hrem]

/-- Quantitative Gårding bound with constant `C_R` from a Friedrichs sum-of-squares form. -/
theorem hasGardingLowerBoundWith_of_sum_sq_remainder {ι : Type*} (E : SobolevEnergyScale Core H)
    {m σ C_R : ℝ} (hCR : 0 ≤ C_R) {P : Core →ₗ[ℂ] H} (s : Finset ι) (A : ι → (Core →ₗ[ℂ] H))
    (R : Core →ₗ[ℂ] Core)
    (hR : ∀ u : Core, E.sobolevNorm (-(m - σ) / 2) (R u) ≤ C_R * E.sobolevNorm ((m - σ) / 2) u)
    (hdecomp : ∀ u : Core,
      (inner ℂ (E.embed u) (P u)).re =
        (∑ k ∈ s, ‖A k u‖ ^ 2) + (inner ℂ (E.embed u) (E.embed (R u))).re) :
    HasGardingLowerBoundWith E m σ C_R P :=
  ⟨hCR, fun u ↦ by linarith [re_inner_ge_sum_sq_sub_of_remainder E s A R hR hdecomp u,
    Finset.sum_nonneg fun k (_ : k ∈ s) ↦ sq_nonneg ‖A k u‖]⟩

/-- Existential `HasGardingLowerBound` from a Friedrichs sum-of-squares decomposition. -/
theorem hasGardingLowerBound_of_sum_sq_remainder {ι : Type*} (E : SobolevEnergyScale Core H)
    {m σ C_R : ℝ} (hCR : 0 ≤ C_R) {P : Core →ₗ[ℂ] H} (s : Finset ι) (A : ι → (Core →ₗ[ℂ] H))
    (R : Core →ₗ[ℂ] Core)
    (hR : ∀ u : Core, E.sobolevNorm (-(m - σ) / 2) (R u) ≤ C_R * E.sobolevNorm ((m - σ) / 2) u)
    (hdecomp : ∀ u : Core,
      (inner ℂ (E.embed u) (P u)).re =
        (∑ k ∈ s, ‖A k u‖ ^ 2) + (inner ℂ (E.embed u) (E.embed (R u))).re) :
    HasGardingLowerBound E m σ P :=
  (hasGardingLowerBoundWith_of_sum_sq_remainder E hCR s A R hR hdecomp).hasGardingLowerBound

/-- **Strict elliptic Gårding coercivity via log-convex interpolation** for $Q = \alpha \Lambda + P$
with $\alpha > 0$, $\mathrm{Re}\,\langle \iota(u), \Lambda u\rangle_H \ge \|u\|_{m/2}^2$, and gain
$\sigma > 0$ on $P$, every $\varepsilon \in (0, \alpha)$ and $s_0 < m/2$ admit $C_\varepsilon \ge 0$
with $\mathrm{Re}\,\langle \iota(u), Q u\rangle_H \ge (\alpha - \varepsilon)\|u\|_{m/2}^2 -
C_\varepsilon \|u\|_{s_0}^2$. -/
theorem SobolevEnergyScale.exists_strict_elliptic_garding_coercivity
    (E : SobolevEnergyScale Core H) {m σ α ε s₀ : ℝ} {Λ P Q : Core →ₗ[ℂ] H}
    (hQ : Q = (α : ℂ) • Λ + P) (hα : 0 < α)
    (hΛ : ∀ u : Core, E.sobolevNorm (m / 2) u ^ 2 ≤ (inner ℂ (E.embed u) (Λ u)).re)
    (hσ : 0 < σ) (hP : HasGardingLowerBound E m σ P)
    (hε₀ : 0 < ε) (hεα : ε < α) (hs₀ : s₀ < m / 2) :
    ∃ C_ε : ℝ, 0 ≤ C_ε ∧ ∀ u : Core,
      (α - ε) * E.sobolevNorm (m / 2) u ^ 2 - C_ε * E.sobolevNorm s₀ u ^ 2 ≤
        (inner ℂ (E.embed u) (Q u)).re := by
  rcases hP with ⟨C, hC, hP_bound⟩
  let s₁ : ℝ := min s₀ ((m - σ) / 2 - 1)
  have hs₁_le_s₀ : s₁ ≤ s₀ := min_le_left _ _
  have hs₁_lt_mid : s₁ < (m - σ) / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hdenom_pos : 0 < m / 2 - s₁ := sub_pos.mpr (hs₁_le_s₀.trans_lt hs₀)
  let θ : ℝ := ((m - σ) / 2 - s₁) / (m / 2 - s₁)
  have hθ_pos : 0 < θ := div_pos (by linarith) hdenom_pos
  have hθ_lt_one : θ < 1 := (div_lt_one hdenom_pos).mpr (by linarith)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt_one
  have hconv : (1 - θ) * s₁ + θ * (m / 2) = (m - σ) / 2 := by
    linarith [div_mul_cancel₀ ((m - σ) / 2 - s₁) hdenom_pos.ne']
  let M : ℝ := C + (α - ε)
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos hC (sub_pos.mpr hεα)
  let δ : ℝ := ε / (θ * M)
  have hδ_pos : 0 < δ := div_pos hε₀ (mul_pos hθ_pos hM_pos)
  let K : ℝ := (1 - θ) * M * δ ^ (-(θ / (1 - θ)))
  refine ⟨K, by positivity, fun u ↦ ?_⟩
  set X : ℝ := E.sobolevNorm s₀ u ^ 2; set Y : ℝ := E.sobolevNorm (m / 2) u ^ 2
  have hinterp : E.sobolevNorm ((m - σ) / 2) u ^ 2 ≤ X ^ (1 - θ) * Y ^ θ := by
    rw [← hconv]
    refine (E.sobolevNorm_sq_interp s₁ (m / 2) θ hθ_pos.le hθ_lt_one.le u).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sq_nonneg _)
      (E.sobolevNorm_sq_le_sobolevNorm_sq hs₁_le_s₀ u) h1θ_pos.le)
      (Real.rpow_nonneg (sq_nonneg _) _)
  have hyoung : X ^ (1 - θ) * Y ^ θ ≤ (1 - θ) * (δ ^ (-(θ / (1 - θ))) * X) + θ * (δ * Y) := by
    refine (le_of_eq ?_).trans (Real.geom_mean_le_arith_mean2_weighted h1θ_pos.le hθ_pos.le
      (by positivity) (by positivity) (sub_add_cancel 1 θ))
    rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow hδ_pos.le (sq_nonneg _),
      ← Real.rpow_mul hδ_pos.le, show -(θ / (1 - θ)) * (1 - θ) = -θ by field_simp [h1θ_pos.ne']]
    calc X ^ (1 - θ) * Y ^ θ
        = (δ ^ (-θ) * δ ^ θ) * (X ^ (1 - θ) * Y ^ θ) := by
            rw [← Real.rpow_add hδ_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ = δ ^ (-θ) * X ^ (1 - θ) * (δ ^ θ * Y ^ θ) := by ring
  have habsorb : C * E.sobolevNorm ((m - σ) / 2) u ^ 2 ≤ ε * Y + K * X :=
    calc C * E.sobolevNorm ((m - σ) / 2) u ^ 2
        ≤ M * E.sobolevNorm ((m - σ) / 2) u ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sub_pos.mpr hεα).le) (sq_nonneg _)
      _ ≤ M * (X ^ (1 - θ) * Y ^ θ) := mul_le_mul_of_nonneg_left hinterp hM_pos.le
      _ ≤ M * ((1 - θ) * (δ ^ (-(θ / (1 - θ))) * X) + θ * (δ * Y)) :=
          mul_le_mul_of_nonneg_left hyoung hM_pos.le
      _ = (θ * M) * δ * Y + K * X := by dsimp [K]; ring
      _ = ε * Y + K * X := by
          rw [show (θ * M) * δ = ε from mul_div_cancel₀ ε (mul_pos hθ_pos hM_pos).ne']
  have hQ_re : (inner ℂ (E.embed u) (Q u)).re =
      α * (inner ℂ (E.embed u) (Λ u)).re + (inner ℂ (E.embed u) (P u)).re := by
    rw [hQ, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right,
      Complex.add_re]
    simp
  linarith [hQ_re, mul_le_mul_of_nonneg_left (hΛ u) hα.le, hP_bound u, habsorb]

/-- Shifted operator $Q_\lambda u = Q u + \lambda \iota(u)$ associated to an operator
$Q : \mathrm{Core} \to_{\mathbb{C}} H$ and a real spectral shift $\lambda \in \mathbb{R}$. -/
def shiftedOp (E : SobolevEnergyScale Core H) (Q : Core →ₗ[ℂ] H) (lam : ℝ) : Core →ₗ[ℂ] H :=
  Q + (lam : ℂ) • E.embed

/-- Definitional unfolding of the spectrally shifted operator `shiftedOp`. -/
lemma shiftedOp_def (E : SobolevEnergyScale Core H) (Q : Core →ₗ[ℂ] H) (lam : ℝ) :
    shiftedOp E Q lam = Q + (lam : ℂ) • E.embed := rfl

/-- Pointwise evaluation `shiftedOp E Q lam u = Q u + lam • E.embed u`. -/
@[simp, grind =] lemma shiftedOp_apply (E : SobolevEnergyScale Core H) (Q : Core →ₗ[ℂ] H)
    (lam : ℝ) (u : Core) : shiftedOp E Q lam u = Q u + (lam : ℂ) • E.embed u := rfl

/-- Zero spectral shift recovers the unshifted operator `shiftedOp E Q 0 = Q`. -/
@[simp] lemma shiftedOp_zero_shift (E : SobolevEnergyScale Core H) (Q : Core →ₗ[ℂ] H) :
    shiftedOp E Q 0 = Q := by ext u; simp

/-- **Shifted Lax–Milgram coercivity**: if $\mathrm{Re}\,\langle \iota(u), Q u\rangle_H \ge
c_0 \|u\|_{m/2}^2 - C_0 \|u\|_0^2$, then $Q_\lambda = Q + \lambda \iota$ satisfies
$\mathrm{Re}\,\langle \iota(u), Q_\lambda u\rangle_H \ge c_0 \|u\|_{m/2}^2 +
(\lambda - C_0)\|\iota(u)\|_H^2$. -/
theorem re_inner_shiftedOp_ge (E : SobolevEnergyScale Core H) {Q : Core →ₗ[ℂ] H}
    {m c₀ C₀ : ℝ} (lam : ℝ)
    (hcoer : ∀ u : Core,
      c₀ * E.sobolevNorm (m / 2) u ^ 2 - C₀ * E.sobolevNorm 0 u ^ 2 ≤
        (inner ℂ (E.embed u) (Q u)).re)
    (u : Core) :
    c₀ * E.sobolevNorm (m / 2) u ^ 2 + (lam - C₀) * ‖E.embed u‖ ^ 2 ≤
      (inner ℂ (E.embed u) (shiftedOp E Q lam u)).re := by
  have hre : (inner ℂ (E.embed u) (shiftedOp E Q lam u)).re =
      (inner ℂ (E.embed u) (Q u)).re + lam * ‖E.embed u‖ ^ 2 := by
    rw [shiftedOp_apply, inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      show (inner ℂ (E.embed u) (E.embed u)).re = ‖E.embed u‖ ^ 2 from
        inner_self_eq_norm_sq (𝕜 := ℂ) (E.embed u),
      show (inner ℂ (E.embed u) (E.embed u)).im = 0 by
        simpa using inner_self_im (𝕜 := ℂ) (E.embed u),
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hQ := hcoer u; rw [E.sobolevNorm_zero_apply] at hQ; linarith

/-- **Inverse Lipschitz stability for shifted coercive operators**: for $\lambda > C_0$ and
$c_0 \ge 0$, every $u \in \mathrm{Core}$ satisfies
$\|\iota(u)\|_H \le (\lambda - C_0)^{-1} \|Q_\lambda u\|_H$. -/
theorem norm_embed_le_shiftedOp (E : SobolevEnergyScale Core H) {Q : Core →ₗ[ℂ] H}
    {m c₀ C₀ lam : ℝ} (hc₀ : 0 ≤ c₀) (hlam : C₀ < lam)
    (hcoer : ∀ u : Core,
      c₀ * E.sobolevNorm (m / 2) u ^ 2 - C₀ * E.sobolevNorm 0 u ^ 2 ≤
        (inner ℂ (E.embed u) (Q u)).re)
    (u : Core) :
    ‖E.embed u‖ ≤ (lam - C₀)⁻¹ * ‖shiftedOp E Q lam u‖ := by
  have hgap : 0 < lam - C₀ := sub_pos.mpr hlam
  have hcs : (inner ℂ (E.embed u) (shiftedOp E Q lam u)).re ≤
      ‖E.embed u‖ * ‖shiftedOp E Q lam u‖ :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have hsq : (lam - C₀) * ‖E.embed u‖ ^ 2 ≤ ‖E.embed u‖ * ‖shiftedOp E Q lam u‖ := by
    linarith [re_inner_shiftedOp_ge E lam hcoer u,
      mul_nonneg hc₀ (sq_nonneg (E.sobolevNorm (m / 2) u))]
  by_cases hu : ‖E.embed u‖ = 0
  · rw [hu]; positivity
  · have hu_pos : 0 < ‖E.embed u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
    exact (le_inv_mul_iff₀ hgap).mpr (by nlinarith)

/-- **Injectivity of shifted Lax–Milgram operators on the smooth core**: for $\lambda > C_0$ and
$c_0 \ge 0$, $Q_\lambda = Q + \lambda \iota$ is injective on `Core`. -/
theorem injective_shiftedOp (E : SobolevEnergyScale Core H) {Q : Core →ₗ[ℂ] H}
    {m c₀ C₀ lam : ℝ} (hc₀ : 0 ≤ c₀) (hlam : C₀ < lam)
    (hcoer : ∀ u : Core,
      c₀ * E.sobolevNorm (m / 2) u ^ 2 - C₀ * E.sobolevNorm 0 u ^ 2 ≤
        (inner ℂ (E.embed u) (Q u)).re) :
    Function.Injective (shiftedOp E Q lam) := by
  intro u v huv
  have h0 : shiftedOp E Q lam (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hnorm := norm_embed_le_shiftedOp E hc₀ hlam hcoer (u - v)
  rw [h0, norm_zero, mul_zero] at hnorm
  exact sub_eq_zero.mp (E.embed_eq_zero_iff.mp (norm_le_zero_iff.mp hnorm))
end CoercivityAndShifts

/-! ### Concrete Infinite-Dimensional Dyadic Hilbert Realization on `lp (fun _ : ℕ ↦ ℂ) 2` -/

section DyadicRealization

private lemma weighted_sum_rpow_interp {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ j ∈ s, 0 < x j) (a : ι → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j)
    (s₀ s₁ θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ∑ j ∈ s, x j ^ ((1 - θ) * s₀ + θ * s₁) * a j ≤
      (∑ j ∈ s, x j ^ s₀ * a j) ^ (1 - θ) * (∑ j ∈ s, x j ^ s₁ * a j) ^ θ := by
  rcases eq_or_lt_of_le hθ₀ with rfl | hθ₀_pos
  · simp
  rcases eq_or_lt_of_le hθ₁ with rfl | hθ₁_lt
  · simp
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ₁_lt
  have hp : (1 - θ)⁻¹.HolderConjugate θ⁻¹ := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_inv₀ h1θ_pos).mpr (by linarith), by rw [inv_inv, inv_inv]; ring⟩
  set f : ι → ℝ := fun j ↦ (x j ^ s₀ * a j) ^ (1 - θ)
  set g : ι → ℝ := fun j ↦ (x j ^ s₁ * a j) ^ θ
  have hfg : ∑ j ∈ s, x j ^ ((1 - θ) * s₀ + θ * s₁) * a j = ∑ j ∈ s, f j * g j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hxj : 0 < x j := hx j hj; have haj : 0 ≤ a j := ha j hj
    dsimp [f, g]
    rw [Real.mul_rpow (Real.rpow_nonneg hxj.le _) haj,
      Real.mul_rpow (Real.rpow_nonneg hxj.le _) haj,
      ← Real.rpow_mul hxj.le, ← Real.rpow_mul hxj.le]
    calc x j ^ ((1 - θ) * s₀ + θ * s₁) * a j
        = (x j ^ ((1 - θ) * s₀) * x j ^ (θ * s₁)) * (a j ^ (1 - θ) * a j ^ θ) := by
          rw [← Real.rpow_add hxj, ← Real.rpow_add_of_nonneg haj h1θ_pos.le hθ₀_pos.le,
            sub_add_cancel, Real.rpow_one]
      _ = x j ^ (s₀ * (1 - θ)) * a j ^ (1 - θ) * (x j ^ (s₁ * θ) * a j ^ θ) := by
          rw [show (1 - θ) * s₀ = s₀ * (1 - θ) by ring, show θ * s₁ = s₁ * θ by ring]; ring
  rw [hfg]
  refine (Real.inner_le_Lp_mul_Lq s f g hp).trans ?_
  have hrpow_id : ∀ (t r : ℝ), 0 < r → (∀ j ∈ s, 0 ≤ x j ^ t * a j) →
      ∑ j ∈ s, |(x j ^ t * a j) ^ r| ^ r⁻¹ = ∑ j ∈ s, x j ^ t * a j := fun t r hr hnn ↦ by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (hnn j hj) _), ← Real.rpow_mul (hnn j hj),
      mul_inv_cancel₀ hr.ne', Real.rpow_one]
  rw [hrpow_id s₀ (1 - θ) h1θ_pos fun j hj ↦ mul_nonneg (Real.rpow_nonneg (hx j hj).le _) (ha j hj),
    hrpow_id s₁ θ hθ₀_pos fun j hj ↦ mul_nonneg (Real.rpow_nonneg (hx j hj).le _) (ha j hj),
    one_div, inv_inv, one_div, inv_inv]

/-- Diagonal dyadic multiplier operator $(P_a u)_j = a_j u_j$ from `ℕ →₀ ℂ` into
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def dyadicMultiplierOp (a : ℕ → ℂ) : (ℕ →₀ ℂ) →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun u := ⟨fun j ↦ a j * u j, memℓp_gen <|
    summable_of_ne_finset_zero (s := u.support) fun j hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]⟩
  map_add' u v := by ext j; change a j * (u j + v j) = a j * u j + a j * v j; ring
  map_smul' c u := by ext j; change a j * (c * u j) = c * (a j * u j); ring

/-- Underlying sequence formula for `dyadicMultiplierOp a u`. -/
lemma dyadicMultiplierOp_def (a : ℕ → ℂ) (u : ℕ →₀ ℂ) :
    (dyadicMultiplierOp a u : ℕ → ℂ) = fun j ↦ a j * u j := rfl

/-- Coordinatewise evaluation `(dyadicMultiplierOp a u : ℕ → ℂ) j = a j * u j`. -/
@[simp, grind =] lemma dyadicMultiplierOp_apply (a : ℕ → ℂ) (u : ℕ →₀ ℂ) (j : ℕ) :
    (dyadicMultiplierOp a u : ℕ → ℂ) j = a j * u j := rfl

/-- Canonical $\mathbb{C}$-linear core inclusion of finitely supported sequences `ℕ →₀ ℂ` into the
complex Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def dyadicEmbed : (ℕ →₀ ℂ) →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun u := ⟨fun j ↦ u j, memℓp_gen <|
    summable_of_ne_finset_zero (s := u.support) fun j hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]⟩
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl

/-- Underlying sequence formula for `dyadicEmbed u`. -/
lemma dyadicEmbed_def (u : ℕ →₀ ℂ) : (dyadicEmbed u : ℕ → ℂ) = fun j ↦ u j := rfl

/-- Coordinatewise evaluation `(dyadicEmbed u : ℕ → ℂ) j = u j`. -/
@[simp, grind =] lemma dyadicEmbed_apply (u : ℕ →₀ ℂ) (j : ℕ) :
    (dyadicEmbed u : ℕ → ℂ) j = u j := rfl

/-- Injectivity of the core embedding `dyadicEmbed : (ℕ →₀ ℂ) →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem dyadicEmbed_injective : Function.Injective dyadicEmbed := fun u v huv ↦ by
  ext j; change (dyadicEmbed u : ℕ → ℂ) j = (dyadicEmbed v : ℕ → ℂ) j; rw [huv]

/-- Squared $\ell^2$-norm formula $\|\iota(u)\|_{\ell^2}^2 = \sum_{j \in \mathrm{supp}(u)} |u_j|^2$
for `dyadicEmbed`. -/
theorem norm_sq_dyadicEmbed (u : ℕ →₀ ℂ) :
    ‖dyadicEmbed u‖ ^ 2 = ∑ j ∈ u.support, ‖u j‖ ^ 2 := by
  have h1 : ‖dyadicEmbed u‖ ^ (2 : ℝ) = ∑' j : ℕ, ‖(dyadicEmbed u : ℕ → ℂ) j‖ ^ (2 : ℝ) := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (dyadicEmbed u)
  norm_cast at h1
  rw [h1, tsum_eq_sum (s := u.support)]
  · rfl
  · intro j hj; simp [Finsupp.notMem_support_iff.mp hj]

/-- Dyadic Sobolev $\mathbb{C}$-seminorm $\|u\|_s = (\sum_{j \in \mathrm{supp}(u)} 2^{2js}
|u_j|^2)^{1/2}$ of order $s \in \mathbb{R}$ on `ℕ →₀ ℂ`. -/
noncomputable def dyadicSobolevSeminorm (s : ℝ) : Seminorm ℂ (ℕ →₀ ℂ) where
  toFun u := Real.sqrt (∑ j ∈ u.support, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖u j‖ ^ 2)
  map_zero' := by simp
  add_le' u v := by
    classical
    let S : Finset ℕ := u.support ∪ v.support
    let w : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (s * (j : ℝ))
    have hw_sq : ∀ j : ℕ, w j ^ 2 = (2 : ℝ) ^ (2 * s * (j : ℝ)) := fun j ↦ by
      dsimp [w]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (s * (j : ℝ))) 2,
        ← Real.rpow_mul two_pos.le]; ring_nf
    have hsupp_eq : ∀ z : ℕ →₀ ℂ, z.support ⊆ S →
        ∑ j ∈ z.support, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖z j‖ ^ 2 =
          ∑ j ∈ S, (w j * ‖z j‖) ^ 2 := fun z hz ↦ by
      rw [← Finset.sum_subset hz]
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, hw_sq]
      · intro j _ hj; simp [Finsupp.notMem_support_iff.mp hj]
    rw [hsupp_eq u Finset.subset_union_left, hsupp_eq v Finset.subset_union_right,
      hsupp_eq (u + v) Finsupp.support_add]
    set A := ∑ j ∈ S, (w j * ‖u j‖) ^ 2; set B := ∑ j ∈ S, (w j * ‖v j‖) ^ 2
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle : ∑ j ∈ S, (w j * ‖(u + v) j‖) ^ 2 ≤ ∑ j ∈ S, (w j * ‖u j‖ + w j * ‖v j‖) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hwj : 0 ≤ w j := Real.rpow_nonneg two_pos.le _
      refine pow_le_pow_left₀ (mul_nonneg hwj (norm_nonneg _)) ?_ 2
      rw [← mul_add, Finsupp.add_apply]
      exact mul_le_mul_of_nonneg_left (norm_add_le (u j) (v j)) hwj
    refine (Real.sqrt_le_sqrt hle).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have hexp : ∑ j ∈ S, (w j * ‖u j‖ + w j * ‖v j‖) ^ 2 =
        A + 2 * (∑ j ∈ S, (w j * ‖u j‖) * (w j * ‖v j‖)) + B := by
      simp_rw [show ∀ j, (w j * ‖u j‖ + w j * ‖v j‖) ^ 2 =
        (w j * ‖u j‖) ^ 2 + 2 * ((w j * ‖u j‖) * (w j * ‖v j‖)) + (w j * ‖v j‖) ^ 2
        from fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have hcs : ∑ j ∈ S, (w j * ‖u j‖) * (w j * ‖v j‖) ≤ Real.sqrt A * Real.sqrt B := by
      rw [← Real.sqrt_mul hA]; exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq S _ _)
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sqrt_nonneg A, Real.sqrt_nonneg B]
  neg' _ := by simp
  smul' c u := by
    by_cases hc : c = 0
    · subst hc; simp
    · rw [Finsupp.support_smul_eq hc]
      have hsq : ∑ j ∈ u.support, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖(c • u) j‖ ^ 2 =
          ‖c‖ ^ 2 * ∑ j ∈ u.support, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖u j‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finsupp.smul_apply, smul_eq_mul, norm_mul]; ring
      rw [hsq, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

/-- Evaluation formula for `dyadicSobolevSeminorm s u`. -/
@[simp, grind =] lemma dyadicSobolevSeminorm_apply (s : ℝ) (u : ℕ →₀ ℂ) :
    dyadicSobolevSeminorm s u =
      Real.sqrt (∑ j ∈ u.support, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖u j‖ ^ 2) := rfl

/-- Squared dyadic Sobolev norm formula $\|u\|_s^2 = \sum_{j \in \mathrm{supp}(u)} 2^{2js}
|u_j|^2$. -/
@[grind =] lemma dyadicSobolevSeminorm_sq (s : ℝ) (u : ℕ →₀ ℂ) :
    dyadicSobolevSeminorm s u ^ 2 =
      ∑ j ∈ u.support, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖u j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Evaluation of `dyadicSobolevSeminorm` on a single dyadic mode $c \, e_k$. -/
@[grind =] lemma dyadicSobolevSeminorm_single (s : ℝ) (k : ℕ) (c : ℂ) :
    dyadicSobolevSeminorm s (Finsupp.single k c) = (2 : ℝ) ^ (s * (k : ℝ)) * ‖c‖ := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [dyadicSobolevSeminorm_apply, Finsupp.support_single k hc, Finset.sum_singleton,
      Finsupp.single_eq_same, show (2 : ℝ) ^ (2 * s * (k : ℝ)) * ‖c‖ ^ 2 =
        ((2 : ℝ) ^ (s * (k : ℝ)) * ‖c‖) ^ 2 by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (s * (k : ℝ))) 2, ← Real.rpow_mul two_pos.le]
        ring_nf, Real.sqrt_sq (by positivity)]

/-- Concrete infinite-dimensional dyadic log-convex Sobolev Hilbert scale on `ℕ →₀ ℂ` embedded in
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def dyadicEnergyScale : SobolevEnergyScale (ℕ →₀ ℂ) (lp (fun _ : ℕ ↦ ℂ) 2) where
  embed := dyadicEmbed
  sobolevNorm := dyadicSobolevSeminorm
  embed_injective := dyadicEmbed_injective
  sobolevNorm_zero u := by
    rw [dyadicSobolevSeminorm_apply]
    have h0 : ∑ j ∈ u.support, (2 : ℝ) ^ (2 * (0 : ℝ) * (j : ℝ)) * ‖u j‖ ^ 2 =
        ‖dyadicEmbed u‖ ^ 2 := by
      rw [norm_sq_dyadicEmbed]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [h0, Real.sqrt_sq (norm_nonneg _)]
  sobolevNorm_mono {s₁ s₂} hs u := by
    rw [dyadicSobolevSeminorm_apply, dyadicSobolevSeminorm_apply]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg j))) (sq_nonneg _))
  norm_inner_le_dual s u v := by
    have hinner : inner ℂ (dyadicEmbed u) (dyadicEmbed v) =
        ∑ j ∈ u.support, inner ℂ (u j) (v j) := by
      rw [lp.inner_eq_tsum, tsum_eq_sum (s := u.support)]
      · rfl
      · intro j hj; simp [Finsupp.notMem_support_iff.mp hj]
    rw [hinner]
    let a : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (s * (j : ℝ)) * ‖u j‖
    let b : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((-s) * (j : ℝ)) * ‖v j‖
    have hstep1 : ‖∑ j ∈ u.support, inner ℂ (u j) (v j)‖ ≤ ∑ j ∈ u.support, a j * b j :=
      (norm_sum_le u.support _).trans <| Finset.sum_le_sum fun j _ ↦
        (norm_inner_le_norm (𝕜 := ℂ) (u j) (v j)).trans_eq <| by
          dsimp [a, b]
          have hpow : (2 : ℝ) ^ (s * (j : ℝ)) * (2 : ℝ) ^ ((-s) * (j : ℝ)) = 1 := by
            rw [← Real.rpow_add two_pos, show s * (j : ℝ) + (-s) * (j : ℝ) = 0 by ring,
              Real.rpow_zero]
          linear_combination -‖u j‖ * ‖v j‖ * hpow
    have hsq_term : ∀ (r : ℝ) (z : ℕ →₀ ℂ) (j : ℕ),
        ((2 : ℝ) ^ (r * (j : ℝ)) * ‖z j‖) ^ 2 = (2 : ℝ) ^ (2 * r * (j : ℝ)) * ‖z j‖ ^ 2 :=
      fun r z j ↦ by rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (r * (j : ℝ))) 2,
        ← Real.rpow_mul two_pos.le]; ring_nf
    have hA_eq : ∑ j ∈ u.support, a j ^ 2 =
        ∑ j ∈ u.support, (2 : ℝ) ^ (2 * s * (j : ℝ)) * ‖u j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ hsq_term s u j
    have hB_le : ∑ j ∈ u.support, b j ^ 2 ≤
        ∑ j ∈ v.support, (2 : ℝ) ^ (2 * (-s) * (j : ℝ)) * ‖v j‖ ^ 2 := by
      classical
      calc ∑ j ∈ u.support, b j ^ 2
          ≤ ∑ j ∈ u.support ∪ v.support, b j ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ sq_nonneg _
        _ = ∑ j ∈ v.support, b j ^ 2 := by
            rw [← Finset.sum_subset Finset.subset_union_right]
            intro j _ hj; dsimp [b]; simp [Finsupp.notMem_support_iff.mp hj]
        _ = ∑ j ∈ v.support, (2 : ℝ) ^ (2 * (-s) * (j : ℝ)) * ‖v j‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ hsq_term (-s) v j
    refine hstep1.trans ?_
    rw [dyadicSobolevSeminorm_apply, dyadicSobolevSeminorm_apply,
      ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq u.support a b).trans ?_)
    rw [hA_eq]
    exact mul_le_mul_of_nonneg_left hB_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
  sobolevNorm_interp s₀ s₁ θ hθ₀ hθ₁ u := by
    rw [dyadicSobolevSeminorm_apply, dyadicSobolevSeminorm_apply, dyadicSobolevSeminorm_apply]
    let x : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (2 * (j : ℝ)); let c : ℕ → ℝ := fun j ↦ ‖u j‖ ^ 2
    have hsum_eq : ∀ r : ℝ, ∑ j ∈ u.support, (2 : ℝ) ^ (2 * r * (j : ℝ)) * ‖u j‖ ^ 2 =
        ∑ j ∈ u.support, x j ^ r * c j := fun r ↦
      Finset.sum_congr rfl fun j _ ↦ by dsimp [x, c]; rw [← Real.rpow_mul two_pos.le]; ring_nf
    rw [hsum_eq, hsum_eq, hsum_eq]
    have hholder := weighted_sum_rpow_interp u.support x
      (fun j _ ↦ Real.rpow_pos_of_pos two_pos _) c (fun _ _ ↦ sq_nonneg _) s₀ s₁ θ hθ₀ hθ₁
    set S₀ := ∑ j ∈ u.support, x j ^ s₀ * c j; set S₁ := ∑ j ∈ u.support, x j ^ s₁ * c j
    have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ by dsimp [x, c]; positivity
    have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ by dsimp [x, c]; positivity
    refine (Real.sqrt_le_sqrt hholder).trans_eq ?_
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.mul_rpow (Real.rpow_nonneg hS₀ _) (Real.rpow_nonneg hS₁ _),
      ← Real.rpow_mul hS₀, ← Real.rpow_mul hS₁, ← Real.rpow_mul hS₀, ← Real.rpow_mul hS₁]
    ring_nf

/-- Core embedding of `dyadicEnergyScale` equals `dyadicEmbed`. -/
@[simp, grind =] lemma dyadicEnergyScale_embed : dyadicEnergyScale.embed = dyadicEmbed := rfl

/-- Order-$s$ Sobolev seminorm of `dyadicEnergyScale` equals `dyadicSobolevSeminorm s`. -/
@[simp, grind =] lemma dyadicEnergyScale_sobolevNorm (s : ℝ) :
    dyadicEnergyScale.sobolevNorm s = dyadicSobolevSeminorm s := rfl

/-- Exact spectral quadratic-form formula $\mathrm{Re}\,\langle \iota(u), P_a u\rangle_{\ell^2} =
\sum_{j \in \mathrm{supp}(u)} (\mathrm{Re}\,a_j) |u_j|^2$ for `dyadicMultiplierOp`. -/
theorem re_inner_dyadicMultiplierOp (a : ℕ → ℂ) (u : ℕ →₀ ℂ) :
    (inner ℂ (dyadicEnergyScale.embed u) (dyadicMultiplierOp a u)).re =
      ∑ j ∈ u.support, (a j).re * ‖u j‖ ^ 2 := by
  have hinner : inner ℂ (dyadicEnergyScale.embed u) (dyadicMultiplierOp a u) =
      ∑ j ∈ u.support, inner ℂ (u j) (a j * u j) := by
    rw [dyadicEnergyScale_embed, lp.inner_eq_tsum, tsum_eq_sum (s := u.support)]
    · rfl
    · intro j hj; simp [Finsupp.notMem_support_iff.mp hj]
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul : a j * u j = (a j) • u j := rfl
  rw [hsmul, inner_smul_right, Complex.mul_re,
    show (inner ℂ (u j) (u j)).re = ‖u j‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (u j),
    show (inner ℂ (u j) (u j)).im = 0 by simpa using inner_self_im (𝕜 := ℂ) (u j)]
  ring

/-- Quantitative Gårding lower bound for diagonal dyadic multipliers with symbol bound
$\mathrm{Re}\,a_j \ge -C_0 2^{j(m-\sigma)}$. -/
theorem hasGardingLowerBoundWith_dyadicMultiplierOp {a : ℕ → ℂ} {m σ C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (ha : ∀ j : ℕ, -C₀ * (2 : ℝ) ^ ((m - σ) * (j : ℝ)) ≤ (a j).re) :
    HasGardingLowerBoundWith dyadicEnergyScale m σ C₀ (dyadicMultiplierOp a) := by
  refine ⟨hC₀, fun u ↦ ?_⟩
  rw [re_inner_dyadicMultiplierOp, dyadicEnergyScale_sobolevNorm, dyadicSobolevSeminorm_sq,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show 2 * ((m - σ) / 2) * (j : ℝ) = (m - σ) * (j : ℝ) by ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha j) (sq_nonneg _)

/-- **Positive dyadic Gårding theorem**: every diagonal multiplier $P_a$ on `dyadicEnergyScale`
satisfying $\mathrm{Re}\,a_j \ge -C_0 2^{j(m-\sigma)}$ ($C_0 \ge 0$) obeys
`HasGardingLowerBound dyadicEnergyScale m σ (dyadicMultiplierOp a)`. -/
theorem hasGardingLowerBound_dyadicMultiplierOp {a : ℕ → ℂ} {m σ C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (ha : ∀ j : ℕ, -C₀ * (2 : ℝ) ^ ((m - σ) * (j : ℝ)) ≤ (a j).re) :
    HasGardingLowerBound dyadicEnergyScale m σ (dyadicMultiplierOp a) :=
  (hasGardingLowerBoundWith_dyadicMultiplierOp hC₀ ha).hasGardingLowerBound

/-- **Negative dyadic sharpness theorem**: the negative-sign symbol $a_j = -2^{jm}$ violates the
Gårding lower bound of order $m$ for **every** strictly positive gain $\sigma > 0$. -/
theorem not_hasGardingLowerBound_neg_dyadicPow (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ¬ HasGardingLowerBound dyadicEnergyScale m σ
        (dyadicMultiplierOp fun j : ℕ ↦ -(((2 : ℝ) ^ (m * (j : ℝ)) : ℝ) : ℂ)) := by
  rintro ⟨C, _, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((C + 1) / (σ * Real.log 2))
  let ek : ℕ →₀ ℂ := Finsupp.single k 1
  have heval := hbound ek
  have hre : (inner ℂ (dyadicEnergyScale.embed ek)
      (dyadicMultiplierOp (fun j : ℕ ↦ -(((2 : ℝ) ^ (m * (j : ℝ)) : ℝ) : ℂ)) ek)).re =
        -(2 : ℝ) ^ (m * (k : ℝ)) := by
    rw [re_inner_dyadicMultiplierOp]; dsimp [ek]
    rw [Finsupp.support_single k (one_ne_zero : (1 : ℂ) ≠ 0), Finset.sum_singleton,
      Finsupp.single_eq_same]; simp
  have hnorm : dyadicEnergyScale.sobolevNorm ((m - σ) / 2) ek ^ 2 =
      (2 : ℝ) ^ ((m - σ) * (k : ℝ)) := by
    rw [dyadicEnergyScale_sobolevNorm, dyadicSobolevSeminorm_single, norm_one, mul_one,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le]; ring_nf
  rw [hre, hnorm] at heval
  have hsplit : (2 : ℝ) ^ (m * (k : ℝ)) =
      (2 : ℝ) ^ (σ * (k : ℝ)) * (2 : ℝ) ^ ((m - σ) * (k : ℝ)) := by
    rw [← Real.rpow_add two_pos]; ring_nf
  have hle_C : (2 : ℝ) ^ (σ * (k : ℝ)) ≤ C := by
    have hpos : 0 < (2 : ℝ) ^ ((m - σ) * (k : ℝ)) := Real.rpow_pos_of_pos two_pos _
    exact le_of_mul_le_mul_right (by linarith) hpos
  have hk_mul : C + 1 < (k : ℝ) * (σ * Real.log 2) :=
    (div_lt_iff₀ (mul_pos hσ (Real.log_pos one_lt_two))).mp hk
  have hlin : C + 1 < Real.log 2 * (σ * (k : ℝ)) := by linarith
  have hexp_gt : C + 1 < (2 : ℝ) ^ (σ * (k : ℝ)) := by
    rw [Real.rpow_def_of_pos two_pos]
    exact lt_of_lt_of_le hlin ((Real.add_one_le_exp _).trans' (by linarith))
  linarith

/-- Negative non-tautology witness for `HasGardingLowerBoundWith`: on the nontrivial dyadic scale
`dyadicEnergyScale` (`Nontrivial (ℕ →₀ ℂ)`), the negative-sign multiplier $a_j = -2^{j m}$ fails
`HasGardingLowerBoundWith` for every strictly positive gain $\sigma > 0$ and every constant
$C \in \mathbb{R}$. -/
theorem not_hasGardingLowerBoundWith_neg_dyadicPow (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (C : ℝ) :
    ¬ HasGardingLowerBoundWith dyadicEnergyScale m σ C
        (dyadicMultiplierOp fun j : ℕ ↦ -(((2 : ℝ) ^ (m * (j : ℝ)) : ℝ) : ℂ)) :=
  fun h ↦ not_hasGardingLowerBound_neg_dyadicPow m hσ h.hasGardingLowerBound

/-- Negative non-tautology witness for `HasSharpGarding`: on the nontrivial dyadic scale
`dyadicEnergyScale` (`Nontrivial (ℕ →₀ ℂ)`), the negative-sign multiplier $a_j = -2^{j m}$
violates the Lax–Nirenberg sharp Gårding inequality ($\sigma = 1$) of order $m$. -/
theorem not_hasSharpGarding_neg_dyadicPow (m : ℝ) :
    ¬ HasSharpGarding dyadicEnergyScale m
        (dyadicMultiplierOp fun j : ℕ ↦ -(((2 : ℝ) ^ (m * (j : ℝ)) : ℝ) : ℂ)) :=
  not_hasGardingLowerBound_neg_dyadicPow m zero_lt_one

/-- Separation witness on `ℕ →₀ ℂ`: $a_j = -2^{j(m-1)}$ satisfies sharp Gårding ($\sigma = 1$)
on `dyadicEnergyScale` yet fails Fefferman–Phong ($\sigma = 2$). -/
theorem exists_hasSharpGarding_not_hasFeffermanPhong (m : ℝ) :
    Nontrivial (ℕ →₀ ℂ) ∧
      ∃ P : (ℕ →₀ ℂ) →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        HasSharpGarding dyadicEnergyScale m P ∧ ¬ HasFeffermanPhong dyadicEnergyScale m P := by
  refine ⟨inferInstance,
    dyadicMultiplierOp fun j : ℕ ↦ -(((2 : ℝ) ^ ((m - 1) * (j : ℝ)) : ℝ) : ℂ), ?_, ?_⟩
  · rw [hasSharpGarding_iff]
    exact hasGardingLowerBound_dyadicMultiplierOp (C₀ := 1) zero_le_one fun _ ↦ by simp
  · rw [hasFeffermanPhong_iff]
    rintro ⟨C, hC, hbound⟩
    refine not_hasGardingLowerBound_neg_dyadicPow (m - 1) zero_lt_one ⟨C, hC, fun u ↦ ?_⟩
    rw [show (m - 1 - 1) / 2 = (m - 2) / 2 by ring]; exact hbound u
end DyadicRealization

/-! ### Symmetrized Paradifferential Energy Inequality for Skew-Principal Evolution -/

section SkewEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma hasDerivWithinAt_norm_sq_complex {u : ℝ → H} {u' : H} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r ↦ ‖u r‖ ^ 2) (2 * (inner ℂ (u t) u').re) s t := by
  have h2 := RCLike.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hu.inner ℂ hu)
  have hfn : (RCLike.reCLM ∘ fun r ↦ inner ℂ (u r) (u r)) = fun r ↦ ‖u r‖ ^ 2 := by
    ext r; exact inner_self_eq_norm_sq (𝕜 := ℂ) (u r)
  have hval : RCLike.reCLM (inner ℂ (u t) u' + inner ℂ u' (u t)) =
      2 * (inner ℂ (u t) u').re := by
    change (inner ℂ (u t) u' + inner ℂ u' (u t)).re = 2 * (inner ℂ (u t) u').re
    have hc : inner ℂ u' (u t) = starRingEnd ℂ (inner ℂ (u t) u') :=
      (inner_conj_symm (𝕜 := ℂ) u' (u t)).symm
    rw [Complex.add_re, hc, Complex.conj_re]; ring
  rwa [hfn, hval] at h2

private lemma hasDerivWithinAt_exp_neg_shift (K t₀ s : ℝ) :
    HasDerivWithinAt (fun r ↦ Real.exp (-(K * (r - t₀))))
      (-K * Real.exp (-(K * (s - t₀)))) (Set.Ioi s) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
  have h2 := (h1.const_mul (-K)).exp
  rw [show (fun x ↦ Real.exp (-K * (x - t₀))) = fun r ↦ Real.exp (-(K * (r - t₀))) by
        ext r; ring_nf,
      show Real.exp (-K * (s - t₀)) * (-K * 1) = -K * Real.exp (-(K * (s - t₀))) by
        rw [show -K * (s - t₀) = -(K * (s - t₀)) by ring]; ring] at h2
  exact h2.hasDerivWithinAt

/-- **Symmetrized paradifferential Duhamel energy inequality (`HasDerivWithinAt` form)** for
$u'(t) + L_u(t) = f(t)$ under $2\,\mathrm{Re}\,\langle u(t), L_u(t)\rangle_H \ge
-\Gamma \|u(t)\|_H^2 - B$ on $[t_0, t_1]$. -/
theorem norm_sq_le_duhamel_of_skew_evolution_within {t₀ t₁ : ℝ}
    {u u' Lu f : ℝ → H} {Γ B : ℝ}
    (hderiv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt u (u' t) (Set.Icc t₀ t₁) t)
    (hcont_u : ContinuousOn (fun t ↦ ‖u t‖) (Set.Icc t₀ t₁))
    (hcont_inner : ContinuousOn (fun t ↦ (inner ℂ (u t) (u' t)).re) (Set.Icc t₀ t₁))
    (hcont_f : ContinuousOn (fun t ↦ ‖f t‖) (Set.Icc t₀ t₁))
    (hevol : ∀ t ∈ Set.Icc t₀ t₁, u' t + Lu t = f t)
    (hdiss : ∀ t ∈ Set.Icc t₀ t₁, -Γ * ‖u t‖ ^ 2 - B ≤ 2 * (inner ℂ (u t) (Lu t)).re)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    ‖u t‖ ^ 2 ≤ Real.exp ((Γ + 1) * (t - t₀)) *
      (‖u t₀‖ ^ 2 + ∫ s in t₀..t, Real.exp (-((Γ + 1) * (s - t₀))) * (‖f s‖ ^ 2 + B)) := by
  let K : ℝ := Γ + 1; let e : ℝ → ℝ := fun s ↦ Real.exp (-(K * (s - t₀)))
  let E : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2; let g : ℝ → ℝ := fun s ↦ e s * E s
  let g' : ℝ → ℝ := fun s ↦ e s * (2 * (inner ℂ (u s) (u' s)).re - K * E s)
  let rhs : ℝ → ℝ := fun s ↦ e s * (‖f s‖ ^ 2 + B)
  have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc_right ht.2
  have he_cont : ContinuousOn e (Set.Icc t₀ t₁) := by fun_prop
  have hg_cont : ContinuousOn g (Set.Icc t₀ t) := (he_cont.mul (hcont_u.pow 2)).mono hsub
  have hg_deriv : ∀ s ∈ Set.Ioo t₀ t, HasDerivWithinAt g (g' s) (Set.Ioi s) s := by
    intro s hs
    have hs_mem : s ∈ Set.Icc t₀ t₁ := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hu_right : HasDerivWithinAt u (u' s) (Set.Ioi s) s :=
      (hderiv s hs_mem).mono_of_mem_nhdsWithin <|
        Filter.mem_of_superset (Ioo_mem_nhdsGT (hs.2.trans_le ht.2)) fun r hr ↦
          ⟨hs.1.le.trans hr.1.le, hr.2.le⟩
    convert HasDerivWithinAt.mul (hasDerivWithinAt_exp_neg_shift K t₀ s)
      (hasDerivWithinAt_norm_sq_complex hu_right) using 1
    dsimp [g']; ring
  have hg'_cont : ContinuousOn g' (Set.uIcc t₀ t) := by
    rw [Set.uIcc_of_le ht.1]
    exact (he_cont.mul ((continuousOn_const.mul hcont_inner).sub
      (continuousOn_const.mul (hcont_u.pow 2)))).mono hsub
  have hrhs_cont : ContinuousOn rhs (Set.uIcc t₀ t) := by
    rw [Set.uIcc_of_le ht.1]
    exact (he_cont.mul ((hcont_f.pow 2).add continuousOn_const)).mono hsub
  have hftc : ∫ s in t₀..t, g' s = g t - g t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hg_cont hg_deriv
      hg'_cont.intervalIntegrable
  have hpt : ∀ s ∈ Set.Icc t₀ t, g' s ≤ rhs s := by
    intro s hs
    have hs_mem : s ∈ Set.Icc t₀ t₁ := ⟨hs.1, hs.2.trans ht.2⟩
    have hre_split : 2 * (inner ℂ (u s) (u' s)).re =
        2 * (inner ℂ (u s) (f s)).re - 2 * (inner ℂ (u s) (Lu s)).re := by
      rw [eq_sub_of_add_eq (hevol s hs_mem), inner_sub_right, Complex.sub_re]; ring
    have hcs_re : (inner ℂ (u s) (f s)).re ≤ ‖u s‖ * ‖f s‖ :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    have hyoung : 2 * (inner ℂ (u s) (f s)).re ≤ ‖u s‖ ^ 2 + ‖f s‖ ^ 2 := by
      nlinarith [hcs_re, sq_nonneg (‖u s‖ - ‖f s‖)]
    dsimp [g', rhs, K, E]
    exact mul_le_mul_of_nonneg_left (by linarith [hdiss s hs_mem]) (Real.exp_nonneg _)
  have hint_le : ∫ s in t₀..t, g' s ≤ ∫ s in t₀..t, rhs s :=
    intervalIntegral.integral_mono_on ht.1 hg'_cont.intervalIntegrable
      hrhs_cont.intervalIntegrable hpt
  have hgt_le : g t ≤ ‖u t₀‖ ^ 2 + ∫ s in t₀..t, rhs s := by
    have hg_t0 : g t₀ = ‖u t₀‖ ^ 2 := by simp [g, e, E]
    linarith [hftc, hint_le, hg_t0]
  have hexp_mul : Real.exp (K * (t - t₀)) * g t = ‖u t‖ ^ 2 := by
    dsimp [g, e, E]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact hexp_mul ▸ mul_le_mul_of_nonneg_left hgt_le (Real.exp_nonneg _)

/-- **Symmetrized paradifferential Grönwall energy inequality (`HasDerivWithinAt` form)** under
$\Gamma \ge 0$ and $B \ge 0$ on $[t_0, t_1]$. -/
theorem norm_sq_le_gronwall_of_skew_evolution_within {t₀ t₁ : ℝ}
    {u u' Lu f : ℝ → H} {Γ B : ℝ} (hΓ : 0 ≤ Γ) (hB : 0 ≤ B)
    (hderiv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt u (u' t) (Set.Icc t₀ t₁) t)
    (hcont_u : ContinuousOn (fun t ↦ ‖u t‖) (Set.Icc t₀ t₁))
    (hcont_inner : ContinuousOn (fun t ↦ (inner ℂ (u t) (u' t)).re) (Set.Icc t₀ t₁))
    (hcont_f : ContinuousOn (fun t ↦ ‖f t‖) (Set.Icc t₀ t₁))
    (hevol : ∀ t ∈ Set.Icc t₀ t₁, u' t + Lu t = f t)
    (hdiss : ∀ t ∈ Set.Icc t₀ t₁, -Γ * ‖u t‖ ^ 2 - B ≤ 2 * (inner ℂ (u t) (Lu t)).re)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    ‖u t‖ ^ 2 ≤ Real.exp ((Γ + 1) * (t - t₀)) *
      (‖u t₀‖ ^ 2 + ∫ s in t₀..t, (‖f s‖ ^ 2 + B)) := by
  refine (norm_sq_le_duhamel_of_skew_evolution_within hderiv hcont_u hcont_inner hcont_f hevol
    hdiss ht).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (Real.exp_nonneg _))
  have hfB_cont : ContinuousOn (fun s ↦ ‖f s‖ ^ 2 + B) (Set.uIcc t₀ t) := by
    rw [Set.uIcc_of_le ht.1]
    exact ((hcont_f.pow 2).add continuousOn_const).mono (Set.Icc_subset_Icc_right ht.2)
  have he_cont : ContinuousOn (fun s ↦ Real.exp (-((Γ + 1) * (s - t₀)))) (Set.uIcc t₀ t) := by
    fun_prop
  refine intervalIntegral.integral_mono_on ht.1 (he_cont.mul hfB_cont).intervalIntegrable
    hfB_cont.intervalIntegrable fun s hs ↦ ?_
  have hexp_le_one : Real.exp (-((Γ + 1) * (s - t₀))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sub_nonneg.mpr hs.1, hΓ]
  simpa using mul_le_mul_of_nonneg_right hexp_le_one (show 0 ≤ ‖f s‖ ^ 2 + B by positivity)

/-- **Symmetrized paradifferential Duhamel energy inequality (`HasDerivAt` form)** for
$u'(t) + L_u(t) = f(t)$ under $2\,\mathrm{Re}\,\langle u(t), L_u(t)\rangle_H \ge
-\Gamma \|u(t)\|_H^2 - B$ on $[t_0, t_1]$. -/
theorem norm_sq_le_duhamel_of_skew_evolution {t₀ t₁ : ℝ}
    {u u' Lu f : ℝ → H} {Γ B : ℝ}
    (hderiv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt u (u' t) t)
    (hcont_u : ContinuousOn (fun t ↦ ‖u t‖) (Set.Icc t₀ t₁))
    (hcont_inner : ContinuousOn (fun t ↦ (inner ℂ (u t) (u' t)).re) (Set.Icc t₀ t₁))
    (hcont_f : ContinuousOn (fun t ↦ ‖f t‖) (Set.Icc t₀ t₁))
    (hevol : ∀ t ∈ Set.Icc t₀ t₁, u' t + Lu t = f t)
    (hdiss : ∀ t ∈ Set.Icc t₀ t₁, -Γ * ‖u t‖ ^ 2 - B ≤ 2 * (inner ℂ (u t) (Lu t)).re)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    ‖u t‖ ^ 2 ≤ Real.exp ((Γ + 1) * (t - t₀)) *
      (‖u t₀‖ ^ 2 + ∫ s in t₀..t, Real.exp (-((Γ + 1) * (s - t₀))) * (‖f s‖ ^ 2 + B)) :=
  norm_sq_le_duhamel_of_skew_evolution_within (fun s hs ↦ (hderiv s hs).hasDerivWithinAt)
    hcont_u hcont_inner hcont_f hevol hdiss ht

/-- **Symmetrized paradifferential Grönwall energy inequality (`HasDerivAt` form)** under
$\Gamma \ge 0$ and $B \ge 0$ on $[t_0, t_1]$. -/
theorem norm_sq_le_gronwall_of_skew_evolution {t₀ t₁ : ℝ}
    {u u' Lu f : ℝ → H} {Γ B : ℝ} (hΓ : 0 ≤ Γ) (hB : 0 ≤ B)
    (hderiv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt u (u' t) t)
    (hcont_u : ContinuousOn (fun t ↦ ‖u t‖) (Set.Icc t₀ t₁))
    (hcont_inner : ContinuousOn (fun t ↦ (inner ℂ (u t) (u' t)).re) (Set.Icc t₀ t₁))
    (hcont_f : ContinuousOn (fun t ↦ ‖f t‖) (Set.Icc t₀ t₁))
    (hevol : ∀ t ∈ Set.Icc t₀ t₁, u' t + Lu t = f t)
    (hdiss : ∀ t ∈ Set.Icc t₀ t₁, -Γ * ‖u t‖ ^ 2 - B ≤ 2 * (inner ℂ (u t) (Lu t)).re)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    ‖u t‖ ^ 2 ≤ Real.exp ((Γ + 1) * (t - t₀)) *
      (‖u t₀‖ ^ 2 + ∫ s in t₀..t, (‖f s‖ ^ 2 + B)) :=
  norm_sq_le_gronwall_of_skew_evolution_within hΓ hB (fun s hs ↦ (hderiv s hs).hasDerivWithinAt)
    hcont_u hcont_inner hcont_f hevol hdiss ht

/-- Active nontrivial skew-principal evolution witness on `ℂ`: $u(t) = e^{it}$, $L_u(t) = -i u(t)$,
and $f(t) = 0$ on $[0, 1]$ satisfy all evolution hypotheses with $\|u(t)\| = 1$. -/
theorem exists_nontrivial_skew_evolution_witness :
    ∃ (u u' Lu f : ℝ → ℂ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t‖ = 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' t) t) ∧
      ContinuousOn (fun t ↦ ‖u t‖) (Set.Icc 0 1) ∧
      ContinuousOn (fun t ↦ (inner ℂ (u t) (u' t)).re) (Set.Icc 0 1) ∧
      ContinuousOn (fun t ↦ ‖f t‖) (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, u' t + Lu t = f t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, -(0 : ℝ) * ‖u t‖ ^ 2 - 0 ≤ 2 * (inner ℂ (u t) (Lu t)).re) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t‖ ^ 2 ≤ Real.exp (((0 : ℝ) + 1) * (t - 0)) *
        (‖u 0‖ ^ 2 + ∫ s in (0 : ℝ)..t, (‖f s‖ ^ 2 + 0))) := by
  let u : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  let u' : ℝ → ℂ := fun t ↦ Complex.I * u t
  let Lu : ℝ → ℂ := fun t ↦ -Complex.I * u t
  have hu_norm : ∀ t : ℝ, ‖u t‖ = 1 := fun t ↦ by
    dsimp [u]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
    (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
    have h2 := h1.const_mul Complex.I; rw [mul_one] at h2; simpa [u, u', mul_comm] using h2.cexp
  have hinner_re : ∀ (c : ℂ) (t : ℝ), c.re = 0 → (inner ℂ (u t) (c * u t)).re = 0 := fun c t hc ↦ by
    have hsmul : c * u t = c • u t := rfl
    rw [hsmul, inner_smul_right, Complex.mul_re,
      show (inner ℂ (u t) (u t)).re = ‖u t‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (u t),
      show (inner ℂ (u t) (u t)).im = 0 by simpa using inner_self_im (𝕜 := ℂ) (u t), hc]; ring
  have hcont_u : ContinuousOn (fun t ↦ ‖u t‖) (Set.Icc 0 1) :=
    continuousOn_const.congr fun t _ ↦ hu_norm t
  have hcont_in : ContinuousOn (fun t ↦ (inner ℂ (u t) (u' t)).re) (Set.Icc 0 1) :=
    continuousOn_const.congr fun t _ ↦ hinner_re Complex.I t Complex.I_re
  have hcont_f : ContinuousOn (fun _ : ℝ ↦ ‖(0 : ℂ)‖) (Set.Icc 0 1) :=
    continuousOn_const.congr fun _ _ ↦ norm_zero
  have hevol : ∀ t ∈ Set.Icc (0 : ℝ) 1, u' t + Lu t = 0 := fun _ _ ↦ by dsimp [u', Lu]; ring
  have hdiss : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      -(0 : ℝ) * ‖u t‖ ^ 2 - 0 ≤ 2 * (inner ℂ (u t) (Lu t)).re := fun t _ ↦ by
    rw [hinner_re (-Complex.I) t (by simp)]; norm_num
  exact ⟨u, u', Lu, fun _ ↦ 0, fun t _ ↦ hu_norm t, fun t _ ↦ hu_deriv t, hcont_u, hcont_in,
    hcont_f, hevol, hdiss, fun t ht ↦ norm_sq_le_gronwall_of_skew_evolution le_rfl le_rfl
      (fun s _ ↦ hu_deriv s) hcont_u hcont_in hcont_f hevol hdiss ht⟩
end SkewEvolution

end Microlocal
