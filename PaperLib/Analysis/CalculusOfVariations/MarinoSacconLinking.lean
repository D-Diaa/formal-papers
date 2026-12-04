module

public import PaperLib.Analysis.CalculusOfVariations.NablaCondition
public import PaperLib.Analysis.Variational.Ekeland
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.AlgebraicTopology.Cohomology.ProdThomObstruction
import PaperLib.Analysis.CalculusOfVariations.NablaDeformation
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Marino--Saccon Sphere-Torus $(\nabla)$-Linking Theorem

This module formalizes and proves under standard Lean axioms the Marino--Saccon sphere-torus
linking theorem of mixed type for $C^1$ functionals on real Hilbert spaces under the
$(\nabla)$-condition, together with geometric carrier sets, nontriviality and finite-dimensional
corollaries, low-dimensional base cases, and hypothesis-sharpness counterexamples.

Given an orthogonal Hilbert decomposition $H = X_1 \oplus X_2 \oplus X_3$ with $\dim X_1 < \infty$
and $1 \le \dim X_2 < \infty$, and radii $0 < \rho < R$, let
- $T = \{w \in X_1 \mid \|w\| \le R\} \cup \{w \in X_1 \oplus X_2 \mid \|w\| = R\}$,
- $B = \{w \in X_1 \oplus X_2 \mid \|w\| \le R\}$, and
- $S_\rho = \{w \in X_2 \oplus X_3 \mid \|w\| = \rho\}$.

When $\sup_T I < a < \inf_{S_\rho} I$, $\sup_B I < b$, $(\nabla)(I, X_1 \oplus X_3, a, b)$ holds,
and $I$ satisfies the Palais--Smale condition at every level $c \in [a, b]$, Marino and Saccon
proved via constrained $(\nabla)$-deformation flows and cohomological linking obstructions that $I$
possesses at least two distinct critical points in $I^{-1}([a, b])$.

## Main declarations

- `CriticalPoint.marinoSacconTorusBoundary`, `CriticalPoint.marinoSacconBall`,
  `CriticalPoint.marinoSacconSphere`: the linking boundary $T$, ball $B$, and sphere $S_\rho$,
  together with compactness, nonemptiness, and disjointness lemmas.
- `CriticalPoint.marinoSaccon_sphereTorus_linking`: the Marino--Saccon (1997) sphere-torus
  $(\nabla)$-linking theorem, proved unconditionally under standard Lean axioms.
- `CriticalPoint.marinoSaccon_exists_two_nontrivial_critical_points`,
  `CriticalPoint.marinoSaccon_sphereTorus_linking_explicit`,
  `CriticalPoint.marinoSaccon_sphereTorus_linking_finiteDimensional`: corollaries proved under
  standard Lean axioms.
- `CriticalPoint.marinoSaccon_baseCase_real`,
  `CriticalPoint.marinoSaccon_baseCase_fin_two_bot_X₃`: 1D and 2D base cases.
- `CriticalPoint.not_marinoSaccon_without_nontrivial_X₂`,
  `CriticalPoint.not_marinoSaccon_without_sphere_bound`: hypothesis-sharpness counterexamples.
-/

public section

open PaperLib Set Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace CriticalPoint

section Geometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Marino--Saccon torus-like boundary set
$T = \{w \in X_1 \mid \|w\| \le R\} \cup \{w \in X_1 \oplus X_2 \mid \|w\| = R\}$. -/
def marinoSacconTorusBoundary (X₁ X₂ : Submodule ℝ H) (R : ℝ) : Set H :=
  {w : H | (w ∈ X₁ ∧ ‖w‖ ≤ R) ∨ (w ∈ X₁ ⊔ X₂ ∧ ‖w‖ = R)}

/-- Definitional unfolding of `CriticalPoint.marinoSacconTorusBoundary`. -/
theorem marinoSacconTorusBoundary_def (X₁ X₂ : Submodule ℝ H) (R : ℝ) :
    marinoSacconTorusBoundary X₁ X₂ R =
      {w : H | (w ∈ X₁ ∧ ‖w‖ ≤ R) ∨ (w ∈ X₁ ⊔ X₂ ∧ ‖w‖ = R)} := by
  rfl

/-- Membership characterization for `CriticalPoint.marinoSacconTorusBoundary`. -/
@[simp, grind =]
theorem mem_marinoSacconTorusBoundary_iff {X₁ X₂ : Submodule ℝ H} {R : ℝ} {w : H} :
    w ∈ marinoSacconTorusBoundary X₁ X₂ R ↔
      (w ∈ X₁ ∧ ‖w‖ ≤ R) ∨ (w ∈ X₁ ⊔ X₂ ∧ ‖w‖ = R) := by
  rfl

/-- The Marino--Saccon finite-dimensional closed ball
$B = \{w \in X_1 \oplus X_2 \mid \|w\| \le R\}$. -/
def marinoSacconBall (X₁ X₂ : Submodule ℝ H) (R : ℝ) : Set H :=
  {w : H | w ∈ X₁ ⊔ X₂ ∧ ‖w‖ ≤ R}

/-- Definitional unfolding of `CriticalPoint.marinoSacconBall`. -/
theorem marinoSacconBall_def (X₁ X₂ : Submodule ℝ H) (R : ℝ) :
    marinoSacconBall X₁ X₂ R = {w : H | w ∈ X₁ ⊔ X₂ ∧ ‖w‖ ≤ R} := by
  rfl

/-- Membership characterization for `CriticalPoint.marinoSacconBall`. -/
@[simp, grind =]
theorem mem_marinoSacconBall_iff {X₁ X₂ : Submodule ℝ H} {R : ℝ} {w : H} :
    w ∈ marinoSacconBall X₁ X₂ R ↔ w ∈ X₁ ⊔ X₂ ∧ ‖w‖ ≤ R := by
  rfl

/-- The Marino--Saccon complementary linking sphere
$S_\rho = \{w \in X_2 \oplus X_3 \mid \|w\| = \rho\}$. -/
def marinoSacconSphere (X₂ X₃ : Submodule ℝ H) (ρ : ℝ) : Set H :=
  {w : H | w ∈ X₂ ⊔ X₃ ∧ ‖w‖ = ρ}

/-- Definitional unfolding of `CriticalPoint.marinoSacconSphere`. -/
theorem marinoSacconSphere_def (X₂ X₃ : Submodule ℝ H) (ρ : ℝ) :
    marinoSacconSphere X₂ X₃ ρ = {w : H | w ∈ X₂ ⊔ X₃ ∧ ‖w‖ = ρ} := by
  rfl

/-- Membership characterization for `CriticalPoint.marinoSacconSphere`. -/
@[simp, grind =]
theorem mem_marinoSacconSphere_iff {X₂ X₃ : Submodule ℝ H} {ρ : ℝ} {w : H} :
    w ∈ marinoSacconSphere X₂ X₃ ρ ↔ w ∈ X₂ ⊔ X₃ ∧ ‖w‖ = ρ := by
  rfl

/-- When $R \ge 0$, the origin belongs to `marinoSacconTorusBoundary X₁ X₂ R`. -/
theorem zero_mem_marinoSacconTorusBoundary (X₁ X₂ : Submodule ℝ H) {R : ℝ} (hR : 0 ≤ R) :
    (0 : H) ∈ marinoSacconTorusBoundary X₁ X₂ R :=
  Or.inl ⟨X₁.zero_mem, by simp [hR]⟩

/-- Every point of `marinoSacconTorusBoundary X₁ X₂ R` belongs to `marinoSacconBall X₁ X₂ R`. -/
theorem marinoSacconTorusBoundary_subset_marinoSacconBall (X₁ X₂ : Submodule ℝ H) (R : ℝ) :
    marinoSacconTorusBoundary X₁ X₂ R ⊆ marinoSacconBall X₁ X₂ R := by
  rintro w (⟨hw₁, hwR⟩ | ⟨hw₁₂, hwR⟩)
  · exact ⟨Submodule.mem_sup_left hw₁, hwR⟩
  · exact ⟨hw₁₂, hwR.le⟩

/-- When $X_1$ and $X_2$ are finite-dimensional, `marinoSacconBall X₁ X₂ R` is compact. -/
theorem isCompact_marinoSacconBall (X₁ X₂ : Submodule ℝ H)
    [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂] (R : ℝ) :
    IsCompact (marinoSacconBall X₁ X₂ R) := by
  have heq : marinoSacconBall X₁ X₂ R =
      Subtype.val '' Metric.closedBall (0 : ↥(X₁ ⊔ X₂)) R := by
    ext w
    simp only [mem_marinoSacconBall_iff, mem_image, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨hw, hwR⟩ ↦ ⟨⟨w, hw⟩, hwR, rfl⟩,
      fun ⟨⟨v, hv⟩, hvR, hvw⟩ ↦ hvw ▸ ⟨hv, hvR⟩⟩
  rw [heq]
  exact (isCompact_closedBall (0 : ↥(X₁ ⊔ X₂)) R).image continuous_subtype_val

/-- When $X_1$ and $X_2$ are finite-dimensional, `marinoSacconTorusBoundary X₁ X₂ R` is
compact. -/
theorem isCompact_marinoSacconTorusBoundary (X₁ X₂ : Submodule ℝ H)
    [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂] (R : ℝ) :
    IsCompact (marinoSacconTorusBoundary X₁ X₂ R) := by
  have h1 : IsCompact {w : H | w ∈ X₁ ∧ ‖w‖ ≤ R} := by
    have heq : {w : H | w ∈ X₁ ∧ ‖w‖ ≤ R} = Subtype.val '' Metric.closedBall (0 : X₁) R := by
      ext w
      simp only [mem_ofPred_eq, mem_image, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun ⟨hw, hwR⟩ ↦ ⟨⟨w, hw⟩, hwR, rfl⟩,
        fun ⟨⟨v, hv⟩, hvR, hvw⟩ ↦ hvw ▸ ⟨hv, hvR⟩⟩
    rw [heq]
    exact (isCompact_closedBall (0 : X₁) R).image continuous_subtype_val
  have h2 : IsCompact {w : H | w ∈ X₁ ⊔ X₂ ∧ ‖w‖ = R} := by
    have heq : {w : H | w ∈ X₁ ⊔ X₂ ∧ ‖w‖ = R} =
        Subtype.val '' Metric.sphere (0 : ↥(X₁ ⊔ X₂)) R := by
      ext w
      simp only [mem_ofPred_eq, mem_image, Metric.mem_sphere, dist_zero_right]
      exact ⟨fun ⟨hw, hwR⟩ ↦ ⟨⟨w, hw⟩, hwR, rfl⟩,
        fun ⟨⟨v, hv⟩, hvR, hvw⟩ ↦ hvw ▸ ⟨hv, hvR⟩⟩
    rw [heq]
    exact (isCompact_sphere (0 : ↥(X₁ ⊔ X₂)) R).image continuous_subtype_val
  exact h1.union h2

/-- When $X_2$ is nontrivial and $\rho > 0$, `marinoSacconSphere X₂ X₃ ρ` is nonempty. -/
theorem nonempty_marinoSacconSphere (X₂ X₃ : Submodule ℝ H) [Nontrivial X₂] {ρ : ℝ}
    (hρ : 0 < ρ) : (marinoSacconSphere X₂ X₃ ρ).Nonempty := by
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : X₂)
  have hvH_ne : (v : H) ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
  have hv_pos : 0 < ‖(v : H)‖ := norm_pos_iff.mpr hvH_ne
  refine ⟨(ρ / ‖(v : H)‖) • (v : H), ?_⟩
  rw [mem_marinoSacconSphere_iff]
  refine ⟨(X₂ ⊔ X₃).smul_mem _ (Submodule.mem_sup_left v.2), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hv_pos.le), div_mul_cancel₀ ρ hv_pos.ne']

/-- When $X_1 \perp X_2$, $X_1 \perp X_3$, and $0 < \rho < R$, the sets
`marinoSacconTorusBoundary X₁ X₂ R` and `marinoSacconSphere X₂ X₃ ρ` are disjoint. -/
theorem disjoint_marinoSacconTorusBoundary_marinoSacconSphere {X₁ X₂ X₃ : Submodule ℝ H}
    (h₁₂ : X₁.IsOrtho X₂) (h₁₃ : X₁.IsOrtho X₃) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    Disjoint (marinoSacconTorusBoundary X₁ X₂ R) (marinoSacconSphere X₂ X₃ ρ) := by
  rw [disjoint_left]
  rintro w (⟨hw₁, -⟩ | ⟨-, hwR⟩) ⟨hw₂₃, hwρ⟩
  · have horth : X₁.IsOrtho (X₂ ⊔ X₃) := Submodule.isOrtho_sup_right.mpr ⟨h₁₂, h₁₃⟩
    have hinner : ⟪w, w⟫_ℝ = 0 := Submodule.isOrtho_iff_inner_eq.mp horth w hw₁ w hw₂₃
    have hw0 : w = 0 := inner_self_eq_zero.mp hinner
    rw [hw0, norm_zero] at hwρ
    linarith
  · linarith

end Geometry

section LinkingTheorem

private lemma ortho_decomp_projections
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X₁ X₂ X₃ : Submodule ℝ H) [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]
    [(X₁ ⊔ X₃).HasOrthogonalProjection]
    (h₁₂ : X₁.IsOrtho X₂) (h₁₃ : X₁.IsOrtho X₃) (h₂₃ : X₂.IsOrtho X₃)
    (hspan : X₁ ⊔ X₂ ⊔ X₃ = ⊤) (w : H) :
    w - (X₁ ⊔ X₃).starProjection w = (X₂.orthogonalProjectionOnto w : H) ∧
      (X₁.orthogonalProjectionOnto w = 0 → w ∈ X₂ ⊔ X₃) := by
  have hw : w ∈ X₁ ⊔ X₂ ⊔ X₃ := hspan ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hw with ⟨u, hu, x₃, hx₃, rfl⟩
  rcases Submodule.mem_sup.mp hu with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  have h12_mem : x₂ ∈ X₁ᗮ :=
    (Submodule.mem_orthogonal X₁ x₂).mpr fun z hz ↦
      Submodule.isOrtho_iff_inner_eq.mp h₁₂ z hz x₂ hx₂
  have h13_mem : x₃ ∈ X₁ᗮ :=
    (Submodule.mem_orthogonal X₁ x₃).mpr fun z hz ↦
      Submodule.isOrtho_iff_inner_eq.mp h₁₃ z hz x₃ hx₃
  have h21_mem : x₁ ∈ X₂ᗮ :=
    (Submodule.mem_orthogonal X₂ x₁).mpr fun z hz ↦
      Submodule.isOrtho_iff_inner_eq.mp h₁₂.symm z hz x₁ hx₁
  have h23_mem : x₃ ∈ X₂ᗮ :=
    (Submodule.mem_orthogonal X₂ x₃).mpr fun z hz ↦
      Submodule.isOrtho_iff_inner_eq.mp h₂₃ z hz x₃ hx₃
  have h13_2_mem : x₂ ∈ (X₁ ⊔ X₃)ᗮ :=
    (Submodule.mem_orthogonal (X₁ ⊔ X₃) x₂).mpr fun z hz ↦
      Submodule.isOrtho_iff_inner_eq.mp
        (Submodule.isOrtho_sup_left.mpr ⟨h₁₂, h₂₃.symm⟩) z hz x₂ hx₂
  have hp1 : (X₁.orthogonalProjectionOnto (x₁ + x₂ + x₃) : H) = x₁ := by
    rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add]
    have hx₁p : (X₁.orthogonalProjectionOnto x₁ : H) = x₁ := by
      exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x₁, hx₁⟩)
    have hx₂p : (X₁.orthogonalProjectionOnto x₂ : H) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr h12_mem, Submodule.coe_zero]
    have hx₃p : (X₁.orthogonalProjectionOnto x₃ : H) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr h13_mem, Submodule.coe_zero]
    rw [hx₁p, hx₂p, hx₃p, add_zero, add_zero]
  have hp2 : (X₂.orthogonalProjectionOnto (x₁ + x₂ + x₃) : H) = x₂ := by
    rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add]
    have hx₁p : (X₂.orthogonalProjectionOnto x₁ : H) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr h21_mem, Submodule.coe_zero]
    have hx₂p : (X₂.orthogonalProjectionOnto x₂ : H) = x₂ := by
      exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x₂, hx₂⟩)
    have hx₃p : (X₂.orthogonalProjectionOnto x₃ : H) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr h23_mem, Submodule.coe_zero]
    rw [hx₁p, hx₂p, hx₃p, zero_add, add_zero]
  have hp13 : (X₁ ⊔ X₃).starProjection (x₁ + x₂ + x₃) = x₁ + x₃ := by
    rw [map_add, map_add]
    have hx₁p : (X₁ ⊔ X₃).starProjection x₁ = x₁ :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_sup_left hx₁)
    have hx₂p : (X₁ ⊔ X₃).starProjection x₂ = 0 := by
      rw [Submodule.starProjection_apply,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr h13_2_mem, Submodule.coe_zero]
    have hx₃p : (X₁ ⊔ X₃).starProjection x₃ = x₃ :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_sup_right hx₃)
    rw [hx₁p, hx₂p, hx₃p, add_zero]
  refine ⟨?_, ?_⟩
  · rw [hp13, hp2]
    abel
  · intro h0
    have hx₁0 : x₁ = 0 := by
      have h0' : (X₁.orthogonalProjectionOnto (x₁ + x₂ + x₃) : H) = 0 := congrArg Subtype.val h0
      rw [hp1] at h0'
      exact h0'
    rw [hx₁0, zero_add]
    exact Submodule.add_mem_sup hx₂ hx₃

private lemma ortho_proj_add_X₁_X₂
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X₁ X₂ : Submodule ℝ H} [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]
    (h₁₂ : X₁.IsOrtho X₂) (x₁ : X₁) (x₂ : X₂) :
    X₁.orthogonalProjectionOnto ((x₁ : H) + (x₂ : H)) = x₁ ∧
      X₂.orthogonalProjectionOnto ((x₁ : H) + (x₂ : H)) = x₂ ∧
      ‖(x₁ : H) + (x₂ : H)‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  have hinner : ⟪(x₁ : H), (x₂ : H)⟫_ℝ = 0 :=
    Submodule.isOrtho_iff_inner_eq.mp h₁₂ x₁ x₁.2 x₂ x₂.2
  have h12_mem : (x₂ : H) ∈ X₁ᗮ :=
    (Submodule.mem_orthogonal X₁ (x₂ : H)).mpr fun z hz ↦
      Submodule.isOrtho_iff_inner_eq.mp h₁₂ z hz x₂ x₂.2
  have h21_mem : (x₁ : H) ∈ X₂ᗮ :=
    (Submodule.mem_orthogonal X₂ (x₁ : H)).mpr fun z hz ↦
      Submodule.isOrtho_iff_inner_eq.mp h₁₂.symm z hz x₁ x₁.2
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr h12_mem, add_zero]
  · rw [map_add, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr h21_mem,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]
  · rw [norm_add_sq_real, hinner]
    change ‖(x₁ : H)‖ ^ 2 + 2 * 0 + ‖(x₂ : H)‖ ^ 2 = ‖(x₁ : H)‖ ^ 2 + ‖(x₂ : H)‖ ^ 2
    ring

private lemma convexBody_properties
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ₀ γ₀' ρ R' R : ℝ} (hγ₀ : 0 < γ₀) (hγ₀_lt : γ₀ < γ₀') (hγ₀'_lt : γ₀' < ρ)
    (hρR' : ρ < R') (hR'R : R' < R) :
    let Δ : Set (E × ℝ) := {p | γ₀ ≤ p.2 + ρ ∧ ‖p.1‖ ^ 2 + (p.2 + ρ) ^ 2 ≤ R ^ 2}
    let Δ_in : Set (E × ℝ) := {p | γ₀' ≤ p.2 + ρ ∧ ‖p.1‖ ^ 2 + (p.2 + ρ) ^ 2 ≤ R' ^ 2}
    Δ_in ⊆ interior Δ ∧ StarConvex ℝ (0 : E × ℝ) Δ_in ∧ (0 : E × ℝ) ∈ Δ_in ∧
      Bornology.IsBounded Δ_in ∧ IsClosed Δ_in := by
  intro Δ Δ_in
  have hρ_pos : 0 < ρ := hγ₀.trans (hγ₀_lt.trans hγ₀'_lt)
  have hR'_pos : 0 < R' := hρ_pos.trans hρR'
  have h0_mem : (0 : E × ℝ) ∈ Δ_in := by
    refine ⟨by simp [hγ₀'_lt.le], ?_⟩
    simp only [Prod.fst_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Prod.snd_zero, zero_add]
    nlinarith
  have hsub : Δ_in ⊆ interior Δ := by
    let O : Set (E × ℝ) := {p | γ₀ < p.2 + ρ ∧ ‖p.1‖ ^ 2 + (p.2 + ρ) ^ 2 < R ^ 2}
    have hO_open : IsOpen O :=
      (isOpen_lt continuous_const (continuous_snd.add continuous_const)).inter
        (isOpen_lt (((continuous_norm.comp continuous_fst).pow 2).add
          ((continuous_snd.add continuous_const).pow 2)) continuous_const)
    have hO_sub : O ⊆ Δ := fun p hp ↦ ⟨hp.1.le, hp.2.le⟩
    have hin_sub : Δ_in ⊆ O := fun p hp ↦ ⟨hγ₀_lt.trans_le hp.1, by nlinarith [hp.2]⟩
    exact hin_sub.trans (interior_maximal hO_sub hO_open)
  have hstar : StarConvex ℝ (0 : E × ℝ) Δ_in := by
    intro p hp a b ha hb hab
    have hsmul : a • (0 : E × ℝ) + b • p = (b • p.1, b * p.2) := by
      ext <;> simp
    rw [hsmul]
    have hy_nonneg : 0 ≤ p.2 + ρ := by linarith [hp.1, hγ₀, hγ₀_lt]
    have hy_le : p.2 + ρ ≤ R' := by nlinarith [hp.2, sq_nonneg ‖p.1‖]
    have hlin : b * p.2 + ρ = b * (p.2 + ρ) + a * ρ := by
      calc b * p.2 + ρ = b * p.2 + (a + b) * ρ := by rw [hab, one_mul]
        _ = b * (p.2 + ρ) + a * ρ := by ring
    refine ⟨?_, ?_⟩
    · rw [hlin]
      nlinarith [hp.1, hγ₀'_lt]
    · rw [hlin, norm_smul, Real.norm_of_nonneg hb]
      have h1 : (b * ‖p.1‖) ^ 2 + (b * (p.2 + ρ) + a * ρ) ^ 2 =
          b ^ 2 * (‖p.1‖ ^ 2 + (p.2 + ρ) ^ 2) + 2 * (a * b) * ((p.2 + ρ) * ρ) +
            a ^ 2 * ρ ^ 2 := by ring
      rw [h1]
      have hterm1 : b ^ 2 * (‖p.1‖ ^ 2 + (p.2 + ρ) ^ 2) ≤ b ^ 2 * R' ^ 2 :=
        mul_le_mul_of_nonneg_left hp.2 (sq_nonneg b)
      have hterm2 : (p.2 + ρ) * ρ ≤ R' ^ 2 := by nlinarith
      have hterm3 : a ^ 2 * ρ ^ 2 ≤ a ^ 2 * R' ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg a)
      have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
      calc b ^ 2 * (‖p.1‖ ^ 2 + (p.2 + ρ) ^ 2) + 2 * (a * b) * ((p.2 + ρ) * ρ) + a ^ 2 * ρ ^ 2
          ≤ b ^ 2 * R' ^ 2 + 2 * (a * b) * R' ^ 2 + a ^ 2 * R' ^ 2 := by nlinarith
        _ = (a + b) ^ 2 * R' ^ 2 := by ring
        _ = R' ^ 2 := by rw [hab]; ring
  have hclosed : IsClosed Δ_in :=
    (isClosed_le continuous_const (continuous_snd.add continuous_const)).inter
      (isClosed_le (((continuous_norm.comp continuous_fst).pow 2).add
        ((continuous_snd.add continuous_const).pow 2)) continuous_const)
  have hbdd : Bornology.IsBounded Δ_in := by
    refine (Metric.isBounded_closedBall (x := (0 : E × ℝ)) (r := R' + ρ)).subset fun p hp ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hx_le : ‖p.1‖ ≤ R' := by nlinarith [hp.2, norm_nonneg p.1, sq_nonneg (p.2 + ρ)]
    have hy_pos : 0 ≤ p.2 + ρ := by linarith [hp.1, hγ₀, hγ₀_lt]
    have hy_le : p.2 + ρ ≤ R' := by nlinarith [hp.2, sq_nonneg ‖p.1‖]
    have hs_le : ‖p.2‖ ≤ R' + ρ := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    exact max_le (hx_le.trans (by linarith)) hs_le
  exact ⟨hsub, hstar, h0_mem, hbdd, hclosed⟩

private lemma unit_vector_one_dim_repr
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X₁ X₂ X₃ : Submodule ℝ H) [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]
    [(X₁ ⊔ X₃).HasOrthogonalProjection]
    (h₁₂ : X₁.IsOrtho X₂) (h₁₃ : X₁.IsOrtho X₃) (h₂₃ : X₂.IsOrtho X₃)
    (hspan : X₁ ⊔ X₂ ⊔ X₃ = ⊤) (hdim : Module.finrank ℝ X₂ = 1)
    (u : X₂) (hu : ‖(u : H)‖ = 1) (y : H) :
    ‖y - (X₁ ⊔ X₃).starProjection y‖ = |⟪y, (u : H)⟫_ℝ| := by
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, Submodule.coe_zero, norm_zero] at hu
    norm_num at hu
  have hspan_u : Submodule.span ℝ ({u} : Set X₂) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hu_ne, hdim]
  have hmem : X₂.orthogonalProjectionOnto y ∈ Submodule.span ℝ ({u} : Set X₂) := by
    rw [hspan_u]
    trivial
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have hinner_eq : ⟪(X₂.orthogonalProjectionOnto y : H), (u : H)⟫_ℝ = ⟪y, (u : H)⟫_ℝ := by
    have hdiff : y - (X₂.orthogonalProjectionOnto y : H) ∈ X₂ᗮ := by
      rw [← Submodule.starProjection_apply]
      exact Submodule.sub_starProjection_mem_orthogonal (K := X₂) y
    have h0 : ⟪y - (X₂.orthogonalProjectionOnto y : H), (u : H)⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hdiff (u : H) u.2
    rw [inner_sub_left] at h0
    linarith
  have hc_val : c = ⟪y, (u : H)⟫_ℝ := by
    have h1 : ⟪(c • u : X₂), u⟫_ℝ = ⟪X₂.orthogonalProjectionOnto y, u⟫_ℝ := by rw [hc]
    rw [inner_smul_left] at h1
    have h2 : ⟪(u : H), (u : H)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu]
      norm_num
    change c * ⟪(u : H), (u : H)⟫_ℝ = ⟪(X₂.orthogonalProjectionOnto y : H), (u : H)⟫_ℝ at h1
    rw [h2, mul_one, hinner_eq] at h1
    exact h1
  rw [(ortho_decomp_projections X₁ X₂ X₃ h₁₂ h₁₃ h₂₃ hspan y).1, ← hc, hc_val,
    Submodule.coe_smul_of_tower, norm_smul, hu, mul_one, Real.norm_eq_abs]

/-- **Marino--Saccon Sphere-Torus $(\nabla)$-Linking Theorem**
(A. Marino and C. Saccon, *Some variational theorems of mixed type and elliptic problems with
jumping nonlinearities*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **25** (1997), no. 3--4,
631--665 (1998), MR1655535; see also D. Mugnai, *Multiplicity of critical points in presence of a
linking: application to a superlinear boundary value problem*, NoDEA Nonlinear Differential
Equations Appl. **11** (2004), no. 3, 379--391, MR2090280), proved unconditionally under standard
Lean axioms.

Let $H$ be a real Hilbert space decomposed into pairwise orthogonal subspaces $X_1, X_2, X_3$ with
$X_1 \sqcup X_2 \sqcup X_3 = \top$, where $X_1$ and $X_2$ are finite-dimensional, $X_2$ is
nontrivial, and $X_1 \sqcup X_3$ admits an orthogonal projection. Let $I \colon H \to
\mathbb{R}$ be $C^1$, and let $0 < \rho < R$ and $a < \alpha$, $b \in \mathbb{R}$ satisfy:
- $I(w) < a$ for all $w \in \mathrm{marinoSacconTorusBoundary}(X_1, X_2, R)$,
- $\alpha \le I(w)$ for all $w \in \mathrm{marinoSacconSphere}(X_2, X_3, \rho)$,
- $I(w) < b$ for all $w \in \mathrm{marinoSacconBall}(X_1, X_2, R)$,
- `NablaCondition I (X₁ ⊔ X₃) a b` holds, and
- `TauCeti.IsPalaisSmaleAt I c` holds for every $c \in [a, b]$.

Then $I$ admits at least two distinct critical points $w_1 \ne w_2$ in $H$ with critical values in
$[a, b]$. -/
theorem marinoSaccon_sphereTorus_linking
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (X₁ X₂ X₃ : Submodule ℝ H) [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]
    [Nontrivial X₂] [(X₁ ⊔ X₃).HasOrthogonalProjection]
    (h₁₂ : X₁.IsOrtho X₂) (h₁₃ : X₁.IsOrtho X₃) (h₂₃ : X₂.IsOrtho X₃)
    (hspan : X₁ ⊔ X₂ ⊔ X₃ = ⊤)
    {I : H → ℝ} (hI : ContDiff ℝ 1 I) {ρ R a α b : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (haα : a < α)
    (hbdy : ∀ w ∈ marinoSacconTorusBoundary X₁ X₂ R, I w < a)
    (hsph : ∀ w ∈ marinoSacconSphere X₂ X₃ ρ, α ≤ I w)
    (htop : ∀ w ∈ marinoSacconBall X₁ X₂ R, I w < b)
    (hnabla : NablaCondition I (X₁ ⊔ X₃) (a : EReal) (b : EReal))
    (hps : ∀ c ∈ Icc a b, TauCeti.IsPalaisSmaleAt I c) :
    ∃ w₁ w₂ : H, w₁ ≠ w₂ ∧ fderiv ℝ I w₁ = 0 ∧ fderiv ℝ I w₂ = 0 ∧
      I w₁ ∈ Icc a b ∧ I w₂ ∈ Icc a b := by
  have hR : 0 < R := hρ.trans hρR
  -- Pick a unit vector `e₀ ∈ X₂` and verify `ρ • e₀ ∈ S_ρ ∩ B`.
  obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : X₂)
  have hv₀_pos : 0 < ‖(v₀ : H)‖ := norm_pos_iff.mpr (fun h0 ↦ hv₀_ne (Subtype.ext h0))
  let e₀ : X₂ := (‖(v₀ : H)‖⁻¹) • v₀
  have he₀_norm : ‖(e₀ : H)‖ = 1 := by
    change ‖‖(v₀ : H)‖⁻¹ • (v₀ : H)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
  have hρe₀_sph : ρ • (e₀ : H) ∈ marinoSacconSphere X₂ X₃ ρ := by
    rw [mem_marinoSacconSphere_iff]
    refine ⟨(X₂ ⊔ X₃).smul_mem ρ (Submodule.mem_sup_left e₀.2), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hρ.le, he₀_norm, mul_one]
  have hρe₀_ball : ρ • (e₀ : H) ∈ marinoSacconBall X₁ X₂ R := by
    rw [mem_marinoSacconBall_iff]
    refine ⟨(X₁ ⊔ X₂).smul_mem ρ (Submodule.mem_sup_right e₀.2), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hρ.le, he₀_norm, mul_one]
    exact hρR.le
  -- Choose strict interior energy levels `a < a₁ < a₁' < α ≤ max_B I < b₁ < b`.
  obtain ⟨wB, hwB_mem, hwB_max⟩ :=
    (isCompact_marinoSacconBall X₁ X₂ R).exists_isMaxOn ⟨ρ • (e₀ : H), hρe₀_ball⟩
      hI.continuous.continuousOn
  have hIwB_ge : α ≤ I wB :=
    (hsph _ hρe₀_sph).trans (isMaxOn_iff.mp hwB_max _ hρe₀_ball)
  have hIwB_lt : I wB < b := htop wB hwB_mem
  let a₁ : ℝ := (2 * a + α) / 3
  let a₁' : ℝ := (a + 2 * α) / 3
  let b₁ : ℝ := (I wB + b) / 2
  have haa₁ : a < a₁ := by dsimp [a₁]; linarith
  have ha₁a₁' : a₁ < a₁' := by dsimp [a₁, a₁']; linarith
  have ha₁'α : a₁' < α := by dsimp [a₁']; linarith
  have ha₁b₁ : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith
  have hb₁b : b₁ < b := by dsimp [b₁]; linarith
  have hB_le_b₁ : ∀ w ∈ marinoSacconBall X₁ X₂ R, I w ≤ b₁ := fun w hw ↦
    (isMaxOn_iff.mp hwB_max w hw).trans (by dsimp [b₁]; linarith)
  -- Compact superlevel core `K = {w ∈ B | a₁ ≤ I w}` stays bounded away from `X₁` and `‖·‖ = R`.
  let Kset : Set H := marinoSacconBall X₁ X₂ R ∩ {w : H | a₁ ≤ I w}
  have hK_comp : IsCompact Kset :=
    (isCompact_marinoSacconBall X₁ X₂ R).inter_right (isClosed_le continuous_const hI.continuous)
  have hρe₀_K : ρ • (e₀ : H) ∈ Kset :=
    ⟨hρe₀_ball, by change a₁ ≤ I (ρ • (e₀ : H)); linarith [hsph _ hρe₀_sph]⟩
  have hK_ne : Kset.Nonempty := ⟨ρ • (e₀ : H), hρe₀_K⟩
  obtain ⟨w_min, hw_min_mem, hw_min_le⟩ := hK_comp.exists_isMinOn hK_ne
    (continuous_norm.comp X₂.orthogonalProjectionOnto.continuous).continuousOn
  let m₂ : ℝ := ‖X₂.orthogonalProjectionOnto w_min‖
  have hm₂_pos : 0 < m₂ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ ?_
    have hproj0 : X₂.orthogonalProjectionOnto w_min = 0 := norm_eq_zero.mp h0.symm
    rcases Submodule.mem_sup.mp hw_min_mem.1.1 with ⟨x₁, hx₁, x₂, hx₂, hx_eq⟩
    have hx₂_eq : X₂.orthogonalProjectionOnto w_min = ⟨x₂, hx₂⟩ := by
      rw [← hx_eq]
      exact (ortho_proj_add_X₁_X₂ h₁₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).2.1
    have hx₂_0 : x₂ = 0 := congrArg Subtype.val (hx₂_eq.symm.trans hproj0)
    have hw_X₁ : w_min ∈ X₁ := by
      rw [← hx_eq, hx₂_0, add_zero]
      exact hx₁
    have hw_T : w_min ∈ marinoSacconTorusBoundary X₁ X₂ R := Or.inl ⟨hw_X₁, hw_min_mem.1.2⟩
    have hw_min_ge : a₁ ≤ I w_min := hw_min_mem.2
    linarith [hbdy w_min hw_T]
  obtain ⟨w_max, hw_max_mem, hw_max_ge⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
  let R_in : ℝ := ‖w_max‖
  have hR_in_ge : ρ ≤ R_in := by
    have hle := isMaxOn_iff.mp hw_max_ge (ρ • (e₀ : H)) hρe₀_K
    have hnorm : ‖ρ • (e₀ : H)‖ = ρ := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le, he₀_norm, mul_one]
    exact hnorm ▸ hle
  have hR_in_lt : R_in < R := by
    refine lt_of_le_of_ne hw_max_mem.1.2 fun hEq ↦ ?_
    have hw_T : w_max ∈ marinoSacconTorusBoundary X₁ X₂ R := Or.inr ⟨hw_max_mem.1.1, hEq⟩
    have hw_max_ge' : a₁ ≤ I w_max := hw_max_mem.2
    linarith [hbdy w_max hw_T]
  -- Unpack `NablaCondition` and set tubular and inner-body radii.
  obtain ⟨γ, hγ, δ, hδ, hnabla_raw⟩ := hnabla
  have hnabla' : ∀ w : H, a ≤ I w → I w ≤ b → ‖w - (X₁ ⊔ X₃).starProjection w‖ ≤ γ →
      δ ≤ ‖(X₁ ⊔ X₃).starProjection (hilbertGradient I w)‖ :=
    fun w hwa hwb hwγ ↦
      hnabla_raw w (EReal.coe_le_coe_iff.mpr hwa) (EReal.coe_le_coe_iff.mpr hwb) hwγ
  let c_min : ℝ := min ρ m₂
  have hc_min_pos : 0 < c_min := lt_min hρ hm₂_pos
  let γ₀ : ℝ := min (γ / 4) (c_min / 3)
  have hγ₀_pos : 0 < γ₀ := lt_min (by linarith) (by linarith)
  have hγ₀_lt_half : γ₀ < γ / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let γ₀' : ℝ := 2 * γ₀
  have hγ₀_lt : γ₀ < γ₀' := by dsimp [γ₀']; linarith
  have hγ₀'_lt_c : γ₀' < c_min := by
    have hle : γ₀ ≤ c_min / 3 := min_le_right _ _
    dsimp [γ₀']
    linarith
  have hγ₀'_lt_ρ : γ₀' < ρ := hγ₀'_lt_c.trans_le (min_le_left _ _)
  have hγ₀'_lt_m₂ : γ₀' < m₂ := hγ₀'_lt_c.trans_le (min_le_right _ _)
  let R' : ℝ := (R_in + R) / 2
  have hρR' : ρ < R' := by dsimp [R']; linarith
  have hR_in_lt_R' : R_in < R' := by dsimp [R']; linarith
  have hR'R : R' < R := by dsimp [R']; linarith
  -- Shared convex-body pair `(Δ, Δ_in)` in `F = X₁ × ℝ` and shared retraction map `fH`.
  let Δ : Set (↥X₁ × ℝ) := {p | γ₀ ≤ p.2 + ρ ∧ ‖p.1‖ ^ 2 + (p.2 + ρ) ^ 2 ≤ R ^ 2}
  let Δ_in : Set (↥X₁ × ℝ) := {p | γ₀' ≤ p.2 + ρ ∧ ‖p.1‖ ^ 2 + (p.2 + ρ) ^ 2 ≤ R' ^ 2}
  obtain ⟨hΔ_in_sub, hΔ_in_star, h0_Δ, hΔ_in_bdd, hΔ_in_closed⟩ :=
    convexBody_properties (E := ↥X₁) hγ₀_pos hγ₀_lt hγ₀'_lt_ρ hρR' hR'R
  let fH : H → ↥X₁ × ℝ :=
    fun w ↦ (X₁.orthogonalProjectionOnto w, ‖w - (X₁.orthogonalProjectionOnto w : H)‖ - ρ)
  have hfH_cont : Continuous fH :=
    X₁.orthogonalProjectionOnto.continuous.prodMk
      ((continuous_norm.comp
        (continuous_id.sub
          (continuous_subtype_val.comp X₁.orthogonalProjectionOnto.continuous))).sub
        continuous_const)
  have hfH_ne_zero : ∀ w : H, I w < α → fH w ≠ 0 := by
    intro w hw h0
    have h1 : X₁.orthogonalProjectionOnto w = 0 := congrArg Prod.fst h0
    have h2 : ‖w - (X₁.orthogonalProjectionOnto w : H)‖ - ρ = 0 := congrArg Prod.snd h0
    have hw23 : w ∈ X₂ ⊔ X₃ := (ortho_decomp_projections X₁ X₂ X₃ h₁₂ h₁₃ h₂₃ hspan w).2 h1
    have hwnorm : ‖w‖ = ρ := by
      rw [h1, Submodule.coe_zero, sub_zero] at h2
      linarith
    linarith [hsph w ⟨hw23, hwnorm⟩]
  -- Helper: any `(u, (x₁, s))` with `‖u‖ = 1` and `(x₁, s) ∈ Δ` embeds into `B`, satisfies
  -- `fH(x₁ + (s + ρ)u) = (x₁, s)`, and lands in `{I < a₁}` whenever `(x₁, s) ∉ Δ_in`.
  have hpoint_props : ∀ (u : X₂) (_hu : ‖(u : H)‖ = 1) (v : ↥Δ),
      let w : H := (v.1.1 : H) + (v.1.2 + ρ) • (u : H)
      w ∈ marinoSacconBall X₁ X₂ R ∧
        fH w = v.1 ∧
        ‖w - (X₁ ⊔ X₃).starProjection w‖ = v.1.2 + ρ ∧
        (v.1 ∉ Δ_in → I w < a₁) := by
    intro u hu v
    dsimp only
    let w : H := (v.1.1 : H) + (v.1.2 + ρ) • (u : H)
    have hs_pos : 0 < v.1.2 + ρ := hγ₀_pos.trans_le v.2.1
    have hu_smul_norm : ‖((v.1.2 + ρ) • u : X₂)‖ = v.1.2 + ρ := by
      change ‖(v.1.2 + ρ) • (u : H)‖ = v.1.2 + ρ
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le, hu, mul_one]
    have hproj := ortho_proj_add_X₁_X₂ h₁₂ v.1.1 ((v.1.2 + ρ) • u)
    have hproj1 : X₁.orthogonalProjectionOnto w = v.1.1 := hproj.1
    have hproj2 : X₂.orthogonalProjectionOnto w = (v.1.2 + ρ) • u := hproj.2.1
    have hw_norm_sq : ‖w‖ ^ 2 = ‖v.1.1‖ ^ 2 + (v.1.2 + ρ) ^ 2 := by
      simpa [w, hu_smul_norm] using hproj.2.2
    have hw_norm_le : ‖w‖ ≤ R := by nlinarith [hw_norm_sq, v.2.2, norm_nonneg w]
    have hw_ball : w ∈ marinoSacconBall X₁ X₂ R :=
      ⟨Submodule.add_mem_sup v.1.1.2 (X₂.smul_mem (v.1.2 + ρ) u.2), hw_norm_le⟩
    have hf_eq : fH w = v.1 := by
      ext
      · exact congrArg Subtype.val hproj1
      · dsimp only [fH]
        rw [hproj1]
        have hsub_eq : w - (v.1.1 : H) = (v.1.2 + ρ) • (u : H) := by
          dsimp only [w]
          abel
        rw [hsub_eq, norm_smul, Real.norm_of_nonneg hs_pos.le, hu, mul_one]
        ring
    have hdist_X : ‖w - (X₁ ⊔ X₃).starProjection w‖ = v.1.2 + ρ := by
      rw [(ortho_decomp_projections X₁ X₂ X₃ h₁₂ h₁₃ h₂₃ hspan w).1]
      change ‖X₂.orthogonalProjectionOnto w‖ = v.1.2 + ρ
      rw [hproj2, hu_smul_norm]
    have hbdy_w : v.1 ∉ Δ_in → I w < a₁ := by
      intro hv_out
      by_contra hge
      push Not at hge
      have hwK : w ∈ Kset := ⟨hw_ball, hge⟩
      have h1 : m₂ ≤ ‖X₂.orthogonalProjectionOnto w‖ := isMinOn_iff.mp hw_min_le w hwK
      have h2 : ‖w‖ ≤ R_in := isMaxOn_iff.mp hw_max_ge w hwK
      have h1' : γ₀' ≤ v.1.2 + ρ := by
        rw [hproj2, hu_smul_norm] at h1
        linarith
      have h2' : ‖v.1.1‖ ^ 2 + (v.1.2 + ρ) ^ 2 ≤ R' ^ 2 := by
        rw [← hw_norm_sq]
        have hR_in_nonneg : 0 ≤ R_in := norm_nonneg _
        nlinarith [norm_nonneg w]
      exact hv_out ⟨h1', h2'⟩
    exact ⟨hw_ball, hf_eq, hdist_X, hbdy_w⟩
  -- Split by `dim X₂ = 1` vs `dim X₂ ≥ 2`.
  have hdim_pos : 0 < Module.finrank ℝ X₂ := Module.finrank_pos
  by_cases hdim2 : 2 ≤ Module.finrank ℝ X₂
  · -- Case 2: `dim X₂ ≥ 2` via product Thom obstruction against single-critical deformation.
    by_contra hno_two
    have hsub : {w : H | fderiv ℝ I w = 0 ∧ I w ∈ Icc a b}.Subsingleton := by
      intro w₁ hw₁ w₂ hw₂
      by_contra hne
      exact hno_two ⟨w₁, w₂, hne, hw₁.1, hw₂.1, hw₁.2, hw₂.2⟩
    let Mset : Set H := {w : H | γ₀ ≤ ‖w - (X₁ ⊔ X₃).starProjection w‖}
    have hM_ne : Mset.Nonempty := by
      refine ⟨ρ • (e₀ : H), ?_⟩
      have hproj : (X₁ ⊔ X₃).starProjection (ρ • (e₀ : H)) = 0 := by
        rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr,
          Submodule.coe_zero]
        exact (Submodule.mem_orthogonal (X₁ ⊔ X₃) (ρ • (e₀ : H))).mpr fun z hz ↦
          Submodule.isOrtho_iff_inner_eq.mp (Submodule.isOrtho_sup_left.mpr ⟨h₁₂, h₂₃.symm⟩)
            z hz _ (X₂.smul_mem ρ e₀.2)
      dsimp only [Mset, mem_ofPred_eq]
      rw [hproj, sub_zero, norm_smul, Real.norm_of_nonneg hρ.le, he₀_norm, mul_one]
      linarith
    obtain ⟨Φ, U', hU'_open, hU'_null, hΦ0, hΦ_dec, hΦ1⟩ :=
      PaperLib.CriticalPoint.exists_nabla_deformation_avoiding_single_critical hI hδ hγ₀_pos
        hγ₀_lt_half hnabla' haa₁ ha₁b₁ hb₁b hps hsub hM_ne
    let V₁ : Set Mset := {m : Mset | I m.1 < a₁'}
    have hV₁_open : IsOpen V₁ :=
      isOpen_lt (hI.continuous.comp continuous_subtype_val) continuous_const
    obtain ⟨σ, hσ⟩ := PaperLib.AlgebraicTopology.exists_ne_zero_singularCohomology_unitSphere
      (E := ↥X₂) (ULift ℚ) hdim2
    have hd_ge1 : 1 ≤ Module.finrank ℝ X₂ - 1 := by omega
    have hF_ge1 : 1 ≤ Module.finrank ℝ (↥X₁ × ℝ) := by
      rw [Module.finrank_prod, Module.finrank_self]
      omega
    have hsphere_norm : ∀ u : Metric.sphere (0 : ↥X₂) 1, ‖(u.1 : H)‖ = 1 := fun u ↦ by
      have h := Metric.mem_sphere.mp u.2
      rw [dist_zero_right] at h
      exact h
    let ι : C(Metric.sphere (0 : ↥X₂) 1 × ↥Δ, Mset) :=
      ⟨fun p ↦ ⟨(p.2.1.1 : H) + (p.2.1.2 + ρ) • (p.1.1 : H), by
        have hpt := hpoint_props p.1.1 (hsphere_norm p.1) p.2
        dsimp only [Mset, mem_ofPred_eq]
        rw [hpt.2.2.1]
        exact p.2.2.1⟩, by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_snd))).add
          (((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).add
            continuous_const).smul
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))⟩
    let fM : C(Mset, ↥X₁ × ℝ) := ⟨fun m ↦ fH m.1, hfH_cont.comp continuous_subtype_val⟩
    have hproj2_ne : ∀ m : Mset, ‖X₂.orthogonalProjectionOnto m.1‖ ≠ 0 := by
      intro m
      have hm_ge : γ₀ ≤ ‖X₂.orthogonalProjectionOnto m.1‖ := by
        have h1 := (ortho_decomp_projections X₁ X₂ X₃ h₁₂ h₁₃ h₂₃ hspan m.1).1
        have h2 : γ₀ ≤ ‖m.1 - (X₁ ⊔ X₃).starProjection m.1‖ := m.2
        rw [h1] at h2
        exact h2
      linarith
    let gM : C(Mset, Metric.sphere (0 : ↥X₂) 1) :=
      ⟨fun m ↦ ⟨‖X₂.orthogonalProjectionOnto m.1‖⁻¹ • X₂.orthogonalProjectionOnto m.1, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (hproj2_ne m)]⟩, by
        refine Continuous.subtype_mk ?_ _
        have hc : Continuous (fun m : Mset ↦ X₂.orthogonalProjectionOnto m.1) :=
          X₂.orthogonalProjectionOnto.continuous.comp continuous_subtype_val
        exact ((continuous_norm.comp hc).inv₀ hproj2_ne).smul hc⟩
    have hobs :=
      AlgebraicTopology.not_exists_homotopy_into_open_union_nullhomotopic_of_sphereProd_retract
        (M := Mset) (V₁ := V₁) (U' := U') hV₁_open hU'_open hU'_null
      (B := Metric.sphere (0 : ↥X₂) 1) (K := ULift ℚ) hd_ge1 hσ
      (F := ↥X₁ × ℝ) hF_ge1 hΔ_in_sub hΔ_in_star h0_Δ hΔ_in_bdd hΔ_in_closed
      ι fM gM
      (fun m hm ↦ hfH_ne_zero m.1 (hm.trans ha₁'α))
      (fun p ↦ by
        apply Subtype.ext
        have hu := hsphere_norm p.1
        have hs_pos : 0 < p.2.1.2 + ρ := hγ₀_pos.trans_le p.2.2.1
        have hp2 := (ortho_proj_add_X₁_X₂ h₁₂ p.2.1.1 ((p.2.1.2 + ρ) • p.1.1)).2.1
        change ‖X₂.orthogonalProjectionOnto ((p.2.1.1 : H) + (p.2.1.2 + ρ) • (p.1.1 : H))‖⁻¹ •
          X₂.orthogonalProjectionOnto ((p.2.1.1 : H) + (p.2.1.2 + ρ) • (p.1.1 : H)) = p.1.1
        have hp2' : X₂.orthogonalProjectionOnto ((p.2.1.1 : H) + (p.2.1.2 + ρ) • (p.1.1 : H)) =
            (p.2.1.2 + ρ) • p.1.1 := hp2
        rw [hp2']
        have hnorm : ‖(p.2.1.2 + ρ) • p.1.1‖ = p.2.1.2 + ρ := by
          change ‖(p.2.1.2 + ρ) • (p.1.1 : H)‖ = p.2.1.2 + ρ
          rw [norm_smul, Real.norm_of_nonneg hs_pos.le, hu, mul_one]
        rw [hnorm, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul])
      (fun p ↦ (hpoint_props p.1.1 (hsphere_norm p.1) p.2).2.1)
      (fun p hp ↦ ((hpoint_props p.1.1 (hsphere_norm p.1) p.2).2.2.2 hp).trans ha₁a₁')
    exact hobs ⟨Φ, hΦ0, fun t m hm ↦ (hΦ_dec t m).trans_lt hm, fun p ↦ by
      have hle : I (ι p).1 ≤ b₁ := hB_le_b₁ _ (hpoint_props p.1.1 (hsphere_norm p.1) p.2).1
      rcases hΦ1 (ι p) hle with hlow | hU
      · exact Or.inl (hlow.trans_lt ha₁a₁')
      · exact Or.inr hU⟩
  · -- Case 1: `dim X₂ = 1`, producing one critical point in each separated half-space `± e₀`.
    have hdim1 : Module.finrank ℝ X₂ = 1 := by omega
    have hcrit_half : ∀ u : X₂, ‖(u : H)‖ = 1 →
        ∃ w : H, γ₀ ≤ ⟪w, (u : H)⟫_ℝ ∧ fderiv ℝ I w = 0 ∧ I w ∈ Icc a b := by
      intro u hu
      by_contra hno
      have hno' : ∀ w : H, γ₀ ≤ ⟪w, (u : H)⟫_ℝ → I w ∈ Icc a b → fderiv ℝ I w ≠ 0 :=
        fun w hw1 hw2 hcrit ↦ hno ⟨w, hw1, hcrit, hw2⟩
      have hu_norm_eq : ∀ y : H, ‖y - (X₁ ⊔ X₃).starProjection y‖ = |⟪y, (u : H)⟫_ℝ| :=
        unit_vector_one_dim_repr X₁ X₂ X₃ h₁₂ h₁₃ h₂₃ hspan hdim1 u hu
      obtain ⟨Φ, hΦ0, hΦ_dec, hΦ1⟩ :=
        PaperLib.CriticalPoint.exists_nabla_deformation_of_no_critical_on hI hδ hγ₀_pos
          hγ₀_lt_half hnabla' haa₁ ha₁b₁ hb₁b hps hu_norm_eq hno'
      let Mu : Set H := {w : H | γ₀ ≤ ⟪w, (u : H)⟫_ℝ}
      let V₁ : Set Mu := {m : Mu | I m.1 ≤ a₁}
      let ι : C(↥Δ, Mu) :=
        ⟨fun v ↦ ⟨(v.1.1 : H) + (v.1.2 + ρ) • (u : H), by
          dsimp only [Mu, mem_ofPred_eq]
          rw [inner_add_left, inner_smul_left,
            Submodule.isOrtho_iff_inner_eq.mp h₁₂ _ v.1.1.2 _ u.2, zero_add,
            real_inner_self_eq_norm_sq, hu]
          simpa using v.2.1⟩, by
          refine Continuous.subtype_mk ?_ _
          exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).add
            (((continuous_snd.comp continuous_subtype_val).add continuous_const).smul
              continuous_const)⟩
      let fM : C(Mu, ↥X₁ × ℝ) := ⟨fun m ↦ fH m.1, hfH_cont.comp continuous_subtype_val⟩
      have hobs := PaperLib.AlgebraicTopology.not_exists_homotopy_into_open_of_convexBody_retract
        (M := Mu) (V₁ := V₁) (F := ↥X₁ × ℝ)
        hΔ_in_sub hΔ_in_star h0_Δ hΔ_in_bdd hΔ_in_closed
        ι fM
        (fun m hm ↦ hfH_ne_zero m.1 (hm.trans_lt (ha₁a₁'.trans ha₁'α)))
        (fun v ↦ (hpoint_props u hu v).2.1)
        (fun v hv ↦ ((hpoint_props u hu v).2.2.2 hv).le)
      exact hobs ⟨Φ, hΦ0, fun t m hm ↦ (hΦ_dec t m).trans hm,
        fun v ↦ hΦ1 (ι v) (hB_le_b₁ _ (hpoint_props u hu v).1)⟩
    obtain ⟨w₁, hw₁_pos, hw₁_crit, hw₁_ab⟩ := hcrit_half e₀ he₀_norm
    have hneg_norm : ‖((-e₀ : X₂) : H)‖ = 1 := by
      rw [Submodule.coe_neg, norm_neg]
      exact he₀_norm
    obtain ⟨w₂, hw₂_neg, hw₂_crit, hw₂_ab⟩ := hcrit_half (-e₀) hneg_norm
    have hne : w₁ ≠ w₂ := by
      intro heq
      rw [Submodule.coe_neg, inner_neg_right] at hw₂_neg
      rw [heq] at hw₁_pos
      linarith
    exact ⟨w₁, w₂, hne, hw₁_crit, hw₂_crit, hw₁_ab, hw₂_ab⟩

/-- Unfolded-membership interface to `CriticalPoint.marinoSaccon_sphereTorus_linking`. -/
theorem marinoSaccon_sphereTorus_linking_explicit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (X₁ X₂ X₃ : Submodule ℝ H) [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]
    [Nontrivial X₂] [(X₁ ⊔ X₃).HasOrthogonalProjection]
    (h₁₂ : X₁.IsOrtho X₂) (h₁₃ : X₁.IsOrtho X₃) (h₂₃ : X₂.IsOrtho X₃)
    (hspan : X₁ ⊔ X₂ ⊔ X₃ = ⊤)
    {I : H → ℝ} (hI : ContDiff ℝ 1 I) {ρ R a b : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hbdy : ∀ w : H, ((w ∈ X₁ ∧ ‖w‖ ≤ R) ∨ (w ∈ X₁ ⊔ X₂ ∧ ‖w‖ = R)) → I w < a)
    (hsph : ∃ α > a, ∀ w : H, w ∈ X₂ ⊔ X₃ → ‖w‖ = ρ → α ≤ I w)
    (htop : ∀ w : H, w ∈ X₁ ⊔ X₂ → ‖w‖ ≤ R → I w < b)
    (hnabla : NablaCondition I (X₁ ⊔ X₃) (a : EReal) (b : EReal))
    (hps : ∀ c ∈ Icc a b, TauCeti.IsPalaisSmaleAt I c) :
    ∃ w₁ w₂ : H, w₁ ≠ w₂ ∧ fderiv ℝ I w₁ = 0 ∧ fderiv ℝ I w₂ = 0 ∧
      I w₁ ∈ Icc a b ∧ I w₂ ∈ Icc a b := by
  obtain ⟨α, haα, hα⟩ := hsph
  exact marinoSaccon_sphereTorus_linking X₁ X₂ X₃ h₁₂ h₁₃ h₂₃ hspan hI hρ hρR haα
    (fun w hw ↦ hbdy w hw) (fun w ⟨hw, hnorm⟩ ↦ hα w hw hnorm)
    (fun w ⟨hw, hnorm⟩ ↦ htop w hw hnorm) hnabla hps

/-- Under the hypotheses of `CriticalPoint.marinoSaccon_sphereTorus_linking`, both critical points
are nonzero because $0 \in X_1$ satisfies $I(0) < a \le I(w_i)$. -/
theorem marinoSaccon_exists_two_nontrivial_critical_points
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (X₁ X₂ X₃ : Submodule ℝ H) [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]
    [Nontrivial X₂] [(X₁ ⊔ X₃).HasOrthogonalProjection]
    (h₁₂ : X₁.IsOrtho X₂) (h₁₃ : X₁.IsOrtho X₃) (h₂₃ : X₂.IsOrtho X₃)
    (hspan : X₁ ⊔ X₂ ⊔ X₃ = ⊤)
    {I : H → ℝ} (hI : ContDiff ℝ 1 I) {ρ R a b : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hbdy : ∀ w ∈ marinoSacconTorusBoundary X₁ X₂ R, I w < a)
    (hsph : ∃ α > a, ∀ w ∈ marinoSacconSphere X₂ X₃ ρ, α ≤ I w)
    (htop : ∀ w ∈ marinoSacconBall X₁ X₂ R, I w < b)
    (hnabla : NablaCondition I (X₁ ⊔ X₃) (a : EReal) (b : EReal))
    (hps : ∀ c ∈ Icc a b, TauCeti.IsPalaisSmaleAt I c) :
    ∃ w₁ w₂ : H, w₁ ≠ w₂ ∧ w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ fderiv ℝ I w₁ = 0 ∧ fderiv ℝ I w₂ = 0 ∧
      I w₁ ∈ Icc a b ∧ I w₂ ∈ Icc a b := by
  obtain ⟨α, haα, hα⟩ := hsph
  obtain ⟨w₁, w₂, hne, hcrit₁, hcrit₂, hmem₁, hmem₂⟩ :=
    marinoSaccon_sphereTorus_linking X₁ X₂ X₃ h₁₂ h₁₃ h₂₃ hspan hI hρ hρR haα hbdy hα htop
      hnabla hps
  have hI0 : I 0 < a := hbdy 0 (zero_mem_marinoSacconTorusBoundary X₁ X₂ (hρ.trans hρR).le)
  refine ⟨w₁, w₂, hne, ?_, ?_, hcrit₁, hcrit₂, hmem₁, hmem₂⟩
  · rintro rfl
    linarith [hmem₁.1]
  · rintro rfl
    linarith [hmem₂.1]

/-- Finite-dimensional specialization of `CriticalPoint.marinoSaccon_sphereTorus_linking`: when
$X_3$ is also finite-dimensional, compactness of $S_\rho$ upgrades pointwise $a < I(w)$ on
$S_\rho$ to a uniform lower bound $\alpha > a$. -/
theorem marinoSaccon_sphereTorus_linking_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (X₁ X₂ X₃ : Submodule ℝ H) [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]
    [FiniteDimensional ℝ X₃] [Nontrivial X₂]
    (h₁₂ : X₁.IsOrtho X₂) (h₁₃ : X₁.IsOrtho X₃) (h₂₃ : X₂.IsOrtho X₃)
    (hspan : X₁ ⊔ X₂ ⊔ X₃ = ⊤)
    {I : H → ℝ} (hI : ContDiff ℝ 1 I) {ρ R a b : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hbdy : ∀ w ∈ marinoSacconTorusBoundary X₁ X₂ R, I w < a)
    (hsph : ∀ w ∈ marinoSacconSphere X₂ X₃ ρ, a < I w)
    (htop : ∀ w ∈ marinoSacconBall X₁ X₂ R, I w < b)
    (hnabla : NablaCondition I (X₁ ⊔ X₃) (a : EReal) (b : EReal))
    (hps : ∀ c ∈ Icc a b, TauCeti.IsPalaisSmaleAt I c) :
    ∃ w₁ w₂ : H, w₁ ≠ w₂ ∧ fderiv ℝ I w₁ = 0 ∧ fderiv ℝ I w₂ = 0 ∧
      I w₁ ∈ Icc a b ∧ I w₂ ∈ Icc a b := by
  have hS_comp : IsCompact (marinoSacconSphere X₂ X₃ ρ) := by
    have heq : marinoSacconSphere X₂ X₃ ρ =
        Subtype.val '' Metric.sphere (0 : ↥(X₂ ⊔ X₃)) ρ := by
      ext w
      simp only [mem_marinoSacconSphere_iff, mem_image, Metric.mem_sphere, dist_zero_right]
      exact ⟨fun ⟨hw, hwρ⟩ ↦ ⟨⟨w, hw⟩, hwρ, rfl⟩,
        fun ⟨⟨v, hv⟩, hvρ, hvw⟩ ↦ hvw ▸ ⟨hv, hvρ⟩⟩
    rw [heq]
    exact (isCompact_sphere (0 : ↥(X₂ ⊔ X₃)) ρ).image continuous_subtype_val
  obtain ⟨w_min, hw_min_mem, hw_min⟩ :=
    hS_comp.exists_isMinOn (nonempty_marinoSacconSphere X₂ X₃ hρ) hI.continuous.continuousOn
  exact marinoSaccon_sphereTorus_linking X₁ X₂ X₃ h₁₂ h₁₃ h₂₃ hspan hI hρ hρR
    (hsph w_min hw_min_mem) hbdy (fun w hw ↦ isMinOn_iff.mp hw_min w hw) htop hnabla hps

end LinkingTheorem

section BaseCasesAndSharpness

/-- **Unconditional 1D base case of Marino--Saccon linking** ($H = \mathbb{R}$, $X_1 = \bot$,
$X_2 = \top$, $X_3 = \bot$), proved under standard Lean axioms. For any $C^1$ function
$I \colon \mathbb{R} \to \mathbb{R}$ and $0 < \rho < R$ with $I(0), I(\pm R) < a < I(\pm \rho)$
and $I < b$ on $[-R, R]$, $I$ attains distinct interior critical points $w_1 \in (-R, 0)$ and
$w_2 \in (0, R)$ with $I(w_i) \in [a, b]$. -/
theorem marinoSaccon_baseCase_real {I : ℝ → ℝ} (hI : ContDiff ℝ 1 I)
    {ρ R a b : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (h0 : I 0 < a) (hnegR : I (-R) < a) (hposR : I R < a)
    (hnegρ : a < I (-ρ)) (hposρ : a < I ρ)
    (htop : ∀ x ∈ Icc (-R) R, I x < b) :
    ∃ w₁ w₂ : ℝ, w₁ ∈ Ioo (-R) 0 ∧ w₂ ∈ Ioo 0 R ∧ w₁ ≠ w₂ ∧
      deriv I w₁ = 0 ∧ deriv I w₂ = 0 ∧ I w₁ ∈ Icc a b ∧ I w₂ ∈ Icc a b := by
  have hR : 0 < R := hρ.trans hρR
  obtain ⟨w₁, hw₁_mem, hw₁_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith)) (hI.continuous.continuousOn (s := Icc (-R) 0))
  have hIw₁_gt : a < I w₁ :=
    hnegρ.trans_le (isMaxOn_iff.mp hw₁_max (-ρ) ⟨by linarith, by linarith⟩)
  have hw₁_ioo : w₁ ∈ Ioo (-R) 0 := by
    refine ⟨lt_of_le_of_ne hw₁_mem.1 ?_, lt_of_le_of_ne hw₁_mem.2 ?_⟩
    · intro heq
      linarith [heq ▸ hIw₁_gt]
    · intro heq
      linarith [heq ▸ hIw₁_gt]
  have hw₁_loc : IsLocalMax I w₁ :=
    hw₁_max.isLocalMax (mem_nhds_iff.mpr ⟨Ioo (-R) 0, Ioo_subset_Icc_self, isOpen_Ioo, hw₁_ioo⟩)
  obtain ⟨w₂, hw₂_mem, hw₂_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hR.le) (hI.continuous.continuousOn (s := Icc 0 R))
  have hIw₂_gt : a < I w₂ :=
    hposρ.trans_le (isMaxOn_iff.mp hw₂_max ρ ⟨hρ.le, hρR.le⟩)
  have hw₂_ioo : w₂ ∈ Ioo 0 R := by
    refine ⟨lt_of_le_of_ne hw₂_mem.1 ?_, lt_of_le_of_ne hw₂_mem.2 ?_⟩
    · intro heq
      linarith [heq ▸ hIw₂_gt]
    · intro heq
      linarith [heq ▸ hIw₂_gt]
  have hw₂_loc : IsLocalMax I w₂ :=
    hw₂_max.isLocalMax (mem_nhds_iff.mpr ⟨Ioo 0 R, Ioo_subset_Icc_self, isOpen_Ioo, hw₂_ioo⟩)
  refine ⟨w₁, w₂, hw₁_ioo, hw₂_ioo, by linarith [hw₁_ioo.2, hw₂_ioo.1],
    hw₁_loc.deriv_eq_zero, hw₂_loc.deriv_eq_zero,
    ⟨hIw₁_gt.le, (htop w₁ ⟨hw₁_mem.1, hw₁_mem.2.trans hR.le⟩).le⟩,
    ⟨hIw₂_gt.le, (htop w₂ ⟨( by linarith : -R ≤ 0).trans hw₂_mem.1, hw₂_mem.2⟩).le⟩⟩

/-- **Unconditional 2D base case of Marino--Saccon linking** ($H = \mathbb{R}^2$,
$X_1 = \mathbb{R} e_0$, $X_2 = \mathbb{R} e_1$, $X_3 = \bot$), proved under standard Lean axioms.
Maximizing $I$ separately on the upper and lower closed half-disks of radius $R$ yields two
distinct interior critical points in $I^{-1}([a, b])$. -/
theorem marinoSaccon_baseCase_fin_two_bot_X₃
    {I : EuclideanSpace ℝ (Fin 2) → ℝ} (hI : ContDiff ℝ 1 I)
    {ρ R a b : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hbdy : ∀ w : EuclideanSpace ℝ (Fin 2),
      ((w 1 = 0 ∧ ‖w‖ ≤ R) ∨ ‖w‖ = R) → I w < a)
    (hsph_pos : a < I (ρ • EuclideanSpace.single 1 1))
    (hsph_neg : a < I ((-ρ) • EuclideanSpace.single 1 1))
    (htop : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ R → I w < b) :
    ∃ w₁ w₂ : EuclideanSpace ℝ (Fin 2), w₁ ≠ w₂ ∧
      fderiv ℝ I w₁ = 0 ∧ fderiv ℝ I w₂ = 0 ∧ I w₁ ∈ Icc a b ∧ I w₂ ∈ Icc a b := by
  have hR : 0 < R := hρ.trans hρR
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hcoord1_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) = fun x ↦ innerSL ℝ e₁ x := by
      ext x
      simp [e₁, PiLp.inner_apply]
    rw [heq]
    exact (innerSL ℝ e₁).continuous
  let D_pos : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ≤ R ∧ 0 ≤ x 1}
  let D_neg : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ≤ R ∧ x 1 ≤ 0}
  have hD_pos_comp : IsCompact D_pos := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const hcoord1_cont)) ?_
    intro x hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
  have hD_neg_comp : IsCompact D_neg := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le hcoord1_cont continuous_const)) ?_
    intro x hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
  have hp_pos : ρ • e₁ ∈ D_pos :=
    ⟨by rw [norm_smul, Real.norm_of_nonneg hρ.le, he₁_norm, mul_one]; exact hρR.le,
      by simp [e₁, hρ.le]⟩
  have hp_neg : (-ρ) • e₁ ∈ D_neg :=
    ⟨by rw [norm_smul, norm_neg, Real.norm_of_nonneg hρ.le, he₁_norm, mul_one]; exact hρR.le,
      by simp [e₁, hρ.le]⟩
  obtain ⟨w₁, hw₁_mem, hw₁_max⟩ :=
    hD_pos_comp.exists_isMaxOn ⟨ρ • e₁, hp_pos⟩ hI.continuous.continuousOn
  have hIw₁_gt : a < I w₁ := hsph_pos.trans_le (isMaxOn_iff.mp hw₁_max (ρ • e₁) hp_pos)
  have hw₁_int : ‖w₁‖ < R ∧ 0 < w₁ 1 := by
    refine ⟨lt_of_le_of_ne hw₁_mem.1 fun hEq ↦ ?_, lt_of_le_of_ne hw₁_mem.2 fun hEq ↦ ?_⟩
    · linarith [hbdy w₁ (Or.inr hEq)]
    · linarith [hbdy w₁ (Or.inl ⟨hEq.symm, hw₁_mem.1⟩)]
  have hw₁_loc : IsLocalMax I w₁ := by
    refine hw₁_max.isLocalMax (mem_nhds_iff.mpr ⟨{x | ‖x‖ < R ∧ 0 < x 1},
      fun x hx ↦ ⟨hx.1.le, hx.2.le⟩, ?_, hw₁_int⟩)
    exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const hcoord1_cont)
  obtain ⟨w₂, hw₂_mem, hw₂_max⟩ :=
    hD_neg_comp.exists_isMaxOn ⟨(-ρ) • e₁, hp_neg⟩ hI.continuous.continuousOn
  have hIw₂_gt : a < I w₂ := hsph_neg.trans_le (isMaxOn_iff.mp hw₂_max ((-ρ) • e₁) hp_neg)
  have hw₂_int : ‖w₂‖ < R ∧ w₂ 1 < 0 := by
    refine ⟨lt_of_le_of_ne hw₂_mem.1 fun hEq ↦ ?_, lt_of_le_of_ne hw₂_mem.2 fun hEq ↦ ?_⟩
    · linarith [hbdy w₂ (Or.inr hEq)]
    · linarith [hbdy w₂ (Or.inl ⟨hEq, hw₂_mem.1⟩)]
  have hw₂_loc : IsLocalMax I w₂ := by
    refine hw₂_max.isLocalMax (mem_nhds_iff.mpr ⟨{x | ‖x‖ < R ∧ x 1 < 0},
      fun x hx ↦ ⟨hx.1.le, hx.2.le⟩, ?_, hw₂_int⟩)
    exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt hcoord1_cont continuous_const)
  have hne : w₁ ≠ w₂ := fun heq ↦ by
    have h1 := hw₁_int.2
    rw [heq] at h1
    linarith [hw₂_int.2]
  exact ⟨w₁, w₂, hne, hw₁_loc.fderiv_eq_zero, hw₂_loc.fderiv_eq_zero,
    ⟨hIw₁_gt.le, (htop w₁ hw₁_mem.1).le⟩, ⟨hIw₂_gt.le, (htop w₂ hw₂_mem.1).le⟩⟩

/-- **Sharpness of `Nontrivial X₂` in Marino--Saccon linking** (proved under standard Lean axioms).
On $H = \mathbb{R}^2$ with $X_1 = \top$, $X_2 = \bot$, $X_3 = \bot$, $I(x) = -\|x\|^2$, $\rho = 1$,
$R = 2$, $a = 1$, and $b = 2$, every hypothesis of `marinoSaccon_sphereTorus_linking` except
`Nontrivial X₂` holds simultaneously, yet $I$ has no critical points in $I^{-1}([1, 2])$. -/
theorem not_marinoSaccon_without_nontrivial_X₂ :
    let X₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
    let X₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊥
    let X₃ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊥
    let I : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -‖x‖ ^ 2
    X₁.IsOrtho X₂ ∧ X₁.IsOrtho X₃ ∧ X₂.IsOrtho X₃ ∧ X₁ ⊔ X₂ ⊔ X₃ = ⊤ ∧
      ContDiff ℝ 1 I ∧
      (∀ w : EuclideanSpace ℝ (Fin 2),
        ((w ∈ X₁ ∧ ‖w‖ ≤ 2) ∨ (w ∈ X₁ ⊔ X₂ ∧ ‖w‖ = 2)) → I w < 1) ∧
      (∃ α > (1 : ℝ), ∀ w : EuclideanSpace ℝ (Fin 2), w ∈ X₂ ⊔ X₃ → ‖w‖ = 1 → α ≤ I w) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), w ∈ X₁ ⊔ X₂ → ‖w‖ ≤ 2 → I w < 2) ∧
      NablaCondition I (X₁ ⊔ X₃) (1 : EReal) (2 : EReal) ∧
      (∀ c ∈ Icc (1 : ℝ) 2, TauCeti.IsPalaisSmaleAt I c) ∧
      ¬ ∃ w : EuclideanSpace ℝ (Fin 2), fderiv ℝ I w = 0 ∧ I w ∈ Icc (1 : ℝ) 2 := by
  intro X₁ X₂ X₃ I
  refine ⟨Submodule.isOrtho_bot_right, Submodule.isOrtho_bot_right, Submodule.isOrtho_bot_right,
    by simp [X₁, X₂, X₃], (contDiff_norm_sq ℝ).neg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w _
    have hsq : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
    change -‖w‖ ^ 2 < 1
    linarith
  · refine ⟨2, by norm_num, fun w hw hnorm ↦ ?_⟩
    have hw0 : w = 0 := by simpa [X₂, X₃] using hw
    rw [hw0, norm_zero] at hnorm
    norm_num at hnorm
  · intro w _ _
    have hsq : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
    change -‖w‖ ^ 2 < 2
    linarith
  · refine ⟨1, one_pos, 1, one_pos, fun w hwa _ _ ↦ ?_⟩
    have hw_ge : (1 : ℝ) ≤ -‖w‖ ^ 2 := EReal.coe_le_coe_iff.mp hwa
    nlinarith [sq_nonneg ‖w‖]
  · intro c _
    exact (TauCeti.isPalaisSmale_neg.mpr
      TauCeti.isPalaisSmale_norm_sq_euclidean_fin_two).isPalaisSmaleAt c
  · rintro ⟨w, -, hw_mem⟩
    have hw_ge : (1 : ℝ) ≤ -‖w‖ ^ 2 := hw_mem.1
    nlinarith [sq_nonneg ‖w‖]

/-- **Sharpness of the sphere lower bound in Marino--Saccon linking** (proved under standard Lean
axioms). On $H = \mathbb{R}^2$ with $X_1 = \mathbb{R} e_0$, $X_2 = \mathbb{R} e_1$ (nontrivial!),
$X_3 = \bot$, and $I(x) = -\|x\|^2$, all hypotheses of `marinoSaccon_sphereTorus_linking` except
the sphere lower bound hold for $\rho = 1$, $R = 2$, $a = 1$, $b = 2$, yet $I$ has no critical
points in $I^{-1}([1, 2])$. -/
theorem not_marinoSaccon_without_sphere_bound :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let X₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    let X₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
    let X₃ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊥
    let I : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -‖x‖ ^ 2
    Nontrivial X₂ ∧ X₁.IsOrtho X₂ ∧ X₁.IsOrtho X₃ ∧ X₂.IsOrtho X₃ ∧ X₁ ⊔ X₂ ⊔ X₃ = ⊤ ∧
      ContDiff ℝ 1 I ∧
      (∀ w : EuclideanSpace ℝ (Fin 2),
        ((w ∈ X₁ ∧ ‖w‖ ≤ 2) ∨ (w ∈ X₁ ⊔ X₂ ∧ ‖w‖ = 2)) → I w < 1) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), w ∈ X₁ ⊔ X₂ → ‖w‖ ≤ 2 → I w < 2) ∧
      NablaCondition I (X₁ ⊔ X₃) (1 : EReal) (2 : EReal) ∧
      (∀ c ∈ Icc (1 : ℝ) 2, TauCeti.IsPalaisSmaleAt I c) ∧
      ¬ ∃ w : EuclideanSpace ℝ (Fin 2), fderiv ℝ I w = 0 ∧ I w ∈ Icc (1 : ℝ) 2 := by
  intro e₀ e₁ X₁ X₂ X₃ I
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have h1 : e₁ 1 = 0 := by simp [h0]
    simp [e₁] at h1
  have hnt : Nontrivial X₂ :=
    ⟨⟨0, ⟨e₁, Submodule.subset_span (mem_singleton e₁)⟩, Subtype.coe_ne_coe.mp he₁_ne.symm⟩⟩
  have h₁₂ : X₁.IsOrtho X₂ := by
    rw [Submodule.isOrtho_span]
    rintro u (rfl : u = e₀) v (rfl : v = e₁)
    simp [e₀, e₁, PiLp.inner_apply]
  have hspan : X₁ ⊔ X₂ ⊔ X₃ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • e₀ + x 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀, e₁]
    rw [hx]
    exact Submodule.mem_sup_left (Submodule.add_mem_sup
      (Submodule.smul_mem X₁ (x 0) (Submodule.subset_span (mem_singleton e₀)))
      (Submodule.smul_mem X₂ (x 1) (Submodule.subset_span (mem_singleton e₁))))
  refine ⟨hnt, h₁₂, Submodule.isOrtho_bot_right, Submodule.isOrtho_bot_right, hspan,
    (contDiff_norm_sq ℝ).neg, ?_, ?_, ?_, ?_, ?_⟩
  · intro w _
    have hsq : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
    change -‖w‖ ^ 2 < 1
    linarith
  · intro w _ _
    have hsq : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
    change -‖w‖ ^ 2 < 2
    linarith
  · refine ⟨1, one_pos, 1, one_pos, fun w hwa _ _ ↦ ?_⟩
    have hw_ge : (1 : ℝ) ≤ -‖w‖ ^ 2 := EReal.coe_le_coe_iff.mp hwa
    nlinarith [sq_nonneg ‖w‖]
  · intro c _
    exact (TauCeti.isPalaisSmale_neg.mpr
      TauCeti.isPalaisSmale_norm_sq_euclidean_fin_two).isPalaisSmaleAt c
  · rintro ⟨w, -, hw_mem⟩
    have hw_ge : (1 : ℝ) ≤ -‖w‖ ^ 2 := hw_mem.1
    nlinarith [sq_nonneg ‖w‖]

end BaseCasesAndSharpness

end CriticalPoint

end
