module

public import PaperLib.Topology.Coarse.Maps
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Uniformly Proper Maps, Equivariant Lipschitz Homotopies, and FUPD Isometric Actions

This module develops the general metric-coarse theory of globally Lipschitz maps
(`Metric.IsLipschitzMap`), metrically uniformly proper maps (`Metric.IsUniformlyProper`),
equivariant Lipschitz homotopies (`Metric.IsEquivLipschitzHomotopy`,
`Metric.IsEquivLipschitzHomotopic`), equivariant Lipschitz-homotopy equivalences
(`Metric.IsEquivLipschitzHomotopyEquiv`), and free uniformly properly discontinuous isometric
group actions (`Metric.IsFreeUniformlyProperlyDiscontinuous`).

## Main declarations

- `Metric.IsLipschitzMap`, `Metric.isLipschitzMap_def`, `Metric.isLipschitzMap_iff`,
  `LipschitzWith.isLipschitzMap`, `Metric.IsLipschitzMap.id`, `Metric.IsLipschitzMap.const`,
  `Metric.IsLipschitzMap.comp`, `Metric.IsLipschitzMap.prodMap`,
  `Metric.IsLipschitzMap.continuous`, `Metric.IsLipschitzMap.uniformContinuous`,
  `Metric.IsLipschitzMap.isBornologous`.
- `Metric.IsUniformlyProper`, `Metric.isUniformlyProper_def`,
  `Metric.IsUniformlyProper.isBounded_preimage`, `Metric.IsUniformlyProper.id`,
  `Metric.IsUniformlyProper.comp`, `Metric.IsUniformlyProper.of_isometry`,
  `Metric.IsUniformlyProper.isCoarselyProper`,
  `Metric.IsLipschitzMap.isCoarseMap_of_isUniformlyProper`.
- `Metric.IsEquivLipschitzHomotopy`, `Metric.IsEquivLipschitzHomotopic`,
  `Metric.IsEquivLipschitzHomotopic.refl`, `Metric.IsEquivLipschitzHomotopic.symm`,
  `Metric.IsEquivLipschitzHomotopic.trans`, `Metric.IsEquivLipschitzHomotopic.exists_dist_le`,
  `Metric.IsEquivLipschitzHomotopic.isCoarselyClose`,
  `Metric.IsUniformlyProper.of_isEquivLipschitzHomotopy`,
  `Metric.IsEquivLipschitzHomotopic.isUniformlyProper_iff`.
- `Metric.IsEquivLipschitzHomotopyEquiv`, `Metric.IsEquivLipschitzHomotopyEquiv.id`,
  `Metric.IsEquivLipschitzHomotopyEquiv.symm`, `Metric.IsEquivLipschitzHomotopyEquiv.comp`,
  `Metric.IsEquivLipschitzHomotopyEquiv.isUniformlyProper`,
  `Metric.IsEquivLipschitzHomotopyEquiv.isCoarseEquiv`,
  `Metric.IsEquivLipschitzHomotopyEquiv.isCoarseMap`.
- `Metric.IsFreeUniformlyProperlyDiscontinuous`,
  `Metric.IsFreeUniformlyProperlyDiscontinuous.eq_one_of_smul_eq`,
  `Metric.IsFreeUniformlyProperlyDiscontinuous.disjoint_ball_smul`,
  `Metric.isFreeUniformlyProperlyDiscontinuous_multiplicativeInt_real`,
  `Metric.not_isUniformlyProper_const_real`.
-/

public section

open CoarseSpace Filter Function Set
open scoped NNReal Topology unitInterval

namespace Metric

/-! ### 1. Globally Lipschitz maps and bornologous bridge -/

section LipschitzMaps

variable {W X Y Z : Type*} [PseudoMetricSpace W] [PseudoMetricSpace X]
  [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A map `f : X → Y` between pseudometric spaces is globally **Lipschitz** if it satisfies
`LipschitzWith K f` for some constant `K : ℝ≥0`. -/
def IsLipschitzMap (f : X → Y) : Prop :=
  ∃ K : ℝ≥0, LipschitzWith K f

theorem isLipschitzMap_def (f : X → Y) :
    IsLipschitzMap f ↔ ∃ K : ℝ≥0, LipschitzWith K f := Iff.rfl

theorem isLipschitzMap_iff {f : X → Y} :
    IsLipschitzMap f ↔ ∃ K : ℝ≥0, LipschitzWith K f := Iff.rfl

/-- Any `LipschitzWith K f` map satisfies `Metric.IsLipschitzMap f`. -/
theorem _root_.LipschitzWith.isLipschitzMap {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) :
    IsLipschitzMap f :=
  ⟨K, hf⟩

/-- Real-constant characterization of `Metric.IsLipschitzMap`. -/
theorem isLipschitzMap_iff_exists_real {f : X → Y} :
    IsLipschitzMap f ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : X, dist (f x) (f y) ≤ C * dist x y := by
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨K, K.2, fun x y ↦ hK.dist_le_mul x y⟩, fun ⟨C, hC, hf⟩ ↦ ?_⟩
  exact ⟨⟨C, hC⟩, LipschitzWith.of_dist_le_mul fun x y ↦ hf x y⟩

/-- The identity map on a pseudometric space is Lipschitz. -/
@[simp] theorem IsLipschitzMap.id : IsLipschitzMap (id : X → X) :=
  ⟨1, LipschitzWith.id⟩

/-- Every constant map between pseudometric spaces is Lipschitz. -/
@[simp] theorem IsLipschitzMap.const (y : Y) : IsLipschitzMap (fun _ : X ↦ y) :=
  ⟨0, LipschitzWith.const y⟩

/-- Composition of globally Lipschitz maps is globally Lipschitz. -/
theorem IsLipschitzMap.comp {g : Y → Z} {f : X → Y}
    (hg : IsLipschitzMap g) (hf : IsLipschitzMap f) : IsLipschitzMap (g ∘ f) := by
  rcases hg with ⟨Kg, hKg⟩
  rcases hf with ⟨Kf, hKf⟩
  exact ⟨Kg * Kf, hKg.comp hKf⟩

/-- Cartesian product `Prod.map f g` of globally Lipschitz maps is globally Lipschitz. -/
theorem IsLipschitzMap.prodMap {f : W → X} {g : Y → Z}
    (hf : IsLipschitzMap f) (hg : IsLipschitzMap g) : IsLipschitzMap (Prod.map f g) := by
  rcases hf with ⟨Kf, hKf⟩
  rcases hg with ⟨Kg, hKg⟩
  refine isLipschitzMap_iff_exists_real.mpr ⟨max (Kf : ℝ) Kg, by positivity, fun p q ↦ ?_⟩
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · calc dist (f p.1) (f q.1)
        ≤ (Kf : ℝ) * dist p.1 q.1 := hKf.dist_le_mul p.1 q.1
      _ ≤ max (Kf : ℝ) Kg * dist p q :=
          mul_le_mul (le_max_left _ _) (le_max_left _ _) dist_nonneg (by positivity)
  · calc dist (g p.2) (g q.2)
        ≤ (Kg : ℝ) * dist p.2 q.2 := hKg.dist_le_mul p.2 q.2
      _ ≤ max (Kf : ℝ) Kg * dist p q :=
          mul_le_mul (le_max_right _ _) (le_max_right _ _) dist_nonneg (by positivity)

/-- Every globally Lipschitz map is uniformly continuous. -/
theorem IsLipschitzMap.uniformContinuous {f : X → Y} (hf : IsLipschitzMap f) :
    UniformContinuous f :=
  let ⟨_, hK⟩ := hf; hK.uniformContinuous

/-- Every globally Lipschitz map is continuous. -/
theorem IsLipschitzMap.continuous {f : X → Y} (hf : IsLipschitzMap f) : Continuous f :=
  hf.uniformContinuous.continuous

/-- Every globally Lipschitz map is bornologous with respect to the metric coarse structures. -/
theorem IsLipschitzMap.isBornologous {f : X → Y} (hf : IsLipschitzMap f) :
    @CoarseSpace.IsBornologous X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f := by
  rcases hf with ⟨K, hK⟩
  refine isBornologous_ofPseudoMetricSpace_iff.mpr fun R hR ↦ ⟨(K : ℝ) * R, by positivity, ?_⟩
  intro x x' hxx'
  exact (hK.dist_le_mul x x').trans (mul_le_mul_of_nonneg_left hxx' K.2)

end LipschitzMaps

/-! ### 2. Metrically uniformly proper maps -/

section UniformlyProper

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A map `f : X → Y` between pseudometric spaces is **uniformly (metrically) proper** if there
exists a continuous, monotone, nonnegative control function `α : ℝ → ℝ` such that for every
bounded subset `A ⊆ Y`, the preimage `f ⁻¹' A` is bounded and satisfies
`Metric.diam (f ⁻¹' A) ≤ α (Metric.diam A)`. Requiring `Bornology.IsBounded (f ⁻¹' A)` guards
against the totalization `Metric.diam S = 0` on unbounded sets. -/
def IsUniformlyProper (f : X → Y) : Prop :=
  ∃ α : ℝ → ℝ, Continuous α ∧ Monotone α ∧ (∀ r, 0 ≤ α r) ∧
    ∀ ⦃A : Set Y⦄, Bornology.IsBounded A →
      Bornology.IsBounded (f ⁻¹' A) ∧ Metric.diam (f ⁻¹' A) ≤ α (Metric.diam A)

theorem isUniformlyProper_def (f : X → Y) :
    IsUniformlyProper f ↔
      ∃ α : ℝ → ℝ, Continuous α ∧ Monotone α ∧ (∀ r, 0 ≤ α r) ∧
        ∀ ⦃A : Set Y⦄, Bornology.IsBounded A →
          Bornology.IsBounded (f ⁻¹' A) ∧ Metric.diam (f ⁻¹' A) ≤ α (Metric.diam A) := Iff.rfl

/-- Preimages of metric-bounded sets under a uniformly proper map are metric-bounded. -/
theorem IsUniformlyProper.isBounded_preimage {f : X → Y} (hf : IsUniformlyProper f)
    {A : Set Y} (hA : Bornology.IsBounded A) : Bornology.IsBounded (f ⁻¹' A) :=
  let ⟨_, _, _, _, h⟩ := hf; (h hA).1

/-- Every uniformly proper map is coarsely proper with respect to the metric coarse structures. -/
theorem IsUniformlyProper.isCoarselyProper {f : X → Y} (hf : IsUniformlyProper f) :
    @CoarseSpace.IsCoarselyProper X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f :=
  isCoarselyProper_ofPseudoMetricSpace_iff.mpr fun _ hA ↦ hf.isBounded_preimage hA

/-- Every uniformly proper Lipschitz map is a coarse map for `CoarseSpace.ofPseudoMetricSpace`. -/
theorem IsLipschitzMap.isCoarseMap_of_isUniformlyProper {f : X → Y}
    (hL : IsLipschitzMap f) (hP : IsUniformlyProper f) :
    @CoarseSpace.IsCoarseMap X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f :=
  ⟨hL.isBornologous, hP.isCoarselyProper⟩

/-- Pairwise-distance criterion for `Metric.IsUniformlyProper` via an affine control `a * r + b`. -/
theorem isUniformlyProper_of_dist_le_mul_add {f : X → Y} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x₁ x₂ : X, dist x₁ x₂ ≤ a * dist (f x₁) (f x₂) + b) :
    IsUniformlyProper f := by
  refine ⟨fun r ↦ a * max r 0 + b, by fun_prop, ?_, fun r ↦ by positivity, fun A hA ↦ ?_⟩
  · intro r₁ r₂ hr
    exact add_le_add_left (mul_le_mul_of_nonneg_left (max_le_max_right 0 hr) ha) b
  · have hbdd : Bornology.IsBounded (f ⁻¹' A) := by
      rw [Metric.isBounded_iff]
      refine ⟨a * Metric.diam A + b, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
      calc dist x₁ x₂
          ≤ a * dist (f x₁) (f x₂) + b := h x₁ x₂
        _ ≤ a * Metric.diam A + b :=
            add_le_add_left (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hA hx₁ hx₂) ha) b
    refine ⟨hbdd, Metric.diam_le_of_forall_dist_le (by positivity) fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    calc dist x₁ x₂
        ≤ a * dist (f x₁) (f x₂) + b := h x₁ x₂
      _ ≤ a * Metric.diam A + b :=
          add_le_add_left (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hA hx₁ hx₂) ha) b
      _ ≤ a * max (Metric.diam A) 0 + b :=
          add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) b

/-- The identity map on any pseudometric space is uniformly proper. -/
@[simp] theorem IsUniformlyProper.id : IsUniformlyProper (id : X → X) :=
  isUniformlyProper_of_dist_le_mul_add zero_le_one le_rfl fun x₁ x₂ ↦ by simp

/-- Every isometry between pseudometric spaces is uniformly proper. -/
theorem IsUniformlyProper.of_isometry {f : X → Y} (hf : Isometry f) : IsUniformlyProper f :=
  isUniformlyProper_of_dist_le_mul_add zero_le_one le_rfl fun x₁ x₂ ↦ by simp [hf.dist_eq]

/-- Composition of uniformly proper maps is uniformly proper. -/
theorem IsUniformlyProper.comp {g : Y → Z} {f : X → Y}
    (hg : IsUniformlyProper g) (hf : IsUniformlyProper f) : IsUniformlyProper (g ∘ f) := by
  rcases hg with ⟨β, hβc, hβm, hβ0, hβ⟩
  rcases hf with ⟨α, hαc, hαm, hα0, hα⟩
  refine ⟨α ∘ β, hαc.comp hβc, hαm.comp hβm, fun r ↦ hα0 (β r), fun A hA ↦ ?_⟩
  have hgA := hβ hA
  have hfA := hα hgA.1
  exact ⟨hfA.1, hfA.2.trans (hαm hgA.2)⟩

end UniformlyProper

/-! ### 3. Equivariant Lipschitz homotopies and homotopy equivalences -/

section EquivariantLipschitzHomotopy

variable (Γ : Type*) {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [PseudoMetricSpace Z] [SMul Γ X] [SMul Γ Y] [SMul Γ Z]

/-- `H : X × I → Y` is a **Γ-equivariant Lipschitz homotopy** from `f₀` to `f₁` if `f₀`, `f₁`, and
`H` are globally Lipschitz, `f₀` and `f₁` are `Γ`-equivariant, `H` satisfies
`H (γ • x, t) = γ • H (x, t)` for all `γ, x, t`, and `H (·, 0) = f₀`, `H (·, 1) = f₁`. -/
structure IsEquivLipschitzHomotopy (H : X × I → Y) (f₀ f₁ : X → Y) : Prop where
  /-- Global Lipschitz property of the homotopy `H`. -/
  lipschitz_homotopy : IsLipschitzMap H
  /-- `Γ`-equivariance of `f₀`. -/
  equivariant_left : ∀ (γ : Γ) (x : X), f₀ (γ • x) = γ • f₀ x
  /-- `Γ`-equivariance of `f₁`. -/
  equivariant_right : ∀ (γ : Γ) (x : X), f₁ (γ • x) = γ • f₁ x
  /-- `Γ`-equivariance of `H` along the space factor. -/
  equivariant_homotopy : ∀ (γ : Γ) (x : X) (t : I), H (γ • x, t) = γ • H (x, t)
  /-- Initial slice `H (x, 0) = f₀ x`. -/
  apply_zero : ∀ x : X, H (x, 0) = f₀ x
  /-- Terminal slice `H (x, 1) = f₁ x`. -/
  apply_one : ∀ x : X, H (x, 1) = f₁ x

/-- Two maps `f₀, f₁ : X → Y` are **Γ-equivariantly Lipschitz-homotopic** (`f₀ ∼_Γ f₁`) if there
exists a `Γ`-equivariant Lipschitz homotopy `H : X × I → Y` from `f₀` to `f₁`. -/
def IsEquivLipschitzHomotopic (f₀ f₁ : X → Y) : Prop :=
  ∃ H : X × I → Y, IsEquivLipschitzHomotopy Γ H f₀ f₁

theorem isEquivLipschitzHomotopic_def (f₀ f₁ : X → Y) :
    IsEquivLipschitzHomotopic Γ f₀ f₁ ↔ ∃ H : X × I → Y, IsEquivLipschitzHomotopy Γ H f₀ f₁ :=
  Iff.rfl

variable {Γ}

/-- Left endpoint of a `Γ`-equivariant Lipschitz homotopy is globally Lipschitz. -/
theorem IsEquivLipschitzHomotopy.lipschitz_left {H : X × I → Y} {f₀ f₁ : X → Y}
    (hH : IsEquivLipschitzHomotopy Γ H f₀ f₁) : IsLipschitzMap f₀ := by
  have hincl : IsLipschitzMap (fun x : X ↦ (x, (0 : I))) :=
    isLipschitzMap_iff_exists_real.mpr ⟨1, zero_le_one, fun x y ↦ by simp [Prod.dist_eq]⟩
  have hcomp := hH.lipschitz_homotopy.comp hincl
  convert hcomp using 1
  ext x; exact (hH.apply_zero x).symm

/-- Right endpoint of a `Γ`-equivariant Lipschitz homotopy is globally Lipschitz. -/
theorem IsEquivLipschitzHomotopy.lipschitz_right {H : X × I → Y} {f₀ f₁ : X → Y}
    (hH : IsEquivLipschitzHomotopy Γ H f₀ f₁) : IsLipschitzMap f₁ := by
  have hincl : IsLipschitzMap (fun x : X ↦ (x, (1 : I))) :=
    isLipschitzMap_iff_exists_real.mpr ⟨1, zero_le_one, fun x y ↦ by simp [Prod.dist_eq]⟩
  have hcomp := hH.lipschitz_homotopy.comp hincl
  convert hcomp using 1
  ext x; exact (hH.apply_one x).symm

/-- Reflexivity of `IsEquivLipschitzHomotopic` on `Γ`-equivariant Lipschitz maps. -/
theorem IsEquivLipschitzHomotopic.refl {f : X → Y} (hf : IsLipschitzMap f)
    (heq : ∀ (γ : Γ) (x : X), f (γ • x) = γ • f x) :
    IsEquivLipschitzHomotopic Γ f f := by
  have hfst : IsLipschitzMap (Prod.fst : X × I → X) :=
    isLipschitzMap_iff_exists_real.mpr ⟨1, zero_le_one, fun p q ↦ by simp [Prod.dist_eq]⟩
  exact ⟨fun p ↦ f p.1, hf.comp hfst, heq, heq, fun γ x _ ↦ heq γ x, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Symmetry of `IsEquivLipschitzHomotopic` via time-reversal `unitInterval.symm`. -/
theorem IsEquivLipschitzHomotopic.symm {f₀ f₁ : X → Y}
    (h : IsEquivLipschitzHomotopic Γ f₀ f₁) : IsEquivLipschitzHomotopic Γ f₁ f₀ := by
  rcases h with ⟨H, hH⟩
  have hrev : IsLipschitzMap (fun p : X × I ↦ (p.1, unitInterval.symm p.2)) := by
    refine isLipschitzMap_iff_exists_real.mpr ⟨1, zero_le_one, fun p q ↦ ?_⟩
    simp only [one_mul, Prod.dist_eq, Subtype.dist_eq, unitInterval.coe_symm_eq, Real.dist_eq]
    exact max_le (le_max_left _ _) (by
      have : |(1 - (p.2 : ℝ)) - (1 - (q.2 : ℝ))| = |(p.2 : ℝ) - (q.2 : ℝ)| := by
        rw [← abs_neg]; ring_nf
      rw [this]; exact le_max_right _ _)
  refine ⟨fun p ↦ H (p.1, unitInterval.symm p.2), hH.lipschitz_homotopy.comp hrev,
    hH.equivariant_right, hH.equivariant_left, fun γ x t ↦ hH.equivariant_homotopy γ x _,
    fun x ↦ by simpa using hH.apply_one x, fun x ↦ by simpa using hH.apply_zero x⟩

private def firstHalfTime (t : I) : I :=
  ⟨min (2 * (t : ℝ)) 1, le_min (mul_nonneg zero_le_two t.2.1) zero_le_one, min_le_right _ _⟩

private def secondHalfTime (t : I) : I :=
  ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _,
    max_le (by linarith [t.2.2]) zero_le_one⟩

private lemma dist_firstHalfTime_le (s t : I) :
    dist (firstHalfTime s) (firstHalfTime t) ≤ 2 * dist s t := by
  simp only [firstHalfTime, Subtype.dist_eq, Real.dist_eq]
  rw [abs_le]
  have hst : |(s : ℝ) - (t : ℝ)| = dist s t := rfl
  have hle : -dist s t ≤ (s : ℝ) - (t : ℝ) ∧ (s : ℝ) - (t : ℝ) ≤ dist s t := abs_le.mp hst.le
  constructor <;> cases le_total (2 * (s : ℝ)) 1 <;> cases le_total (2 * (t : ℝ)) 1 <;>
    simp_all only [min_eq_left, min_eq_right] <;> linarith

private lemma dist_secondHalfTime_le (s t : I) :
    dist (secondHalfTime s) (secondHalfTime t) ≤ 2 * dist s t := by
  simp only [secondHalfTime, Subtype.dist_eq, Real.dist_eq]
  rw [abs_le]
  have hst : |(s : ℝ) - (t : ℝ)| = dist s t := rfl
  have hle : -dist s t ≤ (s : ℝ) - (t : ℝ) ∧ (s : ℝ) - (t : ℝ) ≤ dist s t := abs_le.mp hst.le
  constructor <;> cases le_total (2 * (s : ℝ) - 1) 0 <;> cases le_total (2 * (t : ℝ) - 1) 0 <;>
    simp_all only [max_eq_left, max_eq_right] <;> linarith

/-- Transitivity of `IsEquivLipschitzHomotopic` via midpoint concatenation on `X × I`. -/
theorem IsEquivLipschitzHomotopic.trans {f₀ f₁ f₂ : X → Y}
    (h₀₁ : IsEquivLipschitzHomotopic Γ f₀ f₁) (h₁₂ : IsEquivLipschitzHomotopic Γ f₁ f₂) :
    IsEquivLipschitzHomotopic Γ f₀ f₂ := by
  rcases h₀₁ with ⟨H₁, hH₁⟩
  rcases h₁₂ with ⟨H₂, hH₂⟩
  rcases hH₁.lipschitz_homotopy with ⟨K₁, hK₁⟩
  rcases hH₂.lipschitz_homotopy with ⟨K₂, hK₂⟩
  let H : X × I → Y := fun p ↦
    if (p.2 : ℝ) ≤ (1 / 2 : ℝ) then H₁ (p.1, firstHalfTime p.2)
    else H₂ (p.1, secondHalfTime p.2)
  have hmid₁ : ∀ (x : X) (t : I), (t : ℝ) = 1 / 2 → H₁ (x, firstHalfTime t) = f₁ x := by
    intro x t ht
    have h1 : firstHalfTime t = 1 := by ext; simp [firstHalfTime, ht]
    rw [h1, hH₁.apply_one]
  have hmid₂ : ∀ (x : X) (t : I), (t : ℝ) = 1 / 2 → H₂ (x, secondHalfTime t) = f₁ x := by
    intro x t ht
    have h0 : secondHalfTime t = 0 := by ext; simp [secondHalfTime, ht]
    rw [h0, hH₂.apply_zero]
  have hLip : IsLipschitzMap H := by
    refine isLipschitzMap_iff_exists_real.mpr ⟨4 * max (K₁ : ℝ) K₂, by positivity, fun p q ↦ ?_⟩
    set K : ℝ := max (K₁ : ℝ) K₂
    have hK₀ : 0 ≤ K := by positivity
    have h1b : ∀ a b : X × I,
        dist (H₁ (a.1, firstHalfTime a.2)) (H₁ (b.1, firstHalfTime b.2)) ≤ 2 * K * dist a b := by
      intro a b
      have hstep : K * (2 * max (dist a.1 b.1) (dist a.2 b.2)) = 2 * K * dist a b := by
        rw [Prod.dist_eq]; ring
      rw [← hstep]
      refine (hK₁.dist_le_mul _ _).trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) hK₀)
      have hda : 0 ≤ dist a.1 b.1 := dist_nonneg
      exact max_le (by linarith [le_max_left (dist a.1 b.1) (dist a.2 b.2)])
        ((dist_firstHalfTime_le a.2 b.2).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two))
    have h2b : ∀ a b : X × I,
        dist (H₂ (a.1, secondHalfTime a.2)) (H₂ (b.1, secondHalfTime b.2)) ≤ 2 * K * dist a b := by
      intro a b
      have hstep : K * (2 * max (dist a.1 b.1) (dist a.2 b.2)) = 2 * K * dist a b := by
        rw [Prod.dist_eq]; ring
      rw [← hstep]
      refine (hK₂.dist_le_mul _ _).trans (mul_le_mul (le_max_right _ _) ?_ (by positivity) hK₀)
      have hda : 0 ≤ dist a.1 b.1 := dist_nonneg
      exact max_le (by linarith [le_max_left (dist a.1 b.1) (dist a.2 b.2)])
        ((dist_secondHalfTime_le a.2 b.2).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two))
    let mHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩
    by_cases hp : (p.2 : ℝ) ≤ 1 / 2 <;> by_cases hq : (q.2 : ℝ) ≤ 1 / 2
    · simp only [H, hp, hq, ↓reduceIte]
      exact (h1b p q).trans (by
        have : 0 ≤ dist p q := dist_nonneg
        nlinarith)
    · simp only [H, hp, hq, ↓reduceIte]
      have hmid_eq : H₁ (p.1, firstHalfTime mHalf) = H₂ (p.1, secondHalfTime mHalf) :=
        (hmid₁ p.1 mHalf rfl).trans (hmid₂ p.1 mHalf rfl).symm
      have hd₁ : dist p (p.1, mHalf) ≤ dist p q := by
        simp only [Prod.dist_eq, dist_self, Subtype.dist_eq, Real.dist_eq, mHalf]
        refine max_le (le_max_of_le_left dist_nonneg) ?_
        rw [abs_of_nonpos (by linarith), le_max_iff]
        right
        rw [abs_of_nonpos (by linarith)]
        linarith
      have hd₂ : dist (p.1, mHalf) q ≤ dist p q := by
        simp only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, mHalf]
        refine max_le (le_max_left _ _) ?_
        rw [abs_of_nonpos (by linarith), le_max_iff]
        right
        rw [abs_of_nonpos (by linarith)]
        linarith
      calc dist (H₁ (p.1, firstHalfTime p.2)) (H₂ (q.1, secondHalfTime q.2))
          ≤ dist (H₁ (p.1, firstHalfTime p.2)) (H₁ (p.1, firstHalfTime mHalf)) +
            dist (H₂ (p.1, secondHalfTime mHalf)) (H₂ (q.1, secondHalfTime q.2)) := by
              rw [hmid_eq]; exact dist_triangle _ _ _
        _ ≤ 2 * K * dist p (p.1, mHalf) + 2 * K * dist (p.1, mHalf) q :=
            add_le_add (h1b p (p.1, mHalf)) (h2b (p.1, mHalf) q)
        _ ≤ 4 * K * dist p q := by nlinarith
    · simp only [H, hp, hq, ↓reduceIte]
      have hmid_eq : H₂ (p.1, secondHalfTime mHalf) = H₁ (p.1, firstHalfTime mHalf) :=
        (hmid₂ p.1 mHalf rfl).trans (hmid₁ p.1 mHalf rfl).symm
      have hd₁ : dist p (p.1, mHalf) ≤ dist p q := by
        simp only [Prod.dist_eq, dist_self, Subtype.dist_eq, Real.dist_eq, mHalf]
        refine max_le (le_max_of_le_left dist_nonneg) ?_
        rw [abs_of_nonneg (by linarith), le_max_iff]
        right
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hd₂ : dist (p.1, mHalf) q ≤ dist p q := by
        simp only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, mHalf]
        refine max_le (le_max_left _ _) ?_
        rw [abs_of_nonneg (by linarith), le_max_iff]
        right
        rw [abs_of_nonneg (by linarith)]
        linarith
      calc dist (H₂ (p.1, secondHalfTime p.2)) (H₁ (q.1, firstHalfTime q.2))
          ≤ dist (H₂ (p.1, secondHalfTime p.2)) (H₂ (p.1, secondHalfTime mHalf)) +
            dist (H₁ (p.1, firstHalfTime mHalf)) (H₁ (q.1, firstHalfTime q.2)) := by
              rw [hmid_eq]; exact dist_triangle _ _ _
        _ ≤ 2 * K * dist p (p.1, mHalf) + 2 * K * dist (p.1, mHalf) q :=
            add_le_add (h2b p (p.1, mHalf)) (h1b (p.1, mHalf) q)
        _ ≤ 4 * K * dist p q := by nlinarith
    · simp only [H, hp, hq, ↓reduceIte]
      exact (h2b p q).trans (by
        have : 0 ≤ dist p q := dist_nonneg
        nlinarith)
  refine ⟨H, hLip, hH₁.equivariant_left, hH₂.equivariant_right, fun γ x t ↦ ?_, fun x ↦ ?_,
    fun x ↦ ?_⟩
  · simp only [H]
    split_ifs
    · exact hH₁.equivariant_homotopy γ x _
    · exact hH₂.equivariant_homotopy γ x _
  · have hf0 : firstHalfTime 0 = 0 := by ext; simp [firstHalfTime]
    simp [H, hf0, hH₁.apply_zero]
  · have h1 : ¬ (((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
    have hs1 : secondHalfTime 1 = 1 := by ext; simp [secondHalfTime]; norm_num
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then H₁ (x, firstHalfTime 1) else H₂ (x, secondHalfTime 1)) =
      f₂ x
    rw [ite_eq_right h1, hs1, hH₂.apply_one]

/-- Post-composition of `IsEquivLipschitzHomotopic` with a `Γ`-equivariant Lipschitz map. -/
theorem IsEquivLipschitzHomotopic.comp_left {f₀ f₁ : X → Y} {g : Y → Z}
    (hf : IsEquivLipschitzHomotopic Γ f₀ f₁) (hg : IsLipschitzMap g)
    (hgeq : ∀ (γ : Γ) (y : Y), g (γ • y) = γ • g y) :
    IsEquivLipschitzHomotopic Γ (g ∘ f₀) (g ∘ f₁) := by
  rcases hf with ⟨H, hH⟩
  refine ⟨g ∘ H, hg.comp hH.lipschitz_homotopy,
    fun γ x ↦ by simp [hH.equivariant_left, hgeq],
    fun γ x ↦ by simp [hH.equivariant_right, hgeq],
    fun γ x t ↦ by simp [hH.equivariant_homotopy, hgeq],
    fun x ↦ by simp [hH.apply_zero], fun x ↦ by simp [hH.apply_one]⟩

/-- Pre-composition of `IsEquivLipschitzHomotopic` with a `Γ`-equivariant Lipschitz map. -/
theorem IsEquivLipschitzHomotopic.comp_right {g₀ g₁ : Y → Z} {f : X → Y}
    (hg : IsEquivLipschitzHomotopic Γ g₀ g₁) (hf : IsLipschitzMap f)
    (hfeq : ∀ (γ : Γ) (x : X), f (γ • x) = γ • f x) :
    IsEquivLipschitzHomotopic Γ (g₀ ∘ f) (g₁ ∘ f) := by
  rcases hg with ⟨H, hH⟩
  refine ⟨fun p ↦ H (f p.1, p.2), hH.lipschitz_homotopy.comp (hf.prodMap .id),
    fun γ x ↦ by simp [hfeq, hH.equivariant_left],
    fun γ x ↦ by simp [hfeq, hH.equivariant_right],
    fun γ x t ↦ by simp [hfeq, hH.equivariant_homotopy],
    fun x ↦ by simp [hH.apply_zero], fun x ↦ by simp [hH.apply_one]⟩

/-- Any two `Γ`-Lipschitz-homotopic maps are at uniformly bounded distance `≤ C`. -/
theorem IsEquivLipschitzHomotopic.exists_dist_le {f₀ f₁ : X → Y}
    (h : IsEquivLipschitzHomotopic Γ f₀ f₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, dist (f₀ x) (f₁ x) ≤ C := by
  rcases h with ⟨H, hH⟩
  rcases hH.lipschitz_homotopy with ⟨K, hK⟩
  refine ⟨K, K.2, fun x ↦ ?_⟩
  calc dist (f₀ x) (f₁ x)
      = dist (H (x, 0)) (H (x, 1)) := by rw [hH.apply_zero, hH.apply_one]
    _ ≤ (K : ℝ) * dist ((x, (0 : I)) : X × I) (x, 1) := hK.dist_le_mul _ _
    _ = K := by simp [Prod.dist_eq, Subtype.dist_eq]

/-- `Γ`-Lipschitz-homotopic maps are coarsely close in `CoarseSpace.ofPseudoMetricSpace Y`. -/
theorem IsEquivLipschitzHomotopic.isCoarselyClose {f₀ f₁ : X → Y}
    (h : IsEquivLipschitzHomotopic Γ f₀ f₁) :
    @CoarseSpace.IsCoarselyClose X Y (ofPseudoMetricSpace Y) f₀ f₁ :=
  isCoarselyClose_ofPseudoMetricSpace_iff.mpr h.exists_dist_le

/-- If `f₀` is uniformly proper and `H` is a `Γ`-equivariant Lipschitz homotopy from `f₀` to `f₁`,
then both the homotopy `H` and the endpoint `f₁` are uniformly proper. -/
theorem IsUniformlyProper.of_isEquivLipschitzHomotopy {H : X × I → Y} {f₀ f₁ : X → Y}
    (hf₀ : IsUniformlyProper f₀) (hH : IsEquivLipschitzHomotopy Γ H f₀ f₁) :
    IsUniformlyProper H ∧ IsUniformlyProper f₁ := by
  rcases hf₀ with ⟨α, hαc, hαm, hα0, hα⟩
  rcases hH.lipschitz_homotopy with ⟨K, hK⟩
  have hdist_H : ∀ (x : X) (t : I), dist (f₀ x) (H (x, t)) ≤ K := fun x t ↦ by
    calc dist (f₀ x) (H (x, t))
        = dist (H (x, 0)) (H (x, t)) := by rw [hH.apply_zero]
      _ ≤ (K : ℝ) * dist ((x, (0 : I)) : X × I) (x, t) := hK.dist_le_mul _ _
      _ ≤ (K : ℝ) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ K.2
          rw [Prod.dist_eq, dist_self]
          refine max_le zero_le_one ?_
          rw [Subtype.dist_eq, Real.dist_eq]
          change |(0 : ℝ) - (t : ℝ)| ≤ 1
          rw [zero_sub, abs_neg, abs_of_nonneg t.2.1]
          exact t.2.2
      _ = K := mul_one _
  have hH_prop : IsUniformlyProper H := by
    refine ⟨fun r ↦ max (α (max r 0 + 2 * K)) 1, by fun_prop, ?_, fun _ ↦ by positivity,
      fun A hA ↦ ?_⟩
    · intro r₁ r₂ hr
      exact max_le_max_right 1 (hαm (add_le_add_left (max_le_max_right 0 hr) _))
    · let B : Set Y := {y : Y | ∃ a ∈ A, dist y a ≤ K}
      have hBbdd : Bornology.IsBounded B := by
        rw [Metric.isBounded_iff]
        refine ⟨Metric.diam A + 2 * K, fun y₁ ⟨a₁, ha₁, hy₁⟩ y₂ ⟨a₂, ha₂, hy₂⟩ ↦ ?_⟩
        calc dist y₁ y₂
            ≤ dist y₁ a₁ + dist a₁ a₂ + dist a₂ y₂ := dist_triangle4 _ _ _ _
          _ ≤ (K : ℝ) + Metric.diam A + K :=
              add_le_add (add_le_add hy₁ (Metric.dist_le_diam_of_mem hA ha₁ ha₂))
                (dist_comm y₂ a₂ ▸ hy₂)
          _ = Metric.diam A + 2 * K := by ring
      have hBdiam : Metric.diam B ≤ max (Metric.diam A) 0 + 2 * K := by
        refine Metric.diam_le_of_forall_dist_le (by positivity)
          fun y₁ ⟨a₁, ha₁, hy₁⟩ y₂ ⟨a₂, ha₂, hy₂⟩ ↦ ?_
        calc dist y₁ y₂
            ≤ dist y₁ a₁ + dist a₁ a₂ + dist a₂ y₂ := dist_triangle4 _ _ _ _
          _ ≤ (K : ℝ) + Metric.diam A + K :=
              add_le_add (add_le_add hy₁ (Metric.dist_le_diam_of_mem hA ha₁ ha₂))
                (dist_comm y₂ a₂ ▸ hy₂)
          _ ≤ max (Metric.diam A) 0 + 2 * K := by linarith [le_max_left (Metric.diam A) 0]
      have hsub : H ⁻¹' A ⊆ (f₀ ⁻¹' B) ×ˢ (Set.univ : Set I) := by
        rintro ⟨x, t⟩ hxt
        exact ⟨⟨H (x, t), hxt, hdist_H x t⟩, mem_univ t⟩
      have hf₀B := hα hBbdd
      have hprod_bdd : Bornology.IsBounded ((f₀ ⁻¹' B) ×ˢ (Set.univ : Set I)) :=
        hf₀B.1.prod isCompact_univ.isBounded
      refine ⟨hprod_bdd.subset hsub,
        Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq ↦ ?_⟩
      rcases hsub hp with ⟨hp₁, _⟩
      rcases hsub hq with ⟨hq₁, _⟩
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · exact ((Metric.dist_le_diam_of_mem hf₀B.1 hp₁ hq₁).trans hf₀B.2).trans
          ((hαm hBdiam).trans (le_max_left _ _))
      · have hdI : dist p.2 q.2 ≤ 1 := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_le]
          constructor <;> linarith [p.2.2.1, p.2.2.2, q.2.2.1, q.2.2.2]
        exact hdI.trans (le_max_right _ _)
  have hf₁_prop : IsUniformlyProper f₁ := by
    have hincl : IsUniformlyProper (fun x : X ↦ (x, (1 : I))) :=
      IsUniformlyProper.of_isometry fun x y ↦ by simp [Prod.edist_eq]
    have hcomp := hH_prop.comp hincl
    convert hcomp using 1
    ext x; exact (hH.apply_one x).symm
  exact ⟨hH_prop, hf₁_prop⟩

/-- Uniform properness is invariant under `IsEquivLipschitzHomotopic`. -/
theorem IsEquivLipschitzHomotopic.isUniformlyProper_iff {f₀ f₁ : X → Y}
    (h : IsEquivLipschitzHomotopic Γ f₀ f₁) :
    IsUniformlyProper f₀ ↔ IsUniformlyProper f₁ := by
  refine ⟨fun hf₀ ↦ ?_, fun hf₁ ↦ ?_⟩
  · rcases h with ⟨H, hH⟩; exact (hf₀.of_isEquivLipschitzHomotopy hH).2
  · rcases h.symm with ⟨H, hH⟩; exact (hf₁.of_isEquivLipschitzHomotopy hH).2

variable (Γ) in
/-- A map `f : X → Y` is a **Γ-Lipschitz-homotopy equivalence** if `f` is `Γ`-equivariant and
globally Lipschitz, and admits a `Γ`-equivariant globally Lipschitz homotopy inverse `g : Y → X`
with `g ∘ f ∼_Γ id_X` and `f ∘ g ∼_Γ id_Y`. -/
def IsEquivLipschitzHomotopyEquiv (f : X → Y) : Prop :=
  IsLipschitzMap f ∧ (∀ (γ : Γ) (x : X), f (γ • x) = γ • f x) ∧
    ∃ g : Y → X, IsLipschitzMap g ∧ (∀ (γ : Γ) (y : Y), g (γ • y) = γ • g y) ∧
      IsEquivLipschitzHomotopic Γ (g ∘ f) _root_.id ∧
        IsEquivLipschitzHomotopic Γ (f ∘ g) _root_.id

theorem isEquivLipschitzHomotopyEquiv_def (f : X → Y) :
    IsEquivLipschitzHomotopyEquiv Γ f ↔
      IsLipschitzMap f ∧ (∀ (γ : Γ) (x : X), f (γ • x) = γ • f x) ∧
        ∃ g : Y → X, IsLipschitzMap g ∧ (∀ (γ : Γ) (y : Y), g (γ • y) = γ • g y) ∧
          IsEquivLipschitzHomotopic Γ (g ∘ f) _root_.id ∧
            IsEquivLipschitzHomotopic Γ (f ∘ g) _root_.id :=
  Iff.rfl

/-- The identity map is a `Γ`-Lipschitz-homotopy equivalence. -/
@[simp] theorem IsEquivLipschitzHomotopyEquiv.id :
    IsEquivLipschitzHomotopyEquiv Γ (_root_.id : X → X) :=
  ⟨.id, fun _ _ ↦ rfl, _root_.id, .id, fun _ _ ↦ rfl,
    .refl .id fun _ _ ↦ rfl, .refl .id fun _ _ ↦ rfl⟩

/-- Every `Γ`-Lipschitz-homotopy equivalence admits a `Γ`-Lipschitz-homotopy equivalence inverse. -/
theorem IsEquivLipschitzHomotopyEquiv.symm {f : X → Y}
    (hf : IsEquivLipschitzHomotopyEquiv Γ f) :
    ∃ g : Y → X, IsEquivLipschitzHomotopyEquiv Γ g ∧
      IsEquivLipschitzHomotopic Γ (g ∘ f) _root_.id ∧
        IsEquivLipschitzHomotopic Γ (f ∘ g) _root_.id := by
  rcases hf with ⟨hfL, hfeq, g, hgL, hgeq, hgf, hfg⟩
  exact ⟨g, ⟨hgL, hgeq, f, hfL, hfeq, hfg, hgf⟩, hgf, hfg⟩

/-- Composition of `Γ`-Lipschitz-homotopy equivalences is a `Γ`-Lipschitz-homotopy equivalence. -/
theorem IsEquivLipschitzHomotopyEquiv.comp {g : Y → Z} {f : X → Y}
    (hg : IsEquivLipschitzHomotopyEquiv Γ g) (hf : IsEquivLipschitzHomotopyEquiv Γ f) :
    IsEquivLipschitzHomotopyEquiv Γ (g ∘ f) := by
  rcases hg with ⟨hgL, hgeq, g', hg'L, hg'eq, hg'g, hgg'⟩
  rcases hf with ⟨hfL, hfeq, f', hf'L, hf'eq, hf'f, hff'⟩
  refine ⟨hgL.comp hfL, fun γ x ↦ by simp [hfeq, hgeq], f' ∘ g', hf'L.comp hg'L,
    fun γ z ↦ by simp [hg'eq, hf'eq], ?_, ?_⟩
  · have h1 : IsEquivLipschitzHomotopic Γ ((f' ∘ g' ∘ g) ∘ f) ((f' ∘ _root_.id) ∘ f) :=
      ((hg'g.comp_left hf'L hf'eq).comp_right hfL hfeq)
    exact h1.trans hf'f
  · have h1 : IsEquivLipschitzHomotopic Γ ((g ∘ f ∘ f') ∘ g') ((g ∘ _root_.id) ∘ g') :=
      ((hff'.comp_left hgL hgeq).comp_right hg'L hg'eq)
    exact h1.trans hgg'

/-- **Automatic uniform properness**: every `Γ`-Lipschitz-homotopy equivalence is uniformly
proper. -/
theorem IsEquivLipschitzHomotopyEquiv.isUniformlyProper {f : X → Y}
    (hf : IsEquivLipschitzHomotopyEquiv Γ f) : IsUniformlyProper f := by
  rcases hf with ⟨_, _, g, ⟨Kg, hKg⟩, _, hgf, _⟩
  rcases hgf.exists_dist_le with ⟨C, hC0, hC⟩
  refine isUniformlyProper_of_dist_le_mul_add Kg.2 (by positivity : 0 ≤ 2 * C) fun x₁ x₂ ↦ ?_
  have hd₁ : dist x₁ (g (f x₁)) ≤ C := dist_comm (g (f x₁)) x₁ ▸ hC x₁
  have hd₂ : dist (g (f x₂)) x₂ ≤ C := hC x₂
  calc dist x₁ x₂
      ≤ dist x₁ (g (f x₁)) + dist (g (f x₁)) (g (f x₂)) + dist (g (f x₂)) x₂ :=
        dist_triangle4 _ _ _ _
    _ ≤ C + (Kg : ℝ) * dist (f x₁) (f x₂) + C :=
        add_le_add (add_le_add hd₁ (hKg.dist_le_mul _ _)) hd₂
    _ = (Kg : ℝ) * dist (f x₁) (f x₂) + 2 * C := by ring

/-- Every `Γ`-Lipschitz-homotopy equivalence is a coarse equivalence in
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem IsEquivLipschitzHomotopyEquiv.isCoarseEquiv {f : X → Y}
    (hf : IsEquivLipschitzHomotopyEquiv Γ f) :
    @CoarseSpace.IsCoarseEquiv X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f := by
  rcases hf with ⟨hfL, _, g, hgL, _, hgf, hfg⟩
  exact ⟨hfL.isBornologous, g, hgL.isBornologous, hgf.isCoarselyClose, hfg.isCoarselyClose⟩

/-- Every `Γ`-Lipschitz-homotopy equivalence is a coarse map in
`CoarseSpace.ofPseudoMetricSpace`. -/
theorem IsEquivLipschitzHomotopyEquiv.isCoarseMap {f : X → Y}
    (hf : IsEquivLipschitzHomotopyEquiv Γ f) :
    @CoarseSpace.IsCoarseMap X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f :=
  hf.1.isCoarseMap_of_isUniformlyProper hf.isUniformlyProper

end EquivariantLipschitzHomotopy

/-! ### 4. Free uniformly properly discontinuous isometric actions & concrete witnesses -/

section FUPDActions

/-- An isometric action of a group `Γ` on a pseudometric space `X` is **free and uniformly properly
discontinuous (FUPD)** if there exists a positive uniform translation gap `δ > 0` such that
`dist x (γ • x) ≤ δ` implies `γ = 1` for every `γ : Γ` and `x : X`. -/
def IsFreeUniformlyProperlyDiscontinuous (Γ X : Type*) [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] : Prop :=
  IsIsometricSMul Γ X ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ (γ : Γ) (x : X), dist x (γ • x) ≤ δ → γ = 1

theorem isFreeUniformlyProperlyDiscontinuous_def (Γ X : Type*) [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] :
    IsFreeUniformlyProperlyDiscontinuous Γ X ↔
      IsIsometricSMul Γ X ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ (γ : Γ) (x : X), dist x (γ • x) ≤ δ → γ = 1 :=
  Iff.rfl

/-- Every FUPD action on a nonempty space is free (`γ • x = x → γ = 1`). -/
theorem IsFreeUniformlyProperlyDiscontinuous.eq_one_of_smul_eq {Γ X : Type*} [Group Γ]
    [PseudoMetricSpace X] [MulAction Γ X] (h : IsFreeUniformlyProperlyDiscontinuous Γ X)
    {γ : Γ} {x : X} (hx : γ • x = x) : γ = 1 := by
  rcases h with ⟨_, δ, hδ, hgap⟩
  exact hgap γ x (by simp [hx, hδ.le])

/-- Under a FUPD action with gap `δ > 0`, open balls of radius `r ≤ δ / 2` are translated cleanly
off themselves by every non-identity group element `γ ≠ 1`. -/
theorem IsFreeUniformlyProperlyDiscontinuous.disjoint_ball_smul {Γ X : Type*} [Group Γ]
    [PseudoMetricSpace X] [MulAction Γ X] (h : IsFreeUniformlyProperlyDiscontinuous Γ X) :
    ∃ r : ℝ, 0 < r ∧ ∀ {γ : Γ} (x : X), γ ≠ 1 →
      Disjoint (Metric.ball x r) ((γ • ·) '' Metric.ball x r) := by
  rcases h with ⟨hiso, δ, hδ, hgap⟩
  refine ⟨δ / 2, half_pos hδ, fun {γ} x hγ ↦ Set.disjoint_left.mpr ?_⟩
  rintro z hz ⟨y, hy, rfl⟩
  apply hγ (hgap γ x ?_)
  have hd₁ : dist x y < δ / 2 := Metric.mem_ball'.mp hy
  have hd₂ : dist (γ • y) x < δ / 2 := Metric.mem_ball.mp hz
  have hd₃ : dist (γ • y) (γ • x) = dist y x := (hiso.1 γ).dist_eq y x
  calc dist x (γ • x)
      ≤ dist x (γ • y) + dist (γ • y) (γ • x) := dist_triangle _ _ _
    _ = dist (γ • y) x + dist x y := by rw [dist_comm x (γ • y), hd₃, dist_comm y x]
    _ ≤ δ := by linarith

/-- Concrete positive witness: `Multiplicative ℤ` acting on `ℝ` by unit translations is FUPD. -/
theorem exists_isFreeUniformlyProperlyDiscontinuous_real :
    ∃ (_ : MulAction (Multiplicative ℤ) ℝ),
      IsFreeUniformlyProperlyDiscontinuous (Multiplicative ℤ) ℝ := by
  let act : MulAction (Multiplicative ℤ) ℝ :=
    { smul := fun g x ↦ ((Multiplicative.toAdd g : ℤ) : ℝ) + x
      one_smul := fun x ↦ by
        change ((0 : ℤ) : ℝ) + x = x
        ring
      mul_smul := fun g₁ g₂ x ↦ by
        change (((Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ : ℤ) : ℝ) + x) =
          ((Multiplicative.toAdd g₁ : ℤ) : ℝ) + (((Multiplicative.toAdd g₂ : ℤ) : ℝ) + x)
        push_cast
        ring }
  refine ⟨act, ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ ?_⟩,
    1 / 2, by norm_num, fun g x hgx ↦ ?_⟩
  · change dist (((Multiplicative.toAdd g : ℤ) : ℝ) + x)
      (((Multiplicative.toAdd g : ℤ) : ℝ) + y) = dist x y
    simp [Real.dist_eq]
  · change dist x (((Multiplicative.toAdd g : ℤ) : ℝ) + x) ≤ 1 / 2 at hgx
    rw [Real.dist_eq, show x - (((Multiplicative.toAdd g : ℤ) : ℝ) + x) =
      -((Multiplicative.toAdd g : ℤ) : ℝ) by ring, abs_neg] at hgx
    have hz : Multiplicative.toAdd g = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |((Multiplicative.toAdd g : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      linarith
    exact Multiplicative.toAdd.injective hz

/-- Concrete negative witness: the constant map `0 : ℝ → ℝ` is Lipschitz yet not uniformly
proper. -/
theorem not_isUniformlyProper_const_real :
    ¬ IsUniformlyProper (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro h
  have hbdd : Bornology.IsBounded ((fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' {(0 : ℝ)}) :=
    h.isBounded_preimage Bornology.isBounded_singleton
  have huniv : ((fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' {(0 : ℝ)}) = Set.univ := by ext; simp
  rw [huniv, Metric.isBounded_iff] at hbdd
  rcases hbdd with ⟨C, hC⟩
  have hd := hC (mem_univ (0 : ℝ)) (mem_univ (max C 0 + 1))
  simp only [Real.dist_eq, zero_sub, abs_neg] at hd
  rw [abs_of_pos (by positivity)] at hd
  linarith [le_max_left C 0]

end FUPDActions

end Metric
