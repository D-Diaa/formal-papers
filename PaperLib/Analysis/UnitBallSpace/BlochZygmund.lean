module

public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicSpace
public import PaperLib.Analysis.UnitBallSpace.RadialDerivative

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville

/-!
# Bloch-Type and Zygmund-Type Banach Spaces on the Open Unit Ball

Develops radial weights, Bloch-type and Zygmund-type seminorms and function classes, and the
bundled Banach spaces $\mathcal{B}_\mu(\mathbb{B}_n)$ (`PaperLib.Complex.BlochTypeSpace`) and
$\mathcal{Z}_\mu(\mathbb{B}_n)$ (`PaperLib.Complex.ZygmundTypeSpace`) on the open Euclidean unit
ball `Complex.unitBall n`.

## Main declarations

* `PaperLib.Complex.IsRadialWeight`, `PaperLib.Complex.isRadialWeight_def`,
  `PaperLib.Complex.alphaBlochWeight`, `PaperLib.Complex.alphaBlochWeight_def`,
  `PaperLib.Complex.alphaBlochWeight_apply`, `PaperLib.Complex.isRadialWeight_alphaBlochWeight`:
  continuous strictly positive radial weights on $[0, 1)$ and the standard $\alpha$-Bloch weight
  $\mu_\alpha(r) = (1 - r^2)^\alpha$.
* `PaperLib.Complex.blochTypeSeminorm`, `PaperLib.Complex.blochTypeSeminorm_def`,
  `PaperLib.Complex.zygmundTypeSeminorm`, `PaperLib.Complex.zygmundTypeSeminorm_def`,
  `PaperLib.Complex.MemBlochType`, `PaperLib.Complex.memBlochType_iff`,
  `PaperLib.Complex.MemZygmundType`, `PaperLib.Complex.memZygmundType_iff`,
  `PaperLib.Complex.norm_radialDeriv_le_of_memBlochType`,
  `PaperLib.Complex.norm_iterate_two_radialDeriv_le_of_memZygmundType`,
  `PaperLib.Complex.norm_at_zero_le_zygmundTypeSeminorm`: Bloch-type and Zygmund-type seminorms,
  membership predicates, and pointwise bounds.
* `PaperLib.Complex.BlochTypeSpace`, `PaperLib.Complex.ZygmundTypeSpace`,
  `PaperLib.Complex.norm_apply_le_of_blochTypeSpace`,
  `PaperLib.Complex.norm_apply_le_of_zygmundTypeSpace`: bundled complex Banach spaces
  $\mathcal{B}_\mu(\mathbb{B}_n)$ and $\mathcal{Z}_\mu(\mathbb{B}_n)$ with `AddCommGroup`,
  `Module ℂ`, `NormedAddCommGroup`, `NormedSpace ℂ`, and `CompleteSpace` instances for radial
  weights, evaluation/norm/ext API, and uniform local growth bounds on compact subsets of
  `Complex.unitBall n`.
-/

public section

open Filter Metric Set Topology Complex
open scoped Real

namespace PaperLib.Complex

/-! ### Radial Weights -/

section RadialWeights

/-- A radial weight on $[0, 1)$ is a continuous, strictly positive real-valued function on
`Set.Ico (0 : ℝ) 1`. -/
def IsRadialWeight (μ : ℝ → ℝ) : Prop :=
  ContinuousOn μ (Set.Ico 0 1) ∧ ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < μ r

/-- Definitional characterization of `PaperLib.Complex.IsRadialWeight`. -/
theorem isRadialWeight_def (μ : ℝ → ℝ) :
    IsRadialWeight μ ↔ ContinuousOn μ (Set.Ico 0 1) ∧ ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < μ r :=
  Iff.rfl

/-- Continuity on `[0, 1)` of a radial weight. -/
theorem IsRadialWeight.continuousOn {μ : ℝ → ℝ} (hμ : IsRadialWeight μ) :
    ContinuousOn μ (Set.Ico 0 1) := hμ.1

/-- Strict positivity on `[0, 1)` of a radial weight. -/
theorem IsRadialWeight.pos {μ : ℝ → ℝ} (hμ : IsRadialWeight μ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : 0 < μ r := hμ.2 r hr

/-- Nonnegativity on `[0, 1)` of a radial weight. -/
theorem IsRadialWeight.nonneg {μ : ℝ → ℝ} (hμ : IsRadialWeight μ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ μ r := (hμ.pos hr).le

/-- A radial weight admits a strictly positive lower bound on every compact subinterval `[0, R]`
with `R < 1`. -/
theorem IsRadialWeight.exists_pos_le_on_Icc {μ : ℝ → ℝ} (hμ : IsRadialWeight μ) {R : ℝ}
    (hR : R < 1) : ∃ c > (0 : ℝ), ∀ r ∈ Set.Icc (0 : ℝ) R, c ≤ μ r := by
  by_cases hR0 : R < 0
  · exact ⟨1, zero_lt_one, fun r hr ↦ by linarith [hr.1, hr.2]⟩
  · push Not at hR0
    have hsub : Set.Icc (0 : ℝ) R ⊆ Set.Ico (0 : ℝ) 1 := fun r hr ↦ ⟨hr.1, hr.2.trans_lt hR⟩
    obtain ⟨r₀, hr₀, hmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hR0⟩ (hμ.continuousOn.mono hsub)
    exact ⟨μ r₀, hμ.pos (hsub hr₀), fun r hr ↦ hmin hr⟩

/-- The standard $\alpha$-Bloch radial weight $\mu_\alpha(r) = (1 - r^2)^\alpha$. -/
noncomputable def alphaBlochWeight (α r : ℝ) : ℝ := (1 - r ^ 2) ^ α

/-- Definitional unfolding of `PaperLib.Complex.alphaBlochWeight` as a function of the radius. -/
theorem alphaBlochWeight_def (α : ℝ) : alphaBlochWeight α = fun r ↦ (1 - r ^ 2) ^ α := by
  funext r; rw [alphaBlochWeight]

/-- Evaluation formula for `PaperLib.Complex.alphaBlochWeight`. -/
@[simp, grind =]
theorem alphaBlochWeight_apply (α r : ℝ) : alphaBlochWeight α r = (1 - r ^ 2) ^ α := by
  rw [alphaBlochWeight]

/-- For every real exponent `α : ℝ`, `alphaBlochWeight α` is a radial weight on `[0, 1)`. -/
theorem isRadialWeight_alphaBlochWeight (α : ℝ) : IsRadialWeight (alphaBlochWeight α) := by
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) α⟩
  exact ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const
    (Or.inl (by nlinarith [hr.1, hr.2] : 1 - r ^ 2 ≠ 0))).continuousWithinAt

/-- Scoped typeclass instance witnessing that `alphaBlochWeight α` is a radial weight. -/
scoped instance instFactIsRadialWeightAlphaBlochWeight (α : ℝ) :
    Fact (IsRadialWeight (alphaBlochWeight α)) := ⟨isRadialWeight_alphaBlochWeight α⟩

end RadialWeights

/-! ### Bloch-Type and Zygmund-Type Seminorms and Membership -/

section SeminormsAndMembership

variable {n : ℕ}

/-- The Bloch-type seminorm
$\|f\|_{\mathcal{B}_\mu} = |f(0)| + \sup_{z \in \mathbb{B}_n} \mu(|z|)\,|Rf(z)|$. -/
noncomputable def blochTypeSeminorm (μ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  ‖f 0‖ + sSup ((fun z ↦ μ ‖z‖ * ‖radialDeriv f z‖) '' unitBall n)

/-- Definitional unfolding of `PaperLib.Complex.blochTypeSeminorm`. -/
theorem blochTypeSeminorm_def (μ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    blochTypeSeminorm μ f =
      ‖f 0‖ + sSup ((fun z ↦ μ ‖z‖ * ‖radialDeriv f z‖) '' unitBall n) := by
  rw [blochTypeSeminorm]

/-- The Zygmund-type seminorm
$\|f\|_{\mathcal{Z}_\mu} = |f(0)| + \sup_{z \in \mathbb{B}_n} \mu(|z|)\,|R^2 f(z)|$. -/
noncomputable def zygmundTypeSeminorm (μ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  ‖f 0‖ + sSup ((fun z ↦ μ ‖z‖ * ‖(radialDeriv^[2] f) z‖) '' unitBall n)

/-- Definitional unfolding of `PaperLib.Complex.zygmundTypeSeminorm`. -/
theorem zygmundTypeSeminorm_def (μ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    zygmundTypeSeminorm μ f =
      ‖f 0‖ + sSup ((fun z ↦ μ ‖z‖ * ‖(radialDeriv^[2] f) z‖) '' unitBall n) := by
  rw [zygmundTypeSeminorm]

/-- Membership predicate for the $\mu$-Bloch class on `unitBall n`: $f$ is holomorphic on
$\mathbb{B}_n$ and $\sup_{z \in \mathbb{B}_n} \mu(|z|)\,|Rf(z)| < \infty$. -/
def MemBlochType (μ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  DifferentiableOn ℂ f (unitBall n) ∧
    BddAbove ((fun z ↦ μ ‖z‖ * ‖radialDeriv f z‖) '' unitBall n)

/-- Definitional equivalence for `PaperLib.Complex.MemBlochType`. -/
theorem memBlochType_iff {μ : ℝ → ℝ} {f : EuclideanSpace ℂ (Fin n) → ℂ} :
    MemBlochType μ f ↔
      DifferentiableOn ℂ f (unitBall n) ∧
        BddAbove ((fun z ↦ μ ‖z‖ * ‖radialDeriv f z‖) '' unitBall n) := Iff.rfl

/-- Membership predicate for the $\mu$-Zygmund class on `unitBall n`: $f$ is holomorphic on
$\mathbb{B}_n$ and $\sup_{z \in \mathbb{B}_n} \mu(|z|)\,|R^2 f(z)| < \infty$. -/
def MemZygmundType (μ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  DifferentiableOn ℂ f (unitBall n) ∧
    BddAbove ((fun z ↦ μ ‖z‖ * ‖(radialDeriv^[2] f) z‖) '' unitBall n)

/-- Definitional equivalence for `PaperLib.Complex.MemZygmundType`. -/
theorem memZygmundType_iff {μ : ℝ → ℝ} {f : EuclideanSpace ℂ (Fin n) → ℂ} :
    MemZygmundType μ f ↔
      DifferentiableOn ℂ f (unitBall n) ∧
        BddAbove ((fun z ↦ μ ‖z‖ * ‖(radialDeriv^[2] f) z‖) '' unitBall n) := Iff.rfl

private lemma zero_mem_radial_image {m : ℕ} (hm : 1 ≤ m) (μ : ℝ → ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    (0 : ℝ) ∈ (fun z ↦ μ ‖z‖ * ‖(radialDeriv^[m] f) z‖) '' unitBall n :=
  ⟨0, zero_mem_unitBall n, by simp [iterate_radialDeriv_at_zero f hm]⟩

/-- Value at the origin is bounded by the Bloch-type seminorm. -/
theorem norm_at_zero_le_blochTypeSeminorm {μ : ℝ → ℝ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemBlochType μ f) : ‖f 0‖ ≤ blochTypeSeminorm μ f := by
  rw [blochTypeSeminorm_def]
  exact le_add_of_nonneg_right (le_csSup hf.2 (by
    simpa only [Function.iterate_one] using zero_mem_radial_image le_rfl μ f))

/-- Nonnegativity of `PaperLib.Complex.blochTypeSeminorm` on `MemBlochType` functions. -/
theorem blochTypeSeminorm_nonneg {μ : ℝ → ℝ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemBlochType μ f) : 0 ≤ blochTypeSeminorm μ f :=
  (norm_nonneg (f 0)).trans (norm_at_zero_le_blochTypeSeminorm hf)

/-- Pointwise weighted first-order radial derivative bound for `MemBlochType` functions. -/
theorem norm_radialDeriv_le_of_memBlochType {μ : ℝ → ℝ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemBlochType μ f) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    μ ‖z‖ * ‖radialDeriv f z‖ ≤ blochTypeSeminorm μ f := by
  rw [blochTypeSeminorm_def]
  linarith [le_csSup hf.2 ⟨z, hz, rfl⟩, norm_nonneg (f 0)]

/-- Value at the origin is bounded by the Zygmund-type seminorm. -/
theorem norm_at_zero_le_zygmundTypeSeminorm {μ : ℝ → ℝ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemZygmundType μ f) : ‖f 0‖ ≤ zygmundTypeSeminorm μ f := by
  rw [zygmundTypeSeminorm_def]
  exact le_add_of_nonneg_right (le_csSup hf.2 (zero_mem_radial_image (by decide : 1 ≤ 2) μ f))

/-- Nonnegativity of `PaperLib.Complex.zygmundTypeSeminorm` on `MemZygmundType` functions. -/
theorem zygmundTypeSeminorm_nonneg {μ : ℝ → ℝ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemZygmundType μ f) : 0 ≤ zygmundTypeSeminorm μ f :=
  (norm_nonneg (f 0)).trans (norm_at_zero_le_zygmundTypeSeminorm hf)

/-- Pointwise weighted second-order radial derivative bound for `MemZygmundType` functions. -/
theorem norm_iterate_two_radialDeriv_le_of_memZygmundType {μ : ℝ → ℝ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : MemZygmundType μ f)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    μ ‖z‖ * ‖(radialDeriv^[2] f) z‖ ≤ zygmundTypeSeminorm μ f := by
  rw [zygmundTypeSeminorm_def]
  linarith [le_csSup hf.2 ⟨z, hz, rfl⟩, norm_nonneg (f 0)]

private def MemRadialWeighted (m : ℕ) (μ : ℝ → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  DifferentiableOn ℂ f (unitBall n) ∧
    BddAbove ((fun z ↦ μ ‖z‖ * ‖(radialDeriv^[m] f) z‖) '' unitBall n)

private noncomputable def radialWeightedSeminorm (m : ℕ) (μ : ℝ → ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  ‖f 0‖ + sSup ((fun z ↦ μ ‖z‖ * ‖(radialDeriv^[m] f) z‖) '' unitBall n)

private lemma image_radialWeighted_eq_of_eqOn {m : ℕ} {μ : ℝ → ℝ}
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hfg : Set.EqOn f g (unitBall n)) :
    ((fun z ↦ μ ‖z‖ * ‖(radialDeriv^[m] g) z‖) '' unitBall n) =
      ((fun z ↦ μ ‖z‖ * ‖(radialDeriv^[m] f) z‖) '' unitBall n) := by
  ext x; simp only [mem_image]
  constructor <;> (rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, by
    rw [iterate_radialDeriv_congr (isOpen_unitBall n) hfg m hz]⟩)

private lemma memRadialWeighted_congr {m : ℕ} {μ : ℝ → ℝ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfg : Set.EqOn f g (unitBall n)) (hf : MemRadialWeighted m μ f) :
    MemRadialWeighted m μ g :=
  ⟨hf.1.congr fun _ hz ↦ (hfg hz).symm, (image_radialWeighted_eq_of_eqOn hfg).symm ▸ hf.2⟩

private lemma radialWeightedSeminorm_congr {m : ℕ} {μ : ℝ → ℝ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfg : Set.EqOn f g (unitBall n)) :
    radialWeightedSeminorm m μ f = radialWeightedSeminorm m μ g := by
  rw [radialWeightedSeminorm, radialWeightedSeminorm, hfg (zero_mem_unitBall n),
    image_radialWeighted_eq_of_eqOn hfg]

private lemma memRadialWeighted_zero {m : ℕ} (hm : 1 ≤ m) (μ : ℝ → ℝ) :
    MemRadialWeighted m μ (0 : EuclideanSpace ℂ (Fin n) → ℂ) :=
  ⟨differentiableOn_const 0, ⟨0, by
    rintro _ ⟨z, _, rfl⟩
    change μ ‖z‖ * ‖(radialDeriv^[m] (fun _ ↦ (0 : ℂ))) z‖ ≤ 0
    simp [iterate_radialDeriv_const (0 : ℂ) hm]⟩⟩

private lemma radialWeightedSeminorm_zero {m : ℕ} (hm : 1 ≤ m) (μ : ℝ → ℝ) :
    radialWeightedSeminorm m μ (0 : EuclideanSpace ℂ (Fin n) → ℂ) = 0 := by
  rw [radialWeightedSeminorm]
  have himg : ((fun z : EuclideanSpace ℂ (Fin n) ↦
      μ ‖z‖ * ‖(radialDeriv^[m] (0 : EuclideanSpace ℂ (Fin n) → ℂ)) z‖) '' unitBall n) =
      {0} := by
    ext x; simp only [mem_image, mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨0, zero_mem_unitBall n, ?_⟩⟩
    · rintro ⟨z, _, rfl⟩
      change μ ‖z‖ * ‖(radialDeriv^[m] (fun _ ↦ (0 : ℂ))) z‖ = 0
      simp [iterate_radialDeriv_const (0 : ℂ) hm]
    · change μ ‖(0 : EuclideanSpace ℂ (Fin n))‖ *
        ‖(radialDeriv^[m] (fun _ ↦ (0 : ℂ))) 0‖ = x
      simp [iterate_radialDeriv_const (0 : ℂ) hm, h]
  rw [himg, csSup_singleton]; simp

private lemma weighted_iterate_add_le {m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ}
    {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemRadialWeighted m μ f) (hg : MemRadialWeighted m μ g)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    μ ‖z‖ * ‖(radialDeriv^[m] (f + g)) z‖ ≤
      sSup ((fun w ↦ μ ‖w‖ * ‖(radialDeriv^[m] f) w‖) '' unitBall n) +
        sSup ((fun w ↦ μ ‖w‖ * ‖(radialDeriv^[m] g) w‖) '' unitBall n) := by
  have hadd := iterate_radialDeriv_add (isOpen_unitBall n) hf.1 hg.1 m hz
  have h1 : μ ‖z‖ * ‖(radialDeriv^[m] f) z‖ ≤ _ := le_csSup hf.2 ⟨z, hz, rfl⟩
  have h2 : μ ‖z‖ * ‖(radialDeriv^[m] g) z‖ ≤ _ := le_csSup hg.2 ⟨z, hz, rfl⟩
  by_cases hμ : 0 ≤ μ ‖z‖
  · change μ ‖z‖ * ‖(radialDeriv^[m] (fun x ↦ f x + g x)) z‖ ≤ _
    calc μ ‖z‖ * ‖(radialDeriv^[m] (fun x ↦ f x + g x)) z‖
        = μ ‖z‖ * ‖(radialDeriv^[m] f) z + (radialDeriv^[m] g) z‖ := by rw [hadd]
      _ ≤ μ ‖z‖ * (‖(radialDeriv^[m] f) z‖ + ‖(radialDeriv^[m] g) z‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hμ
      _ ≤ _ := by rw [mul_add]; exact add_le_add h1 h2
  · push Not at hμ
    have hnonpos : μ ‖z‖ * ‖(radialDeriv^[m] (f + g)) z‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hμ.le (norm_nonneg _)
    linarith [le_csSup hf.2 (zero_mem_radial_image hm μ f),
      le_csSup hg.2 (zero_mem_radial_image hm μ g)]

private lemma memRadialWeighted_add {m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ}
    {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemRadialWeighted m μ f) (hg : MemRadialWeighted m μ g) :
    MemRadialWeighted m μ (f + g) :=
  ⟨hf.1.add hg.1, ⟨_, by rintro _ ⟨z, hz, rfl⟩; exact weighted_iterate_add_le hm hf hg hz⟩⟩

private lemma radialWeightedSeminorm_add_le {m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ}
    {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemRadialWeighted m μ f) (hg : MemRadialWeighted m μ g) :
    radialWeightedSeminorm m μ (f + g) ≤
      radialWeightedSeminorm m μ f + radialWeightedSeminorm m μ g := by
  rw [radialWeightedSeminorm, radialWeightedSeminorm, radialWeightedSeminorm, Pi.add_apply]
  have hsup := csSup_le ⟨0, zero_mem_radial_image hm μ (f + g)⟩ (by
    rintro _ ⟨z, hz, rfl⟩; exact weighted_iterate_add_le hm hf hg hz)
  linarith [norm_add_le (f 0) (g 0)]

private lemma sSup_image_const_mul {S : Set (EuclideanSpace ℂ (Fin n))} (h0 : 0 ∈ S)
    {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg0 : g 0 = 0) (hbdd : BddAbove (g '' S))
    {a : ℝ} (ha : 0 ≤ a) : sSup ((fun z ↦ a * g z) '' S) = a * sSup (g '' S) := by
  have hne : (g '' S).Nonempty := ⟨0, 0, h0, hg0⟩
  have hne_a : ((fun z ↦ a * g z) '' S).Nonempty := ⟨0, 0, h0, by simp [hg0]⟩
  have hbdd_a : BddAbove ((fun z ↦ a * g z) '' S) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨a * M, by rintro _ ⟨z, hz, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨z, hz, rfl⟩) ha⟩
  refine le_antisymm (csSup_le hne_a fun _ ⟨z, hz, h⟩ ↦
    h ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨z, hz, rfl⟩) ha) ?_
  rcases ha.eq_or_lt with rfl | ha_pos
  · have himg0 : ((fun z ↦ (0 : ℝ) * g z) '' S) = {0} := by
      ext x; simp only [mem_image, mem_singleton_iff, zero_mul]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, h0, h.symm⟩⟩
    rw [himg0, csSup_singleton, zero_mul]
  · rw [← le_div_iff₀' ha_pos]
    exact csSup_le hne fun _ ⟨z, hz, h⟩ ↦
      h ▸ (le_div_iff₀' ha_pos).mpr (le_csSup hbdd_a ⟨z, hz, rfl⟩)

private lemma memRadialWeighted_smul {m : ℕ} {μ : ℝ → ℝ} (c : ℂ)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : MemRadialWeighted m μ f) :
    MemRadialWeighted m μ (c • f) := by
  refine ⟨hf.1.const_smul c,
    ⟨‖c‖ * sSup ((fun z ↦ μ ‖z‖ * ‖(radialDeriv^[m] f) z‖) '' unitBall n), ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩; change μ ‖z‖ * ‖(radialDeriv^[m] (fun x ↦ c • f x)) z‖ ≤ _
  rw [iterate_radialDeriv_const_smul c f m z, smul_eq_mul, norm_mul, ← mul_assoc,
    mul_comm (μ ‖z‖) ‖c‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_csSup hf.2 ⟨z, hz, rfl⟩) (norm_nonneg c)

private lemma radialWeightedSeminorm_smul {m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ} (c : ℂ)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : MemRadialWeighted m μ f) :
    radialWeightedSeminorm m μ (c • f) = ‖c‖ * radialWeightedSeminorm m μ f := by
  rw [radialWeightedSeminorm, radialWeightedSeminorm, Pi.smul_apply, smul_eq_mul, norm_mul, mul_add]
  congr 1
  have hpt : ∀ z, μ ‖z‖ * ‖(radialDeriv^[m] (c • f)) z‖ =
      ‖c‖ * (μ ‖z‖ * ‖(radialDeriv^[m] f) z‖) := fun z ↦ by
    change μ ‖z‖ * ‖(radialDeriv^[m] (fun x ↦ c • f x)) z‖ = _
    rw [iterate_radialDeriv_const_smul c f m z, smul_eq_mul, norm_mul]; ring
  have hfun : ((fun z ↦ μ ‖z‖ * ‖(radialDeriv^[m] (c • f)) z‖) '' unitBall n) =
      ((fun z ↦ ‖c‖ * (μ ‖z‖ * ‖(radialDeriv^[m] f) z‖)) '' unitBall n) := by
    ext x; simp only [mem_image, hpt]
  rw [hfun]
  exact sSup_image_const_mul (zero_mem_unitBall n)
    (by simp [iterate_radialDeriv_at_zero f hm]) hf.2 (norm_nonneg c)

/-- Congruence of `PaperLib.Complex.MemBlochType` on `unitBall n`. -/
theorem memBlochType_congr {μ : ℝ → ℝ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfg : Set.EqOn f g (unitBall n)) (hf : MemBlochType μ f) : MemBlochType μ g := by
  simpa only [MemBlochType, MemRadialWeighted, Function.iterate_one] using
    memRadialWeighted_congr (m := 1) hfg hf

/-- The zero function belongs to `PaperLib.Complex.MemBlochType μ`. -/
theorem memBlochType_zero (μ : ℝ → ℝ) : MemBlochType μ (0 : EuclideanSpace ℂ (Fin n) → ℂ) := by
  simpa only [MemBlochType, MemRadialWeighted, Function.iterate_one] using
    memRadialWeighted_zero (n := n) le_rfl μ

/-- Closure of `PaperLib.Complex.MemBlochType μ` under addition. -/
theorem memBlochType_add {μ : ℝ → ℝ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemBlochType μ f) (hg : MemBlochType μ g) : MemBlochType μ (f + g) := by
  simpa only [MemBlochType, MemRadialWeighted, Function.iterate_one] using
    memRadialWeighted_add (m := 1) le_rfl hf hg

/-- Closure of `PaperLib.Complex.MemBlochType μ` under scalar multiplication. -/
theorem memBlochType_smul {μ : ℝ → ℝ} (c : ℂ) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemBlochType μ f) : MemBlochType μ (c • f) := by
  simpa only [MemBlochType, MemRadialWeighted, Function.iterate_one] using
    memRadialWeighted_smul (m := 1) c hf

private lemma blochTypeSeminorm_congr {μ : ℝ → ℝ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfg : Set.EqOn f g (unitBall n)) : blochTypeSeminorm μ f = blochTypeSeminorm μ g := by
  simpa only [blochTypeSeminorm_def, radialWeightedSeminorm, Function.iterate_one] using
    radialWeightedSeminorm_congr (m := 1) hfg

private lemma blochTypeSeminorm_zero (μ : ℝ → ℝ) :
    blochTypeSeminorm μ (0 : EuclideanSpace ℂ (Fin n) → ℂ) = 0 := by
  simpa only [blochTypeSeminorm_def, radialWeightedSeminorm, Function.iterate_one] using
    radialWeightedSeminorm_zero (n := n) le_rfl μ

private lemma blochTypeSeminorm_add_le {μ : ℝ → ℝ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemBlochType μ f) (hg : MemBlochType μ g) :
    blochTypeSeminorm μ (f + g) ≤ blochTypeSeminorm μ f + blochTypeSeminorm μ g := by
  simpa only [blochTypeSeminorm_def, radialWeightedSeminorm, Function.iterate_one] using
    radialWeightedSeminorm_add_le (m := 1) le_rfl hf hg

private lemma blochTypeSeminorm_smul {μ : ℝ → ℝ} (c : ℂ) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemBlochType μ f) : blochTypeSeminorm μ (c • f) = ‖c‖ * blochTypeSeminorm μ f := by
  simpa only [blochTypeSeminorm_def, radialWeightedSeminorm, Function.iterate_one] using
    radialWeightedSeminorm_smul (m := 1) le_rfl c hf

/-- Congruence of `PaperLib.Complex.MemZygmundType` on `unitBall n`. -/
theorem memZygmundType_congr {μ : ℝ → ℝ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfg : Set.EqOn f g (unitBall n)) (hf : MemZygmundType μ f) : MemZygmundType μ g :=
  memRadialWeighted_congr (m := 2) hfg hf

/-- The zero function belongs to `PaperLib.Complex.MemZygmundType μ`. -/
theorem memZygmundType_zero (μ : ℝ → ℝ) : MemZygmundType μ (0 : EuclideanSpace ℂ (Fin n) → ℂ) :=
  memRadialWeighted_zero (n := n) (by decide : 1 ≤ 2) μ

/-- Closure of `PaperLib.Complex.MemZygmundType μ` under addition. -/
theorem memZygmundType_add {μ : ℝ → ℝ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemZygmundType μ f) (hg : MemZygmundType μ g) : MemZygmundType μ (f + g) :=
  memRadialWeighted_add (m := 2) (by decide : 1 ≤ 2) hf hg

/-- Closure of `PaperLib.Complex.MemZygmundType μ` under scalar multiplication. -/
theorem memZygmundType_smul {μ : ℝ → ℝ} (c : ℂ) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemZygmundType μ f) : MemZygmundType μ (c • f) :=
  memRadialWeighted_smul (m := 2) c hf

private lemma zygmundTypeSeminorm_congr {μ : ℝ → ℝ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfg : Set.EqOn f g (unitBall n)) : zygmundTypeSeminorm μ f = zygmundTypeSeminorm μ g := by
  simpa only [zygmundTypeSeminorm_def, radialWeightedSeminorm] using
    radialWeightedSeminorm_congr (m := 2) hfg

private lemma zygmundTypeSeminorm_zero (μ : ℝ → ℝ) :
    zygmundTypeSeminorm μ (0 : EuclideanSpace ℂ (Fin n) → ℂ) = 0 := by
  simpa only [zygmundTypeSeminorm_def, radialWeightedSeminorm] using
    radialWeightedSeminorm_zero (n := n) (by decide : 1 ≤ 2) μ

private lemma zygmundTypeSeminorm_add_le {μ : ℝ → ℝ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemZygmundType μ f) (hg : MemZygmundType μ g) :
    zygmundTypeSeminorm μ (f + g) ≤ zygmundTypeSeminorm μ f + zygmundTypeSeminorm μ g := by
  simpa only [zygmundTypeSeminorm_def, radialWeightedSeminorm] using
    radialWeightedSeminorm_add_le (m := 2) (by decide : 1 ≤ 2) hf hg

private lemma zygmundTypeSeminorm_smul {μ : ℝ → ℝ} (c : ℂ) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : MemZygmundType μ f) :
    zygmundTypeSeminorm μ (c • f) = ‖c‖ * zygmundTypeSeminorm μ f := by
  simpa only [zygmundTypeSeminorm_def, radialWeightedSeminorm] using
    radialWeightedSeminorm_smul (m := 2) (by decide : 1 ≤ 2) c hf

end SeminormsAndMembership

/-! ### Radial Integration Bound -/

section RadialIntegration

variable {n : ℕ}

private lemma hasDerivAt_comp_real_smul {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : DifferentiableOn ℂ g (unitBall n)) {z : EuclideanSpace ℂ (Fin n)} {t : ℝ}
    (ht : (t : ℝ) • z ∈ unitBall n) :
    HasDerivAt (fun s : ℝ ↦ g ((s : ℝ) • z)) ((fderiv ℂ g ((t : ℝ) • z)) z) t := by
  have hg_at : HasFDerivAt g ((fderiv ℂ g ((t : ℝ) • z)).restrictScalars ℝ) ((t : ℝ) • z) :=
    (((hg _ ht).differentiableAt ((isOpen_unitBall n).mem_nhds ht)).hasFDerivAt).restrictScalars ℝ
  exact hg_at.comp_hasDerivAt t (by simpa using (hasDerivAt_id' t).smul_const z)

private lemma norm_sub_zero_le_of_norm_radialDeriv_le {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : DifferentiableOn ℂ g (unitBall n)) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n)
    {M : ℝ} (hM : ∀ y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) ‖z‖, ‖radialDeriv g y‖ ≤ M) :
    ‖g z - g 0‖ ≤ M := by
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (norm_nonneg z)))
  by_cases hz0 : z = 0
  · subst hz0; simp [hM_nn]
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr_lt : ‖z‖ < 1 := mem_unitBall_iff.mp hz
  let ε : ℝ := (1 - ‖z‖) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have h_ball_mem : ∀ u : ℂ, ‖u‖ ≤ 1 + ε → u • z ∈ unitBall n := fun u hu ↦ by
    rw [mem_unitBall_iff, norm_smul]
    have hmul : ‖u‖ * ‖z‖ ≤ (1 + ε) * ‖z‖ := mul_le_mul_of_nonneg_right hu hr_pos.le
    dsimp [ε] at hmul; nlinarith [norm_nonneg u]
  let G : ℂ → ℂ := fun u ↦ g (u • z)
  have hG_diff : DifferentiableOn ℂ G (ball 0 (1 + ε)) := fun u hu ↦ by
    have hu_mem : u • z ∈ unitBall n := h_ball_mem u (mem_ball_zero_iff.mp hu).le
    have hg_at := (hg _ hu_mem).differentiableAt ((isOpen_unitBall n).mem_nhds hu_mem)
    exact (hg_at.comp u (differentiableAt_id.smul_const z)).differentiableWithinAt
  have hG_deriv : ∀ u ∈ ball (0 : ℂ) (1 + ε), deriv G u = (fderiv ℂ g (u • z)) z := fun u hu ↦ by
    have hu_mem : u • z ∈ unitBall n := h_ball_mem u (mem_ball_zero_iff.mp hu).le
    have hg_at := (hg _ hu_mem).differentiableAt ((isOpen_unitBall n).mem_nhds hu_mem)
    exact (hg_at.hasFDerivAt.comp_hasDerivAt u
      (by simpa using (hasDerivAt_id' u).smul_const z)).deriv
  have hD_sph : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖deriv G w‖ ≤ M := fun w hw ↦ by
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hw_ball : w ∈ ball (0 : ℂ) (1 + ε) := by rw [mem_ball_zero_iff]; linarith
    have hrad : radialDeriv g (w • z) = w * deriv G w := by
      rw [hG_deriv w hw_ball, radialDeriv_apply, ContinuousLinearMap.map_smul, smul_eq_mul]
    have hle := hM (w • z) (by rw [mem_closedBall_zero_iff, norm_smul, hw_norm, one_mul])
    rwa [hrad, norm_mul, hw_norm, one_mul] at hle
  have hD_ball : ∀ u ∈ closedBall (0 : ℂ) 1, ‖deriv G u‖ ≤ M := fun u hu ↦ by
    by_cases hu_int : u ∈ ball (0 : ℂ) 1
    · refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ?_ hD_sph
        (subset_closure hu_int)
      exact ((((hG_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn).mono
        (closedBall_subset_ball (by linarith))).mono closure_ball_subset_closedBall).diffContOnCl
    · refine hD_sph u ?_; rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.mp hu)
        (not_lt.mp (by simpa [mem_ball_zero_iff] using hu_int))
  have hderiv_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ g ((s : ℝ) • z)) ((fderiv ℂ g ((t : ℝ) • z)) z)
        (Set.Icc 0 1) t := fun t ht ↦
    (hasDerivAt_comp_real_smul hg (by
      rw [mem_unitBall_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2])).hasDerivWithinAt
  have hnorm_seg : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖(fderiv ℂ g ((t : ℝ) • z)) z‖ ≤ M := fun t ht ↦ by
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) (1 + ε) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      linarith [ht.2, hε_pos]
    have ht_cb : (t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.le
    rw [show (t : ℝ) • z = (t : ℂ) • z by rw [← Complex.coe_algebraMap, algebraMap_smul],
      ← hG_deriv (t : ℂ) ht_ball]
    exact hD_ball (t : ℂ) ht_cb
  simpa only [one_smul, zero_smul] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv_seg hnorm_seg

end RadialIntegration

/-! ### Bundled Banach Spaces `PaperLib.Complex.BlochTypeSpace` and
`PaperLib.Complex.ZygmundTypeSpace` -/

section BanachSpaces

private lemma tendsto_iterate_radialDeriv_of_tendstoUniformlyOn {n : ℕ} (m : ℕ)
    {u : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hu_diff : ∀ k, DifferentiableOn ℂ (u k) (unitBall n))
    (hf_diff : DifferentiableOn ℂ f (unitBall n))
    (hunif : ∀ {R : ℝ}, 0 < R → R < 1 →
      TendstoUniformlyOn u f atTop (closedBall (0 : EuclideanSpace ℂ (Fin n)) R))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    Tendsto (fun k ↦ (radialDeriv^[m] (u k)) z) atTop (𝓝 ((radialDeriv^[m] f) z)) := by
  set R : ℝ := (1 + ‖z‖) / 2
  have hR_gt : ‖z‖ < R := by dsimp [R]; linarith [mem_unitBall_iff.mp hz]
  have hR0 : 0 < R := (norm_nonneg z).trans_lt hR_gt
  have hR1 : R < 1 := by dsimp [R]; linarith [mem_unitBall_iff.mp hz]
  let q : ℝ := (R + 1) / (‖z‖ + 1)
  have hq_gt : 1 < q := by dsimp [q]; rw [one_lt_div (by linarith [norm_nonneg z])]; linarith
  have hq_mul : q * ‖z‖ ≤ R := by
    dsimp [q]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [norm_nonneg z])]
    nlinarith [norm_nonneg z, hR_gt]
  let r_exp : ℝ := Real.log q
  have hr_exp_pos : 0 < r_exp := Real.log_pos hq_gt
  have hslice_mem : ∀ w ∈ closedBall (0 : ℂ) r_exp,
      Complex.exp w • z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R := fun w hw ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_exp]
    have hexp_le : Real.exp w.re ≤ q :=
      (Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans (by simpa using hw))).trans_eq
        (Real.exp_log (by linarith))
    exact (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg z)).trans hq_mul
  have hslice_ball : ∀ w ∈ closedBall (0 : ℂ) r_exp, Complex.exp w • z ∈ unitBall n := fun w hw ↦
    mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp (hslice_mem w hw)).trans_lt hR1)
  have hr_pow_pos : 0 < r_exp ^ m := pow_pos hr_exp_pos m
  have hfac_pos : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := (ε / 2) * r_exp ^ m / (m.factorial : ℝ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (hunif hR0 hR1) δ (by positivity))
  refine ⟨N, fun k hk ↦ ?_⟩
  let g_k : ℂ → ℂ := fun w ↦ (u k - f) (Complex.exp w • z)
  have hgk_diff : DiffContOnCl ℂ g_k (ball (0 : ℂ) r_exp) :=
    (DifferentiableOn.mono (fun w hw ↦ (hasDerivAt_comp_exp_smul (isOpen_unitBall n)
      ((hu_diff k).sub hf_diff) (hslice_ball w hw)).differentiableAt.differentiableWithinAt)
      closure_ball_subset_closedBall).diffContOnCl
  have hgk_sph : ∀ w ∈ sphere (0 : ℂ) r_exp, ‖g_k w‖ ≤ δ := fun w hw ↦ by
    have hlt := hN k hk _ (hslice_mem w (sphere_subset_closedBall hw))
    rw [dist_eq_norm, norm_sub_rev] at hlt; exact hlt.le
  have hcauchy : ‖iteratedDeriv m g_k 0‖ ≤ (m.factorial : ℝ) * δ / r_exp ^ m :=
    norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr_exp_pos hgk_diff hgk_sph
  have hdiff_val : iteratedDeriv m g_k 0 =
      (radialDeriv^[m] (u k)) z - (radialDeriv^[m] f) z := by
    have hVopen : IsOpen {w : ℂ | Complex.exp w • z ∈ unitBall n} :=
      (isOpen_unitBall n).preimage (Complex.continuous_exp.smul continuous_const)
    have h0_mem : (0 : ℂ) ∈ {w : ℂ | Complex.exp w • z ∈ unitBall n} := by simpa using hz
    have hcd_u : ContDiffAt ℂ m (fun w : ℂ ↦ u k (Complex.exp w • z)) 0 :=
      ((DifferentiableOn.analyticAt
        (fun _ hw ↦ (hasDerivAt_comp_exp_smul (isOpen_unitBall n) (hu_diff k)
          hw).differentiableAt.differentiableWithinAt)
        (hVopen.mem_nhds h0_mem)).contDiffAt).of_le le_top
    have hcd_f : ContDiffAt ℂ m (fun w : ℂ ↦ f (Complex.exp w • z)) 0 :=
      ((DifferentiableOn.analyticAt
        (fun _ hw ↦ (hasDerivAt_comp_exp_smul (isOpen_unitBall n) hf_diff
          hw).differentiableAt.differentiableWithinAt)
        (hVopen.mem_nhds h0_mem)).contDiffAt).of_le le_top
    change iteratedDeriv m (fun w : ℂ ↦ u k (Complex.exp w • z) - f (Complex.exp w • z)) 0 = _
    rw [iteratedDeriv_fun_sub hcd_u hcd_f,
      iteratedDeriv_comp_exp_smul_zero (isOpen_unitBall n) (hu_diff k) hz m,
      iteratedDeriv_comp_exp_smul_zero (isOpen_unitBall n) hf_diff hz m]
  rw [dist_eq_norm, ← hdiff_val]
  have hδ_eq : (m.factorial : ℝ) * δ / r_exp ^ m = ε / 2 := by
    dsimp [δ]; field_simp [hfac_pos.ne', hr_pow_pos.ne']
  linarith [hcauchy, half_lt_self hε]

/-- The Bloch-type Banach space $\mathcal{B}_\mu(\mathbb{B}_n)$ of holomorphic functions on
`unitBall n` with bounded $\mu$-weighted radial derivative on `unitBall n`. -/
structure BlochTypeSpace (n : ℕ) (μ : ℝ → ℝ) where
  /-- The underlying holomorphic function on `unitBall n`. -/
  toHolomorphic : holomorphicFunctionsOn (EuclideanSpace ℂ (Fin n)) (unitBall n)
  /-- Membership of the canonical extension in the $\mu$-Bloch class. -/
  mem : MemBlochType μ (HolomorphicFunctionsOn.extend toHolomorphic)

namespace BlochTypeSpace

variable {n : ℕ} {μ : ℝ → ℝ}

noncomputable instance instCoeFun :
    CoeFun (BlochTypeSpace n μ) (fun _ ↦ EuclideanSpace ℂ (Fin n) → ℂ) where
  coe f := HolomorphicFunctionsOn.extend f.toHolomorphic

/-- Every element of `BlochTypeSpace n μ` is complex differentiable on `unitBall n`. -/
theorem differentiableOn (f : BlochTypeSpace n μ) : DifferentiableOn ℂ f (unitBall n) := f.mem.1

/-- Extensionality of `BlochTypeSpace n μ` on `unitBall n`. -/
@[ext]
theorem ext {f g : BlochTypeSpace n μ} (h : ∀ z ∈ unitBall n, f z = g z) : f = g := by
  have hhol : f.toHolomorphic = g.toHolomorphic := HolomorphicFunctionsOn.ext fun z ↦ by
    simpa [HolomorphicFunctionsOn.extend_apply] using h z.1 z.2
  cases f; cases g; cases hhol; rfl

/-- Construct an element of `BlochTypeSpace n μ` from a `MemBlochType μ` function. -/
noncomputable def of (f : EuclideanSpace ℂ (Fin n) → ℂ) (hf : MemBlochType μ f) :
    BlochTypeSpace n μ where
  toHolomorphic := HolomorphicFunctionsOn.of (unitBall n) f hf.1
  mem := memBlochType_congr (fun _ hz ↦ by
    rw [HolomorphicFunctionsOn.extend_apply_of_mem _ hz, HolomorphicFunctionsOn.of_apply]) hf

/-- Evaluation of `BlochTypeSpace.of f hf` at a point `z ∈ unitBall n`. -/
@[simp]
theorem of_apply_of_mem (f : EuclideanSpace ℂ (Fin n) → ℂ) (hf : MemBlochType μ f)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) : of f hf z = f z := by
  rw [of, HolomorphicFunctionsOn.extend_apply_of_mem _ hz,
    HolomorphicFunctionsOn.of_apply]

noncomputable instance instZero : Zero (BlochTypeSpace n μ) where
  zero := ⟨0, memBlochType_congr (fun _ _ ↦ by simp) (memBlochType_zero μ)⟩

noncomputable instance instAdd : Add (BlochTypeSpace n μ) where
  add f g := ⟨f.toHolomorphic + g.toHolomorphic,
    memBlochType_congr (fun _ _ ↦ by simp) (memBlochType_add f.mem g.mem)⟩

noncomputable instance instNeg : Neg (BlochTypeSpace n μ) where
  neg f := ⟨-f.toHolomorphic, memBlochType_congr (f := -(f : EuclideanSpace ℂ (Fin n) → ℂ))
    (fun x _ ↦ (congrFun (HolomorphicFunctionsOn.extend_neg f.toHolomorphic) x).symm)
    (by have h := memBlochType_smul (-1 : ℂ) f.mem; rwa [neg_one_smul] at h)⟩

noncomputable instance instSub : Sub (BlochTypeSpace n μ) where
  sub f g := ⟨f.toHolomorphic - g.toHolomorphic, memBlochType_congr
    (f := (f : EuclideanSpace ℂ (Fin n) → ℂ) - (g : EuclideanSpace ℂ (Fin n) → ℂ))
    (fun x _ ↦
      (congrFun (HolomorphicFunctionsOn.extend_sub f.toHolomorphic g.toHolomorphic) x).symm)
    (by
      rw [sub_eq_add_neg]
      exact memBlochType_add f.mem
        (by simpa [neg_one_smul] using memBlochType_smul (-1 : ℂ) g.mem))⟩

noncomputable instance instSMul : SMul ℂ (BlochTypeSpace n μ) where
  smul c f := ⟨c • f.toHolomorphic,
    memBlochType_congr (fun _ _ ↦ by simp [HolomorphicFunctionsOn.extend_smul])
      (memBlochType_smul c f.mem)⟩

@[simp] theorem zero_apply (z : EuclideanSpace ℂ (Fin n)) : (0 : BlochTypeSpace n μ) z = 0 :=
  congrFun HolomorphicFunctionsOn.extend_zero z

@[simp] theorem add_apply (f g : BlochTypeSpace n μ) (z : EuclideanSpace ℂ (Fin n)) :
    (f + g) z = f z + g z := congrFun (HolomorphicFunctionsOn.extend_add _ _) z

@[simp] theorem neg_apply (f : BlochTypeSpace n μ) (z : EuclideanSpace ℂ (Fin n)) :
    (-f) z = -f z := congrFun (HolomorphicFunctionsOn.extend_neg _) z

@[simp] theorem sub_apply (f g : BlochTypeSpace n μ) (z : EuclideanSpace ℂ (Fin n)) :
    (f - g) z = f z - g z := congrFun (HolomorphicFunctionsOn.extend_sub _ _) z

@[simp] theorem smul_apply (c : ℂ) (f : BlochTypeSpace n μ) (z : EuclideanSpace ℂ (Fin n)) :
    (c • f) z = c * f z := congrFun (HolomorphicFunctionsOn.extend_smul c _) z

noncomputable instance instAddCommGroup : AddCommGroup (BlochTypeSpace n μ) where
  add_assoc _ _ _ := ext fun _ _ ↦ by simp [add_assoc]
  zero_add _ := ext fun _ _ ↦ by simp
  add_zero _ := ext fun _ _ ↦ by simp
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ _ ↦ by simp
  add_comm _ _ := ext fun _ _ ↦ by simp [add_comm]
  sub_eq_add_neg _ _ := ext fun _ _ ↦ by simp [sub_eq_add_neg]

noncomputable instance instModule : Module ℂ (BlochTypeSpace n μ) where
  one_smul _ := ext fun _ _ ↦ by simp
  mul_smul _ _ _ := ext fun _ _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ _ ↦ by simp
  smul_add _ _ _ := ext fun _ _ ↦ by simp [mul_add]
  add_smul _ _ _ := ext fun _ _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ _ ↦ by simp

noncomputable instance instNorm : Norm (BlochTypeSpace n μ) where
  norm f := blochTypeSeminorm μ f

/-- Definitional unfolding of the norm on `BlochTypeSpace n μ`. -/
theorem norm_def (f : BlochTypeSpace n μ) : ‖f‖ = blochTypeSeminorm μ f := by
  change blochTypeSeminorm μ f = blochTypeSeminorm μ f; rfl

end BlochTypeSpace

private lemma eqOn_zero_of_radialDeriv_eqOn_zero {n : ℕ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : DifferentiableOn ℂ g (unitBall n)) (hg0 : g 0 = 0)
    (hRg : ∀ z ∈ unitBall n, radialDeriv g z = 0) : ∀ z ∈ unitBall n, g z = 0 := fun z hz ↦ by
  have hdiff : ‖g z - g 0‖ ≤ 0 := norm_sub_zero_le_of_norm_radialDeriv_le hg hz (fun y hy ↦ by
    have hy_mem : y ∈ unitBall n :=
      mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt (mem_unitBall_iff.mp hz))
    rw [hRg y hy_mem, norm_zero])
  rw [sub_eq_zero.mp (norm_le_zero_iff.mp hdiff), hg0]

private lemma norm_le_of_radialDeriv_le_on_closedBall {n : ℕ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : DifferentiableOn ℂ g (unitBall n)) {R M : ℝ} (hR : R < 1)
    (hRg : ∀ y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R, ‖radialDeriv g y‖ ≤ M) :
    ∀ y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R, ‖g y‖ ≤ ‖g 0‖ + M := fun y hy ↦ by
  have hy_mem : y ∈ unitBall n := mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hR)
  have hdiff := norm_sub_zero_le_of_norm_radialDeriv_le hg hy_mem (fun w hw ↦
    hRg w (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans
      (mem_closedBall_zero_iff.mp hy))))
  exact (norm_le_insert' (g y) (g 0)).trans (by linarith)

namespace BlochTypeSpace

variable {n : ℕ} {μ : ℝ → ℝ}

/-- Construction of `NormedSpace.Core ℂ (BlochTypeSpace n μ)` from `IsRadialWeight μ`. -/
theorem normedSpaceCoreOfIsRadialWeight (hμ : IsRadialWeight μ) :
    NormedSpace.Core ℂ (BlochTypeSpace n μ) where
  norm_nonneg f := blochTypeSeminorm_nonneg f.mem
  norm_smul c f := by
    rw [norm_def, norm_def, ← blochTypeSeminorm_smul c f.mem]
    exact blochTypeSeminorm_congr fun z _ ↦ smul_apply c f z
  norm_triangle f g := by
    rw [norm_def, norm_def, norm_def]
    exact (blochTypeSeminorm_congr (f := (f + g : BlochTypeSpace n μ))
      (g := (f : EuclideanSpace ℂ (Fin n) → ℂ) + g) fun z _ ↦ add_apply f g z).trans_le
      (blochTypeSeminorm_add_le f.mem g.mem)
  norm_eq_zero_iff f := ⟨fun hf0 ↦ by
    rw [norm_def] at hf0
    refine ext fun z hz ↦ ?_
    rw [zero_apply]
    exact eqOn_zero_of_radialDeriv_eqOn_zero f.differentiableOn
      (norm_le_zero_iff.mp ((norm_at_zero_le_blochTypeSeminorm f.mem).trans_eq hf0))
      (fun w hw ↦ norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right
        ((norm_radialDeriv_le_of_memBlochType f.mem hw).trans_eq hf0)
        (hμ.pos ⟨norm_nonneg w, mem_unitBall_iff.mp hw⟩))) z hz, by
    rintro rfl; rw [norm_def, ← blochTypeSeminorm_zero (n := n) μ]
    exact blochTypeSeminorm_congr fun z _ ↦ zero_apply z⟩

noncomputable instance instNormedAddCommGroup [Fact (IsRadialWeight μ)] :
    NormedAddCommGroup (BlochTypeSpace n μ) :=
  NormedAddCommGroup.ofCore (normedSpaceCoreOfIsRadialWeight Fact.out)

noncomputable instance instNormedSpace [Fact (IsRadialWeight μ)] :
    NormedSpace ℂ (BlochTypeSpace n μ) :=
  NormedSpace.ofCore (normedSpaceCoreOfIsRadialWeight Fact.out)

end BlochTypeSpace

/-- **Uniform local growth bound on compact subsets for `BlochTypeSpace`**: for any radial weight
`μ` and any compact subset `K ⊆ unitBall n`, there exists `C > 0` such that
`‖f z‖ ≤ C * ‖f‖` for all `f : BlochTypeSpace n μ` and all `z ∈ K`. -/
theorem norm_apply_le_of_blochTypeSpace {n : ℕ} {μ : ℝ → ℝ} [Fact (IsRadialWeight μ)]
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K) (hK_sub : K ⊆ unitBall n) :
    ∃ C > (0 : ℝ), ∀ (f : BlochTypeSpace n μ) {z : EuclideanSpace ℂ (Fin n)},
      z ∈ K → ‖f z‖ ≤ C * ‖f‖ := by
  by_cases hKne : K.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    obtain ⟨m₀, hm₀_pos, hm₀⟩ :=
      (Fact.out : IsRadialWeight μ).exists_pos_le_on_Icc (mem_unitBall_iff.mp (hK_sub hz₀))
    refine ⟨1 + m₀⁻¹, by positivity, fun f z hz ↦ ?_⟩
    have hRf : ∀ y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) ‖z₀‖,
        ‖radialDeriv f y‖ ≤ m₀⁻¹ * ‖f‖ := fun y hy ↦ by
      have hy_mem : y ∈ unitBall n := mem_unitBall_iff.mpr
        ((mem_closedBall_zero_iff.mp hy).trans_lt (mem_unitBall_iff.mp (hK_sub hz₀)))
      have hmul : m₀ * ‖radialDeriv f y‖ ≤ ‖f‖ :=
        (mul_le_mul_of_nonneg_right
          (hm₀ _ ⟨norm_nonneg y, mem_closedBall_zero_iff.mp hy⟩) (norm_nonneg _)).trans
          (norm_radialDeriv_le_of_memBlochType f.mem hy_mem)
      rw [← le_div_iff₀' hm₀_pos] at hmul; simpa [div_eq_inv_mul] using hmul
    have hbd := norm_le_of_radialDeriv_le_on_closedBall f.differentiableOn
      (mem_unitBall_iff.mp (hK_sub hz₀)) hRf z (mem_closedBall_zero_iff.mpr (hmax hz))
    have hf0 : ‖f 0‖ ≤ ‖f‖ := norm_at_zero_le_blochTypeSeminorm f.mem
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, zero_lt_one, fun _ _ hz ↦ False.elim (by simp [hKne] at hz)⟩

private lemma exists_differentiableOn_tendsto_of_compact_bound {n : ℕ}
    {u : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hu_diff : ∀ k, DifferentiableOn ℂ (u k) (unitBall n))
    (hu_unif : ∀ {R : ℝ}, 0 < R → R < 1 →
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
        ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R, ‖u j z - u k z‖ < ε) :
    ∃ f : EuclideanSpace ℂ (Fin n) → ℂ, DifferentiableOn ℂ f (unitBall n) ∧
      (∀ {z : EuclideanSpace ℂ (Fin n)}, z ∈ unitBall n →
        Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) ∧
      (∀ (m : ℕ) {z : EuclideanSpace ℂ (Fin n)}, z ∈ unitBall n →
        Tendsto (fun k ↦ (radialDeriv^[m] (u k)) z) atTop (𝓝 ((radialDeriv^[m] f) z))) := by
  have hpt_cauchy : ∀ z ∈ unitBall n, CauchySeq (fun k ↦ u k z) := fun z hz ↦ by
    set R : ℝ := (1 + ‖z‖) / 2
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hu_unif (R := R) (by dsimp [R]; linarith [norm_nonneg z])
      (by dsimp [R]; linarith [mem_unitBall_iff.mp hz]) ε hε
    exact ⟨N, fun j hj k hk ↦ by
      rw [dist_eq_norm]; exact hN j hj k hk z (mem_closedBall_zero_iff.mpr (by
        dsimp [R]; linarith [mem_unitBall_iff.mp hz]))⟩
  choose f_ball hf_ball using fun z (hz : z ∈ unitBall n) ↦
    cauchySeq_tendsto_of_complete (hpt_cauchy z hz)
  classical
  let f : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ if hz : z ∈ unitBall n then f_ball z hz else 0
  have hf_tendsto : ∀ {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n),
      Tendsto (fun k ↦ u k z) atTop (𝓝 (f z)) := fun hz ↦ by
    change Tendsto (fun k ↦ u k _) atTop (𝓝 (if h : _ ∈ unitBall n then f_ball _ h else 0))
    split_ifs; exact hf_ball _ hz
  have hunif : ∀ {R : ℝ}, 0 < R → R < 1 →
      TendstoUniformlyOn u f atTop (closedBall (0 : EuclideanSpace ℂ (Fin n)) R) := by
    intro R hR0 hR1; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hu_unif hR0 hR1 (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk z hz ↦ ?_⟩
    have hzB : z ∈ unitBall n := mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR1)
    have hle_half : ‖u k z - f z‖ ≤ ε / 2 :=
      le_of_tendsto ((tendsto_const_nhds.sub (hf_tendsto hzB)).norm)
        (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ (hN k hk m hm z hz).le⟩)
    rw [dist_eq_norm, norm_sub_rev]; linarith
  have hf_cont : ContinuousOn f (unitBall n) := fun z hz ↦ by
    set R : ℝ := (1 + ‖z‖) / 2
    have hR0 : 0 < R := by dsimp [R]; linarith [norm_nonneg z]
    have hR1 : R < 1 := by dsimp [R]; linarith [mem_unitBall_iff.mp hz]
    have hcont_cb : ContinuousOn f (closedBall (0 : EuclideanSpace ℂ (Fin n)) R) :=
      (hunif hR0 hR1).continuousOn (Filter.Eventually.of_forall fun k ↦
        (hu_diff k).continuousOn.mono fun w hw ↦
          mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hR1)).frequently
    have hnhds : closedBall (0 : EuclideanSpace ℂ (Fin n)) R ∈ 𝓝 z :=
      mem_nhds_iff.mpr ⟨ball (0 : EuclideanSpace ℂ (Fin n)) R, ball_subset_closedBall, isOpen_ball,
        by rw [mem_ball_zero_iff]; dsimp [R]; linarith [mem_unitBall_iff.mp hz]⟩
    exact (hcont_cb.continuousAt hnhds).continuousWithinAt
  have hf_diff : DifferentiableOn ℂ f (unitBall n) := by
    let : LocallyCompactSpace (unitBall n) := (isOpen_unitBall n).locallyCompactSpace
    let U : ℕ → C(unitBall n, ℂ) := fun k ↦
      ⟨fun z ↦ u k z, (hu_diff k).continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2⟩
    let F : C(unitBall n, ℂ) :=
      ⟨fun z ↦ f z, hf_cont.comp_continuous continuous_subtype_val fun z ↦ z.2⟩
    have hU_mem : ∀ k, U k ∈ holomorphicFunctionsOn (EuclideanSpace ℂ (Fin n)) (unitBall n) :=
      fun k ↦ mem_holomorphicFunctionsOn_iff.mpr ⟨u k, hu_diff k, fun _ ↦ rfl⟩
    have hU_lim : Tendsto U atTop (𝓝 F) := by
      rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
        Metric.tendstoLocallyUniformly_iff]
      intro ε hε z
      set R : ℝ := (1 + ‖z.1‖) / 2
      have hR0 : 0 < R := by dsimp [R]; linarith [norm_nonneg z.1]
      have hR1 : R < 1 := by dsimp [R]; linarith [mem_unitBall_iff.mp z.2]
      refine ⟨((↑) : unitBall n → EuclideanSpace ℂ (Fin n)) ⁻¹'
          closedBall (0 : EuclideanSpace ℂ (Fin n)) R, ?_, ?_⟩
      · exact continuous_subtype_val.continuousAt (mem_nhds_iff.mpr
          ⟨ball (0 : EuclideanSpace ℂ (Fin n)) R, ball_subset_closedBall, isOpen_ball,
            by rw [mem_ball_zero_iff]; dsimp [R]; linarith [mem_unitBall_iff.mp z.2]⟩)
      · exact (Metric.tendstoUniformlyOn_iff.mp (hunif hR0 hR1) ε hε).mono
          fun k hk w hw ↦ hk w.1 hw
    have hF_mem : F ∈ holomorphicFunctionsOn (EuclideanSpace ℂ (Fin n)) (unitBall n) :=
      (HolomorphicFunctionsOn.isClosed_holomorphicFunctionsOn
        (isOpen_unitBall n)).mem_of_tendsto hU_lim (Filter.Eventually.of_forall hU_mem)
    obtain ⟨g, hg_diff, hg_eq⟩ := mem_holomorphicFunctionsOn_iff.mp hF_mem
    exact hg_diff.congr fun z hz ↦ (hg_eq ⟨z, hz⟩).symm
  exact ⟨f, hf_diff, fun {z} hz ↦ hf_tendsto hz,
    fun m {z} hz ↦ tendsto_iterate_radialDeriv_of_tendstoUniformlyOn m hu_diff hf_diff
      (fun {R} hR0 hR1 ↦ hunif hR0 hR1) hz⟩

private lemma exists_memRadialWeighted_tendsto_of_cauchy {n m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ}
    {u : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} {d : ℕ → ℕ → ℝ} {M : ℝ}
    (hd_cauchy : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, d j k < ε)
    (hu_mem : ∀ k, MemRadialWeighted m μ (u k))
    (hu_unif : ∀ {R : ℝ}, 0 < R → R < 1 → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R, ‖u j z - u k z‖ < ε)
    (hu_bdd : ∀ k, radialWeightedSeminorm m μ (u k) ≤ M)
    (hu_diff_bdd : ∀ j k, radialWeightedSeminorm m μ (u j - u k) ≤ d j k) :
    ∃ f : EuclideanSpace ℂ (Fin n) → ℂ, MemRadialWeighted m μ f ∧
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ k ≥ N, radialWeightedSeminorm m μ (u k - f) < ε := by
  have hu_diff : ∀ k, DifferentiableOn ℂ (u k) (unitBall n) := fun k ↦ (hu_mem k).1
  obtain ⟨f, hf_diff, hf_tendsto, hiter_tendsto⟩ :=
    exists_differentiableOn_tendsto_of_compact_bound hu_diff hu_unif
  have hsub_mem : ∀ j k, MemRadialWeighted m μ (u j - u k) := fun j k ↦ by
    rw [sub_eq_add_neg]; exact memRadialWeighted_add hm (hu_mem j)
      (by simpa [neg_one_smul] using memRadialWeighted_smul (-1 : ℂ) (hu_mem k))
  have hf_mem : MemRadialWeighted m μ f := ⟨hf_diff, ⟨max M 0, by
    rintro _ ⟨z, hz, rfl⟩
    refine le_of_tendsto (tendsto_const_nhds.mul (hiter_tendsto m hz).norm)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hpt : μ ‖z‖ * ‖(radialDeriv^[m] (u k)) z‖ ≤ radialWeightedSeminorm m μ (u k) := by
      rw [radialWeightedSeminorm]
      linarith [le_csSup (hu_mem k).2 ⟨z, hz, rfl⟩, norm_nonneg (u k 0)]
    exact hpt.trans ((hu_bdd k).trans (le_max_left M 0))⟩⟩
  refine ⟨f, hf_mem, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hd_cauchy (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [radialWeightedSeminorm]
  have h0_le : ‖(u k - f) 0‖ ≤ ε / 3 := by
    refine le_of_tendsto (((tendsto_const_nhds (x := u k 0)).sub
        (hf_tendsto (zero_mem_unitBall n))).norm) (Filter.eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩)
    have hle0 : ‖(u k - u j) 0‖ ≤ radialWeightedSeminorm m μ (u k - u j) := by
      rw [radialWeightedSeminorm]
      linarith [le_csSup (hsub_mem k j).2 (zero_mem_radial_image hm μ (u k - u j))]
    exact hle0.trans ((hu_diff_bdd k j).trans (hN k hk j hj).le)
  have hsup_le : sSup ((fun z ↦ μ ‖z‖ * ‖(radialDeriv^[m] (u k - f)) z‖) '' unitBall n) ≤
      ε / 3 := by
    refine csSup_le ⟨0, zero_mem_radial_image hm μ (u k - f)⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    change μ ‖z‖ * ‖(radialDeriv^[m] (fun x ↦ u k x - f x)) z‖ ≤ ε / 3
    rw [iterate_radialDeriv_sub (isOpen_unitBall n) (hu_diff k) hf_diff m hz]
    have hlim : Tendsto (fun j ↦ μ ‖z‖ * ‖(radialDeriv^[m] (u k - u j)) z‖) atTop
        (𝓝 (μ ‖z‖ * ‖(radialDeriv^[m] (u k)) z - (radialDeriv^[m] f) z‖)) := by
      refine tendsto_const_nhds.mul ?_
      simp only [show ∀ j, (radialDeriv^[m] (u k - u j)) z =
          (radialDeriv^[m] (u k)) z - (radialDeriv^[m] (u j)) z from
        fun j ↦ iterate_radialDeriv_sub (isOpen_unitBall n) (hu_diff k) (hu_diff j) m hz]
      exact (tendsto_const_nhds.sub (hiter_tendsto m hz)).norm
    refine le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩)
    have hpt : μ ‖z‖ * ‖(radialDeriv^[m] (u k - u j)) z‖ ≤
        radialWeightedSeminorm m μ (u k - u j) := by
      rw [radialWeightedSeminorm]
      linarith [le_csSup (hsub_mem k j).2 ⟨z, hz, rfl⟩, norm_nonneg ((u k - u j) 0)]
    exact hpt.trans ((hu_diff_bdd k j).trans (hN k hk j hj).le)
  linarith

private lemma bddAbove_range_norm_of_cauchySeq {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} (hu : CauchySeq u) : ∃ M : ℝ, ∀ k : ℕ, ‖u k‖ ≤ M := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun i ↦ ‖u i‖)
  refine ⟨max M₀ (‖u N‖ + 1), fun k ↦ ?_⟩
  by_cases hk : k ≤ N
  · exact (Finset.le_sup' (fun i ↦ ‖u i‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
  · push Not at hk
    have h1 := hN k hk.le N le_rfl; rw [dist_eq_norm] at h1
    exact ((norm_le_insert' (u k) (u N)).trans (by linarith)).trans (le_max_right _ _)

private lemma completeSpace_of_radialWeighted {n m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ}
    {E : Type*} [NormedAddCommGroup E] [CoeFun E (fun _ ↦ EuclideanSpace ℂ (Fin n) → ℂ)]
    (h_mem : ∀ x : E, MemRadialWeighted m μ x)
    (h_norm : ∀ x : E, ‖x‖ = radialWeightedSeminorm m μ x)
    (h_sub : ∀ (x y : E) (z : EuclideanSpace ℂ (Fin n)), (x - y) z = x z - y z)
    (mk : ∀ f : EuclideanSpace ℂ (Fin n) → ℂ, MemRadialWeighted m μ f → E)
    (h_mk : ∀ f hf {z : EuclideanSpace ℂ (Fin n)}, z ∈ unitBall n → mk f hf z = f z)
    (h_compact : ∀ {R : ℝ}, 0 < R → R < 1 → ∃ C > (0 : ℝ), ∀ (x : E)
      {z : EuclideanSpace ℂ (Fin n)},
      z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R → ‖x z‖ ≤ C * ‖x‖) :
    CompleteSpace E := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_unif : ∀ {R : ℝ}, 0 < R → R < 1 → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R, ‖u j z - u k z‖ < ε := by
    intro R hR0 hR1 ε hε
    obtain ⟨C, hC_pos, hC⟩ := h_compact hR0 hR1
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun j hj k hk z hz ↦ ?_⟩
    have hlt : ‖u j - u k‖ < ε / C := by simpa [dist_eq_norm] using hN j hj k hk
    rw [← h_sub]
    calc ‖(u j - u k) z‖ ≤ C * ‖u j - u k‖ := hC (u j - u k) hz
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  obtain ⟨M, hM⟩ := bddAbove_range_norm_of_cauchySeq hu
  obtain ⟨f, hf_mem, hf_lim⟩ := exists_memRadialWeighted_tendsto_of_cauchy hm (μ := μ)
    (u := fun k ↦ (u k : EuclideanSpace ℂ (Fin n) → ℂ)) (d := fun j k ↦ dist (u j) (u k)) (M := M)
    (fun ε hε ↦ Metric.cauchySeq_iff.mp hu ε hε) (fun k ↦ h_mem (u k)) hu_unif
    (fun k ↦ (h_norm (u k)).symm.trans_le (hM k)) (fun j k ↦ by
      rw [dist_eq_norm, h_norm]
      exact (radialWeightedSeminorm_congr fun w _ ↦ (h_sub (u j) (u k) w).symm).le)
  refine ⟨mk f hf_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hf_lim ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, h_norm]
  refine (radialWeightedSeminorm_congr fun w hw ↦ ?_).trans_lt (hN k hk)
  change (u k - mk f hf_mem) w = u k w - f w
  rw [h_sub, h_mk f hf_mem hw]

namespace BlochTypeSpace

variable {n : ℕ} {μ : ℝ → ℝ}

instance instCompleteSpace [Fact (IsRadialWeight μ)] : CompleteSpace (BlochTypeSpace n μ) :=
  completeSpace_of_radialWeighted (m := 1) (μ := μ) le_rfl
    (fun x ↦ x.mem)
    (fun x ↦ by
      rw [norm_def, blochTypeSeminorm_def, radialWeightedSeminorm]
      simp only [Function.iterate_one]; rfl)
    (fun x y z ↦ sub_apply x y z)
    (fun f hf ↦ of f (by
      simpa only [MemBlochType, MemRadialWeighted, Function.iterate_one] using hf))
    (fun f hf {z} hz ↦ of_apply_of_mem f _ hz)
    (fun {R} _ hR1 ↦ norm_apply_le_of_blochTypeSpace (isCompact_closedBall 0 R)
      (fun _ hz ↦ mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR1)))

/-- Completeness of `BlochTypeSpace n μ` whenever `IsRadialWeight μ`. -/
theorem completeSpace_of_isRadialWeight (hμ : IsRadialWeight μ) :
    @CompleteSpace (BlochTypeSpace n μ) (@instNormedAddCommGroup n μ ⟨hμ⟩).toUniformSpace :=
  @instCompleteSpace n μ ⟨hμ⟩

end BlochTypeSpace

/-- The Zygmund-type Banach space $\mathcal{Z}_\mu(\mathbb{B}_n)$ of holomorphic functions on
`unitBall n` with bounded $\mu$-weighted second-order radial derivative on `unitBall n`. -/
structure ZygmundTypeSpace (n : ℕ) (μ : ℝ → ℝ) where
  /-- The underlying holomorphic function on `unitBall n`. -/
  toHolomorphic : holomorphicFunctionsOn (EuclideanSpace ℂ (Fin n)) (unitBall n)
  /-- Membership of the canonical extension in the $\mu$-Zygmund class. -/
  mem : MemZygmundType μ (HolomorphicFunctionsOn.extend toHolomorphic)

namespace ZygmundTypeSpace

variable {n : ℕ} {μ : ℝ → ℝ}

noncomputable instance instCoeFun :
    CoeFun (ZygmundTypeSpace n μ) (fun _ ↦ EuclideanSpace ℂ (Fin n) → ℂ) where
  coe f := HolomorphicFunctionsOn.extend f.toHolomorphic

/-- Every element of `ZygmundTypeSpace n μ` is complex differentiable on `unitBall n`. -/
theorem differentiableOn (f : ZygmundTypeSpace n μ) : DifferentiableOn ℂ f (unitBall n) := f.mem.1

/-- Extensionality of `ZygmundTypeSpace n μ` on `unitBall n`. -/
@[ext]
theorem ext {f g : ZygmundTypeSpace n μ} (h : ∀ z ∈ unitBall n, f z = g z) : f = g := by
  have hhol : f.toHolomorphic = g.toHolomorphic := HolomorphicFunctionsOn.ext fun z ↦ by
    simpa [HolomorphicFunctionsOn.extend_apply] using h z.1 z.2
  cases f; cases g; cases hhol; rfl

/-- Construct an element of `ZygmundTypeSpace n μ` from a `MemZygmundType μ` function. -/
noncomputable def of (f : EuclideanSpace ℂ (Fin n) → ℂ) (hf : MemZygmundType μ f) :
    ZygmundTypeSpace n μ where
  toHolomorphic := HolomorphicFunctionsOn.of (unitBall n) f hf.1
  mem := memZygmundType_congr (fun _ hz ↦ by
    rw [HolomorphicFunctionsOn.extend_apply_of_mem _ hz, HolomorphicFunctionsOn.of_apply]) hf

/-- Evaluation of `ZygmundTypeSpace.of f hf` at a point `z ∈ unitBall n`. -/
@[simp]
theorem of_apply_of_mem (f : EuclideanSpace ℂ (Fin n) → ℂ) (hf : MemZygmundType μ f)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) : of f hf z = f z := by
  rw [of, HolomorphicFunctionsOn.extend_apply_of_mem _ hz,
    HolomorphicFunctionsOn.of_apply]

noncomputable instance instZero : Zero (ZygmundTypeSpace n μ) where
  zero := ⟨0, memZygmundType_congr (fun _ _ ↦ by simp) (memZygmundType_zero μ)⟩

noncomputable instance instAdd : Add (ZygmundTypeSpace n μ) where
  add f g := ⟨f.toHolomorphic + g.toHolomorphic,
    memZygmundType_congr (fun _ _ ↦ by simp) (memZygmundType_add f.mem g.mem)⟩

noncomputable instance instNeg : Neg (ZygmundTypeSpace n μ) where
  neg f := ⟨-f.toHolomorphic, memZygmundType_congr (f := -(f : EuclideanSpace ℂ (Fin n) → ℂ))
    (fun x _ ↦ (congrFun (HolomorphicFunctionsOn.extend_neg f.toHolomorphic) x).symm)
    (by have h := memZygmundType_smul (-1 : ℂ) f.mem; rwa [neg_one_smul] at h)⟩

noncomputable instance instSub : Sub (ZygmundTypeSpace n μ) where
  sub f g := ⟨f.toHolomorphic - g.toHolomorphic, memZygmundType_congr
    (f := (f : EuclideanSpace ℂ (Fin n) → ℂ) - (g : EuclideanSpace ℂ (Fin n) → ℂ))
    (fun x _ ↦
      (congrFun (HolomorphicFunctionsOn.extend_sub f.toHolomorphic g.toHolomorphic) x).symm)
    (by
      rw [sub_eq_add_neg]
      refine memZygmundType_add f.mem ?_
      have hg := memZygmundType_smul (-1 : ℂ) g.mem
      rwa [neg_one_smul] at hg)⟩

noncomputable instance instSMul : SMul ℂ (ZygmundTypeSpace n μ) where
  smul c f := ⟨c • f.toHolomorphic,
    memZygmundType_congr (fun _ _ ↦ by simp [HolomorphicFunctionsOn.extend_smul])
      (memZygmundType_smul c f.mem)⟩

@[simp] theorem zero_apply (z : EuclideanSpace ℂ (Fin n)) : (0 : ZygmundTypeSpace n μ) z = 0 :=
  congrFun HolomorphicFunctionsOn.extend_zero z

@[simp] theorem add_apply (f g : ZygmundTypeSpace n μ) (z : EuclideanSpace ℂ (Fin n)) :
    (f + g) z = f z + g z := congrFun (HolomorphicFunctionsOn.extend_add _ _) z

@[simp] theorem neg_apply (f : ZygmundTypeSpace n μ) (z : EuclideanSpace ℂ (Fin n)) :
    (-f) z = -f z := congrFun (HolomorphicFunctionsOn.extend_neg _) z

@[simp] theorem sub_apply (f g : ZygmundTypeSpace n μ) (z : EuclideanSpace ℂ (Fin n)) :
    (f - g) z = f z - g z := congrFun (HolomorphicFunctionsOn.extend_sub _ _) z

@[simp] theorem smul_apply (c : ℂ) (f : ZygmundTypeSpace n μ) (z : EuclideanSpace ℂ (Fin n)) :
    (c • f) z = c * f z := congrFun (HolomorphicFunctionsOn.extend_smul c _) z

noncomputable instance instAddCommGroup : AddCommGroup (ZygmundTypeSpace n μ) where
  add_assoc _ _ _ := ext fun _ _ ↦ by simp [add_assoc]
  zero_add _ := ext fun _ _ ↦ by simp
  add_zero _ := ext fun _ _ ↦ by simp
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ _ ↦ by simp
  add_comm _ _ := ext fun _ _ ↦ by simp [add_comm]
  sub_eq_add_neg _ _ := ext fun _ _ ↦ by simp [sub_eq_add_neg]

noncomputable instance instModule : Module ℂ (ZygmundTypeSpace n μ) where
  one_smul _ := ext fun _ _ ↦ by simp
  mul_smul _ _ _ := ext fun _ _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ _ ↦ by simp
  smul_add _ _ _ := ext fun _ _ ↦ by simp [mul_add]
  add_smul _ _ _ := ext fun _ _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ _ ↦ by simp

noncomputable instance instNorm : Norm (ZygmundTypeSpace n μ) where
  norm f := zygmundTypeSeminorm μ f

/-- Definitional unfolding of the norm on `ZygmundTypeSpace n μ`. -/
theorem norm_def (f : ZygmundTypeSpace n μ) : ‖f‖ = zygmundTypeSeminorm μ f := by
  change zygmundTypeSeminorm μ f = zygmundTypeSeminorm μ f; rfl

/-- Construction of `NormedSpace.Core ℂ (ZygmundTypeSpace n μ)` from `IsRadialWeight μ`. -/
theorem normedSpaceCoreOfIsRadialWeight (hμ : IsRadialWeight μ) :
    NormedSpace.Core ℂ (ZygmundTypeSpace n μ) where
  norm_nonneg f := zygmundTypeSeminorm_nonneg f.mem
  norm_smul c f := by
    rw [norm_def, norm_def, ← zygmundTypeSeminorm_smul c f.mem]
    exact zygmundTypeSeminorm_congr fun z _ ↦ smul_apply c f z
  norm_triangle f g := by
    rw [norm_def, norm_def, norm_def]
    exact (zygmundTypeSeminorm_congr (f := (f + g : ZygmundTypeSpace n μ))
      (g := (f : EuclideanSpace ℂ (Fin n) → ℂ) + g) fun z _ ↦ add_apply f g z).trans_le
      (zygmundTypeSeminorm_add_le f.mem g.mem)
  norm_eq_zero_iff f := ⟨fun hf0 ↦ by
    rw [norm_def] at hf0
    have hR2 : ∀ z ∈ unitBall n, (radialDeriv^[2] f) z = 0 := fun z hz ↦
      norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right
        ((norm_iterate_two_radialDeriv_le_of_memZygmundType f.mem hz).trans_eq hf0)
        (hμ.pos ⟨norm_nonneg z, mem_unitBall_iff.mp hz⟩))
    refine ext fun z hz ↦ ?_
    rw [zero_apply]
    exact eqOn_zero_of_radialDeriv_eqOn_zero f.differentiableOn
      (norm_le_zero_iff.mp ((norm_at_zero_le_zygmundTypeSeminorm f.mem).trans_eq hf0))
      (eqOn_zero_of_radialDeriv_eqOn_zero
        (differentiableOn_radialDeriv (isOpen_unitBall n) f.differentiableOn)
        (radialDeriv_at_zero f) hR2) z hz, by
    rintro rfl; rw [norm_def, ← zygmundTypeSeminorm_zero (n := n) μ]
    exact zygmundTypeSeminorm_congr fun z _ ↦ zero_apply z⟩

noncomputable instance instNormedAddCommGroup [Fact (IsRadialWeight μ)] :
    NormedAddCommGroup (ZygmundTypeSpace n μ) :=
  NormedAddCommGroup.ofCore (normedSpaceCoreOfIsRadialWeight Fact.out)

noncomputable instance instNormedSpace [Fact (IsRadialWeight μ)] :
    NormedSpace ℂ (ZygmundTypeSpace n μ) :=
  NormedSpace.ofCore (normedSpaceCoreOfIsRadialWeight Fact.out)

end ZygmundTypeSpace

/-- **Uniform local growth bounds on compact subsets for `ZygmundTypeSpace`**: for any radial
weight `μ` and any compact subset `K ⊆ unitBall n`, there exists `C > 0` such that
`‖f z‖ ≤ C * ‖f‖` and `‖radialDeriv f z‖ ≤ C * ‖f‖` for all `f : ZygmundTypeSpace n μ` and
all `z ∈ K`. -/
theorem norm_apply_le_of_zygmundTypeSpace {n : ℕ} {μ : ℝ → ℝ} [Fact (IsRadialWeight μ)]
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K) (hK_sub : K ⊆ unitBall n) :
    ∃ C > (0 : ℝ), ∀ (f : ZygmundTypeSpace n μ) {z : EuclideanSpace ℂ (Fin n)},
      z ∈ K → ‖f z‖ ≤ C * ‖f‖ ∧ ‖radialDeriv f z‖ ≤ C * ‖f‖ := by
  by_cases hKne : K.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    obtain ⟨m₀, hm₀_pos, hm₀⟩ :=
      (Fact.out : IsRadialWeight μ).exists_pos_le_on_Icc (mem_unitBall_iff.mp (hK_sub hz₀))
    refine ⟨1 + m₀⁻¹, by positivity, fun f z hz ↦ ?_⟩
    have hz₀_lt : ‖z₀‖ < 1 := mem_unitBall_iff.mp (hK_sub hz₀)
    have hR2f : ∀ y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) ‖z₀‖,
        ‖radialDeriv (radialDeriv f) y‖ ≤ m₀⁻¹ * ‖f‖ := fun y hy ↦ by
      have hy_mem : y ∈ unitBall n :=
        mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hz₀_lt)
      have hmul : m₀ * ‖(radialDeriv^[2] f) y‖ ≤ ‖f‖ :=
        (mul_le_mul_of_nonneg_right
          (hm₀ _ ⟨norm_nonneg y, mem_closedBall_zero_iff.mp hy⟩) (norm_nonneg _)).trans
          (norm_iterate_two_radialDeriv_le_of_memZygmundType f.mem hy_mem)
      rw [← le_div_iff₀' hm₀_pos] at hmul
      change ‖(radialDeriv^[2] f) y‖ ≤ m₀⁻¹ * ‖f‖; simpa [div_eq_inv_mul] using hmul
    have hRf_ball : ∀ y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) ‖z₀‖,
        ‖radialDeriv f y‖ ≤ m₀⁻¹ * ‖f‖ := fun y hy ↦ by
      have h1 := norm_le_of_radialDeriv_le_on_closedBall
        (differentiableOn_radialDeriv (isOpen_unitBall n) f.differentiableOn) hz₀_lt hR2f y hy
      rwa [radialDeriv_at_zero, norm_zero, zero_add] at h1
    have hbd := norm_le_of_radialDeriv_le_on_closedBall f.differentiableOn hz₀_lt hRf_ball
      z (mem_closedBall_zero_iff.mpr (hmax hz))
    have h1 := hRf_ball z (mem_closedBall_zero_iff.mpr (hmax hz))
    have hf0 : ‖f 0‖ ≤ ‖f‖ := norm_at_zero_le_zygmundTypeSeminorm f.mem
    have hf_nn : 0 ≤ ‖f‖ := norm_nonneg f
    exact ⟨by linarith, by nlinarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, zero_lt_one, fun _ _ hz ↦ False.elim (by simp [hKne] at hz)⟩

namespace ZygmundTypeSpace

variable {n : ℕ} {μ : ℝ → ℝ}

instance instCompleteSpace [Fact (IsRadialWeight μ)] : CompleteSpace (ZygmundTypeSpace n μ) :=
  completeSpace_of_radialWeighted (m := 2) (μ := μ) (by decide : 1 ≤ 2)
    (fun x ↦ x.mem)
    (fun x ↦ by rw [norm_def, zygmundTypeSeminorm_def, radialWeightedSeminorm]; rfl)
    (fun x y z ↦ sub_apply x y z)
    (fun f hf ↦ of f hf)
    (fun f hf {z} hz ↦ of_apply_of_mem f hf hz)
    (fun {R} _ hR1 ↦
      let h := norm_apply_le_of_zygmundTypeSpace (n := n) (μ := μ) (isCompact_closedBall 0 R)
        (fun _ hz ↦ mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR1))
      ⟨_, h.choose_spec.1, fun x {z} hz ↦ (h.choose_spec.2 x hz).1⟩)

/-- Completeness of `ZygmundTypeSpace n μ` whenever `IsRadialWeight μ`. -/
theorem completeSpace_of_isRadialWeight (hμ : IsRadialWeight μ) :
    @CompleteSpace (ZygmundTypeSpace n μ) (@instNormedAddCommGroup n μ ⟨hμ⟩).toUniformSpace :=
  @instCompleteSpace n μ ⟨hμ⟩

end ZygmundTypeSpace

end BanachSpaces

/-! ### Non-Vacuity Example on `EuclideanSpace ℂ (Fin 2)` -/

section Examples

example :
    let f₀ : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ 1 + z 0
    ∃ (hfB : MemBlochType (alphaBlochWeight 1) f₀)
      (hfZ : MemZygmundType (alphaBlochWeight 1) f₀),
      BlochTypeSpace.of f₀ hfB ≠ 0 ∧
      1 ≤ ‖BlochTypeSpace.of f₀ hfB‖ ∧ ‖BlochTypeSpace.of f₀ hfB‖ ≤ 2 ∧
      ZygmundTypeSpace.of f₀ hfZ ≠ 0 ∧
      1 ≤ ‖ZygmundTypeSpace.of f₀ hfZ‖ ∧ ‖ZygmundTypeSpace.of f₀ hfZ‖ ≤ 2 := by
  let f₀ : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ 1 + z 0
  have hproj_diff : Differentiable ℂ (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable
  have hf₀_diff : DifferentiableOn ℂ f₀ (unitBall 2) :=
    ((differentiable_const (1 : ℂ)).fun_add hproj_diff).differentiableOn
  have hcoord : ∀ z : EuclideanSpace ℂ (Fin 2),
      radialDeriv (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) z = z 0 := fun z ↦ by
    have hmon := radialDeriv_monomial ![1, 0] z
    rw [show (fun w : EuclideanSpace ℂ (Fin 2) ↦ ∏ j : Fin 2, w j ^ (![1, 0] j)) =
        fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0 from funext fun w ↦ by simp [Fin.prod_univ_two]]
      at hmon
    simpa [Fin.sum_univ_two, Fin.prod_univ_two] using hmon
  have hrad1 : ∀ z : EuclideanSpace ℂ (Fin 2), radialDeriv f₀ z = z 0 := fun z ↦ by
    rw [show f₀ = fun w : EuclideanSpace ℂ (Fin 2) ↦ (1 : ℂ) + w 0 from rfl,
      radialDeriv_add (differentiableAt_const 1) hproj_diff.differentiableAt,
      radialDeriv_const 1 z, zero_add, hcoord z]
  have hrad2 : ∀ z : EuclideanSpace ℂ (Fin 2), (radialDeriv^[2] f₀) z = z 0 := fun z ↦ by
    rw [Function.iterate_succ_apply, show radialDeriv f₀ = fun w ↦ w 0 from funext hrad1]
    exact hcoord z
  have hpt_bound : ∀ z ∈ unitBall 2, alphaBlochWeight 1 ‖z‖ * ‖z 0‖ ≤ 1 := fun z hz ↦ by
    rw [alphaBlochWeight_apply, Real.rpow_one]
    have hz0 : ‖z 0‖ ≤ 1 :=
      ((PiLp.norm_apply_le z (0 : Fin 2)).trans_lt (mem_unitBall_iff.mp hz)).le
    have hw_le : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    have hw_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_unitBall_iff.mp hz]
    nlinarith [norm_nonneg (z 0)]
  have hfB : MemBlochType (alphaBlochWeight 1) f₀ :=
    ⟨hf₀_diff, ⟨1, by rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [hrad1 z]; exact hpt_bound z hz⟩⟩
  have hfZ : MemZygmundType (alphaBlochWeight 1) f₀ :=
    ⟨hf₀_diff, ⟨1, by rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [hrad2 z]; exact hpt_bound z hz⟩⟩
  refine ⟨hfB, hfZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have hv := congrArg (fun g : BlochTypeSpace 2 (alphaBlochWeight 1) ↦ g 0) h0
    rw [BlochTypeSpace.of_apply_of_mem f₀ hfB (zero_mem_unitBall 2),
      BlochTypeSpace.zero_apply] at hv; simp [f₀] at hv
  · have h0 := norm_at_zero_le_blochTypeSeminorm (BlochTypeSpace.of f₀ hfB).mem
    rw [← BlochTypeSpace.norm_def,
      BlochTypeSpace.of_apply_of_mem f₀ hfB (zero_mem_unitBall 2)] at h0
    simpa [f₀] using h0
  · rw [BlochTypeSpace.norm_def, blochTypeSeminorm_def,
      BlochTypeSpace.of_apply_of_mem f₀ hfB (zero_mem_unitBall 2)]
    have hf0_norm : ‖f₀ 0‖ = 1 := by simp [f₀]
    have hsup : sSup ((fun z ↦ alphaBlochWeight 1 ‖z‖ *
        ‖radialDeriv (BlochTypeSpace.of f₀ hfB) z‖) '' unitBall 2) ≤ 1 := by
      refine csSup_le ⟨0, by simpa only [Function.iterate_one] using
        zero_mem_radial_image le_rfl (alphaBlochWeight 1) (BlochTypeSpace.of f₀ hfB)⟩ ?_
      rintro _ ⟨z, hz, rfl⟩; dsimp only
      rw [radialDeriv_congr (isOpen_unitBall 2)
        (fun w hw ↦ BlochTypeSpace.of_apply_of_mem f₀ hfB hw) hz, hrad1 z]; exact hpt_bound z hz
    linarith
  · intro h0; have hv := congrArg (fun g : ZygmundTypeSpace 2 (alphaBlochWeight 1) ↦ g 0) h0
    rw [ZygmundTypeSpace.of_apply_of_mem f₀ hfZ (zero_mem_unitBall 2),
      ZygmundTypeSpace.zero_apply] at hv; simp [f₀] at hv
  · have h0 := norm_at_zero_le_zygmundTypeSeminorm (ZygmundTypeSpace.of f₀ hfZ).mem
    rw [← ZygmundTypeSpace.norm_def,
      ZygmundTypeSpace.of_apply_of_mem f₀ hfZ (zero_mem_unitBall 2)] at h0
    simpa [f₀] using h0
  · rw [ZygmundTypeSpace.norm_def, zygmundTypeSeminorm_def,
      ZygmundTypeSpace.of_apply_of_mem f₀ hfZ (zero_mem_unitBall 2)]
    have hf0_norm : ‖f₀ 0‖ = 1 := by simp [f₀]
    have hsup : sSup ((fun z ↦ alphaBlochWeight 1 ‖z‖ *
        ‖(radialDeriv^[2] (ZygmundTypeSpace.of f₀ hfZ)) z‖) '' unitBall 2) ≤ 1 := by
      refine csSup_le ⟨0, zero_mem_radial_image (by decide : 1 ≤ 2) (alphaBlochWeight 1) _⟩ ?_
      rintro _ ⟨z, hz, rfl⟩; dsimp only
      rw [iterate_radialDeriv_congr (isOpen_unitBall 2)
        (fun w hw ↦ ZygmundTypeSpace.of_apply_of_mem f₀ hfZ hw) 2 hz, hrad2 z]
      exact hpt_bound z hz
    linarith

end Examples

end PaperLib.Complex

