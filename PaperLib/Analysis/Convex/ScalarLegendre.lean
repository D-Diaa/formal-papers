module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# One-Dimensional Convex Functions of Legendre Type and Legendre Generators

This module develops one-dimensional convex functions of Legendre type on $\mathbb{R}$ and
Legendre-type divergence generators on $(0, \infty) \subseteq \mathrm{dom}(\phi) \subseteq
[0, \infty)$:

1. **Effective domain, boundary endpoints, and asymptotic slopes**: `Convex.scalarEffectiveDomain`,
   `Convex.domainInf`, `Convex.domainSup`, `Convex.asymptoticSlopeLeft`, and
   `Convex.asymptoticSlopeRight`, together with the scalar Legendre–Fenchel conjugate
   `Convex.scalarFenchelConjugate`.
2. **Functions of Legendre type**: `Convex.IsScalarLegendreType` characterizing proper, lower
   semicontinuous convex functions $\phi \colon \mathbb{R} \to (-\infty, +\infty]$ that are
   strictly convex on $\mathrm{dom}(\phi)$, differentiable on
   $\mathrm{int}(\mathrm{dom}(\phi))$, and essentially smooth at every finite
   domain boundary endpoint.
3. **One-dimensional Legendre duality**: characterization of
   $\mathrm{int}(\mathrm{dom}(\phi^*)) = (\alpha_\phi, \beta_\phi)$, proof that
   $\phi^*$ is of Legendre type, continuity, strict monotonicity, and mutual invertibility of
   $\phi' \colon (a_\phi, b_\phi) \to (\alpha_\phi, \beta_\phi)$ and
   $(\phi^*)' \colon (\alpha_\phi, \beta_\phi) \to (a_\phi, b_\phi)$, and the Fenchel–Young
   equality characterization.
4. **Legendre-type generators**: `Convex.IsLegendreGenerator` specializing Legendre-type
   functions to $(0, \infty) \subseteq \mathrm{dom}(\phi) \subseteq [0, \infty)$ with
   $\phi(1) = \phi'(1) = 0$, proving nonnegativity $\phi \ge 0$, unique zero at $1$, and
   $\mathrm{int}(\mathrm{dom}(\phi^*)) = (-\infty, \beta_\phi)$.

## Main declarations

- `Convex.scalarFenchelConjugate`, `Convex.scalarEffectiveDomain`, `Convex.domainInf`,
  `Convex.domainSup`, `Convex.asymptoticSlopeLeft`, `Convex.asymptoticSlopeRight`.
- `Convex.IsScalarLegendreType`, `Convex.IsScalarLegendreType.strictMonoOn_deriv`,
  `Convex.IsScalarLegendreType.continuousOn_deriv`,
  `Convex.IsScalarLegendreType.interior_effectiveDomain_conjugate`,
  `Convex.IsScalarLegendreType.conjugate`,
  `Convex.IsScalarLegendreType.deriv_conjugate_deriv`,
  `Convex.IsScalarLegendreType.deriv_deriv_conjugate`,
  `Convex.IsScalarLegendreType.fenchelYoung_eq_iff`.
- `Convex.IsLegendreGenerator`, `Convex.IsLegendreGenerator.nonneg`,
  `Convex.IsLegendreGenerator.eq_zero_iff`,
  `Convex.IsLegendreGenerator.interior_effectiveDomain_eq_Ioi`,
  `Convex.IsLegendreGenerator.interior_effectiveDomain_conjugate_eq`.
-/

public section

open Filter Set
open scoped Topology

namespace Convex

/-! ### Scalar Legendre–Fenchel Conjugate and Domain Invariants -/

/-- The one-dimensional Legendre–Fenchel conjugate
$\phi^*(y) = \sup_{x \in \mathbb{R}} (x y - \phi(x))$ of
$\phi \colon \mathbb{R} \to [-\infty, +\infty]$. -/
noncomputable def scalarFenchelConjugate (φ : ℝ → EReal) (y : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ y

/-- Definitional unfolding lemma for `scalarFenchelConjugate`. -/
lemma scalarFenchelConjugate_def (φ : ℝ → EReal) (y : ℝ) :
    scalarFenchelConjugate φ y = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ y := by
  unfold scalarFenchelConjugate; rfl

/-- Evaluation formula for `scalarFenchelConjugate`. -/
theorem scalarFenchelConjugate_apply (φ : ℝ → EReal) (y : ℝ) :
    scalarFenchelConjugate φ y = ⨆ x : ℝ, (((x * y : ℝ) : EReal) - φ x) := by
  unfold scalarFenchelConjugate
  exact TauCeti.fenchelConjugate_apply (LinearMap.mul ℝ ℝ) φ y

/-- The effective domain $\{x \in \mathbb{R} \mid \phi(x) \ne +\infty\}$ of $\phi$. -/
def scalarEffectiveDomain (φ : ℝ → EReal) : Set ℝ :=
  {x : ℝ | φ x ≠ ⊤}

/-- Membership in `scalarEffectiveDomain φ`. -/
@[simp, grind =]
theorem mem_scalarEffectiveDomain_iff {φ : ℝ → EReal} {x : ℝ} :
    x ∈ scalarEffectiveDomain φ ↔ φ x ≠ ⊤ := by
  unfold scalarEffectiveDomain; rfl

/-- The infimum $a_\phi = \inf \mathrm{dom}(\phi)$ in $[-\infty, +\infty]$. -/
noncomputable def domainInf (φ : ℝ → EReal) : EReal :=
  sInf ((fun x : ℝ ↦ (x : EReal)) '' scalarEffectiveDomain φ)

/-- The supremum $b_\phi = \sup \mathrm{dom}(\phi)$ in $[-\infty, +\infty]$. -/
noncomputable def domainSup (φ : ℝ → EReal) : EReal :=
  sSup ((fun x : ℝ ↦ (x : EReal)) '' scalarEffectiveDomain φ)

/-- The lower asymptotic slope
$\alpha_\phi = \inf_{x \in \mathrm{int}(\mathrm{dom}(\phi))} \phi'(x)$
in $[-\infty, +\infty]$. -/
noncomputable def asymptoticSlopeLeft (φ : ℝ → EReal) : EReal :=
  sInf ((fun x : ℝ ↦ ((deriv (fun t ↦ (φ t).toReal) x : ℝ) : EReal)) ''
    interior (scalarEffectiveDomain φ))

/-- The upper asymptotic slope
$\beta_\phi = \sup_{x \in \mathrm{int}(\mathrm{dom}(\phi))} \phi'(x)$
in $[-\infty, +\infty]$. -/
noncomputable def asymptoticSlopeRight (φ : ℝ → EReal) : EReal :=
  sSup ((fun x : ℝ ↦ ((deriv (fun t ↦ (φ t).toReal) x : ℝ) : EReal)) ''
    interior (scalarEffectiveDomain φ))

/-- Definitional unfolding lemma for `domainInf`. -/
lemma domainInf_def (φ : ℝ → EReal) :
    domainInf φ = sInf ((fun x : ℝ ↦ (x : EReal)) '' scalarEffectiveDomain φ) := by
  unfold domainInf; rfl

/-- Definitional unfolding lemma for `domainSup`. -/
lemma domainSup_def (φ : ℝ → EReal) :
    domainSup φ = sSup ((fun x : ℝ ↦ (x : EReal)) '' scalarEffectiveDomain φ) := by
  unfold domainSup; rfl

/-- Definitional unfolding lemma for `asymptoticSlopeRight`. -/
lemma asymptoticSlopeRight_def (φ : ℝ → EReal) :
    asymptoticSlopeRight φ = sSup ((fun x : ℝ ↦ ((deriv (fun t ↦ (φ t).toReal) x : ℝ) : EReal)) ''
      interior (scalarEffectiveDomain φ)) := by
  unfold asymptoticSlopeRight; rfl

/-- A proper, lower semicontinuous, convex function $\phi \colon \mathbb{R} \to (-\infty, +\infty]$
is of **Legendre type** if $\mathrm{int}(\mathrm{dom}(\phi))$ is nonempty, $\phi$ is
strictly convex on $\mathrm{dom}(\phi)$ and differentiable on
$\mathrm{int}(\mathrm{dom}(\phi))$, and $\phi'(x) \to -\infty$ (resp. $+\infty$) as
$x$ approaches any finite left (resp. right) endpoint of $\mathrm{dom}(\phi)$. -/
structure IsScalarLegendreType (φ : ℝ → EReal) : Prop where
  /-- $\phi$ never takes the value $-\infty$. -/
  ne_bot : ∀ x : ℝ, φ x ≠ ⊥
  /-- $\mathrm{int}(\mathrm{dom}(\phi))$ is nonempty. -/
  nonempty_interior_dom : (interior (scalarEffectiveDomain φ)).Nonempty
  /-- $\phi$ is convex on its effective domain. -/
  convexOn : ConvexOn ℝ (scalarEffectiveDomain φ) (fun x ↦ (φ x).toReal)
  /-- $\phi$ is strictly convex on its effective domain. -/
  strictConvexOn : StrictConvexOn ℝ (scalarEffectiveDomain φ) (fun x ↦ (φ x).toReal)
  /-- $\phi$ is lower semicontinuous on $\mathbb{R}$. -/
  lowerSemicontinuous : LowerSemicontinuous φ
  /-- The real restriction of $\phi$ is differentiable on
  $\mathrm{int}(\mathrm{dom}(\phi))$. -/
  differentiableOn : DifferentiableOn ℝ (fun x ↦ (φ x).toReal) (interior (scalarEffectiveDomain φ))
  /-- Essential smoothness at any finite left endpoint $a_\phi$. -/
  tendsto_deriv_left : ∀ a : ℝ, (a : EReal) = domainInf φ →
    Tendsto (deriv (fun x ↦ (φ x).toReal)) (𝓝[>] a) atBot
  /-- Essential smoothness at any finite right endpoint $b_\phi$. -/
  tendsto_deriv_right : ∀ b : ℝ, (b : EReal) = domainSup φ →
    Tendsto (deriv (fun x ↦ (φ x).toReal)) (𝓝[<] b) atTop

/-! ### Auxiliary 1D Convex & Monotone Interval Lemmas -/

section Helpers

private lemma interior_effectiveDomain_eq_open_interval {φ : ℝ → EReal}
    (hφ : IsScalarLegendreType φ) :
    interior (scalarEffectiveDomain φ) =
      {x : ℝ | domainInf φ < (x : EReal) ∧ (x : EReal) < domainSup φ} := by
  have hconv : Convex ℝ (scalarEffectiveDomain φ) := hφ.convexOn.1
  ext x
  simp only [mem_ofPred_eq, domainInf, domainSup]
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hxm : x - ε / 2 ∈ scalarEffectiveDomain φ :=
      interior_subset (hball (by simp [abs_of_pos hε, half_lt_self hε]))
    have hxp : x + ε / 2 ∈ scalarEffectiveDomain φ :=
      interior_subset (hball (by simp [abs_of_pos hε, half_lt_self hε]))
    refine ⟨?_, ?_⟩
    · calc
        sInf ((fun z : ℝ ↦ (z : EReal)) '' scalarEffectiveDomain φ) ≤ ((x - ε / 2 : ℝ) : EReal) :=
          sInf_le ⟨x - ε / 2, hxm, rfl⟩
        _ < (x : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    · calc
        (x : EReal) < ((x + ε / 2 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
        _ ≤ sSup ((fun z : ℝ ↦ (z : EReal)) '' scalarEffectiveDomain φ) :=
          le_sSup ⟨x + ε / 2, hxp, rfl⟩
  · rintro ⟨hinf, hsup⟩
    have hex1 : ∃ u ∈ scalarEffectiveDomain φ, u < x := by
      by_contra! hall
      have hle : (x : EReal) ≤ sInf ((fun z : ℝ ↦ (z : EReal)) '' scalarEffectiveDomain φ) :=
        le_sInf <| by
          rintro _ ⟨u, hu, rfl⟩
          exact EReal.coe_le_coe_iff.mpr (hall u hu)
      exact not_lt_of_ge hle hinf
    have hex2 : ∃ v ∈ scalarEffectiveDomain φ, x < v := by
      by_contra! hall
      have hge : sSup ((fun z : ℝ ↦ (z : EReal)) '' scalarEffectiveDomain φ) ≤ (x : EReal) :=
        sSup_le <| by
          rintro _ ⟨v, hv, rfl⟩
          exact EReal.coe_le_coe_iff.mpr (hall v hv)
      exact not_lt_of_ge hge hsup
    obtain ⟨u, hu, hux⟩ := hex1
    obtain ⟨v, hv, hxv⟩ := hex2
    have hsub : Ioo u v ⊆ scalarEffectiveDomain φ := by
      intro z hz
      exact hconv.ordConnected.out hu hv ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    exact mem_interior.mpr ⟨Ioo u v, hsub, isOpen_Ioo, ⟨hux, hxv⟩⟩

private lemma differentiableAt_toReal {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ)
    {x : ℝ} (hx : x ∈ interior (scalarEffectiveDomain φ)) :
    DifferentiableAt ℝ (fun t ↦ (φ t).toReal) x :=
  (hφ.differentiableOn x hx).differentiableAt (isOpen_interior.mem_nhds hx)

private lemma isOpen_asymptotic_interval (φ : ℝ → EReal) :
    IsOpen {y : ℝ | asymptoticSlopeLeft φ < (y : EReal) ∧
      (y : EReal) < asymptoticSlopeRight φ} :=
  (isOpen_lt continuous_const continuous_coe_real_ereal).inter
    (isOpen_lt continuous_coe_real_ereal continuous_const)

end Helpers

/-! ### Main Properties of 1D Legendre-Type Functions -/

namespace IsScalarLegendreType

/-- The derivative $\phi'$ is strictly increasing on
$\mathrm{int}(\mathrm{dom}(\phi))$. -/
theorem strictMonoOn_deriv {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ) :
    StrictMonoOn (deriv (fun x ↦ (φ x).toReal)) (interior (scalarEffectiveDomain φ)) := by
  have hsc : StrictConvexOn ℝ (interior (scalarEffectiveDomain φ)) (fun x ↦ (φ x).toReal) :=
    hφ.strictConvexOn.subset interior_subset hφ.convexOn.1.interior
  exact hsc.strictMonoOn_deriv fun x hx ↦ differentiableAt_toReal hφ hx

/-- The derivative $\phi'$ is continuous on $\mathrm{int}(\mathrm{dom}(\phi))$. -/
theorem continuousOn_deriv {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ) :
    ContinuousOn (deriv (fun x ↦ (φ x).toReal)) (interior (scalarEffectiveDomain φ)) := by
  set I := interior (scalarEffectiveDomain φ)
  set g := deriv (fun x ↦ (φ x).toReal)
  have hmono : StrictMonoOn g I := hφ.strictMonoOn_deriv
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hx1 : x - ε / 2 ∈ I :=
    hball (by simp [abs_of_pos hε, half_lt_self hε])
  have hx2 : x + ε / 2 ∈ I :=
    hball (by simp [abs_of_pos hε, half_lt_self hε])
  have hlt1 : x - ε / 2 < x := by linarith
  have hlt2 : x < x + ε / 2 := by linarith
  have hglt1 : g (x - ε / 2) < g x := hmono hx1 hx hlt1
  have hglt2 : g x < g (x + ε / 2) := hmono hx hx2 hlt2
  have hsub_icc : Icc (x - ε / 2) (x + ε / 2) ⊆ I :=
    hφ.convexOn.1.interior.ordConnected.out hx1 hx2
  have hdarb : Icc (g (x - ε / 2)) (g (x + ε / 2)) ⊆ g '' Icc (x - ε / 2) (x + ε / 2) := by
    intro y hy
    exact exists_hasDerivWithinAt_eq_of_ge_of_le (by linarith : x - ε / 2 ≤ x + ε / 2)
      (fun t ht ↦ (differentiableAt_toReal hφ (hsub_icc ht)).hasDerivAt.hasDerivWithinAt)
      hy.1 hy.2
  have hnhds_img : g '' I ∈ 𝓝 (g x) := by
    apply Filter.mem_of_superset (Ioo_mem_nhds hglt1 hglt2)
    exact Ioo_subset_Icc_self.trans (hdarb.trans (image_mono hsub_icc))
  exact (hmono.continuousAt_of_image_mem_nhds (isOpen_interior.mem_nhds hx)
    hnhds_img).continuousWithinAt

/-- The image of $\mathrm{int}(\mathrm{dom}(\phi))$ under $\phi'$ is the open interval
$(\alpha_\phi, \beta_\phi)$. -/
theorem range_deriv_eq {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ) :
    deriv (fun x ↦ (φ x).toReal) '' interior (scalarEffectiveDomain φ) =
      {y : ℝ | asymptoticSlopeLeft φ < (y : EReal) ∧ (y : EReal) < asymptoticSlopeRight φ} := by
  set I := interior (scalarEffectiveDomain φ)
  set g := deriv (fun x ↦ (φ x).toReal)
  have hmono : StrictMonoOn g I := hφ.strictMonoOn_deriv
  have hcont : ContinuousOn g I := hφ.continuousOn_deriv
  ext y
  simp only [mem_image, mem_ofPred_eq, asymptoticSlopeLeft, asymptoticSlopeRight]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hx1 : x - ε / 2 ∈ I :=
      hball (by simp [abs_of_pos hε, half_lt_self hε])
    have hx2 : x + ε / 2 ∈ I :=
      hball (by simp [abs_of_pos hε, half_lt_self hε])
    refine ⟨?_, ?_⟩
    · calc
        sInf ((fun z : ℝ ↦ ((g z : ℝ) : EReal)) '' I) ≤ (g (x - ε / 2) : EReal) :=
          sInf_le ⟨x - ε / 2, hx1, rfl⟩
        _ < (g x : EReal) := EReal.coe_lt_coe_iff.mpr (hmono hx1 hx (by linarith))
    · calc
        (g x : EReal) < (g (x + ε / 2) : EReal) :=
          EReal.coe_lt_coe_iff.mpr (hmono hx hx2 (by linarith))
        _ ≤ sSup ((fun z : ℝ ↦ ((g z : ℝ) : EReal)) '' I) :=
          le_sSup ⟨x + ε / 2, hx2, rfl⟩
  · rintro ⟨hinf, hsup⟩
    have hex1 : ∃ x₁ ∈ I, g x₁ < y := by
      by_contra! hall
      have hle : (y : EReal) ≤ sInf ((fun z : ℝ ↦ ((g z : ℝ) : EReal)) '' I) :=
        le_sInf <| by
          rintro _ ⟨z, hz, rfl⟩
          exact EReal.coe_le_coe_iff.mpr (hall z hz)
      exact not_lt_of_ge hle hinf
    have hex2 : ∃ x₂ ∈ I, y < g x₂ := by
      by_contra! hall
      have hge : sSup ((fun z : ℝ ↦ ((g z : ℝ) : EReal)) '' I) ≤ (y : EReal) :=
        sSup_le <| by
          rintro _ ⟨z, hz, rfl⟩
          exact EReal.coe_le_coe_iff.mpr (hall z hz)
      exact not_lt_of_ge hge hsup
    obtain ⟨x₁, hx₁, hy1⟩ := hex1
    obtain ⟨x₂, hx₂, hy2⟩ := hex2
    have hx12 : x₁ < x₂ := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · linarith
      · have := hmono hx₂ hx₁ hgt
        linarith
    have hsub : Icc x₁ x₂ ⊆ I := hφ.convexOn.1.interior.ordConnected.out hx₁ hx₂
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (le_of_lt hx12) (hcont.mono hsub)
      ⟨le_of_lt hy1, le_of_lt hy2⟩
    exact ⟨x, hsub hx, rfl⟩

/-- Pointwise evaluation of the Fenchel conjugate at $\phi'(x)$ for
$x \in \mathrm{int}(\mathrm{dom}(\phi))$: $\phi^*(\phi'(x)) = x \phi'(x) - \phi(x)$. -/
theorem scalarFenchelConjugate_deriv_eq {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ)
    {x : ℝ} (hx : x ∈ interior (scalarEffectiveDomain φ)) :
    scalarFenchelConjugate φ (deriv (fun t ↦ (φ t).toReal) x) =
      (((x * deriv (fun t ↦ (φ t).toReal) x - (φ x).toReal : ℝ)) : EReal) := by
  have hx_dom : x ∈ scalarEffectiveDomain φ := interior_subset hx
  have hx_top : φ x ≠ ⊤ := hx_dom
  have hx_bot : φ x ≠ ⊥ := hφ.ne_bot x
  have hd : HasDerivAt (fun t ↦ (φ t).toReal) (deriv (fun t ↦ (φ t).toReal) x) x :=
    (differentiableAt_toReal hφ hx).hasDerivAt
  apply le_antisymm
  · apply TauCeti.fenchelConjugate_le
    intro z
    by_cases hz_top : φ z = ⊤
    · simp [hz_top]
    have hz_dom : z ∈ scalarEffectiveDomain φ := hz_top
    have hz_bot : φ z ≠ ⊥ := hφ.ne_bot z
    have hx_eq : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
    have hz_eq : φ z = ((φ z).toReal : EReal) := (EReal.coe_toReal hz_top hz_bot).symm
    rw [LinearMap.mul_apply']
    conv_lhs => rw [hz_eq]
    conv_rhs => rw [hx_eq]
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    simp only [EReal.toReal_coe]
    rcases lt_trichotomy z x with hzx | rfl | hxz
    · have hsl : slope (fun t ↦ (φ t).toReal) z x ≤ deriv (fun t ↦ (φ t).toReal) x :=
        hφ.convexOn.slope_le_deriv hz_dom hx_dom hzx hd.differentiableAt
      rw [slope_def_field] at hsl
      have hpos : 0 < x - z := sub_pos.mpr hzx
      have hmul : (φ x).toReal - (φ z).toReal ≤ deriv (fun t ↦ (φ t).toReal) x * (x - z) :=
        (div_le_iff₀ hpos).mp hsl
      linarith
    · simp
    · have hsl : deriv (fun t ↦ (φ t).toReal) x ≤ slope (fun t ↦ (φ t).toReal) x z :=
        hφ.convexOn.le_slope_of_hasDerivAt hx_dom hz_dom hxz hd
      rw [slope_def_field] at hsl
      have hpos : 0 < z - x := sub_pos.mpr hxz
      have hmul : deriv (fun t ↦ (φ t).toReal) x * (z - x) ≤ (φ z).toReal - (φ x).toReal :=
        (le_div_iff₀ hpos).mp hsl
      linarith
  · have hsub := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) φ x
      (deriv (fun t ↦ (φ t).toReal) x)
    rwa [LinearMap.mul_apply', ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub] at hsub

/-- Every point in $(\alpha_\phi, \beta_\phi)$ belongs to the effective domain of $\phi^*$. -/
theorem mem_effectiveDomain_conjugate_of_mem_asymptotic {φ : ℝ → EReal}
    (hφ : IsScalarLegendreType φ) {y : ℝ}
    (hy : asymptoticSlopeLeft φ < (y : EReal) ∧ (y : EReal) < asymptoticSlopeRight φ) :
    y ∈ scalarEffectiveDomain (scalarFenchelConjugate φ) := by
  have hy_img : y ∈ deriv (fun x ↦ (φ x).toReal) '' interior (scalarEffectiveDomain φ) := by
    rw [hφ.range_deriv_eq]
    exact hy
  obtain ⟨x, hx, rfl⟩ := hy_img
  rw [mem_scalarEffectiveDomain_iff, hφ.scalarFenchelConjugate_deriv_eq hx]
  exact EReal.coe_ne_top _

/-- Outside $[\alpha_\phi, \beta_\phi]$, the Fenchel conjugate $\phi^*$ takes the value
$+\infty$. -/
theorem scalarFenchelConjugate_eq_top_of_not_mem_closure_asymptotic {φ : ℝ → EReal}
    (hφ : IsScalarLegendreType φ) {y : ℝ}
    (hy : (y : EReal) < asymptoticSlopeLeft φ ∨ asymptoticSlopeRight φ < (y : EReal)) :
    scalarFenchelConjugate φ y = ⊤ := by
  set I := interior (scalarEffectiveDomain φ)
  set g := deriv (fun x ↦ (φ x).toReal)
  rcases hy with hlt | hgt
  · obtain ⟨x₀, hx₀⟩ := hφ.nonempty_interior_dom
    have hx₀_dom : x₀ ∈ scalarEffectiveDomain φ := interior_subset hx₀
    have hx₀_top : φ x₀ ≠ ⊤ := hx₀_dom
    have hx₀_bot : φ x₀ ≠ ⊥ := hφ.ne_bot x₀
    have hinf_dom : domainInf φ = ⊥ := by
      by_contra hne
      rcases eq_or_ne (domainInf φ) ⊤ with htop | hne_top
      · have hle : domainInf φ ≤ (x₀ : EReal) := sInf_le ⟨x₀, hx₀_dom, rfl⟩
        rw [htop] at hle
        exact not_lt_of_ge hle (EReal.coe_lt_top x₀)
      · set a := (domainInf φ).toReal
        have ha_eq : (a : EReal) = domainInf φ := EReal.coe_toReal hne_top hne
        have htend := hφ.tendsto_deriv_left a ha_eq
        obtain ⟨x₁, hx₁_nhds, hx₁_lt⟩ :=
          ((tendsto_atBot.mp htend) (y - 1)).exists_mem
        have ha_lt_x₀ : a < x₀ := by
          have hle : domainInf φ ≤ (x₀ : EReal) := sInf_le ⟨x₀, hx₀_dom, rfl⟩
          rw [← ha_eq] at hle
          rcases eq_or_lt_of_le (EReal.coe_le_coe_iff.mp hle) with rfl | hlt'
          · exfalso
            have hmem := (interior_effectiveDomain_eq_open_interval hφ).subset hx₀
            rw [← ha_eq] at hmem
            exact lt_irrefl _ hmem.1
          · exact hlt'
        obtain ⟨δ, hδ, hsub_nhds⟩ := Metric.mem_nhdsWithin_iff.mp hx₁_nhds
        set z := a + min (δ / 2) ((x₀ - a) / 2)
        have hz_gt : a < z := by
          have : 0 < min (δ / 2) ((x₀ - a) / 2) :=
            lt_min (half_pos hδ) (half_pos (sub_pos.mpr ha_lt_x₀))
          linarith
        have hz_lt_x₀ : z < x₀ := by
          have : min (δ / 2) ((x₀ - a) / 2) ≤ (x₀ - a) / 2 := min_le_right _ _
          linarith
        have hz_mem_nhds : z ∈ Metric.ball a δ ∩ Ioi a := by
          refine ⟨?_, hz_gt⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]
          have : min (δ / 2) ((x₀ - a) / 2) ≤ δ / 2 := min_le_left _ _
          linarith
        have hgz : g z ≤ y - 1 := hx₁_lt z (hsub_nhds hz_mem_nhds)
        have hz_int : z ∈ I := by
          dsimp only [I]
          rw [interior_effectiveDomain_eq_open_interval hφ]
          refine ⟨?_, ?_⟩
          · rw [← ha_eq]; exact EReal.coe_lt_coe_iff.mpr hz_gt
          · exact lt_trans (EReal.coe_lt_coe_iff.mpr hz_lt_x₀)
              ((interior_effectiveDomain_eq_open_interval hφ).subset hx₀).2
        have hle_slope : asymptoticSlopeLeft φ ≤ (g z : EReal) := sInf_le ⟨z, hz_int, rfl⟩
        have hy_gt : (y : EReal) ≤ ((y - 1 : ℝ) : EReal) :=
          le_trans (le_of_lt hlt) (le_trans hle_slope (EReal.coe_le_coe_iff.mpr hgz))
        linarith [EReal.coe_le_coe_iff.mp hy_gt]
    have hα_ne_bot : asymptoticSlopeLeft φ ≠ ⊥ := ne_bot_of_gt hlt
    have hα_ne_top : asymptoticSlopeLeft φ ≠ ⊤ := by
      have hle : asymptoticSlopeLeft φ ≤ (g x₀ : EReal) := sInf_le ⟨x₀, hx₀, rfl⟩
      intro htop; rw [htop] at hle; exact not_lt_of_ge hle (EReal.coe_lt_top _)
    set α := (asymptoticSlopeLeft φ).toReal
    have hα_eq : (α : EReal) = asymptoticSlopeLeft φ := EReal.coe_toReal hα_ne_top hα_ne_bot
    have hy_lt_α : y < α := by
      rw [← hα_eq] at hlt
      exact EReal.coe_lt_coe_iff.mp hlt
    have hgap_pos : 0 < α - y := sub_pos.mpr hy_lt_α
    apply top_le_iff.mp
    refine le_of_forall_lt fun (r : EReal) hr ↦ ?_
    rcases eq_or_ne r (⊥ : EReal) with rfl | hne_bot
    · exact bot_lt_iff_ne_bot.mpr
        (TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ) hx₀_dom y)
    have hrc : ((r.toReal : ℝ) : EReal) = r := EReal.coe_toReal (ne_top_of_lt hr) hne_bot
    rw [← hrc]
    set M := r.toReal
    set w := min (x₀ - 1) (x₀ - (M + 1 - (x₀ * y - (φ x₀).toReal)) / (α - y))
    have hw_lt_x₀ : w < x₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hw_int : w ∈ I := by
      dsimp only [I]
      rw [interior_effectiveDomain_eq_open_interval hφ, hinf_dom]
      refine ⟨EReal.bot_lt_coe w, ?_⟩
      exact lt_trans (EReal.coe_lt_coe_iff.mpr hw_lt_x₀)
        ((interior_effectiveDomain_eq_open_interval hφ).subset hx₀).2
    have hw_dom : w ∈ scalarEffectiveDomain φ := interior_subset hw_int
    have hw_top : φ w ≠ ⊤ := hw_dom
    have hw_bot : φ w ≠ ⊥ := hφ.ne_bot w
    have hsub_icc : Icc w x₀ ⊆ I := hφ.convexOn.1.interior.ordConnected.out hw_int hx₀
    obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (φ t).toReal) g hw_lt_x₀
      (fun t ht ↦ (differentiableAt_toReal hφ (hsub_icc ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (differentiableAt_toReal hφ (hsub_icc ⟨le_of_lt ht.1, le_of_lt ht.2⟩)).hasDerivAt)
    have hc_int : c ∈ I := hsub_icc ⟨le_of_lt hc.1, le_of_lt hc.2⟩
    have hα_le_gc : α ≤ g c := by
      have hle : asymptoticSlopeLeft φ ≤ (g c : EReal) := sInf_le ⟨c, hc_int, rfl⟩
      rw [← hα_eq] at hle
      exact EReal.coe_le_coe_iff.mp hle
    have hwx₀_pos : 0 < x₀ - w := sub_pos.mpr hw_lt_x₀
    have hphi_w : (φ x₀).toReal - (φ w).toReal = g c * (x₀ - w) :=
      (div_eq_iff hwx₀_pos.ne').mp hgc.symm
    have hw_bound : w ≤ x₀ - (M + 1 - (x₀ * y - (φ x₀).toReal)) / (α - y) := min_le_right _ _
    have hx₀w_ge : (M + 1 - (x₀ * y - (φ x₀).toReal)) / (α - y) ≤ x₀ - w := by linarith
    have hmul_ge : M + 1 - (x₀ * y - (φ x₀).toReal) ≤ (x₀ - w) * (α - y) :=
      (div_le_iff₀ hgap_pos).mp hx₀w_ge
    have hval : (M : ℝ) < w * y - (φ w).toReal := by nlinarith
    have hsub := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) φ w y
    rw [LinearMap.mul_apply', ← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_sub] at hsub
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hval) hsub
  · obtain ⟨x₀, hx₀⟩ := hφ.nonempty_interior_dom
    have hx₀_dom : x₀ ∈ scalarEffectiveDomain φ := interior_subset hx₀
    have hx₀_top : φ x₀ ≠ ⊤ := hx₀_dom
    have hx₀_bot : φ x₀ ≠ ⊥ := hφ.ne_bot x₀
    have hsup_dom : domainSup φ = ⊤ := by
      by_contra hne
      rcases eq_or_ne (domainSup φ) ⊥ with hbot | hne_bot
      · have hle : (x₀ : EReal) ≤ domainSup φ := le_sSup ⟨x₀, hx₀_dom, rfl⟩
        rw [hbot] at hle
        exact not_lt_of_ge hle (EReal.bot_lt_coe x₀)
      · set b := (domainSup φ).toReal
        have hb_eq : (b : EReal) = domainSup φ := EReal.coe_toReal hne hne_bot
        have htend := hφ.tendsto_deriv_right b hb_eq
        obtain ⟨x₁, hx₁_nhds, hx₁_gt⟩ :=
          ((tendsto_atTop.mp htend) (y + 1)).exists_mem
        have hx₀_lt_b : x₀ < b := by
          have hle : (x₀ : EReal) ≤ domainSup φ := le_sSup ⟨x₀, hx₀_dom, rfl⟩
          rw [← hb_eq] at hle
          rcases eq_or_lt_of_le (EReal.coe_le_coe_iff.mp hle) with rfl | hlt'
          · exfalso
            have hmem := (interior_effectiveDomain_eq_open_interval hφ).subset hx₀
            rw [← hb_eq] at hmem
            exact lt_irrefl _ hmem.2
          · exact hlt'
        obtain ⟨δ, hδ, hsub_nhds⟩ := Metric.mem_nhdsWithin_iff.mp hx₁_nhds
        set z := b - min (δ / 2) ((b - x₀) / 2)
        have hz_lt : z < b := by
          have : 0 < min (δ / 2) ((b - x₀) / 2) :=
            lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx₀_lt_b))
          linarith
        have hx₀_lt_z : x₀ < z := by
          have : min (δ / 2) ((b - x₀) / 2) ≤ (b - x₀) / 2 := min_le_right _ _
          linarith
        have hz_mem_nhds : z ∈ Metric.ball b δ ∩ Iio b := by
          refine ⟨?_, hz_lt⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hz_lt)]
          have : min (δ / 2) ((b - x₀) / 2) ≤ δ / 2 := min_le_left _ _
          linarith
        have hgz : y + 1 ≤ g z := hx₁_gt z (hsub_nhds hz_mem_nhds)
        have hz_int : z ∈ I := by
          dsimp only [I]
          rw [interior_effectiveDomain_eq_open_interval hφ]
          refine ⟨?_, ?_⟩
          · exact lt_trans ((interior_effectiveDomain_eq_open_interval hφ).subset hx₀).1
              (EReal.coe_lt_coe_iff.mpr hx₀_lt_z)
          · rw [← hb_eq]; exact EReal.coe_lt_coe_iff.mpr hz_lt
        have hle_slope : (g z : EReal) ≤ asymptoticSlopeRight φ := le_sSup ⟨z, hz_int, rfl⟩
        have hy_lt : ((y + 1 : ℝ) : EReal) ≤ (y : EReal) :=
          le_trans (EReal.coe_le_coe_iff.mpr hgz) (le_trans hle_slope (le_of_lt hgt))
        linarith [EReal.coe_le_coe_iff.mp hy_lt]
    have hβ_ne_top : asymptoticSlopeRight φ ≠ ⊤ := ne_top_of_lt hgt
    have hβ_ne_bot : asymptoticSlopeRight φ ≠ ⊥ := by
      have hle : (g x₀ : EReal) ≤ asymptoticSlopeRight φ := le_sSup ⟨x₀, hx₀, rfl⟩
      intro hbot; rw [hbot] at hle; exact not_lt_of_ge hle (EReal.bot_lt_coe _)
    set β := (asymptoticSlopeRight φ).toReal
    have hβ_eq : (β : EReal) = asymptoticSlopeRight φ := EReal.coe_toReal hβ_ne_top hβ_ne_bot
    have hβ_lt_y : β < y := by
      rw [← hβ_eq] at hgt
      exact EReal.coe_lt_coe_iff.mp hgt
    have hgap_pos : 0 < y - β := sub_pos.mpr hβ_lt_y
    apply top_le_iff.mp
    refine le_of_forall_lt fun (r : EReal) hr ↦ ?_
    rcases eq_or_ne r (⊥ : EReal) with rfl | hne_bot
    · exact bot_lt_iff_ne_bot.mpr
        (TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ) hx₀_dom y)
    have hrc : ((r.toReal : ℝ) : EReal) = r := EReal.coe_toReal (ne_top_of_lt hr) hne_bot
    rw [← hrc]
    set M := r.toReal
    set w := max (x₀ + 1) (x₀ + (M + 1 - (x₀ * y - (φ x₀).toReal)) / (y - β))
    have hx₀_lt_w : x₀ < w := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hw_int : w ∈ I := by
      dsimp only [I]
      rw [interior_effectiveDomain_eq_open_interval hφ, hsup_dom]
      refine ⟨?_, EReal.coe_lt_top w⟩
      exact lt_trans ((interior_effectiveDomain_eq_open_interval hφ).subset hx₀).1
        (EReal.coe_lt_coe_iff.mpr hx₀_lt_w)
    have hw_dom : w ∈ scalarEffectiveDomain φ := interior_subset hw_int
    have hw_top : φ w ≠ ⊤ := hw_dom
    have hw_bot : φ w ≠ ⊥ := hφ.ne_bot w
    have hsub_icc : Icc x₀ w ⊆ I := hφ.convexOn.1.interior.ordConnected.out hx₀ hw_int
    obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (φ t).toReal) g hx₀_lt_w
      (fun t ht ↦ (differentiableAt_toReal hφ (hsub_icc ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (differentiableAt_toReal hφ (hsub_icc ⟨le_of_lt ht.1, le_of_lt ht.2⟩)).hasDerivAt)
    have hc_int : c ∈ I := hsub_icc ⟨le_of_lt hc.1, le_of_lt hc.2⟩
    have hgc_le_β : g c ≤ β := by
      have hle : (g c : EReal) ≤ asymptoticSlopeRight φ := le_sSup ⟨c, hc_int, rfl⟩
      rw [← hβ_eq] at hle
      exact EReal.coe_le_coe_iff.mp hle
    have hwx₀_pos : 0 < w - x₀ := sub_pos.mpr hx₀_lt_w
    have hphi_w : (φ w).toReal - (φ x₀).toReal = g c * (w - x₀) :=
      (div_eq_iff hwx₀_pos.ne').mp hgc.symm
    have hw_bound : x₀ + (M + 1 - (x₀ * y - (φ x₀).toReal)) / (y - β) ≤ w := le_max_right _ _
    have hwx₀_ge : (M + 1 - (x₀ * y - (φ x₀).toReal)) / (y - β) ≤ w - x₀ := by linarith
    have hmul_ge : M + 1 - (x₀ * y - (φ x₀).toReal) ≤ (w - x₀) * (y - β) :=
      (div_le_iff₀ hgap_pos).mp hwx₀_ge
    have hval : (M : ℝ) < w * y - (φ w).toReal := by nlinarith
    have hsub := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) φ w y
    rw [LinearMap.mul_apply', ← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_sub] at hsub
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hval) hsub

/-- Characterization of the interior of the effective domain of the conjugate:
$\mathrm{int}(\mathrm{dom}(\phi^*)) = (\alpha_\phi, \beta_\phi)$. -/
theorem interior_effectiveDomain_conjugate {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ) :
    interior (scalarEffectiveDomain (scalarFenchelConjugate φ)) =
      {y : ℝ | asymptoticSlopeLeft φ < (y : EReal) ∧ (y : EReal) < asymptoticSlopeRight φ} := by
  set J := {y : ℝ | asymptoticSlopeLeft φ < (y : EReal) ∧ (y : EReal) < asymptoticSlopeRight φ}
  apply le_antisymm
  · intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    have hym : y - ε / 2 ∈ scalarEffectiveDomain (scalarFenchelConjugate φ) :=
      interior_subset (hball (by simp [abs_of_pos hε, half_lt_self hε]))
    have hyp : y + ε / 2 ∈ scalarEffectiveDomain (scalarFenchelConjugate φ) :=
      interior_subset (hball (by simp [abs_of_pos hε, half_lt_self hε]))
    refine ⟨?_, ?_⟩
    · by_contra! hle
      have hlt : ((y - ε / 2 : ℝ) : EReal) < asymptoticSlopeLeft φ :=
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hle
      exact hym (hφ.scalarFenchelConjugate_eq_top_of_not_mem_closure_asymptotic (Or.inl hlt))
    · by_contra! hle
      have hlt : asymptoticSlopeRight φ < ((y + ε / 2 : ℝ) : EReal) :=
        lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr (by linarith))
      exact hyp (hφ.scalarFenchelConjugate_eq_top_of_not_mem_closure_asymptotic (Or.inr hlt))
  · exact interior_maximal
      (fun _ hy ↦ hφ.mem_effectiveDomain_conjugate_of_mem_asymptotic hy)
      (isOpen_asymptotic_interval φ)

/-- Left-inverse derivative witness: $(\phi^*)'$ exists and equals $x$ at $\phi'(x)$ for every
$x \in \mathrm{int}(\mathrm{dom}(\phi))$. -/
theorem hasDerivAt_conjugate_deriv {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ)
    {x : ℝ} (hx : x ∈ interior (scalarEffectiveDomain φ)) :
    HasDerivAt (fun y ↦ (scalarFenchelConjugate φ y).toReal) x
      (deriv (fun t ↦ (φ t).toReal) x) := by
  set g := deriv (fun t ↦ (φ t).toReal)
  set ψ := fun y ↦ (scalarFenchelConjugate φ y).toReal
  set I := interior (scalarEffectiveDomain φ)
  set J := interior (scalarEffectiveDomain (scalarFenchelConjugate φ))
  have hy_mem : g x ∈ J := by
    dsimp only [J]
    rw [hφ.interior_effectiveDomain_conjugate, ← hφ.range_deriv_eq]
    exact ⟨x, hx, rfl⟩
  have hmono_g : StrictMonoOn g I := hφ.strictMonoOn_deriv
  have hx_dom : x ∈ scalarEffectiveDomain φ := interior_subset hx
  have hx_top : φ x ≠ ⊤ := hx_dom
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  set r := min (δ₁ / 2) (ε / 2)
  have hr : 0 < r := lt_min (half_pos hδ₁) (half_pos hε)
  have hr_lt_δ₁ : r < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hxm_int : x - r ∈ I := hball₁ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr]
    exact hr_lt_δ₁)
  have hxp_int : x + r ∈ I := hball₁ (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]
    exact hr_lt_δ₁)
  have hgm : g (x - r) < g x := hmono_g hxm_int hx (by linarith)
  have hgp : g x < g (x + r) := hmono_g hx hxp_int (by linarith)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp isOpen_interior (g x) hy_mem
  set η := min δ₂ (min (g x - g (x - r)) (g (x + r) - g x))
  have hη : 0 < η := lt_min hδ₂ (lt_min (sub_pos.mpr hgm) (sub_pos.mpr hgp))
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Metric.ball (g x) η ∩ {g x}ᶜ,
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hη)) self_mem_nhdsWithin, ?_⟩
  rintro y ⟨hy_ball, hy_ne⟩
  have hy_dist : |y - g x| < η := by simpa [Real.dist_eq] using hy_ball
  have hy_J : y ∈ J := hball₂ (by
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_lt_of_le hy_dist (min_le_left _ _))
  have hy_img : y ∈ g '' I := by
    rw [hφ.range_deriv_eq, ← hφ.interior_effectiveDomain_conjugate]
    exact hy_J
  obtain ⟨z, hz_int, hgz⟩ := hy_img
  have hz_dom : z ∈ scalarEffectiveDomain φ := interior_subset hz_int
  have hz_top : φ z ≠ ⊤ := hz_dom
  have hψ_gx : ψ (g x) = x * g x - (φ x).toReal := by
    dsimp only [ψ]
    rw [hφ.scalarFenchelConjugate_deriv_eq hx, EReal.toReal_coe]
  have hψ_y : ψ y = z * y - (φ z).toReal := by
    dsimp only [ψ]
    rw [← hgz, hφ.scalarFenchelConjugate_deriv_eq hz_int, EReal.toReal_coe]
  have hfy1 : (φ x).toReal + ψ y ≥ x * y := by
    have h1 := TauCeti.le_toReal_add_toReal_fenchelConjugate (LinearMap.mul ℝ ℝ) hx_top
      (interior_subset hy_J)
    rw [LinearMap.mul_apply'] at h1
    dsimp only [ψ]
    rw [scalarFenchelConjugate_def]
    linarith
  have hfy2 : (φ z).toReal + ψ (g x) ≥ z * g x := by
    have h2 := TauCeti.le_toReal_add_toReal_fenchelConjugate (LinearMap.mul ℝ ℝ) hz_top
      (interior_subset hy_mem)
    rw [LinearMap.mul_apply'] at h2
    dsimp only [ψ]
    rw [scalarFenchelConjugate_def]
    linarith
  have hlow : x * (y - g x) ≤ ψ y - ψ (g x) := by linarith
  have hhigh : ψ y - ψ (g x) ≤ z * (y - g x) := by linarith
  have hzx_abs : |z - x| < r := by
    rw [abs_lt]
    constructor
    · by_contra! hle
      have hle' : z ≤ x - r := by linarith
      have : g z ≤ g (x - r) := hmono_g.monotoneOn hz_int hxm_int hle'
      have : g x - η < y := by linarith [(abs_lt.mp hy_dist).1]
      have : η ≤ g x - g (x - r) := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    · by_contra! hle
      have hle' : x + r ≤ z := by linarith
      have : g (x + r) ≤ g z := hmono_g.monotoneOn hxp_int hz_int hle'
      have : y < g x + η := by linarith [(abs_lt.mp hy_dist).2]
      have : η ≤ g (x + r) - g x := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
  have hzx_bounds := abs_lt.mp hzx_abs
  have hr_le_ε : r ≤ ε := le_trans (min_le_right _ _) (half_le_self (le_of_lt hε))
  rw [Real.dist_eq, slope_def_field]
  have hyx_ne : y - g x ≠ 0 := sub_ne_zero.mpr hy_ne
  rcases lt_or_gt_of_ne hyx_ne with hneg | hpos
  · have h1 : z ≤ (ψ y - ψ (g x)) / (y - g x) := (le_div_iff_of_neg hneg).mpr hhigh
    have h2 : (ψ y - ψ (g x)) / (y - g x) ≤ x := (div_le_iff_of_neg hneg).mpr hlow
    have hdiff_lt : |(ψ y - ψ (g x)) / (y - g x) - x| < r := by
      rw [abs_lt]
      constructor <;> linarith
    exact lt_of_lt_of_le hdiff_lt hr_le_ε
  · have h1 : x ≤ (ψ y - ψ (g x)) / (y - g x) := (le_div_iff₀ hpos).mpr hlow
    have h2 : (ψ y - ψ (g x)) / (y - g x) ≤ z := (div_le_iff₀ hpos).mpr hhigh
    have hdiff_lt : |(ψ y - ψ (g x)) / (y - g x) - x| < r := by
      rw [abs_lt]
      constructor <;> linarith
    exact lt_of_lt_of_le hdiff_lt hr_le_ε

/-- Left inverse identity: $(\phi^*)'(\phi'(x)) = x$ for every
$x \in \mathrm{int}(\mathrm{dom}(\phi))$. -/
theorem deriv_conjugate_deriv {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ)
    {x : ℝ} (hx : x ∈ interior (scalarEffectiveDomain φ)) :
    deriv (fun y ↦ (scalarFenchelConjugate φ y).toReal)
      (deriv (fun t ↦ (φ t).toReal) x) = x :=
  (hφ.hasDerivAt_conjugate_deriv hx).deriv

/-- Right inverse identity: $\phi'((\phi^*)'(y)) = y$ for every
$y \in \mathrm{int}(\mathrm{dom}(\phi^*))$. -/
theorem deriv_deriv_conjugate {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ)
    {y : ℝ} (hy : y ∈ interior (scalarEffectiveDomain (scalarFenchelConjugate φ))) :
    deriv (fun t ↦ (φ t).toReal)
      (deriv (fun z ↦ (scalarFenchelConjugate φ z).toReal) y) = y := by
  have hy_img : y ∈ deriv (fun x ↦ (φ x).toReal) '' interior (scalarEffectiveDomain φ) := by
    rw [hφ.range_deriv_eq, ← hφ.interior_effectiveDomain_conjugate]
    exact hy
  obtain ⟨x, hx, rfl⟩ := hy_img
  rw [hφ.deriv_conjugate_deriv hx]

/-- Membership of $(\phi^*)'(y)$ in $\mathrm{int}(\mathrm{dom}(\phi))$ for every
$y \in \mathrm{int}(\mathrm{dom}(\phi^*))$. -/
theorem deriv_conjugate_mem_interior {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ)
    {y : ℝ} (hy : y ∈ interior (scalarEffectiveDomain (scalarFenchelConjugate φ))) :
    deriv (fun z ↦ (scalarFenchelConjugate φ z).toReal) y ∈ interior (scalarEffectiveDomain φ) := by
  have hy_img : y ∈ deriv (fun x ↦ (φ x).toReal) '' interior (scalarEffectiveDomain φ) := by
    rw [hφ.range_deriv_eq, ← hφ.interior_effectiveDomain_conjugate]
    exact hy
  obtain ⟨x, hx, rfl⟩ := hy_img
  rwa [hφ.deriv_conjugate_deriv hx]

/-- Differentiability of the real restriction of $\phi^*$ on
$\mathrm{int}(\mathrm{dom}(\phi^*))$. -/
theorem differentiableOn_conjugate {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ) :
    DifferentiableOn ℝ (fun y ↦ (scalarFenchelConjugate φ y).toReal)
      (interior (scalarEffectiveDomain (scalarFenchelConjugate φ))) := by
  intro y hy
  have hy_img : y ∈ deriv (fun x ↦ (φ x).toReal) '' interior (scalarEffectiveDomain φ) := by
    rw [hφ.range_deriv_eq, ← hφ.interior_effectiveDomain_conjugate]
    exact hy
  obtain ⟨x, hx, rfl⟩ := hy_img
  exact (hφ.hasDerivAt_conjugate_deriv hx).differentiableAt.differentiableWithinAt

/-- The derivative $(\phi^*)'$ is strictly increasing on
$\mathrm{int}(\mathrm{dom}(\phi^*))$. -/
theorem strictMonoOn_deriv_conjugate {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ) :
    StrictMonoOn (deriv (fun y ↦ (scalarFenchelConjugate φ y).toReal))
      (interior (scalarEffectiveDomain (scalarFenchelConjugate φ))) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hx₁ := hφ.deriv_conjugate_mem_interior hy₁
  have hx₂ := hφ.deriv_conjugate_mem_interior hy₂
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have h1 := hφ.deriv_deriv_conjugate hy₁
    have h2 := hφ.deriv_deriv_conjugate hy₂
    rw [heq] at h2
    linarith
  · have := hφ.strictMonoOn_deriv hx₂ hx₁ hgt
    rw [hφ.deriv_deriv_conjugate hy₂, hφ.deriv_deriv_conjugate hy₁] at this
    linarith

/-- The derivative $(\phi^*)'$ is continuous on $\mathrm{int}(\mathrm{dom}(\phi^*))$. -/
theorem continuousOn_deriv_conjugate {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ) :
    ContinuousOn (deriv (fun y ↦ (scalarFenchelConjugate φ y).toReal))
      (interior (scalarEffectiveDomain (scalarFenchelConjugate φ))) := by
  set I := interior (scalarEffectiveDomain φ)
  set J := interior (scalarEffectiveDomain (scalarFenchelConjugate φ))
  set h := deriv (fun y ↦ (scalarFenchelConjugate φ y).toReal)
  intro y hy
  have hx : h y ∈ I := hφ.deriv_conjugate_mem_interior hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (h y) hx
  have hx1 : h y - ε / 2 ∈ I :=
    hball (by simp [abs_of_pos hε, half_lt_self hε])
  have hx2 : h y + ε / 2 ∈ I :=
    hball (by simp [abs_of_pos hε, half_lt_self hε])
  have hsub_icc : Icc (h y - ε / 2) (h y + ε / 2) ⊆ I :=
    hφ.convexOn.1.interior.ordConnected.out hx1 hx2
  have himg_eq : deriv (fun t ↦ (φ t).toReal) '' I = J := by
    dsimp only [I, J]
    rw [hφ.range_deriv_eq, hφ.interior_effectiveDomain_conjugate]
  have hsub_h : Icc (h y - ε / 2) (h y + ε / 2) ⊆ h '' J := by
    intro z hz
    have hzI : z ∈ I := hsub_icc hz
    have hgzJ : deriv (fun t ↦ (φ t).toReal) z ∈ J := himg_eq ▸ ⟨z, hzI, rfl⟩
    exact ⟨deriv (fun t ↦ (φ t).toReal) z, hgzJ, hφ.deriv_conjugate_deriv hzI⟩
  have hnhds : h '' J ∈ 𝓝 (h y) := by
    apply Filter.mem_of_superset (Ioo_mem_nhds (by linarith : h y - ε / 2 < h y)
      (by linarith : h y < h y + ε / 2))
    exact Ioo_subset_Icc_self.trans hsub_h
  exact (hφ.strictMonoOn_deriv_conjugate.continuousAt_of_image_mem_nhds
    (isOpen_interior.mem_nhds hy) hnhds).continuousWithinAt

private lemma convexOn_conjugate {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ) :
    ConvexOn ℝ (scalarEffectiveDomain (scalarFenchelConjugate φ))
      (fun y ↦ (scalarFenchelConjugate φ y).toReal) := by
  have hepi := TauCeti.convex_epigraph_fenchelConjugate (LinearMap.mul ℝ ℝ) φ
  have hdom_conv : Convex ℝ (scalarEffectiveDomain (scalarFenchelConjugate φ)) := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have hne_bot₁ := TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
      (interior_subset hφ.nonempty_interior_dom.some_mem) y₁
    have hne_bot₂ := TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
      (interior_subset hφ.nonempty_interior_dom.some_mem) y₂
    have hp₁ : (y₁, (scalarFenchelConjugate φ y₁).toReal) ∈
        {p : ℝ × ℝ | TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ p.1 ≤ (p.2 : EReal)} := by
      simp only [mem_ofPred_eq, ← scalarFenchelConjugate_def, EReal.coe_toReal hy₁ hne_bot₁, le_rfl]
    have hp₂ : (y₂, (scalarFenchelConjugate φ y₂).toReal) ∈
        {p : ℝ × ℝ | TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ p.1 ≤ (p.2 : EReal)} := by
      simp only [mem_ofPred_eq, ← scalarFenchelConjugate_def, EReal.coe_toReal hy₂ hne_bot₂, le_rfl]
    have hcomb := hepi hp₁ hp₂ ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq,
      ← scalarFenchelConjugate_def] at hcomb
    intro htop
    rw [smul_eq_mul, smul_eq_mul] at htop
    rw [htop] at hcomb
    exact not_lt_of_ge hcomb (EReal.coe_lt_top _)
  refine ⟨hdom_conv, ?_⟩
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  have hne_bot₁ := TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
    (interior_subset hφ.nonempty_interior_dom.some_mem) y₁
  have hne_bot₂ := TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
    (interior_subset hφ.nonempty_interior_dom.some_mem) y₂
  have hp₁ : (y₁, (scalarFenchelConjugate φ y₁).toReal) ∈
      {p : ℝ × ℝ | TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ p.1 ≤ (p.2 : EReal)} := by
    simp only [mem_ofPred_eq, ← scalarFenchelConjugate_def, EReal.coe_toReal hy₁ hne_bot₁, le_rfl]
  have hp₂ : (y₂, (scalarFenchelConjugate φ y₂).toReal) ∈
      {p : ℝ × ℝ | TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ p.1 ≤ (p.2 : EReal)} := by
    simp only [mem_ofPred_eq, ← scalarFenchelConjugate_def, EReal.coe_toReal hy₂ hne_bot₂, le_rfl]
  have hcomb := hepi hp₁ hp₂ ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq,
    ← scalarFenchelConjugate_def] at hcomb ⊢
  have hdom_comb : a * y₁ + b * y₂ ∈ scalarEffectiveDomain (scalarFenchelConjugate φ) := by
    simpa [smul_eq_mul] using hdom_conv hy₁ hy₂ ha hb hab
  have hne_bot_comb := TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
    (interior_subset hφ.nonempty_interior_dom.some_mem) (a * y₁ + b * y₂)
  rw [← EReal.coe_toReal hdom_comb hne_bot_comb, EReal.coe_le_coe_iff] at hcomb
  exact hcomb

/-- The Fenchel conjugate $\phi^*$ of a 1D Legendre-type function is itself of Legendre type. -/
theorem conjugate {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ) :
    IsScalarLegendreType (scalarFenchelConjugate φ) where
  ne_bot y := by
    obtain ⟨x₀, hx₀⟩ := hφ.nonempty_interior_dom
    exact TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ) (interior_subset hx₀) y
  nonempty_interior_dom := by
    obtain ⟨x₀, hx₀⟩ := hφ.nonempty_interior_dom
    rw [hφ.interior_effectiveDomain_conjugate, ← hφ.range_deriv_eq]
    exact ⟨_, x₀, hx₀, rfl⟩
  convexOn := convexOn_conjugate hφ
  strictConvexOn := by
    have hconv := convexOn_conjugate hφ
    set D := scalarEffectiveDomain (scalarFenchelConjugate φ)
    have hlsc : LowerSemicontinuous (scalarFenchelConjugate φ) :=
      TauCeti.lowerSemicontinuous_fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun x ↦ continuous_const.mul continuous_id) φ
    have hcont : ContinuousOn (fun y ↦ (scalarFenchelConjugate φ y).toReal) D := by
      intro y hy
      by_cases hy_int : y ∈ interior (scalarEffectiveDomain (scalarFenchelConjugate φ))
      · exact ((hφ.differentiableOn_conjugate y hy_int).differentiableAt
          (isOpen_interior.mem_nhds hy_int)).continuousAt.continuousWithinAt
      · have hy_int : y ∉ interior D := hy_int
        rcases eq_or_ne (interior D) ∅ with hemp | hne_int
        · obtain ⟨x₀, hx₀⟩ := hφ.nonempty_interior_dom
          exfalso
          have : deriv (fun t ↦ (φ t).toReal) x₀ ∈ interior D := by
            dsimp only [D]
            rw [hφ.interior_effectiveDomain_conjugate, ← hφ.range_deriv_eq]
            exact ⟨x₀, hx₀, rfl⟩
          rw [hemp] at this
          exact this
        · obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hne_int
          have hy_ne : y ≠ y₀ := fun h ↦ hy_int (h ▸ hy₀)
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          have hlsc_y : LowerSemicontinuousAt (scalarFenchelConjugate φ) y := hlsc y
          have hne_bot_y : scalarFenchelConjugate φ y ≠ ⊥ :=
            TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
              (interior_subset hφ.nonempty_interior_dom.some_mem) y
          have hlt_lsc : (((scalarFenchelConjugate φ y).toReal - ε : ℝ) : EReal) <
              scalarFenchelConjugate φ y := by
            rw [← EReal.coe_toReal hy hne_bot_y, EReal.coe_lt_coe_iff]
            simp only [EReal.toReal_coe]
            linarith
          obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (hlsc_y _ hlt_lsc)
          have hdiff_pos : 0 < |y₀ - y| := abs_pos.mpr (sub_ne_zero.mpr hy_ne.symm)
          set M := max 1 (|(scalarFenchelConjugate φ y₀).toReal -
            (scalarFenchelConjugate φ y).toReal| / ε)
          set δ := min δ₁ (|y₀ - y| / (2 * M))
          have hδ : 0 < δ := lt_min hδ₁ (div_pos hdiff_pos (by positivity))
          refine ⟨δ, hδ, ?_⟩
          intro z hzD hzy
          rw [Real.dist_eq] at hzy ⊢
          have hlow : (scalarFenchelConjugate φ y).toReal - ε <
              (scalarFenchelConjugate φ z).toReal := by
            have h1 : (((scalarFenchelConjugate φ y).toReal - ε : ℝ) : EReal) <
                scalarFenchelConjugate φ z :=
              hball₁ (by rw [Real.dist_eq]; exact lt_of_lt_of_le hzy (min_le_left _ _))
            have hne_bot_z : scalarFenchelConjugate φ z ≠ ⊥ :=
              TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
                (interior_subset hφ.nonempty_interior_dom.some_mem) z
            rw [← EReal.coe_toReal hzD hne_bot_z, EReal.coe_lt_coe_iff] at h1
            simpa only [EReal.toReal_coe] using h1
          have hsame_side : ∃ t ∈ Icc (0 : ℝ) 1, z = (1 - t) * y + t * y₀ ∧
              t ≤ |z - y| / |y₀ - y| := by
            rcases lt_or_gt_of_ne hy_ne with hlt_yy₀ | hgt_yy₀
            · have hy_le_z : y ≤ z := by
                by_contra! hz_lt_y
                have : y ∈ Ioo z y₀ := ⟨hz_lt_y, hlt_yy₀⟩
                have hsub : Ioo z y₀ ⊆ D :=
                  Ioo_subset_Icc_self.trans (hconv.1.ordConnected.out hzD (interior_subset hy₀))
                exact hy_int (mem_interior.mpr ⟨Ioo z y₀, hsub, isOpen_Ioo, this⟩)
              by_cases hz_le_y₀ : z ≤ y₀
              · refine ⟨(z - y) / (y₀ - y), ⟨div_nonneg (sub_nonneg.mpr hy_le_z)
                    (sub_nonneg.mpr (le_of_lt hlt_yy₀)),
                    (div_le_one (sub_pos.mpr hlt_yy₀)).mpr (sub_le_sub_right hz_le_y₀ y)⟩, ?_, ?_⟩
                · field_simp [(sub_pos.mpr hlt_yy₀).ne']; ring
                · rw [abs_of_nonneg (sub_nonneg.mpr hy_le_z),
                    abs_of_pos (sub_pos.mpr hlt_yy₀)]
              · exfalso
                have : |z - y| < |y₀ - y| / (2 * M) :=
                  lt_of_lt_of_le hzy (min_le_right _ _)
                rw [abs_of_pos (by linarith), abs_of_pos (sub_pos.mpr hlt_yy₀)] at this
                have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
                have : (y₀ - y) / (2 * M) ≤ y₀ - y :=
                  div_le_self (sub_nonneg.mpr (le_of_lt hlt_yy₀)) (by linarith)
                linarith
            · have hz_le_y : z ≤ y := by
                by_contra! hy_lt_z
                have : y ∈ Ioo y₀ z := ⟨hgt_yy₀, hy_lt_z⟩
                have hsub : Ioo y₀ z ⊆ D :=
                  Ioo_subset_Icc_self.trans (hconv.1.ordConnected.out (interior_subset hy₀) hzD)
                exact hy_int (mem_interior.mpr ⟨Ioo y₀ z, hsub, isOpen_Ioo, this⟩)
              by_cases hy₀_le_z : y₀ ≤ z
              · refine ⟨(y - z) / (y - y₀), ⟨div_nonneg (sub_nonneg.mpr hz_le_y)
                    (sub_nonneg.mpr (le_of_lt hgt_yy₀)),
                    (div_le_one (sub_pos.mpr hgt_yy₀)).mpr (sub_le_sub_left hy₀_le_z y)⟩, ?_, ?_⟩
                · field_simp [(sub_pos.mpr hgt_yy₀).ne']; ring
                · rw [abs_sub_comm z y, abs_sub_comm y₀ y,
                    abs_of_nonneg (sub_nonneg.mpr hz_le_y),
                    abs_of_pos (sub_pos.mpr hgt_yy₀)]
              · exfalso
                have : |z - y| < |y₀ - y| / (2 * M) :=
                  lt_of_lt_of_le hzy (min_le_right _ _)
                rw [abs_sub_comm z y, abs_sub_comm y₀ y, abs_of_pos (by linarith),
                  abs_of_pos (sub_pos.mpr hgt_yy₀)] at this
                have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
                have : (y - y₀) / (2 * M) ≤ y - y₀ :=
                  div_le_self (sub_nonneg.mpr (le_of_lt hgt_yy₀)) (by linarith)
                linarith
          obtain ⟨t, ⟨ht0, ht1⟩, hzeq, ht_le⟩ := hsame_side
          have hconv_val := hconv.2 hy (interior_subset hy₀) (sub_nonneg.mpr ht1) ht0
            (sub_add_cancel 1 t)
          simp only [smul_eq_mul] at hconv_val
          have ht_bound : t * |(scalarFenchelConjugate φ y₀).toReal -
              (scalarFenchelConjugate φ y).toReal| < ε := by
            have h1 : t < 1 / (2 * M) := by
              have : |z - y| < |y₀ - y| / (2 * M) := lt_of_lt_of_le hzy (min_le_right _ _)
              calc
                t ≤ |z - y| / |y₀ - y| := ht_le
                _ < (|y₀ - y| / (2 * M)) / |y₀ - y| := div_lt_div_of_pos_right this hdiff_pos
                _ = 1 / (2 * M) := by field_simp [hdiff_pos.ne']
            have hM2 : |(scalarFenchelConjugate φ y₀).toReal -
                (scalarFenchelConjugate φ y).toReal| / ε ≤ M := le_max_right _ _
            have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
            calc
              t * |(scalarFenchelConjugate φ y₀).toReal - (scalarFenchelConjugate φ y).toReal|
                ≤ (1 / (2 * M)) * (M * ε) := by
                  apply mul_le_mul (le_of_lt h1) ((div_le_iff₀ hε).mp hM2)
                    (abs_nonneg _) (by positivity)
              _ = ε / 2 := by field_simp [hMpos.ne']
              _ < ε := half_lt_self hε
          rw [hzeq, abs_lt]
          refine ⟨by linarith [hzeq ▸ hlow], ?_⟩
          have : (1 - t) * (scalarFenchelConjugate φ y).toReal +
              t * (scalarFenchelConjugate φ y₀).toReal ≤
              (scalarFenchelConjugate φ y).toReal +
              t * |(scalarFenchelConjugate φ y₀).toReal - (scalarFenchelConjugate φ y).toReal| := by
            nlinarith [le_abs_self ((scalarFenchelConjugate φ y₀).toReal -
              (scalarFenchelConjugate φ y).toReal)]
          linarith
    exact hφ.strictMonoOn_deriv_conjugate.strictConvexOn_of_deriv hconv.1 hcont
  lowerSemicontinuous :=
    TauCeti.lowerSemicontinuous_fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun x ↦ continuous_const.mul continuous_id) φ
  differentiableOn := hφ.differentiableOn_conjugate
  tendsto_deriv_left α hα := by
    set J := interior (scalarEffectiveDomain (scalarFenchelConjugate φ))
    set h := deriv (fun y ↦ (scalarFenchelConjugate φ y).toReal)
    rw [tendsto_atBot]
    intro M
    have hinf_eq : domainInf (scalarFenchelConjugate φ) = asymptoticSlopeLeft φ := by
      have hJ : J = {y : ℝ | asymptoticSlopeLeft φ < (y : EReal) ∧
          (y : EReal) < asymptoticSlopeRight φ} := hφ.interior_effectiveDomain_conjugate
      have hsub1 : domainInf (scalarFenchelConjugate φ) ≤ asymptoticSlopeLeft φ := by
        refine le_sInf ?_
        rintro _ ⟨x, hx, rfl⟩
        have hgxJ : deriv (fun t ↦ (φ t).toReal) x ∈ J := by
          rw [hJ, ← hφ.range_deriv_eq]; exact ⟨x, hx, rfl⟩
        exact sInf_le ⟨_, interior_subset hgxJ, rfl⟩
      have hsub2 : asymptoticSlopeLeft φ ≤ domainInf (scalarFenchelConjugate φ) := by
        refine le_sInf ?_
        rintro _ ⟨y, hy, rfl⟩
        by_contra! hlt
        exact hy (hφ.scalarFenchelConjugate_eq_top_of_not_mem_closure_asymptotic (Or.inl hlt))
      exact le_antisymm hsub1 hsub2
    have hα_slope : (α : EReal) = asymptoticSlopeLeft φ := hα.trans hinf_eq
    have hex_x : ∃ x ∈ interior (scalarEffectiveDomain φ), x < M := by
      by_contra! hall
      have hdomInf_ge : (M : EReal) ≤ domainInf φ := by
        refine le_sInf ?_
        rintro _ ⟨z, hz, rfl⟩
        by_contra! hlt
        obtain ⟨x₀, hx₀⟩ := hφ.nonempty_interior_dom
        have hz_lt_M : z < M := EReal.coe_lt_coe_iff.mp hlt
        have hM_le_x₀ : M ≤ x₀ := hall x₀ hx₀
        obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
        have hsub_dom : Ioo z (x₀ + δ₀ / 2) ⊆ scalarEffectiveDomain φ := by
          intro w hw
          have hx₀_plus : x₀ + δ₀ / 2 ∈ scalarEffectiveDomain φ :=
            interior_subset (hball₀ (by simp [abs_of_pos hδ₀, half_lt_self hδ₀]))
          exact hφ.convexOn.1.ordConnected.out hz hx₀_plus ⟨le_of_lt hw.1, le_of_lt hw.2⟩
        have hm_int : (z + M) / 2 ∈ interior (scalarEffectiveDomain φ) :=
          mem_interior.mpr ⟨Ioo z (x₀ + δ₀ / 2), hsub_dom, isOpen_Ioo,
            ⟨by linarith, by linarith⟩⟩
        have hm_lt : (z + M) / 2 < M := by linarith
        exact not_le_of_gt hm_lt (hall _ hm_int)
      have hne_bot : domainInf φ ≠ ⊥ := by
        intro hbot; rw [hbot] at hdomInf_ge; exact not_lt_of_ge hdomInf_ge (EReal.bot_lt_coe M)
      have hne_top : domainInf φ ≠ ⊤ := by
        obtain ⟨x₀, hx₀⟩ := hφ.nonempty_interior_dom
        have hle : domainInf φ ≤ (x₀ : EReal) := sInf_le ⟨x₀, interior_subset hx₀, rfl⟩
        intro htop; rw [htop] at hle; exact not_lt_of_ge hle (EReal.coe_lt_top x₀)
      set a := (domainInf φ).toReal
      have ha : (a : EReal) = domainInf φ := EReal.coe_toReal hne_top hne_bot
      obtain ⟨x₁, hx₁_nhds, hx₁_lt⟩ :=
        ((tendsto_atBot.mp (hφ.tendsto_deriv_left a ha)) (α - 1)).exists_mem
      obtain ⟨x₀, hx₀⟩ := hφ.nonempty_interior_dom
      have hx₀_open := (interior_effectiveDomain_eq_open_interval hφ).subset hx₀
      have ha_lt_x₀ : a < x₀ := by
        have h1 := hx₀_open.1
        rw [← ha] at h1
        exact EReal.coe_lt_coe_iff.mp h1
      obtain ⟨δ, hδ, hsub_nhds⟩ := Metric.mem_nhdsWithin_iff.mp hx₁_nhds
      set z := a + min (δ / 2) ((x₀ - a) / 2)
      have hz_gt : a < z := by
        have : 0 < min (δ / 2) ((x₀ - a) / 2) :=
          lt_min (half_pos hδ) (half_pos (sub_pos.mpr ha_lt_x₀))
        linarith
      have hz_lt_x₀ : z < x₀ := by
        have : min (δ / 2) ((x₀ - a) / 2) ≤ (x₀ - a) / 2 := min_le_right _ _
        linarith
      have hz_int : z ∈ interior (scalarEffectiveDomain φ) := by
        rw [interior_effectiveDomain_eq_open_interval hφ, ← ha]
        exact ⟨EReal.coe_lt_coe_iff.mpr hz_gt,
          lt_trans (EReal.coe_lt_coe_iff.mpr hz_lt_x₀) hx₀_open.2⟩
      have hgz : deriv (fun t ↦ (φ t).toReal) z ≤ α - 1 := by
        apply hx₁_lt z (hsub_nhds ⟨?_, hz_gt⟩)
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]
        have : min (δ / 2) ((x₀ - a) / 2) ≤ δ / 2 := min_le_left _ _
        linarith
      have hle_slope : asymptoticSlopeLeft φ ≤ ((deriv (fun t ↦ (φ t).toReal) z : ℝ) : EReal) :=
        sInf_le ⟨z, hz_int, rfl⟩
      rw [← hα_slope] at hle_slope
      linarith [EReal.coe_le_coe_iff.mp (le_trans hle_slope (EReal.coe_le_coe_iff.mpr hgz))]
    obtain ⟨x, hx, hxM⟩ := hex_x
    set y₁ := deriv (fun t ↦ (φ t).toReal) x
    have hy₁_open : asymptoticSlopeLeft φ < (y₁ : EReal) ∧
        (y₁ : EReal) < asymptoticSlopeRight φ := by
      have hmem : y₁ ∈ interior (scalarEffectiveDomain (scalarFenchelConjugate φ)) := by
        rw [hφ.interior_effectiveDomain_conjugate, ← hφ.range_deriv_eq]
        exact ⟨x, hx, rfl⟩
      rwa [hφ.interior_effectiveDomain_conjugate] at hmem
    have hα_lt_y₁ : α < y₁ := by
      have hmem := hy₁_open.1
      rw [← hα_slope] at hmem
      exact EReal.coe_lt_coe_iff.mp hmem
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨Ioo α y₁, Ioo_mem_nhdsGT hα_lt_y₁, ?_⟩
    intro y hy
    have hyJ : y ∈ J := by
      dsimp only [J]
      rw [hφ.interior_effectiveDomain_conjugate, ← hα_slope]
      exact ⟨EReal.coe_lt_coe_iff.mpr hy.1,
        lt_trans (EReal.coe_lt_coe_iff.mpr hy.2) hy₁_open.2⟩
    have hy₁J : y₁ ∈ J := by
      dsimp only [J]
      rw [hφ.interior_effectiveDomain_conjugate]
      exact hy₁_open
    have hlt := hφ.strictMonoOn_deriv_conjugate hyJ hy₁J hy.2
    rw [hφ.deriv_conjugate_deriv hx] at hlt
    linarith
  tendsto_deriv_right β hβ := by
    set J := interior (scalarEffectiveDomain (scalarFenchelConjugate φ))
    set h := deriv (fun y ↦ (scalarFenchelConjugate φ y).toReal)
    rw [tendsto_atTop]
    intro M
    have hsup_eq : domainSup (scalarFenchelConjugate φ) = asymptoticSlopeRight φ := by
      have hJ : J = {y : ℝ | asymptoticSlopeLeft φ < (y : EReal) ∧
          (y : EReal) < asymptoticSlopeRight φ} := hφ.interior_effectiveDomain_conjugate
      have hsub1 : asymptoticSlopeRight φ ≤ domainSup (scalarFenchelConjugate φ) := by
        refine sSup_le ?_
        rintro _ ⟨x, hx, rfl⟩
        have hgxJ : deriv (fun t ↦ (φ t).toReal) x ∈ J := by
          rw [hJ, ← hφ.range_deriv_eq]; exact ⟨x, hx, rfl⟩
        exact le_sSup ⟨_, interior_subset hgxJ, rfl⟩
      have hsub2 : domainSup (scalarFenchelConjugate φ) ≤ asymptoticSlopeRight φ := by
        refine sSup_le ?_
        rintro _ ⟨y, hy, rfl⟩
        by_contra! hgt
        exact hy (hφ.scalarFenchelConjugate_eq_top_of_not_mem_closure_asymptotic (Or.inr hgt))
      exact le_antisymm hsub2 hsub1
    have hβ_slope : (β : EReal) = asymptoticSlopeRight φ := hβ.trans hsup_eq
    have hex_x : ∃ x ∈ interior (scalarEffectiveDomain φ), M < x := by
      by_contra! hall
      have hdomSup_le : domainSup φ ≤ (M : EReal) := by
        refine sSup_le ?_
        rintro _ ⟨z, hz, rfl⟩
        by_contra! hlt
        obtain ⟨x₀, hx₀⟩ := hφ.nonempty_interior_dom
        have hM_lt_z : M < z := EReal.coe_lt_coe_iff.mp hlt
        have hx₀_le_M : x₀ ≤ M := hall x₀ hx₀
        obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
        have hsub_dom : Ioo (x₀ - δ₀ / 2) z ⊆ scalarEffectiveDomain φ := by
          intro w hw
          have hx₀_minus : x₀ - δ₀ / 2 ∈ scalarEffectiveDomain φ :=
            interior_subset (hball₀ (by simp [abs_of_pos hδ₀, half_lt_self hδ₀]))
          exact hφ.convexOn.1.ordConnected.out hx₀_minus hz ⟨le_of_lt hw.1, le_of_lt hw.2⟩
        have hm_int : (M + z) / 2 ∈ interior (scalarEffectiveDomain φ) :=
          mem_interior.mpr ⟨Ioo (x₀ - δ₀ / 2) z, hsub_dom, isOpen_Ioo,
            ⟨by linarith, by linarith⟩⟩
        have hM_lt : M < (M + z) / 2 := by linarith
        exact not_le_of_gt hM_lt (hall _ hm_int)
      have hne_bot : domainSup φ ≠ ⊥ := by
        obtain ⟨x₀, hx₀⟩ := hφ.nonempty_interior_dom
        have hle : (x₀ : EReal) ≤ domainSup φ := le_sSup ⟨x₀, interior_subset hx₀, rfl⟩
        intro hbot; rw [hbot] at hle; exact not_lt_of_ge hle (EReal.bot_lt_coe x₀)
      have hne_top : domainSup φ ≠ ⊤ := by
        intro htop; rw [htop] at hdomSup_le; exact not_lt_of_ge hdomSup_le (EReal.coe_lt_top M)
      set b := (domainSup φ).toReal
      have hb : (b : EReal) = domainSup φ := EReal.coe_toReal hne_top hne_bot
      obtain ⟨x₁, hx₁_nhds, hx₁_gt⟩ :=
        ((tendsto_atTop.mp (hφ.tendsto_deriv_right b hb)) (β + 1)).exists_mem
      obtain ⟨x₀, hx₀⟩ := hφ.nonempty_interior_dom
      have hx₀_open := (interior_effectiveDomain_eq_open_interval hφ).subset hx₀
      have hx₀_lt_b : x₀ < b := by
        have h2 := hx₀_open.2
        rw [← hb] at h2
        exact EReal.coe_lt_coe_iff.mp h2
      obtain ⟨δ, hδ, hsub_nhds⟩ := Metric.mem_nhdsWithin_iff.mp hx₁_nhds
      set z := b - min (δ / 2) ((b - x₀) / 2)
      have hz_lt : z < b := by
        have : 0 < min (δ / 2) ((b - x₀) / 2) :=
          lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx₀_lt_b))
        linarith
      have hx₀_lt_z : x₀ < z := by
        have : min (δ / 2) ((b - x₀) / 2) ≤ (b - x₀) / 2 := min_le_right _ _
        linarith
      have hz_int : z ∈ interior (scalarEffectiveDomain φ) := by
        rw [interior_effectiveDomain_eq_open_interval hφ, ← hb]
        exact ⟨lt_trans hx₀_open.1 (EReal.coe_lt_coe_iff.mpr hx₀_lt_z),
          EReal.coe_lt_coe_iff.mpr hz_lt⟩
      have hgz : β + 1 ≤ deriv (fun t ↦ (φ t).toReal) z := by
        apply hx₁_gt z (hsub_nhds ⟨?_, hz_lt⟩)
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hz_lt)]
        have : min (δ / 2) ((b - x₀) / 2) ≤ δ / 2 := min_le_left _ _
        linarith
      have hle_slope : ((deriv (fun t ↦ (φ t).toReal) z : ℝ) : EReal) ≤ asymptoticSlopeRight φ :=
        le_sSup ⟨z, hz_int, rfl⟩
      rw [← hβ_slope] at hle_slope
      linarith [EReal.coe_le_coe_iff.mp (le_trans (EReal.coe_le_coe_iff.mpr hgz) hle_slope)]
    obtain ⟨x, hx, hMx⟩ := hex_x
    set y₁ := deriv (fun t ↦ (φ t).toReal) x
    have hy₁_open : asymptoticSlopeLeft φ < (y₁ : EReal) ∧
        (y₁ : EReal) < asymptoticSlopeRight φ := by
      have hmem : y₁ ∈ interior (scalarEffectiveDomain (scalarFenchelConjugate φ)) := by
        rw [hφ.interior_effectiveDomain_conjugate, ← hφ.range_deriv_eq]
        exact ⟨x, hx, rfl⟩
      rwa [hφ.interior_effectiveDomain_conjugate] at hmem
    have hy₁_lt_β : y₁ < β := by
      have hmem := hy₁_open.2
      rw [← hβ_slope] at hmem
      exact EReal.coe_lt_coe_iff.mp hmem
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨Ioo y₁ β, Ioo_mem_nhdsLT hy₁_lt_β, ?_⟩
    intro y hy
    have hyJ : y ∈ J := by
      dsimp only [J]
      rw [hφ.interior_effectiveDomain_conjugate, ← hβ_slope]
      exact ⟨lt_trans hy₁_open.1 (EReal.coe_lt_coe_iff.mpr hy.1),
        EReal.coe_lt_coe_iff.mpr hy.2⟩
    have hy₁J : y₁ ∈ J := by
      dsimp only [J]
      rw [hφ.interior_effectiveDomain_conjugate]
      exact hy₁_open
    have hlt := hφ.strictMonoOn_deriv_conjugate hy₁J hyJ hy.1
    rw [hφ.deriv_conjugate_deriv hx] at hlt
    linarith

/-- Fenchel–Young inequality for scalar functions on $\mathbb{R}$. -/
theorem fenchelYoung_le {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ) (x y : ℝ) :
    ((x * y : ℝ) : EReal) ≤ φ x + scalarFenchelConjugate φ y := by
  obtain ⟨x₀, hx₀⟩ := hφ.nonempty_interior_dom
  unfold scalarFenchelConjugate
  have h := TauCeti.le_add_fenchelConjugate (LinearMap.mul ℝ ℝ) (hφ.ne_bot x)
    (TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ) (interior_subset hx₀) y)
  simpa [LinearMap.mul_apply'] using h

/-- Fenchel–Young equality characterization on $\mathrm{int}(\mathrm{dom}(\phi^*))$:
for $x \in \mathrm{dom}(\phi)$ and $y \in \mathrm{int}(\mathrm{dom}(\phi^*))$,
$x y = \phi(x) + \phi^*(y)$ holds if and only if $x = (\phi^*)'(y)$. -/
theorem fenchelYoung_eq_iff {φ : ℝ → EReal} (hφ : IsScalarLegendreType φ)
    {x : ℝ} (hx : x ∈ scalarEffectiveDomain φ)
    {y : ℝ} (hy : y ∈ interior (scalarEffectiveDomain (scalarFenchelConjugate φ))) :
    x * y = (φ x).toReal + (scalarFenchelConjugate φ y).toReal ↔
      x = deriv (fun z ↦ (scalarFenchelConjugate φ z).toReal) y := by
  set xStar := deriv (fun z ↦ (scalarFenchelConjugate φ z).toReal) y
  have hxStar_int : xStar ∈ interior (scalarEffectiveDomain φ) := hφ.deriv_conjugate_mem_interior hy
  have hxStar_dom : xStar ∈ scalarEffectiveDomain φ := interior_subset hxStar_int
  have hgy : deriv (fun t ↦ (φ t).toReal) xStar = y := hφ.deriv_deriv_conjugate hy
  have hconj_val : (scalarFenchelConjugate φ y).toReal = xStar * y - (φ xStar).toReal := by
    have h := hφ.scalarFenchelConjugate_deriv_eq hxStar_int
    rw [hgy] at h
    rw [h, EReal.toReal_coe]
  constructor
  · intro heq
    by_contra! hne
    have hd : HasDerivAt (fun t ↦ (φ t).toReal) y xStar := by
      rw [← hgy]
      exact (differentiableAt_toReal hφ hxStar_int).hasDerivAt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsl : slope (fun t ↦ (φ t).toReal) x xStar < y :=
        hφ.strictConvexOn.slope_lt_of_hasDerivAt hx hxStar_dom hlt hd
      rw [slope_def_field] at hsl
      have hpos : 0 < xStar - x := sub_pos.mpr hlt
      have hlt_mul : (φ xStar).toReal - (φ x).toReal < y * (xStar - x) :=
        (div_lt_iff₀ hpos).mp hsl
      linarith
    · have hsl : y < slope (fun t ↦ (φ t).toReal) xStar x :=
        hφ.strictConvexOn.lt_slope_of_hasDerivAt hxStar_dom hx hgt hd
      rw [slope_def_field] at hsl
      have hpos : 0 < x - xStar := sub_pos.mpr hgt
      have hlt_mul : y * (x - xStar) < (φ x).toReal - (φ xStar).toReal :=
        (lt_div_iff₀ hpos).mp hsl
      linarith
  · rintro rfl
    linarith

end IsScalarLegendreType

/-! ### Legendre-Type Divergence Generators -/

/-- A one-dimensional Legendre-type function $\phi \colon \mathbb{R} \to (-\infty, +\infty]$
is a **Legendre-type generator** when
$(0, \infty) \subseteq \mathrm{dom}(\phi) \subseteq [0, \infty)$,
$\phi(1) = 0$, and $\phi'(1) = 0$. -/
structure IsLegendreGenerator (φ : ℝ → EReal) : Prop extends IsScalarLegendreType φ where
  /-- $\phi(1) = 0$. -/
  phi_one : φ 1 = 0
  /-- Every positive real belongs to $\mathrm{dom}(\phi)$. -/
  Ioi_subset_dom : Ioi (0 : ℝ) ⊆ scalarEffectiveDomain φ
  /-- $\mathrm{dom}(\phi) \subseteq [0, \infty)$. -/
  dom_subset_Ici : scalarEffectiveDomain φ ⊆ Ici (0 : ℝ)
  /-- $\phi'(1) = 0$. -/
  deriv_one : deriv (fun x ↦ (φ x).toReal) 1 = 0

namespace IsLegendreGenerator

/-- For a Legendre-type generator $\phi$,
$\mathrm{int}(\mathrm{dom}(\phi)) = (0, \infty)$. -/
theorem interior_effectiveDomain_eq_Ioi {φ : ℝ → EReal} (hφ : IsLegendreGenerator φ) :
    interior (scalarEffectiveDomain φ) = Ioi (0 : ℝ) := by
  apply le_antisymm
  · calc
      interior (scalarEffectiveDomain φ) ⊆ interior (Ici (0 : ℝ)) := interior_mono hφ.dom_subset_Ici
      _ = Ioi (0 : ℝ) := interior_Ici
  · exact interior_maximal hφ.Ioi_subset_dom isOpen_Ioi

/-- For a Legendre-type generator $\phi$, $a_\phi = \inf \mathrm{dom}(\phi) = 0$. -/
theorem domainInf_eq_zero {φ : ℝ → EReal} (hφ : IsLegendreGenerator φ) :
    domainInf φ = 0 := by
  apply le_antisymm
  · refine le_of_forall_gt fun (r : EReal) hr ↦ ?_
    rcases eq_or_ne r (⊤ : EReal) with rfl | hne_top
    · exact lt_of_le_of_lt (sInf_le ⟨1, hφ.Ioi_subset_dom zero_lt_one, rfl⟩) (EReal.coe_lt_top 1)
    have hrc : ((r.toReal : ℝ) : EReal) = r := EReal.coe_toReal hne_top (ne_bot_of_gt hr)
    rw [← hrc] at hr ⊢
    have hc : 0 < r.toReal := EReal.coe_lt_coe_iff.mp hr
    have hmem : r.toReal / 2 ∈ scalarEffectiveDomain φ := hφ.Ioi_subset_dom (half_pos hc)
    calc
      domainInf φ ≤ ((r.toReal / 2 : ℝ) : EReal) := sInf_le ⟨r.toReal / 2, hmem, rfl⟩
      _ < (r.toReal : EReal) := EReal.coe_lt_coe_iff.mpr (half_lt_self hc)
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hφ.dom_subset_Ici hx)

/-- For a Legendre-type generator $\phi$, $b_\phi = \sup \mathrm{dom}(\phi) = +\infty$. -/
theorem domainSup_eq_top {φ : ℝ → EReal} (hφ : IsLegendreGenerator φ) :
    domainSup φ = ⊤ := by
  apply top_le_iff.mp
  refine le_of_forall_lt fun (r : EReal) hr ↦ ?_
  rcases eq_or_ne r (⊥ : EReal) with rfl | hne_bot
  · exact bot_lt_iff_ne_bot.mpr <| by
      intro hbot
      have hle : ((1 : ℝ) : EReal) ≤ domainSup φ :=
        le_sSup ⟨1, hφ.Ioi_subset_dom zero_lt_one, rfl⟩
      rw [hbot] at hle
      exact not_lt_of_ge hle (EReal.bot_lt_coe 1)
  have hrc : ((r.toReal : ℝ) : EReal) = r := EReal.coe_toReal (ne_top_of_lt hr) hne_bot
  rw [← hrc]
  set x := max 1 (r.toReal + 1)
  have hx : x ∈ scalarEffectiveDomain φ :=
    hφ.Ioi_subset_dom (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  calc
    (r.toReal : EReal) < (x : EReal) :=
      EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    _ ≤ domainSup φ := le_sSup ⟨x, hx, rfl⟩

/-- For a Legendre-type generator $\phi$, $\alpha_\phi = -\infty$. -/
theorem asymptoticSlopeLeft_eq_bot {φ : ℝ → EReal} (hφ : IsLegendreGenerator φ) :
    asymptoticSlopeLeft φ = ⊥ := by
  apply le_bot_iff.mp
  refine le_of_forall_gt fun (r : EReal) hr ↦ ?_
  rcases eq_or_ne r (⊤ : EReal) with rfl | hne_top
  · exact lt_of_le_of_lt
      (sInf_le ⟨1, by rw [hφ.interior_effectiveDomain_eq_Ioi]; exact zero_lt_one, rfl⟩)
      (EReal.coe_lt_top _)
  have hrc : ((r.toReal : ℝ) : EReal) = r := EReal.coe_toReal hne_top (ne_bot_of_gt hr)
  rw [← hrc]
  obtain ⟨x₁, hx₁_nhds, hx₁_lt⟩ :=
    ((tendsto_atBot.mp (hφ.tendsto_deriv_left 0 hφ.domainInf_eq_zero.symm))
      (r.toReal - 1)).exists_mem
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hx₁_nhds
  set z := min (δ / 2) (1 / 2 : ℝ)
  have hz_pos : 0 < z := lt_min (half_pos hδ) (by norm_num)
  have hz_mem : z ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
    refine ⟨?_, hz_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hz_int : z ∈ interior (scalarEffectiveDomain φ) := by
    rw [hφ.interior_effectiveDomain_eq_Ioi]; exact hz_pos
  calc
    asymptoticSlopeLeft φ ≤ ((deriv (fun t ↦ (φ t).toReal) z : ℝ) : EReal) :=
      sInf_le ⟨z, hz_int, rfl⟩
    _ ≤ ((r.toReal - 1 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (hx₁_lt z (hsub hz_mem))
    _ < (r.toReal : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)

/-- For a Legendre-type generator $\phi$, $\mathrm{int}(\mathrm{dom}(\phi^*)) =
(-\infty, \beta_\phi)$. -/
theorem interior_effectiveDomain_conjugate_eq {φ : ℝ → EReal} (hφ : IsLegendreGenerator φ) :
    interior (scalarEffectiveDomain (scalarFenchelConjugate φ)) =
      {y : ℝ | (y : EReal) < asymptoticSlopeRight φ} := by
  rw [hφ.toIsScalarLegendreType.interior_effectiveDomain_conjugate, hφ.asymptoticSlopeLeft_eq_bot]
  ext y; simp [EReal.bot_lt_coe]

/-- Every Legendre-type generator $\phi$ is globally nonnegative: $0 \le \phi(x)$ for all
$x \in \mathbb{R}$. -/
theorem nonneg {φ : ℝ → EReal} (hφ : IsLegendreGenerator φ) (x : ℝ) :
    0 ≤ φ x := by
  by_cases hx_top : φ x = ⊤
  · simp [hx_top]
  have hx_dom : x ∈ scalarEffectiveDomain φ := hx_top
  have h1_dom : (1 : ℝ) ∈ scalarEffectiveDomain φ := hφ.Ioi_subset_dom zero_lt_one
  have h1_int : (1 : ℝ) ∈ interior (scalarEffectiveDomain φ) := by
    rw [hφ.interior_effectiveDomain_eq_Ioi]; exact zero_lt_one
  have h1_toReal : (φ 1).toReal = 0 := by simp [hφ.phi_one]
  rw [← EReal.coe_toReal hx_top (hφ.ne_bot x), ← EReal.coe_zero, EReal.coe_le_coe_iff]
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hsl := hφ.convexOn.slope_le_deriv hx_dom h1_dom hlt
      (differentiableAt_toReal hφ.toIsScalarLegendreType h1_int)
    rw [slope_def_field, hφ.deriv_one, h1_toReal, zero_sub, div_le_iff₀ (sub_pos.mpr hlt),
      zero_mul, neg_nonpos] at hsl
    exact hsl
  · simp [h1_toReal]
  · have hsl := hφ.convexOn.deriv_le_slope h1_dom hx_dom hgt
      (differentiableAt_toReal hφ.toIsScalarLegendreType h1_int)
    rw [slope_def_field, hφ.deriv_one, h1_toReal, sub_zero, le_div_iff₀ (sub_pos.mpr hgt),
      zero_mul] at hsl
    exact hsl

/-- A Legendre-type generator $\phi$ vanishes if and only if $x = 1$: $\phi(x) = 0 \iff x = 1$. -/
theorem eq_zero_iff {φ : ℝ → EReal} (hφ : IsLegendreGenerator φ) (x : ℝ) :
    φ x = 0 ↔ x = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ hφ.phi_one⟩
  have hx_dom : x ∈ scalarEffectiveDomain φ := by simp [scalarEffectiveDomain, h0]
  have h1_dom : (1 : ℝ) ∈ scalarEffectiveDomain φ := hφ.Ioi_subset_dom zero_lt_one
  have h1_int : (1 : ℝ) ∈ interior (scalarEffectiveDomain φ) := by
    rw [hφ.interior_effectiveDomain_eq_Ioi]; exact zero_lt_one
  have h1_toReal : (φ 1).toReal = 0 := by simp [hφ.phi_one]
  have hx_toReal : (φ x).toReal = 0 := by simp [h0]
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · exfalso
    have hsl := hφ.strictConvexOn.slope_lt_deriv hx_dom h1_dom hlt
      (differentiableAt_toReal hφ.toIsScalarLegendreType h1_int)
    rw [slope_def_field, hφ.deriv_one, h1_toReal, hx_toReal, sub_self, zero_div] at hsl
    exact lt_irrefl 0 hsl
  · rfl
  · exfalso
    have hsl := hφ.strictConvexOn.deriv_lt_slope h1_dom hx_dom hgt
      (differentiableAt_toReal hφ.toIsScalarLegendreType h1_int)
    rw [slope_def_field, hφ.deriv_one, h1_toReal, hx_toReal, sub_self, zero_div] at hsl
    exact lt_irrefl 0 hsl

/-- The upper asymptotic slope $\beta_\phi$ of a Legendre-type generator is nonnegative
($0 \le \beta_\phi$). -/
theorem asymptoticSlopeRight_nonneg {φ : ℝ → EReal} (hφ : IsLegendreGenerator φ) :
    0 ≤ asymptoticSlopeRight φ := by
  have h1_int : (1 : ℝ) ∈ interior (scalarEffectiveDomain φ) := by
    rw [hφ.interior_effectiveDomain_eq_Ioi]; exact zero_lt_one
  calc
    (0 : EReal) = ((deriv (fun t ↦ (φ t).toReal) 1 : ℝ) : EReal) := by simp [hφ.deriv_one]
    _ ≤ asymptoticSlopeRight φ := le_sSup ⟨1, h1_int, rfl⟩

/-- For every $y \in (-\infty, \beta_\phi)$, $(\phi^*)'(y) > 0$. -/
theorem deriv_conjugate_pos {φ : ℝ → EReal} (hφ : IsLegendreGenerator φ)
    {y : ℝ} (hy : (y : EReal) < asymptoticSlopeRight φ) :
    0 < deriv (fun z ↦ (scalarFenchelConjugate φ z).toReal) y := by
  have hy_int : y ∈ interior (scalarEffectiveDomain (scalarFenchelConjugate φ)) := by
    rw [hφ.interior_effectiveDomain_conjugate_eq]; exact hy
  have hmem := hφ.toIsScalarLegendreType.deriv_conjugate_mem_interior hy_int
  rwa [hφ.interior_effectiveDomain_eq_Ioi] at hmem

/-- For every $x > 0$, $\phi'(x) < \beta_\phi$. -/
theorem deriv_lt_asymptoticSlopeRight {φ : ℝ → EReal} (hφ : IsLegendreGenerator φ)
    {x : ℝ} (hx : 0 < x) :
    ((deriv (fun t ↦ (φ t).toReal) x : ℝ) : EReal) < asymptoticSlopeRight φ := by
  have hx_int : x ∈ interior (scalarEffectiveDomain φ) := by
    rw [hφ.interior_effectiveDomain_eq_Ioi]; exact hx
  have hmem : deriv (fun t ↦ (φ t).toReal) x ∈
      interior (scalarEffectiveDomain (scalarFenchelConjugate φ)) := by
    rw [hφ.toIsScalarLegendreType.interior_effectiveDomain_conjugate,
      ← hφ.toIsScalarLegendreType.range_deriv_eq]
    exact ⟨x, hx_int, rfl⟩
  rwa [hφ.interior_effectiveDomain_conjugate_eq] at hmem

end IsLegendreGenerator

end Convex

