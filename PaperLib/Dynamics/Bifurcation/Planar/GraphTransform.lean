module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Invariant Circle Persistence via the Graph Transform

Complete metric space structure on `2π`-periodic `L`-Lipschitz radial graphs, compact embedded
polar curves homeomorphic to `Circle`, bi-Lipschitz inversion of `2π`-equivariant uniformly
monotone circle lifts, and the Graph Transform contraction theorem establishing existence,
uniqueness, surjectivity, and exponential annular attraction of invariant curves for perturbed
planar polar maps.

## Main declarations

- `Dynamics.PeriodicLipGraph`: bundled `2π`-periodic `L`-Lipschitz radial graphs taking values
  in `[a, b]`, with `FunLike`, `MetricSpace`, and `CompleteSpace` instances, pointwise distance
  bounds (`Dynamics.PeriodicLipGraph.dist_apply_le`,
  `Dynamics.PeriodicLipGraph.dist_le_of_forall`), and constant-graph inhabitation.
- `Dynamics.polarCurve`, `Dynamics.zero_not_mem_polarCurve`, `Dynamics.isCompact_polarCurve`,
  `Dynamics.circleHomeomorphPolarCurve`, `Dynamics.nonempty_circle_homeomorph_polarCurve`:
  embedded polar curve in `ℂ`, origin avoidance, compactness, and topological equivalence with
  `Circle`.
- `Dynamics.strictMono_of_uniformMono`, `Dynamics.surjective_of_uniformMono`,
  `Dynamics.bijective_of_uniformMono`, `Dynamics.uniformMonoEquiv`,
  `Dynamics.uniformMonoEquiv_symm_add_two_pi`, `Dynamics.abs_uniformMonoEquiv_symm_sub_le`:
  bi-Lipschitz inversion of `2π`-equivariant uniformly monotone lifts on `ℝ`.
- `Dynamics.graphTransform`, `Dynamics.graphTransform_apply`,
  `Dynamics.graphTransform_isFixedPt_iff`, `Dynamics.contractingWith_graphTransform`,
  `Dynamics.invariantPeriodicLipGraph`, `Dynamics.invariantPeriodicLipGraph_spec`,
  `Dynamics.invariantPeriodicLipGraph_eq`, `Dynamics.exists_invariant_periodicLipGraph`,
  `Dynamics.invariantPeriodicLipGraph_iterate_radial_le`,
  `Dynamics.exists_attracting_invariant_circle_of_polar`: Graph Transform contraction, unique
  invariant `PeriodicLipGraph`, one-step and iterated radial contraction, and attracting
  invariant circle in `ℂ`.
- `Dynamics.perturbedRotationRadius`, `Dynamics.perturbedRotationAngle`,
  `Dynamics.perturbedRotationComplex`, `Dynamics.exists_attracting_circle_perturbedRotation`,
  `Dynamics.zero_not_mem_polarCurve_half_three_halves`, `Dynamics.zero_mem_polarCurve_zero`:
  concrete coupled polar contraction and rotation witness on `[1/2, 3/2]` together with
  origin-exclusion and sharpness checks.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set
open scoped NNReal Topology

/-! ### 1. Space of `2π`-periodic `L`-Lipschitz radial graphs -/

section PeriodicLipGraph

/-- A $2\pi$-periodic $L$-Lipschitz radial graph $\gamma : \mathbb{R} \to [a, b]$. -/
@[ext]
structure PeriodicLipGraph (a b L : ℝ) where
  /-- Underlying radial function $\theta \mapsto \gamma(\theta)$. -/
  toFun : ℝ → ℝ
  /-- $2\pi$-periodicity $\gamma(\theta + 2\pi) = \gamma(\theta)$. -/
  periodic : Function.Periodic toFun (2 * Real.pi)
  /-- Annular range containment $\gamma(\theta) \in [a, b]$. -/
  mem_Icc : ∀ θ, toFun θ ∈ Set.Icc a b
  /-- Global $L$-Lipschitz bound $|\gamma(\theta_1) - \gamma(\theta_2)| \le L |\theta_1 -
  \theta_2|$. -/
  lipschitz : ∀ θ₁ θ₂, |toFun θ₁ - toFun θ₂| ≤ L * |θ₁ - θ₂|

namespace PeriodicLipGraph

/-- Function coercion instance for `PeriodicLipGraph`. -/
instance instFunLike {a b L : ℝ} : FunLike (PeriodicLipGraph a b L) ℝ ℝ where
  coe := PeriodicLipGraph.toFun
  coe_injective γ₁ γ₂ h := by
    cases γ₁
    cases γ₂
    congr

@[simp]
lemma toFun_eq_coe {a b L : ℝ} (γ : PeriodicLipGraph a b L) : γ.toFun = ⇑γ := rfl

@[simp, grind =]
lemma coe_mk {a b L : ℝ} (f : ℝ → ℝ) (hper : Function.Periodic f (2 * Real.pi))
    (hmem : ∀ θ, f θ ∈ Set.Icc a b) (hlip : ∀ θ₁ θ₂, |f θ₁ - f θ₂| ≤ L * |θ₁ - θ₂|) :
    ⇑(mk f hper hmem hlip : PeriodicLipGraph a b L) = f := rfl

@[simp]
lemma periodic_apply {a b L : ℝ} (γ : PeriodicLipGraph a b L) (θ : ℝ) :
    γ (θ + 2 * Real.pi) = γ θ :=
  γ.periodic θ

/-- Pointwise annular bound $\gamma(\theta) \in [a, b]$. -/
lemma mem_Icc_apply {a b L : ℝ} (γ : PeriodicLipGraph a b L) (θ : ℝ) :
    γ θ ∈ Set.Icc a b :=
  γ.mem_Icc θ

/-- Pointwise $L$-Lipschitz bound for a `PeriodicLipGraph`. -/
lemma lipschitz_apply {a b L : ℝ} (γ : PeriodicLipGraph a b L) (θ₁ θ₂ : ℝ) :
    |γ θ₁ - γ θ₂| ≤ L * |θ₁ - θ₂| :=
  γ.lipschitz θ₁ θ₂

/-- Any inhabited `PeriodicLipGraph a b L` forces $0 \le L$. -/
lemma nonneg_lip {a b L : ℝ} (γ : PeriodicLipGraph a b L) : 0 ≤ L := by
  have h := γ.lipschitz 0 1
  simpa using (abs_nonneg (γ 0 - γ 1)).trans h

/-- Any inhabited `PeriodicLipGraph a b L` forces $a \le b$. -/
lemma le_of_nonempty {a b L : ℝ} (γ : PeriodicLipGraph a b L) : a ≤ b :=
  (γ.mem_Icc 0).1.trans (γ.mem_Icc 0).2

/-- Bundled `LipschitzWith` witness for a `PeriodicLipGraph`. -/
lemma lipschitzWith {a b L : ℝ} (γ : PeriodicLipGraph a b L) :
    LipschitzWith ⟨L, γ.nonneg_lip⟩ γ := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact γ.lipschitz_apply θ₁ θ₂

/-- Continuity of a `PeriodicLipGraph`. -/
@[continuity, fun_prop]
lemma continuous {a b L : ℝ} (γ : PeriodicLipGraph a b L) : Continuous γ :=
  γ.lipschitzWith.continuous

/-- Constant radial graph $\theta \mapsto c$ for $c \in [a, b]$ and $0 \le L$. -/
def const (a b L c : ℝ) (hc : c ∈ Set.Icc a b) (hL : 0 ≤ L) : PeriodicLipGraph a b L where
  toFun := fun _ ↦ c
  periodic _ := rfl
  mem_Icc _ := hc
  lipschitz θ₁ θ₂ := by
    simp only [sub_self, abs_zero]
    positivity

@[simp, grind =]
lemma const_apply {a b L c : ℝ} (hc : c ∈ Set.Icc a b) (hL : 0 ≤ L) (θ : ℝ) :
    const a b L c hc hL θ = c := rfl

/-- Inhabitation of `PeriodicLipGraph a b L` when $a \le b$ and $0 \le L$. -/
lemma nonempty_of_le {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) :
    Nonempty (PeriodicLipGraph a b L) :=
  ⟨const a b L a (left_mem_Icc.mpr hab) hL⟩

/-- Pointwise separation of two `PeriodicLipGraph`s is bounded by $b - a$. -/
lemma abs_sub_le {a b L : ℝ} (γ₁ γ₂ : PeriodicLipGraph a b L) (θ : ℝ) :
    |γ₁ θ - γ₂ θ| ≤ b - a := by
  have h₁ := γ₁.mem_Icc_apply θ
  have h₂ := γ₂.mem_Icc_apply θ
  rw [Set.mem_Icc] at h₁ h₂
  exact abs_sub_le_iff.2 ⟨by linarith [h₁.2, h₂.1], by linarith [h₁.1, h₂.2]⟩

/-- The set of pointwise differences $\{|\gamma_1(\theta) - \gamma_2(\theta)|\}$ is bounded
above. -/
lemma bddAbove_range_abs_sub {a b L : ℝ} (γ₁ γ₂ : PeriodicLipGraph a b L) :
    BddAbove (Set.range fun θ ↦ |γ₁ θ - γ₂ θ|) :=
  ⟨b - a, by rintro _ ⟨θ, rfl⟩; exact abs_sub_le γ₁ γ₂ θ⟩

/-- Uniform supremum metric on `PeriodicLipGraph a b L`. -/
noncomputable instance instMetricSpace {a b L : ℝ} : MetricSpace (PeriodicLipGraph a b L) where
  dist γ₁ γ₂ := sSup (Set.range fun θ ↦ |γ₁ θ - γ₂ θ|)
  dist_self γ := by simp
  dist_comm γ₁ γ₂ := by simp only [abs_sub_comm]
  dist_triangle γ₁ γ₂ γ₃ := by
    have hle : ∀ γ₁ γ₂ : PeriodicLipGraph a b L, ∀ θ,
        |γ₁ θ - γ₂ θ| ≤ sSup (Set.range fun θ ↦ |γ₁ θ - γ₂ θ|) :=
      fun γ₁ γ₂ θ ↦ le_csSup (bddAbove_range_abs_sub γ₁ γ₂) ⟨θ, rfl⟩
    have hnn : ∀ γ₁ γ₂ : PeriodicLipGraph a b L,
        0 ≤ sSup (Set.range fun θ ↦ |γ₁ θ - γ₂ θ|) :=
      fun γ₁ γ₂ ↦ (abs_nonneg _).trans (hle γ₁ γ₂ 0)
    refine Real.sSup_le ?_ (add_nonneg (hnn γ₁ γ₂) (hnn γ₂ γ₃))
    rintro _ ⟨θ, rfl⟩
    calc
      |γ₁ θ - γ₃ θ| ≤ |γ₁ θ - γ₂ θ| + |γ₂ θ - γ₃ θ| := _root_.abs_sub_le _ _ _
      _ ≤ sSup (Set.range fun θ ↦ |γ₁ θ - γ₂ θ|) + sSup (Set.range fun θ ↦ |γ₂ θ - γ₃ θ|) :=
        add_le_add (hle γ₁ γ₂ θ) (hle γ₂ γ₃ θ)
  eq_of_dist_eq_zero {γ₁ γ₂} h := by
    refine DFunLike.ext γ₁ γ₂ fun θ ↦ ?_
    have h0 : |γ₁ θ - γ₂ θ| ≤ 0 :=
      h ▸ le_csSup (bddAbove_range_abs_sub γ₁ γ₂) ⟨θ, rfl⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))

/-- Definitional expansion of `dist` on `PeriodicLipGraph a b L`. -/
lemma dist_def {a b L : ℝ} (γ₁ γ₂ : PeriodicLipGraph a b L) :
    dist γ₁ γ₂ = sSup (Set.range fun θ ↦ |γ₁ θ - γ₂ θ|) := rfl

/-- Pointwise separation is bounded by the uniform distance on `PeriodicLipGraph a b L`. -/
lemma dist_apply_le {a b L : ℝ} (γ₁ γ₂ : PeriodicLipGraph a b L) (θ : ℝ) :
    |γ₁ θ - γ₂ θ| ≤ dist γ₁ γ₂ :=
  le_csSup (bddAbove_range_abs_sub γ₁ γ₂) ⟨θ, rfl⟩

/-- Uniform upper bound criterion for `dist` on `PeriodicLipGraph a b L`. -/
lemma dist_le_of_forall {a b L : ℝ} {γ₁ γ₂ : PeriodicLipGraph a b L} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ θ, |γ₁ θ - γ₂ θ| ≤ C) : dist γ₁ γ₂ ≤ C :=
  Real.sSup_le (by rintro _ ⟨θ, rfl⟩; exact h θ) hC

/-- Diameter bound `dist γ₁ γ₂ ≤ b - a` on `PeriodicLipGraph a b L`. -/
lemma dist_le_sub {a b L : ℝ} (γ₁ γ₂ : PeriodicLipGraph a b L) :
    dist γ₁ γ₂ ≤ b - a :=
  dist_le_of_forall (sub_nonneg.mpr γ₁.le_of_nonempty) (abs_sub_le γ₁ γ₂)

/-- Completeness of `PeriodicLipGraph a b L` under the supremum metric. -/
noncomputable instance instCompleteSpace {a b L : ℝ} : CompleteSpace (PeriodicLipGraph a b L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcau : ∀ θ : ℝ, CauchySeq fun n ↦ u n θ := by
    intro θ
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using dist_apply_le (u m) (u n) θ)
      (hN m hm n hn)
  have hlim : ∀ θ : ℝ, ∃ y : ℝ, Tendsto (fun n ↦ u n θ) atTop (𝓝 y) :=
    fun θ ↦ cauchySeq_tendsto_of_complete (hcau θ)
  let f : ℝ → ℝ := fun θ ↦ Classical.choose (hlim θ)
  have hf : ∀ θ : ℝ, Tendsto (fun n ↦ u n θ) atTop (𝓝 (f θ)) :=
    fun θ ↦ Classical.choose_spec (hlim θ)
  have hf_per : Function.Periodic f (2 * Real.pi) := by
    intro θ
    have hseq : (fun n ↦ u n (θ + 2 * Real.pi)) = fun n ↦ u n θ :=
      funext fun n ↦ (u n).periodic_apply θ
    have hshift : Tendsto (fun n ↦ u n θ) atTop (𝓝 (f (θ + 2 * Real.pi))) := by
      rw [← hseq]
      exact hf (θ + 2 * Real.pi)
    exact tendsto_nhds_unique hshift (hf θ)
  have hf_mem : ∀ θ : ℝ, f θ ∈ Set.Icc a b :=
    fun θ ↦ isClosed_Icc.mem_of_tendsto (hf θ) (Eventually.of_forall fun n ↦ (u n).mem_Icc θ)
  have hf_lip : ∀ θ₁ θ₂ : ℝ, |f θ₁ - f θ₂| ≤ L * |θ₁ - θ₂| := by
    intro θ₁ θ₂
    exact le_of_tendsto (((hf θ₁).sub (hf θ₂)).abs)
      (Eventually.of_forall fun n ↦ (u n).lipschitz θ₁ θ₂)
  refine ⟨⟨f, hf_per, hf_mem, hf_lip⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbound : ∀ θ : ℝ, |u n θ - f θ| ≤ ε / 2 := by
    intro θ
    refine le_of_tendsto ((tendsto_const_nhds.sub (hf θ)).abs) ?_
    rw [eventually_atTop]
    refine ⟨N, fun m hm ↦ ?_⟩
    exact (dist_apply_le (u n) (u m) θ).trans (hN n hn m hm).le
  exact lt_of_le_of_lt (dist_le_of_forall (half_pos hε).le hbound) (half_lt_self hε)

end PeriodicLipGraph

end PeriodicLipGraph

/-! ### 2. Embedded polar curve in `ℂ` and homeomorphism to `Circle` -/

section PolarCurve

/-- Embedded polar curve $\{\gamma(\theta) e^{i\theta} : \theta \in \mathbb{R}\} \subseteq
\mathbb{C}$ associated to a radial function $\gamma : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def polarCurve (γ : ℝ → ℝ) : Set ℂ :=
  Set.range (fun θ : ℝ ↦ (γ θ : ℂ) * Complex.exp (θ * Complex.I))

/-- Definitional expansion of `Dynamics.polarCurve`. -/
lemma polarCurve_def (γ : ℝ → ℝ) :
    polarCurve γ = Set.range (fun θ : ℝ ↦ (γ θ : ℂ) * Complex.exp (θ * Complex.I)) := rfl

/-- Membership characterization for `Dynamics.polarCurve`. -/
lemma mem_polarCurve_iff (γ : ℝ → ℝ) (z : ℂ) :
    z ∈ polarCurve γ ↔ ∃ θ : ℝ, (γ θ : ℂ) * Complex.exp (θ * Complex.I) = z := Iff.rfl

/-- A polar curve with everywhere strictly positive radius avoids $0 \in \mathbb{C}$. -/
theorem zero_not_mem_polarCurve {γ : ℝ → ℝ} (hγ : ∀ θ, 0 < γ θ) :
    (0 : ℂ) ∉ polarCurve γ := by
  rintro ⟨θ, hθ⟩
  have hmul : ((γ θ : ℂ)) * Complex.exp (θ * Complex.I) = 0 := hθ
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact (hγ θ).ne' (Complex.ofReal_eq_zero.mp h1)
  · exact Complex.exp_ne_zero _ h2

/-- Norm of any point on `polarCurve γ` when `γ` is nonnegative. -/
lemma norm_mem_polarCurve {γ : ℝ → ℝ} (hγ : ∀ θ, 0 ≤ γ θ) {z : ℂ} (hz : z ∈ polarCurve γ) :
    ∃ θ : ℝ, z = (γ θ : ℂ) * Complex.exp (θ * Complex.I) ∧ ‖z‖ = γ θ := by
  obtain ⟨θ, rfl⟩ := hz
  refine ⟨θ, rfl, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hγ θ),
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Compactness of `polarCurve γ` for continuous $2\pi$-periodic $\gamma$. -/
theorem isCompact_polarCurve {γ : ℝ → ℝ} (hcont : Continuous γ)
    (hper : Function.Periodic γ (2 * Real.pi)) : IsCompact (polarCurve γ) := by
  let f : ℝ → ℂ := fun θ ↦ (γ θ : ℂ) * Complex.exp (θ * Complex.I)
  have hf_cont : Continuous f := by fun_prop
  have hf_per : Function.Periodic f (2 * Real.pi) := by
    intro θ
    simp only [f, hper θ]
    have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add,
        show (2 * (Real.pi : ℂ)) * Complex.I = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  rw [polarCurve_def]
  change IsCompact (Set.range f)
  rw [← hf_per.image_Icc Real.two_pi_pos 0]
  exact isCompact_Icc.image hf_cont

/-- $2\pi$-periodicity of the lifted map $\theta \mapsto \gamma(\theta)e^{i\theta}$ into
`polarCurve γ`. -/
lemma periodic_polarCurvePoint {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * Real.pi)) :
    Function.Periodic
      (fun θ : ℝ ↦ (⟨(γ θ : ℂ) * Complex.exp (θ * Complex.I), θ, rfl⟩ : polarCurve γ))
      (2 * Real.pi) := by
  intro θ
  apply Subtype.ext
  simp only [hper θ]
  have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add,
      show (2 * (Real.pi : ℂ)) * Complex.I = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

/-- Explicit homeomorphism `Circle ≃ₜ polarCurve γ` for a continuous $2\pi$-periodic strictly
positive radial function $\gamma$. -/
noncomputable def circleHomeomorphPolarCurve {γ : ℝ → ℝ} (hcont : Continuous γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ θ, 0 < γ θ) :
    Circle ≃ₜ polarCurve γ := by
  let g : ℝ → polarCurve γ := fun θ ↦ ⟨(γ θ : ℂ) * Complex.exp (θ * Complex.I), θ, rfl⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  let qmap : AddCircle (2 * Real.pi) → polarCurve γ := (periodic_polarCurvePoint hper).lift
  have hqmap_cont : Continuous qmap := continuous_coinduced_dom.mpr hg_cont
  have hqmap_bij : Function.Bijective qmap := by
    constructor
    · intro x y hxy
      induction x using QuotientAddGroup.induction_on
      induction y using QuotientAddGroup.induction_on
      rename_i θ₁ θ₂
      have hval : (γ θ₁ : ℂ) * Complex.exp (θ₁ * Complex.I) =
          (γ θ₂ : ℂ) * Complex.exp (θ₂ * Complex.I) := congrArg Subtype.val hxy
      have hnorm : ‖(γ θ₁ : ℂ) * Complex.exp (θ₁ * Complex.I)‖ =
          ‖(γ θ₂ : ℂ) * Complex.exp (θ₂ * Complex.I)‖ := congrArg norm hval
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hpos θ₁), abs_of_pos (hpos θ₂),
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one] at hnorm
      have hexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) := by
        rw [hnorm] at hval
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hpos θ₂).ne') hval
      have hcexp : Circle.exp θ₁ = Circle.exp θ₂ := Circle.ext hexp
      have hadd : AddCircle.homeomorphCircle' (θ₁ : AddCircle (2 * Real.pi)) =
          AddCircle.homeomorphCircle' (θ₂ : AddCircle (2 * Real.pi)) := hcexp
      exact AddCircle.homeomorphCircle'.injective hadd
    · rintro ⟨z, θ, rfl⟩
      exact ⟨(θ : AddCircle (2 * Real.pi)), rfl⟩
  let φ : Circle → polarCurve γ := qmap ∘ AddCircle.homeomorphCircle'.symm
  have hφ_cont : Continuous φ := hqmap_cont.comp AddCircle.homeomorphCircle'.symm.continuous
  have hφ_bij : Function.Bijective φ := hqmap_bij.comp AddCircle.homeomorphCircle'.symm.bijective
  exact hφ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ_bij)

/-- Evaluation of `circleHomeomorphPolarCurve` at `Circle.exp θ`. -/
@[simp]
lemma circleHomeomorphPolarCurve_exp {γ : ℝ → ℝ} (hcont : Continuous γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ θ, 0 < γ θ) (θ : ℝ) :
    ((circleHomeomorphPolarCurve hcont hper hpos (Circle.exp θ) : polarCurve γ) : ℂ) =
      (γ θ : ℂ) * Complex.exp (θ * Complex.I) := by
  change (((periodic_polarCurvePoint hper).lift
    (AddCircle.homeomorphCircle'.symm (Circle.exp θ)) : polarCurve γ) : ℂ) = _
  rw [← AddCircle.homeomorphCircle'_apply_mk θ, AddCircle.homeomorphCircle'.symm_apply_apply]
  rfl

/-- Evaluation of `circleHomeomorphPolarCurve` at an arbitrary point `z : Circle`. -/
lemma circleHomeomorphPolarCurve_apply {γ : ℝ → ℝ} (hcont : Continuous γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ θ, 0 < γ θ) (z : Circle) :
    ((circleHomeomorphPolarCurve hcont hper hpos z : polarCurve γ) : ℂ) =
      (γ (Complex.arg z) : ℂ) * (z : ℂ) := by
  have hz : z = Circle.exp (Complex.arg z) := (Circle.exp_arg z).symm
  conv_lhs => rw [hz]
  rw [circleHomeomorphPolarCurve_exp, ← Circle.coe_exp, Circle.exp_arg]

/-- Existence of a homeomorphism `Circle ≃ₜ polarCurve γ` for continuous $2\pi$-periodic
strictly positive $\gamma$. -/
theorem nonempty_circle_homeomorph_polarCurve {γ : ℝ → ℝ} (hcont : Continuous γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ θ, 0 < γ θ) :
    Nonempty (Circle ≃ₜ polarCurve γ) :=
  ⟨circleHomeomorphPolarCurve hcont hper hpos⟩

end PolarCurve

/-! ### 3. Bi-Lipschitz inversion of `2π`-equivariant monotone circle lifts -/

section UniformMonoLift

/-- A uniformly monotone map `h : ℝ → ℝ` with slope at least `μ > 0` is strictly monotone. -/
theorem strictMono_of_uniformMono {h : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hmono : ∀ θ₁ θ₂, θ₁ ≤ θ₂ → μ * (θ₂ - θ₁) ≤ h θ₂ - h θ₁) : StrictMono h := by
  intro θ₁ θ₂ hlt
  have hle := hmono θ₁ θ₂ hlt.le
  have hpos : 0 < μ * (θ₂ - θ₁) := mul_pos hμ (sub_pos.mpr hlt)
  linarith

/-- Pointwise inverse-Lipschitz lower bound for a uniformly monotone map on `ℝ`. -/
lemma abs_sub_le_inv_mul_of_uniformMono {h : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hmono : ∀ θ₁ θ₂, θ₁ ≤ θ₂ → μ * (θ₂ - θ₁) ≤ h θ₂ - h θ₁) (θ₁ θ₂ : ℝ) :
    |θ₁ - θ₂| ≤ (1 / μ) * |h θ₁ - h θ₂| := by
  have hmul : μ * |θ₁ - θ₂| ≤ |h θ₁ - h θ₂| := by
    rcases le_total θ₁ θ₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      calc
        μ * (θ₂ - θ₁) ≤ h θ₂ - h θ₁ := hmono θ₁ θ₂ hle
        _ ≤ |h θ₂ - h θ₁| := le_abs_self _
        _ = |h θ₁ - h θ₂| := abs_sub_comm _ _
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      calc
        μ * (θ₁ - θ₂) ≤ h θ₁ - h θ₂ := hmono θ₂ θ₁ hle
        _ ≤ |h θ₁ - h θ₂| := le_abs_self _
  rw [one_div_mul_eq_div, le_div_iff₀' hμ]
  exact hmul

/-- A continuous uniformly monotone map on `ℝ` with slope at least `μ > 0` is surjective. -/
theorem surjective_of_uniformMono {h : ℝ → ℝ} {μ : ℝ} (hc : Continuous h) (hμ : 0 < μ)
    (hmono : ∀ θ₁ θ₂, θ₁ ≤ θ₂ → μ * (θ₂ - θ₁) ≤ h θ₂ - h θ₁) :
    Function.Surjective h := by
  intro φ
  let R : ℝ := |φ - h 0| / μ + 1
  have hR_pos : 0 < R := by positivity
  have hμR : |φ - h 0| ≤ μ * R := by
    dsimp only [R]
    rw [mul_add, mul_div_cancel₀ _ hμ.ne', mul_one]
    linarith
  have hlo : h (-R) ≤ φ := by
    have hstep := hmono (-R) 0 (by linarith)
    rw [sub_neg_eq_add, zero_add] at hstep
    have habs : h 0 - φ ≤ |φ - h 0| := by simpa [abs_sub_comm] using le_abs_self (h 0 - φ)
    linarith
  have hhi : φ ≤ h R := by
    have hstep := hmono 0 R hR_pos.le
    rw [sub_zero] at hstep
    have habs : φ - h 0 ≤ |φ - h 0| := le_abs_self _
    linarith
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hc.continuousOn ⟨hlo, hhi⟩
  exact ⟨θ, hθ⟩

/-- A continuous uniformly monotone map on `ℝ` with slope at least `μ > 0` is bijective. -/
theorem bijective_of_uniformMono {h : ℝ → ℝ} {μ : ℝ} (hc : Continuous h) (hμ : 0 < μ)
    (hmono : ∀ θ₁ θ₂, θ₁ ≤ θ₂ → μ * (θ₂ - θ₁) ≤ h θ₂ - h θ₁) :
    Function.Bijective h :=
  ⟨(strictMono_of_uniformMono hμ hmono).injective, surjective_of_uniformMono hc hμ hmono⟩

/-- Bundled equivalence `ℝ ≃ ℝ` for a continuous uniformly monotone map with slope `μ > 0`. -/
noncomputable def uniformMonoEquiv {h : ℝ → ℝ} {μ : ℝ} (hc : Continuous h) (hμ : 0 < μ)
    (hmono : ∀ θ₁ θ₂, θ₁ ≤ θ₂ → μ * (θ₂ - θ₁) ≤ h θ₂ - h θ₁) : ℝ ≃ ℝ :=
  Equiv.ofBijective h (bijective_of_uniformMono hc hμ hmono)

@[simp]
lemma coe_uniformMonoEquiv {h : ℝ → ℝ} {μ : ℝ} (hc : Continuous h) (hμ : 0 < μ)
    (hmono : ∀ θ₁ θ₂, θ₁ ≤ θ₂ → μ * (θ₂ - θ₁) ≤ h θ₂ - h θ₁) :
    ⇑(uniformMonoEquiv hc hμ hmono) = h := rfl

/-- Equivariance $h^{-1}(\varphi + 2\pi) = h^{-1}(\varphi) + 2\pi$ for a $2\pi$-equivariant
uniformly monotone circle lift. -/
theorem uniformMonoEquiv_symm_add_two_pi {h : ℝ → ℝ} {μ : ℝ} (hc : Continuous h) (hμ : 0 < μ)
    (hmono : ∀ θ₁ θ₂, θ₁ ≤ θ₂ → μ * (θ₂ - θ₁) ≤ h θ₂ - h θ₁)
    (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ + 2 * Real.pi) (φ : ℝ) :
    (uniformMonoEquiv hc hμ hmono).symm (φ + 2 * Real.pi) =
      (uniformMonoEquiv hc hμ hmono).symm φ + 2 * Real.pi := by
  let e := uniformMonoEquiv hc hμ hmono
  apply e.injective
  change h (e.symm (φ + 2 * Real.pi)) = h (e.symm φ + 2 * Real.pi)
  rw [hper, show h (e.symm (φ + 2 * Real.pi)) = e (e.symm (φ + 2 * Real.pi)) from rfl,
    show h (e.symm φ) = e (e.symm φ) from rfl, e.apply_symm_apply, e.apply_symm_apply]

/-- $(1/\mu)$-Lipschitz bound for the inverse of a uniformly monotone map on `ℝ`. -/
theorem abs_uniformMonoEquiv_symm_sub_le {h : ℝ → ℝ} {μ : ℝ} (hc : Continuous h) (hμ : 0 < μ)
    (hmono : ∀ θ₁ θ₂, θ₁ ≤ θ₂ → μ * (θ₂ - θ₁) ≤ h θ₂ - h θ₁) (φ₁ φ₂ : ℝ) :
    |(uniformMonoEquiv hc hμ hmono).symm φ₁ - (uniformMonoEquiv hc hμ hmono).symm φ₂| ≤
      (1 / μ) * |φ₁ - φ₂| := by
  let e := uniformMonoEquiv hc hμ hmono
  have h1 : h (e.symm φ₁) = φ₁ := e.apply_symm_apply φ₁
  have h2 : h (e.symm φ₂) = φ₂ := e.apply_symm_apply φ₂
  simpa [h1, h2] using abs_sub_le_inv_mul_of_uniformMono hμ hmono (e.symm φ₁) (e.symm φ₂)

end UniformMonoLift

/-! ### 4. Graph Transform contraction & invariant circle theorem -/

section GraphTransform

/-- Continuity of the induced angle map $\theta \mapsto \Phi'(\gamma(\theta), \theta)$ along a
radial graph $\gamma$. -/
lemma angleMap_continuous {Φ' : ℝ → ℝ → ℝ} {a b L c_θr : ℝ}
    (hL : 0 ≤ L) (hc_θr : 0 ≤ c_θr)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (γ : PeriodicLipGraph a b L) :
    Continuous (fun θ ↦ Φ' (γ θ) θ) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont₀ : ContinuousAt (Φ' (γ θ₀)) θ₀ := (hΦ_cont (γ θ₀) (γ.mem_Icc θ₀)).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont₀ (ε / 2) (half_pos hε)
  let δ₂ : ℝ := (ε / 2) / (c_θr * L + 1)
  have hden_pos : 0 < c_θr * L + 1 := by positivity
  have hδ₂_pos : 0 < δ₂ := div_pos (half_pos hε) hden_pos
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun {θ} hθ ↦ ?_⟩
  have hθ₁ : dist θ θ₀ < δ₁ := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθ₂ : dist θ θ₀ < δ₂ := lt_of_lt_of_le hθ (min_le_right _ _)
  have hterm₁ : |Φ' (γ θ) θ - Φ' (γ θ₀) θ| ≤ c_θr * L * |θ - θ₀| := by
    calc
      |Φ' (γ θ) θ - Φ' (γ θ₀) θ| ≤ c_θr * |γ θ - γ θ₀| :=
        hΦ_lip_r (γ θ) (γ.mem_Icc θ) (γ θ₀) (γ.mem_Icc θ₀) θ
      _ ≤ c_θr * (L * |θ - θ₀|) := mul_le_mul_of_nonneg_left (γ.lipschitz θ θ₀) hc_θr
      _ = c_θr * L * |θ - θ₀| := (mul_assoc _ _ _).symm
  have hterm₁_lt : |Φ' (γ θ) θ - Φ' (γ θ₀) θ| < ε / 2 := by
    have hmul : c_θr * L * |θ - θ₀| ≤ (c_θr * L + 1) * |θ - θ₀| := by
      have h0 : 0 ≤ |θ - θ₀| := abs_nonneg _
      nlinarith
    have hlt' : (c_θr * L + 1) * |θ - θ₀| < (c_θr * L + 1) * δ₂ :=
      mul_lt_mul_of_pos_left (by simpa [Real.dist_eq] using hθ₂) hden_pos
    have hcancel : (c_θr * L + 1) * δ₂ = ε / 2 := mul_div_cancel₀ _ hden_pos.ne'
    linarith
  have hterm₂ : |Φ' (γ θ₀) θ - Φ' (γ θ₀) θ₀| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₁ hθ₁
  have htri : |Φ' (γ θ) θ - Φ' (γ θ₀) θ₀| ≤
      |Φ' (γ θ) θ - Φ' (γ θ₀) θ| + |Φ' (γ θ₀) θ - Φ' (γ θ₀) θ₀| :=
    abs_sub_le _ _ _
  rw [Real.dist_eq]
  linarith

/-- Uniform monotonicity of the induced angle map $\theta \mapsto \Phi'(\gamma(\theta), \theta)$
with slope $m_\theta - c_{\theta r} L$. -/
lemma angleMap_uniformMono {Φ' : ℝ → ℝ → ℝ} {a b L c_θr m_θ : ℝ}
    (hc_θr : 0 ≤ c_θr)
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (γ : PeriodicLipGraph a b L) :
    ∀ θ₁ θ₂, θ₁ ≤ θ₂ →
      (m_θ - c_θr * L) * (θ₂ - θ₁) ≤ Φ' (γ θ₂) θ₂ - Φ' (γ θ₁) θ₁ := by
  intro θ₁ θ₂ hle
  have h1 : m_θ * (θ₂ - θ₁) ≤ Φ' (γ θ₁) θ₂ - Φ' (γ θ₁) θ₁ :=
    hΦ_mono (γ θ₁) (γ.mem_Icc θ₁) θ₁ θ₂ hle
  have h2 : |Φ' (γ θ₂) θ₂ - Φ' (γ θ₁) θ₂| ≤ c_θr * L * (θ₂ - θ₁) := by
    calc
      |Φ' (γ θ₂) θ₂ - Φ' (γ θ₁) θ₂| ≤ c_θr * |γ θ₂ - γ θ₁| :=
        hΦ_lip_r (γ θ₂) (γ.mem_Icc θ₂) (γ θ₁) (γ.mem_Icc θ₁) θ₂
      _ ≤ c_θr * (L * |θ₂ - θ₁|) := mul_le_mul_of_nonneg_left (γ.lipschitz θ₂ θ₁) hc_θr
      _ = c_θr * L * (θ₂ - θ₁) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle), mul_assoc]
  have h2' : -(c_θr * L * (θ₂ - θ₁)) ≤ Φ' (γ θ₂) θ₂ - Φ' (γ θ₁) θ₂ :=
    (abs_le.mp h2).1
  linarith

/-- $2\pi$-equivariance of $\theta \mapsto \Phi'(\gamma(\theta), \theta)$ along a periodic graph
$\gamma$. -/
lemma angleMap_add_two_pi {Φ' : ℝ → ℝ → ℝ} {a b L : ℝ}
    (hΦ_per : ∀ r ∈ Set.Icc a b, ∀ θ, Φ' r (θ + 2 * Real.pi) = Φ' r θ + 2 * Real.pi)
    (γ : PeriodicLipGraph a b L) (θ : ℝ) :
    Φ' (γ (θ + 2 * Real.pi)) (θ + 2 * Real.pi) = Φ' (γ θ) θ + 2 * Real.pi := by
  rw [γ.periodic_apply, hΦ_per (γ θ) (γ.mem_Icc θ) θ]

/-- Induced $2\pi$-equivariant homeomorphic lift $\theta \mapsto \Phi'(\gamma(\theta), \theta)$
for a radial graph $\gamma \in \mathrm{PeriodicLipGraph}(a, b, L)$. -/
noncomputable def graphTransformAngleEquiv {Φ' : ℝ → ℝ → ℝ} {a b L c_θr m_θ : ℝ}
    (hL : 0 ≤ L) (hc_θr : 0 ≤ c_θr)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L) (γ : PeriodicLipGraph a b L) : ℝ ≃ ℝ :=
  uniformMonoEquiv (angleMap_continuous hL hc_θr hΦ_cont hΦ_lip_r γ) hμ_pos
    (angleMap_uniformMono hc_θr hΦ_mono hΦ_lip_r γ)

@[simp]
lemma graphTransformAngleEquiv_apply {Φ' : ℝ → ℝ → ℝ} {a b L c_θr m_θ : ℝ}
    (hL : 0 ≤ L) (hc_θr : 0 ≤ c_θr)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L) (γ : PeriodicLipGraph a b L) (θ : ℝ) :
    graphTransformAngleEquiv hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ θ = Φ' (γ θ) θ := rfl

/-- Inversion identity $\Phi'(\gamma(e^{-1}(\varphi)), e^{-1}(\varphi)) = \varphi$ for
`graphTransformAngleEquiv`. -/
lemma graphTransformAngleEquiv_apply_symm_apply {Φ' : ℝ → ℝ → ℝ} {a b L c_θr m_θ : ℝ}
    (hL : 0 ≤ L) (hc_θr : 0 ≤ c_θr)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L) (γ : PeriodicLipGraph a b L) (φ : ℝ) :
    Φ' (γ ((graphTransformAngleEquiv hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ).symm φ))
      ((graphTransformAngleEquiv hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ).symm φ) = φ :=
  (graphTransformAngleEquiv hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ).apply_symm_apply φ

/-- The Graph Transform operator $\mathcal{T}$ acting on $2\pi$-periodic $L$-Lipschitz radial
graphs $\gamma \in \mathrm{PeriodicLipGraph}(a, b, L)$ via
$(\mathcal{T}\gamma)(\varphi) = R'(\gamma(\theta_\gamma(\varphi)), \theta_\gamma(\varphi))$
where $\Phi'(\gamma(\theta_\gamma(\varphi)), \theta_\gamma(\varphi)) = \varphi$. -/
noncomputable def graphTransform {R' Φ' : ℝ → ℝ → ℝ} {a b L κ c_rθ c_θr m_θ : ℝ}
    (hL : 0 ≤ L) (hκ_nonneg : 0 ≤ κ) (hc_rθ : 0 ≤ c_rθ) (hc_θr : 0 ≤ c_θr)
    (hR_per : ∀ r ∈ Set.Icc a b, Function.Periodic (R' r) (2 * Real.pi))
    (hΦ_per : ∀ r ∈ Set.Icc a b, ∀ θ, Φ' r (θ + 2 * Real.pi) = Φ' r θ + 2 * Real.pi)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hR_mem : ∀ r ∈ Set.Icc a b, ∀ θ, R' r θ ∈ Set.Icc a b)
    (hR_lip : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ₁ θ₂,
      |R' r₁ θ₁ - R' r₂ θ₂| ≤ κ * |r₁ - r₂| + c_rθ * |θ₁ - θ₂|)
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L)
    (hL_inv : κ * L + c_rθ ≤ L * (m_θ - c_θr * L))
    (γ : PeriodicLipGraph a b L) : PeriodicLipGraph a b L :=
  let e := graphTransformAngleEquiv hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ
  let ψ := e.symm
  { toFun := fun φ ↦ R' (γ (ψ φ)) (ψ φ)
    periodic := fun φ ↦ by
      have hψ : ψ (φ + 2 * Real.pi) = ψ φ + 2 * Real.pi :=
        uniformMonoEquiv_symm_add_two_pi (angleMap_continuous hL hc_θr hΦ_cont hΦ_lip_r γ) hμ_pos
          (angleMap_uniformMono hc_θr hΦ_mono hΦ_lip_r γ) (angleMap_add_two_pi hΦ_per γ) φ
      dsimp only
      rw [hψ, γ.periodic_apply, hR_per (γ (ψ φ)) (γ.mem_Icc (ψ φ)) (ψ φ)]
    mem_Icc := fun φ ↦ hR_mem (γ (ψ φ)) (γ.mem_Icc (ψ φ)) (ψ φ)
    lipschitz := fun φ₁ φ₂ ↦ by
      have h1 : |R' (γ (ψ φ₁)) (ψ φ₁) - R' (γ (ψ φ₂)) (ψ φ₂)| ≤
          κ * |γ (ψ φ₁) - γ (ψ φ₂)| + c_rθ * |ψ φ₁ - ψ φ₂| :=
        hR_lip (γ (ψ φ₁)) (γ.mem_Icc _) (γ (ψ φ₂)) (γ.mem_Icc _) (ψ φ₁) (ψ φ₂)
      have h2 : κ * |γ (ψ φ₁) - γ (ψ φ₂)| + c_rθ * |ψ φ₁ - ψ φ₂| ≤
          (κ * L + c_rθ) * |ψ φ₁ - ψ φ₂| := by
        have := mul_le_mul_of_nonneg_left (γ.lipschitz_apply (ψ φ₁) (ψ φ₂)) hκ_nonneg
        linarith
      have h3 : (κ * L + c_rθ) * |ψ φ₁ - ψ φ₂| ≤
          (κ * L + c_rθ) * ((1 / (m_θ - c_θr * L)) * |φ₁ - φ₂|) := by
        have hpos : 0 ≤ κ * L + c_rθ := by positivity
        exact mul_le_mul_of_nonneg_left
          (abs_uniformMonoEquiv_symm_sub_le (angleMap_continuous hL hc_θr hΦ_cont hΦ_lip_r γ)
            hμ_pos (angleMap_uniformMono hc_θr hΦ_mono hΦ_lip_r γ) φ₁ φ₂) hpos
      have h4 : (κ * L + c_rθ) * (1 / (m_θ - c_θr * L)) ≤ L := by
        rw [mul_one_div, div_le_iff₀ hμ_pos]
        exact hL_inv
      calc
        |R' (γ (ψ φ₁)) (ψ φ₁) - R' (γ (ψ φ₂)) (ψ φ₂)| ≤
            (κ * L + c_rθ) * ((1 / (m_θ - c_θr * L)) * |φ₁ - φ₂|) := h1.trans (h2.trans h3)
        _ = ((κ * L + c_rθ) * (1 / (m_θ - c_θr * L))) * |φ₁ - φ₂| := (mul_assoc _ _ _).symm
        _ ≤ L * |φ₁ - φ₂| := mul_le_mul_of_nonneg_right h4 (abs_nonneg _) }

/-- Evaluation formula for `Dynamics.graphTransform` at angle `φ`. -/
@[simp, grind =]
lemma graphTransform_apply {R' Φ' : ℝ → ℝ → ℝ} {a b L κ c_rθ c_θr m_θ : ℝ}
    (hL : 0 ≤ L) (hκ_nonneg : 0 ≤ κ) (hc_rθ : 0 ≤ c_rθ) (hc_θr : 0 ≤ c_θr)
    (hR_per : ∀ r ∈ Set.Icc a b, Function.Periodic (R' r) (2 * Real.pi))
    (hΦ_per : ∀ r ∈ Set.Icc a b, ∀ θ, Φ' r (θ + 2 * Real.pi) = Φ' r θ + 2 * Real.pi)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hR_mem : ∀ r ∈ Set.Icc a b, ∀ θ, R' r θ ∈ Set.Icc a b)
    (hR_lip : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ₁ θ₂,
      |R' r₁ θ₁ - R' r₂ θ₂| ≤ κ * |r₁ - r₂| + c_rθ * |θ₁ - θ₂|)
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L)
    (hL_inv : κ * L + c_rθ ≤ L * (m_θ - c_θr * L))
    (γ : PeriodicLipGraph a b L) (φ : ℝ) :
    graphTransform hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont hR_mem hR_lip
        hΦ_mono hΦ_lip_r hμ_pos hL_inv γ φ =
      R' (γ ((graphTransformAngleEquiv hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ).symm φ))
        ((graphTransformAngleEquiv hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ).symm φ) := rfl

/-- Characterization of fixed points of `Dynamics.graphTransform` as invariant graphs satisfying
$R'(\gamma(\theta), \theta) = \gamma(\Phi'(\gamma(\theta), \theta))$ for all $\theta$. -/
theorem graphTransform_isFixedPt_iff {R' Φ' : ℝ → ℝ → ℝ} {a b L κ c_rθ c_θr m_θ : ℝ}
    (hL : 0 ≤ L) (hκ_nonneg : 0 ≤ κ) (hc_rθ : 0 ≤ c_rθ) (hc_θr : 0 ≤ c_θr)
    (hR_per : ∀ r ∈ Set.Icc a b, Function.Periodic (R' r) (2 * Real.pi))
    (hΦ_per : ∀ r ∈ Set.Icc a b, ∀ θ, Φ' r (θ + 2 * Real.pi) = Φ' r θ + 2 * Real.pi)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hR_mem : ∀ r ∈ Set.Icc a b, ∀ θ, R' r θ ∈ Set.Icc a b)
    (hR_lip : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ₁ θ₂,
      |R' r₁ θ₁ - R' r₂ θ₂| ≤ κ * |r₁ - r₂| + c_rθ * |θ₁ - θ₂|)
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L)
    (hL_inv : κ * L + c_rθ ≤ L * (m_θ - c_θr * L))
    (γ : PeriodicLipGraph a b L) :
    IsFixedPt (graphTransform hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont hR_mem hR_lip
      hΦ_mono hΦ_lip_r hμ_pos hL_inv) γ ↔
      ∀ θ, R' (γ θ) θ = γ (Φ' (γ θ) θ) := by
  let e := graphTransformAngleEquiv hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ
  constructor
  · intro hfix θ
    have hval := DFunLike.congr_fun hfix (Φ' (γ θ) θ)
    rw [graphTransform_apply] at hval
    have hsymm : e.symm (Φ' (γ θ) θ) = θ := by
      change e.symm (e θ) = θ
      exact e.symm_apply_apply θ
    simpa [e, hsymm] using hval
  · intro hinv
    refine DFunLike.ext _ _ fun φ ↦ ?_
    rw [graphTransform_apply]
    let θ := e.symm φ
    have hφ : Φ' (γ θ) θ = φ :=
      graphTransformAngleEquiv_apply_symm_apply hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ φ
    change R' (γ θ) θ = γ φ
    rw [hinv θ, hφ]

/-- The Graph Transform `Dynamics.graphTransform` is a contraction on `PeriodicLipGraph a b L`
with Lipschitz factor $q = \kappa + (\kappa L + c_{r\theta}) \frac{c_{\theta r}}{m_\theta -
c_{\theta r} L} < 1$. -/
theorem contractingWith_graphTransform {R' Φ' : ℝ → ℝ → ℝ} {a b L κ c_rθ c_θr m_θ : ℝ}
    (hL : 0 ≤ L) (hκ_nonneg : 0 ≤ κ) (hc_rθ : 0 ≤ c_rθ) (hc_θr : 0 ≤ c_θr)
    (hR_per : ∀ r ∈ Set.Icc a b, Function.Periodic (R' r) (2 * Real.pi))
    (hΦ_per : ∀ r ∈ Set.Icc a b, ∀ θ, Φ' r (θ + 2 * Real.pi) = Φ' r θ + 2 * Real.pi)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hR_mem : ∀ r ∈ Set.Icc a b, ∀ θ, R' r θ ∈ Set.Icc a b)
    (hR_lip : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ₁ θ₂,
      |R' r₁ θ₁ - R' r₂ θ₂| ≤ κ * |r₁ - r₂| + c_rθ * |θ₁ - θ₂|)
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L)
    (hL_inv : κ * L + c_rθ ≤ L * (m_θ - c_θr * L))
    (hq_lt : κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L)) < 1) :
    ContractingWith
      ⟨κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L)), by positivity⟩
      (graphTransform hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont hR_mem hR_lip
        hΦ_mono hΦ_lip_r hμ_pos hL_inv) := by
  let q : ℝ := κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L))
  have hq_nonneg : 0 ≤ q := by positivity
  refine ⟨NNReal.coe_lt_one.mp hq_lt, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ ?_
  let T := graphTransform hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont hR_mem hR_lip
    hΦ_mono hΦ_lip_r hμ_pos hL_inv
  change dist (T γ₁) (T γ₂) ≤ q * dist γ₁ γ₂
  refine PeriodicLipGraph.dist_le_of_forall (mul_nonneg hq_nonneg dist_nonneg) fun φ ↦ ?_
  let e₁ := graphTransformAngleEquiv hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ₁
  let e₂ := graphTransformAngleEquiv hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ₂
  let θ₁ : ℝ := e₁.symm φ
  let θ₂ : ℝ := e₂.symm φ
  have hφ₁ : Φ' (γ₁ θ₁) θ₁ = φ :=
    graphTransformAngleEquiv_apply_symm_apply hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ₁ φ
  have hφ₂ : Φ' (γ₂ θ₂) θ₂ = φ :=
    graphTransformAngleEquiv_apply_symm_apply hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ₂ φ
  have hθ_diff : |θ₁ - θ₂| ≤ (c_θr / (m_θ - c_θr * L)) * dist γ₁ γ₂ := by
    have hstep := abs_sub_le_inv_mul_of_uniformMono hμ_pos
      (angleMap_uniformMono hc_θr hΦ_mono hΦ_lip_r γ₂) θ₁ θ₂
    have heq : Φ' (γ₂ θ₁) θ₁ - Φ' (γ₂ θ₂) θ₂ = Φ' (γ₂ θ₁) θ₁ - Φ' (γ₁ θ₁) θ₁ := by
      rw [hφ₂, hφ₁]
    have hlip : |Φ' (γ₂ θ₁) θ₁ - Φ' (γ₁ θ₁) θ₁| ≤ c_θr * dist γ₁ γ₂ := by
      calc
        |Φ' (γ₂ θ₁) θ₁ - Φ' (γ₁ θ₁) θ₁| ≤ c_θr * |γ₂ θ₁ - γ₁ θ₁| :=
          hΦ_lip_r (γ₂ θ₁) (γ₂.mem_Icc _) (γ₁ θ₁) (γ₁.mem_Icc _) θ₁
        _ = c_θr * |γ₁ θ₁ - γ₂ θ₁| := by rw [abs_sub_comm]
        _ ≤ c_θr * dist γ₁ γ₂ :=
          mul_le_mul_of_nonneg_left (PeriodicLipGraph.dist_apply_le γ₁ γ₂ θ₁) hc_θr
    rw [heq] at hstep
    calc
      |θ₁ - θ₂| ≤ (1 / (m_θ - c_θr * L)) * (c_θr * dist γ₁ γ₂) :=
        hstep.trans (mul_le_mul_of_nonneg_left hlip (by positivity))
      _ = (c_θr / (m_θ - c_θr * L)) * dist γ₁ γ₂ := by ring
  have hr_diff : |γ₁ θ₁ - γ₂ θ₂| ≤ dist γ₁ γ₂ + L * |θ₁ - θ₂| := by
    calc
      |γ₁ θ₁ - γ₂ θ₂| ≤ |γ₁ θ₁ - γ₂ θ₁| + |γ₂ θ₁ - γ₂ θ₂| := abs_sub_le _ _ _
      _ ≤ dist γ₁ γ₂ + L * |θ₁ - θ₂| :=
        add_le_add (PeriodicLipGraph.dist_apply_le γ₁ γ₂ θ₁) (γ₂.lipschitz θ₁ θ₂)
  have hR_bound : |R' (γ₁ θ₁) θ₁ - R' (γ₂ θ₂) θ₂| ≤
      κ * |γ₁ θ₁ - γ₂ θ₂| + c_rθ * |θ₁ - θ₂| :=
    hR_lip (γ₁ θ₁) (γ₁.mem_Icc _) (γ₂ θ₂) (γ₂.mem_Icc _) θ₁ θ₂
  have hcomb : κ * |γ₁ θ₁ - γ₂ θ₂| + c_rθ * |θ₁ - θ₂| ≤
      κ * dist γ₁ γ₂ + (κ * L + c_rθ) * |θ₁ - θ₂| := by
    have := mul_le_mul_of_nonneg_left hr_diff hκ_nonneg
    linarith
  have hlast : κ * dist γ₁ γ₂ + (κ * L + c_rθ) * |θ₁ - θ₂| ≤ q * dist γ₁ γ₂ := by
    have hpos : 0 ≤ κ * L + c_rθ := by positivity
    have := mul_le_mul_of_nonneg_left hθ_diff hpos
    dsimp only [q]
    linarith
  dsimp only [T]
  rw [graphTransform_apply, graphTransform_apply]
  exact hR_bound.trans (hcomb.trans hlast)

private lemma one_step_contraction_of_isFixedPt {R' Φ' : ℝ → ℝ → ℝ} {a b L κ c_rθ c_θr m_θ : ℝ}
    (hL : 0 ≤ L) (hκ_nonneg : 0 ≤ κ) (hc_rθ : 0 ≤ c_rθ) (hc_θr : 0 ≤ c_θr)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hR_lip : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ₁ θ₂,
      |R' r₁ θ₁ - R' r₂ θ₂| ≤ κ * |r₁ - r₂| + c_rθ * |θ₁ - θ₂|)
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L)
    (γ : PeriodicLipGraph a b L)
    (hinv : ∀ θ, R' (γ θ) θ = γ (Φ' (γ θ) θ))
    {r : ℝ} (hr : r ∈ Set.Icc a b) (θ : ℝ) :
    |R' r θ - γ (Φ' r θ)| ≤
      (κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L))) * |r - γ θ| := by
  let e := graphTransformAngleEquiv hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ
  let θ' : ℝ := e.symm (Φ' r θ)
  have hθ'_eq : Φ' (γ θ') θ' = Φ' r θ :=
    graphTransformAngleEquiv_apply_symm_apply hL hc_θr hΦ_cont hΦ_mono hΦ_lip_r hμ_pos γ (Φ' r θ)
  have hγ_val : γ (Φ' r θ) = R' (γ θ') θ' := by
    rw [← hθ'_eq, hinv θ']
  have hθ_diff : |θ - θ'| ≤ (c_θr / (m_θ - c_θr * L)) * |r - γ θ| := by
    have hstep := abs_sub_le_inv_mul_of_uniformMono hμ_pos
      (angleMap_uniformMono hc_θr hΦ_mono hΦ_lip_r γ) θ θ'
    have heq : Φ' (γ θ) θ - Φ' (γ θ') θ' = Φ' (γ θ) θ - Φ' r θ := by rw [hθ'_eq]
    have hlip : |Φ' (γ θ) θ - Φ' r θ| ≤ c_θr * |r - γ θ| := by
      calc
        |Φ' (γ θ) θ - Φ' r θ| ≤ c_θr * |γ θ - r| := hΦ_lip_r (γ θ) (γ.mem_Icc θ) r hr θ
        _ = c_θr * |r - γ θ| := by rw [abs_sub_comm]
    rw [heq] at hstep
    calc
      |θ - θ'| ≤ (1 / (m_θ - c_θr * L)) * (c_θr * |r - γ θ|) :=
        hstep.trans (mul_le_mul_of_nonneg_left hlip (by positivity))
      _ = (c_θr / (m_θ - c_θr * L)) * |r - γ θ| := by ring
  have hr_diff : |r - γ θ'| ≤ |r - γ θ| + L * |θ - θ'| := by
    calc
      |r - γ θ'| ≤ |r - γ θ| + |γ θ - γ θ'| := abs_sub_le _ _ _
      _ ≤ |r - γ θ| + L * |θ - θ'| := add_le_add le_rfl (γ.lipschitz θ θ')
  rw [hγ_val]
  have hR_bound : |R' r θ - R' (γ θ') θ'| ≤ κ * |r - γ θ'| + c_rθ * |θ - θ'| :=
    hR_lip r hr (γ θ') (γ.mem_Icc θ') θ θ'
  have hcomb : κ * |r - γ θ'| + c_rθ * |θ - θ'| ≤
      κ * |r - γ θ| + (κ * L + c_rθ) * |θ - θ'| := by
    have := mul_le_mul_of_nonneg_left hr_diff hκ_nonneg
    linarith
  have hlast : κ * |r - γ θ| + (κ * L + c_rθ) * |θ - θ'| ≤
      (κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L))) * |r - γ θ| := by
    have hpos : 0 ≤ κ * L + c_rθ := by positivity
    have := mul_le_mul_of_nonneg_left hθ_diff hpos
    linarith
  exact hR_bound.trans (hcomb.trans hlast)

/-- The canonical invariant `PeriodicLipGraph` obtained as the unique Banach fixed point of
`Dynamics.graphTransform`. -/
noncomputable def invariantPeriodicLipGraph {R' Φ' : ℝ → ℝ → ℝ} {a b L κ c_rθ c_θr m_θ : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hκ_nonneg : 0 ≤ κ) (hc_rθ : 0 ≤ c_rθ) (hc_θr : 0 ≤ c_θr)
    (hR_per : ∀ r ∈ Set.Icc a b, Function.Periodic (R' r) (2 * Real.pi))
    (hΦ_per : ∀ r ∈ Set.Icc a b, ∀ θ, Φ' r (θ + 2 * Real.pi) = Φ' r θ + 2 * Real.pi)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hR_mem : ∀ r ∈ Set.Icc a b, ∀ θ, R' r θ ∈ Set.Icc a b)
    (hR_lip : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ₁ θ₂,
      |R' r₁ θ₁ - R' r₂ θ₂| ≤ κ * |r₁ - r₂| + c_rθ * |θ₁ - θ₂|)
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L)
    (hL_inv : κ * L + c_rθ ≤ L * (m_θ - c_θr * L))
    (hq_lt : κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L)) < 1) :
    PeriodicLipGraph a b L :=
  let hc := contractingWith_graphTransform hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont
    hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt
  have : Nonempty (PeriodicLipGraph a b L) := PeriodicLipGraph.nonempty_of_le hab hL
  ContractingWith.fixedPoint _ hc

/-- Specification of `Dynamics.invariantPeriodicLipGraph`: graph invariance, bijectivity of
the induced angle map, and one-step exponential radial contraction. -/
theorem invariantPeriodicLipGraph_spec {R' Φ' : ℝ → ℝ → ℝ} {a b L κ c_rθ c_θr m_θ : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hκ_nonneg : 0 ≤ κ) (hc_rθ : 0 ≤ c_rθ) (hc_θr : 0 ≤ c_θr)
    (hR_per : ∀ r ∈ Set.Icc a b, Function.Periodic (R' r) (2 * Real.pi))
    (hΦ_per : ∀ r ∈ Set.Icc a b, ∀ θ, Φ' r (θ + 2 * Real.pi) = Φ' r θ + 2 * Real.pi)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hR_mem : ∀ r ∈ Set.Icc a b, ∀ θ, R' r θ ∈ Set.Icc a b)
    (hR_lip : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ₁ θ₂,
      |R' r₁ θ₁ - R' r₂ θ₂| ≤ κ * |r₁ - r₂| + c_rθ * |θ₁ - θ₂|)
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L)
    (hL_inv : κ * L + c_rθ ≤ L * (m_θ - c_θr * L))
    (hq_lt : κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L)) < 1) :
    let γ := invariantPeriodicLipGraph hab hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont
      hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt
    (∀ θ, R' (γ θ) θ = γ (Φ' (γ θ) θ)) ∧
    Function.Bijective (fun θ ↦ Φ' (γ θ) θ) ∧
    (∀ r ∈ Set.Icc a b, ∀ θ,
      |R' r θ - γ (Φ' r θ)| ≤
        (κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L))) * |r - γ θ|) := by
  let hc := contractingWith_graphTransform hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont
    hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt
  have : Nonempty (PeriodicLipGraph a b L) := PeriodicLipGraph.nonempty_of_le hab hL
  let γ := invariantPeriodicLipGraph hab hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont
    hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt
  have hfix : IsFixedPt (graphTransform hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont hR_mem
      hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv) γ :=
    ContractingWith.fixedPoint_isFixedPt hc
  have hinv : ∀ θ, R' (γ θ) θ = γ (Φ' (γ θ) θ) :=
    (graphTransform_isFixedPt_iff hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont hR_mem hR_lip
      hΦ_mono hΦ_lip_r hμ_pos hL_inv γ).mp hfix
  have hbij : Function.Bijective (fun θ ↦ Φ' (γ θ) θ) :=
    bijective_of_uniformMono (angleMap_continuous hL hc_θr hΦ_cont hΦ_lip_r γ) hμ_pos
      (angleMap_uniformMono hc_θr hΦ_mono hΦ_lip_r γ)
  have hstep : ∀ r ∈ Set.Icc a b, ∀ θ,
      |R' r θ - γ (Φ' r θ)| ≤
        (κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L))) * |r - γ θ| :=
    fun r hr θ ↦ one_step_contraction_of_isFixedPt hL hκ_nonneg hc_rθ hc_θr hΦ_cont hR_lip
      hΦ_mono hΦ_lip_r hμ_pos γ hinv hr θ
  exact ⟨hinv, hbij, hstep⟩

/-- Uniqueness of any `PeriodicLipGraph a b L` invariant under `(R', Φ')`. -/
theorem invariantPeriodicLipGraph_eq {R' Φ' : ℝ → ℝ → ℝ} {a b L κ c_rθ c_θr m_θ : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hκ_nonneg : 0 ≤ κ) (hc_rθ : 0 ≤ c_rθ) (hc_θr : 0 ≤ c_θr)
    (hR_per : ∀ r ∈ Set.Icc a b, Function.Periodic (R' r) (2 * Real.pi))
    (hΦ_per : ∀ r ∈ Set.Icc a b, ∀ θ, Φ' r (θ + 2 * Real.pi) = Φ' r θ + 2 * Real.pi)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hR_mem : ∀ r ∈ Set.Icc a b, ∀ θ, R' r θ ∈ Set.Icc a b)
    (hR_lip : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ₁ θ₂,
      |R' r₁ θ₁ - R' r₂ θ₂| ≤ κ * |r₁ - r₂| + c_rθ * |θ₁ - θ₂|)
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L)
    (hL_inv : κ * L + c_rθ ≤ L * (m_θ - c_θr * L))
    (hq_lt : κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L)) < 1)
    {γ' : PeriodicLipGraph a b L} (hγ' : ∀ θ, R' (γ' θ) θ = γ' (Φ' (γ' θ) θ)) :
    γ' = invariantPeriodicLipGraph hab hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont
      hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt := by
  let hc := contractingWith_graphTransform hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont
    hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt
  have : Nonempty (PeriodicLipGraph a b L) := PeriodicLipGraph.nonempty_of_le hab hL
  have hfix' : IsFixedPt (graphTransform hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont hR_mem
      hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv) γ' :=
    (graphTransform_isFixedPt_iff hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont hR_mem hR_lip
      hΦ_mono hΦ_lip_r hμ_pos hL_inv γ').mpr hγ'
  exact ContractingWith.fixedPoint_unique hc hfix'

/-- **Invariant Circle Persistence Theorem via the Graph Transform**: under the radial
contraction, angular monotonicity, cross-Lipschitz, slope-invariance, and contraction hypotheses
on `[a, b] × ℝ`, there exists a unique `γ : PeriodicLipGraph a b L` that is invariant, induces a
bijective circle angle map, and contracts every radial slice in one step. -/
theorem exists_invariant_periodicLipGraph {R' Φ' : ℝ → ℝ → ℝ} {a b L κ c_rθ c_θr m_θ : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hκ_nonneg : 0 ≤ κ) (hc_rθ : 0 ≤ c_rθ) (hc_θr : 0 ≤ c_θr)
    (hR_per : ∀ r ∈ Set.Icc a b, Function.Periodic (R' r) (2 * Real.pi))
    (hΦ_per : ∀ r ∈ Set.Icc a b, ∀ θ, Φ' r (θ + 2 * Real.pi) = Φ' r θ + 2 * Real.pi)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hR_mem : ∀ r ∈ Set.Icc a b, ∀ θ, R' r θ ∈ Set.Icc a b)
    (hR_lip : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ₁ θ₂,
      |R' r₁ θ₁ - R' r₂ θ₂| ≤ κ * |r₁ - r₂| + c_rθ * |θ₁ - θ₂|)
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L)
    (hL_inv : κ * L + c_rθ ≤ L * (m_θ - c_θr * L))
    (hq_lt : κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L)) < 1) :
    ∃! γ : PeriodicLipGraph a b L,
      (∀ θ, R' (γ θ) θ = γ (Φ' (γ θ) θ)) ∧
      Function.Bijective (fun θ ↦ Φ' (γ θ) θ) ∧
      (∀ r ∈ Set.Icc a b, ∀ θ,
        |R' r θ - γ (Φ' r θ)| ≤
          (κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L))) * |r - γ θ|) := by
  refine ⟨invariantPeriodicLipGraph hab hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont
    hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt,
    invariantPeriodicLipGraph_spec hab hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont
      hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt, ?_⟩
  rintro γ' ⟨hγ', -, -⟩
  exact invariantPeriodicLipGraph_eq hab hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont
    hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt hγ'

/-- Iterated polar-coordinate radial contraction toward the invariant graph
`invariantPeriodicLipGraph`: for every initial point `(r₀, θ₀) ∈ [a, b] × ℝ` and `n : ℕ`, the
`n`-th iterate `(rₙ, θₙ) := (fun p ↦ (R' p.1 p.2, Φ' p.1 p.2))^[n] (r₀, θ₀)` stays in `[a, b]`
and satisfies `|rₙ - γ θₙ| ≤ q ^ n * |r₀ - γ θ₀|`. -/
theorem invariantPeriodicLipGraph_iterate_radial_le
    {R' Φ' : ℝ → ℝ → ℝ} {a b L κ c_rθ c_θr m_θ : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hκ_nonneg : 0 ≤ κ) (hc_rθ : 0 ≤ c_rθ) (hc_θr : 0 ≤ c_θr)
    (hR_per : ∀ r ∈ Set.Icc a b, Function.Periodic (R' r) (2 * Real.pi))
    (hΦ_per : ∀ r ∈ Set.Icc a b, ∀ θ, Φ' r (θ + 2 * Real.pi) = Φ' r θ + 2 * Real.pi)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hR_mem : ∀ r ∈ Set.Icc a b, ∀ θ, R' r θ ∈ Set.Icc a b)
    (hR_lip : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ₁ θ₂,
      |R' r₁ θ₁ - R' r₂ θ₂| ≤ κ * |r₁ - r₂| + c_rθ * |θ₁ - θ₂|)
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L)
    (hL_inv : κ * L + c_rθ ≤ L * (m_θ - c_θr * L))
    (hq_lt : κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L)) < 1)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Icc a b) (θ₀ : ℝ) (n : ℕ) :
    let γ := invariantPeriodicLipGraph hab hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont
      hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt
    let P : ℝ × ℝ → ℝ × ℝ := fun p ↦ (R' p.1 p.2, Φ' p.1 p.2)
    (P^[n] (r₀, θ₀)).1 ∈ Set.Icc a b ∧
      |(P^[n] (r₀, θ₀)).1 - γ (P^[n] (r₀, θ₀)).2| ≤
        (κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L))) ^ n * |r₀ - γ θ₀| := by
  let γ := invariantPeriodicLipGraph hab hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont
    hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt
  let P : ℝ × ℝ → ℝ × ℝ := fun p ↦ (R' p.1 p.2, Φ' p.1 p.2)
  let q : ℝ := κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L))
  have hq_nonneg : 0 ≤ q := by positivity
  obtain ⟨-, -, hstep⟩ := invariantPeriodicLipGraph_spec hab hL hκ_nonneg hc_rθ hc_θr
    hR_per hΦ_per hΦ_cont hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt
  induction n with
  | zero =>
    simpa [P] using hr₀
  | succ n ih =>
    obtain ⟨hrn, hdistn⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact hR_mem _ hrn _
    · rw [Function.iterate_succ_apply']
      calc
        |R' (P^[n] (r₀, θ₀)).1 (P^[n] (r₀, θ₀)).2 -
            γ (Φ' (P^[n] (r₀, θ₀)).1 (P^[n] (r₀, θ₀)).2)|
            ≤ q * |(P^[n] (r₀, θ₀)).1 - γ (P^[n] (r₀, θ₀)).2| := hstep _ hrn _
        _ ≤ q * (q ^ n * |r₀ - γ θ₀|) := mul_le_mul_of_nonneg_left hdistn hq_nonneg
        _ = q ^ (n + 1) * |r₀ - γ θ₀| := by rw [pow_succ', mul_assoc]

/-- **Complex-Plane Attracting Invariant Circle Theorem**: if $F : \mathbb{C} \to \mathbb{C}$
admits polar coordinates $(R', \Phi')$ on the annulus $\{z \in \mathbb{C} : a \le \|z\| \le b\}$
with $0 < a$ satisfying the Graph Transform hypotheses, then $F$ preserves a compact invariant
circle $\Gamma = \mathrm{polarCurve}(\gamma) \simeq_t S^1$ avoiding $0$, and every point in the
annulus stays in the annulus and converges exponentially in `Metric.infDist` to $\Gamma$. -/
theorem exists_attracting_invariant_circle_of_polar
    {F : ℂ → ℂ} {R' Φ' : ℝ → ℝ → ℝ} {a b L κ c_rθ c_θr m_θ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hL : 0 ≤ L)
    (hκ_nonneg : 0 ≤ κ) (hc_rθ : 0 ≤ c_rθ) (hc_θr : 0 ≤ c_θr)
    (hR_per : ∀ r ∈ Set.Icc a b, Function.Periodic (R' r) (2 * Real.pi))
    (hΦ_per : ∀ r ∈ Set.Icc a b, ∀ θ, Φ' r (θ + 2 * Real.pi) = Φ' r θ + 2 * Real.pi)
    (hΦ_cont : ∀ r ∈ Set.Icc a b, Continuous (Φ' r))
    (hR_mem : ∀ r ∈ Set.Icc a b, ∀ θ, R' r θ ∈ Set.Icc a b)
    (hR_lip : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ₁ θ₂,
      |R' r₁ θ₁ - R' r₂ θ₂| ≤ κ * |r₁ - r₂| + c_rθ * |θ₁ - θ₂|)
    (hΦ_mono : ∀ r ∈ Set.Icc a b, ∀ θ₁ θ₂, θ₁ ≤ θ₂ → m_θ * (θ₂ - θ₁) ≤ Φ' r θ₂ - Φ' r θ₁)
    (hΦ_lip_r : ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b, ∀ θ,
      |Φ' r₁ θ - Φ' r₂ θ| ≤ c_θr * |r₁ - r₂|)
    (hμ_pos : 0 < m_θ - c_θr * L)
    (hL_inv : κ * L + c_rθ ≤ L * (m_θ - c_θr * L))
    (hq_lt : κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L)) < 1)
    (hF : ∀ r ∈ Set.Icc a b, ∀ θ : ℝ,
      F ((r : ℂ) * Complex.exp (θ * Complex.I)) =
        (R' r θ : ℂ) * Complex.exp (Φ' r θ * Complex.I)) :
    ∃ γ : PeriodicLipGraph a b L,
      Nonempty (Circle ≃ₜ polarCurve γ) ∧
      IsCompact (polarCurve γ) ∧
      (0 : ℂ) ∉ polarCurve γ ∧
      (∀ z ∈ polarCurve γ, ‖z‖ ∈ Set.Icc a b) ∧
      F '' polarCurve γ = polarCurve γ ∧
      ∀ z : ℂ, a ≤ ‖z‖ ∧ ‖z‖ ≤ b →
        (∀ n : ℕ, a ≤ ‖F^[n] z‖ ∧ ‖F^[n] z‖ ≤ b) ∧
        (∀ n : ℕ, Metric.infDist (F^[n] z) (polarCurve γ) ≤
          (κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L))) ^ n * (b - a)) ∧
        Filter.Tendsto (fun n ↦ Metric.infDist (F^[n] z) (polarCurve γ)) Filter.atTop (𝓝 0) := by
  let γ := invariantPeriodicLipGraph hab hL hκ_nonneg hc_rθ hc_θr hR_per hΦ_per hΦ_cont
    hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt
  obtain ⟨hinv, hbij, hstep⟩ := invariantPeriodicLipGraph_spec hab hL hκ_nonneg hc_rθ hc_θr
    hR_per hΦ_per hΦ_cont hR_mem hR_lip hΦ_mono hΦ_lip_r hμ_pos hL_inv hq_lt
  have hγ_pos : ∀ θ, 0 < γ θ := fun θ ↦ lt_of_lt_of_le ha (γ.mem_Icc θ).1
  have hγ_nonneg : ∀ θ, 0 ≤ γ θ := fun θ ↦ (hγ_pos θ).le
  have hcomp : IsCompact (polarCurve γ) := isCompact_polarCurve γ.continuous γ.periodic
  have hhomeo : Nonempty (Circle ≃ₜ polarCurve γ) :=
    nonempty_circle_homeomorph_polarCurve γ.continuous γ.periodic hγ_pos
  have hzero : (0 : ℂ) ∉ polarCurve γ := zero_not_mem_polarCurve hγ_pos
  have hnorm_mem : ∀ z ∈ polarCurve γ, ‖z‖ ∈ Set.Icc a b := by
    intro z hz
    obtain ⟨θ, -, hnorm⟩ := norm_mem_polarCurve hγ_nonneg hz
    rw [hnorm]
    exact γ.mem_Icc θ
  have himage : F '' polarCurve γ = polarCurve γ := by
    ext w
    constructor
    · rintro ⟨z, ⟨θ, rfl⟩, rfl⟩
      rw [hF (γ θ) (γ.mem_Icc θ) θ, hinv θ]
      exact ⟨Φ' (γ θ) θ, rfl⟩
    · rintro ⟨φ, rfl⟩
      obtain ⟨θ, hθ⟩ := hbij.2 φ
      have hθ' : Φ' (γ θ) θ = φ := hθ
      refine ⟨(γ θ : ℂ) * Complex.exp (θ * Complex.I), ⟨θ, rfl⟩, ?_⟩
      rw [hF (γ θ) (γ.mem_Icc θ) θ, hinv θ, hθ']
  let q : ℝ := κ + (κ * L + c_rθ) * (c_θr / (m_θ - c_θr * L))
  have hq_nonneg : 0 ≤ q := by positivity
  refine ⟨γ, hhomeo, hcomp, hzero, hnorm_mem, himage, fun z hz ↦ ?_⟩
  have hiter : ∀ n : ℕ, ∃ r ∈ Set.Icc a b, ∃ θ : ℝ,
      F^[n] z = (r : ℂ) * Complex.exp (θ * Complex.I) ∧ |r - γ θ| ≤ q ^ n * (b - a) := by
    intro n
    induction n with
    | zero =>
      refine ⟨‖z‖, hz, Complex.arg z, ?_, ?_⟩
      · simp
      · rw [pow_zero, one_mul]
        have hγz := γ.mem_Icc_apply (Complex.arg z)
        rw [Set.mem_Icc] at hγz
        exact abs_sub_le_iff.2 ⟨by linarith [hz.2, hγz.1], by linarith [hz.1, hγz.2]⟩
    | succ n ih =>
      obtain ⟨r, hr, θ, hzn, hrad⟩ := ih
      refine ⟨R' r θ, hR_mem r hr θ, Φ' r θ, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hzn, hF r hr θ]
      · calc
          |R' r θ - γ (Φ' r θ)| ≤ q * |r - γ θ| := hstep r hr θ
          _ ≤ q * (q ^ n * (b - a)) := mul_le_mul_of_nonneg_left hrad hq_nonneg
          _ = q ^ (n + 1) * (b - a) := by rw [pow_succ', mul_assoc]
  have hann : ∀ n : ℕ, a ≤ ‖F^[n] z‖ ∧ ‖F^[n] z‖ ≤ b := by
    intro n
    obtain ⟨r, hr, θ, hzn, _⟩ := hiter n
    have hr_nonneg : 0 ≤ r := le_trans ha.le hr.1
    have hnorm : ‖F^[n] z‖ = r := by
      rw [hzn, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nonneg,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    simpa [hnorm] using hr
  have hdist : ∀ n : ℕ, Metric.infDist (F^[n] z) (polarCurve γ) ≤ q ^ n * (b - a) := by
    intro n
    obtain ⟨r, _, θ, hzn, hrad⟩ := hiter n
    have hmem : (γ θ : ℂ) * Complex.exp (θ * Complex.I) ∈ polarCurve γ := ⟨θ, rfl⟩
    have hle := Metric.infDist_le_dist_of_mem (x := F^[n] z) hmem
    have hdist_eq : dist (F^[n] z) ((γ θ : ℂ) * Complex.exp (θ * Complex.I)) = |r - γ θ| := by
      rw [hzn, dist_eq_norm, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hle.trans (hdist_eq ▸ hrad)
  have htend : Filter.Tendsto (fun n ↦ Metric.infDist (F^[n] z) (polarCurve γ))
      Filter.atTop (𝓝 0) := by
    have hlim_pow : Filter.Tendsto (fun n : ℕ ↦ q ^ n * (b - a)) Filter.atTop (𝓝 (0 * (b - a))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).mul_const (b - a)
    rw [zero_mul] at hlim_pow
    exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hdist hlim_pow
  exact ⟨hann, hdist, htend⟩

end GraphTransform

/-! ### 5. Concrete positive witness and origin-exclusion check -/

section ConcreteWitness

/-- Coupled radial contraction map $R'(r, \theta) = 1 + \frac{1}{4}(r - 1) +
\frac{1}{16}\sin\theta$ on $[1/2, 3/2]$. -/
noncomputable def perturbedRotationRadius (r θ : ℝ) : ℝ :=
  1 + (1 / 4 : ℝ) * (r - 1) + (1 / 16 : ℝ) * Real.sin θ

/-- Coupled angular rotation map $\Phi'(r, \theta) = \theta + 1 + \frac{1}{8}(r - 1)$ on
$[1/2, 3/2]$. -/
noncomputable def perturbedRotationAngle (r θ : ℝ) : ℝ :=
  θ + 1 + (1 / 8 : ℝ) * (r - 1)

/-- Complex-plane realization of `(perturbedRotationRadius, perturbedRotationAngle)`. -/
noncomputable def perturbedRotationComplex (z : ℂ) : ℂ :=
  ((1 + (1 / 4 : ℝ) * (‖z‖ - 1) + (1 / 16 : ℝ) * (z.im / ‖z‖) : ℝ) : ℂ) *
    (z / (‖z‖ : ℂ)) *
    Complex.exp (((1 + (1 / 8 : ℝ) * (‖z‖ - 1) : ℝ) : ℂ) * Complex.I)

/-- **Positive witness**: the coupled polar contraction and rotation
`(perturbedRotationRadius, perturbedRotationAngle)` on `[1/2, 3/2]` satisfies every hypothesis of
`Dynamics.exists_attracting_invariant_circle_of_polar` and admits an exponentially attracting
invariant circle homeomorphic to `Circle`. -/
theorem exists_attracting_circle_perturbedRotation :
    ∃ γ : PeriodicLipGraph (1 / 2) (3 / 2) 1,
      Nonempty (Circle ≃ₜ polarCurve γ) ∧
      IsCompact (polarCurve γ) ∧
      (0 : ℂ) ∉ polarCurve γ ∧
      (∀ z ∈ polarCurve γ, ‖z‖ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) ∧
      perturbedRotationComplex '' polarCurve γ = polarCurve γ ∧
      ∀ z : ℂ, (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ (3 / 2 : ℝ) →
        (∀ n : ℕ, (1 / 2 : ℝ) ≤ ‖perturbedRotationComplex^[n] z‖ ∧
          ‖perturbedRotationComplex^[n] z‖ ≤ (3 / 2 : ℝ)) ∧
        (∀ n : ℕ, Metric.infDist (perturbedRotationComplex^[n] z) (polarCurve γ) ≤
          ((1 / 4 : ℝ) + ((1 / 4 : ℝ) * 1 + (1 / 16 : ℝ)) *
            ((1 / 8 : ℝ) / (1 - (1 / 8 : ℝ) * 1))) ^ n * ((3 / 2 : ℝ) - (1 / 2 : ℝ))) ∧
        Filter.Tendsto
          (fun n ↦ Metric.infDist (perturbedRotationComplex^[n] z) (polarCurve γ))
          Filter.atTop (𝓝 0) := by
  refine exists_attracting_invariant_circle_of_polar
    (F := perturbedRotationComplex)
    (R' := perturbedRotationRadius)
    (Φ' := perturbedRotationAngle)
    (a := 1 / 2) (b := 3 / 2) (L := 1)
    (κ := 1 / 4) (c_rθ := 1 / 16) (c_θr := 1 / 8) (m_θ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) ?_
  · intro r _ θ
    simp [perturbedRotationRadius, Real.sin_add_two_pi]
  · intro r _ θ
    simp only [perturbedRotationAngle]
    ring
  · intro r _
    change Continuous (fun θ ↦ θ + 1 + (1 / 8 : ℝ) * (r - 1))
    fun_prop
  · intro r hr θ
    obtain ⟨hr₁, hr₂⟩ := hr
    have hs₁ : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
    have hs₂ : Real.sin θ ≤ 1 := Real.sin_le_one θ
    dsimp only [perturbedRotationRadius]
    constructor <;> linarith
  · intro r₁ _ r₂ _ θ₁ θ₂
    dsimp only [perturbedRotationRadius]
    have hdiff : (1 + 1 / 4 * (r₁ - 1) + 1 / 16 * Real.sin θ₁) -
        (1 + 1 / 4 * (r₂ - 1) + 1 / 16 * Real.sin θ₂) =
        1 / 4 * (r₁ - r₂) + 1 / 16 * (Real.sin θ₁ - Real.sin θ₂) := by ring
    rw [hdiff]
    calc
      |1 / 4 * (r₁ - r₂) + 1 / 16 * (Real.sin θ₁ - Real.sin θ₂)|
          ≤ |1 / 4 * (r₁ - r₂)| + |1 / 16 * (Real.sin θ₁ - Real.sin θ₂)| := abs_add_le _ _
      _ = 1 / 4 * |r₁ - r₂| + 1 / 16 * |Real.sin θ₁ - Real.sin θ₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
      _ ≤ 1 / 4 * |r₁ - r₂| + 1 / 16 * |θ₁ - θ₂| :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le θ₁ θ₂)
          (by norm_num))
  · intro r _ θ₁ θ₂ _
    dsimp only [perturbedRotationAngle]
    linarith
  · intro r₁ _ r₂ _ θ
    dsimp only [perturbedRotationAngle]
    have hdiff : (θ + 1 + 1 / 8 * (r₁ - 1)) - (θ + 1 + 1 / 8 * (r₂ - 1)) =
        1 / 8 * (r₁ - r₂) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  · intro r hr θ
    have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    have hnorm : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have him : ((r : ℂ) * Complex.exp (θ * Complex.I)).im = r * Real.sin θ := by
      simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have him_div : ((r : ℂ) * Complex.exp (θ * Complex.I)).im / r = Real.sin θ := by
      rw [him, mul_div_cancel_left₀ _ hr_pos.ne']
    have hz_div : ((r : ℂ) * Complex.exp (θ * Complex.I)) / (r : ℂ) =
        Complex.exp (θ * Complex.I) := by
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    dsimp only [perturbedRotationComplex, perturbedRotationRadius, perturbedRotationAngle]
    rw [hnorm, him_div, hz_div, mul_assoc, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf

/-- **Negative sanity check**: $0 \in \mathbb{C}$ does not lie on `polarCurve γ` for any
radial graph $\gamma : \mathrm{PeriodicLipGraph}(1/2, 3/2, 1)$. -/
theorem zero_not_mem_polarCurve_half_three_halves
    (γ : PeriodicLipGraph (1 / 2) (3 / 2) 1) : (0 : ℂ) ∉ polarCurve γ :=
  zero_not_mem_polarCurve fun θ ↦ lt_of_lt_of_le (by norm_num) (γ.mem_Icc θ).1

/-- **Sharpness witness**: the degenerate zero-radius graph hits $0 \in \mathbb{C}$, showing
that strict positivity is required for origin exclusion in `Dynamics.zero_not_mem_polarCurve`. -/
theorem zero_mem_polarCurve_zero :
    (0 : ℂ) ∈ polarCurve (PeriodicLipGraph.const 0 1 0 0 (by norm_num) le_rfl) :=
  ⟨0, by simp⟩

end ConcreteWitness

end Dynamics
