module

public import PaperLib.Optimization.Control.SemilinearControl.LinearGramian
public import TauCeti.Analysis.Semigroups.Generator.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Semigroups.Identity

/-!
# Dyadic Semilinear Steering and Partial Exact Controllability to the Generator Domain

Abstract semilinear partial exact controllability theorems on real Hilbert spaces driven by a
strongly continuous semigroup $S$ with generator domain $D(A)$, bounded input $B \in \mathcal{L}(U,
X)$, Carathéodory–Lipschitz–bounded nonlinearity $f$, and bounded observation $L \in \mathcal{L}(X,
H)$.

We introduce the uniform inverse-Gramian rate hypothesis (`HasBoundedInverseGramian`, Condition
(E)), semigroup kernel invariance (`IsKerInvariant`, Condition (F')), and eventual projection
invariance (`IsEventuallyProjectionInvariant`, Condition (F)), establish a unified
adaptive-projection dyadic steering theorem (`isPartiallyExactlyControllableTo_of_adaptive_dyadic`)
accommodating time-varying observation spaces $(H_n, L_n)$ along the dyadic partition
$\tau_n = T / 2^{n+1}$, and specialize it to both kernel-invariant and eventually
projection-invariant observations (including product Hilbert spaces $X = H \times G$ with first
projection $L(h, g) = h$).

## Main declarations

* `PaperLib.SemilinearControl.HasBoundedInverseGramian`,
  `PaperLib.SemilinearControl.HasBoundedInverseGramian.of_coercive_linear`,
  `PaperLib.SemilinearControl.IsKerInvariant`,
  `PaperLib.SemilinearControl.IsEventuallyProjectionInvariant`:
  Gramian-rate and semigroup-invariance conditions with equational and logical API.
* `PaperLib.SemilinearControl.norm_le_one_of_comp_adjoint_eq_id`,
  `PaperLib.SemilinearControl.IsKerInvariant.norm_apply_semigroup_le`,
  `PaperLib.SemilinearControl.IsEventuallyProjectionInvariant.norm_apply_semigroup_eq`,
  `PaperLib.SemilinearControl.adjoint_withLp_fstL_apply`,
  `PaperLib.SemilinearControl.withLp_fstL_comp_adjoint`:
  coisometry norm identities and product-space first-projection calculus.
* `PaperLib.SemilinearControl.exists_norm_realOperator_sub_le_mul_of_mem_domain`: uniform
  linear-in-time increment bound $\|S_{\mathbb{R}}(t) \eta - \eta\| \le C t$ on $[0, T]$ for
  $\eta \in D(A)$.
* `PaperLib.SemilinearControl.isPartiallyExactlyControllableTo_of_adaptive_dyadic`: unified adaptive
  dyadic steering theorem to $L(D(A))$ on $[0, T]$.
* `PaperLib.SemilinearControl.isPartiallyExactlyControllableTo_domain_of_kerInvariant`,
  `isPartiallyExactlyControllableTo_domain_of_eventuallyProjectionInvariant`,
  `isPartiallyExactlyControllableTo_domain_fstL_of_kerInvariant`,
  `isPartiallyExactlyControllableTo_domain_fstL_of_eventuallyProjectionInvariant`:
  abstract and product-space partial exact controllability theorems under kernel invariance and
  eventual projection invariance.
* `PaperLib.SemilinearControl.exists_semilinear_partiallyExactlyControllable_withLp`,
  `PaperLib.SemilinearControl.exists_not_hasBoundedInverseGramian_real`,
  `exists_not_isKerInvariant_and_not_isEventuallyProjectionInvariant_withLp`:
  nontrivial semilinear realization and negative sharpness witnesses.
-/

public section

noncomputable section

open ContinuousLinearMap (adjoint)
open Filter MeasureTheory Set TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.SemilinearControl

/-! ### Gramian-rate and semigroup-invariance conditions -/

section Conditions

section KerInvariance

variable {X H : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Kernel invariance of a semigroup `S` under an observation `L`: `L x = 0 → L (S t x) = 0` for
every `t ≥ 0` and `x ∈ X`. -/
def IsKerInvariant (S : StronglyContinuousSemigroup X) (L : X →L[ℝ] H) : Prop :=
  ∀ (t : ℝ≥0) (x : X), L x = 0 → L (S t x) = 0

/-- Equational unfolding of `IsKerInvariant`. -/
theorem isKerInvariant_def (S : StronglyContinuousSemigroup X) (L : X →L[ℝ] H) :
    IsKerInvariant S L = ∀ (t : ℝ≥0) (x : X), L x = 0 → L (S t x) = 0 := by rfl

/-- Logical characterization of `IsKerInvariant`. -/
@[grind =]
theorem isKerInvariant_iff {S : StronglyContinuousSemigroup X} {L : X →L[ℝ] H} :
    IsKerInvariant S L ↔ ∀ (t : ℝ≥0) (x : X), L x = 0 → L (S t x) = 0 := Iff.rfl

/-- Real-time form of kernel invariance. -/
theorem IsKerInvariant.realOperator {S : StronglyContinuousSemigroup X} {L : X →L[ℝ] H}
    (h : IsKerInvariant S L) (t : ℝ) {x : X} (hx : L x = 0) :
    L (S.realOperator t x) = 0 := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  exact h t.toNNReal x hx

end KerInvariance

section HilbertConditions

variable {X U H : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Bounded inverse-Gramian rate condition on `(0, T]`: `partialGramian S B L t` is invertible
for every `t ∈ (0, T]`, and `t * ‖Q_L(t)⁻¹‖` is uniformly bounded on `(0, T]`. -/
def HasBoundedInverseGramian (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (L : X →L[ℝ] H)
    (T : ℝ) : Prop :=
  (∀ t ∈ Ioc 0 T, IsUnit (partialGramian S B L t)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, t * ‖Ring.inverse (partialGramian S B L t)‖ ≤ C

/-- Equational unfolding of `HasBoundedInverseGramian`. -/
theorem hasBoundedInverseGramian_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (L : X →L[ℝ] H) (T : ℝ) :
    HasBoundedInverseGramian S B L T =
      ((∀ t ∈ Ioc 0 T, IsUnit (partialGramian S B L t)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, t * ‖Ring.inverse (partialGramian S B L t)‖ ≤ C) := by rfl

/-- Logical characterization of `HasBoundedInverseGramian`. -/
@[grind =]
theorem hasBoundedInverseGramian_iff {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {L : X →L[ℝ] H} {T : ℝ} :
    HasBoundedInverseGramian S B L T ↔
      (∀ t ∈ Ioc 0 T, IsUnit (partialGramian S B L t)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, t * ‖Ring.inverse (partialGramian S B L t)‖ ≤ C := Iff.rfl

/-- Extract invertibility of `partialGramian S B L t` on `(0, T]` from
`HasBoundedInverseGramian`. -/
theorem HasBoundedInverseGramian.isUnit {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {L : X →L[ℝ] H} {T : ℝ} (hE : HasBoundedInverseGramian S B L T) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IsUnit (partialGramian S B L t) := hE.1 t ht

/-- Linear-in-time coercivity `c * t * ‖h‖² ≤ ⟪Q_L(t) h, h⟫` on `(0, T]` with `c > 0` implies
`HasBoundedInverseGramian S B L T` with constant `C = c⁻¹`. -/
theorem HasBoundedInverseGramian.of_coercive_linear {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {L : X →L[ℝ] H} {T c : ℝ} (hc : 0 < c)
    (hcoer : ∀ t ∈ Ioc 0 T, ∀ h : H, c * t * ‖h‖ ^ 2 ≤ ⟪partialGramian S B L t h, h⟫_ℝ) :
    HasBoundedInverseGramian S B L T := by
  refine ⟨fun t ht ↦ isUnit_partialGramian_of_coercive (mul_pos hc ht.1) (hcoer t ht),
    c⁻¹, inv_nonneg.mpr hc.le, fun t ht ↦ ?_⟩
  have hinv := norm_ringInverse_partialGramian_le_of_coercive (mul_pos hc ht.1) (hcoer t ht)
  calc t * ‖Ring.inverse (partialGramian S B L t)‖
      ≤ t * (c * t)⁻¹ := mul_le_mul_of_nonneg_left hinv ht.1.le
    _ = c⁻¹ := by field_simp [hc.ne', ht.1.ne']

/-- Eventual projection invariance of `S` under `P_L = L† ∘ L`: there exists `δ > 0` such that
`L† (L (S t x)) = L† (L x)` for all `0 ≤ t < δ` and `x ∈ X`. -/
def IsEventuallyProjectionInvariant (S : StronglyContinuousSemigroup X) (L : X →L[ℝ] H) : Prop :=
  ∃ δ > 0, ∀ t : ℝ≥0, (t : ℝ) < δ → ∀ x : X, adjoint L (L (S t x)) = adjoint L (L x)

/-- Equational unfolding of `IsEventuallyProjectionInvariant`. -/
theorem isEventuallyProjectionInvariant_def (S : StronglyContinuousSemigroup X) (L : X →L[ℝ] H) :
    IsEventuallyProjectionInvariant S L =
      (∃ δ > 0, ∀ t : ℝ≥0, (t : ℝ) < δ → ∀ x : X, adjoint L (L (S t x)) = adjoint L (L x)) := by rfl

/-- Logical characterization of `IsEventuallyProjectionInvariant`. -/
@[grind =]
theorem isEventuallyProjectionInvariant_iff {S : StronglyContinuousSemigroup X} {L : X →L[ℝ] H} :
    IsEventuallyProjectionInvariant S L ↔
      ∃ δ > 0, ∀ t : ℝ≥0, (t : ℝ) < δ → ∀ x : X, adjoint L (L (S t x)) = adjoint L (L x) :=
  Iff.rfl

/-- If `L ∘L L† = id`, then `L†` is isometric: `‖L† h‖ = ‖h‖` for all `h ∈ H`. -/
theorem norm_adjoint_apply_of_comp_adjoint_eq_id {L : X →L[ℝ] H}
    (hL : L ∘L adjoint L = ContinuousLinearMap.id ℝ H) (h : H) : ‖adjoint L h‖ = ‖h‖ := by
  have hsq : ‖adjoint L h‖ ^ 2 = ‖h‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply, hL, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (adjoint L h), norm_nonneg h]

/-- Every coisometry `L ∘L L† = id` is a contraction: `‖L‖ ≤ 1`. -/
theorem norm_le_one_of_comp_adjoint_eq_id {L : X →L[ℝ] H}
    (hL : L ∘L adjoint L = ContinuousLinearMap.id ℝ H) : ‖L‖ ≤ 1 := by
  rw [← LinearIsometryEquiv.norm_map adjoint L]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by
    rw [norm_adjoint_apply_of_comp_adjoint_eq_id hL h, one_mul]

/-- Under kernel invariance and `L ∘L L† = id`, the observed semigroup obeys
`‖L (S.realOperator t x)‖ ≤ ‖S.realOperator t‖ * ‖L x‖`. -/
theorem IsKerInvariant.norm_apply_semigroup_le {S : StronglyContinuousSemigroup X} {L : X →L[ℝ] H}
    (hF' : IsKerInvariant S L) (hL : L ∘L adjoint L = ContinuousLinearMap.id ℝ H)
    (t : ℝ) (x : X) :
    ‖L (S.realOperator t x)‖ ≤ ‖S.realOperator t‖ * ‖L x‖ := by
  have hker : L (x - adjoint L (L x)) = 0 := by
    rw [map_sub, ← ContinuousLinearMap.comp_apply, hL, ContinuousLinearMap.id_apply, sub_self]
  have hEq : L (S.realOperator t x) = L (S.realOperator t (adjoint L (L x))) := by
    have h0 := hF'.realOperator t hker
    rw [map_sub, map_sub, sub_eq_zero] at h0
    exact h0
  rw [hEq]
  have hL1 := norm_le_one_of_comp_adjoint_eq_id hL
  calc ‖L (S.realOperator t (adjoint L (L x)))‖
      ≤ ‖L‖ * ‖S.realOperator t (adjoint L (L x))‖ := L.le_opNorm _
    _ ≤ 1 * (‖S.realOperator t‖ * ‖adjoint L (L x)‖) :=
        mul_le_mul hL1 ((S.realOperator t).le_opNorm _) (norm_nonneg _) zero_le_one
    _ = ‖S.realOperator t‖ * ‖L x‖ := by
        rw [one_mul, norm_adjoint_apply_of_comp_adjoint_eq_id hL]

/-- Under eventual projection invariance and `L ∘L L† = id`, there exists `δ > 0` such that
`‖L (S.realOperator t x)‖ = ‖L x‖` for all `0 ≤ t < δ` and `x ∈ X`. -/
theorem IsEventuallyProjectionInvariant.norm_apply_semigroup_eq
    {S : StronglyContinuousSemigroup X} {L : X →L[ℝ] H}
    (hF : IsEventuallyProjectionInvariant S L)
    (hL : L ∘L adjoint L = ContinuousLinearMap.id ℝ H) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ → ∀ x : X, ‖L (S.realOperator t x)‖ = ‖L x‖ := by
  obtain ⟨δ, hδ, hinv⟩ := hF
  have hLadj : ∀ h : H, L (adjoint L h) = h := fun h ↦ by
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hL h
  refine ⟨δ, hδ, fun t ht0 htδ x ↦ ?_⟩
  rw [StronglyContinuousSemigroup.realOperator_def]
  have hcoe : (t.toNNReal : ℝ) < δ := by simpa [Real.coe_toNNReal t ht0] using htδ
  have h1 := congrArg L (hinv t.toNNReal hcoe x)
  rw [hLadj, hLadj] at h1
  exact congrArg norm h1

end HilbertConditions

section ProductProjection

variable {H G : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The Hilbert-space adjoint of `WithLp.fstL 2 ℝ H G` is the first-coordinate inclusion
`h ↦ (h, 0)`. -/
@[simp]
theorem adjoint_withLp_fstL_apply (h : H) :
    adjoint (WithLp.fstL 2 ℝ H G) h = WithLp.toLp 2 (h, (0 : G)) := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply]
  simp [WithLp.fstL]

end ProductProjection

/-- The first projection `WithLp.fstL 2 ℝ H G` on `WithLp 2 (H × G)` is a coisometry:
`L ∘L L† = id`. -/
theorem withLp_fstL_comp_adjoint (H G : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] :
    WithLp.fstL 2 ℝ H G ∘L adjoint (WithLp.fstL 2 ℝ H G) = ContinuousLinearMap.id ℝ H := by
  ext h; rw [ContinuousLinearMap.comp_apply, adjoint_withLp_fstL_apply]; rfl

end Conditions

/-! ### Generator-domain increment bound and dyadic partition helpers -/

section DyadicHelpers

/-- Every vector `η ∈ S.domain` satisfies a uniform linear-in-time increment bound
`‖S.realOperator t η - η‖ ≤ C * t` on `[0, T]`. -/
theorem exists_norm_realOperator_sub_le_mul_of_mem_domain {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {η : X} (hη : η ∈ S.domain) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ‖S.realOperator t η - η‖ ≤ C * t := by
  obtain ⟨y, hy⟩ := (S.mem_domain_iff_tendsto η).mp hη
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy 1 zero_lt_one
  have hcont : Continuous (fun t : ℝ ↦ S.realOperator t η - η) :=
    (S.continuous_realOperator_apply η).sub continuous_const
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hcont.continuousOn
  let C : ℝ := max (‖y‖ + 1) (max K 0 / δ)
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · simp [StronglyContinuousSemigroup.realOperator_zero]
  · by_cases hlt : t < δ
    · have h1 : ‖(1 / t) • (S.realOperator t η - η) - y‖ < 1 := by
        simpa [dist_eq_norm, Real.dist_eq, abs_of_pos htpos] using
          hball htpos (by rw [Real.dist_eq, sub_zero, abs_of_pos htpos]; exact hlt)
      have h2 : ‖(1 / t) • (S.realOperator t η - η)‖ ≤ ‖y‖ + 1 := by
        have htri := norm_add_le ((1 / t) • (S.realOperator t η - η) - y) y
        rw [sub_add_cancel] at htri; linarith
      rw [norm_smul, Real.norm_eq_abs, one_div, abs_of_pos (inv_pos.mpr htpos)] at h2
      have h3 : ‖S.realOperator t η - η‖ ≤ (‖y‖ + 1) * t := by
        have := (inv_mul_le_iff₀ htpos).mp h2
        linarith
      exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) htpos.le)
    · have hK0 : ‖S.realOperator t η - η‖ ≤ max K 0 := (hK t ht).trans (le_max_left K 0)
      have h3 : max K 0 ≤ (max K 0 / δ) * t :=
        (div_mul_cancel₀ _ hδ.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (not_lt.mp hlt) (by positivity))
      exact (hK0.trans h3).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) htpos.le)

private def dyadicStep (T : ℝ) (n : ℕ) : ℝ := T / (2 : ℝ) ^ (n + 1)

private def dyadicTime (T : ℝ) (n : ℕ) : ℝ := T * (1 - 1 / (2 : ℝ) ^ n)

private lemma dyadicStep_pos {T : ℝ} (hT : 0 < T) (n : ℕ) : 0 < dyadicStep T n := by
  unfold dyadicStep; positivity

private lemma dyadicStep_eq_two_mul_succ (T : ℝ) (n : ℕ) :
    dyadicStep T n = 2 * dyadicStep T (n + 1) := by
  unfold dyadicStep; rw [pow_succ]; ring

private lemma dyadicTime_zero (T : ℝ) : dyadicTime T 0 = 0 := by simp [dyadicTime]

private lemma dyadicTime_succ (T : ℝ) (n : ℕ) :
    dyadicTime T (n + 1) = dyadicTime T n + dyadicStep T n := by
  unfold dyadicTime dyadicStep; rw [pow_succ]; ring

private lemma dyadicTime_nonneg {T : ℝ} (hT : 0 < T) (n : ℕ) : 0 ≤ dyadicTime T n := by
  unfold dyadicTime
  have h2 : 1 / (2 : ℝ) ^ n ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  nlinarith

private lemma dyadicTime_lt {T : ℝ} (hT : 0 < T) (n : ℕ) : dyadicTime T n < T := by
  unfold dyadicTime
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
  nlinarith

private lemma dyadicStep_le {T : ℝ} (hT : 0 < T) (n : ℕ) : dyadicStep T n ≤ T :=
  div_le_self hT.le (one_le_pow₀ one_le_two)

private lemma dyadicTime_strictMono {T : ℝ} (hT : 0 < T) : StrictMono (dyadicTime T) :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [dyadicTime_succ]; linarith [dyadicStep_pos hT n]

private lemma dyadicStep_eq_geom (T : ℝ) :
    dyadicStep T = fun n : ℕ ↦ (T / 2) * ((1 / 2 : ℝ) ^ n) := by
  ext n; unfold dyadicStep; rw [pow_succ, one_div_pow]; ring

private lemma tendsto_dyadicStep (T : ℝ) : Tendsto (dyadicStep T) atTop (𝓝 0) := by
  rw [dyadicStep_eq_geom, show (0 : ℝ) = (T / 2) * 0 by ring]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (T / 2)

private lemma tendsto_dyadicTime (T : ℝ) : Tendsto (dyadicTime T) atTop (𝓝 T) := by
  have h : Tendsto (fun n : ℕ ↦ T * (1 - (1 / 2 : ℝ) ^ n)) atTop (𝓝 (T * (1 - 0))) :=
    (tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).const_mul T
  simpa only [sub_zero, mul_one] using h.congr fun n ↦ by simp [dyadicTime]

private lemma summable_dyadicStep (T : ℝ) : Summable (dyadicStep T) := by
  rw [dyadicStep_eq_geom]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (T / 2)

private lemma pairwise_disjoint_dyadicIoc {T : ℝ} (hT : 0 < T) :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦ Ioc (dyadicTime T n) (dyadicTime T (n + 1))) := by
  intro m n hmn; change Disjoint _ _; rw [Set.disjoint_left]
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · intro s hm hn
    linarith [hm.2, hn.1, (dyadicTime_strictMono hT).monotone (Nat.succ_le_of_lt hlt)]
  · intro s hm hn
    linarith [hm.1, hn.2, (dyadicTime_strictMono hT).monotone (Nat.succ_le_of_lt hgt)]

private lemma iUnion_dyadicIoc {T : ℝ} (hT : 0 < T) :
    (⋃ n : ℕ, Ioc (dyadicTime T n) (dyadicTime T (n + 1))) = Ioo 0 T := by
  ext s; simp only [mem_iUnion, mem_Ioc, mem_Ioo]; constructor
  · rintro ⟨n, h1, h2⟩
    exact ⟨lt_of_le_of_lt (dyadicTime_nonneg hT n) h1, lt_of_le_of_lt h2 (dyadicTime_lt hT (n + 1))⟩
  · rintro ⟨hs0, hsT⟩
    classical
    have hex : ∃ n : ℕ, s ≤ dyadicTime T n :=
      let ⟨n, hn⟩ := ((tendsto_dyadicTime T).eventually (Ioi_mem_nhds hsT)).exists; ⟨n, hn.le⟩
    let m : ℕ := Nat.find hex
    have hm_le : s ≤ dyadicTime T m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, dyadicTime_zero] at hm_le; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    exact ⟨k, not_le.mp (Nat.find_min hex (by omega)), by simpa [hk] using hm_le⟩

private lemma measurePreserving_sub_dyadicTime (T : ℝ) (n : ℕ) :
    MeasurePreserving (fun t : ℝ ↦ t - dyadicTime T n)
      (volume.restrict (Ioc (dyadicTime T n) (dyadicTime T (n + 1))))
      (volume.restrict (Ioc 0 (dyadicStep T n))) := by
  have hpre : (fun t : ℝ ↦ t - dyadicTime T n) ⁻¹' Ioc 0 (dyadicStep T n) =
      Ioc (dyadicTime T n) (dyadicTime T (n + 1)) := by
    ext t; simp only [mem_preimage, mem_Ioc, dyadicTime_succ]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  simpa [hpre] using (measurePreserving_sub_right volume (dyadicTime T n)).restrict_preimage
    (s := Ioc 0 (dyadicStep T n)) measurableSet_Ioc

private def dyadicStitch {U : Type*} [Zero U] (T : ℝ) (uStep : ℕ → ℝ → U) (t : ℝ) : U := by
  classical
  exact if h : ∃ n : ℕ, t ∈ Ioc (dyadicTime T n) (dyadicTime T (n + 1)) then
    uStep h.choose (t - dyadicTime T h.choose)
  else 0

private lemma dyadicStitch_eq {U : Type*} [Zero U] {T : ℝ} (hT : 0 < T) (uStep : ℕ → ℝ → U)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ioc (dyadicTime T n) (dyadicTime T (n + 1))) :
    dyadicStitch T uStep t = uStep n (t - dyadicTime T n) := by
  classical
  have hex : ∃ k : ℕ, t ∈ Ioc (dyadicTime T k) (dyadicTime T (k + 1)) := ⟨n, ht⟩
  have hch : hex.choose = n := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_dyadicIoc hT hne) hex.choose_spec ht
  unfold dyadicStitch; rw [dite_eq_left hex, hch]

private lemma memLp_dyadicStitch {U : Type*} [NormedAddCommGroup U] {T : ℝ} (hT : 0 < T)
    (uStep : ℕ → ℝ → U) (hcont : ∀ n, Continuous (uStep n))
    (hsumm : Summable (fun n ↦ ∫ s in (0 : ℝ)..dyadicStep T n, ‖uStep n s‖ ^ 2)) :
    MemLp (dyadicStitch T uStep) 2 (volume.restrict (Ioc 0 T)) := by
  let s : ℕ → Set ℝ := fun n ↦ Ioc (dyadicTime T n) (dyadicTime T (n + 1))
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← iUnion_dyadicIoc hT,
    Measure.restrict_iUnion (pairwise_disjoint_dyadicIoc hT) (fun _ ↦ measurableSet_Ioc)]
  have haesm : AEStronglyMeasurable (dyadicStitch T uStep)
      (Measure.sum (fun n ↦ volume.restrict (s n))) :=
    aestronglyMeasurable_sum_measure_iff.mpr fun n ↦
      ((hcont n).comp (continuous_id.sub continuous_const)).aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc
          fun t ht ↦ (dyadicStitch_eq hT uStep n ht).symm)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top haesm,
    show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  rw [lintegral_sum_measure]
  have hpiece : ∀ n : ℕ, ∫⁻ t in s n, ‖dyadicStitch T uStep t‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ r in (0 : ℝ)..dyadicStep T n, ‖uStep n r‖ ^ 2) := fun n ↦ by
    have hint_n : IntegrableOn (fun r ↦ ‖uStep n r‖ ^ 2) (Ioc 0 (dyadicStep T n)) volume :=
      (((hcont n).norm.pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [setLIntegral_congr_fun measurableSet_Ioc
        (fun t ht ↦ by rw [dyadicStitch_eq hT uStep n ht]),
      (measurePreserving_sub_dyadicTime T n).lintegral_comp
        (((hcont n).eNorm.measurable).pow_const (2 : ℝ)),
      intervalIntegral.integral_of_le (dyadicStep_pos hT n).le,
      ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun r ↦ by
      rw [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [hpiece]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ intervalIntegral.integral_nonneg (dyadicStep_pos hT n).le fun _ _ ↦ sq_nonneg _)
    hsumm]
  exact ENNReal.ofReal_lt_top

private def dyadicStepState {X U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (f : ℝ → X → U → X) (T : ℝ)
    (Hseq : ℕ → Type*) [∀ n, NormedAddCommGroup (Hseq n)]
    [∀ n, InnerProductSpace ℝ (Hseq n)] [∀ n, CompleteSpace (Hseq n)]
    (Lseq : ∀ n, X →L[ℝ] Hseq n) (x₀ η : X) : ℕ → X
  | 0 => x₀
  | n + 1 =>
    let xn := dyadicStepState S B f T Hseq Lseq x₀ η n
    let un := gramianSteeringControl S B (Lseq n) (dyadicStep T n) xn
      (Lseq n (S.realOperator (dyadicStep T n) η))
    semilinearMildSolution S B (fun s y v ↦ f (s + dyadicTime T n) y v)
      (dyadicStep T n) xn un (dyadicStep T n)

private lemma eq_dyadicStepState_at_dyadicTime {X U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {f : ℝ → X → U → X} {T : ℝ} {K : ℝ → ℝ} {c : ℝ}
    (hT : 0 < T) (hf : IsCaratheodoryLipschitzBounded f T K c)
    (Hseq : ℕ → Type*) [∀ n, NormedAddCommGroup (Hseq n)]
    [∀ n, InnerProductSpace ℝ (Hseq n)] [∀ n, CompleteSpace (Hseq n)]
    (Lseq : ∀ n, X →L[ℝ] Hseq n) (x₀ η : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T)))
    (hu_eq : ∀ n t, t ∈ Ioc (dyadicTime T n) (dyadicTime T (n + 1)) →
      u t = gramianSteeringControl S B (Lseq n) (dyadicStep T n)
        (dyadicStepState S B f T Hseq Lseq x₀ η n)
        (Lseq n (S.realOperator (dyadicStep T n) η)) (t - dyadicTime T n)) :
    ∀ n : ℕ, semilinearMildSolution S B f T x₀ u (dyadicTime T n) =
      dyadicStepState S B f T Hseq Lseq x₀ η n := by
  let xStep := dyadicStepState S B f T Hseq Lseq x₀ η
  let uStep : ℕ → ℝ → U := fun n ↦ gramianSteeringControl S B (Lseq n) (dyadicStep T n)
    (xStep n) (Lseq n (S.realOperator (dyadicStep T n) η))
  have hpref : ∀ n : ℕ, ∃ xP : ℝ → X,
      IsSemilinearMildSolution S B f (dyadicTime T n) x₀ u xP ∧ xP (dyadicTime T n) = xStep n := by
    intro n; induction n with
    | zero =>
      refine ⟨fun _ ↦ x₀, isSemilinearMildSolution_iff.mpr ⟨continuousOn_const, fun t ht ↦ ?_⟩,
        rfl⟩
      rw [dyadicTime_zero] at ht; obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      simp [StronglyContinuousSemigroup.realOperator_zero]
    | succ n ih =>
      obtain ⟨xP, hxP, hxPend⟩ := ih
      have htn0 : 0 ≤ dyadicTime T n := dyadicTime_nonneg hT n
      have htn_le : dyadicTime T n ≤ dyadicTime T (n + 1) := by
        rw [dyadicTime_succ]; linarith [dyadicStep_pos hT n]
      have hdiff : dyadicTime T (n + 1) - dyadicTime T n = dyadicStep T n := by
        rw [dyadicTime_succ]; ring
      have hf_step := (hf.shift htn0).mono
        (by linarith [dyadicTime_succ T n, dyadicTime_lt hT (n + 1)])
      have hu_step : MemLp (uStep n) 2 (volume.restrict (Ioc 0 (dyadicStep T n))) :=
        memLp_gramianSteeringControl S B (Lseq n) (dyadicStep T n) _ _
      let yStep := semilinearMildSolution S B (fun s y v ↦ f (s + dyadicTime T n) y v)
        (dyadicStep T n) (xStep n) (uStep n)
      have hyStep : IsSemilinearMildSolution S B (fun s y v ↦ f (s + dyadicTime T n) y v)
          (dyadicStep T n) (xStep n) (uStep n) yStep :=
        isSemilinearMildSolution_semilinearMildSolution S B (dyadicStep_pos hT n).le
          hf_step (xStep n) hu_step
      have hu_pref := hu.mono_measure (Measure.restrict_mono
        (Ioc_subset_Ioc_right (dyadicTime_lt hT n).le) le_rfl)
      have hcat := isSemilinearMildSolution_concat htn0 htn_le
        (hf.mono (dyadicTime_lt hT (n + 1)).le) hu_pref (hdiff ▸ hu_step) hxP
        (hxPend.symm ▸ (hdiff ▸ hyStep))
      have hu_congr : EqOn (fun t ↦ if t ≤ dyadicTime T n then u t
          else uStep n (t - dyadicTime T n)) u (Ioc 0 (dyadicTime T (n + 1))) := fun t ht ↦ by
        by_cases hle : t ≤ dyadicTime T n
        · simp [hle]
        · simp only [hle, ↓reduceIte]; exact (hu_eq n t ⟨not_le.mp hle, ht.2⟩).symm
      refine ⟨fun t ↦ if t ≤ dyadicTime T n then xP t else yStep (t - dyadicTime T n),
        hcat.congr hu_congr (fun _ _ ↦ rfl), ?_⟩
      have hnot : ¬ dyadicTime T (n + 1) ≤ dyadicTime T n := by
        rw [dyadicTime_succ]; linarith [dyadicStep_pos hT n]
      simp only [hnot, ↓reduceIte, hdiff]; rfl
  intro n
  obtain ⟨xP, hxP, hxPend⟩ := hpref n
  have hx_glob := isSemilinearMildSolution_semilinearMildSolution S B hT.le hf x₀ hu
  have htnT : dyadicTime T n ≤ T := (dyadicTime_lt hT n).le
  have hx_res : IsSemilinearMildSolution S B f (dyadicTime T n) x₀ u
      (semilinearMildSolution S B f T x₀ u) :=
    isSemilinearMildSolution_iff.mpr ⟨hx_glob.continuousOn.mono (Icc_subset_Icc_right htnT),
      fun t ht ↦ hx_glob.eq_integral ⟨ht.1, ht.2.trans htnT⟩⟩
  have heq := hx_res.eqOn_of_isSemilinearMildSolution hxP (dyadicTime_nonneg hT n) (hf.mono htnT)
    (hu.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right htnT) le_rfl))
  exact (heq ⟨dyadicTime_nonneg hT n, le_rfl⟩).trans hxPend

end DyadicHelpers

/-! ### Unified adaptive-projection dyadic steering theorem and corollaries -/

section MainTheorems

variable {X U H : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

section AdaptiveDyadic

variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Unified Adaptive-Projection Dyadic Steering Theorem.** Given a sequence of real Hilbert
spaces `Hseq n` and contractive observations `Lseq n : X →L[ℝ] Hseq n` dominating `L`, with
stepwise invertible partial Gramians along the dyadic steps `τ n = T / 2 ^ (n + 1)`, eventual
uniform Condition (E), and eventual backward-shift domination
`‖Lseq (n + 1) (S.realOperator (τ (n + 1)) z)‖ ≤ C_F * ‖Lseq n z‖`, the semilinear system
`(S, B, f)` is `L`-partially exactly controllable to `L '' (S.domain : Set X)` on `[0, T]`. -/
theorem isPartiallyExactlyControllableTo_of_adaptive_dyadic
    (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (L : X →L[ℝ] H)
    {f : ℝ → X → U → X} {T : ℝ} {K : ℝ → ℝ} {c : ℝ}
    (hT : 0 < T) (hf : IsCaratheodoryLipschitzBounded f T K c)
    (Hseq : ℕ → Type*) [∀ n, NormedAddCommGroup (Hseq n)]
    [∀ n, InnerProductSpace ℝ (Hseq n)] [∀ n, CompleteSpace (Hseq n)]
    (Lseq : ∀ n, X →L[ℝ] Hseq n)
    (hLseq_norm : ∀ n, ‖Lseq n‖ ≤ 1)
    (hL_le : ∀ n (x : X), ‖L x‖ ≤ ‖Lseq n x‖)
    (hunit : ∀ n, IsUnit (partialGramian S B (Lseq n) (T / 2 ^ (n + 1))))
    (hE : ∃ N₀ : ℕ, ∃ C_E : ℝ, 0 ≤ C_E ∧ ∀ n ≥ N₀,
      (T / 2 ^ (n + 1)) * ‖Ring.inverse (partialGramian S B (Lseq n) (T / 2 ^ (n + 1)))‖ ≤ C_E)
    (hF : ∃ N₁ : ℕ, ∃ C_F : ℝ, 0 ≤ C_F ∧ ∀ n ≥ N₁, ∀ z : X,
      ‖Lseq (n + 1) (S.realOperator (T / 2 ^ (n + 2)) z)‖ ≤ C_F * ‖Lseq n z‖) :
    IsPartiallyExactlyControllableTo S B f L T (L '' (S.domain : Set X)) := by
  rw [isPartiallyExactlyControllableTo_iff]
  rintro x₀ _ ⟨η, hη, rfl⟩
  obtain ⟨M, hM1, hM⟩ := exists_norm_realOperator_le_on_Icc S T
  obtain ⟨Cη, hCη0, hCη⟩ := exists_norm_realOperator_sub_le_mul_of_mem_domain S hη T
  obtain ⟨N₀, C_E, hCE0, hCE⟩ := hE
  obtain ⟨N₁, C_F, hCF0, hCF⟩ := hF
  let xStep := dyadicStepState S B f T Hseq Lseq x₀ η
  let uStep : ℕ → ℝ → U := fun n ↦ gramianSteeringControl S B (Lseq n) (dyadicStep T n)
    (xStep n) (Lseq n (S.realOperator (dyadicStep T n) η))
  let D : ℝ := Cη + M * c
  have hD0 : 0 ≤ D := add_nonneg hCη0 (mul_nonneg (zero_le_one.trans hM1) hf.nonneg_bound)
  have herr : ∀ n : ℕ, ‖Lseq n (η - xStep (n + 1))‖ ≤ D * dyadicStep T n := by
    intro n
    have hτpos : 0 < dyadicStep T n := dyadicStep_pos hT n
    have hτT : dyadicStep T n ≤ T := dyadicStep_le hT n
    have hf_n : IsCaratheodoryLipschitzBounded (fun s y v ↦ f (s + dyadicTime T n) y v)
        (dyadicStep T n) (fun s ↦ K (s + dyadicTime T n)) c :=
      (hf.shift (dyadicTime_nonneg hT n)).mono
        (by linarith [dyadicTime_succ T n, dyadicTime_lt hT (n + 1)])
    have hu_n : MemLp (uStep n) 2 (volume.restrict (Ioc 0 (dyadicStep T n))) :=
      memLp_gramianSteeringControl S B (Lseq n) (dyadicStep T n) _ _
    have hlin : Lseq n (linearMildSolution S B (xStep n) (uStep n) (dyadicStep T n)) =
        Lseq n (S.realOperator (dyadicStep T n) η) :=
      linearMildSolution_gramianSteeringControl S B (Lseq n) hτpos.le (hunit n) _ _
    have hdev : ‖xStep (n + 1) - linearMildSolution S B (xStep n) (uStep n) (dyadicStep T n)‖ ≤
        M * c * dyadicStep T n :=
      norm_semilinearMildSolution_sub_linear_le S B hτpos.le hf_n (xStep n) hu_n
        (fun s hs ↦ hM s ⟨hs.1, hs.2.trans hτT⟩) ⟨hτpos.le, le_rfl⟩
    have hstep : ‖Lseq n (S.realOperator (dyadicStep T n) η - xStep (n + 1))‖ ≤
        M * c * dyadicStep T n := by
      rw [map_sub, norm_sub_rev, ← hlin, ← map_sub]
      calc ‖Lseq n (xStep (n + 1) -
              linearMildSolution S B (xStep n) (uStep n) (dyadicStep T n))‖
          ≤ ‖Lseq n‖ * ‖xStep (n + 1) -
              linearMildSolution S B (xStep n) (uStep n) (dyadicStep T n)‖ := (Lseq n).le_opNorm _
        _ ≤ 1 * (M * c * dyadicStep T n) :=
            mul_le_mul (hLseq_norm n) hdev (norm_nonneg _) zero_le_one
        _ = M * c * dyadicStep T n := one_mul _
    have hdom : ‖Lseq n (η - S.realOperator (dyadicStep T n) η)‖ ≤ Cη * dyadicStep T n := by
      calc ‖Lseq n (η - S.realOperator (dyadicStep T n) η)‖
          ≤ ‖Lseq n‖ * ‖η - S.realOperator (dyadicStep T n) η‖ := (Lseq n).le_opNorm _
        _ ≤ 1 * (Cη * dyadicStep T n) := by
            rw [norm_sub_rev]
            exact mul_le_mul (hLseq_norm n) (hCη _ ⟨hτpos.le, hτT⟩) (norm_nonneg _) zero_le_one
        _ = Cη * dyadicStep T n := one_mul _
    have hsplit : η - xStep (n + 1) =
        (η - S.realOperator (dyadicStep T n) η) +
          (S.realOperator (dyadicStep T n) η - xStep (n + 1)) := by abel
    rw [hsplit, map_add]
    calc ‖Lseq n (η - S.realOperator (dyadicStep T n) η) +
            Lseq n (S.realOperator (dyadicStep T n) η - xStep (n + 1))‖
        ≤ ‖Lseq n (η - S.realOperator (dyadicStep T n) η)‖ +
            ‖Lseq n (S.realOperator (dyadicStep T n) η - xStep (n + 1))‖ := norm_add_le _ _
      _ ≤ Cη * dyadicStep T n + M * c * dyadicStep T n := add_le_add hdom hstep
      _ = D * dyadicStep T n := by dsimp [D]; ring
  have hsumm : Summable (fun n ↦ ∫ s in (0 : ℝ)..dyadicStep T n, ‖uStep n s‖ ^ 2) := by
    let Ctot : ℝ := 4 * C_E * C_F ^ 2 * D ^ 2
    have hdom_summ : Summable (fun k ↦ Ctot * dyadicStep T (k + (max N₀ N₁ + 1))) :=
      ((summable_dyadicStep T).mul_left Ctot).comp_injective (add_left_injective _)
    refine (summable_nat_add_iff (max N₀ N₁ + 1)).mp (Summable.of_nonneg_of_le
      (fun k ↦ intervalIntegral.integral_nonneg (dyadicStep_pos hT _).le fun _ _ ↦ sq_nonneg _)
      (fun k ↦ ?_) hdom_summ)
    set n : ℕ := k + max N₀ N₁
    have hn0 : N₀ ≤ n + 1 := by omega
    have hn1 : N₁ ≤ n := by omega
    have hτ1 : 0 < dyadicStep T (n + 1) := dyadicStep_pos hT (n + 1)
    have hidx : k + (max N₀ N₁ + 1) = n + 1 := by omega
    rw [hidx]
    have hα : ‖Lseq (n + 1) (S.realOperator (dyadicStep T (n + 1)) η) -
        Lseq (n + 1) (S.realOperator (dyadicStep T (n + 1)) (xStep (n + 1)))‖ ≤
        (2 * C_F * D) * dyadicStep T (n + 1) := by
      rw [← map_sub, ← map_sub]
      calc ‖Lseq (n + 1) (S.realOperator (dyadicStep T (n + 1)) (η - xStep (n + 1)))‖
          ≤ C_F * ‖Lseq n (η - xStep (n + 1))‖ := hCF n hn1 (η - xStep (n + 1))
        _ ≤ C_F * (D * dyadicStep T n) := mul_le_mul_of_nonneg_left (herr n) hCF0
        _ = (2 * C_F * D) * dyadicStep T (n + 1) := by rw [dyadicStep_eq_two_mul_succ]; ring
    calc ∫ s in (0 : ℝ)..dyadicStep T (n + 1), ‖uStep (n + 1) s‖ ^ 2
        ≤ ‖Ring.inverse (partialGramian S B (Lseq (n + 1)) (dyadicStep T (n + 1)))‖ *
            ‖Lseq (n + 1) (S.realOperator (dyadicStep T (n + 1)) η) -
              Lseq (n + 1) (S.realOperator (dyadicStep T (n + 1)) (xStep (n + 1)))‖ ^ 2 :=
          integral_norm_sq_gramianSteeringControl_le S B (Lseq (n + 1)) hτ1.le (hunit (n + 1)) _ _
      _ ≤ ‖Ring.inverse (partialGramian S B (Lseq (n + 1)) (dyadicStep T (n + 1)))‖ *
            ((2 * C_F * D) * dyadicStep T (n + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hα 2) (norm_nonneg _)
      _ = (dyadicStep T (n + 1) *
            ‖Ring.inverse (partialGramian S B (Lseq (n + 1)) (dyadicStep T (n + 1)))‖) *
            (4 * C_F ^ 2 * D ^ 2 * dyadicStep T (n + 1)) := by ring
      _ ≤ C_E * (4 * C_F ^ 2 * D ^ 2 * dyadicStep T (n + 1)) :=
          mul_le_mul_of_nonneg_right (hCE (n + 1) hn0) (by positivity)
      _ = Ctot * dyadicStep T (n + 1) := by dsimp [Ctot]; ring
  let u : ℝ → U := dyadicStitch T uStep
  have hu : MemLp u 2 (volume.restrict (Ioc 0 T)) :=
    memLp_dyadicStitch hT uStep
      (fun n ↦ continuous_gramianSteeringControl S B (Lseq n) (dyadicStep T n) _ _) hsumm
  let x := semilinearMildSolution S B f T x₀ u
  have hx : IsSemilinearMildSolution S B f T x₀ u x :=
    isSemilinearMildSolution_semilinearMildSolution S B hT.le hf x₀ hu
  have hx_grid : ∀ n : ℕ, x (dyadicTime T n) = xStep n :=
    eq_dyadicStepState_at_dyadicTime S B hT hf Hseq Lseq x₀ η hu
      (fun n _ ht ↦ dyadicStitch_eq hT uStep n ht)
  have hlim_η : Tendsto (fun n ↦ L (x (dyadicTime T (n + 1)))) atTop (𝓝 (L η)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (tendsto_dyadicStep T).const_mul D)
    rw [hx_grid (n + 1), norm_sub_rev, ← map_sub]
    exact (hL_le n (η - xStep (n + 1))).trans (herr n)
  have hlim_T : Tendsto (fun n ↦ L (x (dyadicTime T (n + 1)))) atTop (𝓝 (L (x T))) := by
    have ht_within : Tendsto (fun n ↦ dyadicTime T (n + 1)) atTop (𝓝[Icc 0 T] T) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_dyadicTime T).comp (tendsto_add_atTop_nat 1))
        (Eventually.of_forall fun n ↦
          ⟨dyadicTime_nonneg hT (n + 1), (dyadicTime_lt hT (n + 1)).le⟩)
    exact (L.continuous.tendsto (x T)).comp
      ((hx.continuousOn T ⟨hT.le, le_rfl⟩).tendsto.comp ht_within)
  exact ⟨u, hu, x, hx, tendsto_nhds_unique hlim_T hlim_η⟩

end AdaptiveDyadic

section InvarianceCorollaries

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Partial Exact Controllability under Kernel Invariance.** Under bounded inverse-Gramian rate
`HasBoundedInverseGramian S B L T`, coisometry `L ∘L L† = id`, and kernel invariance
`IsKerInvariant S L`, the semilinear system `(S, B, f)` is `L`-partially exactly controllable to
`L '' (S.domain : Set X)` on `[0, T]`. -/
theorem isPartiallyExactlyControllableTo_domain_of_kerInvariant
    (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (L : X →L[ℝ] H)
    {f : ℝ → X → U → X} {T : ℝ} {K : ℝ → ℝ} {c : ℝ}
    (hT : 0 < T) (hf : IsCaratheodoryLipschitzBounded f T K c)
    (hL : L ∘L adjoint L = ContinuousLinearMap.id ℝ H)
    (hE : HasBoundedInverseGramian S B L T) (hF' : IsKerInvariant S L) :
    IsPartiallyExactlyControllableTo S B f L T (L '' (S.domain : Set X)) := by
  obtain ⟨M, hM1, hM⟩ := exists_norm_realOperator_le_on_Icc S T
  obtain ⟨hunit, C, hC0, hC⟩ := hE
  refine isPartiallyExactlyControllableTo_of_adaptive_dyadic S B L hT hf
    (fun _ ↦ H) (fun _ ↦ L) (fun _ ↦ norm_le_one_of_comp_adjoint_eq_id hL) (fun _ _ ↦ le_rfl)
    (fun n ↦ hunit _ ⟨dyadicStep_pos hT n, dyadicStep_le hT n⟩)
    ⟨0, C, hC0, fun n _ ↦ hC _ ⟨dyadicStep_pos hT n, dyadicStep_le hT n⟩⟩
    ⟨0, M, zero_le_one.trans hM1, fun n _ z ↦ (hF'.norm_apply_semigroup_le hL _ z).trans
      (mul_le_mul_of_nonneg_right
        (hM _ ⟨(dyadicStep_pos hT (n + 1)).le, dyadicStep_le hT (n + 1)⟩) (norm_nonneg _))⟩

/-- **Partial Exact Controllability under Eventual Projection Invariance.** Under bounded
inverse-Gramian rate `HasBoundedInverseGramian S B L T`, coisometry `L ∘L L† = id`, and eventual
projection invariance `IsEventuallyProjectionInvariant S L`, the semilinear system `(S, B, f)` is
`L`-partially exactly controllable to `L '' (S.domain : Set X)` on `[0, T]`. -/
theorem isPartiallyExactlyControllableTo_domain_of_eventuallyProjectionInvariant
    (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X) (L : X →L[ℝ] H)
    {f : ℝ → X → U → X} {T : ℝ} {K : ℝ → ℝ} {c : ℝ}
    (hT : 0 < T) (hf : IsCaratheodoryLipschitzBounded f T K c)
    (hL : L ∘L adjoint L = ContinuousLinearMap.id ℝ H)
    (hE : HasBoundedInverseGramian S B L T) (hF : IsEventuallyProjectionInvariant S L) :
    IsPartiallyExactlyControllableTo S B f L T (L '' (S.domain : Set X)) := by
  obtain ⟨hunit, C, hC0, hC⟩ := hE
  obtain ⟨δ, hδ, hnorm_eq⟩ := hF.norm_apply_semigroup_eq hL
  obtain ⟨N₁, hN₁⟩ := (Filter.eventually_atTop.mp
    (((tendsto_dyadicStep T).comp (tendsto_add_atTop_nat 1)).eventually (Iio_mem_nhds hδ)))
  refine isPartiallyExactlyControllableTo_of_adaptive_dyadic S B L hT hf
    (fun _ ↦ H) (fun _ ↦ L) (fun _ ↦ norm_le_one_of_comp_adjoint_eq_id hL) (fun _ _ ↦ le_rfl)
    (fun n ↦ hunit _ ⟨dyadicStep_pos hT n, dyadicStep_le hT n⟩)
    ⟨0, C, hC0, fun n _ ↦ hC _ ⟨dyadicStep_pos hT n, dyadicStep_le hT n⟩⟩
    ⟨N₁, 1, zero_le_one, fun n hn z ↦ by
      rw [one_mul]
      exact (hnorm_eq _ (dyadicStep_pos hT (n + 1)).le (hN₁ n hn) z).le⟩

/-- Product-space specialization of `isPartiallyExactlyControllableTo_domain_of_kerInvariant` for
`X = WithLp 2 (H × G)` and `L = WithLp.fstL 2 ℝ H G`. -/
theorem isPartiallyExactlyControllableTo_domain_fstL_of_kerInvariant {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (S : StronglyContinuousSemigroup (WithLp 2 (H × G))) (B : U →L[ℝ] WithLp 2 (H × G))
    {f : ℝ → WithLp 2 (H × G) → U → WithLp 2 (H × G)} {T : ℝ} {K : ℝ → ℝ} {c : ℝ}
    (hT : 0 < T) (hf : IsCaratheodoryLipschitzBounded f T K c)
    (hE : HasBoundedInverseGramian S B (WithLp.fstL 2 ℝ H G) T)
    (hF' : IsKerInvariant S (WithLp.fstL 2 ℝ H G)) :
    IsPartiallyExactlyControllableTo S B f (WithLp.fstL 2 ℝ H G) T
      (WithLp.fstL 2 ℝ H G '' (S.domain : Set (WithLp 2 (H × G)))) :=
  isPartiallyExactlyControllableTo_domain_of_kerInvariant S B (WithLp.fstL 2 ℝ H G) hT hf
    (withLp_fstL_comp_adjoint H G) hE hF'

/-- Product-space specialization of
`isPartiallyExactlyControllableTo_domain_of_eventuallyProjectionInvariant` for
`X = WithLp 2 (H × G)` and `L = WithLp.fstL 2 ℝ H G`. -/
theorem isPartiallyExactlyControllableTo_domain_fstL_of_eventuallyProjectionInvariant {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (S : StronglyContinuousSemigroup (WithLp 2 (H × G))) (B : U →L[ℝ] WithLp 2 (H × G))
    {f : ℝ → WithLp 2 (H × G) → U → WithLp 2 (H × G)} {T : ℝ} {K : ℝ → ℝ} {c : ℝ}
    (hT : 0 < T) (hf : IsCaratheodoryLipschitzBounded f T K c)
    (hE : HasBoundedInverseGramian S B (WithLp.fstL 2 ℝ H G) T)
    (hF : IsEventuallyProjectionInvariant S (WithLp.fstL 2 ℝ H G)) :
    IsPartiallyExactlyControllableTo S B f (WithLp.fstL 2 ℝ H G) T
      (WithLp.fstL 2 ℝ H G '' (S.domain : Set (WithLp 2 (H × G)))) :=
  isPartiallyExactlyControllableTo_domain_of_eventuallyProjectionInvariant S B (WithLp.fstL 2 ℝ H G)
    hT hf (withLp_fstL_comp_adjoint H G) hE hF

end InvarianceCorollaries

end MainTheorems

/-! ### Concrete semilinear and sharpness witnesses -/

section Witnesses

private lemma norm_toLp_fst_zero (a : ℝ) : ‖WithLp.toLp 2 (a, (0 : ℝ))‖ = |a| := by
  have hsq : ‖WithLp.toLp 2 (a, (0 : ℝ))‖ ^ 2 = |a| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]; simp [sq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 (a, (0 : ℝ))), abs_nonneg a]

/-- Nontrivial semilinear witness on `WithLp 2 (ℝ × ℝ)` with nonzero bounded Lipschitz nonlinearity
`f t x u = (sin ‖x‖, 0)`: satisfies `HasBoundedInverseGramian`, `IsKerInvariant`, and
`IsEventuallyProjectionInvariant`, so both kernel-invariance and eventual projection-invariance
theorems apply and yield full `L`-partial exact controllability on `[0, 1]`. -/
theorem exists_semilinear_partiallyExactlyControllable_withLp :
    ∃ (S : StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ)))
      (B : ℝ →L[ℝ] WithLp 2 (ℝ × ℝ))
      (f : ℝ → WithLp 2 (ℝ × ℝ) → ℝ → WithLp 2 (ℝ × ℝ))
      (K : ℝ → ℝ) (c : ℝ),
      f ≠ 0 ∧ IsCaratheodoryLipschitzBounded f 1 K c ∧
        HasBoundedInverseGramian S B (WithLp.fstL 2 ℝ ℝ ℝ) 1 ∧
        IsKerInvariant S (WithLp.fstL 2 ℝ ℝ ℝ) ∧
        IsEventuallyProjectionInvariant S (WithLp.fstL 2 ℝ ℝ ℝ) ∧
        IsPartiallyExactlyControllableTo S B f (WithLp.fstL 2 ℝ ℝ ℝ) 1
          (WithLp.fstL 2 ℝ ℝ ℝ '' (S.domain : Set (WithLp 2 (ℝ × ℝ)))) ∧
        IsPartiallyExactlyControllable S B f (WithLp.fstL 2 ℝ ℝ ℝ) 1 := by
  let X := WithLp 2 (ℝ × ℝ)
  let S := StronglyContinuousSemigroup.id X
  let L : X →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
  let B : ℝ →L[ℝ] X := adjoint L
  let f : ℝ → X → ℝ → X := fun _ x _ ↦ WithLp.toLp 2 (Real.sin ‖x‖, (0 : ℝ))
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hfst := congrArg L
      (congrFun (congrFun (congrFun h0 0) (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))) 0)
    change Real.sin ‖WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))‖ = 0 at hfst
    rw [norm_toLp_fst_zero, abs_one] at hfst
    exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne' hfst
  have hf : IsCaratheodoryLipschitzBounded f 1 (fun _ ↦ 1) 1 :=
    { nonneg_bound := zero_le_one
      norm_le := fun _ _ x _ ↦ by rw [norm_toLp_fst_zero]; exact Real.abs_sin_le_one ‖x‖
      aestronglyMeasurable_time := fun _ _ ↦ aestronglyMeasurable_const
      integrable_lipschitz := integrableOn_const (hs := measure_Ioc_lt_top.ne)
      nonneg_lipschitz := fun _ _ ↦ zero_le_one
      lipschitz_state := fun _ _ x₁ x₂ _ ↦ by
        have hsub : f 0 x₁ 0 - f 0 x₂ 0 =
            WithLp.toLp 2 (Real.sin ‖x₁‖ - Real.sin ‖x₂‖, (0 : ℝ)) :=
          WithLp.ofLp_injective 2 (Prod.ext rfl (sub_self 0))
        change ‖f 0 x₁ 0 - f 0 x₂ 0‖ ≤ 1 * ‖x₁ - x₂‖
        rw [hsub, norm_toLp_fst_zero, one_mul]
        exact (Real.abs_sin_sub_sin_le ‖x₁‖ ‖x₂‖).trans (abs_norm_sub_norm_le x₁ x₂)
      continuous_control := fun _ _ _ ↦ continuous_const }
  have hE : HasBoundedInverseGramian S B L 1 :=
    HasBoundedInverseGramian.of_coercive_linear zero_lt_one fun t ht h ↦ by
      rw [inner_partialGramian_self S B L ht.1.le h]
      have hB : ∀ s : ℝ, adjoint B (S.hilbertAdjoint.realOperator s (adjoint L h)) = h := fun s ↦ by
        rw [StronglyContinuousSemigroup.hilbertAdjoint_realOperator,
          StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply,
          ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.comp_apply,
          withLp_fstL_comp_adjoint, ContinuousLinearMap.id_apply]
      simp_rw [hB]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hF' : IsKerInvariant S L := fun _ _ hx ↦ by
    simpa [S, StronglyContinuousSemigroup.id_apply] using hx
  have hF : IsEventuallyProjectionInvariant S L := ⟨1, zero_lt_one, fun _ _ _ ↦ by simp [S]⟩
  have hctrl_dom1 := isPartiallyExactlyControllableTo_domain_fstL_of_kerInvariant S B zero_lt_one
    hf hE hF'
  have hctrl_dom2 := isPartiallyExactlyControllableTo_domain_fstL_of_eventuallyProjectionInvariant
    S B zero_lt_one hf hE hF
  have hdom_all : ∀ x : X, x ∈ S.domain := fun x ↦ (S.mem_domain_iff_tendsto x).mpr ⟨0, by
    rw [show (fun t : ℝ ↦ (1 / t) • (S.realOperator t x - x)) = fun _ ↦ 0 by
      ext t; simp [S, StronglyContinuousSemigroup.realOperator_def]]
    exact tendsto_const_nhds⟩
  exact ⟨S, B, f, fun _ ↦ 1, 1, hf_ne, hf, hE, hF', hF, hctrl_dom1,
    isPartiallyExactlyControllable_iff.mpr fun x₀ h ↦
      isPartiallyExactlyControllableTo_iff.mp hctrl_dom2 x₀ h
        ⟨WithLp.toLp 2 (h, (0 : ℝ)), hdom_all _, rfl⟩⟩

/-- Negative witness for `HasBoundedInverseGramian` on `ℝ`: with `B = 0`, `Q_L(t) = 0` is not
invertible on `(0, 1]`. -/
theorem exists_not_hasBoundedInverseGramian_real :
    ∃ (S : StronglyContinuousSemigroup ℝ) (B : ℝ →L[ℝ] ℝ) (L : ℝ →L[ℝ] ℝ),
      ¬ HasBoundedInverseGramian S B L 1 := by
  refine ⟨StronglyContinuousSemigroup.id ℝ, 0, ContinuousLinearMap.id ℝ ℝ, fun hE ↦ ?_⟩
  have hunit := hE.isUnit (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ Ioc 0 1)
  have hzero : partialGramian (StronglyContinuousSemigroup.id ℝ) (0 : ℝ →L[ℝ] ℝ)
      (ContinuousLinearMap.id ℝ ℝ) 1 = 0 := by
    ext; rw [partialGramian_apply, controllabilityGramian_apply _ _ zero_le_one]; simp
  rw [hzero] at hunit
  have h1 := ContinuousLinearMap.apply_ringInverse_apply hunit (1 : ℝ); simp at h1

/-- Negative witness for both `IsKerInvariant` and `IsEventuallyProjectionInvariant` on
`WithLp 2 (ℝ × ℝ)`: the shear semigroup `S(t)(x₁, x₂) = (x₁ + t x₂, x₂)` mixes `ker(fstL)` into
the first coordinate for every `t > 0`. -/
theorem exists_not_isKerInvariant_and_not_isEventuallyProjectionInvariant_withLp :
    ∃ (S : StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ))),
      ¬ IsKerInvariant S (WithLp.fstL 2 ℝ ℝ ℝ) ∧
        ¬ IsEventuallyProjectionInvariant S (WithLp.fstL 2 ℝ ℝ ℝ) := by
  let X := WithLp 2 (ℝ × ℝ)
  let N : X →L[ℝ] X :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (WithLp.sndL 2 ℝ ℝ ℝ))
  let S : StronglyContinuousSemigroup X :=
    { toFun := fun t ↦ ContinuousLinearMap.id ℝ X + (t : ℝ) • N
      map_zero' := by ext x; exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      map_add' := fun s t ↦ by
        ext x; apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
        · simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
            ContinuousLinearMap.comp_apply, NNReal.coe_add]
          change (WithLp.ofLp x).1 + ((s : ℝ) + (t : ℝ)) * (WithLp.ofLp x).2 =
            ((WithLp.ofLp x).1 + (t : ℝ) * (WithLp.ofLp x).2) +
              (s : ℝ) * ((WithLp.ofLp x).2 + (t : ℝ) * 0); ring
        · simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
            ContinuousLinearMap.comp_apply]
          change (WithLp.ofLp x).2 + ((s + t : ℝ≥0) : ℝ) * 0 =
            ((WithLp.ofLp x).2 + (t : ℝ) * 0) + (s : ℝ) * 0; ring
      continuousAt_zero' := fun x ↦ by
        rw [show (fun t : ℝ≥0 ↦ (ContinuousLinearMap.id ℝ X + (t : ℝ) • N) x) =
          fun t : ℝ≥0 ↦ x + (t : ℝ) • N x by ext t; simp]
        exact (continuous_const.add (NNReal.continuous_coe.smul continuous_const)).continuousAt }
  let L : X →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
  let e₂ : X := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
  have hLe₂ : L e₂ = 0 := rfl
  have hLSe₂ : ∀ t : ℝ≥0, L (S t e₂) = (t : ℝ) := fun t ↦ by
    change (0 : ℝ) + (t : ℝ) * 1 = (t : ℝ); ring
  have hLadj : ∀ r : ℝ, L (adjoint L r) = r := fun r ↦
    DFunLike.congr_fun (withLp_fstL_comp_adjoint ℝ ℝ) r
  refine ⟨S, fun hker ↦ ?_, fun ⟨δ, hδ, hinv⟩ ↦ ?_⟩
  · have h1 := hker 1 e₂ hLe₂; rw [hLSe₂ 1] at h1; exact one_ne_zero h1
  · let t₀ : ℝ≥0 := ⟨δ / 2, by positivity⟩
    have h1 := congrArg L (hinv t₀ (by change δ / 2 < δ; linarith) e₂)
    rw [hLadj, hLadj, hLe₂, hLSe₂] at h1; change δ / 2 = 0 at h1; linarith

end Witnesses

end PaperLib.SemilinearControl

end
