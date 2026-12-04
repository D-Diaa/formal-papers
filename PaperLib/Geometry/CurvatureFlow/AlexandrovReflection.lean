module
public import PaperLib.LowDimTopology.Hyperbolic.HyperbolicHexagon
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
/-!
# Alexandrov Reflection Geometry in Euclidean and Constant-Curvature Space Forms

This module develops (under standard Lean axioms) coordinate-free Alexandrov reflection geometry
across Euclidean inner
product spaces and the ambient linear models of the constant-curvature space forms: the unit sphere
$S \subset \mathbb{R} \times E$ ($K = 1$) and the upper unit hyperboloid
`TauCeti.hyperboloid E` $\subset \mathbb{R} \times E$ ($K = -1$).

## Main declarations

- **Euclidean affine hyperplane reflections**: `TauCeti.affineHyperplane`,
  `TauCeti.affineHalfSpacePos`, `TauCeti.affineHalfSpaceNeg`, `TauCeti.affineReflect`,
  `TauCeti.inner_affineReflect`, `TauCeti.affineReflect_involutive`,
  `TauCeti.affineReflect_eq_self_iff`, `TauCeti.isometry_affineReflect`,
  `TauCeti.norm_affineReflect_sq`, `TauCeti.norm_affineReflect_lt_of_pos`.
- **Alexandrov reflection predicates**: `TauCeti.ReflectsAcross`,
  `TauCeti.ReflectsStrictlyAcross`, `TauCeti.ReflectsStrictlyUpTo`,
  `TauCeti.reflectsStrictlyAcross_ball`, `TauCeti.reflectsStrictlyUpTo_ball`,
  `TauCeti.exists_reflectsStrictlyUpTo`, `TauCeti.exists_not_reflectsAcross`.
- **Quantitative Chow radial comparison & tangential control**:
  `TauCeti.sq_norm_sub_sq_le_of_reflectsAcross`, `TauCeti.norm_sub_le_two_mul_of_reflectsAcross`,
  `TauCeti.inner_normal_nonneg_of_reflectsAcross`, `TauCeti.inner_tangent_le_of_reflectsAcross`,
  `TauCeti.tangential_norm_le_of_reflectsAcross`,
  `TauCeti.sq_norm_sub_sq_le_inner_normal_sq_of_reflectsAcross`.
- **Spherical linear-model reflections ($K = 1$)**: `TauCeti.sphereForm`,
  `TauCeti.unitSphereSet`, `TauCeti.sphereBasepoint`, `TauCeti.sphereGeodesic`,
  `TauCeti.sphereReflectNormal`, `TauCeti.sphereReflect`, `TauCeti.sphereDist`,
  `TauCeti.sphereDist_sphereReflect_basepoint_lt`, `TauCeti.SphereReflectsAcross`,
  `TauCeti.SphereReflectsStrictlyAcross`, `TauCeti.SphereReflectsStrictlyUpTo`,
  `TauCeti.sphereReflectsStrictlyAcross_ball`, `TauCeti.sphereReflectsStrictlyUpTo_ball`,
  `TauCeti.exists_sphereReflectsStrictlyUpTo`, `TauCeti.exists_not_sphereReflectsAcross`.
- **Hyperbolic linear-model reflections ($K = -1$)**: `TauCeti.hyperboloidBasepoint`,
  `TauCeti.hyperboloidGeodesic`, `TauCeti.hyperboloidReflectNormal`,
  `TauCeti.isSpacelikeUnit_hyperboloidReflectNormal`, `TauCeti.hyperboloidReflect`,
  `TauCeti.hyperboloidReflect_fst_pos`, `TauCeti.hyperboloidReflectMap`,
  `TauCeti.hyperboloidDist_hyperboloidReflectMap`,
  `TauCeti.hyperboloidDist_hyperboloidReflectMap_basepoint_lt`,
  `TauCeti.HyperboloidReflectsAcross`, `TauCeti.HyperboloidReflectsStrictlyAcross`,
  `TauCeti.HyperboloidReflectsStrictlyUpTo`, `TauCeti.hyperboloidReflectsStrictlyAcross_ball`,
  `TauCeti.hyperboloidReflectsStrictlyUpTo_ball`, `TauCeti.exists_hyperboloidReflectsStrictlyUpTo`,
  `TauCeti.exists_not_hyperboloidReflectsAcross`.
-/
@[expose] public section

noncomputable section

open Set Filter
open scoped InnerProductSpace Topology

namespace TauCeti

/-! ### Euclidean Affine Hyperplane Reflections -/

section EuclideanReflections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine hyperplane $\{x \in E \mid \langle x, e \rangle = c\}$ normal to $e$ at level $c$. -/
def affineHyperplane (e : E) (c : ℝ) : Set E :=
  {x | ⟪x, e⟫_ℝ = c}

/-- Definitional expansion of `affineHyperplane`. -/
lemma affineHyperplane_def (e : E) (c : ℝ) : affineHyperplane e c = {x | ⟪x, e⟫_ℝ = c} := rfl

@[simp, grind =]
theorem mem_affineHyperplane {e : E} {c : ℝ} {x : E} :
    x ∈ affineHyperplane e c ↔ ⟪x, e⟫_ℝ = c := Iff.rfl

/-- The open positive affine half-space $\{x \in E \mid c < \langle x, e \rangle\}$. -/
def affineHalfSpacePos (e : E) (c : ℝ) : Set E :=
  {x | c < ⟪x, e⟫_ℝ}

/-- Definitional expansion of `affineHalfSpacePos`. -/
lemma affineHalfSpacePos_def (e : E) (c : ℝ) : affineHalfSpacePos e c = {x | c < ⟪x, e⟫_ℝ} := rfl

@[simp, grind =]
theorem mem_affineHalfSpacePos {e : E} {c : ℝ} {x : E} :
    x ∈ affineHalfSpacePos e c ↔ c < ⟪x, e⟫_ℝ := Iff.rfl

/-- The open negative affine half-space $\{x \in E \mid \langle x, e \rangle < c\}$. -/
def affineHalfSpaceNeg (e : E) (c : ℝ) : Set E :=
  {x | ⟪x, e⟫_ℝ < c}

/-- Definitional expansion of `affineHalfSpaceNeg`. -/
lemma affineHalfSpaceNeg_def (e : E) (c : ℝ) : affineHalfSpaceNeg e c = {x | ⟪x, e⟫_ℝ < c} := rfl

@[simp, grind =]
theorem mem_affineHalfSpaceNeg {e : E} {c : ℝ} {x : E} :
    x ∈ affineHalfSpaceNeg e c ↔ ⟪x, e⟫_ℝ < c := Iff.rfl

/-- Orthogonal reflection across the affine hyperplane $\{x \in E \mid \langle x, e \rangle = c\}$
for a unit normal $e$: $R_{e,c}(x) = x - 2(\langle x, e \rangle - c) e$. -/
def affineReflect (e : E) (c : ℝ) (x : E) : E :=
  x - (2 * (⟪x, e⟫_ℝ - c)) • e

/-- Definitional expansion of `affineReflect`. -/
lemma affineReflect_def (e : E) (c : ℝ) (x : E) :
    affineReflect e c x = x - (2 * (⟪x, e⟫_ℝ - c)) • e := rfl

/-- The normal coordinate under `affineReflect` reflects across `c`. -/
theorem inner_affineReflect {e : E} (he : ‖e‖ = 1) (c : ℝ) (x : E) :
    ⟪affineReflect e c x, e⟫_ℝ = 2 * c - ⟪x, e⟫_ℝ := by
  rw [affineReflect_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, he]
  ring

/-- Applying `affineReflect e c` twice with unit normal `e` is the identity. -/
theorem affineReflect_affineReflect {e : E} (he : ‖e‖ = 1) (c : ℝ) (x : E) :
    affineReflect e c (affineReflect e c x) = x := by
  rw [affineReflect_def, inner_affineReflect he, affineReflect_def]
  have hcoef : 2 * (2 * c - ⟪x, e⟫_ℝ - c) = -(2 * (⟪x, e⟫_ℝ - c)) := by ring
  rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- `affineReflect e c` is an involution whenever `‖e‖ = 1`. -/
theorem affineReflect_involutive {e : E} (he : ‖e‖ = 1) (c : ℝ) :
    Function.Involutive (affineReflect e c) :=
  affineReflect_affineReflect he c

/-- Fixed points of `affineReflect e c` for unit `e` are precisely the hyperplane
`⟪x, e⟫_ℝ = c`. -/
theorem affineReflect_eq_self_iff {e : E} (he : ‖e‖ = 1) (c : ℝ) (x : E) :
    affineReflect e c x = x ↔ ⟪x, e⟫_ℝ = c := by
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    norm_num at he
  rw [affineReflect_def, sub_eq_self, smul_eq_zero]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h he0
  · intro h
    left
    linarith

/-- `affineReflect e c` preserves Euclidean distances between points when `‖e‖ = 1`. -/
theorem norm_affineReflect_sub {e : E} (he : ‖e‖ = 1) (c : ℝ) (x y : E) :
    ‖affineReflect e c x - affineReflect e c y‖ = ‖x - y‖ := by
  have hdiff : affineReflect e c x - affineReflect e c y =
      (x - y) - (2 * ⟪x - y, e⟫_ℝ) • e := by
    rw [affineReflect_def, affineReflect_def, inner_sub_left]
    have hsm : (2 * (⟪x, e⟫_ℝ - ⟪y, e⟫_ℝ)) • e =
        (2 * (⟪x, e⟫_ℝ - c)) • e - (2 * (⟪y, e⟫_ℝ - c)) • e := by
      rw [← sub_smul]
      congr 1
      ring
    rw [hsm]
    abel
  have hsq : ‖affineReflect e c x - affineReflect e c y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one,
      sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `affineReflect e c` is a global isometry of `E` whenever `‖e‖ = 1`. -/
theorem isometry_affineReflect {e : E} (he : ‖e‖ = 1) (c : ℝ) :
    Isometry (affineReflect e c) :=
  Isometry.of_dist_eq fun x y ↦ by simp only [dist_eq_norm, norm_affineReflect_sub he]

/-- `affineReflect e c` is continuous for every normal vector `e` and level `c`. -/
@[fun_prop]
theorem continuous_affineReflect (e : E) (c : ℝ) : Continuous (affineReflect e c) := by
  unfold affineReflect
  exact continuous_id.sub
    ((continuous_const.mul ((continuous_id.inner continuous_const).sub continuous_const)).smul
      continuous_const)

/-- Exact squared-norm identity under affine hyperplane reflection across level `c`:
`‖affineReflect e c x‖ ^ 2 = ‖x‖ ^ 2 - 4 * c * (⟪x, e⟫_ℝ - c)`. -/
theorem norm_affineReflect_sq {e : E} (he : ‖e‖ = 1) (c : ℝ) (x : E) :
    ‖affineReflect e c x‖ ^ 2 = ‖x‖ ^ 2 - 4 * c * (⟪x, e⟫_ℝ - c) := by
  rw [affineReflect_def, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, he,
    mul_one, sq_abs]
  ring

/-- Reflecting a point from the positive side of a hyperplane at level `c > 0` strictly decreases
its norm. -/
theorem norm_affineReflect_lt_of_pos {e : E} (he : ‖e‖ = 1) {c : ℝ} (hc : 0 < c) {x : E}
    (hx : c < ⟪x, e⟫_ℝ) : ‖affineReflect e c x‖ < ‖x‖ := by
  have hsq : ‖affineReflect e c x‖ ^ 2 < ‖x‖ ^ 2 := by
    rw [norm_affineReflect_sq he]
    nlinarith
  nlinarith [norm_nonneg (affineReflect e c x), norm_nonneg x]

/-- Reflection maps the open positive half-space into the open negative half-space. -/
theorem affineReflect_mem_neg_of_pos {e : E} (he : ‖e‖ = 1) {c : ℝ} {x : E}
    (hx : x ∈ affineHalfSpacePos e c) : affineReflect e c x ∈ affineHalfSpaceNeg e c := by
  rw [mem_affineHalfSpacePos] at hx
  rw [mem_affineHalfSpaceNeg, inner_affineReflect he]
  linarith

end EuclideanReflections

/-! ### Alexandrov Reflection Predicates -/

section AlexandrovPredicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `Ω` **reflects across** the hyperplane `⟪·, e⟫_ℝ = c` if every point of `Ω` in the open
positive half-space reflects into `Ω`. -/
def ReflectsAcross (Ω : Set E) (e : E) (c : ℝ) : Prop :=
  ∀ x ∈ Ω, c < ⟪x, e⟫_ℝ → affineReflect e c x ∈ Ω

/-- Definitional expansion of `ReflectsAcross`. -/
lemma reflectsAcross_def (Ω : Set E) (e : E) (c : ℝ) :
    ReflectsAcross Ω e c ↔ ∀ x ∈ Ω, c < ⟪x, e⟫_ℝ → affineReflect e c x ∈ Ω := Iff.rfl

@[simp, grind =]
theorem reflectsAcross_iff {Ω : Set E} {e : E} {c : ℝ} :
    ReflectsAcross Ω e c ↔ ∀ x ∈ Ω, c < ⟪x, e⟫_ℝ → affineReflect e c x ∈ Ω := Iff.rfl

/-- `Ω` **reflects strictly across** `⟪·, e⟫_ℝ = c` if every point of `closure Ω` in the open
positive half-space reflects into `Ω`. -/
def ReflectsStrictlyAcross (Ω : Set E) (e : E) (c : ℝ) : Prop :=
  ∀ x ∈ closure Ω, c < ⟪x, e⟫_ℝ → affineReflect e c x ∈ Ω

/-- Definitional expansion of `ReflectsStrictlyAcross`. -/
lemma reflectsStrictlyAcross_def (Ω : Set E) (e : E) (c : ℝ) :
    ReflectsStrictlyAcross Ω e c ↔ ∀ x ∈ closure Ω, c < ⟪x, e⟫_ℝ → affineReflect e c x ∈ Ω :=
  Iff.rfl

@[simp, grind =]
theorem reflectsStrictlyAcross_iff {Ω : Set E} {e : E} {c : ℝ} :
    ReflectsStrictlyAcross Ω e c ↔ ∀ x ∈ closure Ω, c < ⟪x, e⟫_ℝ → affineReflect e c x ∈ Ω :=
  Iff.rfl

/-- Strict reflection implies reflection on `Ω`. -/
theorem ReflectsStrictlyAcross.toReflectsAcross {Ω : Set E} {e : E} {c : ℝ}
    (h : ReflectsStrictlyAcross Ω e c) : ReflectsAcross Ω e c :=
  fun x hx hxc ↦ h x (subset_closure hx) hxc

/-- `Ω` **reflects strictly up to** level `c₀` in direction `e` if it reflects strictly across
every hyperplane at level `c ≥ c₀`. -/
def ReflectsStrictlyUpTo (Ω : Set E) (e : E) (c₀ : ℝ) : Prop :=
  ∀ c ≥ c₀, ReflectsStrictlyAcross Ω e c

/-- Definitional expansion of `ReflectsStrictlyUpTo`. -/
lemma reflectsStrictlyUpTo_def (Ω : Set E) (e : E) (c₀ : ℝ) :
    ReflectsStrictlyUpTo Ω e c₀ ↔ ∀ c ≥ c₀, ReflectsStrictlyAcross Ω e c := Iff.rfl

@[simp, grind =]
theorem reflectsStrictlyUpTo_iff {Ω : Set E} {e : E} {c₀ : ℝ} :
    ReflectsStrictlyUpTo Ω e c₀ ↔ ∀ c ≥ c₀, ReflectsStrictlyAcross Ω e c := Iff.rfl

/-- Monotonicity of `ReflectsStrictlyUpTo` in the threshold level. -/
theorem ReflectsStrictlyUpTo.mono {Ω : Set E} {e : E} {c₀ c₁ : ℝ}
    (h : ReflectsStrictlyUpTo Ω e c₀) (hle : c₀ ≤ c₁) : ReflectsStrictlyUpTo Ω e c₁ :=
  fun c hc ↦ h c (hle.trans hc)

/-- Strict reflection up to `c₀` entails strict reflection at `c₀`. -/
theorem ReflectsStrictlyUpTo.toReflectsStrictlyAcross {Ω : Set E} {e : E} {c₀ : ℝ}
    (h : ReflectsStrictlyUpTo Ω e c₀) : ReflectsStrictlyAcross Ω e c₀ :=
  h c₀ le_rfl

/-- Strict reflection up to `c₀` entails reflection at `c₀`. -/
theorem ReflectsStrictlyUpTo.toReflectsAcross {Ω : Set E} {e : E} {c₀ : ℝ}
    (h : ReflectsStrictlyUpTo Ω e c₀) : ReflectsAcross Ω e c₀ :=
  h.toReflectsStrictlyAcross.toReflectsAcross

/-- Every open ball centered at the origin reflects strictly across any hyperplane at positive
level `c > 0`. -/
theorem reflectsStrictlyAcross_ball {e : E} (he : ‖e‖ = 1) {r c : ℝ} (hc : 0 < c) :
    ReflectsStrictlyAcross (Metric.ball (0 : E) r) e c := by
  intro x hx hxc
  have hcl : ‖x‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using Metric.closure_ball_subset_closedBall hx
  have hlt : ‖affineReflect e c x‖ < ‖x‖ := norm_affineReflect_lt_of_pos he hc hxc
  simpa [Metric.mem_ball, dist_zero_right] using hlt.trans_le hcl

/-- Every open ball centered at the origin reflects strictly up to any positive threshold
`c₀ > 0`. -/
theorem reflectsStrictlyUpTo_ball {e : E} (he : ‖e‖ = 1) {r c₀ : ℝ} (hc₀ : 0 < c₀) :
    ReflectsStrictlyUpTo (Metric.ball (0 : E) r) e c₀ :=
  fun _ hc ↦ reflectsStrictlyAcross_ball he (hc₀.trans_le hc)

private lemma exists_unit_vector [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Positive non-vacuity witness for `ReflectsStrictlyUpTo` (and hence `ReflectsStrictlyAcross`
and `ReflectsAcross`) on any nontrivial real inner product space. -/
theorem exists_reflectsStrictlyUpTo [Nontrivial E] :
    ∃ (Ω : Set E) (e : E) (c₀ : ℝ),
      ‖e‖ = 1 ∧ 0 < c₀ ∧ Ω.Nonempty ∧ ReflectsStrictlyUpTo Ω e c₀ := by
  obtain ⟨e, he⟩ := exists_unit_vector (E := E)
  exact ⟨Metric.ball 0 1, e, 1 / 2, he, by norm_num, ⟨0, by simp⟩,
    reflectsStrictlyUpTo_ball he (by norm_num)⟩

/-- Negative non-tautology witness for `ReflectsAcross` (and hence `ReflectsStrictlyAcross` and
`ReflectsStrictlyUpTo`) on any nontrivial real inner product space. -/
theorem exists_not_reflectsAcross [Nontrivial E] :
    ∃ (Ω : Set E) (e : E) (c : ℝ),
      ‖e‖ = 1 ∧ Ω.Nonempty ∧ ¬ ReflectsAcross Ω e c := by
  obtain ⟨e, he⟩ := exists_unit_vector (E := E)
  refine ⟨Metric.ball e (1 / 2), e, 0, he, ⟨e, by simp⟩, ?_⟩
  intro hRefl
  have hmem : e ∈ Metric.ball e (1 / 2) := by simp
  have hpos : (0 : ℝ) < ⟪e, e⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  have href := hRefl e hmem hpos
  rw [Metric.mem_ball, dist_eq_norm, affineReflect_def, real_inner_self_eq_norm_sq, he] at href
  have hsub : e - (2 * ((1 : ℝ) ^ 2 - 0)) • e - e = (-2 : ℝ) • e := by
    rw [show (2 * ((1 : ℝ) ^ 2 - 0)) = (2 : ℝ) by norm_num]
    module
  rw [hsub, norm_smul, Real.norm_eq_abs, he] at href
  norm_num at href

end AlexandrovPredicates

/-! ### Quantitative Chow Radial Comparison and Tangential Control -/

section ChowComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Quantitative Chow radial comparison**: if a preconnected domain `Ω` containing `0` reflects
across every hyperplane at level `c₀ ≥ 0`, and `x₀ ∉ Ω`, then every `y ∈ closure Ω` satisfies
`‖y‖ ^ 2 - ‖x₀‖ ^ 2 ≤ 2 * c₀ * ‖y - x₀‖`. -/
theorem sq_norm_sub_sq_le_of_reflectsAcross {Ω : Set E} (hΩ : IsPreconnected Ω)
    (h0 : (0 : E) ∈ Ω) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hRefl : ∀ e : E, ‖e‖ = 1 → ReflectsAcross Ω e c₀)
    {x₀ : E} (hx₀ : x₀ ∉ Ω) {y : E} (hy : y ∈ closure Ω) :
    ‖y‖ ^ 2 - ‖x₀‖ ^ 2 ≤ 2 * c₀ * ‖y - x₀‖ := by
  let f : E → ℝ := fun z ↦ ‖z‖ ^ 2 - ‖x₀‖ ^ 2 - 2 * c₀ * ‖z - x₀‖
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ hx₀ (h ▸ h0)
  have hf0 : f 0 < 0 := by
    dsimp only [f]
    rw [norm_zero, zero_sub, norm_neg]
    have hpos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    nlinarith [sq_pos_of_pos hpos]
  have hf_ne_zero : ∀ z ∈ Ω, f z ≠ 0 := by
    intro z hz hfz
    have hzx : z ≠ x₀ := fun h ↦ hx₀ (h ▸ hz)
    have hd_pos : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    let e : E := ‖z - x₀‖⁻¹ • (z - x₀)
    have he : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd_pos.ne']
    have hpol : 2 * ⟪z, z - x₀⟫_ℝ = ‖z‖ ^ 2 - ‖x₀‖ ^ 2 + ‖z - x₀‖ ^ 2 := by
      have hsq := norm_sub_sq_real z (z - x₀)
      rw [sub_sub_cancel] at hsq
      linarith
    have hfz' : ‖z‖ ^ 2 - ‖x₀‖ ^ 2 = 2 * c₀ * ‖z - x₀‖ := by
      dsimp only [f] at hfz
      linarith
    have hinner : ⟪z, e⟫_ℝ - c₀ = ‖z - x₀‖ / 2 := by
      dsimp only [e]
      rw [inner_smul_right]
      have hmul : 2 * ‖z - x₀‖ * (‖z - x₀‖⁻¹ * ⟪z, z - x₀⟫_ℝ - c₀) = ‖z - x₀‖ ^ 2 := by
        have h1 : ‖z - x₀‖ * ‖z - x₀‖⁻¹ = 1 := mul_inv_cancel₀ hd_pos.ne'
        calc
          2 * ‖z - x₀‖ * (‖z - x₀‖⁻¹ * ⟪z, z - x₀⟫_ℝ - c₀)
              = (‖z - x₀‖ * ‖z - x₀‖⁻¹) * (2 * ⟪z, z - x₀⟫_ℝ) - 2 * c₀ * ‖z - x₀‖ := by ring
          _ = 1 * (2 * ⟪z, z - x₀⟫_ℝ) - 2 * c₀ * ‖z - x₀‖ := by rw [h1]
          _ = ‖z - x₀‖ ^ 2 := by rw [one_mul, hpol, hfz']; ring
      nlinarith
    have hgt : c₀ < ⟪z, e⟫_ℝ := by linarith
    have href : affineReflect e c₀ z = x₀ := by
      rw [affineReflect_def, hinner]
      dsimp only [e]
      rw [smul_smul]
      have hcoef : 2 * (‖z - x₀‖ / 2) * ‖z - x₀‖⁻¹ = 1 := by
        field_simp [hd_pos.ne']
      rw [hcoef, one_smul, sub_sub_cancel]
    exact hx₀ (href ▸ hRefl e he z hz hgt)
  have hf_le_on : ∀ z ∈ Ω, f z ≤ 0 := by
    intro z hz
    by_contra hgt
    push Not at hgt
    have hord : (f '' Ω).OrdConnected := (hΩ.image f hf_cont.continuousOn).ordConnected
    have h0_mem : (0 : ℝ) ∈ f '' Ω :=
      hord.out ⟨0, h0, rfl⟩ ⟨z, hz, rfl⟩ ⟨hf0.le, hgt.le⟩
    obtain ⟨w, hw, hfw⟩ := h0_mem
    exact hf_ne_zero w hw hfw
  have hcl : closure Ω ⊆ {z | f z ≤ 0} :=
    closure_minimal hf_le_on (isClosed_le hf_cont continuous_const)
  have hfy : f y ≤ 0 := hcl hy
  dsimp only [f] at hfy
  linarith

/-- **Linear radial oscillation bound**: under the hypotheses of
`sq_norm_sub_sq_le_of_reflectsAcross`, every `y ∈ closure Ω` satisfies `‖y‖ - ‖x₀‖ ≤ 2 * c₀`. -/
theorem norm_sub_le_two_mul_of_reflectsAcross {Ω : Set E} (hΩ : IsPreconnected Ω)
    (h0 : (0 : E) ∈ Ω) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hRefl : ∀ e : E, ‖e‖ = 1 → ReflectsAcross Ω e c₀)
    {x₀ : E} (hx₀ : x₀ ∉ Ω) {y : E} (hy : y ∈ closure Ω) :
    ‖y‖ - ‖x₀‖ ≤ 2 * c₀ := by
  have hsq := sq_norm_sub_sq_le_of_reflectsAcross hΩ h0 hc₀ hRefl hx₀ hy
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr (fun h ↦ hx₀ (h ▸ h0))
  have hsum_pos : 0 < ‖y‖ + ‖x₀‖ := by linarith [norm_nonneg y]
  have htri : ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le y x₀
  have hmul : (‖y‖ - ‖x₀‖) * (‖y‖ + ‖x₀‖) ≤ (2 * c₀) * (‖y‖ + ‖x₀‖) := by
    calc
      (‖y‖ - ‖x₀‖) * (‖y‖ + ‖x₀‖) = ‖y‖ ^ 2 - ‖x₀‖ ^ 2 := by ring
      _ ≤ 2 * c₀ * ‖y - x₀‖ := hsq
      _ ≤ 2 * c₀ * (‖y‖ + ‖x₀‖) := by nlinarith
  exact le_of_mul_le_mul_right hmul hsum_pos

/-- **Normal alignment under Alexandrov reflection**: if `Ω` has ray-cone outward normal `ν` at `x`
and reflects across the hyperplane through `x` with unit normal `e`, then `0 ≤ ⟪e, ν⟫_ℝ`. -/
theorem inner_normal_nonneg_of_reflectsAcross {Ω : Set E} {x ν e : E}
    (h_in : ∀ w : E, ⟪w, ν⟫_ℝ < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∈ Ω)
    (h_out : ∀ w : E, 0 < ⟪w, ν⟫_ℝ → ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∉ Ω)
    (he : ‖e‖ = 1) (hRefl : ReflectsAcross Ω e ⟪x, e⟫_ℝ) :
    0 ≤ ⟪e, ν⟫_ℝ := by
  by_contra hneg
  push Not at hneg
  have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • e ∈ Ω := h_in e hneg
  have hout : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • (-e) ∉ Ω :=
    h_out (-e) (by rw [inner_neg_left]; linarith)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
  obtain ⟨t, ht_in, ht_out, ht_pos⟩ := (hin.and (hout.and hpos)).exists
  have hgt : ⟪x, e⟫_ℝ < ⟪x + t • e, e⟫_ℝ := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he]
    nlinarith
  have href : affineReflect e ⟪x, e⟫_ℝ (x + t • e) = x + t • (-e) := by
    rw [affineReflect_def, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, he]
    have hcoef : 2 * (⟪x, e⟫_ℝ + t * (1 : ℝ) ^ 2 - ⟪x, e⟫_ℝ) = 2 * t := by ring
    rw [hcoef, smul_neg]
    module
  exact ht_out (href ▸ hRefl (x + t • e) ht_in hgt)

/-- **Unit tangent projection bound**: at a boundary point `x` with ray-cone outward unit normal
`ν`, if `Ω` reflects across every hyperplane through `x` with unit normal `e` at level
`⟪x, e⟫_ℝ ≥ c₀` (`c₀ ≥ 0`), then every unit tangent vector `τ` satisfies `⟪x, τ⟫_ℝ ≤ c₀`. -/
theorem inner_tangent_le_of_reflectsAcross {Ω : Set E} {x ν τ : E} {c₀ : ℝ}
    (h_in : ∀ w : E, ⟪w, ν⟫_ℝ < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∈ Ω)
    (h_out : ∀ w : E, 0 < ⟪w, ν⟫_ℝ → ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∉ Ω)
    (hν : ‖ν‖ = 1) (hc₀ : 0 ≤ c₀)
    (hRefl : ∀ e : E, ‖e‖ = 1 → c₀ ≤ ⟪x, e⟫_ℝ → ReflectsAcross Ω e ⟪x, e⟫_ℝ)
    (hτ : ‖τ‖ = 1) (hτν : ⟪τ, ν⟫_ℝ = 0) :
    ⟪x, τ⟫_ℝ ≤ c₀ := by
  by_contra hgt
  push Not at hgt
  let M : ℝ := c₀ + |⟪x, ν⟫_ℝ| + 1
  have hM : 0 < M := by dsimp only [M]; linarith [abs_nonneg ⟪x, ν⟫_ℝ]
  let ε : ℝ := (⟪x, τ⟫_ℝ - c₀) / M
  have hε : 0 < ε := div_pos (by linarith) hM
  let r : ℝ := Real.sqrt (1 + ε ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hr_le : r ≤ 1 + ε := by
    have hsq : r ^ 2 ≤ (1 + ε) ^ 2 := by rw [hr_sq]; nlinarith
    nlinarith
  let e : E := r⁻¹ • (τ - ε • ν)
  have hnorm_u : ‖τ - ε • ν‖ = r := by
    have hsq : ‖τ - ε • ν‖ ^ 2 = r ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, hτν, norm_smul, Real.norm_eq_abs, hτ, hν, hr_sq,
        mul_one, sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp hsq
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr_pos, hnorm_u,
      inv_mul_cancel₀ hr_pos.ne']
  have hxe : c₀ ≤ ⟪x, e⟫_ℝ := by
    dsimp only [e]
    rw [inner_smul_right, inner_sub_right, inner_smul_right]
    have hεM : ε * M = ⟪x, τ⟫_ℝ - c₀ := div_mul_cancel₀ _ hM.ne'
    have hbound : c₀ * r + ε * ⟪x, ν⟫_ℝ ≤ ⟪x, τ⟫_ℝ := by
      have h1 : c₀ * r ≤ c₀ * (1 + ε) := mul_le_mul_of_nonneg_left hr_le hc₀
      have h2 : ε * ⟪x, ν⟫_ℝ ≤ ε * |⟪x, ν⟫_ℝ| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
      dsimp only [M] at hεM
      nlinarith
    have hdiv : c₀ * r ≤ ⟪x, τ⟫_ℝ - ε * ⟪x, ν⟫_ℝ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (inv_pos.mpr hr_pos).le
    have hcancel : r⁻¹ * (c₀ * r) = c₀ := by field_simp [hr_pos.ne']
    rwa [hcancel] at hmul
  have heν_nonneg : 0 ≤ ⟪e, ν⟫_ℝ :=
    inner_normal_nonneg_of_reflectsAcross h_in h_out he (hRefl e he hxe)
  have heν_neg : ⟪e, ν⟫_ℝ < 0 := by
    dsimp only [e]
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, hτν, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν]
    have : 0 < r⁻¹ * ε := mul_pos (inv_pos.mpr hr_pos) hε
    linarith
  linarith

/-- **Tangential norm bound**: under the hypotheses of `inner_tangent_le_of_reflectsAcross`, the
tangential component `x - ⟪x, ν⟫_ℝ • ν` has norm at most `c₀`. -/
theorem tangential_norm_le_of_reflectsAcross {Ω : Set E} {x ν : E} {c₀ : ℝ}
    (h_in : ∀ w : E, ⟪w, ν⟫_ℝ < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∈ Ω)
    (h_out : ∀ w : E, 0 < ⟪w, ν⟫_ℝ → ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∉ Ω)
    (hν : ‖ν‖ = 1) (hc₀ : 0 ≤ c₀)
    (hRefl : ∀ e : E, ‖e‖ = 1 → c₀ ≤ ⟪x, e⟫_ℝ → ReflectsAcross Ω e ⟪x, e⟫_ℝ) :
    ‖x - ⟪x, ν⟫_ℝ • ν‖ ≤ c₀ := by
  let xT : E := x - ⟪x, ν⟫_ℝ • ν
  have hxT_orth : ⟪xT, ν⟫_ℝ = 0 := by
    dsimp only [xT]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν]
    ring
  by_cases hxT : xT = 0
  · simpa [xT, hxT] using hc₀
  · have hpos : 0 < ‖xT‖ := norm_pos_iff.mpr hxT
    let τ : E := ‖xT‖⁻¹ • xT
    have hτ : ‖τ‖ = 1 := by
      dsimp only [τ]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hτν : ⟪τ, ν⟫_ℝ = 0 := by
      dsimp only [τ]
      rw [inner_smul_left, RCLike.conj_to_real, hxT_orth, mul_zero]
    have hle := inner_tangent_le_of_reflectsAcross h_in h_out hν hc₀ hRefl hτ hτν
    have hxτ : ⟪x, τ⟫_ℝ = ‖xT‖ := by
      have hx_split : x = xT + ⟪x, ν⟫_ℝ • ν := by dsimp only [xT]; abel
      rw [hx_split, inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm τ ν,
        hτν, mul_zero, add_zero]
      dsimp only [τ]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    simpa only [hxτ] using hle

/-- **Support-function lower bound**: under the hypotheses of
`tangential_norm_le_of_reflectsAcross`, `‖x‖ ^ 2 - c₀ ^ 2 ≤ ⟪x, ν⟫_ℝ ^ 2`. -/
theorem sq_norm_sub_sq_le_inner_normal_sq_of_reflectsAcross {Ω : Set E} {x ν : E} {c₀ : ℝ}
    (h_in : ∀ w : E, ⟪w, ν⟫_ℝ < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∈ Ω)
    (h_out : ∀ w : E, 0 < ⟪w, ν⟫_ℝ → ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∉ Ω)
    (hν : ‖ν‖ = 1) (hc₀ : 0 ≤ c₀)
    (hRefl : ∀ e : E, ‖e‖ = 1 → c₀ ≤ ⟪x, e⟫_ℝ → ReflectsAcross Ω e ⟪x, e⟫_ℝ) :
    ‖x‖ ^ 2 - c₀ ^ 2 ≤ ⟪x, ν⟫_ℝ ^ 2 := by
  have htan := tangential_norm_le_of_reflectsAcross h_in h_out hν hc₀ hRefl
  have hpyth : ‖x - ⟪x, ν⟫_ℝ • ν‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, ν⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs]
    ring
  have hsq : ‖x - ⟪x, ν⟫_ℝ • ν‖ ^ 2 ≤ c₀ ^ 2 := by
    nlinarith [norm_nonneg (x - ⟪x, ν⟫_ℝ • ν)]
  linarith

end ChowComparison

/-! ### Spherical Linear-Model Reflections ($K = 1$) -/

section SphereBasepoint

variable (E : Type*) [Zero E]

/-- The north-pole basepoint `(1, 0)` on `unitSphereSet E`. -/
def sphereBasepoint : ℝ × E :=
  (1, 0)

/-- Definitional expansion of `sphereBasepoint`. -/
lemma sphereBasepoint_def : sphereBasepoint E = (1, 0) := rfl

@[simp, grind =]
theorem sphereBasepoint_fst : (sphereBasepoint E).1 = 1 := rfl

@[simp, grind =]
theorem sphereBasepoint_snd : (sphereBasepoint E).2 = 0 := rfl

end SphereBasepoint

section SphereReflections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ambient Euclidean bilinear form `(x.1 * y.1) + ⟪x.2, y.2⟫_ℝ` on `ℝ × E` for the unit
sphere model ($K = 1$). -/
def sphereForm (x y : ℝ × E) : ℝ :=
  x.1 * y.1 + ⟪x.2, y.2⟫_ℝ

/-- Definitional expansion of `sphereForm`. -/
lemma sphereForm_def (x y : ℝ × E) : sphereForm x y = x.1 * y.1 + ⟪x.2, y.2⟫_ℝ := rfl

/-- Symmetry of `sphereForm`. -/
theorem sphereForm_comm (x y : ℝ × E) : sphereForm x y = sphereForm y x := by
  rw [sphereForm_def, sphereForm_def, mul_comm, real_inner_comm]

@[simp, grind =]
theorem sphereForm_zero_left (y : ℝ × E) : sphereForm 0 y = 0 := by
  simp [sphereForm_def]

@[simp, grind =]
theorem sphereForm_zero_right (x : ℝ × E) : sphereForm x 0 = 0 := by
  simp [sphereForm_def]

theorem sphereForm_add_left (x₁ x₂ y : ℝ × E) :
    sphereForm (x₁ + x₂) y = sphereForm x₁ y + sphereForm x₂ y := by
  simp only [sphereForm_def, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

theorem sphereForm_add_right (x y₁ y₂ : ℝ × E) :
    sphereForm x (y₁ + y₂) = sphereForm x y₁ + sphereForm x y₂ := by
  simp only [sphereForm_def, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

theorem sphereForm_sub_left (x₁ x₂ y : ℝ × E) :
    sphereForm (x₁ - x₂) y = sphereForm x₁ y - sphereForm x₂ y := by
  simp only [sphereForm_def, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

theorem sphereForm_sub_right (x y₁ y₂ : ℝ × E) :
    sphereForm x (y₁ - y₂) = sphereForm x y₁ - sphereForm x y₂ := by
  simp only [sphereForm_def, Prod.fst_sub, Prod.snd_sub, inner_sub_right]
  ring

theorem sphereForm_smul_left (a : ℝ) (x y : ℝ × E) :
    sphereForm (a • x) y = a * sphereForm x y := by
  simp only [sphereForm_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left,
    RCLike.conj_to_real]
  ring

theorem sphereForm_smul_right (a : ℝ) (x y : ℝ × E) :
    sphereForm x (a • y) = a * sphereForm x y := by
  simp only [sphereForm_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_right]
  ring

/-- Diagonal evaluation of `sphereForm`. -/
theorem sphereForm_self (x : ℝ × E) : sphereForm x x = x.1 ^ 2 + ‖x.2‖ ^ 2 := by
  rw [sphereForm_def, ← sq, real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness of `sphereForm`. -/
theorem sphereForm_self_nonneg (x : ℝ × E) : 0 ≤ sphereForm x x := by
  rw [sphereForm_self]
  positivity

/-- Cauchy–Schwarz inequality for `sphereForm`. -/
theorem sphereForm_sq_le (x y : ℝ × E) :
    sphereForm x y ^ 2 ≤ sphereForm x x * sphereForm y y := by
  rw [sphereForm_def, sphereForm_self, sphereForm_self]
  have hcs : |⟪x.2, y.2⟫_ℝ| ≤ ‖x.2‖ * ‖y.2‖ := abs_real_inner_le_norm x.2 y.2
  have hsq : ⟪x.2, y.2⟫_ℝ ^ 2 ≤ ‖x.2‖ ^ 2 * ‖y.2‖ ^ 2 := by
    have habs : |⟪x.2, y.2⟫_ℝ| ≤ |‖x.2‖ * ‖y.2‖| :=
      hcs.trans_eq (abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
    have := sq_le_sq.mpr habs
    linarith [mul_pow ‖x.2‖ ‖y.2‖ 2]
  have hcross : 2 * (x.1 * y.1) * ⟪x.2, y.2⟫_ℝ ≤ x.1 ^ 2 * ‖y.2‖ ^ 2 + ‖x.2‖ ^ 2 * y.1 ^ 2 := by
    have h1 : x.1 * y.1 * ⟪x.2, y.2⟫_ℝ ≤ |x.1| * |y.1| * (‖x.2‖ * ‖y.2‖) := by
      calc
        x.1 * y.1 * ⟪x.2, y.2⟫_ℝ ≤ |x.1 * y.1 * ⟪x.2, y.2⟫_ℝ| := le_abs_self _
        _ = |x.1| * |y.1| * |⟪x.2, y.2⟫_ℝ| := by rw [abs_mul, abs_mul]
        _ ≤ |x.1| * |y.1| * (‖x.2‖ * ‖y.2‖) := by gcongr
    nlinarith [sq_nonneg (|x.1| * ‖y.2‖ - ‖x.2‖ * |y.1|), sq_abs x.1, sq_abs y.1]
  nlinarith

variable (E) in
/-- The ambient unit sphere $\{x \in \mathbb{R} \times E \mid \mathrm{sphereForm}(x, x) = 1\}$. -/
def unitSphereSet : Set (ℝ × E) :=
  {x | sphereForm x x = 1}

/-- Definitional expansion of `unitSphereSet`. -/
lemma unitSphereSet_def : unitSphereSet E = {x : ℝ × E | sphereForm x x = 1} := rfl

@[simp, grind =]
theorem mem_unitSphereSet {x : ℝ × E} : x ∈ unitSphereSet E ↔ sphereForm x x = 1 := Iff.rfl

/-- `unitSphereSet E` is a closed subset of `ℝ × E`. -/
theorem isClosed_unitSphereSet : IsClosed (unitSphereSet E) := by
  have hcont : Continuous (fun x : ℝ × E ↦ sphereForm x x) := by
    have heq : (fun x : ℝ × E ↦ sphereForm x x) = fun x : ℝ × E ↦ x.1 ^ 2 + ‖x.2‖ ^ 2 :=
      funext sphereForm_self
    rw [heq]
    fun_prop
  exact isClosed_eq hcont continuous_const

/-- On `unitSphereSet E`, `|sphereForm x y| ≤ 1`. -/
theorem abs_sphereForm_le_one {x y : ℝ × E} (hx : x ∈ unitSphereSet E)
    (hy : y ∈ unitSphereSet E) : |sphereForm x y| ≤ 1 := by
  have hsq := sphereForm_sq_le x y
  rw [mem_unitSphereSet.mp hx, mem_unitSphereSet.mp hy, mul_one] at hsq
  exact (sq_le_one_iff_abs_le_one _).mp hsq

/-- `sphereBasepoint E` lies on `unitSphereSet E`. -/
theorem sphereBasepoint_mem_unitSphereSet : sphereBasepoint E ∈ unitSphereSet E := by
  simp [mem_unitSphereSet, sphereForm_def, sphereBasepoint_def]

@[simp, grind =]
theorem sphereForm_sphereBasepoint_right (x : ℝ × E) :
    sphereForm x (sphereBasepoint E) = x.1 := by
  simp [sphereForm_def, sphereBasepoint_def]

@[simp, grind =]
theorem sphereForm_sphereBasepoint_left (x : ℝ × E) :
    sphereForm (sphereBasepoint E) x = x.1 := by
  rw [sphereForm_comm, sphereForm_sphereBasepoint_right]

/-- Unit-speed great-circle geodesic from `sphereBasepoint E` in unit direction `v`:
`s ↦ (cos s, sin s • v)`. -/
def sphereGeodesic (v : E) (s : ℝ) : ℝ × E :=
  (Real.cos s, Real.sin s • v)

/-- Definitional expansion of `sphereGeodesic`. -/
lemma sphereGeodesic_def (v : E) (s : ℝ) :
    sphereGeodesic v s = (Real.cos s, Real.sin s • v) := rfl

@[simp, grind =]
theorem sphereGeodesic_fst (v : E) (s : ℝ) : (sphereGeodesic v s).1 = Real.cos s := rfl

@[simp, grind =]
theorem sphereGeodesic_snd (v : E) (s : ℝ) : (sphereGeodesic v s).2 = Real.sin s • v := rfl

@[simp]
theorem sphereGeodesic_zero (v : E) : sphereGeodesic v 0 = sphereBasepoint E := by
  simp [sphereGeodesic_def, sphereBasepoint_def]

/-- For unit `v`, `sphereGeodesic v s` lies on `unitSphereSet E`. -/
theorem sphereGeodesic_mem_unitSphereSet {v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    sphereGeodesic v s ∈ unitSphereSet E := by
  rw [mem_unitSphereSet, sphereForm_self, sphereGeodesic_fst, sphereGeodesic_snd, norm_smul,
    Real.norm_eq_abs, hv, mul_one, sq_abs]
  exact Real.cos_sq_add_sin_sq s

/-- Unit normal `(-sin s, cos s • v)` to the totally geodesic sphere perpendicular to
`sphereGeodesic v` at distance `s`. -/
def sphereReflectNormal (v : E) (s : ℝ) : ℝ × E :=
  (-Real.sin s, Real.cos s • v)

/-- Definitional expansion of `sphereReflectNormal`. -/
lemma sphereReflectNormal_def (v : E) (s : ℝ) :
    sphereReflectNormal v s = (-Real.sin s, Real.cos s • v) := rfl

@[simp, grind =]
theorem sphereReflectNormal_fst (v : E) (s : ℝ) :
    (sphereReflectNormal v s).1 = -Real.sin s := rfl

@[simp, grind =]
theorem sphereReflectNormal_snd (v : E) (s : ℝ) :
    (sphereReflectNormal v s).2 = Real.cos s • v := rfl

/-- `sphereReflectNormal v s` has unit `sphereForm` norm whenever `‖v‖ = 1`. -/
theorem sphereForm_sphereReflectNormal_self {v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    sphereForm (sphereReflectNormal v s) (sphereReflectNormal v s) = 1 := by
  rw [sphereForm_self, sphereReflectNormal_fst, sphereReflectNormal_snd, neg_sq, norm_smul,
    Real.norm_eq_abs, hv, mul_one, sq_abs]
  exact Real.sin_sq_add_cos_sq s

/-- `sphereGeodesic v s` is orthogonal to `sphereReflectNormal v s`. -/
theorem sphereForm_sphereGeodesic_sphereReflectNormal {v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    sphereForm (sphereGeodesic v s) (sphereReflectNormal v s) = 0 := by
  rw [sphereForm_def, sphereGeodesic_fst, sphereGeodesic_snd, sphereReflectNormal_fst,
    sphereReflectNormal_snd, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hv]
  ring

/-- Orthogonal reflection across the totally geodesic equator normal to
`sphereReflectNormal v s`. -/
def sphereReflect (v : E) (s : ℝ) (x : ℝ × E) : ℝ × E :=
  x - (2 * sphereForm x (sphereReflectNormal v s)) • sphereReflectNormal v s

/-- Definitional expansion of `sphereReflect`. -/
lemma sphereReflect_def (v : E) (s : ℝ) (x : ℝ × E) :
    sphereReflect v s x =
      x - (2 * sphereForm x (sphereReflectNormal v s)) • sphereReflectNormal v s := rfl

/-- First-coordinate formula for `sphereReflect`:
`(sphereReflect v s x).1 = x.1 + 2 * sin s * sphereForm x (sphereReflectNormal v s)`. -/
theorem sphereReflect_fst (v : E) (s : ℝ) (x : ℝ × E) :
    (sphereReflect v s x).1 = x.1 + 2 * Real.sin s * sphereForm x (sphereReflectNormal v s) := by
  rw [sphereReflect_def, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, sphereReflectNormal_fst]
  ring

/-- `sphereReflect v s` preserves `sphereForm` whenever `‖v‖ = 1`. -/
theorem sphereForm_sphereReflect {v : E} (hv : ‖v‖ = 1) (s : ℝ) (x y : ℝ × E) :
    sphereForm (sphereReflect v s x) (sphereReflect v s y) = sphereForm x y := by
  rw [sphereReflect_def, sphereReflect_def, sphereForm_sub_left, sphereForm_sub_right,
    sphereForm_sub_right, sphereForm_smul_left, sphereForm_smul_right, sphereForm_smul_left,
    sphereForm_smul_right, sphereForm_sphereReflectNormal_self hv,
    sphereForm_comm (sphereReflectNormal v s) y]
  ring

/-- `sphereReflect v s` preserves `unitSphereSet E` whenever `‖v‖ = 1`. -/
theorem sphereReflect_mem_unitSphereSet {v : E} (hv : ‖v‖ = 1) (s : ℝ) {x : ℝ × E}
    (hx : x ∈ unitSphereSet E) : sphereReflect v s x ∈ unitSphereSet E := by
  rw [mem_unitSphereSet, sphereForm_sphereReflect hv]
  exact mem_unitSphereSet.mp hx

/-- `sphereReflect v s` negates the pairing with `sphereReflectNormal v s`. -/
theorem sphereForm_sphereReflect_normal {v : E} (hv : ‖v‖ = 1) (s : ℝ) (x : ℝ × E) :
    sphereForm (sphereReflect v s x) (sphereReflectNormal v s) =
      -sphereForm x (sphereReflectNormal v s) := by
  rw [sphereReflect_def, sphereForm_sub_left, sphereForm_smul_left,
    sphereForm_sphereReflectNormal_self hv]
  ring

/-- Applying `sphereReflect v s` twice is the identity whenever `‖v‖ = 1`. -/
theorem sphereReflect_sphereReflect {v : E} (hv : ‖v‖ = 1) (s : ℝ) (x : ℝ × E) :
    sphereReflect v s (sphereReflect v s x) = x := by
  rw [sphereReflect_def, sphereForm_sphereReflect_normal hv, sphereReflect_def]
  have hcoef : 2 * -sphereForm x (sphereReflectNormal v s) =
      -(2 * sphereForm x (sphereReflectNormal v s)) := by ring
  rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- `sphereReflect v s` is an involution whenever `‖v‖ = 1`. -/
theorem sphereReflect_involutive {v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    Function.Involutive (sphereReflect v s) :=
  sphereReflect_sphereReflect hv s

/-- `sphereReflect v s` reflects `sphereGeodesic v t` to `sphereGeodesic v (2 * s - t)`. -/
theorem sphereReflect_sphereGeodesic {v : E} (hv : ‖v‖ = 1) (s t : ℝ) :
    sphereReflect v s (sphereGeodesic v t) = sphereGeodesic v (2 * s - t) := by
  have hform : sphereForm (sphereGeodesic v t) (sphereReflectNormal v s) = Real.sin (t - s) := by
    rw [sphereForm_def, sphereGeodesic_fst, sphereGeodesic_snd, sphereReflectNormal_fst,
      sphereReflectNormal_snd, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hv, Real.sin_sub]
    ring
  apply Prod.ext
  · rw [sphereReflect_fst, hform, sphereGeodesic_fst, sphereGeodesic_fst]
    have h1 : Real.cos (2 * s - t) = Real.cos (s + (s - t)) := by ring_nf
    rw [h1, Real.cos_add, Real.cos_sub, Real.sin_sub, Real.sin_sub]
    linear_combination -Real.cos t * Real.cos_sq_add_sin_sq s
  · rw [sphereReflect_def, hform, Prod.snd_sub, Prod.smul_snd, sphereGeodesic_snd,
      sphereReflectNormal_snd, sphereGeodesic_snd, smul_smul, ← sub_smul]
    congr 1
    have h1 : Real.sin (2 * s - t) = Real.sin (s + (s - t)) := by ring_nf
    rw [h1, Real.sin_add, Real.cos_sub, Real.sin_sub, Real.sin_sub]
    linear_combination -Real.sin t * Real.cos_sq_add_sin_sq s

/-- Intrinsic spherical geodesic distance `arccos (sphereForm x y)` on `unitSphereSet E`. -/
def sphereDist (x y : ℝ × E) : ℝ :=
  Real.arccos (sphereForm x y)

/-- Definitional expansion of `sphereDist`. -/
lemma sphereDist_def (x y : ℝ × E) : sphereDist x y = Real.arccos (sphereForm x y) := rfl

/-- Symmetry of `sphereDist`. -/
theorem sphereDist_comm (x y : ℝ × E) : sphereDist x y = sphereDist y x := by
  rw [sphereDist_def, sphereDist_def, sphereForm_comm]

/-- Nonnegativity of `sphereDist`. -/
theorem sphereDist_nonneg (x y : ℝ × E) : 0 ≤ sphereDist x y :=
  Real.arccos_nonneg _

/-- Upper bound `sphereDist x y ≤ π`. -/
theorem sphereDist_le_pi (x y : ℝ × E) : sphereDist x y ≤ Real.pi :=
  Real.arccos_le_pi _

/-- Diagonal spherical distance vanishes on `unitSphereSet E`. -/
theorem sphereDist_self {x : ℝ × E} (hx : x ∈ unitSphereSet E) : sphereDist x x = 0 := by
  rw [sphereDist_def, mem_unitSphereSet.mp hx, Real.arccos_one]

/-- `sphereReflect v s` is an isometry for `sphereDist` whenever `‖v‖ = 1`. -/
theorem sphereDist_sphereReflect {v : E} (hv : ‖v‖ = 1) (s : ℝ) (x y : ℝ × E) :
    sphereDist (sphereReflect v s x) (sphereReflect v s y) = sphereDist x y := by
  rw [sphereDist_def, sphereDist_def, sphereForm_sphereReflect hv]

/-- Reflecting a point on the positive side of `sphereReflectNormal v s` for `s ∈ (0, π)` strictly
decreases its spherical distance to `sphereBasepoint E`. -/
theorem sphereDist_sphereReflect_basepoint_lt {v : E} (hv : ‖v‖ = 1) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 Real.pi) {x : ℝ × E} (hx : x ∈ unitSphereSet E)
    (hpos : 0 < sphereForm x (sphereReflectNormal v s)) :
    sphereDist (sphereReflect v s x) (sphereBasepoint E) < sphereDist x (sphereBasepoint E) := by
  rw [sphereDist_def, sphereDist_def, sphereForm_sphereBasepoint_right,
    sphereForm_sphereBasepoint_right]
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hlt : x.1 < (sphereReflect v s x).1 := by
    rw [sphereReflect_fst]
    nlinarith
  have hx_mem : x.1 ∈ Set.Icc (-1 : ℝ) 1 := by
    have habs := abs_sphereForm_le_one hx sphereBasepoint_mem_unitSphereSet
    rw [sphereForm_sphereBasepoint_right] at habs
    exact abs_le.mp habs
  have href_mem : (sphereReflect v s x).1 ∈ Set.Icc (-1 : ℝ) 1 := by
    have habs := abs_sphereForm_le_one (sphereReflect_mem_unitSphereSet hv s hx)
      sphereBasepoint_mem_unitSphereSet
    rw [sphereForm_sphereBasepoint_right] at habs
    exact abs_le.mp habs
  exact Real.strictAntiOn_arccos hx_mem href_mem hlt

/-- `Ω ⊆ ℝ × E` **reflects spherically across** the totally geodesic hypersurface at `(v, s)`. -/
def SphereReflectsAcross (Ω : Set (ℝ × E)) (v : E) (s : ℝ) : Prop :=
  ∀ x ∈ Ω, 0 < sphereForm x (sphereReflectNormal v s) → sphereReflect v s x ∈ Ω

/-- Definitional expansion of `SphereReflectsAcross`. -/
lemma sphereReflectsAcross_def (Ω : Set (ℝ × E)) (v : E) (s : ℝ) :
    SphereReflectsAcross Ω v s ↔
      ∀ x ∈ Ω, 0 < sphereForm x (sphereReflectNormal v s) → sphereReflect v s x ∈ Ω := Iff.rfl

@[simp, grind =]
theorem sphereReflectsAcross_iff {Ω : Set (ℝ × E)} {v : E} {s : ℝ} :
    SphereReflectsAcross Ω v s ↔
      ∀ x ∈ Ω, 0 < sphereForm x (sphereReflectNormal v s) → sphereReflect v s x ∈ Ω := Iff.rfl

/-- `Ω` **reflects strictly spherically across** `(v, s)`. -/
def SphereReflectsStrictlyAcross (Ω : Set (ℝ × E)) (v : E) (s : ℝ) : Prop :=
  ∀ x ∈ closure Ω, 0 < sphereForm x (sphereReflectNormal v s) → sphereReflect v s x ∈ Ω

/-- Definitional expansion of `SphereReflectsStrictlyAcross`. -/
lemma sphereReflectsStrictlyAcross_def (Ω : Set (ℝ × E)) (v : E) (s : ℝ) :
    SphereReflectsStrictlyAcross Ω v s ↔
      ∀ x ∈ closure Ω, 0 < sphereForm x (sphereReflectNormal v s) → sphereReflect v s x ∈ Ω :=
  Iff.rfl

@[simp, grind =]
theorem sphereReflectsStrictlyAcross_iff {Ω : Set (ℝ × E)} {v : E} {s : ℝ} :
    SphereReflectsStrictlyAcross Ω v s ↔
      ∀ x ∈ closure Ω, 0 < sphereForm x (sphereReflectNormal v s) → sphereReflect v s x ∈ Ω :=
  Iff.rfl

/-- Strict spherical reflection implies spherical reflection on `Ω`. -/
theorem SphereReflectsStrictlyAcross.toSphereReflectsAcross {Ω : Set (ℝ × E)} {v : E} {s : ℝ}
    (h : SphereReflectsStrictlyAcross Ω v s) : SphereReflectsAcross Ω v s :=
  fun x hx hpos ↦ h x (subset_closure hx) hpos

/-- `Ω` **reflects strictly spherically up to** geodesic distance `s₀` in direction `v` across all
levels `s ∈ [s₀, π / 2]`. -/
def SphereReflectsStrictlyUpTo (Ω : Set (ℝ × E)) (v : E) (s₀ : ℝ) : Prop :=
  ∀ s ∈ Set.Icc s₀ (Real.pi / 2), SphereReflectsStrictlyAcross Ω v s

/-- Definitional expansion of `SphereReflectsStrictlyUpTo`. -/
lemma sphereReflectsStrictlyUpTo_def (Ω : Set (ℝ × E)) (v : E) (s₀ : ℝ) :
    SphereReflectsStrictlyUpTo Ω v s₀ ↔
      ∀ s ∈ Set.Icc s₀ (Real.pi / 2), SphereReflectsStrictlyAcross Ω v s := Iff.rfl

@[simp, grind =]
theorem sphereReflectsStrictlyUpTo_iff {Ω : Set (ℝ × E)} {v : E} {s₀ : ℝ} :
    SphereReflectsStrictlyUpTo Ω v s₀ ↔
      ∀ s ∈ Set.Icc s₀ (Real.pi / 2), SphereReflectsStrictlyAcross Ω v s := Iff.rfl

/-- Monotonicity of `SphereReflectsStrictlyUpTo` in the lower distance threshold. -/
theorem SphereReflectsStrictlyUpTo.mono {Ω : Set (ℝ × E)} {v : E} {s₀ s₁ : ℝ}
    (h : SphereReflectsStrictlyUpTo Ω v s₀) (hle : s₀ ≤ s₁) :
    SphereReflectsStrictlyUpTo Ω v s₁ :=
  fun s hs ↦ h s ⟨hle.trans hs.1, hs.2⟩

/-- Every open spherical geodesic ball centered at `sphereBasepoint E` reflects strictly across
every level `s ∈ (0, π)`. -/
theorem sphereReflectsStrictlyAcross_ball {v : E} (hv : ‖v‖ = 1) {r s : ℝ}
    (hs : s ∈ Set.Ioo 0 Real.pi) :
    SphereReflectsStrictlyAcross
      {x ∈ unitSphereSet E | sphereDist x (sphereBasepoint E) < r} v s := by
  intro x hx hpos
  have hcont_dist : Continuous (fun y : ℝ × E ↦ sphereDist y (sphereBasepoint E)) := by
    have heq : (fun y : ℝ × E ↦ sphereDist y (sphereBasepoint E)) =
        fun y : ℝ × E ↦ Real.arccos y.1 := funext fun y ↦ by
      rw [sphereDist_def, sphereForm_sphereBasepoint_right]
    rw [heq]
    exact Real.continuous_arccos.comp continuous_fst
  have hcl_sub :
      closure {y ∈ unitSphereSet E | sphereDist y (sphereBasepoint E) < r} ⊆
        {y ∈ unitSphereSet E | sphereDist y (sphereBasepoint E) ≤ r} := by
    refine closure_minimal (fun y hy ↦ ⟨hy.1, hy.2.le⟩) ?_
    exact isClosed_unitSphereSet.inter (isClosed_le hcont_dist continuous_const)
  obtain ⟨hxS, hxle⟩ := hcl_sub hx
  exact ⟨sphereReflect_mem_unitSphereSet hv s hxS,
    (sphereDist_sphereReflect_basepoint_lt hv hs hxS hpos).trans_le hxle⟩

/-- Every open spherical geodesic ball centered at `sphereBasepoint E` reflects strictly up to any
positive threshold `s₀ > 0`. -/
theorem sphereReflectsStrictlyUpTo_ball {v : E} (hv : ‖v‖ = 1) {r s₀ : ℝ} (hs₀ : 0 < s₀) :
    SphereReflectsStrictlyUpTo
      {x ∈ unitSphereSet E | sphereDist x (sphereBasepoint E) < r} v s₀ :=
  fun _ hs ↦ sphereReflectsStrictlyAcross_ball hv
    ⟨hs₀.trans_le hs.1, hs.2.trans_lt (half_lt_self Real.pi_pos)⟩

/-- Positive non-vacuity witness for `SphereReflectsStrictlyUpTo` on any nontrivial `E`. -/
theorem exists_sphereReflectsStrictlyUpTo [Nontrivial E] :
    ∃ (Ω : Set (ℝ × E)) (v : E) (s₀ : ℝ),
      ‖v‖ = 1 ∧ s₀ ∈ Set.Ioo 0 (Real.pi / 2) ∧ Ω.Nonempty ∧ SphereReflectsStrictlyUpTo Ω v s₀ := by
  obtain ⟨v, hv⟩ := exists_unit_vector (E := E)
  refine ⟨{x ∈ unitSphereSet E | sphereDist x (sphereBasepoint E) < Real.pi / 2}, v, Real.pi / 4,
    hv, ⟨by positivity, by linarith [Real.pi_pos]⟩,
    ⟨sphereBasepoint E, sphereBasepoint_mem_unitSphereSet, ?_⟩,
    sphereReflectsStrictlyUpTo_ball hv (by positivity)⟩
  rw [sphereDist_self sphereBasepoint_mem_unitSphereSet]
  positivity

/-- Negative non-tautology witness for `SphereReflectsAcross` on any nontrivial `E`. -/
theorem exists_not_sphereReflectsAcross [Nontrivial E] :
    ∃ (Ω : Set (ℝ × E)) (v : E) (s : ℝ),
      ‖v‖ = 1 ∧ s ∈ Set.Ioo 0 (Real.pi / 2) ∧ Ω.Nonempty ∧ ¬ SphereReflectsAcross Ω v s := by
  obtain ⟨v, hv⟩ := exists_unit_vector (E := E)
  let p := sphereGeodesic v (Real.pi / 3)
  let Ω : Set (ℝ × E) := {x ∈ unitSphereSet E | sphereDist x p < Real.pi / 6}
  refine ⟨Ω, v, Real.pi / 6, hv, ⟨by positivity, by linarith [Real.pi_pos]⟩,
    ⟨p, sphereGeodesic_mem_unitSphereSet hv _, ?_⟩, ?_⟩
  · rw [sphereDist_self (sphereGeodesic_mem_unitSphereSet hv _)]
    positivity
  · intro hRefl
    have hp_mem : p ∈ Ω := ⟨sphereGeodesic_mem_unitSphereSet hv _, by
      rw [sphereDist_self (sphereGeodesic_mem_unitSphereSet hv _)]; positivity⟩
    have hpos : 0 < sphereForm p (sphereReflectNormal v (Real.pi / 6)) := by
      dsimp only [p]
      rw [sphereForm_def, sphereGeodesic_fst, sphereGeodesic_snd, sphereReflectNormal_fst,
        sphereReflectNormal_snd, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hv]
      have hsub : Real.sin (Real.pi / 3) * Real.cos (Real.pi / 6) -
          Real.cos (Real.pi / 3) * Real.sin (Real.pi / 6) = Real.sin (Real.pi / 6) := by
        rw [← Real.sin_sub]
        congr 1
        ring
      have hsin : (0 : ℝ) < Real.sin (Real.pi / 6) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      nlinarith
    have href := (hRefl p hp_mem hpos).2
    have href_eq : sphereReflect v (Real.pi / 6) p = sphereBasepoint E := by
      dsimp only [p]
      rw [sphereReflect_sphereGeodesic hv]
      have : 2 * (Real.pi / 6) - Real.pi / 3 = 0 := by ring
      rw [this, sphereGeodesic_zero]
    rw [href_eq, sphereDist_def, sphereForm_sphereBasepoint_left, sphereGeodesic_fst,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at href
    linarith [Real.pi_pos]

end SphereReflections

/-! ### Hyperbolic Linear-Model Reflections ($K = -1$) -/

section HyperboloidBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- The upper unit hyperboloid `TauCeti.hyperboloid E` is a closed subset of `ℝ × E`. -/
theorem isClosed_hyperboloid : IsClosed (hyperboloid E) := by
  have heq : hyperboloid E = {v : ℝ × E | 0 ≤ v.1 ∧ minkowskiNormSq v = 1} := by
    ext v
    rw [mem_hyperboloid]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.le, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨lt_of_le_of_ne h1 (fun h0 ↦ ?_), h2⟩
      rw [minkowskiNormSq_def, ← h0] at h2
      nlinarith [sq_nonneg ‖v.2‖]
  rw [heq]
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_eq continuous_minkowskiNormSq continuous_const)

variable (E) in
/-- The standard basepoint `(1, 0)` on the upper unit hyperboloid `TauCeti.hyperboloid E`. -/
def hyperboloidBasepoint : hyperboloid E :=
  ⟨(1, 0), by simp [mem_hyperboloid, minkowskiNormSq_def]⟩

variable (E) in
/-- Definitional expansion of `hyperboloidBasepoint`. -/
lemma hyperboloidBasepoint_def :
    hyperboloidBasepoint E = ⟨(1, 0), by simp [mem_hyperboloid, minkowskiNormSq_def]⟩ := rfl

@[simp, grind =]
theorem coe_hyperboloidBasepoint : (hyperboloidBasepoint E : ℝ × E) = (1, 0) := rfl

end HyperboloidBasic

section HyperboloidReflections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Right Lorentz pairing with `hyperboloidBasepoint E` extracts `-x.1`. -/
@[grind =]
theorem lorentzForm_hyperboloidBasepoint_right (x : ℝ × E) :
    lorentzForm x (hyperboloidBasepoint E : ℝ × E) = -x.1 := by
  simp [lorentzForm_apply]

/-- Left Lorentz pairing with `hyperboloidBasepoint E` extracts `-x.1`. -/
@[grind =]
theorem lorentzForm_hyperboloidBasepoint_left (x : ℝ × E) :
    lorentzForm (hyperboloidBasepoint E : ℝ × E) x = -x.1 := by
  rw [lorentzForm_comm, lorentzForm_hyperboloidBasepoint_right]

/-- Hyperbolic cosine of the hyperboloid distance from `p` to `hyperboloidBasepoint E` equals the
time coordinate `(p : ℝ × E).1`. -/
@[grind =]
theorem cosh_hyperboloidDist_basepoint (p : hyperboloid E) :
    Real.cosh (Hyperboloid.hyperboloidDist p (hyperboloidBasepoint E)) = (p : ℝ × E).1 := by
  rw [Hyperboloid.cosh_hyperboloidDist, lorentzForm_hyperboloidBasepoint_right, neg_neg]

/-- Unit-speed hyperbolic geodesic through `hyperboloidBasepoint E` in unit direction `v`:
`s ↦ (cosh s, sinh s • v)`. -/
def hyperboloidGeodesic (v : E) (s : ℝ) : ℝ × E :=
  (Real.cosh s, Real.sinh s • v)

/-- Definitional expansion of `hyperboloidGeodesic`. -/
lemma hyperboloidGeodesic_def (v : E) (s : ℝ) :
    hyperboloidGeodesic v s = (Real.cosh s, Real.sinh s • v) := rfl

@[simp, grind =]
theorem hyperboloidGeodesic_fst (v : E) (s : ℝ) : (hyperboloidGeodesic v s).1 = Real.cosh s := rfl

@[simp, grind =]
theorem hyperboloidGeodesic_snd (v : E) (s : ℝ) :
    (hyperboloidGeodesic v s).2 = Real.sinh s • v := rfl

/-- At parameter `0`, `hyperboloidGeodesic v 0` evaluates to `hyperboloidBasepoint E`. -/
theorem hyperboloidGeodesic_zero (v : E) :
    hyperboloidGeodesic v 0 = (hyperboloidBasepoint E : ℝ × E) := by
  simp [hyperboloidGeodesic_def]

/-- For unit `v`, `hyperboloidGeodesic v s` lies on `TauCeti.hyperboloid E`. -/
theorem hyperboloidGeodesic_mem_hyperboloid {v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    hyperboloidGeodesic v s ∈ hyperboloid E := by
  rw [mem_hyperboloid, minkowskiNormSq_def, hyperboloidGeodesic_fst, hyperboloidGeodesic_snd,
    norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
  exact ⟨Real.cosh_pos s, Real.cosh_sq_sub_sinh_sq s⟩

/-- Unit spacelike normal `(sinh s, cosh s • v)` to the totally geodesic hyperbolic hyperplane
perpendicular to `hyperboloidGeodesic v` at signed distance `s`. -/
def hyperboloidReflectNormal (v : E) (s : ℝ) : ℝ × E :=
  (Real.sinh s, Real.cosh s • v)

/-- Definitional expansion of `hyperboloidReflectNormal`. -/
lemma hyperboloidReflectNormal_def (v : E) (s : ℝ) :
    hyperboloidReflectNormal v s = (Real.sinh s, Real.cosh s • v) := rfl

@[simp, grind =]
theorem hyperboloidReflectNormal_fst (v : E) (s : ℝ) :
    (hyperboloidReflectNormal v s).1 = Real.sinh s := rfl

@[simp, grind =]
theorem hyperboloidReflectNormal_snd (v : E) (s : ℝ) :
    (hyperboloidReflectNormal v s).2 = Real.cosh s • v := rfl

/-- `hyperboloidReflectNormal v s` is a unit spacelike normal whenever `‖v‖ = 1`. -/
theorem isSpacelikeUnit_hyperboloidReflectNormal {v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    Hyperboloid.IsSpacelikeUnit (hyperboloidReflectNormal v s) := by
  rw [Hyperboloid.isSpacelikeUnit_iff, lorentzForm_apply, hyperboloidReflectNormal_fst,
    hyperboloidReflectNormal_snd, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hv,
    mul_one, sq_abs, ← sq]
  exact Real.cosh_sq_sub_sinh_sq s

/-- `hyperboloidGeodesic v s` is Lorentz-orthogonal to `hyperboloidReflectNormal v s`. -/
theorem lorentzForm_hyperboloidGeodesic_reflectNormal {v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    lorentzForm (hyperboloidGeodesic v s) (hyperboloidReflectNormal v s) = 0 := by
  rw [lorentzForm_apply, hyperboloidGeodesic_fst, hyperboloidGeodesic_snd,
    hyperboloidReflectNormal_fst, hyperboloidReflectNormal_snd, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv]
  ring

/-- Lorentz-orthogonal reflection across the totally geodesic hyperbolic hyperplane normal to
`hyperboloidReflectNormal v s`. -/
def hyperboloidReflect (v : E) (s : ℝ) (x : ℝ × E) : ℝ × E :=
  x - (2 * lorentzForm x (hyperboloidReflectNormal v s)) • hyperboloidReflectNormal v s

/-- Definitional expansion of `hyperboloidReflect`. -/
lemma hyperboloidReflect_def (v : E) (s : ℝ) (x : ℝ × E) :
    hyperboloidReflect v s x =
      x - (2 * lorentzForm x (hyperboloidReflectNormal v s)) • hyperboloidReflectNormal v s := rfl

/-- Time-coordinate formula for `hyperboloidReflect`:
`(hyperboloidReflect v s x).1 = x.1 - 2 * sinh s * lorentzForm x (hyperboloidReflectNormal v s)`. -/
theorem hyperboloidReflect_fst (v : E) (s : ℝ) (x : ℝ × E) :
    (hyperboloidReflect v s x).1 =
      x.1 - 2 * Real.sinh s * lorentzForm x (hyperboloidReflectNormal v s) := by
  rw [hyperboloidReflect_def, Prod.fst_sub, Prod.smul_fst, smul_eq_mul,
    hyperboloidReflectNormal_fst]
  ring

/-- `hyperboloidReflect v s` preserves `TauCeti.lorentzForm` whenever `‖v‖ = 1`. -/
theorem lorentzForm_hyperboloidReflect {v : E} (hv : ‖v‖ = 1) (s : ℝ) (x y : ℝ × E) :
    lorentzForm (hyperboloidReflect v s x) (hyperboloidReflect v s y) = lorentzForm x y := by
  have hn : lorentzForm (hyperboloidReflectNormal v s) (hyperboloidReflectNormal v s) = 1 :=
    Hyperboloid.isSpacelikeUnit_iff.mp (isSpacelikeUnit_hyperboloidReflectNormal hv s)
  rw [hyperboloidReflect_def, hyperboloidReflect_def]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hn,
    lorentzForm_comm (hyperboloidReflectNormal v s) y]
  ring

/-- `hyperboloidReflect v s` preserves `TauCeti.minkowskiNormSq` whenever `‖v‖ = 1`. -/
theorem minkowskiNormSq_hyperboloidReflect {v : E} (hv : ‖v‖ = 1) (s : ℝ) (x : ℝ × E) :
    minkowskiNormSq (hyperboloidReflect v s x) = minkowskiNormSq x := by
  have h := lorentzForm_hyperboloidReflect hv s x x
  rw [lorentzForm_self, lorentzForm_self] at h
  linarith

/-- `hyperboloidReflect v s` negates the Lorentz pairing with `hyperboloidReflectNormal v s`. -/
theorem lorentzForm_hyperboloidReflect_normal {v : E} (hv : ‖v‖ = 1) (s : ℝ) (x : ℝ × E) :
    lorentzForm (hyperboloidReflect v s x) (hyperboloidReflectNormal v s) =
      -lorentzForm x (hyperboloidReflectNormal v s) := by
  have hn : lorentzForm (hyperboloidReflectNormal v s) (hyperboloidReflectNormal v s) = 1 :=
    Hyperboloid.isSpacelikeUnit_iff.mp (isSpacelikeUnit_hyperboloidReflectNormal hv s)
  rw [hyperboloidReflect_def]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hn]
  ring

/-- Applying `hyperboloidReflect v s` twice is the identity whenever `‖v‖ = 1`. -/
theorem hyperboloidReflect_hyperboloidReflect {v : E} (hv : ‖v‖ = 1) (s : ℝ) (x : ℝ × E) :
    hyperboloidReflect v s (hyperboloidReflect v s x) = x := by
  rw [hyperboloidReflect_def, lorentzForm_hyperboloidReflect_normal hv, hyperboloidReflect_def]
  have hcoef : 2 * -lorentzForm x (hyperboloidReflectNormal v s) =
      -(2 * lorentzForm x (hyperboloidReflectNormal v s)) := by ring
  rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- `hyperboloidReflect v s` is an involution whenever `‖v‖ = 1`. -/
theorem hyperboloidReflect_involutive {v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    Function.Involutive (hyperboloidReflect v s) :=
  hyperboloidReflect_hyperboloidReflect hv s

/-- `hyperboloidReflect v s` reflects `hyperboloidGeodesic v t` to
`hyperboloidGeodesic v (2 * s - t)`. -/
theorem hyperboloidReflect_hyperboloidGeodesic {v : E} (hv : ‖v‖ = 1) (s t : ℝ) :
    hyperboloidReflect v s (hyperboloidGeodesic v t) = hyperboloidGeodesic v (2 * s - t) := by
  have hform :
      lorentzForm (hyperboloidGeodesic v t) (hyperboloidReflectNormal v s) = Real.sinh (t - s) := by
    rw [lorentzForm_apply, hyperboloidGeodesic_fst, hyperboloidGeodesic_snd,
      hyperboloidReflectNormal_fst, hyperboloidReflectNormal_snd, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv, Real.sinh_sub]
    ring
  apply Prod.ext
  · rw [hyperboloidReflect_fst, hform, hyperboloidGeodesic_fst, hyperboloidGeodesic_fst]
    have h1 : Real.cosh (2 * s - t) = Real.cosh (s + (s - t)) := by ring_nf
    rw [h1, Real.cosh_add, Real.cosh_sub, Real.sinh_sub, Real.sinh_sub]
    linear_combination -Real.cosh t * Real.cosh_sq_sub_sinh_sq s
  · rw [hyperboloidReflect_def, hform, Prod.snd_sub, Prod.smul_snd, hyperboloidGeodesic_snd,
      hyperboloidReflectNormal_snd, hyperboloidGeodesic_snd, smul_smul, ← sub_smul]
    congr 1
    have h1 : Real.sinh (2 * s - t) = Real.sinh (s + (s - t)) := by ring_nf
    rw [h1, Real.sinh_add, Real.cosh_sub, Real.sinh_sub, Real.sinh_sub]
    linear_combination -Real.sinh t * Real.cosh_sq_sub_sinh_sq s

/-- Orthochrony: `hyperboloidReflect v s` preserves positive time coordinate on `futureCone E`
(and in particular on `hyperboloid E`). -/
theorem hyperboloidReflect_fst_pos {v : E} (hv : ‖v‖ = 1) (s : ℝ) {x : ℝ × E}
    (hx : x ∈ hyperboloid E) : 0 < (hyperboloidReflect v s x).1 := by
  have hcone : ‖x.2‖ < x.1 := mem_futureCone.mp (hyperboloid_subset_futureCone hx)
  have hcs : |⟪x.2, v⟫_ℝ| ≤ ‖x.2‖ := by
    simpa [hv] using abs_real_inner_le_norm x.2 v
  have hfst : (hyperboloidReflect v s x).1 =
      Real.cosh (2 * s) * x.1 - Real.sinh (2 * s) * ⟪x.2, v⟫_ℝ := by
    rw [hyperboloidReflect_fst, lorentzForm_apply, hyperboloidReflectNormal_fst,
      hyperboloidReflectNormal_snd, inner_smul_right, Real.cosh_two_mul, Real.sinh_two_mul]
    linear_combination -x.1 * Real.cosh_sq_sub_sinh_sq s
  rw [hfst]
  have hsinh_lt : |Real.sinh (2 * s)| < Real.cosh (2 * s) := by
    have hsq : Real.sinh (2 * s) ^ 2 < Real.cosh (2 * s) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (2 * s)]
    have hpos := Real.cosh_pos (2 * s)
    nlinarith [sq_abs (Real.sinh (2 * s)), abs_nonneg (Real.sinh (2 * s))]
  have hprod : Real.sinh (2 * s) * ⟪x.2, v⟫_ℝ ≤ |Real.sinh (2 * s)| * ‖x.2‖ := by
    calc
      Real.sinh (2 * s) * ⟪x.2, v⟫_ℝ ≤ |Real.sinh (2 * s) * ⟪x.2, v⟫_ℝ| := le_abs_self _
      _ = |Real.sinh (2 * s)| * |⟪x.2, v⟫_ℝ| := abs_mul _ _
      _ ≤ |Real.sinh (2 * s)| * ‖x.2‖ := by gcongr
  have hstrict : |Real.sinh (2 * s)| * ‖x.2‖ < Real.cosh (2 * s) * x.1 := by
    calc
      |Real.sinh (2 * s)| * ‖x.2‖ ≤ Real.cosh (2 * s) * ‖x.2‖ :=
        mul_le_mul_of_nonneg_right hsinh_lt.le (norm_nonneg _)
      _ < Real.cosh (2 * s) * x.1 :=
        mul_lt_mul_of_pos_left hcone (Real.cosh_pos (2 * s))
  linarith

/-- `hyperboloidReflect v s` preserves membership in `TauCeti.hyperboloid E`. -/
theorem hyperboloidReflect_mem_hyperboloid {v : E} (hv : ‖v‖ = 1) (s : ℝ) {x : ℝ × E}
    (hx : x ∈ hyperboloid E) : hyperboloidReflect v s x ∈ hyperboloid E :=
  mem_hyperboloid.mpr
    ⟨hyperboloidReflect_fst_pos hv s hx,
      (minkowskiNormSq_hyperboloidReflect hv s x).trans (mem_hyperboloid.mp hx).2⟩

/-- Reflection across the totally geodesic hyperbolic hyperplane at `(v, s)` as a self-map of
`TauCeti.hyperboloid E`. -/
def hyperboloidReflectMap {v : E} (hv : ‖v‖ = 1) (s : ℝ) (p : hyperboloid E) :
    hyperboloid E :=
  ⟨hyperboloidReflect v s (p : ℝ × E), hyperboloidReflect_mem_hyperboloid hv s p.2⟩

/-- Definitional expansion of `hyperboloidReflectMap`. -/
lemma hyperboloidReflectMap_def {v : E} (hv : ‖v‖ = 1) (s : ℝ) (p : hyperboloid E) :
    hyperboloidReflectMap hv s p =
      ⟨hyperboloidReflect v s (p : ℝ × E), hyperboloidReflect_mem_hyperboloid hv s p.2⟩ := rfl

@[simp, grind =]
theorem coe_hyperboloidReflectMap {v : E} (hv : ‖v‖ = 1) (s : ℝ) (p : hyperboloid E) :
    (hyperboloidReflectMap hv s p : ℝ × E) = hyperboloidReflect v s (p : ℝ × E) := rfl

/-- `hyperboloidReflectMap hv s` is an involution on `TauCeti.hyperboloid E`. -/
theorem hyperboloidReflectMap_involutive {v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    Function.Involutive (hyperboloidReflectMap hv s) :=
  fun p ↦ Subtype.ext (hyperboloidReflect_hyperboloidReflect hv s (p : ℝ × E))

/-- `hyperboloidReflectMap hv s` is an isometry for `TauCeti.Hyperboloid.hyperboloidDist`. -/
@[simp, grind =]
theorem hyperboloidDist_hyperboloidReflectMap {v : E} (hv : ‖v‖ = 1) (s : ℝ)
    (p q : hyperboloid E) :
    Hyperboloid.hyperboloidDist (hyperboloidReflectMap hv s p) (hyperboloidReflectMap hv s q) =
      Hyperboloid.hyperboloidDist p q := by
  rw [Hyperboloid.hyperboloidDist_def, Hyperboloid.hyperboloidDist_def,
    coe_hyperboloidReflectMap, coe_hyperboloidReflectMap, lorentzForm_hyperboloidReflect hv]

/-- Reflecting a point on the positive side of `hyperboloidReflectNormal v s` for `s > 0` strictly
decreases its hyperboloid distance to `hyperboloidBasepoint E`. -/
theorem hyperboloidDist_hyperboloidReflectMap_basepoint_lt {v : E} (hv : ‖v‖ = 1) {s : ℝ}
    (hs : 0 < s) (p : hyperboloid E)
    (hpos : 0 < lorentzForm (p : ℝ × E) (hyperboloidReflectNormal v s)) :
    Hyperboloid.hyperboloidDist (hyperboloidReflectMap hv s p) (hyperboloidBasepoint E) <
      Hyperboloid.hyperboloidDist p (hyperboloidBasepoint E) := by
  have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hlt_time : (hyperboloidReflectMap hv s p : ℝ × E).1 < (p : ℝ × E).1 := by
    rw [coe_hyperboloidReflectMap, hyperboloidReflect_fst]
    nlinarith
  have hcosh_lt :
      Real.cosh (Hyperboloid.hyperboloidDist (hyperboloidReflectMap hv s p)
        (hyperboloidBasepoint E)) <
      Real.cosh (Hyperboloid.hyperboloidDist p (hyperboloidBasepoint E)) := by
    simpa only [cosh_hyperboloidDist_basepoint] using hlt_time
  by_contra hge
  push Not at hge
  have hle :
      Real.cosh (Hyperboloid.hyperboloidDist p (hyperboloidBasepoint E)) ≤
      Real.cosh (Hyperboloid.hyperboloidDist (hyperboloidReflectMap hv s p)
        (hyperboloidBasepoint E)) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _),
      abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _)]
    exact hge
  linarith

/-- `Ω ⊆ ℝ × E` **reflects hyperbolically across** the totally geodesic hyperplane at `(v, s)`. -/
def HyperboloidReflectsAcross (Ω : Set (ℝ × E)) (v : E) (s : ℝ) : Prop :=
  ∀ x ∈ Ω, 0 < lorentzForm x (hyperboloidReflectNormal v s) → hyperboloidReflect v s x ∈ Ω

/-- Definitional expansion of `HyperboloidReflectsAcross`. -/
lemma hyperboloidReflectsAcross_def (Ω : Set (ℝ × E)) (v : E) (s : ℝ) :
    HyperboloidReflectsAcross Ω v s ↔
      ∀ x ∈ Ω, 0 < lorentzForm x (hyperboloidReflectNormal v s) →
        hyperboloidReflect v s x ∈ Ω := Iff.rfl

@[simp, grind =]
theorem hyperboloidReflectsAcross_iff {Ω : Set (ℝ × E)} {v : E} {s : ℝ} :
    HyperboloidReflectsAcross Ω v s ↔
      ∀ x ∈ Ω, 0 < lorentzForm x (hyperboloidReflectNormal v s) →
        hyperboloidReflect v s x ∈ Ω := Iff.rfl

/-- `Ω` **reflects strictly hyperbolically across** `(v, s)`. -/
def HyperboloidReflectsStrictlyAcross (Ω : Set (ℝ × E)) (v : E) (s : ℝ) : Prop :=
  ∀ x ∈ closure Ω, 0 < lorentzForm x (hyperboloidReflectNormal v s) →
    hyperboloidReflect v s x ∈ Ω

/-- Definitional expansion of `HyperboloidReflectsStrictlyAcross`. -/
lemma hyperboloidReflectsStrictlyAcross_def (Ω : Set (ℝ × E)) (v : E) (s : ℝ) :
    HyperboloidReflectsStrictlyAcross Ω v s ↔
      ∀ x ∈ closure Ω, 0 < lorentzForm x (hyperboloidReflectNormal v s) →
        hyperboloidReflect v s x ∈ Ω := Iff.rfl

@[simp, grind =]
theorem hyperboloidReflectsStrictlyAcross_iff {Ω : Set (ℝ × E)} {v : E} {s : ℝ} :
    HyperboloidReflectsStrictlyAcross Ω v s ↔
      ∀ x ∈ closure Ω, 0 < lorentzForm x (hyperboloidReflectNormal v s) →
        hyperboloidReflect v s x ∈ Ω := Iff.rfl

/-- Strict hyperbolic reflection implies hyperbolic reflection on `Ω`. -/
theorem HyperboloidReflectsStrictlyAcross.toHyperboloidReflectsAcross {Ω : Set (ℝ × E)} {v : E}
    {s : ℝ} (h : HyperboloidReflectsStrictlyAcross Ω v s) :
    HyperboloidReflectsAcross Ω v s :=
  fun x hx hpos ↦ h x (subset_closure hx) hpos

/-- `Ω` **reflects strictly hyperbolically up to** distance `s₀` in direction `v` across all levels
`s ≥ s₀`. -/
def HyperboloidReflectsStrictlyUpTo (Ω : Set (ℝ × E)) (v : E) (s₀ : ℝ) : Prop :=
  ∀ s ≥ s₀, HyperboloidReflectsStrictlyAcross Ω v s

/-- Definitional expansion of `HyperboloidReflectsStrictlyUpTo`. -/
lemma hyperboloidReflectsStrictlyUpTo_def (Ω : Set (ℝ × E)) (v : E) (s₀ : ℝ) :
    HyperboloidReflectsStrictlyUpTo Ω v s₀ ↔
      ∀ s ≥ s₀, HyperboloidReflectsStrictlyAcross Ω v s := Iff.rfl

@[simp, grind =]
theorem hyperboloidReflectsStrictlyUpTo_iff {Ω : Set (ℝ × E)} {v : E} {s₀ : ℝ} :
    HyperboloidReflectsStrictlyUpTo Ω v s₀ ↔
      ∀ s ≥ s₀, HyperboloidReflectsStrictlyAcross Ω v s := Iff.rfl

/-- Monotonicity of `HyperboloidReflectsStrictlyUpTo` in the lower distance threshold. -/
theorem HyperboloidReflectsStrictlyUpTo.mono {Ω : Set (ℝ × E)} {v : E} {s₀ s₁ : ℝ}
    (h : HyperboloidReflectsStrictlyUpTo Ω v s₀) (hle : s₀ ≤ s₁) :
    HyperboloidReflectsStrictlyUpTo Ω v s₁ :=
  fun s hs ↦ h s (hle.trans hs)

private lemma hyperboloidDist_basepoint_lt_iff {p : hyperboloid E} {r : ℝ} (hr : 0 < r) :
    Hyperboloid.hyperboloidDist p (hyperboloidBasepoint E) < r ↔ (p : ℝ × E).1 < Real.cosh r := by
  constructor
  · intro hlt
    rw [← cosh_hyperboloidDist_basepoint]
    exact Real.cosh_lt_cosh.mpr (by
      rwa [abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _), abs_of_pos hr])
  · intro hlt
    by_contra hge
    push Not at hge
    have hle : Real.cosh r ≤ (p : ℝ × E).1 := by
      rw [← cosh_hyperboloidDist_basepoint, Real.cosh_le_cosh,
        abs_of_pos hr, abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _)]
      exact hge
    linarith

/-- Every open hyperbolic geodesic ball centered at `hyperboloidBasepoint E` reflects strictly
across every level `s > 0`. -/
theorem hyperboloidReflectsStrictlyAcross_ball {v : E} (hv : ‖v‖ = 1) {r s : ℝ} (hs : 0 < s) :
    HyperboloidReflectsStrictlyAcross
      (Subtype.val '' {p : hyperboloid E |
        Hyperboloid.hyperboloidDist p (hyperboloidBasepoint E) < r}) v s := by
  by_cases hr : 0 < r
  · have hset :
        (Subtype.val '' {p : hyperboloid E |
          Hyperboloid.hyperboloidDist p (hyperboloidBasepoint E) < r}) =
        {x ∈ hyperboloid E | x.1 < Real.cosh r} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.2, (hyperboloidDist_basepoint_lt_iff hr).mp hp⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨⟨x, hx⟩, (hyperboloidDist_basepoint_lt_iff hr).mpr hlt, rfl⟩
    rw [hset]
    intro x hx hpos
    have hcl_sub : closure {y ∈ hyperboloid E | y.1 < Real.cosh r} ⊆
        {y ∈ hyperboloid E | y.1 ≤ Real.cosh r} :=
      closure_minimal (fun y hy ↦ ⟨hy.1, hy.2.le⟩)
        (isClosed_hyperboloid.inter (isClosed_le continuous_fst continuous_const))
    obtain ⟨hxH, hxle⟩ := hcl_sub hx
    refine ⟨hyperboloidReflect_mem_hyperboloid hv s hxH, ?_⟩
    rw [hyperboloidReflect_fst]
    have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
    nlinarith
  · have hempty :
        (Subtype.val '' {p : hyperboloid E |
          Hyperboloid.hyperboloidDist p (hyperboloidBasepoint E) < r}) = ∅ := by
      ext x
      simp only [mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro p hp _
      linarith [Hyperboloid.hyperboloidDist_nonneg p (hyperboloidBasepoint E)]
    rw [hempty]
    intro x hx
    rw [closure_empty] at hx
    exact False.elim hx

/-- Every open hyperbolic geodesic ball centered at `hyperboloidBasepoint E` reflects strictly up to
any positive threshold `s₀ > 0`. -/
theorem hyperboloidReflectsStrictlyUpTo_ball {v : E} (hv : ‖v‖ = 1) {r s₀ : ℝ} (hs₀ : 0 < s₀) :
    HyperboloidReflectsStrictlyUpTo
      (Subtype.val '' {p : hyperboloid E |
        Hyperboloid.hyperboloidDist p (hyperboloidBasepoint E) < r}) v s₀ :=
  fun _ hs ↦ hyperboloidReflectsStrictlyAcross_ball hv (hs₀.trans_le hs)

/-- Positive non-vacuity witness for `HyperboloidReflectsStrictlyUpTo` on any nontrivial `E`. -/
theorem exists_hyperboloidReflectsStrictlyUpTo [Nontrivial E] :
    ∃ (Ω : Set (ℝ × E)) (v : E) (s₀ : ℝ),
      ‖v‖ = 1 ∧ 0 < s₀ ∧ Ω.Nonempty ∧ HyperboloidReflectsStrictlyUpTo Ω v s₀ := by
  obtain ⟨v, hv⟩ := exists_unit_vector (E := E)
  refine ⟨Subtype.val '' {p : hyperboloid E |
      Hyperboloid.hyperboloidDist p (hyperboloidBasepoint E) < 1}, v, 1 / 2,
    hv, by norm_num, ⟨(hyperboloidBasepoint E : ℝ × E),
      ⟨hyperboloidBasepoint E, by simp, rfl⟩⟩,
    hyperboloidReflectsStrictlyUpTo_ball hv (by norm_num)⟩

/-- Negative non-tautology witness for `HyperboloidReflectsAcross` on any nontrivial `E`. -/
theorem exists_not_hyperboloidReflectsAcross [Nontrivial E] :
    ∃ (Ω : Set (ℝ × E)) (v : E) (s : ℝ),
      ‖v‖ = 1 ∧ 0 < s ∧ Ω.Nonempty ∧ ¬ HyperboloidReflectsAcross Ω v s := by
  obtain ⟨v, hv⟩ := exists_unit_vector (E := E)
  let p : hyperboloid E := ⟨hyperboloidGeodesic v 2, hyperboloidGeodesic_mem_hyperboloid hv 2⟩
  let Ω : Set (ℝ × E) := Subtype.val '' {q : hyperboloid E | Hyperboloid.hyperboloidDist q p < 1}
  refine ⟨Ω, v, 1, hv, by norm_num, ⟨(p : ℝ × E), ⟨p, by simp, rfl⟩⟩, ?_⟩
  intro hRefl
  have hp_mem : (p : ℝ × E) ∈ Ω := ⟨p, by simp, rfl⟩
  have hpos : 0 < lorentzForm (p : ℝ × E) (hyperboloidReflectNormal v 1) := by
    change 0 < lorentzForm (hyperboloidGeodesic v 2) (hyperboloidReflectNormal v 1)
    rw [lorentzForm_apply, hyperboloidGeodesic_fst, hyperboloidGeodesic_snd,
      hyperboloidReflectNormal_fst, hyperboloidReflectNormal_snd, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv]
    have hsub : Real.sinh 2 * Real.cosh 1 - Real.cosh 2 * Real.sinh 1 = Real.sinh 1 := by
      rw [← Real.sinh_sub]
      norm_num
    have hsinh : (0 : ℝ) < Real.sinh 1 := Real.sinh_pos_iff.mpr (by norm_num)
    nlinarith
  have href := hRefl (p : ℝ × E) hp_mem hpos
  have href_eq : hyperboloidReflect v 1 (p : ℝ × E) = (hyperboloidBasepoint E : ℝ × E) := by
    change hyperboloidReflect v 1 (hyperboloidGeodesic v 2) = (hyperboloidBasepoint E : ℝ × E)
    rw [hyperboloidReflect_hyperboloidGeodesic hv, show (2 : ℝ) * 1 - 2 = 0 by norm_num,
      hyperboloidGeodesic_zero]
  rw [href_eq] at href
  obtain ⟨q, hq_lt, hq_eq⟩ := href
  have hq_base : q = hyperboloidBasepoint E := Subtype.ext hq_eq
  rw [mem_ofPred_eq, hq_base, Hyperboloid.hyperboloidDist_comm] at hq_lt
  have hdist : Hyperboloid.hyperboloidDist p (hyperboloidBasepoint E) = 2 := by
    rw [Hyperboloid.hyperboloidDist_def, lorentzForm_hyperboloidBasepoint_right, neg_neg]
    change Real.arcosh (Real.cosh 2) = 2
    exact Real.arcosh_cosh (by norm_num)
  linarith

end HyperboloidReflections

end TauCeti
