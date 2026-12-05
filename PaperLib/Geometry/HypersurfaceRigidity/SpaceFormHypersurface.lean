module

public import PaperLib.Geometry.HypersurfaceRigidity.CurvatureCones
public import PaperLib.Geometry.HypersurfaceRigidity.MovingPlaneGeometry
public import PaperLib.Geometry.HypersurfaceRigidity.SpaceFormModels
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.Normed.Module.Connected

/-!
# Space-Form Hypersurface Area, Touching Balls, and Coupled Principal Curvatures

Intrinsic hypersurface geometry in the unified model space forms `SpaceForm k n` (`ℝⁿ`, `ℍⁿ`,
`𝕊ⁿ₊`): connectedness and non-compactness of ambient space forms (`1 ≤ n`), stereographic Poincaré
ball coordinates `poincareBallMap`, extended-real and real `(n - 1)`-dimensional Riemannian
hypersurface area (`spaceFormHypersurfaceAreaENNReal`, `spaceFormHypersurfaceArea`), uniform
interior and exterior compact geodesic touching balls `HasSpaceFormTouchingBallCondition`
(coinciding with `HasTouchingBallCondition` in `ℝⁿ`), and coupled `C²` relatively compact domains
`HasSpaceFormPrincipalCurvatures` with finite boundary area, continuous ordered principal
curvatures, boundary compactness and nonemptiness, and Gårding-admissible boundary continuity and
boundedness guards.

## Main declarations

* `HypersurfaceRigidity.instConnectedSpaceSpaceForm`,
  `HypersurfaceRigidity.not_isCompact_univ_spaceForm`: connectedness of all three space forms and
  non-compactness of `Set.univ` for `1 ≤ n`.
* `HypersurfaceRigidity.poincareBallMap`, `HypersurfaceRigidity.poincareBallMap_apply`,
  `HypersurfaceRigidity.poincareBallMap_hypOrigin`: stereographic Poincaré ball coordinate map.
* `HypersurfaceRigidity.spaceFormHypersurfaceAreaENNReal`,
  `HypersurfaceRigidity.spaceFormHypersurfaceArea`,
  `HypersurfaceRigidity.spaceFormHypersurfaceArea_def`,
  `HypersurfaceRigidity.spaceFormHypersurfaceArea_nonneg`,
  `HypersurfaceRigidity.spaceFormHypersurfaceArea_euclidean`: extended-real and real intrinsic
  `(n - 1)`-dimensional Riemannian hypersurface area.
* `HypersurfaceRigidity.HasSpaceFormTouchingBallCondition`,
  `HypersurfaceRigidity.hasSpaceFormTouchingBallCondition_iff`,
  `HypersurfaceRigidity.hasSpaceFormTouchingBallCondition_euclidean_iff`,
  `HypersurfaceRigidity.not_hasSpaceFormTouchingBallCondition_of_nonpos`,
  `HypersurfaceRigidity.hasSpaceFormTouchingBallCondition_euclidean_ball`: compact geodesic
  touching-ball condition and Euclidean specialization.
* `HypersurfaceRigidity.HasSpaceFormPrincipalCurvatures`,
  `HypersurfaceRigidity.hasSpaceFormPrincipalCurvatures_iff`,
  `HypersurfaceRigidity.not_hasSpaceFormPrincipalCurvatures_empty`,
  `HypersurfaceRigidity.HasSpaceFormPrincipalCurvatures.isCompact_frontier`,
  `HypersurfaceRigidity.HasSpaceFormPrincipalCurvatures.frontier_nonempty`,
  `HypersurfaceRigidity.HasSpaceFormPrincipalCurvatures.continuousOn_comp_frontier`,
  `HypersurfaceRigidity.HasSpaceFormPrincipalCurvatures.bddAbove_image_frontier`,
  `HypersurfaceRigidity.HasSpaceFormPrincipalCurvatures.bddBelow_image_frontier`: coupled `C²`
  domains with ordered principal curvatures and admissible curvature boundary guards.
-/

@[expose] public section

namespace HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped ENNReal Topology

/-! ### 1. Space-Form Connectedness, Non-Compactness of `univ`, and Poincaré Coordinates -/

private noncomputable def hypGraphLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HyperbolicSpace n :=
  ⟨WithLp.toLp 2 (Fin.cases (Real.sqrt (1 + ‖x‖ ^ 2)) (fun i : Fin n ↦ x i)), by
    have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hsum : ∑ i : Fin n, x i * x i = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
    refine ⟨by simpa using Real.sqrt_pos.mpr hpos, ?_⟩
    rw [minkowskiInner_def]
    change -(Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖x‖ ^ 2)) + ∑ i : Fin n, x i * x i = -1
    rw [hsum, ← sq, Real.sq_sqrt hpos.le]; ring⟩

private lemma continuous_hypGraphLift (n : ℕ) : Continuous (hypGraphLift (n := n)) := by
  have hf : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      (WithLp.toLp 2 (Fin.cases (Real.sqrt (1 + ‖x‖ ^ 2)) (fun i : Fin n ↦ x i)) :
        EuclideanSpace ℝ (Fin (n + 1)))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      Fin.cases (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2)))
        (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous) j)
  exact hf.subtype_mk _

private lemma surjective_hypGraphLift (n : ℕ) : Function.Surjective (hypGraphLift (n := n)) :=
  fun p ↦ by
    set px : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ p.1 i.succ)
    have hp : (p.1 0) ^ 2 = 1 + ‖px‖ ^ 2 := by
      have h := p.2.2; rw [minkowskiInner_def] at h
      have hn : ‖px‖ ^ 2 = ∑ i : Fin n, p.1 i.succ * p.1 i.succ := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [px, Real.norm_eq_abs, sq]
      linarith
    refine ⟨px, Subtype.ext ?_⟩
    ext j; refine Fin.cases ?_ (fun _ ↦ rfl) j
    change Real.sqrt (1 + ‖px‖ ^ 2) = p.1 0
    rw [← hp, Real.sqrt_sq p.2.1.le]

private noncomputable def hemiGnomonicLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    OpenHemisphere n :=
  let w : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.cases (1 : ℝ) (fun i : Fin n ↦ x i))
  ⟨‖w‖⁻¹ • w, by
    have hw0 : w 0 = 1 := rfl
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ one_ne_zero (by rw [← hw0, h]; rfl)
    refine ⟨by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne'], ?_⟩
    change 0 < ‖w‖⁻¹ * w 0; rw [hw0, mul_one]; exact inv_pos.mpr hw_pos⟩

private lemma continuous_hemiGnomonicLift (n : ℕ) : Continuous (hemiGnomonicLift (n := n)) := by
  let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x ↦ WithLp.toLp 2 (Fin.cases (1 : ℝ) (fun i : Fin n ↦ x i))
  have hw : Continuous w := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    Fin.cases continuous_const (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous) j)
  have hw_ne : ∀ x, ‖w x‖ ≠ 0 := fun x ↦ norm_ne_zero_iff.mpr fun h ↦
    (one_ne_zero (α := ℝ)) (by simpa [w] using congrFun (congrArg WithLp.ofLp h) 0)
  exact ((hw.norm.inv₀ hw_ne).smul hw).subtype_mk _

private lemma surjective_hemiGnomonicLift (n : ℕ) :
    Function.Surjective (hemiGnomonicLift (n := n)) := fun p ↦ by
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ p.1 i.succ / p.1 0)
  let w : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.cases (1 : ℝ) (fun i : Fin n ↦ x i))
  have hw_eq : w = (p.1 0)⁻¹ • p.1 := by
    ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact (inv_mul_cancel₀ p.2.2.ne').symm
    · exact div_eq_inv_mul _ _
  have hw_norm : ‖w‖ = (p.1 0)⁻¹ := by
    rw [hw_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.2.2.le), p.2.1, mul_one]
  refine ⟨x, Subtype.ext ?_⟩
  change ‖w‖⁻¹ • w = p.1
  rw [hw_norm, inv_inv, hw_eq, smul_inv_smul₀ p.2.2.ne']

/-- Every model space form `SpaceForm k n` is connected. -/
instance instConnectedSpaceSpaceForm (k : SpaceFormKind) (n : ℕ) :
    ConnectedSpace (SpaceForm k n) := by
  cases k with
  | euclidean => exact inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin n)))
  | hyperbolic =>
    refine { isPreconnected_univ := ?_, toNonempty := ⟨hypOrigin n⟩ }
    change IsPreconnected (Set.univ : Set (HyperbolicSpace n))
    rw [← Set.range_eq_univ.mpr (surjective_hypGraphLift n)]
    exact isPreconnected_range (continuous_hypGraphLift n)
  | openHemisphere =>
    refine { isPreconnected_univ := ?_, toNonempty := ⟨hemisphereNorthPole n⟩ }
    change IsPreconnected (Set.univ : Set (OpenHemisphere n))
    rw [← Set.range_eq_univ.mpr (surjective_hemiGnomonicLift n)]
    exact isPreconnected_range (continuous_hemiGnomonicLift n)

/-- For `1 ≤ n`, the entire model space form `SpaceForm k n` is never compact. -/
theorem not_isCompact_univ_spaceForm {k : SpaceFormKind} {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsCompact (Set.univ : Set (SpaceForm k n)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  cases k with
  | euclidean =>
    intro (hcomp : IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin n))))
    obtain ⟨M, hM⟩ := (hcomp.image (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous).bddAbove
    have hle := hM ⟨(|M| + 1) • EuclideanSpace.single i₀ (1 : ℝ), Set.mem_univ _, rfl⟩
    simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
      mul_one] at hle
    linarith [le_abs_self M]
  | hyperbolic =>
    intro (hcomp : IsCompact (Set.univ : Set (HyperbolicSpace n)))
    have hcont : Continuous (fun p : HyperbolicSpace n ↦ p.1 i₀.succ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i₀.succ).continuous.comp
        (continuous_subtype_val : Continuous (Subtype.val : HyperbolicSpace n → _))
    obtain ⟨M, hM⟩ := (hcomp.image hcont).bddAbove
    set q := hypGraphLift ((|M| + 1) • EuclideanSpace.single i₀ (1 : ℝ))
    have hle : q.1 i₀.succ ≤ M := hM ⟨q, Set.mem_univ _, rfl⟩
    have hq : q.1 i₀.succ = |M| + 1 := by simp [q, hypGraphLift]
    linarith [le_abs_self M]
  | openHemisphere =>
    intro (hcomp : IsCompact (Set.univ : Set (OpenHemisphere n)))
    have hcont : Continuous (fun p : OpenHemisphere n ↦ (p.1 0)⁻¹) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
        (continuous_subtype_val : Continuous (Subtype.val : OpenHemisphere n → _))).inv₀
        fun p ↦ p.2.2.ne'
    obtain ⟨M, hM⟩ := (hcomp.image hcont).bddAbove
    set t : ℝ := |M| + 1
    set x : EuclideanSpace ℝ (Fin n) := t • EuclideanSpace.single i₀ (1 : ℝ)
    set q := hemiGnomonicLift x
    have hle : (q.1 0)⁻¹ ≤ M := hM ⟨q, Set.mem_univ _, rfl⟩
    let w : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (Fin.cases (1 : ℝ) (fun i : Fin n ↦ x i))
    have hq0 : (q.1 0)⁻¹ = ‖w‖ := by
      have hw0 : w 0 = 1 := rfl
      change (‖w‖⁻¹ * w 0)⁻¹ = ‖w‖; rw [hw0, mul_one, inv_inv]
    have hcoord : t ≤ ‖w‖ := by
      have h1 : ‖w i₀.succ‖ ≤ ‖w‖ := PiLp.norm_apply_le w i₀.succ
      have h2 : w i₀.succ = t := by simp [w, x]
      rwa [h2, Real.norm_of_nonneg (by positivity : 0 ≤ t)] at h1
    linarith [le_abs_self M]

/-- Stereographic Poincaré ball coordinate map `ℍⁿ → ℝⁿ`, `p ↦ (p₁, …, pₙ) / (1 + p₀)`. -/
noncomputable def poincareBallMap {n : ℕ} (p : HyperbolicSpace n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ p.1 i.succ / (1 + p.1 0))

@[simp, grind =] theorem poincareBallMap_apply {n : ℕ} (p : HyperbolicSpace n) (i : Fin n) :
    poincareBallMap p i = p.1 i.succ / (1 + p.1 0) := rfl

@[simp, grind =] theorem poincareBallMap_hypOrigin (n : ℕ) :
    poincareBallMap (hypOrigin n) = 0 := by
  ext i; rw [poincareBallMap_apply, coe_hypOrigin]; simp [Fin.succ_ne_zero]

/-! ### 2. Guarded Hypersurface Area and Compact Geodesic Touching Balls -/

/-- Extended-real intrinsic Riemannian `(n - 1)`-dimensional hypersurface area of `S ⊆ 𝕄ⁿ_+`. -/
noncomputable def spaceFormHypersurfaceAreaENNReal (k : SpaceFormKind) (n : ℕ) :
    Set (SpaceForm k n) → ENNReal :=
  match k with
  | .euclidean => fun (S : Set (EuclideanSpace ℝ (Fin n))) ↦ μHE[n - 1] S
  | .openHemisphere => fun (S : Set (OpenHemisphere n)) ↦ μHE[n - 1] (Subtype.val '' S)
  | .hyperbolic => fun (S : Set (HyperbolicSpace n)) ↦
      ∫⁻ y in (poincareBallMap '' S),
        ENNReal.ofReal ((2 / (1 - ‖y‖ ^ 2)) ^ (n - 1)) ∂μHE[n - 1]

@[simp, grind =] theorem spaceFormHypersurfaceAreaENNReal_euclidean {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    spaceFormHypersurfaceAreaENNReal .euclidean n S = μHE[n - 1] S := rfl

@[simp, grind =] theorem spaceFormHypersurfaceAreaENNReal_openHemisphere {n : ℕ}
    (S : Set (OpenHemisphere n)) :
    spaceFormHypersurfaceAreaENNReal .openHemisphere n S = μHE[n - 1] (Subtype.val '' S) := rfl

@[simp, grind =] theorem spaceFormHypersurfaceAreaENNReal_hyperbolic {n : ℕ}
    (S : Set (HyperbolicSpace n)) :
    spaceFormHypersurfaceAreaENNReal .hyperbolic n S =
      ∫⁻ y in (poincareBallMap '' S),
        ENNReal.ofReal ((2 / (1 - ‖y‖ ^ 2)) ^ (n - 1)) ∂μHE[n - 1] := rfl

/-- Real-valued intrinsic Riemannian `(n - 1)`-dimensional hypersurface area of `S ⊆ 𝕄ⁿ_+`. -/
noncomputable def spaceFormHypersurfaceArea (k : SpaceFormKind) (n : ℕ)
    (S : Set (SpaceForm k n)) : ℝ :=
  (spaceFormHypersurfaceAreaENNReal k n S).toReal

theorem spaceFormHypersurfaceArea_def (k : SpaceFormKind) (n : ℕ) (S : Set (SpaceForm k n)) :
    spaceFormHypersurfaceArea k n S = (spaceFormHypersurfaceAreaENNReal k n S).toReal := rfl

/-- Hypersurface area in every space form is nonnegative. -/
theorem spaceFormHypersurfaceArea_nonneg (k : SpaceFormKind) (n : ℕ) (S : Set (SpaceForm k n)) :
    0 ≤ spaceFormHypersurfaceArea k n S := ENNReal.toReal_nonneg

@[simp, grind =] theorem spaceFormHypersurfaceArea_euclidean {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    spaceFormHypersurfaceArea .euclidean n S = (μHE[n - 1] S).toReal := rfl

/-- Uniform interior and exterior compact geodesic touching-ball condition of radius `ρ > 0` for
`Ω ⊆ SpaceForm k n`. -/
def HasSpaceFormTouchingBallCondition (k : SpaceFormKind) (n : ℕ)
    (Ω : Set (SpaceForm k n)) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ p ∈ frontier Ω,
    (∃ c_in : SpaceForm k n, IsCompact (spaceFormClosedBall c_in ρ) ∧
      spaceFormBall c_in ρ ⊆ Ω ∧ p ∈ spaceFormSphere c_in ρ) ∧
    (∃ c_out : SpaceForm k n, IsCompact (spaceFormClosedBall c_out ρ) ∧
      Disjoint (spaceFormBall c_out ρ) Ω ∧ p ∈ spaceFormSphere c_out ρ)

theorem hasSpaceFormTouchingBallCondition_iff (k : SpaceFormKind) (n : ℕ)
    (Ω : Set (SpaceForm k n)) (ρ : ℝ) :
    HasSpaceFormTouchingBallCondition k n Ω ρ ↔
      0 < ρ ∧ ∀ p ∈ frontier Ω,
        (∃ c_in : SpaceForm k n, IsCompact (spaceFormClosedBall c_in ρ) ∧
          spaceFormBall c_in ρ ⊆ Ω ∧ p ∈ spaceFormSphere c_in ρ) ∧
        (∃ c_out : SpaceForm k n, IsCompact (spaceFormClosedBall c_out ρ) ∧
          Disjoint (spaceFormBall c_out ρ) Ω ∧ p ∈ spaceFormSphere c_out ρ) := Iff.rfl

/-- In Euclidean space, `HasSpaceFormTouchingBallCondition` coincides with
`HasTouchingBallCondition` because every Euclidean closed ball is compact. -/
theorem hasSpaceFormTouchingBallCondition_euclidean_iff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} :
    HasSpaceFormTouchingBallCondition .euclidean n Ω ρ ↔ HasTouchingBallCondition Ω ρ := by
  have hball : ∀ c : EuclideanSpace ℝ (Fin n),
      (spaceFormBall (k := .euclidean) c ρ : Set (EuclideanSpace ℝ (Fin n))) =
        Metric.ball c ρ := fun _ ↦ rfl
  have hsph : ∀ c : EuclideanSpace ℝ (Fin n),
      (spaceFormSphere (k := .euclidean) c ρ : Set (EuclideanSpace ℝ (Fin n))) =
        Metric.sphere c ρ := fun _ ↦ rfl
  rw [hasTouchingBallCondition_iff]
  change (0 < ρ ∧ ∀ p ∈ frontier Ω,
    (∃ c_in : EuclideanSpace ℝ (Fin n),
      IsCompact (spaceFormClosedBall (k := .euclidean) c_in ρ) ∧
      (spaceFormBall (k := .euclidean) c_in ρ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω ∧
      p ∈ (spaceFormSphere (k := .euclidean) c_in ρ : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (∃ c_out : EuclideanSpace ℝ (Fin n),
      IsCompact (spaceFormClosedBall (k := .euclidean) c_out ρ) ∧
      Disjoint (spaceFormBall (k := .euclidean) c_out ρ : Set (EuclideanSpace ℝ (Fin n))) Ω ∧
      p ∈ (spaceFormSphere (k := .euclidean) c_out ρ : Set (EuclideanSpace ℝ (Fin n))))) ↔ _
  simp_rw [hball, hsph]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ and_congr
    (exists_congr fun c ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨isCompact_spaceFormClosedBall_euclidean c ρ, h⟩⟩)
    (exists_congr fun c ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨isCompact_spaceFormClosedBall_euclidean c ρ, h⟩⟩)

/-- No set in any space form satisfies the touching-ball condition for non-positive radius `ρ`. -/
theorem not_hasSpaceFormTouchingBallCondition_of_nonpos (k : SpaceFormKind) (n : ℕ)
    (Ω : Set (SpaceForm k n)) {ρ : ℝ} (hρ : ρ ≤ 0) :
    ¬ HasSpaceFormTouchingBallCondition k n Ω ρ := fun h ↦ not_lt_of_ge hρ h.1

/-- Every Euclidean ball `Metric.ball c r` satisfies `HasSpaceFormTouchingBallCondition` for
`0 < ρ ≤ r`. -/
theorem hasSpaceFormTouchingBallCondition_euclidean_ball {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    HasSpaceFormTouchingBallCondition .euclidean n
      (Metric.ball c r : Set (EuclideanSpace ℝ (Fin n))) ρ :=
  hasSpaceFormTouchingBallCondition_euclidean_iff.mpr (hasTouchingBallCondition_ball c hρ hρr)

/-! ### 3. Coupled `C²` Principal Curvature Domains and Admissible Curvature Guards -/

/-- Coupled `C²` relatively compact connected domain `Ω ⊆ SpaceForm k n` with connected boundary of
finite `(n - 1)`-dimensional hypersurface area, outward unit normal field `N`, and continuous
ordered principal curvature tuple `κ : SpaceForm k n → ℝ^{n-1}`. -/
def HasSpaceFormPrincipalCurvatures (k : SpaceFormKind) (n : ℕ)
    (Ω : Set (SpaceForm k n)) (N : SpaceForm k n → SpaceFormAmbient k n)
    (κ : SpaceForm k n → EuclideanSpace ℝ (Fin (n - 1))) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ IsCompact (closure Ω) ∧
    IsPreconnected Ω ∧ IsPreconnected (frontier Ω) ∧
    spaceFormHypersurfaceAreaENNReal k n (frontier Ω) < ⊤ ∧
    ContinuousOn κ (frontier Ω) ∧
    ∀ p ∈ frontier Ω,
      κ p ∈ orderedTupleSet (n - 1) ∧ IsSpaceFormTangent p (N p) ∧
      spaceFormTangentNorm k n (N p) = 1 ∧
      ∃ (U : Set (SpaceFormAmbient k n)) (φ : SpaceFormAmbient k n → ℝ)
        (N_ext : SpaceFormAmbient k n → SpaceFormAmbient k n),
        IsOpen U ∧ spaceFormVal p ∈ U ∧ ContDiffOn ℝ 2 φ U ∧ ContDiffOn ℝ 1 N_ext U ∧
        (∀ q : SpaceForm k n, spaceFormVal q ∈ U →
          (q ∈ Ω ↔ φ (spaceFormVal q) < 0) ∧ (q ∈ frontier Ω ↔ φ (spaceFormVal q) = 0)) ∧
        spaceFormGrad k n p φ ≠ 0 ∧
        N p = (spaceFormTangentNorm k n (spaceFormGrad k n p φ))⁻¹ • spaceFormGrad k n p φ ∧
        (∀ q ∈ frontier Ω, spaceFormVal q ∈ U → N_ext (spaceFormVal q) = N q) ∧
        ∃ e : Fin (n - 1) → SpaceFormAmbient k n,
          (∀ i, IsSpaceFormTangent p (e i) ∧ spaceFormInner k n (N p) (e i) = 0) ∧
          (∀ i j, spaceFormInner k n (e i) (e j) = if i = j then 1 else 0) ∧
          ∀ i, spaceFormTangentProj p (fderiv ℝ N_ext (spaceFormVal p) (e i)) = κ p i • e i

theorem hasSpaceFormPrincipalCurvatures_iff (k : SpaceFormKind) (n : ℕ)
    (Ω : Set (SpaceForm k n)) (N : SpaceForm k n → SpaceFormAmbient k n)
    (κ : SpaceForm k n → EuclideanSpace ℝ (Fin (n - 1))) :
    HasSpaceFormPrincipalCurvatures k n Ω N κ ↔
      IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ IsCompact (closure Ω) ∧
        IsPreconnected Ω ∧ IsPreconnected (frontier Ω) ∧
        spaceFormHypersurfaceAreaENNReal k n (frontier Ω) < ⊤ ∧
        ContinuousOn κ (frontier Ω) ∧
        ∀ p ∈ frontier Ω,
          κ p ∈ orderedTupleSet (n - 1) ∧ IsSpaceFormTangent p (N p) ∧
          spaceFormTangentNorm k n (N p) = 1 ∧
          ∃ (U : Set (SpaceFormAmbient k n)) (φ : SpaceFormAmbient k n → ℝ)
            (N_ext : SpaceFormAmbient k n → SpaceFormAmbient k n),
            IsOpen U ∧ spaceFormVal p ∈ U ∧ ContDiffOn ℝ 2 φ U ∧ ContDiffOn ℝ 1 N_ext U ∧
            (∀ q : SpaceForm k n, spaceFormVal q ∈ U →
              (q ∈ Ω ↔ φ (spaceFormVal q) < 0) ∧ (q ∈ frontier Ω ↔ φ (spaceFormVal q) = 0)) ∧
            spaceFormGrad k n p φ ≠ 0 ∧
            N p = (spaceFormTangentNorm k n (spaceFormGrad k n p φ))⁻¹ • spaceFormGrad k n p φ ∧
            (∀ q ∈ frontier Ω, spaceFormVal q ∈ U → N_ext (spaceFormVal q) = N q) ∧
            ∃ e : Fin (n - 1) → SpaceFormAmbient k n,
              (∀ i, IsSpaceFormTangent p (e i) ∧ spaceFormInner k n (N p) (e i) = 0) ∧
              (∀ i j, spaceFormInner k n (e i) (e j) = if i = j then 1 else 0) ∧
              ∀ i, spaceFormTangentProj p (fderiv ℝ N_ext (spaceFormVal p) (e i)) =
                κ p i • e i := Iff.rfl

/-- The empty set never satisfies `HasSpaceFormPrincipalCurvatures` in any space form. -/
theorem not_hasSpaceFormPrincipalCurvatures_empty (k : SpaceFormKind) (n : ℕ)
    (N : SpaceForm k n → SpaceFormAmbient k n)
    (κ : SpaceForm k n → EuclideanSpace ℝ (Fin (n - 1))) :
    ¬ HasSpaceFormPrincipalCurvatures k n ∅ N κ := fun h ↦ Set.not_nonempty_empty h.2.1

/-- The boundary `frontier Ω` of any domain satisfying `HasSpaceFormPrincipalCurvatures` is
compact. -/
theorem HasSpaceFormPrincipalCurvatures.isCompact_frontier {k : SpaceFormKind} {n : ℕ}
    {Ω : Set (SpaceForm k n)} {N : SpaceForm k n → SpaceFormAmbient k n}
    {κ : SpaceForm k n → EuclideanSpace ℝ (Fin (n - 1))}
    (h : HasSpaceFormPrincipalCurvatures k n Ω N κ) : IsCompact (frontier Ω) :=
  h.2.2.2.1.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- For `1 ≤ n`, every domain satisfying `HasSpaceFormPrincipalCurvatures` has nonempty boundary
`frontier Ω`. -/
theorem HasSpaceFormPrincipalCurvatures.frontier_nonempty {k : SpaceFormKind} {n : ℕ}
    {Ω : Set (SpaceForm k n)} {N : SpaceForm k n → SpaceFormAmbient k n}
    {κ : SpaceForm k n → EuclideanSpace ℝ (Fin (n - 1))}
    (hn : 1 ≤ n) (h : HasSpaceFormPrincipalCurvatures k n Ω N κ) :
    (frontier Ω).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr hemp) with rfl | rfl
  · exact Set.not_nonempty_empty h.2.1
  · exact not_isCompact_univ_spaceForm hn (by simpa using h.2.2.2.1)

/-- If `Ω` satisfies `HasSpaceFormPrincipalCurvatures`, `f` is an admissible curvature operator on
`ℝ^{n-1}`, and either `f` is of Type I or `κ` maps `frontier Ω` into the Gårding component of `f`,
then `p ↦ f (κ p)` is continuous on `frontier Ω`. -/
theorem HasSpaceFormPrincipalCurvatures.continuousOn_comp_frontier {k : SpaceFormKind} {n : ℕ}
    {Ω : Set (SpaceForm k n)} {N : SpaceForm k n → SpaceFormAmbient k n}
    {κ : SpaceForm k n → EuclideanSpace ℝ (Fin (n - 1))}
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (h : HasSpaceFormPrincipalCurvatures k n Ω N κ) (hf : IsAdmissibleCurvatureFun (n - 1) f)
    (hΓ : IsAdmissibleCurvatureTypeI (n - 1) f ∨
      ∀ p ∈ frontier Ω, κ p ∈ gardingPositiveComponent (n - 1) f) :
    ContinuousOn (fun p ↦ f (κ p)) (frontier Ω) := by
  have hκ : ContinuousOn κ (frontier Ω) := h.2.2.2.2.2.2.2.1
  rcases hΓ with hfI | hmaps
  · rw [(isAdmissibleCurvatureTypeI_iff.mp hfI).2]
    exact (contDiff_normalizedMeanCurvatureFun (n - 1) (k := (0 : ℕ))).continuous.comp_continuousOn
      hκ
  · rcases isAdmissibleCurvatureFun_iff.mp hf with hfI | hfII
    · rw [(isAdmissibleCurvatureTypeI_iff.mp hfI).2]
      exact (contDiff_normalizedMeanCurvatureFun (n - 1)
        (k := (0 : ℕ))).continuous.comp_continuousOn hκ
    · exact (isAdmissibleCurvatureTypeII_iff.mp hfII).2.2.2.2.2.2.1.comp hκ
        fun p hp ↦ subset_closure (hmaps p hp)

/-- Under the hypotheses of `HasSpaceFormPrincipalCurvatures.continuousOn_comp_frontier`, the
boundary curvature image `(fun p ↦ f (κ p)) '' frontier Ω` is bounded above. -/
theorem HasSpaceFormPrincipalCurvatures.bddAbove_image_frontier {k : SpaceFormKind} {n : ℕ}
    {Ω : Set (SpaceForm k n)} {N : SpaceForm k n → SpaceFormAmbient k n}
    {κ : SpaceForm k n → EuclideanSpace ℝ (Fin (n - 1))}
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (h : HasSpaceFormPrincipalCurvatures k n Ω N κ) (hf : IsAdmissibleCurvatureFun (n - 1) f)
    (hΓ : IsAdmissibleCurvatureTypeI (n - 1) f ∨
      ∀ p ∈ frontier Ω, κ p ∈ gardingPositiveComponent (n - 1) f) :
    BddAbove ((fun p ↦ f (κ p)) '' frontier Ω) :=
  (h.isCompact_frontier.image_of_continuousOn (h.continuousOn_comp_frontier hf hΓ)).bddAbove

/-- Under the hypotheses of `HasSpaceFormPrincipalCurvatures.continuousOn_comp_frontier`, the
boundary curvature image `(fun p ↦ f (κ p)) '' frontier Ω` is bounded below. -/
theorem HasSpaceFormPrincipalCurvatures.bddBelow_image_frontier {k : SpaceFormKind} {n : ℕ}
    {Ω : Set (SpaceForm k n)} {N : SpaceForm k n → SpaceFormAmbient k n}
    {κ : SpaceForm k n → EuclideanSpace ℝ (Fin (n - 1))}
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (h : HasSpaceFormPrincipalCurvatures k n Ω N κ) (hf : IsAdmissibleCurvatureFun (n - 1) f)
    (hΓ : IsAdmissibleCurvatureTypeI (n - 1) f ∨
      ∀ p ∈ frontier Ω, κ p ∈ gardingPositiveComponent (n - 1) f) :
    BddBelow ((fun p ↦ f (κ p)) '' frontier Ω) :=
  (h.isCompact_frontier.image_of_continuousOn (h.continuousOn_comp_frontier hf hΓ)).bddBelow

end HypersurfaceRigidity
