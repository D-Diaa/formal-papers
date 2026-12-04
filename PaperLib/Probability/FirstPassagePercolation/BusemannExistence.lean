module

public import PaperLib.Probability.FirstPassagePercolation.Basic
import PaperLib.Meta.Megatheorem
import Mathlib.Tactic.Push

/-!
# Damron–Hanson Exposed-Facet Busemann Geodesic Theorem, Base Cases, and Sharpness

Standard Lean axioms deterministic $\ell^1$ planar base cases, hypothesis-sharpness counterexamples,
and the
canonical Damron–Hanson (2014) exposed-facet Busemann geodesic existence theorem on the planar
nearest-neighbor integer lattice `SimpleGraph.intLatticeGraph 2`, together with
`@[megatheorem_corollary]` isomorphism-transport and multi-facet non-coalescence corollaries.

## Main declarations

* `ProbabilityTheory.planeL1Norm`, `ProbabilityTheory.planeFirstQuadFunctional`,
  `ProbabilityTheory.planeFirstQuadFacet`, `ProbabilityTheory.staircaseIntRay`,
  `ProbabilityTheory.eastIntRay`: deterministic planar $\ell^1$ limit-shape data, the first-quadrant
  staircase geodesic ray, and the eastward corner geodesic ray.
* `ProbabilityTheory.fppDist_intLatticeTwo_const_one`,
  `ProbabilityTheory.hasFppTimeConstant_intLatticeTwo_const_one`,
  `ProbabilityTheory.isFppExposedFacet_planeL1Norm_firstQuad`,
  `ProbabilityTheory.isFppRayGeodesic_const_one_staircaseIntRay`,
  `ProbabilityTheory.fppRayDir_staircaseIntRay`,
  `ProbabilityTheory.hasFppLinearBusemann_const_one_staircaseIntRay`: unmarked base-case (under
  standard Lean axioms)
  theorems verifying the exposed-facet Busemann geodesic conclusion on unit-weight $\mathbb{Z}^2$.
* `ProbabilityTheory.not_hasFppLinearBusemann_const_one_eastIntRay`,
  `ProbabilityTheory.not_isFppExposedFacet_planeL1Norm_eastCorner`,
  `ProbabilityTheory.not_hasFppUniqueSimplePathTimes_intLatticeTwo_const_one`: unmarked standard
  Lean axioms
  hypothesis-sharpness counterexamples showing that corner-directed rays fail linear Busemann
  asymptotics (`B(0, x) = x₀ - |x₁|`) and single-point corner intersections fail
  `IsFppExposedFacet`.
* `ProbabilityTheory.damron_hanson_facet_busemann_geodesic`: canonical `megatheorem` formalizing
  Damron and Hanson (*Comm. Math. Phys.* 325 (2014), 917–963, Theorem 1.11, Theorem 4.3,
  Corollary 4.7, and Proposition 5.1).
* `ProbabilityTheory.damron_hanson_facet_busemann_geodesic_of_iso`,
  `ProbabilityTheory.ae_exists_noncoalescing_facet_busemann_geodesics`: `@[megatheorem_corollary]`
  consequences transporting the theorem across additive graph isomorphisms and producing distinct,
  non-coalescing semi-infinite geodesics from distinct exposed facets.
-/

@[expose] public section

open Combinatorics.Grid Filter MeasureTheory PaperLib.ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Planar $\ell^1$ Base Case and Staircase Busemann Geodesic (under standard Lean axioms)-/

section PlanarL1BaseCase

/-- Planar $\ell^1$ norm $\mu_1(v) = |v_0| + |v_1|$ on `EuclideanSpace ℝ (Fin 2)`. -/
def planeL1Norm (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |v 0| + |v 1|

lemma planeL1Norm_def (v : EuclideanSpace ℝ (Fin 2)) : planeL1Norm v = |v 0| + |v 1| := rfl

@[simp]
lemma planeL1Norm_zero : planeL1Norm 0 = 0 := by simp [planeL1Norm_def]

/-- Supporting linear functional $\rho_{++}(v) = v_0 + v_1$ of the first-quadrant $\ell^1$ facet. -/
noncomputable def planeFirstQuadFunctional : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun v := v 0 + v 1
  map_add' u v := by simp only [PiLp.add_apply]; ring
  map_smul' c v := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =]
lemma planeFirstQuadFunctional_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planeFirstQuadFunctional v = v 0 + v 1 := rfl

/-- Supporting linear functional $\rho_E(v) = v_0$ meeting the $\ell^1$ unit ball at the single
eastward corner $(1, 0)$. -/
noncomputable def planeEastFunctional : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
lemma planeEastFunctional_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planeEastFunctional v = v 0 := rfl

/-- First-quadrant flat facet
$F_{++} = \{v \in \mathbb{R}^2 : v_0 \ge 0,\ v_1 \ge 0,\ v_0 + v_1 = 1\}$
of the planar $\ell^1$ limit shape. -/
def planeFirstQuadFacet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 = 1}

@[simp, grind =]
lemma mem_planeFirstQuadFacet_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ planeFirstQuadFacet ↔ 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 = 1 := Iff.rfl

private lemma cast_natAbs_eq_abs_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private lemma intL1Dist_two_cast (x y : Fin 2 → ℤ) :
    (intL1Dist x y : ℝ) = |(x 0 : ℝ) - (y 0 : ℝ)| + |(x 1 : ℝ) - (y 1 : ℝ)| := by
  rw [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two, Nat.cast_add, cast_natAbs_eq_abs_real,
    cast_natAbs_eq_abs_real]
  simp [Pi.sub_apply]

/-- On `SimpleGraph.intLatticeGraph d` with unit edge weights `τ ≡ 1`, the FPP distance equals the
combinatorial $\ell^1$ lattice distance `intL1Dist`. -/
theorem fppDist_intLatticeGraph_const_one (d : ℕ) (x y : Fin d → ℤ) :
    fppDist (SimpleGraph.intLatticeGraph d) (fun _ _ ↦ (1 : ℝ)) x y = (intL1Dist x y : ℝ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_length_eq_intL1Dist x y
    calc fppDist (SimpleGraph.intLatticeGraph d) (fun _ _ ↦ (1 : ℝ)) x y
        ≤ fppWalkTime (fun _ _ ↦ (1 : ℝ)) p :=
          fppDist_le_fppWalkTime (fun _ _ _ ↦ zero_le_one) p
      _ = (intL1Dist x y : ℝ) := by rw [fppWalkTime_const, one_mul, hp]
  · rw [fppDist_def]
    refine le_csInf (let ⟨p, _⟩ := SimpleGraph.exists_walk_length_eq_intL1Dist x y
      ⟨fppWalkTime (fun _ _ ↦ (1 : ℝ)) p, p, rfl⟩) fun t ⟨p, hp⟩ ↦ ?_
    rw [← hp, fppWalkTime_const, one_mul]
    exact_mod_cast SimpleGraph.intL1Dist_le_walk_length p

/-- Specialization of `fppDist_intLatticeGraph_const_one` to dimension `d = 2`. -/
theorem fppDist_intLatticeTwo_const_one (x y : Fin 2 → ℤ) :
    fppDist (SimpleGraph.intLatticeGraph 2) (fun _ _ ↦ (1 : ℝ)) x y = (intL1Dist x y : ℝ) :=
  fppDist_intLatticeGraph_const_one 2 x y

/-- Unit-weight FPP on $\mathbb{Z}^2$ has deterministic time constant `planeL1Norm`. -/
theorem hasFppTimeConstant_intLatticeTwo_const_one :
    HasFppTimeConstant (SimpleGraph.intLatticeGraph 2) intPlane (fun _ _ ↦ (1 : ℝ))
      planeL1Norm := fun x ↦ by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [fppDist_intLatticeTwo_const_one, intL1Dist_two_cast]
  simp only [Pi.zero_apply, Int.cast_zero, zero_sub, abs_neg, Pi.smul_apply, zsmul_eq_mul,
    Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hn0, planeL1Norm_def, intPlane_apply]
  rw [← mul_add, mul_div_cancel_left₀ _ hn0.ne']

/-- `planeL1Norm` satisfies the FPP seminorm axioms `IsFppSeminorm`. -/
theorem isFppNorm_planeL1Norm : IsFppSeminorm planeL1Norm := by
  refine ⟨?_, fun c v ↦ ?_, fun u v ↦ ?_⟩
  · exact (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).add
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  · simp only [planeL1Norm_def, PiLp.smul_apply, smul_eq_mul, abs_mul]
    ring
  · simp only [planeL1Norm_def, PiLp.add_apply]
    linarith [abs_add_le (u 0) (v 0), abs_add_le (u 1) (v 1)]

/-- `planeL1Norm` is strictly positive away from the origin. -/
theorem hasFppPositiveTimeConstant_planeL1Norm : HasFppPositiveTimeConstant planeL1Norm := by
  intro v hv
  rw [planeL1Norm_def]
  by_contra hle
  push Not at hle
  apply hv
  ext i; fin_cases i
  · change v 0 = 0
    exact abs_eq_zero.mp (by linarith [abs_nonneg (v 0), abs_nonneg (v 1)])
  · change v 1 = 0
    exact abs_eq_zero.mp (by linarith [abs_nonneg (v 0), abs_nonneg (v 1)])

/-- `planeFirstQuadFacet` is an exposed flat facet of the planar $\ell^1$ limit shape supported by
`planeFirstQuadFunctional`. -/
theorem isFppExposedFacet_planeL1Norm_firstQuad :
    IsFppExposedFacet planeL1Norm planeFirstQuadFunctional planeFirstQuadFacet := by
  refine ⟨?_, fun v hv ↦ ?_, ?_⟩
  · ext v
    simp only [mem_planeFirstQuadFacet_iff, Set.mem_ofPred_eq, mem_fppLimitShape_iff,
      planeL1Norm_def, planeFirstQuadFunctional_apply]
    constructor
    · rintro ⟨h0, h1, hsum⟩
      rw [abs_of_nonneg h0, abs_of_nonneg h1]
      exact ⟨hsum.le, hsum⟩
    · rintro ⟨hle, hsum⟩
      have h0 : 0 ≤ v 0 := by linarith [le_abs_self (v 0), neg_le_abs (v 0), le_abs_self (v 1)]
      have h1 : 0 ≤ v 1 := by linarith [le_abs_self (v 0), le_abs_self (v 1), neg_le_abs (v 1)]
      exact ⟨h0, h1, hsum⟩
  · rw [mem_fppLimitShape_iff, planeL1Norm_def] at hv
    rw [planeFirstQuadFunctional_apply]
    linarith [le_abs_self (v 0), le_abs_self (v 1)]
  · refine ⟨fppPlanePt 1 0, by simp, fppPlanePt 0 1, by simp, fun h ↦ ?_⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at this

/-- Vertex sequence of the first-quadrant staircase ray on $\mathbb{Z}^2$:
`n ↦ ![(n + 1) / 2, n / 2]`, alternating eastward and northward unit steps. -/
def staircaseIntSeq (n : ℕ) : Fin 2 → ℤ :=
  ![((n + 1) / 2 : ℕ), (n / 2 : ℕ)]

@[simp]
lemma staircaseIntSeq_zero_coord (n : ℕ) : staircaseIntSeq n 0 = ((n + 1) / 2 : ℕ) := rfl

@[simp]
lemma staircaseIntSeq_one_coord (n : ℕ) : staircaseIntSeq n 1 = (n / 2 : ℕ) := rfl

@[simp]
lemma staircaseIntSeq_at_zero : staircaseIntSeq 0 = 0 := by
  ext i; fin_cases i <;> rfl

private lemma intL1Norm_staircaseIntSeq (n : ℕ) : intL1Norm (staircaseIntSeq n) = n := by
  rw [intL1Norm_def, Fin.sum_univ_two, staircaseIntSeq_zero_coord, staircaseIntSeq_one_coord,
    Int.natAbs_natCast, Int.natAbs_natCast]
  omega

lemma isRay_staircaseIntSeq :
    (SimpleGraph.intLatticeGraph 2).IsRay staircaseIntSeq := by
  refine ⟨fun a b hab ↦ ?_, fun n ↦ ?_⟩
  · have := congrArg intL1Norm hab
    rwa [intL1Norm_staircaseIntSeq, intL1Norm_staircaseIntSeq] at this
  · rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def, intL1Norm_def,
      Fin.sum_univ_two]
    simp only [Pi.sub_apply, staircaseIntSeq_zero_coord, staircaseIntSeq_one_coord]
    have h0 : (((n + 1) / 2 : ℕ) : ℤ) - (((n + 1 + 1) / 2 : ℕ) : ℤ) =
        -((((n + 2) / 2 - (n + 1) / 2 : ℕ) : ℤ)) := by omega
    have h1 : ((n / 2 : ℕ) : ℤ) - (((n + 1) / 2 : ℕ) : ℤ) =
        -((((n + 1) / 2 - n / 2 : ℕ) : ℤ)) := by omega
    rw [h0, h1, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
    omega

/-- The first-quadrant staircase ray `n ↦ ![(n + 1) / 2, n / 2]` on `SimpleGraph.intLatticeGraph 2`.
-/
def staircaseIntRay : (SimpleGraph.intLatticeGraph 2).Ray :=
  ⟨staircaseIntSeq, isRay_staircaseIntSeq⟩

@[simp, grind =]
lemma staircaseIntRay_val (n : ℕ) : staircaseIntRay.1 n = staircaseIntSeq n := rfl

/-- The first-quadrant staircase ray starts at the origin. -/
lemma staircaseIntRay_zero : staircaseIntRay.1 0 = 0 := staircaseIntSeq_at_zero

private lemma fppRaySegment_length_aux {V : Type*} {G : SimpleGraph V} (Γ : G.Ray) :
    ∀ (k a b : ℕ) (h : a ≤ b), b - a = k → (fppRaySegment Γ a b h).length = k := by
  intro k
  induction k with
  | zero =>
    intro a b h hk
    have hab : a = b := by omega
    subst hab
    simp
  | succ k ih =>
    intro a b h hk
    have hlt : a < b := by omega
    rw [fppRaySegment_succ_left _ hlt, SimpleGraph.Walk.length_cons, ih (a + 1) b hlt (by omega)]

private lemma fppRaySegment_length {V : Type*} {G : SimpleGraph V} (Γ : G.Ray)
    (a b : ℕ) (h : a ≤ b) : (fppRaySegment Γ a b h).length = b - a :=
  fppRaySegment_length_aux Γ (b - a) a b h rfl

/-- Under unit edge weights on $\mathbb{Z}^2$, `staircaseIntRay` is a semi-infinite FPP geodesic. -/
theorem isFppRayGeodesic_const_one_staircaseIntRay :
    IsFppRayGeodesic (fun _ _ ↦ (1 : ℝ)) staircaseIntRay := fun a b h ↦ by
  rw [isFppGeodesic_iff, fppWalkTime_const, one_mul, fppRaySegment_length,
    fppDist_intLatticeTwo_const_one, staircaseIntRay_val, staircaseIntRay_val,
    intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
  simp only [Pi.sub_apply, staircaseIntSeq_zero_coord, staircaseIntSeq_one_coord]
  have h0 : ((a + 1) / 2 : ℕ) ≤ (b + 1) / 2 := by omega
  have h1 : a / 2 ≤ b / 2 := by omega
  have hz0 : (((a + 1) / 2 : ℕ) : ℤ) - (((b + 1) / 2 : ℕ) : ℤ) =
      -((((b + 1) / 2 - (a + 1) / 2 : ℕ) : ℤ)) := by omega
  have hz1 : ((a / 2 : ℕ) : ℤ) - ((b / 2 : ℕ) : ℤ) = -(((b / 2 - a / 2 : ℕ) : ℤ)) := by omega
  rw [hz0, hz1, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
  exact_mod_cast (by omega : b - a = (b + 1) / 2 - (a + 1) / 2 + (b / 2 - a / 2))

/-- The asymptotic direction of `staircaseIntRay` is the diagonal unit vector
$(\sqrt{2})^{-1}(1, 1)$, which lies in the radial projection of `planeFirstQuadFacet`. -/
theorem fppRayDir_staircaseIntRay :
    fppRayDir intPlane staircaseIntRay =
        {(Real.sqrt 2)⁻¹ • fppPlanePt 1 1} ∧
      fppRayDir intPlane staircaseIntRay ⊆
        {u | ∃ v ∈ planeFirstQuadFacet, u = (‖v‖)⁻¹ • v} := by
  have hlim : Tendsto (fun n : ℕ ↦ fppNormalize intPlane (staircaseIntRay.1 n)) atTop
      (nhds ((Real.sqrt 2)⁻¹ • fppPlanePt 1 1)) := by
    let g : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun n ↦ fppPlanePt ((((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ)) (((n / 2 : ℕ) : ℝ) / (n : ℝ))
    have hcoord0 : Tendsto (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ) - (1 / 2 : ℝ))
        atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hq : 2 * ((n + 1) / 2) = n ∨ 2 * ((n + 1) / 2) = n + 1 := by omega
      rw [Real.norm_eq_abs, Function.comp_apply, show (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ) - 1 / 2 =
        (2 * (((n + 1) / 2 : ℕ) : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) by field_simp [hn0.ne'],
        abs_div, abs_of_pos (by linarith : 0 < 2 * (n : ℝ))]
      rcases hq with hq | hq
      · have hqR : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hq
        rw [hqR, sub_self, abs_zero, zero_div]; positivity
      · have hqR : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hq
        rw [hqR, add_sub_cancel_left, abs_one, one_div]
        exact inv_anti₀ hn0 (by linarith)
    have hcoord1 : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ) - (1 / 2 : ℝ))
        atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hq : 2 * (n / 2) = n ∨ 2 * (n / 2) + 1 = n := by omega
      rw [Real.norm_eq_abs, Function.comp_apply, show ((n / 2 : ℕ) : ℝ) / (n : ℝ) - 1 / 2 =
        (2 * ((n / 2 : ℕ) : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) by field_simp [hn0.ne'],
        abs_div, abs_of_pos (by linarith : 0 < 2 * (n : ℝ))]
      rcases hq with hq | hq
      · have hqR : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hq
        rw [hqR, sub_self, abs_zero, zero_div]; positivity
      · have hqR : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hq
        rw [show (2 : ℝ) * ((n / 2 : ℕ) : ℝ) - (n : ℝ) = -1 by linarith, abs_neg, abs_one, one_div]
        exact inv_anti₀ hn0 (by linarith)
    have hg : Tendsto g atTop (nhds (fppPlanePt (1 / 2) (1 / 2))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine (show Tendsto (fun n : ℕ ↦ Real.sqrt
          (((((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ) - 1 / 2) ^ 2 +
            (((n / 2 : ℕ) : ℝ) / (n : ℝ) - 1 / 2) ^ 2)) atTop (nhds 0) by
        simpa using ((hcoord0.pow 2).add (hcoord1.pow 2)).sqrt).congr fun n ↦ ?_
      rw [← fppPlanePt_eta (g n - fppPlanePt (1 / 2) (1 / 2)), norm_fppPlanePt_eq_sqrt]
      rfl
    have hnorm_half : ‖fppPlanePt (1 / 2) (1 / 2)‖ = Real.sqrt 2 / 2 := by
      rw [norm_fppPlanePt_eq_sqrt, show (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = (1 / 2) ^ 2 * 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      ring
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hgnorm : Tendsto (fun n ↦ (‖g n‖)⁻¹ • g n) atTop
        (nhds ((‖fppPlanePt (1 / 2) (1 / 2)‖)⁻¹ • fppPlanePt (1 / 2) (1 / 2))) :=
      (hg.norm.inv₀ (by rw [hnorm_half]; positivity)).smul hg
    have htarget : (‖fppPlanePt (1 / 2) (1 / 2)‖)⁻¹ • fppPlanePt (1 / 2) (1 / 2) =
        (Real.sqrt 2)⁻¹ • fppPlanePt 1 1 := by
      rw [hnorm_half]
      ext i; fin_cases i
      · change ((Real.sqrt 2 / 2)⁻¹ • fppPlanePt (1 / 2) (1 / 2)) 0 =
          ((Real.sqrt 2)⁻¹ • fppPlanePt 1 1) 0
        simp only [PiLp.smul_apply, smul_eq_mul, fppPlanePt_apply_zero]
        field_simp [hsqrt2_ne]
      · change ((Real.sqrt 2 / 2)⁻¹ • fppPlanePt (1 / 2) (1 / 2)) 1 =
          ((Real.sqrt 2)⁻¹ • fppPlanePt 1 1) 1
        simp only [PiLp.smul_apply, smul_eq_mul, fppPlanePt_apply_one]
        field_simp [hsqrt2_ne]
    rw [← htarget]
    refine hgnorm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hscale : intPlane (staircaseIntRay.1 n) = (n : ℝ) • g n := by
      ext i; fin_cases i
      · change (intPlane (staircaseIntRay.1 n)) 0 = ((n : ℝ) • g n) 0
        simp only [g, intPlane_apply, staircaseIntRay_val, staircaseIntSeq_zero_coord,
          Int.cast_natCast, PiLp.smul_apply, smul_eq_mul, fppPlanePt_apply_zero]
        field_simp [hn0.ne']
      · change (intPlane (staircaseIntRay.1 n)) 1 = ((n : ℝ) • g n) 1
        simp only [g, intPlane_apply, staircaseIntRay_val, staircaseIntSeq_one_coord,
          Int.cast_natCast, PiLp.smul_apply, smul_eq_mul, fppPlanePt_apply_one]
        field_simp [hn0.ne']
    rw [fppNormalize_def, hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hn0, mul_inv,
      smul_smul, mul_right_comm, inv_mul_cancel₀ hn0.ne', one_mul]
  have hdir := fppRayDir_eq_singleton_of_tendsto hlim
  refine ⟨hdir, ?_⟩
  rw [hdir, singleton_subset_iff]
  refine ⟨fppPlanePt (1 / 2) (1 / 2), by simp; norm_num, ?_⟩
  have hnorm_half : ‖fppPlanePt (1 / 2) (1 / 2)‖ = Real.sqrt 2 / 2 := by
    rw [norm_fppPlanePt_eq_sqrt, show (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = (1 / 2) ^ 2 * 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [hnorm_half]
  ext i; fin_cases i
  · change ((Real.sqrt 2)⁻¹ • fppPlanePt 1 1) 0 =
      ((Real.sqrt 2 / 2)⁻¹ • fppPlanePt (1 / 2) (1 / 2)) 0
    simp only [PiLp.smul_apply, smul_eq_mul, fppPlanePt_apply_zero]
    field_simp [hsqrt2_ne]
  · change ((Real.sqrt 2)⁻¹ • fppPlanePt 1 1) 1 =
      ((Real.sqrt 2 / 2)⁻¹ • fppPlanePt (1 / 2) (1 / 2)) 1
    simp only [PiLp.smul_apply, smul_eq_mul, fppPlanePt_apply_one]
    field_simp [hsqrt2_ne]

/-- Exact Busemann limit of `staircaseIntRay` under unit edge weights:
$B_{\Gamma}(x, y) = (y_0 + y_1) - (x_0 + x_1)$ for all $x, y \in \mathbb{Z}^2$. -/
theorem hasFppBusemannLimit_const_one_staircaseIntRay (x y : Fin 2 → ℤ) :
    HasFppBusemannLimit (SimpleGraph.intLatticeGraph 2) (fun _ _ ↦ (1 : ℝ)) staircaseIntRay x y
      ((y 0 + y 1 : ℝ) - (x 0 + x 1 : ℝ)) := by
  rw [hasFppBusemannLimit_iff]
  refine tendsto_const_nhds.congr' ?_
  let M : ℕ := 2 * max (max (x 0).natAbs (x 1).natAbs) (max (y 0).natAbs (y 1).natAbs) + 2
  filter_upwards [eventually_ge_atTop M] with n hn
  have hx0 : x 0 ≤ ((n + 1) / 2 : ℕ) := by
    have : (x 0).natAbs ≤ max (max (x 0).natAbs (x 1).natAbs) (max (y 0).natAbs (y 1).natAbs) :=
      (le_max_left _ _).trans (le_max_left _ _)
    omega
  have hx1 : x 1 ≤ (n / 2 : ℕ) := by
    have : (x 1).natAbs ≤ max (max (x 0).natAbs (x 1).natAbs) (max (y 0).natAbs (y 1).natAbs) :=
      (le_max_right _ _).trans (le_max_left _ _)
    omega
  have hy0 : y 0 ≤ ((n + 1) / 2 : ℕ) := by
    have : (y 0).natAbs ≤ max (max (x 0).natAbs (x 1).natAbs) (max (y 0).natAbs (y 1).natAbs) :=
      (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hy1 : y 1 ≤ (n / 2 : ℕ) := by
    have : (y 1).natAbs ≤ max (max (x 0).natAbs (x 1).natAbs) (max (y 0).natAbs (y 1).natAbs) :=
      (le_max_right _ _).trans (le_max_right _ _)
    omega
  rw [fppDist_intLatticeTwo_const_one, fppDist_intLatticeTwo_const_one,
    intL1Dist_two_cast, intL1Dist_two_cast, staircaseIntRay_val,
    staircaseIntSeq_zero_coord, staircaseIntSeq_one_coord, Int.cast_natCast, Int.cast_natCast]
  have hx0R : (x 0 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by
    simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hx0
  have hx1R : (x 1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
    simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hx1
  have hy0R : (y 0 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by
    simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hy0
  have hy1R : (y 1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
    simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hy1
  rw [abs_of_nonpos (sub_nonpos.mpr hx0R), abs_of_nonpos (sub_nonpos.mpr hx1R),
    abs_of_nonpos (sub_nonpos.mpr hy0R), abs_of_nonpos (sub_nonpos.mpr hy1R)]
  ring

/-- `staircaseIntRay` has linear Busemann functional `planeFirstQuadFunctional` (with zero error
on all of $\mathbb{Z}^2$). -/
theorem hasFppLinearBusemann_const_one_staircaseIntRay :
    HasFppLinearBusemann (SimpleGraph.intLatticeGraph 2) intPlane (fun _ _ ↦ (1 : ℝ))
      staircaseIntRay planeFirstQuadFunctional := by
  refine ⟨fun x y ↦ ⟨_, hasFppBusemannLimit_const_one_staircaseIntRay x y⟩, fun ε hε ↦ ⟨0, ?_⟩⟩
  intro x _
  rw [(hasFppBusemannLimit_const_one_staircaseIntRay 0 x).fppBusemann_eq]
  simp only [Pi.zero_apply, Int.cast_zero, add_zero, sub_zero, planeFirstQuadFunctional_apply,
    intPlane_apply, sub_self, abs_zero]
  exact mul_nonneg hε.le (norm_nonneg _)

end PlanarL1BaseCase

/-! ### 2. Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

/-- Vertex sequence `n ↦ ![n, 0]` of the eastward coordinate ray on $\mathbb{Z}^2$. -/
def eastIntSeq (n : ℕ) : Fin 2 → ℤ := ![(n : ℤ), 0]

@[simp]
lemma eastIntSeq_zero_coord (n : ℕ) : eastIntSeq n 0 = (n : ℤ) := rfl

@[simp]
lemma eastIntSeq_one_coord (n : ℕ) : eastIntSeq n 1 = 0 := rfl

lemma isRay_eastIntSeq : (SimpleGraph.intLatticeGraph 2).IsRay eastIntSeq := by
  refine ⟨fun a b h ↦ ?_, fun n ↦ ?_⟩
  · exact Int.ofNat.inj (congrFun h 0)
  · rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def, intL1Norm_def,
      Fin.sum_univ_two]
    simp [Pi.sub_apply]

/-- The eastward coordinate ray `n ↦ ![n, 0]` directed toward the exposed corner `(1, 0)` of the
$\ell^1$ limit shape. -/
def eastIntRay : (SimpleGraph.intLatticeGraph 2).Ray := ⟨eastIntSeq, isRay_eastIntSeq⟩

@[simp, grind =]
lemma eastIntRay_val (n : ℕ) : eastIntRay.1 n = eastIntSeq n := rfl

/-- Under unit weights on $\mathbb{Z}^2$, `eastIntRay` is a semi-infinite FPP geodesic. -/
theorem isFppRayGeodesic_const_one_eastIntRay :
    IsFppRayGeodesic (fun _ _ ↦ (1 : ℝ)) eastIntRay := fun a b h ↦ by
  rw [isFppGeodesic_iff, fppWalkTime_const, one_mul, fppRaySegment_length,
    fppDist_intLatticeTwo_const_one, eastIntRay_val, eastIntRay_val, intL1Dist_two_cast]
  simp only [eastIntSeq_zero_coord, eastIntSeq_one_coord, Int.cast_natCast, Int.cast_zero,
    sub_zero, abs_zero, add_zero]
  have hab : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr h
  rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, Nat.cast_sub h]

/-- Exact nonlinear Busemann limit of `eastIntRay` under unit weights:
$B_{\Gamma_E}(x, y) = (y_0 - x_0) + (|x_1| - |y_1|)$, hence $B_{\Gamma_E}(0, x) = x_0 - |x_1|$. -/
theorem hasFppBusemannLimit_const_one_eastIntRay (x y : Fin 2 → ℤ) :
    HasFppBusemannLimit (SimpleGraph.intLatticeGraph 2) (fun _ _ ↦ (1 : ℝ)) eastIntRay x y
      (((y 0 : ℝ) - (x 0 : ℝ)) + (|(x 1 : ℝ)| - |(y 1 : ℝ)|)) := by
  rw [hasFppBusemannLimit_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max (x 0).natAbs (y 0).natAbs)] with n hn
  have hx0 : (x 0 : ℝ) ≤ (n : ℝ) := by
    have : x 0 ≤ (n : ℤ) := by omega
    exact_mod_cast this
  have hy0 : (y 0 : ℝ) ≤ (n : ℝ) := by
    have : y 0 ≤ (n : ℤ) := by omega
    exact_mod_cast this
  rw [fppDist_intLatticeTwo_const_one, fppDist_intLatticeTwo_const_one, intL1Dist_two_cast,
    intL1Dist_two_cast, eastIntRay_val, eastIntSeq_zero_coord, eastIntSeq_one_coord,
    Int.cast_natCast, Int.cast_zero, sub_zero, sub_zero,
    abs_of_nonpos (sub_nonpos.mpr hx0), abs_of_nonpos (sub_nonpos.mpr hy0)]
  ring

/-- **Sharpness of the flat-facet hypothesis (nonlinear Busemann function at a corner)**:
although `eastIntRay` is a semi-infinite geodesic on unit-weight $\mathbb{Z}^2$ whose Busemann
limits exist everywhere, `HasFppLinearBusemann` fails for every linear functional
$\rho : \mathbb{R}^2 \to \mathbb{R}$ because $B_{\Gamma_E}(0, x) = x_0 - |x_1|$ is nonlinear along
the vertical axis. -/
theorem not_hasFppLinearBusemann_const_one_eastIntRay
    (ρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) :
    ¬ HasFppLinearBusemann (SimpleGraph.intLatticeGraph 2) intPlane (fun _ _ ↦ (1 : ℝ))
      eastIntRay ρ := fun hlin ↦ by
  rcases hlin.2 (1 / 2) (by norm_num) with ⟨R, hR⟩
  obtain ⟨m : ℕ, hm⟩ := exists_nat_gt (max R 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right R 1) hm)
  have hmR : R ≤ (m : ℝ) := (lt_of_le_of_lt (le_max_left R 1) hm).le
  let xPos : Fin 2 → ℤ := ![0, (m : ℤ)]
  let xNeg : Fin 2 → ℤ := ![0, -(m : ℤ)]
  have hnormPos : ‖intPlane xPos‖ = (m : ℝ) := by
    rw [norm_intPlane_eq_sqrt]
    simp [xPos, Real.sqrt_sq hm_pos.le]
  have hnormNeg : ‖intPlane xNeg‖ = (m : ℝ) := by
    rw [norm_intPlane_eq_sqrt]
    simp [xNeg, Real.sqrt_sq hm_pos.le]
  have hbusPos : fppBusemann (SimpleGraph.intLatticeGraph 2) (fun _ _ ↦ (1 : ℝ))
      eastIntRay 0 xPos = -(m : ℝ) := by
    rw [(hasFppBusemannLimit_const_one_eastIntRay 0 xPos).fppBusemann_eq]
    simp [xPos, abs_of_pos hm_pos]
  have hbusNeg : fppBusemann (SimpleGraph.intLatticeGraph 2) (fun _ _ ↦ (1 : ℝ))
      eastIntRay 0 xNeg = -(m : ℝ) := by
    rw [(hasFppBusemannLimit_const_one_eastIntRay 0 xNeg).fppBusemann_eq]
    simp [xNeg, abs_of_pos hm_pos]
  have hbP := hR xPos (by rwa [hnormPos])
  have hbN := hR xNeg (by rwa [hnormNeg])
  have hρNeg : ρ (intPlane xNeg) = -ρ (intPlane xPos) := by
    have hsum : intPlane xNeg = -intPlane xPos := by
      ext i; fin_cases i <;> simp [xPos, xNeg]
    rw [hsum, map_neg]
  rw [hbusPos, hnormPos] at hbP
  rw [hbusNeg, hnormNeg, hρNeg] at hbN
  linarith [abs_le.mp hbP, abs_le.mp hbN]

/-- **Sharpness of non-degeneracy in `IsFppExposedFacet`**: the supporting functional
$\rho_E(v) = v_0$ meets the $\ell^1$ limit shape only at the single corner $(1, 0)$ and therefore
does not define an exposed flat facet. -/
theorem not_isFppExposedFacet_planeL1Norm_eastCorner :
    ¬ IsFppExposedFacet planeL1Norm planeEastFunctional
      {v ∈ fppLimitShape planeL1Norm | planeEastFunctional v = 1} := by
  rintro ⟨_, _, v₁, hv₁, v₂, hv₂, hne⟩
  have hsingle (v : EuclideanSpace ℝ (Fin 2))
      (hv : v ∈ {v ∈ fppLimitShape planeL1Norm | planeEastFunctional v = 1}) :
      v = fppPlanePt 1 0 := by
    rcases hv with ⟨hle, hv0⟩
    rw [mem_fppLimitShape_iff, planeL1Norm_def] at hle
    rw [planeEastFunctional_apply] at hv0
    have hv1 : |v 1| ≤ 0 := by linarith [le_abs_self (v 0)]
    have hv1_eq : v 1 = 0 := abs_eq_zero.mp (le_antisymm hv1 (abs_nonneg _))
    ext i; fin_cases i
    · exact hv0
    · exact hv1_eq
  exact hne ((hsingle v₁ hv₁).trans (hsingle v₂ hv₂).symm)

/-- **Failure of simple-path passage-time distinctness under constant unit weights**:
`SimpleGraph.intLatticeGraph 2` with constant weight `1` admits two distinct two-step simple paths
from `0` to `![1, 1]` of equal passage time `2`. -/
theorem not_hasFppUniqueSimplePathTimes_intLatticeTwo_const_one :
    ¬ HasFppUniqueSimplePathTimes (SimpleGraph.intLatticeGraph 2) (fun _ _ ↦ (1 : ℝ)) := by
  intro huniq
  let z00 : Fin 2 → ℤ := ![0, 0]
  let z10 : Fin 2 → ℤ := ![1, 0]
  let z01 : Fin 2 → ℤ := ![0, 1]
  let z11 : Fin 2 → ℤ := ![1, 1]
  have hadj1 : (SimpleGraph.intLatticeGraph 2).Adj z00 z10 := by
    rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def, intL1Norm_def,
      Fin.sum_univ_two]; decide
  have hadj2 : (SimpleGraph.intLatticeGraph 2).Adj z10 z11 := by
    rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def, intL1Norm_def,
      Fin.sum_univ_two]; decide
  have hadj3 : (SimpleGraph.intLatticeGraph 2).Adj z00 z01 := by
    rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def, intL1Norm_def,
      Fin.sum_univ_two]; decide
  have hadj4 : (SimpleGraph.intLatticeGraph 2).Adj z01 z11 := by
    rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def, intL1Norm_def,
      Fin.sum_univ_two]; decide
  let p₁ : (SimpleGraph.intLatticeGraph 2).Walk z00 z11 := .cons hadj1 (.cons hadj2 .nil)
  let p₂ : (SimpleGraph.intLatticeGraph 2).Walk z00 z11 := .cons hadj3 (.cons hadj4 .nil)
  have hp₁ : p₁.IsPath := by
    simp only [p₁, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil,
      SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, true_and]
    simp [z00, z10, z11]
  have hp₂ : p₂.IsPath := by
    simp only [p₂, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil,
      SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, true_and]
    simp [z00, z01, z11]
  have hne : {e : Sym2 (Fin 2 → ℤ) | e ∈ p₁.edges} ≠ {e : Sym2 (Fin 2 → ℤ) | e ∈ p₂.edges} := by
    intro heq
    have hm : s(z00, z10) ∈ ({e : Sym2 (Fin 2 → ℤ) | e ∈ p₂.edges}) :=
      heq ▸ List.mem_cons_self
    simp only [Set.mem_ofPred_eq, p₂, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at hm
    rcases hm with (⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩) <;>
      exact absurd (congrFun h 1) (by decide)
  exact huniq p₁ p₂ hp₁ hp₂ hne (by simp [p₁, p₂])

end SharpnessCounterexamples

/-! ### 3. Damron–Hanson Exposed-Facet Busemann Geodesic Megatheorem and Corollaries -/

section DamronHansonMegatheorem

/-- **Damron–Hanson Exposed-Facet Busemann Geodesic Theorem** (Michael Damron and Jack Hanson,
*Busemann functions and infinite geodesics in two-dimensional first-passage percolation*,
*Comm. Math. Phys.* 325 (2014), no. 3, 917–963, Theorem 1.11, Theorem 4.3, Corollary 4.7,
and Proposition 5.1):
on the planar nearest-neighbor integer lattice `SimpleGraph.intLatticeGraph 2`, let `τ` be a
measurable, almost surely nonnegative and undirected random edge-weight assignment on a probability
space `(Ω, P)` satisfying translation ergodicity, shift equivariance, and a finite
$(2 + \varepsilon)$-moment (`IsFppErgodicFiniteMoment`), lattice-symmetry invariance and
equivariance, almost-sure distinctness of simple-path passage times, upward finite energy, and a
strictly positive time constant (`IsFppSymmetricFiniteEnergy`), and almost-sure asymptotic time
constant `μ` (`HasFppTimeConstant`) where `μ` is an FPP seminorm (`IsFppSeminorm`). Then for every
exposed non-degenerate flat facet `F` of the limit shape `fppLimitShape μ` with supporting linear
functional `ρ` (`IsFppExposedFacet μ ρ F`), almost surely there exists a semi-infinite geodesic ray
`Γ` starting at the origin whose asymptotic direction set `fppRayDir intPlane Γ` is contained in the
radial projection of `F` and whose Busemann function is asymptotically linear to `ρ`
(`HasFppLinearBusemann`). -/
megatheorem damron_hanson_facet_busemann_geodesic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {shift : (Fin 2 → ℤ) → Ω → Ω}
    {sym : (SimpleGraph.intLatticeGraph 2 ≃g SimpleGraph.intLatticeGraph 2) → Ω → Ω}
    {τ : Ω → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hmeas : ∀ x y : Fin 2 → ℤ, Measurable fun ω ↦ τ ω x y)
    (hτ : ∀ᵐ ω ∂P, ∀ ⦃x y : Fin 2 → ℤ⦄, (SimpleGraph.intLatticeGraph 2).Adj x y →
      0 ≤ τ ω x y ∧ τ ω x y = τ ω y x)
    (herg : IsFppErgodicFiniteMoment P shift (SimpleGraph.intLatticeGraph 2) τ 2)
    (hsym : IsFppSymmetricFiniteEnergy P (SimpleGraph.intLatticeGraph 2) sym τ μ)
    (htc : ∀ᵐ ω ∂P, HasFppTimeConstant (SimpleGraph.intLatticeGraph 2) intPlane (τ ω) μ)
    (hnorm : IsFppSeminorm μ)
    (hfacet : IsFppExposedFacet μ ρ F) :
    ∀ᵐ ω ∂P, ∃ Γ : (SimpleGraph.intLatticeGraph 2).Ray,
      Γ.1 0 = 0 ∧
      IsFppRayGeodesic (τ ω) Γ ∧
      fppRayDir intPlane Γ ⊆ {u | ∃ v ∈ F, u = (‖v‖)⁻¹ • v} ∧
      HasFppLinearBusemann (SimpleGraph.intLatticeGraph 2) intPlane (τ ω) Γ ρ

/-- Transport of `damron_hanson_facet_busemann_geodesic` along any additive graph isomorphism
`e : SimpleGraph.intLatticeGraph 2 ≃g G` compatible with `emb : V →+ EuclideanSpace ℝ (Fin 2)`. -/
@[megatheorem_corollary]
theorem damron_hanson_facet_busemann_geodesic_of_iso
    {Ω V : Type*} [MeasurableSpace Ω] [AddCommGroup V] {P : Measure Ω}
    {G : SimpleGraph V} (e : SimpleGraph.intLatticeGraph 2 ≃g G)
    (hadd : ∀ x y, e (x + y) = e x + e y)
    {emb : V →+ EuclideanSpace ℝ (Fin 2)} (hemb : ∀ x, emb (e x) = intPlane x)
    {shift : V → Ω → Ω} {sym : (G ≃g G) → Ω → Ω}
    {τ : Ω → V → V → ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hmeas : ∀ x y : V, Measurable fun ω ↦ τ ω x y)
    (hτ : ∀ᵐ ω ∂P, ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ τ ω x y ∧ τ ω x y = τ ω y x)
    (herg : IsFppErgodicFiniteMoment P shift G τ 2)
    (hsym : IsFppSymmetricFiniteEnergy P G sym τ μ)
    (htc : ∀ᵐ ω ∂P, HasFppTimeConstant G emb (τ ω) μ)
    (hnorm : IsFppSeminorm μ)
    (hfacet : IsFppExposedFacet μ ρ F) :
    ∀ᵐ ω ∂P, ∃ Γ : G.Ray,
      Γ.1 0 = 0 ∧
      IsFppRayGeodesic (τ ω) Γ ∧
      fppRayDir emb Γ ⊆ {u | ∃ v ∈ F, u = (‖v‖)⁻¹ • v} ∧
      HasFppLinearBusemann G emb (τ ω) Γ ρ := by
  let eAdd : (Fin 2 → ℤ) →+ V := AddMonoidHom.mk' e hadd
  have he0 : e 0 = 0 := eAdd.map_zero
  let shift₀ : (Fin 2 → ℤ) → Ω → Ω := fun v ↦ shift (e v)
  let sym₀ : (SimpleGraph.intLatticeGraph 2 ≃g SimpleGraph.intLatticeGraph 2) → Ω → Ω :=
    fun g ↦ sym (e.symm.trans (g.trans e))
  let τ₀ : Ω → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ := fun ω x y ↦ τ ω (e x) (e y)
  have hmeas₀ : ∀ x y : Fin 2 → ℤ, Measurable fun ω ↦ τ₀ ω x y :=
    fun x y ↦ hmeas (e x) (e y)
  have hτ₀ : ∀ᵐ ω ∂P, ∀ ⦃x y : Fin 2 → ℤ⦄, (SimpleGraph.intLatticeGraph 2).Adj x y →
      0 ≤ τ₀ ω x y ∧ τ₀ ω x y = τ₀ ω y x :=
    hτ.mono fun ω hω x y hadj ↦ hω (e.map_adj_iff.mpr hadj)
  have herg₀ : IsFppErgodicFiniteMoment P shift₀ (SimpleGraph.intLatticeGraph 2) τ₀ 2 := by
    refine ⟨⟨herg.1.1, fun v ↦ herg.1.2.1 (e v), fun A hA hinv ↦ herg.1.2.2 hA fun w ↦ ?_⟩,
      fun v ω x y hadj ↦ ?_, ?_⟩
    · simpa [shift₀, e.apply_symm_apply] using hinv (e.symm w)
    · dsimp [shift₀, τ₀]
      rw [herg.2.1 (e v) ω (e.map_adj_iff.mpr hadj), ← hadd, ← hadd]
    · rcases herg.2.2 with ⟨ε, hε, hint⟩
      exact ⟨ε, hε, fun x y hadj ↦ hint (e x) (e y) (e.map_adj_iff.mpr hadj)⟩
  have hsym₀ : IsFppSymmetricFiniteEnergy P (SimpleGraph.intLatticeGraph 2) sym₀ τ₀ μ := by
    refine ⟨fun g ↦ hsym.1 _, fun g ω x y hadj ↦ ?_, ?_, ?_, hsym.2.2.2.2⟩
    · dsimp [sym₀, τ₀]
      rw [hsym.2.1 _ ω (e.map_adj_iff.mpr hadj)]
      simp
    · refine hsym.2.2.1.mono fun ω huniq x y p₁ p₂ hp₁ hp₂ hne ↦ ?_
      have hmap₁ : (p₁.map e.toHom).IsPath := hp₁.map e.injective
      have hmap₂ : (p₂.map e.toHom).IsPath := hp₂.map e.injective
      have hne_map : {ed : Sym2 V | ed ∈ (p₁.map e.toHom).edges} ≠
          {ed : Sym2 V | ed ∈ (p₂.map e.toHom).edges} := fun heq ↦ hne <| by
        ext ed
        have hext := Set.ext_iff.mp heq (ed.map e)
        simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.edges_map, RelEmbedding.coe_toRelHom,
          RelIso.coe_toRelEmbedding, List.mem_map] at hext ⊢
        have hinj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
        exact ⟨fun h ↦ let ⟨ed', hed', hm⟩ := hext.mp ⟨ed, h, rfl⟩; hinj hm ▸ hed',
          fun h ↦ let ⟨ed', hed', hm⟩ := hext.mpr ⟨ed, h, rfl⟩; hinj hm ▸ hed'⟩
      have hne_time := huniq (p₁.map e.toHom) (p₂.map e.toHom) hmap₁ hmap₂ hne_map
      rwa [fppWalkTime_map_iso e (τG := τ₀ ω) (τH := τ ω) (fun _ _ _ ↦ rfl),
        fppWalkTime_map_iso e (τG := τ₀ ω) (τH := τ ω) (fun _ _ _ ↦ rfl)] at hne_time
    · intro x y hadj t ht B hB hBpos
      refine hsym.2.2.2.1 (e x) (e y) (e.map_adj_iff.mpr hadj) t ht B ⟨hB.1, fun ω₁ ω₂ hEq ↦ ?_⟩
        hBpos
      refine hB.2 ω₁ ω₂ fun u v huv ↦ hEq (e u) (e v) fun hsym_e ↦ huv ?_
      exact Sym2.map.injective e.injective hsym_e
  have htc₀ : ∀ᵐ ω ∂P, HasFppTimeConstant (SimpleGraph.intLatticeGraph 2) intPlane (τ₀ ω) μ :=
    htc.mono fun ω hω ↦ hω.map_iso e hadd hemb (fun _ _ _ ↦ rfl)
  filter_upwards [damron_hanson_facet_busemann_geodesic hmeas₀ hτ₀ herg₀ hsym₀ htc₀ hnorm hfacet]
    with ω ⟨Γ₀, h0, hgeo, hdir, hbus⟩
  refine ⟨e.mapRay Γ₀, ?_, hgeo.map_iso e (fun _ _ _ ↦ rfl), ?_,
    hbus.map_iso e he0 hemb (fun _ _ _ ↦ rfl)⟩
  · simp [h0, he0]
  · rwa [fppRayDir_map_iso e hemb]

/-- Given two exposed facets `(ρ₁, F₁)` and `(ρ₂, F₂)` of `fppLimitShape μ` with distinct supporting
functionals `ρ₁ ≠ ρ₂`, Damron–Hanson almost surely produces two distinct, non-coalescing
semi-infinite geodesic rays starting at the origin associated to `F₁` and `F₂`. -/
@[megatheorem_corollary]
theorem ae_exists_noncoalescing_facet_busemann_geodesics
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {shift : (Fin 2 → ℤ) → Ω → Ω}
    {sym : (SimpleGraph.intLatticeGraph 2 ≃g SimpleGraph.intLatticeGraph 2) → Ω → Ω}
    {τ : Ω → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hmeas : ∀ x y : Fin 2 → ℤ, Measurable fun ω ↦ τ ω x y)
    (hτ : ∀ᵐ ω ∂P, ∀ ⦃x y : Fin 2 → ℤ⦄, (SimpleGraph.intLatticeGraph 2).Adj x y →
      0 ≤ τ ω x y ∧ τ ω x y = τ ω y x)
    (herg : IsFppErgodicFiniteMoment P shift (SimpleGraph.intLatticeGraph 2) τ 2)
    (hsym : IsFppSymmetricFiniteEnergy P (SimpleGraph.intLatticeGraph 2) sym τ μ)
    (htc : ∀ᵐ ω ∂P, HasFppTimeConstant (SimpleGraph.intLatticeGraph 2) intPlane (τ ω) μ)
    (hnorm : IsFppSeminorm μ)
    (hfacet₁ : IsFppExposedFacet μ ρ₁ F₁)
    (hfacet₂ : IsFppExposedFacet μ ρ₂ F₂)
    (hne_ρ : ρ₁ ≠ ρ₂) :
    ∀ᵐ ω ∂P, ∃ Γ₁ Γ₂ : (SimpleGraph.intLatticeGraph 2).Ray,
      Γ₁.1 0 = 0 ∧ Γ₂.1 0 = 0 ∧
      IsFppRayGeodesic (τ ω) Γ₁ ∧ IsFppRayGeodesic (τ ω) Γ₂ ∧
      fppRayDir intPlane Γ₁ ⊆ {u | ∃ v ∈ F₁, u = (‖v‖)⁻¹ • v} ∧
      fppRayDir intPlane Γ₂ ⊆ {u | ∃ v ∈ F₂, u = (‖v‖)⁻¹ • v} ∧
      HasFppLinearBusemann (SimpleGraph.intLatticeGraph 2) intPlane (τ ω) Γ₁ ρ₁ ∧
      HasFppLinearBusemann (SimpleGraph.intLatticeGraph 2) intPlane (τ ω) Γ₂ ρ₂ ∧
      Γ₁ ≠ Γ₂ ∧ ¬ FppRayCoalesce Γ₁ Γ₂ := by
  filter_upwards [damron_hanson_facet_busemann_geodesic hmeas hτ herg hsym htc hnorm hfacet₁,
    damron_hanson_facet_busemann_geodesic hmeas hτ herg hsym htc hnorm hfacet₂] with
    ω ⟨Γ₁, h0₁, hgeo₁, hdir₁, hbus₁⟩ ⟨Γ₂, h0₂, hgeo₂, hdir₂, hbus₂⟩
  exact ⟨Γ₁, Γ₂, h0₁, h0₂, hgeo₁, hgeo₂, hdir₁, hdir₂, hbus₁, hbus₂,
    ne_of_hasFppLinearBusemann_intPlane hbus₁ hbus₂ hne_ρ,
    not_fppRayCoalesce_of_hasFppLinearBusemann_intPlane hbus₁ hbus₂ hne_ρ⟩

end DamronHansonMegatheorem

end ProbabilityTheory
