/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.FrechetMetric
public import PaperLib.Analysis.Calculus.BastianiCalculus

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.UniformFilterBasis

/-!
# Graded Fréchet Spaces, Sequence Spaces $\Sigma(B)$, and Tame Fréchet Spaces

Universe-polymorphic theory of graded real Fréchet spaces, Hamilton's exponentially weighted
sequence spaces $\Sigma(B)$, tame linear maps, tame Fréchet spaces, smoothing operator families,
and Michal–Bastiani tame smooth maps on open subsets.

## Main declarations

- `TameFrechet.GradedFrechetSpace`, `TameFrechet.GradedFrechetSpace.ofBanach`,
  `TameFrechet.GradedFrechetSpace.prod`: graded real Fréchet spaces and canonical constructions.
- `TameFrechet.SigmaSpace`, `TameFrechet.sigmaSeminorm`, `TameFrechet.SigmaSpace.single`,
  `TameFrechet.SigmaSpace.coordCLM`: Hamilton's exponentially weighted sequence spaces $\Sigma(B)$.
- `TameFrechet.IsTameLinearMapOf`, `TameFrechet.IsTameLinearMap`,
  `TameFrechet.IsTameFrechetSpace`: tame linear maps and tame Fréchet spaces.
- `TameFrechet.SmoothingFamily`, `TameFrechet.sigmaSmoothing`,
  `TameFrechet.sigmaSmoothingFamily`, `TameFrechet.exists_smoothingFamily_sigmaSpace`,
  `TameFrechet.exists_smoothingFamily_of_isTameFrechetSpace`: smoothing operators on tame spaces.
- `TameFrechet.IsTameEstimateOn`, `TameFrechet.IsTameMapOn`, `TameFrechet.IsTameSmoothNatOn`,
  `TameFrechet.IsTameSmoothOn`: tame estimates, tame maps, and Michal–Bastiani tame smoothness.
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal Topology

namespace TameFrechet

universe u v

/-! ### Graded Fréchet spaces -/

section GradedFrechet

/-- A **graded Fréchet space** over `ℝ` is a real Fréchet space equipped with an increasing
sequence of seminorms `grade : ℕ → Seminorm ℝ E` generating its topology. -/
class GradedFrechetSpace (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E] extends
    IsFrechetSpace ℝ E where
  /-- The `n`-th grading seminorm on `E`. -/
  grade : ℕ → Seminorm ℝ E
  /-- Monotonicity `grade m ≤ grade n` for `m ≤ n`. -/
  monotone_grade : Monotone grade
  /-- The grading seminorms generate the topology of `E`. -/
  withSeminorms_grade : WithSeminorms grade

export GradedFrechetSpace (grade monotone_grade withSeminorms_grade)

section GradedAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]

/-- Every grading seminorm takes nonnegative values. -/
theorem grade_nonneg (n : ℕ) (x : E) : 0 ≤ grade n x := apply_nonneg (grade n) x

/-- Every grading seminorm vanishes at `0`. -/
@[simp, grind =] theorem grade_zero (n : ℕ) : grade n (0 : E) = 0 := map_zero (grade n)

/-- Triangle inequality for the `n`-th grading seminorm. -/
theorem grade_add_le (n : ℕ) (x y : E) : grade n (x + y) ≤ grade n x + grade n y :=
  map_add_le_add (grade n) x y

/-- Symmetry of the `n`-th grading seminorm under negation. -/
@[grind =] theorem grade_neg (n : ℕ) (x : E) : grade n (-x) = grade n x :=
  map_neg_eq_map (grade n) x

/-- Subadditivity for differences in the `n`-th grading seminorm. -/
theorem grade_sub_le (n : ℕ) (x y : E) : grade n (x - y) ≤ grade n x + grade n y :=
  map_sub_le_add (grade n) x y

/-- Absolute homogeneity of the `n`-th grading seminorm. -/
@[simp, grind =] theorem grade_smul (n : ℕ) (c : ℝ) (x : E) :
    grade n (c • x) = |c| * grade n x := map_smul_eq_mul (grade n) c x

/-- Monotonicity of grading seminorms: `m ≤ n` implies `grade m x ≤ grade n x`. -/
theorem grade_mono {m n : ℕ} (hmn : m ≤ n) (x : E) : grade m x ≤ grade n x :=
  monotone_grade hmn x

/-- Each grading seminorm `grade n : E → ℝ` is continuous. -/
@[fun_prop] theorem continuous_grade (n : ℕ) : Continuous (grade n : E → ℝ) :=
  (withSeminorms_grade (E := E)).continuous_seminorm n

/-- Hausdorff separation of grading seminorms: if `grade n x = 0` for all `n`, then `x = 0`. -/
theorem eq_zero_of_forall_grade_eq_zero {x : E} (hx : ∀ n : ℕ, grade n x = 0) : x = 0 := by
  have _ : T2Space E := IsFrechetSpace.t2Space ℝ (E := E)
  by_contra hne
  obtain ⟨n, hn⟩ := (withSeminorms_grade (E := E)).separating_of_T1 x hne
  exact hn (hx n)

/-- Any neighborhood `U ∈ 𝓝 (0 : E)` contains a ball `{ x | grade n x < ε }`. -/
theorem exists_grade_ball_subset {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ { x : E | grade n x < ε } ⊆ U := by
  obtain ⟨⟨s, ε⟩, hε, hs⟩ := (withSeminorms_grade (E := E)).hasBasis_zero_ball.mem_iff.mp hU
  refine ⟨s.sup id, ε, hε, fun x hx ↦ hs ?_⟩
  rw [Set.mem_ofPred_eq] at hx
  rw [Seminorm.mem_ball_zero]
  have hsup : (s.sup grade) x ≤ grade (s.sup id) x :=
    Seminorm.finset_sup_apply_le (grade_nonneg (s.sup id) x) fun i hi ↦
      grade_mono (Finset.le_sup (f := id) hi) x
  exact hsup.trans_lt hx

end GradedAPI

/-- Every real Banach space `B` carries a canonical constant grading `fun _ ↦ normSeminorm ℝ B`. -/
@[instance_reducible, expose]
noncomputable def GradedFrechetSpace.ofBanach (B : Type*) [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] : GradedFrechetSpace B where
  toIsFrechetSpace := IsFrechetSpace.of_normed
  grade := fun _ ↦ normSeminorm ℝ B
  monotone_grade := fun _ _ _ ↦ le_rfl
  withSeminorms_grade := by
    have hnorm := norm_withSeminorms ℝ B
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hnorm ⊢
    rw [hnorm]
    exact le_antisymm
      (le_iInf fun _ ↦ iInf_le (fun _ : PUnit.{1} ↦ (𝓝 (0 : ℝ)).comap (normSeminorm ℝ B))
        PUnit.unit)
      (le_iInf fun _ ↦ iInf_le (fun _ : ℕ ↦ (𝓝 (0 : ℝ)).comap (normSeminorm ℝ B)) 0)

/-- Evaluation of the constant grading on a Banach space `B`. -/
@[simp, grind =] theorem GradedFrechetSpace.ofBanach_grade (B : Type*) [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (n : ℕ) (x : B) :
    @grade B _ _ _ (GradedFrechetSpace.ofBanach B) n x = ‖x‖ := rfl

/-- Binary product grading on `E × F` given by `grade n (x, y) = grade n x + grade n y`. -/
@[instance_reducible, expose]
noncomputable def GradedFrechetSpace.prod (E F : Type*) [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] : GradedFrechetSpace (E × F) where
  toIsFrechetSpace := IsFrechetSpace.prod
  grade n := (grade (E := E) n).comp (LinearMap.fst ℝ E F) +
    (grade (E := F) n).comp (LinearMap.snd ℝ E F)
  monotone_grade := fun _ _ hmn ⟨x, y⟩ ↦ add_le_add (grade_mono hmn x) (grade_mono hmn y)
  withSeminorms_grade := by
    have _ : IsUniformAddGroup E := IsFrechetSpace.isUniformAddGroup ℝ (E := E)
    have _ : IsUniformAddGroup F := IsFrechetSpace.isUniformAddGroup ℝ (E := F)
    let r : ℕ → Seminorm ℝ (E × F) := fun n ↦
      (grade (E := E) n).comp (LinearMap.fst ℝ E F) +
        (grade (E := F) n).comp (LinearMap.snd ℝ E F)
    have hr_cont : ∀ n : ℕ, Continuous (r n) := fun n ↦
      ((continuous_grade (E := E) n).comp continuous_fst).add
        ((continuous_grade (E := F) n).comp continuous_snd)
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
    refine le_antisymm (le_iInf fun n ↦ ?_) fun W hW ↦ ?_
    · rw [← Filter.tendsto_iff_comap]; exact (hr_cont n).tendsto' 0 0 (map_zero (r n))
    · rw [nhds_prod_eq] at hW
      obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hW
      obtain ⟨n₁, ε₁, hε₁, hUsub⟩ := exists_grade_ball_subset hU
      obtain ⟨n₂, ε₂, hε₂, hVsub⟩ := exists_grade_ball_subset hV
      refine Filter.mem_of_superset (Filter.mem_iInf_of_mem (max n₁ n₂)
        ⟨Metric.ball 0 (min ε₁ ε₂), Metric.ball_mem_nhds 0 (lt_min hε₁ hε₂),
          ((r (max n₁ n₂)).ball_zero_eq_preimage_ball (r := min ε₁ ε₂)).symm.subset⟩) ?_
      rintro ⟨x, y⟩ hxy; rw [Seminorm.mem_ball_zero] at hxy
      exact hUV ⟨hUsub ((grade_mono (le_max_left n₁ n₂) x).trans_lt
        ((le_add_of_nonneg_right (grade_nonneg _ y)).trans_lt (hxy.trans_le (min_le_left _ _)))),
        hVsub ((grade_mono (le_max_right n₁ n₂) y).trans_lt
        ((le_add_of_nonneg_left (grade_nonneg _ x)).trans_lt (hxy.trans_le (min_le_right _ _))))⟩

/-- Canonical `GradedFrechetSpace` instance on binary products `E × F`. -/
noncomputable instance instGradedFrechetSpaceProd (E F : Type*) [AddCommGroup E]
    [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [GradedFrechetSpace F] : GradedFrechetSpace (E × F) :=
  GradedFrechetSpace.prod E F

/-- Evaluation of the product grading on `E × F`. -/
@[simp, grind =] theorem prod_grade {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] (n : ℕ) (p : E × F) :
    grade n p = grade n p.1 + grade n p.2 := rfl

end GradedFrechet

/-! ### Hamilton's model space $\Sigma(B)$ -/

section SigmaSpaceSection

/-- Hamilton's exponentially weighted sequence space $\Sigma(B)$ over a real Banach space `B`,
consisting of sequences `a : ℕ → B` with `∑' k : ℕ, Real.exp (n * k) * ‖a k‖ < ∞` for all
`n : ℕ`. -/
@[ext]
structure SigmaSpace (B : Type*) [NormedAddCommGroup B] where
  /-- The underlying sequence in `ℕ → B`. -/
  toFun : ℕ → B
  /-- Summability of `exp (n * k) * ‖toFun k‖` for every grading order `n : ℕ`. -/
  summable' : ∀ n : ℕ, Summable fun k : ℕ ↦ Real.exp ((n : ℝ) * k) * ‖toFun k‖

namespace SigmaSpace

variable {B : Type*} [NormedAddCommGroup B]

/-- Coercion of an element of `SigmaSpace B` to its underlying sequence `ℕ → B`. -/
instance instCoeFun : CoeFun (SigmaSpace B) (fun _ ↦ ℕ → B) := ⟨SigmaSpace.toFun⟩

/-- Definitional evaluation of a constructed `SigmaSpace B` sequence. -/
@[simp] theorem coe_mk (f : ℕ → B)
    (hf : ∀ n : ℕ, Summable fun k : ℕ ↦ Real.exp ((n : ℝ) * k) * ‖f k‖) :
    ⇑(⟨f, hf⟩ : SigmaSpace B) = f := rfl

/-- Coordinatewise extensionality for `SigmaSpace B`. -/
theorem ext_of_forall {a b : SigmaSpace B} (h : ∀ k : ℕ, a k = b k) : a = b :=
  SigmaSpace.ext (funext h)

/-- Summability of the `n`-th exponentially weighted norm series of `a : SigmaSpace B`. -/
theorem summable_norm (a : SigmaSpace B) (n : ℕ) :
    Summable fun k : ℕ ↦ Real.exp ((n : ℝ) * k) * ‖a k‖ := a.summable' n

noncomputable instance instAddCommGroup [NormedSpace ℝ B] : AddCommGroup (SigmaSpace B) where
  zero := ⟨0, fun _ ↦ by simp only [Pi.zero_apply, norm_zero, mul_zero]; exact summable_zero⟩
  add a b := ⟨a.toFun + b.toFun, fun n ↦ Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (fun k ↦ by
      rw [Pi.add_apply, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le)
    ((a.summable_norm n).add (b.summable_norm n))⟩
  neg a := ⟨-a.toFun, fun n ↦ by simpa only [Pi.neg_apply, norm_neg] using a.summable_norm n⟩
  sub a b := ⟨a.toFun - b.toFun, fun n ↦ Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (fun k ↦ by
      rw [Pi.sub_apply, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le)
    ((a.summable_norm n).add (b.summable_norm n))⟩
  nsmul m a := ⟨m • a.toFun, fun n ↦ by
    have hsmul : ∀ k : ℕ, Real.exp ((n : ℝ) * k) * ‖(m • a.toFun) k‖ =
        (m : ℝ) * (Real.exp ((n : ℝ) * k) * ‖a k‖) := fun k ↦ by
      rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ m (a.toFun k), norm_smul,
        Real.norm_natCast, mul_left_comm]
    simp_rw [hsmul]; exact (a.summable_norm n).mul_left (m : ℝ)⟩
  zsmul m a := ⟨m • a.toFun, fun n ↦ by
    have hsmul : ∀ k : ℕ, Real.exp ((n : ℝ) * k) * ‖(m • a.toFun) k‖ =
        |(m : ℝ)| * (Real.exp ((n : ℝ) * k) * ‖a k‖) := fun k ↦ by
      rw [Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℝ m (a.toFun k), norm_smul,
        Real.norm_eq_abs, mul_left_comm]
    simp_rw [hsmul]; exact (a.summable_norm n).mul_left |(m : ℝ)|⟩
  add_assoc _ _ _ := SigmaSpace.ext (add_assoc _ _ _)
  zero_add _ := SigmaSpace.ext (zero_add _)
  add_zero _ := SigmaSpace.ext (add_zero _)
  nsmul_zero _ := SigmaSpace.ext (zero_smul ℕ _)
  nsmul_succ _ _ := SigmaSpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := SigmaSpace.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := SigmaSpace.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := SigmaSpace.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := SigmaSpace.ext (neg_add_cancel _)
  add_comm _ _ := SigmaSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := SigmaSpace.ext (sub_eq_add_neg _ _)

@[simp] theorem zero_apply [NormedSpace ℝ B] (k : ℕ) : (0 : SigmaSpace B) k = 0 := rfl

@[simp] theorem add_apply [NormedSpace ℝ B] (a b : SigmaSpace B) (k : ℕ) :
    (a + b) k = a k + b k := rfl

@[simp] theorem neg_apply [NormedSpace ℝ B] (a : SigmaSpace B) (k : ℕ) : (-a) k = -a k := rfl

@[simp] theorem sub_apply [NormedSpace ℝ B] (a b : SigmaSpace B) (k : ℕ) :
    (a - b) k = a k - b k := rfl

noncomputable instance instModuleReal [NormedSpace ℝ B] : Module ℝ (SigmaSpace B) where
  smul c a := ⟨c • a.toFun, fun n ↦ by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_left_comm] using
      (a.summable_norm n).mul_left |c|⟩
  one_smul _ := SigmaSpace.ext (one_smul ℝ _)
  mul_smul _ _ _ := SigmaSpace.ext (mul_smul _ _ _)
  smul_zero _ := SigmaSpace.ext (smul_zero _)
  smul_add _ _ _ := SigmaSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := SigmaSpace.ext (add_smul _ _ _)
  zero_smul _ := SigmaSpace.ext (zero_smul ℝ _)

@[simp] theorem smul_apply [NormedSpace ℝ B] (c : ℝ) (a : SigmaSpace B) (k : ℕ) :
    (c • a) k = c • a k := rfl

end SigmaSpace

/-- The `n`-th grading seminorm on `SigmaSpace B`:
`sigmaSeminorm B n a = ∑' k : ℕ, Real.exp ((n : ℝ) * k) * ‖a k‖`. -/
@[expose] noncomputable def sigmaSeminorm (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (n : ℕ) : Seminorm ℝ (SigmaSpace B) where
  toFun a := ∑' k : ℕ, Real.exp ((n : ℝ) * k) * ‖a k‖
  map_zero' := by simp only [SigmaSpace.zero_apply, norm_zero, mul_zero, tsum_zero]
  add_le' a b := by
    rw [← (a.summable_norm n).tsum_add (b.summable_norm n)]
    refine ((a + b).summable_norm n).tsum_le_tsum (fun k ↦ ?_)
      ((a.summable_norm n).add (b.summable_norm n))
    rw [SigmaSpace.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
  neg' a := by simp only [SigmaSpace.neg_apply, norm_neg]
  smul' c a := by
    simp only [SigmaSpace.smul_apply, norm_smul, Real.norm_eq_abs, mul_left_comm, tsum_mul_left]

/-- Definitional unfolding of `sigmaSeminorm`. -/
theorem sigmaSeminorm_def (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] (n : ℕ) :
    (sigmaSeminorm B n : SigmaSpace B → ℝ) =
      fun a ↦ ∑' k : ℕ, Real.exp ((n : ℝ) * k) * ‖a k‖ := rfl

/-- Evaluation of `sigmaSeminorm B n` on `a : SigmaSpace B`. -/
@[simp, grind =] theorem sigmaSeminorm_apply (B : Type*) [NormedAddCommGroup B]
    [NormedSpace ℝ B] (n : ℕ) (a : SigmaSpace B) :
    sigmaSeminorm B n a = ∑' k : ℕ, Real.exp ((n : ℝ) * k) * ‖a k‖ := rfl

namespace SigmaSpace

section TopologyAndFrechet

variable (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Canonical uniform structure on `SigmaSpace B` induced by `sigmaSeminorm B`. -/
noncomputable instance instUniformSpace : UniformSpace (SigmaSpace B) :=
  @IsTopologicalAddGroup.rightUniformSpace (SigmaSpace B) _
    (SeminormFamily.moduleFilterBasis (sigmaSeminorm B)).toAddGroupFilterBasis.topology
    (SeminormFamily.moduleFilterBasis (sigmaSeminorm B)).toAddGroupFilterBasis.isTopologicalAddGroup

/-- `SigmaSpace B` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (SigmaSpace B) :=
  @isUniformAddGroup_of_addCommGroup (SigmaSpace B) _
    (SeminormFamily.moduleFilterBasis (sigmaSeminorm B)).toAddGroupFilterBasis.topology
    (SeminormFamily.moduleFilterBasis (sigmaSeminorm B)).toAddGroupFilterBasis.isTopologicalAddGroup

/-- The topology of `SigmaSpace B` is generated by `sigmaSeminorm B`. -/
theorem withSeminorms : WithSeminorms (sigmaSeminorm B) := ⟨rfl⟩

/-- Scalar multiplication by `ℝ` is continuous on `SigmaSpace B`. -/
instance instContinuousSMul : ContinuousSMul ℝ (SigmaSpace B) := (withSeminorms B).continuousSMul

/-- Coordinate domination bound `Real.exp (n * k) * ‖a k‖ ≤ sigmaSeminorm B n a`. -/
theorem exp_mul_norm_le_sigmaSeminorm (n k : ℕ) (a : SigmaSpace B) :
    Real.exp ((n : ℝ) * k) * ‖a k‖ ≤ sigmaSeminorm B n a :=
  (a.summable_norm n).le_tsum k fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

/-- Norm domination bound `‖a k‖ ≤ sigmaSeminorm B 0 a`. -/
theorem norm_coord_le_sigmaSeminorm_zero (k : ℕ) (a : SigmaSpace B) :
    ‖a k‖ ≤ sigmaSeminorm B 0 a := by
  simpa using exp_mul_norm_le_sigmaSeminorm B 0 k a

/-- `SigmaSpace B` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (SigmaSpace B) := by
  have _ : T1Space (SigmaSpace B) := (withSeminorms B).T1_of_separating fun a ha ↦ by
    by_contra! hzero
    refine ha (ext_of_forall fun k ↦ ?_)
    have hle := norm_coord_le_sigmaSeminorm_zero B k a
    rw [hzero 0] at hle; exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  infer_instance

private lemma isUniformInducing_of_norm_apply_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : SeminormFamily ℝ E ℕ} (hq : WithSeminorms q) (Φ : E →ₗ[ℝ] (ℕ → F))
    (hnorm : ∀ k x, ‖Φ x k‖ = q k x) : IsUniformInducing Φ := by
  have hpi := withSeminorms_pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ F) fun _ ↦ norm_withSeminorms ℝ F
  have hind := Φ.withSeminorms_induced (hpi.congr_equiv (Equiv.sigmaPUnit ℕ).symm)
  have hfam : SeminormFamily.comp
      ((SeminormFamily.sigma
          fun i : ℕ ↦ SeminormFamily.comp (fun _ : PUnit ↦ normSeminorm ℝ F) (LinearMap.proj i))
        ∘ ⇑(Equiv.sigmaPUnit ℕ).symm) Φ = q := by ext k x; exact hnorm k x
  have htop : (inferInstance : TopologicalSpace E) = TopologicalSpace.induced Φ inferInstance := by
    rw [hq.topology_eq_withSeminorms]
    let _ : TopologicalSpace E := TopologicalSpace.induced Φ inferInstance
    rw [hind.topology_eq_withSeminorms, hfam]
  exact AddMonoidHom.isUniformInducing_of_isInducing (f := Φ.toAddMonoidHom) ⟨htop⟩

private lemma memℓp_weighted (n : ℕ) (a : SigmaSpace B) :
    Memℓp (fun k : ℕ ↦ Real.exp ((n : ℝ) * k) • a k) 1 := by
  rw [memℓp_gen_iff (by simp)]
  simpa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] using a.summable_norm n

/-- `SigmaSpace B` is complete (`CompleteSpace`) whenever `B` is complete. -/
instance instCompleteSpace [CompleteSpace B] : CompleteSpace (SigmaSpace B) := by
  let F := lp (fun _ : ℕ ↦ B) 1
  have _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let Φ : SigmaSpace B →ₗ[ℝ] (ℕ → F) :=
    { toFun := fun a n ↦ ⟨fun k ↦ Real.exp ((n : ℝ) * k) • a k, memℓp_weighted B n a⟩
      map_add' := fun a b ↦ funext fun n ↦
        lp.ext (funext fun k ↦ by
          rw [Pi.add_apply, lp.coeFn_add, Pi.add_apply]; simp [add_apply, smul_add])
      map_smul' := fun c a ↦ funext fun n ↦
        lp.ext (funext fun k ↦ by
          rw [RingHom.id_apply, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply]
          simp [smul_apply, smul_comm c]) }
  have hnorm : ∀ n a, ‖Φ a n‖ = sigmaSeminorm B n a := fun n a ↦ by
    rw [lp.norm_eq_tsum_rpow (by simp)]
    simp [Φ, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hΦ_ind := isUniformInducing_of_norm_apply_eq (withSeminorms B) Φ hnorm
  have hrange : Set.range Φ =
      ⋂ (k : ℕ) (n : ℕ),
        { y : ℕ → F | Real.exp ((n : ℝ) * k) • (y 0 : ℕ → B) k = (y n : ℕ → B) k } := by
    ext y; simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨by rintro ⟨a, rfl⟩ k n; simp [Φ], fun hy ↦ ?_⟩
    refine ⟨⟨fun k ↦ (y 0 : ℕ → B) k, fun n ↦ ?_⟩,
      funext fun n ↦ lp.ext (funext fun k ↦ hy k n)⟩
    refine ((memℓp_gen_iff (by simp)).mp (lp.memℓp (y n))).congr fun k ↦ ?_
    have hk : (y n : ℕ → B) k = Real.exp ((n : ℝ) * k) • (y 0 : ℕ → B) k := (hy k n).symm
    simp [hk, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hclosed : IsClosed (Set.range Φ) := by
    rw [hrange]; refine isClosed_iInter fun k ↦ isClosed_iInter fun n ↦ ?_
    have hev : ∀ m : ℕ, Continuous (fun y : ℕ → F ↦ (y m : ℕ → B) k) := fun m ↦
      (lp.evalCLM ℝ (fun _ : ℕ ↦ B) 1 k).continuous.comp (continuous_apply m)
    exact isClosed_eq (continuous_const.smul (hev 0)) (hev n)
  exact (completeSpace_iff_isComplete_range hΦ_ind).mpr hclosed.isComplete

/-- `SigmaSpace B` is a real Fréchet space. -/
instance instIsFrechetSpace [CompleteSpace B] : IsFrechetSpace ℝ (SigmaSpace B) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms B)

/-- `SigmaSpace B` is a graded Fréchet space with grading `sigmaSeminorm B`. -/
noncomputable instance instGradedFrechetSpace [CompleteSpace B] :
    GradedFrechetSpace (SigmaSpace B) where
  toIsFrechetSpace := instIsFrechetSpace B
  grade := sigmaSeminorm B
  monotone_grade := fun m n hmn a ↦ (a.summable_norm m).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (Nat.cast_nonneg k)))
      (norm_nonneg _)) (a.summable_norm n)
  withSeminorms_grade := withSeminorms B

/-- The grading seminorms of `SigmaSpace B` are `sigmaSeminorm B`. -/
@[simp, grind =] theorem grade_eq [CompleteSpace B] (n : ℕ) (a : SigmaSpace B) :
    grade n a = sigmaSeminorm B n a := rfl

end TopologyAndFrechet

section SingleAndCoord

/-- The coordinate evaluation map `a ↦ a k` as a continuous linear map
`SigmaSpace B →L[ℝ] B`. -/
@[expose] noncomputable def coordCLM (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (k : ℕ) : SigmaSpace B →L[ℝ] B where
  toFun a := a k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (withSeminorms B).continuous_of_isBounded (norm_withSeminorms ℝ B)
    ({ toFun := fun a : SigmaSpace B ↦ a k, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : SigmaSpace B →ₗ[ℝ] B)
    fun _ ↦ ⟨{0}, 1, fun a ↦ by
      simp only [Seminorm.comp_apply, coe_normSeminorm, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.sup_singleton, one_smul]
      exact norm_coord_le_sigmaSeminorm_zero B k a⟩

/-- Evaluation of `SigmaSpace.coordCLM`. -/
@[simp, grind =] theorem coordCLM_apply (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (k : ℕ) (a : SigmaSpace B) : coordCLM B k a = a k := rfl

/-- The canonical basis embedding `single k v : SigmaSpace B` supported at index `k : ℕ` with
value `v : B`. -/
@[expose] def single (B : Type*) [NormedAddCommGroup B] (k : ℕ) (v : B) : SigmaSpace B where
  toFun m := if m = k then v else 0
  summable' _ := summable_of_ne_finset_zero (s := {k}) fun m hm ↦ by
    simp [Finset.mem_singleton.not.mp hm]

/-- Coordinate evaluation of `SigmaSpace.single`. -/
@[simp, grind =] theorem single_apply (B : Type*) [NormedAddCommGroup B] (k m : ℕ) (v : B) :
    single B k v m = if m = k then v else 0 := rfl

/-- `SigmaSpace.single k` as an `ℝ`-linear map `B →ₗ[ℝ] SigmaSpace B`. -/
@[expose] def singleLM (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] (k : ℕ) :
    B →ₗ[ℝ] SigmaSpace B where
  toFun := single B k
  map_add' u v := ext_of_forall fun m ↦ by simp only [add_apply, single_apply]; split_ifs <;> simp
  map_smul' c v := ext_of_forall fun m ↦ by
    simp only [RingHom.id_apply, smul_apply, single_apply]; split_ifs <;> simp

/-- Evaluation of `SigmaSpace.singleLM`. -/
@[simp, grind =] theorem singleLM_apply (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (k : ℕ) (v : B) : singleLM B k v = single B k v := rfl

/-- Exact grading norm formula `sigmaSeminorm B n (single B k v) = Real.exp (n * k) * ‖v‖`. -/
@[grind =] theorem sigmaSeminorm_single (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (n k : ℕ) (v : B) : sigmaSeminorm B n (single B k v) = Real.exp ((n : ℝ) * k) * ‖v‖ := by
  rw [sigmaSeminorm_apply]
  refine (tsum_eq_single k fun m hm ↦ ?_).trans ?_
  · simp [single_apply, hm]
  · simp [single_apply]

end SingleAndCoord

end SigmaSpace

end SigmaSpaceSection

/-! ### Tame linear maps and tame Fréchet spaces -/

section TameLinear

section TameLinearDefs

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]

/-- `IsTameLinearMapOf r b L` holds when `L : E →ₗ[ℝ] F` satisfies the linear tame estimate
`grade n (L x) ≤ C * grade (n + r) x` for every `n ≥ b` with a uniform constant `C ≥ 0`. -/
def IsTameLinearMapOf (r b : ℕ) (L : E →ₗ[ℝ] F) : Prop :=
  ∀ n ≥ b, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, grade n (L x) ≤ C * grade (n + r) x

/-- Definitional unfolding of `IsTameLinearMapOf`. -/
theorem isTameLinearMapOf_def (r b : ℕ) (L : E →ₗ[ℝ] F) :
    IsTameLinearMapOf r b L =
      (∀ n ≥ b, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, grade n (L x) ≤ C * grade (n + r) x) :=
  propext Iff.rfl

/-- Equivalence characterization of `IsTameLinearMapOf`. -/
@[simp, grind =] theorem isTameLinearMapOf_iff {r b : ℕ} {L : E →ₗ[ℝ] F} :
    IsTameLinearMapOf r b L ↔
      ∀ n ≥ b, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, grade n (L x) ≤ C * grade (n + r) x := Iff.rfl

/-- `IsTameLinearMap L` holds when `L : E →ₗ[ℝ] F` is tame of some degree `r : ℕ` and base
`b : ℕ`. -/
def IsTameLinearMap (L : E →ₗ[ℝ] F) : Prop := ∃ r b : ℕ, IsTameLinearMapOf r b L

/-- Definitional unfolding of `IsTameLinearMap`. -/
theorem isTameLinearMap_def (L : E →ₗ[ℝ] F) :
    IsTameLinearMap L = (∃ r b : ℕ, IsTameLinearMapOf r b L) := propext Iff.rfl

/-- Equivalence characterization of `IsTameLinearMap`. -/
@[simp, grind =] theorem isTameLinearMap_iff {L : E →ₗ[ℝ] F} :
    IsTameLinearMap L ↔ ∃ r b : ℕ, IsTameLinearMapOf r b L := Iff.rfl

/-- Every tame linear map `L : E →ₗ[ℝ] F` is continuous. -/
theorem IsTameLinearMap.continuous {L : E →ₗ[ℝ] F} (hL : IsTameLinearMap L) : Continuous L := by
  rcases hL with ⟨r, b, hL⟩
  refine (withSeminorms_grade (E := E)).continuous_of_isBounded
    (withSeminorms_grade (E := F)) L fun n ↦ ?_
  obtain ⟨C, hC, hbound⟩ := hL (max n b) (le_max_right n b)
  refine ⟨{max n b + r}, C.toNNReal, fun x ↦ ?_⟩
  simp only [Seminorm.comp_apply, Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul]
  calc grade n (L x) ≤ grade (max n b) (L x) := grade_mono (le_max_left n b) (L x)
    _ ≤ C * grade (max n b + r) x := hbound x
    _ = (C.toNNReal : ℝ) * grade (max n b + r) x := by rw [Real.coe_toNNReal C hC]

/-- Promotion of a tame linear map `L : E →ₗ[ℝ] F` to a continuous linear map `E →L[ℝ] F`. -/
@[expose] noncomputable def IsTameLinearMap.toCLM {L : E →ₗ[ℝ] F} (hL : IsTameLinearMap L) :
    E →L[ℝ] F :=
  ⟨L, hL.continuous⟩

/-- Evaluation of `IsTameLinearMap.toCLM`. -/
@[simp, grind =] theorem IsTameLinearMap.toCLM_apply {L : E →ₗ[ℝ] F} (hL : IsTameLinearMap L)
    (x : E) : hL.toCLM x = L x := rfl

end TameLinearDefs

section TameLinearClosure

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
  [AddCommGroup G] [Module ℝ G] [UniformSpace G] [GradedFrechetSpace G]

/-- The identity linear map on any graded Fréchet space is tame. -/
theorem isTameLinearMap_id : IsTameLinearMap (LinearMap.id : E →ₗ[ℝ] E) :=
  ⟨0, 0, fun n _ ↦ ⟨1, zero_le_one, fun x ↦ by simp⟩⟩

/-- The zero linear map between graded Fréchet spaces is tame. -/
theorem isTameLinearMap_zero : IsTameLinearMap (0 : E →ₗ[ℝ] F) :=
  ⟨0, 0, fun n _ ↦ ⟨0, le_rfl, fun x ↦ by simp⟩⟩

/-- Composition of tame linear maps is tame. -/
theorem IsTameLinearMap.comp {g : F →ₗ[ℝ] G} {f : E →ₗ[ℝ] F}
    (hg : IsTameLinearMap g) (hf : IsTameLinearMap f) : IsTameLinearMap (g.comp f) := by
  rcases hg with ⟨r₂, b₂, hg⟩; rcases hf with ⟨r₁, b₁, hf⟩
  refine ⟨r₂ + r₁, max b₂ b₁, fun n hn ↦ ?_⟩
  obtain ⟨C₂, hC₂, h₂⟩ := hg n ((le_max_left b₂ b₁).trans hn)
  obtain ⟨C₁, hC₁, h₁⟩ :=
    hf (n + r₂) (((le_max_right b₂ b₁).trans hn).trans (Nat.le_add_right n r₂))
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, fun x ↦ ?_⟩
  calc grade n (g (f x)) ≤ C₂ * grade (n + r₂) (f x) := h₂ (f x)
    _ ≤ C₂ * (C₁ * grade (n + r₂ + r₁) x) := mul_le_mul_of_nonneg_left (h₁ x) hC₂
    _ = (C₂ * C₁) * grade (n + (r₂ + r₁)) x := by rw [mul_assoc, add_assoc]

/-- Sum of tame linear maps is tame. -/
theorem IsTameLinearMap.add {f g : E →ₗ[ℝ] F}
    (hf : IsTameLinearMap f) (hg : IsTameLinearMap g) : IsTameLinearMap (f + g) := by
  rcases hf with ⟨r₁, b₁, hf⟩; rcases hg with ⟨r₂, b₂, hg⟩
  refine ⟨max r₁ r₂, max b₁ b₂, fun n hn ↦ ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := hf n ((le_max_left b₁ b₂).trans hn)
  obtain ⟨C₂, hC₂, h₂⟩ := hg n ((le_max_right b₁ b₂).trans hn)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
  calc grade n ((f + g) x) ≤ grade n (f x) + grade n (g x) := grade_add_le n (f x) (g x)
    _ ≤ C₁ * grade (n + r₁) x + C₂ * grade (n + r₂) x := add_le_add (h₁ x) (h₂ x)
    _ ≤ C₁ * grade (n + max r₁ r₂) x + C₂ * grade (n + max r₁ r₂) x := add_le_add
      (mul_le_mul_of_nonneg_left (grade_mono (Nat.add_le_add_left (le_max_left r₁ r₂) n) x) hC₁)
      (mul_le_mul_of_nonneg_left (grade_mono (Nat.add_le_add_left (le_max_right r₁ r₂) n) x) hC₂)
    _ = (C₁ + C₂) * grade (n + max r₁ r₂) x := (add_mul _ _ _).symm

/-- Scalar multiple of a tame linear map is tame. -/
theorem IsTameLinearMap.smul (c : ℝ) {f : E →ₗ[ℝ] F} (hf : IsTameLinearMap f) :
    IsTameLinearMap (c • f) := by
  rcases hf with ⟨r, b, hf⟩
  refine ⟨r, b, fun n hn ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hf n hn
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun x ↦ ?_⟩
  rw [LinearMap.smul_apply, grade_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg c)

/-- Negation of a tame linear map is tame. -/
theorem IsTameLinearMap.neg {f : E →ₗ[ℝ] F} (hf : IsTameLinearMap f) :
    IsTameLinearMap (-f) := by simpa using hf.smul (-1)

/-- Difference of tame linear maps is tame. -/
theorem IsTameLinearMap.sub {f g : E →ₗ[ℝ] F}
    (hf : IsTameLinearMap f) (hg : IsTameLinearMap g) : IsTameLinearMap (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- First coordinate projection `E × F →ₗ[ℝ] E` is tame. -/
theorem isTameLinearMap_fst : IsTameLinearMap (LinearMap.fst ℝ E F) :=
  ⟨0, 0, fun n _ ↦ ⟨1, zero_le_one, fun ⟨_, y⟩ ↦ by simp⟩⟩

/-- Second coordinate projection `E × F →ₗ[ℝ] F` is tame. -/
theorem isTameLinearMap_snd : IsTameLinearMap (LinearMap.snd ℝ E F) :=
  ⟨0, 0, fun n _ ↦ ⟨1, zero_le_one, fun ⟨x, _⟩ ↦ by simp⟩⟩

/-- Pairing of tame linear maps into `F × G` is tame. -/
theorem IsTameLinearMap.prod {f : E →ₗ[ℝ] F} {g : E →ₗ[ℝ] G}
    (hf : IsTameLinearMap f) (hg : IsTameLinearMap g) : IsTameLinearMap (f.prod g) := by
  rcases hf with ⟨r₁, b₁, hf⟩; rcases hg with ⟨r₂, b₂, hg⟩
  refine ⟨max r₁ r₂, max b₁ b₂, fun n hn ↦ ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := hf n ((le_max_left b₁ b₂).trans hn)
  obtain ⟨C₂, hC₂, h₂⟩ := hg n ((le_max_right b₁ b₂).trans hn)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
  calc grade n ((f.prod g) x) = grade n (f x) + grade n (g x) := rfl
    _ ≤ C₁ * grade (n + r₁) x + C₂ * grade (n + r₂) x := add_le_add (h₁ x) (h₂ x)
    _ ≤ C₁ * grade (n + max r₁ r₂) x + C₂ * grade (n + max r₁ r₂) x := add_le_add
      (mul_le_mul_of_nonneg_left (grade_mono (Nat.add_le_add_left (le_max_left r₁ r₂) n) x) hC₁)
      (mul_le_mul_of_nonneg_left (grade_mono (Nat.add_le_add_left (le_max_right r₁ r₂) n) x) hC₂)
    _ = (C₁ + C₂) * grade (n + max r₁ r₂) x := (add_mul _ _ _).symm

end TameLinearClosure

section TameFrechetSpaceClass

/-- A **tame Fréchet space** (Hamilton 1982, Part II, Def. 1.3.2) is a graded Fréchet space `E`
that is a tame linear retract of `SigmaSpace B` for some real Banach space `B`. -/
class IsTameFrechetSpace (E : Type u) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] : Prop where
  /-- Existence of a real Banach space `B` and tame linear maps `L : E →ₗ[ℝ] SigmaSpace B` and
  `M : SigmaSpace B →ₗ[ℝ] E` satisfying `M (L x) = x`. -/
  tame_retract :
    ∃ (B : Type u) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : CompleteSpace B)
      (L : E →ₗ[ℝ] SigmaSpace B) (M : SigmaSpace B →ₗ[ℝ] E),
      IsTameLinearMap L ∧ IsTameLinearMap M ∧ (∀ x : E, M (L x) = x)

/-- Every model space `SigmaSpace B` is a tame Fréchet space. -/
instance isTameFrechetSpace_sigmaSpace (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] : IsTameFrechetSpace (SigmaSpace B) where
  tame_retract := ⟨B, inferInstance, inferInstance, inferInstance, LinearMap.id, LinearMap.id,
    isTameLinearMap_id, isTameLinearMap_id, fun _ ↦ rfl⟩

/-- Every real Banach space `B` (equipped with `GradedFrechetSpace.ofBanach B`) is a tame
Fréchet space. -/
theorem isTameFrechetSpace_of_banach (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] : @IsTameFrechetSpace B _ _ _ (GradedFrechetSpace.ofBanach B) := by
  let _ := GradedFrechetSpace.ofBanach B
  refine ⟨⟨B, inferInstance, inferInstance, inferInstance, SigmaSpace.singleLM B 0,
    (SigmaSpace.coordCLM B 0).toLinearMap,
    ⟨0, 0, fun n _ ↦ ⟨1, zero_le_one, fun v ↦ by
      rw [SigmaSpace.grade_eq, SigmaSpace.singleLM_apply, SigmaSpace.sigmaSeminorm_single,
        GradedFrechetSpace.ofBanach_grade]
      simp⟩⟩,
    ⟨0, 0, fun n _ ↦ ⟨1, zero_le_one, fun a ↦ by
      simpa only [ContinuousLinearMap.coe_coe, SigmaSpace.coordCLM_apply, one_mul, add_zero,
        GradedFrechetSpace.ofBanach_grade, SigmaSpace.grade_eq] using
        (SigmaSpace.norm_coord_le_sigmaSeminorm_zero B 0 a).trans (grade_mono (Nat.zero_le n) a)⟩⟩,
    fun v ↦ by simp⟩⟩

/-- Any tame direct summand of a tame Fréchet space in the same universe is tame. -/
theorem isTameFrechetSpace_of_tameRetract {E F : Type u} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] [hF : IsTameFrechetSpace F] (i : E →ₗ[ℝ] F) (p : F →ₗ[ℝ] E)
    (hi : IsTameLinearMap i) (hp : IsTameLinearMap p) (hpi : ∀ x : E, p (i x) = x) :
    IsTameFrechetSpace E := by
  obtain ⟨B, _, _, _, L, M, hL, hM, hML⟩ := hF.tame_retract
  exact ⟨⟨B, inferInstance, inferInstance, inferInstance, L.comp i, p.comp M,
    hL.comp hi, hp.comp hM, fun x ↦ by simp [hML (i x), hpi x]⟩⟩

private def sigmaProdToProdSigma (B₁ B₂ : Type*) [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] :
    SigmaSpace (B₁ × B₂) →ₗ[ℝ] SigmaSpace B₁ × SigmaSpace B₂ where
  toFun b :=
    (⟨fun k ↦ (b k).1, fun n ↦ Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (norm_fst_le (b k)) (Real.exp_pos _).le)
      (b.summable_norm n)⟩,
     ⟨fun k ↦ (b k).2, fun n ↦ Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (norm_snd_le (b k)) (Real.exp_pos _).le)
      (b.summable_norm n)⟩)
  map_add' _ _ := Prod.ext (SigmaSpace.ext rfl) (SigmaSpace.ext rfl)
  map_smul' _ _ := Prod.ext (SigmaSpace.ext rfl) (SigmaSpace.ext rfl)

private def prodSigmaToSigmaProd (B₁ B₂ : Type*) [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] :
    SigmaSpace B₁ × SigmaSpace B₂ →ₗ[ℝ] SigmaSpace (B₁ × B₂) where
  toFun p :=
    ⟨fun k ↦ (p.1 k, p.2 k), fun n ↦ Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (fun k ↦ by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left
          (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
          (Real.exp_pos _).le)
      ((p.1.summable_norm n).add (p.2.summable_norm n))⟩
  map_add' _ _ := SigmaSpace.ext rfl
  map_smul' _ _ := SigmaSpace.ext rfl

private theorem isTameLinearMap_sigmaProdToProdSigma (B₁ B₂ : Type*) [NormedAddCommGroup B₁]
    [NormedSpace ℝ B₁] [CompleteSpace B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    [CompleteSpace B₂] : IsTameLinearMap (sigmaProdToProdSigma B₁ B₂) := by
  refine ⟨0, 0, fun n _ ↦ ⟨2, by norm_num, fun b ↦ ?_⟩⟩
  simp only [prod_grade, SigmaSpace.grade_eq, sigmaSeminorm_apply, add_zero]
  have h₁ := ((sigmaProdToProdSigma B₁ B₂ b).1.summable_norm n).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (norm_fst_le (b k)) (Real.exp_pos _).le)
    (b.summable_norm n)
  have h₂ := ((sigmaProdToProdSigma B₁ B₂ b).2.summable_norm n).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (norm_snd_le (b k)) (Real.exp_pos _).le)
    (b.summable_norm n)
  exact le_trans (add_le_add h₁ h₂) (by rw [two_mul])

private theorem isTameLinearMap_prodSigmaToSigmaProd (B₁ B₂ : Type*) [NormedAddCommGroup B₁]
    [NormedSpace ℝ B₁] [CompleteSpace B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    [CompleteSpace B₂] : IsTameLinearMap (prodSigmaToSigmaProd B₁ B₂) := by
  refine ⟨0, 0, fun n _ ↦ ⟨1, zero_le_one, fun ⟨a₁, a₂⟩ ↦ ?_⟩⟩
  simp only [prod_grade, SigmaSpace.grade_eq, add_zero, one_mul, sigmaSeminorm_apply]
  rw [← (a₁.summable_norm n).tsum_add (a₂.summable_norm n)]
  refine ((prodSigmaToSigmaProd B₁ B₂ (a₁, a₂)).summable_norm n).tsum_le_tsum (fun k ↦ ?_)
    ((a₁.summable_norm n).add (a₂.summable_norm n))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
    (Real.exp_pos _).le

/-- Binary product of tame Fréchet spaces across arbitrary universes is a tame Fréchet space. -/
instance isTameFrechetSpace_prod {E₁ : Type u} {E₂ : Type v}
    [AddCommGroup E₁] [Module ℝ E₁] [UniformSpace E₁] [GradedFrechetSpace E₁]
    [hE₁ : IsTameFrechetSpace E₁] [AddCommGroup E₂] [Module ℝ E₂] [UniformSpace E₂]
    [GradedFrechetSpace E₂] [hE₂ : IsTameFrechetSpace E₂] :
    IsTameFrechetSpace (E₁ × E₂) := by
  obtain ⟨B₁, _, _, _, L₁, M₁, hL₁, hM₁, hML₁⟩ := hE₁.tame_retract
  obtain ⟨B₂, _, _, _, L₂, M₂, hL₂, hM₂, hML₂⟩ := hE₂.tame_retract
  refine ⟨⟨B₁ × B₂, inferInstance, inferInstance, inferInstance,
    (prodSigmaToSigmaProd B₁ B₂).comp (L₁.prodMap L₂),
    (M₁.prodMap M₂).comp (sigmaProdToProdSigma B₁ B₂),
    (isTameLinearMap_prodSigmaToSigmaProd B₁ B₂).comp
      ((hL₁.comp isTameLinearMap_fst).prod (hL₂.comp isTameLinearMap_snd)),
    ((hM₁.comp isTameLinearMap_fst).prod (hM₂.comp isTameLinearMap_snd)).comp
      (isTameLinearMap_sigmaProdToProdSigma B₁ B₂),
    fun ⟨x₁, x₂⟩ ↦ Prod.ext (hML₁ x₁) (hML₂ x₂)⟩⟩

end TameFrechetSpaceClass

end TameLinear

/-! ### Smoothing operators on tame Fréchet spaces -/

section SmoothingOperators

/-- A **smoothing operator family** on a graded Fréchet space `E` (Hamilton 1982, Part II,
Def. 1.3.1) is a family of continuous linear operators `op θ : E →ₗ[ℝ] E` (`θ ≥ 1`) with base
`base : ℕ` and degree shift `shift : ℕ` satisfying the smoothing gain and remainder bounds. -/
structure SmoothingFamily (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [GradedFrechetSpace E] where
  /-- The smoothing linear operator `S_θ` at parameter `θ ≥ 1`. -/
  op : ℝ → (E →ₗ[ℝ] E)
  /-- Minimum grading index above which the smoothing inequalities hold. -/
  base : ℕ
  /-- Fixed grading degree shift. -/
  shift : ℕ
  /-- Each smoothing operator `op θ` (`θ ≥ 1`) is continuous. -/
  continuous_op : ∀ θ : ℝ, 1 ≤ θ → Continuous (op θ)
  /-- Smoothing gain bound `grade n (op θ x) ≤ C * θ ^ (n - m) * grade (m + shift) x`. -/
  smoothing_gain : ∀ m n : ℕ, base ≤ m → m ≤ n →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, 1 ≤ θ → ∀ x : E,
      grade n (op θ x) ≤ C * θ ^ (n - m) * grade (m + shift) x
  /-- Smoothing remainder bound `θ ^ (n - m) * grade m (x - op θ x) ≤ C * grade (n + shift) x`. -/
  smoothing_remainder : ∀ m n : ℕ, base ≤ m → m ≤ n →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, 1 ≤ θ → ∀ x : E,
      θ ^ (n - m) * grade m (x - op θ x) ≤ C * grade (n + shift) x

/-- Sharp frequency-cutoff smoothing operator `sigmaSmoothing B θ` on `SigmaSpace B`, keeping
modes `k : ℕ` with `Real.exp k ≤ θ`. -/
@[expose] noncomputable def sigmaSmoothing (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (θ : ℝ) : SigmaSpace B →ₗ[ℝ] SigmaSpace B where
  toFun a :=
    ⟨fun k ↦ if Real.exp (k : ℝ) ≤ θ then a k else 0, fun n ↦
      Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (fun _ ↦ mul_le_mul_of_nonneg_left
          (by split_ifs; exacts [le_rfl, by simp]) (Real.exp_pos _).le)
        (a.summable_norm n)⟩
  map_add' a b := SigmaSpace.ext_of_forall fun k ↦ by
    change (if Real.exp (k : ℝ) ≤ θ then a k + b k else 0) =
      (if Real.exp (k : ℝ) ≤ θ then a k else 0) + (if Real.exp (k : ℝ) ≤ θ then b k else 0)
    split_ifs <;> simp
  map_smul' c a := SigmaSpace.ext_of_forall fun k ↦ by
    change (if Real.exp (k : ℝ) ≤ θ then c • a k else 0) =
      c • (if Real.exp (k : ℝ) ≤ θ then a k else 0)
    split_ifs <;> simp

/-- Coordinate evaluation of `sigmaSmoothing B θ`. -/
@[simp, grind =] theorem sigmaSmoothing_apply (B : Type*) [NormedAddCommGroup B]
    [NormedSpace ℝ B] (θ : ℝ) (a : SigmaSpace B) (k : ℕ) :
    sigmaSmoothing B θ a k = if Real.exp (k : ℝ) ≤ θ then a k else 0 := rfl

private theorem sigmaSmoothing_gain (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {m n : ℕ} (hmn : m ≤ n) {θ : ℝ} (hθ : 1 ≤ θ) (a : SigmaSpace B) :
    grade n (sigmaSmoothing B θ a) ≤ 1 * θ ^ (n - m) * grade (m + 0) a := by
  rw [one_mul, add_zero, SigmaSpace.grade_eq, SigmaSpace.grade_eq,
    sigmaSeminorm_apply, sigmaSeminorm_apply, ← (a.summable_norm m).tsum_mul_left]
  refine ((sigmaSmoothing B θ a).summable_norm n).tsum_le_tsum (fun k ↦ ?_)
    ((a.summable_norm m).mul_left (θ ^ (n - m)))
  simp only [sigmaSmoothing_apply]
  split_ifs with hk
  · have hcast : ((n - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hmn
    have hpow : Real.exp ((n : ℝ) * k) ≤ θ ^ (n - m) * Real.exp ((m : ℝ) * k) := by
      rw [← hcast, add_mul, Real.exp_add, Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_pos _).le hk (n - m)) (Real.exp_pos _).le
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  · simp only [norm_zero, mul_zero]
    exact mul_nonneg (pow_nonneg (by linarith) _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

private theorem sigmaSmoothing_remainder (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {m n : ℕ} (hmn : m ≤ n) {θ : ℝ} (hθ : 1 ≤ θ) (a : SigmaSpace B) :
    θ ^ (n - m) * grade m (a - sigmaSmoothing B θ a) ≤ 1 * grade (n + 0) a := by
  rw [one_mul, add_zero, SigmaSpace.grade_eq, SigmaSpace.grade_eq,
    sigmaSeminorm_apply, sigmaSeminorm_apply,
    ← ((a - sigmaSmoothing B θ a).summable_norm m).tsum_mul_left]
  refine (((a - sigmaSmoothing B θ a).summable_norm m).mul_left (θ ^ (n - m))).tsum_le_tsum
    (fun k ↦ ?_) (a.summable_norm n)
  simp only [SigmaSpace.sub_apply, sigmaSmoothing_apply]
  split_ifs with hk
  · simp only [sub_self, norm_zero, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · push Not at hk
    have hcast : ((n - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hmn
    have hpow : θ ^ (n - m) * Real.exp ((m : ℝ) * k) ≤ Real.exp ((n : ℝ) * k) := by
      rw [← hcast, add_mul, Real.exp_add, Real.exp_nat_mul (k : ℝ) (n - m)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith : 0 ≤ θ) hk.le (n - m)) (Real.exp_pos _).le
    simpa [← mul_assoc] using mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

/-- Canonical sharp cutoff smoothing family on `SigmaSpace B` (`base = 0`, `shift = 0`,
constant `C = 1`). -/
noncomputable def sigmaSmoothingFamily (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] : SmoothingFamily (SigmaSpace B) where
  op := sigmaSmoothing B
  base := 0
  shift := 0
  continuous_op θ hθ := IsTameLinearMap.continuous
    ⟨0, 0, fun n _ ↦ ⟨1, zero_le_one, fun a ↦ by
      simpa using sigmaSmoothing_gain B (le_rfl : n ≤ n) hθ a⟩⟩
  smoothing_gain _ _ _ hmn := ⟨1, zero_le_one, fun _ hθ a ↦ sigmaSmoothing_gain B hmn hθ a⟩
  smoothing_remainder _ _ _ hmn :=
    ⟨1, zero_le_one, fun _ hθ a ↦ sigmaSmoothing_remainder B hmn hθ a⟩

/-- Existence of a smoothing operator family on `SigmaSpace B`. -/
theorem exists_smoothingFamily_sigmaSpace (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] : Nonempty (SmoothingFamily (SigmaSpace B)) :=
  ⟨sigmaSmoothingFamily B⟩

/-- Every tame Fréchet space `E` admits a smoothing operator family (Hamilton 1982, Part II,
Thm. 1.3.1). -/
theorem exists_smoothingFamily_of_isTameFrechetSpace (E : Type u) [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [GradedFrechetSpace E] [hE : IsTameFrechetSpace E] :
    Nonempty (SmoothingFamily E) := by
  obtain ⟨B, _, _, _, L, M, ⟨rL, bL, hL⟩, ⟨rM, bM, hM⟩, hML⟩ := hE.tame_retract
  have hMt : IsTameLinearMap M := ⟨rM, bM, hM⟩
  have hLt : IsTameLinearMap L := ⟨rL, bL, hL⟩
  refine ⟨{
    op := fun θ ↦ M.comp ((sigmaSmoothing B θ).comp L)
    base := max bM bL
    shift := rL + rM
    continuous_op := fun θ hθ ↦ by
      have hS : IsTameLinearMap (sigmaSmoothing B θ) :=
        ⟨0, 0, fun n _ ↦ ⟨1, zero_le_one, fun a ↦ by
          simpa using sigmaSmoothing_gain B (le_rfl : n ≤ n) hθ a⟩⟩
      exact (hMt.comp (hS.comp hLt)).continuous
    smoothing_gain := fun m n hm hmn ↦ by
      obtain ⟨CM, hCM, hMb⟩ := hM n ((le_max_left bM bL).trans (hm.trans hmn))
      obtain ⟨CL, hCL, hLb⟩ :=
        hL (m + rM) (((le_max_right bM bL).trans hm).trans (Nat.le_add_right m rM))
      refine ⟨CM * CL, mul_nonneg hCM hCL, fun θ hθ x ↦ ?_⟩
      have hS := sigmaSmoothing_gain B (Nat.add_le_add_right hmn rM) hθ (L x)
      rw [one_mul, add_zero, Nat.add_sub_add_right] at hS
      calc grade n (M (sigmaSmoothing B θ (L x)))
          ≤ CM * grade (n + rM) (sigmaSmoothing B θ (L x)) := hMb _
        _ ≤ CM * (θ ^ (n - m) * grade (m + rM) (L x)) := mul_le_mul_of_nonneg_left hS hCM
        _ ≤ CM * (θ ^ (n - m) * (CL * grade (m + rM + rL) x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hLb x) (pow_nonneg (by linarith) _)) hCM
        _ = (CM * CL) * θ ^ (n - m) * grade (m + (rL + rM)) x := by
          rw [add_assoc m rM rL, add_comm rM rL]; ring
    smoothing_remainder := fun m n hm hmn ↦ by
      obtain ⟨CM, hCM, hMb⟩ := hM m ((le_max_left bM bL).trans hm)
      obtain ⟨CL, hCL, hLb⟩ :=
        hL (n + rM) (((le_max_right bM bL).trans (hm.trans hmn)).trans (Nat.le_add_right n rM))
      refine ⟨CM * CL, mul_nonneg hCM hCL, fun θ hθ x ↦ ?_⟩
      have hx_eq : x - M (sigmaSmoothing B θ (L x)) = M (L x - sigmaSmoothing B θ (L x)) := by
        rw [map_sub, hML x]
      have hS := sigmaSmoothing_remainder B (Nat.add_le_add_right hmn rM) hθ (L x)
      rw [one_mul, add_zero, Nat.add_sub_add_right] at hS
      calc θ ^ (n - m) * grade m (x - M (sigmaSmoothing B θ (L x)))
          = θ ^ (n - m) * grade m (M (L x - sigmaSmoothing B θ (L x))) := by rw [hx_eq]
        _ ≤ θ ^ (n - m) * (CM * grade (m + rM) (L x - sigmaSmoothing B θ (L x))) :=
          mul_le_mul_of_nonneg_left (hMb _) (pow_nonneg (by linarith) _)
        _ = CM * (θ ^ (n - m) * grade (m + rM) (L x - sigmaSmoothing B θ (L x))) := by ring
        _ ≤ CM * grade (n + rM) (L x) := mul_le_mul_of_nonneg_left hS hCM
        _ ≤ CM * (CL * grade (n + rM + rL) x) := mul_le_mul_of_nonneg_left (hLb x) hCM
        _ = (CM * CL) * grade (n + (rL + rM)) x := by
          rw [add_assoc n rM rL, add_comm rM rL]; ring
  }⟩

end SmoothingOperators

/-! ### Tame maps and Michal–Bastiani tame smooth maps -/

section TameSmoothMaps

section TameMapDefs

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]

/-- `IsTameEstimateOn r b P U` means that `P : E → F` satisfies the affine tame estimate
`grade n (P x) ≤ C * (1 + grade (n + r) x)` for all `n ≥ b` and `x ∈ U`. -/
def IsTameEstimateOn (r b : ℕ) (P : E → F) (U : Set E) : Prop :=
  ∀ n ≥ b, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, grade n (P x) ≤ C * (1 + grade (n + r) x)

/-- Definitional unfolding of `IsTameEstimateOn`. -/
theorem isTameEstimateOn_def (r b : ℕ) (P : E → F) (U : Set E) :
    IsTameEstimateOn r b P U =
      (∀ n ≥ b, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, grade n (P x) ≤ C * (1 + grade (n + r) x)) :=
  propext Iff.rfl

/-- Equivalence characterization of `IsTameEstimateOn`. -/
@[simp, grind =] theorem isTameEstimateOn_iff {r b : ℕ} {P : E → F} {U : Set E} :
    IsTameEstimateOn r b P U ↔
      ∀ n ≥ b, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, grade n (P x) ≤ C * (1 + grade (n + r) x) := Iff.rfl

/-- Restriction of `IsTameEstimateOn` to a subset `V ⊆ U`. -/
theorem IsTameEstimateOn.mono {r b : ℕ} {P : E → F} {U V : Set E}
    (hP : IsTameEstimateOn r b P U) (hVU : V ⊆ U) : IsTameEstimateOn r b P V :=
  fun n hn ↦ let ⟨C, hC, hb⟩ := hP n hn; ⟨C, hC, fun x hx ↦ hb x (hVU hx)⟩

/-- `IsTameMapOn P U` means `P : E → F` is continuous on `U` and every point of `U` admits an
open neighborhood `V ⊆ U` on which `P` satisfies a tame estimate. -/
def IsTameMapOn (P : E → F) (U : Set E) : Prop :=
  ContinuousOn P U ∧
    ∀ x₀ ∈ U, ∃ V ⊆ U, IsOpen V ∧ x₀ ∈ V ∧ ∃ r b : ℕ, IsTameEstimateOn r b P V

/-- Definitional unfolding of `IsTameMapOn`. -/
theorem isTameMapOn_def (P : E → F) (U : Set E) :
    IsTameMapOn P U = (ContinuousOn P U ∧
      ∀ x₀ ∈ U, ∃ V ⊆ U, IsOpen V ∧ x₀ ∈ V ∧ ∃ r b : ℕ, IsTameEstimateOn r b P V) :=
  propext Iff.rfl

/-- Equivalence characterization of `IsTameMapOn`. -/
@[simp, grind =] theorem isTameMapOn_iff {P : E → F} {U : Set E} :
    IsTameMapOn P U ↔ ContinuousOn P U ∧
      ∀ x₀ ∈ U, ∃ V ⊆ U, IsOpen V ∧ x₀ ∈ V ∧ ∃ r b : ℕ, IsTameEstimateOn r b P V := Iff.rfl

/-- Any set `U` on which `IsTameMapOn P U` holds is open. -/
theorem IsTameMapOn.isOpen {P : E → F} {U : Set E} (hP : IsTameMapOn P U) : IsOpen U :=
  isOpen_iff_forall_mem_open.mpr fun x₀ hx₀ ↦
    let ⟨V, hVU, hVo, hxV, _⟩ := hP.2 x₀ hx₀; ⟨V, hVU, hVo, hxV⟩

end TameMapDefs

section TameSmoothDefs

/-- Inductive `m`-times Michal–Bastiani tame smoothness `IsTameSmoothNatOn m P U` on `U : Set E`
(Hamilton 1982, Part II, Def. 2.1.1). -/
def IsTameSmoothNatOn {F : Type v} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [GradedFrechetSpace F] :
    ℕ → ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E],
      (E → F) → Set E → Prop
  | 0, _, _, _, _, _, P, U => IsTameMapOn P U
  | m + 1, E, _, _, _, _, P, U =>
    IsTameMapOn P U ∧ ∃ dP : E → E →L[ℝ] F,
      (∀ x ∈ U, BastianiDiff.HasDirectionalDerivAt P (dP x) x) ∧
      IsTameSmoothNatOn m (fun p : E × E ↦ dP p.1 p.2) (U ×ˢ Set.univ)

variable {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [GradedFrechetSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]

/-- Definitional unfolding of `IsTameSmoothNatOn 0`. -/
theorem isTameSmoothNatOn_zero_def (P : E → F) (U : Set E) :
    IsTameSmoothNatOn 0 P U = IsTameMapOn P U := propext Iff.rfl

/-- Equivalence characterization of `IsTameSmoothNatOn 0`. -/
@[simp, grind =] theorem isTameSmoothNatOn_zero {P : E → F} {U : Set E} :
    IsTameSmoothNatOn 0 P U ↔ IsTameMapOn P U := Iff.rfl

/-- Definitional unfolding of `IsTameSmoothNatOn (m + 1)`. -/
theorem isTameSmoothNatOn_succ_def (m : ℕ) (P : E → F) (U : Set E) :
    IsTameSmoothNatOn (m + 1) P U =
      (IsTameMapOn P U ∧ ∃ dP : E → E →L[ℝ] F,
        (∀ x ∈ U, BastianiDiff.HasDirectionalDerivAt P (dP x) x) ∧
        IsTameSmoothNatOn m (fun p : E × E ↦ dP p.1 p.2) (U ×ˢ Set.univ)) := propext Iff.rfl

/-- Equivalence characterization of `IsTameSmoothNatOn (m + 1)`. -/
@[simp, grind =] theorem isTameSmoothNatOn_succ {m : ℕ} {P : E → F} {U : Set E} :
    IsTameSmoothNatOn (m + 1) P U ↔
      IsTameMapOn P U ∧ ∃ dP : E → E →L[ℝ] F,
        (∀ x ∈ U, BastianiDiff.HasDirectionalDerivAt P (dP x) x) ∧
        IsTameSmoothNatOn m (fun p : E × E ↦ dP p.1 p.2) (U ×ˢ Set.univ) := Iff.rfl

/-- `IsTameSmoothOn P U` means `P : E → F` is `IsTameSmoothNatOn m P U` for every `m : ℕ`
(Michal–Bastiani $C^\infty$ with tame estimates on all iterated directional derivatives). -/
def IsTameSmoothOn (P : E → F) (U : Set E) : Prop := ∀ m : ℕ, IsTameSmoothNatOn m P U

/-- Definitional unfolding of `IsTameSmoothOn`. -/
theorem isTameSmoothOn_def (P : E → F) (U : Set E) :
    IsTameSmoothOn P U = ∀ m : ℕ, IsTameSmoothNatOn m P U := propext Iff.rfl

/-- Equivalence characterization of `IsTameSmoothOn`. -/
@[simp, grind =] theorem isTameSmoothOn_iff {P : E → F} {U : Set E} :
    IsTameSmoothOn P U ↔ ∀ m : ℕ, IsTameSmoothNatOn m P U := Iff.rfl

end TameSmoothDefs

end TameSmoothMaps

end TameFrechet
