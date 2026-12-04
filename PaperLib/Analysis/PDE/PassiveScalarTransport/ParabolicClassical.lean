module

public import PaperLib.Analysis.PassiveScalarTransport.Basic
public import TauCeti.Analysis.PDE.Parabolic.Holder.PositiveTime
public import TauCeti.Analysis.PDE.Parabolic.Holder.Translation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Classical Periodic Parabolic Solver and Positive-Time Compactness on the Torus

Bridge between the TauCeti whole-space parabolic Hölder theory on `EuclideanSpace ℝ (Fin d)`
and periodic classical advection-diffusion solutions on `UnitAddTorus (Fin d)`.

## Main declarations

- `PaperLib.PassiveScalarTransport.halfNN`: Hölder exponent `1 / 2`.
- `PaperLib.PassiveScalarTransport.PeriodicParabolicSol`: periodic solution of
  `∂ₜθ + u · ∇θ = κ Δθ` on `[a, b] × 𝕋^d` packaged with its lifted
  `ParabolicC2HolderSpace` solution on `ℝ^d × [0, b - a]`.
- `PaperLib.PassiveScalarTransport.solvePeriodicParabolic`: classical periodic Cauchy solver on
  `[a, b] × 𝕋^d` for globally `C¹` periodic velocities and `C^∞` initial data.
- `PaperLib.PassiveScalarTransport.solvePeriodicParabolic_eq_on_prefix`: uniqueness on a shared
  prefix `[a, c] ⊆ [a, b]`.
- `PaperLib.PassiveScalarTransport.PeriodicParabolicSol.abs_toTorus_le`: uniform `L^∞` maximum
  principle.
- `PaperLib.PassiveScalarTransport.exists_positiveTime_holder_bound`: positive-time uniform
  `C^{2+1/2, 1+1/4}` Hölder estimates on `[t₁ + δ, b] × ℝ^d` independent of the velocity
  before `t₁`.
- `PaperLib.PassiveScalarTransport.exists_uniform_c1_subseq_on_torus_slab`: Arzelà–Ascoli
  extraction for periodic functions with uniform value and spatial-gradient Hölder bounds.
- `PaperLib.PassiveScalarTransport.exists_diagonal_subseq`: diagonal subsequence extraction across
  a countable family of sequentially compact stages.
-/

public section

open Filter Set Metric MeasureTheory UnitAddTorus
open TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped NNReal ENNReal ContDiff Topology BoundedContinuousFunction

namespace PaperLib.PassiveScalarTransport

variable {d : ℕ}

/-! ### Geometry of `EuclideanSpace ℝ (Fin d)` and `ℤ^d`-periodicity -/

/-- Canonical Hölder exponent `α = 1 / 2` for parabolic Schauder theory. -/
noncomputable def halfNN : ℝ≥0 := ⟨1 / 2, by positivity⟩

lemma halfNN_pos : (0 : ℝ≥0) < halfNN := by
  change (0 : ℝ) < 1 / 2; norm_num

lemma halfNN_lt_one : halfNN < 1 := by
  change (1 / 2 : ℝ) < 1; norm_num

lemma halfNN_le_one : halfNN ≤ 1 := halfNN_lt_one.le

/-- Continuous linear equivalence between `EuclideanSpace ℝ (Fin d)` and `Fin d → ℝ`. -/
noncomputable def eucToPiCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Continuous linear equivalence between `Fin d → ℝ` and `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def piToEucCLM : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma eucToPiCLM_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    eucToPiCLM x i = x i := by
  simp [eucToPiCLM]

@[simp] lemma piToEucCLM_apply (y : Fin d → ℝ) (i : Fin d) :
    piToEucCLM y i = y i := by
  simp [piToEucCLM]

@[simp] lemma eucToPiCLM_piToEucCLM (y : Fin d → ℝ) : eucToPiCLM (piToEucCLM y) = y := by
  ext i; simp

@[simp] lemma piToEucCLM_eucToPiCLM (x : EuclideanSpace ℝ (Fin d)) :
    piToEucCLM (eucToPiCLM x) = x := by
  ext i; simp

/-- Integer lattice vector in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def intVec (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  piToEucCLM (fun i ↦ (z i : ℝ))

@[simp] lemma intVec_apply (z : Fin d → ℤ) (i : Fin d) : intVec z i = (z i : ℝ) := by
  simp [intVec]

@[simp] lemma mk_intVec (z : Fin d → ℤ) :
    UnitAddTorus.mk (eucToPiCLM (intVec z)) = 0 := by
  ext i
  change ((z i : ℝ) : UnitAddCircle) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨z i, by simp⟩

lemma mk_add_intVec (x : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℤ) :
    UnitAddTorus.mk (eucToPiCLM (x + intVec z)) = UnitAddTorus.mk (eucToPiCLM x) := by
  ext i
  change ((eucToPiCLM (x + intVec z) i : ℝ) : UnitAddCircle) =
    ((eucToPiCLM x i : ℝ) : UnitAddCircle)
  simp only [eucToPiCLM_apply, PiLp.add_apply, intVec_apply]
  rw [QuotientAddGroup.mk_add]
  have hz : ((z i : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨z i, by simp⟩
  rw [hz, add_zero]

lemma mk_eq_mk_iff {y₁ y₂ : Fin d → ℝ} :
    UnitAddTorus.mk y₁ = UnitAddTorus.mk y₂ ↔
      ∃ z : Fin d → ℤ, ∀ i, y₂ i = y₁ i + (z i : ℝ) := by
  constructor
  · intro h
    have hcoord : ∀ i : Fin d, ∃ k : ℤ, y₂ i = y₁ i + (k : ℝ) := fun i ↦ by
      have hi : (y₁ i : UnitAddCircle) = (y₂ i : UnitAddCircle) := congrFun h i
      rw [QuotientAddGroup.eq] at hi
      rcases hi with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      linarith
    exact ⟨fun i ↦ (hcoord i).choose, fun i ↦ (hcoord i).choose_spec⟩
  · rintro ⟨z, hz⟩
    have heq : y₂ = eucToPiCLM (piToEucCLM y₁ + intVec z) := by
      ext i; simp [hz i]
    rw [heq, mk_add_intVec, eucToPiCLM_piToEucCLM]

/-- Compact unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

lemma isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : unitCube d = piToEucCLM '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      exact ⟨eucToPiCLM x, fun i _ ↦ by simpa using hx i, piToEucCLM_eucToPiCLM x⟩
    · rintro ⟨y, hy, rfl⟩ i
      simpa using hy i (Set.mem_univ i)
  rw [heq]
  exact hpi.image piToEucCLM.continuous

private instance instCompactSpaceUnitCube (d : ℕ) : CompactSpace (unitCube d) :=
  isCompact_iff_compactSpace.mp (isCompact_unitCube d)

lemma exists_unitCube_shift (x : EuclideanSpace ℝ (Fin d)) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℤ),
      x₀ ∈ unitCube d ∧ x = x₀ + intVec z := by
  refine ⟨piToEucCLM (fun i ↦ Int.fract (x i)), fun i ↦ ⌊x i⌋, ?_, ?_⟩
  · intro i
    rw [piToEucCLM_apply]
    exact ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩
  · ext i
    simp only [PiLp.add_apply, piToEucCLM_apply, intVec_apply]
    linarith [Int.fract_add_floor (x i)]

/-- Chosen Euclidean representative in `[0, 1]^d` for each torus point. -/
noncomputable def torusRep (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (exists_unitCube_shift (piToEucCLM (surjective_mk x).choose)).choose

lemma torusRep_mem_unitCube (x : UnitAddTorus (Fin d)) : torusRep x ∈ unitCube d :=
  (exists_unitCube_shift (piToEucCLM (surjective_mk x).choose)).choose_spec.choose_spec.1

lemma mk_torusRep (x : UnitAddTorus (Fin d)) :
    UnitAddTorus.mk (eucToPiCLM (torusRep x)) = x := by
  set y := (surjective_mk x).choose
  have hy : UnitAddTorus.mk y = x := (surjective_mk x).choose_spec
  set x₀ := (exists_unitCube_shift (piToEucCLM y)).choose
  set z := (exists_unitCube_shift (piToEucCLM y)).choose_spec.choose
  have hshift : piToEucCLM y = x₀ + intVec z :=
    (exists_unitCube_shift (piToEucCLM y)).choose_spec.choose_spec.2
  have hmk : UnitAddTorus.mk (eucToPiCLM (piToEucCLM y)) = UnitAddTorus.mk (eucToPiCLM x₀) := by
    rw [hshift, mk_add_intVec]
  simpa [torusRep, x₀, hy] using hmk.symm

/-! ### Lifting smooth periodic functions to TauCeti Hölder spaces -/

private lemma memHolder_half_of_lipschitzWith_of_bound {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {f : X → Y} {K : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hK : LipschitzWith K f) (hfM : ∀ x, ‖f x‖ ≤ M) : MemHolder halfNN f := by
  let C : ℝ≥0 := max K ⟨2 * M, by positivity⟩
  refine HolderWith.memHolder (C := C) fun x y ↦ ?_
  rw [edist_dist, edist_dist]
  have hd : dist (f x) (f y) ≤ (C : ℝ) * (dist x y) ^ (halfNN : ℝ) := by
    have hα0 : (0 : ℝ) < halfNN := halfNN_pos
    have hα1 : (halfNN : ℝ) ≤ 1 := halfNN_le_one
    rcases le_total (dist x y) 1 with hle | hge
    · have hr : dist x y ≤ (dist x y) ^ (halfNN : ℝ) := by
        rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hα0.ne']
        · calc dist x y = (dist x y) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (dist x y) ^ (halfNN : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hle hα1
      calc dist (f x) (f y) ≤ K * dist x y := hK.dist_le_mul x y
        _ ≤ C * (dist x y) ^ (halfNN : ℝ) := by
          gcongr
          exact le_max_left _ _
    · have hr : 1 ≤ (dist x y) ^ (halfNN : ℝ) := Real.one_le_rpow hge hα0.le
      have h2M : dist (f x) (f y) ≤ 2 * M := by
        rw [dist_eq_norm]
        calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hfM x) (hfM y)
          _ = 2 * M := by ring
      calc dist (f x) (f y) ≤ 2 * M := h2M
        _ = (2 * M) * 1 := (mul_one _).symm
        _ ≤ C * (dist x y) ^ (halfNN : ℝ) := by
          gcongr
          exact le_max_right K ⟨2 * M, by positivity⟩
  calc ENNReal.ofReal (dist (f x) (f y))
      ≤ ENNReal.ofReal ((C : ℝ) * dist x y ^ (halfNN : ℝ)) := ENNReal.ofReal_le_ofReal hd
    _ = ENNReal.ofReal (C : ℝ) * ENNReal.ofReal (dist x y ^ (halfNN : ℝ)) :=
        ENNReal.ofReal_mul C.coe_nonneg
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (halfNN : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg dist_nonneg halfNN.coe_nonneg]

/-- Lift a smooth periodic function `g₀` on `𝕋^d` to `C_b^{2, 1/2}(ℝ^d)`. -/
noncomputable def periodicLiftCkHolder (g₀ : UnitAddTorus (Fin d) → ℝ)
    (hg₀ : IsSmoothTorus (⊤ : ℕ∞) g₀) :
    CkHolderSpace 2 halfNN (EuclideanSpace ℝ (Fin d)) ℝ :=
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ g₀ (UnitAddTorus.mk (eucToPiCLM x))
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G :=
    (isSmoothTorus_iff.mp hg₀).comp eucToPiCLM.contDiff
  have hG_per : ∀ (z : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)), G (x + intVec z) = G x :=
    fun z x ↦ by simp only [G, mk_add_intVec]
  have hiter_per : ∀ (k : ℕ) (z : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ k G (x + intVec z) = iteratedFDeriv ℝ k G x := fun k z x ↦ by
    have hcomp : (fun y ↦ G (y + intVec z)) = G := funext (hG_per z)
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := G) k (intVec z) x
    rw [hcomp] at h1
    exact h1.symm
  have hbdd_all : ∀ k : ℕ, ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k G x‖ ≤ C := fun k ↦ by
    have hcont : Continuous (iteratedFDeriv ℝ k G) :=
      hG_smooth.continuous_iteratedFDeriv (by simp)
    obtain ⟨C, hC⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
    obtain ⟨x₀, z, hx₀, rfl⟩ := exists_unitCube_shift x
    rw [hiter_per k z x₀]
    exact (hC x₀ hx₀).trans (le_max_left _ _)
  have hbdd2 : ∀ i ≤ 2, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i G x‖ ≤ C := fun i _ ↦ by
    obtain ⟨C, _, hC⟩ := hbdd_all i; exact ⟨C, hC⟩
  have hholder2 : MemHolder halfNN (iteratedFDeriv ℝ 2 G) := by
    obtain ⟨M, hM, hM_bd⟩ := hbdd_all 2
    obtain ⟨K, hK, hK_bd⟩ := hbdd_all 3
    let Knn : ℝ≥0 := ⟨K, hK⟩
    have hlip : LipschitzWith Knn (iteratedFDeriv ℝ 2 G) := by
      refine lipschitzWith_of_nnNorm_fderiv_le
        (hG_smooth.differentiable_iteratedFDeriv (m := 2)
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)))
        fun x ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv]
      exact hK_bd x
    exact memHolder_half_of_lipschitzWith_of_bound hM hlip hM_bd
  CkHolderSpace.ofContDiff G (hG_smooth.of_le (by simp)) hbdd2 hholder2

@[simp] lemma periodicLiftCkHolder_apply (g₀ : UnitAddTorus (Fin d) → ℝ)
    (hg₀ : IsSmoothTorus (⊤ : ℕ∞) g₀) (x : EuclideanSpace ℝ (Fin d)) :
    periodicLiftCkHolder g₀ hg₀ x = g₀ (UnitAddTorus.mk (eucToPiCLM x)) := by
  simp [periodicLiftCkHolder]

lemma periodicLiftCkHolder_translate (g₀ : UnitAddTorus (Fin d) → ℝ)
    (hg₀ : IsSmoothTorus (⊤ : ℕ∞) g₀) (z : Fin d → ℤ) :
    CkHolderSpace.translateLIE 2 halfNN ℝ (intVec z) (periodicLiftCkHolder g₀ hg₀) =
      periodicLiftCkHolder g₀ hg₀ := by
  ext x
  simp [CkHolderSpace.translateLIE_apply, periodicLiftCkHolder_apply]

/-- Lift a globally `C¹` periodic function `v` on `[a, a + L] × 𝕋^d`
to `HolderSpace halfNN (slab 0 L) ℝ`. -/
noncomputable def periodicLiftSlabHolder (a : ℝ) {L : ℝ} (hL : 0 < L)
    (v : ℝ → UnitAddTorus (Fin d) → ℝ)
    (hv : ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ v p.1 (UnitAddTorus.mk p.2))) :
    HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 L) ℝ :=
  let V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ v p.1 (UnitAddTorus.mk (eucToPiCLM p.2))
  have hV_cd : ContDiff ℝ 1 V :=
    hv.comp (contDiff_fst.prodMk (eucToPiCLM.contDiff.comp contDiff_snd))
  have hV_per : ∀ (z : Fin d → ℤ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      V (t, x + intVec z) = V (t, x) := fun z t x ↦ by simp only [V, mk_add_intVec]
  have hDf_per : ∀ (z : Fin d → ℤ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      fderiv ℝ V (t, x + intVec z) = fderiv ℝ V (t, x) := fun z t x ↦ by
    have htr :
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ V (p + ((0 : ℝ), intVec z))) = V := by
      ext ⟨s, y⟩; simpa using hV_per z s y
    have hf := fderiv_comp_add_right (𝕜 := ℝ) ((0 : ℝ), intVec z) (f := V) (x := (t, x))
    rw [htr] at hf
    simpa using hf.symm
  have hK_box : IsCompact (Set.Icc a (a + L) ×ˢ unitCube d) :=
    isCompact_Icc.prod (isCompact_unitCube d)
  have hM_ex : ∃ M ≥ 0, ∀ t ∈ Set.Icc a (a + L), ∀ x : EuclideanSpace ℝ (Fin d),
      ‖V (t, x)‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK_box.exists_bound_of_continuousOn hV_cd.continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t ht x ↦ ?_⟩
    obtain ⟨x₀, z, hx₀, rfl⟩ := exists_unitCube_shift x
    rw [hV_per z t x₀]
    exact (hM (t, x₀) ⟨ht, hx₀⟩).trans (le_max_left _ _)
  have hD_ex : ∃ K ≥ 0, ∀ t ∈ Set.Icc a (a + L), ∀ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ V (t, x)‖ ≤ K := by
    have hcontD : Continuous (fderiv ℝ V) := hV_cd.continuous_fderiv (by simp)
    obtain ⟨K, hK⟩ := hK_box.exists_bound_of_continuousOn hcontD.continuousOn
    refine ⟨max K 0, le_max_right _ _, fun t ht x ↦ ?_⟩
    obtain ⟨x₀, z, hx₀, rfl⟩ := exists_unitCube_shift x
    rw [hDf_per z t x₀]
    exact (hK (t, x₀) ⟨ht, hx₀⟩).trans (le_max_left _ _)
  let M : ℝ := hM_ex.choose
  have hM0 : 0 ≤ M := hM_ex.choose_spec.1
  have hM_bd : ∀ t ∈ Set.Icc a (a + L), ∀ x, ‖V (t, x)‖ ≤ M := hM_ex.choose_spec.2
  let K : ℝ := hD_ex.choose
  have hK0 : 0 ≤ K := hD_ex.choose_spec.1
  have hK_bd : ∀ t ∈ Set.Icc a (a + L), ∀ x, ‖fderiv ℝ V (t, x)‖ ≤ K :=
    hD_ex.choose_spec.2
  let f : slab (E := EuclideanSpace ℝ (Fin d)) 0 L → ℝ := fun p ↦
    V (a + (slabTime p : ℝ), (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space)
  have hf_cont : Continuous f :=
    hV_cd.continuous.comp
      ((continuous_const.add (continuous_subtype_val.comp continuous_slabTime)).prodMk
        (continuous_space.comp
          (continuous_subtype_val (p := (· ∈ slab (E := EuclideanSpace ℝ (Fin d)) 0 L)))))
  have hf_bd : ∀ p, ‖f p‖ ≤ M := fun p ↦ by
    have hp := (slabTime p).2
    exact hM_bd _ ⟨by linarith [hp.1], by linarith [hp.2]⟩ _
  have hf_lip : LipschitzWith ⟨K * (1 + Real.sqrt L), by positivity⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    have hp := (slabTime p).2
    have hq := (slabTime q).2
    have hconv : Convex ℝ
        (Set.Icc a (a + L) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      (convex_Icc a (a + L)).prod convex_univ
    let Knn : ℝ≥0 := ⟨K, hK0⟩
    have hlipV : LipschitzOnWith Knn V
        (Set.Icc a (a + L) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      hconv.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z _ ↦ hV_cd.differentiable (by simp) z)
        (fun z hz ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hK_bd z.1 hz.1 z.2)
    have hdistV := hlipV.dist_le_mul
      (x := (a + (slabTime p : ℝ), (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space))
      (y := (a + (slabTime q : ℝ), (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space))
      ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, Set.mem_univ _⟩
      ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, Set.mem_univ _⟩
    have hdt_le : dist (a + (slabTime p : ℝ)) (a + (slabTime q : ℝ)) ≤
        Real.sqrt L * Real.sqrt (dist (slabTime p : ℝ) (slabTime q : ℝ)) := by
      rw [dist_add_left]
      have hdL : dist (slabTime p : ℝ) (slabTime q : ℝ) ≤ L := by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
      calc dist (slabTime p : ℝ) (slabTime q : ℝ)
          = Real.sqrt (dist (slabTime p : ℝ) (slabTime q : ℝ)) *
              Real.sqrt (dist (slabTime p : ℝ) (slabTime q : ℝ)) :=
            (Real.mul_self_sqrt dist_nonneg).symm
        _ ≤ Real.sqrt L * Real.sqrt (dist (slabTime p : ℝ) (slabTime q : ℝ)) := by
            gcongr
    have hprod_le :
        dist (a + (slabTime p : ℝ), (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space)
          (a + (slabTime q : ℝ), (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space) ≤
        (1 + Real.sqrt L) * dist p q := by
      rw [Prod.dist_eq, Subtype.dist_eq, ParabolicSpaceTime.dist_eq]
      have hsq : Real.sqrt (dist (slabTime p : ℝ) (slabTime q : ℝ)) =
          Real.sqrt |(p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time -
            (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time| := by
        simp only [coe_slabTime, Real.dist_eq]
      rw [← hsq]
      refine max_le ?_ ?_
      · calc dist (a + (slabTime p : ℝ)) (a + (slabTime q : ℝ))
            ≤ Real.sqrt L * Real.sqrt (dist (slabTime p : ℝ) (slabTime q : ℝ)) := hdt_le
          _ ≤ (1 + Real.sqrt L) *
              (dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
                  (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space +
                Real.sqrt (dist (slabTime p : ℝ) (slabTime q : ℝ))) := by
              nlinarith [dist_nonneg
                (x := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space)
                (y := (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space),
                Real.sqrt_nonneg (dist (slabTime p : ℝ) (slabTime q : ℝ)), Real.sqrt_nonneg L]
      · nlinarith [dist_nonneg
          (x := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space)
          (y := (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space),
          Real.sqrt_nonneg (dist (slabTime p : ℝ) (slabTime q : ℝ)), Real.sqrt_nonneg L]
    calc dist (f p) (f q)
        ≤ K * dist
            (a + (slabTime p : ℝ), (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space)
            (a + (slabTime q : ℝ), (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space) :=
          hdistV
      _ ≤ K * ((1 + Real.sqrt L) * dist p q) := mul_le_mul_of_nonneg_left hprod_le hK0
      _ = (K * (1 + Real.sqrt L)) * dist p q := by ring
  let bcf : slab (E := EuclideanSpace ℝ (Fin d)) 0 L →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hf_cont M hf_bd
  HolderSpace.ofBoundedContinuousFunction bcf
    (memHolder_half_of_lipschitzWith_of_bound hM0 hf_lip hf_bd)

@[simp] lemma periodicLiftSlabHolder_apply (a : ℝ) {L : ℝ} (hL : 0 < L)
    (v : ℝ → UnitAddTorus (Fin d) → ℝ)
    (hv : ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ v p.1 (UnitAddTorus.mk p.2)))
    (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 L) :
    periodicLiftSlabHolder a hL v hv p =
      v (a + (slabTime p : ℝ))
        (UnitAddTorus.mk (eucToPiCLM (p : ParabolicSpaceTime _).space)) := by
  simp [periodicLiftSlabHolder]

lemma periodicLiftSlabHolder_translate (a : ℝ) {L : ℝ} (hL : 0 < L)
    (v : ℝ → UnitAddTorus (Fin d) → ℝ)
    (hv : ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ v p.1 (UnitAddTorus.mk p.2)))
    (z : Fin d → ℤ) :
    HolderSpace.compIsometryEquivLIE halfNN ℝ
        (slabSpaceIsometryEquiv (IsometryEquiv.addRight (intVec z)))
        (periodicLiftSlabHolder a hL v hv) =
      periodicLiftSlabHolder a hL v hv := by
  ext p
  rw [HolderSpace.compIsometryEquivLIE_apply, periodicLiftSlabHolder_apply,
    periodicLiftSlabHolder_apply, slabSpaceIsometryEquiv_apply, slabTime_slabSpaceMap]
  have hsp : ((slabSpaceMap (IsometryEquiv.addRight (intVec z)) p :
        ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space) =
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space + intVec z := by
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    simp [slabSpaceMap_slabMk]
  rw [hsp, mk_add_intVec]

/-! ### Time shift on `ParabolicC2HolderSpace` -/

/-- Isometric time shift from `slab 0 L'` into `slab 0 L` via `τ ↦ τ + t₀`. -/
noncomputable def slabTimeShift {E : Type*}
    {t₀ L' L : ℝ} (ht₀ : 0 ≤ t₀) (hL' : t₀ + L' ≤ L) :
    slab (E := E) 0 L' → slab (E := E) 0 L :=
  fun p ↦ slabMk (p : ParabolicSpaceTime E).space
    ⟨(slabTime p : ℝ) + t₀,
      by linarith [(slabTime p).2.1], by linarith [(slabTime p).2.2]⟩

@[simp] lemma slabTimeShift_slabMk {E : Type*}
    {t₀ L' L : ℝ} (ht₀ : 0 ≤ t₀) (hL' : t₀ + L' ≤ L) (x : E) (t : Set.Icc 0 L') :
    slabTimeShift ht₀ hL' (slabMk x t) =
      slabMk x ⟨(t : ℝ) + t₀, by linarith [t.2.1], by linarith [t.2.2]⟩ := by
  unfold slabTimeShift
  congr 1
  · exact space_slabMk x t
  · ext; simp [slabTime_slabMk]

lemma lipschitzWith_slabTimeShift {E : Type*} [PseudoEMetricSpace E]
    {t₀ L' L : ℝ} (ht₀ : 0 ≤ t₀) (hL' : t₀ + L' ≤ L) :
    LipschitzWith 1 (slabTimeShift (E := E) ht₀ hL') :=
  LipschitzWith.of_edist_le fun p q ↦ by
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    obtain ⟨y, s, rfl⟩ : ∃ y s, slabMk y s = q := ⟨_, _, slabMk_space_slabTime q⟩
    rw [slabTimeShift_slabMk, slabTimeShift_slabMk, edist_slabMk, edist_slabMk]
    simp [Subtype.edist_eq, edist_add_right]

/-- Time-shifted restriction of a `ParabolicC2HolderSpace` element from `[0, L]` to `[0, L']`. -/
noncomputable def parabolicTimeShift {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}
    {t₀ L' L : ℝ} (ht₀ : 0 ≤ t₀) (hL' : t₀ + L' ≤ L) (hL'_pos : 0 < L') (hL : 0 < L)
    (u : ParabolicC2HolderSpace α E F hL) :
    ParabolicC2HolderSpace α E F hL'_pos :=
  let sh := slabTimeShift (E := E) ht₀ hL'
  have hsh_lip : LipschitzWith 1 sh := lipschitzWith_slabTimeShift ht₀ hL'
  ParabolicC2HolderSpace.mk
    ((valueL u).compContinuous ⟨sh, hsh_lip.continuous⟩)
    ((spatialFDerivL u).compContinuous ⟨sh, hsh_lip.continuous⟩)
    (HolderSpace.compLipschitzL _ hsh_lip (spatialSecondFDerivL u))
    (HolderSpace.compLipschitzL _ hsh_lip (timeDerivL u))
    (fun t x ↦ by
      simpa [sh] using
        u.hasSpatialFDerivAt ⟨(t : ℝ) + t₀, by linarith [t.2.1], by linarith [t.2.2]⟩ x)
    (fun t x ↦ by
      simpa [sh] using
        u.hasSpatialSecondFDerivAt
          ⟨(t : ℝ) + t₀, by linarith [t.2.1], by linarith [t.2.2]⟩ x)
    (fun x t ↦ by
      have ht_mem : (t : ℝ) + t₀ ∈ Set.Icc 0 L :=
        ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      have hu : HasDerivWithinAt (timeExtension hL.le u x)
          (timeDerivL u (slabMk x ⟨(t : ℝ) + t₀, ht_mem⟩))
          (Set.Icc 0 L) ((t : ℝ) + t₀) :=
        u.hasTimeDerivWithinAt x ⟨(t : ℝ) + t₀, ht_mem⟩
      have hadd : HasDerivWithinAt (fun s : ℝ ↦ s + t₀) 1 (Set.Icc 0 L') (t : ℝ) :=
        ((hasDerivAt_id (t : ℝ)).add_const t₀).hasDerivWithinAt
      have hmaps : Set.MapsTo (fun s : ℝ ↦ s + t₀) (Set.Icc 0 L') (Set.Icc 0 L) :=
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hcomp := hu.scomp (t : ℝ) hadd hmaps
      rw [one_smul] at hcomp
      rw [HolderSpace.compLipschitzL_apply]
      dsimp only [sh]
      rw [slabTimeShift_slabMk]
      refine hcomp.congr_of_mem (fun s hs ↦ ?_) t.2
      simp only [Function.comp_def, timeExtension_def,
        BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, valueL_apply,
        sh, Set.projIcc_of_mem hL'_pos.le hs, Set.projIcc_of_mem hL.le (hmaps hs),
        slabTimeShift_slabMk])

@[simp] lemma parabolicTimeShift_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}
    {t₀ L' L : ℝ} (ht₀ : 0 ≤ t₀) (hL' : t₀ + L' ≤ L) (hL'_pos : 0 < L') (hL : 0 < L)
    (u : ParabolicC2HolderSpace α E F hL) (p : slab (E := E) 0 L') :
    parabolicTimeShift ht₀ hL' hL'_pos hL u p = u (slabTimeShift ht₀ hL' p) := by
  simp [parabolicTimeShift]

@[simp] lemma spatialFDerivL_parabolicTimeShift {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}
    {t₀ L' L : ℝ} (ht₀ : 0 ≤ t₀) (hL' : t₀ + L' ≤ L) (hL'_pos : 0 < L') (hL : 0 < L)
    (u : ParabolicC2HolderSpace α E F hL) (p : slab (E := E) 0 L') :
    spatialFDerivL (parabolicTimeShift ht₀ hL' hL'_pos hL u) p =
      spatialFDerivL u (slabTimeShift ht₀ hL' p) := by
  simp [parabolicTimeShift]

@[simp] lemma spatialSecondFDerivL_parabolicTimeShift {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}
    {t₀ L' L : ℝ} (ht₀ : 0 ≤ t₀) (hL' : t₀ + L' ≤ L) (hL'_pos : 0 < L') (hL : 0 < L)
    (u : ParabolicC2HolderSpace α E F hL) (p : slab (E := E) 0 L') :
    spatialSecondFDerivL (parabolicTimeShift ht₀ hL' hL'_pos hL u) p =
      spatialSecondFDerivL u (slabTimeShift ht₀ hL' p) := by
  simp [parabolicTimeShift]

@[simp] lemma timeDerivL_parabolicTimeShift {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}
    {t₀ L' L : ℝ} (ht₀ : 0 ≤ t₀) (hL' : t₀ + L' ≤ L) (hL'_pos : 0 < L') (hL : 0 < L)
    (u : ParabolicC2HolderSpace α E F hL) (p : slab (E := E) 0 L') :
    timeDerivL (parabolicTimeShift ht₀ hL' hL'_pos hL u) p =
      timeDerivL u (slabTimeShift ht₀ hL' p) := by
  simp [parabolicTimeShift]

/-! ### Classical periodic advection-diffusion solver via TauCeti -/

/-- Constant diagonal diffusion matrix `a i j = κ δ_{ij}` in `HolderSpace halfNN`. -/
noncomputable def diffCoeff (d : ℕ) (κ : ℝ) {t₀ t₁ : ℝ} :
    Fin d → Fin d → HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ :=
  fun i j ↦ HolderSpace.const (if i = j then κ else 0)

lemma diffCoeff_quadraticForm (κ : ℝ) {t₀ t₁ : ℝ}
    (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) (ξ : EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j ↦ diffCoeff d κ (t₀ := t₀) (t₁ := t₁) i j p).toQuadraticForm' ξ =
      κ * ‖ξ‖ ^ 2 := by
  have hmat : (Matrix.of fun i j : Fin d ↦ diffCoeff d κ (t₀ := t₀) (t₁ := t₁) i j p) =
      κ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    simp [diffCoeff, Matrix.one_apply]
  rw [hmat, TauCeti.PDE.toQuadraticForm'_smul_one]

private lemma euclideanParabolicOperatorL_ad_apply {t₀ L κ : ℝ} (hL : 0 < L)
    {v : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hv : ∀ i : Fin d,
      ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ v p.1 (UnitAddTorus.mk p.2) i))
    (w : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hL)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 L) :
    euclideanParabolicOperatorL halfNN_le_one (diffCoeff d κ)
        (fun i ↦ -periodicLiftSlabHolder t₀ hL (fun t x ↦ v t x i) (hv i)) 0 w p =
      timeDerivL w p -
        (κ * (∑ i : Fin d, spatialSecondFDerivL w p
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) -
          ∑ i : Fin d, v (t₀ + (slabTime p : ℝ))
            (UnitAddTorus.mk (eucToPiCLM (p : ParabolicSpaceTime _).space)) i *
              spatialFDerivL w p (EuclideanSpace.single i 1)) := by
  rw [euclideanParabolicOperatorL_apply]
  simp only [HolderSpace.zero_apply, zero_mul, add_zero]
  have hsum2 : (∑ i : Fin d, ∑ j : Fin d, diffCoeff d κ i j p *
        spatialSecondFDerivL w p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      κ * ∑ i : Fin d, spatialSecondFDerivL w p
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [diffCoeff]
    · intro j _ hji; simp [diffCoeff, hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum1 : (∑ i : Fin d,
        (-periodicLiftSlabHolder t₀ hL (fun t x ↦ v t x i) (hv i)) p *
          spatialFDerivL w p (EuclideanSpace.single i 1)) =
      -∑ i : Fin d, v (t₀ + (slabTime p : ℝ))
        (UnitAddTorus.mk (eucToPiCLM (p : ParabolicSpaceTime _).space)) i *
          spatialFDerivL w p (EuclideanSpace.single i 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [HolderSpace.neg_apply, periodicLiftSlabHolder_apply]
  rw [hsum2, hsum1]
  ring

/-- Packaged classical periodic parabolic solution on `[a, b] × 𝕋^d` together with its lifted
TauCeti `ParabolicC2HolderSpace` solution on `ℝ^d × [0, b - a]`. -/
structure PeriodicParabolicSol (d : ℕ) (a b κ : ℝ) (hab : a < b)
    (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (g₀ : UnitAddTorus (Fin d) → ℝ) where
  /-- Lifted solution in `C_b^{2+1/2, 1+1/4}(ℝ^d × [0, b - a])`. -/
  lift : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ (sub_pos.mpr hab)
  /-- `ℤ^d`-spatial periodicity of the lifted solution. -/
  periodic : ∀ (z : Fin d → ℤ) (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 (b - a)),
    lift (slabSpaceMap (IsometryEquiv.addRight (intVec z)) p) = lift p
  /-- Initial condition `lift(x, 0) = g₀(mk x)`. -/
  init : ∀ x : EuclideanSpace ℝ (Fin d),
    lift (slabMk x ⟨0, left_mem_Icc.2 (sub_pos.mpr hab).le⟩) =
      g₀ (UnitAddTorus.mk (eucToPiCLM x))
  /-- Pointwise parabolic PDE on `ℝ^d × [0, b - a]`. -/
  pde : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 (b - a),
    timeDerivL lift p =
      κ * (∑ i : Fin d, spatialSecondFDerivL lift p
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) -
        ∑ i : Fin d, u (a + (slabTime p : ℝ))
          (UnitAddTorus.mk (eucToPiCLM (p : ParabolicSpaceTime _).space)) i *
            spatialFDerivL lift p (EuclideanSpace.single i 1)

/-- Torus-valued function descended from a `PeriodicParabolicSol` (clamped in time to `[a, b]`). -/
noncomputable def PeriodicParabolicSol.toTorus {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  S.lift (slabMk (torusRep x) (Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (t - a)))

lemma PeriodicParabolicSol.toTorus_mk {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) (t : ℝ) (y : Fin d → ℝ) :
    S.toTorus t (UnitAddTorus.mk y) =
      S.lift (slabMk (piToEucCLM y) (Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (t - a))) := by
  have hmk : UnitAddTorus.mk (eucToPiCLM (torusRep (UnitAddTorus.mk y))) = UnitAddTorus.mk y :=
    mk_torusRep (UnitAddTorus.mk y)
  obtain ⟨z, hz⟩ := mk_eq_mk_iff.mp hmk
  have heq : piToEucCLM y = torusRep (UnitAddTorus.mk y) + intVec z := by
    ext i; simp [hz i]
  let τ := Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (t - a)
  rw [PeriodicParabolicSol.toTorus, heq]
  have hmap : slabMk (torusRep (UnitAddTorus.mk y) + intVec z) τ =
      slabSpaceMap (IsometryEquiv.addRight (intVec z)) (slabMk (torusRep (UnitAddTorus.mk y)) τ) :=
    (slabSpaceMap_slabMk (IsometryEquiv.addRight (intVec z)) (torusRep (UnitAddTorus.mk y)) τ).symm
  rw [hmap]
  exact (S.periodic z (slabMk (torusRep (UnitAddTorus.mk y)) τ)).symm

lemma PeriodicParabolicSol.toTorus_init {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) (x : UnitAddTorus (Fin d)) :
    S.toTorus a x = g₀ x := by
  obtain ⟨y, rfl⟩ := surjective_mk x
  rw [S.toTorus_mk]
  have h0 : Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (a - a) =
      ⟨0, left_mem_Icc.2 (sub_pos.mpr hab).le⟩ := by
    rw [sub_self]
    exact Set.projIcc_of_mem _ (left_mem_Icc.2 (sub_pos.mpr hab).le)
  rw [h0, S.init, eucToPiCLM_piToEucCLM]

lemma PeriodicParabolicSol.hasDerivAt_coordTranslate {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) (t : ℝ) (i : Fin d) (y : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ ↦ S.toTorus t (coordTranslate (UnitAddTorus.mk y) i s))
      (spatialFDerivL S.lift
        (slabMk (piToEucCLM y) (Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (t - a)))
        (EuclideanSpace.single i 1)) 0 := by
  let τ := Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (t - a)
  have hline : HasDerivAt (fun s : ℝ ↦ piToEucCLM y + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
      (piToEucCLM y)
  have hsp := S.lift.hasSpatialFDerivAt τ (piToEucCLM y + (0 : ℝ) • EuclideanSpace.single i 1)
  have hcomp := hsp.comp_hasDerivAt 0 hline
  have heq : ((fun x ↦ S.lift (slabMk x τ)) ∘
      fun s : ℝ ↦ piToEucCLM y + s • EuclideanSpace.single i (1 : ℝ)) =
      fun s : ℝ ↦ S.toTorus t (coordTranslate (UnitAddTorus.mk y) i s) := by
    ext s
    rw [Function.comp_def, coordTranslate_mk, S.toTorus_mk]
    have hvec : piToEucCLM y + s • EuclideanSpace.single i (1 : ℝ) =
        piToEucCLM (y + Pi.single i s) := by
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, piToEucCLM_apply, Pi.add_apply,
        EuclideanSpace.single]
      rcases eq_or_ne j i with rfl | hne
      · simp
      · simp [hne]
    dsimp only
    rw [hvec]
  simpa [heq] using hcomp

lemma PeriodicParabolicSol.differentiableCoord {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) (t : ℝ) (i : Fin d) :
    DifferentiableCoord i (S.toTorus t) := fun x ↦ by
  obtain ⟨y, rfl⟩ := surjective_mk x
  exact (S.hasDerivAt_coordTranslate t i y).differentiableAt

lemma PeriodicParabolicSol.coordPartialDeriv_mk {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) (t : ℝ) (i : Fin d) (y : Fin d → ℝ) :
    coordPartialDeriv i (S.toTorus t) (UnitAddTorus.mk y) =
      spatialFDerivL S.lift
        (slabMk (piToEucCLM y) (Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (t - a)))
        (EuclideanSpace.single i 1) :=
  (S.hasDerivAt_coordTranslate t i y).deriv

lemma PeriodicParabolicSol.hasDerivAt_coordTranslate_deriv {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) (t : ℝ) (i : Fin d) (y : Fin d → ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ coordPartialDeriv i (S.toTorus t) (coordTranslate (UnitAddTorus.mk y) i s))
      (spatialSecondFDerivL S.lift
        (slabMk (piToEucCLM y) (Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (t - a)))
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) 0 := by
  let τ := Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (t - a)
  have hline : HasDerivAt (fun s : ℝ ↦ piToEucCLM y + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
      (piToEucCLM y)
  have hsp2 :=
    S.lift.hasSpatialSecondFDerivAt τ (piToEucCLM y + (0 : ℝ) • EuclideanSpace.single i 1)
  have heval : HasFDerivAt
      (fun x ↦ spatialFDerivL S.lift (slabMk x τ) (EuclideanSpace.single i (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (spatialSecondFDerivL S.lift
          (slabMk (piToEucCLM y + (0 : ℝ) • EuclideanSpace.single i 1) τ)))
      (piToEucCLM y + (0 : ℝ) • EuclideanSpace.single i 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp _ hsp2
  have hcomp := heval.comp_hasDerivAt 0 hline
  have heq :
      ((fun x ↦ spatialFDerivL S.lift (slabMk x τ) (EuclideanSpace.single i (1 : ℝ))) ∘
      fun s : ℝ ↦ piToEucCLM y + s • EuclideanSpace.single i (1 : ℝ)) =
      fun s : ℝ ↦ coordPartialDeriv i (S.toTorus t)
        (coordTranslate (UnitAddTorus.mk y) i s) := by
    ext s
    rw [Function.comp_def, coordTranslate_mk, S.coordPartialDeriv_mk]
    have hvec : piToEucCLM y + s • EuclideanSpace.single i (1 : ℝ) =
        piToEucCLM (y + Pi.single i s) := by
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, piToEucCLM_apply, Pi.add_apply,
        EuclideanSpace.single]
      rcases eq_or_ne j i with rfl | hne
      · simp
      · simp [hne]
    dsimp only
    rw [hvec]
  simpa [heq] using hcomp

lemma PeriodicParabolicSol.differentiableCoord_deriv {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) (t : ℝ) (i : Fin d) :
    DifferentiableCoord i (coordPartialDeriv i (S.toTorus t)) := fun x ↦ by
  obtain ⟨y, rfl⟩ := surjective_mk x
  exact (S.hasDerivAt_coordTranslate_deriv t i y).differentiableAt

lemma PeriodicParabolicSol.coordPartialDeriv_coordPartialDeriv_mk {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) (t : ℝ) (i : Fin d) (y : Fin d → ℝ) :
    coordPartialDeriv i (coordPartialDeriv i (S.toTorus t)) (UnitAddTorus.mk y) =
      spatialSecondFDerivL S.lift
        (slabMk (piToEucCLM y) (Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (t - a)))
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
  (S.hasDerivAt_coordTranslate_deriv t i y).deriv

lemma PeriodicParabolicSol.continuous_toTorus {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) :
    Continuous (Function.uncurry S.toTorus) := by
  refine continuous_uncurry_of_continuous_lift ?_
  have heq : (fun p : ℝ × (Fin d → ℝ) ↦ S.toTorus p.1 (UnitAddTorus.mk p.2)) =
      fun p ↦ (valueL S.lift) (slabMk (piToEucCLM p.2)
        (Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (p.1 - a))) := by
    ext ⟨t, y⟩; exact S.toTorus_mk t y
  rw [heq]
  exact (valueL S.lift).continuous.comp (continuous_slabMk.comp
    ((piToEucCLM.continuous.comp continuous_snd).prodMk
      ((continuous_projIcc (h := (sub_pos.mpr hab).le)).comp
        (continuous_fst.sub continuous_const))))

lemma PeriodicParabolicSol.continuous_coordPartialDeriv {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) (i : Fin d) :
    Continuous (Function.uncurry fun t x ↦ coordPartialDeriv i (S.toTorus t) x) := by
  refine continuous_uncurry_of_continuous_lift ?_
  have heq : (fun p : ℝ × (Fin d → ℝ) ↦
        coordPartialDeriv i (S.toTorus p.1) (UnitAddTorus.mk p.2)) =
      fun p ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
        ((spatialFDerivL S.lift) (slabMk (piToEucCLM p.2)
          (Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (p.1 - a)))) := by
    ext ⟨t, y⟩; exact S.coordPartialDeriv_mk t i y
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
    ((spatialFDerivL S.lift).continuous.comp (continuous_slabMk.comp
      ((piToEucCLM.continuous.comp continuous_snd).prodMk
        ((continuous_projIcc (h := (sub_pos.mpr hab).le)).comp
          (continuous_fst.sub continuous_const)))))

lemma PeriodicParabolicSol.continuous_coordPartialDeriv_deriv {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) (i : Fin d) :
    Continuous
      (Function.uncurry fun t x ↦ coordPartialDeriv i (coordPartialDeriv i (S.toTorus t)) x) := by
  refine continuous_uncurry_of_continuous_lift ?_
  let ev := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ)))
  have heq : (fun p : ℝ × (Fin d → ℝ) ↦
        coordPartialDeriv i (coordPartialDeriv i (S.toTorus p.1)) (UnitAddTorus.mk p.2)) =
      fun p ↦ ev ((spatialSecondFDerivL S.lift).toBoundedContinuousFunction
        (slabMk (piToEucCLM p.2) (Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (p.1 - a)))) := by
    ext ⟨t, y⟩
    simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
    exact S.coordPartialDeriv_coordPartialDeriv_mk t i y
  rw [heq]
  exact ev.continuous.comp
    ((spatialSecondFDerivL S.lift).toBoundedContinuousFunction.continuous.comp
      (continuous_slabMk.comp ((piToEucCLM.continuous.comp continuous_snd).prodMk
        ((continuous_projIcc (h := (sub_pos.mpr hab).le)).comp
          (continuous_fst.sub continuous_const)))))

lemma PeriodicParabolicSol.hasDerivAt_time {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (x : UnitAddTorus (Fin d)) :
    HasDerivAt (fun s ↦ S.toTorus s x)
      (κ * laplacian (S.toTorus t) x - dotGrad (u t) (S.toTorus t) x) t := by
  obtain ⟨y, rfl⟩ := surjective_mk x
  let τ : Set.Icc 0 (b - a) := ⟨t - a, by linarith [ht.1], by linarith [ht.2]⟩
  have hnhds : Set.Icc 0 (b - a) ∈ nhds (t - a) :=
    Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have hd_inner : HasDerivAt (timeExtension (sub_pos.mpr hab).le S.lift (piToEucCLM y))
      (timeDerivL S.lift (slabMk (piToEucCLM y) τ)) (t - a) :=
    (S.lift.hasTimeDerivWithinAt (piToEucCLM y) τ).hasDerivAt hnhds
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ timeExtension (sub_pos.mpr hab).le S.lift (piToEucCLM y) (s - a))
      (timeDerivL S.lift (slabMk (piToEucCLM y) τ)) t :=
    hd_inner.comp_sub_const t a
  have heq : (fun s : ℝ ↦ timeExtension (sub_pos.mpr hab).le S.lift (piToEucCLM y) (s - a)) =
      fun s ↦ S.toTorus s (UnitAddTorus.mk y) := by
    ext s; rw [timeExtension_def, S.toTorus_mk]
  rw [heq] at hcomp
  have hpde := S.pde (slabMk (piToEucCLM y) τ)
  have hproj : Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (t - a) = τ :=
    Set.projIcc_of_mem _ τ.2
  have hlap : laplacian (S.toTorus t) (UnitAddTorus.mk y) =
      ∑ i : Fin d, spatialSecondFDerivL S.lift (slabMk (piToEucCLM y) τ)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [laplacian_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [S.coordPartialDeriv_coordPartialDeriv_mk, hproj]
  have hdot : dotGrad (u t) (S.toTorus t) (UnitAddTorus.mk y) =
      ∑ i : Fin d, u (a + (τ : ℝ)) (UnitAddTorus.mk y) i *
        spatialFDerivL S.lift (slabMk (piToEucCLM y) τ) (EuclideanSpace.single i 1) := by
    rw [dotGrad_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [S.coordPartialDeriv_mk, hproj]
    have ht_eq : a + (τ : ℝ) = t := by simp [τ]
    rw [ht_eq]
  rw [hlap, hdot]
  simpa [hpde, space_slabMk, slabTime_slabMk, eucToPiCLM_piToEucCLM] using hcomp

private noncomputable def solvePeriodicParabolicNN {a κ : ℝ} {L : ℝ≥0} (hL : (0 : ℝ) < L)
    (hκ : 0 < κ) {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu : ∀ i : Fin d,
      ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (UnitAddTorus.mk p.2) i))
    {g₀ : UnitAddTorus (Fin d) → ℝ} (hg₀ : IsSmoothTorus (⊤ : ℕ∞) g₀) :
    { lift : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hL //
      (∀ (z : Fin d → ℤ) (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 (L : ℝ)),
        lift (slabSpaceMap (IsometryEquiv.addRight (intVec z)) p) = lift p) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        lift (slabMk x ⟨0, left_mem_Icc.2 hL.le⟩) = g₀ (UnitAddTorus.mk (eucToPiCLM x))) ∧
      (∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 (L : ℝ),
        timeDerivL lift p =
          κ * (∑ i : Fin d, spatialSecondFDerivL lift p
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) -
            ∑ i : Fin d, u (a + (slabTime p : ℝ))
              (UnitAddTorus.mk (eucToPiCLM (p : ParabolicSpaceTime _).space)) i *
                spatialFDerivL lift p (EuclideanSpace.single i 1)) } :=
  let aC := diffCoeff d κ (t₀ := 0) (t₁ := (L : ℝ))
  let bC : Fin d → HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 (L : ℝ)) ℝ :=
    fun i ↦ -periodicLiftSlabHolder a hL (fun t x ↦ u t x i) (hu i)
  have ha_ell : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ (Fin d)),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ aC i j p).toQuadraticForm' ξ :=
    ⟨κ, hκ, fun p ξ ↦ by rw [diffCoeff_quadraticForm]⟩
  let gC := periodicLiftCkHolder g₀ hg₀
  let sol := (euclideanInitialDataCLE halfNN_pos halfNN_lt_one hL aC bC 0 ha_ell).symm (0, gC)
  ⟨sol,
    fun z p ↦ by
      have ha_inv : ∀ i j, HolderSpace.compIsometryEquivLIE halfNN ℝ
          (slabSpaceIsometryEquiv (a := 0) (b := (L : ℝ)) (IsometryEquiv.addRight (intVec z)))
          (aC i j) = aC i j :=
        fun i j ↦ by ext q; simp [aC, diffCoeff]
      have hb_inv : ∀ i, HolderSpace.compIsometryEquivLIE halfNN ℝ
          (slabSpaceIsometryEquiv (a := 0) (b := (L : ℝ)) (IsometryEquiv.addRight (intVec z)))
          (bC i) = bC i :=
        fun i ↦ by simp only [bC, map_neg, periodicLiftSlabHolder_translate]
      have hc_inv : HolderSpace.compIsometryEquivLIE halfNN ℝ
          (slabSpaceIsometryEquiv (a := 0) (b := (L : ℝ)) (IsometryEquiv.addRight (intVec z)))
          (0 : HolderSpace halfNN
            (slab (E := EuclideanSpace ℝ (Fin d)) 0 (L : ℝ)) ℝ) = 0 := by
        simp
      have htr := euclideanInitialDataCLE_symm_translate_of_invariant
        (hα₀ := halfNN_pos) (hα₁ := halfNN_lt_one) (hT := hL)
        (intVec z) ha_ell ha_inv hb_inv hc_inv 0 gC
      rw [map_zero, periodicLiftCkHolder_translate] at htr
      have hp := congrArg (fun w : ParabolicC2HolderSpace halfNN _ ℝ hL ↦ w p) htr.symm
      rw [translateLIE_apply] at hp
      exact hp,
    fun x ↦ by
      have h0 := euclideanInitialDataCLE_symm_apply_slabMk_zero
        (hα₀ := halfNN_pos) (hα₁ := halfNN_lt_one) (hT := hL)
        (a := aC) (b := bC) (c := 0) (ha := ha_ell) (0, gC) x
      exact h0.trans (periodicLiftCkHolder_apply g₀ hg₀ x),
    fun p ↦ by
      have hp := congrArg (fun w : HolderSpace halfNN _ ℝ ↦ w p)
        (euclideanParabolicOperatorL_euclideanInitialDataCLE_symm_apply
          (hα₀ := halfNN_pos) (hα₁ := halfNN_lt_one) (hT := hL)
          (a := aC) (b := bC) (c := 0) (ha := ha_ell) (0, gC))
      dsimp only at hp
      rw [HolderSpace.zero_apply] at hp
      have hval := euclideanParabolicOperatorL_ad_apply (t₀ := a) (κ := κ) hL hu sol p
      exact sub_eq_zero.mp (hval.symm.trans hp)⟩

/-- Solve the periodic advection-diffusion Cauchy problem `∂ₜθ + u · ∇θ = κ Δθ`
on `[a, b] × 𝕋^d` with smooth initial data `g₀` and globally `C¹` periodic velocity `u`. -/
noncomputable def solvePeriodicParabolic {a b κ : ℝ} (hab : a < b) (hκ : 0 < κ)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu : ∀ i : Fin d,
      ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (UnitAddTorus.mk p.2) i))
    {g₀ : UnitAddTorus (Fin d) → ℝ} (hg₀ : IsSmoothTorus (⊤ : ℕ∞) g₀) :
    PeriodicParabolicSol d a b κ hab u g₀ :=
  let res := solvePeriodicParabolicNN (L := NNReal.mk (b - a) (sub_pos.mpr hab).le)
    (sub_pos.mpr hab) hκ hu hg₀
  { lift := res.1
    periodic := res.2.1
    init := res.2.2.1
    pde := res.2.2.2 }

/-- Uniqueness on a prefix `[a, c] ⊆ [a, b]`: two periodic parabolic solutions with the same
initial data and velocities agreeing on `[a, c]` agree identically on `[a, c] × 𝕋^d`. -/
theorem solvePeriodicParabolic_eq_on_prefix {a c b κ : ℝ} (hac : a < c) (hcb : c ≤ b)
    (hκ : 0 < κ) {u₁ u₂ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu₁ : ∀ i : Fin d,
      ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u₁ p.1 (UnitAddTorus.mk p.2) i))
    (hu₂ : ∀ i : Fin d,
      ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u₂ p.1 (UnitAddTorus.mk p.2) i))
    (hagree : ∀ t ∈ Set.Icc a c, ∀ x, u₁ t x = u₂ t x)
    {g₀ : UnitAddTorus (Fin d) → ℝ} (hg₀ : IsSmoothTorus (⊤ : ℕ∞) g₀) :
    ∀ t ∈ Set.Icc a c, ∀ x : UnitAddTorus (Fin d),
      (solvePeriodicParabolic (hac.trans_le hcb) hκ hu₁ hg₀).toTorus t x =
        (solvePeriodicParabolic (hac.trans_le hcb) hκ hu₂ hg₀).toTorus t x := by
  set S₁ := solvePeriodicParabolic (hac.trans_le hcb) hκ hu₁ hg₀
  set S₂ := solvePeriodicParabolic (hac.trans_le hcb) hκ hu₂ hg₀
  have hcL : c - a ≤ b - a := by linarith
  have hc0 : 0 < c - a := sub_pos.mpr hac
  let w₁ := restrictL le_rfl hcL hc0 S₁.lift
  let w₂ := restrictL le_rfl hcL hc0 S₂.lift
  let aC := diffCoeff d κ (t₀ := 0) (t₁ := c - a)
  let bC : Fin d → HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 (c - a)) ℝ :=
    fun i ↦ -periodicLiftSlabHolder a hc0 (fun t x ↦ u₁ t x i) (hu₁ i)
  have heq : w₁ = w₂ := by
    refine eq_of_euclideanParabolicOperatorL_eq halfNN_le_one (a := aC) (b := bC) (c := 0)
      (fun p ξ ↦ by rw [diffCoeff_quadraticForm]; positivity) ?_ ?_
    · ext p
      have hp1 := S₁.pde (inclusion (slab_subset_slab le_rfl hcL) p)
      have hp2 := S₂.pde (inclusion (slab_subset_slab le_rfl hcL) p)
      have ht_mem : a + (slabTime p : ℝ) ∈ Set.Icc a c :=
        ⟨by linarith [(slabTime p).2.1], by linarith [(slabTime p).2.2]⟩
      have hu_eq : ∀ i, u₂ (a + (slabTime p : ℝ))
            (UnitAddTorus.mk (eucToPiCLM (p : ParabolicSpaceTime _).space)) i =
          u₁ (a + (slabTime p : ℝ))
            (UnitAddTorus.mk (eucToPiCLM (p : ParabolicSpaceTime _).space)) i := fun i ↦
        congrFun (hagree _ ht_mem _).symm i
      have htime : (slabTime (inclusion (slab_subset_slab le_rfl hcL) p) : ℝ) =
          slabTime p := by simp [coe_slabTime]
      have hspace : ((inclusion (slab_subset_slab le_rfl hcL) p :
            ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space) =
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space := rfl
      have hP1 : euclideanParabolicOperatorL halfNN_le_one aC bC 0 w₁ p = 0 := by
        rw [euclideanParabolicOperatorL_ad_apply hc0 hu₁ w₁ p]
        simp only [w₁, timeDerivL_restrictL, spatialSecondFDerivL_restrictL,
          spatialFDerivL_restrictL]
        rw [htime, hspace] at hp1
        rw [hp1, sub_self]
      have hP2 : euclideanParabolicOperatorL halfNN_le_one aC bC 0 w₂ p = 0 := by
        rw [euclideanParabolicOperatorL_ad_apply hc0 hu₁ w₂ p]
        simp only [w₂, timeDerivL_restrictL, spatialSecondFDerivL_restrictL,
          spatialFDerivL_restrictL]
        rw [htime, hspace] at hp2
        simp_rw [hu_eq] at hp2
        rw [hp2, sub_self]
      rw [hP1, hP2]
    · intro x
      change restrictL le_rfl hcL hc0 S₁.lift (slabMk x ⟨0, left_mem_Icc.2 hc0.le⟩) =
        restrictL le_rfl hcL hc0 S₂.lift (slabMk x ⟨0, left_mem_Icc.2 hc0.le⟩)
      rw [restrictL_apply, restrictL_apply, inclusion_slabMk]
      exact (S₁.init x).trans (S₂.init x).symm
  intro t ht x
  obtain ⟨y, rfl⟩ := surjective_mk x
  rw [S₁.toTorus_mk, S₂.toTorus_mk]
  have hmem : t - a ∈ Set.Icc 0 (c - a) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem' : t - a ∈ Set.Icc 0 (b - a) := ⟨hmem.1, hmem.2.trans hcL⟩
  rw [Set.projIcc_of_mem _ hmem']
  have hpt := congrArg (fun w : ParabolicC2HolderSpace halfNN _ ℝ hc0 ↦
    w (slabMk (piToEucCLM y) ⟨t - a, hmem⟩)) heq
  change restrictL le_rfl hcL hc0 S₁.lift _ = restrictL le_rfl hcL hc0 S₂.lift _ at hpt
  rw [restrictL_apply, restrictL_apply, inclusion_slabMk] at hpt
  exact hpt

/-- Uniform `L^∞` maximum principle for `PeriodicParabolicSol`. -/
theorem PeriodicParabolicSol.abs_toTorus_le {a b κ M : ℝ} {hab : a < b} (hκ : 0 < κ)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu : ∀ i : Fin d,
      ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (UnitAddTorus.mk p.2) i))
    {g₀ : UnitAddTorus (Fin d) → ℝ} (S : PeriodicParabolicSol d a b κ hab u g₀)
    (hM : ∀ x : UnitAddTorus (Fin d), |g₀ x| ≤ M)
    (t : ℝ) (x : UnitAddTorus (Fin d)) : |S.toTorus t x| ≤ M := by
  let aC := diffCoeff d κ (t₀ := 0) (t₁ := b - a)
  let bC : Fin d → HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 (b - a)) ℝ :=
    fun i ↦ -periodicLiftSlabHolder a (sub_pos.mpr hab) (fun s z ↦ u s z i) (hu i)
  have hP0 : ∀ p,
      |euclideanParabolicOperatorL halfNN_le_one aC bC 0 S.lift p| ≤ 0 := fun p ↦ by
    rw [euclideanParabolicOperatorL_ad_apply (sub_pos.mpr hab) hu S.lift p, S.pde p, sub_self,
      abs_zero]
  have hbound := abs_le_exp_mul_mul_add_mul_of_abs_euclideanParabolicOperatorL_le halfNN_le_one
    (a := aC) (b := bC) (c := 0) (γ := 0) (M := M) (K := 0)
    (fun p ξ ↦ by rw [diffCoeff_quadraticForm]; positivity)
    (fun _ ↦ le_rfl) le_rfl S.lift hP0
    (fun y ↦ by rw [S.init]; exact hM _)
    (slabMk (torusRep x) (Set.projIcc 0 (b - a) (sub_pos.mpr hab).le (t - a)))
  simpa [PeriodicParabolicSol.toTorus] using hbound

/-- Positive-time uniform `C^{2+1/2, 1+1/4}` Hölder bound on `[t₁ + δ, b]` depending only on
`κ`, `t₁`, `b`, `δ`, the fixed velocity `u₀` on `[t₁, b]`, and the `L^∞` bound `M`. -/
theorem exists_positiveTime_holder_bound {a t₁ b δ κ M : ℝ}
    (hat₁ : a ≤ t₁) (ht₁b : t₁ < b) (hδ : 0 < δ) (hδb : δ < b - t₁) (hκ : 0 < κ)
    {u₀ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu₀ : ∀ i : Fin d,
      ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u₀ p.1 (UnitAddTorus.mk p.2) i)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
        {g₀ : UnitAddTorus (Fin d) → ℝ}
        (S : PeriodicParabolicSol d a b κ (hat₁.trans_lt ht₁b) u g₀),
        (∀ t ∈ Set.Icc t₁ b, ∀ x, u t x = u₀ t x) →
        (∀ t ∈ Set.Icc a b, ∀ x, |S.toTorus t x| ≤ M) →
        (∀ t ∈ Set.Icc (t₁ + δ) b, ∀ x : UnitAddTorus (Fin d),
          |S.toTorus t x| ≤ B ∧ ∀ i : Fin d, |coordPartialDeriv i (S.toTorus t) x| ≤ B) ∧
        (∀ t s, t ∈ Set.Icc (t₁ + δ) b → s ∈ Set.Icc (t₁ + δ) b →
          ∀ x y : EuclideanSpace ℝ (Fin d),
            |S.toTorus t (UnitAddTorus.mk (eucToPiCLM x)) -
                S.toTorus s (UnitAddTorus.mk (eucToPiCLM y))| ≤
              B * (dist x y + Real.sqrt (dist t s)) ^ (halfNN : ℝ) ∧
            ∀ i : Fin d,
              |coordPartialDeriv i (S.toTorus t) (UnitAddTorus.mk (eucToPiCLM x)) -
                  coordPartialDeriv i (S.toTorus s) (UnitAddTorus.mk (eucToPiCLM y))| ≤
                B * (dist x y + Real.sqrt (dist t s)) ^ (halfNN : ℝ)) := by
  let L' : ℝ≥0 := NNReal.mk (b - t₁) (sub_pos.mpr ht₁b).le
  have hL'_eq : (L' : ℝ) = b - t₁ := rfl
  have hL' : (0 : ℝ) < (L' : ℝ) := sub_pos.mpr ht₁b
  have hδL' : δ < (L' : ℝ) := hδb
  let aC := diffCoeff d κ (t₀ := 0) (t₁ := (L' : ℝ))
  let bC : Fin d → HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 (L' : ℝ)) ℝ :=
    fun i ↦ -periodicLiftSlabHolder t₁ hL' (fun t x ↦ u₀ t x i) (hu₀ i)
  let K : ℝ≥0 := ⟨κ + ∑ i : Fin d, ‖bC i‖, by positivity⟩
  obtain ⟨C, hC0, hest⟩ :=
    exists_rpow_mul_norm_restrictL_le_euclideanParabolicOperatorL (ι := Fin d)
      (α := halfNN) (lam := κ) (Lam := κ) halfNN_pos halfNN_lt_one hκ K L'
  have hδpow : 0 < δ ^ (1 + (halfNN : ℝ) / 2) := Real.rpow_pos_of_pos hδ _
  let B₀ : ℝ := (C * max M 0) / δ ^ (1 + (halfNN : ℝ) / 2)
  have hB₀ : 0 ≤ B₀ := div_nonneg (mul_nonneg hC0 (le_max_right M 0)) hδpow.le
  refine ⟨24 * B₀, by positivity, fun {u} {g₀} S hagree hM ↦ ?_⟩
  have hshift0 : 0 ≤ t₁ - a := sub_nonneg.mpr hat₁
  have hshift1 : (t₁ - a) + (L' : ℝ) ≤ b - a := by rw [hL'_eq]; linarith
  let w : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hL' :=
    parabolicTimeShift hshift0 hshift1 hL' (sub_pos.mpr (hat₁.trans_lt ht₁b)) S.lift
  have hPw : euclideanParabolicOperatorL halfNN_le_one aC bC 0 w = 0 := by
    ext p
    have hq := S.pde (slabTimeShift hshift0 hshift1 p)
    have ht_eq : a + (slabTime (slabTimeShift hshift0 hshift1 p) : ℝ) =
        t₁ + (slabTime p : ℝ) := by
      simp only [slabTimeShift, slabTime_slabMk]; ring
    have hspace : ((slabTimeShift hshift0 hshift1 p :
          ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space) =
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space := by
      simp [slabTimeShift]
    have ht_mem : t₁ + (slabTime p : ℝ) ∈ Set.Icc t₁ b :=
      ⟨by linarith [(slabTime p).2.1], by linarith [(slabTime p).2.2, hL'_eq]⟩
    have hu_eq : ∀ i, u (t₁ + (slabTime p : ℝ))
          (UnitAddTorus.mk (eucToPiCLM (p : ParabolicSpaceTime _).space)) i =
        u₀ (t₁ + (slabTime p : ℝ))
          (UnitAddTorus.mk (eucToPiCLM (p : ParabolicSpaceTime _).space)) i := fun i ↦
      congrFun (hagree _ ht_mem _) i
    rw [euclideanParabolicOperatorL_ad_apply hL' hu₀ w p, HolderSpace.zero_apply]
    simp only [w, timeDerivL_parabolicTimeShift, spatialSecondFDerivL_parabolicTimeShift,
      spatialFDerivL_parabolicTimeShift]
    rw [ht_eq, hspace] at hq
    simp_rw [hu_eq] at hq
    rw [hq, sub_self]
  have haK : ∀ i j, ‖aC i j‖ ≤ K := fun i j ↦ by
    have hle : ‖aC i j‖ ≤ ‖if i = j then κ else 0‖ := HolderSpace.norm_const_le _
    refine hle.trans ?_
    rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_pos hκ]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    · rw [abs_zero]; exact K.coe_nonneg
  have hbK : ∀ i, ‖bC i‖ ≤ K := fun i ↦ by
    have hle : ‖bC i‖ ≤ ∑ j : Fin d, ‖bC j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (bC j)) (Finset.mem_univ i)
    have hκ0 : 0 ≤ κ := hκ.le
    change ‖bC i‖ ≤ κ + ∑ j : Fin d, ‖bC j‖
    linarith
  have hcK :
      ‖(0 : HolderSpace halfNN
        (slab (E := EuclideanSpace ℝ (Fin d)) 0 (L' : ℝ)) ℝ)‖ ≤ K := by
    simp [K.coe_nonneg]
  have hw0 : ∀ x : EuclideanSpace ℝ (Fin d),
      |w (slabMk x ⟨0, left_mem_Icc.2 hL'.le⟩)| ≤ max M 0 := fun x ↦ by
    have heq : w (slabMk x ⟨0, left_mem_Icc.2 hL'.le⟩) =
        S.toTorus t₁ (UnitAddTorus.mk (eucToPiCLM x)) := by
      rw [S.toTorus_mk, piToEucCLM_eucToPiCLM, Set.projIcc_of_mem _ ⟨hshift0, by linarith⟩]
      simp [w, slabTimeShift_slabMk]
    rw [heq]
    exact (hM t₁ ⟨hat₁, ht₁b.le⟩ _).trans (le_max_left M 0)
  let r := restrictL hδ.le le_rfl hδL' w
  have hnorm_r : ‖r‖ ≤ B₀ := by
    have h1 := hest L' hL' le_rfl aC bC 0
      (fun p ξ ↦ by rw [diffCoeff_quadraticForm])
      (fun p ξ ↦ by rw [diffCoeff_quadraticForm])
      haK hbK hcK w hw0 hδ hδL'
    rw [hPw, norm_zero, zero_add] at h1
    have h1' : δ ^ (1 + (halfNN : ℝ) / 2) * ‖r‖ ≤ C * max M 0 := by convert h1
    dsimp only [B₀]
    exact (le_div_iff₀' hδpow).mpr h1'
  have hinterp :=
    norm_valueHolderL_add_norm_spatialFDerivHolderL_le halfNN_le_one r one_pos le_rfl
  simp only [Real.one_rpow, mul_one] at hinterp
  obtain ⟨V, hV_eq⟩ : ∃ V : HolderSpace halfNN
      (slab (E := EuclideanSpace ℝ (Fin d)) δ (L' : ℝ)) ℝ,
      V = valueHolderL halfNN_le_one r := ⟨_, rfl⟩
  obtain ⟨G, hG_eq⟩ : ∃ G : HolderSpace halfNN
      (slab (E := EuclideanSpace ℝ (Fin d)) δ (L' : ℝ))
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      G = spatialFDerivHolderL halfNN_le_one r := ⟨_, rfl⟩
  have hvalH : ‖V‖ ≤ 24 * B₀ := by
    rw [hV_eq]
    have h1 : 0 ≤ ‖spatialFDerivHolderL halfNN_le_one r‖ := norm_nonneg _
    have h2 : ‖valueL r‖ ≤ ‖r‖ := norm_valueL_le r
    linarith [hinterp, h1, h2, hnorm_r]
  have hgradH : ‖G‖ ≤ 24 * B₀ := by
    rw [hG_eq]
    have h1 : 0 ≤ ‖valueHolderL halfNN_le_one r‖ := norm_nonneg _
    have h2 : ‖valueL r‖ ≤ ‖r‖ := norm_valueL_le r
    linarith [hinterp, h1, h2, hnorm_r]
  have hr_apply : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) δ (L' : ℝ),
      r p = S.lift (slabTimeShift hshift0 hshift1 (inclusion (slab_subset_slab hδ.le le_rfl) p)) :=
    fun p ↦ by
      rw [show r p = w (inclusion (slab_subset_slab hδ.le le_rfl) p) from
        restrictL_apply w p]
      exact parabolicTimeShift_apply hshift0 hshift1 hL' (sub_pos.mpr (hat₁.trans_lt ht₁b))
        S.lift _
  have hr_grad_apply : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) δ (L' : ℝ),
      spatialFDerivL r p =
        spatialFDerivL S.lift
          (slabTimeShift hshift0 hshift1 (inclusion (slab_subset_slab hδ.le le_rfl) p)) :=
    fun p ↦ by
      rw [show spatialFDerivL r p =
          spatialFDerivL w (inclusion (slab_subset_slab hδ.le le_rfl) p) from
        spatialFDerivL_restrictL w p]
      exact spatialFDerivL_parabolicTimeShift hshift0 hshift1 hL'
        (sub_pos.mpr (hat₁.trans_lt ht₁b)) S.lift _
  have hr_val : ∀ (t : ℝ) (ht : t ∈ Set.Icc (t₁ + δ) b) (x : EuclideanSpace ℝ (Fin d)),
      S.toTorus t (UnitAddTorus.mk (eucToPiCLM x)) =
        V (slabMk x ⟨t - t₁, by linarith [ht.1], by linarith [ht.2, hL'_eq]⟩) :=
    fun t ht x ↦ by
      rw [hV_eq, valueHolderL_apply, hr_apply, inclusion_slabMk, slabTimeShift_slabMk,
        S.toTorus_mk, piToEucCLM_eucToPiCLM,
        Set.projIcc_of_mem _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      apply congrArg S.lift
      apply congrArg (slabMk x)
      ext; ring
  have hr_grad : ∀ (t : ℝ) (ht : t ∈ Set.Icc (t₁ + δ) b) (x : EuclideanSpace ℝ (Fin d))
      (i : Fin d),
      coordPartialDeriv i (S.toTorus t) (UnitAddTorus.mk (eucToPiCLM x)) =
        G (slabMk x ⟨t - t₁, by linarith [ht.1], by linarith [ht.2, hL'_eq]⟩)
          (EuclideanSpace.single i 1) := fun t ht x i ↦ by
      rw [hG_eq, spatialFDerivHolderL_apply, hr_grad_apply, inclusion_slabMk, slabTimeShift_slabMk,
        S.coordPartialDeriv_mk, piToEucCLM_eucToPiCLM,
        Set.projIcc_of_mem _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      apply congrArg (fun p ↦ spatialFDerivL S.lift p (EuclideanSpace.single i 1))
      apply congrArg (slabMk x)
      ext; ring
  have hsingle_norm : ∀ i : Fin d, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1
  constructor
  · intro t ht x
    obtain ⟨y, rfl⟩ := surjective_mk x
    have hy : UnitAddTorus.mk y = UnitAddTorus.mk (eucToPiCLM (piToEucCLM y)) := by
      rw [eucToPiCLM_piToEucCLM]
    rw [hy]
    constructor
    · rw [hr_val t ht (piToEucCLM y), ← Real.norm_eq_abs]
      exact (HolderSpace.norm_apply_le _ _).trans hvalH
    · intro i
      rw [hr_grad t ht (piToEucCLM y) i, ← Real.norm_eq_abs]
      let p₀ : slab (E := EuclideanSpace ℝ (Fin d)) δ (L' : ℝ) :=
        slabMk (piToEucCLM y) ⟨t - t₁, by linarith [ht.1], by linarith [ht.2, hL'_eq]⟩
      calc ‖G p₀ (EuclideanSpace.single i 1)‖
          ≤ ‖G p₀‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖G p₀‖ := by rw [hsingle_norm i, mul_one]
        _ ≤ ‖G‖ := HolderSpace.norm_apply_le _ _
        _ ≤ 24 * B₀ := hgradH
  · intro t s ht hs x y
    let p : slab (E := EuclideanSpace ℝ (Fin d)) δ (L' : ℝ) :=
      slabMk x ⟨t - t₁, by linarith [ht.1], by linarith [ht.2, hL'_eq]⟩
    let q : slab (E := EuclideanSpace ℝ (Fin d)) δ (L' : ℝ) :=
      slabMk y ⟨s - t₁, by linarith [hs.1], by linarith [hs.2, hL'_eq]⟩
    have hdpq : dist p q = dist x y + Real.sqrt (dist t s) := by
      rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq]
      simp only [p, q, space_slabMk, time_slabMk, Real.dist_eq]
      congr 2; ring_nf
    constructor
    · rw [hr_val t ht x, hr_val s hs y, ← Real.dist_eq]
      calc dist (V p) (V q)
          ≤ ‖V‖ * dist p q ^ (halfNN : ℝ) := V.holderWith_nnnorm.dist_le p q
        _ ≤ (24 * B₀) * (dist x y + Real.sqrt (dist t s)) ^ (halfNN : ℝ) := by
            rw [hdpq]
            exact mul_le_mul_of_nonneg_right hvalH (Real.rpow_nonneg (by positivity) _)
    · intro i
      rw [hr_grad t ht x i, hr_grad s hs y i, ← Real.dist_eq, dist_eq_norm, ← _root_.sub_apply]
      calc ‖(G p - G q) (EuclideanSpace.single i 1)‖
          ≤ ‖G p - G q‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = dist (G p) (G q) := by rw [hsingle_norm i, mul_one, dist_eq_norm]
        _ ≤ ‖G‖ * dist p q ^ (halfNN : ℝ) := G.holderWith_nnnorm.dist_le p q
        _ ≤ (24 * B₀) * (dist x y + Real.sqrt (dist t s)) ^ (halfNN : ℝ) := by
            rw [hdpq]
            exact mul_le_mul_of_nonneg_right hgradH (Real.rpow_nonneg (by positivity) _)

/-! ### Arzelà–Ascoli compactness on compact torus slabs and diagonal subsequence -/

/-- Extract a uniformly convergent subsequence for a sequence of periodic functions whose values
and coordinate partial derivatives are uniformly bounded and uniformly `(1/2)`-parabolic-Hölder on
`[a, b] × ℝ^d`. The limit is continuous together with its coordinate partial derivatives. -/
theorem exists_uniform_c1_subseq_on_torus_slab {a b B : ℝ} (hB : 0 ≤ B)
    (f : ℕ → ℝ → UnitAddTorus (Fin d) → ℝ)
    (hcont : ∀ n, ContinuousOn (Function.uncurry (f n)) (Set.Icc a b ×ˢ Set.univ))
    (hdiff : ∀ n, ∀ t ∈ Set.Icc a b, ∀ i : Fin d, DifferentiableCoord i (f n t))
    (hcont_d : ∀ n, ∀ i : Fin d,
      ContinuousOn (Function.uncurry fun t x ↦ coordPartialDeriv i (f n t) x)
        (Set.Icc a b ×ˢ Set.univ))
    (hbd : ∀ n, ∀ t ∈ Set.Icc a b, ∀ x : UnitAddTorus (Fin d),
      |f n t x| ≤ B ∧ ∀ i : Fin d, |coordPartialDeriv i (f n t) x| ≤ B)
    (hhold : ∀ n, ∀ t s, t ∈ Set.Icc a b → s ∈ Set.Icc a b →
      ∀ x y : EuclideanSpace ℝ (Fin d),
        |f n t (UnitAddTorus.mk (eucToPiCLM x)) - f n s (UnitAddTorus.mk (eucToPiCLM y))| ≤
          B * (dist x y + Real.sqrt (dist t s)) ^ (halfNN : ℝ) ∧
        ∀ i : Fin d,
          |coordPartialDeriv i (f n t) (UnitAddTorus.mk (eucToPiCLM x)) -
              coordPartialDeriv i (f n s) (UnitAddTorus.mk (eucToPiCLM y))| ≤
            B * (dist x y + Real.sqrt (dist t s)) ^ (halfNN : ℝ)) :
    ∃ (φ : ℕ → ℕ) (fLim : ℝ → UnitAddTorus (Fin d) → ℝ)
      (gLim : Fin d → ℝ → UnitAddTorus (Fin d) → ℝ),
      StrictMono φ ∧
      ContinuousOn (Function.uncurry fLim) (Set.Icc a b ×ˢ Set.univ) ∧
      (∀ i : Fin d, ContinuousOn (Function.uncurry (gLim i)) (Set.Icc a b ×ˢ Set.univ)) ∧
      (∀ t ∈ Set.Icc a b, ∀ i : Fin d,
        DifferentiableCoord i (fLim t) ∧ coordPartialDeriv i (fLim t) = gLim i t) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc a b, ∀ x : UnitAddTorus (Fin d),
        |f (φ n) t x - fLim t x| < ε ∧
        ∀ i : Fin d, |coordPartialDeriv i (f (φ n) t) x - gLim i t x| < ε) := by
  let K := Set.Icc a b × unitCube d
  let Y := ℝ × (Fin d → ℝ)
  let F : ℕ → (K →ᵇ Y) := fun n ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : K ↦
        (f n p.1.1 (UnitAddTorus.mk (eucToPiCLM p.2.1)),
          fun i : Fin d ↦ coordPartialDeriv i (f n p.1.1)
            (UnitAddTorus.mk (eucToPiCLM p.2.1))))
      (by
        have hlift_map : Continuous
            (fun p : K ↦ (p.1.1, UnitAddTorus.mk (eucToPiCLM p.2.1))) :=
          (continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_mk.comp (eucToPiCLM.continuous.comp
              (continuous_subtype_val.comp continuous_snd)))
        have hmaps : Set.MapsTo (fun p : K ↦ (p.1.1, UnitAddTorus.mk (eucToPiCLM p.2.1)))
            Set.univ (Set.Icc a b ×ˢ Set.univ) := fun p _ ↦ ⟨p.1.2, Set.mem_univ _⟩
        refine ((hcont n).comp_continuous hlift_map fun p ↦ hmaps (Set.mem_univ p)).prodMk ?_
        exact continuous_pi fun i ↦
          (hcont_d n i).comp_continuous hlift_map fun p ↦ hmaps (Set.mem_univ p))
      B (fun p ↦ by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · rw [Real.norm_eq_abs]; exact (hbd n p.1.1 p.1.2 _).1
        · rw [pi_norm_le_iff_of_nonneg hB]
          intro i; rw [Real.norm_eq_abs]; exact (hbd n p.1.1 p.1.2 _).2 i)
  let A : Set (K →ᵇ Y) := Set.range F
  have hA_cmp : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : Y) B)
      (isCompact_closedBall _ _) A ?_ ?_
    · rintro _ p ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      refine max_le ?_ ?_
      · rw [Real.norm_eq_abs]; exact (hbd n p.1.1 p.1.2 _).1
      · rw [pi_norm_le_iff_of_nonneg hB]
        intro i; rw [Real.norm_eq_abs]; exact (hbd n p.1.1 p.1.2 _).2 i
    · intro p
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      let r : ℝ := ε / (B + 1)
      have hr : 0 < r := by positivity
      let δ : ℝ := min (r ^ 2 / 2) (r ^ 4 / 4)
      have hδ : 0 < δ := by positivity
      refine ⟨δ, hδ, fun q hq ⟨g, hg⟩ ↦ ?_⟩
      rcases hg with ⟨n, rfl⟩
      have hdt : dist q.1.1 p.1.1 < δ := (le_max_left _ _).trans_lt hq
      have hdx : dist q.2.1 p.2.1 < δ := (le_max_right _ _).trans_lt hq
      have hdx_le : dist q.2.1 p.2.1 ≤ r ^ 2 / 2 := hdx.le.trans (min_le_left _ _)
      have hdt_le : dist q.1.1 p.1.1 ≤ r ^ 4 / 4 := hdt.le.trans (min_le_right _ _)
      have hsqrt_le : Real.sqrt (dist q.1.1 p.1.1) ≤ r ^ 2 / 2 := by
        calc Real.sqrt (dist q.1.1 p.1.1) ≤ Real.sqrt (r ^ 4 / 4) := Real.sqrt_le_sqrt hdt_le
          _ = Real.sqrt ((r ^ 2 / 2) ^ 2) := by congr 1; ring
          _ = r ^ 2 / 2 := Real.sqrt_sq (by positivity)
      have hsum_le : dist q.2.1 p.2.1 + Real.sqrt (dist q.1.1 p.1.1) ≤ r ^ 2 := by linarith
      have hrpow_le : (dist q.2.1 p.2.1 + Real.sqrt (dist q.1.1 p.1.1)) ^ (halfNN : ℝ) ≤ r := by
        calc (dist q.2.1 p.2.1 + Real.sqrt (dist q.1.1 p.1.1)) ^ (halfNN : ℝ)
            ≤ (r ^ 2) ^ (halfNN : ℝ) :=
              Real.rpow_le_rpow (by positivity) hsum_le halfNN.coe_nonneg
          _ = (r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by norm_cast
          _ = r ^ ((2 : ℝ) * (1 / 2 : ℝ)) := (Real.rpow_mul hr.le _ _).symm
          _ = r := by norm_num
      have hBr : B * r < ε := by
        dsimp only [r]
        have hB1 : 0 < B + 1 := by linarith
        rw [mul_div_assoc', div_lt_iff₀ hB1]
        nlinarith
      have hhold_n := hhold n q.1.1 p.1.1 q.1.2 p.1.2 q.2.1 p.2.1
      rw [dist_comm]
      change dist (F n q) (F n p) < ε
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq]
        exact (hhold_n.1.trans (mul_le_mul_of_nonneg_left hrpow_le hB)).trans_lt hBr
      · rw [dist_pi_lt_iff hε]
        intro i
        rw [Real.dist_eq]
        exact ((hhold_n.2 i).trans (mul_le_mul_of_nonneg_left hrpow_le hB)).trans_lt hBr
  obtain ⟨FLim, _, φ, hφ_mono, hφ_lim⟩ :=
    hA_cmp.isSeqCompact (fun n ↦ subset_closure ⟨n, rfl⟩)
  let fLim : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦
    if ht : t ∈ Set.Icc a b then
      (FLim (⟨t, ht⟩, ⟨torusRep x, torusRep_mem_unitCube x⟩)).1
    else 0
  let gLim : Fin d → ℝ → UnitAddTorus (Fin d) → ℝ := fun i t x ↦
    if ht : t ∈ Set.Icc a b then
      (FLim (⟨t, ht⟩, ⟨torusRep x, torusRep_mem_unitCube x⟩)).2 i
    else 0
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc a b,
      ∀ x : UnitAddTorus (Fin d),
        |f (φ n) t x - fLim t x| < ε ∧
        ∀ i : Fin d, |coordPartialDeriv i (f (φ n) t) x - gLim i t x| < ε := by
    intro ε hε
    rw [Metric.tendsto_atTop] at hφ_lim
    obtain ⟨N, hN⟩ := hφ_lim ε hε
    refine ⟨N, fun n hn t ht x ↦ ?_⟩
    let p : K := (⟨t, ht⟩, ⟨torusRep x, torusRep_mem_unitCube x⟩)
    have hdist : dist (F (φ n) p) (FLim p) < ε :=
      (BoundedContinuousFunction.dist_coe_le_dist p).trans_lt (hN n hn)
    have hF_p : F (φ n) p = (f (φ n) t x, fun i ↦ coordPartialDeriv i (f (φ n) t) x) := by
      apply Prod.ext
      · change f (φ n) t (UnitAddTorus.mk (eucToPiCLM (torusRep x))) = f (φ n) t x
        rw [mk_torusRep]
      · ext i
        change coordPartialDeriv i (f (φ n) t) (UnitAddTorus.mk (eucToPiCLM (torusRep x))) =
          coordPartialDeriv i (f (φ n) t) x
        rw [mk_torusRep]
    have hFL_p : FLim p = (fLim t x, fun i ↦ gLim i t x) := by
      apply Prod.ext
      · simp only [fLim, ht, ↓reduceDIte, p]
      · ext i; simp only [gLim, ht, ↓reduceDIte, p]
    rw [hF_p, hFL_p, Prod.dist_eq] at hdist
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [← Real.dist_eq]; exact (le_max_left _ _).trans_lt hdist
    · rw [← Real.dist_eq]
      exact ((dist_pi_lt_iff hε).mp ((le_max_right _ _).trans_lt hdist)) i
  have hf_unif : TendstoUniformlyOn (fun n ↦ Function.uncurry (f (φ n)))
      (Function.uncurry fLim) atTop (Set.Icc a b ×ˢ Set.univ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif ε hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn ⟨t, x⟩ ⟨ht, _⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (hN n hn t ht x).1
  have hg_unif : ∀ i : Fin d, TendstoUniformlyOn
      (fun n ↦ Function.uncurry fun t x ↦ coordPartialDeriv i (f (φ n) t) x)
      (Function.uncurry (gLim i)) atTop (Set.Icc a b ×ˢ Set.univ) := fun i ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif ε hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn ⟨t, x⟩ ⟨ht, _⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (hN n hn t ht x).2 i
  refine ⟨φ, fLim, gLim, hφ_mono,
    hf_unif.continuousOn (Eventually.of_forall fun n ↦ hcont (φ n)).frequently,
    fun i ↦ (hg_unif i).continuousOn (Eventually.of_forall fun n ↦ hcont_d (φ n) i).frequently,
    fun t ht i ↦ ?_, hunif⟩
  have hderiv_all : ∀ x : UnitAddTorus (Fin d),
      HasDerivAt (fun s : ℝ ↦ fLim t (coordTranslate x i s)) (gLim i t x) 0 := fun x ↦ by
    have h1 : TendstoUniformly
        (fun n s ↦ coordPartialDeriv i (f (φ n) t) (coordTranslate x i s))
        (fun s ↦ gLim i t (coordTranslate x i s)) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hunif ε hε
      filter_upwards [Filter.eventually_ge_atTop N] with n hn s
      rw [Real.dist_eq, abs_sub_comm]
      exact (hN n hn t ht (coordTranslate x i s)).2 i
    have h2 : ∀ᶠ n in atTop, ∀ s : ℝ,
        HasDerivAt (fun r : ℝ ↦ f (φ n) t (coordTranslate x i r))
          (coordPartialDeriv i (f (φ n) t) (coordTranslate x i s)) s :=
      Eventually.of_forall fun n s ↦ hasDerivAt_coordTranslate (hdiff (φ n) t ht i) x s
    have h3 : ∀ s : ℝ, Tendsto (fun n ↦ f (φ n) t (coordTranslate x i s)) atTop
        (nhds (fLim t (coordTranslate x i s))) := fun s ↦ by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hunif ε hε
      exact ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact (hN n hn t ht _).1⟩
    simpa [coordTranslate_zero] using hasDerivAt_of_tendstoUniformly h1 h2 h3 0
  exact ⟨fun x ↦ (hderiv_all x).differentiableAt, funext fun x ↦ (hderiv_all x).deriv⟩

/-- General diagonal subsequence extraction for a countable family of stages. -/
theorem exists_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ P m (ψ ∘ σ))
    (hsub : ∀ (m : ℕ) (ψ₁ ψ₂ : ℕ → ℕ), P m ψ₁ →
      (∃ h : ℕ → ℕ, (∀ k, k ≤ h k) ∧ ∀ k, ψ₂ k = ψ₁ (h k)) → P m ψ₂) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, P m (fun k ↦ φ (k + m + 1)) := by
  let build : ℕ → { ψ : ℕ → ℕ // StrictMono ψ } :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev ↦
      let σ := (hstep m prev.1 prev.2).choose
      ⟨fun k ↦ prev.1 (σ (k + 1)),
        prev.2.comp ((hstep m prev.1 prev.2).choose_spec.1.comp (strictMono_id.add_const 1))⟩
  have hbuild_P : ∀ m : ℕ, P m (build (m + 1)).1 := fun m ↦ by
    have hP0 := (hstep m (build m).1 (build m).2).choose_spec.2
    exact hsub m _ _ hP0 ⟨fun k ↦ k + 1, fun k ↦ Nat.le_succ k, fun k ↦ rfl⟩
  have hbuild_step : ∀ m : ℕ, ∃ g : ℕ → ℕ,
      (∀ k, k + 1 ≤ g k) ∧ ∀ k, (build (m + 1)).1 k = (build m).1 (g k) := fun m ↦ by
    let σ := (hstep m (build m).1 (build m).2).choose
    have hσ : StrictMono σ := (hstep m (build m).1 (build m).2).choose_spec.1
    refine ⟨fun k ↦ σ (k + 1), fun k ↦ hσ.id_le (k + 1), fun k ↦ rfl⟩
  have hbuild_le : ∀ m n : ℕ, m ≤ n → ∃ h : ℕ → ℕ,
      (∀ k, k ≤ h k) ∧ ∀ k, (build n).1 k = (build m).1 (h k) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨id, fun _ ↦ le_rfl, fun _ ↦ rfl⟩
    | succ n _ ih =>
      rcases ih with ⟨h₁, hh₁, heq₁⟩
      rcases hbuild_step n with ⟨g, hg, heqg⟩
      refine ⟨fun k ↦ h₁ (g k), fun k ↦ ?_, fun k ↦ ?_⟩
      · exact (Nat.le_succ k).trans ((hg k).trans (hh₁ (g k)))
      · rw [heqg k, heq₁ (g k)]
  let φ : ℕ → ℕ := fun n ↦ (build n).1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rcases hbuild_step n with ⟨g, hg, heqg⟩
    have hgn : n + 1 + 1 ≤ g (n + 1) := hg (n + 1)
    change (build n).1 n < (build (n + 1)).1 (n + 1)
    rw [heqg (n + 1)]
    exact (build n).2 (by omega)
  refine ⟨φ, hφ_mono, fun m ↦ ?_⟩
  refine hsub m (build (m + 1)).1 (fun k ↦ φ (k + m + 1)) (hbuild_P m) ?_
  have hchoose : ∀ k : ℕ, ∃ j : ℕ,
      k ≤ j ∧ φ (k + m + 1) = (build (m + 1)).1 j := fun k ↦ by
    rcases hbuild_le (m + 1) (k + m + 1) (by omega) with ⟨h, hh, heq⟩
    exact ⟨h (k + m + 1), by have := hh (k + m + 1); omega, heq (k + m + 1)⟩
  exact ⟨fun k ↦ (hchoose k).choose, fun k ↦ (hchoose k).choose_spec.1,
    fun k ↦ (hchoose k).choose_spec.2⟩

end PaperLib.PassiveScalarTransport
