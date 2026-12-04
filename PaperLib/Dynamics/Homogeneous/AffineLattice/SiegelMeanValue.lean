module

public import PaperLib.Dynamics.Homogeneous.AffineLattice.SiegelHaarBound
public import PaperLib.Dynamics.Homogeneous.AffineLattice.SiegelRowStabilizer

import PaperLib.Topology.LocallyCompactGroupLie.ParabolicStages
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Siegel's Mean Value Theorem on $X_d = \mathrm{SL}(d, \mathbb{R}) / \mathrm{SL}(d, \mathbb{Z})$

This module proves Siegel's Mean Value Theorem on $X_d = \mathrm{SL}(d, \mathbb{R}) /
\mathrm{SL}(d, \mathbb{Z})$ for every dimension $d \ge 2$ strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), building on
`PaperLib.Dynamics.Homogeneous.AffineLattice.SiegelRowStabilizer` and
`PaperLib.Dynamics.Homogeneous.AffineLattice.SiegelHaarBound`:

1. **Weil right-coset uniqueness and $c = 1$ identification**: transfers the primitive-count
   measure along `PaperLib.Dynamics.rightCosetRowEquiv` to $R_d \backslash \mathrm{SL}(d,
   \mathbb{R})$,
   applies `ContRepresentation.hasRightInvariantQuotientMeasure_eq_smul`, sums over
   $k \in \mathbb{N}_{>0}$, and evaluates the scaling constant $c = 1$ via Dominated Convergence
   (using `PaperLib.Dynamics.hkzDominatingBound`) and `ZLattice.covolume.tendsto_card_div_pow'`.
2. **Siegel's Mean Value Theorem and sharp dimension witnesses**: proves
   `PaperLib.Dynamics.lintegral_encard_unimodularLattice_sdiff_zero`,
   `PaperLib.Dynamics.lintegral_encard_unimodularLattice_inter_of_zero_notMem`,
   `PaperLib.Dynamics.lintegral_encard_unimodularLattice_nonempty_sdiff_zero`, and
   `PaperLib.Dynamics.lintegral_tsum_unimodularLattice_nonzero`, together with $d = 2$ positive
   witnesses
   (`PaperLib.Dynamics.lintegral_encard_unimodularLattice_two_ball_eq`,
   `PaperLib.Dynamics.slQuotientProbMeasure_two_hit_halfBall_pos_and_lt_one`) and a $d = 1$
   sharpness
   counterexample (`PaperLib.Dynamics.not_lintegral_encard_unimodularLattice_sdiff_zero_one`).

## Main declarations

- `PaperLib.Dynamics.lintegral_encard_unimodularLattice_sdiff_zero`,
  `PaperLib.Dynamics.lintegral_encard_unimodularLattice_inter_of_zero_notMem`,
  `PaperLib.Dynamics.lintegral_encard_unimodularLattice_nonempty_sdiff_zero`,
  `PaperLib.Dynamics.lintegral_tsum_unimodularLattice_nonzero`.
- `PaperLib.Dynamics.lintegral_encard_unimodularLattice_two_ball_eq`,
  `PaperLib.Dynamics.slQuotientProbMeasure_two_hit_halfBall_pos_and_lt_one`,
  `PaperLib.Dynamics.not_lintegral_encard_unimodularLattice_sdiff_zero_one`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise RealInnerProductSpace
open _root_.Dynamics

namespace PaperLib.Dynamics

/-! ### 1. Weil right-coset uniqueness and $c = 1$ normalization -/

section WeilRightCosetAndNormalization

private instance instCountablePrimIntVectors (d : ℕ) : Countable (primIntVectors d) :=
  Subtype.countable

private lemma encard_unimodularPrimVectorsOfMatrix_inter {d : ℕ} (g : SL(d, ℝ))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    (unimodularPrimVectorsOfMatrix g ∩ A).encard.toENNReal =
      ∑' z : primIntVectors d, A.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (WithLp.toLp 2 (g.1.mulVec fun i ↦ (z.1 i : ℝ))) := by
  let φ : primIntVectors d → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (g.1.mulVec fun i ↦ (z.1 i : ℝ))
  have hφ_inj : Function.Injective φ := fun z₁ z₂ hz ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ g⁻¹.1.mulVec v.ofLp) hz
    have hmul : g⁻¹.1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp only [φ, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at h1
    exact Subtype.ext (funext fun i ↦ Int.cast_injective (α := ℝ) (congr_fun h1 i))
  have hset : unimodularPrimVectorsOfMatrix g ∩ A = φ '' (φ ⁻¹' A) := by
    ext v; simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hv⟩; exact ⟨⟨z, hz⟩, hv, rfl⟩
    · rintro ⟨⟨z, hz⟩, hv, rfl⟩; exact ⟨⟨z, hz, rfl⟩, hv⟩
  rw [hset, hφ_inj.encard_image, ← ENNReal.tsum_set_one (φ ⁻¹' A),
    tsum_subtype (φ ⁻¹' A) (fun _ ↦ (1 : ℝ≥0∞))]
  exact tsum_congr fun z ↦ rfl

private lemma measurable_encard_unimodularPrimVectors_inter {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    Measurable fun x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d ↦
      ((unimodularPrimVectorsOfCoset x ∩ A).encard : ℝ≥0∞) := by
  refine QuotientGroup.measurable_from_quotient.mpr ?_
  have heq : (fun g : SL(d, ℝ) ↦
      ((unimodularPrimVectorsOfCoset (QuotientGroup.mk g) ∩ A).encard : ℝ≥0∞)) =
      fun g ↦ ∑' z : primIntVectors d, A.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (WithLp.toLp 2 (g.1.mulVec fun i ↦ (z.1 i : ℝ))) := funext fun g ↦ by
    rw [unimodularPrimVectorsOfCoset_mk, encard_unimodularPrimVectorsOfMatrix_inter]
  change Measurable (fun g : SL(d, ℝ) ↦
    ((unimodularPrimVectorsOfCoset (QuotientGroup.mk g) ∩ A).encard : ℝ≥0∞))
  rw [heq]
  refine Measurable.tsum fun z ↦ measurable_const.indicator (hA.preimage ?_)
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).measurable.comp ?_
  refine (continuous_pi fun i ↦ ?_).measurable
  change Continuous fun g : SL(d, ℝ) ↦ ∑ j : Fin d, g.1 i j * (z.1 j : ℝ)
  exact continuous_finsetSum _ fun j _ ↦ (((continuous_apply_apply i j).comp
    (continuous_subtype_val : Continuous fun g : SL(d, ℝ) ↦ g.1)).mul continuous_const)

private lemma countable_unimodularPrimVectorsOfCoset {d : ℕ}
    (x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d) :
    (unimodularPrimVectorsOfCoset x).Countable := by
  induction x using QuotientGroup.induction_on with | H g =>
  rw [unimodularPrimVectorsOfCoset_mk]
  have heq : unimodularPrimVectorsOfMatrix g =
      Set.range (fun z : primIntVectors d ↦ WithLp.toLp 2 (g.1.mulVec fun i ↦ (z.1 i : ℝ))) := by
    ext v; simp only [mem_unimodularPrimVectorsOfMatrix_iff, Set.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨⟨z, hz⟩, rfl⟩; exact ⟨z, hz, rfl⟩
  rw [heq]; exact Set.countable_range _

private noncomputable def primCountMeasure (d : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.ofMeasurable
    (fun A _ ↦ ∫⁻ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      ((unimodularPrimVectorsOfCoset x ∩ A).encard : ℝ≥0∞) ∂(slQuotientProbMeasure d))
    (by simp)
    (fun s hs hdisj ↦ by
      have hint : ∀ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
          ((unimodularPrimVectorsOfCoset x ∩ ⋃ i, s i).encard : ℝ≥0∞) =
            ∑' i, ((unimodularPrimVectorsOfCoset x ∩ s i).encard : ℝ≥0∞) := fun x ↦ by
        have hP : MeasurableSet (unimodularPrimVectorsOfCoset x) :=
          (countable_unimodularPrimVectorsOfCoset x).measurableSet
        have hdisj' : Pairwise (Disjoint on fun i ↦ unimodularPrimVectorsOfCoset x ∩ s i) :=
          fun i j hij ↦ (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
        rw [Set.inter_iUnion]
        calc ((⋃ i, unimodularPrimVectorsOfCoset x ∩ s i).encard : ℝ≥0∞)
            = (Measure.count : Measure (EuclideanSpace ℝ (Fin d)))
                (⋃ i, unimodularPrimVectorsOfCoset x ∩ s i) := by
                rw [Measure.count_apply (MeasurableSet.iUnion fun i ↦ hP.inter (hs i))]
          _ = ∑' i, (Measure.count : Measure (EuclideanSpace ℝ (Fin d)))
                (unimodularPrimVectorsOfCoset x ∩ s i) :=
                measure_iUnion hdisj' (fun i ↦ hP.inter (hs i))
          _ = ∑' i, ((unimodularPrimVectorsOfCoset x ∩ s i).encard : ℝ≥0∞) := by
                refine tsum_congr fun i ↦ ?_
                rw [Measure.count_apply (hP.inter (hs i))]
      simp_rw [hint]
      exact lintegral_tsum fun i ↦
        (measurable_encard_unimodularPrimVectors_inter (hs i)).aemeasurable)

private lemma primCountMeasure_apply {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    primCountMeasure d A = ∫⁻ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      ((unimodularPrimVectorsOfCoset x ∩ A).encard : ℝ≥0∞) ∂(slQuotientProbMeasure d) :=
  Measure.ofMeasurable_apply A hA

private lemma primCountMeasure_singleton_zero (d : ℕ) :
    primCountMeasure d {0} = 0 := by
  rw [primCountMeasure_apply (measurableSet_singleton 0)]
  have h0 : ∀ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      unimodularPrimVectorsOfCoset x ∩ {0} = ∅ := fun x ↦
    Set.eq_empty_of_forall_notMem fun v ⟨hv, hv0⟩ ↦
      zero_notMem_unimodularPrimVectorsOfCoset x (hv0 ▸ hv)
  simp [h0]

private lemma primCountMeasure_closedBall_lt_top {d : ℕ} (hd : 2 ≤ d) (R : ℝ) :
    primCountMeasure d (Metric.closedBall 0 R) < ⊤ := by
  rw [primCountMeasure_apply measurableSet_closedBall]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENat.toENNReal_le.mpr (Set.encard_mono ?_))
    (lintegral_encard_unimodularLattice_closedBall_lt_top hd R)
  refine Set.inter_subset_inter_left _ ?_
  induction x using QuotientGroup.induction_on with | H g =>
  intro v hv
  rw [unimodularPrimVectorsOfCoset_mk, mem_unimodularPrimVectorsOfMatrix_iff] at hv
  obtain ⟨z, _, rfl⟩ := hv
  rw [unimodularLatticeOfCoset_mk, SetLike.mem_coe, mem_unimodularLatticeOfMatrix_iff]
  exact ⟨z, rfl⟩

private lemma primCountMeasure_pos_ball {d : ℕ} (hd : 1 ≤ d) :
    0 < primCountMeasure d (Metric.ball 0 2) := by
  rw [primCountMeasure_apply measurableSet_ball]
  let e0 : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1
  let U : Set SL(d, ℝ) := {g : SL(d, ℝ) | ‖WithLp.toLp 2 (g.1.mulVec e0)‖ < 2}
  have hU_cont : Continuous fun g : SL(d, ℝ) ↦ ‖WithLp.toLp 2 (g.1.mulVec e0)‖ := by
    refine continuous_norm.comp ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun i ↦ ?_))
    change Continuous fun g : SL(d, ℝ) ↦ ∑ j : Fin d, g.1 i j * e0 j
    exact continuous_finsetSum _ fun j _ ↦
      ((continuous_apply_apply i j).comp
        (continuous_subtype_val : Continuous fun g : SL(d, ℝ) ↦ g.1)).mul continuous_const
  have hU_open : IsOpen U := isOpen_lt hU_cont continuous_const
  have h1_mem : (1 : SL(d, ℝ)) ∈ U := by
    change ‖WithLp.toLp 2 ((1 : SL(d, ℝ)).1.mulVec e0)‖ < 2
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    have hnorm1 : ‖WithLp.toLp 2 e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin d, ‖e0 i‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp [e0]
        · intro j _ hj; simp [e0, hj]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      change Real.sqrt (∑ i : Fin d, ‖e0 i‖ ^ 2) = 1
      rw [hsq, Real.sqrt_one]
    rw [hnorm1]; norm_num
  let qU : Set (SL(d, ℝ) ⧸ specialLinearIntSubgroup d) := QuotientGroup.mk '' U
  have hqU_open : IsOpen qU := QuotientGroup.isOpenQuotientMap_mk.isOpenMap U hU_open
  have hqU_ne : qU.Nonempty := ⟨QuotientGroup.mk 1, 1, h1_mem, rfl⟩
  have hqU_pos : 0 < slQuotientProbMeasure d qU := hqU_open.measure_pos _ hqU_ne
  have hle_set : ∫⁻ _ in qU, (1 : ℝ≥0∞) ∂(slQuotientProbMeasure d) ≤
      ∫⁻ x in qU, ((unimodularPrimVectorsOfCoset x ∩ Metric.ball 0 2).encard : ℝ≥0∞)
        ∂(slQuotientProbMeasure d) := by
    refine setLIntegral_mono_ae (measurable_encard_unimodularPrimVectors_inter
      measurableSet_ball).aemeasurable (Eventually.of_forall fun x hx ↦ ?_)
    obtain ⟨g, hgU, rfl⟩ := hx
    let z0 : Fin d → ℤ := Pi.single ⟨0, hd⟩ 1
    have hz0_prim : z0 ∈ primIntVectors d := by
      refine ⟨fun h0 ↦ by simpa [z0] using congr_fun h0 ⟨0, hd⟩, fun k hk hdiv ↦ ?_⟩
      have hdiv0 := hdiv ⟨0, hd⟩
      simp only [z0, Pi.single_eq_same] at hdiv0
      exact Nat.not_le_of_lt (by omega : 1 < k)
        (Int.ofNat_le.mp (Int.le_of_dvd zero_lt_one hdiv0))
    have hv_mem : WithLp.toLp 2 (g.1.mulVec fun i ↦ (z0 i : ℝ)) ∈
        unimodularPrimVectorsOfCoset (QuotientGroup.mk g) ∩ Metric.ball 0 2 := by
      refine ⟨?_, ?_⟩
      · rw [unimodularPrimVectorsOfCoset_mk, mem_unimodularPrimVectorsOfMatrix_iff]
        exact ⟨z0, hz0_prim, rfl⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have hcast : (fun i ↦ (z0 i : ℝ)) = Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ) := by
          ext i; by_cases hi : i = ⟨0, hd⟩ <;> simp [z0, hi]
        rw [hcast]; exact hgU
    have h1 : (1 : ℕ∞) ≤ (unimodularPrimVectorsOfCoset (QuotientGroup.mk g) ∩
        Metric.ball 0 2).encard := by
      rw [← Set.encard_singleton (WithLp.toLp 2 (g.1.mulVec fun i ↦ (z0 i : ℝ)))]
      exact Set.encard_mono (Set.singleton_subset_iff.mpr hv_mem)
    exact_mod_cast h1
  have hle : slQuotientProbMeasure d qU ≤ ∫⁻ x, ((unimodularPrimVectorsOfCoset x ∩
      Metric.ball 0 2).encard : ℝ≥0∞) ∂(slQuotientProbMeasure d) := by
    rw [← setLIntegral_one]
    exact hle_set.trans (setLIntegral_le_lintegral qU _)
  exact lt_of_lt_of_le hqU_pos hle

private lemma primCountMeasure_preimage_sl {d : ℕ} (h : SL(d, ℝ))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    primCountMeasure d ((fun v : EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (h.1.mulVec v.ofLp)) ⁻¹' A) = primCountMeasure d A := by
  let T : EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ WithLp.toLp 2 (h.1.mulVec v.ofLp)
      invFun := fun v ↦ WithLp.toLp 2 (h⁻¹.1.mulVec v.ofLp)
      left_inv := fun v ↦ by
        ext i; change (h⁻¹.1 *ᵥ (h.1 *ᵥ v.ofLp)) i = v.ofLp i
        rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        ext i; change (h.1 *ᵥ (h⁻¹.1 *ᵥ v.ofLp)) i = v.ofLp i
        rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] }
  have hT_cont : Continuous T := by
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun i ↦ ?_)
    change Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, h.1 i j * v.ofLp j
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (EuclideanSpace.proj j).continuous
  have hpre_meas : MeasurableSet (T ⁻¹' A) := hA.preimage hT_cont.measurable
  change primCountMeasure d (T ⁻¹' A) = primCountMeasure d A
  rw [primCountMeasure_apply hpre_meas, primCountMeasure_apply hA]
  have heq : ∀ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      (unimodularPrimVectorsOfCoset x ∩ (T ⁻¹' A)).encard =
        (unimodularPrimVectorsOfCoset (h • x) ∩ A).encard := fun x ↦ by
    rw [unimodularPrimVectorsOfCoset_smul]
    have himg : T '' (unimodularPrimVectorsOfCoset x ∩ (T ⁻¹' A)) =
        (T '' unimodularPrimVectorsOfCoset x) ∩ A := by
      ext w; simp only [Set.mem_image]
      constructor
      · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩; exact ⟨⟨v, hv1, rfl⟩, hv2⟩
      · rintro ⟨⟨v, hv1, rfl⟩, hw⟩; exact ⟨v, ⟨hv1, hw⟩, rfl⟩
    change (unimodularPrimVectorsOfCoset x ∩ (T ⁻¹' A)).encard =
      ((T '' unimodularPrimVectorsOfCoset x) ∩ A).encard
    rw [← himg, T.injective.encard_image]
  simp_rw [heq]
  have hmp : MeasurePreserving (h • · : (SL(d, ℝ) ⧸ specialLinearIntSubgroup d) → _)
      (slQuotientProbMeasure d) (slQuotientProbMeasure d) :=
    measurePreserving_smul h (slQuotientProbMeasure d)
  exact hmp.lintegral_comp_emb (measurableEmbedding_const_smul h)
    (fun x ↦ ((unimodularPrimVectorsOfCoset x ∩ A).encard : ℝ≥0∞))

private lemma volume_preimage_sl_mulVec {d : ℕ} (h : SL(d, ℝ))
    {A : Set (EuclideanSpace ℝ (Fin d))} :
    volume ((fun v : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (h.1.mulVec v.ofLp)) ⁻¹' A) =
      volume A := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ WithLp.toLp 2 (h.1.mulVec v.ofLp)
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by ext i; simp [Matrix.mulVec_smul] }
  have hdet : LinearMap.det L = 1 := by
    let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
    have hconj : e.toLinearMap.comp (L.comp e.symm.toLinearMap) = Matrix.toLin' h.1 := by
      ext v i; simp [L, e, Matrix.toLin'_apply]
    have hdet_c := LinearMap.det_conj L e
    rw [hconj, LinearMap.det_toLin'] at hdet_c
    rw [← hdet_c, h.2]
  have hpre := Measure.addHaar_preimage_linearMap (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (by rw [hdet]; exact one_ne_zero) A
  rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_mul] at hpre
  exact hpre

private lemma exists_primCountMeasure_eq_smul_volume {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₀ : ℝ≥0, 0 < c₀ ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
        primCountMeasure d A = (c₀ : ℝ≥0∞) * volume A := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨⟨WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1), 0, fun h ↦ ?_⟩⟩
    simpa using congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⟨0, by omega⟩) h
  have _ : LocallyCompactSpace SL(d, ℝ) := inferInstance
  have _ : SecondCountableTopology SL(d, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.secondCountableTopology
  let Q := Quotient (QuotientGroup.rightRel (rowStabilizerSubgroup d))
  have _ : T2Space Q :=
    ContRepresentation.t2Space_rightCoset_of_isClosed (isClosed_rowStabilizerSubgroup d)
  have _ : BorelSpace Q := borelSpace_rightCoset_rowStabilizer hd
  let e : Q ≃ₜ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := rightCosetRowEquiv hd
  let ι : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d) := Subtype.val
  have hι_open : IsOpenEmbedding ι := isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have hι_me : MeasurableEmbedding ι := hι_open.measurableEmbedding
  have he_me : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  let ν₁ : Measure Q := ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap ι).comap e
  let ν₂ : Measure Q := ((primCountMeasure d).comap ι).comap e
  have hν₁_apply : ∀ {S : Set Q}, MeasurableSet S → ν₁ S = volume (ι '' (e '' S)) := fun hS ↦ by
    rw [Measure.comap_apply e he_me.injective he_me.measurableSet_image' _ hS,
      Measure.comap_apply ι hι_me.injective hι_me.measurableSet_image' _
        (he_me.measurableSet_image' hS)]
  have hν₂_apply : ∀ {S : Set Q}, MeasurableSet S → ν₂ S = primCountMeasure d (ι '' (e '' S)) :=
    fun hS ↦ by
    rw [Measure.comap_apply e he_me.injective he_me.measurableSet_image' _ hS,
      Measure.comap_apply ι hι_me.injective hι_me.measurableSet_image' _
        (he_me.measurableSet_image' hS)]
  have hν₁_fin : IsFiniteMeasureOnCompacts ν₁ := ⟨fun K hK ↦ by
    rw [hν₁_apply hK.measurableSet]
    exact ((hK.image e.continuous).image continuous_subtype_val).measure_lt_top⟩
  have hν₂_fin : IsFiniteMeasureOnCompacts ν₂ := ⟨fun K hK ↦ by
    rw [hν₂_apply hK.measurableSet]
    obtain ⟨R, hR⟩ :=
      ((hK.image e.continuous).image continuous_subtype_val).isBounded.subset_closedBall 0
    exact lt_of_le_of_lt (measure_mono hR) (primCountMeasure_closedBall_lt_top hd R)⟩
  have hν₁_ne0 : ν₁ ≠ 0 := fun h0 ↦ by
    let S : Set Q := (e.symm '' (ι ⁻¹' Metric.ball 0 2))
    have hS_open : IsOpen S :=
      (e.symm.isOpenMap _ (hι_open.continuous.isOpen_preimage _ Metric.isOpen_ball))
    have hS_apply : ν₁ S = volume (ι '' (e '' S)) := hν₁_apply hS_open.measurableSet
    have himg : ι '' (e '' S) = Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ {0} := by
      ext v; simp only [S, Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩; simp only [e.apply_symm_apply]; exact ⟨hw, w.2⟩
      · rintro ⟨hv_b, hv0⟩
        exact ⟨⟨v, hv0⟩, ⟨e.symm ⟨v, hv0⟩, ⟨⟨v, hv0⟩, hv_b, rfl⟩, e.apply_symm_apply _⟩, rfl⟩
    rw [h0, FunLike.coe_zero, Pi.zero_apply, himg] at hS_apply
    have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ {0}) := by
      have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) :=
        Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
      have h0_null : volume ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := measure_singleton 0
      rwa [measure_sdiff_null h0_null]
    exact hpos.ne' hS_apply.symm
  have hν₂_ne0 : ν₂ ≠ 0 := fun h0 ↦ by
    let S : Set Q := (e.symm '' (ι ⁻¹' Metric.ball 0 2))
    have hS_open : IsOpen S :=
      (e.symm.isOpenMap _ (hι_open.continuous.isOpen_preimage _ Metric.isOpen_ball))
    have hS_apply : ν₂ S = primCountMeasure d (ι '' (e '' S)) := hν₂_apply hS_open.measurableSet
    have himg : ι '' (e '' S) = Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ {0} := by
      ext v; simp only [S, Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩; simp only [e.apply_symm_apply]; exact ⟨hw, w.2⟩
      · rintro ⟨hv_b, hv0⟩
        exact ⟨⟨v, hv0⟩, ⟨e.symm ⟨v, hv0⟩, ⟨⟨v, hv0⟩, hv_b, rfl⟩, e.apply_symm_apply _⟩, rfl⟩
    rw [h0, FunLike.coe_zero, Pi.zero_apply, himg,
      measure_sdiff_null (primCountMeasure_singleton_zero d)] at hS_apply
    exact (primCountMeasure_pos_ball (by omega)).ne' hS_apply.symm
  have hpre_eq : ∀ (h : SL(d, ℝ)) (S : Set Q),
      ι '' (e '' (ContRepresentation.rightCosetMul (rowStabilizerSubgroup d) h ⁻¹' S)) =
        (fun v : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (h.1ᵀ.mulVec v.ofLp)) ⁻¹'
          (ι '' (e '' S)) := fun h S ↦ by
    ext v; simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨w, ⟨q, hqS, rfl⟩, rfl⟩
      refine ⟨e (ContRepresentation.rightCosetMul (rowStabilizerSubgroup d) h q),
        ⟨ContRepresentation.rightCosetMul (rowStabilizerSubgroup d) h q, hqS, rfl⟩, ?_⟩
      exact rightCosetRowEquiv_rightCosetMul hd h q
    · rintro ⟨u, ⟨q, hqS, rfl⟩, hvw⟩
      have hv0 : v ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
        intro hv0_eq
        have h0 : WithLp.toLp 2 (h.1ᵀ.mulVec v.ofLp) = 0 := by
          rw [hv0_eq]; ext i; simp [Matrix.mulVec]
        rw [← hvw] at h0
        exact (e q).2 h0
      refine ⟨⟨v, hv0⟩, ⟨e.symm ⟨v, hv0⟩, ?_, e.apply_symm_apply _⟩, rfl⟩
      have heq_mul : ContRepresentation.rightCosetMul (rowStabilizerSubgroup d) h
          (e.symm ⟨v, hv0⟩) = q := by
        apply e.injective; apply Subtype.ext
        rw [rightCosetRowEquiv_rightCosetMul, e.apply_symm_apply]
        exact hvw.symm
      rwa [heq_mul]
  have hν₁_inv :
      ContRepresentation.HasRightInvariantQuotientMeasure (rowStabilizerSubgroup d) ν₁ := by
    refine ⟨hν₁_ne0, hν₁_fin, fun h ↦ ?_⟩
    ext S hS
    have hcont_mul : Continuous (ContRepresentation.rightCosetMul (rowStabilizerSubgroup d) h) :=
      (ContRepresentation.rightCosetHomeomorph (rowStabilizerSubgroup d) h).continuous
    rw [Measure.map_apply hcont_mul.measurable hS,
      hν₁_apply (hS.preimage hcont_mul.measurable), hpre_eq h S, hν₁_apply hS]
    let hT : SL(d, ℝ) := ⟨h.1ᵀ, by simp [h.2]⟩
    exact volume_preimage_sl_mulVec hT
  have hν₂_inv :
      ContRepresentation.HasRightInvariantQuotientMeasure (rowStabilizerSubgroup d) ν₂ := by
    refine ⟨hν₂_ne0, hν₂_fin, fun h ↦ ?_⟩
    ext S hS
    have hcont_mul : Continuous (ContRepresentation.rightCosetMul (rowStabilizerSubgroup d) h) :=
      (ContRepresentation.rightCosetHomeomorph (rowStabilizerSubgroup d) h).continuous
    rw [Measure.map_apply hcont_mul.measurable hS,
      hν₂_apply (hS.preimage hcont_mul.measurable), hpre_eq h S, hν₂_apply hS]
    let hT : SL(d, ℝ) := ⟨h.1ᵀ, by simp [h.2]⟩
    have himg_meas : MeasurableSet (ι '' (e '' S)) :=
      hι_me.measurableSet_image' (he_me.measurableSet_image' hS)
    exact primCountMeasure_preimage_sl hT himg_meas
  obtain ⟨c₀, hc₀_pos, hc₀_eq⟩ := ContRepresentation.hasRightInvariantQuotientMeasure_eq_smul
    (isClosed_rowStabilizerSubgroup d) hν₁_inv hν₂_inv
  refine ⟨c₀, hc₀_pos, fun A hA ↦ ?_⟩
  let S : Set Q := e ⁻¹' (ι ⁻¹' A)
  have hS_meas : MeasurableSet S := hA.preimage (hι_me.measurable.comp he_me.measurable)
  have himg_A : ι '' (e '' S) = A \ {0} := by
    ext v; simp only [S, Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨hq, (e q).2⟩
    · rintro ⟨hvA, hv0⟩
      exact ⟨⟨v, hv0⟩, ⟨e.symm ⟨v, hv0⟩, by simpa using hvA, e.apply_symm_apply _⟩, rfl⟩
  have hν_eval := congrArg (fun ν : Measure Q ↦ ν S) hc₀_eq
  simp only [smul_apply, smul_eq_mul] at hν_eval
  rw [hν₂_apply hS_meas, hν₁_apply hS_meas, himg_A,
    measure_sdiff_null (primCountMeasure_singleton_zero d),
    measure_sdiff_null (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))] at hν_eval
  exact hν_eval

private lemma nonzero_lattice_unique_prim_mul {d : ℕ} (g : SL(d, ℝ))
    {v : EuclideanSpace ℝ (Fin d)} (hv_lat : v ∈ unimodularLatticeOfMatrix g) (hv0 : v ≠ 0) :
    ∃! p : ℕ+ × EuclideanSpace ℝ (Fin d),
      p.2 ∈ unimodularPrimVectorsOfMatrix g ∧ (p.1 : ℝ) • p.2 = v := by
  rw [mem_unimodularLatticeOfMatrix_iff] at hv_lat
  obtain ⟨z, rfl⟩ := hv_lat
  have hz0 : z ≠ 0 := fun h ↦ hv0 (by rw [h]; ext i; simp [Matrix.mulVec])
  let k₀ : ℕ := Finset.univ.gcd fun i : Fin d ↦ (z i).natAbs
  have hk₀_pos : 0 < k₀ := by
    by_contra hle
    have hk₀_0 : k₀ = 0 := by omega
    have hdvd_nat : ∀ i : Fin d, k₀ ∣ (z i).natAbs := fun i ↦ Finset.gcd_dvd (Finset.mem_univ i)
    simp_rw [hk₀_0, zero_dvd_iff] at hdvd_nat
    apply hz0; ext i; exact Int.natAbs_eq_zero.mp (hdvd_nat i)
  let w_z : Fin d → ℤ := fun i ↦ z i / (k₀ : ℤ)
  have hdvd_z : ∀ i : Fin d, (k₀ : ℤ) ∣ z i := fun i ↦
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  have hwz_mul : ∀ i : Fin d, (k₀ : ℤ) * w_z i = z i := fun i ↦
    Int.mul_ediv_cancel' (hdvd_z i)
  have hwz_prim : w_z ∈ primIntVectors d := by
    refine ⟨fun hw0 ↦ hz0 (funext fun i ↦ by simp [← hwz_mul i, congr_fun hw0 i]),
      fun m hm hdivm ↦ ?_⟩
    have hdvd_k : ∀ i : Fin d, m * k₀ ∣ (z i).natAbs := fun i ↦ by
      obtain ⟨q, hq⟩ := hdivm i
      have hzi : z i = (k₀ : ℤ) * (m : ℤ) * q := by rw [← hwz_mul i, hq]; ring
      have hnat : (z i).natAbs = (m * k₀) * q.natAbs := by
        calc (z i).natAbs = ((k₀ : ℤ) * (m : ℤ) * q).natAbs := congrArg Int.natAbs hzi
          _ = k₀ * m * q.natAbs := by simp [Int.natAbs_mul]
          _ = m * k₀ * q.natAbs := by ring
      exact ⟨q.natAbs, hnat⟩
    have hm_dvd : m * k₀ ∣ k₀ := Finset.dvd_gcd fun i _ ↦ hdvd_k i
    have hle : m * k₀ ≤ k₀ := Nat.le_of_dvd hk₀_pos hm_dvd
    nlinarith
  let k_pos : ℕ+ := ⟨k₀, hk₀_pos⟩
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (g.1.mulVec fun i ↦ (w_z i : ℝ))
  have hw_prim : w ∈ unimodularPrimVectorsOfMatrix g :=
    (mem_unimodularPrimVectorsOfMatrix_iff g).mpr ⟨w_z, hwz_prim, rfl⟩
  have hkw : (k_pos : ℝ) • w = WithLp.toLp 2 (g.1.mulVec fun i ↦ (z i : ℝ)) := by
    have hmul_s : (k₀ : ℝ) • (g.1.mulVec fun j ↦ (w_z j : ℝ)) = g.1.mulVec fun j ↦ (z j : ℝ) := by
      rw [← Matrix.mulVec_smul]; congr 1; ext j
      simp only [Pi.smul_apply, smul_eq_mul]; exact_mod_cast hwz_mul j
    ext i; exact congr_fun hmul_s i
  refine ⟨(k_pos, w), ⟨hw_prim, hkw⟩, fun ⟨k', w'⟩ ⟨hw'_prim, hk'w'⟩ ↦ ?_⟩
  rw [mem_unimodularPrimVectorsOfMatrix_iff] at hw'_prim
  obtain ⟨z', hz'_prim, rfl⟩ := hw'_prim
  have hmul : (fun i ↦ (((k' : ℤ) * z' i : ℤ) : ℝ)) = fun i ↦ (((k₀ : ℤ) * w_z i : ℤ) : ℝ) := by
    have h1 : WithLp.toLp 2 (g.1.mulVec fun i ↦ (((k' : ℤ) * z' i : ℤ) : ℝ)) =
        WithLp.toLp 2 (g.1.mulVec fun i ↦ (((k₀ : ℤ) * w_z i : ℤ) : ℝ)) := by
      have hk'eq : (k' : ℝ) • WithLp.toLp 2 (g.1.mulVec fun i ↦ (z' i : ℝ)) =
          WithLp.toLp 2 (g.1.mulVec fun i ↦ (((k' : ℤ) * z' i : ℤ) : ℝ)) := by
        have hc : (fun i ↦ (((k' : ℤ) * z' i : ℤ) : ℝ)) = (k' : ℝ) • fun i ↦ (z' i : ℝ) := by
          ext i; push_cast; rfl
        ext i; change (k' : ℝ) * (g.1.mulVec fun i ↦ (z' i : ℝ)) i =
          (g.1.mulVec fun i ↦ (((k' : ℤ) * z' i : ℤ) : ℝ)) i
        rw [hc, Matrix.mulVec_smul]; rfl
      have hkeq : (k_pos : ℝ) • w =
          WithLp.toLp 2 (g.1.mulVec fun i ↦ (((k₀ : ℤ) * w_z i : ℤ) : ℝ)) := by
        have hc : (fun i ↦ (((k₀ : ℤ) * w_z i : ℤ) : ℝ)) = (k₀ : ℝ) • fun i ↦ (w_z i : ℝ) := by
          ext i; push_cast; rfl
        ext i; change (k₀ : ℝ) * (g.1.mulVec fun i ↦ (w_z i : ℝ)) i =
          (g.1.mulVec fun i ↦ (((k₀ : ℤ) * w_z i : ℤ) : ℝ)) i
        rw [hc, Matrix.mulVec_smul]; rfl
      rw [← hk'eq, hk'w', ← hkw, hkeq]
    have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ g⁻¹.1.mulVec u.ofLp) h1
    have hmul_id : g⁻¹.1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp only [Matrix.mulVec_mulVec, hmul_id, Matrix.one_mulVec] at h2
    exact h2
  have hz_eq : ∀ i : Fin d, (k' : ℤ) * z' i = (k₀ : ℤ) * w_z i := fun i ↦
    Int.cast_injective (α := ℝ) (congr_fun hmul i)
  have hk_dvd_k' : k₀ ∣ (k' : ℕ) := by
    by_contra hnd
    let p := Nat.gcd k₀ (k' : ℕ)
    have hp_pos : 0 < p := Nat.gcd_pos_of_pos_left _ hk₀_pos
    let q := k₀ / p
    have hq_gt : 1 < q := by
      by_contra hle
      have hq1 : q = 1 := by
        have hq_pos : 0 < q := Nat.div_pos (Nat.gcd_le_left _ hk₀_pos) hp_pos
        omega
      have hdiv : k₀ ∣ (k' : ℕ) := by
        have hk0_eq : k₀ = p * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k₀ (k' : ℕ))).symm
        rw [hk0_eq, hq1, mul_one]; exact Nat.gcd_dvd_right k₀ (k' : ℕ)
      exact hnd hdiv
    have hcop : Nat.Coprime q ((k' : ℕ) / p) := Nat.coprime_div_gcd_div_gcd hp_pos
    have hq_dvd_z' : ∀ i : Fin d, q ∣ (z' i).natAbs := fun i ↦ by
      have hzi := congrArg Int.natAbs (hz_eq i)
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hzi
      have hp_eq : ((k' : ℕ) / p) * (z' i).natAbs = q * (w_z i).natAbs := by
        apply Nat.eq_of_mul_eq_mul_left hp_pos
        rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right k₀ (k' : ℕ)), hzi,
          ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left k₀ (k' : ℕ))]
      exact hcop.dvd_of_dvd_mul_left ⟨(w_z i).natAbs, hp_eq⟩
    exact hz'_prim.2 q (by omega : 2 ≤ q) fun i ↦ Int.natCast_dvd.mpr (hq_dvd_z' i)
  have hk'_dvd_k : (k' : ℕ) ∣ k₀ := by
    by_contra hnd
    let p := Nat.gcd (k' : ℕ) k₀
    have hp_pos : 0 < p := Nat.gcd_pos_of_pos_left _ k'.2
    let q := (k' : ℕ) / p
    have hq_gt : 1 < q := by
      by_contra hle
      have hq1 : q = 1 := by
        have hq_pos : 0 < q := Nat.div_pos (Nat.gcd_le_left _ k'.2) hp_pos
        omega
      have hdiv : (k' : ℕ) ∣ k₀ := by
        have hk'_eq : (k' : ℕ) = p * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ k₀)).symm
        rw [hk'_eq, hq1, mul_one]; exact Nat.gcd_dvd_right (k' : ℕ) k₀
      exact hnd hdiv
    have hcop : Nat.Coprime q (k₀ / p) := Nat.coprime_div_gcd_div_gcd hp_pos
    have hq_dvd_wz : ∀ i : Fin d, q ∣ (w_z i).natAbs := fun i ↦ by
      have hzi := congrArg Int.natAbs (hz_eq i)
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hzi
      have hp_eq : (k₀ / p) * (w_z i).natAbs = q * (z' i).natAbs := by
        apply Nat.eq_of_mul_eq_mul_left hp_pos
        rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right (k' : ℕ) k₀), ← hzi,
          ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left (k' : ℕ) k₀)]
      exact hcop.dvd_of_dvd_mul_left ⟨(z' i).natAbs, hp_eq⟩
    exact hwz_prim.2 q (by omega : 2 ≤ q) fun i ↦ Int.natCast_dvd.mpr (hq_dvd_wz i)
  have hk_eq : (k' : ℕ) = k₀ := Nat.dvd_antisymm hk'_dvd_k hk_dvd_k'
  have hk_pos_eq : k' = k_pos := PNat.coe_injective hk_eq
  have hw_eq : WithLp.toLp 2 (g.1.mulVec fun i ↦ (z' i : ℝ)) = w := by
    have hmul' : (k₀ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk₀_pos.ne'
    have hz'_eq : z' = w_z := funext fun i ↦ mul_left_cancel₀ hmul' (by
      have := hz_eq i; rwa [hk_eq] at this)
    rw [hz'_eq]
  exact Prod.ext hk_pos_eq hw_eq

private lemma exists_scaling_const_nonzero_lattice {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
        ∫⁻ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
          ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A).encard :
            ℝ≥0∞) ∂(slQuotientProbMeasure d) =
          (c : ℝ≥0∞) * volume A := by
  obtain ⟨c₀, hc₀_pos, hc₀_eq⟩ := exists_primCountMeasure_eq_smul_volume hd
  have hsum_k : Summable fun k : ℕ+ ↦ ((k : ℝ) ^ d)⁻¹ := by
    have hs : Summable fun n : ℕ ↦ ((n : ℝ) ^ d)⁻¹ := by
      have hgt : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      simpa only [Real.rpow_natCast] using Real.summable_nat_rpow_inv.mpr hgt
    exact hs.comp_injective PNat.coe_injective
  let ζ : ℝ≥0 := ⟨∑' k : ℕ+, ((k : ℝ) ^ d)⁻¹, tsum_nonneg fun k ↦ by positivity⟩
  have hζ_pos : 0 < ζ := by
    change (0 : ℝ) < ∑' k : ℕ+, ((k : ℝ) ^ d)⁻¹
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < (((1 : ℕ+) : ℝ) ^ d)⁻¹)
      (hsum_k.le_tsum 1 (fun k _ ↦ by positivity))
  refine ⟨c₀ * ζ, mul_pos hc₀_pos hζ_pos, fun A hA ↦ ?_⟩
  have hdecomp : ∀ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A).encard :
        ℝ≥0∞) =
      ∑' k : ℕ+, ((unimodularPrimVectorsOfCoset x ∩
        ((fun w : EuclideanSpace ℝ (Fin d) ↦ (k : ℝ) • w) ⁻¹' A)).encard : ℝ≥0∞) := by
    intro x
    induction x using QuotientGroup.induction_on with | H g =>
    rw [unimodularLatticeOfCoset_mk, unimodularPrimVectorsOfCoset_mk]
    let S : ℕ+ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
      (fun w : EuclideanSpace ℝ (Fin d) ↦ (k : ℝ) • w) ''
        (unimodularPrimVectorsOfMatrix g ∩
          ((fun w : EuclideanSpace ℝ (Fin d) ↦ (k : ℝ) • w) ⁻¹' A))
    have hS_eq : ((unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A =
        ⋃ k : ℕ+, S k := by
      ext v; simp only [Set.mem_iUnion, Set.mem_image, S]
      constructor
      · rintro ⟨⟨hv_lat, hv0⟩, hvA⟩
        obtain ⟨⟨k, w⟩, ⟨hw_prim, hkw⟩, _⟩ := nonzero_lattice_unique_prim_mul g hv_lat hv0
        exact ⟨k, w, ⟨hw_prim, by simpa [hkw] using hvA⟩, hkw⟩
      · rintro ⟨k, w, ⟨hw_prim, hkwA⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, hkwA⟩
        · rw [mem_unimodularPrimVectorsOfMatrix_iff] at hw_prim
          obtain ⟨z, _, rfl⟩ := hw_prim
          change _ ∈ unimodularLatticeOfMatrix g
          rw [mem_unimodularLatticeOfMatrix_iff]
          refine ⟨fun i ↦ (k : ℤ) * z i, ?_⟩
          have hcast : (fun i ↦ (((k : ℤ) * z i : ℤ) : ℝ)) = (k : ℝ) • fun i ↦ (z i : ℝ) := by
            ext i; push_cast; rfl
          ext i; change (g.1.mulVec fun i ↦ (((k : ℤ) * z i : ℤ) : ℝ)) i =
            (k : ℝ) * (g.1.mulVec fun i ↦ (z i : ℝ)) i
          rw [hcast, Matrix.mulVec_smul]; rfl
        · intro h0
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
          have hw0 : w = 0 := (smul_eq_zero_iff_right hk0).mp h0
          have hw0_prim := hw_prim
          rw [← unimodularPrimVectorsOfCoset_mk] at hw0_prim
          exact zero_notMem_unimodularPrimVectorsOfCoset (QuotientGroup.mk g) (hw0 ▸ hw0_prim)
    have hS_disj : Pairwise (Disjoint on S) := fun k₁ k₂ hne ↦ by
      dsimp only [onFun]
      rw [Set.disjoint_left]
      rintro v ⟨w₁, ⟨hw₁, _⟩, rfl⟩ ⟨w₂, ⟨hw₂, _⟩, hvw⟩
      have hv_lat : (k₁ : ℝ) • w₁ ∈ unimodularLatticeOfMatrix g := by
        rw [mem_unimodularPrimVectorsOfMatrix_iff] at hw₁
        obtain ⟨z, _, rfl⟩ := hw₁
        rw [mem_unimodularLatticeOfMatrix_iff]
        refine ⟨fun i ↦ (k₁ : ℤ) * z i, ?_⟩
        have hcast : (fun i ↦ (((k₁ : ℤ) * z i : ℤ) : ℝ)) = (k₁ : ℝ) • fun i ↦ (z i : ℝ) := by
          ext i; push_cast; rfl
        ext i; change (g.1.mulVec fun i ↦ (((k₁ : ℤ) * z i : ℤ) : ℝ)) i =
          (k₁ : ℝ) * (g.1.mulVec fun i ↦ (z i : ℝ)) i
        rw [hcast, Matrix.mulVec_smul]; rfl
      have hv0 : (k₁ : ℝ) • w₁ ≠ 0 := by
        intro h0
        have hk0 : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k₁.ne_zero
        rw [← unimodularPrimVectorsOfCoset_mk] at hw₁
        exact zero_notMem_unimodularPrimVectorsOfCoset (QuotientGroup.mk g)
          ((smul_eq_zero_iff_right hk0).mp h0 ▸ hw₁)
      have heq_pair := (nonzero_lattice_unique_prim_mul g hv_lat hv0).unique
        (y₁ := (k₁, w₁)) (y₂ := (k₂, w₂)) ⟨hw₁, rfl⟩ ⟨hw₂, hvw⟩
      exact hne (congrArg Prod.fst heq_pair)
    have hS_meas : ∀ k : ℕ+, MeasurableSet (S k) := fun k ↦ by
      have hcnt : (S k).Countable := by
        refine Set.Countable.image ?_ _
        have heq_sub : unimodularPrimVectorsOfMatrix g =
            unimodularPrimVectorsOfCoset (QuotientGroup.mk g) := rfl
        rw [heq_sub]
        exact (countable_unimodularPrimVectorsOfCoset _).mono Set.inter_subset_left
      exact hcnt.measurableSet
    rw [hS_eq]
    calc ((⋃ k : ℕ+, S k).encard : ℝ≥0∞)
        = (Measure.count : Measure (EuclideanSpace ℝ (Fin d))) (⋃ k : ℕ+, S k) := by
          rw [Measure.count_apply (MeasurableSet.iUnion hS_meas)]
      _ = ∑' k : ℕ+, (Measure.count : Measure (EuclideanSpace ℝ (Fin d))) (S k) :=
          measure_iUnion hS_disj hS_meas
      _ = ∑' k : ℕ+, ((unimodularPrimVectorsOfMatrix g ∩
            ((fun w : EuclideanSpace ℝ (Fin d) ↦ (k : ℝ) • w) ⁻¹' A)).encard : ℝ≥0∞) := by
          refine tsum_congr fun k ↦ ?_
          rw [Measure.count_apply (hS_meas k)]
          dsimp only [S]
          have hinj : Function.Injective (fun w : EuclideanSpace ℝ (Fin d) ↦ (k : ℝ) • w) :=
            smul_right_injective _ (Nat.cast_ne_zero.mpr k.ne_zero)
          rw [hinj.encard_image]
  simp_rw [hdecomp]
  rw [lintegral_tsum (f := fun (k : ℕ+) (x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d) ↦
      ((unimodularPrimVectorsOfCoset x ∩
        ((fun w : EuclideanSpace ℝ (Fin d) ↦ (k : ℝ) • w) ⁻¹' A)).encard : ℝ≥0∞))
    (fun k ↦ (measurable_encard_unimodularPrimVectors_inter
      (hA.preimage (continuous_const_smul (k : ℝ)).measurable)).aemeasurable)]
  have hterm : ∀ k : ℕ+, (∫⁻ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
        ((unimodularPrimVectorsOfCoset x ∩
          ((fun w : EuclideanSpace ℝ (Fin d) ↦ (k : ℝ) • w) ⁻¹' A)).encard : ℝ≥0∞)
        ∂(slQuotientProbMeasure d)) =
      (c₀ : ℝ≥0∞) * ENNReal.ofReal (((k : ℝ) ^ d)⁻¹) * volume A := fun k ↦ by
    have hpre_meas : MeasurableSet ((fun w : EuclideanSpace ℝ (Fin d) ↦ (k : ℝ) • w) ⁻¹' A) :=
      hA.preimage (continuous_const_smul (k : ℝ)).measurable
    rw [← primCountMeasure_apply hpre_meas, hc₀_eq _ hpre_meas]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
    have hvol_smul : volume ((fun w : EuclideanSpace ℝ (Fin d) ↦ (k : ℝ) • w) ⁻¹' A) =
        ENNReal.ofReal (((k : ℝ) ^ d)⁻¹) * volume A := by
      have heq_set : (fun w : EuclideanSpace ℝ (Fin d) ↦ (k : ℝ) • w) ⁻¹' A =
          (k : ℝ)⁻¹ • A := by
        ext v; rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hk_pos.ne'),
          inv_inv]
      rw [heq_set, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hk_pos.le),
        finrank_euclideanSpace_fin, inv_pow]
    rw [hvol_smul, mul_assoc]
  simp_rw [hterm, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  have hζ_enn : ENNReal.ofReal (∑' k : ℕ+, ((k : ℝ) ^ d)⁻¹) = (ζ : ℝ≥0∞) := by
    change ENNReal.ofReal (ζ : ℝ) = (ζ : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_k, hζ_enn, ENNReal.coe_mul]

private noncomputable def slLinearEquivPi {d : ℕ} (g : SL(d, ℝ)) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun v := g.1.mulVec v
  invFun v := g⁻¹.1.mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  map_add' _ _ := Matrix.mulVec_add _ _ _
  map_smul' _ _ := Matrix.mulVec_smul _ _ _

private noncomputable def slLinearEquiv {d : ℕ} (g : SL(d, ℝ)) :
    (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (slLinearEquivPi g).toContinuousLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv

private lemma slLinearEquiv_pi_single {d : ℕ} (g : SL(d, ℝ)) (j : Fin d) :
    slLinearEquiv g (Pi.single j 1) = matrixCols g.1 j := by
  ext i
  simp [slLinearEquiv, slLinearEquivPi, Matrix.mulVec_single, matrixCols_apply_ofLp]

private lemma covolume_unimodularLattice_eq_one {d : ℕ} (g : SL(d, ℝ)) :
    let b_g : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      (Pi.basisFun ℝ (Fin d)).map (slLinearEquiv g).toLinearEquiv
    ZLattice.covolume (Submodule.span ℤ (Set.range b_g)) volume = 1 := by
  intro b_g
  have he_mp : MeasurePreserving (slLinearEquiv g) volume volume := by
    have h1 : MeasurePreserving (slLinearEquivPi g).toContinuousLinearEquiv volume volume := by
      refine ⟨(slLinearEquivPi g).toContinuousLinearEquiv.continuous.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply (slLinearEquivPi g).toContinuousLinearEquiv.continuous.measurable hs]
      have hlin_det : LinearMap.det (slLinearEquivPi g : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = 1 := by
        have heq_lin : (slLinearEquivPi g : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = Matrix.toLin' g.1 := by
          ext v i; simp [slLinearEquivPi, Matrix.toLin'_apply]
        rw [heq_lin, LinearMap.det_toLin']; exact g.2
      have hpre := Measure.addHaar_preimage_linearMap (volume : Measure (Fin d → ℝ))
        (by rw [hlin_det]; exact one_ne_zero) s
      change (volume : Measure (Fin d → ℝ)) ((slLinearEquivPi g).toLinearMap ⁻¹' s) = volume s
      rw [hpre, hlin_det, inv_one, abs_one, ENNReal.ofReal_one, one_mul]
    have h2 : MeasurePreserving (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
        volume volume := PiLp.volume_preserving_toLp (Fin d)
    exact h2.comp h1
  have hcomap_eq : ZLattice.comap ℝ (Submodule.span ℤ (Set.range b_g))
      (slLinearEquiv g).toLinearMap =
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))) := by
    ext v
    change slLinearEquiv g v ∈ Submodule.span ℤ (Set.range b_g) ↔
      v ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))
    rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, (slLinearEquiv g).injective ?_⟩
      rw [map_sum]; simp_rw [map_zsmul]; exact hc
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      rw [map_sum]; simp_rw [map_zsmul]; rfl
  rw [← ZLattice.covolume_comap _ volume volume he_mp, hcomap_eq]
  have hfd := ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin d)) volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume hfd,
    ZSpan.fundamentalDomain_pi_basisFun, Measure.real, Real.volume_pi_Ico]
  simp

private lemma scaling_const_eq_one {d : ℕ} (hd : 2 ≤ d) :
    ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      ∫⁻ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
        ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A).encard :
          ℝ≥0∞) ∂(slQuotientProbMeasure d) = volume A := by
  obtain ⟨c, hc_pos, hc_eq⟩ := exists_scaling_const_nonzero_lattice hd
  have hball1_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hpos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    exact ENNReal.toReal_pos hpos.ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne
  let F : ℕ → (SL(d, ℝ) ⧸ specialLinearIntSubgroup d) → ℝ := fun n x ↦
    ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
      Metric.closedBall 0 (n : ℝ)).encard.toENNReal.toReal) /
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (slQuotientProbMeasure d) := fun n ↦
    (((measurable_encard_unimodularLattice_sdiff_zero_inter
      measurableSet_closedBall).ennreal_toReal).div_const _).aestronglyMeasurable
  have hF_int_eq : ∀ n : ℕ, 1 ≤ n →
      ∫ x, F n x ∂(slQuotientProbMeasure d) = (c : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hvol_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) := by
      have hpos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) :=
        (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hn_pos⟩).trans_le
          (measure_mono Metric.ball_subset_closedBall)
      exact ENNReal.toReal_pos hpos.ne'
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).measure_lt_top.ne
    have hlint : ∫⁻ x, ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
          Metric.closedBall 0 (n : ℝ)).encard : ℝ≥0∞) ∂(slQuotientProbMeasure d) =
        (c : ℝ≥0∞) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) :=
      hc_eq (Metric.closedBall 0 (n : ℝ)) measurableSet_closedBall
    have hlint_lt : ∫⁻ x, ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
          Metric.closedBall 0 (n : ℝ)).encard : ℝ≥0∞) ∂(slQuotientProbMeasure d) < ⊤ := by
      rw [hlint]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).measure_lt_top
    have hint_count : Integrable (fun x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d ↦
        ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
        Metric.closedBall 0 (n : ℝ)).encard.toENNReal.toReal)) (slQuotientProbMeasure d) := by
      refine ⟨(measurable_encard_unimodularLattice_sdiff_zero_inter
        measurableSet_closedBall).ennreal_toReal.aestronglyMeasurable, ?_⟩
      have heq_en : (fun x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d ↦
            ‖((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \
            {0}) ∩ Metric.closedBall 0 (n : ℝ)).encard.toENNReal.toReal)‖ₑ) =
          fun x ↦ ENNReal.ofReal ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \
            {0}) ∩ Metric.closedBall 0 (n : ℝ)).encard.toENNReal.toReal) := by
        funext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      change ∫⁻ x, _ ∂(slQuotientProbMeasure d) < ⊤
      rw [heq_en]
      exact (lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le).trans_lt hlint_lt
    have hint_toReal : ∫ x, ((((unimodularLatticeOfCoset x :
          Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
          Metric.closedBall 0 (n : ℝ)).encard.toENNReal.toReal) ∂(slQuotientProbMeasure d) =
        (c : ℝ) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        hint_count.1]
      have hae_fin : ∀ᵐ x ∂(slQuotientProbMeasure d),
          ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
            Metric.closedBall 0 (n : ℝ)).encard : ℝ≥0∞) ≠ ⊤ :=
        (ae_lt_top (measurable_encard_unimodularLattice_sdiff_zero_inter measurableSet_closedBall)
          hlint_lt.ne).mono fun _ hx ↦ hx.ne
      have hcongr : ∫⁻ x, ENNReal.ofReal ((((unimodularLatticeOfCoset x :
            Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
            Metric.closedBall 0 (n : ℝ)).encard.toENNReal.toReal) ∂(slQuotientProbMeasure d) =
          ∫⁻ x, ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
            Metric.closedBall 0 (n : ℝ)).encard : ℝ≥0∞) ∂(slQuotientProbMeasure d) := by
        refine lintegral_congr_ae (hae_fin.mono fun x hx ↦ ?_)
        exact ENNReal.ofReal_toReal hx
      rw [hcongr, hlint, ENNReal.toReal_mul, ENNReal.coe_toReal]; rfl
    change ∫ x, ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
        Metric.closedBall 0 (n : ℝ)).encard.toENNReal.toReal) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))
        ∂(slQuotientProbMeasure d) = (c : ℝ)
    rw [integral_div, hint_toReal, mul_div_cancel_right₀ _ hvol_pos.ne']
  have hF_dom : ∀ n : ℕ, ∀ᵐ x ∂(slQuotientProbMeasure d),
      ‖F n x‖ ≤ hkzDominatingBound d x := by
    intro n
    by_cases hn : 1 ≤ n
    · filter_upwards
        [encard_unimodularLattice_sdiff_zero_closedBall_div_le_hkzDominatingBound hd hn]
        with x hx
      have hF_nn : 0 ≤ F n x := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      rwa [Real.norm_of_nonneg hF_nn]
    · have hn0 : n = 0 := by omega
      subst hn0
      refine Eventually.of_forall fun x ↦ ?_
      have hzero : F 0 x = 0 := by
        dsimp only [F]; simp only [Nat.cast_zero, Metric.closedBall_zero]
        have hemp : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ {0} =
            ∅ :=
          Set.eq_empty_of_forall_notMem fun v ⟨⟨_, hv0⟩, hvs⟩ ↦ hv0 hvs
        rw [hemp, Set.encard_empty]; simp
      rw [hzero, norm_zero]; exact ENNReal.toReal_nonneg
  have hF_tendsto : ∀ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      Tendsto (fun n ↦ F n x) atTop (𝓝 1) := fun x ↦ by
    induction x using QuotientGroup.induction_on with | H g =>
    let b_g : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      (Pi.basisFun ℝ (Fin d)).map (slLinearEquiv g).toLinearEquiv
    let L_g : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range b_g)
    have hb_eq : ∀ j : Fin d, b_g j = matrixCols g.1 j := fun j ↦ by
      dsimp only [b_g]; rw [Basis.map_apply, Pi.basisFun_apply]
      exact slLinearEquiv_pi_single g j
    have hLg_eq : (L_g : Set (EuclideanSpace ℝ (Fin d))) = unimodularLatticeOfMatrix g := by
      ext v
      simp only [L_g, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun,
        mem_unimodularLatticeOfMatrix_iff]
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨z, ?_⟩
        ext i
        simp_rw [hb_eq]
        change (WithLp.toLp 2 (g.1.mulVec fun j ↦ (z j : ℝ))).ofLp i =
          (∑ j : Fin d, z j • matrixCols g.1 j).ofLp i
        rw [WithLp.ofLp_sum]; simp [Matrix.mulVec, dotProduct, mul_comm]
      · rintro ⟨z, rfl⟩
        refine ⟨z, ?_⟩
        ext i
        simp_rw [hb_eq]
        change (∑ j : Fin d, z j • matrixCols g.1 j).ofLp i =
          (WithLp.toLp 2 (g.1.mulVec fun j ↦ (z j : ℝ))).ofLp i
        rw [WithLp.ofLp_sum]; simp [Matrix.mulVec, dotProduct, mul_comm]
    have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
      refine ⟨⟨WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1), 0, fun h ↦ ?_⟩⟩
      simpa using congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⟨0, by omega⟩) h
    have hfront : volume (frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) = 0 := by
      rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero]
      exact Measure.addHaar_sphere volume 0 1
    have hcov := ZLattice.covolume.tendsto_card_div_pow' L_g
      isBounded_closedBall measurableSet_closedBall hfront
    rw [finrank_euclideanSpace_fin, covolume_unimodularLattice_eq_one g, div_one] at hcov
    have hcov_div : Tendsto (fun n : ℕ ↦
        ((Nat.card (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
          ((n : ℝ)⁻¹ • (L_g : Set (EuclideanSpace ℝ (Fin d)))) :
            Set (EuclideanSpace ℝ (Fin d))) : ℝ) / (n : ℝ) ^ d) /
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) atTop (𝓝 1) := by
      simpa only [div_self hball1_pos.ne'] using hcov.div_const
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
    have hsub_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) /
        ((n : ℝ) ^ d * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d) atTop atTop :=
        (tendsto_pow_atTop (by omega : d ≠ 0)).comp tendsto_natCast_atTop_atTop
      have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) atTop atTop :=
        hpow.atTop_mul_const hball1_pos
      exact tendsto_const_nhds.div_atTop hmul
    have hlim : Tendsto (fun n : ℕ ↦
        ((Nat.card (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
          ((n : ℝ)⁻¹ • (L_g : Set (EuclideanSpace ℝ (Fin d)))) :
            Set (EuclideanSpace ℝ (Fin d))) : ℝ) / (n : ℝ) ^ d) /
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) -
        1 / ((n : ℝ) ^ d * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)))
        atTop (𝓝 (1 - 0)) := hcov_div.sub hsub_tend
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := hn_pos.le
    have hvol_scale : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) =
        (n : ℝ) ^ d * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      have hball_eq : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) =
          (n : ℝ) • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        ext v; simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set_iff_inv_smul_mem₀
          hn_pos.ne', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0)]
        rw [inv_mul_le_one₀ hn_pos]
      rw [hball_eq, Measure.real, Measure.addHaar_smul_of_nonneg volume hn0,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hn0 d)]
      rfl
    have hfin_ball : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) ∩
        (unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d)))).Finite := by
      rw [← hLg_eq]
      exact ZSpan.setFinite_inter b_g isBounded_closedBall
    have hcard_eq : Nat.card (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
          ((n : ℝ)⁻¹ • (L_g : Set (EuclideanSpace ℝ (Fin d)))) :
            Set (EuclideanSpace ℝ (Fin d))) =
        (((unimodularLatticeOfCoset (QuotientGroup.mk g) :
          Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
          Metric.closedBall 0 (n : ℝ)).encard.toNat + 1 := by
      have hbij : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
          ((n : ℝ)⁻¹ • (L_g : Set (EuclideanSpace ℝ (Fin d)))) :
            Set (EuclideanSpace ℝ (Fin d))) ≃
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) ∩
            (unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d))) :
              Set (EuclideanSpace ℝ (Fin d))) := by
        refine ⟨fun ⟨v, hv1, hv2⟩ ↦ ⟨(n : ℝ) • v, ?_, ?_⟩,
          fun ⟨w, hw1, hw2⟩ ↦ ⟨(n : ℝ)⁻¹ • w, ?_, ?_⟩,
          fun ⟨v, _⟩ ↦ Subtype.ext (inv_smul_smul₀ hn_pos.ne' v),
          fun ⟨w, _⟩ ↦ Subtype.ext (smul_inv_smul₀ hn_pos.ne' w)⟩
        · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hn0]
          rw [Metric.mem_closedBall, dist_zero_right] at hv1
          nlinarith
        · rcases hv2 with ⟨u, hu, rfl⟩
          rw [smul_inv_smul₀ hn_pos.ne']; rwa [← hLg_eq]
        · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hn0), inv_mul_le_one₀ hn_pos]
          simpa [Metric.mem_closedBall, dist_zero_right] using hw1
        · exact ⟨w, by rwa [hLg_eq], rfl⟩
      rw [Nat.card_congr hbij]
      have hfin' : (((unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
          Metric.closedBall 0 (n : ℝ)).Finite := by
        refine hfin_ball.subset ?_
        rintro v ⟨⟨hv1, _⟩, hv2⟩; exact ⟨hv2, hv1⟩
      have hset_eq : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) ∩
          (unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d)))) =
          insert 0 (((unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
            Metric.closedBall 0 (n : ℝ)) := by
        ext v
        constructor
        · rintro ⟨hv_b, hv_l⟩; by_cases hv0 : v = 0
          · exact Or.inl hv0
          · exact Or.inr ⟨⟨hv_l, hv0⟩, hv_b⟩
        · rintro (rfl | ⟨⟨hv_l, _⟩, hv_b⟩)
          · exact ⟨by simp [hn0], (unimodularLatticeOfMatrix g).zero_mem⟩
          · exact ⟨hv_b, hv_l⟩
      have hnot0 : (0 : EuclideanSpace ℝ (Fin d)) ∉
          (((unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
            Metric.closedBall 0 (n : ℝ)) := by simp
      have hnc : (insert (0 : EuclideanSpace ℝ (Fin d))
          (((unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
            Metric.closedBall 0 (n : ℝ))).ncard =
          (((unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
            Metric.closedBall 0 (n : ℝ)).ncard + 1 := Set.ncard_insert_of_notMem hnot0 hfin'
      change (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) ∩
          (unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d)))).ncard = _
      rw [hset_eq, hnc, unimodularLatticeOfCoset_mk, Set.ncard_def]
    have hfin_enc : ((((unimodularLatticeOfCoset (QuotientGroup.mk g) :
        Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
        Metric.closedBall 0 (n : ℝ)).encard) ≠ ⊤ := by
      rw [unimodularLatticeOfCoset_mk]
      exact (hfin_ball.subset (by rintro v ⟨⟨hv1, _⟩, hv2⟩; exact ⟨hv2, hv1⟩)).encard_lt_top.ne
    have htoReal_eq : ((((unimodularLatticeOfCoset (QuotientGroup.mk g) :
        Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
        Metric.closedBall 0 (n : ℝ)).encard.toENNReal.toReal) =
        (((((unimodularLatticeOfCoset (QuotientGroup.mk g) :
          Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
          Metric.closedBall 0 (n : ℝ)).encard.toNat : ℕ) : ℝ) := by
      conv_lhs => rw [← ENat.natCast_toNat hfin_enc]
      rw [ENat.toENNReal_coe, ENNReal.toReal_natCast]
    dsimp only [F]
    rw [hcard_eq, hvol_scale, htoReal_eq]
    push_cast; field_simp [hn_pos.ne', hball1_pos.ne']; ring
  have hlim_int := tendsto_integral_of_dominated_convergence (hkzDominatingBound d)
    hF_meas (integrable_hkzDominatingBound hd) hF_dom (Eventually.of_forall hF_tendsto)
  have hconst_int : ∫ _x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d, (1 : ℝ)
      ∂(slQuotientProbMeasure d) = 1 := by simp
  rw [hconst_int] at hlim_int
  have hc_real_eq : (c : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds
    (hlim_int.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn; exact hF_int_eq n hn))
  have hc_eq_one : c = 1 := NNReal.coe_injective hc_real_eq
  intro A hA; simpa [hc_eq_one] using hc_eq A hA

end WeilRightCosetAndNormalization

/-! ### 2. Siegel's Mean Value Theorem, $d = 2$ witnesses, and $d = 1$ counterexample -/

section SiegelMeanValueAndWitnesses

/-- **Siegel's Mean Value Theorem (indicator form, $d \ge 2$)**: for every measurable set
$A \subseteq \mathbb{R}^d$,
$$\int_{X_d} |(\Lambda(x) \setminus \{0\}) \cap A| \, d\mu_{X_d}(x) = \mathrm{vol}(A).$$ -/
theorem lintegral_encard_unimodularLattice_sdiff_zero {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    ∫⁻ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A).encard :
        ℝ≥0∞) ∂(slQuotientProbMeasure d) = volume A :=
  scaling_const_eq_one hd A hA

/-- **Siegel's Mean Value Theorem (sets excluding $0$, $d \ge 2$)**: for every measurable set
$A \subseteq \mathbb{R}^d$ with $0 \notin A$,
$$\int_{X_d} |\Lambda(x) \cap A| \, d\mu_{X_d}(x) = \mathrm{vol}(A).$$ -/
theorem lintegral_encard_unimodularLattice_inter_of_zero_notMem {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ A) :
    ∫⁻ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      (((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) ∩ A).encard :
        ℝ≥0∞) ∂(slQuotientProbMeasure d) = volume A := by
  have heq : ∀ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) ∩ A) =
      (((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A) := fun x ↦ by
    ext v
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun hv0 ↦ h0 (hv0 ▸ h2)⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  simp_rw [heq]
  exact lintegral_encard_unimodularLattice_sdiff_zero hd hA

/-- **Positive hitting measure (Minkowski--Siegel existence, $d \ge 2$)**: if $A \subseteq
\mathbb{R}^d$ is measurable with $0 < \mathrm{vol}(A)$, then the set of unimodular lattices
$\Lambda(x)$ intersecting $A \setminus \{0\}$ has strictly positive probability measure on $X_d$. -/
theorem lintegral_encard_unimodularLattice_nonempty_sdiff_zero {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hvol : 0 < volume A) :
    0 < slQuotientProbMeasure d {x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d |
      (((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A).Nonempty} := by
  by_contra! hle
  have hnull : slQuotientProbMeasure d {x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d |
      (((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A).Nonempty} = 0 :=
    le_antisymm hle bot_le
  have hae0 : ∀ᵐ x ∂(slQuotientProbMeasure d),
      ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A).encard :
        ℝ≥0∞) = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    change (((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A).Nonempty
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hx (by simp [hemp])
  have hint0 : ∫⁻ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A).encard :
        ℝ≥0∞) ∂(slQuotientProbMeasure d) = 0 := lintegral_eq_zero_of_ae_eq_zero hae0
  rw [lintegral_encard_unimodularLattice_sdiff_zero hd hA] at hint0
  exact hvol.ne' hint0

private lemma tsum_sdiff_zero_indicator {d : ℕ}
    (x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d) {A : Set (EuclideanSpace ℝ (Fin d))} :
    (∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
        Set (EuclideanSpace ℝ (Fin d))), A.indicator (fun _ ↦ (1 : ℝ≥0∞)) v.1) =
      ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A).encard :
        ℝ≥0∞) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    (unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}
  have h1 : (∑' v : S, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) v.1) =
      ∑' v : EuclideanSpace ℝ (Fin d), S.indicator (A.indicator fun _ ↦ (1 : ℝ≥0∞)) v :=
    tsum_subtype S (A.indicator fun _ ↦ (1 : ℝ≥0∞))
  have hind : (fun v ↦ S.indicator (A.indicator fun _ ↦ (1 : ℝ≥0∞)) v) =
      (S ∩ A).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext v; by_cases hvS : v ∈ S <;> by_cases hvA : v ∈ A <;> simp [hvS, hvA]
  rw [h1, hind, ← tsum_subtype (S ∩ A) (fun _ ↦ (1 : ℝ≥0∞)), ENNReal.tsum_set_one]

private lemma tsum_finsetSum_ennreal {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑' a : α, (∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a : α, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [tsum_add, ih]

private lemma measurable_tsum_sdiff_zero_simpleFunc {d : ℕ}
    (s : SimpleFunc (EuclideanSpace ℝ (Fin d)) ℝ≥0∞) :
    Measurable fun x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d ↦
      ∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
          Set (EuclideanSpace ℝ (Fin d))), s v.1 := by
  have heq : ∀ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      (∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
          Set (EuclideanSpace ℝ (Fin d))), s v.1) =
        ∑ c ∈ s.range, c * ((((unimodularLatticeOfCoset x :
          Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ (s ⁻¹' {c})).encard : ℝ≥0∞) := by
    intro x
    have hpt : ∀ v : EuclideanSpace ℝ (Fin d), s v =
        ∑ c ∈ s.range, c * (s ⁻¹' {c}).indicator (fun _ ↦ (1 : ℝ≥0∞)) v := fun v ↦ by
      rw [Finset.sum_eq_single (s v)]
      · simp
      · intro c _ hc; simp [hc.symm]
      · intro hnot; exact absurd (s.mem_range_self v) hnot
    simp_rw [hpt, tsum_finsetSum_ennreal, ENNReal.tsum_mul_left, tsum_sdiff_zero_indicator]
  simp_rw [heq]
  exact Finset.measurable_sum _ fun c _ ↦
    (measurable_encard_unimodularLattice_sdiff_zero_inter (s.measurableSet_fiber c)).const_mul _

/-- **Siegel's Mean Value Theorem (measurable function form, $d \ge 2$)**: for every measurable
function $f : \mathbb{R}^d \to [0, \infty]$,
$$\int_{X_d} \sum_{v \in \Lambda(x) \setminus \{0\}} f(v) \, d\mu_{X_d}(x) =
\int_{\mathbb{R}^d} f(v) \, dv.$$ -/
theorem lintegral_tsum_unimodularLattice_nonzero {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      ∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
          Set (EuclideanSpace ℝ (Fin d))), f v.1 ∂(slQuotientProbMeasure d) =
      ∫⁻ v, f v ∂volume := by
  have hind : ∀ {A : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet A →
      ∫⁻ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
        ∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
            Set (EuclideanSpace ℝ (Fin d))), A.indicator (fun _ ↦ (1 : ℝ≥0∞)) v.1
          ∂(slQuotientProbMeasure d) = ∫⁻ v, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) v ∂volume := by
    intro A hA
    simp_rw [tsum_sdiff_zero_indicator]
    rw [lintegral_encard_unimodularLattice_sdiff_zero hd hA, lintegral_indicator hA,
      setLIntegral_one]
  have hsf : ∀ s : SimpleFunc (EuclideanSpace ℝ (Fin d)) ℝ≥0∞,
      ∫⁻ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
        ∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
            Set (EuclideanSpace ℝ (Fin d))), s v.1 ∂(slQuotientProbMeasure d) =
        ∫⁻ v, s v ∂volume := by
    intro s
    induction s using SimpleFunc.induction with
    | @const c s hs =>
      have hpcw : ∀ v : EuclideanSpace ℝ (Fin d),
          (SimpleFunc.piecewise s hs (SimpleFunc.const _ c) (SimpleFunc.const _ 0)) v =
            c * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) v := fun v ↦ by
        by_cases hv : v ∈ s <;> simp [SimpleFunc.piecewise_apply, hv]
      have heq_s : (fun x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d ↦
          ∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
              Set (EuclideanSpace ℝ (Fin d))),
            (SimpleFunc.piecewise s hs (SimpleFunc.const _ c) (SimpleFunc.const _ 0)) v.1) =
          fun x ↦ c * ∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
              Set (EuclideanSpace ℝ (Fin d))), s.indicator (fun _ ↦ (1 : ℝ≥0∞)) v.1 := by
        funext x; simp_rw [hpcw, ENNReal.tsum_mul_left]
      have hmeas_ind : Measurable fun x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d ↦
          ∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
              Set (EuclideanSpace ℝ (Fin d))), s.indicator (fun _ ↦ (1 : ℝ≥0∞)) v.1 := by
        simp_rw [tsum_sdiff_zero_indicator]
        exact measurable_encard_unimodularLattice_sdiff_zero_inter hs
      rw [heq_s, lintegral_const_mul _ hmeas_ind, hind hs]
      have hrhs : (fun v : EuclideanSpace ℝ (Fin d) ↦
          (SimpleFunc.piecewise s hs (SimpleFunc.const _ c) (SimpleFunc.const _ 0)) v) =
          fun v ↦ c * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) v := funext hpcw
      change _ = ∫⁻ v, (SimpleFunc.piecewise s hs (SimpleFunc.const _ c) (SimpleFunc.const _ 0)) v
          ∂volume
      rw [hrhs, lintegral_const_mul _ (measurable_const.indicator hs)]
    | @add f₁ f₂ _ ih₁ ih₂ =>
      have hsum_x : ∀ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
          (∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
              Set (EuclideanSpace ℝ (Fin d))), (f₁ + f₂) v.1) =
            (∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
                Set (EuclideanSpace ℝ (Fin d))), f₁ v.1) +
            (∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
                Set (EuclideanSpace ℝ (Fin d))), f₂ v.1) := fun x ↦ tsum_add
      simp_rw [hsum_x]
      rw [lintegral_add_left (measurable_tsum_sdiff_zero_simpleFunc f₁), ih₁, ih₂,
        ← lintegral_add_left f₁.measurable]; rfl
  let seq := SimpleFunc.eapprox f
  have hseq_mono : Monotone seq := SimpleFunc.monotone_eapprox f
  have htsum_eq : ∀ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      (∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
          Set (EuclideanSpace ℝ (Fin d))), f v.1) =
        ⨆ n : ℕ, ∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
            Set (EuclideanSpace ℝ (Fin d))), seq n v.1 := fun x ↦ by
    have hsup : ∀ v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
        Set (EuclideanSpace ℝ (Fin d))), f v.1 = ⨆ n, seq n v.1 := fun v ↦
      (SimpleFunc.iSup_eapprox_apply hf v.1).symm
    simp_rw [hsup]
    have hm : ∀ n : ℕ, Measurable fun v : ((unimodularLatticeOfCoset x :
        Set (EuclideanSpace ℝ (Fin d))) \ {0} : Set (EuclideanSpace ℝ (Fin d))) ↦ seq n v.1 :=
      fun n ↦ (seq n).measurable.comp measurable_subtype_coe
    rw [← lintegral_count (fun v : ((unimodularLatticeOfCoset x :
        Set (EuclideanSpace ℝ (Fin d))) \ {0} : Set (EuclideanSpace ℝ (Fin d))) ↦
        ⨆ n, seq n v.1),
      lintegral_iSup hm (fun _ _ hnm v ↦ hseq_mono hnm v.1)]
    simp_rw [lintegral_count]
  have hmono_tsum : Monotone fun (n : ℕ) (x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d) ↦
      ∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
          Set (EuclideanSpace ℝ (Fin d))), seq n v.1 :=
    fun _ _ hnm x ↦ tsum_le_tsum fun v ↦ hseq_mono hnm v.1
  simp_rw [htsum_eq]
  rw [lintegral_iSup (fun n ↦ measurable_tsum_sdiff_zero_simpleFunc (seq n)) hmono_tsum]
  simp_rw [hsf]
  rw [← lintegral_iSup (fun n ↦ (seq n).measurable) (fun n m hnm v ↦ hseq_mono hnm v)]
  exact lintegral_congr_ae (Eventually.of_forall fun v ↦ by
    change (⨆ n, (seq n) v) = f v
    exact SimpleFunc.iSup_eapprox_apply hf v)

/-- **Positive witness ($d = 2$ unit disk)**: on $X_2 = \mathrm{SL}(2, \mathbb{R}) /
\mathrm{SL}(2, \mathbb{Z})$, the expected number of nonzero lattice points in the open unit disk
$B(0, 1) \subseteq \mathbb{R}^2$ equals $\pi$. -/
theorem lintegral_encard_unimodularLattice_two_ball_eq :
    ∫⁻ x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2,
      ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin 2))) \ {0}) ∩
        Metric.ball 0 1).encard : ℝ≥0∞) ∂(slQuotientProbMeasure 2) =
      ENNReal.ofReal Real.pi := by
  rw [lintegral_encard_unimodularLattice_sdiff_zero (by omega) measurableSet_ball,
    EuclideanSpace.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by norm_num
  have hpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [show (↑(2 : ℕ) : ℝ) / 2 + 1 = (2 : ℝ) / 2 + 1 from rfl, hgam, div_one, hpi]

/-- **Positive hitting & non-universal witness ($d = 2$)**: for $A = B(0, 1/2) \subseteq
\mathbb{R}^2$ (area $\pi/4 \in (0, 1)$), the probability that a random unimodular lattice
$\Lambda \in X_2$ has a nonzero vector in $A$ satisfies $0 < \mu_{X_2}(\{\Lambda \mid
(\Lambda \setminus \{0\}) \cap A \ne \emptyset\}) < 1$. -/
theorem slQuotientProbMeasure_two_hit_halfBall_pos_and_lt_one :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (1 / 2)
    0 < slQuotientProbMeasure 2 {x | (((unimodularLatticeOfCoset x : Set _) \ {0}) ∩ A).Nonempty} ∧
      slQuotientProbMeasure 2
        {x | (((unimodularLatticeOfCoset x : Set _) \ {0}) ∩ A).Nonempty} < 1 := by
  intro A
  have hvolA : volume A = ENNReal.ofReal (Real.pi / 4) := by
    dsimp only [A]
    rw [EuclideanSpace.volume_ball]
    have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by norm_num
    have hpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [Fintype.card_fin, show (↑(2 : ℕ) : ℝ) / 2 + 1 = (2 : ℝ) / 2 + 1 from rfl,
      hgam, div_one, hpi, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have hvol_pos : 0 < volume A := by
    rw [hvolA, ENNReal.ofReal_pos]; exact div_pos Real.pi_pos (by norm_num)
  refine ⟨lintegral_encard_unimodularLattice_nonempty_sdiff_zero (by omega) measurableSet_ball
    hvol_pos, ?_⟩
  let H : Set (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) :=
    {x | (((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin 2))) \ {0}) ∩ A).Nonempty}
  have hle_set : ∫⁻ _ in H, (1 : ℝ≥0∞) ∂(slQuotientProbMeasure 2) ≤
      ∫⁻ x in H, ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin 2))) \ {0}) ∩
        A).encard : ℝ≥0∞) ∂(slQuotientProbMeasure 2) := by
    refine setLIntegral_mono_ae (measurable_encard_unimodularLattice_sdiff_zero_inter
      measurableSet_ball).aemeasurable (Eventually.of_forall fun x hx ↦ ?_)
    obtain ⟨v, hv⟩ := hx
    have h1 : (1 : ℕ∞) ≤ (((unimodularLatticeOfCoset x :
        Set (EuclideanSpace ℝ (Fin 2))) \ {0}) ∩ A).encard := by
      rw [← Set.encard_singleton v]; exact Set.encard_mono (Set.singleton_subset_iff.mpr hv)
    exact_mod_cast h1
  have hle : slQuotientProbMeasure 2 H ≤
      ∫⁻ x, ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin 2))) \ {0}) ∩ A).encard :
        ℝ≥0∞) ∂(slQuotientProbMeasure 2) := by
    rw [← setLIntegral_one]
    exact hle_set.trans (setLIntegral_le_lintegral H _)
  rw [lintegral_encard_unimodularLattice_sdiff_zero (by omega) measurableSet_ball, hvolA] at hle
  refine lt_of_le_of_lt hle ?_
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  linarith [Real.pi_lt_four]

/-- **Sharpness counterexample ($d = 1$)**: Siegel's Mean Value Theorem fails in dimension
$d = 1$: $\mathrm{SL}(1, \mathbb{R}) = \{1\}$ so every unimodular lattice in $\mathbb{R}^1$ is
$\mathbb{Z}$, which has $0$ nonzero vectors in $B(0, 1/2)$ while $\mathrm{vol}(B(0, 1/2)) = 1$. -/
theorem not_lintegral_encard_unimodularLattice_sdiff_zero_one :
    ¬ ∀ A : Set (EuclideanSpace ℝ (Fin 1)), MeasurableSet A →
      ∫⁻ x : SL(1, ℝ) ⧸ specialLinearIntSubgroup 1,
        ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin 1))) \ {0}) ∩ A).encard :
          ℝ≥0∞) ∂(slQuotientProbMeasure 1) = volume A := by
  intro hall
  let A : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 (1 / 2)
  have hEq := hall A measurableSet_ball
  have hzero : ∀ x : SL(1, ℝ) ⧸ specialLinearIntSubgroup 1,
      ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin 1))) \ {0}) ∩ A = ∅ := by
    intro x
    induction x using QuotientGroup.induction_on with | H g =>
    have hg1 : g = 1 := Subtype.ext (Matrix.ext fun i j ↦ by
      have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hi hj; simpa [Matrix.det_unique] using g.2)
    subst hg1
    refine Set.eq_empty_of_forall_notMem fun v ⟨⟨hv_lat, hv0⟩, hvA⟩ ↦ ?_
    rw [unimodularLatticeOfCoset_mk, SetLike.mem_coe, mem_unimodularLatticeOfMatrix_iff] at hv_lat
    obtain ⟨z, rfl⟩ := hv_lat
    have hz0 : z 0 ≠ 0 := fun h0 ↦ hv0 (by
      ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      simp [Matrix.mulVec, dotProduct, h0])
    have hge1 : (1 : ℝ) ≤ ‖WithLp.toLp 2 ((1 : SL(1, ℝ)).1.mulVec fun i ↦ (z i : ℝ))‖ := by
      have heq : ‖WithLp.toLp 2 ((1 : SL(1, ℝ)).1.mulVec fun i ↦ (z i : ℝ))‖ = |(z 0 : ℝ)| := by
        rw [EuclideanSpace.norm_eq]
        simp [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Real.sqrt_sq_eq_abs]
      rw [heq]; exact_mod_cast (Int.one_le_abs hz0)
    rw [Metric.mem_ball, dist_zero_right] at hvA
    linarith
  simp_rw [hzero, Set.encard_empty] at hEq
  rw [ENat.toENNReal_zero, lintegral_zero] at hEq
  have hvolA : volume A = 1 := by
    dsimp only [A]
    rw [EuclideanSpace.volume_ball]
    have hgam : Real.Gamma ((1 : ℝ) / 2 + 1) = Real.sqrt Real.pi / 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    rw [Fintype.card_fin, pow_one, show (↑(1 : ℕ) : ℝ) / 2 + 1 = (1 : ℝ) / 2 + 1 by norm_num,
      hgam, pow_one, ← ENNReal.ofReal_mul (by norm_num)]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hmul : (1 / 2 : ℝ) * (Real.sqrt Real.pi / (Real.sqrt Real.pi / 2)) = 1 := by
      field_simp [hsqrt_ne]
    rw [hmul, ENNReal.ofReal_one]
  rw [hvolA] at hEq
  exact zero_ne_one hEq

end SiegelMeanValueAndWitnesses

end PaperLib.Dynamics

end
