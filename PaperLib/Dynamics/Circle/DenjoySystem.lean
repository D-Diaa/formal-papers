module

public import PaperLib.Dynamics.Circle.DenjoyMap
public import PaperLib.Dynamics.Circle.DenjoySequence
public import PaperLib.Dynamics.Circle.ExpandingErgodic
public import PaperLib.Dynamics.Topological.Recurrence

import Mathlib.Analysis.Real.Cardinality

/-!
# Denjoy Circle Systems, Minimality, Nullity, and Arc-Distance Formulas

Universal Denjoy circle dynamical systems (`Dynamics.IsDenjoyCircleSystem`) on `UnitAddCircle`
($\mathbb{S} = \mathbb{R}/\mathbb{Z}$), concrete instantiation on the explicit blow-up homeomorphism
`Dynamics.denjoyHomeo` and classical Denjoy weights `Dynamics.classicalDenjoySeq`, Haar-nullity and
minimality of the Denjoy Cantor set, exact arc-distance formulas, and a sharpness counterexample:
- Haar measure formula `Dynamics.volume_circleIoo` for open circle arcs and minimality of irrational
  rigid rotations `Dynamics.isMinimalSubset_univ_circleRotation`.
- Predicate `Dynamics.IsDenjoyCircleSystem` capturing any orientation-preserving circle
  homeomorphism semiconjugate via an order-preserving map to `circleRotation α` with pairwise
  disjoint wandering open arcs $J_n$ of lengths $\ell_n > 0$ ($\sum \ell_n = 1$).
- Concrete instantiations `Dynamics.isDenjoyCircleSystem_denjoyHomeo` and
  `Dynamics.isDenjoyCircleSystem_denjoyHomeo_classical`.
- Haar-nullity `Dynamics.IsDenjoyCircleSystem.volume_minimalSet`, compactness and nonemptiness,
  and topological minimality `Dynamics.IsDenjoyCircleSystem.isMinimalSubset` (specialized to
  `Dynamics.isMinimalSubset_denjoyMinimalSet`).
- Arc-distance formula `Dynamics.IsDenjoyCircleSystem.dist_eq_min_tsum`, half-circle
  specialization `Dynamics.IsDenjoyCircleSystem.dist_eq_tsum_of_le_half`, negative witness
  `Dynamics.not_isDenjoyCircleSystem_circleRotation`, and sharpness counterexample
  `Dynamics.exists_denjoy_dist_ne_shorter_arc_tsum` when $\ell_0 > 1/2$.

## Main declarations
- `Dynamics.volume_circleIoo`, `Dynamics.isMinimalSubset_univ_circleRotation`: open arc Haar
  measure and minimality of irrational rotations.
- `Dynamics.IsDenjoyCircleSystem`, `Dynamics.isDenjoyCircleSystem_denjoyHomeo`,
  `Dynamics.isDenjoyCircleSystem_denjoyHomeo_classical`: general Denjoy circle systems and
  concrete blow-up instantiations.
- `Dynamics.IsDenjoyCircleSystem.volume_gap`, `Dynamics.IsDenjoyCircleSystem.volume_iUnion_gap`,
  `Dynamics.IsDenjoyCircleSystem.volume_minimalSet`,
  `Dynamics.IsDenjoyCircleSystem.isMinimalSubset`, `Dynamics.isMinimalSubset_denjoyMinimalSet`:
  gap measures, full-measure union, Cantor set nullity, and minimality.
- `Dynamics.IsDenjoyCircleSystem.sub_eq_tsum_of_circleIoo`,
  `Dynamics.IsDenjoyCircleSystem.gap_subset_circleIoo_iff`,
  `Dynamics.IsDenjoyCircleSystem.dist_eq_min_tsum`,
  `Dynamics.IsDenjoyCircleSystem.dist_eq_tsum_of_le_half`,
  `Dynamics.not_isDenjoyCircleSystem_circleRotation`,
  `Dynamics.exists_denjoy_dist_ne_shorter_arc_tsum`: arc-distance formulas and sharpness witnesses.
-/

@[expose] public section

namespace Dynamics

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

section DenjoyCircleSystems

/-- Haar measure of an open circle arc `circleIoo a b` with $0 \le b - a \le 1$ equals
`ENNReal.ofReal (b - a)`. -/
theorem volume_circleIoo {a b : ℝ} (hab₀ : a ≤ b) (hab₁ : b - a ≤ 1) :
    volume (circleIoo a b) = ENNReal.ofReal (b - a) := by
  rcases eq_or_lt_of_le hab₀ with rfl | _
  · simp
  rw [AddCircle.add_projection_respects_measure (T := 1) a (isOpen_circleIoo a b).measurableSet]
  have hinter : ((↑) : ℝ → UnitAddCircle) ⁻¹' circleIoo a b ∩ Ioc a (a + 1) = Ioo a b := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_circleIoo_iff, mem_Ioc, mem_Ioo]
    refine ⟨fun ⟨⟨y, ⟨hy1, hy2⟩, hyx⟩, hx1, hx2⟩ ↦ ?_,
      fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, ⟨hx1, hx2⟩, rfl⟩, hx1, hx2.le.trans (by linarith)⟩⟩
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x y).mp hyx.symm
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
      have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (1 : ℝ))
      omega
    have hxy : x = y := by linarith [show (k : ℝ) = 0 by exact_mod_cast hk0]
    exact hxy ▸ ⟨hy1, hy2⟩
  rw [show QuotientAddGroup.mk ⁻¹' circleIoo a b ∩ Ioc a (a + 1) = Ioo a b from hinter,
    Real.volume_Ioo]

/-- Minimality of irrational rigid rotations on `UnitAddCircle`:
`IsMinimalSubset (circleRotation α) Set.univ`. -/
theorem isMinimalSubset_univ_circleRotation {α : ℝ} (hα : Irrational α) :
    IsMinimalSubset (circleRotation α) Set.univ := by
  rw [isMinimalSubset_univ_iff (isOrientationPreservingCircleHomeo_circleRotation α).1]
  refine ⟨inferInstance, fun z ↦ Metric.denseRange_iff.mpr fun y ε hε ↦ ?_⟩
  have hsub : ∃ a b : ℕ, a < b ∧
      dist (b • (α : UnitAddCircle)) (a • (α : UnitAddCircle)) < ε := by
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp
      (isCompact_univ : IsCompact (Set.univ : Set UnitAddCircle)).totallyBounded
      (ε / 2) (half_pos hε)
    let tf := ht_fin.toFinset
    have hcov : ∀ u : UnitAddCircle, ∃ c ∈ tf, u ∈ Metric.ball c (ε / 2) := fun u ↦ by
      obtain ⟨c, hc, hu⟩ := mem_iUnion₂.mp (ht_cov (mem_univ u))
      exact ⟨c, ht_fin.mem_toFinset.mpr hc, hu⟩
    let f : ℕ → tf := fun n ↦ ⟨(hcov (n • (α : UnitAddCircle))).choose,
      (hcov (n • (α : UnitAddCircle))).choose_spec.1⟩
    have : Finite tf := Finset.finite_toSet tf
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hsame : (hcov (i • (α : UnitAddCircle))).choose =
        (hcov (j • (α : UnitAddCircle))).choose := congr_arg Subtype.val heq
    have hi := (hcov (i • (α : UnitAddCircle))).choose_spec.2
    have hj := (hcov (j • (α : UnitAddCircle))).choose_spec.2
    rw [hsame] at hi
    have hdist : dist (i • (α : UnitAddCircle)) (j • (α : UnitAddCircle)) < ε := by
      have hi' := Metric.mem_ball.mp hi
      have hj' : dist (hcov (j • (α : UnitAddCircle))).choose
          (j • (α : UnitAddCircle)) < ε / 2 := by
        rw [dist_comm]; exact Metric.mem_ball.mp hj
      calc dist (i • (α : UnitAddCircle)) (j • (α : UnitAddCircle))
          ≤ dist (i • (α : UnitAddCircle)) (hcov (j • (α : UnitAddCircle))).choose +
            dist (hcov (j • (α : UnitAddCircle))).choose (j • (α : UnitAddCircle)) :=
            dist_triangle _ _ _
        _ < ε := by linarith
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, by rwa [dist_comm]⟩
    · exact ⟨j, i, hgt, hdist⟩
  obtain ⟨a, b, hab, hdist⟩ := hsub
  let d : ℕ := b - a
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hab
  have hd_ne : d • (α : UnitAddCircle) ≠ 0 := by
    intro h0
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0; rw [zsmul_one] at hm
    have hd0 : ((d : ℝ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    exact hα.ne_rat ((m : ℚ) / (d : ℚ))
      (by push_cast; exact (eq_div_iff hd0).mpr (by rw [mul_comm, ← hm]))
  let θ : ℝ := circleNearestLift 0 (d • (α : UnitAddCircle))
  have hθ_coe : (θ : UnitAddCircle) = d • (α : UnitAddCircle) := coe_circleNearestLift 0 _
  have hθ_abs : |θ| < ε := by
    have h1 := dist_circleNearestLift_self 0 (d • (α : UnitAddCircle))
    rw [Real.dist_eq, sub_zero, AddCircle.coe_zero, dist_zero_right] at h1
    have hsub : d • (α : UnitAddCircle) = b • (α : UnitAddCircle) - a • (α : UnitAddCircle) := by
      dsimp [d]
      have hba : (b : ℤ) - (a : ℤ) = (b - a : ℕ) := by omega
      calc (b - a) • (α : UnitAddCircle)
          = ((b - a : ℕ) : ℤ) • (α : UnitAddCircle) := (natCast_zsmul _ _).symm
        _ = ((b : ℤ) - (a : ℤ)) • (α : UnitAddCircle) := by rw [← hba]
        _ = (b : ℤ) • (α : UnitAddCircle) - (a : ℤ) • (α : UnitAddCircle) := sub_zsmul _ _ _
        _ = b • (α : UnitAddCircle) - a • (α : UnitAddCircle) := by
            rw [natCast_zsmul, natCast_zsmul]
    have h2 : ‖d • (α : UnitAddCircle)‖ < ε := by
      rwa [hsub, ← dist_eq_norm]
    linarith
  have hθ_ne : θ ≠ 0 := fun h0 ↦ hd_ne (by rw [← hθ_coe, h0, AddCircle.coe_zero])
  have hstep (r : ℕ) : (circleRotation α)^[r * d] z = ((r : ℝ) * θ : UnitAddCircle) + z := by
    have hrθ : (((r : ℝ) * θ : ℝ) : UnitAddCircle) = r • (d • (α : UnitAddCircle)) := by
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul, hθ_coe]
    rw [hrθ, ← mul_nsmul']
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [circleRotation_iterate_coe, AddCircle.coe_add]
    congr 1; rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  rcases lt_or_gt_of_ne hθ_ne with hθ_neg | hθ_pos
  · let w : ℝ := (AddCircle.equivIco (1 : ℝ) (-1) (y - z) : ℝ)
    have hw_mem : w ∈ Ico (-1 : ℝ) 0 := by simpa using (AddCircle.equivIco (1 : ℝ) (-1) (y - z)).2
    have hw_coe : (w : UnitAddCircle) = y - z := AddCircle.coe_equivIco
    let r : ℕ := Nat.floor ((-w) / (-θ))
    have hdiff : |(r : ℝ) * θ - w| < -θ := by
      have hneg : 0 < -θ := by linarith
      have hnn : 0 ≤ (-w) / (-θ) := div_nonneg (by linarith [hw_mem.2]) hneg.le
      have h1 : (r : ℝ) ≤ (-w) / (-θ) := Nat.floor_le hnn
      have h2 : (-w) / (-θ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1' : (r : ℝ) * (-θ) ≤ -w := (le_div_iff₀ hneg).mp h1
      have h2' : -w < ((r : ℝ) + 1) * (-θ) := (div_lt_iff₀ hneg).mp h2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨r * d, ?_⟩
    rw [hstep, dist_comm, dist_eq_norm,
      show ((r : ℝ) * θ : UnitAddCircle) + z - y =
        ((r : ℝ) * θ : UnitAddCircle) - (w : UnitAddCircle) by rw [hw_coe]; abel,
      ← AddCircle.coe_sub, ← dist_zero_right, ← AddCircle.coe_zero]
    exact (UnitAddCircle.dist_coe_le_abs_add_int_sub ((r : ℝ) * θ - w) 0 0).trans_lt
      (by simpa using hdiff.trans (by rw [abs_of_neg hθ_neg] at hθ_abs; exact hθ_abs))
  · let w : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (y - z) : ℝ)
    have hw_mem : w ∈ Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 (y - z)).2
    have hw_coe : (w : UnitAddCircle) = y - z := AddCircle.coe_equivIco
    let r : ℕ := Nat.floor (w / θ)
    have hdiff : |(r : ℝ) * θ - w| < θ := by
      have h1 := (le_div_iff₀ hθ_pos).mp (Nat.floor_le (div_nonneg hw_mem.1 hθ_pos.le))
      have h2 := (div_lt_iff₀ hθ_pos).mp (Nat.lt_floor_add_one (w / θ))
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨r * d, ?_⟩
    rw [hstep, dist_comm, dist_eq_norm,
      show ((r : ℝ) * θ : UnitAddCircle) + z - y =
        ((r : ℝ) * θ : UnitAddCircle) - (w : UnitAddCircle) by rw [hw_coe]; abel,
      ← AddCircle.coe_sub, ← dist_zero_right, ← AddCircle.coe_zero]
    exact (UnitAddCircle.dist_coe_le_abs_add_int_sub ((r : ℝ) * θ - w) 0 0).trans_lt
      (by simpa using hdiff.trans (by rw [abs_of_pos hθ_pos] at hθ_abs; exact hθ_abs))

/-- General predicate for a Denjoy circle dynamical system: an orientation-preserving circle
homeomorphism $f : \mathbb{S} \to \mathbb{S}$, an order-preserving semiconjugacy $h$ onto
`circleRotation α` ($\alpha$ irrational), and pairwise-disjoint wandering open arcs $J_n$ of lengths
$\ell_n > 0$ ($\sum \ell_n = 1$) forming the fibers over $\mathbb{Z}\alpha$. -/
def IsDenjoyCircleSystem (α : ℝ) (ℓ : ℤ → ℝ)
    (f h : UnitAddCircle → UnitAddCircle) (J : ℤ → Set UnitAddCircle) : Prop :=
  Irrational α ∧
  (∀ n : ℤ, 0 < ℓ n) ∧
  Summable ℓ ∧
  ∑' n : ℤ, ℓ n = 1 ∧
  IsOrientationPreservingCircleHomeo f ∧
  Continuous h ∧
  Surjective h ∧
  Order.Circular.PreservesCyclicOrder h ∧
  Semiconj h f (circleRotation α) ∧
  Pairwise (Disjoint on J) ∧
  (∀ n : ℤ, f '' J n = J (n + 1)) ∧
  (∀ n : ℤ, ∃ a b : ℝ, 0 < b - a ∧ b - a < 1 ∧ b - a = ℓ n ∧ J n = circleIoo a b) ∧
  (∀ n : ℤ, h '' J n = {((n : ℝ) * α : UnitAddCircle)}) ∧
  (∀ n : ℤ, h ⁻¹' {((n : ℝ) * α : UnitAddCircle)} = closure (J n)) ∧
  (∀ z : UnitAddCircle, z ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)) →
    (h ⁻¹' {z}).Subsingleton)

/-- Definitional unfolding of `Dynamics.IsDenjoyCircleSystem`. -/
lemma isDenjoyCircleSystem_def (α : ℝ) (ℓ : ℤ → ℝ)
    (f h : UnitAddCircle → UnitAddCircle) (J : ℤ → Set UnitAddCircle) :
    IsDenjoyCircleSystem α ℓ f h J =
      (Irrational α ∧ (∀ n : ℤ, 0 < ℓ n) ∧ Summable ℓ ∧ ∑' n : ℤ, ℓ n = 1 ∧
        IsOrientationPreservingCircleHomeo f ∧ Continuous h ∧ Surjective h ∧
        Order.Circular.PreservesCyclicOrder h ∧ Semiconj h f (circleRotation α) ∧
        Pairwise (Disjoint on J) ∧ (∀ n : ℤ, f '' J n = J (n + 1)) ∧
        (∀ n : ℤ, ∃ a b : ℝ, 0 < b - a ∧ b - a < 1 ∧ b - a = ℓ n ∧ J n = circleIoo a b) ∧
        (∀ n : ℤ, h '' J n = {((n : ℝ) * α : UnitAddCircle)}) ∧
        (∀ n : ℤ, h ⁻¹' {((n : ℝ) * α : UnitAddCircle)} = closure (J n)) ∧
        (∀ z : UnitAddCircle, z ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)) →
          (h ⁻¹' {z}).Subsingleton)) := rfl

/-- Equivalence characterization of `Dynamics.IsDenjoyCircleSystem`. -/
@[simp, grind =] lemma isDenjoyCircleSystem_iff (α : ℝ) (ℓ : ℤ → ℝ)
    (f h : UnitAddCircle → UnitAddCircle) (J : ℤ → Set UnitAddCircle) :
    IsDenjoyCircleSystem α ℓ f h J ↔
      Irrational α ∧ (∀ n : ℤ, 0 < ℓ n) ∧ Summable ℓ ∧ ∑' n : ℤ, ℓ n = 1 ∧
        IsOrientationPreservingCircleHomeo f ∧ Continuous h ∧ Surjective h ∧
        Order.Circular.PreservesCyclicOrder h ∧ Semiconj h f (circleRotation α) ∧
        Pairwise (Disjoint on J) ∧ (∀ n : ℤ, f '' J n = J (n + 1)) ∧
        (∀ n : ℤ, ∃ a b : ℝ, 0 < b - a ∧ b - a < 1 ∧ b - a = ℓ n ∧ J n = circleIoo a b) ∧
        (∀ n : ℤ, h '' J n = {((n : ℝ) * α : UnitAddCircle)}) ∧
        (∀ n : ℤ, h ⁻¹' {((n : ℝ) * α : UnitAddCircle)} = closure (J n)) ∧
        (∀ z : UnitAddCircle, z ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)) →
          (h ⁻¹' {z}).Subsingleton) := Iff.rfl

private lemma lt_one_of_pos_tsum_eq_one {ℓ : ℤ → ℝ} (hpos : ∀ n : ℤ, 0 < ℓ n)
    (hsum : Summable ℓ) (hone : ∑' n : ℤ, ℓ n = 1) (n : ℤ) : ℓ n < 1 := by
  have hle : ℓ n + ℓ (n + 1) ≤ ∑' k : ℤ, ℓ k := by
    have hs : ({n, n + 1} : Finset ℤ).sum ℓ ≤ ∑' k : ℤ, ℓ k :=
      hsum.sum_le_tsum {n, n + 1} fun k _ ↦ (hpos k).le
    rwa [Finset.sum_pair (by omega : n ≠ n + 1)] at hs
  linarith [hpos (n + 1), hone]

/-- The explicit blow-up construction `(denjoyHomeo α ℓ, denjoySemiConj α ℓ, denjoyGap α ℓ)`
is a genuine `IsDenjoyCircleSystem`. -/
theorem isDenjoyCircleSystem_denjoyHomeo {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    IsDenjoyCircleSystem α ℓ (denjoyHomeo α ℓ) (denjoySemiConj α ℓ) (denjoyGap α ℓ) := by
  have hnn : ∀ n, 0 ≤ ℓ n := fun n ↦ (hℓ_pos n).le
  refine ⟨hα, hℓ_pos, hℓ_sum, hℓ_one,
    isOrientationPreservingCircleHomeo_denjoyHomeo hα hℓ_pos hℓ_sum hℓ_one,
    continuous_denjoySemiConj hα hℓ_pos hℓ_sum hℓ_one,
    surjective_denjoySemiConj hα hℓ_pos hℓ_sum hℓ_one,
    preservesCyclicOrder_denjoySemiConj α ℓ,
    semiconj_denjoySemiConj_denjoyHomeo hα hℓ_pos hℓ_sum hℓ_one,
    denjoyGap_pairwiseDisjoint hα hℓ_pos hℓ_sum hℓ_one,
    image_denjoyHomeo_denjoyGap hα hℓ_pos hℓ_sum hℓ_one, ?_, ?_, ?_,
    fun z hz ↦ denjoySemiConj_preimage_not_mem_orbit hα hℓ_pos hℓ_sum hℓ_one hz⟩
  · intro n
    have hdiff := denjoyGapLift_sub_denjoyGapLiftLeft_eq_self hα hnn hℓ_sum n 0
    simp only [Int.cast_zero, add_zero] at hdiff
    exact ⟨_, _, by linarith [hℓ_pos n],
      by linarith [lt_one_of_pos_tsum_eq_one hℓ_pos hℓ_sum hℓ_one n], hdiff, rfl⟩
  · intro n
    have hsub : denjoyGap α ℓ n ⊆
        denjoySemiConj α ℓ ⁻¹' {((n : ℝ) * α : UnitAddCircle)} := by
      rw [denjoyGap_def, denjoySemiConj_preimage_orbit hα hℓ_pos hℓ_sum hℓ_one]
      exact circleIoo_subset_circleIcc _ _
    refine Subset.antisymm (image_subset_iff.mpr hsub) ?_
    rintro _ rfl
    have hdiff := denjoyGapLift_sub_denjoyGapLiftLeft_eq_self hα hnn hℓ_sum n 0
    simp only [Int.cast_zero, add_zero] at hdiff
    have hne : (denjoyGap α ℓ n).Nonempty := by
      rw [denjoyGap_def]; exact circleIoo_nonempty (by linarith [hℓ_pos n])
    rcases hne with ⟨z, hz⟩
    exact ⟨z, hz, mem_singleton_iff.mp (hsub hz)⟩
  · intro n
    have hdiff := denjoyGapLift_sub_denjoyGapLiftLeft_eq_self hα hnn hℓ_sum n 0
    simp only [Int.cast_zero, add_zero] at hdiff
    rw [denjoySemiConj_preimage_orbit hα hℓ_pos hℓ_sum hℓ_one, denjoyGap_def,
      closure_circleIoo_eq_circleIcc (by linarith [hℓ_pos n])]

/-- Active classical Denjoy instantiation: for every $0 < \delta < 1$ and irrational $\alpha$,
`(denjoyHomeo α (classicalDenjoySeq δ), ...)` is an `IsDenjoyCircleSystem`. -/
theorem isDenjoyCircleSystem_denjoyHomeo_classical {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {α : ℝ} (hα : Irrational α) :
    IsDenjoyCircleSystem α (classicalDenjoySeq δ) (denjoyHomeo α (classicalDenjoySeq δ))
      (denjoySemiConj α (classicalDenjoySeq δ)) (denjoyGap α (classicalDenjoySeq δ)) :=
  isDenjoyCircleSystem_denjoyHomeo hα (classicalDenjoySeq_pos hδ₀ hδ₁)
    (summable_classicalDenjoySeq hδ₀ hδ₁) (tsum_classicalDenjoySeq hδ₀ hδ₁)

namespace IsDenjoyCircleSystem

variable {α : ℝ} {ℓ : ℤ → ℝ} {f h : UnitAddCircle → UnitAddCircle} {J : ℤ → Set UnitAddCircle}

/-- Haar measure of the $n$-th wandering gap $J_n$ equals `ENNReal.ofReal (ℓ n)`. -/
theorem volume_gap (hs : IsDenjoyCircleSystem α ℓ f h J) (n : ℤ) :
    volume (J n) = ENNReal.ofReal (ℓ n) := by
  obtain ⟨a, b, hba0, hba1, heq, hJn⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.1 n
  rw [hJn, volume_circleIoo (by linarith) hba1.le, heq]

/-- Every wandering gap $J_n$ is open in `UnitAddCircle`. -/
theorem isOpen_gap (hs : IsDenjoyCircleSystem α ℓ f h J) (n : ℤ) : IsOpen (J n) := by
  obtain ⟨a, b, -, -, -, hJn⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.1 n
  exact hJn ▸ isOpen_circleIoo a b

/-- The union $\bigcup_{n \in \mathbb{Z}} J_n$ of all wandering gaps has full Haar measure $1$. -/
theorem volume_iUnion_gap (hs : IsDenjoyCircleSystem α ℓ f h J) :
    volume (⋃ n : ℤ, J n) = 1 := by
  rw [measure_iUnion hs.2.2.2.2.2.2.2.2.2.1 (fun n ↦ (hs.isOpen_gap n).measurableSet)]
  simp_rw [hs.volume_gap]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hs.2.1 n).le) hs.2.2.1, hs.2.2.2.1,
    ENNReal.ofReal_one]

/-- The minimal set $\Omega = \bigl(\bigcup_{n \in \mathbb{Z}} J_n\bigr)^c$ has Haar measure $0$. -/
theorem volume_minimalSet (hs : IsDenjoyCircleSystem α ℓ f h J) :
    volume (⋃ n : ℤ, J n)ᶜ = 0 := by
  have hmeas : MeasurableSet (⋃ n : ℤ, J n) :=
    MeasurableSet.iUnion fun n ↦ (hs.isOpen_gap n).measurableSet
  rw [measure_compl hmeas (measure_ne_top volume _), hs.volume_iUnion_gap, AddCircle.measure_univ,
    ENNReal.ofReal_one, tsub_self]

/-- The minimal set $\Omega = \bigl(\bigcup_{n \in \mathbb{Z}} J_n\bigr)^c$ is closed. -/
theorem isClosed_minimalSet (hs : IsDenjoyCircleSystem α ℓ f h J) :
    IsClosed (⋃ n : ℤ, J n)ᶜ :=
  (isOpen_iUnion fun n ↦ hs.isOpen_gap n).isClosed_compl

/-- The minimal set $\Omega = \bigl(\bigcup_{n \in \mathbb{Z}} J_n\bigr)^c$ is compact. -/
theorem isCompact_minimalSet (hs : IsDenjoyCircleSystem α ℓ f h J) :
    IsCompact (⋃ n : ℤ, J n)ᶜ :=
  hs.isClosed_minimalSet.isCompact

private lemma exists_notMem_orbit_in_Ioo (α : ℝ) {u v : ℝ} (huv : u < v) :
    ∃ y ∈ Ioo u v, (y : UnitAddCircle) ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)) := by
  let S : Set ℝ := Set.range fun p : ℤ × ℤ ↦ (p.1 : ℝ) * α + p.2
  have hS : S.Countable := countable_range _
  have hunc : ¬ (Ioo u v).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real huv, not_le]
    exact Cardinal.aleph0_lt_continuum
  obtain ⟨y, hy_mem, hy_not⟩ := Set.not_subset.mp fun hsub ↦ hunc (hS.mono hsub)
  refine ⟨y, hy_mem, fun ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub ((n : ℝ) * α) y).mp hn
  exact hy_not ⟨(n, -m), by dsimp; push_cast; linarith⟩

/-- The minimal set $\Omega = \bigl(\bigcup_{n \in \mathbb{Z}} J_n\bigr)^c$ is nonempty. -/
theorem nonempty_minimalSet (hs : IsDenjoyCircleSystem α ℓ f h J) :
    ((⋃ n : ℤ, J n)ᶜ : Set UnitAddCircle).Nonempty := by
  obtain ⟨y, -, hy⟩ := exists_notMem_orbit_in_Ioo α zero_lt_one
  obtain ⟨x, hx⟩ := hs.2.2.2.2.2.2.1 (y : UnitAddCircle)
  refine ⟨x, fun hmem ↦ ?_⟩
  rcases mem_iUnion.mp hmem with ⟨n, hxn⟩
  exact hy ⟨n, (Set.mem_singleton_iff.mp
    ((hs.2.2.2.2.2.2.2.2.2.2.2.2.1 n) ▸ ⟨x, hxn, rfl⟩)).symm.trans hx⟩

/-- Forward invariance of $\Omega$ under $f$. -/
theorem mapsTo_minimalSet (hs : IsDenjoyCircleSystem α ℓ f h J) :
    MapsTo f (⋃ n : ℤ, J n)ᶜ (⋃ n : ℤ, J n)ᶜ := by
  intro x hx hfx
  rcases mem_iUnion.mp hfx with ⟨n, hn⟩
  have himg := hs.2.2.2.2.2.2.2.2.2.2.1 (n - 1)
  rw [show (n - 1 + 1 : ℤ) = n by ring] at himg
  rw [← himg] at hn
  rcases hn with ⟨y, hy, hyfx⟩
  exact hx (mem_iUnion.mpr ⟨n - 1, hs.2.2.2.2.1.2.1.1 hyfx ▸ hy⟩)

private lemma mem_circleIoo_iff_sbtw {a b : ℝ} (hab₀ : a < b) (hab₁ : b < a + 1)
    (z : UnitAddCircle) :
    z ∈ circleIoo a b ↔ sbtw (a : UnitAddCircle) z (b : UnitAddCircle) := by
  rw [← isPositivelyOrientedTriple_iff_sbtw]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨a, x, b, rfl, rfl, rfl, hx1, hx2, hab₁⟩
  · rintro ⟨a', x', b', ha', rfl, hb', ha'x', hx'b', hb'a'⟩
    obtain ⟨ka, hka⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub a' a).mp ha'
    obtain ⟨kb, hkb⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub b' b).mp hb'
    have hdiff : b' - a' - (b - a) = (kb - ka : ℤ) := by push_cast; linarith
    have hk_eq : kb = ka := by
      have h1 : (-1 : ℤ) < kb - ka := by exact_mod_cast (by linarith : (-1 : ℝ) < (kb - ka : ℤ))
      have h2 : kb - ka < (1 : ℤ) := by exact_mod_cast (by linarith : ((kb - ka : ℤ) : ℝ) < 1)
      omega
    have hka' : a' - a = (kb : ℝ) := by rw [hk_eq]; exact hka
    refine ⟨x' - kb, ⟨by linarith, by linarith⟩, UnitAddCircle.coe_sub_int x' kb⟩

private lemma circle_sdiff_pair_eq {x₀ y₀ : ℝ} (hxy₀ : x₀ < y₀) (hxy₁ : y₀ < x₀ + 1) :
    circleIoo x₀ y₀ ∪ circleIoo y₀ (x₀ + 1) = {(x₀ : UnitAddCircle), (y₀ : UnitAddCircle)}ᶜ ∧
      Disjoint (circleIoo x₀ y₀) (circleIoo y₀ (x₀ + 1)) := by
  have hdisj : Disjoint (circleIoo x₀ y₀) (circleIoo y₀ (x₀ + 1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub u v).mp huv.symm
    have h1z : (-1 : ℤ) < k := by
      exact_mod_cast (by linarith [hu.1, hu.2, hv.1, hv.2] : (-1 : ℝ) < (k : ℝ))
    have h2z : k < (1 : ℤ) := by
      exact_mod_cast (by linarith [hu.1, hu.2, hv.1, hv.2] : (k : ℝ) < (1 : ℝ))
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero] at hk
    linarith [hu.2, hv.1]
  refine ⟨?_, hdisj⟩
  ext z
  simp only [mem_union, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩) (h | h)
    · obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub u x₀).mp h
      have h1 : (0 : ℤ) < k := by exact_mod_cast (by linarith [hu.1] : (0 : ℝ) < (k : ℝ))
      have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith [hu.2] : (k : ℝ) < (1 : ℝ))
      omega
    · obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub u y₀).mp h
      have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hu.1] : (-1 : ℝ) < (k : ℝ))
      have h2 : k < (0 : ℤ) := by exact_mod_cast (by linarith [hu.2] : (k : ℝ) < (0 : ℝ))
      omega
    · obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub v x₀).mp h
      have h1 : (0 : ℤ) < k := by exact_mod_cast (by linarith [hv.1] : (0 : ℝ) < (k : ℝ))
      have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith [hv.2] : (k : ℝ) < (1 : ℝ))
      omega
    · obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub v y₀).mp h
      have h1 : (0 : ℤ) < k := by exact_mod_cast (by linarith [hv.1] : (0 : ℝ) < (k : ℝ))
      have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith [hv.2] : (k : ℝ) < (1 : ℝ))
      omega
  · intro hz
    push Not at hz
    let w : ℝ := (AddCircle.equivIco (1 : ℝ) x₀ z : ℝ)
    have hw_mem : w ∈ Ico x₀ (x₀ + 1) := (AddCircle.equivIco (1 : ℝ) x₀ z).2
    have hw_coe : (w : UnitAddCircle) = z := AddCircle.coe_equivIco
    have hwx : x₀ < w := lt_of_le_of_ne hw_mem.1 fun heq ↦ hz.1 (hw_coe ▸ heq ▸ rfl)
    rcases lt_trichotomy w y₀ with hwy | rfl | hwy
    · exact Or.inl ⟨w, ⟨hwx, hwy⟩, hw_coe⟩
    · exact False.elim (hz.2 hw_coe.symm)
    · exact Or.inr ⟨w, ⟨hwy, hw_mem.2⟩, hw_coe⟩

/-- Minimality of $\Omega = \bigl(\bigcup_{n \in \mathbb{Z}} J_n\bigr)^c$ under $f$ for any
`IsDenjoyCircleSystem`. -/
theorem isMinimalSubset (hs : IsDenjoyCircleSystem α ℓ f h J) :
    IsMinimalSubset f (⋃ n : ℤ, J n)ᶜ := by
  refine ⟨hs.nonempty_minimalSet, hs.isClosed_minimalSet, hs.mapsTo_minimalSet,
    fun K hKM hKne hKcl hKinv ↦ Subset.antisymm hKM ?_⟩
  have hhK_univ : h '' K = Set.univ :=
    (isMinimalSubset_univ_circleRotation hs.1).eq_of_subset (subset_univ _) (hKne.image h)
      (hKcl.isCompact.image hs.2.2.2.2.2.1).isClosed
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨f x, hKinv hx, hs.2.2.2.2.2.2.2.2.1 x⟩)
  have hsingle : ∀ u : UnitAddCircle,
      u ∈ (⋃ n : ℤ, J n)ᶜ → h u ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)) →
        u ∈ K := fun u _ hu ↦ by
    obtain ⟨k, hkK, hkeq⟩ : h u ∈ h '' K := hhK_univ ▸ mem_univ (h u)
    rwa [← hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (h u) hu hkeq rfl]
  intro u hu
  by_cases horb : h u ∈ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle))
  · rcases horb with ⟨n, hn⟩
    have hpre := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n
    obtain ⟨a, b, hba0, hba1, _, hJn⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.1 n
    have hab_le : a ≤ b := by linarith
    have hu_clos : u ∈ closure (J n) := hpre ▸ (mem_preimage.mpr (mem_singleton_iff.mpr hn.symm))
    have hclos_eq : closure (circleIoo a b) = circleIcc a b := by
      have hsh : circleIoo a b = ((a : UnitAddCircle) + ·) '' circleIoo 0 (b - a) := by
        ext w; simp only [mem_image, mem_circleIoo_iff, mem_Ioo]
        constructor
        · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
          exact ⟨((t - a : ℝ) : UnitAddCircle), ⟨t - a, ⟨by linarith, by linarith⟩, rfl⟩,
            by rw [← AddCircle.coe_add, add_sub_cancel]⟩
        · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
          exact ⟨a + t, ⟨by linarith, by linarith⟩, by rw [AddCircle.coe_add]⟩
      have hcl_sh : closure (circleIoo 0 (b - a)) = circleIcc 0 (b - a) :=
        closure_circleIoo_eq_circleIcc hba0
      have hcc_sh : circleIcc a b = ((a : UnitAddCircle) + ·) '' circleIcc 0 (b - a) := by
        ext w; simp only [mem_image, mem_circleIcc_iff, mem_Icc]
        constructor
        · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
          exact ⟨((t - a : ℝ) : UnitAddCircle), ⟨t - a, ⟨by linarith, by linarith⟩, rfl⟩,
            by rw [← AddCircle.coe_add, add_sub_cancel]⟩
        · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
          exact ⟨a + t, ⟨by linarith, by linarith⟩, by rw [AddCircle.coe_add]⟩
      have heq_cl := (Homeomorph.addLeft (a : UnitAddCircle)).image_closure (circleIoo 0 (b - a))
      change ((a : UnitAddCircle) + ·) '' closure (circleIoo 0 (b - a)) =
          closure (((a : UnitAddCircle) + ·) '' circleIoo 0 (b - a)) at heq_cl
      rw [← hsh, hcl_sh, ← hcc_sh] at heq_cl
      exact heq_cl.symm
    rw [hJn, hclos_eq] at hu_clos
    have hu_not_oo : u ∉ circleIoo a b := fun hmem ↦ hu (mem_iUnion.mpr ⟨n, hJn ▸ hmem⟩)
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := (mem_circleIcc_iff a b _).mp hu_clos
    have hside : (x : UnitAddCircle) = (a : UnitAddCircle) ∨
        (x : UnitAddCircle) = (b : UnitAddCircle) := by
      rcases eq_or_lt_of_le hx1 with rfl | hax
      · exact Or.inl rfl
      rcases eq_or_lt_of_le hx2 with rfl | hxb
      · exact Or.inr rfl
      exact False.elim (hu_not_oo ⟨x, ⟨hax, hxb⟩, rfl⟩)
    have h_endpoint (isLeft : Bool) :
        (if isLeft then (a : UnitAddCircle) else (b : UnitAddCircle)) ∈ K := by
      rw [← hKcl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 2) (min ((1 - (b - a)) / 2) (1 / 4))
      have hδ0 : 0 < δ := lt_min (half_pos hε) (lt_min (by linarith) (by norm_num))
      have hδ_gap : δ ≤ (1 - (b - a)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      let p : UnitAddCircle := if isLeft then ((a - δ : ℝ) : UnitAddCircle)
        else ((b + δ : ℝ) : UnitAddCircle)
      have hp_not : p ∉ h ⁻¹' {((n : ℝ) * α : UnitAddCircle)} := by
        rw [hpre, hJn, hclos_eq, mem_circleIcc_iff]
        rintro ⟨t, ⟨ht1, ht2⟩, htp⟩
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte, p] at htp
          obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub t (b + δ)).mp htp
          have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
          have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (1 : ℝ))
          have hk0 : (k : ℝ) = 0 := by exact_mod_cast (by omega : k = 0)
          linarith
        · simp only [↓reduceIte, p] at htp
          obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (a - δ) t).mp htp.symm
          have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
          have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (1 : ℝ))
          have hk0 : (k : ℝ) = 0 := by exact_mod_cast (by omega : k = 0)
          linarith
      have hhp_ne : h p ≠ ((n : ℝ) * α : UnitAddCircle) := fun heq ↦ hp_not heq
      let r1 : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (h p) : ℝ)
      let rn : ℝ := (AddCircle.equivIco (1 : ℝ) 0 ((n : ℝ) * α) : ℝ)
      let r2 : ℝ := if r1 < rn then rn else rn + 1
      let u1 : ℝ := if isLeft then r1 else r2 - 1
      let u2 : ℝ := if isLeft then r2 else r1
      have h_pair : (u1 : UnitAddCircle) = (if isLeft then h p else ((n : ℝ) * α : UnitAddCircle)) ∧
          (u2 : UnitAddCircle) = (if isLeft then ((n : ℝ) * α : UnitAddCircle) else h p) ∧
          u1 < u2 ∧ u2 < u1 + 1 := by
        have hr1_mem := (AddCircle.equivIco (1 : ℝ) 0 (h p)).2
        have hrn_mem := (AddCircle.equivIco (1 : ℝ) 0 ((n : ℝ) * α : UnitAddCircle)).2
        have hr_ne : r1 ≠ rn := fun heq ↦ hhp_ne <| by
          rw [← AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := h p)]
          exact (congr_arg ((↑) : ℝ → UnitAddCircle) heq).trans AddCircle.coe_equivIco
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte, u1, u2, r2]
          split_ifs with hlt
          · exact ⟨by simp [rn], AddCircle.coe_equivIco,
              by linarith [hr1_mem.1, hrn_mem.2], by linarith⟩
          · have hgt : rn < r1 := lt_of_le_of_ne (not_lt.mp hlt) hr_ne.symm
            exact ⟨by simp [rn], AddCircle.coe_equivIco,
              by linarith, by linarith [hr1_mem.2, hrn_mem.1]⟩
        · simp only [↓reduceIte, u1, u2, r2]
          split_ifs with hlt
          · exact ⟨AddCircle.coe_equivIco, AddCircle.coe_equivIco, hlt,
              by linarith [hr1_mem.1, hrn_mem.2]⟩
          · have hgt : rn < r1 := lt_of_le_of_ne (not_lt.mp hlt) hr_ne.symm
            exact ⟨AddCircle.coe_equivIco, by simp [rn],
              by linarith [hr1_mem.2, hrn_mem.1], by linarith⟩
      obtain ⟨hu1, hu2, h12, h21⟩ := h_pair
      obtain ⟨y, hy_mem, hy_not⟩ := exists_notMem_orbit_in_Ioo α h12
      obtain ⟨w, hw⟩ := hs.2.2.2.2.2.2.1 (y : UnitAddCircle)
      have hw_om : w ∈ (⋃ m : ℤ, J m)ᶜ := fun hmem ↦ by
        rcases mem_iUnion.mp hmem with ⟨m, hm⟩
        have hwm : h w = ((m : ℝ) * α : UnitAddCircle) :=
          Set.mem_singleton_iff.mp ((hs.2.2.2.2.2.2.2.2.2.2.2.2.1 m) ▸ ⟨w, hm, rfl⟩)
        exact hy_not ⟨m, hw.symm.trans hwm |>.symm⟩
      have hwK : w ∈ K := hsingle w hw_om (hw ▸ hy_not)
      have h_sbtw_y : sbtw (u1 : UnitAddCircle) (y : UnitAddCircle) (u2 : UnitAddCircle) :=
        (mem_circleIoo_iff_sbtw h12 h21 _).mp ⟨y, hy_mem, rfl⟩
      have hwy_ne1 : h w ≠ h p := by
        rw [hw]; intro heq
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at hu2
          rw [← hu2] at heq; exact sbtw_irrefl_right (heq ▸ h_sbtw_y)
        · simp only [↓reduceIte] at hu1
          rw [← hu1] at heq; exact sbtw_irrefl_left (heq ▸ h_sbtw_y)
      have hwy_ne2 : h w ≠ ((n : ℝ) * α : UnitAddCircle) := by
        rw [hw]; exact fun heq ↦ hy_not ⟨n, heq.symm⟩
      have hw_ne_p : w ≠ p := fun heq ↦ hwy_ne1 (congr_arg h heq)
      have hw_ne_q : w ≠ (if isLeft then (a : UnitAddCircle) else (b : UnitAddCircle)) := by
        intro heq; apply hwy_ne2
        have hq_clos :
            (if isLeft then (a : UnitAddCircle) else (b : UnitAddCircle)) ∈ closure (J n) := by
          rw [hJn, hclos_eq, mem_circleIcc_iff]
          cases isLeft
          · exact ⟨b, ⟨hab_le, le_rfl⟩, rfl⟩
          · exact ⟨a, ⟨le_rfl, hab_le⟩, rfl⟩
        rw [← hpre, mem_preimage, mem_singleton_iff] at hq_clos
        exact heq ▸ hq_clos
      have hw_in_arc : w ∈ if isLeft then circleIoo (a - δ) a else circleIoo b (b + δ) := by
        cases isLeft
        · have hsp :=
            (circle_sdiff_pair_eq (by linarith : b < b + δ) (by linarith : b + δ < b + 1)).1
          have hw_sdiff :
              w ∈ ({(b : UnitAddCircle), ((b + δ : ℝ) : UnitAddCircle)}ᶜ :
                Set UnitAddCircle) := by
            simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
            exact ⟨by simpa using hw_ne_q, by simpa [p] using hw_ne_p⟩
          rw [← hsp] at hw_sdiff
          rcases hw_sdiff with hwin | hwout
          · exact hwin
          · exfalso
            have hs1 : sbtw ((b + δ : ℝ) : UnitAddCircle) w (b : UnitAddCircle) := by
              rw [← AddCircle.coe_add_period 1 b]
              exact (mem_circleIoo_iff_sbtw (by linarith : b + δ < b + 1)
                (by linarith : b + 1 < b + δ + 1) w).mp hwout
            have hbtw := hs.2.2.2.2.2.2.2.1 hs1.btw
            have hsn_eq : h (b : UnitAddCircle) = ((n : ℝ) * α : UnitAddCircle) := by
              have hb_clos : (b : UnitAddCircle) ∈ closure (J n) := by
                rw [hJn, hclos_eq]; exact ⟨b, ⟨hab_le, le_rfl⟩, rfl⟩
              exact Set.mem_singleton_iff.mp (by rw [← hpre] at hb_clos; exact hb_clos)
            have hp_coe : p = ((b + δ : ℝ) : UnitAddCircle) := by simp [p]
            have hbtw' : btw (h p) (h w) ((n : ℝ) * α : UnitAddCircle) := by
              rwa [hp_coe, ← hsn_eq]
            have hs_rev : sbtw (h p) (h w) ((n : ℝ) * α : UnitAddCircle) :=
              Order.Circular.sbtw_iff_btw_and_ne.mpr
                ⟨hbtw', hwy_ne1.symm, hwy_ne2, hhp_ne.symm⟩
            simp only [Bool.false_eq_true, ↓reduceIte] at hu1 hu2
            have h_sbtw_rev : sbtw ((n : ℝ) * α : UnitAddCircle) (h w) (h p) := by
              have htmp := h_sbtw_y
              rwa [hu1, hu2, ← hw] at htmp
            exact sbtw_asymm h_sbtw_rev hs_rev
        · have hsp :=
            (circle_sdiff_pair_eq (by linarith : a - δ < a) (by linarith : a < a - δ + 1)).1
          have hw_sdiff :
              w ∈ ({((a - δ : ℝ) : UnitAddCircle), (a : UnitAddCircle)}ᶜ :
                Set UnitAddCircle) := by
            simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
            exact ⟨by simpa [p] using hw_ne_p, by simpa using hw_ne_q⟩
          rw [← hsp] at hw_sdiff
          rcases hw_sdiff with hwin | hwout
          · exact hwin
          · exfalso
            have hs1 : sbtw (a : UnitAddCircle) w ((a - δ : ℝ) : UnitAddCircle) := by
              rw [← AddCircle.coe_add_period 1 (a - δ)]
              exact (mem_circleIoo_iff_sbtw (by linarith : a < a - δ + 1)
                (by linarith : a - δ + 1 < a + 1) w).mp hwout
            have hbtw := hs.2.2.2.2.2.2.2.1 hs1.btw
            have hsn_eq : h (a : UnitAddCircle) = ((n : ℝ) * α : UnitAddCircle) := by
              have ha_clos : (a : UnitAddCircle) ∈ closure (J n) := by
                rw [hJn, hclos_eq]; exact ⟨a, ⟨le_rfl, hab_le⟩, rfl⟩
              exact Set.mem_singleton_iff.mp (by rw [← hpre] at ha_clos; exact ha_clos)
            have hp_coe : p = ((a - δ : ℝ) : UnitAddCircle) := by simp [p]
            have hbtw' : btw ((n : ℝ) * α : UnitAddCircle) (h w) (h p) := by
              rwa [hp_coe, ← hsn_eq]
            have hs_rev : sbtw ((n : ℝ) * α : UnitAddCircle) (h w) (h p) :=
              Order.Circular.sbtw_iff_btw_and_ne.mpr
                ⟨hbtw', hwy_ne2.symm, hwy_ne1, hhp_ne⟩
            simp only [↓reduceIte] at hu1 hu2
            have h_sbtw_rev : sbtw (h p) (h w) ((n : ℝ) * α : UnitAddCircle) := by
              have htmp := h_sbtw_y
              rwa [hu1, hu2, ← hw] at htmp
            exact sbtw_asymm h_sbtw_rev hs_rev
      refine ⟨w, hwK, ?_⟩
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at hw_in_arc ⊢
        rcases hw_in_arc with ⟨t, ⟨ht1, ht2⟩, rfl⟩
        rw [dist_comm]
        exact (UnitAddCircle.dist_coe_le_abs_add_int_sub t b 0).trans_lt (by
          rw [Int.cast_zero, add_zero, abs_of_pos (sub_pos.mpr ht1)]
          exact (sub_lt_iff_lt_add'.mpr ht2).trans_le
            ((min_le_left _ _).trans (half_lt_self hε).le))
      · simp only [↓reduceIte] at hw_in_arc ⊢
        rcases hw_in_arc with ⟨t, ⟨ht1, ht2⟩, rfl⟩
        rw [dist_comm]
        exact (UnitAddCircle.dist_coe_le_abs_add_int_sub t a 0).trans_lt (by
          rw [Int.cast_zero, add_zero, abs_of_neg (sub_neg.mpr ht2), neg_sub]
          exact (by linarith : a - t < δ).trans_le ((min_le_left _ _).trans (half_lt_self hε).le))
    rcases hside with heq | heq <;> rw [heq]
    · exact h_endpoint true
    · exact h_endpoint false
  · exact hsingle u hu horb

/-- Positive open arc length formula: for any $x_0 < y_0 < x_0 + 1$ whose projections lie in
$\Omega$, $y_0 - x_0 = \sum_{n : J_n \subseteq (x_0, y_0)_{\mathbb{S}}} \ell_n$. -/
theorem sub_eq_tsum_of_circleIoo (hs : IsDenjoyCircleSystem α ℓ f h J)
    {x₀ y₀ : ℝ} (hxy₀ : x₀ < y₀) (hxy₁ : y₀ < x₀ + 1)
    (hx : (x₀ : UnitAddCircle) ∈ (⋃ n : ℤ, J n)ᶜ)
    (hy : (y₀ : UnitAddCircle) ∈ (⋃ n : ℤ, J n)ᶜ) :
    y₀ - x₀ = ∑' n : ℤ, {n : ℤ | J n ⊆ circleIoo x₀ y₀}.indicator ℓ n := by
  have hsub_or_disj : ∀ n : ℤ, J n ⊆ circleIoo x₀ y₀ ∨ Disjoint (J n) (circleIoo x₀ y₀) := by
    intro n
    obtain ⟨a, b, _, _, _, hJn⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.1 n
    have hconn : IsPreconnected (J n) := by
      rw [hJn, circleIoo_def]
      exact (isPreconnected_Ioo).image _ (AddCircle.continuous_mk' 1).continuousOn
    have hsubset : J n ⊆ circleIoo x₀ y₀ ∪ circleIoo y₀ (x₀ + 1) := by
      rw [(circle_sdiff_pair_eq hxy₀ hxy₁).1]
      intro z hz
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun hzx ↦ hx (mem_iUnion.mpr ⟨n, hzx ▸ hz⟩),
        fun hzy ↦ hy (mem_iUnion.mpr ⟨n, hzy ▸ hz⟩)⟩
    rcases hconn.subset_or_subset (isOpen_circleIoo x₀ y₀) (isOpen_circleIoo y₀ (x₀ + 1))
      (circle_sdiff_pair_eq hxy₀ hxy₁).2 hsubset with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ((circle_sdiff_pair_eq hxy₀ hxy₁).2.symm.mono_left h2)
  have hcover : circleIoo x₀ y₀ =
      (circleIoo x₀ y₀ ∩ (⋃ n : ℤ, J n)ᶜ) ∪
        ⋃ n : {n : ℤ // J n ⊆ circleIoo x₀ y₀}, J n.1 := by
    ext z
    simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion, Subtype.exists]
    constructor
    · intro hz
      by_cases hex : ∃ n : ℤ, z ∈ J n
      · rcases hex with ⟨n, hzn⟩
        rcases hsub_or_disj n with hsub | hdisj
        · exact Or.inr ⟨n, hsub, hzn⟩
        · exact False.elim (Set.disjoint_left.mp hdisj hzn hz)
      · exact Or.inl ⟨hz, hex⟩
    · rintro (⟨hz, _⟩ | ⟨n, hsub, hzn⟩)
      · exact hz
      · exact hsub hzn
  have hvol_null : volume (circleIoo x₀ y₀ ∩ (⋃ n : ℤ, J n)ᶜ) = 0 :=
    measure_mono_null inter_subset_right hs.volume_minimalSet
  have hvol_arc : volume (circleIoo x₀ y₀) =
      volume (⋃ n : {n : ℤ // J n ⊆ circleIoo x₀ y₀}, J n.1) := by
    refine le_antisymm ?_ (measure_mono ?_)
    · conv_lhs => rw [hcover]
      exact (measure_union_le _ _).trans_eq (by rw [hvol_null, zero_add])
    · conv_rhs => rw [hcover]
      exact Set.subset_union_right
  rw [volume_circleIoo hxy₀.le (by linarith)] at hvol_arc
  have hdisj_sub : Pairwise (Disjoint on fun n : {n : ℤ // J n ⊆ circleIoo x₀ y₀} ↦ J n.1) :=
    fun i j hij ↦ hs.2.2.2.2.2.2.2.2.2.1 (Subtype.coe_ne_coe.mpr hij)
  rw [measure_iUnion hdisj_sub fun i ↦ (hs.isOpen_gap i.1).measurableSet] at hvol_arc
  simp_rw [hs.volume_gap] at hvol_arc
  have hsum_sub : Summable fun n : {n : ℤ // J n ⊆ circleIoo x₀ y₀} ↦ ℓ n.1 :=
    hs.2.2.1.subtype _
  have htsum_eq : (∑' n : {n : ℤ // J n ⊆ circleIoo x₀ y₀}, ℓ n.1) =
      ∑' n : ℤ, {n : ℤ | J n ⊆ circleIoo x₀ y₀}.indicator ℓ n :=
    tsum_subtype {n : ℤ | J n ⊆ circleIoo x₀ y₀} ℓ
  have henn : ENNReal.ofReal (y₀ - x₀) =
      ENNReal.ofReal (∑' n : ℤ, {n : ℤ | J n ⊆ circleIoo x₀ y₀}.indicator ℓ n) := by
    rw [← htsum_eq]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n : {n : ℤ // J n ⊆ circleIoo x₀ y₀} ↦
      (hs.2.1 n.1).le) hsum_sub]
    exact hvol_arc
  exact (ENNReal.ofReal_eq_ofReal_iff (by linarith) (tsum_nonneg fun n ↦
    Set.indicator_nonneg (fun k _ ↦ (hs.2.1 k).le) n)).mp henn

/-- Pullback of an open rotation arc off the orbit of $0$: for $x \ne y$ with $h(x), h(y) \notin
O_{R_\alpha}$, $J_n \subseteq (x_0, y_0)_{\mathbb{S}}$ iff $e(n\alpha) \in (a, b)_{\mathbb{S}}$. -/
theorem gap_subset_circleIoo_iff (hs : IsDenjoyCircleSystem α ℓ f h J)
    {x₀ y₀ a b : ℝ} (hxy₀ : x₀ < y₀) (hxy₁ : y₀ < x₀ + 1) (hab₀ : a < b) (hab₁ : b < a + 1)
    (hx_eq : h (x₀ : UnitAddCircle) = (a : UnitAddCircle))
    (hy_eq : h (y₀ : UnitAddCircle) = (b : UnitAddCircle))
    (hx_orb : h (x₀ : UnitAddCircle) ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)))
    (hy_orb : h (y₀ : UnitAddCircle) ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)))
    (n : ℤ) :
    J n ⊆ circleIoo x₀ y₀ ↔ ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo a b := by
  have hxy_ne : (x₀ : UnitAddCircle) ≠ (y₀ : UnitAddCircle) := by
    intro heq
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x₀ y₀).mp heq
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
    have h2 : k < (0 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (0 : ℝ))
    omega
  have hh_ne : h (x₀ : UnitAddCircle) ≠ h (y₀ : UnitAddCircle) := fun heq ↦
    hxy_ne (hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (h (x₀ : UnitAddCircle)) hx_orb rfl heq.symm)
  have hpre : h ⁻¹' circleIoo a b = circleIoo x₀ y₀ := by
    ext z
    rw [mem_preimage, mem_circleIoo_iff_sbtw hab₀ hab₁, ← hx_eq, ← hy_eq]
    constructor
    · intro hsz
      have hzx : h z ≠ h (x₀ : UnitAddCircle) := fun heq ↦ sbtw_irrefl_left (heq ▸ hsz)
      have hzy : h z ≠ h (y₀ : UnitAddCircle) := fun heq ↦ sbtw_irrefl_right (heq ▸ hsz)
      have hz_mem : z ∈ ({(x₀ : UnitAddCircle), (y₀ : UnitAddCircle)}ᶜ : Set UnitAddCircle) := by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨fun heq ↦ hzx (congr_arg h heq), fun heq ↦ hzy (congr_arg h heq)⟩
      rw [← (circle_sdiff_pair_eq hxy₀ hxy₁).1] at hz_mem
      rcases hz_mem with h1 | h2
      · exact h1
      · exfalso
        have hs2 : sbtw (y₀ : UnitAddCircle) z (x₀ : UnitAddCircle) := by
          rw [← AddCircle.coe_add_period 1 x₀]
          exact (mem_circleIoo_iff_sbtw hxy₁ (by linarith) z).mp h2
        have hbtw := hs.2.2.2.2.2.2.2.1 hs2.btw
        have hs2' : sbtw (h (y₀ : UnitAddCircle)) (h z) (h (x₀ : UnitAddCircle)) :=
          Order.Circular.sbtw_iff_btw_and_ne.mpr ⟨hbtw, hzy.symm, hzx, hh_ne⟩
        exact sbtw_asymm hsz hs2'
    · intro hz
      have hzx' : z ≠ (x₀ : UnitAddCircle) := fun heq ↦
        sbtw_irrefl_left (heq ▸ (mem_circleIoo_iff_sbtw hxy₀ hxy₁ z).mp hz)
      have hzy' : z ≠ (y₀ : UnitAddCircle) := fun heq ↦
        sbtw_irrefl_right (heq ▸ (mem_circleIoo_iff_sbtw hxy₀ hxy₁ z).mp hz)
      have hzx : h z ≠ h (x₀ : UnitAddCircle) := fun heq ↦
        hzx' (hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (h (x₀ : UnitAddCircle)) hx_orb heq rfl)
      have hzy : h z ≠ h (y₀ : UnitAddCircle) := fun heq ↦
        hzy' (hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (h (y₀ : UnitAddCircle)) hy_orb heq rfl)
      have hbtw := hs.2.2.2.2.2.2.2.1 ((mem_circleIoo_iff_sbtw hxy₀ hxy₁ z).mp hz).btw
      exact Order.Circular.sbtw_iff_btw_and_ne.mpr ⟨hbtw, hzx.symm, hzy, hh_ne.symm⟩
  rw [← hpre]
  constructor
  · intro hsub
    have himg : h '' J n ⊆ circleIoo a b := image_subset_iff.mpr hsub
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.1 n, singleton_subset_iff] at himg
    exact himg
  · intro hmem
    rw [← Set.singleton_subset_iff, ← hs.2.2.2.2.2.2.2.2.2.2.2.2.1 n, image_subset_iff] at hmem
    exact hmem

/-- **General Denjoy Arc-Distance Formula**: for any two points $x, y \in \mathbb{S}$ with
$h(x) \ne h(y)$ outside $O_{R_\alpha}$ and ordered lifts $a < b < a + 1$ of $h(x), h(y)$,
$d(x, y) = \min\Bigl(\sum_{n\alpha \in (a, b)_{\mathbb{S}}} \ell_n,\;
\sum_{n\alpha \in (b, a+1)_{\mathbb{S}}} \ell_n\Bigr)$. -/
theorem dist_eq_min_tsum (hs : IsDenjoyCircleSystem α ℓ f h J)
    {x y : UnitAddCircle} (hxy : h x ≠ h y)
    (hx_orb : h x ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)))
    (hy_orb : h y ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)))
    {a b : ℝ} (hab₀ : a < b) (hab₁ : b < a + 1)
    (ha : (a : UnitAddCircle) = h x) (hb : (b : UnitAddCircle) = h y) :
    dist x y = min
      (∑' n : ℤ, {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo a b}.indicator ℓ n)
      (∑' n : ℤ, {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo b (a + 1)}.indicator ℓ n) := by
  have hx_om : x ∈ (⋃ n : ℤ, J n)ᶜ := fun hm ↦ by
    rcases mem_iUnion.mp hm with ⟨n, hn⟩
    exact hx_orb ⟨n, (Set.mem_singleton_iff.mp
      ((hs.2.2.2.2.2.2.2.2.2.2.2.2.1 n) ▸ ⟨x, hn, rfl⟩)).symm⟩
  have hy_om : y ∈ (⋃ n : ℤ, J n)ᶜ := fun hm ↦ by
    rcases mem_iUnion.mp hm with ⟨n, hn⟩
    exact hy_orb ⟨n, (Set.mem_singleton_iff.mp
      ((hs.2.2.2.2.2.2.2.2.2.2.2.2.1 n) ▸ ⟨y, hn, rfl⟩)).symm⟩
  let x₀ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)
  let y₀_raw : ℝ := (AddCircle.equivIco (1 : ℝ) 0 y : ℝ)
  have hx₀_mem : x₀ ∈ Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 x).2
  have hy₀_mem : y₀_raw ∈ Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 y).2
  have hx₀_coe : (x₀ : UnitAddCircle) = x := AddCircle.coe_equivIco
  have hy₀_raw_coe : (y₀_raw : UnitAddCircle) = y := AddCircle.coe_equivIco
  let y₀ : ℝ := if x₀ < y₀_raw then y₀_raw else y₀_raw + 1
  have hxy₀ : x₀ < y₀ := by
    dsimp [y₀]; split_ifs with hlt
    · exact hlt
    · have hne : x₀ ≠ y₀_raw := fun heq ↦ hxy (by rw [← hx₀_coe, ← hy₀_raw_coe, heq])
      linarith [hx₀_mem.2, hy₀_mem.1, lt_of_le_of_ne (not_lt.mp hlt) hne.symm]
  have hxy₁ : y₀ < x₀ + 1 := by
    dsimp [y₀]; split_ifs with hlt
    · linarith [hx₀_mem.1, hy₀_mem.2]
    · have hne : x₀ ≠ y₀_raw := fun heq ↦ hxy (by rw [← hx₀_coe, ← hy₀_raw_coe, heq])
      have hlt' : y₀_raw < x₀ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      linarith
  have hy₀_coe : (y₀ : UnitAddCircle) = y := by
    dsimp [y₀]; split_ifs
    · exact hy₀_raw_coe
    · rw [AddCircle.coe_add_period, hy₀_raw_coe]
  have hdist_eq : dist x y = min (y₀ - x₀) ((x₀ + 1) - y₀) := by
    have hshift : dist (y₀ : UnitAddCircle) (x₀ : UnitAddCircle) =
        dist ((y₀ - x₀ : ℝ) : UnitAddCircle) ((0 : ℝ) : UnitAddCircle) := by
      rw [dist_eq_norm, dist_eq_norm, AddCircle.coe_sub, AddCircle.coe_zero, sub_zero]
    rw [← hx₀_coe, ← hy₀_coe, dist_comm, hshift,
      UnitAddCircle.dist_coe_eq_min ⟨by linarith, by linarith⟩ ⟨le_rfl, zero_lt_one⟩,
      sub_zero, abs_of_pos (sub_pos.mpr hxy₀)]
    congr 1; ring
  have hS1 : y₀ - x₀ =
      ∑' n : ℤ, {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo a b}.indicator ℓ n := by
    rw [hs.sub_eq_tsum_of_circleIoo hxy₀ hxy₁ (hx₀_coe ▸ hx_om) (hy₀_coe ▸ hy_om)]
    have hset : {n : ℤ | J n ⊆ circleIoo x₀ y₀} =
        {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo a b} := by
      ext n; exact hs.gap_subset_circleIoo_iff hxy₀ hxy₁ hab₀ hab₁
        (by rw [hx₀_coe, ha]) (by rw [hy₀_coe, hb]) (hx₀_coe ▸ hx_orb) (hy₀_coe ▸ hy_orb) n
    rw [hset]
  have hS2 : (x₀ + 1) - y₀ =
      ∑' n : ℤ, {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo b (a + 1)}.indicator ℓ n := by
    have hx₁_coe : ((x₀ + 1 : ℝ) : UnitAddCircle) = x := by
      rw [AddCircle.coe_add_period, hx₀_coe]
    have ha₁_coe : h ((x₀ + 1 : ℝ) : UnitAddCircle) = ((a + 1 : ℝ) : UnitAddCircle) := by
      rw [hx₁_coe, AddCircle.coe_add_period, ha]
    rw [hs.sub_eq_tsum_of_circleIoo hxy₁ (by linarith) (hy₀_coe ▸ hy_om) (hx₁_coe ▸ hx_om)]
    have hset : {n : ℤ | J n ⊆ circleIoo y₀ (x₀ + 1)} =
        {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo b (a + 1)} := by
      ext n; exact hs.gap_subset_circleIoo_iff hxy₁ (by linarith) hab₁ (by linarith)
        (by rw [hy₀_coe, hb]) ha₁_coe (hy₀_coe ▸ hy_orb) (hx₁_coe ▸ hx_orb) n
    rw [hset]
  rw [hdist_eq, hS1, hS2]

/-- Specialization of `dist_eq_min_tsum` when the positively oriented arc sum is $\le 1/2$
(in particular whenever $x, y$ have lifts $x_0 \le y_0 \le x_0 + 1/2$). -/
theorem dist_eq_tsum_of_le_half (hs : IsDenjoyCircleSystem α ℓ f h J)
    {x y : UnitAddCircle} (hxy : h x ≠ h y)
    (hx_orb : h x ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)))
    (hy_orb : h y ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)))
    {a b : ℝ} (hab₀ : a < b) (hab₁ : b < a + 1)
    (ha : (a : UnitAddCircle) = h x) (hb : (b : UnitAddCircle) = h y)
    (hle : ∑' n : ℤ,
      {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo a b}.indicator ℓ n ≤ 1 / 2) :
    dist x y =
      ∑' n : ℤ, {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo a b}.indicator ℓ n := by
  have hsum1 :
      (∑' n : ℤ, {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo a b}.indicator ℓ n) +
        (∑' n : ℤ, {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo b (a + 1)}.indicator ℓ n) =
        1 := by
    have hsumm : ∀ s : Set UnitAddCircle,
        Summable fun n : ℤ ↦ {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ s}.indicator ℓ n :=
      fun s ↦ Summable.of_nonneg_of_le
        (fun n ↦ Set.indicator_nonneg (fun k _ ↦ (hs.2.1 k).le) n)
        (fun n ↦ Set.indicator_le_self' (fun k _ ↦ (hs.2.1 k).le) n) hs.2.2.1
    rw [← (hsumm (circleIoo a b)).tsum_add (hsumm (circleIoo b (a + 1)))]
    have hterm : ∀ n : ℤ,
        {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo a b}.indicator ℓ n +
          {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo b (a + 1)}.indicator ℓ n = ℓ n := by
      intro n
      have hnot : ((n : ℝ) * α : UnitAddCircle) ≠ (a : UnitAddCircle) ∧
          ((n : ℝ) * α : UnitAddCircle) ≠ (b : UnitAddCircle) :=
        ⟨fun heq ↦ hx_orb ⟨n, heq.trans ha⟩, fun heq ↦ hy_orb ⟨n, heq.trans hb⟩⟩
      have hmem : ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo a b ∪ circleIoo b (a + 1) := by
        rw [(circle_sdiff_pair_eq hab₀ hab₁).1]
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        exact hnot
      have hdisj := Set.disjoint_left.mp (circle_sdiff_pair_eq hab₀ hab₁).2
      rcases hmem with h1 | h2
      · rw [Set.indicator_of_mem (by simpa using h1 : n ∈ _),
          Set.indicator_of_notMem (by simpa using hdisj h1 : n ∉ _), add_zero]
      · have hnot1 : ((n : ℝ) * α : UnitAddCircle) ∉ circleIoo a b := fun h1 ↦ hdisj h1 h2
        rw [Set.indicator_of_notMem (by simpa using hnot1 : n ∉ _),
          Set.indicator_of_mem (by simpa using h2 : n ∈ _), zero_add]
    simp_rw [hterm, hs.2.2.2.1]
  rw [hs.dist_eq_min_tsum hxy hx_orb hy_orb hab₀ hab₁ ha hb]
  exact min_eq_left (by linarith)

end IsDenjoyCircleSystem

/-- Minimal-set theorem specialized to the explicit Denjoy construction `denjoyHomeo α ℓ`. -/
theorem isMinimalSubset_denjoyMinimalSet {α : ℝ} (hα : Irrational α) {ℓ : ℤ → ℝ}
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) (hℓ_sum : Summable ℓ) (hℓ_one : ∑' n : ℤ, ℓ n = 1) :
    IsMinimalSubset (denjoyHomeo α ℓ) (denjoyMinimalSet α ℓ) := by
  rw [denjoyMinimalSet_def]
  exact (isDenjoyCircleSystem_denjoyHomeo hα hℓ_pos hℓ_sum hℓ_one).isMinimalSubset

/-- Negative witness: `circleRotation α` is not an `IsDenjoyCircleSystem` for any `ℓ` and `h`. -/
theorem not_isDenjoyCircleSystem_circleRotation (α : ℝ) (ℓ : ℤ → ℝ)
    (h : UnitAddCircle → UnitAddCircle) (J : ℤ → Set UnitAddCircle) :
    ¬ IsDenjoyCircleSystem α ℓ (circleRotation α) h J := by
  intro hs
  obtain ⟨a, b, hba0, _, _, hJn⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.1 0
  have hne : (J 0).Nonempty := hJn ▸ circleIoo_nonempty (by linarith)
  have h_min_rot : (⋃ n : ℤ, J n)ᶜ = Set.univ :=
    (isMinimalSubset_univ_circleRotation hs.1).eq_of_subset (subset_univ _)
      hs.nonempty_minimalSet hs.isClosed_minimalSet hs.mapsTo_minimalSet
  rcases hne with ⟨z, hz⟩
  have hz_om : z ∈ (⋃ n : ℤ, J n)ᶜ := h_min_rot ▸ mem_univ z
  exact hz_om (mem_iUnion.mpr ⟨0, hz⟩)

private lemma tsum_nat_add_one_pow_four_le :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) ≤ 9 / 8 := by
  have hs4 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) := by
    have h := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 4)
    rw [← summable_nat_add_iff 1] at h
    exact h.congr fun n ↦ by simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have htel_sum : HasSum (fun k : ℕ ↦ (1 : ℝ) / (k + 1) - 1 / (k + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
      have : (0 : ℝ) < k + 1 := by positivity
      have : (0 : ℝ) < k + 2 := by positivity
      rw [sub_nonneg, one_div_le_one_div (by positivity) (by positivity)]; linarith)]
    have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N, ((1 : ℝ) / (i + 1) - 1 / (i + 2)) =
        1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hpart]
    have ht : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub ht
  have hs_shift : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) =
      1 + ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-4 : ℝ) := by
    rw [hs4.tsum_eq_zero_add]
    simp only [zero_add, Nat.cast_one, Real.one_rpow]
  have hs_tail : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-4 : ℝ) ≤ 1 / 8 := by
    have hle : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-4 : ℝ) ≤
        (1 / 8 : ℝ) * ((1 : ℝ) / (k + 1) - 1 / (k + 2)) := fun k ↦ by
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      have hk2 : (0 : ℝ) < k + 2 := by positivity
      have hdiff : (1 : ℝ) / (k + 1) - 1 / (k + 2) = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        field_simp; ring
      rw [hdiff, show ((k + 2 : ℕ) : ℝ) ^ (-4 : ℝ) = 1 / ((k : ℝ) + 2) ^ (4 : ℕ) by
        rw [Real.rpow_neg (by positivity), one_div]; norm_cast]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : 4 * ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
      have hk2_ge2 : (2 : ℝ) ≤ ((k : ℝ) + 2) := by linarith [show (0 : ℝ) ≤ k by positivity]
      nlinarith [sq_nonneg ((k : ℝ) + 2)]
    calc ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-4 : ℝ)
        ≤ ∑' k : ℕ, (1 / 8 : ℝ) * ((1 : ℝ) / (k + 1) - 1 / (k + 2)) :=
          ((summable_nat_add_iff 1).mpr hs4).tsum_le_tsum hle (htel_sum.summable.mul_left _)
      _ = (1 / 8 : ℝ) * ∑' k : ℕ, ((1 : ℝ) / (k + 1) - 1 / (k + 2)) := tsum_mul_left
      _ = 1 / 8 := by rw [htel_sum.tsum_eq, mul_one]
  linarith

/-- Sharpness witness for `dist_eq_tsum_of_le_half`: when a single gap has length $> 1/2$ (here
`classicalDenjoySeq (1 / 4)` with $\ell_0 > 1/2$ and $\alpha = \sqrt{2}$), there exist points
$x, y \in \Omega$ off $O_{R_\alpha}$ whose shorter rotation arc $(a, b)_{\mathbb{S}}$ on
the rotation circle fails the one-sided sum formula `dist x y = ∑_{nα ∈ (a,b)} ℓ n`. -/
theorem exists_denjoy_dist_ne_shorter_arc_tsum :
    let α : ℝ := √2
    let ℓ : ℤ → ℝ := classicalDenjoySeq (1 / 4)
    let f := denjoyHomeo α ℓ
    let h := denjoySemiConj α ℓ
    let J := denjoyGap α ℓ
    IsDenjoySeq (1 / 4) ℓ ∧ IsDenjoyCircleSystem α ℓ f h J ∧
      ∃ x y : UnitAddCircle, ∃ a b : ℝ,
        x ∈ denjoyMinimalSet α ℓ ∧ y ∈ denjoyMinimalSet α ℓ ∧
        h x ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)) ∧
        h y ∉ Set.range (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)) ∧
        a < b ∧ b - a < 1 / 2 ∧ (a : UnitAddCircle) = h x ∧ (b : UnitAddCircle) = h y ∧
        dist x y ≠
          ∑' n : ℤ, {n : ℤ | ((n : ℝ) * α : UnitAddCircle) ∈ circleIoo a b}.indicator ℓ n := by
  dsimp only
  have hδ₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have hδ₁ : (1 / 4 : ℝ) < 1 := by norm_num
  have hseq := isDenjoySeq_classicalDenjoySeq hδ₀ hδ₁
  have hsys := isDenjoyCircleSystem_denjoyHomeo_classical hδ₀ hδ₁ irrational_sqrt_two
  refine ⟨hseq, hsys, ?_⟩
  have hc_inv : (classicalDenjoyNormConst (1 / 4))⁻¹ ≤ 5 / 4 := by
    rw [classicalDenjoyNormConst_def, inv_inv]
    have hsum := summable_classicalDenjoyTerm hδ₀ hδ₁
    have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat
      (f := fun n : ℤ ↦ ((n.natAbs + 1 : ℝ) ^ (-(1 / (1 / 4 : ℝ)))))
      (fun n ↦ by simp) hsum
    have h0 : ((0 : ℤ).natAbs + 1 : ℝ) ^ (-(1 / (1 / 4 : ℝ))) = 1 := by simp
    have hpnat : (∑' n : ℕ+, (((n : ℤ).natAbs + 1 : ℝ) ^ (-(1 / (1 / 4 : ℝ))))) =
        ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-4 : ℝ) := by
      simp only [Int.natAbs_natCast]
      rw [tsum_pnat_eq_tsum_succ
        (f := fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-(1 / (1 / 4 : ℝ)))))]
      refine tsum_congr fun k ↦ by
        simp only [show (1 / (1 / 4 : ℝ)) = 4 by norm_num]
        congr 1; push_cast; ring
    have hs4 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) := by
      have h := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 4)
      rw [← summable_nat_add_iff 1] at h
      exact h.congr fun n ↦ by simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have h98 := tsum_nat_add_one_pow_four_le
    have hs_split : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) =
        1 + ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-4 : ℝ) := by
      rw [hs4.tsum_eq_zero_add]
      simp only [zero_add, Nat.cast_one, Real.one_rpow]
    rw [hsplit, h0, hpnat, two_smul]
    linarith
  have hl0 : 1 / 2 < classicalDenjoySeq (1 / 4) 0 := by
    rw [classicalDenjoySeq_apply]
    simp only [Int.natAbs_zero, CharP.cast_eq_zero, zero_add, Real.one_rpow, mul_one]
    have hc_pos := classicalDenjoyNormConst_pos hδ₀ hδ₁
    have hhc : 4 / 5 ≤ classicalDenjoyNormConst (1 / 4) := by
      have h54 : ((5 / 4 : ℝ))⁻¹ = 4 / 5 := by norm_num
      rw [← h54, ← inv_inv (classicalDenjoyNormConst (1 / 4))]
      exact (inv_le_inv₀ (by positivity) (inv_pos.mpr hc_pos)).mpr hc_inv
    linarith
  obtain ⟨a, ha_mem, ha_orb⟩ := IsDenjoyCircleSystem.exists_notMem_orbit_in_Ioo (√2)
    (by norm_num : (-1 / 8 : ℝ) < 0)
  obtain ⟨b, hb_mem, hb_orb⟩ := IsDenjoyCircleSystem.exists_notMem_orbit_in_Ioo (√2)
    (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨x, hx⟩ := surjective_denjoySemiConj irrational_sqrt_two
    (classicalDenjoySeq_pos hδ₀ hδ₁) (summable_classicalDenjoySeq hδ₀ hδ₁)
    (tsum_classicalDenjoySeq hδ₀ hδ₁) (a : UnitAddCircle)
  obtain ⟨y, hy⟩ := surjective_denjoySemiConj irrational_sqrt_two
    (classicalDenjoySeq_pos hδ₀ hδ₁) (summable_classicalDenjoySeq hδ₀ hδ₁)
    (tsum_classicalDenjoySeq hδ₀ hδ₁) (b : UnitAddCircle)
  have hx_orb : denjoySemiConj (√2) (classicalDenjoySeq (1 / 4)) x ∉
      Set.range (fun n : ℤ ↦ ((n : ℝ) * √2 : UnitAddCircle)) := by rwa [hx]
  have hy_orb : denjoySemiConj (√2) (classicalDenjoySeq (1 / 4)) y ∉
      Set.range (fun n : ℤ ↦ ((n : ℝ) * √2 : UnitAddCircle)) := by rwa [hy]
  have hx_om : x ∈ denjoyMinimalSet (√2) (classicalDenjoySeq (1 / 4)) := by
    rw [denjoyMinimalSet_def]; intro hm
    rcases mem_iUnion.mp hm with ⟨n, hn⟩
    exact hx_orb ⟨n, (Set.mem_singleton_iff.mp
      ((hsys.2.2.2.2.2.2.2.2.2.2.2.2.1 n) ▸ ⟨x, hn, rfl⟩)).symm⟩
  have hy_om : y ∈ denjoyMinimalSet (√2) (classicalDenjoySeq (1 / 4)) := by
    rw [denjoyMinimalSet_def]; intro hm
    rcases mem_iUnion.mp hm with ⟨n, hn⟩
    exact hy_orb ⟨n, (Set.mem_singleton_iff.mp
      ((hsys.2.2.2.2.2.2.2.2.2.2.2.2.1 n) ▸ ⟨y, hn, rfl⟩)).symm⟩
  refine ⟨x, y, a, b, hx_om, hy_om, hx_orb, hy_orb, by linarith [ha_mem.2, hb_mem.1],
    by linarith [ha_mem.1, hb_mem.2], hx.symm, hy.symm, ?_⟩
  have h0_mem : ((0 : ℤ) : ℝ) * √2 ∈ Ioo a b := by
    simpa only [Int.cast_zero, zero_mul] using ⟨ha_mem.2, hb_mem.1⟩
  have h0_c : (((0 : ℤ) : ℝ) * √2 : UnitAddCircle) ∈ circleIoo a b :=
    ⟨((0 : ℤ) : ℝ) * √2, h0_mem, rfl⟩
  have hsum_ge : classicalDenjoySeq (1 / 4) 0 ≤
      ∑' n : ℤ, {n : ℤ | ((n : ℝ) * √2 : UnitAddCircle) ∈ circleIoo a b}.indicator
        (classicalDenjoySeq (1 / 4)) n := by
    have hsumm : Summable fun n : ℤ ↦
        {n : ℤ | ((n : ℝ) * √2 : UnitAddCircle) ∈ circleIoo a b}.indicator
          (classicalDenjoySeq (1 / 4)) n :=
      Summable.of_nonneg_of_le
        (fun n ↦ Set.indicator_nonneg (fun k _ ↦ (classicalDenjoySeq_pos hδ₀ hδ₁ k).le) n)
        (fun n ↦ Set.indicator_le_self' (fun k _ ↦ (classicalDenjoySeq_pos hδ₀ hδ₁ k).le) n)
        (summable_classicalDenjoySeq hδ₀ hδ₁)
    have hle := hsumm.le_tsum 0 fun n _ ↦
      Set.indicator_nonneg (fun k _ ↦ (classicalDenjoySeq_pos hδ₀ hδ₁ k).le) n
    have h0_ind : ({n : ℤ | ((n : ℝ) * √2 : UnitAddCircle) ∈ circleIoo a b}.indicator
        (classicalDenjoySeq (1 / 4)) 0) = classicalDenjoySeq (1 / 4) 0 :=
      Set.indicator_of_mem (s := {n : ℤ | ((n : ℝ) * √2 : UnitAddCircle) ∈ circleIoo a b})
        (by simpa using h0_c) (classicalDenjoySeq (1 / 4))
    rwa [h0_ind] at hle
  intro heq
  have hdist_le := dist_le_half_unitAddCircle x y
  linarith

end DenjoyCircleSystems

end Dynamics
