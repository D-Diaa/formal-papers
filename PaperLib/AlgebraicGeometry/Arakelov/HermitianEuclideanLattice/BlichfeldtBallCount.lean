module

public import PaperLib.NumberTheory.GeometryOfNumbers.LatticeCounting
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Normed.Ring.Int
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Convex.Gauge.Rescale
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Blichfeldt–Minkowski Small-Section Ball Counting on Hermitian Euclidean Lattices

Non-asymptotic geometry-of-numbers counting and existence theory for small norm sections
`arakelovSmallBall L R = (L : Set E) ∩ Metric.closedBall 0 R` of discrete `ℤ`-submodules and full
`ℤ`-lattices in finite-dimensional real normed and inner product spaces, following H. Gillet and
C. Soulé (*Israel J. Math.* 74, 1991, 347–357) and J.-B. Bost (*Duke Math. J.* 82, 1996, 21–70).

## Main declarations

- **Small-section ball locus, homothety, finiteness, and parity**: `ZLattice.arakelovSmallBall`,
  `ZLattice.arakelovSmallBall_def`, `ZLattice.arakelovSmallBall_mem_iff`,
  `ZLattice.arakelovSmallBall_zero`, `ZLattice.arakelovSmallBall_zero_mem`,
  `ZLattice.arakelovSmallBall_neg_mem`, `ZLattice.arakelovSmallBall_neg_eq`,
  `ZLattice.arakelovSmallBall_mono`, `ZLattice.arakelovSmallBall_smul`,
  `ZLattice.arakelovSmallBall_ncard_smul`, `ZLattice.finite_arakelovSmallBall`,
  `ZLattice.blichfeldt_odd_ncard_arakelovSmallBall`,
  `ZLattice.blichfeldt_three_le_ncard_of_exists_nonzero`.
- **First lattice minimum, attainment, vanishing, and successive-minima bridge**:
  `ZLattice.arakelovFirstMin`, `ZLattice.arakelovFirstMin_def`, `ZLattice.arakelovFirstMin_bot`,
  `ZLattice.arakelovFirstMin_nonneg`, `ZLattice.arakelovFirstMin_le_norm`,
  `ZLattice.arakelovFirstMin_smul`, `ZLattice.arakelovSmallBall_eq_singleton_zero_of_lt_firstMin`,
  `ZLattice.arakelovSmallBall_ncard_eq_one_of_lt_firstMin`, `ZLattice.arakelovFirstMin_pos`,
  `ZLattice.blichfeldt_exists_mem_norm_eq_firstMin`,
  `ZLattice.arakelovSmallBall_ncard_eq_one_iff`, `ZLattice.arakelovFirstMin_eq_successiveMin`.
- **Metric ball packing, Henk–Blichfeldt doubling, and covolume bounds**:
  `ZLattice.blichfeldt_disjoint_ball_half_firstMin`, `ZLattice.blichfeldtPacking_ncard_le`,
  `ZLattice.blichfeldtDoubling_ncard_le`, `ZLattice.blichfeldt_covolume_smul`,
  `ZLattice.blichfeldtMinkowski_firstMin_pow_mul_measureReal_le`,
  `ZLattice.blichfeldtMinkowski_firstMin_le_covolume_rpow`, `ZLattice.blichfeldtCovolume_ncard_le`.
- **Blichfeldt multiplicity bound and Minkowski small-section existence**:
  `ZLattice.blichfeldt_measureReal_le_two_pow_covolume_mul_ncard`,
  `ZLattice.blichfeldt_measureReal_div_two_pow_covolume_le_ncard`,
  `ZLattice.blichfeldtMinkowski_exists_nonzero_of_le`,
  `ZLattice.blichfeldtMinkowski_exists_nonzero`, `ZLattice.blichfeldtMinkowski_three_le_ncard`.
- **Concrete witnesses on `ℤ` and `EuclideanSpace ℝ (Fin n)` and sharpness counterexample**:
  `ZLattice.blichfeldt_ncard_int_top_one`, `ZLattice.blichfeldt_ncard_int_two_smul_top_one`,
  `ZLattice.blichfeldtStdLattice`, `ZLattice.blichfeldtStdLattice_def`,
  `ZLattice.blichfeldt_covolume_stdLattice`, `ZLattice.blichfeldt_firstMin_stdLattice`,
  `ZLattice.blichfeldt_ncard_stdLattice_one`, `ZLattice.blichfeldt_ncard_stdLattice_dim_one`,
  `ZLattice.blichfeldt_not_minkowski_cond_two_smul_stdLattice_dim_one`,
  `ZLattice.blichfeldt_ncard_two_smul_stdLattice_one`.
-/

@[expose] public section

open MeasureTheory Module Set Submodule
open scoped ENNReal Pointwise Topology

namespace ZLattice

/-! ## Small-Section Ball Locus, Homothety, Finiteness, and Odd Parity -/

section SmallBallBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- **Small-section ball locus** of `L ⊆ E` at radius `R`: `(L : Set E) ∩ Metric.closedBall 0 R`. -/
def arakelovSmallBall (L : Submodule ℤ E) (R : ℝ) : Set E :=
  (L : Set E) ∩ Metric.closedBall 0 R

/-- Definitional unfolding of `ZLattice.arakelovSmallBall`. -/
theorem arakelovSmallBall_def (L : Submodule ℤ E) (R : ℝ) :
    arakelovSmallBall L R = (L : Set E) ∩ Metric.closedBall 0 R := rfl

/-- Membership in `arakelovSmallBall L R` holds if and only if `x ∈ L` and `‖x‖ ≤ R`. -/
@[simp]
theorem arakelovSmallBall_mem_iff {L : Submodule ℤ E} {R : ℝ} {x : E} :
    x ∈ arakelovSmallBall L R ↔ x ∈ L ∧ ‖x‖ ≤ R := by
  rw [arakelovSmallBall_def, Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_closedBall,
    dist_zero_right]

/-- At radius `0`, `arakelovSmallBall L 0` consists solely of `0`. -/
@[simp]
theorem arakelovSmallBall_zero (L : Submodule ℤ E) : arakelovSmallBall L 0 = {0} := by
  ext x
  rw [arakelovSmallBall_mem_iff, Set.mem_singleton_iff, norm_le_zero_iff]
  exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hx ▸ L.zero_mem, hx⟩⟩

/-- The zero vector belongs to `arakelovSmallBall L R` whenever `0 ≤ R`. -/
theorem arakelovSmallBall_zero_mem (L : Submodule ℤ E) {R : ℝ} (hR : 0 ≤ R) :
    (0 : E) ∈ arakelovSmallBall L R := by
  rw [arakelovSmallBall_mem_iff, norm_zero]
  exact ⟨L.zero_mem, hR⟩

/-- `arakelovSmallBall L R` is closed under negation. -/
theorem arakelovSmallBall_neg_mem {L : Submodule ℤ E} {R : ℝ} {x : E}
    (hx : x ∈ arakelovSmallBall L R) : -x ∈ arakelovSmallBall L R := by
  rw [arakelovSmallBall_mem_iff] at hx ⊢
  rw [norm_neg]
  exact ⟨L.neg_mem hx.1, hx.2⟩

/-- Pointwise negation leaves `arakelovSmallBall L R` invariant. -/
theorem arakelovSmallBall_neg_eq (L : Submodule ℤ E) (R : ℝ) :
    -arakelovSmallBall L R = arakelovSmallBall L R := by
  ext x
  rw [Set.mem_neg]
  refine ⟨fun hx ↦ ?_, arakelovSmallBall_neg_mem⟩
  simpa only [neg_neg] using arakelovSmallBall_neg_mem hx

/-- Monotonicity of `arakelovSmallBall L R` in `R`. -/
theorem arakelovSmallBall_mono (L : Submodule ℤ E) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    arakelovSmallBall L R₁ ⊆ arakelovSmallBall L R₂ :=
  fun _ hx ↦ arakelovSmallBall_mem_iff.2
    ⟨(arakelovSmallBall_mem_iff.1 hx).1, (arakelovSmallBall_mem_iff.1 hx).2.trans hR⟩

private lemma even_card_of_neg_closed (s : Finset E)
    (hneg : ∀ x ∈ s, -x ∈ s) (hfp : ∀ x ∈ s, -x ≠ x) : Even s.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [← hn, Finset.card_empty]
      exact Even.zero
    · have hnx_er : -x ∈ s.erase x := Finset.mem_erase.2 ⟨hfp x hx, hneg x hx⟩
      let t : Finset E := (s.erase x).erase (-x)
      have h1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
      have h2 : t.card + 1 = (s.erase x).card := Finset.card_erase_add_one hnx_er
      have ht_neg : ∀ y ∈ t, -y ∈ t := fun y hy ↦ by
        have hy1 := Finset.mem_erase.1 hy
        have hy2 := Finset.mem_erase.1 hy1.2
        refine Finset.mem_erase.2 ⟨fun h ↦ hy2.1 (neg_inj.1 h), ?_⟩
        exact Finset.mem_erase.2 ⟨fun h ↦ hy1.1 (neg_eq_iff_eq_neg.1 h), hneg y hy2.2⟩
      have ht_fp : ∀ y ∈ t, -y ≠ y := fun y hy ↦
        hfp y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      obtain ⟨k, hk⟩ := ih t.card (by omega) t ht_neg ht_fp rfl
      exact ⟨k + 1, by omega⟩

end SmallBallBasic

section SmallBallRealSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Homothety scaling of the small-section ball** for `c ≠ 0` in `ℝ`. -/
theorem arakelovSmallBall_smul {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) (R : ℝ) :
    arakelovSmallBall (c • L) (|c| * R) = c • arakelovSmallBall L R := by
  have habs : 0 < |c| := abs_pos.2 hc
  ext y
  rw [arakelovSmallBall_mem_iff, Submodule.mem_smul_pointwise_iff_exists, Set.mem_smul_set]
  constructor
  · rintro ⟨⟨x, hxL, rfl⟩, hnorm⟩
    rw [norm_smul, Real.norm_eq_abs, mul_le_mul_iff_right₀ habs] at hnorm
    exact ⟨x, arakelovSmallBall_mem_iff.2 ⟨hxL, hnorm⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxL, hxR⟩ := arakelovSmallBall_mem_iff.1 hx
    refine ⟨⟨x, hxL, rfl⟩, ?_⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hxR habs.le

/-- **Scale invariance of small-ball cardinality** for `c ≠ 0` in `ℝ`. -/
theorem arakelovSmallBall_ncard_smul {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) (R : ℝ) :
    (arakelovSmallBall (c • L) (|c| * R)).ncard = (arakelovSmallBall L R).ncard := by
  rw [arakelovSmallBall_smul hc L R]
  exact (smul_right_injective E hc).injOn.ncard_image

private lemma neg_ne_self_of_ne_zero {x : E} (hx : x ≠ 0) : -x ≠ x := by
  intro hneg
  have htwo : (2 : ℝ) • x = 0 := by
    rw [two_smul ℝ x]
    nth_rw 1 [← hneg]
    exact neg_add_cancel x
  exact hx ((smul_eq_zero.1 htwo).resolve_left two_ne_zero)

variable [FiniteDimensional ℝ E]

/-- **Unconditional finiteness of small norm sections** for any discrete `ℤ`-submodule `L`. -/
theorem finite_arakelovSmallBall (L : Submodule ℤ E) [DiscreteTopology L] (R : ℝ) :
    (arakelovSmallBall L R).Finite := by
  rw [arakelovSmallBall_def, Set.inter_comm]
  exact AddSubgroup.finite_inter L.toAddSubgroup Metric.isBounded_closedBall

/-- **Odd parity of small-ball counts**: for `0 ≤ R`, `(arakelovSmallBall L R).ncard` is odd. -/
theorem blichfeldt_odd_ncard_arakelovSmallBall (L : Submodule ℤ E) [DiscreteTopology L]
    {R : ℝ} (hR : 0 ≤ R) : Odd (arakelovSmallBall L R).ncard := by
  classical
  have hfin : (arakelovSmallBall L R).Finite := finite_arakelovSmallBall L R
  have h0 : (0 : E) ∈ hfin.toFinset := hfin.mem_toFinset.2 (arakelovSmallBall_zero_mem L hR)
  have hs₀_neg : ∀ x ∈ hfin.toFinset.erase 0, -x ∈ hfin.toFinset.erase 0 := fun x hx ↦ by
    obtain ⟨hx0, hxs⟩ := Finset.mem_erase.1 hx
    exact Finset.mem_erase.2
      ⟨neg_ne_zero.2 hx0, hfin.mem_toFinset.2 (arakelovSmallBall_neg_mem (hfin.mem_toFinset.1 hxs))⟩
  have hs₀_fp : ∀ x ∈ hfin.toFinset.erase 0, -x ≠ x :=
    fun _ hx ↦ neg_ne_self_of_ne_zero (Finset.mem_erase.1 hx).1
  obtain ⟨k, hk⟩ := even_card_of_neg_closed (hfin.toFinset.erase 0) hs₀_neg hs₀_fp
  rw [Set.ncard_eq_toFinset_card _ hfin, ← Finset.card_erase_add_one h0, hk]
  exact ⟨k, by ring⟩

/-- Any nonzero `x ∈ arakelovSmallBall L R` contributes `{0, x, -x}`, giving `3 ≤ ncard`. -/
theorem blichfeldt_three_le_ncard_of_exists_nonzero (L : Submodule ℤ E) [DiscreteTopology L]
    {R : ℝ} (hex : ∃ x ∈ arakelovSmallBall L R, x ≠ 0) :
    3 ≤ (arakelovSmallBall L R).ncard := by
  obtain ⟨x, hx, hx0⟩ := hex
  have hR : 0 ≤ R := (norm_nonneg x).trans (arakelovSmallBall_mem_iff.1 hx).2
  have hsub : ({0, x, -x} : Set E) ⊆ arakelovSmallBall L R := by
    rintro y (rfl | rfl | rfl)
    · exact arakelovSmallBall_zero_mem L hR
    · exact hx
    · exact arakelovSmallBall_neg_mem hx
  have h0_not : (0 : E) ∉ ({x, -x} : Set E) := by
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hx0.symm, (neg_ne_zero.2 hx0).symm⟩
  have hx_not : x ∉ ({-x} : Set E) :=
    Set.notMem_singleton_iff.2 fun h ↦ neg_ne_self_of_ne_zero hx0 h.symm
  have hcard3 : ({0, x, -x} : Set E).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem h0_not, Set.ncard_insert_of_notMem hx_not, Set.ncard_singleton]
  rw [← hcard3]
  exact Set.ncard_le_ncard hsub (finite_arakelovSmallBall L R)

end SmallBallRealSpace

/-! ## First Lattice Minimum, Attainment, Sub-Minimum Vanishing, and Successive-Minima Bridge -/

section FirstMinBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- **First lattice minimum** `λ₁(L)` of `L ⊆ E`: `sInf (norm '' ((L : Set E) \ {0}))`. -/
noncomputable def arakelovFirstMin (L : Submodule ℤ E) : ℝ :=
  sInf (norm '' ((L : Set E) \ {0}))

/-- Definitional unfolding of `ZLattice.arakelovFirstMin`. -/
theorem arakelovFirstMin_def (L : Submodule ℤ E) :
    arakelovFirstMin L = sInf (norm '' ((L : Set E) \ {0})) := rfl

/-- The first minimum of `⊥` is `0`. -/
@[simp]
theorem arakelovFirstMin_bot : arakelovFirstMin (⊥ : Submodule ℤ E) = 0 := by
  have hemp : (((⊥ : Submodule ℤ E) : Set E) \ {0}) = ∅ := by
    ext x
    simp
  rw [arakelovFirstMin_def, hemp, Set.image_empty, Real.sInf_empty]

/-- `arakelovFirstMin L` is always nonnegative. -/
theorem arakelovFirstMin_nonneg (L : Submodule ℤ E) : 0 ≤ arakelovFirstMin L := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact norm_nonneg x

/-- Every nonzero vector `x ∈ L` has norm at least `arakelovFirstMin L`. -/
theorem arakelovFirstMin_le_norm {L : Submodule ℤ E} {x : E} (hxL : x ∈ L) (hx0 : x ≠ 0) :
    arakelovFirstMin L ≤ ‖x‖ := by
  rw [arakelovFirstMin_def]
  refine csInf_le ⟨0, ?_⟩ ⟨x, ⟨hxL, hx0⟩, rfl⟩
  rintro _ ⟨y, _, rfl⟩
  exact norm_nonneg y

/-- **Sub-minimum vanishing**: if `0 ≤ R < arakelovFirstMin L`, `arakelovSmallBall L R = {0}`. -/
theorem arakelovSmallBall_eq_singleton_zero_of_lt_firstMin (L : Submodule ℤ E) {R : ℝ}
    (hR : 0 ≤ R) (hlt : R < arakelovFirstMin L) : arakelovSmallBall L R = {0} := by
  ext x
  rw [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ arakelovSmallBall_zero_mem L hR⟩
  obtain ⟨hxL, hxR⟩ := arakelovSmallBall_mem_iff.1 hx
  by_contra hx0
  linarith [arakelovFirstMin_le_norm hxL hx0]

/-- Whenever `0 ≤ R < arakelovFirstMin L`, `(arakelovSmallBall L R).ncard = 1`. -/
theorem arakelovSmallBall_ncard_eq_one_of_lt_firstMin (L : Submodule ℤ E) {R : ℝ}
    (hR : 0 ≤ R) (hlt : R < arakelovFirstMin L) : (arakelovSmallBall L R).ncard = 1 := by
  rw [arakelovSmallBall_eq_singleton_zero_of_lt_firstMin L hR hlt, Set.ncard_singleton]

end FirstMinBasic

section FirstMinRealSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Homothety scaling**: `arakelovFirstMin (c • L) = |c| * arakelovFirstMin L`. -/
theorem arakelovFirstMin_smul (c : ℝ) (L : Submodule ℤ E) :
    arakelovFirstMin (c • L) = |c| * arakelovFirstMin L := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, Submodule.zero_eq_bot, arakelovFirstMin_bot, abs_zero, zero_mul]
  · rw [arakelovFirstMin_def, arakelovFirstMin_def, ← smul_eq_mul,
      ← Real.sInf_smul_of_nonneg (abs_nonneg c)]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff,
      Submodule.mem_smul_pointwise_iff_exists, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨⟨x, hxL, rfl⟩, hcx0⟩, rfl⟩
      have hx0 : x ≠ 0 := fun h ↦ hcx0 (by rw [h, smul_zero])
      refine ⟨‖x‖, ⟨x, ⟨hxL, hx0⟩, rfl⟩, ?_⟩
      rw [norm_smul, Real.norm_eq_abs]
    · rintro ⟨_, ⟨x, ⟨hxL, hx0⟩, rfl⟩, rfl⟩
      refine ⟨c • x, ⟨⟨x, hxL, rfl⟩, smul_ne_zero hc hx0⟩, ?_⟩
      rw [norm_smul, Real.norm_eq_abs]

variable [FiniteDimensional ℝ E]

private lemma exists_mem_norm_eq_firstMin_of_ne_bot (L : Submodule ℤ E) [DiscreteTopology L]
    (hL : L ≠ ⊥) : ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ = arakelovFirstMin L := by
  obtain ⟨x₀, hx₀L, hx₀0, hmin⟩ := L.exists_norm_le_of_ne_bot hL
  refine ⟨x₀, hx₀L, hx₀0, le_antisymm ?_ (arakelovFirstMin_le_norm hx₀L hx₀0)⟩
  rw [arakelovFirstMin_def]
  refine le_csInf ⟨‖x₀‖, x₀, ⟨hx₀L, hx₀0⟩, rfl⟩ ?_
  rintro _ ⟨y, ⟨hyL, hy0⟩, rfl⟩
  exact hmin y hyL hy0

private lemma firstMin_pos_of_ne_bot (L : Submodule ℤ E) [DiscreteTopology L] (hL : L ≠ ⊥) :
    0 < arakelovFirstMin L := by
  obtain ⟨x, _, hx0, hnorm⟩ := exists_mem_norm_eq_firstMin_of_ne_bot L hL
  rw [← hnorm]
  exact norm_pos_iff.2 hx0

omit [FiniteDimensional ℝ E] in
private lemma ne_bot_of_isZLattice_of_finrank_pos (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hE : 0 < finrank ℝ E) : L ≠ ⊥ := by
  intro hbot
  have hspan : span ℝ (L : Set E) = ⊤ := IsZLattice.span_top
  rw [hbot, Submodule.bot_coe, Submodule.span_zero_singleton] at hspan
  have hdim : finrank ℝ E = 0 := by rw [← finrank_top ℝ E, ← hspan, finrank_bot]
  omega

/-- **Positivity of the first lattice minimum** when `0 < finrank ℝ E`. -/
theorem arakelovFirstMin_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hE : 0 < finrank ℝ E) : 0 < arakelovFirstMin L :=
  firstMin_pos_of_ne_bot L (ne_bot_of_isZLattice_of_finrank_pos L hE)

/-- **Attainment of the first lattice minimum** when `0 < finrank ℝ E`. -/
theorem blichfeldt_exists_mem_norm_eq_firstMin (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hE : 0 < finrank ℝ E) :
    ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ = arakelovFirstMin L :=
  exists_mem_norm_eq_firstMin_of_ne_bot L (ne_bot_of_isZLattice_of_finrank_pos L hE)

/-- For `0 ≤ R` and `0 < finrank ℝ E`, `ncard = 1 ↔ R < arakelovFirstMin L`. -/
theorem arakelovSmallBall_ncard_eq_one_iff (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hE : 0 < finrank ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    (arakelovSmallBall L R).ncard = 1 ↔ R < arakelovFirstMin L := by
  refine ⟨fun h1 ↦ ?_, arakelovSmallBall_ncard_eq_one_of_lt_firstMin L hR⟩
  by_contra hge
  obtain ⟨x, hxL, hx0, hnorm⟩ := blichfeldt_exists_mem_norm_eq_firstMin L hE
  have h3 : 3 ≤ (arakelovSmallBall L R).ncard :=
    blichfeldt_three_le_ncard_of_exists_nonzero L
      ⟨x, arakelovSmallBall_mem_iff.2 ⟨hxL, hnorm.le.trans (not_lt.1 hge)⟩, hx0⟩
  omega

/-- **Bridge to Minkowski successive minima**: `arakelovFirstMin L` equals the zeroth successive
minimum `successiveMin L (ConvexBody.closedBall 0 zero_le_one) ⟨0, hE⟩`. -/
theorem arakelovFirstMin_eq_successiveMin (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hE : 0 < finrank ℝ E) :
    arakelovFirstMin L =
      successiveMin L (ConvexBody.closedBall (0 : E) 1 zero_le_one) ⟨0, hE⟩ := by
  let B₁ : ConvexBody E := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hB₁_int : (0 : E) ∈ interior (B₁ : Set E) :=
    ConvexBody.mem_interior_closedBall_self 0 zero_lt_one
  obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMin L hB₁_int
  refine le_antisymm ?_ ?_
  · have hg : gauge (B₁ : Set E) (a ⟨0, hE⟩) = ‖a ⟨0, hE⟩‖ := by
      rw [ConvexBody.coe_closedBall, gauge_closedBall zero_le_one, div_one]
    have hnorm_a : ‖a ⟨0, hE⟩‖ = successiveMin L B₁ ⟨0, hE⟩ := by rw [← hg, (haL ⟨0, hE⟩).2]
    exact (arakelovFirstMin_le_norm (haL ⟨0, hE⟩).1 (ha.ne_zero ⟨0, hE⟩)).trans_eq hnorm_a
  · obtain ⟨x, hxL, hx0, hnorm⟩ := blichfeldt_exists_mem_norm_eq_firstMin L hE
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hxB₁ : x ∈ ‖x‖ • (B₁ : Set E) := by
      rw [← ConvexBody.gauge_le_iff_mem_smul hB₁_int hpos, ConvexBody.coe_closedBall,
        gauge_closedBall zero_le_one, div_one]
    rw [← hnorm]
    exact (successiveMin_zero_le_iff L hB₁_int hE hpos.le).2 ⟨x, hxL, hx0, hxB₁⟩

end FirstMinRealSpace

/-! ## Metric Ball Packing & Henk–Blichfeldt Doubling Bounds -/

section PackingAndDoubling

/-- **Pairwise disjointness of half-minimum open balls** centered at distinct `x, y ∈ L`. -/
theorem blichfeldt_disjoint_ball_half_firstMin {E : Type*} [NormedAddCommGroup E]
    (L : Submodule ℤ E) {x y : E} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    Disjoint (Metric.ball x (arakelovFirstMin L / 2))
      (Metric.ball y (arakelovFirstMin L / 2)) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [Metric.mem_ball] at hzx hzy
  have hmin : arakelovFirstMin L ≤ dist x y := by
    rw [dist_eq_norm]
    exact arakelovFirstMin_le_norm (L.sub_mem hx hy) (sub_ne_zero.2 hxy)
  linarith [dist_triangle x z y, dist_comm x z]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Blichfeldt–Minkowski metric packing bound** for a full discrete `ℤ`-lattice (`0 < n`). -/
theorem blichfeldtPacking_ncard_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hE : 0 < finrank ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    ((arakelovSmallBall L R).ncard : ℝ) ≤
      (1 + 2 * R / arakelovFirstMin L) ^ finrank ℝ E := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  set lam : ℝ := arakelovFirstMin L
  have hlam : 0 < lam := arakelovFirstMin_pos L hE
  set r : ℝ := lam / 2
  have hr : 0 < r := half_pos hlam
  have hRr : 0 < R + r := add_pos_of_nonneg_of_pos hR hr
  have hfin : (arakelovSmallBall L R).Finite := finite_arakelovSmallBall L R
  set s : Finset E := hfin.toFinset
  have hdisj : (s : Set E).PairwiseDisjoint (fun x ↦ Metric.ball x r) := fun x hx y hy hxy ↦
    blichfeldt_disjoint_ball_half_firstMin L
      (arakelovSmallBall_mem_iff.1 (hfin.mem_toFinset.1 hx)).1
      (arakelovSmallBall_mem_iff.1 (hfin.mem_toFinset.1 hy)).1 hxy
  have hunion : (⋃ x ∈ s, Metric.ball x r) ⊆ Metric.ball (0 : E) (R + r) := fun z hz ↦ by
    obtain ⟨x, hxs, hzx⟩ := Set.mem_iUnion₂.1 hz
    have hxR : ‖x‖ ≤ R := (arakelovSmallBall_mem_iff.1 (hfin.mem_toFinset.1 hxs)).2
    rw [Metric.mem_ball, dist_eq_norm] at hzx
    rw [Metric.mem_ball, dist_zero_right]
    linarith [norm_le_insert' z x]
  have hENN : (s.card : ENNReal) * μ (Metric.ball (0 : E) r) ≤
      μ (Metric.ball (0 : E) (R + r)) := by
    have hbi : μ (⋃ x ∈ s, Metric.ball x r) = ∑ x ∈ s, μ (Metric.ball x r) :=
      measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet
    calc (s.card : ENNReal) * μ (Metric.ball (0 : E) r)
        = ∑ _x ∈ s, μ (Metric.ball (0 : E) r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ s, μ (Metric.ball x r) :=
          Finset.sum_congr rfl fun x _ ↦ (Measure.addHaar_ball_center μ x r).symm
      _ = μ (⋃ x ∈ s, Metric.ball x r) := hbi.symm
      _ ≤ μ (Metric.ball (0 : E) (R + r)) := measure_mono hunion
  have hU_pos : 0 < μ (Metric.ball (0 : E) 1) :=
    Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hU_top : μ (Metric.ball (0 : E) 1) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  rw [Measure.addHaar_ball_of_pos μ 0 hr, Measure.addHaar_ball_of_pos μ 0 hRr, ← mul_assoc] at hENN
  have hcancel := (ENNReal.mul_le_mul_iff_left hU_pos.ne' hU_top).1 hENN
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcancel
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hdiv : (s.card : ℝ) ≤ ((R + r) / r) ^ finrank ℝ E := by
    rw [div_pow, le_div_iff₀ (pow_pos hr _)]
    exact hreal
  have hratio : (R + r) / r = 1 + 2 * R / lam := by
    have hlam_ne : lam ≠ 0 := hlam.ne'
    simp only [r]
    field_simp
    ring
  rwa [hratio] at hdiv

/-- **Henk–Blichfeldt small-ball doubling bound** for `C > 0` and `0 ≤ R`. -/
theorem blichfeldtDoubling_ncard_le (L : Submodule ℤ E) [DiscreteTopology L]
    {C R : ℝ} (hC : 0 < C) (hR : 0 ≤ R) :
    (arakelovSmallBall L (C * R)).ncard ≤
      (Nat.ceil (2 * C)) ^ finrank ℝ E * (arakelovSmallBall L R).ncard := by
  rcases hR.eq_or_lt with rfl | hRpos
  · rw [mul_zero, arakelovSmallBall_zero, Set.ncard_singleton, mul_one]
    exact one_le_pow₀ (Nat.ceil_pos.2 (by positivity))
  · let K : ConvexBody E := ConvexBody.closedBall (0 : E) R hRpos.le
    have hKs : ∀ x ∈ K, -x ∈ K := fun _ hx ↦ by
      simpa [K, ConvexBody.mem_closedBall, dist_zero_right] using hx
    have hsmul : C • (K : Set E) = Metric.closedBall (0 : E) (C * R) := by
      rw [ConvexBody.coe_closedBall]
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hC.ne']
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hC.le), inv_mul_le_iff₀ hC]
    have hdoub := ncard_smul_inter_le_of_convexBody L hKs hC
    rwa [hsmul, ConvexBody.coe_closedBall, ← arakelovSmallBall_def, ← arakelovSmallBall_def]
      at hdoub

end PackingAndDoubling

/-! ## Covolume-Based Blichfeldt–Minkowski Bounds & Minkowski Small-Section Existence -/

section CovolumeHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Homothety scaling of lattice covolume**: `covolume (c • L) μ = |c| ^ n * covolume L μ`. -/
theorem blichfeldt_covolume_smul (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] {c : ℝ} (hc : c ≠ 0) :
    covolume (c • L) μ = |c| ^ finrank ℝ E * covolume L μ := by
  let u : ℝˣ := Units.mk0 c⁻¹ (inv_ne_zero hc)
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft u
  have hcomap : c • L = ZLattice.comap ℝ L A.toLinearMap := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists, ZLattice.mem_comap]
    change (∃ y ∈ L, c • y = x) ↔ c⁻¹ • x ∈ L
    exact ⟨fun ⟨y, hyL, hyx⟩ ↦ by rwa [← hyx, inv_smul_smul₀ hc],
      fun hx ↦ ⟨c⁻¹ • x, hx, smul_inv_smul₀ hc x⟩⟩
  have hA : A.toLinearMap = c⁻¹ • LinearMap.id := LinearMap.ext fun _ ↦ rfl
  have hdet : A.toLinearMap.det = c⁻¹ ^ finrank ℝ E := by
    rw [hA, LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [hcomap, covolume_comap_continuousLinearEquiv L A μ, hdet, inv_pow, abs_inv, inv_inv, abs_pow]

omit [BorelSpace E] in
private lemma unitClosedBall_measureReal_pos (μ : Measure E) [μ.IsAddHaarMeasure] :
    0 < μ.real (Metric.closedBall (0 : E) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne'
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne

/-- **Minkowski's first theorem in polynomial ball-covolume form**. -/
theorem blichfeldtMinkowski_firstMin_pow_mul_measureReal_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    (hE : 0 < finrank ℝ E) :
    arakelovFirstMin L ^ finrank ℝ E * μ.real (Metric.closedBall (0 : E) 1) ≤
      2 ^ finrank ℝ E * covolume L μ := by
  let B₁ : ConvexBody E := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hKs : ∀ x ∈ B₁, -x ∈ B₁ := fun _ hx ↦ ConvexBody.neg_mem_closedBall zero_le_one hx
  rw [arakelovFirstMin_eq_successiveMin L hE]
  simpa only [B₁, ConvexBody.coe_closedBall] using
    successiveMin_pow_mul_measureReal_le_two_pow_mul_covolume L μ hKs hE

/-- **Minkowski's first theorem in root form**:
`arakelovFirstMin L ≤ 2 * (covolume L μ / μ.real (Metric.closedBall 0 1)) ^ (1 / n)`. -/
theorem blichfeldtMinkowski_firstMin_le_covolume_rpow (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    (hE : 0 < finrank ℝ E) :
    arakelovFirstMin L ≤
      2 * (covolume L μ / μ.real (Metric.closedBall (0 : E) 1)) ^ (1 / (finrank ℝ E : ℝ)) := by
  set n : ℕ := finrank ℝ E
  set V₁ : ℝ := μ.real (Metric.closedBall (0 : E) 1)
  have hV₁ : 0 < V₁ := unitClosedBall_measureReal_pos μ
  have hcov : 0 ≤ covolume L μ := (covolume_pos L μ).le
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hE.ne'
  have hpow_le : arakelovFirstMin L ^ n ≤ 2 ^ n * (covolume L μ / V₁) := by
    rw [← mul_div_assoc, le_div_iff₀ hV₁]
    exact blichfeldtMinkowski_firstMin_pow_mul_measureReal_le L μ hE
  have hrhs_pow : (2 * (covolume L μ / V₁) ^ (1 / (n : ℝ))) ^ n =
      2 ^ n * (covolume L μ / V₁) := by
    rw [mul_pow, ← Real.rpow_natCast ((covolume L μ / V₁) ^ (1 / (n : ℝ))) n,
      ← Real.rpow_mul (div_nonneg hcov hV₁.le), one_div_mul_cancel hn_ne, Real.rpow_one]
  refine le_of_pow_le_pow_left₀ hE.ne' (by positivity) ?_
  rwa [hrhs_pow]

/-- **Covolume-based Blichfeldt–Minkowski small-ball upper bound** via `arakelovFirstMin` and
`covolume`. -/
theorem blichfeldtCovolume_ncard_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] (hE : 0 < finrank ℝ E)
    {R : ℝ} (hR : 0 < R) :
    ((arakelovSmallBall L R).ncard : ℝ) ≤
      (2 * (1 + (finrank ℝ E : ℝ) ^ 2)) ^ finrank ℝ E *
        max ((max 1 (R / arakelovFirstMin L)) ^ (finrank ℝ E - 1))
          ((finrank ℝ E).factorial * μ.real (Metric.closedBall (0 : E) 1) * R ^ finrank ℝ E /
            (2 ^ finrank ℝ E * covolume L μ)) := by
  classical
  have hhenk := (ncard_inter_closedBall_bounds L hR).2
  rw [← arakelovSmallBall_def] at hhenk
  refine hhenk.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set n : ℕ := finrank ℝ E
  let B₁ : ConvexBody E := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hB₁_int : (0 : E) ∈ interior (B₁ : Set E) :=
    ConvexBody.mem_interior_closedBall_self 0 zero_lt_one
  have hB₁_symm : ∀ x ∈ B₁, -x ∈ B₁ := fun _ hx ↦ ConvexBody.neg_mem_closedBall zero_le_one hx
  have hmono := monotone_successiveMin L hB₁_int
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hE zero_lt_one⟩
  by_cases hlast : successiveMin L B₁ ilast ≤ R
  · refine le_trans ?_ (le_max_right _ _)
    have hall : ∀ i : Fin n, max 1 (R / successiveMin L B₁ i) = R / successiveMin L B₁ i :=
      fun i ↦ max_eq_right ((one_le_div (successiveMin_pos L hB₁_int i)).2
        ((hmono (Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt i.isLt))).trans hlast))
    have hprod_eq : ∏ i : Fin n, max 1 (R / successiveMin L B₁ i) =
        R ^ n / ∏ i : Fin n, successiveMin L B₁ i := by
      rw [Finset.prod_congr rfl fun i _ ↦ hall i, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq]
    have hprod_pos : 0 < ∏ i : Fin n, successiveMin L B₁ i :=
      Finset.prod_pos fun i _ ↦ successiveMin_pos L hB₁_int i
    have hcov_pos : 0 < covolume L μ := covolume_pos L μ
    have hmink2 := two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measureReal
      L μ hB₁_int hB₁_symm
    rw [ConvexBody.coe_closedBall] at hmink2
    rw [div_le_div_iff₀ hprod_pos (by positivity)]
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
    have hmink2' : 2 ^ n * covolume L μ ≤
        (n.factorial : ℝ) * ((∏ i : Fin n, successiveMin L B₁ i) *
          μ.real (Metric.closedBall (0 : E) 1)) := by
      calc 2 ^ n * covolume L μ
          = (n.factorial : ℝ) * (2 ^ n / (n.factorial : ℝ) * covolume L μ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hmink2 hfac_pos.le
    calc R ^ n * (2 ^ n * covolume L μ)
        ≤ R ^ n * ((n.factorial : ℝ) * ((∏ i : Fin n, successiveMin L B₁ i) *
            μ.real (Metric.closedBall (0 : E) 1))) :=
          mul_le_mul_of_nonneg_left hmink2' (by positivity)
      _ = (n.factorial : ℝ) * μ.real (Metric.closedBall (0 : E) 1) * R ^ n *
            ∏ i : Fin n, successiveMin L B₁ i := by ring
  · refine le_trans ?_ (le_max_left _ _)
    have hmax_last : max 1 (R / successiveMin L B₁ ilast) = 1 :=
      max_eq_left ((div_le_one (successiveMin_pos L hB₁_int ilast)).2 (not_le.1 hlast).le)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ilast), hmax_last, one_mul]
    have h0_eq : arakelovFirstMin L = successiveMin L B₁ ⟨0, hE⟩ :=
      arakelovFirstMin_eq_successiveMin L hE
    have hterm_le : ∀ i ∈ Finset.univ.erase ilast,
        max 1 (R / successiveMin L B₁ i) ≤ max 1 (R / arakelovFirstMin L) := fun i _ ↦ by
      refine max_le_max_left 1 (h0_eq ▸ div_le_div_of_nonneg_left hR.le
        (successiveMin_pos L hB₁_int ⟨0, hE⟩) (hmono (Fin.mk_le_mk.2 (Nat.zero_le _))))
    calc ∏ i ∈ Finset.univ.erase ilast, max 1 (R / successiveMin L B₁ i)
        ≤ ∏ _i ∈ Finset.univ.erase ilast, max 1 (R / arakelovFirstMin L) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (le_max_left _ _)) hterm_le
      _ = (max 1 (R / arakelovFirstMin L)) ^ (n - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ ilast),
            Finset.card_univ, Fintype.card_fin]

/-- **Blichfeldt's multiplicity lower bound** on `(arakelovSmallBall L R).ncard` for `0 ≤ R`. -/
theorem blichfeldt_measureReal_le_two_pow_covolume_mul_ncard (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {R : ℝ} (hR : 0 ≤ R) :
    μ.real (Metric.closedBall (0 : E) R) ≤
      2 ^ finrank ℝ E * covolume L μ * ((arakelovSmallBall L R).ncard : ℝ) := by
  classical
  have : MeasurableVAdd L E := (inferInstance : MeasurableVAdd L.toAddSubgroup E)
  have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  let b := Module.Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ L
  let F : Set E := ZSpan.fundamentalDomain B
  have hfund : IsAddFundamentalDomain L F μ := ZLattice.isAddFundamentalDomain b μ
  have hF_top : μ F ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded B).measure_lt_top.ne
  let t : Set E := Metric.closedBall (0 : E) (R / 2)
  have ht_meas : MeasurableSet t := measurableSet_closedBall
  let oneFn : E → ENNReal := fun _ ↦ 1
  have hpointwise : ∀ x : E,
      (∑' g : L, (g +ᵥ t).indicator oneFn x) ≤ ((arakelovSmallBall L R).ncard : ENNReal) := by
    intro x
    let Gx : Set L := {g : L | x ∈ g +ᵥ t}
    have hGx_fin : Gx.Finite := by
      have himg_fin : ((L : Set E) ∩ Metric.closedBall x (R / 2)).Finite := by
        rw [Set.inter_comm]
        exact AddSubgroup.finite_inter L.toAddSubgroup Metric.isBounded_closedBall
      refine Set.Finite.of_finite_image (himg_fin.subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨g, ⟨y, hy, hyx⟩, rfl⟩
      change (g : E) + y = x at hyx
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      refine ⟨g.2, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hgy : (g : E) - x = -y := by
        rw [← hyx]
        abel
      rwa [hgy, norm_neg]
    set sx : Finset L := hGx_fin.toFinset
    have htsum : (∑' g : L, (g +ᵥ t).indicator oneFn x) = (sx.card : ENNReal) := by
      rw [tsum_eq_sum]
      · trans (∑ _g ∈ sx, (1 : ENNReal))
        · exact Finset.sum_congr rfl fun g hg ↦
            Set.indicator_of_mem (show x ∈ g +ᵥ t from hGx_fin.mem_toFinset.1 hg) oneFn
        · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      · intro g hg
        have hnmem : x ∉ g +ᵥ t := fun hm ↦ hg (hGx_fin.mem_toFinset.2 hm)
        exact Set.indicator_of_notMem hnmem oneFn
    rw [htsum]
    exact_mod_cast (by
      rcases sx.eq_empty_or_nonempty with he | ⟨g₀, hg₀⟩
      · simp [he]
      · obtain ⟨y₀, hy₀, hy₀_eq⟩ := hGx_fin.mem_toFinset.1 hg₀
        change (g₀ : E) + y₀ = x at hy₀_eq
        rw [Metric.mem_closedBall, dist_zero_right] at hy₀
        have hinj : Set.InjOn (fun g : L ↦ (g₀ : E) - (g : E)) (sx : Set L) := fun g₁ _ g₂ _ h12 ↦
          Subtype.ext (by simpa only [neg_sub, sub_left_inj] using congrArg Neg.neg h12)
        have himg_sub : (fun g : L ↦ (g₀ : E) - (g : E)) '' (sx : Set L) ⊆
            arakelovSmallBall L R := by
          rintro _ ⟨g, hgs, rfl⟩
          obtain ⟨y, hy, hy_eq⟩ := hGx_fin.mem_toFinset.1 hgs
          change (g : E) + y = x at hy_eq
          rw [Metric.mem_closedBall, dist_zero_right] at hy
          refine arakelovSmallBall_mem_iff.2 ⟨L.sub_mem g₀.2 g.2, ?_⟩
          dsimp only
          have h1 : (g₀ : E) + y₀ = (g : E) + y := hy₀_eq.trans hy_eq.symm
          have hdiff : (g₀ : E) - (g : E) = y - y₀ := by
            calc (g₀ : E) - (g : E) = ((g₀ : E) + y₀) - (g : E) - y₀ := by abel
              _ = ((g : E) + y) - (g : E) - y₀ := by rw [h1]
              _ = y - y₀ := by abel
          rw [hdiff]
          linarith [norm_sub_le y y₀]
        calc sx.card = (sx : Set L).ncard := (Set.ncard_coe_finset sx).symm
          _ = ((fun g : L ↦ (g₀ : E) - (g : E)) '' (sx : Set L)).ncard := hinj.ncard_image.symm
          _ ≤ (arakelovSmallBall L R).ncard :=
              Set.ncard_le_ncard himg_sub (finite_arakelovSmallBall L R) :
      sx.card ≤ (arakelovSmallBall L R).ncard)
  have hmeas_ind : ∀ g : L, AEMeasurable ((g +ᵥ t).indicator oneFn) (μ.restrict F) :=
    fun g ↦ (measurable_const.indicator (ht_meas.const_vadd g)).aemeasurable
  have ht_le : μ t ≤ ((arakelovSmallBall L R).ncard : ENNReal) * μ F := by
    calc μ t = ∑' g : L, μ ((g +ᵥ t) ∩ F) := hfund.measure_eq_tsum t
      _ = ∑' g : L, ∫⁻ x in F, (g +ᵥ t).indicator oneFn x ∂μ :=
          tsum_congr fun g ↦ by
            rw [lintegral_indicator (ht_meas.const_vadd g), setLIntegral_const, one_mul,
              Measure.restrict_apply (ht_meas.const_vadd g)]
      _ = ∫⁻ x in F, (∑' g : L, (g +ᵥ t).indicator oneFn x) ∂μ := (lintegral_tsum hmeas_ind).symm
      _ ≤ ∫⁻ _x in F, ((arakelovSmallBall L R).ncard : ENNReal) ∂μ := lintegral_mono hpointwise
      _ = ((arakelovSmallBall L R).ncard : ENNReal) * μ F := setLIntegral_const F _
  have hR_eq : Metric.closedBall (0 : E) R = Metric.closedBall (0 : E) (2 * (R / 2)) :=
    congrArg (Metric.closedBall 0) (by ring)
  have hR_le : μ (Metric.closedBall (0 : E) R) ≤
      ENNReal.ofReal (2 ^ finrank ℝ E) * (((arakelovSmallBall L R).ncard : ENNReal) * μ F) := by
    rw [hR_eq, Measure.addHaar_closedBall_mul μ 0 zero_le_two (div_nonneg hR zero_le_two)]
    exact mul_le_mul_of_nonneg_left ht_le zero_le
  have hrhs_top :
      ENNReal.ofReal (2 ^ finrank ℝ E) * (((arakelovSmallBall L R).ncard : ENNReal) * μ F) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hF_top)
  have hreal := ENNReal.toReal_mono hrhs_top hR_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def,
    ← covolume_eq_measure_fundamentalDomain L μ hfund] at hreal
  linarith

/-- Divided form of Blichfeldt's multiplicity lower bound for `0 ≤ R`. -/
theorem blichfeldt_measureReal_div_two_pow_covolume_le_ncard (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {R : ℝ} (hR : 0 ≤ R) :
    μ.real (Metric.closedBall (0 : E) R) / (2 ^ finrank ℝ E * covolume L μ) ≤
      ((arakelovSmallBall L R).ncard : ℝ) := by
  rw [div_le_iff₀ (mul_pos (by positivity) (covolume_pos L μ))]
  linarith [blichfeldt_measureReal_le_two_pow_covolume_mul_ncard L μ hR]

/-- **Compact Minkowski small-section existence** (`≤` threshold): if `0 < finrank ℝ E`, `0 ≤ R`,
and `2 ^ finrank ℝ E * covolume L μ ≤ μ.real (Metric.closedBall 0 R)`, there exists
`x ∈ arakelovSmallBall L R` with `x ≠ 0` and `-x ≠ x`. -/
theorem blichfeldtMinkowski_exists_nonzero_of_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    (hE : 0 < finrank ℝ E) {R : ℝ} (hR : 0 ≤ R)
    (hvol : 2 ^ finrank ℝ E * covolume L μ ≤ μ.real (Metric.closedBall (0 : E) R)) :
    ∃ x ∈ arakelovSmallBall L R, x ≠ 0 ∧ -x ≠ x := by
  have hV₁ : 0 < μ.real (Metric.closedBall (0 : E) 1) := unitClosedBall_measureReal_pos μ
  have hpow : arakelovFirstMin L ^ finrank ℝ E * μ.real (Metric.closedBall (0 : E) 1) ≤
      R ^ finrank ℝ E * μ.real (Metric.closedBall (0 : E) 1) := by
    calc arakelovFirstMin L ^ finrank ℝ E * μ.real (Metric.closedBall (0 : E) 1)
        ≤ 2 ^ finrank ℝ E * covolume L μ :=
          blichfeldtMinkowski_firstMin_pow_mul_measureReal_le L μ hE
      _ ≤ μ.real (Metric.closedBall (0 : E) R) := hvol
      _ = R ^ finrank ℝ E * μ.real (Metric.closedBall (0 : E) 1) :=
          Measure.addHaar_real_closedBall' μ 0 hR
  have hle : arakelovFirstMin L ≤ R :=
    le_of_pow_le_pow_left₀ hE.ne' hR ((mul_le_mul_iff_left₀ hV₁).1 hpow)
  obtain ⟨x, hxL, hx0, hnorm⟩ := blichfeldt_exists_mem_norm_eq_firstMin L hE
  exact ⟨x, arakelovSmallBall_mem_iff.2 ⟨hxL, hnorm.le.trans hle⟩, hx0,
    neg_ne_self_of_ne_zero hx0⟩

end CovolumeHaar

section MinkowskiVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Minkowski Small-Section Existence Theorem**: whenever `0 < finrank ℝ E` and
`2 ^ finrank ℝ E * covolume L volume < (volume (Metric.closedBall 0 R)).toReal`, there exists
`x ∈ arakelovSmallBall L R` with `x ≠ 0` and `-x ≠ x`. -/
theorem blichfeldtMinkowski_exists_nonzero (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hE : 0 < finrank ℝ E) {R : ℝ}
    (hvol : 2 ^ finrank ℝ E * covolume L volume <
      (volume (Metric.closedBall (0 : E) R)).toReal) :
    ∃ x ∈ arakelovSmallBall L R, x ≠ 0 ∧ -x ≠ x := by
  have hR : 0 ≤ R := by
    by_contra hneg
    rw [Metric.closedBall_eq_empty.2 (not_le.1 hneg), measure_empty, ENNReal.toReal_zero] at hvol
    linarith [mul_pos (by positivity : (0 : ℝ) < 2 ^ finrank ℝ E) (covolume_pos L volume)]
  exact blichfeldtMinkowski_exists_nonzero_of_le L volume hE hR (by
    rw [measureReal_def]
    exact hvol.le)

/-- **Minkowski Small-Section Cardinality Theorem**: whenever `0 < finrank ℝ E` and
`2 ^ finrank ℝ E * covolume L volume < (volume (Metric.closedBall 0 R)).toReal`,
`3 ≤ (arakelovSmallBall L R).ncard`. -/
theorem blichfeldtMinkowski_three_le_ncard (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hE : 0 < finrank ℝ E) {R : ℝ}
    (hvol : 2 ^ finrank ℝ E * covolume L volume <
      (volume (Metric.closedBall (0 : E) R)).toReal) :
    3 ≤ (arakelovSmallBall L R).ncard := by
  obtain ⟨x, hx, hx0, _⟩ := blichfeldtMinkowski_exists_nonzero L hE hvol
  exact blichfeldt_three_le_ncard_of_exists_nonzero L ⟨x, hx, hx0⟩

end MinkowskiVolume

/-! ## Concrete Witnesses on `ℤ` and `EuclideanSpace ℝ (Fin n)` & Sharpness Counterexample -/

section ConcreteWitnesses

/-- Positive witness on `ℤ`: `(arakelovSmallBall ⊤ 1).ncard = 3` (`{-1, 0, 1}`). -/
theorem blichfeldt_ncard_int_top_one :
    (arakelovSmallBall (⊤ : Submodule ℤ ℤ) 1).ncard = 3 := by
  have heq : arakelovSmallBall (⊤ : Submodule ℤ ℤ) 1 = {-1, 0, 1} := by
    ext m
    rw [arakelovSmallBall_mem_iff, Int.norm_eq_abs]
    simp only [Submodule.mem_top, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hm ↦ ?_, ?_⟩
    · have hb : -1 ≤ m ∧ m ≤ 1 := abs_le.1 (by exact_mod_cast hm)
      omega
    · rintro (rfl | rfl | rfl)
      · norm_num
      · norm_num
      · norm_num
  rw [heq, Set.ncard_insert_of_notMem (by norm_num),
    Set.ncard_insert_of_notMem (by norm_num), Set.ncard_singleton]

/-- Sharpness counterexample on `ℤ`: `(arakelovSmallBall ((2 : ℤ) • ⊤) 1).ncard = 1` (`{0}`). -/
theorem blichfeldt_ncard_int_two_smul_top_one :
    (arakelovSmallBall ((2 : ℤ) • (⊤ : Submodule ℤ ℤ)) 1).ncard = 1 := by
  have heq : arakelovSmallBall ((2 : ℤ) • (⊤ : Submodule ℤ ℤ)) 1 = {0} := by
    ext m
    rw [arakelovSmallBall_mem_iff, Submodule.mem_smul_pointwise_iff_exists, Int.norm_eq_abs,
      Set.mem_singleton_iff]
    refine ⟨?_, fun hm ↦ hm ▸ ⟨⟨0, Submodule.mem_top, by simp⟩, by norm_num⟩⟩
    rintro ⟨⟨k, _, hk⟩, hm⟩
    change 2 * k = m at hk
    have hb : -1 ≤ m ∧ m ≤ 1 := abs_le.1 (by exact_mod_cast hm)
    omega
  rw [heq, Set.ncard_singleton]

/-- **Standard Euclidean integer lattice** `ℤ^n ⊆ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def blichfeldtStdLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

/-- Definitional unfolding of `ZLattice.blichfeldtStdLattice`. -/
theorem blichfeldtStdLattice_def (n : ℕ) :
    blichfeldtStdLattice n =
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) := rfl

private lemma discreteTopology_blichfeldtStdLattice (n : ℕ) :
    DiscreteTopology (blichfeldtStdLattice n) := by
  rw [blichfeldtStdLattice_def]
  infer_instance

private lemma isZLattice_blichfeldtStdLattice (n : ℕ)
    [DiscreteTopology (blichfeldtStdLattice n)] :
    IsZLattice ℝ (blichfeldtStdLattice n) :=
  ⟨by rw [blichfeldtStdLattice_def]
      exact ZSpan.span_top (EuclideanSpace.basisFun (Fin n) ℝ).toBasis⟩

private lemma mem_blichfeldtStdLattice_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ blichfeldtStdLattice n ↔ ∀ i : Fin n, ∃ z : ℤ, (z : ℝ) = x i := by
  rw [blichfeldtStdLattice_def]
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine (b.mem_span_iff_repr_mem ℤ x).trans (forall_congr' fun i ↦ ?_)
  have hrepr : b.repr x i = x i := by simp [b]
  rw [hrepr, Set.mem_range]
  rfl

/-- `blichfeldtStdLattice n` has unit covolume in every dimension `n : ℕ`. -/
theorem blichfeldt_covolume_stdLattice (n : ℕ) :
    covolume (blichfeldtStdLattice n) volume = 1 := by
  have : DiscreteTopology (blichfeldtStdLattice n) := discreteTopology_blichfeldtStdLattice n
  have : IsZLattice ℝ (blichfeldtStdLattice n) := isZLattice_blichfeldtStdLattice n
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  have hfund : IsAddFundamentalDomain (blichfeldtStdLattice n)
      (ZSpan.fundamentalDomain o.toBasis) volume := by
    rw [blichfeldtStdLattice_def]
    exact ZSpan.isAddFundamentalDomain o.toBasis volume
  rw [covolume_eq_measure_fundamentalDomain _ volume hfund, o.volume_real_fundamentalDomain]

/-- For `0 < n`, `arakelovFirstMin (blichfeldtStdLattice n) = 1`. -/
theorem blichfeldt_firstMin_stdLattice {n : ℕ} (hn : 0 < n) :
    arakelovFirstMin (blichfeldtStdLattice n) = 1 := by
  let e0 : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.basisFun (Fin n) ℝ) ⟨0, hn⟩
  have he0_mem : e0 ∈ blichfeldtStdLattice n := by
    rw [blichfeldtStdLattice_def]
    exact subset_span ⟨⟨0, hn⟩, rfl⟩
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩
  have he0_ne : e0 ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at he0_norm
    norm_num at he0_norm
  refine le_antisymm ((arakelovFirstMin_le_norm he0_mem he0_ne).trans_eq he0_norm) ?_
  rw [arakelovFirstMin_def]
  refine le_csInf ⟨‖e0‖, e0, ⟨he0_mem, he0_ne⟩, rfl⟩ ?_
  rintro _ ⟨x, ⟨hxL, hx0⟩, rfl⟩
  have hex_i : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx0 (PiLp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex_i
  obtain ⟨z₀, hz₀⟩ := mem_blichfeldtStdLattice_iff.1 hxL i₀
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hi₀ (by rw [← hz₀, h, Int.cast_zero])
  have h1_le_sq : (1 : ℝ) ≤ ‖x i₀‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, ← hz₀]
    exact_mod_cast (by nlinarith [Int.one_le_abs hz₀_ne, sq_abs z₀] : (1 : ℤ) ≤ z₀ ^ 2)
  rw [EuclideanSpace.norm_eq]
  exact Real.one_le_sqrt.2 (h1_le_sq.trans
    (Finset.single_le_sum (f := fun i : Fin n ↦ ‖x i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)))

/-- **Exact Euclidean unit-ball count on `ℤ^n`**: `ncard = 2 * n + 1` at radius `1`. -/
theorem blichfeldt_ncard_stdLattice_one (n : ℕ) :
    (arakelovSmallBall (blichfeldtStdLattice n) 1).ncard = 2 * n + 1 := by
  classical
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  let f : Unit ⊕ (Fin n × Bool) → EuclideanSpace ℝ (Fin n) := fun u ↦
    match u with | Sum.inl () => 0 | Sum.inr (i, b) => if b then o i else -o i
  have ho_apply : ∀ i j : Fin n, (o i) j = if i = j then 1 else 0 := fun i j ↦ by
    simp [o, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
  have hf_inr : ∀ (i j : Fin n) (b : Bool),
      f (Sum.inr (i, b)) j = if i = j then (if b then (1 : ℝ) else -1) else 0 := fun i j b ↦ by
    cases b
    · by_cases hij : i = j
      · subst hij
        simp [f, ho_apply]
      · simp [f, ho_apply, hij]
    · simp [f, ho_apply]
  have hf_inj : Function.Injective f := by
    rintro (⟨⟩ | ⟨i₁, b₁⟩) (⟨⟩ | ⟨i₂, b₂⟩) h12
    · rfl
    · exfalso
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₂) h12
      cases b₂
      · simp [f, ho_apply] at hi
      · simp [f, ho_apply] at hi
    · exfalso
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₁) h12
      cases b₁
      · simp [f, ho_apply] at hi
      · simp [f, ho_apply] at hi
    · by_cases hij : i₁ = i₂
      · subst hij
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₁) h12
        cases b₁
        · cases b₂
          · rfl
          · linarith [show (-1 : ℝ) = 1 by simpa [hf_inr] using hi]
        · cases b₂
          · linarith [show (1 : ℝ) = -1 by simpa [hf_inr] using hi]
          · rfl
      · exfalso
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₁) h12
        cases b₁
        · simp [hf_inr, Ne.symm hij] at hi
        · simp [hf_inr, Ne.symm hij] at hi
  have himg : f '' Set.univ = arakelovSmallBall (blichfeldtStdLattice n) 1 := by
    ext x
    rw [Set.mem_image, arakelovSmallBall_mem_iff]
    constructor
    · rintro ⟨⟨⟩ | ⟨i, b⟩, _, rfl⟩
      · exact ⟨(blichfeldtStdLattice n).zero_mem, by simp [f]⟩
      · have ho_mem : o i ∈ blichfeldtStdLattice n := by
          rw [blichfeldtStdLattice_def]
          exact subset_span ⟨i, rfl⟩
        have ho_norm : ‖o i‖ = 1 := o.orthonormal.1 i
        cases b
        · exact ⟨(blichfeldtStdLattice n).neg_mem ho_mem, by simp [f, ho_norm]⟩
        · exact ⟨ho_mem, by simp [f, ho_norm]⟩
    · rintro ⟨hxL, hxnorm⟩
      choose z hz using mem_blichfeldtStdLattice_iff.1 hxL
      have hsum_le : ∑ i : Fin n, z i ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_eq] at hxnorm
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hxnorm
        rw [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_one] at hsq
        have hcast : ((∑ i : Fin n, z i ^ 2 : ℤ) : ℝ) = ∑ i : Fin n, ‖x i‖ ^ 2 := by
          push_cast
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, hz i]
        exact_mod_cast (hcast.trans_le hsq)
      by_cases hall0 : ∀ i : Fin n, z i = 0
      · exact ⟨Sum.inl (), Set.mem_univ _, PiLp.ext fun i ↦ by simp [f, ← hz i, hall0 i]⟩
      · push Not at hall0
        obtain ⟨i₀, hi₀⟩ := hall0
        have hi₀_sq : 1 ≤ z i₀ ^ 2 := by nlinarith [Int.one_le_abs hi₀, sq_abs (z i₀)]
        have hother_zero : ∀ j : Fin n, j ≠ i₀ → z j = 0 := fun j hj ↦ by
          by_contra hj0
          have hj_sq : 1 ≤ z j ^ 2 := by nlinarith [Int.one_le_abs hj0, sq_abs (z j)]
          have hsum2 : ∑ i ∈ ({i₀, j} : Finset (Fin n)), z i ^ 2 = z i₀ ^ 2 + z j ^ 2 :=
            Finset.sum_pair hj.symm
          have hpair : z i₀ ^ 2 + z j ^ 2 ≤ ∑ i : Fin n, z i ^ 2 :=
            hsum2 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ sq_nonneg _
          omega
        have hi₀_val : z i₀ = 1 ∨ z i₀ = -1 := sq_eq_one_iff.1 (le_antisymm
          ((Finset.single_le_sum (f := fun i : Fin n ↦ z i ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)).trans hsum_le) hi₀_sq)
        rcases hi₀_val with h1 | hm1
        · refine ⟨Sum.inr (i₀, true), Set.mem_univ _, PiLp.ext fun j ↦ ?_⟩
          by_cases hj : j = i₀
          · subst hj
            simp [hf_inr, ← hz j, h1]
          · simp [hf_inr, Ne.symm hj, ← hz j, hother_zero j hj]
        · refine ⟨Sum.inr (i₀, false), Set.mem_univ _, PiLp.ext fun j ↦ ?_⟩
          by_cases hj : j = i₀
          · subst hj
            simp [hf_inr, ← hz j, hm1]
          · simp [hf_inr, Ne.symm hj, ← hz j, hother_zero j hj]
  rw [← himg, hf_inj.injOn.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Dimension-`1` specialization: `(arakelovSmallBall (blichfeldtStdLattice 1) 1).ncard = 3`. -/
theorem blichfeldt_ncard_stdLattice_dim_one :
    (arakelovSmallBall (blichfeldtStdLattice 1) 1).ncard = 3 :=
  blichfeldt_ncard_stdLattice_one 1

/-- **Failure of Minkowski's covolume inequality on `2 • ℤ` in `ℝ¹` at `R = 1`**. -/
theorem blichfeldt_not_minkowski_cond_two_smul_stdLattice_dim_one :
    ¬ (2 ^ finrank ℝ (EuclideanSpace ℝ (Fin 1)) *
        covolume ((2 : ℝ) • blichfeldtStdLattice 1) volume <
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).toReal) := by
  have : DiscreteTopology (blichfeldtStdLattice 1) := discreteTopology_blichfeldtStdLattice 1
  have : IsZLattice ℝ (blichfeldtStdLattice 1) := isZLattice_blichfeldtStdLattice 1
  rw [blichfeldt_covolume_smul (blichfeldtStdLattice 1) volume two_ne_zero,
    blichfeldt_covolume_stdLattice 1, finrank_euclideanSpace_fin]
  have hpre := (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage
    (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
    measurableSet_closedBall.nullMeasurableSet
  have hbox : WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 =
      Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le, Set.mem_pi,
      Set.mem_univ, Set.mem_Icc, forall_const]
    exact (Fin.forall_fin_one (p := fun i : Fin 1 ↦ -1 ≤ x i ∧ x i ≤ 1)).symm
  have hvol2 : (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).toReal = 2 := by
    rw [← hpre, hbox, MeasureTheory.volume_pi, Measure.pi_pi]
    norm_num [Real.volume_Icc]
  norm_num [hvol2]

/-- **Euclidean sharpness counterexample**: `ncard = 1` on `(2 : ℝ) • blichfeldtStdLattice n`. -/
theorem blichfeldt_ncard_two_smul_stdLattice_one (n : ℕ) :
    (arakelovSmallBall ((2 : ℝ) • blichfeldtStdLattice n) 1).ncard = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsingle : arakelovSmallBall ((2 : ℝ) • blichfeldtStdLattice 0) 1 = {0} :=
      Set.ext fun x ↦ ⟨fun _ ↦ Subsingleton.elim x 0,
        fun _ ↦ Subsingleton.elim 0 x ▸ arakelovSmallBall_zero_mem _ zero_le_one⟩
    rw [hsingle, Set.ncard_singleton]
  · have hmin2 : arakelovFirstMin ((2 : ℝ) • blichfeldtStdLattice n) = 2 := by
      norm_num [arakelovFirstMin_smul, blichfeldt_firstMin_stdLattice hn]
    exact arakelovSmallBall_ncard_eq_one_of_lt_firstMin _ zero_le_one (by linarith)

end ConcreteWitnesses

end ZLattice
