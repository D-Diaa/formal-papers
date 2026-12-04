module

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.Examples
public import PaperLib.Probability.Percolation.PhaseDichotomy
public import PaperLib.Probability.Percolation.TreeQuasiIndep

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Critical Bond Percolation Probability on Locally Finite Rooted Trees

Establishes Lyons' theorem equating the Bernoulli bond percolation critical probability
`SimpleGraph.bondCritProb` on any locally finite infinite rooted tree `(G, o)` to the reciprocal
of its exponential branching number `SimpleGraph.IsTree.branchingNumber`:
1. Subcritical extinction (`SimpleGraph.IsTree.bondTheta_eq_zero_of_lt_inv_branchingNumber`) via
   cutset sums below `1` excluding the root and Lyons' quasi-independent extinction criterion.
2. Supercritical survival (`SimpleGraph.IsTree.bondTheta_pos_of_inv_branchingNumber_lt`) via
   strictly larger `β`-flows, geometric potential bounds along `ancestorFinset`, and Lyons'
   adapted-resistance finite-energy criterion.
3. Exact critical parameter (`SimpleGraph.IsTree.bondCritProb_eq_inv_branchingNumber`),
   specializations to `homogeneousTree` (`1 / d`) and `regularTreeGraph` (`1 / (d - 1)`), and
   sharpness witnesses showing finite trees fail `1 / br` while positive survival fails below it.

## Main declarations

- `SimpleGraph.IsTree.bondTheta_eq_zero_of_lt_inv_branchingNumber`: subcritical extinction below
  `(hG.branchingNumber o)⁻¹`.
- `SimpleGraph.IsTree.bondTheta_pos_of_inv_branchingNumber_lt`: supercritical survival above
  `(hG.branchingNumber o)⁻¹` on infinite trees.
- `SimpleGraph.IsTree.bondCritProb_eq_inv_branchingNumber`: Lyons' critical threshold identity
  `G.bondCritProb o = ((hG.branchingNumber o)⁻¹).toReal`.
- `SimpleGraph.bondCritProb_homogeneousTree`, `SimpleGraph.bondCritProb_regularTreeGraph`:
  exact critical values `1 / d` and `1 / (d - 1)` for `d ≥ 2`.
- `SimpleGraph.exists_tree_bondCritProb_ne_inv_branchingNumber_of_finite`: finite-tree
  sharpness counterexample to the reciprocal branching-number formula.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace SimpleGraph

section TreeCriticalProb

variable {V : Type*} {G : SimpleGraph V}

private lemma adaptedResistance_bondMeasure_le_inv_pow (hG : G.IsTree)
    (o : V) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {u : V} (hu : u ≠ o) :
    hG.adaptedResistance o (G.bondMeasure p) u ≤ (p : ℝ)⁻¹ ^ G.dist o u := by
  have hd_pos : 0 < G.dist o u := hG.connected.pos_dist_of_ne hu.symm
  have h1_le_inv : 1 ≤ (p : ℝ)⁻¹ := one_le_inv₀ hp0 |>.mpr hp1.le
  rcases Nat.eq_or_lt_of_le hd_pos with hd1 | h1d
  · rw [hG.adaptedResistance_of_dist_eq_one o (G.bondMeasure p) hd1.symm, ← hd1, pow_one]
    exact h1_le_inv
  · rw [hG.adaptedResistance_of_one_lt_dist o (G.bondMeasure p) h1d]
    change (G.bondTwoPoint p o u)⁻¹ - (G.bondTwoPoint p o (hG.treeParent o u))⁻¹ ≤
      (p : ℝ)⁻¹ ^ G.dist o u
    rw [hG.bondTwoPoint_eq_pow p o u, hG.bondTwoPoint_eq_pow p o (hG.treeParent o u)]
    have hpar_nonneg : 0 ≤ ((p : ℝ) ^ G.dist o (hG.treeParent o u))⁻¹ :=
      inv_nonneg.mpr (pow_nonneg hp0.le _)
    have hinv_eq : ((p : ℝ) ^ G.dist o u)⁻¹ = (p : ℝ)⁻¹ ^ G.dist o u := by rw [inv_pow]
    linarith

private lemma injOn_dist_ancestorFinset [DecidableEq V] (hG : G.IsTree) (o v : V) :
    Set.InjOn (G.dist o) ((hG.ancestorFinset o v).erase o : Set V) := by
  intro u₁ hu₁ u₂ hu₂ hdist
  have ha₁ : hG.IsAncestor o u₁ v := hG.mem_ancestorFinset_iff.mp (Finset.mem_of_mem_erase hu₁)
  have ha₂ : hG.IsAncestor o u₂ v := hG.mem_ancestorFinset_iff.mp (Finset.mem_of_mem_erase hu₂)
  exact hG.eq_of_isAncestor_of_dist_eq ha₁ ha₂ hdist

private lemma ancestor_potential_le_geom [DecidableEq V] [G.LocallyFinite] (hG : G.IsTree) (o : V)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {β : ℝ} (hβ : (p : ℝ)⁻¹ < β)
    {θ : V → ℝ} (hθ : hG.IsLambdaFlow o β θ) (v : V) :
    ∑ u ∈ (hG.ancestorFinset o v).erase o, θ u * hG.adaptedResistance o (G.bondMeasure p) u ≤
      (1 - (p : ℝ)⁻¹ / β)⁻¹ := by
  classical
  have hβ_pos : 0 < β := lt_trans (inv_pos.mpr hp0) hβ
  let q : ℝ := (p : ℝ)⁻¹ / β
  have hq0 : 0 ≤ q := div_nonneg (inv_nonneg.mpr hp0.le) hβ_pos.le
  have hq1 : q < 1 := (div_lt_one hβ_pos).mpr hβ
  have hterm : ∀ u ∈ (hG.ancestorFinset o v).erase o,
      θ u * hG.adaptedResistance o (G.bondMeasure p) u ≤ q ^ G.dist o u := fun u hu ↦ by
    have hu_ne : u ≠ o := (Finset.mem_erase.mp hu).1
    have hθ_nn : 0 ≤ θ u := hθ.nonneg u
    have hθ_le : θ u ≤ β⁻¹ ^ G.dist o u := hθ.le_inv_pow u
    have hr_nn : 0 ≤ hG.adaptedResistance o (G.bondMeasure p) u :=
      hG.adaptedResistance_nonneg o (G.bondMeasure p) (by
        change 0 < G.bondTwoPoint p o u
        rw [hG.bondTwoPoint_eq_pow]
        exact pow_pos hp0 _)
    have hr_le := adaptedResistance_bondMeasure_le_inv_pow hG o hp0 hp1 hu_ne
    calc θ u * hG.adaptedResistance o (G.bondMeasure p) u
      _ ≤ β⁻¹ ^ G.dist o u * (p : ℝ)⁻¹ ^ G.dist o u :=
          mul_le_mul hθ_le hr_le hr_nn (pow_nonneg (inv_nonneg.mpr hβ_pos.le) _)
      _ = q ^ G.dist o u := by
          rw [← mul_pow, show β⁻¹ * (p : ℝ)⁻¹ = q by dsimp [q]; ring]
  have hsum_img : ∑ u ∈ (hG.ancestorFinset o v).erase o, q ^ G.dist o u =
      ∑ k ∈ ((hG.ancestorFinset o v).erase o).image (G.dist o), q ^ k :=
    (Finset.sum_image (fun u₁ hu₁ u₂ hu₂ hd ↦
      injOn_dist_ancestorFinset hG o v hu₁ hu₂ hd)).symm
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [hsum_img]
  exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ (fun k _ ↦ pow_nonneg hq0 k)
    |>.trans_eq (tsum_geometric_of_lt_one hq0 hq1)

/-- Below the reciprocal branching number `(hG.branchingNumber o)⁻¹`, Bernoulli bond percolation
at the root `o` has zero percolation probability (`G.bondTheta p o = 0`). -/
theorem IsTree.bondTheta_eq_zero_of_lt_inv_branchingNumber [G.LocallyFinite] (hG : G.IsTree)
    (o : V) {p : unitInterval} (hp : (p : ℝ) < ((hG.branchingNumber o)⁻¹).toReal) :
    G.bondTheta p o = 0 := by
  have : Countable V := hG.countable_of_locallyFinite
  by_cases hp0 : (p : ℝ) = 0
  · have hpz : p = 0 := Subtype.ext hp0
    rw [hpz, G.bondTheta_zero]
  · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hp0)
    have hbr_ne_top : hG.branchingNumber o ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.inv_top, ENNReal.toReal_zero] at hp
      linarith
    have hinv_eq : ((hG.branchingNumber o)⁻¹).toReal = ((hG.branchingNumber o).toReal)⁻¹ := by
      rw [ENNReal.toReal_inv]
    have hbr_pos : 0 < (hG.branchingNumber o).toReal := by
      by_contra hle
      push Not at hle
      have h0 : (hG.branchingNumber o).toReal = 0 :=
        le_antisymm hle ENNReal.toReal_nonneg
      rw [hinv_eq, h0, inv_zero] at hp
      linarith
    have hbr_lt_real : (hG.branchingNumber o).toReal < (p : ℝ)⁻¹ := by
      rw [hinv_eq] at hp
      exact (lt_inv_comm₀ hp_pos hbr_pos).mp hp
    have hbr_lt : hG.branchingNumber o < ENNReal.ofReal (p : ℝ)⁻¹ := by
      rw [← ENNReal.ofReal_toReal hbr_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hp_pos)).mpr hbr_lt_real
    have hinf : ⨅ C : {C : Finset V // hG.IsNonRootMinimalCutset o C},
        ∑ v ∈ C.1, (G.bondMeasure p).real (G.bondConnEvent o v) = 0 := by
      have : Nonempty {C : Finset V // hG.IsNonRootMinimalCutset o C} :=
        ⟨⟨hG.levelFinset o 1, hG.isNonRootMinimalCutset_levelFinset o le_rfl⟩⟩
      refine le_antisymm ?_ (le_ciInf fun C ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      rw [zero_add]
      let δ : ℝ := min ε (1 / 2)
      have hδ_pos : 0 < δ := lt_min hε (by norm_num)
      have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      obtain ⟨C, hC_min, hC_sum⟩ :=
        hG.exists_cutset_sum_lt_of_branchingNumber_lt o (inv_pos.mpr hp_pos) hbr_lt hδ_pos
      have hC_sum' : ∑ v ∈ C, (p : ℝ) ^ G.dist o v < δ := by
        simpa [inv_inv] using hC_sum
      have ho_not_mem : o ∉ C := by
        intro hoC
        have h1_le : (1 : ℝ) ≤ ∑ v ∈ C, (p : ℝ) ^ G.dist o v := by
          have h0_eq : (1 : ℝ) = (p : ℝ) ^ G.dist o o := by simp
          rw [h0_eq]
          exact Finset.single_le_sum (fun v _ ↦ pow_nonneg p.2.1 (G.dist o v)) hoC
        linarith
      let C' : {C : Finset V // hG.IsNonRootMinimalCutset o C} := ⟨C, hC_min, ho_not_mem⟩
      have hbdd : BddBelow (Set.range fun D : {D : Finset V // hG.IsNonRootMinimalCutset o D} ↦
          ∑ v ∈ D.1, (G.bondMeasure p).real (G.bondConnEvent o v)) :=
        ⟨0, by rintro _ ⟨D, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg⟩
      refine (ciInf_le hbdd C').trans_lt ?_
      refine (lt_of_eq_of_lt ?_ hC_sum').trans_le (min_le_left _ _)
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact hG.bondTwoPoint_eq_pow p o v
    have hmeas : G.bondMeasure p (G.bondInfClusterEvent o) = 0 :=
      hG.bondInfClusterEvent_eq_zero_of_iInf_cutset_eq_zero o (G.bondMeasure p) hinf
    rw [G.bondTheta_def, Measure.real, hmeas, ENNReal.toReal_zero]

/-- Above the reciprocal branching number `(hG.branchingNumber o)⁻¹`, Bernoulli bond percolation on
an infinite locally finite rooted tree `(G, o)` has positive percolation probability at `o`. -/
theorem IsTree.bondTheta_pos_of_inv_branchingNumber_lt [G.LocallyFinite] [Infinite V]
    (hG : G.IsTree) (o : V) {p : unitInterval}
    (hp : ((hG.branchingNumber o)⁻¹).toReal < (p : ℝ)) :
    0 < G.bondTheta p o := by
  have : Countable V := hG.countable_of_locallyFinite
  by_cases hp1 : (p : ℝ) = 1
  · have hp_one : p = 1 := Subtype.ext hp1
    rw [hp_one, G.bondTheta_one_of_infinite (by
      rw [show {u : V | G.Reachable o u} = Set.univ from
        Set.eq_univ_iff_forall.mpr fun u ↦ hG.connected o u]
      exact Set.infinite_univ)]
    norm_num
  · have hp_lt1 : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp1
    have hp_pos : 0 < (p : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hp
    have hlam_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
    have hlam_lt : ENNReal.ofReal (p : ℝ)⁻¹ < hG.branchingNumber o := by
      by_cases htop : hG.branchingNumber o = ⊤
      · simp [htop]
      · have hbr_pos : 0 < (hG.branchingNumber o).toReal :=
          lt_of_lt_of_le zero_lt_one (ENNReal.toReal_mono htop (hG.one_le_branchingNumber o))
        have hlt_real : (p : ℝ)⁻¹ < (hG.branchingNumber o).toReal := by
          rw [ENNReal.toReal_inv] at hp
          exact (inv_lt_comm₀ hbr_pos hp_pos).mp hp
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hbr_pos).mpr hlt_real
    obtain ⟨β, hβ_gt, _, θ, hθ_lam, hθo⟩ :=
      hG.exists_between_isLambdaFlow_of_lt_branchingNumber o hlam_pos hlam_lt
    have hβ_pos : 0 < β := lt_trans hlam_pos hβ_gt
    have hθ_flow : hG.IsFlow o θ := fun v ↦ ⟨hθ_lam.nonneg v, hθ_lam.sum_children v⟩
    have hpos_conn : ∀ v : V, v ≠ o → 0 < (G.bondMeasure p).real (G.bondConnEvent o v) :=
      fun v _ ↦ by
        change 0 < G.bondTwoPoint p o v
        rw [hG.bondTwoPoint_eq_pow]
        exact pow_pos hp_pos _
    have hr_nn : ∀ v : V, v ≠ o → 0 ≤ hG.adaptedResistance o (G.bondMeasure p) v := fun v hv ↦
      hG.adaptedResistance_nonneg o (G.bondMeasure p) (hpos_conn v hv)
    let C : ℝ := (1 - (p : ℝ)⁻¹ / β)⁻¹
    have hC_nn : 0 ≤ C :=
      inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one hβ_pos).mpr hβ_gt.le))
    classical
    have hE : Summable fun v : {v : V // v ≠ o} ↦
        (θ v.1) ^ 2 * hG.adaptedResistance o (G.bondMeasure p) v.1 :=
      hθ_flow.summable_sq_mul_of_ancestor_sum_le hr_nn hC_nn fun v _ ↦
        ancestor_potential_le_geom hG o hp_pos hp_lt1 hβ_gt hθ_lam v
    have hmeas_pos := hG.bondInfClusterEvent_pos_of_finite_energy_flow o (G.bondMeasure p)
      (hG.isQuasiIndepBondPercolation_bondMeasure o p) hpos_conn hθ_flow hθo hE
    rw [G.bondTheta_def, Measure.real]
    exact ENNReal.toReal_pos hmeas_pos.ne' (measure_ne_top (G.bondMeasure p) _)

/-- **Lyons' Theorem (1990)**: on any infinite locally finite rooted tree `(G, o)`, the critical
probability for Bernoulli bond percolation equals the reciprocal of the exponential branching
number `((hG.branchingNumber o)⁻¹).toReal`. -/
theorem IsTree.bondCritProb_eq_inv_branchingNumber [G.LocallyFinite] [Infinite V] (hG : G.IsTree)
    (o : V) :
    G.bondCritProb o = ((hG.branchingNumber o)⁻¹).toReal := by
  have : Countable V := hG.countable_of_locallyFinite
  let c : ℝ := ((hG.branchingNumber o)⁻¹).toReal
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hc1 : c ≤ 1 := by
    have hinv_le : (hG.branchingNumber o)⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (hG.one_le_branchingNumber o)
    simpa [c] using ENNReal.toReal_mono ENNReal.one_ne_top hinv_le
  change G.bondCritProb o = c
  rw [G.bondCritProb_eq_sInf hG.connected o]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    by_cases hc_eq : c = 1
    · have hle1 : sInf ((Subtype.val : unitInterval → ℝ) ''
          {q : unitInterval | 0 < G.bondTheta q o}) ≤ 1 := by
        refine csInf_le ⟨0, by rintro _ ⟨q, _, rfl⟩; exact q.2.1⟩ ?_
        refine ⟨1, ?_, rfl⟩
        change 0 < G.bondTheta 1 o
        rw [G.bondTheta_one_of_infinite (by
          rw [show {u : V | G.Reachable o u} = Set.univ from
            Set.eq_univ_iff_forall.mpr fun u ↦ hG.connected o u]
          exact Set.infinite_univ)]
        norm_num
      linarith [hc_eq]
    · have hc_lt : c < 1 := lt_of_le_of_ne hc1 hc_eq
      let m : ℝ := min 1 (c + ε)
      have hc_lt_m : c < m := lt_min hc_lt (by linarith)
      let r : ℝ := (c + m) / 2
      have hr0 : 0 ≤ r := by dsimp [r]; linarith
      have hr1 : r ≤ 1 := by
        have hm1 : m ≤ 1 := min_le_left _ _
        dsimp [r]; linarith
      let q : unitInterval := ⟨r, hr0, hr1⟩
      have hq_gt : c < (q : ℝ) := by dsimp [q, r]; linarith
      have hq_pos : 0 < G.bondTheta q o := hG.bondTheta_pos_of_inv_branchingNumber_lt o hq_gt
      have hle_q : sInf ((Subtype.val : unitInterval → ℝ) ''
          {q : unitInterval | 0 < G.bondTheta q o}) ≤ (q : ℝ) :=
        csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact u.2.1⟩ ⟨q, hq_pos, rfl⟩
      have hm_le : m ≤ c + ε := min_le_right _ _
      have hq_lt : (q : ℝ) < c + ε := by dsimp [q, r]; linarith
      exact hle_q.trans_lt hq_lt
  · refine le_csInf ?_ ?_
    · refine ⟨(1 : ℝ), 1, ?_, rfl⟩
      change 0 < G.bondTheta 1 o
      rw [G.bondTheta_one_of_infinite (by
        rw [show {u : V | G.Reachable o u} = Set.univ from
          Set.eq_univ_iff_forall.mpr fun u ↦ hG.connected o u]
        exact Set.infinite_univ)]
      norm_num
    · rintro _ ⟨q, hq_pos, rfl⟩
      change 0 < G.bondTheta q o at hq_pos
      by_contra hlt
      push Not at hlt
      have h0 := hG.bondTheta_eq_zero_of_lt_inv_branchingNumber o hlt
      linarith

/-- Critical Bernoulli bond percolation probability of the $d$-ary homogeneous tree
`SimpleGraph.homogeneousTree d` ($d \ge 1$) equals `1 / d`. -/
theorem bondCritProb_homogeneousTree {d : ℕ} (hd : 1 ≤ d)
    (o : SphericallySymmetricVertex fun _ ↦ d) :
    (homogeneousTree d).bondCritProb o = 1 / (d : ℝ) := by
  have : Infinite (SphericallySymmetricVertex fun _ ↦ d) :=
    infinite_sphericallySymmetricVertex_of_pos fun _ ↦ hd
  rw [(isTree_homogeneousTree d).bondCritProb_eq_inv_branchingNumber o,
    branchingNumber_homogeneousTree d o]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [show (d : ℝ≥0∞) = ENNReal.ofReal d by simp,
    ← ENNReal.ofReal_inv_of_pos hd_pos, ENNReal.toReal_ofReal (inv_nonneg.mpr hd_pos.le),
    one_div]

/-- Critical Bernoulli bond percolation probability of the $d$-regular tree
`SimpleGraph.regularTreeGraph d` ($d \ge 2$) equals `1 / (d - 1)`. -/
theorem bondCritProb_regularTreeGraph {d : ℕ} (hd : 2 ≤ d) (o : RegularTreeVertex d) :
    (regularTreeGraph d).bondCritProb o = 1 / ((d : ℝ) - 1) := by
  have : Infinite (RegularTreeVertex d) := infinite_regularTreeVertex hd
  rw [(isTree_regularTreeGraph d).bondCritProb_eq_inv_branchingNumber o,
    branchingNumber_regularTreeGraph hd o]
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : (((d - 1 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / ((d : ℝ) - 1) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div, Nat.cast_sub (by omega),
      Nat.cast_one]
  exact hcast

/-- Sharpness witness for the `[Infinite V]` hypothesis in
`IsTree.bondCritProb_eq_inv_branchingNumber`: on the finite single-vertex tree
`homogeneousTree 0`, `bondCritProb = 1` whereas `((branchingNumber)⁻¹).toReal = 0`. -/
theorem exists_tree_bondCritProb_ne_inv_branchingNumber_of_finite :
    ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite) (hG : G.IsTree) (o : V),
      G.bondCritProb o ≠ ((hG.branchingNumber o)⁻¹).toReal := by
  refine ⟨SphericallySymmetricVertex fun _ ↦ 0, homogeneousTree 0,
    instLocallyFiniteHomogeneousTree 0, isTree_homogeneousTree 0, .root _, ?_⟩
  have : Finite (SphericallySymmetricVertex fun _ ↦ 0) :=
    finite_sphericallySymmetricVertex_of_exists_zero ⟨0, rfl⟩
  rw [(homogeneousTree 0).bondCritProb_eq_one_of_finite (.root _),
    branchingNumber_homogeneousTree 0 (.root _)]
  simp

/-- Non-vacuous positive-survival and subcritical-extinction witness on the binary homogeneous tree
`homogeneousTree 2`: `bondTheta (1/4) = 0` while `0 < bondTheta (3/4)` and `bondCritProb = 1/2`. -/
theorem exists_homogeneousTree_two_phase_witness :
    let o : SphericallySymmetricVertex fun _ ↦ 2 := .root _
    (homogeneousTree 2).bondCritProb o = 1 / 2 ∧
      (homogeneousTree 2).bondTheta ⟨1 / 4, by norm_num, by norm_num⟩ o = 0 ∧
      0 < (homogeneousTree 2).bondTheta ⟨3 / 4, by norm_num, by norm_num⟩ o := by
  intro o
  refine ⟨by simpa using bondCritProb_homogeneousTree (by omega : 1 ≤ 2) o, ?_, ?_⟩
  · refine (isTree_homogeneousTree 2).bondTheta_eq_zero_of_lt_inv_branchingNumber o ?_
    rw [branchingNumber_homogeneousTree 2 o]
    norm_num [ENNReal.toReal_inv]
  · have : Infinite (SphericallySymmetricVertex fun _ ↦ 2) :=
      infinite_sphericallySymmetricVertex_of_pos fun _ ↦ by norm_num
    refine (isTree_homogeneousTree 2).bondTheta_pos_of_inv_branchingNumber_lt o ?_
    rw [branchingNumber_homogeneousTree 2 o]
    norm_num [ENNReal.toReal_inv]

end TreeCriticalProb

end SimpleGraph
