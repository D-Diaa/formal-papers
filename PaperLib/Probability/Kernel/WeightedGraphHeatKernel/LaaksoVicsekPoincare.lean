module

public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.GreenBounds
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.LaaksoVicsek
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.LaaksoVicsekLimit
import Mathlib.Data.Nat.Log
import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.LaaksoVicsekEnergy

/-!
# Volume Growth and Poincaré Inequality on Infinite Laakso–Vicsek Graphs

This module proves that the infinite direct-limit Laakso–Vicsek graph
`(InfVert M hM op, infWeight M hM op)` satisfies:

* uniform polynomial volume growth `HasVolumeGrowth (infWeight M hM op) α` (`V(α)`) whenever
  `C₁ (2 ^ n) ^ α ≤ lvEdgeCount M op n ≤ C₂ (2 ^ n) ^ α`, and
* the scale-invariant discrete $L^2$ Poincaré inequality
  `HasPoincareInequality (infWeight M hM op) β` (`PI(β)`) whenever
  `lvEdgeCount M op n * lvCellRes M op n ≤ C₂ (2 ^ n) ^ β`.

## Main results

* `PaperLib.ProbabilityTheory.WeightedGraphWalk.infWeight_hasVolumeGrowth`: uniform polynomial
  volume growth $V(\alpha)$ for the infinite Laakso–Vicsek graph.
* `PaperLib.ProbabilityTheory.WeightedGraphWalk.infWeight_hasPoincareInequality`: scale-invariant
  discrete $L^2$ Poincaré inequality $\mathrm{PI}(\beta)$ for the infinite Laakso–Vicsek graph.

## References

* M. T. Barlow, *Which values of the volume growth and escape time exponent are possible for a
  graph?*, Rev. Mat. Iberoam. **20** (2004), no. 1, 1–31, `doi:10.4171/RMI/378`.
* M. T. Barlow and R. F. Bass, *Stability of parabolic Harnack inequalities*, Trans. Amer. Math.
  Soc. **356** (2004), no. 4, 1501–1533, `doi:10.1090/S0002-9947-03-03414-7`.
* M. T. Barlow, *Random Walks and Heat Kernels on Graphs*, LMS Lecture Note Ser. **438**,
  Cambridge Univ. Press, 2017, `doi:10.1017/9781107415690`.
-/

public section

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

/-! ### Section 1: Dyadic Scale Selection and Degree Lower Bounds -/

section ScaleHelpers

private lemma exists_pow_two_gt_le {r : ℝ} (hr : 1 ≤ r) :
    ∃ n : ℕ, r < (2 : ℝ) ^ n ∧ (2 : ℝ) ^ n ≤ 2 * r := by
  let m := Nat.log 2 (Nat.floor r)
  refine ⟨m + 1, ?_, ?_⟩
  · have hlt : Nat.floor r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (Nat.floor r)
    have hltR : ((Nat.floor r + 1 : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hlt
    have hfl : r < (Nat.floor r : ℝ) + 1 := Nat.lt_floor_add_one r
    push_cast at hltR
    linarith
  · have hne : Nat.floor r ≠ 0 := by
      have : 1 ≤ Nat.floor r := Nat.le_floor (by simpa using hr)
      omega
    have hle : 2 ^ m ≤ Nat.floor r := Nat.pow_log_le_self 2 hne
    have hleR : ((2 ^ m : ℕ) : ℝ) ≤ (Nat.floor r : ℝ) := by exact_mod_cast hle
    have hfl : (Nat.floor r : ℝ) ≤ r := Nat.floor_le (by linarith)
    push_cast at hleR
    rw [pow_succ']
    linarith

private lemma exists_pow_two_succ_le_lt {r : ℝ} (hr : 2 ≤ r) :
    ∃ n : ℕ, (2 : ℝ) ^ (n + 1) ≤ r ∧ r < (2 : ℝ) ^ (n + 2) := by
  let m := Nat.log 2 (Nat.floor r)
  have hm1 : 1 ≤ m := by
    apply Nat.le_log_of_pow_le (by norm_num)
    simpa using Nat.le_floor hr
  refine ⟨m - 1, ?_, ?_⟩
  · have hsub : m - 1 + 1 = m := by omega
    rw [hsub]
    have hne : Nat.floor r ≠ 0 := by
      have : 2 ≤ Nat.floor r := Nat.le_floor hr
      omega
    have hle : 2 ^ m ≤ Nat.floor r := Nat.pow_log_le_self 2 hne
    have hleR : ((2 ^ m : ℕ) : ℝ) ≤ (Nat.floor r : ℝ) := by exact_mod_cast hle
    have hfl : (Nat.floor r : ℝ) ≤ r := Nat.floor_le (by linarith)
    push_cast at hleR
    linarith
  · have hsub : m - 1 + 2 = m + 1 := by omega
    rw [hsub]
    have hlt : Nat.floor r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (Nat.floor r)
    have hltR : ((Nat.floor r + 1 : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hlt
    have hfl : r < (Nat.floor r : ℝ) + 1 := Nat.lt_floor_add_one r
    push_cast at hltR
    linarith

private lemma lvDeg_le_lvDeg_embedCell {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n k : ℕ)
    (c₀ : CellIdx M op n k) (v₀ : LVVert M op n) :
    lvDeg M op n v₀ ≤ lvDeg M op (n + k) (embedCell M op n c₀ v₀) := by
  let x₀ := embedCell M op n c₀ v₀
  have hsum := lvDeg_sum_add M op n k (fun x ↦ if x = x₀ then (1 : ℝ) else 0)
  have hlhs : (∑ x : LVVert M op (n + k),
      (if x = x₀ then (1 : ℝ) else 0) * lvDeg M op (n + k) x) = lvDeg M op (n + k) x₀ := by
    simp
  rw [hlhs] at hsum
  rw [hsum]
  have h1 : lvDeg M op n v₀ ≤ ∑ u : LVVert M op n,
      (if embedCell M op n c₀ u = x₀ then (1 : ℝ) else 0) * lvDeg M op n u := by
    calc lvDeg M op n v₀ = (if embedCell M op n c₀ v₀ = x₀ then (1 : ℝ) else 0) *
            lvDeg M op n v₀ := by rw [ite_eq_left rfl, one_mul]
      _ ≤ ∑ u : LVVert M op n,
            (if embedCell M op n c₀ u = x₀ then (1 : ℝ) else 0) * lvDeg M op n u :=
          Finset.single_le_sum (f := fun u : LVVert M op n ↦
            (if embedCell M op n c₀ u = x₀ then (1 : ℝ) else 0) * lvDeg M op n u)
            (fun u _ ↦ mul_nonneg (by split_ifs <;> norm_num)
              (by linarith [(lvDeg_bounds hM op n u).1])) (Finset.mem_univ v₀)
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun c : CellIdx M op n k ↦ ∑ u : LVVert M op n,
    (if embedCell M op n c u = x₀ then (1 : ℝ) else 0) * lvDeg M op n u)
    (fun c _ ↦ Finset.sum_nonneg fun u _ ↦ mul_nonneg (by split_ifs <;> norm_num)
      (by linarith [(lvDeg_bounds hM op n u).1])) (Finset.mem_univ c₀)

private noncomputable def touchingCells (M : ℕ) (op : ℕ → StepKind) (n k : ℕ)
    (c₀ : CellIdx M op n k) : Finset (CellIdx M op n k) :=
  @Finset.filter (CellIdx M op n k)
    (fun c ↦ leftBlock M op n c = leftBlock M op n c₀ ∨
      leftBlock M op n c = rightBlock M op n c₀ ∨
      rightBlock M op n c = leftBlock M op n c₀ ∨
      rightBlock M op n c = rightBlock M op n c₀)
    (Classical.decPred _) Finset.univ

private lemma mem_touchingCells_iff {M : ℕ} {op : ℕ → StepKind} {n k : ℕ}
    {c₀ c : CellIdx M op n k} :
    c ∈ touchingCells M op n k c₀ ↔
      leftBlock M op n c = leftBlock M op n c₀ ∨
      leftBlock M op n c = rightBlock M op n c₀ ∨
      rightBlock M op n c = leftBlock M op n c₀ ∨
      rightBlock M op n c = rightBlock M op n c₀ := by
  simp [touchingCells]

private lemma card_touching_cells_le {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n k : ℕ)
    (c₀ : CellIdx M op n k) :
    (touchingCells M op n k c₀).card ≤ 4 * M := by
  classical
  let SL : Finset (CellIdx M op n k) :=
    @Finset.filter (CellIdx M op n k)
      (fun c ↦ leftBlock M op n c = leftBlock M op n c₀ ∨
        rightBlock M op n c = leftBlock M op n c₀)
      (Classical.decPred _) Finset.univ
  let SR : Finset (CellIdx M op n k) :=
    @Finset.filter (CellIdx M op n k)
      (fun c ↦ leftBlock M op n c = rightBlock M op n c₀ ∨
        rightBlock M op n c = rightBlock M op n c₀)
      (Classical.decPred _) Finset.univ
  have hsub : touchingCells M op n k c₀ ⊆ SL ∪ SR := by
    intro c hc
    rw [Finset.mem_union]
    rcases mem_touchingCells_iff.mp hc with h1 | h2 | h3 | h4
    · exact Or.inl ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ c).mpr
        ⟨Finset.mem_univ _, Or.inl h1⟩)
    · exact Or.inr ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ c).mpr
        ⟨Finset.mem_univ _, Or.inl h2⟩)
    · exact Or.inl ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ c).mpr
        ⟨Finset.mem_univ _, Or.inr h3⟩)
    · exact Or.inr ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ c).mpr
        ⟨Finset.mem_univ _, Or.inr h4⟩)
  have hL := card_cells_touching_block_le hM op n k (leftBlock M op n c₀)
  have hR := card_cells_touching_block_le hM op n k (rightBlock M op n c₀)
  calc (touchingCells M op n k c₀).card ≤ (SL ∪ SR).card := Finset.card_le_card hsub
    _ ≤ SL.card + SR.card := Finset.card_union_le SL SR
    _ ≤ 2 * M + 2 * M := Nat.add_le_add hL hR
    _ = 4 * M := by omega

end ScaleHelpers

/-! ### Section 2: Uniform Polynomial Volume Growth $V(\alpha)$ -/

section VolumeGrowth

/-- Uniform polynomial ball-volume growth $V(\alpha)$ for the infinite Laakso–Vicsek graph
`(InfVert M hM op, infWeight M hM op)` whenever $E_n \asymp (2^n)^\alpha$. -/
theorem infWeight_hasVolumeGrowth {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) {α C₁ C₂ : ℝ}
    (hα : 1 ≤ α) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hE : ∀ n : ℕ, C₁ * ((2 ^ n : ℕ) : ℝ) ^ α ≤ (lvEdgeCount M op n : ℝ) ∧
      (lvEdgeCount M op n : ℝ) ≤ C₂ * ((2 ^ n : ℕ) : ℝ) ^ α) :
    HasVolumeGrowth (infWeight M hM op) α := by
  classical
  have hstd := isStandardWeightedGraph_infWeight hM op
  have hα_pos : 0 < α := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let K₁ : ℝ := min (2 / (2 : ℝ) ^ α) (2 * C₁ / (4 : ℝ) ^ α)
  let K₂ : ℝ := 16 * (M : ℝ) * C₂ * (2 : ℝ) ^ α
  refine ⟨hα_pos, K₁, K₂, by positivity, by positivity, fun x₀ r hr ↦ ?_⟩
  have hfin := hstd.finite_closedBall x₀ r
  constructor
  · by_cases hr2 : r < 2
    · have hself : x₀ ∈ hfin.toFinset :=
        hfin.mem_toFinset.mpr (self_mem_closedBall _ _ (by linarith))
      have hv_ge : (2 : ℝ) ≤ volumeBall (infWeight M hM op) x₀ r := by
        rw [volumeBall_eq_sum_finset hfin]
        calc (2 : ℝ) ≤ vertexWeight (infWeight M hM op) x₀ :=
              (vertexWeight_infWeight_bounds hM op x₀).1
          _ ≤ ∑ y ∈ hfin.toFinset, vertexWeight (infWeight M hM op) y :=
              Finset.single_le_sum (fun y _ ↦ vertexWeight_nonneg hstd.isWeightedGraph.nonneg y)
                hself
      have hrα : r ^ α ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow (by linarith) hr2.le hα_pos.le
      calc K₁ * r ^ α ≤ (2 / (2 : ℝ) ^ α) * r ^ α :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by linarith) _)
        _ ≤ (2 / (2 : ℝ) ^ α) * (2 : ℝ) ^ α := mul_le_mul_of_nonneg_left hrα (by positivity)
        _ = 2 := by field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne']
        _ ≤ volumeBall (infWeight M hM op) x₀ r := hv_ge
    · push Not at hr2
      obtain ⟨n, hlo, hhi⟩ := exists_pow_two_succ_le_lt hr2
      obtain ⟨k, u₀, hx₀, hball⟩ := exists_level_of_closedBall hM op x₀ n r
      obtain ⟨c₀, w₀, hw₀⟩ := embedCell_surj hM op n k u₀
      let f_emb : LVVert M op n → InfVert M hM op :=
        fun v ↦ toInf M hM op (n + k) (embedCell M op n c₀ v)
      have hf_inj : Function.Injective f_emb :=
        (toInf_injective M hM op (n + k)).comp (embedCell_injective M op n c₀)
      have hf_mem : ∀ v : LVVert M op n, f_emb v ∈ hfin.toFinset := by
        intro v
        rw [hfin.mem_toFinset, mem_closedBall_iff, hx₀, toInf_dist_eq, ← hw₀]
        have hd : (lvGraph M op (n + k)).dist (embedCell M op n c₀ w₀) (embedCell M op n c₀ v) ≤
            2 ^ (n + 1) := (embedCell_dist_le hM op n c₀ w₀ v).trans (Nat.sub_le _ _)
        have hdR : (((lvGraph M op (n + k)).dist (embedCell M op n c₀ w₀)
            (embedCell M op n c₀ v) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
          exact_mod_cast hd
        linarith
      have hsub : Finset.univ.image f_emb ⊆ hfin.toFinset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
        exact hf_mem v
      have hvw_ge : ∀ v : LVVert M op n,
          lvDeg M op n v ≤ vertexWeight (infWeight M hM op) (f_emb v) := by
        intro v
        obtain ⟨b, hb_eq, _, hb_vw⟩ := hball (f_emb v) (hfin.mem_toFinset.mp (hf_mem v))
        have hbeq : b = embedCell M op n c₀ v := toInf_injective M hM op (n + k) hb_eq.symm
        subst hbeq
        have hdle := lvDeg_le_lvDeg_embedCell hM op n k c₀ v
        linarith
      have hvol_ge : 2 * (lvEdgeCount M op n : ℝ) ≤ volumeBall (infWeight M hM op) x₀ r := by
        rw [volumeBall_eq_sum_finset hfin, ← lvDeg_sum_eq_two_mul_edgeCount hM op n]
        calc ∑ v : LVVert M op n, lvDeg M op n v
            ≤ ∑ v : LVVert M op n, vertexWeight (infWeight M hM op) (f_emb v) :=
              Finset.sum_le_sum fun v _ ↦ hvw_ge v
          _ = ∑ y ∈ Finset.univ.image f_emb, vertexWeight (infWeight M hM op) y :=
              (Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab)).symm
          _ ≤ ∑ y ∈ hfin.toFinset, vertexWeight (infWeight M hM op) y :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun y _ _ ↦ vertexWeight_nonneg hstd.isWeightedGraph.nonneg y
      have hr4 : r ≤ 4 * ((2 ^ n : ℕ) : ℝ) := by
        have : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
        rw [this]
        have hpow : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by ring
        linarith
      have hrα : r ^ α ≤ (4 : ℝ) ^ α * ((2 ^ n : ℕ) : ℝ) ^ α := by
        rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (by linarith) hr4 hα_pos.le
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
      calc K₁ * r ^ α ≤ (2 * C₁ / (4 : ℝ) ^ α) * r ^ α :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (by linarith) _)
        _ ≤ (2 * C₁ / (4 : ℝ) ^ α) * ((4 : ℝ) ^ α * ((2 ^ n : ℕ) : ℝ) ^ α) :=
            mul_le_mul_of_nonneg_left hrα (by positivity)
        _ = 2 * (C₁ * ((2 ^ n : ℕ) : ℝ) ^ α) := by field_simp [h4pos.ne']
        _ ≤ 2 * (lvEdgeCount M op n : ℝ) := mul_le_mul_of_nonneg_left (hE n).1 zero_le_two
        _ ≤ volumeBall (infWeight M hM op) x₀ r := hvol_ge
  · obtain ⟨n, hr_lt, h2n_le⟩ := exists_pow_two_gt_le hr
    obtain ⟨k, u₀, hx₀, hball⟩ := exists_level_of_closedBall hM op x₀ n r
    obtain ⟨c₀, w₀, hw₀⟩ := embedCell_surj hM op n k u₀
    let Blvl : Finset (LVVert M op (n + k)) :=
      Finset.univ.filter fun b ↦ ((lvGraph M op (n + k)).dist u₀ b : ℝ) ≤ r
    let S : Finset (CellIdx M op n k) := touchingCells M op n k c₀
    have hball_sub : hfin.toFinset ⊆ Blvl.image (toInf M hM op (n + k)) := by
      intro y hy
      have hy_mem := hfin.mem_toFinset.mp hy
      obtain ⟨b, rfl, _, _⟩ := hball y hy_mem
      refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [mem_closedBall_iff, hx₀, toInf_dist_eq] at hy_mem
      exact hy_mem
    have hvol_le1 : volumeBall (infWeight M hM op) x₀ r ≤
        2 * ∑ x : LVVert M op (n + k),
          (if x ∈ Blvl then (1 : ℝ) else 0) * lvDeg M op (n + k) x := by
      rw [volumeBall_eq_sum_finset hfin]
      calc ∑ y ∈ hfin.toFinset, vertexWeight (infWeight M hM op) y
          ≤ ∑ y ∈ Blvl.image (toInf M hM op (n + k)), vertexWeight (infWeight M hM op) y :=
            Finset.sum_le_sum_of_subset_of_nonneg hball_sub
              fun y _ _ ↦ vertexWeight_nonneg hstd.isWeightedGraph.nonneg y
        _ = ∑ b ∈ Blvl, vertexWeight (infWeight M hM op) (toInf M hM op (n + k) b) :=
            Finset.sum_image (fun a _ b _ hab ↦ toInf_injective M hM op (n + k) hab)
        _ ≤ ∑ b ∈ Blvl, 2 * lvDeg M op (n + k) b := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hb_mem : toInf M hM op (n + k) b ∈ closedBall (infWeight M hM op) x₀ r := by
              rw [mem_closedBall_iff, hx₀, toInf_dist_eq]
              exact (Finset.mem_filter.mp hb).2
            obtain ⟨b', hb', _, hvw⟩ := hball _ hb_mem
            have hbb' : b' = b := toInf_injective M hM op (n + k) hb'.symm
            subst hbb'
            have hdeg1 := (lvDeg_bounds hM op (n + k) b').1
            linarith
        _ = 2 * ∑ x : LVVert M op (n + k),
              (if x ∈ Blvl then (1 : ℝ) else 0) * lvDeg M op (n + k) x := by
            rw [← Finset.mul_sum]
            congr 1
            simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    have hnot_in_S : ∀ c : CellIdx M op n k, c ∉ S → ∀ u : LVVert M op n,
        embedCell M op n c u ∉ Blvl := by
      intro c hc u hu
      have hdist_le : ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c u) : ℝ) ≤ r :=
        (Finset.mem_filter.mp hu).2
      have hdist_ltR : ((lvGraph M op (n + k)).dist (embedCell M op n c₀ w₀)
          (embedCell M op n c u) : ℝ) < (2 : ℝ) ^ n := by
        rw [hw₀]; linarith
      have hdist_lt : (lvGraph M op (n + k)).dist (embedCell M op n c₀ w₀)
          (embedCell M op n c u) < 2 ^ n := by exact_mod_cast hdist_ltR
      have htouch := touching_cell_of_dist_lt hM op n k c₀ c w₀ u hdist_lt
      exact hc (mem_touchingCells_iff.mpr htouch)
    have hsum_cells : ∑ x : LVVert M op (n + k),
        (if x ∈ Blvl then (1 : ℝ) else 0) * lvDeg M op (n + k) x ≤
        (S.card : ℝ) * (2 * (lvEdgeCount M op n : ℝ)) := by
      rw [lvDeg_sum_add]
      have hrestrict : ∑ c : CellIdx M op n k, ∑ u : LVVert M op n,
            (if embedCell M op n c u ∈ Blvl then (1 : ℝ) else 0) * lvDeg M op n u =
          ∑ c ∈ S, ∑ u : LVVert M op n,
            (if embedCell M op n c u ∈ Blvl then (1 : ℝ) else 0) * lvDeg M op n u := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun c _ hc ↦ ?_
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [ite_eq_right (hnot_in_S c hc u), zero_mul]
      rw [hrestrict]
      calc ∑ c ∈ S, ∑ u : LVVert M op n,
              (if embedCell M op n c u ∈ Blvl then (1 : ℝ) else 0) * lvDeg M op n u
          ≤ ∑ _c ∈ S, ∑ u : LVVert M op n, lvDeg M op n u := by
            refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
            have hdeg_nn : 0 ≤ lvDeg M op n u := by linarith [(lvDeg_bounds hM op n u).1]
            split_ifs <;> linarith
        _ = (S.card : ℝ) * (2 * (lvEdgeCount M op n : ℝ)) := by
            simp_rw [lvDeg_sum_eq_two_mul_edgeCount hM op n]
            simp
    have hScard : (S.card : ℝ) ≤ 4 * (M : ℝ) := by
      exact_mod_cast card_touching_cells_le hM op n k c₀
    have h2n_rpow : ((2 ^ n : ℕ) : ℝ) ^ α ≤ (2 : ℝ) ^ α * r ^ α := by
      have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
      rw [hcast, ← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by positivity) h2n_le hα_pos.le
    calc volumeBall (infWeight M hM op) x₀ r
        ≤ 2 * ((S.card : ℝ) * (2 * (lvEdgeCount M op n : ℝ))) := by linarith
      _ ≤ 2 * ((4 * (M : ℝ)) * (2 * (C₂ * ((2 ^ n : ℕ) : ℝ) ^ α))) := by
          gcongr
          exact (hE n).2
      _ = 16 * (M : ℝ) * C₂ * ((2 ^ n : ℕ) : ℝ) ^ α := by ring
      _ ≤ 16 * (M : ℝ) * C₂ * ((2 : ℝ) ^ α * r ^ α) := by gcongr
      _ = K₂ * r ^ α := by dsimp only [K₂]; ring

end VolumeGrowth

/-! ### Section 3: Discrete $L^2$ Poincaré Inequality $\mathrm{PI}(\beta)$ -/

section PoincareInequality

private lemma sq_cellMean_sub_of_touching {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n k : ℕ)
    (g : LVVert M op (n + k) → ℝ) (c₀ c : CellIdx M op n k)
    (htouch : leftBlock M op n c = leftBlock M op n c₀ ∨
      leftBlock M op n c = rightBlock M op n c₀ ∨
      rightBlock M op n c = leftBlock M op n c₀ ∨
      rightBlock M op n c = rightBlock M op n c₀) :
    (lvCellMean M op n (g ∘ embedCell M op n c) -
      lvCellMean M op n (g ∘ embedCell M op n c₀)) ^ 2 ≤
      2 * lvCellRes M op n *
        (lvDirEnergy M op n (g ∘ embedCell M op n c) +
          lvDirEnergy M op n (g ∘ embedCell M op n c₀)) := by
  have hc := lv_sq_bdyMean_sub_cellMean_le hM op n (g ∘ embedCell M op n c)
  have hc₀ := lv_sq_bdyMean_sub_cellMean_le hM op n (g ∘ embedCell M op n c₀)
  rcases htouch with h | h | h | h
  · have hEq : lvLeftMean M op n (g ∘ embedCell M op n c) =
        lvLeftMean M op n (g ∘ embedCell M op n c₀) := by
      simp only [lvLeftMean_def, Function.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ congrArg g (congrFun (congrArg Subtype.val h) w)
    have h1 := hc.1
    have h2 := hc₀.1
    rw [hEq] at h1
    nlinarith [sq_nonneg ((lvLeftMean M op n (g ∘ embedCell M op n c₀) -
      lvCellMean M op n (g ∘ embedCell M op n c)) +
      (lvLeftMean M op n (g ∘ embedCell M op n c₀) -
      lvCellMean M op n (g ∘ embedCell M op n c₀)))]
  · have hEq : lvLeftMean M op n (g ∘ embedCell M op n c) =
        lvRightMean M op n (g ∘ embedCell M op n c₀) := by
      simp only [lvLeftMean_def, lvRightMean_def, Function.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ congrArg g (congrFun (congrArg Subtype.val h) w)
    have h1 := hc.1
    have h2 := hc₀.2
    rw [hEq] at h1
    nlinarith [sq_nonneg ((lvRightMean M op n (g ∘ embedCell M op n c₀) -
      lvCellMean M op n (g ∘ embedCell M op n c)) +
      (lvRightMean M op n (g ∘ embedCell M op n c₀) -
      lvCellMean M op n (g ∘ embedCell M op n c₀)))]
  · have hEq : lvRightMean M op n (g ∘ embedCell M op n c) =
        lvLeftMean M op n (g ∘ embedCell M op n c₀) := by
      simp only [lvLeftMean_def, lvRightMean_def, Function.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ congrArg g (congrFun (congrArg Subtype.val h) w)
    have h1 := hc.2
    have h2 := hc₀.1
    rw [hEq] at h1
    nlinarith [sq_nonneg ((lvLeftMean M op n (g ∘ embedCell M op n c₀) -
      lvCellMean M op n (g ∘ embedCell M op n c)) +
      (lvLeftMean M op n (g ∘ embedCell M op n c₀) -
      lvCellMean M op n (g ∘ embedCell M op n c₀)))]
  · have hEq : lvRightMean M op n (g ∘ embedCell M op n c) =
        lvRightMean M op n (g ∘ embedCell M op n c₀) := by
      simp only [lvRightMean_def, Function.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ congrArg g (congrFun (congrArg Subtype.val h) w)
    have h1 := hc.2
    have h2 := hc₀.2
    rw [hEq] at h1
    nlinarith [sq_nonneg ((lvRightMean M op n (g ∘ embedCell M op n c₀) -
      lvCellMean M op n (g ∘ embedCell M op n c)) +
      (lvRightMean M op n (g ∘ embedCell M op n c₀) -
      lvCellMean M op n (g ∘ embedCell M op n c₀)))]

private lemma dist_touching_cell_le {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n k : ℕ)
    (c₀ c : CellIdx M op n k) (w₀ u : LVVert M op n)
    (htouch : leftBlock M op n c = leftBlock M op n c₀ ∨
      leftBlock M op n c = rightBlock M op n c₀ ∨
      rightBlock M op n c = leftBlock M op n c₀ ∨
      rightBlock M op n c = rightBlock M op n c₀) :
    (lvGraph M op (n + k)).dist (embedCell M op n c₀ w₀) (embedCell M op n c u) ≤
      4 * 2 ^ n := by
  let b₀ : Fin (lvBdySize M op n) := ⟨0, lvBdySize_pos hM op n⟩
  have hshared : ∃ v₁ v₂ : LVVert M op n,
      embedCell M op n c v₁ = embedCell M op n c₀ v₂ := by
    rcases htouch with h | h | h | h
    · exact ⟨lvLeft b₀, lvLeft b₀, congrFun (congrArg Subtype.val h) b₀⟩
    · exact ⟨lvLeft b₀, lvRight b₀, congrFun (congrArg Subtype.val h) b₀⟩
    · exact ⟨lvRight b₀, lvLeft b₀, congrFun (congrArg Subtype.val h) b₀⟩
    · exact ⟨lvRight b₀, lvRight b₀, congrFun (congrArg Subtype.val h) b₀⟩
  obtain ⟨v₁, v₂, hEq⟩ := hshared
  have htri := (lvGraph_connected hM op (n + k)).dist_triangle
    (u := embedCell M op n c₀ w₀) (v := embedCell M op n c₀ v₂) (w := embedCell M op n c u)
  have hd1 := (embedCell_dist_le hM op n c₀ w₀ v₂).trans (Nat.sub_le _ _)
  have hd2 := (embedCell_dist_le hM op n c v₁ u).trans (Nat.sub_le _ _)
  rw [← hEq] at htri hd1
  have hpow : 2 ^ (n + 1) + 2 ^ (n + 1) = 4 * 2 ^ n := by ring
  omega

/-- Scale-invariant discrete $L^2$ Poincaré inequality $\mathrm{PI}(\beta)$ for the infinite
Laakso–Vicsek graph `(InfVert M hM op, infWeight M hM op)` whenever
$E_n R_n \le C_2 (2^n)^\beta$. -/
theorem infWeight_hasPoincareInequality {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) {β C₂ : ℝ}
    (hβ : 2 ≤ β) (hC₂ : 0 < C₂)
    (hER : ∀ n : ℕ, (lvEdgeCount M op n : ℝ) * lvCellRes M op n ≤
      C₂ * ((2 ^ n : ℕ) : ℝ) ^ β) :
    HasPoincareInequality (infWeight M hM op) β := by
  classical
  have hstd := isStandardWeightedGraph_infWeight hM op
  have hμ := hstd.isWeightedGraph
  have hcw := hstd.hasControlledWeights
  have hconn := hstd.connected
  rw [hasPoincareInequality_iff_finset hμ hcw hconn]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let C_P : ℝ := (24 + 64 * (M : ℝ)) * C₂ * (2 : ℝ) ^ β
  refine ⟨C_P, 8, by positivity, by norm_num, fun f x₀ r hr ↦ ?_⟩
  have hfin_r := finite_closedBall hμ hcw hconn x₀ r
  have hfin_8r := finite_closedBall hμ hcw hconn x₀ (8 * r)
  by_cases hr1 : r < 1
  · have hzero : ∑ x ∈ hfin_r.toFinset,
        (f x - f x₀) ^ 2 * vertexWeight (infWeight M hM op) x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hdist : (graphDist (infWeight M hM op) x₀ x : ℝ) ≤ r :=
        (mem_closedBall_iff _ _ _ _).mp (hfin_r.mem_toFinset.mp hx)
      have hd0 : graphDist (infWeight M hM op) x₀ x = 0 := by
        have : graphDist (infWeight M hM op) x₀ x < 1 := by
          exact_mod_cast (lt_of_le_of_lt hdist hr1)
        omega
      have hx0 : x = x₀ := ((graphDist_eq_zero_iff hconn).mp hd0).symm
      rw [hx0, sub_self, zero_pow two_ne_zero, zero_mul]
    have hle := sum_sq_sub_ballAvg_le_const hμ f hfin_r (f x₀)
    rw [hzero] at hle
    have hrhs_nn : 0 ≤ C_P * r ^ β * ∑ x ∈ hfin_8r.toFinset, ∑ y ∈ hfin_8r.toFinset,
        (f x - f y) ^ 2 * infWeight M hM op x y := by
      refine mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr.le _)) ?_
      exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (sq_nonneg _) (hμ.nonneg x y)
    exact hle.trans hrhs_nn
  · push Not at hr1
    obtain ⟨n, hr_lt, h2n_le⟩ := exists_pow_two_gt_le hr1
    obtain ⟨k, u₀, hx₀, hball⟩ := exists_level_of_closedBall hM op x₀ n (8 * r)
    obtain ⟨c₀, w₀, hw₀⟩ := embedCell_surj hM op n k u₀
    let g : LVVert M op (n + k) → ℝ := fun x ↦ f (toInf M hM op (n + k) x)
    let a : ℝ := lvCellMean M op n (g ∘ embedCell M op n c₀)
    let Blvl : Finset (LVVert M op (n + k)) :=
      Finset.univ.filter fun b ↦ ((lvGraph M op (n + k)).dist u₀ b : ℝ) ≤ r
    let S : Finset (CellIdx M op n k) := touchingCells M op n k c₀
    have hc₀_mem : c₀ ∈ S := mem_touchingCells_iff.mpr (Or.inl rfl)
    have hball_sub : hfin_r.toFinset ⊆ Blvl.image (toInf M hM op (n + k)) := by
      intro y hy
      have hy_r := hfin_r.mem_toFinset.mp hy
      have hy_8r : y ∈ closedBall (infWeight M hM op) x₀ (8 * r) :=
        closedBall_mono _ _ (by linarith) hy_r
      obtain ⟨b, rfl, _, _⟩ := hball y hy_8r
      refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [mem_closedBall_iff, hx₀, toInf_dist_eq] at hy_r
      exact hy_r
    have hlhs1 : ∑ x ∈ hfin_r.toFinset,
        (f x - ballAvg (infWeight M hM op) f x₀ r) ^ 2 * vertexWeight (infWeight M hM op) x ≤
        2 * ∑ x : LVVert M op (n + k),
          (if x ∈ Blvl then (g x - a) ^ 2 else 0) * lvDeg M op (n + k) x := by
      refine (sum_sq_sub_ballAvg_le_const hμ f hfin_r a).trans ?_
      calc ∑ x ∈ hfin_r.toFinset, (f x - a) ^ 2 * vertexWeight (infWeight M hM op) x
          ≤ ∑ x ∈ Blvl.image (toInf M hM op (n + k)),
              (f x - a) ^ 2 * vertexWeight (infWeight M hM op) x :=
            Finset.sum_le_sum_of_subset_of_nonneg hball_sub fun x _ _ ↦
              mul_nonneg (sq_nonneg _) (vertexWeight_nonneg hμ.nonneg x)
        _ = ∑ b ∈ Blvl, (g b - a) ^ 2 *
              vertexWeight (infWeight M hM op) (toInf M hM op (n + k) b) :=
            Finset.sum_image (fun x _ y _ hxy ↦ toInf_injective M hM op (n + k) hxy)
        _ ≤ ∑ b ∈ Blvl, (g b - a) ^ 2 * (2 * lvDeg M op (n + k) b) := by
            refine Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hb_mem : toInf M hM op (n + k) b ∈ closedBall (infWeight M hM op) x₀ (8 * r) := by
              rw [mem_closedBall_iff, hx₀, toInf_dist_eq]
              have hd := (Finset.mem_filter.mp hb).2
              linarith
            obtain ⟨b', hb', _, hvw⟩ := hball _ hb_mem
            have hbb' : b' = b := toInf_injective M hM op (n + k) hb'.symm
            subst hbb'
            linarith [(lvDeg_bounds hM op (n + k) b').1]
        _ = 2 * ∑ x : LVVert M op (n + k),
              (if x ∈ Blvl then (g x - a) ^ 2 else 0) * lvDeg M op (n + k) x := by
            simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
    have hnot_in_S : ∀ c : CellIdx M op n k, c ∉ S → ∀ u : LVVert M op n,
        embedCell M op n c u ∉ Blvl := by
      intro c hc u hu
      have hdist_le : ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c u) : ℝ) ≤ r :=
        (Finset.mem_filter.mp hu).2
      have hdist_ltR : ((lvGraph M op (n + k)).dist (embedCell M op n c₀ w₀)
          (embedCell M op n c u) : ℝ) < (2 : ℝ) ^ n := by
        rw [hw₀]; linarith
      have hdist_lt : (lvGraph M op (n + k)).dist (embedCell M op n c₀ w₀)
          (embedCell M op n c u) < 2 ^ n := by exact_mod_cast hdist_ltR
      have htouch := touching_cell_of_dist_lt hM op n k c₀ c w₀ u hdist_lt
      exact hc (mem_touchingCells_iff.mpr htouch)
    have hcell_bound : ∀ c ∈ S,
        ∑ u : LVVert M op n, (g (embedCell M op n c u) - a) ^ 2 * lvDeg M op n u ≤
        12 * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) *
          lvDirEnergy M op n (g ∘ embedCell M op n c) +
        8 * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) *
          lvDirEnergy M op n (g ∘ embedCell M op n c₀) := by
      intro c hc
      have htouch := mem_touchingCells_iff.mp hc
      let gc := g ∘ embedCell M op n c
      let mc := lvCellMean M op n gc
      have hsplit : ∑ u : LVVert M op n, (gc u - a) ^ 2 * lvDeg M op n u ≤
          2 * (∑ u : LVVert M op n, (gc u - mc) ^ 2 * lvDeg M op n u) +
          2 * (mc - a) ^ 2 * (2 * (lvEdgeCount M op n : ℝ)) := by
        rw [← lvDeg_sum_eq_two_mul_edgeCount hM op n, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hdeg_nn : 0 ≤ lvDeg M op n u := by linarith [(lvDeg_bounds hM op n u).1]
        have hsq : (gc u - a) ^ 2 ≤ 2 * (gc u - mc) ^ 2 + 2 * (mc - a) ^ 2 := by
          nlinarith [sq_nonneg ((gc u - mc) - (mc - a))]
        nlinarith
      have hpoin := lv_cell_poincare hM op n gc
      have hmean : (mc - a) ^ 2 ≤ 2 * lvCellRes M op n *
          (lvDirEnergy M op n gc + lvDirEnergy M op n (g ∘ embedCell M op n c₀)) :=
        sq_cellMean_sub_of_touching hM op n k g c₀ c htouch
      have hEn_nn : (0 : ℝ) ≤ (lvEdgeCount M op n : ℝ) := Nat.cast_nonneg _
      dsimp only [gc, mc, Function.comp_apply] at hsplit hpoin hmean
      nlinarith
    have hsum_cells : ∑ x : LVVert M op (n + k),
        (if x ∈ Blvl then (g x - a) ^ 2 else 0) * lvDeg M op (n + k) x ≤
        (12 + 32 * (M : ℝ)) * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) *
          ∑ c ∈ S, lvDirEnergy M op n (g ∘ embedCell M op n c) := by
      rw [lvDeg_sum_add]
      have hrestrict : ∑ c : CellIdx M op n k, ∑ u : LVVert M op n,
            (if embedCell M op n c u ∈ Blvl then (g (embedCell M op n c u) - a) ^ 2 else 0) *
              lvDeg M op n u =
          ∑ c ∈ S, ∑ u : LVVert M op n,
            (if embedCell M op n c u ∈ Blvl then (g (embedCell M op n c u) - a) ^ 2 else 0) *
              lvDeg M op n u := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun c _ hc ↦ ?_
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [ite_eq_right (hnot_in_S c hc u), zero_mul]
      rw [hrestrict]
      have hdrop : ∑ c ∈ S, ∑ u : LVVert M op n,
            (if embedCell M op n c u ∈ Blvl then (g (embedCell M op n c u) - a) ^ 2 else 0) *
              lvDeg M op n u ≤
          ∑ c ∈ S, ∑ u : LVVert M op n, (g (embedCell M op n c u) - a) ^ 2 * lvDeg M op n u := by
        refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
        have hnn : 0 ≤ (g (embedCell M op n c u) - a) ^ 2 * lvDeg M op n u :=
          mul_nonneg (sq_nonneg _) (by linarith [(lvDeg_bounds hM op n u).1])
        split_ifs <;> linarith
      have hScard : (S.card : ℝ) ≤ 4 * (M : ℝ) := by
        exact_mod_cast card_touching_cells_le hM op n k c₀
      have hc₀_le : lvDirEnergy M op n (g ∘ embedCell M op n c₀) ≤
          ∑ c ∈ S, lvDirEnergy M op n (g ∘ embedCell M op n c) :=
        Finset.single_le_sum (f := fun c ↦ lvDirEnergy M op n (g ∘ embedCell M op n c))
          (fun c _ ↦ lvDirEnergy_nonneg M op n _) hc₀_mem
      have hER_nn : 0 ≤ (lvEdgeCount M op n : ℝ) * lvCellRes M op n :=
        mul_nonneg (Nat.cast_nonneg _) (lvCellRes_pos hM op n).le
      have hE₀_nn : 0 ≤ lvDirEnergy M op n (g ∘ embedCell M op n c₀) :=
        lvDirEnergy_nonneg M op n _
      calc _ ≤ ∑ c ∈ S, (12 * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) *
                lvDirEnergy M op n (g ∘ embedCell M op n c) +
              8 * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) *
                lvDirEnergy M op n (g ∘ embedCell M op n c₀)) :=
            hdrop.trans (Finset.sum_le_sum hcell_bound)
        _ = 12 * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) *
              (∑ c ∈ S, lvDirEnergy M op n (g ∘ embedCell M op n c)) +
            (S.card : ℝ) * (8 * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) *
              lvDirEnergy M op n (g ∘ embedCell M op n c₀)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 12 * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) *
              (∑ c ∈ S, lvDirEnergy M op n (g ∘ embedCell M op n c)) +
            (4 * (M : ℝ)) * (8 * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) *
              ∑ c ∈ S, lvDirEnergy M op n (g ∘ embedCell M op n c)) := by
            gcongr
        _ = (12 + 32 * (M : ℝ)) * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) *
              ∑ c ∈ S, lvDirEnergy M op n (g ∘ embedCell M op n c) := by ring
    let B8 : Finset (LVVert M op (n + k)) :=
      Finset.univ.filter fun b ↦ toInf M hM op (n + k) b ∈ hfin_8r.toFinset
    have hS_in_B8 : ∀ c ∈ S, ∀ u : LVVert M op n, embedCell M op n c u ∈ B8 := by
      intro c hc u
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfin_8r.mem_toFinset.mpr ?_⟩
      rw [mem_closedBall_iff, hx₀, toInf_dist_eq, ← hw₀]
      have htouch := ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ c).mp hc).2
      have hd := dist_touching_cell_le hM op n k c₀ c w₀ u htouch
      have hdR : (((lvGraph M op (n + k)).dist (embedCell M op n c₀ w₀)
          (embedCell M op n c u) : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ n := by exact_mod_cast hd
      linarith
    have henergy_le : ∑ c ∈ S, lvDirEnergy M op n (g ∘ embedCell M op n c) ≤
        ∑ x ∈ hfin_8r.toFinset, ∑ y ∈ hfin_8r.toFinset,
          (f x - f y) ^ 2 * infWeight M hM op x y := by
      let F : LVVert M op (n + k) → LVVert M op (n + k) → ℝ :=
        fun x y ↦ if x ∈ B8 ∧ y ∈ B8 then (g x - g y) ^ 2 else 0
      have h1 : ∑ c ∈ S, lvDirEnergy M op n (g ∘ embedCell M op n c) ≤
          ∑ c : CellIdx M op n k, ∑ u : LVVert M op n, ∑ v : LVVert M op n,
            if lvAdj M op n u v then F (embedCell M op n c u) (embedCell M op n c v) else 0 := by
        calc ∑ c ∈ S, lvDirEnergy M op n (g ∘ embedCell M op n c)
            = ∑ c ∈ S, ∑ u : LVVert M op n, ∑ v : LVVert M op n,
                if lvAdj M op n u v then
                  F (embedCell M op n c u) (embedCell M op n c v) else 0 := by
              refine Finset.sum_congr rfl fun c hc ↦ ?_
              rw [lvDirEnergy_def]
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
              have hF : F (embedCell M op n c u) (embedCell M op n c v) =
                  (g (embedCell M op n c u) - g (embedCell M op n c v)) ^ 2 :=
                ite_eq_left ⟨hS_in_B8 c hc u, hS_in_B8 c hc v⟩
              rw [hF]; rfl
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun c ↦
              Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
                dsimp only [F]; split_ifs <;> [exact sq_nonneg _; exact le_rfl; exact le_rfl]
      rw [← lvSum_add M op n k F] at h1
      have hB8_sub : B8.image (toInf M hM op (n + k)) ⊆ hfin_8r.toFinset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
        exact (Finset.mem_filter.mp hb).2
      have h2 : (∑ x : LVVert M op (n + k), ∑ y : LVVert M op (n + k),
          if lvAdj M op (n + k) x y then F x y else 0) ≤
          ∑ x ∈ B8, ∑ y ∈ B8,
            (g x - g y) ^ 2 * infWeight M hM op (toInf M hM op (n + k) x)
              (toInf M hM op (n + k) y) := by
        have hrew : (∑ x : LVVert M op (n + k), ∑ y : LVVert M op (n + k),
            if lvAdj M op (n + k) x y then F x y else 0) =
            ∑ x ∈ B8, ∑ y ∈ B8,
              if lvAdj M op (n + k) x y then (g x - g y) ^ 2 else 0 := by
          trans (∑ x ∈ B8, ∑ y : LVVert M op (n + k),
            if lvAdj M op (n + k) x y then F x y else 0)
          · symm
            refine Finset.sum_subset (Finset.subset_univ B8) fun x _ hx ↦ ?_
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            have hF : F x y = 0 := ite_eq_right (fun h ↦ hx h.1)
            rw [hF, ite_self]
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            trans (∑ y ∈ B8, if lvAdj M op (n + k) x y then F x y else 0)
            · symm
              refine Finset.sum_subset (Finset.subset_univ B8) fun y _ hy ↦ ?_
              have hF : F x y = 0 := ite_eq_right (fun h ↦ hy h.2)
              rw [hF, ite_self]
            · refine Finset.sum_congr rfl fun y hy ↦ ?_
              have hF : F x y = (g x - g y) ^ 2 := ite_eq_left ⟨hx, hy⟩
              rw [hF]
        rw [hrew]
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hadj : lvAdj M op (n + k) x y
        · rw [ite_eq_left hadj]
          have hw1 : infWeight M hM op (toInf M hM op (n + k) x) (toInf M hM op (n + k) y) = 1 := by
            exact infWeight_eq_one_of (Or.inr ((infAdj_toInf_iff M hM op (n + k) x y).mpr hadj))
          rw [hw1, mul_one]
        · rw [ite_eq_right hadj]
          exact mul_nonneg (sq_nonneg _) (hμ.nonneg _ _)
      have h3 : ∑ x ∈ B8, ∑ y ∈ B8,
            (g x - g y) ^ 2 * infWeight M hM op (toInf M hM op (n + k) x)
              (toInf M hM op (n + k) y) =
          ∑ x ∈ B8.image (toInf M hM op (n + k)), ∑ y ∈ B8.image (toInf M hM op (n + k)),
            (f x - f y) ^ 2 * infWeight M hM op x y := by
        rw [Finset.sum_image (fun x _ y _ hxy ↦ toInf_injective M hM op (n + k) hxy)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_image (fun a _ b _ hab ↦ toInf_injective M hM op (n + k) hab)]
      have h4 : ∑ x ∈ B8.image (toInf M hM op (n + k)), ∑ y ∈ B8.image (toInf M hM op (n + k)),
            (f x - f y) ^ 2 * infWeight M hM op x y ≤
          ∑ x ∈ hfin_8r.toFinset, ∑ y ∈ hfin_8r.toFinset,
            (f x - f y) ^ 2 * infWeight M hM op x y := by
        calc _ ≤ ∑ x ∈ B8.image (toInf M hM op (n + k)), ∑ y ∈ hfin_8r.toFinset,
                (f x - f y) ^ 2 * infWeight M hM op x y :=
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hB8_sub
                fun y _ _ ↦ mul_nonneg (sq_nonneg _) (hμ.nonneg x y)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hB8_sub fun x _ _ ↦
              Finset.sum_nonneg fun y _ ↦ mul_nonneg (sq_nonneg _) (hμ.nonneg x y)
      exact (h1.trans h2).trans (h3.le.trans h4)
    have h2n_rpow : ((2 ^ n : ℕ) : ℝ) ^ β ≤ (2 : ℝ) ^ β * r ^ β := by
      have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
      rw [hcast, ← Real.mul_rpow (by norm_num) hr.le]
      exact Real.rpow_le_rpow (by positivity) h2n_le (by linarith)
    have hER_le : (lvEdgeCount M op n : ℝ) * lvCellRes M op n ≤ C₂ * (2 : ℝ) ^ β * r ^ β :=
      (hER n).trans (by nlinarith)
    have hsum_nn : 0 ≤ ∑ c ∈ S, lvDirEnergy M op n (g ∘ embedCell M op n c) :=
      Finset.sum_nonneg fun c _ ↦ lvDirEnergy_nonneg M op n _
    calc ∑ x ∈ hfin_r.toFinset,
          (f x - ballAvg (infWeight M hM op) f x₀ r) ^ 2 * vertexWeight (infWeight M hM op) x
        ≤ 2 * ((12 + 32 * (M : ℝ)) * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) *
            ∑ c ∈ S, lvDirEnergy M op n (g ∘ embedCell M op n c)) := by linarith
      _ = (24 + 64 * (M : ℝ)) * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) *
            ∑ c ∈ S, lvDirEnergy M op n (g ∘ embedCell M op n c) := by ring
      _ ≤ (24 + 64 * (M : ℝ)) * (C₂ * (2 : ℝ) ^ β * r ^ β) *
            ∑ x ∈ hfin_8r.toFinset, ∑ y ∈ hfin_8r.toFinset,
              (f x - f y) ^ 2 * infWeight M hM op x y := by
          gcongr
      _ = C_P * r ^ β * ∑ x ∈ hfin_8r.toFinset, ∑ y ∈ hfin_8r.toFinset,
            (f x - f y) ^ 2 * infWeight M hM op x y := by dsimp only [C_P]; ring

end PoincareInequality


end PaperLib.ProbabilityTheory.WeightedGraphWalk
