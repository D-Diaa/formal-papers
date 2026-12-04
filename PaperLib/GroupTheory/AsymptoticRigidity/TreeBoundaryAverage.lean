module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundaryMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Cylinder Approximation and Branch Averaging on `TreeBoundary X` (`TreeBoundaryAverage`)

Pure-proofs under standard Lean axioms of cylinder approximation (`exists_finset_cyl_approx`) and
finite branch averaging
(`localAvg`, `avgDepth`, `branchAvg`, `measurable_branchAvg_of_inv`) on `TreeBoundary X` for
`AltTreeGroup X` (`3 ≤ |X|`).
-/

@[expose] public section

open SimpleGraph Topology Filter MeasureTheory
open scoped ENNReal NNReal

namespace Group.BurgerMozes.TreeBoundary

variable {X : Type*} [Fintype X] [DecidableEq X]
/-! ### 1. Cylinder Approximation of Borel Sets -/

section CylinderApprox

/-- Finite refinement of a sphere-`r` finset `S` to a deeper sphere `R ≥ r`. -/
def refineSphere (r R : ℕ) (S : Finset (FreeGroup X)) : Finset (FreeGroup X) :=
  (sphere X R).filter (fun v ↦ parent^[R - r] v ∈ S)

lemma biUnion_cyl_refineSphere {r R : ℕ} (hR : r ≤ R) {S : Finset (FreeGroup X)}
    (hS : ∀ u ∈ S, u ∈ sphere X r) :
    (⋃ v ∈ refineSphere r R S, cyl v) = ⋃ u ∈ S, cyl u := by
  ext ξ
  simp only [Set.mem_iUnion, refineSphere, Finset.mem_filter, mem_sphere_iff, mem_cyl_iff]
  constructor
  · rintro ⟨v, ⟨hnv, hp⟩, hξv⟩
    refine ⟨parent^[R - r] v, hp, ?_⟩
    have hnr : FreeGroup.norm (parent^[R - r] v) = r := mem_sphere_iff.mp (hS _ hp)
    rw [hnr]
    have hpar := parent_iter_ray ξ (R - r) r
    rw [show r + (R - r) = R by omega] at hpar
    rw [hnv] at hξv
    rw [hξv] at hpar
    exact hpar.symm
  · rintro ⟨u, hu, hξu⟩
    have hnu : FreeGroup.norm u = r := mem_sphere_iff.mp (hS u hu)
    refine ⟨ray ξ R, ⟨norm_ray ξ R, ?_⟩, by rw [norm_ray]⟩
    have hpar := parent_iter_ray ξ (R - r) r
    rw [show r + (R - r) = R by omega] at hpar
    rw [hpar, ← hnu, hξu]
    exact hu

lemma biUnion_cyl_sdiff_sphere (r : ℕ) (S : Finset (FreeGroup X))
    (hS : ∀ u ∈ S, u ∈ sphere X r) :
    (⋃ u ∈ (sphere X r) \ S, cyl u) = (⋃ u ∈ S, cyl u)ᶜ := by
  ext ξ
  simp only [Set.mem_iUnion, Finset.mem_sdiff, Set.mem_compl_iff]
  constructor
  · rintro ⟨u, ⟨huS, huNot⟩, hξu⟩ ⟨v, hv, hξv⟩
    have hnu : FreeGroup.norm u = r := mem_sphere_iff.mp huS
    have hnv : FreeGroup.norm v = r := mem_sphere_iff.mp (hS v hv)
    have heq : u = v := by
      rw [mem_cyl_iff, hnu] at hξu
      rw [mem_cyl_iff, hnv] at hξv
      exact hξu.symm.trans hξv
    exact huNot (heq ▸ hv)
  · intro hnot
    have hmem : ξ ∈ ⋃ u ∈ sphere X r, cyl u := by rw [iUnion_cyl_sphere]; trivial
    rcases Set.mem_iUnion₂.mp hmem with ⟨u, hu, hξu⟩
    refine ⟨u, ⟨hu, fun huS ↦ hnot ⟨u, huS, hξu⟩⟩, hξu⟩

/-- Every Borel subset of `TreeBoundary X` is approximated in `visualMeasure X` by a finite union
of cylinders of equal depth. -/
theorem exists_finset_cyl_approx (hX : 1 ≤ Fintype.card X)
    {A : Set (TreeBoundary X)} (hA : MeasurableSet A)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (r : ℕ) (S : Finset (FreeGroup X)),
      (∀ v ∈ S, v ∈ sphere X r) ∧
      visualMeasure X (symmDiff A (⋃ v ∈ S, cyl v)) < ε := by
  have _ := isProbabilityMeasure_visualMeasure hX
  let μ := visualMeasure X
  let P : Set (TreeBoundary X) → Prop := fun B ↦
    MeasurableSet B ∧ ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ (r : ℕ) (S : Finset (FreeGroup X)),
        (∀ v ∈ S, v ∈ sphere X r) ∧ μ (symmDiff B (⋃ v ∈ S, cyl v)) < δ
  let 𝒞 : MeasurableSpace (TreeBoundary X) :=
    { MeasurableSet' := P
      measurableSet_empty := ⟨MeasurableSet.empty, fun δ hδ ↦ ⟨0, ∅, by simp, by simpa using hδ⟩⟩
      measurableSet_compl := fun B ⟨hBm, hB⟩ ↦
        ⟨hBm.compl, fun δ hδ ↦ by
          obtain ⟨r, S, hS, hlt⟩ := hB δ hδ
          refine ⟨r, (sphere X r) \ S, fun v hv ↦ (Finset.mem_sdiff.mp hv).1, ?_⟩
          have hsymm : symmDiff Bᶜ (⋃ u ∈ S, cyl u)ᶜ = symmDiff B (⋃ u ∈ S, cyl u) := by
            ext ξ; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto
          rw [biUnion_cyl_sdiff_sphere r S hS, hsymm]
          exact hlt⟩
      measurableSet_iUnion := fun f hf ↦
        ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, fun δ hδ ↦ by
          let U := ⋃ n, f n
          let U_tail : ℕ → Set (TreeBoundary X) := fun N ↦ U \ (⋃ n < N, f n)
          have hanti : Antitone U_tail := fun m n hmn ξ hξ ↦
            ⟨hξ.1, fun h ↦ hξ.2 (by
              rcases Set.mem_iUnion₂.mp h with ⟨k, hk, hfk⟩
              exact Set.mem_iUnion₂.mpr ⟨k, lt_of_lt_of_le hk hmn, hfk⟩)⟩
          have hnull_meas : ∀ N, NullMeasurableSet (U_tail N) μ := fun N ↦
            ((MeasurableSet.iUnion fun n ↦ (hf n).1).diff
              (MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ (hf n).1)).nullMeasurableSet
          have hinter : (⋂ N, U_tail N) = ∅ := by
            ext ξ
            simp only [Set.mem_iInter, U_tail, Set.mem_sdiff, Set.mem_iUnion,
              Set.mem_empty_iff_false, iff_false, not_forall]
            by_cases hU : ξ ∈ U
            · rcases Set.mem_iUnion.mp hU with ⟨n, hfn⟩
              exact ⟨n + 1, fun h ↦ h.2 ⟨n, Nat.lt_succ_self n, hfn⟩⟩
            · exact ⟨0, fun h ↦ hU h.1⟩
          have htend := tendsto_measure_iInter_atTop hnull_meas hanti ⟨0, measure_ne_top μ _⟩
          rw [hinter, measure_empty] at htend
          let δ₀ : ℝ≥0∞ := min 1 δ
          have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one hδ
          have hδ₀_top : δ₀ ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top)
          have hhalf_pos : 0 < δ₀ / 2 :=
            ENNReal.div_pos_iff.mpr ⟨ne_of_gt hδ₀_pos, ENNReal.ofNat_ne_top⟩
          obtain ⟨N₀, hN₀⟩ := (ENNReal.tendsto_atTop_zero.mp htend) (δ₀ / 2) hhalf_pos
          let N := N₀ + 1
          have htail_lt : μ (U_tail N) ≤ δ₀ / 2 := hN₀ N (Nat.le_succ N₀)
          have hstep_pos : 0 < δ₀ / (2 * (N + 1 : ℕ)) :=
            ENNReal.div_pos_iff.mpr ⟨ne_of_gt hδ₀_pos,
              ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)⟩
          choose r_f S_f hS_f hlt_f using fun n ↦ (hf n).2 (δ₀ / (2 * (N + 1 : ℕ))) hstep_pos
          let R := (Finset.range N).sup r_f
          let S_ref : ℕ → Finset (FreeGroup X) := fun n ↦ refineSphere (r_f n) R (S_f n)
          let S := (Finset.range N).biUnion S_ref
          refine ⟨R, S, ?_, ?_⟩
          · intro v hv
            rcases Finset.mem_biUnion.mp hv with ⟨n, _, hvn⟩
            exact (Finset.mem_filter.mp hvn).1
          · have hE_eq : (⋃ v ∈ S, cyl v) = ⋃ n ∈ Finset.range N, ⋃ v ∈ S_f n, cyl v := by
              ext ξ
              simp only [S, Set.mem_iUnion, Finset.mem_biUnion]
              constructor
              · rintro ⟨v, ⟨n, hn, hv⟩, hξv⟩
                have hle : r_f n ≤ R := Finset.le_sup (f := r_f) hn
                have hmem : ξ ∈ ⋃ w ∈ S_ref n, cyl w := Set.mem_iUnion₂.mpr ⟨v, hv, hξv⟩
                rw [biUnion_cyl_refineSphere hle (hS_f n)] at hmem
                rcases Set.mem_iUnion₂.mp hmem with ⟨u, hu, hξu⟩
                exact ⟨n, hn, u, hu, hξu⟩
              · rintro ⟨n, hn, u, hu, hξu⟩
                have hle : r_f n ≤ R := Finset.le_sup (f := r_f) hn
                have hmem : ξ ∈ ⋃ w ∈ S_f n, cyl w := Set.mem_iUnion₂.mpr ⟨u, hu, hξu⟩
                rw [← biUnion_cyl_refineSphere hle (hS_f n)] at hmem
                rcases Set.mem_iUnion₂.mp hmem with ⟨v, hv, hξv⟩
                exact ⟨v, ⟨n, hn, hv⟩, hξv⟩
            have hsub : symmDiff U (⋃ v ∈ S, cyl v) ⊆
                U_tail N ∪ ⋃ n ∈ Finset.range N, symmDiff (f n) (⋃ v ∈ S_f n, cyl v) := by
              rw [hE_eq]
              intro ξ hξ
              rcases hξ with ⟨hU, hnotE⟩ | ⟨hE, hnotU⟩
              · by_cases hlt : ∃ n < N, ξ ∈ f n
                · rcases hlt with ⟨n, hn, hfn⟩
                  refine Or.inr (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, Or.inl ⟨hfn, ?_⟩⟩)
                  intro hEn
                  exact hnotE (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, hEn⟩)
                · refine Or.inl ⟨hU, ?_⟩
                  intro hmem
                  rcases Set.mem_iUnion₂.mp hmem with ⟨n, hn, hfn⟩
                  exact hlt ⟨n, hn, hfn⟩
              · rcases Set.mem_iUnion₂.mp hE with ⟨n, hn, hEn⟩
                refine Or.inr (Set.mem_iUnion₂.mpr ⟨n, hn, Or.inr ⟨hEn, ?_⟩⟩)
                intro hfn
                exact hnotU (Set.mem_iUnion.mpr ⟨n, hfn⟩)
            have hsum_lt :
                ∑ n ∈ Finset.range N, μ (symmDiff (f n) (⋃ v ∈ S_f n, cyl v)) < δ₀ / 2 := by
              have h1 : ∑ n ∈ Finset.range N, μ (symmDiff (f n) (⋃ v ∈ S_f n, cyl v)) ≤
                  ∑ _n ∈ Finset.range N, (δ₀ / (2 * (N + 1 : ℕ))) :=
                Finset.sum_le_sum fun n _ ↦ le_of_lt (hlt_f n)
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
              refine lt_of_le_of_lt h1 ?_
              have hstep_ne_top : δ₀ / (2 * ((N + 1 : ℕ) : ℝ≥0∞)) ≠ ∞ :=
                ENNReal.div_ne_top hδ₀_top (by positivity)
              have hmul : (N : ℝ≥0∞) * (δ₀ / (2 * ((N + 1 : ℕ) : ℝ≥0∞))) <
                  ((N + 1 : ℕ) : ℝ≥0∞) * (δ₀ / (2 * ((N + 1 : ℕ) : ℝ≥0∞))) := by
                simpa [mul_comm] using ENNReal.mul_lt_mul_right (ne_of_gt hstep_pos) hstep_ne_top
                  (by exact_mod_cast Nat.lt_succ_self N : (N : ℝ≥0∞) < ((N + 1 : ℕ) : ℝ≥0∞))
              refine lt_of_lt_of_le hmul (le_of_eq ?_)
              calc ((N + 1 : ℕ) : ℝ≥0∞) * (δ₀ / (2 * ((N + 1 : ℕ) : ℝ≥0∞)))
                  = ((N + 1 : ℕ) : ℝ≥0∞) * (((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * (δ₀ / 2)) := by
                      rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num))
                        (Or.inl ENNReal.ofNat_ne_top), ENNReal.div_eq_inv_mul]
                      ring
                _ = δ₀ / 2 := by
                      rw [← mul_assoc,
                        ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _),
                        one_mul]
            have hle_union :=
              (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
            have hbi : μ (⋃ n ∈ Finset.range N, symmDiff (f n) (⋃ v ∈ S_f n, cyl v)) ≤
                ∑ n ∈ Finset.range N, μ (symmDiff (f n) (⋃ v ∈ S_f n, cyl v)) :=
              measure_biUnion_finset_le _ _
            have htot : μ (symmDiff U (⋃ v ∈ S, cyl v)) < δ₀ / 2 + δ₀ / 2 := by
              have hle2 : μ (symmDiff U (⋃ v ∈ S, cyl v)) ≤
                  μ (U_tail N) + ∑ n ∈ Finset.range N, μ (symmDiff (f n) (⋃ v ∈ S_f n, cyl v)) :=
                hle_union.trans (add_le_add le_rfl hbi)
              exact lt_of_le_of_lt hle2 (ENNReal.add_lt_add_of_le_of_lt
                (measure_ne_top μ _) htail_lt hsum_lt)
            rw [ENNReal.add_halves] at htot
            exact lt_of_lt_of_le htot (min_le_right _ _)⟩ }
  have hle : instMeasurableSpaceTreeBoundary ≤ 𝒞 := by
    rw [show (instMeasurableSpaceTreeBoundary : MeasurableSpace (TreeBoundary X)) =
      MeasurableSpace.generateFrom (Set.range (cyl (X := X))) from borel_eq_generateFrom_cyl]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨u, rfl⟩
    refine ⟨measurableSet_cyl u, fun δ hδ ↦ ⟨FreeGroup.norm u, {u}, ?_, ?_⟩⟩
    · intro v hv
      rw [Finset.mem_singleton.mp hv]
      exact mem_sphere_iff.mpr rfl
    · simpa using hδ
  exact (hle A hA).2 ε hε

end CylinderApprox

/-! ### 2. Children, Finite Local Averaging, and `ℱ`-Measurability of `branchAvg` -/

section BranchAveraging

/-- The finite set of children of a vertex `u : FreeGroup X` in the rooted Cayley tree. -/
def children (u : FreeGroup X) : Finset (FreeGroup X) :=
  (sphere X (FreeGroup.norm u + 1)).filter (fun w ↦ parent w = u)

@[simp] lemma mem_children_iff {u w : FreeGroup X} :
    w ∈ children u ↔ FreeGroup.norm w = FreeGroup.norm u + 1 ∧ parent w = u := by
  simp [children, mem_sphere_iff]

lemma children_one : children (1 : FreeGroup X) = sphere X 1 := by
  ext w
  simp only [mem_children_iff, FreeGroup.norm_one, zero_add, mem_sphere_iff, and_iff_left_iff_imp]
  intro hw
  have hne : w ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at hw; omega
  have hnp := norm_parent_add_one hne
  exact FreeGroup.norm_eq_zero.mp (by omega)

lemma ne_one_of_mem_children {u w : FreeGroup X} (hw : w ∈ children u) : w ≠ 1 := by
  have h := (mem_children_iff.mp hw).1
  rintro rfl
  rw [FreeGroup.norm_one] at h
  omega

lemma cyl_eq_biUnion_children (u : FreeGroup X) :
    cyl u = ⋃ w ∈ children u, cyl w := by
  have h := cyl_eq_biUnion_sphere u (r := FreeGroup.norm u + 1) (Nat.le_succ _)
  simpa [children, Nat.add_sub_cancel_left] using h

lemma mem_children_iff_adj_ne_parent {u w : FreeGroup X} (hu : u ≠ 1) :
    w ∈ children u ↔ (freeCayleyTree X).Adj u w ∧ w ≠ parent u := by
  constructor
  · intro hw
    rcases mem_children_iff.mp hw with ⟨hnw, hpw⟩
    have hw1 : w ≠ 1 := ne_one_of_mem_children hw
    have hadj : (freeCayleyTree X).Adj u w := by
      have := adj_parent hw1
      rw [hpw] at this
      exact this.symm
    have hnp := norm_parent_add_one hu
    refine ⟨hadj, fun heq ↦ ?_⟩
    rw [heq] at hnw
    omega
  · rintro ⟨hadj, hne⟩
    have hdiff := wordDist_adj_diff_one hadj (1 : FreeGroup X)
    have hdu : wordDist u 1 = FreeGroup.norm u := by rw [wordDist_comm]; simp [wordDist]
    have hdw : wordDist w 1 = FreeGroup.norm w := by rw [wordDist_comm]; simp [wordDist]
    rw [hdu, hdw] at hdiff
    rcases hdiff with hinc | hdec
    · exact mem_children_iff.mpr ⟨hinc, (parent_unique hadj.symm (by omega)).symm⟩
    · exfalso
      exact hne (parent_unique hadj (by omega))

lemma card_children_ne_one {u : FreeGroup X} (hu : u ≠ 1) :
    (children u).card = 2 * Fintype.card X - 1 := by
  let S : Finset (X × Bool) := Finset.univ.erase (parentColor u hu)
  have hcardS : S.card = 2 * Fintype.card X - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, mul_comm]
  rw [← hcardS]
  refine Finset.card_bij
    (fun w hw ↦ freeCayleyColor X u ⟨w, ((mem_children_iff_adj_ne_parent hu).mp hw).1⟩)
    ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro heq
    rw [parentColor_def] at heq
    have hval := congrArg Subtype.val ((freeCayleyColor X u).injective heq)
    exact ((mem_children_iff_adj_ne_parent hu).mp hw).2 hval
  · intro w₁ hw₁ w₂ hw₂ heq
    exact congrArg Subtype.val ((freeCayleyColor X u).injective heq)
  · intro c hc
    rw [Finset.mem_erase] at hc
    let nbr := (freeCayleyColor X u).symm c
    have hne : nbr.1 ≠ parent u := by
      intro heq
      apply hc.1
      rw [parentColor_def]
      have hsub : nbr = ⟨parent u, adj_parent hu⟩ := Subtype.ext heq
      simpa [nbr, hsub] using ((freeCayleyColor X u).apply_symm_apply c).symm
    refine ⟨nbr.1, (mem_children_iff_adj_ne_parent hu).mpr ⟨nbr.2, hne⟩, ?_⟩
    exact (freeCayleyColor X u).apply_symm_apply c

omit [Fintype X] in
lemma parent_iter_of_inBranch {u : FreeGroup X} (hu : u ≠ 1) :
    ∀ k : ℕ, ∀ v : FreeGroup X, FreeGroup.norm v = FreeGroup.norm u + k →
      inBranch (parent u) u v → parent^[k] v = u
  | 0, v, hnv, hb => by
    simp only [Function.iterate_zero, id_eq]
    exact (inBranch_parent_eq_iff hu (by omega)).mp hb
  | k + 1, v, hnv, hb => by
    have hv1 : v ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at hnv; omega
    have hvu : v ≠ u := by rintro rfl; omega
    have hnp := norm_parent_add_one hv1
    have hpar_in : inBranch (parent u) u (parent v) := by
      rcases inBranch_or_symm (adj_parent hu).symm (parent v) with h | h
      · exact h
      · exfalso
        have hsplit := wordDist_eq_of_inBranch (adj_parent hu) h hb
        have hdist1 : wordDist (parent v) v = 1 :=
          wordDist_eq_one_iff_adj.mpr (adj_parent hv1).symm
        have hduv : 0 < wordDist u v := by
          by_contra h0
          have hzero : wordDist u v = 0 := by omega
          have heq : u⁻¹ * v = 1 := FreeGroup.norm_eq_zero.mp (by simpa [wordDist] using hzero)
          exact hvu (inv_mul_eq_one.mp heq).symm
        omega
    rw [Function.iterate_succ_apply]
    exact parent_iter_of_inBranch hu k (parent v) (by omega) hpar_in

omit [Fintype X] in
lemma not_inBranch_ray_of_not_mem_cyl {u : FreeGroup X} (hu : u ≠ 1)
    {ξ : TreeBoundary X} (hξ : ξ ∉ cyl u) {m : ℕ} (hm : FreeGroup.norm u ≤ m) :
    ¬ inBranch (parent u) u (ray ξ m) := by
  intro hb
  have hpar := parent_iter_of_inBranch hu (m - FreeGroup.norm u) (ray ξ m)
    (by rw [norm_ray]; omega) hb
  have hray := parent_iter_ray ξ (m - FreeGroup.norm u) (FreeGroup.norm u)
  rw [show FreeGroup.norm u + (m - FreeGroup.norm u) = m by omega, hpar] at hray
  exact hξ (mem_cyl_iff.mpr hray.symm)

lemma branchShift_smul_eq_of_not_mem_cyl {u : FreeGroup X} (hu : u ≠ 1)
    {τ : Equiv.Perm (X × Bool)} (hτ : τ ∈ alternatingGroup (X × Bool))
    (hfix : τ (parentColor u hu) = parentColor u hu)
    {ξ : TreeBoundary X} (hξ : ξ ∉ cyl u) :
    AltTreeGroup.branchShift u hu τ hτ hfix • ξ = ξ := by
  let g := AltTreeGroup.branchShift u hu τ hτ hfix
  have hg1 : FreeGroup.norm (g 1) = 0 := by
    rw [AltTreeGroup.branchShift_one hu hτ hfix, FreeGroup.norm_one]
  refine (eq_smul_of_eventually (M := FreeGroup.norm u) fun m hm ↦ ?_).symm
  have hnot := not_inBranch_ray_of_not_mem_cyl hu hξ hm
  have hfix_m : g (ray ξ m) = ray ξ m :=
    AltTreeGroup.branchShift_apply_of_not_inBranch hu hτ hfix hnot
  rw [hfix_m, norm_ray]

lemma branchShift_mem_ballStab_zero {u : FreeGroup X} (hu : u ≠ 1)
    {τ : Equiv.Perm (X × Bool)} (hτ : τ ∈ alternatingGroup (X × Bool))
    (hfix : τ (parentColor u hu) = parentColor u hu) :
    AltTreeGroup.branchShift u hu τ hτ hfix ∈ AltTreeGroup.ballStab X 0 :=
  AltTreeGroup.ballStab_antitone (Nat.zero_le _)
    (AltTreeGroup.branchShift_mem_ballStab hu hτ hfix)

lemma branchShift_maps_children {u : FreeGroup X} (hu : u ≠ 1)
    {τ : Equiv.Perm (X × Bool)} (hτ : τ ∈ alternatingGroup (X × Bool))
    (hfix : τ (parentColor u hu) = parentColor u hu)
    {w : FreeGroup X} (hw : w ∈ children u) :
    AltTreeGroup.branchShift u hu τ hτ hfix w ∈ children u := by
  let g := AltTreeGroup.branchShift u hu τ hτ hfix
  rcases (mem_children_iff_adj_ne_parent hu).mp hw with ⟨hadj, hne⟩
  have hgu : g u = u := AltTreeGroup.branchShift_apply_self hu hτ hfix
  have hgp : g (parent u) = parent u :=
    AltTreeGroup.branchShift_apply_of_not_inBranch hu hτ hfix not_inBranch_base
  refine (mem_children_iff_adj_ne_parent hu).mpr ⟨?_, ?_⟩
  · have hgw : (freeCayleyTree X).Adj (g u) (g w) := g.map_adj.mpr hadj
    rwa [hgu] at hgw
  · intro heq
    rw [← hgp] at heq
    exact hne (g.toIso.injective heq)

/-- `Fintype` instance on the point stabilizer `altPointStab c` in `alternatingGroup (X × Bool)`. -/
noncomputable instance instFintypeAltPointStab (c : X × Bool) : Fintype (altPointStab c) :=
  Fintype.ofFinite _

/-- One-level local averaging over `branchShift u` at a non-root vertex `u ≠ 1`. -/
noncomputable def localAvg (u : FreeGroup X) (hu : u ≠ 1) (f : TreeBoundary X → ℝ)
    (ξ : TreeBoundary X) : ℝ :=
  ((Fintype.card (altPointStab (parentColor u hu)) : ℝ)⁻¹) *
    ∑ τ : altPointStab (parentColor u hu),
      f (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2 (AltTreeGroup.altPointStab_apply τ) • ξ)

lemma localAvg_add (u : FreeGroup X) (hu : u ≠ 1) (f₁ f₂ : TreeBoundary X → ℝ) :
    localAvg u hu (fun ξ ↦ f₁ ξ + f₂ ξ) = fun ξ ↦ localAvg u hu f₁ ξ + localAvg u hu f₂ ξ := by
  funext ξ
  simp [localAvg, Finset.sum_add_distrib, mul_add]

lemma localAvg_smul (u : FreeGroup X) (hu : u ≠ 1) (c : ℝ) (f : TreeBoundary X → ℝ) :
    localAvg u hu (fun ξ ↦ c * f ξ) = fun ξ ↦ c * localAvg u hu f ξ := by
  funext ξ
  simp only [localAvg, ← Finset.mul_sum]
  ring

lemma localAvg_eq_of_not_mem_cyl {u : FreeGroup X} (hu : u ≠ 1) (f : TreeBoundary X → ℝ)
    {ξ : TreeBoundary X} (hξ : ξ ∉ cyl u) :
    localAvg u hu f ξ = f ξ := by
  unfold localAvg
  have hpos : (Fintype.card (altPointStab (parentColor u hu)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ τ : altPointStab (parentColor u hu),
      f (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2 (AltTreeGroup.altPointStab_apply τ) • ξ)) =
      (Fintype.card (altPointStab (parentColor u hu)) : ℝ) * f ξ := by
    have heq : ∀ τ : altPointStab (parentColor u hu),
        f (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2 (AltTreeGroup.altPointStab_apply τ) • ξ) =
          f ξ := fun τ ↦ by
      rw [branchShift_smul_eq_of_not_mem_cyl hu τ.1.2 (AltTreeGroup.altPointStab_apply τ) hξ]
    simp [heq]
  rw [hsum, inv_mul_cancel_left₀ hpos]

lemma localAvg_eq_on_cyl_of_eq_on {u : FreeGroup X} (hu : u ≠ 1)
    {f₁ f₂ : TreeBoundary X → ℝ} (hagree : ∀ ξ ∈ cyl u, f₁ ξ = f₂ ξ)
    {ξ : TreeBoundary X} (hξ : ξ ∈ cyl u) :
    localAvg u hu f₁ ξ = localAvg u hu f₂ ξ := by
  unfold localAvg
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ hagree _ ?_
  let g := AltTreeGroup.branchShift u hu τ.1.1 τ.1.2 (AltTreeGroup.altPointStab_apply τ)
  have hk := branchShift_mem_ballStab_zero hu τ.1.2 (AltTreeGroup.altPointStab_apply τ)
  have hself : g u = u := AltTreeGroup.branchShift_apply_self hu τ.1.2
    (AltTreeGroup.altPointStab_apply τ)
  have hmem : g • ξ ∈ (fun η : TreeBoundary X ↦ g • η) '' cyl u := ⟨ξ, hξ, rfl⟩
  rwa [smul_image_cyl_of_ballStab_zero hk, hself] at hmem

lemma localAvg_measurable {ℱ : MeasurableSpace (TreeBoundary X)}
    (hℱ_inv : ∀ (g : AltTreeGroup X) (A : Set (TreeBoundary X)),
      MeasurableSet[ℱ] A → MeasurableSet[ℱ] ((fun ξ ↦ g • ξ) ⁻¹' A))
    {u : FreeGroup X} (hu : u ≠ 1) {f : TreeBoundary X → ℝ} (hf : Measurable[ℱ] f) :
    Measurable[ℱ] (localAvg u hu f) := by
  unfold localAvg
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun τ _ ↦ ?_) _
  exact hf.comp fun s hs ↦ hℱ_inv _ s hs

lemma localAvg_l1_contraction (hX : 1 ≤ Fintype.card X) {u : FreeGroup X} (hu : u ≠ 1)
    {f₁ f₂ : TreeBoundary X → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    ∫⁻ ξ, ENNReal.ofReal |localAvg u hu f₁ ξ - localAvg u hu f₂ ξ| ∂(visualMeasure X) ≤
      ∫⁻ ξ, ENNReal.ofReal |f₁ ξ - f₂ ξ| ∂(visualMeasure X) := by
  let G := altPointStab (parentColor u hu)
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hcard_ne0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := G)
  have hcard_top : (Fintype.card G : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hpt : ∀ ξ : TreeBoundary X,
      ENNReal.ofReal |localAvg u hu f₁ ξ - localAvg u hu f₂ ξ| ≤
        (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ τ : G,
          ENNReal.ofReal |f₁ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
            (AltTreeGroup.altPointStab_apply τ) • ξ) -
            f₂ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
            (AltTreeGroup.altPointStab_apply τ) • ξ)| := fun ξ ↦ by
    have hdiff : localAvg u hu f₁ ξ - localAvg u hu f₂ ξ =
        (Fintype.card G : ℝ)⁻¹ * ∑ τ : G,
          (f₁ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
            (AltTreeGroup.altPointStab_apply τ) • ξ) -
            f₂ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
            (AltTreeGroup.altPointStab_apply τ) • ξ)) := by
      simp only [localAvg, Finset.sum_sub_distrib, mul_sub]
      rfl
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    have htri : |∑ τ : G, (f₁ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
          (AltTreeGroup.altPointStab_apply τ) • ξ) -
          f₂ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
          (AltTreeGroup.altPointStab_apply τ) • ξ))| ≤
        ∑ τ : G, |f₁ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
          (AltTreeGroup.altPointStab_apply τ) • ξ) -
          f₂ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
          (AltTreeGroup.altPointStab_apply τ) • ξ)| := Finset.abs_sum_le_sum_abs _ _
    have hle1 : ENNReal.ofReal ((Fintype.card G : ℝ)⁻¹ *
        |∑ τ : G, (f₁ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
          (AltTreeGroup.altPointStab_apply τ) • ξ) -
          f₂ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
          (AltTreeGroup.altPointStab_apply τ) • ξ))|) ≤
        ENNReal.ofReal ((Fintype.card G : ℝ)⁻¹ *
          ∑ τ : G, |f₁ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
          (AltTreeGroup.altPointStab_apply τ) • ξ) -
          f₂ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
          (AltTreeGroup.altPointStab_apply τ) • ξ)|) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hcard_pos.le))
    refine hle1.trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hcard_pos.le),
      ENNReal.ofReal_inv_of_pos hcard_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  refine (lintegral_mono hpt).trans ?_
  have hmeas_τ : ∀ τ : G,
      Measurable (fun a : TreeBoundary X ↦ ENNReal.ofReal
        |f₁ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2 (AltTreeGroup.altPointStab_apply τ) • a) -
         f₂ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2 (AltTreeGroup.altPointStab_apply τ) • a)|) :=
    fun τ ↦ ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp
        ((hf₁.comp (continuous_const_smul _).measurable).sub
          (hf₂.comp (continuous_const_smul _).measurable)))
  rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun τ _ ↦ hmeas_τ τ)]
  rw [lintegral_finsetSum _ fun τ _ ↦ hmeas_τ τ]
  have hterm : ∀ τ : G,
      ∫⁻ ξ, ENNReal.ofReal |f₁ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
          (AltTreeGroup.altPointStab_apply τ) • ξ) -
          f₂ (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
          (AltTreeGroup.altPointStab_apply τ) • ξ)| ∂(visualMeasure X) =
        ∫⁻ ξ, ENNReal.ofReal |f₁ ξ - f₂ ξ| ∂(visualMeasure X) := fun τ ↦ by
    let g := AltTreeGroup.branchShift u hu τ.1.1 τ.1.2 (AltTreeGroup.altPointStab_apply τ)
    have hmap := map_smul_visualMeasure_of_ballStab_zero hX
      (branchShift_mem_ballStab_zero hu τ.1.2 (AltTreeGroup.altPointStab_apply τ))
    have hmeas : Measurable (fun ξ : TreeBoundary X ↦ ENNReal.ofReal |f₁ ξ - f₂ ξ|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hf₁.sub hf₂))
    have h := lintegral_map hmeas (continuous_const_smul g).measurable (μ := visualMeasure X)
    rw [hmap] at h
    exact h.symm
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hcard_ne0 hcard_top, one_mul]

lemma localAvg_indicator_child (hX : 3 ≤ Fintype.card X) {u w : FreeGroup X} (hu : u ≠ 1)
    (hw : w ∈ children u) :
    localAvg u hu (Set.indicator (cyl w) (1 : TreeBoundary X → ℝ)) =
      fun ξ ↦ ((2 * Fintype.card X - 1 : ℝ)⁻¹) *
        Set.indicator (cyl u) (1 : TreeBoundary X → ℝ) ξ := by
  let G := altPointStab (parentColor u hu)
  funext ξ
  by_cases hξu : ξ ∈ cyl u
  · have hcov : ξ ∈ ⋃ w' ∈ children u, cyl w' := by rwa [← cyl_eq_biUnion_children]
    rcases Set.mem_iUnion₂.mp hcov with ⟨w₀, hw₀, hξw₀⟩
    have hcolor_eq : ∀ τ : G,
        (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2 (AltTreeGroup.altPointStab_apply τ) • ξ ∈
          cyl w) ↔
          AltTreeGroup.branchShift u hu τ.1.1 τ.1.2 (AltTreeGroup.altPointStab_apply τ) w₀ = w := by
      intro τ
      let g := AltTreeGroup.branchShift u hu τ.1.1 τ.1.2 (AltTreeGroup.altPointStab_apply τ)
      have hk := branchShift_mem_ballStab_zero hu τ.1.2 (AltTreeGroup.altPointStab_apply τ)
      have hgw₀ : g • ξ ∈ cyl (g w₀) := by
        have hmem : g • ξ ∈ (fun η : TreeBoundary X ↦ g • η) '' cyl w₀ := ⟨ξ, hξw₀, rfl⟩
        rwa [smul_image_cyl_of_ballStab_zero hk] at hmem
      have hnw : FreeGroup.norm w = FreeGroup.norm u + 1 := (mem_children_iff.mp hw).1
      have hngw₀ : FreeGroup.norm (g w₀) = FreeGroup.norm u + 1 :=
        (mem_children_iff.mp (branchShift_maps_children hu τ.1.2
          (AltTreeGroup.altPointStab_apply τ) hw₀)).1
      constructor
      · intro hmem
        by_contra hne
        exact Set.disjoint_left.mp (cyl_disjoint_of_norm_eq (hngw₀.trans hnw.symm) hne) hgw₀ hmem
      · intro heq
        rwa [heq] at hgw₀
    have hcount_eq : ∀ w₁ ∈ children u, ∀ w₂ ∈ children u,
        (∑ τ : G, if AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
            (AltTreeGroup.altPointStab_apply τ) w₀ = w₁ then (1 : ℝ) else 0) =
          (∑ τ : G, if AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
            (AltTreeGroup.altPointStab_apply τ) w₀ = w₂ then (1 : ℝ) else 0) := by
      intro w₁ hw₁ w₂ hw₂
      have h1 := (mem_children_iff_adj_ne_parent hu).mp hw₁
      have h2 := (mem_children_iff_adj_ne_parent hu).mp hw₂
      have hc1 : freeCayleyColor X u ⟨w₁, h1.1⟩ ≠ parentColor u hu := by
        intro heq; rw [parentColor_def] at heq
        exact h1.2 (congrArg Subtype.val ((freeCayleyColor X u).injective heq))
      have hc2 : freeCayleyColor X u ⟨w₂, h2.1⟩ ≠ parentColor u hu := by
        intro heq; rw [parentColor_def] at heq
        exact h2.2 (congrArg Subtype.val ((freeCayleyColor X u).injective heq))
      have hcard6 : 4 ≤ Fintype.card (X × Bool) := by
        rw [Fintype.card_prod, Fintype.card_bool]; omega
      obtain ⟨σ, hσ⟩ := exists_altPointStab_map hcard6 hc1 hc2
      have hσ_map : AltTreeGroup.branchShift u hu σ.1.1 σ.1.2 (AltTreeGroup.altPointStab_apply σ)
          w₁ = w₂ := by
        have hloc : AltTreeGroup.locPerm (AltTreeGroup.branchShift u hu σ.1.1 σ.1.2
            (AltTreeGroup.altPointStab_apply σ)) u = σ.1.1 := by
          rw [AltTreeGroup.locPerm_branchShift]
          simp [inBranch_self (adj_parent hu).symm]
        exact AltTreeGroup.apply_eq_of_freeCayleyColor_eq h1.1 h2.1
          (AltTreeGroup.branchShift_apply_self hu σ.1.2 (AltTreeGroup.altPointStab_apply σ))
          (by rw [hloc, hσ])
      refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ ?_
      have hmul : AltTreeGroup.branchShift u hu (σ * τ).1.1 (σ * τ).1.2
          (AltTreeGroup.altPointStab_apply (σ * τ)) w₀ =
          AltTreeGroup.branchShift u hu σ.1.1 σ.1.2 (AltTreeGroup.altPointStab_apply σ)
            (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2 (AltTreeGroup.altPointStab_apply τ) w₀) := by
        have h := AltTreeGroup.branchShift_mul hu σ.1.2 (AltTreeGroup.altPointStab_apply σ)
          τ.1.2 (AltTreeGroup.altPointStab_apply τ)
        exact congrArg (fun g : AltTreeGroup X ↦ g w₀) h
      have hiff : (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
            (AltTreeGroup.altPointStab_apply τ) w₀ = w₁) ↔
          (AltTreeGroup.branchShift u hu (σ * τ).1.1 (σ * τ).1.2
            (AltTreeGroup.altPointStab_apply (σ * τ)) w₀ = w₂) := by
        rw [hmul, ← hσ_map]
        exact (AltTreeGroup.branchShift u hu σ.1.1 σ.1.2
          (AltTreeGroup.altPointStab_apply σ)).toIso.injective.eq_iff.symm
      change (if AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
          (AltTreeGroup.altPointStab_apply τ) w₀ = w₁ then (1 : ℝ) else 0) =
        if AltTreeGroup.branchShift u hu (σ * τ).1.1 (σ * τ).1.2
          (AltTreeGroup.altPointStab_apply (σ * τ)) w₀ = w₂ then (1 : ℝ) else 0
      simp only [hiff]
    let c := ∑ τ : G, if AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
        (AltTreeGroup.altPointStab_apply τ) w₀ = w then (1 : ℝ) else 0
    have hsum_all : ((children u).card : ℝ) * c = (Fintype.card G : ℝ) := by
      have h1 : ((children u).card : ℝ) * c =
          ∑ w' ∈ children u, ∑ τ : G,
            if AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
              (AltTreeGroup.altPointStab_apply τ) w₀ = w' then (1 : ℝ) else 0 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun w' hw' ↦ hcount_eq w hw w' hw'
      rw [h1, Finset.sum_comm]
      have hinner : ∀ τ : G,
          (∑ w' ∈ children u,
            if AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
              (AltTreeGroup.altPointStab_apply τ) w₀ = w' then (1 : ℝ) else 0) = 1 := fun τ ↦ by
        have hmem := branchShift_maps_children hu τ.1.2 (AltTreeGroup.altPointStab_apply τ) hw₀
        rw [Finset.sum_ite_eq]
        simp [hmem]
      simp [hinner]
    have hcard_c : ((children u).card : ℝ) = (2 * Fintype.card X - 1 : ℝ) := by
      rw [card_children_ne_one hu, Nat.cast_sub (by omega)]
      simp
    have hcard_ne0 : (2 * Fintype.card X - 1 : ℝ) ≠ 0 := by
      have : (3 : ℝ) ≤ Fintype.card X := by exact_mod_cast hX
      linarith
    have hG_ne0 : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := G)
    have hlocal : localAvg u hu (Set.indicator (cyl w) (1 : TreeBoundary X → ℝ)) ξ =
        (Fintype.card G : ℝ)⁻¹ * c := by
      unfold localAvg
      change (Fintype.card G : ℝ)⁻¹ * ∑ τ : G,
          Set.indicator (cyl w) (1 : TreeBoundary X → ℝ)
            (AltTreeGroup.branchShift u hu τ.1.1 τ.1.2 (AltTreeGroup.altPointStab_apply τ) • ξ) =
        (Fintype.card G : ℝ)⁻¹ * c
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      by_cases h : AltTreeGroup.branchShift u hu τ.1.1 τ.1.2
          (AltTreeGroup.altPointStab_apply τ) w₀ = w
      · simp [Set.indicator_of_mem ((hcolor_eq τ).mpr h), h]
      · simp [Set.indicator_of_notMem (mt (hcolor_eq τ).mp h), h]
    rw [hlocal, Set.indicator_of_mem hξu, Pi.one_apply, mul_one]
    rw [hcard_c] at hsum_all
    have hc_eq : c = (2 * Fintype.card X - 1 : ℝ)⁻¹ * (Fintype.card G : ℝ) := by
      field_simp [hcard_ne0] at hsum_all ⊢
      linarith
    rw [hc_eq, ← mul_assoc, mul_comm ((Fintype.card G : ℝ)⁻¹), mul_assoc,
      inv_mul_cancel₀ hG_ne0, mul_one]
  · rw [localAvg_eq_of_not_mem_cyl hu _ hξu, Set.indicator_of_notMem hξu, mul_zero]
    have hnotw : ξ ∉ cyl w := fun hw_mem ↦
      hξu (cyl_subset_of_parent_iter (k := 1) (mem_children_iff.mp hw).1.symm
        (mem_children_iff.mp hw).2 hw_mem)
    exact Set.indicator_of_notMem hnotw _

/-- Recursive finite averaging operator `avgDepth u hu d` on the branch `cyl u` down to depth `d`
below `u`. Built strictly from finite convex combinations of `branchShift` pullbacks. -/
noncomputable def avgDepth :
    ℕ → ∀ (u : FreeGroup X), u ≠ 1 → (TreeBoundary X → ℝ) → (TreeBoundary X → ℝ)
  | 0, _, _, f => f
  | d + 1, u, hu, f =>
    localAvg u hu ((children u).toList.foldl
      (fun g w ↦ if hw : w ≠ 1 then avgDepth d w hw g else g) f)

lemma avgDepth_add : ∀ (d : ℕ) (u : FreeGroup X) (hu : u ≠ 1) (f₁ f₂ : TreeBoundary X → ℝ),
    avgDepth d u hu (fun ξ ↦ f₁ ξ + f₂ ξ) =
      fun ξ ↦ avgDepth d u hu f₁ ξ + avgDepth d u hu f₂ ξ
  | 0, _, _, _, _ => rfl
  | d + 1, u, hu, f₁, f₂ => by
    simp only [avgDepth]
    have hfold : ∀ (l : List (FreeGroup X)) (g₁ g₂ : TreeBoundary X → ℝ),
        l.foldl (fun g w ↦ if hw : w ≠ 1 then avgDepth d w hw g else g) (fun ξ ↦ g₁ ξ + g₂ ξ) =
          fun ξ ↦
            l.foldl (fun g w ↦ if hw : w ≠ 1 then avgDepth d w hw g else g) g₁ ξ +
            l.foldl (fun g w ↦ if hw : w ≠ 1 then avgDepth d w hw g else g) g₂ ξ := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons w ws ih =>
        intro g₁ g₂
        simp only [List.foldl_cons]
        split_ifs with hw
        · rw [avgDepth_add d w hw g₁ g₂, ih]
        · exact ih g₁ g₂
    rw [hfold, localAvg_add]

lemma avgDepth_smul : ∀ (d : ℕ) (u : FreeGroup X) (hu : u ≠ 1) (c : ℝ) (f : TreeBoundary X → ℝ),
    avgDepth d u hu (fun ξ ↦ c * f ξ) = fun ξ ↦ c * avgDepth d u hu f ξ
  | 0, _, _, _, _ => rfl
  | d + 1, u, hu, c, f => by
    simp only [avgDepth]
    have hfold : ∀ (l : List (FreeGroup X)) (g : TreeBoundary X → ℝ),
        l.foldl (fun h w ↦ if hw : w ≠ 1 then avgDepth d w hw h else h) (fun ξ ↦ c * g ξ) =
          fun ξ ↦ c * l.foldl (fun h w ↦ if hw : w ≠ 1 then avgDepth d w hw h else h) g ξ := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro g
        simp only [List.foldl_cons]
        split_ifs with hw
        · rw [avgDepth_smul d w hw c g, ih]
        · exact ih g
    rw [hfold, localAvg_smul]

lemma avgDepth_eq_of_not_mem_cyl : ∀ (d : ℕ) {u : FreeGroup X} (hu : u ≠ 1)
    (f : TreeBoundary X → ℝ) {ξ : TreeBoundary X}, ξ ∉ cyl u →
    avgDepth d u hu f ξ = f ξ
  | 0, _, _, _, _, _ => rfl
  | d + 1, u, hu, f, ξ, hξ => by
    simp only [avgDepth]
    rw [localAvg_eq_of_not_mem_cyl hu _ hξ]
    have hfold : ∀ (l : List (FreeGroup X)) (g : TreeBoundary X → ℝ),
        (∀ w ∈ l, w ∈ children u) →
        l.foldl (fun h w ↦ if hw : w ≠ 1 then avgDepth d w hw h else h) g ξ = g ξ := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons w ws ih =>
        intro g hl
        simp only [List.foldl_cons]
        rw [ih _ fun w' hw' ↦ hl w' (List.mem_cons_of_mem w hw')]
        split_ifs with hw
        · have hw_ch : w ∈ children u := hl w (List.mem_cons_self ..)
          have hnotw : ξ ∉ cyl w := fun hmem ↦
            hξ (cyl_subset_of_parent_iter (k := 1) (mem_children_iff.mp hw_ch).1.symm
              (mem_children_iff.mp hw_ch).2 hmem)
          exact avgDepth_eq_of_not_mem_cyl d hw g hnotw
        · rfl
    exact hfold _ f fun w hw ↦ Finset.mem_toList.mp hw

lemma avgDepth_eq_of_zero_on_cyl : ∀ (d : ℕ) {u : FreeGroup X} (hu : u ≠ 1)
    {f : TreeBoundary X → ℝ}, (∀ ξ ∈ cyl u, f ξ = 0) →
    avgDepth d u hu f = f
  | 0, _, _, _, _ => rfl
  | d + 1, u, hu, f, hf => by
    have hfold : ∀ (l : List (FreeGroup X)), (∀ w ∈ l, w ∈ children u) →
        l.foldl (fun h w ↦ if hw : w ≠ 1 then avgDepth d w hw h else h) f = f := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro hl
        simp only [List.foldl_cons]
        have hw_ch : w ∈ children u := hl w (List.mem_cons_self ..)
        have hstep : (if hw : w ≠ 1 then avgDepth d w hw f else f) = f := by
          split_ifs with hw
          · exact avgDepth_eq_of_zero_on_cyl d hw fun ξ hξw ↦
              hf ξ (cyl_subset_of_parent_iter (k := 1) (mem_children_iff.mp hw_ch).1.symm
                (mem_children_iff.mp hw_ch).2 hξw)
          · rfl
        rw [hstep]
        exact ih fun w' hw' ↦ hl w' (List.mem_cons_of_mem w hw')
    simp only [avgDepth, hfold _ fun w hw ↦ Finset.mem_toList.mp hw]
    funext ξ
    by_cases hξ : ξ ∈ cyl u
    · rw [hf ξ hξ]
      have h0 := localAvg_eq_on_cyl_of_eq_on hu (f₁ := f) (f₂ := fun _ ↦ 0) hf hξ
      simpa [localAvg] using h0
    · exact localAvg_eq_of_not_mem_cyl hu f hξ

lemma avgDepth_measurable {ℱ : MeasurableSpace (TreeBoundary X)}
    (hℱ_inv : ∀ (g : AltTreeGroup X) (A : Set (TreeBoundary X)),
      MeasurableSet[ℱ] A → MeasurableSet[ℱ] ((fun ξ ↦ g • ξ) ⁻¹' A)) :
    ∀ (d : ℕ) {u : FreeGroup X} (hu : u ≠ 1) {f : TreeBoundary X → ℝ},
      Measurable[ℱ] f → Measurable[ℱ] (avgDepth d u hu f)
  | 0, _, _, _, hf => hf
  | d + 1, u, hu, f, hf => by
    simp only [avgDepth]
    refine localAvg_measurable hℱ_inv hu ?_
    have hfold : ∀ (l : List (FreeGroup X)) (g : TreeBoundary X → ℝ),
        Measurable[ℱ] g →
        Measurable[ℱ] (l.foldl (fun h w ↦ if hw : w ≠ 1 then avgDepth d w hw h else h) g) := by
      intro l
      induction l with
      | nil => intro g hg; exact hg
      | cons w ws ih =>
        intro g hg
        simp only [List.foldl_cons]
        refine ih _ ?_
        split_ifs with hw
        · exact avgDepth_measurable hℱ_inv d hw hg
        · exact hg
    exact hfold _ f hf

lemma avgDepth_borel_measurable :
    ∀ (d : ℕ) {u : FreeGroup X} (hu : u ≠ 1) {f : TreeBoundary X → ℝ},
      Measurable f → Measurable (avgDepth d u hu f) :=
  avgDepth_measurable (ℱ := inferInstance) fun g _ hA ↦
    hA.preimage (continuous_const_smul g).measurable

lemma avgDepth_l1_contraction (hX : 1 ≤ Fintype.card X) :
    ∀ (d : ℕ) {u : FreeGroup X} (hu : u ≠ 1) {f₁ f₂ : TreeBoundary X → ℝ},
      Measurable f₁ → Measurable f₂ →
      ∫⁻ ξ, ENNReal.ofReal |avgDepth d u hu f₁ ξ - avgDepth d u hu f₂ ξ| ∂(visualMeasure X) ≤
        ∫⁻ ξ, ENNReal.ofReal |f₁ ξ - f₂ ξ| ∂(visualMeasure X)
  | 0, _, _, _, _, _, _ => le_rfl
  | d + 1, u, hu, f₁, f₂, hf₁, hf₂ => by
    simp only [avgDepth]
    have hfold : ∀ (l : List (FreeGroup X)) (g₁ g₂ : TreeBoundary X → ℝ),
        Measurable g₁ → Measurable g₂ →
        Measurable (l.foldl (fun h w ↦ if hw : w ≠ 1 then avgDepth d w hw h else h) g₁) ∧
        Measurable (l.foldl (fun h w ↦ if hw : w ≠ 1 then avgDepth d w hw h else h) g₂) ∧
        ∫⁻ ξ, ENNReal.ofReal
            |l.foldl (fun h w ↦ if hw : w ≠ 1 then avgDepth d w hw h else h) g₁ ξ -
             l.foldl (fun h w ↦ if hw : w ≠ 1 then avgDepth d w hw h else h) g₂ ξ|
            ∂(visualMeasure X) ≤
          ∫⁻ ξ, ENNReal.ofReal |g₁ ξ - g₂ ξ| ∂(visualMeasure X) := by
      intro l
      induction l with
      | nil => intro g₁ g₂ hg₁ hg₂; exact ⟨hg₁, hg₂, le_rfl⟩
      | cons w ws ih =>
        intro g₁ g₂ hg₁ hg₂
        simp only [List.foldl_cons]
        split_ifs with hw
        · have hm1 := avgDepth_borel_measurable d hw hg₁
          have hm2 := avgDepth_borel_measurable d hw hg₂
          rcases ih _ _ hm1 hm2 with ⟨h1, h2, hle⟩
          exact ⟨h1, h2, hle.trans (avgDepth_l1_contraction hX d hw hg₁ hg₂)⟩
        · exact ih g₁ g₂ hg₁ hg₂
    rcases hfold _ f₁ f₂ hf₁ hf₂ with ⟨hm1, hm2, hle⟩
    exact (localAvg_l1_contraction hX hu hm1 hm2).trans hle

lemma avgDepth_nonneg : ∀ (d : ℕ) {u : FreeGroup X} (hu : u ≠ 1) {f : TreeBoundary X → ℝ},
    (∀ ξ, 0 ≤ f ξ) → ∀ ξ, 0 ≤ avgDepth d u hu f ξ
  | 0, _, _, _, hf, ξ => hf ξ
  | d + 1, u, hu, f, hf, ξ => by
    simp only [avgDepth]
    have hfold : ∀ (l : List (FreeGroup X)) (g : TreeBoundary X → ℝ),
        (∀ η, 0 ≤ g η) →
        ∀ η, 0 ≤ l.foldl (fun h w ↦ if hw : w ≠ 1 then avgDepth d w hw h else h) g η := by
      intro l
      induction l with
      | nil => intro g hg η; exact hg η
      | cons w ws ih =>
        intro g hg η
        simp only [List.foldl_cons]
        refine ih _ (fun ζ ↦ ?_) η
        split_ifs with hw
        · exact avgDepth_nonneg d hw hg ζ
        · exact hg ζ
    have hg := hfold (children u).toList f hf
    unfold localAvg
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun τ _ ↦ hg _)

lemma avgDepth_indicator_cyl (hX : 3 ≤ Fintype.card X) :
    ∀ (d : ℕ) {u v : FreeGroup X} (hu : u ≠ 1),
      FreeGroup.norm v = FreeGroup.norm u + d →
      avgDepth d u hu (Set.indicator (cyl v) (1 : TreeBoundary X → ℝ)) =
        if parent^[d] v = u then
          fun ξ ↦ (((2 * Fintype.card X - 1 : ℝ)⁻¹) ^ d) *
            Set.indicator (cyl u) (1 : TreeBoundary X → ℝ) ξ
        else Set.indicator (cyl v) (1 : TreeBoundary X → ℝ)
  | 0, u, v, _, hnv => by
    simp only [avgDepth, Function.iterate_zero, id_eq, pow_zero, one_mul]
    split_ifs with h
    · subst h; rfl
    · rfl
  | d + 1, u, v, hu, hnv => by
    by_cases hp : parent^[d + 1] v = u
    · simp only [hp, ↓reduceIte]
      let w₀ := parent^[d] v
      have hpw₀ : parent w₀ = u := by
        simpa [w₀, Function.iterate_succ_apply'] using hp
      have hnw₀ : FreeGroup.norm w₀ = FreeGroup.norm u + 1 := by
        have hiter : ∀ k : ℕ, ∀ z : FreeGroup X, k ≤ FreeGroup.norm z →
            FreeGroup.norm (parent^[k] z) = FreeGroup.norm z - k := by
          intro k
          induction k with
          | zero => intro z _; simp
          | succ j ih =>
            intro z hz
            have hz1 : z ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at hz; omega
            have hnp := norm_parent_add_one hz1
            rw [Function.iterate_succ_apply, ih (parent z) (by omega)]
            omega
        have := hiter d v (by omega)
        change FreeGroup.norm w₀ = _ at this
        omega
      have hw₀_ch : w₀ ∈ children u := mem_children_iff.mpr ⟨hnw₀, hpw₀⟩
      have hw₀_ne : w₀ ≠ 1 := ne_one_of_mem_children hw₀_ch
      have hfold_step : ∀ (l : List (FreeGroup X)), l.Nodup →
          (∀ w ∈ l, w ∈ children u) →
          l.foldl (fun g w ↦ if hw : w ≠ 1 then avgDepth d w hw g else g)
            (Set.indicator (cyl v) (1 : TreeBoundary X → ℝ)) =
          if w₀ ∈ l then
            fun ξ ↦ (((2 * Fintype.card X - 1 : ℝ)⁻¹) ^ d) *
              Set.indicator (cyl w₀) (1 : TreeBoundary X → ℝ) ξ
          else Set.indicator (cyl v) (1 : TreeBoundary X → ℝ) := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons w ws ih =>
          intro hnodup hl
          rcases List.nodup_cons.mp hnodup with ⟨hw_not, hws_nodup⟩
          have hws_ch : ∀ w' ∈ ws, w' ∈ children u :=
            fun w' hw' ↦ hl w' (List.mem_cons_of_mem w hw')
          have hw_ch : w ∈ children u := hl w (List.mem_cons_self ..)
          have hw_ne : w ≠ 1 := ne_one_of_mem_children hw_ch
          rw [List.foldl_cons, dite_eq_left_of_eq_true (eq_true hw_ne)]
          by_cases hww₀ : w = w₀
          · subst hww₀
            rw [avgDepth_indicator_cyl hX d hw_ne (by omega)]
            simp only [show parent^[d] v = w₀ from rfl, ↓reduceIte]
            have htail : ∀ (m : List (FreeGroup X)), (∀ w' ∈ m, w' ∈ children u ∧ w' ≠ w₀) →
                m.foldl (fun g w' ↦ if hw' : w' ≠ 1 then avgDepth d w' hw' g else g)
                  (fun ξ ↦ (((2 * Fintype.card X - 1 : ℝ)⁻¹) ^ d) *
                    Set.indicator (cyl w₀) (1 : TreeBoundary X → ℝ) ξ) =
                fun ξ ↦ (((2 * Fintype.card X - 1 : ℝ)⁻¹) ^ d) *
                  Set.indicator (cyl w₀) (1 : TreeBoundary X → ℝ) ξ := by
              intro m
              induction m with
              | nil => intro _; rfl
              | cons a as iha =>
                intro hm
                simp only [List.foldl_cons]
                have ha := hm a (List.mem_cons_self ..)
                have ha_ne : a ≠ 1 := ne_one_of_mem_children ha.1
                rw [dite_eq_left_of_eq_true (eq_true ha_ne), avgDepth_eq_of_zero_on_cyl d ha_ne]
                · exact iha fun b hb ↦ hm b (List.mem_cons_of_mem a hb)
                · intro ξ hξa
                  have hdisj : Disjoint (cyl a) (cyl w₀) :=
                    cyl_disjoint_of_norm_eq
                      ((mem_children_iff.mp ha.1).1.trans hnw₀.symm) ha.2
                  rw [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hξa), mul_zero]
            rw [htail ws fun w' hw' ↦ ⟨hws_ch w' hw', fun heq ↦ hw_not (heq ▸ hw')⟩]
            simp
          · have hzero : ∀ ξ ∈ cyl w,
                Set.indicator (cyl v) (1 : TreeBoundary X → ℝ) ξ = 0 := fun ξ hξw ↦ by
              have hdisj : Disjoint (cyl w) (cyl w₀) :=
                cyl_disjoint_of_norm_eq
                  ((mem_children_iff.mp hw_ch).1.trans hnw₀.symm) hww₀
              have hsub : cyl v ⊆ cyl w₀ := cyl_subset_of_parent_iter (by omega) rfl
              exact Set.indicator_of_notMem (fun hξv ↦ Set.disjoint_left.mp hdisj hξw (hsub hξv)) _
            rw [avgDepth_eq_of_zero_on_cyl d hw_ne hzero, ih hws_nodup hws_ch]
            simp [Ne.symm hww₀]
      simp only [avgDepth]
      rw [hfold_step _ (Finset.nodup_toList _) (fun w hw ↦ Finset.mem_toList.mp hw)]
      simp only [Finset.mem_toList.mpr hw₀_ch, ↓reduceIte]
      rw [localAvg_smul, localAvg_indicator_child hX hu hw₀_ch]
      funext ξ
      rw [pow_succ, ← mul_assoc]
    · simp only [hp, ↓reduceIte]
      have hdisj : Disjoint (cyl u) (cyl v) := by
        rw [Set.disjoint_left]
        intro ξ hξu hξv
        have hpar := parent_iter_ray ξ (d + 1) (FreeGroup.norm u)
        rw [← hnv, mem_cyl_iff.mp hξv, mem_cyl_iff.mp hξu] at hpar
        exact hp hpar
      exact avgDepth_eq_of_zero_on_cyl (d + 1) hu fun ξ hξu ↦
        Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hξu) _

/-- Conditional probability of `A` on the cylinder `cyl u`. -/
noncomputable def condProb (A : Set (TreeBoundary X)) (u : FreeGroup X) : ℝ :=
  (visualMeasure X (A ∩ cyl u)).toReal / (visualMeasure X (cyl u)).toReal

lemma condProb_def (A : Set (TreeBoundary X)) (u : FreeGroup X) :
    condProb A u = (visualMeasure X (A ∩ cyl u)).toReal / (visualMeasure X (cyl u)).toReal :=
  rfl

/-- Branch-averaged indicator of `A` on `cyl u`: constant equal to `condProb A u` on `cyl u`,
and equal to `1_A` outside `cyl u`. -/
noncomputable def branchAvg (u : FreeGroup X) (A : Set (TreeBoundary X))
    (ξ : TreeBoundary X) : ℝ :=
  Set.indicator (cyl u) (fun _ ↦ condProb A u) ξ +
    Set.indicator (cyl u)ᶜ (Set.indicator A 1) ξ

@[simp] lemma branchAvg_of_mem {u : FreeGroup X} {A : Set (TreeBoundary X)} {ξ : TreeBoundary X}
    (hξ : ξ ∈ cyl u) : branchAvg u A ξ = condProb A u := by
  simp [branchAvg, Set.indicator_of_mem hξ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hξ)]

@[simp] lemma branchAvg_of_notMem {u : FreeGroup X} {A : Set (TreeBoundary X)}
    {ξ : TreeBoundary X} (hξ : ξ ∉ cyl u) : branchAvg u A ξ = Set.indicator A 1 ξ := by
  simp [branchAvg, Set.indicator_of_notMem hξ, Set.indicator_of_mem (Set.mem_compl hξ)]

lemma measurable_branchAvg {A : Set (TreeBoundary X)} (hA : MeasurableSet A) (u : FreeGroup X) :
    Measurable (branchAvg u A) :=
  (measurable_const.indicator (measurableSet_cyl u)).add
    ((measurable_const.indicator hA).indicator (measurableSet_cyl u).compl)

lemma visualMeasure_cyl_pos (hX : 1 ≤ Fintype.card X) (u : FreeGroup X) :
    0 < visualMeasure X (cyl u) := by
  have _ := isProbabilityMeasure_visualMeasure hX
  by_cases hu : u = 1
  · subst hu; simp [cyl_one]
  · rw [visualMeasure_cyl hX hu]
    have h1 : ((2 * Fintype.card X : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have h2 : ((2 * Fintype.card X - 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr h1) (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr h2))

lemma visualMeasure_cyl_toReal_pos (hX : 1 ≤ Fintype.card X) (u : FreeGroup X) :
    0 < (visualMeasure X (cyl u)).toReal := by
  have _ := isProbabilityMeasure_visualMeasure hX
  exact ENNReal.toReal_pos (ne_of_gt (visualMeasure_cyl_pos hX u)) (measure_ne_top _ _)

lemma avgDepth_indicator_sphere_union (hX : 3 ≤ Fintype.card X) {u : FreeGroup X} (hu : u ≠ 1)
    {d : ℕ} {S : Finset (FreeGroup X)} (hS : ∀ v ∈ S, v ∈ sphere X (FreeGroup.norm u + d)) :
    avgDepth d u hu (Set.indicator (⋃ v ∈ S, cyl v) (1 : TreeBoundary X → ℝ)) =
      branchAvg u (⋃ v ∈ S, cyl v) := by
  have _ := isProbabilityMeasure_visualMeasure (by omega : 1 ≤ Fintype.card X)
  have hdisj : (S : Set (FreeGroup X)).PairwiseDisjoint cyl := fun v₁ hv₁ v₂ hv₂ hne ↦
    cyl_disjoint_of_norm_eq
      ((mem_sphere_iff.mp (hS v₁ hv₁)).trans (mem_sphere_iff.mp (hS v₂ hv₂)).symm) hne
  have hind_sum : Set.indicator (⋃ v ∈ S, cyl v) (1 : TreeBoundary X → ℝ) =
      fun ξ ↦ ∑ v ∈ S, Set.indicator (cyl v) (1 : TreeBoundary X → ℝ) ξ := by
    funext ξ
    by_cases hξ : ξ ∈ ⋃ v ∈ S, cyl v
    · rw [Set.indicator_of_mem hξ, Pi.one_apply]
      rcases Set.mem_iUnion₂.mp hξ with ⟨v₀, hv₀, hξv₀⟩
      rw [Finset.sum_eq_single v₀]
      · simp [Set.indicator_of_mem hξv₀]
      · intro v hv hne
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hv₀ hv hne.symm) hξv₀) _
      · intro h; exact absurd hv₀ h
    · rw [Set.indicator_of_notMem hξ]
      symm
      refine Finset.sum_eq_zero fun v hv ↦ Set.indicator_of_notMem ?_ _
      exact fun hξv ↦ hξ (Set.mem_iUnion₂.mpr ⟨v, hv, hξv⟩)
  have hlin : ∀ (T : Finset (FreeGroup X)), (∀ v ∈ T, v ∈ sphere X (FreeGroup.norm u + d)) →
      avgDepth d u hu (fun ξ ↦ ∑ v ∈ T, Set.indicator (cyl v) (1 : TreeBoundary X → ℝ) ξ) =
      fun ξ ↦ ∑ v ∈ T, avgDepth d u hu (Set.indicator (cyl v) (1 : TreeBoundary X → ℝ)) ξ := by
    intro T
    classical
    induction T using Finset.induction with
    | empty =>
      intro _
      have hz : avgDepth d u hu (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
        avgDepth_eq_of_zero_on_cyl d hu fun _ _ ↦ rfl
      simpa using hz
    | insert a T ha ih =>
      intro hT
      have h1 : (fun ξ ↦ ∑ v ∈ insert a T, Set.indicator (cyl v) (1 : TreeBoundary X → ℝ) ξ) =
          fun ξ ↦ Set.indicator (cyl a) (1 : TreeBoundary X → ℝ) ξ +
            ∑ v ∈ T, Set.indicator (cyl v) (1 : TreeBoundary X → ℝ) ξ := by
        funext ξ; rw [Finset.sum_insert ha]
      rw [h1, avgDepth_add, ih fun v hv ↦ hT v (Finset.mem_insert_of_mem hv)]
      funext ξ; rw [Finset.sum_insert ha]
  rw [hind_sum, hlin S hS]
  funext ξ
  by_cases hξu : ξ ∈ cyl u
  · rw [branchAvg_of_mem hξu, condProb_def]
    let S_in := S.filter (fun v ↦ parent^[d] v = u)
    have hsum_eq :
        (∑ v ∈ S, avgDepth d u hu (Set.indicator (cyl v) (1 : TreeBoundary X → ℝ)) ξ) =
        (S_in.card : ℝ) * (((2 * Fintype.card X - 1 : ℝ)⁻¹) ^ d) := by
      have hterm : ∀ v ∈ S,
          avgDepth d u hu (Set.indicator (cyl v) (1 : TreeBoundary X → ℝ)) ξ =
          if parent^[d] v = u then (((2 * Fintype.card X - 1 : ℝ)⁻¹) ^ d) else 0 := fun v hv ↦ by
        rw [avgDepth_indicator_cyl hX d hu (mem_sphere_iff.mp (hS v hv))]
        split_ifs with hp
        · simp [Set.indicator_of_mem hξu]
        · have hdisj_uv : Disjoint (cyl u) (cyl v) := by
            rw [Set.disjoint_left]
            intro η hηu hηv
            have hpar := parent_iter_ray η d (FreeGroup.norm u)
            have hnv := mem_sphere_iff.mp (hS v hv)
            rw [← hnv, mem_cyl_iff.mp hηv, mem_cyl_iff.mp hηu] at hpar
            exact hp hpar
          exact Set.indicator_of_notMem (Set.disjoint_left.mp hdisj_uv hξu) _
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
        add_zero, nsmul_eq_mul]
    rw [hsum_eq]
    have hinter : (⋃ v ∈ S, cyl v) ∩ cyl u = ⋃ v ∈ S_in, cyl v := by
      ext η
      simp only [Set.mem_inter_iff, Set.mem_iUnion, S_in, Finset.mem_filter]
      constructor
      · rintro ⟨⟨v, hv, hηv⟩, hηu⟩
        have hpar := parent_iter_ray η d (FreeGroup.norm u)
        rw [← mem_sphere_iff.mp (hS v hv), mem_cyl_iff.mp hηv, mem_cyl_iff.mp hηu] at hpar
        exact ⟨v, ⟨hv, hpar⟩, hηv⟩
      · rintro ⟨v, ⟨hv, hp⟩, hηv⟩
        exact ⟨⟨v, hv, hηv⟩, cyl_subset_of_parent_iter (mem_sphere_iff.mp (hS v hv)).symm hp hηv⟩
    have hdisj_in : (S_in : Set (FreeGroup X)).PairwiseDisjoint cyl :=
      hdisj.subset (Finset.filter_subset _ _)
    rw [hinter, measure_biUnion_finset hdisj_in (fun v _ ↦ measurableSet_cyl v)]
    have hmeas_v : ∀ v ∈ S_in,
        visualMeasure X (cyl v) =
          visualMeasure X (cyl u) * (((2 * Fintype.card X - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ d := by
      intro v hv
      have hnv : FreeGroup.norm v = FreeGroup.norm u + d :=
        mem_sphere_iff.mp (hS v (Finset.mem_filter.mp hv).1)
      have hv_ne : v ≠ 1 := by
        rintro rfl
        have hnu : 1 ≤ FreeGroup.norm u := by
          have : FreeGroup.norm u ≠ 0 := by rwa [ne_eq, FreeGroup.norm_eq_zero]
          omega
        rw [FreeGroup.norm_one] at hnv; omega
      rw [visualMeasure_cyl (by omega) hv_ne, visualMeasure_cyl (by omega) hu, mul_assoc, ← pow_add]
      congr 2
      have hnu : 1 ≤ FreeGroup.norm u := by
        have : FreeGroup.norm u ≠ 0 := by rwa [ne_eq, FreeGroup.norm_eq_zero]
        omega
      omega
    rw [Finset.sum_congr rfl hmeas_v, Finset.sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hpos := visualMeasure_cyl_toReal_pos (by omega : 1 ≤ Fintype.card X) u
    have hcast : ((2 * Fintype.card X - 1 : ℕ) : ℝ) = (2 * Fintype.card X - 1 : ℝ) := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]
    field_simp [ne_of_gt hpos]
  · rw [branchAvg_of_notMem hξu, hind_sum]
    refine Finset.sum_congr rfl fun v hv ↦ avgDepth_eq_of_not_mem_cyl d hu _ hξu

lemma branchAvg_l1_contraction (hX : 1 ≤ Fintype.card X) (u : FreeGroup X)
    {A E : Set (TreeBoundary X)} (hA : MeasurableSet A) (hE : MeasurableSet E) :
    ∫⁻ ξ, ENNReal.ofReal |branchAvg u A ξ - branchAvg u E ξ| ∂(visualMeasure X) ≤
      visualMeasure X (symmDiff A E) := by
  have _ := isProbabilityMeasure_visualMeasure hX
  let μ := visualMeasure X
  have hmeas_diff : Measurable (fun ξ ↦ ENNReal.ofReal |branchAvg u A ξ - branchAvg u E ξ|) :=
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((measurable_branchAvg hA u).sub (measurable_branchAvg hE u)))
  rw [← lintegral_add_compl _ (measurableSet_cyl u)]
  have h1 : ∫⁻ ξ in cyl u, ENNReal.ofReal |branchAvg u A ξ - branchAvg u E ξ| ∂μ ≤
      μ (symmDiff A E ∩ cyl u) := by
    have hconst : ∀ ξ ∈ cyl u,
        ENNReal.ofReal |branchAvg u A ξ - branchAvg u E ξ| =
          ENNReal.ofReal |condProb A u - condProb E u| := fun ξ hξ ↦ by
      rw [branchAvg_of_mem hξ, branchAvg_of_mem hξ]
    rw [setLIntegral_congr_fun (measurableSet_cyl u) hconst, setLIntegral_const]
    have habs : |condProb A u - condProb E u| ≤
        (μ (symmDiff A E ∩ cyl u)).toReal / (μ (cyl u)).toReal := by
      unfold condProb
      rw [← sub_div, abs_div, abs_of_pos (visualMeasure_cyl_toReal_pos hX u)]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (visualMeasure_cyl_toReal_pos hX u))
      rw [abs_sub_le_iff]
      constructor
      · have hsub : A ∩ cyl u ⊆ (E ∩ cyl u) ∪ (symmDiff A E ∩ cyl u) := fun ξ ⟨hξA, hξu⟩ ↦ by
          by_cases hξE : ξ ∈ E
          · exact Or.inl ⟨hξE, hξu⟩
          · exact Or.inr ⟨Or.inl ⟨hξA, hξE⟩, hξu⟩
        have hle := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
        have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
        linarith
      · have hsub : E ∩ cyl u ⊆ (A ∩ cyl u) ∪ (symmDiff A E ∩ cyl u) := fun ξ ⟨hξE, hξu⟩ ↦ by
          by_cases hξA : ξ ∈ A
          · exact Or.inl ⟨hξA, hξu⟩
          · exact Or.inr ⟨Or.inr ⟨hξE, hξA⟩, hξu⟩
        have hle := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
        have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
        linarith
    calc ENNReal.ofReal |condProb A u - condProb E u| * μ (cyl u)
        ≤ ENNReal.ofReal ((μ (symmDiff A E ∩ cyl u)).toReal / (μ (cyl u)).toReal) * μ (cyl u) := by
          gcongr
      _ = ENNReal.ofReal ((μ (symmDiff A E ∩ cyl u)).toReal / (μ (cyl u)).toReal) *
            ENNReal.ofReal (μ (cyl u)).toReal := by
          rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ = ENNReal.ofReal (((μ (symmDiff A E ∩ cyl u)).toReal / (μ (cyl u)).toReal) *
            (μ (cyl u)).toReal) :=
          (ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg
            (le_of_lt (visualMeasure_cyl_toReal_pos hX u)))).symm
      _ = μ (symmDiff A E ∩ cyl u) := by
          rw [div_mul_cancel₀ _ (ne_of_gt (visualMeasure_cyl_toReal_pos hX u)),
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h2 : ∫⁻ ξ in (cyl u)ᶜ, ENNReal.ofReal |branchAvg u A ξ - branchAvg u E ξ| ∂μ ≤
      μ (symmDiff A E ∩ (cyl u)ᶜ) := by
    have hpt : ∀ ξ ∈ (cyl u)ᶜ,
        ENNReal.ofReal |branchAvg u A ξ - branchAvg u E ξ| =
          Set.indicator (symmDiff A E) (1 : TreeBoundary X → ℝ≥0∞) ξ := fun ξ hξ ↦ by
      rw [branchAvg_of_notMem hξ, branchAvg_of_notMem hξ]
      by_cases hξA : ξ ∈ A <;> by_cases hξE : ξ ∈ E <;>
        simp [Set.mem_symmDiff, hξA, hξE]
    rw [setLIntegral_congr_fun (measurableSet_cyl u).compl hpt,
      lintegral_indicator (hA.symmDiff hE)]
    simp only [Pi.one_apply, setLIntegral_const, one_mul,
      Measure.restrict_apply (hA.symmDiff hE), le_rfl]
  have hadd : μ (symmDiff A E ∩ cyl u) + μ (symmDiff A E ∩ (cyl u)ᶜ) = μ (symmDiff A E) := by
    rw [← measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        disjoint_compl_right) ((hA.symmDiff hE).inter (measurableSet_cyl u).compl),
      Set.inter_union_compl]
  exact (add_le_add h1 h2).trans (le_of_eq hadd)

/-- If `ℱ` is an `AltTreeGroup X`-invariant Borel sub-sigma-algebra containing all
`visualMeasure X`-null Borel sets, then `branchAvg u A` is `ℱ`-measurable for every `u ≠ 1` and
every `A ∈ ℱ`. -/
theorem measurable_branchAvg_of_inv (hX : 3 ≤ Fintype.card X)
    {ℱ : MeasurableSpace (TreeBoundary X)}
    (hℱ_le : ℱ ≤ instMeasurableSpaceTreeBoundary)
    (hℱ_inv : ∀ (g : AltTreeGroup X) (A : Set (TreeBoundary X)),
      MeasurableSet[ℱ] A → MeasurableSet[ℱ] ((fun ξ ↦ g • ξ) ⁻¹' A))
    (hℱ_null : ∀ N : Set (TreeBoundary X),
      MeasurableSet[instMeasurableSpaceTreeBoundary] N → visualMeasure X N = 0 →
      MeasurableSet[ℱ] N)
    {u : FreeGroup X} (hu : u ≠ 1) {A : Set (TreeBoundary X)} (hA : MeasurableSet[ℱ] A) :
    Measurable[ℱ] (branchAvg u A) := by
  have hX1 : 1 ≤ Fintype.card X := by omega
  have _ := isProbabilityMeasure_visualMeasure hX1
  have hA_borel : MeasurableSet[instMeasurableSpaceTreeBoundary] A := hℱ_le A hA
  let μ := visualMeasure X
  have hε : ∀ k : ℕ, (0 : ℝ≥0∞) < ((4 : ℝ≥0∞)⁻¹) ^ (k + 1) := fun k ↦
    pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
  choose r_seq S_seq hS_seq hlt_seq using fun k ↦
    exists_finset_cyl_approx hX1 hA_borel (hε k)
  let d_seq : ℕ → ℕ := fun k ↦ max (r_seq k) (FreeGroup.norm u) - FreeGroup.norm u
  let S'_seq : ℕ → Finset (FreeGroup X) := fun k ↦
    refineSphere (r_seq k) (FreeGroup.norm u + d_seq k) (S_seq k)
  let E_seq : ℕ → Set (TreeBoundary X) := fun k ↦ ⋃ v ∈ S'_seq k, cyl v
  have hE_eq : ∀ k, E_seq k = ⋃ v ∈ S_seq k, cyl v := fun k ↦
    biUnion_cyl_refineSphere (by dsimp only [d_seq]; omega) (hS_seq k)
  have hE_meas : ∀ k, MeasurableSet[instMeasurableSpaceTreeBoundary] (E_seq k) := fun k ↦
    MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ ↦ measurableSet_cyl v
  let f_seq : ℕ → TreeBoundary X → ℝ := fun k ↦
    avgDepth (d_seq k) u hu (Set.indicator A (1 : TreeBoundary X → ℝ))
  have hf_ℱ : ∀ k, Measurable[ℱ] (f_seq k) := fun k ↦
    avgDepth_measurable hℱ_inv (d_seq k) hu (measurable_const.indicator hA)
  have hf_borel : ∀ k, Measurable[instMeasurableSpaceTreeBoundary] (f_seq k) :=
    fun k ↦ (hf_ℱ k).mono hℱ_le le_rfl
  have hl1 : ∀ k,
      ∫⁻ ξ, ENNReal.ofReal |f_seq k ξ - branchAvg u A ξ| ∂μ ≤
        2 * ((4 : ℝ≥0∞)⁻¹) ^ (k + 1) := fun k ↦ by
    have htri : ∀ ξ, ENNReal.ofReal |f_seq k ξ - branchAvg u A ξ| ≤
        ENNReal.ofReal |f_seq k ξ - branchAvg u (E_seq k) ξ| +
        ENNReal.ofReal |branchAvg u (E_seq k) ξ - branchAvg u A ξ| := fun ξ ↦ by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    have hm1 : Measurable[instMeasurableSpaceTreeBoundary]
        (fun ξ ↦ ENNReal.ofReal |f_seq k ξ - branchAvg u (E_seq k) ξ|) :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((hf_borel k).sub (measurable_branchAvg (hE_meas k) u)))
    refine (lintegral_mono htri).trans ?_
    rw [lintegral_add_left (m := instMeasurableSpaceTreeBoundary) hm1]
    have hS'_mem : ∀ v ∈ S'_seq k, v ∈ sphere X (FreeGroup.norm u + d_seq k) :=
      fun v hv ↦ (Finset.mem_filter.mp hv).1
    have havgE : avgDepth (d_seq k) u hu (Set.indicator (E_seq k) (1 : TreeBoundary X → ℝ)) =
        branchAvg u (E_seq k) := avgDepth_indicator_sphere_union hX hu hS'_mem
    have hpart1 : ∫⁻ ξ, ENNReal.ofReal |f_seq k ξ - branchAvg u (E_seq k) ξ| ∂μ ≤
        μ (symmDiff A (E_seq k)) := by
      rw [← havgE]
      refine (avgDepth_l1_contraction hX1 (d_seq k) hu
        ((measurable_const : Measurable[instMeasurableSpaceTreeBoundary]
          (1 : TreeBoundary X → ℝ)).indicator hA_borel)
        ((measurable_const : Measurable[instMeasurableSpaceTreeBoundary]
          (1 : TreeBoundary X → ℝ)).indicator (hE_meas k))).trans ?_
      have hpt : ∀ ξ,
          ENNReal.ofReal |Set.indicator A (fun _ ↦ (1 : ℝ)) ξ -
            Set.indicator (E_seq k) (fun _ ↦ (1 : ℝ)) ξ| =
          Set.indicator (symmDiff A (E_seq k)) (1 : TreeBoundary X → ℝ≥0∞) ξ := fun ξ ↦ by
        by_cases h1 : ξ ∈ A <;> by_cases h2 : ξ ∈ E_seq k <;>
          simp [Set.mem_symmDiff, h1, h2]
      refine le_of_eq ?_
      trans (∫⁻ ξ, Set.indicator (symmDiff A (E_seq k)) (1 : TreeBoundary X → ℝ≥0∞) ξ ∂μ)
      · exact lintegral_congr hpt
      · rw [lintegral_indicator (m := instMeasurableSpaceTreeBoundary)
          (hA_borel.symmDiff (hE_meas k))]
        simp only [Pi.one_apply, setLIntegral_one]
    have hpart2 : ∫⁻ ξ, ENNReal.ofReal |branchAvg u (E_seq k) ξ - branchAvg u A ξ| ∂μ ≤
        μ (symmDiff A (E_seq k)) := by
      have h := branchAvg_l1_contraction hX1 u (hE_meas k) hA_borel
      rwa [symmDiff_comm] at h
    have hlt_k : μ (symmDiff A (E_seq k)) ≤ ((4 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
      rw [hE_eq k]; exact le_of_lt (hlt_seq k)
    calc ∫⁻ ξ, ENNReal.ofReal |f_seq k ξ - branchAvg u (E_seq k) ξ| ∂μ +
          ∫⁻ ξ, ENNReal.ofReal |branchAvg u (E_seq k) ξ - branchAvg u A ξ| ∂μ
        ≤ μ (symmDiff A (E_seq k)) + μ (symmDiff A (E_seq k)) := add_le_add hpart1 hpart2
      _ ≤ ((4 : ℝ≥0∞)⁻¹) ^ (k + 1) + ((4 : ℝ≥0∞)⁻¹) ^ (k + 1) := add_le_add hlt_k hlt_k
      _ = 2 * ((4 : ℝ≥0∞)⁻¹) ^ (k + 1) := by rw [two_mul]
  have hterm_meas : ∀ k : ℕ, Measurable[instMeasurableSpaceTreeBoundary]
      (fun ξ ↦ ENNReal.ofReal |f_seq k ξ - branchAvg u A ξ|) := fun k ↦
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hf_borel k).sub (measurable_branchAvg hA_borel u)))
  have htsum_ne_top :
      ∫⁻ ξ, ∑' k : ℕ, ENNReal.ofReal |f_seq k ξ - branchAvg u A ξ| ∂μ ≠ ∞ := by
    rw [lintegral_tsum (m := instMeasurableSpaceTreeBoundary) (fun k ↦ (hterm_meas k).aemeasurable)]
    have hle_sum : (∑' k : ℕ, ∫⁻ ξ, ENNReal.ofReal |f_seq k ξ - branchAvg u A ξ| ∂μ) ≤
        ∑' k : ℕ, 2 * ((4 : ℝ≥0∞)⁻¹) ^ (k + 1) := tsum_le_tsum hl1
    refine ne_of_lt (lt_of_le_of_lt hle_sum ?_)
    rw [ENNReal.tsum_mul_left]
    have hgeom : (∑' k : ℕ, ((4 : ℝ≥0∞)⁻¹) ^ (k + 1)) ≤ ∑' k : ℕ, ((4 : ℝ≥0∞)⁻¹) ^ k :=
      tsum_le_tsum fun k ↦ by
        rw [pow_succ]
        exact mul_le_of_le_one_right zero_le (by
          rw [ENNReal.inv_le_one]; norm_num)
    have hfin : (∑' k : ℕ, ((4 : ℝ≥0∞)⁻¹) ^ k) < ∞ := by
      rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr fun h ↦ by
        rw [tsub_eq_zero_iff_le] at h
        have h1 : (4 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
        exact not_lt_of_ge h h1)
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (lt_of_le_of_lt hgeom hfin)
  have htsum_meas : Measurable[instMeasurableSpaceTreeBoundary]
      (fun ξ ↦ ∑' k : ℕ, ENNReal.ofReal |f_seq k ξ - branchAvg u A ξ|) := by
    have heq : (fun ξ ↦ ∑' k : ℕ, ENNReal.ofReal |f_seq k ξ - branchAvg u A ξ|) =
        fun ξ ↦ ⨆ n : ℕ, ∑ k ∈ Finset.range n,
          ENNReal.ofReal |f_seq k ξ - branchAvg u A ξ| := by
      funext ξ; exact ENNReal.tsum_eq_iSup_nat
    rw [heq]
    refine Measurable.iSup (mδ := instMeasurableSpaceTreeBoundary) fun n ↦
      Finset.measurable_sum (Finset.range n) fun k _ ↦ hterm_meas k
  have hae_fin : ∀ᵐ ξ ∂μ,
      (∑' k : ℕ, ENNReal.ofReal |f_seq k ξ - branchAvg u A ξ|) < ∞ :=
    ae_lt_top (mα := instMeasurableSpaceTreeBoundary) htsum_meas htsum_ne_top
  let g : TreeBoundary X → ℝ := fun ξ ↦
    (limsup (fun k ↦ ENNReal.ofReal (f_seq k ξ)) atTop).toReal
  have hg_ℱ : Measurable[ℱ] g :=
    ENNReal.measurable_toReal.comp
      (Measurable.limsup (f := fun k ξ ↦ ENNReal.ofReal (f_seq k ξ)) fun k ↦
        ENNReal.measurable_ofReal.comp (hf_ℱ k))
  have hg_ae : g =ᵐ[μ] branchAvg u A := by
    filter_upwards [hae_fin] with ξ hfin
    have htend0 : Tendsto (fun k ↦ ENNReal.ofReal |f_seq k ξ - branchAvg u A ξ|) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_of_lt hfin)
    have htend_abs : Tendsto (fun k ↦ |f_seq k ξ - branchAvg u A ξ|) atTop (𝓝 0) := by
      have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend0
      simpa [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _)] using hcomp
    have htend_f : Tendsto (fun k ↦ f_seq k ξ) atTop (𝓝 (branchAvg u A ξ)) := by
      rw [Metric.tendsto_atTop] at htend_abs ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := htend_abs ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      simpa [Real.dist_eq, abs_abs] using hN k hk
    have hbr_nonneg : 0 ≤ branchAvg u A ξ := by
      by_cases hξu : ξ ∈ cyl u
      · rw [branchAvg_of_mem hξu, condProb_def]
        exact div_nonneg ENNReal.toReal_nonneg (le_of_lt (visualMeasure_cyl_toReal_pos hX1 u))
      · rw [branchAvg_of_notMem hξu]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ξ
    have htend_ofReal : Tendsto (fun k ↦ ENNReal.ofReal (f_seq k ξ)) atTop
        (𝓝 (ENNReal.ofReal (branchAvg u A ξ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp htend_f
    simp only [g, htend_ofReal.limsup_eq, ENNReal.toReal_ofReal hbr_nonneg]
  intro s hs
  have h1 : MeasurableSet[ℱ] (g ⁻¹' s) := hg_ℱ hs
  have h2 : MeasurableSet[instMeasurableSpaceTreeBoundary] (branchAvg u A ⁻¹' s) :=
    measurable_branchAvg hA_borel u hs
  have hdiff_sub : symmDiff (g ⁻¹' s) (branchAvg u A ⁻¹' s) ⊆ {ξ | g ξ ≠ branchAvg u A ξ} := by
    intro ξ hξ heq
    rcases hξ with ⟨hgs, hns⟩ | ⟨hns, hgs⟩
    · exact hns (by simpa [Set.mem_preimage, ← heq] using hgs)
    · exact hgs (by simpa [Set.mem_preimage, heq] using hns)
  have hdiff_zero : μ (symmDiff (g ⁻¹' s) (branchAvg u A ⁻¹' s)) = 0 :=
    measure_mono_null hdiff_sub hg_ae
  have hdiff_ℱ : MeasurableSet[ℱ] (symmDiff (g ⁻¹' s) (branchAvg u A ⁻¹' s)) :=
    hℱ_null _ ((hℱ_le _ h1).symmDiff h2) hdiff_zero
  have heq_set : branchAvg u A ⁻¹' s =
      symmDiff (g ⁻¹' s) (symmDiff (g ⁻¹' s) (branchAvg u A ⁻¹' s)) :=
    (symmDiff_symmDiff_cancel_left _ _).symm
  rw [heq_set]
  exact h1.symmDiff hdiff_ℱ

end BranchAveraging


end Group.BurgerMozes.TreeBoundary
