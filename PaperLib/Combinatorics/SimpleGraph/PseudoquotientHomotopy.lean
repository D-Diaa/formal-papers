module

public import PaperLib.Combinatorics.SimpleGraph.FoldedGraph
public import PaperLib.Combinatorics.SimpleGraph.LewisHomotopy
public import PaperLib.Combinatorics.SimpleGraph.OneComplex.FundamentalGroup
public import PaperLib.Combinatorics.SimpleGraph.Pseudoquotient

import PaperLib.Combinatorics.SimpleGraph.LeonardRecurrence
import PaperLib.Combinatorics.SimpleGraph.QPolynomialHomotopy
import PaperLib.Combinatorics.SimpleGraph.Pseudoquotient.OddCycle

/-!
# Lewis's Homotopy Theorem for $Q$-Polynomial Distance-Regular Graphs and Pseudoquotients

This module develops the homotopy theory of $Q$-polynomial distance-regular graphs and Lewis
pseudoquotients (Lewis 2000, *Discrete Math.* **223**(1–3), 189–206), establishing under standard
Lean axioms:
1. $Q$-sequence injectivity, Leonard parameter uniqueness, $d = 3$ base cases, covering diameter
   exclusivity, and Lewis's Theorem 26 ($2d + 1$ closed-walk generation).
2. Sharpness witnesses (`cycleGraph 7`, `hypercubeGraph 1`) and the intended-domain witness
   `foldedCubeGraph 7` ($k = 7, d = 3, D = 7$, array $\{7, 6, 5; 1, 2, 3\}$).
3. Leonard's four-term recurrence theorem and Lewis's homotopy theorem (Corollary 30 & Theorem
   37), together with their covering-diameter, girth, and simple-connectivity consequences.

## Main declarations

- **Foundations & generation**: `IsQSequence.injective`, `IsQSequence.unique_leonard_param`,
  `IsQSequence.existsUnique_leonard_param_three`,
  `not_satisfiesLeonardRecurrence_extend_two_mul_and_add_one`,
  `IsPseudoquotientWith.eq_of_exists_leonard_param`,
  `IsPseudoquotient.existsUnique_covering_diam_three`,
  `Connected.isRelSimplyConnected_two_mul_add_one_of_dist_le`,
  `Connected.lewisSubgroup_two_mul_add_one_eq_top_of_dist_le`,
  `Connected.lewisSubgroup_two_mul_diam_add_one_eq_top`,
  `Connected.simplyConnectedSpace_boundedCycleComplex_two_mul_diam_add_one`.
- **Sharpness & $\overline{Q}_7$ witness**: `lewisSubgroup_cycleGraph_seven_six_eq_bot`,
  `lewisSubgroup_cycleGraph_seven_seven_eq_top`, `lewisSubgroup_cycleGraph_seven_six_ne_top`,
  `lewisSubgroup_hypercubeGraph_one_eq_bot`, `foldedCubeSevenArray`, `dist_foldedCubeGraph_seven`,
  `isDistanceRegular_foldedCubeGraph_seven`, `isQSequence_foldedCubeGraph_seven`,
  `isQPolynomial_foldedCubeGraph_seven`, `isPseudoquotientWith_foldedCubeGraph_seven`,
  `isPseudoquotient_foldedCubeGraph_seven`.
- **Main theorems & consequences**: `IsQSequence.exists_leonard_param`,
  `IsQSequence.existsUnique_leonard_param`, `IsPseudoquotient.existsUnique_covering_diam`,
  `IsDistanceRegular.lewis_homotopy_qPolynomial`,
  `IsDistanceRegular.lewisSubgroup_six_ne_bot_of_isQPolynomial`,
  `IsDistanceRegular.exists_cycle_length_le_six_of_isQPolynomial`,
  `IsDistanceRegular.lewisSubgroup_six_eq_top_of_not_isPseudoquotient`,
  `IsDistanceRegular.simplyConnectedSpace_six_of_not_isPseudoquotient`,
  `IsDistanceRegular.existsUnique_covering_diam_lewisSubgroup`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. $Q$-Sequence Injectivity, Exclusivity, and Diameter-$2d + 1$ Generation (under standard
  Lean axioms) -/

section StandardLeanAxiomsFoundations

/-- When `0 < d`, every $Q$-sequence `θ : Fin (d + 1) → ℝ` of a finite simple graph `G` has
pairwise distinct entries (`Function.Injective θ`). -/
theorem IsQSequence.injective {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    {θ : Fin (d + 1) → ℝ} (hd : 0 < d) (h : IsQSequence G d θ) : Function.Injective θ := by
  have hdef := h; rw [isQSequence_def] at hdef
  rcases hdef with ⟨hconn, hdiam, E, Q, hord, hE1⟩
  rw [qPolynomialOrdering_def] at hord
  rcases hord with ⟨hne, _, horth, _, _, hExp, hpoly⟩
  have _ : Nonempty V := hconn.nonempty
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hQ_inj : Function.Injective (Matrix.mulVecLin (Matrix.of Q)) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hsumE : (∑ j : Fin (d + 1), v j • E j) = 0 := by
      have hsc : (Fintype.card V : ℝ) • (∑ j : Fin (d + 1), v j • E j) = 0 := by
        calc (Fintype.card V : ℝ) • (∑ j : Fin (d + 1), v j • E j)
            = ∑ j : Fin (d + 1), v j • ((Fintype.card V : ℝ) • E j) := by
              simp only [Finset.smul_sum, smul_comm (Fintype.card V : ℝ)]
          _ = ∑ j : Fin (d + 1), v j • ∑ i : Fin (d + 1), Q i j • G.distMatrix i.val :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hExp j]
          _ = ∑ i : Fin (d + 1), (∑ j : Fin (d + 1), Q i j * v j) • G.distMatrix i.val := by
              simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_smul]
              exact congrArg (· • G.distMatrix i.val) (Finset.sum_congr rfl fun _ _ ↦ by ring)
          _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
              have hi := congrFun hv i
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
                Pi.zero_apply] at hi
              rw [hi, zero_smul]
      exact (smul_eq_zero.mp hsc).resolve_left hcard_ne
    ext k; have hmul : (∑ j : Fin (d + 1), v j • E j) * E k = 0 := by rw [hsumE, Matrix.zero_mul]
    rw [Finset.sum_mul, Finset.sum_eq_single k] at hmul
    · rw [Matrix.smul_mul, horth k k, ite_eq_left rfl] at hmul
      exact (smul_eq_zero.mp hmul).resolve_right (hne k)
    · intro j _ hjk; rw [Matrix.smul_mul, horth j k, ite_eq_right hjk, smul_zero]
    · intro hm; exact (hm (Finset.mem_univ k)).elim
  have hsurj := LinearMap.injective_iff_surjective.mp hQ_inj
  have hQ1_inj : Function.Injective (fun i : Fin (d + 1) ↦ Q i ⟨1, Nat.succ_lt_succ hd⟩) := by
    intro i₁ i₂ h12; dsimp only at h12; by_contra hne_i
    obtain ⟨v, hv⟩ := hsurj (Pi.single i₁ (1 : ℝ))
    have hrow : ∀ j : Fin (d + 1), Q i₁ j = Q i₂ j := fun j ↦ by
      obtain ⟨q, _, hq⟩ := hpoly hd j; rw [hq i₁, hq i₂, h12]
    have hv1 : (∑ j : Fin (d + 1), Q i₁ j * v j) = 1 := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using congrFun hv i₁
    have hv2 : (∑ j : Fin (d + 1), Q i₂ j * v j) = 0 := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Ne.symm hne_i] using congrFun hv i₂
    simp_rw [← hrow] at hv2; linarith
  have hE1' : E ⟨1, Nat.succ_lt_succ hd⟩ = ∑ i : Fin (d + 1), θ i • G.distMatrix i.val := by
    have hidx : (⟨min 1 d, Nat.lt_succ_of_le (Nat.min_le_right 1 d)⟩ : Fin (d + 1)) =
        ⟨1, Nat.succ_lt_succ hd⟩ := Fin.ext (Nat.min_eq_left (by omega))
    rwa [hidx] at hE1
  have hθ_eq : ∀ i : Fin (d + 1), θ i = Q i ⟨1, Nat.succ_lt_succ hd⟩ / (Fintype.card V : ℝ) :=
    fun i ↦ eq_div_card_of_distMatrix hconn hdiam hE1' (hExp ⟨1, Nat.succ_lt_succ hd⟩) i
  intro i₁ i₂ hθ12
  exact hQ1_inj ((div_left_inj₀ hcard_ne).mp (by rw [← hθ_eq i₁, ← hθ_eq i₂, hθ12]))

/-- Uniqueness of the Leonard recurrence parameter `lam` for any $Q$-sequence `θ` of a graph of
diameter `d ≥ 3`. -/
theorem IsQSequence.unique_leonard_param {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hd : 3 ≤ d) {θ : Fin (d + 1) → ℝ} (hθ : IsQSequence G d θ) {lam₁ lam₂ : ℝ}
    (h₁ : SatisfiesLeonardRecurrence d θ lam₁) (h₂ : SatisfiesLeonardRecurrence d θ lam₂) :
    lam₁ = lam₂ :=
  h₁.unique_param hd h₂
    ((IsQSequence.injective (by omega) hθ).ne (Fin.ne_of_val_ne (by norm_num)))

/-- Standard Lean axioms $d = 3$ base case: every $Q$-sequence `θ : Fin 4 → ℝ` of a diameter-$3$
  graph admits a
unique nonzero Leonard recurrence parameter `lam = (θ 1 - θ 2) / (θ 0 - θ 3)`. -/
theorem IsQSequence.existsUnique_leonard_param_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    {θ : Fin 4 → ℝ} (hθ : IsQSequence G 3 θ) :
    ∃! lam : ℝ, SatisfiesLeonardRecurrence 3 θ lam := by
  have hinj := IsQSequence.injective (by decide) hθ
  have h12 : θ 1 - θ 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h03 : θ 0 - θ 3 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have hrec : SatisfiesLeonardRecurrence 3 θ ((θ 1 - θ 2) / (θ 0 - θ 3)) := by
    rw [satisfiesLeonardRecurrence_iff]; refine ⟨div_ne_zero h12 h03, fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := by omega
    exact (div_mul_cancel₀ (θ 1 - θ 2) h03).symm
  exact ⟨(θ 1 - θ 2) / (θ 0 - θ 3), hrec,
    fun _ h' ↦ IsQSequence.unique_leonard_param le_rfl hθ h' hrec⟩

/-- Mutual exclusivity of the `2 * d` and `2 * d + 1` symmetric Leonard extensions: for `3 ≤ d` and
any injective sequence `θ : Fin (d + 1) → ℝ`, `extendQSequence d (2 * d)` and
`extendQSequence d (2 * d + 1)` cannot both satisfy the Leonard recurrence with the same parameter
`lam`. -/
theorem not_satisfiesLeonardRecurrence_extend_two_mul_and_add_one {d : ℕ} (hd : 3 ≤ d)
    {θ : Fin (d + 1) → ℝ} (hinj : Function.Injective θ) {lam : ℝ} :
    ¬ (SatisfiesLeonardRecurrence (2 * d) (extendQSequence d (2 * d) (Or.inl rfl) θ) lam ∧
       SatisfiesLeonardRecurrence (2 * d + 1)
         (extendQSequence d (2 * d + 1) (Or.inr rfl) θ) lam) := by
  rintro ⟨h0, h1⟩; have hlam : lam ≠ 0 := h0.ne_zero
  rw [satisfiesLeonardRecurrence_def] at h0 h1
  have eq0 := h0.2 (d + 1) (by omega) (by omega); have eq1 := h1.2 (d + 1) (by omega) (by omega)
  rw [extendQSequence_of_le _ _ _ _ _ (by dsimp only; omega),
    extendQSequence_of_le _ _ _ _ _ (by dsimp only; omega),
    extendQSequence_of_le _ _ _ _ _ (by dsimp only; omega),
    extendQSequence_of_gt _ _ _ _ _ (by dsimp only; omega)] at eq0 eq1
  have i2 : (⟨d + 1 - 2, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have i3 : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ := Fin.ext (by dsimp only; omega)
  have i4 : (⟨d + 1 - 3, by omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have i0 : (⟨2 * d - (d + 1), by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have i1 : (⟨2 * d + 1 - (d + 1), by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [i0, i2, i3, i4] at eq0; rw [i1, i2, i3, i4] at eq1
  have hsub := mul_left_cancel₀ hlam (eq0.symm.trans eq1)
  have hfin := congrArg Fin.val (hinj (by linarith : θ ⟨d - 1, by omega⟩ = θ ⟨d, by omega⟩))
  dsimp only at hfin; omega

/-- Conditional covering-diameter uniqueness given a Leonard recurrence parameter. -/
theorem IsPseudoquotientWith.eq_of_exists_leonard_param {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d D₁ D₂ : ℕ} (h₁ : IsPseudoquotientWith G d D₁)
    (h₂ : IsPseudoquotientWith G d D₂)
    (hex : ∃ (θ : Fin (d + 1) → ℝ) (lam : ℝ),
      IsQSequence G d θ ∧ SatisfiesLeonardRecurrence d θ lam) : D₁ = D₂ := by
  obtain ⟨θ, lam, hθ, hrec⟩ := hex
  have hinj := IsQSequence.injective (by have := h₁.three_le; omega) hθ
  rcases h₁.target_diam_eq with rfl | rfl <;> rcases h₂.target_diam_eq with rfl | rfl
  · rfl
  · exact (not_satisfiesLeonardRecurrence_extend_two_mul_and_add_one h₁.three_le hinj
      ⟨h₁.extend_leonard hθ hrec, h₂.extend_leonard hθ hrec⟩).elim
  · exact (not_satisfiesLeonardRecurrence_extend_two_mul_and_add_one h₁.three_le hinj
      ⟨h₂.extend_leonard hθ hrec, h₁.extend_leonard hθ hrec⟩).elim
  · rfl

/-- Standard Lean axioms $d = 3$ base case: every diameter-$3$ Lewis pseudoquotient admits a unique
  covering
diameter `D ∈ {6, 7}`. -/
theorem IsPseudoquotient.existsUnique_covering_diam_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : IsPseudoquotient G 3) : ∃! D : ℕ, IsPseudoquotientWith G 3 D := by
  rw [isPseudoquotient_def] at h; obtain ⟨D, hD⟩ := h
  obtain ⟨θ, hθ⟩ := isQPolynomial_iff_exists_isQSequence.mp hD.isQPolynomial
  obtain ⟨lam, hlam, -⟩ := IsQSequence.existsUnique_leonard_param_three hθ
  exact ⟨D, hD, fun _ hD' ↦ IsPseudoquotientWith.eq_of_exists_leonard_param hD' hD
    ⟨θ, lam, hθ, hlam⟩⟩

/-- **Lewis's Diameter Generation Theorem** (combinatorial form): if every vertex of a connected
graph `G` lies at distance at most `d` from a basepoint `x`, then `G` is combinatorially simply
connected relative to closed walks of length at most `2 * d + 1`. -/
theorem Connected.isRelSimplyConnected_two_mul_add_one_of_dist_le {V : Type*}
    {G : SimpleGraph V} (hG : G.Connected) {x : V} {d : ℕ} (hd : ∀ y : V, G.dist x y ≤ d) :
    G.IsRelSimplyConnected (fun c ↦ c.length ≤ 2 * d + 1) := by
  classical
  let C : ∀ {v : V}, G.Walk v v → Prop := fun c ↦ c.length ≤ 2 * d + 1
  let p₀ : ∀ y : V, G.Walk x y :=
    fun y ↦ if hy : y = x then hy ▸ .nil else (hG.exists_walk_length_eq_dist x y).choose
  have hp₀_len : ∀ y : V, (p₀ y).length ≤ d := fun y ↦ by
    by_cases hy : y = x
    · subst hy; simp [p₀]
    · simp only [p₀, hy, ↓reduceDIte]; rw [(hG.exists_walk_length_eq_dist x y).choose_spec]
      exact hd y
  have hstep : ∀ {u z : V} (h : G.Adj u z),
      ((p₀ u).append (.cons h .nil)).RelHomotopic C (p₀ z) := fun {u z} h ↦ by
    let c : G.Walk x x := ((p₀ u).append (.cons h .nil)).append (p₀ z).reverse
    have hc : C c := by
      dsimp only [C, c]; rw [Walk.length_append, Walk.length_append, Walk.length_reverse,
        Walk.length_cons, Walk.length_nil]
      have := hp₀_len u; have := hp₀_len z; omega
    have h1 : ((p₀ u).append (.cons h .nil)).RelHomotopic C (c.append (p₀ z)) := by
      dsimp only [c]; rw [← Walk.append_assoc]
      simpa using (Walk.RelHomotopic.reverse_append_self (C := C) (p₀ z)).symm.append_left
        ((p₀ u).append (.cons h .nil))
    exact h1.trans (by simpa using Walk.RelHomotopic.cell (C := C) .nil hc (p₀ z))
  refine isRelSimplyConnected_of_connected_basepoint G C hG x fun w ↦ ?_
  suffices hall : ∀ {u v : V} (q : G.Walk u v), ((p₀ u).append q).RelHomotopic C (p₀ v) by
    simpa [p₀] using hall w
  intro u v q; induction q with
  | nil => simpa using Walk.RelHomotopic.refl _
  | @cons u z v hadj q' ih =>
    rw [show (p₀ u).append (.cons hadj q') = ((p₀ u).append (.cons hadj .nil)).append q' by
      rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]]
    exact ((hstep hadj).append_right q').trans ih

/-- **Lewis's Diameter Generation Theorem** (subgroup form): if every vertex of a connected graph
`G` lies at distance at most `d` from `x`, then `G.lewisSubgroup x (2 * d + 1) = ⊤`. -/
theorem Connected.lewisSubgroup_two_mul_add_one_eq_top_of_dist_le {V : Type*}
    {G : SimpleGraph V} (hG : G.Connected) {x : V} {d : ℕ} (hd : ∀ y : V, G.dist x y ≤ d) :
    G.lewisSubgroup x (2 * d + 1) = ⊤ :=
  (lewisSubgroup_eq_top_iff_isRelSimplyConnected_length_le hG x (2 * d + 1)).mpr
    (hG.isRelSimplyConnected_two_mul_add_one_of_dist_le hd)

/-- **Lewis's Diameter Generation Theorem** on finite connected graphs:
`G.lewisSubgroup x (2 * G.diam + 1) = ⊤` for every basepoint `x`. -/
theorem Connected.lewisSubgroup_two_mul_diam_add_one_eq_top {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (x : V) : G.lewisSubgroup x (2 * G.diam + 1) = ⊤ :=
  hG.lewisSubgroup_two_mul_add_one_eq_top_of_dist_le (hG.dist_le_diam_of_finite x)

/-- Topological form of diameter generation: on any finite connected graph `G`,
`G.BoundedCycleComplex hG x (2 * G.diam + 1)` is simply connected. -/
theorem Connected.simplyConnectedSpace_boundedCycleComplex_two_mul_diam_add_one {V : Type*}
    [Finite V] {G : SimpleGraph V} (hG : G.Connected) (x : V) :
    SimplyConnectedSpace (G.BoundedCycleComplex hG x (2 * G.diam + 1)) :=
  (simplyConnectedSpace_boundedCycleComplex_iff hG x (2 * G.diam + 1)).mpr
    ((lewisSubgroup_eq_top_iff_isRelSimplyConnected hG x (2 * G.diam + 1)).mp
      (hG.lewisSubgroup_two_mul_diam_add_one_eq_top x))

end StandardLeanAxiomsFoundations

/-! ### 2. Hypothesis-Sharpness (under standard Lean axioms) & Intended-Domain Witness
  (`foldedCubeGraph 7`) -/

section SharpnessAndFoldedCubeSeven

private lemma cycleGraph_seven_step_dir {u v w : Fin 7} {δ : Fin 7}
    (hδ : δ = 1 ∨ δ = -1) (hv : v = u + δ) (hadj : (cycleGraph 7).Adj v w) (hwu : w ≠ u) :
    w = v + δ := by
  subst hv; rcases hδ with rfl | rfl <;> fin_cases u <;> fin_cases w <;>
    rw [cycleGraph_adj] at hadj <;> revert hadj hwu <;> decide

private lemma cycleGraph_seven_reduced_end_eq :
    ∀ {u v w : Fin 7} (hadj : (cycleGraph 7).Adj u v) (p : (cycleGraph 7).Walk v w) (δ : Fin 7),
      (δ = 1 ∨ δ = -1) → v = u + δ → (Walk.cons hadj p).IsReduced → w = u + (p.length + 1) • δ
  | _, _, _, _, .nil, _, _, hv, _ => by simpa using hv
  | u, v, _, hadj, .cons (v := z) h₂ p', δ, hδ, hv, hred => by
    have hzu : z ≠ u := ((Walk.isReduced_cons_cons_iff hadj h₂ p').mp hred).1.symm
    have hz : z = v + δ := cycleGraph_seven_step_dir hδ hv h₂ hzu
    have hp'_red : (Walk.cons h₂ p').IsReduced := hred.of_append_right (p := .cons hadj .nil)
    refine (cycleGraph_seven_reduced_end_eq h₂ p' δ hδ hz hp'_red).trans ?_
    simp only [Walk.length_cons, hv, add_nsmul, one_nsmul]; abel_nf

/-- Valency-sharpness witness (`k = 2, d = 3`): `(cycleGraph 7).lewisSubgroup x 6 = ⊥`. -/
theorem lewisSubgroup_cycleGraph_seven_six_eq_bot (x : Fin 7) :
    (cycleGraph 7).lewisSubgroup x 6 = ⊥ := by
  rw [lewisSubgroup_eq_normalClosure_cycles, Subgroup.normalClosure_eq_bot_iff]
  rintro _ ⟨y, _, c, hc, hlen, rfl⟩; exfalso
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ z _ hadj p =>
    obtain ⟨δ, hδ, hz⟩ : ∃ δ : Fin 7, (δ = 1 ∨ δ = -1) ∧ z = y + δ := by
      rw [cycleGraph_adj] at hadj
      exact hadj.elim (fun h ↦ ⟨-1, Or.inr rfl, by rw [← h]; abel_nf⟩)
        (fun h ↦ ⟨1, Or.inl rfl, by rw [← h]; abel_nf⟩)
    have hend := cycleGraph_seven_reduced_end_eq hadj p δ hδ hz hc.isCyclicallyReduced.1
    have hmul : (p.length + 1) • δ = 0 := by simpa using (congrArg (· - y) hend).symm
    rw [Walk.length_cons] at hlen
    rcases (by omega : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 ∨ p.length = 3 ∨
        p.length = 4 ∨ p.length = 5) with hp | hp | hp | hp | hp | hp <;> rw [hp] at hmul <;>
      rcases hδ with rfl | rfl <;> revert hmul <;> decide

/-- At the covering diameter `D = 7 = 2 * 3 + 1`, `(cycleGraph 7).lewisSubgroup x 7 = ⊤`. -/
theorem lewisSubgroup_cycleGraph_seven_seven_eq_top (x : Fin 7) :
    (cycleGraph 7).lewisSubgroup x 7 = ⊤ := by
  have hDR := isDistanceRegular_cycleGraph_odd (d := 3) (by decide)
  have h := hDR.connected.lewisSubgroup_two_mul_diam_add_one_eq_top x
  rwa [hDR.diam_eq] at h

/-- For every basepoint `x : Fin 7`, `(cycleGraph 7).lewisSubgroup x 6 ≠ ⊤`. -/
theorem lewisSubgroup_cycleGraph_seven_six_ne_top (x : Fin 7) :
    (cycleGraph 7).lewisSubgroup x 6 ≠ ⊤ := by
  rw [lewisSubgroup_cycleGraph_seven_six_eq_bot]; intro hbot_top
  let rot : cycleGraph 7 ≃g cycleGraph 7 :=
    { toEquiv := Equiv.addRight x, map_rel_iff' := by simp [cycleGraph_adj] }
  let c := (cycleGraph.cycle 4 : (cycleGraph 7).Walk 0 0).map rot.toHom
  have hc : c.IsCycle := cycleGraph.isCycle_cycle.map rot.injective
  have hlen : c.length = 7 := (Walk.length_map _ _).trans cycleGraph.length_cycle
  let u : RelFundamentalGroup (cycleGraph 7) (fun _ ↦ False) (rot 0) := RelHomotopyClass.mk c
  have hu_ne : u ≠ 1 := fun hu1 ↦ by
    have h0 := (RelFundamentalGroup.essentialLength_eq_zero_iff u).mpr hu1
    rw [RelFundamentalGroup.essentialLength_mk_of_isCyclicallyReduced hc.isCyclicallyReduced,
      hlen] at h0
    exact absurd h0 (by decide)
  have hmem := Subgroup.mem_top u; have hx : rot 0 = x := zero_add x
  rw [← hx] at hbot_top; rw [← hbot_top, Subgroup.mem_bot] at hmem; exact hu_ne hmem

/-- Diameter-sharpness witness (`d = 1 < 3`): `(hypercubeGraph 1).lewisSubgroup x i = ⊥`. -/
theorem lewisSubgroup_hypercubeGraph_one_eq_bot (x : Fin 1 → Bool) (i : ℕ) :
    (hypercubeGraph 1).lewisSubgroup x i = ⊥ := by
  rw [lewisSubgroup_eq_normalClosure_cycles, Subgroup.normalClosure_eq_bot_iff]
  rintro _ ⟨y, _, c, hc, _, rfl⟩; exfalso
  match c with
  | .nil => exact hc.ne_nil rfl
  | .cons h₁ .nil => exact h₁.ne rfl
  | .cons (v := v) h₁ (.cons (v := z) h₂ p₂) =>
    have hred := ((Walk.isReduced_cons_cons_iff h₁ h₂ p₂).mp hc.isCyclicallyReduced.1).1
    have hyv0 : y 0 ≠ v 0 := fun h ↦ h₁.ne (funext fun t ↦ by fin_cases t; exact h)
    have hvz0 : v 0 ≠ z 0 := fun h ↦ h₂.ne (funext fun t ↦ by fin_cases t; exact h)
    exact hred (funext fun t ↦ by
      fin_cases t; cases hy : y 0 <;> cases hv : v 0 <;> cases hz : z 0 <;> simp_all)

/-- Intersection array `{7, 6, 5; 1, 2, 3}` of `foldedCubeGraph 7` ($\overline{H}(7, 2)$). -/
def foldedCubeSevenArray : IntersectionArray 3 := ⟨![7, 6, 5], ![1, 2, 3]⟩

private def fc7Lift (x : Fin 6 → Bool) : Fin 7 → Bool :=
  fun j ↦ if h0 : j.val = 0 then false else x ⟨j.val - 1, by omega⟩

private lemma hammingDist_fc7Lift (x y : Fin 6 → Bool) :
    hammingDist (fc7Lift x) (fc7Lift y) = hammingDist x y := by
  simp only [hammingDist]
  refine Finset.card_bij (fun j _ ↦ ⟨j.val - 1, by omega⟩)
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun i hi ↦ ⟨⟨i.val + 1, by omega⟩, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    dsimp only [fc7Lift] at hj; split_ifs at hj with h0 <;> [exact (hj rfl).elim; exact hj]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    dsimp only [fc7Lift] at hj₁ hj₂
    have : j₁.val ≠ 0 := fun h ↦ by simp [h] at hj₁
    have : j₂.val ≠ 0 := fun h ↦ by simp [h] at hj₂
    have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
  · simpa [fc7Lift] using hi
  · exact Fin.ext (by dsimp only; omega)

/-- Exact path-length metric on `foldedCubeGraph 7`:
`dist(x, y) = min (hammingDist x y) (7 - hammingDist x y)`. -/
theorem dist_foldedCubeGraph_seven (x y : Fin 6 → Bool) :
    (foldedCubeGraph 7).dist x y = min (hammingDist x y) (7 - hammingDist x y) := by
  let κ := cubeCoverMap 7 (by decide)
  have hcov : IsTwoFoldCover κ cubeAntipode := isTwoFoldCover_cubeCoverMap 7 (by decide)
  let u := fc7Lift x; let v := fc7Lift y
  have hu : κ u = x := funext fun i ↦ by rw [cubeCoverMap_apply]; simp [u, fc7Lift]
  have hv : κ v = y := funext fun i ↦ by rw [cubeCoverMap_apply]; simp [v, fc7Lift]
  have hv' : κ (cubeAntipode v) = y := (cubeCoverMap_cubeAntipode 7 (by decide) v).trans hv
  have huv_hd : hammingDist u v = hammingDist x y := hammingDist_fc7Lift x y
  have huv'_hd : hammingDist u (cubeAntipode v) = 7 - hammingDist x y := by
    have hsum := hammingDist_add_hammingDist_not v u
    rw [Fintype.card_fin, hammingDist_comm v u, huv_hd] at hsum
    have hcomm : hammingDist u (cubeAntipode v) = hammingDist (fun i ↦ !v i) u := by
      rw [show cubeAntipode v = (fun i ↦ !v i) from funext (cubeAntipode_apply v)]
      exact hammingDist_comm u _
    omega
  refine le_antisymm (le_min ?_ ?_) ?_
  · obtain ⟨p, hp⟩ := (connected_hypercubeGraph 7).exists_walk_length_eq_dist u v
    exact (show ((p.map κ).copy hu hv).length = hammingDist x y by
      rw [Walk.length_copy, Walk.length_map, hp, dist_hypercubeGraph, huv_hd]) ▸
      dist_le ((p.map κ).copy hu hv)
  · obtain ⟨p, hp⟩ := (connected_hypercubeGraph 7).exists_walk_length_eq_dist u (cubeAntipode v)
    exact (show ((p.map κ).copy hu hv').length = 7 - hammingDist x y by
      rw [Walk.length_copy, Walk.length_map, hp, dist_hypercubeGraph, huv'_hd]) ▸
      dist_le ((p.map κ).copy hu hv')
  · obtain ⟨p, hp⟩ := (connected_foldedCubeGraph 7 (by decide)).exists_walk_length_eq_dist x y
    set L := hcov.liftWalk u hu p
    have hlen : L.2.length = (foldedCubeGraph 7).dist x y := (hcov.liftWalk_length u hu p).trans hp
    have hfib := (hcov.fiber_iff v L.1).mp (hv.trans (hcov.liftWalk_end_apply u hu p).symm)
    have hle : hammingDist u L.1 ≤ (foldedCubeGraph 7).dist x y :=
      dist_hypercubeGraph u L.1 ▸ hlen ▸ dist_le L.2
    rcases hfib with hEq | hEq <;> rw [hEq] at hle
    · exact (min_le_left _ _).trans (huv_hd ▸ hle)
    · exact (min_le_right _ _).trans (huv'_hd ▸ hle)

private lemma diam_foldedCubeGraph_seven : (foldedCubeGraph 7).diam = 3 := by
  have hconn := connected_foldedCubeGraph 7 (by decide)
  refine le_antisymm ?_ ?_
  · have hed : (foldedCubeGraph 7).ediam ≤ 3 := ediam_le_of_edist_le fun x y ↦ by
      rw [← (hconn x y).coe_dist_eq_edist, dist_foldedCubeGraph_seven]
      exact_mod_cast (by generalize hammingDist x y = k; omega :
        min (hammingDist x y) (7 - hammingDist x y) ≤ 3)
    rw [diam]; exact (ENat.toNat_le_toNat hed (by decide)).trans (by decide)
  · let v₀ : Fin 6 → Bool := ![true, true, true, false, false, false]
    have := hconn.dist_le_diam_of_finite (fun _ ↦ false) v₀
    have : (foldedCubeGraph 7).dist (fun _ ↦ false) v₀ = 3 := by
      rw [dist_foldedCubeGraph_seven]; decide
    omega

private abbrev wt6 (w : Fin 6 → Bool) : ℕ := hammingDist (fun _ ↦ false) w

private lemma wt6_le_six (w : Fin 6 → Bool) : wt6 w ≤ 6 :=
  (hammingDist_le_card_fintype (x := fun _ ↦ false) (y := w)).trans_eq (Fintype.card_fin 6)

private lemma wt6_eq_card_true (w : Fin 6 → Bool) :
    wt6 w = (Finset.univ.filter fun t : Fin 6 ↦ w t = true).card :=
  congrArg Finset.card (Finset.filter_congr fun t _ ↦ by cases w t <;> simp)

private def canonVec6 (r : Fin 7) : Fin 6 → Bool := fun t ↦ decide (t.val < r.val)

private lemma hammingDist_zero_canonVec6 (r : Fin 7) :
    hammingDist (fun _ ↦ false) (canonVec6 r) = r.val := by fin_cases r <;> decide

private lemma exists_perm_eq_canonVec6 (w : Fin 6 → Bool) :
    ∃ σ : Equiv.Perm (Fin 6),
      (fun t ↦ w (σ t)) = canonVec6 ⟨wt6 w, Nat.lt_succ_of_le (wt6_le_six w)⟩ := by
  let S : Finset (Fin 6) := Finset.univ.filter fun t ↦ w t = true
  let T : Finset (Fin 6) := Finset.univ.filter fun t ↦ t.val < wt6 w
  have hS : S.card = wt6 w := (wt6_eq_card_true w).symm
  have hT : T.card = wt6 w := by
    have hm := wt6_le_six w
    rcases (by omega : wt6 w = 0 ∨ wt6 w = 1 ∨ wt6 w = 2 ∨ wt6 w = 3 ∨
        wt6 w = 4 ∨ wt6 w = 5 ∨ wt6 w = 6) with h | h | h | h | h | h | h <;>
      simp only [T, h] <;> decide
  have hc_card : (Tᶜ : Finset (Fin 6)).card = (Sᶜ : Finset (Fin 6)).card := by
    have := Finset.card_add_card_compl T; have := Finset.card_add_card_compl S; omega
  let e₁ : T ≃ S := Finset.equivOfCardEq (hT.trans hS.symm)
  let e₂ : (Tᶜ : Finset (Fin 6)) ≃ (Sᶜ : Finset (Fin 6)) := Finset.equivOfCardEq hc_card
  refine ⟨{
    toFun := fun i ↦ if h : i ∈ T then (e₁ ⟨i, h⟩).1 else (e₂ ⟨i, Finset.mem_compl.mpr h⟩).1
    invFun := fun j ↦
      if h : j ∈ S then (e₁.symm ⟨j, h⟩).1 else (e₂.symm ⟨j, Finset.mem_compl.mpr h⟩).1
    left_inv := fun i ↦ by
      by_cases h : i ∈ T <;>
        [simp [h, (e₁ ⟨i, h⟩).2]; simp [h, Finset.mem_compl.mp (e₂ ⟨i, Finset.mem_compl.mpr h⟩).2]]
    right_inv := fun j ↦ by
      by_cases h : j ∈ S <;> [simp [h, (e₁.symm ⟨j, h⟩).2];
        simp [h, Finset.mem_compl.mp (e₂.symm ⟨j, Finset.mem_compl.mpr h⟩).2]] },
    funext fun t ↦ ?_⟩
  simp only [canonVec6, Equiv.coe_fn_mk]
  by_cases ht : t.val < wt6 w
  · have htT : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
    simp [ht, htT, (Finset.mem_filter.mp (e₁ ⟨t, htT⟩).2).2]
  · have htT : t ∉ T := fun hm ↦ ht (Finset.mem_filter.mp hm).2
    have hnotS := Finset.mem_compl.mp (e₂ ⟨t, Finset.mem_compl.mpr htT⟩).2
    have hwf : w (e₂ ⟨t, Finset.mem_compl.mpr htT⟩).1 = false :=
      Bool.eq_false_iff.mpr fun htr ↦ hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩)
    simp [ht, htT, hwf]

private lemma hammingDist_xor_right (a x y : Fin 6 → Bool) :
    hammingDist (fun i ↦ xor (x i) (a i)) (fun i ↦ xor (y i) (a i)) = hammingDist x y := by
  simp only [hammingDist]
  exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
    cases x i <;> cases y i <;> cases a i <;> simp)

private lemma hammingDist_piCongrLeft (σ : Equiv.Perm (Fin 6)) (x y : Fin 6 → Bool) :
    hammingDist (Equiv.piCongrLeft' (fun _ ↦ Bool) σ x)
      (Equiv.piCongrLeft' (fun _ ↦ Bool) σ y) = hammingDist x y := by
  simp only [hammingDist]
  refine Finset.card_bij (fun t _ ↦ σ.symm t) (fun t ht ↦ ?_)
    (fun _ _ _ _ h ↦ σ.symm.injective h) (fun j hj ↦ ⟨σ j, ?_, σ.symm_apply_apply j⟩)
  · simpa [Equiv.piCongrLeft'_apply] using ht
  · simpa [Equiv.piCongrLeft'_apply, σ.symm_apply_apply] using hj

private def foldedCubeSevenXorIso (a : Fin 6 → Bool) :
    foldedCubeGraph 7 ≃g foldedCubeGraph 7 where
  toEquiv :=
    { toFun := fun x i ↦ xor (x i) (a i), invFun := fun x i ↦ xor (x i) (a i)
      left_inv := fun x ↦ funext fun i ↦ by dsimp only; cases x i <;> cases a i <;> rfl
      right_inv := fun x ↦ funext fun i ↦ by dsimp only; cases x i <;> cases a i <;> rfl }
  map_rel_iff' {x y} := by
    have hne : (fun i ↦ xor (x i) (a i)) ≠ (fun i ↦ xor (y i) (a i)) ↔ x ≠ y :=
      ⟨fun h hxy ↦ h (by rw [hxy]), fun h hxy ↦ h (funext fun i ↦ by
        have hi := congrFun hxy i
        cases hx : x i <;> cases hy : y i <;> cases ha : a i <;> simp_all)⟩
    simp only [Equiv.coe_fn_mk, foldedCubeGraph_adj, hne]; rw [hammingDist_xor_right a x y]

private def foldedCubeSevenPermIso (σ : Equiv.Perm (Fin 6)) :
    foldedCubeGraph 7 ≃g foldedCubeGraph 7 where
  toEquiv := Equiv.piCongrLeft' (fun _ ↦ Bool) σ.symm
  map_rel_iff' {x y} := by
    simp only [foldedCubeGraph_adj, (Equiv.piCongrLeft' (fun _ ↦ Bool) σ.symm).injective.ne_iff]
    rw [hammingDist_piCongrLeft σ.symm x y]

/-- Intended-domain `[Nontrivial]` witness: the folded $7$-cube `foldedCubeGraph 7`
($\overline{H}(7, 2)$) is distance-regular of valency `7`, diameter `3`, and intersection array
`{7, 6, 5; 1, 2, 3}`. -/
theorem isDistanceRegular_foldedCubeGraph_seven :
    (foldedCubeGraph 7).IsDistanceRegular 7 3 foldedCubeSevenArray := by
  have hconn := connected_foldedCubeGraph 7 (by decide)
  have hcnt : ∀ (r : Fin 7) (j : ℕ),
      (foldedCubeGraph 7).neighborSphereCount (fun _ ↦ false) (canonVec6 r) j =
        (Finset.univ.filter fun z : Fin 6 → Bool ↦
          (foldedCubeGraph 7).Adj (canonVec6 r) z ∧
            min (hammingDist (fun _ ↦ false) z) (7 - hammingDist (fun _ ↦ false) z) = j).card :=
    fun r j ↦ by
      rw [neighborSphereCount_eq_card_neighborSphereFinset]; congr 1; ext z
      rw [hconn.mem_neighborSphereFinset_iff, Finset.mem_filter,
        eq_true (Finset.mem_univ z), true_and, dist_foldedCubeGraph_seven]
  have hreduce : ∀ (u v : Fin 6 → Bool), ∃ r : Fin 7,
      (foldedCubeGraph 7).dist u v = min r.val (7 - r.val) ∧
      ∀ j : ℕ, (foldedCubeGraph 7).neighborSphereCount u v j =
        (foldedCubeGraph 7).neighborSphereCount (fun _ ↦ false) (canonVec6 r) j := fun u v ↦ by
    set w := (foldedCubeSevenXorIso u) v
    obtain ⟨σ, hσ⟩ := exists_perm_eq_canonVec6 w
    let r : Fin 7 := ⟨wt6 w, Nat.lt_succ_of_le (wt6_le_six w)⟩
    let φ : foldedCubeGraph 7 ≃g foldedCubeGraph 7 :=
      (foldedCubeSevenXorIso u).trans (foldedCubeSevenPermIso σ)
    have hφu : φ u = (fun _ ↦ false) := funext fun t ↦ by
      change xor (u (σ.symm.symm t)) (u (σ.symm.symm t)) = false
      cases u (σ.symm.symm t) <;> rfl
    have hφv : φ v = canonVec6 r := by
      funext t; simpa [φ, foldedCubeSevenPermIso, Equiv.piCongrLeft'_apply] using congrFun hσ t
    refine ⟨r, ?_, fun j ↦ ?_⟩
    · rw [← φ.dist_eq u v, hφu, hφv, dist_foldedCubeGraph_seven, hammingDist_zero_canonVec6]
    · rw [← φ.neighborSphereCount_eq u v j, hφu, hφv]
  refine ⟨hconn, fun v ↦ ?_, diam_foldedCubeGraph_seven, ?_, ?_⟩
  · rw [ncard_neighborSet, ← (foldedCubeSevenXorIso v).degree_eq v]
    have hvv : (foldedCubeSevenXorIso v) v = (fun _ ↦ false) := funext fun t ↦ by
      dsimp [foldedCubeSevenXorIso]; cases v t <;> rfl
    rw [hvv]; decide
  · intro u v i huv
    obtain ⟨r, hdr, hcr⟩ := hreduce u v; rw [hdr] at huv; rw [hcr, hcnt]
    fin_cases i <;> fin_cases r <;> revert huv <;> decide
  · intro u v i huv
    obtain ⟨r, hdr, hcr⟩ := hreduce u v; rw [hdr] at huv; rw [hcr, hcnt]
    fin_cases i <;> fin_cases r <;> revert huv <;> decide

private def walshBitInt (b c : Bool) : ℤ := if b && c then -1 else 1

private def walsh6Int (s u : Fin 6 → Bool) : ℤ := ∏ t : Fin 6, walshBitInt (s t) (u t)

private def walsh6 (s u : Fin 6 → Bool) : ℝ := (walsh6Int s u : ℝ)

private lemma walsh6_mul_left (s₁ s₂ u : Fin 6 → Bool) :
    walsh6 s₁ u * walsh6 s₂ u = walsh6 (fun t ↦ xor (s₁ t) (s₂ t)) u := by
  simp only [walsh6, walsh6Int, Int.cast_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t _ ↦ by
    cases s₁ t <;> cases s₂ t <;> cases u t <;> norm_num [walshBitInt]

private lemma walsh6_comm (s u : Fin 6 → Bool) : walsh6 s u = walsh6 u s := by
  simp only [walsh6, walsh6Int]
  exact congrArg Int.cast (Finset.prod_congr rfl fun t _ ↦ by cases s t <;> cases u t <;> rfl)

private lemma sum_walsh6 (s : Fin 6 → Bool) :
    ∑ u : Fin 6 → Bool, walsh6 s u = if s = (fun _ ↦ false) then 64 else 0 := by
  have hprod : ∑ u : Fin 6 → Bool, ∏ t : Fin 6, (walshBitInt (s t) (u t) : ℝ) =
      ∏ t : Fin 6, ∑ b : Bool, (walshBitInt (s t) b : ℝ) := by
    simpa using (Fintype.prod_sum (fun t b ↦ (walshBitInt (s t) b : ℝ))).symm
  simp only [walsh6, walsh6Int, Int.cast_prod]; rw [hprod]
  by_cases hs : s = (fun _ ↦ false)
  · subst hs; simp [walshBitInt]; norm_num
  · simp only [hs, ↓reduceIte]
    obtain ⟨t₀, ht₀⟩ : ∃ t : Fin 6, s t = true := by
      by_contra hall; exact hs (funext fun t ↦ by
        cases h : s t with | false => rfl | true => exact (hall ⟨t, h⟩).elim)
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀, walshBitInt])

private lemma xor6_eq_false_iff (s t : Fin 6 → Bool) :
    (fun r ↦ xor (s r) (t r)) = (fun _ ↦ false) ↔ s = t :=
  ⟨fun h ↦ funext fun r ↦ by have := congrFun h r; cases hs : s r <;> cases ht : t r <;> simp_all,
   fun h ↦ h ▸ funext fun r ↦ by cases s r <;> rfl⟩

private def fc7Group (s : Fin 6 → Bool) : Fin 4 :=
  ⟨(wt6 s + 1) / 2, by have := wt6_le_six s; omega⟩

private noncomputable def fc7Idem (j : Fin 4) : Matrix (Fin 6 → Bool) (Fin 6 → Bool) ℝ :=
  Matrix.of fun u v ↦ (1 / 64 : ℝ) *
    ∑ s ∈ Finset.univ.filter (fun s : Fin 6 → Bool ↦ fc7Group s = j), walsh6 s u * walsh6 s v

private def fc7QInt : Fin 4 → Fin 4 → ℤ := fun i j ↦ match j with
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => ![21, 9, 1, -3] i
  | ⟨2, _⟩ => ![35, -5, -5, 3] i | ⟨3, _⟩ => ![7, -5, 3, -1] i

private def fc7QMat (i j : Fin 4) : ℝ := (fc7QInt i j : ℝ)

private lemma fc7Idem_mul (j k : Fin 4) :
    fc7Idem j * fc7Idem k = if j = k then fc7Idem j else 0 := by
  ext u v; simp only [Matrix.mul_apply, fc7Idem, Matrix.of_apply]
  have hmul : ∀ x : Fin 6 → Bool,
      ((1 / 64 : ℝ) * ∑ s ∈ Finset.univ.filter (fun s ↦ fc7Group s = j), walsh6 s u * walsh6 s x) *
      ((1 / 64 : ℝ) * ∑ t ∈ Finset.univ.filter (fun t ↦ fc7Group t = k), walsh6 t x * walsh6 t v) =
      (1 / 4096 : ℝ) * ∑ s ∈ Finset.univ.filter (fun s ↦ fc7Group s = j),
        ∑ t ∈ Finset.univ.filter (fun t ↦ fc7Group t = k),
          walsh6 s u * walsh6 t v * walsh6 (fun r ↦ xor (s r) (t r)) x := fun x ↦ by
    rw [mul_mul_mul_comm, show (1 / 64 : ℝ) * (1 / 64 : ℝ) = 1 / 4096 by norm_num]
    congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← walsh6_mul_left]; ring
  simp_rw [hmul, ← Finset.mul_sum]; rw [Finset.sum_comm]
  rw [show (∑ s ∈ Finset.univ.filter (fun s ↦ fc7Group s = j), ∑ x : Fin 6 → Bool,
        ∑ t ∈ Finset.univ.filter (fun t ↦ fc7Group t = k),
          walsh6 s u * walsh6 t v * walsh6 (fun r ↦ xor (s r) (t r)) x) =
      ∑ s ∈ Finset.univ.filter (fun s ↦ fc7Group s = j),
        ∑ t ∈ Finset.univ.filter (fun t ↦ fc7Group t = k),
          walsh6 s u * walsh6 t v * ∑ x : Fin 6 → Bool, walsh6 (fun r ↦ xor (s r) (t r)) x from
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm]
  simp_rw [sum_walsh6, xor6_eq_false_iff]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, Matrix.of_apply]
    have hinner : ∑ s ∈ Finset.univ.filter (fun s ↦ fc7Group s = j),
        ∑ t ∈ Finset.univ.filter (fun t ↦ fc7Group t = j),
          walsh6 s u * walsh6 t v * (if s = t then (64 : ℝ) else 0) =
        64 * ∑ s ∈ Finset.univ.filter (fun s ↦ fc7Group s = j), walsh6 s u * walsh6 s v := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.sum_eq_single s]
      · simp [mul_comm]
      · intro _ _ hts; simp [hts.symm]
      · intro hnot; exact (hnot hs).elim
    rw [hinner]; ring
  · simp only [hjk, ↓reduceIte, Matrix.zero_apply]
    rw [Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t ht ↦ ?_, mul_zero]
    have hst : s ≠ t := fun h ↦
      hjk ((Finset.mem_filter.mp hs).2.symm.trans (h ▸ (Finset.mem_filter.mp ht).2))
    simp [hst]

private lemma sum_walsh6Int_canonVec6 (r : Fin 7) (j : Fin 4) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin 6 → Bool ↦ fc7Group s = j),
      walsh6Int (canonVec6 r) s) = fc7QInt ⟨min r.val (7 - r.val), by omega⟩ j := by
  fin_cases r <;> fin_cases j <;> decide

private lemma fc7_dist_lt (u v : Fin 6 → Bool) : (foldedCubeGraph 7).dist u v < 4 := by
  rw [dist_foldedCubeGraph_seven]; omega

private lemma sum_walsh6_fc7Group (j : Fin 4) (w : Fin 6 → Bool) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin 6 → Bool ↦ fc7Group s = j), walsh6 w s =
      fc7QMat ⟨min (wt6 w) (7 - wt6 w), by omega⟩ j := by
  obtain ⟨σ, hσ⟩ := exists_perm_eq_canonVec6 w
  let π : (Fin 6 → Bool) ≃ (Fin 6 → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) σ
  have hgrp_π : ∀ s : Fin 6 → Bool, fc7Group (π s) = fc7Group s := fun s ↦ by
    have hw : wt6 (π s) = wt6 s := hammingDist_piCongrLeft σ (fun _ ↦ false) s
    simp only [fc7Group, hw]
  have hwalsh_π : ∀ s : Fin 6 → Bool, walsh6Int w (π s) = walsh6Int (canonVec6 ⟨wt6 w,
      Nat.lt_succ_of_le (wt6_le_six w)⟩) s := fun s ↦ by
    rw [← hσ]; simp only [walsh6Int]
    exact (Equiv.prod_comp σ (fun t ↦ walshBitInt (w t) ((π s) t))).symm.trans
      (Finset.prod_congr rfl fun t _ ↦ by simp [π, Equiv.piCongrLeft'_apply])
  have hsum_int :
      (∑ s ∈ Finset.univ.filter (fun s : Fin 6 → Bool ↦ fc7Group s = j), walsh6Int w s) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin 6 → Bool ↦ fc7Group s = j),
        walsh6Int (canonVec6 ⟨wt6 w, Nat.lt_succ_of_le (wt6_le_six w)⟩) s :=
    Finset.sum_bij (fun s _ ↦ π.symm s)
      (fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        have h := hgrp_π (π.symm s); rw [π.apply_symm_apply] at h; exact h.symm.trans hs)
      (fun _ _ _ _ h ↦ π.symm.injective h)
      (fun t ht ↦ ⟨π t, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                           rwa [hgrp_π], π.symm_apply_apply t⟩)
      (fun s _ ↦ by have := hwalsh_π (π.symm s); rwa [π.apply_symm_apply] at this)
  simp only [walsh6, ← Int.cast_sum, hsum_int, sum_walsh6Int_canonVec6, fc7QMat]

private lemma fc7Idem_eval_dist (j : Fin 4) (u v : Fin 6 → Bool) :
    (64 : ℝ) * fc7Idem j u v = fc7QMat ⟨(foldedCubeGraph 7).dist u v, fc7_dist_lt u v⟩ j := by
  have hhd : hammingDist u v = wt6 (fun t ↦ xor (u t) (v t)) := by
    have h := hammingDist_xor_right u u v
    rw [show (fun i ↦ xor (u i) (u i)) = (fun _ ↦ false) from funext fun i ↦ Bool.xor_self (u i),
      show (fun i ↦ xor (v i) (u i)) = (fun i ↦ xor (u i) (v i)) from
        funext fun i ↦ Bool.xor_comm (v i) (u i)] at h
    exact h.symm
  have hdist : (foldedCubeGraph 7).dist u v =
      min (wt6 (fun t ↦ xor (u t) (v t))) (7 - wt6 (fun t ↦ xor (u t) (v t))) := by
    rw [dist_foldedCubeGraph_seven, hhd]
  have hmul : ∀ s : Fin 6 → Bool,
      walsh6 s u * walsh6 s v = walsh6 (fun t ↦ xor (u t) (v t)) s := fun s ↦ by
    rw [walsh6_comm s u, walsh6_comm s v, walsh6_mul_left]
  simp only [fc7Idem, Matrix.of_apply]
  rw [show (64 : ℝ) * ((1 / 64 : ℝ) * ∑ s ∈ Finset.univ.filter (fun s ↦ fc7Group s = j),
      walsh6 s u * walsh6 s v) = ∑ s ∈ Finset.univ.filter (fun s ↦ fc7Group s = j),
        walsh6 (fun t ↦ xor (u t) (v t)) s by simp_rw [hmul]; ring, sum_walsh6_fc7Group]
  exact congrArg (fun x ↦ fc7QMat x j) (Fin.ext hdist.symm)

private lemma fc7Idem_expand (j : Fin 4) :
    (64 : ℝ) • fc7Idem j = ∑ i : Fin 4, fc7QMat i j • (foldedCubeGraph 7).distMatrix i.val := by
  have hconn := connected_foldedCubeGraph 7 (by decide)
  ext u v; rw [Matrix.smul_apply, smul_eq_mul, fc7Idem_eval_dist]
  rw [show (∑ i : Fin 4, fc7QMat i j • (foldedCubeGraph 7).distMatrix i.val) u v =
      ∑ i : Fin 4, fc7QMat i j * (foldedCubeGraph 7).distMatrix i.val u v by
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]]
  have hed : (foldedCubeGraph 7).edist u v = ((foldedCubeGraph 7).dist u v : ℕ∞) :=
    (hconn u v).coe_dist_eq_edist.symm
  rw [Finset.sum_eq_single ⟨(foldedCubeGraph 7).dist u v, fc7_dist_lt u v⟩]
  · rw [distMatrix_apply_of_edist_eq hed, mul_one]
  · intro i _ hi
    have hne : (foldedCubeGraph 7).edist u v ≠ (i.val : ℕ∞) := by
      rw [hed]; intro heq; exact hi (Fin.ext (Nat.cast_injective heq).symm)
    rw [distMatrix_apply_of_edist_ne hne, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma fc7Idem_ne_zero (j : Fin 4) : fc7Idem j ≠ 0 := fun h0 ↦ by
  have h64 := fc7Idem_eval_dist j (fun _ ↦ false) (fun _ ↦ false)
  rw [congrFun (congrFun h0 (fun _ ↦ false)) (fun _ ↦ false), Matrix.zero_apply, mul_zero] at h64
  rw [show (⟨(foldedCubeGraph 7).dist (fun _ ↦ false) (fun _ ↦ false),
      fc7_dist_lt _ _⟩ : Fin 4) = 0 from Fin.ext (by simp)] at h64
  fin_cases j <;> simp [fc7QMat, fc7QInt] at h64

private lemma fc7Idem_sum : ∑ j : Fin 4, fc7Idem j = (foldedCubeGraph 7).distMatrix 0 := by
  ext u v; simp only [Matrix.sum_apply, fc7Idem, Matrix.of_apply, ← Finset.mul_sum]
  have hpart : ∑ j : Fin 4, ∑ s ∈ Finset.univ.filter (fun s : Fin 6 → Bool ↦ fc7Group s = j),
      walsh6 s u * walsh6 s v = ∑ s : Fin 6 → Bool, walsh6 s u * walsh6 s v := by
    rw [← Finset.sum_biUnion]
    · exact Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl
    · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro s hsa hsb
      exact hab ((Finset.mem_filter.mp hsa).2.symm.trans (Finset.mem_filter.mp hsb).2)
  rw [hpart]; simp_rw [show ∀ s : Fin 6 → Bool,
      walsh6 s u * walsh6 s v = walsh6 (fun t ↦ xor (u t) (v t)) s from fun s ↦ by
    rw [walsh6_comm s u, walsh6_comm s v, walsh6_mul_left], sum_walsh6]
  rw [distMatrix_zero, Matrix.one_apply]; simp only [xor6_eq_false_iff]; split_ifs <;> norm_num

/-- Intended-domain `[Nontrivial]` witness: the folded $7$-cube `foldedCubeGraph 7` admits the
$Q$-sequence `(21 / 64, 9 / 64, 1 / 64, -3 / 64)`. -/
theorem isQSequence_foldedCubeGraph_seven :
    IsQSequence (foldedCubeGraph 7) 3 ![21 / 64, 9 / 64, 1 / 64, -3 / 64] := by
  have hcard : (Fintype.card (Fin 6 → Bool) : ℝ) = 64 := by norm_num
  rw [isQSequence_def]
  refine ⟨connected_foldedCubeGraph 7 (by decide), diam_foldedCubeGraph_seven, fc7Idem, fc7QMat,
    ⟨fc7Idem_ne_zero, ?_, fc7Idem_mul, fc7Idem_sum, ?_, ?_, ?_⟩, ?_⟩
  · intro j; ext u v; simp only [Matrix.transpose_apply, fc7Idem, Matrix.of_apply]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · rw [hcard]; ext u v
    have h0 := fc7Idem_eval_dist ⟨0, by decide⟩ u v
    rw [show fc7QMat ⟨(foldedCubeGraph 7).dist u v, fc7_dist_lt u v⟩ ⟨0, by decide⟩ = 1 by
      simp [fc7QMat, fc7QInt]] at h0
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]; linarith
  · intro j; rw [hcard]; exact fc7Idem_expand j
  · intro _ j; let C := Polynomial.C (R := ℝ); let X := Polynomial.X (R := ℝ)
    fin_cases j
    · exact ⟨C 1, by simp [C], fun i ↦ by fin_cases i <;> norm_num [C, fc7QMat, fc7QInt]⟩
    · exact ⟨X, by simp [X], fun i ↦ by fin_cases i <;> norm_num [X, fc7QMat, fc7QInt]⟩
    · refine ⟨C (1 / 6) * X ^ 2 - C (5 / 3) * X - C (7 / 2), ?_,
        fun i ↦ by fin_cases i <;> norm_num [C, X, fc7QMat, fc7QInt]⟩
      have hd21 : (C (1 / 6) * X ^ 2 - C (5 / 3) * X).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
            (by rw [Polynomial.natDegree_C_mul_X _ (by norm_num),
                  Polynomial.natDegree_C_mul_X_pow 2 _ (by norm_num)]; decide)]
        exact Polynomial.natDegree_C_mul_X_pow 2 _ (by norm_num)
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
          (by rw [Polynomial.natDegree_C, hd21]; decide), hd21]
    · refine ⟨C (1 / 90) * X ^ 3 - C (11 / 45) * X ^ 2 + C (13 / 30) * X + C (14 / 5), ?_,
        fun i ↦ by fin_cases i <;> norm_num [C, X, fc7QMat, fc7QInt]⟩
      have hd32 : (C (1 / 90) * X ^ 3 - C (11 / 45) * X ^ 2).natDegree = 3 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
            (by rw [Polynomial.natDegree_C_mul_X_pow 2 _ (by norm_num),
                  Polynomial.natDegree_C_mul_X_pow 3 _ (by norm_num)]; decide)]
        exact Polynomial.natDegree_C_mul_X_pow 3 _ (by norm_num)
      have hd321 : (C (1 / 90) * X ^ 3 - C (11 / 45) * X ^ 2 + C (13 / 30) * X).natDegree = 3 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
            (by rw [Polynomial.natDegree_C_mul_X _ (by norm_num), hd32]; decide), hd32]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (by rw [Polynomial.natDegree_C, hd321]; decide), hd321]
  · have h1 := congrArg ((64 : ℝ)⁻¹ • ·) (fc7Idem_expand ⟨1, by decide⟩)
    rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, Finset.smul_sum] at h1
    change fc7Idem ⟨1, by decide⟩ = _
    rw [h1]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]; congr 1; fin_cases i <;> norm_num [fc7QMat, fc7QInt]

/-- Intended-domain `[Nontrivial]` witness: the folded $7$-cube `foldedCubeGraph 7` is
$Q$-polynomial of diameter `3`. -/
theorem isQPolynomial_foldedCubeGraph_seven : (foldedCubeGraph 7).IsQPolynomial 3 :=
  isQSequence_foldedCubeGraph_seven.isQPolynomial

private def fc7PMat : Fin 4 → Fin 4 → ℝ := fun j i ↦ match i with
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => ![7, 3, -1, -5] j
  | ⟨2, _⟩ => ![21, 1, -3, 9] j | ⟨3, _⟩ => ![35, -5, 3, -5] j

private lemma fc7_distMatrix_span (i : Fin 4) :
    (foldedCubeGraph 7).distMatrix i.val = ∑ j : Fin 4, fc7PMat j i • fc7Idem j := by
  have h64 : (64 : ℝ) • ∑ j : Fin 4, fc7PMat j i • fc7Idem j =
      (64 : ℝ) • (foldedCubeGraph 7).distMatrix i.val := by
    calc (64 : ℝ) • ∑ j : Fin 4, fc7PMat j i • fc7Idem j
        = ∑ j : Fin 4, fc7PMat j i • ((64 : ℝ) • fc7Idem j) := by
          simp only [Finset.smul_sum, smul_comm (64 : ℝ)]
      _ = ∑ j : Fin 4, fc7PMat j i • ∑ r : Fin 4,
            fc7QMat r j • (foldedCubeGraph 7).distMatrix r.val :=
          Finset.sum_congr rfl fun j _ ↦ by rw [fc7Idem_expand j]
      _ = ∑ r : Fin 4, (∑ j : Fin 4, fc7PMat j i * fc7QMat r j) •
            (foldedCubeGraph 7).distMatrix r.val := by
          simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.sum_smul]
      _ = (64 : ℝ) • (foldedCubeGraph 7).distMatrix i.val := by
          rw [Finset.sum_eq_single i]
          · congr 1; fin_cases i <;> norm_num [Fin.sum_univ_four, fc7PMat, fc7QMat, fc7QInt]
          · intro r _ hri
            have hz : (∑ j : Fin 4, fc7PMat j i * fc7QMat r j) = 0 := by
              fin_cases i <;> fin_cases r <;> first
                | exact (hri rfl).elim | norm_num [Fin.sum_univ_four, fc7PMat, fc7QMat, fc7QInt]
            rw [hz, zero_smul]
          · intro hm; exact (hm (Finset.mem_univ i)).elim
  simpa [smul_smul] using (congrArg ((64 : ℝ)⁻¹ • ·) h64).symm

/-- Intended-domain `[Nontrivial]` witness: `foldedCubeGraph 7` is a Lewis pseudoquotient
(`D = 7`). -/
theorem isPseudoquotientWith_foldedCubeGraph_seven :
    IsPseudoquotientWith (foldedCubeGraph 7) 3 7 := by
  have hcard : (Fintype.card (Fin 6 → Bool) : ℝ) = 64 := by norm_num
  rw [isPseudoquotientWith_def]
  refine ⟨le_rfl, Or.inr rfl, isQPolynomial_foldedCubeGraph_seven,
    ⟨7, foldedCubeSevenArray, isDistanceRegular_foldedCubeGraph_seven⟩, fun _ θ lam hθ hrec ↦ ?_⟩
  have hinj := IsQSequence.injective (by decide) hθ
  have hθ_def := hθ; rw [isQSequence_def] at hθ_def
  rcases hθ_def with ⟨hconn, hdiam, E, Q, hord, hE1⟩
  rw [qPolynomialOrdering_def] at hord
  rcases hord with ⟨hE_ne, _, hE_orth, hE_sum, _, hE_exp, _⟩
  let c : Fin 4 → Fin 4 → ℝ := fun a j ↦ (64 : ℝ)⁻¹ * ∑ i : Fin 4, Q i a * fc7PMat j i
  have hc_eq : ∀ a : Fin 4, E a = ∑ j : Fin 4, c a j • fc7Idem j := fun a ↦ by
    have ha := hE_exp a; rw [hcard] at ha
    rw [show E a = (64 : ℝ)⁻¹ • ∑ i : Fin 4, Q i a • (foldedCubeGraph 7).distMatrix i.val by
      rw [← ha, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]]
    simp_rw [fc7_distMatrix_span, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; rw [← Finset.sum_smul, Finset.mul_sum]
  have hmul : ∀ a j : Fin 4, E a * fc7Idem j = c a j • fc7Idem j := fun a j ↦ by
    rw [hc_eq a, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [Matrix.smul_mul, fc7Idem_mul j j, ite_eq_left rfl]
    · intro l _ hlj; rw [Matrix.smul_mul, fc7Idem_mul l j, ite_eq_right hlj, smul_zero]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  have hc_bin : ∀ a j : Fin 4, c a j = 0 ∨ c a j = 1 := fun a j ↦ by
    have hsq : (E a * E a) * fc7Idem j = (c a j * c a j) • fc7Idem j := by
      rw [mul_assoc, hmul, Matrix.mul_smul, hmul, smul_smul]
    rw [hE_orth a a, ite_eq_left rfl, hmul] at hsq
    have hsub : (c a j * c a j - c a j) • fc7Idem j = 0 := by rw [sub_smul, hsq, sub_self]
    exact (smul_eq_zero.mp hsub).elim
      (fun hz ↦ (mul_eq_zero.mp (by linarith : c a j * (c a j - 1) = 0)).imp id fun h ↦ by linarith)
      fun h0 ↦ (fc7Idem_ne_zero j h0).elim
  have hcol_sum : ∀ j : Fin 4, ∑ a : Fin 4, c a j = 1 := fun j ↦ by
    have hs : (∑ a : Fin 4, E a) * fc7Idem j = fc7Idem j := by
      rw [hE_sum, ← fc7Idem_sum, Finset.sum_mul, Finset.sum_eq_single j]
      · rw [fc7Idem_mul j j, ite_eq_left rfl]
      · intro l _ hlj; rw [fc7Idem_mul l j, ite_eq_right hlj]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    rw [Finset.sum_mul] at hs; simp_rw [hmul] at hs; rw [← Finset.sum_smul] at hs
    have hsub : (∑ a : Fin 4, c a j - 1) • fc7Idem j = 0 := by rw [sub_smul, one_smul, hs, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (fc7Idem_ne_zero j))
  have hrow_ge : ∀ a : Fin 4, 1 ≤ ∑ j : Fin 4, c a j := fun a ↦ by
    rw [Fin.sum_univ_four]
    rcases hc_bin a 0 with h0 | h0 <;> rcases hc_bin a 1 with h1 | h1 <;>
      rcases hc_bin a 2 with h2 | h2 <;> rcases hc_bin a 3 with h3 | h3
    · exfalso; exact hE_ne a (by rw [hc_eq a, Fin.sum_univ_four, h0, h1, h2, h3]; simp)
    all_goals linarith
  have hrow1 : ∑ j : Fin 4, c 1 j = 1 := by
    have htot : ∑ a : Fin 4, ∑ j : Fin 4, c a j = 4 := by
      rw [Finset.sum_comm]; simp_rw [hcol_sum]; norm_num
    rw [Fin.sum_univ_four] at htot
    have := hrow_ge 0; have := hrow_ge 1; have := hrow_ge 2; have := hrow_ge 3; linarith
  have hE1_which : E 1 = fc7Idem 0 ∨ E 1 = fc7Idem 1 ∨ E 1 = fc7Idem 2 ∨ E 1 = fc7Idem 3 := by
    rw [Fin.sum_univ_four] at hrow1; have hexp := hc_eq 1; rw [Fin.sum_univ_four] at hexp
    rcases hc_bin 1 0 with h0 | h0 <;> rcases hc_bin 1 1 with h1 | h1 <;>
      rcases hc_bin 1 2 with h2 | h2 <;> rcases hc_bin 1 3 with h3 | h3
    all_goals first | linarith | (rw [hexp, h0, h1, h2, h3]; simp)
  have hE1' : E 1 = ∑ i : Fin 4, θ i • (foldedCubeGraph 7).distMatrix i.val := by
    simpa using hE1
  have hθ_of_idem : ∀ (j : Fin 4), E 1 = fc7Idem j → ∀ i : Fin 4, θ i = fc7QMat i j / 64 :=
    fun j hEj i ↦ by
      have hEq := eq_div_card_of_distMatrix hconn hdiam hE1'
        (by rw [hcard, hEj]; exact fc7Idem_expand j) i
      rwa [hcard] at hEq
  have hcheck_ext : ∀ (v : Fin 4 → ℝ) (l : ℝ), θ = v → l ≠ 0 → v 1 - v 2 = l * (v 0 - v 3) →
      (∀ (k : ℕ) (hk : k ≤ 4), extendQSequence 3 7 (Or.inr rfl) v ⟨k + 1, by omega⟩ -
          extendQSequence 3 7 (Or.inr rfl) v ⟨k + 2, by omega⟩ =
        l * (extendQSequence 3 7 (Or.inr rfl) v ⟨k, by omega⟩ -
          extendQSequence 3 7 (Or.inr rfl) v ⟨k + 3, by omega⟩)) →
      SatisfiesLeonardRecurrence 7 (extendQSequence 3 7 (Or.inr rfl) θ) lam := by
    intro v l hv hl hv0 hvk
    have hrec_v : SatisfiesLeonardRecurrence 3 θ l := by
      rw [satisfiesLeonardRecurrence_iff]; refine ⟨hl, fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      simpa [hv] using hv0
    obtain rfl : lam = l := IsQSequence.unique_leonard_param le_rfl hθ hrec hrec_v
    rw [hv, satisfiesLeonardRecurrence_iff]; exact ⟨hl, fun k hk ↦ hvk k (by omega)⟩
  rcases hE1_which with hEj | hEj | hEj | hEj
  · have h01 : θ 0 = θ 1 := by
      rw [hθ_of_idem 0 hEj 0, hθ_of_idem 0 hEj 1]; norm_num [fc7QMat, fc7QInt]
    exact absurd (hinj h01) (by decide)
  · refine hcheck_ext ![21 / 64, 9 / 64, 1 / 64, -3 / 64] (1 / 3)
      (funext fun i ↦ by rw [hθ_of_idem 1 hEj i]; fin_cases i <;> norm_num [fc7QMat, fc7QInt])
      (by norm_num) (by norm_num) fun k hk ↦ ?_
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
      rfl | rfl | rfl | rfl | rfl <;> norm_num [extendQSequence_def]
  · have h12 : θ 1 = θ 2 := by
      rw [hθ_of_idem 2 hEj 1, hθ_of_idem 2 hEj 2]; norm_num [fc7QMat, fc7QInt]
    exact absurd (hinj h12) (by decide)
  · refine hcheck_ext ![7 / 64, -5 / 64, 3 / 64, -1 / 64] (-1)
      (funext fun i ↦ by rw [hθ_of_idem 3 hEj i]; fin_cases i <;> norm_num [fc7QMat, fc7QInt])
      (by norm_num) (by norm_num) fun k hk ↦ ?_
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
      rfl | rfl | rfl | rfl | rfl <;> norm_num [extendQSequence_def]

/-- Intended-domain `[Nontrivial]` witness: `foldedCubeGraph 7` is a Lewis pseudoquotient. -/
theorem isPseudoquotient_foldedCubeGraph_seven : IsPseudoquotient (foldedCubeGraph 7) 3 :=
  isPseudoquotientWith_foldedCubeGraph_seven.isPseudoquotient

end SharpnessAndFoldedCubeSeven

/-! ### 3. Leonard's Recurrence Theorem, Lewis's Homotopy Theorem, and Consequences -/

section LewisHomotopyMain

/-- **Leonard's Four-Term Recurrence Theorem**: every $Q$-sequence `θ` of a finite distance-regular
graph `G` of diameter `d ≥ 3` satisfies `SatisfiesLeonardRecurrence d θ lam` for some nonzero
`lam : ℝ`. -/
theorem IsQSequence.exists_leonard_param {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ}
    (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hθ : IsQSequence G d θ) :
    ∃ lam : ℝ, SatisfiesLeonardRecurrence d θ lam :=
  IsQSequence.exists_leonard_param_of_isDistanceRegular hDR hd hθ

/-- Existence and uniqueness of the Leonard recurrence parameter `lam` for `d ≥ 3`. -/
theorem IsQSequence.existsUnique_leonard_param {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ}
    (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hθ : IsQSequence G d θ) :
    ∃! lam : ℝ, SatisfiesLeonardRecurrence d θ lam := by
  obtain ⟨lam, hlam⟩ := IsQSequence.exists_leonard_param hDR hd hθ
  exact ⟨lam, hlam, fun _ h' ↦ IsQSequence.unique_leonard_param hd hθ h' hlam⟩

/-- Uniqueness of the covering diameter `D ∈ {2 * d, 2 * d + 1}` of any Lewis pseudoquotient. -/
theorem IsPseudoquotient.existsUnique_covering_diam {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (h : IsPseudoquotient G d) :
    ∃! D : ℕ, IsPseudoquotientWith G d D := by
  rw [isPseudoquotient_def] at h; obtain ⟨D, hD⟩ := h
  obtain ⟨k, arr, hDR⟩ := hD.exists_isDistanceRegular
  obtain ⟨θ, hθ⟩ := isQPolynomial_iff_exists_isQSequence.mp hD.isQPolynomial
  obtain ⟨lam, hlam⟩ := IsQSequence.exists_leonard_param hDR hD.three_le hθ
  exact ⟨D, hD, fun _ hD' ↦ IsPseudoquotientWith.eq_of_exists_leonard_param hD' hD
    ⟨θ, lam, hθ, hlam⟩⟩

/-- **Lewis's Homotopy Theorem for $Q$-Polynomial Distance-Regular Graphs**: in any finite
$Q$-polynomial distance-regular graph `G` of diameter `d ≥ 3` and valency `k ≥ 3`,
`G.lewisSubgroup x 6 ≠ ⊥`, and if `G.lewisSubgroup x 6 ≠ ⊤` then `G` is a Lewis pseudoquotient with
covering diameter `D ∈ {2 * d, 2 * d + 1}` satisfying
`G.lewisSubgroup x 6 = G.lewisSubgroup x (D - 1) ≠ G.lewisSubgroup x D = ⊤`. -/
theorem IsDistanceRegular.lewis_homotopy_qPolynomial {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d}
    (hDR : G.IsDistanceRegular k d arr) (hQ : G.IsQPolynomial d)
    (hd : 3 ≤ d) (hk : 3 ≤ k) (x : V) :
    G.lewisSubgroup x 6 ≠ ⊥ ∧
      (G.lewisSubgroup x 6 ≠ ⊤ → ∃ D : ℕ, IsPseudoquotientWith G d D ∧
        G.lewisSubgroup x 6 = G.lewisSubgroup x (D - 1) ∧
        G.lewisSubgroup x (D - 1) ≠ G.lewisSubgroup x D ∧ G.lewisSubgroup x D = ⊤) :=
  hDR.lewis_homotopy_qPolynomial_of_isDistanceRegular hQ hd hk x

/-- Nontriviality of `G.lewisSubgroup x 6` for any finite $Q$-polynomial distance-regular graph `G`
with `d ≥ 3` and `k ≥ 3`. -/
theorem IsDistanceRegular.lewisSubgroup_six_ne_bot_of_isQPolynomial {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d}
    (hDR : G.IsDistanceRegular k d arr) (hQ : G.IsQPolynomial d)
    (hd : 3 ≤ d) (hk : 3 ≤ k) (x : V) : G.lewisSubgroup x 6 ≠ ⊥ :=
  (hDR.lewis_homotopy_qPolynomial hQ hd hk x).1

/-- Every finite $Q$-polynomial distance-regular graph with `d ≥ 3` and `k ≥ 3` contains a simple
cycle of length at most `6`. -/
theorem IsDistanceRegular.exists_cycle_length_le_six_of_isQPolynomial {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d}
    (hDR : G.IsDistanceRegular k d arr) (hQ : G.IsQPolynomial d) (hd : 3 ≤ d) (hk : 3 ≤ k) :
    ∃ (y : V) (c : G.Walk y y), c.IsCycle ∧ c.length ≤ 6 := by
  obtain ⟨x⟩ := hDR.connected.nonempty
  have hne := hDR.lewisSubgroup_six_ne_bot_of_isQPolynomial hQ hd hk x
  by_contra! hno; apply hne
  rw [lewisSubgroup_eq_normalClosure_cycles, Subgroup.normalClosure_eq_bot_iff]
  rintro _ ⟨y, _, c, hc, hlen, rfl⟩; exact absurd hlen (not_le_of_gt (hno y c hc))

/-- If a finite $Q$-polynomial distance-regular graph `G` with `d ≥ 3` and `k ≥ 3` is not a Lewis
pseudoquotient, then `G.lewisSubgroup x 6 = ⊤`. -/
theorem IsDistanceRegular.lewisSubgroup_six_eq_top_of_not_isPseudoquotient {V : Type*}
    [Fintype V] {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d}
    (hDR : G.IsDistanceRegular k d arr) (hQ : G.IsQPolynomial d)
    (hd : 3 ≤ d) (hk : 3 ≤ k) (hnpq : ¬ IsPseudoquotient G d) (x : V) :
    G.lewisSubgroup x 6 = ⊤ := by
  by_contra hne
  obtain ⟨_, hD, -⟩ := (hDR.lewis_homotopy_qPolynomial hQ hd hk x).2 hne
  exact hnpq hD.isPseudoquotient

/-- Topological `2`-complex form: if `G` is not a Lewis pseudoquotient, then
`G.BoundedCycleComplex hDR.connected x 6` is simply connected. -/
theorem IsDistanceRegular.simplyConnectedSpace_six_of_not_isPseudoquotient {V : Type*}
    [Fintype V] {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d}
    (hDR : G.IsDistanceRegular k d arr) (hQ : G.IsQPolynomial d)
    (hd : 3 ≤ d) (hk : 3 ≤ k) (hnpq : ¬ IsPseudoquotient G d) (x : V) :
    SimplyConnectedSpace (G.BoundedCycleComplex hDR.connected x 6) :=
  (simplyConnectedSpace_boundedCycleComplex_iff hDR.connected x 6).mpr
    ((lewisSubgroup_eq_top_iff_isRelSimplyConnected hDR.connected x 6).mp
      (hDR.lewisSubgroup_six_eq_top_of_not_isPseudoquotient hQ hd hk hnpq x))

/-- Unique-covering-diameter form of Lewis's $Q$-polynomial homotopy theorem when
`G.lewisSubgroup x 6 ≠ ⊤`. -/
theorem IsDistanceRegular.existsUnique_covering_diam_lewisSubgroup {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d}
    (hDR : G.IsDistanceRegular k d arr) (hQ : G.IsQPolynomial d)
    (hd : 3 ≤ d) (hk : 3 ≤ k) {x : V} (hne : G.lewisSubgroup x 6 ≠ ⊤) :
    IsPseudoquotient G d ∧ (∃! D : ℕ, IsPseudoquotientWith G d D) ∧
      (∃! D : ℕ, IsPseudoquotientWith G d D ∧
        G.lewisSubgroup x 6 = G.lewisSubgroup x (D - 1) ∧
        G.lewisSubgroup x (D - 1) ≠ G.lewisSubgroup x D ∧ G.lewisSubgroup x D = ⊤) := by
  obtain ⟨D, hD, h6, hstep, htop⟩ := (hDR.lewis_homotopy_qPolynomial hQ hd hk x).2 hne
  have hpq : IsPseudoquotient G d := hD.isPseudoquotient
  have huniq := IsPseudoquotient.existsUnique_covering_diam hpq
  exact ⟨hpq, huniq, ⟨D, ⟨hD, h6, hstep, htop⟩, fun _ hD' ↦ huniq.unique hD'.1 hD⟩⟩

end LewisHomotopyMain

end SimpleGraph

end
