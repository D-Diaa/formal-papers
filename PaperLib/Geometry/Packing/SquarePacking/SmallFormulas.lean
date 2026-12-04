module

public import PaperLib.Geometry.Packing.SquarePacking.Cornering

/-!
# Exact Optimal Side Formulas for Six and Seven Squares

Piecewise-linear container side expressions, linear-coordinate packing strategies, corner-frame
perpendicular chain coverings, three seven-square obstruction lower bounds, and the exact optimal
container side formulas and complete strategy families for six and seven squares on `decNonnegCone`
and `ell2DecCone`.

## Main declarations

- Six- and seven-square formula expressions: `sixSquareSideExpr`, `sixSquareSideExpr_def`,
  `sixSquareSideExpr_apply`, `continuous_sixSquareSideExpr`, `sixSquareSideExpr_smul_nonneg`,
  `sixSquareSideExpr_add_le`, `convexOn_sixSquareSideExpr`, `sevenSquareSideExpr`,
  `sevenSquareSideExpr_def`, `sevenSquareSideExpr_apply`, `sevenSquareSideExpr_eq_min`,
  `continuous_sevenSquareSideExpr`, `sevenSquareSideExpr_smul_nonneg`
- Six-square strategy and exact optimal side: `sixSquareStrategy`,
  `strategyCost_sixSquareStrategy`, `optSquareSide_six_eq`, `optSideN_six_eq`,
  `isCompleteStrategyFamily_sixSquareStrategy`
- Seven-square strategies, corner-frame covering chains, lower bounds, and exact optimal side:
  `sevenStrategyTop`, `sevenStrategyCenter`, `sevenStrategyRight`,
  `strategyCost_sevenStrategyTop`, `strategyCost_sevenStrategyCenter`,
  `strategyCost_sevenStrategyRight`, `exists_covering_chains_of_corner_frame`,
  `exists_four_chain_of_seven_corner_frame`, `seven_three_lower_bounds_optSquareSide`,
  `seven_three_lower_bounds_optSideN`, `optSquareSide_seven_eq`, `optSideN_seven_eq`,
  `isCompleteStrategyFamily_sevenStrategies`

## References

- Peter Brass, William Moser, and János Pach, *Research Problems in Discrete Geometry*,
  Springer New York, 2005, doi:10.1007/0-387-29929-7.
- János Pach and Pankaj K. Agarwal, *Combinatorial Geometry*, Wiley, 1995,
  doi:10.1002/9781118033203.
- J. W. Moon and L. Moser, *Some packing and covering theorems*,
  Colloquium Mathematicum 17(1) (1967), 103–110, doi:10.4064/cm-17-1-103-110.
- A. Meir and L. Moser, *On packing of squares and cubes*,
  Journal of Combinatorial Theory 5(2) (1968), 126–134, doi:10.1016/s0021-9800(68)80047-x.
- Marc M. Paulhus, *An Algorithm for Packing Squares*,
  Journal of Combinatorial Theory, Series A 82(2) (1998), 147–157, doi:10.1006/jcta.1997.2836.
- Stefan Hougardy, *On packing squares into a rectangle*,
  Computational Geometry 44(8) (2011), 456–463, doi:10.1016/j.comgeo.2011.05.001.
-/

public section

namespace PaperLib.EuclideanGeometry

/-! ### Six- and seven-square formula expressions -/

section FormulaExpressions

/-- The piecewise-linear six-square optimal container side expression
`max (v 0 + v 1) (max (v 2 + v 3 + v 4) (v 1 + v 4 + v 5))` on `Fin 6 → ℝ`. -/
@[expose] def sixSquareSideExpr (v : Fin 6 → ℝ) : ℝ :=
  max (v 0 + v 1) (max (v 2 + v 3 + v 4) (v 1 + v 4 + v 5))

theorem sixSquareSideExpr_def (v : Fin 6 → ℝ) :
    sixSquareSideExpr v = max (v 0 + v 1) (max (v 2 + v 3 + v 4) (v 1 + v 4 + v 5)) := rfl

@[grind =]
theorem sixSquareSideExpr_apply (v : Fin 6 → ℝ) :
    sixSquareSideExpr v = max (v 0 + v 1) (max (v 2 + v 3 + v 4) (v 1 + v 4 + v 5)) := rfl

/-- Continuity of `sixSquareSideExpr` on `Fin 6 → ℝ`. -/
theorem continuous_sixSquareSideExpr : Continuous sixSquareSideExpr := by
  rw [show sixSquareSideExpr = fun v : Fin 6 → ℝ ↦
      max (v 0 + v 1) (max (v 2 + v 3 + v 4) (v 1 + v 4 + v 5)) from funext sixSquareSideExpr_def]
  exact ((continuous_apply 0).add (continuous_apply 1)).max
    ((((continuous_apply 2).add (continuous_apply 3)).add (continuous_apply 4)).max
      (((continuous_apply 1).add (continuous_apply 4)).add (continuous_apply 5)))

/-- Nonnegative homogeneity of `sixSquareSideExpr` on `Fin 6 → ℝ`. -/
theorem sixSquareSideExpr_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (v : Fin 6 → ℝ) :
    sixSquareSideExpr (c • v) = c * sixSquareSideExpr v := by
  simp only [sixSquareSideExpr_apply, Pi.smul_apply, smul_eq_mul, ← mul_add,
    ← mul_max_of_nonneg _ _ hc]

/-- Subadditivity of `sixSquareSideExpr` on `Fin 6 → ℝ`. -/
theorem sixSquareSideExpr_add_le (v w : Fin 6 → ℝ) :
    sixSquareSideExpr (v + w) ≤ sixSquareSideExpr v + sixSquareSideExpr w := by
  simp only [sixSquareSideExpr_apply, Pi.add_apply, max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · linarith [le_max_left (v 0 + v 1) (max (v 2 + v 3 + v 4) (v 1 + v 4 + v 5)),
      le_max_left (w 0 + w 1) (max (w 2 + w 3 + w 4) (w 1 + w 4 + w 5))]
  · linarith [le_max_right (v 0 + v 1) (max (v 2 + v 3 + v 4) (v 1 + v 4 + v 5)),
      le_max_left (v 2 + v 3 + v 4) (v 1 + v 4 + v 5),
      le_max_right (w 0 + w 1) (max (w 2 + w 3 + w 4) (w 1 + w 4 + w 5)),
      le_max_left (w 2 + w 3 + w 4) (w 1 + w 4 + w 5)]
  · linarith [le_max_right (v 0 + v 1) (max (v 2 + v 3 + v 4) (v 1 + v 4 + v 5)),
      le_max_right (v 2 + v 3 + v 4) (v 1 + v 4 + v 5),
      le_max_right (w 0 + w 1) (max (w 2 + w 3 + w 4) (w 1 + w 4 + w 5)),
      le_max_right (w 2 + w 3 + w 4) (w 1 + w 4 + w 5)]

/-- Global convexity of `sixSquareSideExpr` on `Fin 6 → ℝ`. -/
theorem convexOn_sixSquareSideExpr : ConvexOn ℝ Set.univ sixSquareSideExpr :=
  ⟨convex_univ, fun _ _ _ _ a b ha hb _ ↦ by
    simp only [smul_eq_mul]
    exact (sixSquareSideExpr_add_le _ _).trans_eq <| by
      rw [sixSquareSideExpr_smul_nonneg ha, sixSquareSideExpr_smul_nonneg hb]⟩

/-- The piecewise-linear seven-square optimal container side expression on `Fin 7 → ℝ`. -/
@[expose] def sevenSquareSideExpr (v : Fin 7 → ℝ) : ℝ :=
  max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩))
    (min (max (v 3 + v 4 + v 5 + v 6) (v 1 + v 2 + v 5))
      (min (max (v 0 + v 5 + v 6) (v 1 + v 3 + v 6)) (v 1 + v 4 + v 5 + v 6)))

theorem sevenSquareSideExpr_def (v : Fin 7 → ℝ) :
    sevenSquareSideExpr v =
      max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩))
        (min (max (v 3 + v 4 + v 5 + v 6) (v 1 + v 2 + v 5))
          (min (max (v 0 + v 5 + v 6) (v 1 + v 3 + v 6)) (v 1 + v 4 + v 5 + v 6))) := rfl

@[grind =]
theorem sevenSquareSideExpr_apply (v : Fin 7 → ℝ) :
    sevenSquareSideExpr v =
      max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩))
        (min (max (v 3 + v 4 + v 5 + v 6) (v 1 + v 2 + v 5))
          (min (max (v 0 + v 5 + v 6) (v 1 + v 3 + v 6)) (v 1 + v 4 + v 5 + v 6))) := rfl

/-- Distributivity rewriting `sevenSquareSideExpr` as the minimum of the three seven-square
strategy cost expressions. -/
theorem sevenSquareSideExpr_eq_min (v : Fin 7 → ℝ) :
    sevenSquareSideExpr v =
      min (max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩))
            (max (v 3 + v 4 + v 5 + v 6) (v 1 + v 2 + v 5)))
        (min (max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩))
              (max (v 0 + v 5 + v 6) (v 1 + v 3 + v 6)))
          (max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩))
            (v 1 + v 4 + v 5 + v 6))) := by
  simp only [sevenSquareSideExpr_def, max_min_distrib_left]

/-- Continuity of `sevenSquareSideExpr` on `Fin 7 → ℝ`. -/
theorem continuous_sevenSquareSideExpr : Continuous sevenSquareSideExpr := by
  rw [show sevenSquareSideExpr = fun v : Fin 7 → ℝ ↦
      max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩))
        (min (max (v 3 + v 4 + v 5 + v 6) (v 1 + v 2 + v 5))
          (min (max (v 0 + v 5 + v 6) (v 1 + v 3 + v 6)) (v 1 + v 4 + v 5 + v 6))) from
    funext sevenSquareSideExpr_def]
  have h6 : Continuous (fun v : Fin 7 → ℝ ↦ sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩)) :=
    continuous_sixSquareSideExpr.comp
      (continuous_pi fun i ↦ continuous_apply (⟨i.1, by omega⟩ : Fin 7))
  have hc : ∀ i : Fin 7, Continuous (fun v : Fin 7 → ℝ ↦ v i) := continuous_apply
  exact h6.max ((((((hc 3).add (hc 4)).add (hc 5)).add (hc 6)).max
    (((hc 1).add (hc 2)).add (hc 5))).min
    (((((hc 0).add (hc 5)).add (hc 6)).max (((hc 1).add (hc 3)).add (hc 6))).min
      ((((hc 1).add (hc 4)).add (hc 5)).add (hc 6))))

/-- Nonnegative homogeneity of `sevenSquareSideExpr` on `Fin 7 → ℝ`. -/
theorem sevenSquareSideExpr_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (v : Fin 7 → ℝ) :
    sevenSquareSideExpr (c • v) = c * sevenSquareSideExpr v := by
  have h6 : sixSquareSideExpr (fun i ↦ (c • v) ⟨i.1, by omega⟩) =
      c * sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩) :=
    sixSquareSideExpr_smul_nonneg hc (fun i ↦ v ⟨i.1, by omega⟩)
  rw [sevenSquareSideExpr_def, sevenSquareSideExpr_def, h6]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, ← mul_max_of_nonneg _ _ hc,
    ← mul_min_of_nonneg _ _ hc]

end FormulaExpressions

/-! ### Shared certificate helpers and exact optimal side for six squares -/

section SixSquares

private def lcLsub {n : ℕ} (i : Fin n) : LinCoord n := LinCoord.ofL.sub (LinCoord.ofS i)

private lemma sum_toFinset_pair {n : ℕ} (v : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    ∑ i ∈ ([a, b] : List (Fin n)).toFinset, v i = v a + v b := by
  have h : ([a, b] : List (Fin n)).toFinset = {a, b} := by ext x; simp
  rw [h, Finset.sum_pair hab]

private lemma sum_toFinset_triple {n : ℕ} (v : Fin n → ℝ) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ i ∈ ([a, b, c] : List (Fin n)).toFinset, v i = v a + v b + v c := by
  have h : ([a, b, c] : List (Fin n)).toFinset = {a, b, c} := by ext x; simp
  rw [h, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring

private lemma sum_toFinset_quad {n : ℕ} (v : Fin n → ℝ) {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : a ≠ c → b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ i ∈ ([a, b, c, d] : List (Fin n)).toFinset, v i = v a + v b + v c + v d := by
  have h : ([a, b, c, d] : List (Fin n)).toFinset = {a, b, c, d} := by ext x; simp
  rw [h, Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc hac, hbd]), Finset.sum_pair hcd]; ring

private lemma sum_vec6 (c0 c1 c2 c3 c4 c5 : ℤ) (v : Fin 6 → ℝ) :
    (∑ i : Fin 6, ((![c0, c1, c2, c3, c4, c5] : Fin 6 → ℤ) i : ℝ) * v i) =
      c0 * v 0 + c1 * v 1 + c2 * v 2 + c3 * v 3 + c4 * v 4 + c5 * v 5 := by
  rw [Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private def sixTerms : List (Fin 6 → ℤ) :=
  [![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 0], ![0, 1, 0, 0, 1, 1]]

private def sixLinX : Fin 6 → LinCoord 6 :=
  ![LinCoord.zero, lcLsub 1, LinCoord.zero, LinCoord.ofS 2, lcLsub 4, lcLsub 5]

private def sixLinY : Fin 6 → LinCoord 6 :=
  ![LinCoord.zero, LinCoord.zero, lcLsub 2, lcLsub 3, lcLsub 4, LinCoord.ofS 1]

private def sixChains : List (List (Fin 6)) :=
  [[0, 1], [2, 3, 4], [1, 5, 4]]

private lemma sixSquareStrategy_exists :
    ∃ σ : PackingStrategy 6, ∀ v ∈ decNonnegCone 6, strategyCost σ v = sixSquareSideExpr v := by
  obtain ⟨σ, hspec⟩ := exists_strategy_of_verifyUniformCoords (terms := sixTerms) (x := sixLinX)
    (y := sixLinY) (g := sixSquareSideExpr) (chains := sixChains)
    (by decide) (by decide : 0 < 6)
    (fun v _ t ht ↦ by
      simp only [sixTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · rw [sum_vec6]
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero,
          sixSquareSideExpr_apply, le_max_iff]
        exact Or.inl le_rfl
      · rw [sum_vec6]
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, zero_add, add_zero,
          sixSquareSideExpr_apply, le_max_iff]
        exact Or.inr (Or.inl le_rfl)
      · rw [sum_vec6]
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, zero_add, add_zero,
          sixSquareSideExpr_apply, le_max_iff]
        exact Or.inr (Or.inr le_rfl))
    (fun v hv ↦ by
      have hv_nn := (mem_decNonnegCone_iff.mp hv).2
      exact (add_nonneg (hv_nn 0) (hv_nn 1)).trans (le_max_left _ _))
    (by decide)
  refine ⟨σ, fun v hv ↦ ?_⟩
  obtain ⟨hle, hch⟩ := hspec v hv
  refine le_antisymm hle ?_
  have h1 := hch [0, 1] (by simp [sixChains])
  have h2 := hch [2, 3, 4] (by simp [sixChains])
  have h3 := hch [1, 5, 4] (by simp [sixChains])
  rw [sum_toFinset_pair v (by decide)] at h1
  rw [sum_toFinset_triple v (by decide) (by decide) (by decide)] at h2
  rw [sum_toFinset_triple v (by decide) (by decide) (by decide)] at h3
  rw [sixSquareSideExpr_apply, max_le_iff, max_le_iff]
  exact ⟨h1, h2, by linarith⟩

/-- The canonical six-square packing strategy `σ_6`. -/
noncomputable def sixSquareStrategy : PackingStrategy 6 :=
  sixSquareStrategy_exists.choose

/-- Exact cost of `sixSquareStrategy` on `decNonnegCone 6`. -/
theorem strategyCost_sixSquareStrategy {v : Fin 6 → ℝ} (hv : v ∈ decNonnegCone 6) :
    strategyCost sixSquareStrategy v = sixSquareSideExpr v :=
  sixSquareStrategy_exists.choose_spec v hv

private lemma sum_card_three_fin5_ge {w : Fin 5 → ℝ} (hw_anti : Antitone w)
    {I : Finset (Fin 5)} (hcard : I.card = 3) :
    w 2 + w 3 + w 4 ≤ ∑ i ∈ I, w i := by
  let e := I.orderEmbOfFin hcard
  have he01 : (e 0).1 < (e 1).1 := e.strictMono (by decide : (0 : Fin 3) < 1)
  have he12 : (e 1).1 < (e 2).1 := e.strictMono (by decide : (1 : Fin 3) < 2)
  have : (e 2).1 < 5 := (e 2).isLt
  have himg : Finset.image e Finset.univ = I := by
    ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ Finset.orderEmbOfFin_mem I hcard k, fun ha ↦ ?_⟩
    change a ∈ (I : Set (Fin 5)) at ha
    rwa [← Finset.range_orderEmbOfFin I hcard] at ha
  have heq : ∑ i ∈ I, w i = w (e 0) + w (e 1) + w (e 2) := by
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h), Fin.sum_univ_three]
  linarith [hw_anti (Fin.le_iff_val_le_val.mpr (by omega) : e 0 ≤ (2 : Fin 5)),
    hw_anti (Fin.le_iff_val_le_val.mpr (by omega) : e 1 ≤ (3 : Fin 5)),
    hw_anti (Fin.le_iff_val_le_val.mpr (by omega) : e 2 ≤ (4 : Fin 5))]

private lemma five_triple_le_optSquareSide_pos {w : Fin 5 → ℝ}
    (hw : w ∈ decNonnegCone 5) (hw_pos : ∀ i, 0 < w i) :
    w 2 + w 3 + w 4 ≤ optSquareSide w := by
  classical
  obtain ⟨hw_anti, hw_nn⟩ := mem_decNonnegCone_iff.mp hw
  obtain ⟨x, y, hpack⟩ := hasAxisParallelSquarePacking_optSquareSide_finite hw_nn
  have hpack_iff := isAxisParallelSquarePacking_iff.mp hpack
  by_cases hx3 : ∃ I : Finset (Fin 5), I.card = 3 ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → IsXDisjoint w x i j
  · obtain ⟨I, hcard, hdisj⟩ := hx3
    exact (sum_card_three_fin5_ge hw_anti hcard).trans
      (sum_le_of_xDisjoint hpack (fun i _ ↦ hw_nn i) fun i hi j hj hij _ _ ↦ hdisj i hi j hj hij)
  · let A : Finset (Fin 5) :=
      Finset.univ.filter fun i ↦ ∀ k : Fin 5, k ≠ i → ¬ (x k + w k ≤ x i)
    let B : Finset (Fin 5) :=
      Finset.univ.filter fun i ↦ ∃ k : Fin 5, k ≠ i ∧ x k + w k ≤ x i
    have hcard_sum : A.card + B.card = 5 := by
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
        obtain ⟨k, hki, hk⟩ := (Finset.mem_filter.mp hiB).2
        exact (Finset.mem_filter.mp hiA).2 k hki hk
      have hun : A ∪ B = Finset.univ := by
        ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        by_cases h : ∀ k : Fin 5, k ≠ i → ¬ (x k + w k ≤ x i)
        · exact Or.inl h
        · push Not at h; exact Or.inr h
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_fin]
    have hno_left_B : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ¬ (x i + w i ≤ x j) := by
      intro i hiB j hjB hij hxij
      obtain ⟨k, hki, hxki⟩ := (Finset.mem_filter.mp hiB).2
      have hkj : k ≠ j := fun h ↦ by subst h; linarith [hw_pos i, hw_pos k]
      have hxkj : x k + w k ≤ x j := by linarith [hw_pos i]
      refine hx3 ⟨{k, i, j}, ?_, fun u hu z hz huz ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hki, hkj]), Finset.card_pair hij]
      · simp only [Finset.mem_insert, Finset.mem_singleton, isXDisjoint_iff] at hu hz ⊢
        rcases hu with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
        all_goals first
          | exact (huz rfl).elim
          | exact Or.inl hxki | exact Or.inr hxki
          | exact Or.inl hxkj | exact Or.inr hxkj
          | exact Or.inl hxij | exact Or.inr hxij
    have hA_y : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → IsYDisjoint w y i j := by
      intro i hiA j hjA hij
      rcases hpack_iff.2.2 i j hij (hw_pos i) (hw_pos j) with h | h | h | h
      · exact ((Finset.mem_filter.mp hjA).2 i hij h).elim
      · exact ((Finset.mem_filter.mp hiA).2 j hij.symm h).elim
      · exact isYDisjoint_iff.mpr (Or.inl h)
      · exact isYDisjoint_iff.mpr (Or.inr h)
    have hB_y : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → IsYDisjoint w y i j := by
      intro i hiB j hjB hij
      rcases hpack_iff.2.2 i j hij (hw_pos i) (hw_pos j) with h | h | h | h
      · exact (hno_left_B i hiB j hjB hij h).elim
      · exact (hno_left_B j hjB i hiB hij.symm h).elim
      · exact isYDisjoint_iff.mpr (Or.inl h)
      · exact isYDisjoint_iff.mpr (Or.inr h)
    obtain ⟨I, hcard, hIy⟩ : ∃ I : Finset (Fin 5), I.card = 3 ∧
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → IsYDisjoint w y i j := by
      rcases (by omega : 3 ≤ A.card ∨ 3 ≤ B.card) with hA3 | hB3
      · obtain ⟨I, hIA, hcard⟩ := Finset.exists_subset_card_eq hA3
        exact ⟨I, hcard, fun i hi j hj hij ↦ hA_y i (hIA hi) j (hIA hj) hij⟩
      · obtain ⟨I, hIB, hcard⟩ := Finset.exists_subset_card_eq hB3
        exact ⟨I, hcard, fun i hi j hj hij ↦ hB_y i (hIB hi) j (hIB hj) hij⟩
    exact (sum_card_three_fin5_ge hw_anti hcard).trans
      (sum_le_of_yDisjoint hpack (fun i _ ↦ hw_nn i) fun i hi j hj hij _ _ ↦ hIy i hi j hj hij)

private lemma five_triple_le_optSquareSide {w : Fin 5 → ℝ} (hw : w ∈ decNonnegCone 5) :
    w 2 + w 3 + w 4 ≤ optSquareSide w :=
  le_optSquareSide_of_pos
    ((((continuous_apply 2).add (continuous_apply 3)).add (continuous_apply 4)).continuousOn)
    (fun _ hu hu_pos ↦ five_triple_le_optSquareSide_pos hu hu_pos) w hw

/-- Exact optimal container side for six squares on `decNonnegCone 6`. -/
theorem optSquareSide_six_eq {v : Fin 6 → ℝ} (hv : v ∈ decNonnegCone 6) :
    optSquareSide v = sixSquareSideExpr v := by
  obtain ⟨hv_anti, hv_nn⟩ := mem_decNonnegCone_iff.mp hv
  refine le_antisymm ?_ ?_
  · exact (optSquareSide_le_strategyCost (by decide : 0 < 6) sixSquareStrategy hv_nn).trans_eq
      (strategyCost_sixSquareStrategy hv)
  · rw [sixSquareSideExpr_apply, max_le_iff]
    refine ⟨add_le_optSquareSide_two (by decide : 2 ≤ 6) hv_nn, max_le ?_ ?_⟩
    · let f : Fin 5 → Fin 6 := fun i ↦ ⟨i.1, by omega⟩
      have hf : Function.Injective f := fun a b h ↦ Fin.ext (by simpa [f] using h)
      have hw : v ∘ f ∈ decNonnegCone 5 := mem_decNonnegCone_iff.mpr
        ⟨fun a b hab ↦ hv_anti (Fin.le_iff_val_le_val.mpr hab), fun i ↦ hv_nn (f i)⟩
      obtain ⟨x, y, hpack⟩ := hasAxisParallelSquarePacking_optSquareSide_finite hv_nn
      have h56 : optSquareSide (v ∘ f) ≤ optSquareSide v :=
        optSquareSide_le_of_hasAxisParallelSquarePacking
          (hasAxisParallelSquarePacking_iff.mpr ⟨x ∘ f, y ∘ f, hpack.comp_injective hf⟩)
      exact (five_triple_le_optSquareSide hw).trans h56
    · have hcol := column_bound_optSquareSide (n := 6) le_rfl hv
      have hfilt : (Finset.univ.filter fun i : Fin 6 ↦ 4 ≤ i.1) = {4, 5} := by
        ext i; fin_cases i <;> decide
      rw [hfilt, Finset.sum_pair (by decide)] at hcol
      have h34 : v 4 ≤ v 3 := hv_anti (by decide : (3 : Fin 6) ≤ 4)
      have h1 : v ⟨1, by decide⟩ = v 1 := rfl
      have h3 : v ⟨3, by decide⟩ = v 3 := rfl
      have h5 : v ⟨6 - 1, by decide⟩ = v 5 := rfl
      rw [h1, h3, h5] at hcol
      refine le_trans ?_ hcol
      rw [le_min_iff]
      exact ⟨by linarith, by linarith⟩

/-- Exact 6-square truncation formula on `ell2DecCone`. -/
theorem optSideN_six_eq {s : lp (fun _ : ℕ ↦ ℝ) 2} (hs : s ∈ ell2DecCone) :
    optSideN 6 s = max (s 0 + s 1) (max (s 2 + s 3 + s 4) (s 1 + s 4 + s 5)) := by
  rw [optSideN_eq_optSquareSide_prefixVec, optSquareSide_six_eq (prefixVec_mem_decNonnegCone 6 hs)]
  simp [sixSquareSideExpr_apply, prefixVec_apply]

/-- Singleton completeness of `{sixSquareStrategy}` for six squares. -/
theorem isCompleteStrategyFamily_sixSquareStrategy :
    IsCompleteStrategyFamily ({sixSquareStrategy} : Finset (PackingStrategy 6)) := by
  rw [isCompleteStrategyFamily_iff]
  intro v hv
  refine ⟨fun σ hσ ↦ ?_, sixSquareStrategy, Finset.mem_singleton_self _, ?_⟩
  · rw [Finset.mem_singleton.mp hσ, optSquareSide_six_eq hv, strategyCost_sixSquareStrategy hv]
  · rw [strategyCost_sixSquareStrategy hv, optSquareSide_six_eq hv]

end SixSquares

/-! ### Seven-square packing strategies -/

section SevenStrategies

private lemma sum_vec7 (c0 c1 c2 c3 c4 c5 c6 : ℤ) (v : Fin 7 → ℝ) :
    (∑ i : Fin 7, ((![c0, c1, c2, c3, c4, c5, c6] : Fin 7 → ℤ) i : ℝ) * v i) =
      c0 * v 0 + c1 * v 1 + c2 * v 2 + c3 * v 3 + c4 * v 4 + c5 * v 5 + c6 * v 6 := by
  rw [Fin.sum_univ_seven]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma sixPrefix_apply (v : Fin 7 → ℝ) :
    sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩) =
      max (v 0 + v 1) (max (v 2 + v 3 + v 4) (v 1 + v 4 + v 5)) := rfl

private lemma sixPrefix_nonneg {v : Fin 7 → ℝ} (hv : v ∈ decNonnegCone 7) :
    0 ≤ sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩) := by
  have hv_nn := (mem_decNonnegCone_iff.mp hv).2
  exact (add_nonneg (hv_nn 0) (hv_nn 1)).trans (le_max_left _ _)

private def topTerms : List (Fin 7 → ℤ) :=
  [![1, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 0, 0], ![0, 1, 0, 0, 1, 1, 0],
   ![0, 0, 0, 1, 1, 1, 1], ![0, 1, 1, 0, 0, 1, 0]]

private def topLinX : Fin 7 → LinCoord 7 :=
  ![LinCoord.zero, lcLsub 1, lcLsub 2, LinCoord.zero, LinCoord.ofS 3, lcLsub 5,
    (LinCoord.ofS 3).add (LinCoord.ofS 4)]

private def topLinY : Fin 7 → LinCoord 7 :=
  ![LinCoord.zero, LinCoord.zero, LinCoord.ofS 1, lcLsub 3, lcLsub 4, lcLsub 5, lcLsub 6]

private def topChains : List (List (Fin 7)) :=
  [[0, 1], [3, 4, 2], [3, 4, 6, 5], [1, 2, 5]]

private def topCostExpr (v : Fin 7 → ℝ) : ℝ :=
  max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩))
    (max (v 3 + v 4 + v 5 + v 6) (v 1 + v 2 + v 5))

private lemma sevenStrategyTop_exists :
    ∃ σ : PackingStrategy 7, ∀ v ∈ decNonnegCone 7,
      strategyCost σ v =
        max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩))
          (max (v 3 + v 4 + v 5 + v 6) (v 1 + v 2 + v 5)) := by
  obtain ⟨σ, hspec⟩ := exists_strategy_of_verifyUniformCoords (terms := topTerms) (x := topLinX)
    (y := topLinY) (g := topCostExpr) (chains := topChains) (by decide) (by decide : 0 < 7)
    (fun v _ t ht ↦ by
      simp only [topTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · rw [sum_vec7, topCostExpr, sixPrefix_apply]
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, le_max_iff]
        exact Or.inl (Or.inl le_rfl)
      · rw [sum_vec7, topCostExpr, sixPrefix_apply]
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, zero_add, add_zero, le_max_iff]
        exact Or.inl (Or.inr (Or.inl le_rfl))
      · rw [sum_vec7, topCostExpr, sixPrefix_apply]
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, zero_add, add_zero, le_max_iff]
        exact Or.inl (Or.inr (Or.inr le_rfl))
      · rw [sum_vec7, topCostExpr]
        simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add, le_max_iff]
        exact Or.inr (Or.inl le_rfl)
      · rw [sum_vec7, topCostExpr]
        simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add, add_zero, le_max_iff]
        exact Or.inr (Or.inr le_rfl))
    (fun _ hv ↦ (sixPrefix_nonneg hv).trans (le_max_left _ _)) (by decide)
  refine ⟨σ, fun v hv ↦ ?_⟩
  obtain ⟨hle, hch⟩ := hspec v hv
  refine le_antisymm hle ?_
  have h1 := hch [0, 1] (by simp [topChains])
  have h2 := hch [3, 4, 2] (by simp [topChains])
  have h3 := hch [3, 4, 6, 5] (by simp [topChains])
  have h4 := hch [1, 2, 5] (by simp [topChains])
  rw [sum_toFinset_pair v (by decide)] at h1
  rw [sum_toFinset_triple v (by decide) (by decide) (by decide)] at h2
  rw [sum_toFinset_quad v (by decide) (by decide) (by decide) (fun _ ↦ by decide)
    (by decide) (by decide)] at h3
  rw [sum_toFinset_triple v (by decide) (by decide) (by decide)] at h4
  have h24 : v 4 ≤ v 2 := (mem_decNonnegCone_iff.mp hv).1 (by decide : (2 : Fin 7) ≤ 4)
  rw [sixPrefix_apply, max_le_iff, max_le_iff, max_le_iff, max_le_iff]
  exact ⟨⟨h1, by linarith, by linarith⟩, by linarith, h4⟩

/-- The `top` seven-square packing strategy `σ_top`. -/
noncomputable def sevenStrategyTop : PackingStrategy 7 :=
  sevenStrategyTop_exists.choose

/-- Exact cost of `sevenStrategyTop` on `decNonnegCone 7`. -/
theorem strategyCost_sevenStrategyTop {v : Fin 7 → ℝ} (hv : v ∈ decNonnegCone 7) :
    strategyCost sevenStrategyTop v =
      max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩))
        (max (v 3 + v 4 + v 5 + v 6) (v 1 + v 2 + v 5)) :=
  sevenStrategyTop_exists.choose_spec v hv

private def centerTerms : List (Fin 7 → ℤ) :=
  [![1, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 0, 0], ![0, 1, 0, 0, 1, 1, 0],
   ![1, 0, 0, 0, 0, 1, 1], ![0, 1, 0, 1, 0, 0, 1]]

private def centerLinX : Fin 7 → LinCoord 7 :=
  ![LinCoord.zero, lcLsub 1, LinCoord.zero, LinCoord.ofS 2, lcLsub 4, lcLsub 5,
    (lcLsub 5).sub (LinCoord.ofS 6)]

private def centerLinY : Fin 7 → LinCoord 7 :=
  ![LinCoord.zero, LinCoord.zero, lcLsub 2, lcLsub 3, lcLsub 4, LinCoord.ofS 1, LinCoord.ofS 1]

private def centerChains : List (List (Fin 7)) :=
  [[0, 1], [2, 3, 4], [1, 5, 4], [0, 6, 5], [1, 6, 3]]

private def centerCostExpr (v : Fin 7 → ℝ) : ℝ :=
  max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩))
    (max (v 0 + v 5 + v 6) (v 1 + v 3 + v 6))

private lemma sevenStrategyCenter_exists :
    ∃ σ : PackingStrategy 7, ∀ v ∈ decNonnegCone 7,
      strategyCost σ v =
        max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩))
          (max (v 0 + v 5 + v 6) (v 1 + v 3 + v 6)) := by
  obtain ⟨σ, hspec⟩ := exists_strategy_of_verifyUniformCoords (terms := centerTerms)
    (x := centerLinX) (y := centerLinY) (g := centerCostExpr) (chains := centerChains)
    (by decide) (by decide : 0 < 7)
    (fun v _ t ht ↦ by
      simp only [centerTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · rw [sum_vec7, centerCostExpr, sixPrefix_apply]
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, le_max_iff]
        exact Or.inl (Or.inl le_rfl)
      · rw [sum_vec7, centerCostExpr, sixPrefix_apply]
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, zero_add, add_zero, le_max_iff]
        exact Or.inl (Or.inr (Or.inl le_rfl))
      · rw [sum_vec7, centerCostExpr, sixPrefix_apply]
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, zero_add, add_zero, le_max_iff]
        exact Or.inl (Or.inr (Or.inr le_rfl))
      · rw [sum_vec7, centerCostExpr]
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, le_max_iff]
        exact Or.inr (Or.inl le_rfl)
      · rw [sum_vec7, centerCostExpr]
        simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add, add_zero, le_max_iff]
        exact Or.inr (Or.inr le_rfl))
    (fun _ hv ↦ (sixPrefix_nonneg hv).trans (le_max_left _ _)) (by decide)
  refine ⟨σ, fun v hv ↦ ?_⟩
  obtain ⟨hle, hch⟩ := hspec v hv
  refine le_antisymm hle ?_
  have h1 := hch [0, 1] (by simp [centerChains])
  have h2 := hch [2, 3, 4] (by simp [centerChains])
  have h3 := hch [1, 5, 4] (by simp [centerChains])
  have h4 := hch [0, 6, 5] (by simp [centerChains])
  have h5 := hch [1, 6, 3] (by simp [centerChains])
  rw [sum_toFinset_pair v (by decide)] at h1
  rw [sum_toFinset_triple v (by decide) (by decide) (by decide)] at h2
  rw [sum_toFinset_triple v (by decide) (by decide) (by decide)] at h3
  rw [sum_toFinset_triple v (by decide) (by decide) (by decide)] at h4
  rw [sum_toFinset_triple v (by decide) (by decide) (by decide)] at h5
  rw [sixPrefix_apply, max_le_iff, max_le_iff, max_le_iff, max_le_iff]
  exact ⟨⟨h1, h2, by linarith⟩, by linarith, by linarith⟩

/-- The `center` seven-square packing strategy `σ_center`. -/
noncomputable def sevenStrategyCenter : PackingStrategy 7 :=
  sevenStrategyCenter_exists.choose

/-- Exact cost of `sevenStrategyCenter` on `decNonnegCone 7`. -/
theorem strategyCost_sevenStrategyCenter {v : Fin 7 → ℝ} (hv : v ∈ decNonnegCone 7) :
    strategyCost sevenStrategyCenter v =
      max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩))
        (max (v 0 + v 5 + v 6) (v 1 + v 3 + v 6)) :=
  sevenStrategyCenter_exists.choose_spec v hv

private def rightTerms : List (Fin 7 → ℤ) :=
  [![1, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 0, 0], ![0, 1, 0, 0, 1, 1, 1]]

private def rightLinX : Fin 7 → LinCoord 7 :=
  ![LinCoord.zero, lcLsub 1, LinCoord.zero, LinCoord.ofS 2, lcLsub 4, lcLsub 5, lcLsub 6]

private def rightLinY : Fin 7 → LinCoord 7 :=
  ![LinCoord.zero, LinCoord.zero, lcLsub 2, lcLsub 3, lcLsub 4, LinCoord.ofS 1,
    (LinCoord.ofS 1).add (LinCoord.ofS 5)]

private def rightChains : List (List (Fin 7)) :=
  [[0, 1], [2, 3, 4], [1, 5, 6, 4]]

private def rightCostExpr (v : Fin 7 → ℝ) : ℝ :=
  max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩)) (v 1 + v 4 + v 5 + v 6)

private lemma sevenStrategyRight_exists :
    ∃ σ : PackingStrategy 7, ∀ v ∈ decNonnegCone 7,
      strategyCost σ v =
        max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩)) (v 1 + v 4 + v 5 + v 6) := by
  obtain ⟨σ, hspec⟩ := exists_strategy_of_verifyUniformCoords (terms := rightTerms) (x := rightLinX)
    (y := rightLinY) (g := rightCostExpr) (chains := rightChains) (by decide) (by decide : 0 < 7)
    (fun v _ t ht ↦ by
      simp only [rightTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · rw [sum_vec7, rightCostExpr, sixPrefix_apply]
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, le_max_iff]
        exact Or.inl (Or.inl le_rfl)
      · rw [sum_vec7, rightCostExpr, sixPrefix_apply]
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, zero_add, add_zero, le_max_iff]
        exact Or.inl (Or.inr (Or.inl le_rfl))
      · rw [sum_vec7, rightCostExpr]
        simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add, add_zero, le_max_iff]
        exact Or.inr le_rfl)
    (fun _ hv ↦ (sixPrefix_nonneg hv).trans (le_max_left _ _)) (by decide)
  refine ⟨σ, fun v hv ↦ ?_⟩
  obtain ⟨hle, hch⟩ := hspec v hv
  refine le_antisymm hle ?_
  have h1 := hch [0, 1] (by simp [rightChains])
  have h2 := hch [2, 3, 4] (by simp [rightChains])
  have h3 := hch [1, 5, 6, 4] (by simp [rightChains])
  rw [sum_toFinset_pair v (by decide)] at h1
  rw [sum_toFinset_triple v (by decide) (by decide) (by decide)] at h2
  rw [sum_toFinset_quad v (by decide) (by decide) (by decide) (fun _ ↦ by decide)
    (by decide) (by decide)] at h3
  have hv6 : 0 ≤ v 6 := (mem_decNonnegCone_iff.mp hv).2 6
  rw [sixPrefix_apply, max_le_iff, max_le_iff, max_le_iff]
  exact ⟨⟨h1, h2, by linarith⟩, by linarith⟩

/-- The `right` seven-square packing strategy `σ_right`. -/
noncomputable def sevenStrategyRight : PackingStrategy 7 :=
  sevenStrategyRight_exists.choose

/-- Exact cost of `sevenStrategyRight` on `decNonnegCone 7`. -/
theorem strategyCost_sevenStrategyRight {v : Fin 7 → ℝ} (hv : v ∈ decNonnegCone 7) :
    strategyCost sevenStrategyRight v =
      max (sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩)) (v 1 + v 4 + v 5 + v 6) :=
  sevenStrategyRight_exists.choose_spec v hv

end SevenStrategies

/-! ### Corner-frame covering chains, three seven-square bounds, and exact seven-square formula -/

section SevenExact

/-- Covering-chain property of a corner frame: in any packing of `m + 1` positive squares (`m ≥ 1`)
whose arms `rightArm s x` and `upperArm s y` cover `Finset.univ.erase 0`, form vertical and
horizontal chains, and intersect in at most one index, there exist a vertical chain `V` and a
horizontal chain `H` with `V ∪ H = Finset.univ.erase 0` and `(V ∩ H).card = 1`. -/
theorem exists_covering_chains_of_corner_frame {m : ℕ} (hm : 0 < m)
    {s x y : Fin (m + 1) → ℝ} {L : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hs_pos : ∀ i, 0 < s i)
    (hcov : rightArm s x ∪ upperArm s y = Finset.univ.erase 0)
    (hR : ∀ i ∈ rightArm s x, ∀ j ∈ rightArm s x, i ≠ j → IsYDisjoint s y i j)
    (hU : ∀ i ∈ upperArm s y, ∀ j ∈ upperArm s y, i ≠ j → IsXDisjoint s x i j)
    (hinter : (rightArm s x ∩ upperArm s y).card ≤ 1) :
    ∃ V H : Finset (Fin (m + 1)),
      V ∪ H = Finset.univ.erase 0 ∧
      (V ∩ H).card = 1 ∧
      (∀ i ∈ V, ∀ j ∈ V, i ≠ j → IsYDisjoint s y i j) ∧
      (∀ i ∈ H, ∀ j ∈ H, i ≠ j → IsXDisjoint s x i j) := by
  have hpack_iff := isAxisParallelSquarePacking_iff.mp hpack
  by_cases hne_inter : (rightArm s x ∩ upperArm s y).Nonempty
  · obtain ⟨k, hk⟩ := hne_inter
    exact ⟨rightArm s x, upperArm s y, hcov,
      le_antisymm hinter (Finset.card_pos.mpr ⟨k, hk⟩), hR, hU⟩
  · have hinter_empty : rightArm s x ∩ upperArm s y = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne_inter
    by_cases hRne : (rightArm s x).Nonempty
    · by_cases hUne : (upperArm s y).Nonempty
      · obtain ⟨r, hrR, hr_max⟩ := (rightArm s x).exists_max_image y hRne
        obtain ⟨u, huU, hu_max⟩ := (upperArm s y).exists_max_image x hUne
        have hr_not_U : r ∉ upperArm s y := fun hrU ↦ by
          have := Finset.mem_inter.mpr ⟨hrR, hrU⟩; simp [hinter_empty] at this
        have hu_not_R : u ∉ rightArm s x := fun huR ↦ by
          have := Finset.mem_inter.mpr ⟨huR, huU⟩; simp [hinter_empty] at this
        obtain ⟨hr0, hxr⟩ := mem_rightArm_iff.mp hrR
        obtain ⟨hu0, hyu⟩ := mem_upperArm_iff.mp huU
        have hyr : y r < s 0 := lt_of_not_ge fun h ↦ hr_not_U (mem_upperArm_iff.mpr ⟨hr0, h⟩)
        have hxu : x u < s 0 := lt_of_not_ge fun h ↦ hu_not_R (mem_rightArm_iff.mpr ⟨hu0, h⟩)
        have hru : r ≠ u := fun heq ↦ by subst heq; linarith
        rcases hpack_iff.2.2 r u hru (hs_pos r) (hs_pos u) with h | h | h | h
        · linarith [hs_pos r]
        · refine ⟨rightArm s x, insert r (upperArm s y), ?_, ?_, hR, ?_⟩
          · rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hrR), hcov]
          · rw [Finset.inter_insert_of_mem hrR, hinter_empty, insert_empty_eq,
              Finset.card_singleton]
          · intro i hi j hj hij
            have hiu : ∀ a ∈ upperArm s y, x a + s a ≤ x r := fun a ha ↦ by
              by_cases hau : a = u
              · subst hau; exact h
              · rcases isXDisjoint_iff.mp (hU a ha u huU hau) with h1 | h2
                · linarith [hs_pos u]
                · linarith [hu_max a ha, hs_pos u]
            rcases Finset.mem_insert.mp hi with rfl | hiU <;>
              rcases Finset.mem_insert.mp hj with rfl | hjU
            · exact (hij rfl).elim
            · exact isXDisjoint_iff.mpr (Or.inr (hiu j hjU))
            · exact isXDisjoint_iff.mpr (Or.inl (hiu i hiU))
            · exact hU i hiU j hjU hij
        · refine ⟨insert u (rightArm s x), upperArm s y, ?_, ?_, ?_, hU⟩
          · rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right _ huU), hcov]
          · rw [Finset.insert_inter_of_mem huU, hinter_empty, insert_empty_eq,
              Finset.card_singleton]
          · intro i hi j hj hij
            have hir : ∀ a ∈ rightArm s x, y a + s a ≤ y u := fun a ha ↦ by
              by_cases har : a = r
              · subst har; exact h
              · rcases isYDisjoint_iff.mp (hR a ha r hrR har) with h1 | h2
                · linarith [hs_pos r]
                · linarith [hr_max a ha, hs_pos r]
            rcases Finset.mem_insert.mp hi with rfl | hiR <;>
              rcases Finset.mem_insert.mp hj with rfl | hjR
            · exact (hij rfl).elim
            · exact isYDisjoint_iff.mpr (Or.inr (hir j hjR))
            · exact isYDisjoint_iff.mpr (Or.inl (hir i hiR))
            · exact hR i hiR j hjR hij
        · linarith [hs_pos u]
      · have hUempty : upperArm s y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
        obtain ⟨k, hk⟩ := hRne
        refine ⟨rightArm s x, {k}, ?_, ?_, hR, fun i hi j hj hij ↦ ?_⟩
        · rw [← hcov, hUempty, Finset.union_empty]
          exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hk)
        · rw [Finset.inter_singleton_of_mem hk, Finset.card_singleton]
        · simp only [Finset.mem_singleton] at hi hj; exact (hij (hi.trans hj.symm)).elim
    · have hRempty : rightArm s x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
      have hUeq : upperArm s y = Finset.univ.erase 0 := by simpa [hRempty] using hcov
      let k : Fin (m + 1) := ⟨1, by omega⟩
      have hk : k ∈ upperArm s y := by
        rw [hUeq]; exact Finset.mem_erase.mpr ⟨by simp [k, Fin.ext_iff], Finset.mem_univ _⟩
      refine ⟨{k}, upperArm s y, ?_, ?_, fun i hi j hj hij ↦ ?_, hU⟩
      · rw [hUeq, Finset.singleton_union, Finset.insert_eq_of_mem (hUeq ▸ hk)]
      · rw [Finset.singleton_inter_of_mem hk, Finset.card_singleton]
      · simp only [Finset.mem_singleton] at hi hj; exact (hij (hi.trans hj.symm)).elim

/-- Four-chain consequence on a seven-square corner frame: some `4`-element subset
`I ⊆ Finset.univ.erase 0` is pairwise `IsXDisjoint` or pairwise `IsYDisjoint`. -/
theorem exists_four_chain_of_seven_corner_frame {s x y : Fin 7 → ℝ} {L : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hs_pos : ∀ i, 0 < s i)
    (hcov : rightArm s x ∪ upperArm s y = Finset.univ.erase 0)
    (hR : ∀ i ∈ rightArm s x, ∀ j ∈ rightArm s x, i ≠ j → IsYDisjoint s y i j)
    (hU : ∀ i ∈ upperArm s y, ∀ j ∈ upperArm s y, i ≠ j → IsXDisjoint s x i j)
    (hinter : (rightArm s x ∩ upperArm s y).card ≤ 1) :
    ∃ I ⊆ Finset.univ.erase (0 : Fin 7), I.card = 4 ∧
      ((∀ i ∈ I, ∀ j ∈ I, i ≠ j → IsXDisjoint s x i j) ∨
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → IsYDisjoint s y i j)) := by
  obtain ⟨V, H, hVHcov, hVHcard, hV, hH⟩ :=
    exists_covering_chains_of_corner_frame (m := 6) (by decide) hpack hs_pos hcov hR hU hinter
  have hsum : V.card + H.card = 7 := by
    have hcard := Finset.card_union_add_card_inter V H
    rw [hVHcov, hVHcard, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin] at hcard
    omega
  rcases (by omega : 4 ≤ V.card ∨ 4 ≤ H.card) with hV4 | hH4
  · obtain ⟨I, hIV, hI4⟩ := Finset.exists_subset_card_eq hV4
    exact ⟨I, hIV.trans (hVHcov ▸ Finset.subset_union_left), hI4,
      Or.inr fun i hi j hj hij ↦ hV i (hIV hi) j (hIV hj) hij⟩
  · obtain ⟨I, hIH, hI4⟩ := Finset.exists_subset_card_eq hH4
    exact ⟨I, hIH.trans (hVHcov ▸ Finset.subset_union_right), hI4,
      Or.inl fun i hi j hj hij ↦ hH i (hIH hi) j (hIH hj) hij⟩

private lemma sum_erase_zero_fin7 (v : Fin 7 → ℝ) :
    ∑ i ∈ Finset.univ.erase (0 : Fin 7), v i = v 1 + v 2 + v 3 + v 4 + v 5 + v 6 := by
  have h := Finset.add_sum_erase (Finset.univ : Finset (Fin 7)) v (Finset.mem_univ 0)
  rw [Fin.sum_univ_seven] at h; linarith

private lemma triple_zero_ge_c0 {v : Fin 7 → ℝ} (hv : Antitone v)
    {a b : Fin 7} (hab : a ≠ b) :
    v 0 + v 5 + v 6 ≤ v 0 + v a + v b := by
  have h5 : a ≤ 5 ∨ b ≤ 5 := by
    by_contra hnot; push Not at hnot
    exact hab (Fin.ext (by have := a.isLt; have := b.isLt; omega))
  rcases h5 with ha5 | hb5
  · linarith [hv ha5, hv (show b ≤ 6 by omega)]
  · linarith [hv (show a ≤ 6 by omega), hv hb5]

private lemma sum_four_erase0_ge_w {v : Fin 7 → ℝ} (hv : Antitone v)
    {I : Finset (Fin 7)} (hI : I ⊆ Finset.univ.erase 0) (hcard : I.card = 4) :
    v 3 + v 4 + v 5 + v 6 ≤ ∑ i ∈ I, v i := by
  let K : Finset (Fin 7) := (Finset.univ.erase 0) \ I
  have hKcard : K.card = 2 := by
    rw [Finset.card_sdiff_of_subset hI,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin, hcard]
  obtain ⟨a, b, hab, hKab⟩ := Finset.card_eq_two.mp hKcard
  have haK : a ∈ K := hKab ▸ Finset.mem_insert_self a {b}
  have hbK : b ∈ K := hKab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.sdiff_subset haK)).1
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.sdiff_subset hbK)).1
  have hsplit : (∑ i ∈ I, v i) + (∑ i ∈ K, v i) = ∑ i ∈ Finset.univ.erase 0, v i := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hI]
  have hKsum : ∑ i ∈ K, v i = v a + v b := by rw [hKab, Finset.sum_pair hab]
  have ha1 : (1 : ℕ) ≤ a.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
  have hb1 : (1 : ℕ) ≤ b.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb0)
  have hKab_le : v a + v b ≤ v 1 + v 2 := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact add_le_add (hv (Fin.le_iff_val_le_val.mpr ha1))
        (hv (Fin.le_iff_val_le_val.mpr (by have : a.1 < b.1 := hlt; omega)))
    · linarith [hv (Fin.le_iff_val_le_val.mpr (show (2 : Fin 7).1 ≤ a.1 by
        have : b.1 < a.1 := hgt; omega)),
        hv (show (1 : Fin 7) ≤ b from Fin.le_iff_val_le_val.mpr hb1)]
  linarith [sum_erase_zero_fin7 v]

private lemma sum_four_erase0_ne_ge_w24 {v : Fin 7 → ℝ} (hv : Antitone v)
    {I : Finset (Fin 7)} (hI : I ⊆ Finset.univ.erase 0) (hcard : I.card = 4)
    (hne : I ≠ ({3, 4, 5, 6} : Finset (Fin 7))) :
    v 2 + v 4 + v 5 + v 6 ≤ ∑ i ∈ I, v i := by
  let K : Finset (Fin 7) := (Finset.univ.erase 0) \ I
  have hKcard : K.card = 2 := by
    rw [Finset.card_sdiff_of_subset hI,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin, hcard]
  obtain ⟨a, b, hab, hKab⟩ := Finset.card_eq_two.mp hKcard
  have haK : a ∈ K := hKab ▸ Finset.mem_insert_self a {b}
  have hbK : b ∈ K := hKab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.sdiff_subset haK)).1
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.sdiff_subset hbK)).1
  have hKne : K ≠ ({1, 2} : Finset (Fin 7)) := fun hK12 ↦ hne <| by
    have hs : (Finset.univ.erase (0 : Fin 7)) \ K = I := Finset.sdiff_sdiff_eq_self hI
    rw [← hs, hK12]; decide
  have hsplit : (∑ i ∈ I, v i) + (∑ i ∈ K, v i) = ∑ i ∈ Finset.univ.erase 0, v i := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hI]
  have hKsum : ∑ i ∈ K, v i = v a + v b := by rw [hKab, Finset.sum_pair hab]
  have ha1 : (1 : ℕ) ≤ a.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
  have hb1 : (1 : ℕ) ≤ b.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb0)
  have hnot12 : ¬ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hKne hKab
    · exact hKne (hKab.trans (Finset.pair_comm 2 1))
  have hKab_le : v a + v b ≤ v 1 + v 3 := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : a.1 < b.1 := hlt
      by_cases ha_eq1 : a.1 = 1
      · have hb_ne2 : b.1 ≠ 2 := fun h ↦ hnot12 (Or.inl ⟨Fin.ext ha_eq1, Fin.ext h⟩)
        exact add_le_add (hv (Fin.le_iff_val_le_val.mpr ha1))
          (hv (Fin.le_iff_val_le_val.mpr (by omega)))
      · exact add_le_add (hv (Fin.le_iff_val_le_val.mpr (by omega : 1 ≤ a.1)))
          (hv (Fin.le_iff_val_le_val.mpr (by omega : 3 ≤ b.1)))
    · have : b.1 < a.1 := hgt
      by_cases hb_eq1 : b.1 = 1
      · have ha_ne2 : a.1 ≠ 2 := fun h ↦ hnot12 (Or.inr ⟨Fin.ext h, Fin.ext hb_eq1⟩)
        linarith [hv (Fin.le_iff_val_le_val.mpr (show (3 : Fin 7).1 ≤ a.1 by omega)),
          hv (show (1 : Fin 7) ≤ b from Fin.le_iff_val_le_val.mpr hb1)]
      · linarith [hv (Fin.le_iff_val_le_val.mpr (show (3 : Fin 7).1 ≤ a.1 by omega)),
          hv (Fin.le_iff_val_le_val.mpr (show (1 : Fin 7).1 ≤ b.1 by omega))]
  linarith [sum_erase_zero_fin7 v]

private lemma sum_chain_le_side {v x y : Fin 7 → ℝ} {L : ℝ}
    (hpack : IsAxisParallelSquarePacking v L x y) (hv_nn : ∀ i, 0 ≤ v i) {I : Finset (Fin 7)}
    (hchain : (∀ i ∈ I, ∀ j ∈ I, i ≠ j → IsXDisjoint v x i j) ∨
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → IsYDisjoint v y i j)) :
    ∑ i ∈ I, v i ≤ L :=
  hchain.elim
    (fun hx ↦
      sum_le_of_xDisjoint hpack (fun i _ ↦ hv_nn i) fun i hi j hj hij _ _ ↦ hx i hi j hj hij)
    (fun hy ↦
      sum_le_of_yDisjoint hpack (fun i _ ↦ hv_nn i) fun i hi j hj hij _ _ ↦ hy i hi j hj hij)

private lemma add_three_le_of_yDisjoint {v x y : Fin 7 → ℝ} {L : ℝ}
    (hpack : IsAxisParallelSquarePacking v L x y) (hv_nn : ∀ i, 0 ≤ v i)
    {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h12 : IsYDisjoint v y a b) (h13 : IsYDisjoint v y a c) (h23 : IsYDisjoint v y b c) :
    v a + v b + v c ≤ L := by
  have hsum := sum_le_of_yDisjoint hpack (I := {a, b, c}) (fun i _ ↦ hv_nn i)
    fun i hi j hj hij _ _ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      all_goals first
        | exact (hij rfl).elim
        | exact h12 | exact h12.symm
        | exact h13 | exact h13.symm
        | exact h23 | exact h23.symm
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hsum
  linarith

private lemma seven_bound_one {v : Fin 7 → ℝ} (hv : v ∈ decNonnegCone 7) :
    min (v 0 + v 5 + v 6) (v 3 + v 4 + v 5 + v 6) ≤ optSquareSide v := by
  have hc : ∀ i : Fin 7, Continuous (fun w : Fin 7 → ℝ ↦ w i) := continuous_apply
  have hcont : ContinuousOn
      (fun w : Fin 7 → ℝ ↦ min (w 0 + w 5 + w 6) (w 3 + w 4 + w 5 + w 6)) (decNonnegCone 7) :=
    ((((hc 0).add (hc 5)).add (hc 6)).min
      ((((hc 3).add (hc 4)).add (hc 5)).add (hc 6))).continuousOn
  refine le_optSquareSide_of_pos hcont (fun w hw hw_pos ↦ ?_) v hv
  obtain ⟨hw_anti, hw_nn⟩ := mem_decNonnegCone_iff.mp hw
  obtain ⟨x, y, hpack⟩ := hasAxisParallelSquarePacking_optSquareSide_finite hw_nn
  by_contra hlt; push Not at hlt
  obtain ⟨x', y', hpack', _, _, hcov, hR, hU, hinter⟩ :=
    exists_cornered_frame_of_clearing (N := 6) (m := 6) le_rfl hpack hlt hw_pos
      fun _ _ _ _ hab ↦ (min_le_left _ _).trans (triple_zero_ge_c0 hw_anti hab)
  obtain ⟨I, hIsub, hIcard, hIchain⟩ := exists_four_chain_of_seven_corner_frame hpack' hw_pos hcov
    (fun i hi j hj hij ↦ (hR i hi j hj hij).2)
    (fun i hi j hj hij ↦ (hU i hi j hj hij).2) hinter
  linarith [sum_chain_le_side hpack' hw_nn hIchain, sum_four_erase0_ge_w hw_anti hIsub hIcard,
    min_le_right (w 0 + w 5 + w 6) (w 3 + w 4 + w 5 + w 6)]

private lemma seven_bound_three_horiz {v x y : Fin 7 → ℝ} {L : ℝ}
    (hv_anti : Antitone v) (hv_pos : ∀ i, 0 < v i)
    (hpack : IsAxisParallelSquarePacking v L x y)
    (hL : L < min (v 0 + v 5 + v 6) (min (v 1 + v 2 + v 5) (v 2 + v 4 + v 5 + v 6)))
    (hcov : rightArm v x ∪ upperArm v y = Finset.univ.erase 0)
    (hR : ∀ i ∈ rightArm v x, ∀ j ∈ rightArm v x, i ≠ j → IsXOverlap v x i j ∧ IsYDisjoint v y i j)
    (hU : ∀ i ∈ upperArm v y, ∀ j ∈ upperArm v y, i ≠ j → IsYOverlap v y i j ∧ IsXDisjoint v x i j)
    (hIhor : ∀ i ∈ ({3, 4, 5, 6} : Finset (Fin 7)),
      ∀ j ∈ ({3, 4, 5, 6} : Finset (Fin 7)), i ≠ j → IsXDisjoint v x i j) :
    False := by
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ (hv_pos i).le
  have hpack_iff := isAxisParallelSquarePacking_iff.mp hpack
  let I : Finset (Fin 7) := {3, 4, 5, 6}
  have hSigW : min (v 0 + v 5 + v 6) (min (v 1 + v 2 + v 5) (v 2 + v 4 + v 5 + v 6)) ≤
      v 2 + v 4 + v 5 + v 6 := (min_le_right _ _).trans (min_le_right _ _)
  have hSigH : min (v 0 + v 5 + v 6) (min (v 1 + v 2 + v 5) (v 2 + v 4 + v 5 + v 6)) ≤
      v 1 + v 2 + v 5 := (min_le_right _ _).trans (min_le_left _ _)
  have hIR_le : (I ∩ rightArm v x).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    by_contra hab
    exact isXOverlap_iff_not_isXDisjoint.mp
      (hR a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hab).1
      (hIhor a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hab)
  have hIU_ge : 3 ≤ (I ∩ upperArm v y).card := by
    have hsplit : I = (I ∩ rightArm v x) ∪ (I ∩ upperArm v y) := by
      rw [← Finset.inter_union_distrib_left, hcov]
      exact (Finset.inter_eq_left.mpr (by decide : I ⊆ Finset.univ.erase 0)).symm
    have hle := Finset.card_union_le (I ∩ rightArm v x) (I ∩ upperArm v y)
    rw [← hsplit, show I.card = 4 by decide] at hle; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hIU_ge
  have hnot_U12 : ∀ a : Fin 7, a = 1 ∨ a = 2 → a ∉ upperArm v y := fun a ha haU ↦ by
    have haI : a ∉ I := by rcases ha with rfl | rfl <;> decide
    have haT : a ∉ T := fun h ↦ haI (Finset.mem_inter.mp (hTsub h)).1
    let J := insert a T
    have hJsub : J ⊆ Finset.univ.erase 0 := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hzT
      · rcases ha with rfl | rfl <;> decide
      · exact (by decide : I ⊆ Finset.univ.erase 0) (Finset.mem_inter.mp (hTsub hzT)).1
    have hJcard : J.card = 4 := by rw [Finset.card_insert_of_notMem haT, hTcard]
    have hJne : J ≠ I := fun h ↦ haI (h ▸ Finset.mem_insert_self a T)
    have hJU : J ⊆ upperArm v y := fun z hz ↦
      (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ haU) fun h ↦ (Finset.mem_inter.mp (hTsub h)).2
    have hsum := sum_le_of_xDisjoint hpack (fun _ _ ↦ hv_nn _) fun i hi j hj hij _ _ ↦
      (hU i (hJU hi) j (hJU hj) hij).2
    linarith [sum_four_erase0_ne_ge_w24 hv_anti hJsub hJcard hJne]
  have h1R : 1 ∈ rightArm v x :=
    (Finset.mem_union.mp (hcov ▸ (by decide : (1 : Fin 7) ∈ Finset.univ.erase 0))).resolve_right
      (hnot_U12 1 (Or.inl rfl))
  have h2R : 2 ∈ rightArm v x :=
    (Finset.mem_union.mp (hcov ▸ (by decide : (2 : Fin 7) ∈ Finset.univ.erase 0))).resolve_right
      (hnot_U12 2 (Or.inr rfl))
  have h12y : IsYDisjoint v y 1 2 := (hR 1 h1R 2 h2R (by decide)).2
  let t : Fin 7 := if y 1 + v 1 ≤ y 2 then 2 else 1
  let b : Fin 7 := if y 1 + v 1 ≤ y 2 then 1 else 2
  have hbt : (t = 2 ∧ b = 1) ∨ (t = 1 ∧ b = 2) := by
    by_cases h : y 1 + v 1 ≤ y 2 <;> simp [t, b, h]
  have hy_bt : y b + v b ≤ y t := by
    by_cases h : y 1 + v 1 ≤ y 2
    · simp [t, b, h]
    · simpa [t, b, h] using (isYDisjoint_iff.mp h12y).resolve_left h
  have ht_lt : y t < v 0 := by
    have ht0 : t ≠ 0 := by rcases hbt with ⟨ht2, _⟩ | ⟨ht1, _⟩ <;> [rw [ht2]; rw [ht1]] <;> decide
    have htU : t ∉ upperArm v y := by
      rcases hbt with ⟨ht2, _⟩ | ⟨ht1, _⟩
      · rw [ht2]; exact hnot_U12 2 (Or.inr rfl)
      · rw [ht1]; exact hnot_U12 1 (Or.inl rfl)
    exact lt_of_not_ge fun h ↦ htU (mem_upperArm_iff.mpr ⟨ht0, h⟩)
  have hk_ge_H : ∀ k ∈ ({3, 4, 5} : Finset (Fin 7)), v 1 + v 2 + v 5 ≤ v 1 + v 2 + v k := by
    intro k hk
    have hk5 : k ≤ 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> decide
    linarith [hv_anti hk5]
  have hk_disj : ∀ k ∈ ({3, 4, 5} : Finset (Fin 7)), IsXDisjoint v x k t := by
    intro k hk
    have hk1 : (1 : Fin 7) ≠ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> decide
    have hk2 : (2 : Fin 7) ≠ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> decide
    have hk_not_R : k ∉ rightArm v x := fun hkR ↦ by
      have hle := add_three_le_of_yDisjoint hpack hv_nn (by decide) hk1 hk2 h12y
        (hR 1 h1R k hkR hk1).2 (hR 2 h2R k hkR hk2).2
      linarith [hk_ge_H k hk]
    have hk_U : k ∈ upperArm v y := by
      have hmem : k ∈ Finset.univ.erase (0 : Fin 7) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> decide
      exact (Finset.mem_union.mp (hcov ▸ hmem)).resolve_left hk_not_R
    have hyk : v 0 ≤ y k := (mem_upperArm_iff.mp hk_U).2
    have hkt : k ≠ t := by
      rcases hbt with ⟨ht2, _⟩ | ⟨ht1, _⟩ <;> [rw [ht2]; rw [ht1]]
      · exact hk2.symm
      · exact hk1.symm
    rcases hpack_iff.2.2 k t hkt (hv_pos k) (hv_pos t) with h | h | h | h
    · exact isXDisjoint_iff.mpr (Or.inl h)
    · exact isXDisjoint_iff.mpr (Or.inr h)
    · linarith [hv_pos k]
    · exfalso
      have hbk : y b + v b ≤ y k := by linarith [hv_pos t]
      have h1k_2k : IsYDisjoint v y 1 k ∧ IsYDisjoint v y 2 k := by
        rcases hbt with ⟨ht2, hb1⟩ | ⟨ht1, hb2⟩
        · rw [hb1] at hbk; rw [ht2] at h
          exact ⟨isYDisjoint_iff.mpr (Or.inl hbk), isYDisjoint_iff.mpr (Or.inl h)⟩
        · rw [hb2] at hbk; rw [ht1] at h
          exact ⟨isYDisjoint_iff.mpr (Or.inl h), isYDisjoint_iff.mpr (Or.inl hbk)⟩
      have hle := add_three_le_of_yDisjoint hpack hv_nn (by decide) hk1 hk2 h12y h1k_2k.1 h1k_2k.2
      linarith [hk_ge_H k hk]
  let J : Finset (Fin 7) := insert t {3, 4, 5}
  have ht_not_345 : t ∉ ({3, 4, 5} : Finset (Fin 7)) := by
    rcases hbt with ⟨ht2, _⟩ | ⟨ht1, _⟩ <;> [rw [ht2]; rw [ht1]] <;> decide
  have hJsub : J ⊆ Finset.univ.erase 0 := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · rcases hbt with ⟨ht2, _⟩ | ⟨ht1, _⟩ <;> [rw [ht2]; rw [ht1]] <;> decide
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl | rfl <;> decide
  have hJcard : J.card = 4 := by rw [Finset.card_insert_of_notMem ht_not_345]; decide
  have hJne : J ≠ I := fun h ↦ by
    have htI : t ∈ I := h ▸ Finset.mem_insert_self t {3, 4, 5}
    rcases hbt with ⟨ht2, _⟩ | ⟨ht1, _⟩ <;> [rw [ht2] at htI; rw [ht1] at htI] <;>
      exact absurd htI (by decide)
  have hJsum : ∑ i ∈ J, v i ≤ L :=
    sum_le_of_xDisjoint hpack (fun _ _ ↦ hv_nn _) fun i hi j hj hij _ _ ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi' <;>
        rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact (hij rfl).elim
      · exact (hk_disj j hj').symm
      · exact hk_disj i hi'
      · have hiI : i ∈ I := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
          rcases hi' with rfl | rfl | rfl <;> decide
        have hjI : j ∈ I := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
          rcases hj' with rfl | rfl | rfl <;> decide
        exact hIhor i hiI j hjI hij
  linarith [sum_four_erase0_ne_ge_w24 hv_anti hJsub hJcard hJne]

private lemma seven_bound_three {v : Fin 7 → ℝ} (hv : v ∈ decNonnegCone 7) :
    min (v 0 + v 5 + v 6) (min (v 1 + v 2 + v 5) (v 2 + v 4 + v 5 + v 6)) ≤ optSquareSide v := by
  have hc : ∀ i : Fin 7, Continuous (fun w : Fin 7 → ℝ ↦ w i) := continuous_apply
  have hcont : ContinuousOn
      (fun w : Fin 7 → ℝ ↦ min (w 0 + w 5 + w 6) (min (w 1 + w 2 + w 5) (w 2 + w 4 + w 5 + w 6)))
      (decNonnegCone 7) :=
    ((((hc 0).add (hc 5)).add (hc 6)).min
      ((((hc 1).add (hc 2)).add (hc 5)).min
        ((((hc 2).add (hc 4)).add (hc 5)).add (hc 6)))).continuousOn
  refine le_optSquareSide_of_pos hcont (fun w hw hw_pos ↦ ?_) v hv
  obtain ⟨hw_anti, hw_nn⟩ := mem_decNonnegCone_iff.mp hw
  obtain ⟨x, y, hpack⟩ := hasAxisParallelSquarePacking_optSquareSide_finite hw_nn
  by_contra hlt; push Not at hlt
  obtain ⟨x', y', hpack', _, _, hcov, hR, hU, hinter⟩ :=
    exists_cornered_frame_of_clearing (N := 6) (m := 6) le_rfl hpack hlt hw_pos
      fun _ _ _ _ hab ↦ (min_le_left _ _).trans (triple_zero_ge_c0 hw_anti hab)
  obtain ⟨I, hIsub, hIcard, hIchain⟩ := exists_four_chain_of_seven_corner_frame hpack' hw_pos hcov
    (fun i hi j hj hij ↦ (hR i hi j hj hij).2)
    (fun i hi j hj hij ↦ (hU i hi j hj hij).2) hinter
  have hIeq : I = ({3, 4, 5, 6} : Finset (Fin 7)) := by
    by_contra hne
    have hSigW : min (w 0 + w 5 + w 6) (min (w 1 + w 2 + w 5) (w 2 + w 4 + w 5 + w 6)) ≤
        w 2 + w 4 + w 5 + w 6 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [sum_chain_le_side hpack' hw_nn hIchain,
      sum_four_erase0_ne_ge_w24 hw_anti hIsub hIcard hne]
  subst hIeq
  rcases hIchain with hhor | hver
  · exact seven_bound_three_horiz hw_anti hw_pos hpack' hlt hcov hR hU hhor
  · have hcov_swap : rightArm w y' ∪ upperArm w x' = Finset.univ.erase 0 := by
      rw [Finset.union_comm]; exact hcov
    exact seven_bound_three_horiz hw_anti hw_pos hpack'.swap_axes hlt hcov_swap hU hR hver

/-- The three seven-square obstruction lower bounds on `decNonnegCone 7`. -/
theorem seven_three_lower_bounds_optSquareSide {v : Fin 7 → ℝ} (hv : v ∈ decNonnegCone 7) :
    min (v 0 + v 5 + v 6) (v 3 + v 4 + v 5 + v 6) ≤ optSquareSide v ∧
      min (v 1 + v 3 + v 6) (v 1 + v 4 + v 5 + v 6) ≤ optSquareSide v ∧
      min (v 0 + v 5 + v 6) (min (v 1 + v 2 + v 5) (v 2 + v 4 + v 5 + v 6)) ≤ optSquareSide v := by
  refine ⟨seven_bound_one hv, ?_, seven_bound_three hv⟩
  have hcol := column_bound_optSquareSide (n := 7) (by decide) hv
  have hfilt : (Finset.univ.filter fun i : Fin 7 ↦ 4 ≤ i.1) = {4, 5, 6} := by
    ext i; fin_cases i <;> decide
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hcol
  have h1 : v ⟨1, by decide⟩ = v 1 := rfl
  have h3 : v ⟨3, by decide⟩ = v 3 := rfl
  have h6 : v ⟨7 - 1, by decide⟩ = v 6 := rfl
  rw [h1, h3, h6, show v 1 + (v 4 + (v 5 + v 6)) = v 1 + v 4 + v 5 + v 6 by ring] at hcol
  exact hcol

/-- The three seven-square obstruction lower bounds on `ell2DecCone`. -/
theorem seven_three_lower_bounds_optSideN {s : lp (fun _ : ℕ ↦ ℝ) 2} (hs : s ∈ ell2DecCone) :
    min (s 0 + s 5 + s 6) (s 3 + s 4 + s 5 + s 6) ≤ optSideN 7 s ∧
      min (s 1 + s 3 + s 6) (s 1 + s 4 + s 5 + s 6) ≤ optSideN 7 s ∧
      min (s 0 + s 5 + s 6) (min (s 1 + s 2 + s 5) (s 2 + s 4 + s 5 + s 6)) ≤ optSideN 7 s := by
  rw [optSideN_eq_optSquareSide_prefixVec]
  simpa [prefixVec_apply] using
    seven_three_lower_bounds_optSquareSide (prefixVec_mem_decNonnegCone 7 hs)

/-- Exact optimal container side for seven squares on `decNonnegCone 7`. -/
theorem optSquareSide_seven_eq {v : Fin 7 → ℝ} (hv : v ∈ decNonnegCone 7) :
    optSquareSide v = sevenSquareSideExpr v := by
  obtain ⟨hv_anti, hv_nn⟩ := mem_decNonnegCone_iff.mp hv
  refine le_antisymm ?_ ?_
  · rw [sevenSquareSideExpr_eq_min, ← strategyCost_sevenStrategyTop hv,
      ← strategyCost_sevenStrategyCenter hv, ← strategyCost_sevenStrategyRight hv]
    exact le_min (optSquareSide_le_strategyCost (by decide : 0 < 7) sevenStrategyTop hv_nn)
      (le_min (optSquareSide_le_strategyCost (by decide : 0 < 7) sevenStrategyCenter hv_nn)
        (optSquareSide_le_strategyCost (by decide : 0 < 7) sevenStrategyRight hv_nn))
  · let f : Fin 6 → Fin 7 := fun i ↦ ⟨i.1, by omega⟩
    have hf : Function.Injective f := fun a b h ↦ Fin.ext (by simpa [f] using h)
    have hv6 : v ∘ f ∈ decNonnegCone 6 := mem_decNonnegCone_iff.mpr
      ⟨fun a b hab ↦ hv_anti (Fin.le_iff_val_le_val.mpr hab), fun i ↦ hv_nn (f i)⟩
    obtain ⟨x, y, hpack⟩ := hasAxisParallelSquarePacking_optSquareSide_finite hv_nn
    have h6le : sixSquareSideExpr (v ∘ f) ≤ optSquareSide v := by
      rw [← optSquareSide_six_eq hv6]
      exact optSquareSide_le_of_hasAxisParallelSquarePacking
        (hasAxisParallelSquarePacking_iff.mpr ⟨x ∘ f, y ∘ f, hpack.comp_injective hf⟩)
    by_cases h6 : sevenSquareSideExpr v ≤ sixSquareSideExpr (v ∘ f)
    · exact h6.trans h6le
    · push Not at h6
      obtain ⟨hb1, hb2, hb3⟩ := seven_three_lower_bounds_optSquareSide hv
      have hF7 : sevenSquareSideExpr v =
          min (max (v 3 + v 4 + v 5 + v 6) (v 1 + v 2 + v 5))
            (min (max (v 0 + v 5 + v 6) (v 1 + v 3 + v 6)) (v 1 + v 4 + v 5 + v 6)) := by
        have hdef := sevenSquareSideExpr_def v
        change sevenSquareSideExpr v = max (sixSquareSideExpr (v ∘ f)) _ at hdef
        by_contra hne
        have hle' : min (max (v 3 + v 4 + v 5 + v 6) (v 1 + v 2 + v 5))
            (min (max (v 0 + v 5 + v 6) (v 1 + v 3 + v 6)) (v 1 + v 4 + v 5 + v 6)) ≤
            sixSquareSideExpr (v ∘ f) := by
          by_contra hgt; push Not at hgt
          exact hne (hdef.trans (max_eq_right hgt.le))
        linarith [hdef.trans (max_eq_left hle')]
      have hWH : sevenSquareSideExpr v ≤ max (v 3 + v 4 + v 5 + v 6) (v 1 + v 2 + v 5) :=
        hF7.le.trans (min_le_left _ _)
      have hC03 : sevenSquareSideExpr v ≤ max (v 0 + v 5 + v 6) (v 1 + v 3 + v 6) :=
        hF7.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hR : sevenSquareSideExpr v ≤ v 1 + v 4 + v 5 + v 6 :=
        hF7.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      by_cases hC3 : sevenSquareSideExpr v ≤ v 1 + v 3 + v 6
      · exact (le_min hC3 hR).trans hb2
      · push Not at hC3
        have hC0 : sevenSquareSideExpr v ≤ v 0 + v 5 + v 6 :=
          (le_max_iff.mp hC03).resolve_right (not_le.mpr hC3)
        by_cases hW : sevenSquareSideExpr v ≤ v 3 + v 4 + v 5 + v 6
        · exact (le_min hC0 hW).trans hb1
        · push Not at hW
          have hH : sevenSquareSideExpr v ≤ v 1 + v 2 + v 5 :=
            (le_max_iff.mp hWH).resolve_left (not_le.mpr hW)
          have h01_lt : v 0 + v 1 < sevenSquareSideExpr v :=
            lt_of_le_of_lt (by rw [sixSquareSideExpr_apply]; exact le_max_left _ _) h6
          have h45 : v 5 ≤ v 4 := hv_anti (by decide : (4 : Fin 7) ≤ 5)
          have hW24 : sevenSquareSideExpr v ≤ v 2 + v 4 + v 5 + v 6 := by linarith
          exact (le_min hC0 (le_min hH hW24)).trans hb3

/-- Exact 7-square truncation formula on `ell2DecCone`. -/
theorem optSideN_seven_eq {s : lp (fun _ : ℕ ↦ ℝ) 2} (hs : s ∈ ell2DecCone) :
    optSideN 7 s =
      max (optSideN 6 s)
        (min (max (s 3 + s 4 + s 5 + s 6) (s 1 + s 2 + s 5))
          (min (max (s 0 + s 5 + s 6) (s 1 + s 3 + s 6)) (s 1 + s 4 + s 5 + s 6))) := by
  rw [optSideN_eq_optSquareSide_prefixVec,
    optSquareSide_seven_eq (prefixVec_mem_decNonnegCone 7 hs), optSideN_six_eq hs]
  simp [sevenSquareSideExpr_apply, sixSquareSideExpr_apply, prefixVec_apply]

/-- Completeness of the three-strategy family
`{sevenStrategyTop, sevenStrategyCenter, sevenStrategyRight}` for seven squares. -/
theorem isCompleteStrategyFamily_sevenStrategies :
    IsCompleteStrategyFamily
      ({sevenStrategyTop, sevenStrategyCenter, sevenStrategyRight} :
        Finset (PackingStrategy 7)) := by
  rw [isCompleteStrategyFamily_iff_inf' (Finset.insert_nonempty _ _)]
  intro v hv
  rw [Finset.inf'_insert (Finset.insert_nonempty _ _),
    Finset.inf'_insert (Finset.singleton_nonempty _), Finset.inf'_singleton]
  change min (strategyCost sevenStrategyTop v)
      (min (strategyCost sevenStrategyCenter v) (strategyCost sevenStrategyRight v)) =
    optSquareSide v
  rw [strategyCost_sevenStrategyTop hv, strategyCost_sevenStrategyCenter hv,
    strategyCost_sevenStrategyRight hv, ← sevenSquareSideExpr_eq_min, ← optSquareSide_seven_eq hv]

end SevenExact

/-! ### Concrete non-vacuity witness -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 7`: for `v = (22, 15, 14, 11, 10, 9, 8)`,
`v ∈ strictDecPosCone 7`, `optSquareSide v = 38`, and the six-square prefix side expression
`sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩) = 37` is strictly smaller than `optSquareSide v`. -/
private theorem sevenSquare_top_witness :
    let v : Fin 7 → ℝ := ![22, 15, 14, 11, 10, 9, 8]
    v ∈ strictDecPosCone 7 ∧
      optSquareSide v = 38 ∧
      sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩) = 37 ∧
      sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩) < optSquareSide v := by
  intro v
  have hv_strict : v ∈ strictDecPosCone 7 := by
    rw [mem_strictDecPosCone_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;> norm_num
    · fin_cases i <;> norm_num [v]
  have h6 : sixSquareSideExpr (fun i ↦ v ⟨i.1, by omega⟩) = 37 := by
    rw [sixSquareSideExpr_apply]; norm_num [v]
  have h7 : optSquareSide v = 38 := by
    rw [optSquareSide_seven_eq (strictDecPosCone_subset_decNonnegCone 7 hv_strict),
      sevenSquareSideExpr_apply, h6]
    norm_num [v]
  exact ⟨hv_strict, h7, h6, by linarith⟩

end Witnesses

end PaperLib.EuclideanGeometry

end
