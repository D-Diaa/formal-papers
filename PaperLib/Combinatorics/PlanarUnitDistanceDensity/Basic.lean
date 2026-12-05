module

public import PaperLib.Combinatorics.SmallUnitDistance.MoserSpindle
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Planar Unit-Distance Independence Ratios and Measurable Upper Densities

Finite-to-measurable bridge for planar unit-distance independence on `EuclideanSpace ℝ (Fin 2)`:

1. **Unit-distance subgraphs and unit-distance-free sets**: `unitDistSubgraph`, `IsUnitDistFree`,
   translation invariance, and small-ball witnesses.
2. **Minimum finite independence number and worst finite ratio**: `minUnitDistIndepNum` (`f(n)`),
   `worstFiniteIndepRatio` (`α*`), exact values (`f(0) = 0`, `f(1) = 1`, `f(2) = 1`), and Moser's
   spindle bound `α* ≤ 2 / 7`.
3. **Asymptotic convergence**: `worstFiniteIndepRatio_mul_le_minUnitDistIndepNum` and
   `tendsto_minUnitDistIndepNum_div_nat` (`f(n) / n → α*`).
4. **Window densities and Larman–Rogers inequality**: `planarBall` (`B(0, r)`) and `planarSquare`
   (`[-r, r]²`) with exact volumes; four upper-density functionals (`upperDensityBallReal`,
   `upperDensityBallNat`, `upperDensitySquareReal`, `upperDensitySquareNat`) guarded on `[0, 1]`;
   supremal densities (`m1BallReal`, `m1BallNat`, `m1SquareReal`, `m1SquareNat`) with
   null-measurable/Borel equality; and Larman–Rogers bounds `δ̄_W(A) * |P| ≤ α(P)` and
   `m₁^W ≤ α* ≤ 2 / 7`.

## Main declarations

- `EuclideanGeometry.unitDistSubgraph`, `EuclideanGeometry.IsUnitDistFree`,
  `EuclideanGeometry.isUnitDistFree_ball_half`
- `EuclideanGeometry.minUnitDistIndepNum`, `EuclideanGeometry.minUnitDistIndepNum_zero`,
  `EuclideanGeometry.exists_finset_card_eq_indepNum_eq`,
  `EuclideanGeometry.minUnitDistIndepNum_le_indepNum`, `EuclideanGeometry.minUnitDistIndepNum_one`,
  `EuclideanGeometry.minUnitDistIndepNum_two`, `EuclideanGeometry.worstFiniteIndepRatio`,
  `EuclideanGeometry.worstFiniteIndepRatio_nonneg`,
  `EuclideanGeometry.worstFiniteIndepRatio_le_one`,
  `EuclideanGeometry.worstFiniteIndepRatio_mul_card_le_indepNum`,
  `EuclideanGeometry.worstFiniteIndepRatio_le_two_sevenths`
- `EuclideanGeometry.worstFiniteIndepRatio_mul_le_minUnitDistIndepNum`,
  `EuclideanGeometry.tendsto_minUnitDistIndepNum_div_nat`
- `EuclideanGeometry.planarBall`, `EuclideanGeometry.volume_planarBall`,
  `EuclideanGeometry.planarSquare`, `EuclideanGeometry.volume_planarSquare`
- `EuclideanGeometry.upperDensityBallReal`, `EuclideanGeometry.upperDensityBallNat`,
  `EuclideanGeometry.upperDensitySquareReal`, `EuclideanGeometry.upperDensitySquareNat`,
  `EuclideanGeometry.upperDensityBallNat_le_upperDensityBallReal`,
  `EuclideanGeometry.upperDensitySquareNat_le_upperDensitySquareReal`,
  `EuclideanGeometry.m1BallReal`, `EuclideanGeometry.m1BallNat`,
  `EuclideanGeometry.m1SquareReal`, `EuclideanGeometry.m1SquareNat`,
  `EuclideanGeometry.m1BallReal_eq_sSup_measurableSet`,
  `EuclideanGeometry.m1BallNat_eq_sSup_measurableSet`,
  `EuclideanGeometry.m1SquareReal_eq_sSup_measurableSet`,
  `EuclideanGeometry.m1SquareNat_eq_sSup_measurableSet`,
  `EuclideanGeometry.m1BallNat_le_m1BallReal`, `EuclideanGeometry.m1SquareNat_le_m1SquareReal`
- `EuclideanGeometry.upperDensityBallReal_mul_card_le_indepNum`,
  `EuclideanGeometry.upperDensityBallNat_mul_card_le_indepNum`,
  `EuclideanGeometry.upperDensitySquareReal_mul_card_le_indepNum`,
  `EuclideanGeometry.upperDensitySquareNat_mul_card_le_indepNum`,
  `EuclideanGeometry.m1BallReal_le_worstFiniteIndepRatio`,
  `EuclideanGeometry.m1BallNat_le_worstFiniteIndepRatio`,
  `EuclideanGeometry.m1SquareReal_le_worstFiniteIndepRatio`,
  `EuclideanGeometry.m1SquareNat_le_worstFiniteIndepRatio`,
  `EuclideanGeometry.m1BallReal_le_two_sevenths`, `EuclideanGeometry.m1BallNat_le_two_sevenths`,
  `EuclideanGeometry.m1SquareReal_le_two_sevenths`, `EuclideanGeometry.m1SquareNat_le_two_sevenths`
-/

@[expose] public section

open MeasureTheory

namespace EuclideanGeometry

/-! ### Planar unit-distance subgraphs and unit-distance-free sets -/

section UnitDistFree

/-- The induced unit-distance graph on a finite planar point set `P ⊆ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitDistSubgraph (P : Finset (EuclideanSpace ℝ (Fin 2))) : SimpleGraph P :=
  (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (P : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional expansion of `EuclideanGeometry.unitDistSubgraph`. -/
theorem unitDistSubgraph_def (P : Finset (EuclideanSpace ℝ (Fin 2))) : unitDistSubgraph P =
    (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce
      (P : Set (EuclideanSpace ℝ (Fin 2))) := rfl

@[simp, grind =] theorem unitDistSubgraph_adj {P : Finset (EuclideanSpace ℝ (Fin 2))} {x y : P} :
    (unitDistSubgraph P).Adj x y ↔ dist (x : EuclideanSpace ℝ (Fin 2)) y = 1 :=
  SimpleGraph.unitDistGraph_adj

/-- A subset `A ⊆ EuclideanSpace ℝ (Fin 2)` is unit-distance-free if no two points of `A` lie at
Euclidean distance `1`. -/
def IsUnitDistFree (A : Set (EuclideanSpace ℝ (Fin 2))) : Prop := ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1

/-- Definitional expansion of `EuclideanGeometry.IsUnitDistFree`. -/
theorem isUnitDistFree_def (A : Set (EuclideanSpace ℝ (Fin 2))) :
    IsUnitDistFree A = (∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) := rfl

@[simp, grind =] theorem isUnitDistFree_iff {A : Set (EuclideanSpace ℝ (Fin 2))} :
    IsUnitDistFree A ↔ ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1 := Iff.rfl

/-- The empty planar set is unit-distance-free. -/
theorem isUnitDistFree_empty : IsUnitDistFree (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
  simp

/-- Every singleton planar set is unit-distance-free. -/
theorem isUnitDistFree_singleton (x : EuclideanSpace ℝ (Fin 2)) :
    IsUnitDistFree ({x} : Set (EuclideanSpace ℝ (Fin 2))) := by simp

/-- Downward monotonicity of `IsUnitDistFree` under set inclusion. -/
theorem IsUnitDistFree.mono {A B : Set (EuclideanSpace ℝ (Fin 2))} (h : A ⊆ B)
    (hB : IsUnitDistFree B) : IsUnitDistFree A := fun x hx y hy ↦ hB x (h hx) y (h hy)

/-- Any open ball of radius `1 / 2` in `EuclideanSpace ℝ (Fin 2)` is unit-distance-free. -/
theorem isUnitDistFree_ball_half (c : EuclideanSpace ℝ (Fin 2)) :
    IsUnitDistFree (Metric.ball c (1 / 2)) := fun x hx y hy hxy ↦ by
  have hlt : dist x y < 1 := calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
    _ = dist x c + dist y c := by rw [dist_comm c y]
    _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)
    _ = 1 := by norm_num
  exact hlt.ne hxy

private lemma indepNum_le_of_iso {V W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.indepNum ≤ H.indepNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have ht : H.IsIndepSet ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
    exact hs.isIndepSet hu hv (fun huv ↦ hxy (congrArg e huv)) (e.map_adj_iff.mp hadj)
  simpa [hs.card_eq] using ht.card_le_indepNum

private lemma indepNum_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.indepNum = H.indepNum :=
  le_antisymm (indepNum_le_of_iso e) (indepNum_le_of_iso e.symm)

private lemma card_subset_le_indepNum_of_isUnitDistFree {S P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hSP : S ⊆ P) (hS : IsUnitDistFree (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    S.card ≤ (unitDistSubgraph P).indepNum := by
  classical
  let T : Finset P := Finset.univ.filter fun p : P ↦ (p : EuclideanSpace ℝ (Fin 2)) ∈ S
  have hT : (unitDistSubgraph P).IsIndepSet (T : Set P) := fun u hu v hv _ hadj ↦ by
    simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    exact hS _ hu _ hv (unitDistSubgraph_adj.mp hadj)
  have hcard : S.card = T.card := Finset.card_bij (fun p hp ↦ ⟨p, hSP hp⟩)
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun u hu ↦ ⟨u.1, (Finset.mem_filter.mp hu).2, rfl⟩)
  exact hcard ▸ hT.card_le_indepNum

private lemma indepNum_unitDistSubgraph_translate
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)) :
    (unitDistSubgraph (P.image (· + v))).indepNum = (unitDistSubgraph P).indepNum := by
  classical
  let e : P ≃ P.image (· + v) :=
    { toFun := fun p ↦ ⟨p.1 + v, Finset.mem_image_of_mem _ p.2⟩
      invFun := fun q ↦ ⟨q.1 - v, by
        rcases Finset.mem_image.mp q.2 with ⟨p, hp, hq⟩; simpa [← hq] using hp⟩
      left_inv := fun p ↦ Subtype.ext (by simp)
      right_inv := fun q ↦ Subtype.ext (by simp) }
  let g : unitDistSubgraph P ≃g unitDistSubgraph (P.image (· + v)) :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        simp only [unitDistSubgraph_adj, Equiv.coe_fn_mk, e, dist_add_right] }
  exact (indepNum_eq_of_iso g).symm

end UnitDistFree

/-! ### Minimum finite independence number and worst finite ratio -/

section FiniteRatio

/-- The minimum unit-distance independence number `f(n)` over `n`-element planar sets. -/
noncomputable def minUnitDistIndepNum (n : ℕ) : ℕ := sInf {k : ℕ | ∃ P :
  Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧ (unitDistSubgraph P).indepNum = k}

theorem minUnitDistIndepNum_def (n : ℕ) : minUnitDistIndepNum n = sInf {k : ℕ | ∃ P :
    Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧ (unitDistSubgraph P).indepNum = k} := rfl

private lemma minUnitDistIndepNum_set_nonempty (n : ℕ) : {k : ℕ | ∃ P :
    Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧ (unitDistSubgraph P).indepNum = k}.Nonempty :=
  let ⟨P, hP⟩ := Infinite.exists_subset_card_eq (EuclideanSpace ℝ (Fin 2)) n
  ⟨(unitDistSubgraph P).indepNum, P, hP, rfl⟩

/-- Every `n` admits an `n`-element planar point set `P` attaining `minUnitDistIndepNum n`. -/
theorem exists_finset_card_eq_indepNum_eq (n : ℕ) : ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    P.card = n ∧ (unitDistSubgraph P).indepNum = minUnitDistIndepNum n :=
  Nat.sInf_mem (minUnitDistIndepNum_set_nonempty n)

/-- Lower bound `minUnitDistIndepNum n ≤ (unitDistSubgraph P).indepNum` for an `n`-point `P`. -/
theorem minUnitDistIndepNum_le_indepNum {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : P.card = n) : minUnitDistIndepNum n ≤ (unitDistSubgraph P).indepNum :=
  Nat.sInf_le ⟨P, hP, rfl⟩

/-- Every finite planar set `P` satisfies `minUnitDistIndepNum P.card ≤ α(P)`. -/
theorem minUnitDistIndepNum_le_indepNum_card (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    minUnitDistIndepNum P.card ≤ (unitDistSubgraph P).indepNum :=
  minUnitDistIndepNum_le_indepNum rfl

@[simp, grind =] theorem minUnitDistIndepNum_zero : minUnitDistIndepNum 0 = 0 := by
  have h : (unitDistSubgraph (∅ : Finset (EuclideanSpace ℝ (Fin 2)))).indepNum = 0 := by
    rw [← SimpleGraph.cliqueNum_compl]; exact SimpleGraph.cliqueNum_of_isEmpty _
  have hle := minUnitDistIndepNum_le_indepNum (Finset.card_empty (α := EuclideanSpace ℝ (Fin 2)))
  exact Nat.eq_zero_of_le_zero (h ▸ hle)

/-- Every `n` satisfies `minUnitDistIndepNum n ≤ n`. -/
theorem minUnitDistIndepNum_le_self (n : ℕ) : minUnitDistIndepNum n ≤ n := by
  obtain ⟨P, hP, hind⟩ := exists_finset_card_eq_indepNum_eq n
  rw [← hind, ← hP, ← SimpleGraph.cliqueNum_compl]
  simpa using (unitDistSubgraph P)ᶜ.cliqueNum_le_natCard

/-- For `1 ≤ n`, `1 ≤ minUnitDistIndepNum n`. -/
theorem one_le_minUnitDistIndepNum {n : ℕ} (hn : 1 ≤ n) : 1 ≤ minUnitDistIndepNum n := by
  obtain ⟨P, hP, hind⟩ := exists_finset_card_eq_indepNum_eq n
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  simpa [hind] using card_subset_le_indepNum_of_isUnitDistFree
    (Finset.singleton_subset_iff.mpr hx) (by simp)

@[simp, grind =] theorem minUnitDistIndepNum_one : minUnitDistIndepNum 1 = 1 :=
  le_antisymm (minUnitDistIndepNum_le_self 1) (one_le_minUnitDistIndepNum le_rfl)

/-- At `n = 2`, `minUnitDistIndepNum 2 = 1`, realized by a unit-distance pair. -/
theorem minUnitDistIndepNum_two : minUnitDistIndepNum 2 = 1 := by
  refine le_antisymm ?_ (one_le_minUnitDistIndepNum (by norm_num))
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he : dist (0 : EuclideanSpace ℝ (Fin 2)) e = 1 := by
    rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e]
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e := fun h ↦ by
    rw [h, dist_self] at he; norm_num at he
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e}
  have hcard : P.card = 2 := Finset.card_pair hne
  have hind : (unitDistSubgraph P).indepNum ≤ 1 := by
    obtain ⟨s, hs⟩ := (unitDistSubgraph P).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]; by_contra! hgt
    have hsub : s.card ≤ P.card := Fintype.card_coe P ▸ s.card_le_univ
    have huniq : s = Finset.univ := Finset.eq_univ_of_card s (by rw [Fintype.card_coe]; omega)
    have h0 : (⟨0, Finset.mem_insert_self 0 {e}⟩ : P) ∈ s := huniq ▸ Finset.mem_univ _
    have h1 : (⟨e, Finset.mem_insert_of_mem (Finset.mem_singleton_self e)⟩ : P) ∈ s :=
      huniq ▸ Finset.mem_univ _
    exact hs.isIndepSet h0 h1 (fun h ↦ hne (congrArg Subtype.val h)) (unitDistSubgraph_adj.mpr he)
  exact (minUnitDistIndepNum_le_indepNum hcard).trans hind

/-- The worst finite planar unit-distance independence ratio
`α* = inf {α(P) / |P| | P ⊆ ℝ² finite, nonempty}`. -/
noncomputable def worstFiniteIndepRatio : ℝ := sInf {r : ℝ | ∃ P : Finset
  (EuclideanSpace ℝ (Fin 2)), P.Nonempty ∧ r = ((unitDistSubgraph P).indepNum : ℝ) / (P.card : ℝ)}

theorem worstFiniteIndepRatio_def : worstFiniteIndepRatio = sInf {r : ℝ | ∃ P : Finset
    (EuclideanSpace ℝ (Fin 2)), P.Nonempty ∧
      r = ((unitDistSubgraph P).indepNum : ℝ) / (P.card : ℝ)} := rfl

private lemma worstFiniteIndepRatio_set_nonempty : {r : ℝ | ∃ P : Finset
    (EuclideanSpace ℝ (Fin 2)), P.Nonempty ∧
      r = ((unitDistSubgraph P).indepNum : ℝ) / (P.card : ℝ)}.Nonempty :=
  ⟨_, {0}, Finset.singleton_nonempty 0, rfl⟩

private lemma worstFiniteIndepRatio_set_bddBelow : BddBelow {r : ℝ | ∃ P : Finset
    (EuclideanSpace ℝ (Fin 2)), P.Nonempty ∧
      r = ((unitDistSubgraph P).indepNum : ℝ) / (P.card : ℝ)} :=
  ⟨0, by rintro r ⟨P, _, rfl⟩; positivity⟩

/-- The worst finite independence ratio `α*` is nonnegative. -/
theorem worstFiniteIndepRatio_nonneg : 0 ≤ worstFiniteIndepRatio :=
  le_csInf worstFiniteIndepRatio_set_nonempty (by rintro r ⟨P, _, rfl⟩; positivity)

/-- For every nonempty finite planar set `P`, `α* ≤ α(P) / |P|`. -/
theorem worstFiniteIndepRatio_le_div_card {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P.Nonempty) :
    worstFiniteIndepRatio ≤ ((unitDistSubgraph P).indepNum : ℝ) / (P.card : ℝ) :=
  csInf_le worstFiniteIndepRatio_set_bddBelow ⟨P, hP, rfl⟩

/-- The worst finite independence ratio `α*` is at most `1`. -/
theorem worstFiniteIndepRatio_le_one : worstFiniteIndepRatio ≤ 1 := by
  have h := worstFiniteIndepRatio_le_div_card
    (Finset.singleton_nonempty (0 : EuclideanSpace ℝ (Fin 2)))
  simp only [Finset.card_singleton, Nat.cast_one, div_one] at h
  have hind : (unitDistSubgraph ({0} : Finset (EuclideanSpace ℝ (Fin 2)))).indepNum ≤ 1 := by
    rw [← SimpleGraph.cliqueNum_compl]
    simpa using (unitDistSubgraph ({0} : Finset (EuclideanSpace ℝ (Fin 2))))ᶜ.cliqueNum_le_natCard
  exact h.trans (by exact_mod_cast hind)

/-- For every finite planar point set `P`, `α* * |P| ≤ α(P)`. -/
theorem worstFiniteIndepRatio_mul_card_le_indepNum (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    worstFiniteIndepRatio * (P.card : ℝ) ≤ ((unitDistSubgraph P).indepNum : ℝ) := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  · exact (le_div_iff₀ (Nat.cast_pos.mpr hP.card_pos)).mp (worstFiniteIndepRatio_le_div_card hP)

/-- Moser's spindle bound: `α* ≤ 2 / 7`. -/
theorem worstFiniteIndepRatio_le_two_sevenths : worstFiniteIndepRatio ≤ 2 / 7 := by
  let P : Finset (EuclideanSpace ℝ (Fin 2)) :=
    Finset.univ.map SimpleGraph.moserSpindleStrictEmbeddingPlane.p
  have hPne : P.Nonempty := ⟨SimpleGraph.moserSpindleStrictEmbeddingPlane.p 0,
    Finset.mem_map_of_mem _ (Finset.mem_univ 0)⟩
  let e : Fin 7 ≃ P :=
    { toFun := fun i ↦ ⟨SimpleGraph.moserSpindleStrictEmbeddingPlane.p i,
        Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
      invFun := fun q ↦ Classical.choose (Finset.mem_map.mp q.2)
      left_inv := fun i ↦ SimpleGraph.moserSpindleStrictEmbeddingPlane.p.injective
        (Classical.choose_spec (Finset.mem_map.mp
          (Finset.mem_map_of_mem SimpleGraph.moserSpindleStrictEmbeddingPlane.p
            (Finset.mem_univ i)))).2
      right_inv := fun q ↦ Subtype.ext (Classical.choose_spec (Finset.mem_map.mp q.2)).2 }
  let g : SimpleGraph.moserSpindle ≃g unitDistSubgraph P :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        simp only [unitDistSubgraph_adj, Equiv.coe_fn_mk, e]
        exact SimpleGraph.moserSpindleStrictEmbeddingPlane.adj_iff.symm }
  have hind : (unitDistSubgraph P).indepNum = 2 := by
    rw [← indepNum_eq_of_iso g, SimpleGraph.indepNum_moserSpindle]
  have hle := worstFiniteIndepRatio_le_div_card hPne
  rwa [hind, show P.card = 7 by simp [P]] at hle

end FiniteRatio

/-! ### Convergence of `f(n) / n` to `α*` -/

section Convergence

/-- For every `n : ℕ`, `α* * n ≤ f(n)`. -/
theorem worstFiniteIndepRatio_mul_le_minUnitDistIndepNum (n : ℕ) :
    worstFiniteIndepRatio * (n : ℝ) ≤ (minUnitDistIndepNum n : ℝ) := by
  obtain ⟨P, hP, hind⟩ := exists_finset_card_eq_indepNum_eq n
  simpa [hP, hind] using worstFiniteIndepRatio_mul_card_le_indepNum P

/-- For every `n ≥ 1`, `α* ≤ f(n) / n`. -/
theorem worstFiniteIndepRatio_le_minUnitDistIndepNum_div {n : ℕ} (hn : 1 ≤ n) :
    worstFiniteIndepRatio ≤ (minUnitDistIndepNum n : ℝ) / (n : ℝ) :=
  (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (worstFiniteIndepRatio_mul_le_minUnitDistIndepNum n)

private lemma minUnitDistIndepNum_le_div_mul_add_mod
    (P₀ : Finset (EuclideanSpace ℝ (Fin 2))) (N : ℕ) :
    minUnitDistIndepNum N ≤ (N / P₀.card) * (unitDistSubgraph P₀).indepNum + N % P₀.card := by
  classical
  let s := P₀.card; let a := (unitDistSubgraph P₀).indepNum; let k := N / s; let r := N % s
  let B : ℝ := 1 + ∑ p ∈ P₀, ‖p‖
  have hB : 0 < B := by
    have hs : 0 ≤ ∑ p ∈ P₀, ‖p‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hp_lt_B : ∀ p ∈ P₀, ‖p‖ < B := fun p hp ↦ by
    linarith [Finset.single_le_sum (f := fun q ↦ ‖q‖) (fun _ _ ↦ norm_nonneg _) hp]
  let step : ℝ := 2 * B + 2; have hstep : 0 < step := by linarith
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  let shift : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ ((m : ℝ) * step) • e₀
  let piece : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ if i < k then P₀.image (· + shift i) else {shift i}
  have hmem_piece : ∀ {i : ℕ} {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ piece i → ∃ p, ‖p‖ < B ∧ x = p + shift i := fun {i x} hx ↦ by
    dsimp only [piece] at hx; split_ifs at hx
    · rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩; exact ⟨p, hp_lt_B p hp, rfl⟩
    · rw [Finset.mem_singleton] at hx; exact ⟨0, by simpa using hB, by simp [hx]⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (k + r) : Set ℕ) piece := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun x hxi hxj ↦ by
      obtain ⟨p, hp, rfl⟩ := hmem_piece hxi; obtain ⟨q, hq, hEq⟩ := hmem_piece hxj
      have hdiff : 1 ≤ |(i : ℝ) - j| := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hshift : step ≤ ‖shift i - shift j‖ := by
        rw [show shift i - shift j = (((i : ℝ) - j) * step) • e₀ by simp [shift, sub_smul, sub_mul],
          norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hstep]; nlinarith
      have htri : ‖shift i - shift j‖ ≤ ‖(p + shift i) - (q + shift j)‖ + ‖p - q‖ := by
        calc ‖shift i - shift j‖ = ‖((p + shift i) - (q + shift j)) - (p - q)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      have hpq : ‖p - q‖ < 2 * B := (norm_sub_le p q).trans_lt (by linarith)
      rw [hEq, sub_self, norm_zero] at htri; linarith
  let Q := (Finset.range (k + r)).biUnion piece
  have hQ_card : Q.card = N := by
    rw [Finset.card_biUnion (fun i hi j hj hij ↦ hdisj hi hj hij), Finset.sum_range_add]
    have h1 : ∑ i ∈ Finset.range k, (piece i).card = k * s := by
      calc ∑ i ∈ Finset.range k, (piece i).card = ∑ _i ∈ Finset.range k, s :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Finset.mem_range] at hi; simp only [piece, hi, ↓reduceIte]
              exact Finset.card_image_of_injective P₀ (add_left_injective (shift i))
        _ = k * s := by simp
    have h2 : ∑ j ∈ Finset.range r, (piece (k + j)).card = r := by
      calc ∑ j ∈ Finset.range r, (piece (k + j)).card = ∑ _j ∈ Finset.range r, 1 :=
            Finset.sum_congr rfl fun j _ ↦ by
              simp [piece, Nat.not_lt.mpr (Nat.le_add_right k j)]
        _ = r := by simp
    rw [h1, h2]; exact Nat.div_add_mod' N s
  obtain ⟨I, hI⟩ := (unitDistSubgraph Q).exists_isNIndepSet_indepNum
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := I.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_sub : S ⊆ Q := fun x hx ↦ by rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
  have hS_free : IsUnitDistFree (S : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx y hy hadj ↦ by
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨v, hv, rfl⟩
    exact hI.isIndepSet hu hv (fun heq ↦ by rw [heq, dist_self] at hadj; norm_num at hadj)
      (unitDistSubgraph_adj.mpr hadj)
  have hS_eq : S = (Finset.range (k + r)).biUnion (fun i ↦ S ∩ piece i) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter]
    refine ⟨fun hx ↦ ?_, fun ⟨i, _, hx, _⟩ ↦ hx⟩
    rcases Finset.mem_biUnion.mp (hS_sub hx) with ⟨i, hi, hxi⟩
    exact ⟨i, Finset.mem_range.mp hi, hx, hxi⟩
  have hS_decomp : S.card = ∑ i ∈ Finset.range (k + r), (S ∩ piece i).card := by
    conv_lhs => rw [hS_eq]
    exact Finset.card_biUnion fun i hi j hj hij ↦
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj hi hj hij)
  calc minUnitDistIndepNum N ≤ (unitDistSubgraph Q).indepNum :=
        minUnitDistIndepNum_le_indepNum hQ_card
    _ = S.card := by simpa [S] using hI.card_eq.symm
    _ = (∑ i ∈ Finset.range k, (S ∩ piece i).card) +
          (∑ j ∈ Finset.range r, (S ∩ piece (k + j)).card) :=
        hS_decomp.trans (Finset.sum_range_add _ k r)
    _ ≤ k * a + r := Nat.add_le_add
        ((Finset.sum_le_sum fun i hi ↦ by
          have hfree : IsUnitDistFree ((S ∩ piece i : Finset _) :
              Set (EuclideanSpace ℝ (Fin 2))) :=
            hS_free.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
          calc (S ∩ piece i).card ≤ (unitDistSubgraph (piece i)).indepNum :=
                card_subset_le_indepNum_of_isUnitDistFree Finset.inter_subset_right hfree
            _ = (unitDistSubgraph (P₀.image (· + shift i))).indepNum := by
                rw [show piece i = P₀.image (· + shift i) by simp [piece, Finset.mem_range.mp hi]]
            _ = a := indepNum_unitDistSubgraph_translate P₀ (shift i)).trans (by simp))
        ((Finset.sum_le_sum fun j _ ↦ by
          simpa [piece, Nat.not_lt.mpr (Nat.le_add_right k j)] using Finset.card_le_card
            (Finset.inter_subset_right : S ∩ piece (k + j) ⊆ piece (k + j))).trans (by simp))

/-- Convergence of the normalized minimum finite independence number: `f(n) / n → α*` as
`n → ∞`. -/
theorem tendsto_minUnitDistIndepNum_div_nat : Filter.Tendsto (fun n : ℕ ↦
    (minUnitDistIndepNum n : ℝ) / (n : ℝ)) Filter.atTop (nhds worstFiniteIndepRatio) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨P₀, hP₀, rfl⟩, hr₀⟩ := exists_lt_of_csInf_lt worstFiniteIndepRatio_set_nonempty
    (by linarith : worstFiniteIndepRatio < worstFiniteIndepRatio + ε / 2)
  let s := P₀.card; let a := (unitDistSubgraph P₀).indepNum
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hP₀.card_pos
  refine ⟨max 1 (Nat.ceil (2 * (s : ℝ) / ε) + 1), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 _).trans hN
  have hNN₀ : Nat.ceil (2 * (s : ℝ) / ε) + 1 ≤ N := (le_max_right 1 _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hlow := worstFiniteIndepRatio_le_minUnitDistIndepNum_div hN1
  have hup : (minUnitDistIndepNum N : ℝ) / N ≤ (a : ℝ) / s + (s : ℝ) / N := by
    have hnat : (minUnitDistIndepNum N : ℝ) ≤ ((N / s : ℕ) : ℝ) * a + ((N % s : ℕ) : ℝ) := by
      exact_mod_cast minUnitDistIndepNum_le_div_mul_add_mod P₀ N
    have hdiv_real : ((N / s : ℕ) : ℝ) ≤ (N : ℝ) / s :=
      (le_div_iff₀ hs_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N s)
    have hmod_lt : ((N % s : ℕ) : ℝ) < s := by exact_mod_cast Nat.mod_lt N hP₀.card_pos
    rw [div_le_iff₀ hN_pos]
    calc (minUnitDistIndepNum N : ℝ) ≤ ((N / s : ℕ) : ℝ) * a + ((N % s : ℕ) : ℝ) := hnat
      _ ≤ ((N : ℝ) / s) * a + s :=
          add_le_add (mul_le_mul_of_nonneg_right hdiv_real (Nat.cast_nonneg a)) hmod_lt.le
      _ = ((a : ℝ) / s + (s : ℝ) / N) * N := by field_simp
  have hsN : (s : ℝ) / N < ε / 2 := by
    have h1 := Nat.le_ceil (2 * (s : ℝ) / ε)
    have h2 : (Nat.ceil (2 * (s : ℝ) / ε) : ℝ) + 1 ≤ N := by exact_mod_cast hNN₀
    rw [div_lt_iff₀ hN_pos]; have := (div_lt_iff₀ hε).mp (by linarith : 2 * (s : ℝ) / ε < N)
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

end Convergence

/-! ### Planar ball and square window families and exact Lebesgue volumes -/

section Windows

/-- The centered open Euclidean disc `B(0, r)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarBall (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r

theorem planarBall_def (r : ℝ) : planarBall r = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := rfl

@[simp, grind =] theorem mem_planarBall_iff {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarBall r ↔ ‖x‖ < r := by simp [planarBall_def, dist_zero_right]

/-- Every centered open disc `planarBall r` is Borel measurable. -/
theorem measurableSet_planarBall (r : ℝ) : MeasurableSet (planarBall r) :=
  Metric.isOpen_ball.measurableSet

/-- Exact planar Lebesgue measure of `planarBall r` for `0 ≤ r`: `π r²`. -/
theorem volume_planarBall {r : ℝ} (hr : 0 ≤ r) :
    volume (planarBall r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [planarBall_def, EuclideanSpace.volume_ball_fin_two 0 r, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

/-- Real-valued Lebesgue measure of `planarBall r` for `0 ≤ r`: `π r²`. -/
theorem volume_planarBall_toReal {r : ℝ} (hr : 0 ≤ r) :
    (volume (planarBall r)).toReal = Real.pi * r ^ 2 := by
  rw [volume_planarBall hr, ENNReal.toReal_ofReal (by positivity)]

/-- Every centered open disc `planarBall r` has finite Lebesgue measure. -/
theorem volume_planarBall_ne_top (r : ℝ) : volume (planarBall r) ≠ ⊤ := by
  rw [planarBall_def, EuclideanSpace.volume_ball_fin_two 0 r]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- The centered closed coordinate square `[-r, r]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarSquare (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  WithLp.equiv 2 (Fin 2 → ℝ) ⁻¹' Set.pi Set.univ (fun _ ↦ Set.Icc (-r) r)

theorem planarSquare_def (r : ℝ) : planarSquare r =
    WithLp.equiv 2 (Fin 2 → ℝ) ⁻¹' Set.pi Set.univ (fun _ ↦ Set.Icc (-r) r) := rfl

@[simp, grind =] theorem mem_planarSquare_iff {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarSquare r ↔ ∀ i : Fin 2, -r ≤ x i ∧ x i ≤ r := by
  rw [planarSquare_def, Set.mem_preimage, Set.mem_univ_pi]; simp [Set.mem_Icc]

/-- Every centered closed square `planarSquare r` is Borel measurable. -/
theorem measurableSet_planarSquare (r : ℝ) : MeasurableSet (planarSquare r) := by
  rw [planarSquare_def]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (PiLp.volume_preserving_ofLp (Fin 2)).measurable

/-- Exact planar Lebesgue measure of `planarSquare r` for `0 ≤ r`: `(2 r)²`. -/
theorem volume_planarSquare {r : ℝ} (hr : 0 ≤ r) :
    volume (planarSquare r) = ENNReal.ofReal ((2 * r) ^ 2) := by
  rw [planarSquare_def]
  have hpi : MeasurableSet (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-r) r) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  change volume ((@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
      Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-r) r) = _
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hpi.nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_pow (by positivity)]

/-- Real-valued Lebesgue measure of `planarSquare r` for `0 ≤ r`: `(2 r)²`. -/
theorem volume_planarSquare_toReal {r : ℝ} (hr : 0 ≤ r) :
    (volume (planarSquare r)).toReal = (2 * r) ^ 2 := by
  rw [volume_planarSquare hr, ENNReal.toReal_ofReal (by positivity)]

/-- Every centered closed square `planarSquare r` has finite Lebesgue measure. -/
theorem volume_planarSquare_ne_top (r : ℝ) : volume (planarSquare r) ≠ ⊤ := by
  rcases le_or_gt 0 r with hr | hlt
  · rw [volume_planarSquare hr]; exact ENNReal.ofReal_ne_top
  · have hempty : planarSquare r = ∅ := by
      ext x; simp only [mem_planarSquare_iff, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨0, fun h ↦ by linarith⟩
    rw [hempty, measure_empty]; exact ENNReal.zero_ne_top

end Windows

/-! ### Four upper-density functionals and supremal unit-distance-free densities -/

section UpperDensities

private lemma isBoundedUnder_windowRatio {ι : Type*} (f : Filter ι) (g : ι → ℝ)
    (W : ℝ → Set (EuclideanSpace ℝ (Fin 2))) (hW : ∀ r, volume (W r) ≠ ⊤)
    (A : Set (EuclideanSpace ℝ (Fin 2))) : Filter.IsBoundedUnder (· ≤ ·) f
      (fun t ↦ (volume (A ∩ W (g t))).toReal / (volume (W (g t))).toReal) :=
  Filter.isBoundedUnder_of ⟨1, fun t ↦ div_le_one_of_le₀
    (ENNReal.toReal_mono (hW (g t)) (measure_mono Set.inter_subset_right)) ENNReal.toReal_nonneg⟩

private lemma isCoboundedUnder_windowRatio {ι : Type*} (f : Filter ι) [Filter.NeBot f]
    (g : ι → ℝ) (W : ℝ → Set (EuclideanSpace ℝ (Fin 2))) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    Filter.IsCoboundedUnder (· ≤ ·) f
      (fun t ↦ (volume (A ∩ W (g t))).toReal / (volume (W (g t))).toReal) :=
  Filter.isCoboundedUnder_le_of_le f fun _ ↦ by positivity

private lemma limsup_windowRatio_le_one {ι : Type*} (f : Filter ι) [Filter.NeBot f]
    (g : ι → ℝ) (W : ℝ → Set (EuclideanSpace ℝ (Fin 2))) (hW : ∀ r, volume (W r) ≠ ⊤)
    (A : Set (EuclideanSpace ℝ (Fin 2))) :
    Filter.limsup (fun t ↦ (volume (A ∩ W (g t))).toReal / (volume (W (g t))).toReal) f ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_windowRatio f g W A) (Filter.Eventually.of_forall fun t ↦
    div_le_one_of_le₀ (ENNReal.toReal_mono (hW (g t)) (measure_mono Set.inter_subset_right))
      ENNReal.toReal_nonneg)

private lemma limsup_windowRatio_empty {ι : Type*} (f : Filter ι) [Filter.NeBot f]
    (g : ι → ℝ) (W : ℝ → Set (EuclideanSpace ℝ (Fin 2))) : Filter.limsup (fun t ↦
      (volume (∅ ∩ W (g t))).toReal / (volume (W (g t))).toReal) f = 0 := by
  simp [Filter.limsup_const]

private lemma limsup_windowRatio_congr_ae {ι : Type*} (f : Filter ι) (g : ι → ℝ)
    (W : ℝ → Set (EuclideanSpace ℝ (Fin 2))) {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hAB : A =ᵐ[volume] B) :
    Filter.limsup (fun t ↦ (volume (A ∩ W (g t))).toReal / (volume (W (g t))).toReal) f =
      Filter.limsup (fun t ↦ (volume (B ∩ W (g t))).toReal / (volume (W (g t))).toReal) f :=
  Filter.limsup_congr (Filter.Eventually.of_forall fun t ↦ by
    rw [measure_congr (hAB.inter Filter.EventuallyEqSet.rfl)])

section WindowDensities
variable (A : Set (EuclideanSpace ℝ (Fin 2)))

/-- Upper density of `A ⊆ ℝ²` with respect to open balls `B(0, r)` as `r → ∞` along `ℝ`. -/
noncomputable def upperDensityBallReal : ℝ := Filter.limsup
  (fun r : ℝ ↦ (volume (A ∩ planarBall r)).toReal / (volume (planarBall r)).toReal) Filter.atTop

theorem upperDensityBallReal_def : upperDensityBallReal A = Filter.limsup
    (fun r : ℝ ↦ (volume (A ∩ planarBall r)).toReal / (volume (planarBall r)).toReal)
    Filter.atTop := rfl

/-- Upper density of `A ⊆ ℝ²` with respect to open balls `B(0, n)` as `n → ∞` along `ℕ`. -/
noncomputable def upperDensityBallNat : ℝ := Filter.limsup
  (fun n : ℕ ↦ (volume (A ∩ planarBall (n : ℝ))).toReal / (volume (planarBall (n : ℝ))).toReal)
  Filter.atTop

theorem upperDensityBallNat_def : upperDensityBallNat A = Filter.limsup (fun n : ℕ ↦
    (volume (A ∩ planarBall (n : ℝ))).toReal / (volume (planarBall (n : ℝ))).toReal)
    Filter.atTop := rfl

/-- Upper density of `A ⊆ ℝ²` with respect to closed squares `[-r, r]²` as `r → ∞` along `ℝ`. -/
noncomputable def upperDensitySquareReal : ℝ := Filter.limsup
  (fun r : ℝ ↦ (volume (A ∩ planarSquare r)).toReal / (volume (planarSquare r)).toReal) Filter.atTop

theorem upperDensitySquareReal_def : upperDensitySquareReal A = Filter.limsup
    (fun r : ℝ ↦ (volume (A ∩ planarSquare r)).toReal / (volume (planarSquare r)).toReal)
    Filter.atTop := rfl

/-- Upper density of `A ⊆ ℝ²` with respect to closed squares `[-n, n]²` as `n → ∞` along `ℕ`. -/
noncomputable def upperDensitySquareNat : ℝ := Filter.limsup
  (fun n : ℕ ↦ (volume (A ∩ planarSquare (n : ℝ))).toReal / (volume (planarSquare (n : ℝ))).toReal)
  Filter.atTop

theorem upperDensitySquareNat_def : upperDensitySquareNat A = Filter.limsup (fun n : ℕ ↦
    (volume (A ∩ planarSquare (n : ℝ))).toReal / (volume (planarSquare (n : ℝ))).toReal)
    Filter.atTop := rfl

/-- The real-radius open-ball density ratios are bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_upperDensityBallReal : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
    (fun r : ℝ ↦ (volume (A ∩ planarBall r)).toReal / (volume (planarBall r)).toReal) :=
  isBoundedUnder_windowRatio Filter.atTop id planarBall volume_planarBall_ne_top A

/-- The real-radius open-ball density ratios are cobounded above along `Filter.atTop`. -/
theorem isCoboundedUnder_upperDensityBallReal : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
    (fun r : ℝ ↦ (volume (A ∩ planarBall r)).toReal / (volume (planarBall r)).toReal) :=
  isCoboundedUnder_windowRatio Filter.atTop id planarBall A

/-- The integer-radius open-ball density ratios are bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_upperDensityBallNat : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
    (volume (A ∩ planarBall (n : ℝ))).toReal / (volume (planarBall (n : ℝ))).toReal) :=
  isBoundedUnder_windowRatio Filter.atTop Nat.cast planarBall volume_planarBall_ne_top A

/-- The integer-radius open-ball density ratios are cobounded above along `Filter.atTop`. -/
theorem isCoboundedUnder_upperDensityBallNat : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
    (fun n : ℕ ↦ (volume (A ∩ planarBall (n : ℝ))).toReal / (volume (planarBall (n : ℝ))).toReal) :=
  isCoboundedUnder_windowRatio Filter.atTop Nat.cast planarBall A

/-- The real-side closed-square density ratios are bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_upperDensitySquareReal : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
    (fun r : ℝ ↦ (volume (A ∩ planarSquare r)).toReal / (volume (planarSquare r)).toReal) :=
  isBoundedUnder_windowRatio Filter.atTop id planarSquare volume_planarSquare_ne_top A

/-- The real-side closed-square density ratios are cobounded above along `Filter.atTop`. -/
theorem isCoboundedUnder_upperDensitySquareReal : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
    (fun r : ℝ ↦ (volume (A ∩ planarSquare r)).toReal / (volume (planarSquare r)).toReal) :=
  isCoboundedUnder_windowRatio Filter.atTop id planarSquare A

/-- The integer-side closed-square density ratios are bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_upperDensitySquareNat : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
    (fun n : ℕ ↦
      (volume (A ∩ planarSquare (n : ℝ))).toReal / (volume (planarSquare (n : ℝ))).toReal) :=
  isBoundedUnder_windowRatio Filter.atTop Nat.cast planarSquare volume_planarSquare_ne_top A

/-- The integer-side closed-square density ratios are cobounded above along `Filter.atTop`. -/
theorem isCoboundedUnder_upperDensitySquareNat : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
    (fun n : ℕ ↦
      (volume (A ∩ planarSquare (n : ℝ))).toReal / (volume (planarSquare (n : ℝ))).toReal) :=
  isCoboundedUnder_windowRatio Filter.atTop Nat.cast planarSquare A

/-- Nonnegativity of `upperDensityBallReal A`. -/
theorem upperDensityBallReal_nonneg : 0 ≤ upperDensityBallReal A :=
  Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall fun _ ↦ by positivity)
    (isBoundedUnder_upperDensityBallReal A)

/-- Unit upper bound `upperDensityBallReal A ≤ 1`. -/
theorem upperDensityBallReal_le_one : upperDensityBallReal A ≤ 1 :=
  limsup_windowRatio_le_one Filter.atTop id planarBall volume_planarBall_ne_top A

/-- Nonnegativity of `upperDensityBallNat A`. -/
theorem upperDensityBallNat_nonneg : 0 ≤ upperDensityBallNat A :=
  Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall fun _ ↦ by positivity)
    (isBoundedUnder_upperDensityBallNat A)

/-- Unit upper bound `upperDensityBallNat A ≤ 1`. -/
theorem upperDensityBallNat_le_one : upperDensityBallNat A ≤ 1 :=
  limsup_windowRatio_le_one Filter.atTop Nat.cast planarBall volume_planarBall_ne_top A

/-- Nonnegativity of `upperDensitySquareReal A`. -/
theorem upperDensitySquareReal_nonneg : 0 ≤ upperDensitySquareReal A :=
  Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall fun _ ↦ by positivity)
    (isBoundedUnder_upperDensitySquareReal A)

/-- Unit upper bound `upperDensitySquareReal A ≤ 1`. -/
theorem upperDensitySquareReal_le_one : upperDensitySquareReal A ≤ 1 :=
  limsup_windowRatio_le_one Filter.atTop id planarSquare volume_planarSquare_ne_top A

/-- Nonnegativity of `upperDensitySquareNat A`. -/
theorem upperDensitySquareNat_nonneg : 0 ≤ upperDensitySquareNat A :=
  Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall fun _ ↦ by positivity)
    (isBoundedUnder_upperDensitySquareNat A)

/-- Unit upper bound `upperDensitySquareNat A ≤ 1`. -/
theorem upperDensitySquareNat_le_one : upperDensitySquareNat A ≤ 1 :=
  limsup_windowRatio_le_one Filter.atTop Nat.cast planarSquare volume_planarSquare_ne_top A

/-- Comparison `upperDensityBallNat A ≤ upperDensityBallReal A` between integer and real radii. -/
theorem upperDensityBallNat_le_upperDensityBallReal :
    upperDensityBallNat A ≤ upperDensityBallReal A := by
  change Filter.limsup ((fun r : ℝ ↦ (volume (A ∩ planarBall r)).toReal /
      (volume (planarBall r)).toReal) ∘ (Nat.cast : ℕ → ℝ)) Filter.atTop ≤ _
  exact Filter.Tendsto.limsup_comp_le_limsup tendsto_natCast_atTop_atTop
    (Filter.isCoboundedUnder_le_of_le (Filter.map Nat.cast Filter.atTop) fun _ ↦ by positivity)
    (isBoundedUnder_upperDensityBallReal A)

/-- Comparison `upperDensitySquareNat A ≤ upperDensitySquareReal A` between integer and real
half-side lengths. -/
theorem upperDensitySquareNat_le_upperDensitySquareReal :
    upperDensitySquareNat A ≤ upperDensitySquareReal A := by
  change Filter.limsup ((fun r : ℝ ↦ (volume (A ∩ planarSquare r)).toReal /
      (volume (planarSquare r)).toReal) ∘ (Nat.cast : ℕ → ℝ)) Filter.atTop ≤ _
  exact Filter.Tendsto.limsup_comp_le_limsup tendsto_natCast_atTop_atTop
    (Filter.isCoboundedUnder_le_of_le (Filter.map Nat.cast Filter.atTop) fun _ ↦ by positivity)
    (isBoundedUnder_upperDensitySquareReal A)

end WindowDensities

@[simp] theorem upperDensityBallReal_empty : upperDensityBallReal ∅ = 0 :=
  limsup_windowRatio_empty Filter.atTop id planarBall

@[simp] theorem upperDensityBallNat_empty : upperDensityBallNat ∅ = 0 :=
  limsup_windowRatio_empty Filter.atTop Nat.cast planarBall

@[simp] theorem upperDensitySquareReal_empty : upperDensitySquareReal ∅ = 0 :=
  limsup_windowRatio_empty Filter.atTop id planarSquare

@[simp] theorem upperDensitySquareNat_empty : upperDensitySquareNat ∅ = 0 :=
  limsup_windowRatio_empty Filter.atTop Nat.cast planarSquare

/-- Supremal upper density over Lebesgue null-measurable unit-distance-free sets (real balls). -/
noncomputable def m1BallReal : ℝ := sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
  NullMeasurableSet A volume ∧ IsUnitDistFree A ∧ upperDensityBallReal A = d}

theorem m1BallReal_def : m1BallReal = sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
    NullMeasurableSet A volume ∧ IsUnitDistFree A ∧ upperDensityBallReal A = d} := rfl

/-- Supremal upper density over Lebesgue null-measurable unit-distance-free sets (integer balls). -/
noncomputable def m1BallNat : ℝ := sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
  NullMeasurableSet A volume ∧ IsUnitDistFree A ∧ upperDensityBallNat A = d}

theorem m1BallNat_def : m1BallNat = sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
    NullMeasurableSet A volume ∧ IsUnitDistFree A ∧ upperDensityBallNat A = d} := rfl

/-- Supremal upper density over Lebesgue null-measurable unit-distance-free sets (real squares). -/
noncomputable def m1SquareReal : ℝ := sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
  NullMeasurableSet A volume ∧ IsUnitDistFree A ∧ upperDensitySquareReal A = d}

theorem m1SquareReal_def : m1SquareReal = sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
    NullMeasurableSet A volume ∧ IsUnitDistFree A ∧ upperDensitySquareReal A = d} := rfl

/-- Supremal upper density over Lebesgue null-measurable unit-distance-free sets
(integer squares). -/
noncomputable def m1SquareNat : ℝ := sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
  NullMeasurableSet A volume ∧ IsUnitDistFree A ∧ upperDensitySquareNat A = d}

theorem m1SquareNat_def : m1SquareNat = sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
    NullMeasurableSet A volume ∧ IsUnitDistFree A ∧ upperDensitySquareNat A = d} := rfl

private lemma m1_set_nonempty {ι : Type*} (f : Filter ι) [Filter.NeBot f] (g : ι → ℝ)
    (W : ℝ → Set (EuclideanSpace ℝ (Fin 2))) : {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
      NullMeasurableSet A volume ∧ IsUnitDistFree A ∧ Filter.limsup (fun t ↦
        (volume (A ∩ W (g t))).toReal / (volume (W (g t))).toReal) f = d}.Nonempty :=
  ⟨0, ∅, nullMeasurableSet_empty, isUnitDistFree_empty, limsup_windowRatio_empty f g W⟩

private lemma m1_set_bddAbove {ι : Type*} (f : Filter ι) [Filter.NeBot f] (g : ι → ℝ)
    (W : ℝ → Set (EuclideanSpace ℝ (Fin 2))) (hW : ∀ r, volume (W r) ≠ ⊤) :
    BddAbove {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)), NullMeasurableSet A volume ∧
      IsUnitDistFree A ∧ Filter.limsup (fun t ↦
        (volume (A ∩ W (g t))).toReal / (volume (W (g t))).toReal) f = d} :=
  ⟨1, by rintro d ⟨A, _, _, rfl⟩; exact limsup_windowRatio_le_one f g W hW A⟩

private lemma m1_eq_sSup_measurableSet_aux {ι : Type*} (f : Filter ι) [Filter.NeBot f] (g : ι → ℝ)
    (W : ℝ → Set (EuclideanSpace ℝ (Fin 2))) (hW : ∀ r, volume (W r) ≠ ⊤) :
    sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)), NullMeasurableSet A volume ∧
      IsUnitDistFree A ∧ Filter.limsup (fun t ↦
        (volume (A ∩ W (g t))).toReal / (volume (W (g t))).toReal) f = d} =
    sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A ∧ IsUnitDistFree A ∧
      Filter.limsup (fun t ↦
        (volume (A ∩ W (g t))).toReal / (volume (W (g t))).toReal) f = d} := by
  have hneB : {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A ∧ IsUnitDistFree A ∧
      Filter.limsup (fun t ↦
        (volume (A ∩ W (g t))).toReal / (volume (W (g t))).toReal) f = d}.Nonempty :=
    ⟨0, ∅, MeasurableSet.empty, isUnitDistFree_empty, limsup_windowRatio_empty f g W⟩
  apply le_antisymm
  · refine csSup_le (m1_set_nonempty f g W) ?_; rintro d ⟨A, hAnull, hAfree, rfl⟩
    obtain ⟨B, hBA, hBm, hBae⟩ := hAnull.exists_measurable_subset_ae_eq
    exact le_csSup ⟨1, by rintro _ ⟨C, _, _, rfl⟩; exact limsup_windowRatio_le_one f g W hW C⟩
      ⟨B, hBm, hAfree.mono hBA, limsup_windowRatio_congr_ae f g W hBae⟩
  · exact csSup_le_csSup (m1_set_bddAbove f g W hW) hneB
      (fun d ⟨A, hAm, hAfree, hd⟩ ↦ ⟨A, hAm.nullMeasurableSet, hAfree, hd⟩)

/-- `m1BallReal` equals the supremum over Borel `MeasurableSet` unit-distance-free sets. -/
theorem m1BallReal_eq_sSup_measurableSet : m1BallReal = sSup {d : ℝ | ∃ A :
    Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A ∧ IsUnitDistFree A ∧
      upperDensityBallReal A = d} :=
  m1_eq_sSup_measurableSet_aux Filter.atTop id planarBall volume_planarBall_ne_top

/-- `m1BallNat` equals the supremum over Borel `MeasurableSet` unit-distance-free sets. -/
theorem m1BallNat_eq_sSup_measurableSet : m1BallNat = sSup {d : ℝ | ∃ A :
    Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A ∧ IsUnitDistFree A ∧
      upperDensityBallNat A = d} :=
  m1_eq_sSup_measurableSet_aux Filter.atTop Nat.cast planarBall volume_planarBall_ne_top

/-- `m1SquareReal` equals the supremum over Borel `MeasurableSet` unit-distance-free sets. -/
theorem m1SquareReal_eq_sSup_measurableSet : m1SquareReal = sSup {d : ℝ | ∃ A :
    Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A ∧ IsUnitDistFree A ∧
      upperDensitySquareReal A = d} :=
  m1_eq_sSup_measurableSet_aux Filter.atTop id planarSquare volume_planarSquare_ne_top

/-- `m1SquareNat` equals the supremum over Borel `MeasurableSet` unit-distance-free sets. -/
theorem m1SquareNat_eq_sSup_measurableSet : m1SquareNat = sSup {d : ℝ | ∃ A :
    Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A ∧ IsUnitDistFree A ∧
      upperDensitySquareNat A = d} :=
  m1_eq_sSup_measurableSet_aux Filter.atTop Nat.cast planarSquare volume_planarSquare_ne_top

/-- Nonnegativity of `m1BallReal`. -/
theorem m1BallReal_nonneg : 0 ≤ m1BallReal :=
  le_csSup (m1_set_bddAbove Filter.atTop id planarBall volume_planarBall_ne_top)
    ⟨∅, nullMeasurableSet_empty, isUnitDistFree_empty, upperDensityBallReal_empty⟩

/-- Nonnegativity of `m1BallNat`. -/
theorem m1BallNat_nonneg : 0 ≤ m1BallNat :=
  le_csSup (m1_set_bddAbove Filter.atTop Nat.cast planarBall volume_planarBall_ne_top)
    ⟨∅, nullMeasurableSet_empty, isUnitDistFree_empty, upperDensityBallNat_empty⟩

/-- Nonnegativity of `m1SquareReal`. -/
theorem m1SquareReal_nonneg : 0 ≤ m1SquareReal :=
  le_csSup (m1_set_bddAbove Filter.atTop id planarSquare volume_planarSquare_ne_top)
    ⟨∅, nullMeasurableSet_empty, isUnitDistFree_empty, upperDensitySquareReal_empty⟩

/-- Nonnegativity of `m1SquareNat`. -/
theorem m1SquareNat_nonneg : 0 ≤ m1SquareNat :=
  le_csSup (m1_set_bddAbove Filter.atTop Nat.cast planarSquare volume_planarSquare_ne_top)
    ⟨∅, nullMeasurableSet_empty, isUnitDistFree_empty, upperDensitySquareNat_empty⟩

/-- Comparison `m1BallNat ≤ m1BallReal`. -/
theorem m1BallNat_le_m1BallReal : m1BallNat ≤ m1BallReal :=
  csSup_le (m1_set_nonempty Filter.atTop Nat.cast planarBall) (by
    rintro _ ⟨A, hA, hAfree, rfl⟩
    exact (upperDensityBallNat_le_upperDensityBallReal A).trans (le_csSup
      (m1_set_bddAbove Filter.atTop id planarBall volume_planarBall_ne_top) ⟨A, hA, hAfree, rfl⟩))

/-- Comparison `m1SquareNat ≤ m1SquareReal`. -/
theorem m1SquareNat_le_m1SquareReal : m1SquareNat ≤ m1SquareReal :=
  csSup_le (m1_set_nonempty Filter.atTop Nat.cast planarSquare) (by
    rintro _ ⟨A, hA, hAfree, rfl⟩
    exact (upperDensitySquareNat_le_upperDensitySquareReal A).trans (le_csSup
      (m1_set_bddAbove Filter.atTop id planarSquare volume_planarSquare_ne_top)
      ⟨A, hA, hAfree, rfl⟩))

end UpperDensities

/-! ### Larman–Rogers inequality -/

section LarmanRogers

private lemma volume_planarBall_sdiff_preimage_le {r : ℝ} (hr : 0 < r)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (volume (planarBall r \ (fun y ↦ y - p) ⁻¹' planarBall r)).toReal /
        (volume (planarBall r)).toReal ≤ 2 * ‖p‖ / r := by
  have hvol_pos : 0 < (volume (planarBall r)).toReal := by
    rw [volume_planarBall_toReal hr.le]; positivity
  have hnum : (volume (planarBall r \ (fun y ↦ y - p) ⁻¹' planarBall r)).toReal ≤
      2 * Real.pi * r * ‖p‖ := by
    rcases le_or_gt r ‖p‖ with hle | hlt
    · have hm : (volume (planarBall r \ (fun y ↦ y - p) ⁻¹' planarBall r)).toReal ≤
          (volume (planarBall r)).toReal :=
        ENNReal.toReal_mono (volume_planarBall_ne_top r) (measure_mono Set.sdiff_subset)
      rw [volume_planarBall_toReal hr.le] at hm
      have hpi : 0 ≤ Real.pi * r := by positivity
      calc (volume (planarBall r \ (fun y ↦ y - p) ⁻¹' planarBall r)).toReal
          ≤ Real.pi * r * r := by linarith [show Real.pi * r ^ 2 = Real.pi * r * r by ring]
        _ ≤ Real.pi * r * (2 * ‖p‖) := mul_le_mul_of_nonneg_left (by linarith) hpi
        _ = 2 * Real.pi * r * ‖p‖ := by ring
    · have hrp : 0 < r - ‖p‖ := sub_pos.mpr hlt
      have hsub : planarBall r \ (fun y ↦ y - p) ⁻¹' planarBall r ⊆
          planarBall r \ planarBall (r - ‖p‖) := fun y hy ↦ ⟨hy.1, fun hmem ↦ hy.2 (by
        simp only [Set.mem_preimage, mem_planarBall_iff] at hmem ⊢
        exact (norm_sub_le y p).trans_lt (by linarith))⟩
      have hball_sub : planarBall (r - ‖p‖) ⊆ planarBall r := fun y hy ↦ by
        simp only [mem_planarBall_iff] at hy ⊢; linarith [norm_nonneg p]
      have hdiff := measure_sdiff hball_sub (measurableSet_planarBall _).nullMeasurableSet
        (volume_planarBall_ne_top _)
      have hm := ENNReal.toReal_mono
        (by rw [hdiff]; exact ENNReal.sub_ne_top (volume_planarBall_ne_top _)) (measure_mono hsub)
      rw [hdiff, ENNReal.toReal_sub_of_le (measure_mono hball_sub) (volume_planarBall_ne_top _),
        volume_planarBall_toReal hr.le, volume_planarBall_toReal hrp.le] at hm
      nlinarith [Real.pi_pos, sq_nonneg ‖p‖]
  rw [div_le_div_iff₀ hvol_pos hr, volume_planarBall_toReal hr.le]; nlinarith [Real.pi_pos]

private lemma volume_planarSquare_sdiff_preimage_le {r : ℝ} (hr : 0 < r)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (volume (planarSquare r \ (fun y ↦ y - p) ⁻¹' planarSquare r)).toReal /
        (volume (planarSquare r)).toReal ≤ 2 * ‖p‖ / r := by
  let strip : Fin 2 → Set ℝ := fun k ↦ Set.Icc (-r) (-r + |p k|) ∪ Set.Icc (r - |p k|) r
  let box : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ WithLp.equiv 2 (Fin 2 → ℝ) ⁻¹'
    Set.pi Set.univ (fun i ↦ if i = k then strip k else Set.Icc (-r) r)
  have hsub : planarSquare r \ (fun y ↦ y - p) ⁻¹' planarSquare r ⊆ box 0 ∪ box 1 := by
    intro y hy
    have hy_sq : ∀ i : Fin 2, y i ∈ Set.Icc (-r) r := by simpa [mem_planarSquare_iff] using hy.1
    have hy_not : ¬ ∀ i : Fin 2, y i - p i ∈ Set.Icc (-r) r := by
      simpa [mem_planarSquare_iff] using hy.2
    rw [not_forall] at hy_not; obtain ⟨k, hk⟩ := hy_not
    have hmem_strip : y k ∈ strip k := by
      have ht := Set.mem_Icc.mp (hy_sq k); rw [Set.mem_Icc] at hk
      have hpk : p k ≤ |p k| ∧ -|p k| ≤ p k := ⟨le_abs_self _, neg_abs_le _⟩
      rcases not_and_or.mp hk with hlow | hhigh
      · exact Or.inl ⟨ht.1, by linarith⟩
      · exact Or.inr ⟨by linarith, ht.2⟩
    have hy_box : y ∈ box k := by
      simp only [box, Set.mem_preimage, Set.mem_univ_pi]; intro i
      split_ifs with hik <;> [exact hik ▸ hmem_strip; exact hy_sq i]
    fin_cases k <;> [exact Or.inl hy_box; exact Or.inr hy_box]
  have hstrip_vol : ∀ k : Fin 2, volume (strip k) ≤ ENNReal.ofReal (2 * ‖p‖) := fun k ↦ by
    have hle : |p k| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p k
    calc volume (strip k) ≤ volume (Set.Icc (-r) (-r + |p k|)) + volume (Set.Icc (r - |p k|) r) :=
          measure_union_le _ _
      _ = ENNReal.ofReal (2 * |p k|) := by
          simp only [Real.volume_Icc, add_sub_cancel_left, sub_sub_cancel]
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), two_mul]
      _ ≤ ENNReal.ofReal (2 * ‖p‖) := ENNReal.ofReal_le_ofReal (by linarith)
  have hbox_vol : ∀ k : Fin 2, volume (box k) ≤ ENNReal.ofReal (4 * r * ‖p‖) := fun k ↦ by
    let f : Fin 2 → Set ℝ := fun i ↦ if i = k then strip k else Set.Icc (-r) r
    have hf : ∀ i, MeasurableSet (f i) := fun i ↦ by
      dsimp only [f]; split_ifs <;> [exact measurableSet_Icc.union measurableSet_Icc;
        exact measurableSet_Icc]
    change volume ((@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.pi Set.univ f) ≤ _
    rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi hf).nullMeasurableSet, MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
    have hIcc : volume (Set.Icc (-r) r) = ENNReal.ofReal (2 * r) := by
      rw [Real.volume_Icc, sub_neg_eq_add, two_mul]
    have hprod : volume (f 0) * volume (f 1) = volume (strip k) * volume (Set.Icc (-r) r) := by
      fin_cases k <;> simp [f, mul_comm]
    calc volume (f 0) * volume (f 1) = volume (strip k) * ENNReal.ofReal (2 * r) := by
          rw [hprod, hIcc]
      _ ≤ ENNReal.ofReal (2 * ‖p‖) * ENNReal.ofReal (2 * r) := by gcongr; exact hstrip_vol k
      _ = ENNReal.ofReal (4 * r * ‖p‖) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have htot : volume (planarSquare r \ (fun y ↦ y - p) ⁻¹' planarSquare r) ≤
      ENNReal.ofReal (8 * r * ‖p‖) :=
    ((measure_mono hsub).trans (measure_union_le _ _)).trans ((add_le_add (hbox_vol 0)
      (hbox_vol 1)).trans_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf))
  have hnum : (volume (planarSquare r \ (fun y ↦ y - p) ⁻¹' planarSquare r)).toReal ≤
      8 * r * ‖p‖ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have hvol_pos : 0 < (volume (planarSquare r)).toReal := by
    rw [volume_planarSquare_toReal hr.le]; positivity
  rw [div_le_div_iff₀ hvol_pos hr, volume_planarSquare_toReal hr.le]; nlinarith

private lemma larman_rogers_fixed_window
    {A W : Set (EuclideanSpace ℝ (Fin 2))} (hAm : MeasurableSet A) (hWm : MeasurableSet W)
    (hWtop : volume W ≠ ⊤) (hAfree : IsUnitDistFree A)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) : (P.card : ℝ) * (volume (A ∩ W)).toReal ≤
      ((unitDistSubgraph P).indepNum : ℝ) * (volume W).toReal +
        ∑ p ∈ P, (volume (W \ (fun y ↦ y - p) ⁻¹' W)).toReal := by
  classical
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∑ p ∈ P, A.indicator (fun _ ↦ (1 : ENNReal)) (p + x)) ≤
        ((unitDistSubgraph P).indepNum : ENNReal) := fun x ↦ by
    have hsum : (∑ p ∈ P, A.indicator (fun _ ↦ (1 : ENNReal)) (p + x)) =
        ((P.filter (fun p ↦ p + x ∈ A)).card : ENNReal) := by
      simp [Set.indicator_apply, Finset.sum_boole]
    have hfree : IsUnitDistFree ((P.filter (fun p ↦ p + x ∈ A) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2))) := fun p hp q hq hd ↦ by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
      exact hAfree _ hp.2 _ hq.2 (by simpa [dist_add_right] using hd)
    rw [hsum]
    exact_mod_cast card_subset_le_indepNum_of_isUnitDistFree (Finset.filter_subset _ P) hfree
  have hshift : ∀ p : EuclideanSpace ℝ (Fin 2),
      (∫⁻ x in W, A.indicator (fun _ ↦ (1 : ENNReal)) (p + x)) =
        volume (A ∩ (fun y ↦ y - p) ⁻¹' W) := fun p ↦ by
    have heq : ∀ x : EuclideanSpace ℝ (Fin 2),
        W.indicator (fun x ↦ A.indicator (fun _ ↦ (1 : ENNReal)) (p + x)) x =
          ((W ∩ (p + ·) ⁻¹' A).indicator (fun _ ↦ (1 : ENNReal)) x) := fun x ↦ by
      by_cases hxW : x ∈ W <;> by_cases hxA : p + x ∈ A <;> simp [hxW, hxA]
    rw [← lintegral_indicator hWm]; simp_rw [heq]
    rw [lintegral_indicator (hWm.inter (hAm.preimage (measurable_const_add p))), setLIntegral_one]
    have hpre : (p + ·) ⁻¹' (A ∩ (fun y ↦ y - p) ⁻¹' W) = W ∩ (p + ·) ⁻¹' A := by
      ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, add_sub_cancel_left]; exact and_comm
    rw [← hpre]
    exact (measurePreserving_add_left volume p).measure_preimage
      (hAm.inter (hWm.preimage (measurable_sub_const p))).nullMeasurableSet
  have hlhs_sum : (∫⁻ x in W, ∑ p ∈ P, A.indicator (fun _ ↦ (1 : ENNReal)) (p + x)) =
      ∑ p ∈ P, ∫⁻ x in W, A.indicator (fun _ ↦ (1 : ENNReal)) (p + x) :=
    lintegral_finsetSum P fun p _ ↦ (measurable_const.indicator hAm).comp (measurable_const_add p)
  have henn : (P.card : ENNReal) * volume (A ∩ W) ≤ ((unitDistSubgraph P).indepNum : ENNReal) *
      volume W + ∑ p ∈ P, volume (W \ (fun y ↦ y - p) ⁻¹' W) := by
    calc (P.card : ENNReal) * volume (A ∩ W) = ∑ _p ∈ P, volume (A ∩ W) := by
          simp [Finset.sum_const]
      _ ≤ ∑ p ∈ P, (volume (A ∩ (fun y ↦ y - p) ⁻¹' W) + volume (W \ (fun y ↦ y - p) ⁻¹' W)) :=
          Finset.sum_le_sum fun p _ ↦ (measure_mono (by
            rintro y ⟨hyA, hyW⟩; by_cases hyp : y ∈ (fun y ↦ y - p) ⁻¹' W
            · exact Or.inl ⟨hyA, hyp⟩
            · exact Or.inr ⟨hyW, hyp⟩)).trans (measure_union_le _ _)
      _ = (∫⁻ x in W, ∑ p ∈ P, A.indicator (fun _ ↦ (1 : ENNReal)) (p + x)) +
            ∑ p ∈ P, volume (W \ (fun y ↦ y - p) ⁻¹' W) := by
          rw [Finset.sum_add_distrib, hlhs_sum]
          congr 1; exact Finset.sum_congr rfl fun p _ ↦ (hshift p).symm
      _ ≤ ((unitDistSubgraph P).indepNum : ENNReal) * volume W +
            ∑ p ∈ P, volume (W \ (fun y ↦ y - p) ⁻¹' W) := by
          gcongr; exact (setLIntegral_mono' hWm (fun x _ ↦ hpoint x)).trans (by simp)
  have hfin_diff : ∀ p ∈ P, volume (W \ (fun y ↦ y - p) ⁻¹' W) ≠ ⊤ := fun p _ ↦
    ne_top_of_le_ne_top hWtop (measure_mono Set.sdiff_subset)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hWtop, ENNReal.sum_ne_top.mpr hfin_diff⟩) henn
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hWtop)
      (ENNReal.sum_ne_top.mpr hfin_diff),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum hfin_diff] at hreal

private lemma upperDensity_mul_card_le_indepNum_aux
    {ι : Type*} (f : Filter ι) [Filter.NeBot f] (g : ι → ℝ) (hg : Filter.Tendsto g f Filter.atTop)
    (W : ℝ → Set (EuclideanSpace ℝ (Fin 2))) (hWm : ∀ r, MeasurableSet (W r))
    (hWtop : ∀ r, volume (W r) ≠ ⊤) (hWpos : ∀ r > 0, 0 < (volume (W r)).toReal)
    (hWbd : ∀ r > 0, ∀ p : EuclideanSpace ℝ (Fin 2),
      (volume (W r \ (fun y ↦ y - p) ⁻¹' W r)).toReal / (volume (W r)).toReal ≤ 2 * ‖p‖ / r)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : NullMeasurableSet A volume)
    (hAfree : IsUnitDistFree A) {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : P.Nonempty) :
    Filter.limsup (fun t ↦ (volume (A ∩ W (g t))).toReal / (volume (W (g t))).toReal) f *
      (P.card : ℝ) ≤ ((unitDistSubgraph P).indepNum : ℝ) := by
  obtain ⟨B, hBA, hBm, hBae⟩ := hA.exists_measurable_subset_ae_eq
  rw [limsup_windowRatio_congr_ae f g W hBae.symm]
  have hBfree : IsUnitDistFree B := hAfree.mono hBA
  have hPpos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
  let C : ℝ := 2 * (∑ p ∈ P, ‖p‖) / P.card
  have hev_ratio : ∀ᶠ t in f, (volume (B ∩ W (g t))).toReal / (volume (W (g t))).toReal ≤
      ((unitDistSubgraph P).indepNum : ℝ) / P.card + C / g t := by
    filter_upwards [hg (Filter.eventually_gt_atTop 0)] with t ht
    have hvol_pos := hWpos (g t) ht
    have hdiv := div_le_div_of_nonneg_right
      (larman_rogers_fixed_window hBm (hWm (g t)) (hWtop (g t)) hBfree P) hvol_pos.le
    rw [add_div, mul_div_assoc, mul_div_assoc, div_self hvol_pos.ne', mul_one] at hdiv
    have hsum : (∑ p ∈ P, (volume (W (g t) \ (fun y ↦ y - p) ⁻¹' W (g t))).toReal) /
          (volume (W (g t))).toReal ≤ (2 * ∑ p ∈ P, ‖p‖) / g t := by
      rw [Finset.sum_div]
      calc ∑ p ∈ P, (volume (W (g t) \ (fun y ↦ y - p) ⁻¹' W (g t))).toReal /
              (volume (W (g t))).toReal
          ≤ ∑ p ∈ P, (2 * ‖p‖ / g t) := Finset.sum_le_sum fun p _ ↦ hWbd (g t) ht p
        _ = (2 * ∑ p ∈ P, ‖p‖) / g t := by rw [← Finset.sum_div, ← Finset.mul_sum]
    have h1 : (P.card : ℝ) * ((volume (B ∩ W (g t))).toReal / (volume (W (g t))).toReal) ≤
        ((unitDistSubgraph P).indepNum : ℝ) + (2 * ∑ p ∈ P, ‖p‖) / g t := by linarith
    calc (volume (B ∩ W (g t))).toReal / (volume (W (g t))).toReal
        ≤ (((unitDistSubgraph P).indepNum : ℝ) + (2 * ∑ p ∈ P, ‖p‖) / g t) / P.card :=
          (le_div_iff₀' hPpos).mpr h1
      _ = ((unitDistSubgraph P).indepNum : ℝ) / P.card + C / g t := by simp only [C]; ring
  have hlimsup_le : Filter.limsup (fun t ↦ (volume (B ∩ W (g t))).toReal /
      (volume (W (g t))).toReal) f ≤ ((unitDistSubgraph P).indepNum : ℝ) / P.card := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have htend : Filter.Tendsto (fun t ↦ C / g t) f (nhds 0) :=
      (tendsto_const_nhds.div_atTop Filter.tendsto_id).comp hg
    refine Filter.limsup_le_of_le (isCoboundedUnder_windowRatio f g W B) ?_
    filter_upwards [hev_ratio, htend (gt_mem_nhds hε)] with t ht1 ht2
    change C / g t < ε at ht2; linarith
  exact (le_div_iff₀ hPpos).mp hlimsup_le

/-- **Larman–Rogers inequality** (real-radius open balls): for every Lebesgue null-measurable
unit-distance-free set `A` and nonempty finite `P ⊆ ℝ²`, `upperDensityBallReal A * |P| ≤ α(P)`. -/
theorem upperDensityBallReal_mul_card_le_indepNum
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : NullMeasurableSet A volume)
    (hAfree : IsUnitDistFree A) {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : P.Nonempty) :
    upperDensityBallReal A * (P.card : ℝ) ≤ ((unitDistSubgraph P).indepNum : ℝ) :=
  upperDensity_mul_card_le_indepNum_aux Filter.atTop id Filter.tendsto_id planarBall
    measurableSet_planarBall volume_planarBall_ne_top
    (fun r hr ↦ by rw [volume_planarBall_toReal hr.le]; positivity)
    (fun _ hr p ↦ volume_planarBall_sdiff_preimage_le hr p) hA hAfree hP

/-- **Larman–Rogers inequality** (integer-radius open balls): for every Lebesgue null-measurable
unit-distance-free set `A` and nonempty finite `P ⊆ ℝ²`, `upperDensityBallNat A * |P| ≤ α(P)`. -/
theorem upperDensityBallNat_mul_card_le_indepNum
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : NullMeasurableSet A volume)
    (hAfree : IsUnitDistFree A) {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : P.Nonempty) :
    upperDensityBallNat A * (P.card : ℝ) ≤ ((unitDistSubgraph P).indepNum : ℝ) :=
  upperDensity_mul_card_le_indepNum_aux Filter.atTop Nat.cast tendsto_natCast_atTop_atTop planarBall
    measurableSet_planarBall volume_planarBall_ne_top
    (fun r hr ↦ by rw [volume_planarBall_toReal hr.le]; positivity)
    (fun _ hr p ↦ volume_planarBall_sdiff_preimage_le hr p) hA hAfree hP

/-- **Larman–Rogers inequality** (real-side closed squares): for every Lebesgue null-measurable
unit-distance-free set `A` and nonempty finite `P ⊆ ℝ²`,
`upperDensitySquareReal A * |P| ≤ α(P)`. -/
theorem upperDensitySquareReal_mul_card_le_indepNum
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : NullMeasurableSet A volume)
    (hAfree : IsUnitDistFree A) {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : P.Nonempty) :
    upperDensitySquareReal A * (P.card : ℝ) ≤ ((unitDistSubgraph P).indepNum : ℝ) :=
  upperDensity_mul_card_le_indepNum_aux Filter.atTop id Filter.tendsto_id planarSquare
    measurableSet_planarSquare volume_planarSquare_ne_top
    (fun r hr ↦ by rw [volume_planarSquare_toReal hr.le]; positivity)
    (fun _ hr p ↦ volume_planarSquare_sdiff_preimage_le hr p) hA hAfree hP

/-- **Larman–Rogers inequality** (integer-side closed squares): for every Lebesgue null-measurable
unit-distance-free set `A` and nonempty finite `P ⊆ ℝ²`,
`upperDensitySquareNat A * |P| ≤ α(P)`. -/
theorem upperDensitySquareNat_mul_card_le_indepNum
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : NullMeasurableSet A volume)
    (hAfree : IsUnitDistFree A) {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : P.Nonempty) :
    upperDensitySquareNat A * (P.card : ℝ) ≤ ((unitDistSubgraph P).indepNum : ℝ) :=
  upperDensity_mul_card_le_indepNum_aux Filter.atTop Nat.cast tendsto_natCast_atTop_atTop
    planarSquare measurableSet_planarSquare volume_planarSquare_ne_top
    (fun r hr ↦ by rw [volume_planarSquare_toReal hr.le]; positivity)
    (fun _ hr p ↦ volume_planarSquare_sdiff_preimage_le hr p) hA hAfree hP

private lemma le_worstFiniteIndepRatio_of_mul_card_le {d : ℝ}
    (h : ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.Nonempty → d * (P.card : ℝ) ≤ ((unitDistSubgraph P).indepNum : ℝ)) :
    d ≤ worstFiniteIndepRatio :=
  le_csInf worstFiniteIndepRatio_set_nonempty (by
    rintro _ ⟨P, hP, rfl⟩; exact (le_div_iff₀ (Nat.cast_pos.mpr hP.card_pos)).mpr (h P hP))

/-- Larman–Rogers bound for `m1BallReal`: `m1BallReal ≤ worstFiniteIndepRatio`. -/
theorem m1BallReal_le_worstFiniteIndepRatio : m1BallReal ≤ worstFiniteIndepRatio :=
  csSup_le (m1_set_nonempty Filter.atTop id planarBall) (by
    rintro _ ⟨A, hA, hAfree, rfl⟩
    exact le_worstFiniteIndepRatio_of_mul_card_le fun _ hP ↦
      upperDensityBallReal_mul_card_le_indepNum hA hAfree hP)

/-- Larman–Rogers bound for `m1BallNat`: `m1BallNat ≤ worstFiniteIndepRatio`. -/
theorem m1BallNat_le_worstFiniteIndepRatio : m1BallNat ≤ worstFiniteIndepRatio :=
  m1BallNat_le_m1BallReal.trans m1BallReal_le_worstFiniteIndepRatio

/-- Larman–Rogers bound for `m1SquareReal`: `m1SquareReal ≤ worstFiniteIndepRatio`. -/
theorem m1SquareReal_le_worstFiniteIndepRatio : m1SquareReal ≤ worstFiniteIndepRatio :=
  csSup_le (m1_set_nonempty Filter.atTop id planarSquare) (by
    rintro _ ⟨A, hA, hAfree, rfl⟩
    exact le_worstFiniteIndepRatio_of_mul_card_le fun _ hP ↦
      upperDensitySquareReal_mul_card_le_indepNum hA hAfree hP)

/-- Larman–Rogers bound for `m1SquareNat`: `m1SquareNat ≤ worstFiniteIndepRatio`. -/
theorem m1SquareNat_le_worstFiniteIndepRatio : m1SquareNat ≤ worstFiniteIndepRatio :=
  m1SquareNat_le_m1SquareReal.trans m1SquareReal_le_worstFiniteIndepRatio

/-- Moser-spindle upper bound `m1BallReal ≤ 2 / 7`. -/
theorem m1BallReal_le_two_sevenths : m1BallReal ≤ 2 / 7 :=
  m1BallReal_le_worstFiniteIndepRatio.trans worstFiniteIndepRatio_le_two_sevenths

/-- Moser-spindle upper bound `m1BallNat ≤ 2 / 7`. -/
theorem m1BallNat_le_two_sevenths : m1BallNat ≤ 2 / 7 :=
  m1BallNat_le_worstFiniteIndepRatio.trans worstFiniteIndepRatio_le_two_sevenths

/-- Moser-spindle upper bound `m1SquareReal ≤ 2 / 7`. -/
theorem m1SquareReal_le_two_sevenths : m1SquareReal ≤ 2 / 7 :=
  m1SquareReal_le_worstFiniteIndepRatio.trans worstFiniteIndepRatio_le_two_sevenths

/-- Moser-spindle upper bound `m1SquareNat ≤ 2 / 7`. -/
theorem m1SquareNat_le_two_sevenths : m1SquareNat ≤ 2 / 7 :=
  m1SquareNat_le_worstFiniteIndepRatio.trans worstFiniteIndepRatio_le_two_sevenths

end LarmanRogers

end EuclideanGeometry
