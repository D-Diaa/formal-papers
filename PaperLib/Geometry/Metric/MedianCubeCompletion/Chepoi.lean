module

public import PaperLib.Geometry.Metric.MedianCubeCompletion.ConverseLocal

/-!
# Chepoi's Theorem: Median Graphs and $\mathrm{CAT}(0)$ Cube Completions

This module completes the proof of **Chepoi's Theorem** (2000), under standard Lean axioms: a
connected simple graph `G` is a median graph if and only if its intrinsic piecewise-Euclidean cube
completion `PaperLib.SimpleGraph.CubeCompletion G` is a $\mathrm{CAT}(0)$ metric space
(`TauCeti.IsCATZeroSpace`).

Combining the forward direction
(`PaperLib.SimpleGraph.IsMedianGraph.isCATZeroSpace_cubeCompletion`), the combinatorial
characterization (`PaperLib.SimpleGraph.isMedianGraph_iff_isCATZero_fourCycleSquareComplex`), and
the local link conditions from `PaperLib.Geometry.Metric.MedianCubeCompletion.ConverseLocal` with
the simple-connectivity contraction proved here, we establish the full three-way equivalence
(`List.TFAE`) between:

1. `PaperLib.SimpleGraph.IsMedianGraph G`,
2. `(PaperLib.SimpleGraph.fourCycleSquareComplex G).IsCATZero`, and
3. `TauCeti.IsCATZeroSpace (PaperLib.SimpleGraph.CubeCompletion G)` (for connected `G`).

## Proof of simple connectivity from $\mathrm{CAT}(0)$

Given a closed edge-loop `w` of length `L` at `v₀` in `fourCycleSquareComplex G`, we contract the
unit-speed edge loop `γ` in `CubeCompletion G` along $\mathrm{CAT}(0)$ geodesics issuing from
`vertex v₀`. Discretizing the geodesic homotopy on an odd-subdivided `N * L × N` grid
(`N = 12 * (L + 1) + 1`), every grid step has length `< 1 / 8`. Rounding each grid point to a
vertex of height `≤ 1 / 2` and using hypercube-interval invariance along short cube chains places
all four boundary paths of every grid square inside a single induced cube, where closed loops
contract via `PaperLib.SquareComplex.cubeSquareComplex`. Telescoping row-by-row contracts `w` to
`[]`.

## Main results

- `PaperLib.SimpleGraph.isSimplyConnected_fourCycleSquareComplex_of_isCATZeroSpace_cubeCompletion`:
  simple connectivity of the $4$-cycle square complex from $\mathrm{CAT}(0)$ cube completion.
- `PaperLib.SimpleGraph.isCATZero_fourCycleSquareComplex_of_isCATZeroSpace_cubeCompletion`: converse
  geometric Chepoi theorem.
- `PaperLib.SimpleGraph.isMedianGraph_iff_isCATZeroSpace_cubeCompletion`: full bidirectional Chepoi
  theorem.
- `PaperLib.SimpleGraph.isMedianGraph_tfae`: three-way equivalence of median graphs,
  $\mathrm{CAT}(0)$ $4$-cycle square complexes, and $\mathrm{CAT}(0)$ cube completions.
- Positive and sharpness counterexample witnesses:
  `PaperLib.SimpleGraph.isCATZeroSpace_cubeCompletion_cubeSquareComplex` ($Q_n$),
  `PaperLib.SimpleGraph.not_isCATZeroSpace_cubeCompletion_completeGraph_three` ($K_3$),
  `PaperLib.SimpleGraph.not_isCATZeroSpace_cubeCompletion_cycleSix` ($C_6$),
  `PaperLib.SimpleGraph.not_isCATZeroSpace_cubeCompletion_k23` ($K_{2,3}$), and
  `PaperLib.SimpleGraph.not_isCATZeroSpace_cubeCompletion_cornerCubeThree` (punctured $Q_3$).

## References

- V. Chepoi, *Graphs of Some CAT(0) Complexes*, Adv. Appl. Math. 24 (2000), 125–179.
- H.-J. Bandelt and V. Chepoi, *Metric graph theory and geometry: a survey*, Contemp. Math. 453
  (2008), 49–86.
- M. Sageev, *Ends of Group Pairs and Non-Positively Curved Cube Complexes*, Proc. London Math.
  Soc. (3) 71 (1995), 585–617.
- F. Haglund and D. T. Wise, *Special Cube Complexes*, Geom. Funct. Anal. 17 (2007), 1551–1620.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, AMS, 2001.
-/

public section

open Set
open scoped BigOperators
open PaperLib (SquareComplex)

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. $\mathrm{CAT}(0)$ Geodesic Contraction and Hypercube Intervals -/

section SimpleConnectivity

universe u

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- In a $\mathrm{CAT}(0)$ space, geodesic segments issuing from a common basepoint diverge at most
linearly: `dist (γ₁ t) (γ₂ t) ≤ t * dist y₁ y₂` for `t ∈ [0, 1]`. -/
private lemma geodesic_dist_le_of_isCATZeroSpace {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsCATZeroSpace X] {γ₁ γ₂ : ℝ → X} {x y₁ y₂ : X}
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y₁)
    (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Dist.dist (γ₁ t) (γ₂ t) ≤ t * Dist.dist y₁ y₂ := by
  have h1 := hγ₂.dist_sq_le (γ₁ t) ht
  have h2 := hγ₁.dist_sq_le y₂ ht
  have hs1 : Dist.dist (γ₁ t) x = t * Dist.dist x y₁ := by
    rw [_root_.dist_comm]; exact hγ₁.dist_source_apply ht
  rw [hs1] at h1
  rw [_root_.dist_comm y₂ x, _root_.dist_comm y₂ y₁, _root_.dist_comm y₂ (γ₁ t)] at h2
  have hsq : Dist.dist (γ₁ t) (γ₂ t) ^ 2 ≤ (t * Dist.dist y₁ y₂) ^ 2 := by
    nlinarith [ht.1, ht.2, sq_nonneg (Dist.dist x y₁), sq_nonneg (Dist.dist x y₂)]
  have hnn : 0 ≤ t * Dist.dist y₁ y₂ := mul_nonneg ht.1 dist_nonneg
  nlinarith [dist_nonneg (x := γ₁ t) (y := γ₂ t)]

/-- Any two paths between `u` and `v` in `fourCycleSquareComplex G` whose edge endpoints all lie in
a single induced cube `Set.range φ` are homotopic. -/
private lemma homotopic_of_paths_in_cube {n : ℕ} {φ : (Fin n → Bool) ↪ V}
    (hφ : IsInducedCube G φ) {u v : V} {p q : List (FourCycleEdge G)}
    (hp : (fourCycleSquareComplex G).IsPath u p v)
    (hq : (fourCycleSquareComplex G).IsPath u q v)
    (hp_in : ∀ e ∈ p, e.src ∈ Set.range φ ∧ e.dst ∈ Set.range φ)
    (hq_in : ∀ e ∈ q, e.src ∈ Set.range φ ∧ e.dst ∈ Set.range φ) :
    (fourCycleSquareComplex G).Homotopic u v p q := by
  let X := fourCycleSquareComplex G
  let Q := SquareComplex.cubeSquareComplex n
  have hflip_eq : ∀ (a : Fin n → Bool) (i : Fin n),
      SquareComplex.flipBit a i = PaperLib.CubicalComplex.flipCoord a i :=
    fun a i ↦ funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; rw [SquareComplex.flipBit_self, PaperLib.CubicalComplex.flipCoord_self]
      · rw [SquareComplex.flipBit_apply_ne _ hji, PaperLib.CubicalComplex.flipCoord_ne _ hji]
  let mapEdge : SquareComplex.CubeEdge n Set.univ → FourCycleEdge G :=
    fun e ↦ ⟨φ e.src, φ (SquareComplex.flipBit e.src e.dir),
      (hφ _ _).2 ⟨e.dir, hflip_eq _ _⟩⟩
  have hmap_src : ∀ e, X.src (mapEdge e) = φ (Q.src e).1 := fun _ ↦ rfl
  have hmap_opp : ∀ e, mapEdge (Q.opp e) = X.opp (mapEdge e) := fun ⟨a, i, _, _⟩ ↦ by
    apply FourCycleEdge.ext
    · rfl
    · change φ (SquareComplex.flipBit (SquareComplex.flipBit a i) i) = φ a
      rw [SquareComplex.flipBit_flipBit]
  have hmap_path : ∀ {a b : {x : Fin n → Bool // x ∈ Set.univ}} {w},
      Q.IsPath a w b → X.IsPath (φ a.1) (w.map mapEdge) (φ b.1) := by
    intro a b w hw; induction w generalizing a with
    | nil => exact congrArg (fun x : {y : Fin n → Bool // y ∈ Set.univ} ↦ φ x.1) hw
    | cons e t ih => exact ⟨by rw [hmap_src, hw.1], ih hw.2⟩
  have hmap_sq : ∀ {e₁ e₂ e₃ e₄}, Q.isSquare e₁ e₂ e₃ e₄ →
      X.isSquare (mapEdge e₁) (mapEdge e₂) (mapEdge e₃) (mapEdge e₄) := by
    intro e₁ e₂ e₃ e₄ hsq
    have hEmb := Q.isEmbeddedSquares_iff_diag_ne.1 (SquareComplex.isCATZero_cubeSquareComplex n).2
    have hdiag := hEmb hsq
    have hdiag2 := hEmb (Q.isSquare_rot hsq)
    let f : {y : Fin n → Bool // y ∈ Set.univ} → V := fun x ↦ φ x.1
    refine ⟨congrArg f (Q.isSquare_tgt_one hsq),
      congrArg f (Q.isSquare_tgt_two hsq),
      congrArg f (Q.isSquare_tgt_three hsq),
      congrArg f (Q.isSquare_tgt_four hsq),
      fun heq ↦ hdiag (Subtype.ext (φ.injective heq)),
      fun heq ↦ hdiag2 (Subtype.ext (φ.injective heq))⟩
  have hmap_hom : ∀ {a b w₁ w₂}, Q.Homotopic a b w₁ w₂ →
      X.Homotopic (φ a.1) (φ b.1) (w₁.map mapEdge) (w₂.map mapEdge) := by
    intro a b w₁ w₂ h; induction h with
    | refl => exact .refl _
    | tail _ hstep ih =>
      refine ih.trans (.single ?_)
      cases hstep with
      | squareFlip hpath hflip =>
        cases hflip with
        | flip p' s' hsq =>
          refine .squareFlip (hmap_path hpath) ?_
          simpa only [List.map_append, List.map_cons, hmap_opp] using
            SquareComplex.SquareFlipStep.flip (X := X) (p'.map mapEdge) (s'.map mapEdge)
              (hmap_sq hsq)
      | backtrack hb =>
        cases hb with
        | insert hp' hs' he =>
          refine .backtrack ?_
          simpa only [List.map_append, List.map_cons, hmap_opp] using
            SquareComplex.BacktrackStep.insert (X := X) (hmap_path hp') (hmap_path hs')
              (by rw [hmap_src, he])
        | delete hp' hs' he =>
          refine .backtrack ?_
          simpa only [List.map_append, List.map_cons, hmap_opp] using
            SquareComplex.BacktrackStep.delete (X := X) (hmap_path hp') (hmap_path hs')
              (by rw [hmap_src, he])
  have hlift : ∀ (w : List (FourCycleEdge G)) (x y : V),
      X.IsPath x w y → (∀ e ∈ w, e.src ∈ Set.range φ ∧ e.dst ∈ Set.range φ) →
      ∀ (ax ay : Fin n → Bool), φ ax = x → φ ay = y →
      ∃ w' : List (SquareComplex.CubeEdge n Set.univ),
        Q.IsPath ⟨ax, trivial⟩ w' ⟨ay, trivial⟩ ∧ w'.map mapEdge = w := by
    intro w; induction w with
    | nil =>
      intro x y hw _ ax ay hax hay
      exact ⟨[], Subtype.ext (φ.injective (hax.trans (hw.trans hay.symm))), rfl⟩
    | cons e t ih =>
      intro x y hw hin ax ay hax hay
      have hsrc : φ ax = e.src := hax.trans hw.1.symm
      obtain ⟨az, haz⟩ := (hin e List.mem_cons_self).2
      obtain ⟨i, hi⟩ := (hφ ax az).1 (hsrc.symm ▸ haz.symm ▸ e.adj)
      let e' : SquareComplex.CubeEdge n Set.univ := ⟨ax, i, trivial, trivial⟩
      have hme : mapEdge e' = e := FourCycleEdge.ext hsrc (by
        change φ (SquareComplex.flipBit ax i) = e.dst
        rw [hflip_eq, ← hi, haz])
      obtain ⟨t', ht', hmt⟩ := ih e.dst y hw.2
        (fun f hf ↦ hin f (List.mem_cons_of_mem _ hf)) az ay haz hay
      have hstep_path : Q.IsPath ⟨ax, trivial⟩ (e' :: t') ⟨ay, trivial⟩ := by
        refine ⟨rfl, ?_⟩
        change Q.IsPath ⟨SquareComplex.flipBit ax i, trivial⟩ t' ⟨ay, trivial⟩
        have hfl : SquareComplex.flipBit ax i = az := (hflip_eq ax i).trans hi.symm
        exact hfl ▸ ht'
      exact ⟨e' :: t', hstep_path, by simp only [List.map_cons, hme, hmt]⟩
  have hloop_nil : ∀ (w : List (FourCycleEdge G)) (x : V),
      X.IsPath x w x → (∀ e ∈ w, e.src ∈ Set.range φ ∧ e.dst ∈ Set.range φ) →
      X.Homotopic x x w [] := by
    intro w x hw hin
    cases w with
    | nil => exact .refl _
    | cons e t =>
      obtain ⟨ax, hax⟩ := (hin e List.mem_cons_self).1
      have hx : φ ax = x := hax.trans hw.1
      obtain ⟨w', hw', hmw⟩ := hlift (e :: t) x x hw hin ax ax hx hx
      have hsc := (SquareComplex.isCATZero_cubeSquareComplex n).1.2 ⟨ax, trivial⟩ w' hw'
      have hpush := hmap_hom hsc
      rw [hx, hmw] at hpush
      exact hpush
  have hq_rev_in : ∀ e ∈ X.reversePath q,
      e.src ∈ Set.range φ ∧ e.dst ∈ Set.range φ := by
    intro e he
    rw [SquareComplex.reversePath_def, List.mem_map] at he
    obtain ⟨f, hf, rfl⟩ := he
    rw [List.mem_reverse] at hf
    exact ⟨(hq_in f hf).2, (hq_in f hf).1⟩
  have hpr_in : ∀ e ∈ p ++ X.reversePath q,
      e.src ∈ Set.range φ ∧ e.dst ∈ Set.range φ := by
    intro e he
    rcases List.mem_append.1 he with h1 | h2
    · exact hp_in e h1
    · exact hq_rev_in e h2
  have hnil : X.Homotopic u u (p ++ X.reversePath q) [] :=
    hloop_nil (p ++ X.reversePath q) u (hp.append hq.reverse) hpr_in
  have h1 : X.Homotopic u v ((p ++ X.reversePath q) ++ q) ([] ++ q) := hnil.append_right hq
  have h2 : X.Homotopic u v (p ++ (X.reversePath q ++ q)) (p ++ []) :=
    (SquareComplex.Homotopic.reversePath_append_nil hq).append_left hp
  rw [List.append_assoc, List.nil_append] at h1
  rw [List.append_nil] at h2
  exact h2.symm.trans h1

private def hammingCard {n : ℕ} (a b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ a i ≠ b i).card

private lemma eq_of_hammingCard_eq_zero {n : ℕ} {a b : Fin n → Bool}
    (h : hammingCard a b = 0) : a = b := funext fun i ↦ by
  by_contra hne
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ a j ≠ b j) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩
  have := Finset.card_pos.2 ⟨i, hmem⟩
  change (Finset.univ.filter fun j : Fin n ↦ a j ≠ b j).card = 0 at h
  omega

private lemma hammingCard_flipCoord_of_ne {n : ℕ} {a b : Fin n → Bool} {i : Fin n}
    (hne : a i ≠ b i) :
    hammingCard (PaperLib.CubicalComplex.flipCoord a i) b + 1 = hammingCard a b := by
  have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ a j ≠ b j) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩
  have heq : (Finset.univ.filter fun j : Fin n ↦ PaperLib.CubicalComplex.flipCoord a i j ≠ b j) =
      (Finset.univ.filter fun j : Fin n ↦ a j ≠ b j).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hji : j = i
    · subst hji; rw [PaperLib.CubicalComplex.flipCoord_self]
      cases ha : a j <;> cases hb : b j <;> simp [ha, hb] at hne ⊢
    · rw [PaperLib.CubicalComplex.flipCoord_ne _ hji]; simp [hji]
  have hpos : 0 < (Finset.univ.filter fun j : Fin n ↦ a j ≠ b j).card :=
    Finset.card_pos.2 ⟨i, hi⟩
  change (Finset.univ.filter fun j : Fin n ↦
      PaperLib.CubicalComplex.flipCoord a i j ≠ b j).card + 1 =
    (Finset.univ.filter fun j : Fin n ↦ a j ≠ b j).card
  rw [heq, Finset.card_erase_of_mem hi]; omega

private lemma induce_reachable_of_isInducedCube {n : ℕ} {φ : (Fin n → Bool) ↪ V}
    (hφ : IsInducedCube G φ) (a b : Fin n → Bool) :
    (G.induce (Set.range φ)).Reachable ⟨φ a, a, rfl⟩ ⟨φ b, b, rfl⟩ := by
  have hind : ∀ k : ℕ, ∀ x y : Fin n → Bool, hammingCard x y = k →
      (G.induce (Set.range φ)).Reachable ⟨φ x, x, rfl⟩ ⟨φ y, y, rfl⟩ := by
    intro k; induction k with
    | zero =>
      intro x y hk
      rw [eq_of_hammingCard_eq_zero hk]
    | succ k ih =>
      intro x y hk
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < hammingCard x y)
      have hne : x i ≠ y i := (Finset.mem_filter.1 hi).2
      have hc' : hammingCard (PaperLib.CubicalComplex.flipCoord x i) y = k := by
        have := hammingCard_flipCoord_of_ne hne; omega
      have hadj : (G.induce (Set.range φ)).Adj ⟨φ x, x, rfl⟩
          ⟨φ (PaperLib.CubicalComplex.flipCoord x i), _, rfl⟩ := (hφ x _).2 ⟨i, rfl⟩
      exact hadj.reachable.trans (ih _ y hc')
  exact hind _ a b rfl

private def cubeInterval {n : ℕ} (φ : (Fin n → Bool) ↪ V) (u w : V) : Set V :=
  { v : V | ∃ a b c : Fin n → Bool, φ a = u ∧ φ b = w ∧ φ c = v ∧
    ∀ i, a i = b i → c i = a i }

private lemma hammingCard_eq_induceDist {n : ℕ} {φ : (Fin n → Bool) ↪ V}
    (hφ : IsInducedCube G φ) (a b : Fin n → Bool) :
    (G.induce (Set.range φ)).dist ⟨φ a, a, rfl⟩ ⟨φ b, b, rfl⟩ = hammingCard a b := by
  let H := G.induce (Set.range φ)
  have hle : H.dist ⟨φ a, a, rfl⟩ ⟨φ b, b, rfl⟩ ≤ hammingCard a b := by
    have hind : ∀ k : ℕ, ∀ x y : Fin n → Bool, hammingCard x y = k →
        H.dist ⟨φ x, x, rfl⟩ ⟨φ y, y, rfl⟩ ≤ k := by
      intro k; induction k with
      | zero =>
        intro x y hk; rw [eq_of_hammingCard_eq_zero hk, _root_.SimpleGraph.dist_self]
      | succ k ih =>
        intro x y hk
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < hammingCard x y)
        have hne : x i ≠ y i := (Finset.mem_filter.1 hi).2
        let x' := PaperLib.CubicalComplex.flipCoord x i
        have hcard : hammingCard x' y = k := by
          have hfl := hammingCard_flipCoord_of_ne (a := x) (b := y) hne
          change hammingCard x' y + 1 = hammingCard x y at hfl; omega
        have hadj : H.Adj ⟨φ x, x, rfl⟩ ⟨φ x', x', rfl⟩ := (hφ x x').2 ⟨i, rfl⟩
        obtain ⟨pw, hpw⟩ :=
          (induce_reachable_of_isInducedCube hφ x' y).exists_walk_length_eq_dist
        have hle' : H.dist ⟨φ x, x, rfl⟩ ⟨φ y, y, rfl⟩ ≤
            1 + H.dist ⟨φ x', x', rfl⟩ ⟨φ y, y, rfl⟩ := by
          have h1 := _root_.SimpleGraph.dist_le (_root_.SimpleGraph.Walk.cons hadj pw)
          change pw.length = H.dist ⟨φ x', x', rfl⟩ ⟨φ y, y, rfl⟩ at hpw
          simp only [_root_.SimpleGraph.Walk.length_cons, hpw] at h1; omega
        have h2 := ih x' y hcard
        omega
    exact hind _ a b rfl
  have hge : hammingCard a b ≤ H.dist ⟨φ a, a, rfl⟩ ⟨φ b, b, rfl⟩ := by
    obtain ⟨p, hp⟩ := (induce_reachable_of_isInducedCube hφ a b).exists_walk_length_eq_dist
    rw [← hp]
    have hwb : ∀ {u₁ u₂ : Set.range φ} (w : H.Walk u₁ u₂) (x y : Fin n → Bool),
        φ x = u₁.1 → φ y = u₂.1 → hammingCard x y ≤ w.length := by
      intro u₁ u₂ w; induction w with
      | nil =>
        intro x y hx hy
        rw [φ.injective (hx.trans hy.symm)]; simp [hammingCard]
      | @cons u₁ u₂ u₃ hadj w' ih =>
        intro x y hx hy
        obtain ⟨z, hz⟩ := u₂.2
        obtain ⟨i, hi⟩ := (hφ x z).1 (hx.symm ▸ hz.symm ▸ hadj)
        have hrest := ih z y hz hy
        have hsub : (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j) ⊆
            insert i (Finset.univ.filter fun j : Fin n ↦ z j ≠ y j) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
          by_cases hji : j = i
          · exact Or.inl hji
          · refine Or.inr ?_; rw [hi, PaperLib.CubicalComplex.flipCoord_ne _ hji]; exact hj
        have hcard_le := (Finset.card_le_card hsub).trans
          (Finset.card_insert_le i (Finset.univ.filter fun j : Fin n ↦ z j ≠ y j))
        change hammingCard x y ≤ hammingCard z y + 1 at hcard_le
        simp only [_root_.SimpleGraph.Walk.length_cons]
        omega
    exact hwb p a b rfl rfl
  exact le_antisymm hle hge

private lemma mem_cubeInterval_iff_induceDist {n : ℕ} {φ : (Fin n → Bool) ↪ V}
    (hφ : IsInducedCube G φ) {u w : V}
    (hu : u ∈ Set.range φ) (hw : w ∈ Set.range φ) {v : V} :
    v ∈ cubeInterval φ u w ↔
      ∃ hv : v ∈ Set.range φ,
        (G.induce (Set.range φ)).dist ⟨u, hu⟩ ⟨v, hv⟩ +
          (G.induce (Set.range φ)).dist ⟨v, hv⟩ ⟨w, hw⟩ =
          (G.induce (Set.range φ)).dist ⟨u, hu⟩ ⟨w, hw⟩ := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hw
  constructor
  · rintro ⟨a', b', c, ha', hb', rfl, hc⟩
    have ha_eq : a' = a := φ.injective ha'; subst a'
    have hb_eq : b' = b := φ.injective hb'; subst b'
    refine ⟨⟨c, rfl⟩, ?_⟩
    rw [hammingCard_eq_induceDist hφ a c, hammingCard_eq_induceDist hφ c b,
      hammingCard_eq_induceDist hφ a b]
    simp only [hammingCard, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hci := hc i
    cases ha : a i <;> cases hb : b i <;> cases hcv : c i <;> simp [ha, hb, hcv] at hci ⊢
  · rintro ⟨⟨c, rfl⟩, hdist⟩
    rw [hammingCard_eq_induceDist hφ a c, hammingCard_eq_induceDist hφ c b,
      hammingCard_eq_induceDist hφ a b] at hdist
    refine ⟨a, b, c, rfl, rfl, rfl, fun i hab ↦ ?_⟩
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (if a j ≠ b j then 1 else 0) ≤
          (if a j ≠ c j then 1 else 0) + (if c j ≠ b j then 1 else 0) := fun j _ ↦ by
      cases a j <;> cases b j <;> cases c j <;> decide
    have hsum : ∑ j ∈ (Finset.univ : Finset (Fin n)), (if a j ≠ b j then 1 else 0) =
        ∑ j ∈ (Finset.univ : Finset (Fin n)),
          ((if a j ≠ c j then 1 else 0) + (if c j ≠ b j then 1 else 0)) := by
      simp only [Finset.sum_add_distrib, ← Finset.card_filter]
      exact hdist.symm
    have hi := (Finset.sum_eq_sum_iff_of_le hle).1 hsum i (Finset.mem_univ i)
    cases ha : a i <;> cases hb : b i <;> cases hcv : c i <;> simp [ha, hb, hcv] at hab hi ⊢

private lemma cubeInterval_face_eq {n m : ℕ} {φ : (Fin n → Bool) ↪ V}
    {ψ : (Fin m → Bool) ↪ V} (hφ : IsInducedCube G φ) (hψ : IsInducedCube G ψ)
    {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) {z : CubeCompletion G}
    (hz : z.weight = cubePoint φ t) (hsupp : Set.range ψ = z.supp)
    {u w : V} (hu : u ∈ z.supp) (hw : w ∈ z.supp) :
    cubeInterval ψ u w = cubeInterval φ u w := by
  have hsub : z.supp ⊆ Set.range φ := fun v hv ↦ by
    by_contra hn
    rw [CubeCompletion.mem_supp_iff, hz, cubePoint_apply_of_not_mem _ _ hn] at hv
    exact lt_irrefl 0 hv
  have hface_mem : ∀ a : Fin n → Bool, φ a ∈ z.supp ↔
      ∀ i : Fin n, (t i = 0 → a i = false) ∧ (t i = 1 → a i = true) := fun a ↦ by
    rw [CubeCompletion.mem_supp_iff, hz, cubePoint_apply_eq, cubeProdWeight_pos_iff ht]
  obtain ⟨a, ha⟩ := hsub hu
  obtain ⟨b, hb⟩ := hsub hw
  have ha_f := (hface_mem a).1 (ha.symm ▸ hu)
  have hb_f := (hface_mem b).1 (hb.symm ▸ hw)
  have hint_sub : cubeInterval φ u w ⊆ z.supp := by
    rintro v ⟨a', b', c, ha', hb', rfl, hc⟩
    obtain rfl : a' = a := φ.injective (ha'.trans ha.symm)
    obtain rfl : b' = b := φ.injective (hb'.trans hb.symm)
    refine (hface_mem c).2 fun i ↦ ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · have h1' := (ha_f i).1 h0; have h2' := (hb_f i).1 h0
      rw [hc i (h1'.trans h2'.symm), h1']
    · have h1' := (ha_f i).2 h1; have h2' := (hb_f i).2 h1
      rw [hc i (h1'.trans h2'.symm), h1']
  let iso : G.induce (Set.range ψ) ≃g G.induce z.supp :=
    { toFun := fun x ↦ ⟨x.1, hsupp ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hsupp.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hreach_supp : ∀ x y : z.supp, (G.induce z.supp).Reachable x y := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    have hx' : x ∈ Set.range ψ := hsupp.symm ▸ hx
    have hy' : y ∈ Set.range ψ := hsupp.symm ▸ hy
    obtain ⟨b₁, hb₁⟩ := hx'
    obtain ⟨b₂, hb₂⟩ := hy'
    obtain ⟨pw⟩ := induce_reachable_of_isInducedCube hψ b₁ b₂
    exact ⟨(pw.map iso.toHom).copy (Subtype.ext hb₁) (Subtype.ext hb₂)⟩
  have hdist_eq : ∀ x y : z.supp,
      (G.induce z.supp).dist x y =
        (G.induce (Set.range φ)).dist ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨ax, rfl⟩ := hsub hx
    obtain ⟨ay, rfl⟩ := hsub hy
    rw [hammingCard_eq_induceDist hφ ax ay]
    apply le_antisymm
    · have hind : ∀ k : ℕ, ∀ (c₁ c₂ : Fin n → Bool) (hc₁ : φ c₁ ∈ z.supp)
          (hc₂ : φ c₂ ∈ z.supp), hammingCard c₁ c₂ = k →
          (G.induce z.supp).dist ⟨φ c₁, hc₁⟩ ⟨φ c₂, hc₂⟩ ≤ k := by
        intro k; induction k with
        | zero =>
          intro c₁ c₂ hc₁ hc₂ hk
          have heq := eq_of_hammingCard_eq_zero hk; subst heq
          rw [_root_.SimpleGraph.dist_self]
        | succ k ih =>
          intro c₁ c₂ hc₁ hc₂ hk
          obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < hammingCard c₁ c₂)
          have hne : c₁ i ≠ c₂ i := (Finset.mem_filter.1 hi).2
          let c₁' := PaperLib.CubicalComplex.flipCoord c₁ i
          have hc1'_mem : φ c₁' ∈ z.supp := by
            refine (hface_mem c₁').2 fun j ↦ ?_
            by_cases hji : j = i
            · subst hji
              refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
              · exact False.elim (hne (((hface_mem c₁).1 hc₁ j).1 h0 |>.trans
                  (((hface_mem c₂).1 hc₂ j).1 h0).symm))
              · exact False.elim (hne (((hface_mem c₁).1 hc₁ j).2 h1 |>.trans
                  (((hface_mem c₂).1 hc₂ j).2 h1).symm))
            · dsimp only [c₁']; rw [PaperLib.CubicalComplex.flipCoord_ne _ hji]
              exact (hface_mem c₁).1 hc₁ j
          have hcard' : hammingCard c₁' c₂ = k := by
            have hfl := hammingCard_flipCoord_of_ne (a := c₁) (b := c₂) hne
            change hammingCard c₁' c₂ + 1 = hammingCard c₁ c₂ at hfl; omega
          have hadj : (G.induce z.supp).Adj ⟨φ c₁, hc₁⟩ ⟨φ c₁', hc1'_mem⟩ :=
            (hφ c₁ c₁').2 ⟨i, rfl⟩
          obtain ⟨pw, hpw⟩ :=
            (hreach_supp ⟨φ c₁', hc1'_mem⟩ ⟨φ c₂, hc₂⟩).exists_walk_length_eq_dist
          have hle' : (G.induce z.supp).dist ⟨φ c₁, hc₁⟩ ⟨φ c₂, hc₂⟩ ≤
              1 + (G.induce z.supp).dist ⟨φ c₁', hc1'_mem⟩ ⟨φ c₂, hc₂⟩ := by
            have h1 := _root_.SimpleGraph.dist_le (_root_.SimpleGraph.Walk.cons hadj pw)
            simp only [_root_.SimpleGraph.Walk.length_cons, hpw] at h1; omega
          have h2 := ih c₁' c₂ hc1'_mem hc₂ hcard'
          omega
      exact hind _ ax ay hx hy rfl
    · rw [← hammingCard_eq_induceDist hφ ax ay]
      obtain ⟨pw, hpw⟩ :=
        (hreach_supp ⟨φ ax, hx⟩ ⟨φ ay, hy⟩).exists_walk_length_eq_dist
      let inc : G.induce z.supp →g G.induce (Set.range φ) :=
        ⟨fun v ↦ ⟨v.1, hsub v.2⟩, fun h ↦ h⟩
      calc (G.induce (Set.range φ)).dist ⟨φ ax, ax, rfl⟩ ⟨φ ay, ay, rfl⟩
          ≤ (pw.map inc).length := _root_.SimpleGraph.dist_le (pw.map inc)
        _ = pw.length := _root_.SimpleGraph.Walk.length_map _ _
        _ = (G.induce z.supp).dist ⟨φ ax, hx⟩ ⟨φ ay, hy⟩ := hpw
  ext v
  have hu' : u ∈ Set.range ψ := hsupp.symm ▸ hu
  have hw' : w ∈ Set.range ψ := hsupp.symm ▸ hw
  rw [mem_cubeInterval_iff_induceDist hψ hu' hw',
    mem_cubeInterval_iff_induceDist hφ (hsub hu) (hsub hw)]
  have hiso_dist : ∀ (x y : Set.range ψ),
      (G.induce (Set.range ψ)).dist x y = (G.induce z.supp).dist (iso x) (iso y) := by
    intro x y; apply le_antisymm
    · obtain ⟨pw, hpw⟩ := (hreach_supp (iso x) (iso y)).exists_walk_length_eq_dist
      calc (G.induce (Set.range ψ)).dist x y
          ≤ (pw.map iso.symm.toHom).length := _root_.SimpleGraph.dist_le (pw.map iso.symm.toHom)
        _ = pw.length := _root_.SimpleGraph.Walk.length_map _ _
        _ = _ := hpw
    · obtain ⟨b₁, hb₁⟩ := x.2; obtain ⟨b₂, hb₂⟩ := y.2
      have hr : (G.induce (Set.range ψ)).Reachable x y := by
        obtain ⟨pw⟩ := induce_reachable_of_isInducedCube hψ b₁ b₂
        exact ⟨pw.copy (Subtype.ext hb₁) (Subtype.ext hb₂)⟩
      obtain ⟨pw, hpw⟩ := hr.exists_walk_length_eq_dist
      calc (G.induce z.supp).dist (iso x) (iso y)
          ≤ (pw.map iso.toHom).length := _root_.SimpleGraph.dist_le (pw.map iso.toHom)
        _ = pw.length := _root_.SimpleGraph.Walk.length_map _ _
        _ = _ := hpw
  constructor
  · rintro ⟨hv, hdeq⟩
    have hvz : v ∈ z.supp := hsupp ▸ hv
    refine ⟨hsub hvz, ?_⟩
    have hd1 : (G.induce (Set.range ψ)).dist ⟨u, hu'⟩ ⟨v, hv⟩ =
        (G.induce (Set.range φ)).dist ⟨u, hsub hu⟩ ⟨v, hsub hvz⟩ :=
      (hiso_dist ⟨u, hu'⟩ ⟨v, hv⟩).trans (hdist_eq ⟨u, hu⟩ ⟨v, hvz⟩)
    have hd2 : (G.induce (Set.range ψ)).dist ⟨v, hv⟩ ⟨w, hw'⟩ =
        (G.induce (Set.range φ)).dist ⟨v, hsub hvz⟩ ⟨w, hsub hw⟩ :=
      (hiso_dist ⟨v, hv⟩ ⟨w, hw'⟩).trans (hdist_eq ⟨v, hvz⟩ ⟨w, hw⟩)
    have hd3 : (G.induce (Set.range ψ)).dist ⟨u, hu'⟩ ⟨w, hw'⟩ =
        (G.induce (Set.range φ)).dist ⟨u, hsub hu⟩ ⟨w, hsub hw⟩ :=
      (hiso_dist ⟨u, hu'⟩ ⟨w, hw'⟩).trans (hdist_eq ⟨u, hu⟩ ⟨w, hw⟩)
    omega
  · rintro ⟨hvφ, hdeq⟩
    have hvz : v ∈ z.supp := hint_sub
      ((mem_cubeInterval_iff_induceDist hφ (hsub hu) (hsub hw)).2 ⟨hvφ, hdeq⟩)
    have hv' : v ∈ Set.range ψ := hsupp.symm ▸ hvz
    refine ⟨hv', ?_⟩
    have hd1 : (G.induce (Set.range ψ)).dist ⟨u, hu'⟩ ⟨v, hv'⟩ =
        (G.induce (Set.range φ)).dist ⟨u, hsub hu⟩ ⟨v, hsub hvz⟩ :=
      (hiso_dist ⟨u, hu'⟩ ⟨v, hv'⟩).trans (hdist_eq ⟨u, hu⟩ ⟨v, hvz⟩)
    have hd2 : (G.induce (Set.range ψ)).dist ⟨v, hv'⟩ ⟨w, hw'⟩ =
        (G.induce (Set.range φ)).dist ⟨v, hsub hvz⟩ ⟨w, hsub hw⟩ :=
      (hiso_dist ⟨v, hv'⟩ ⟨w, hw'⟩).trans (hdist_eq ⟨v, hvz⟩ ⟨w, hw⟩)
    have hd3 : (G.induce (Set.range ψ)).dist ⟨u, hu'⟩ ⟨w, hw'⟩ =
        (G.induce (Set.range φ)).dist ⟨u, hsub hu⟩ ⟨w, hsub hw⟩ :=
      (hiso_dist ⟨u, hu'⟩ ⟨w, hw'⟩).trans (hdist_eq ⟨u, hu⟩ ⟨w, hw⟩)
    omega

private noncomputable def suppInterval (p : CubeCompletion G) (u w : V) : Set V :=
  let h := CubeCompletion.exists_minimal_cube p
  cubeInterval h.choose_spec.choose u w

private lemma suppInterval_subset_supp (p : CubeCompletion G) {u w : V} :
    suppInterval p u w ⊆ p.supp := by
  intro v hv
  let h := CubeCompletion.exists_minimal_cube p
  obtain ⟨_, _, c, _, _, rfl, _⟩ := hv
  have hspec := h.choose_spec.choose_spec.choose_spec
  have hmem : h.choose_spec.choose c ∈ Set.range h.choose_spec.choose := ⟨c, rfl⟩
  exact Eq.mp (congrArg (fun S ↦ h.choose_spec.choose c ∈ S) hspec.2.2.2) hmem

private lemma suppInterval_eq_of_hasChain {p q : CubeCompletion G} {L : ℝ} {u w : V}
    (hc : CubeCompletion.HasChain p q L)
    (hvu : CubeCompletion.vertexHeight u p + L < 1)
    (hvw : CubeCompletion.vertexHeight w p + L < 1) :
    suppInterval p u w = suppInterval q u w := by
  induction hc with
  | refl _ => rfl
  | @cons a b c r L' hst hc' ih =>
    have hr0 : 0 ≤ r := CubeCompletion.cubeStep_nonneg hst
    have hL'0 : 0 ≤ L' := hc'.nonneg
    have hu_a : u ∈ a.supp := CubeCompletion.vertexHeight_lt_one_iff.1 (by linarith)
    have hw_a : w ∈ a.supp := CubeCompletion.vertexHeight_lt_one_iff.1 (by linarith)
    have hbu := CubeCompletion.abs_vertexHeight_sub_le_of_cubeStep u hst
    have hbw := CubeCompletion.abs_vertexHeight_sub_le_of_cubeStep w hst
    have hvu_b : CubeCompletion.vertexHeight u b + L' < 1 := by linarith [(abs_le.1 hbu).1]
    have hvw_b : CubeCompletion.vertexHeight w b + L' < 1 := by linarith [(abs_le.1 hbw).1]
    have hu_b : u ∈ b.supp := CubeCompletion.vertexHeight_lt_one_iff.1 (by linarith)
    have hw_b : w ∈ b.supp := CubeCompletion.vertexHeight_lt_one_iff.1 (by linarith)
    obtain ⟨n, φ, ta, tb, hφ, hta, htb, ha, hb, _⟩ := hst
    have ha_eq : suppInterval a u w = cubeInterval φ u w := by
      let hm := CubeCompletion.exists_minimal_cube a
      exact cubeInterval_face_eq hφ hm.choose_spec.choose_spec.choose_spec.1 hta ha
        hm.choose_spec.choose_spec.choose_spec.2.2.2 hu_a hw_a
    have hb_eq : suppInterval b u w = cubeInterval φ u w := by
      let hm := CubeCompletion.exists_minimal_cube b
      exact cubeInterval_face_eq hφ hm.choose_spec.choose_spec.choose_spec.1 htb hb
        hm.choose_spec.choose_spec.choose_spec.2.2.2 hu_b hw_b
    exact (ha_eq.trans hb_eq.symm).trans (ih hvu_b hvw_b)

private noncomputable def roundPt (p : CubeCompletion G) : V :=
  let h := CubeCompletion.exists_minimal_cube p
  let φ := h.choose_spec.choose
  let t := h.choose_spec.choose_spec.choose
  φ (fun i ↦ decide ((1 / 2 : ℝ) ≤ t i))

private lemma roundPt_mem_supp (p : CubeCompletion G) : roundPt p ∈ p.supp := by
  let h := CubeCompletion.exists_minimal_cube p
  have hspec := h.choose_spec.choose_spec.choose_spec
  rw [← hspec.2.2.2]
  exact ⟨_, rfl⟩

private lemma vertexHeight_roundPt_le (p : CubeCompletion G) :
    CubeCompletion.vertexHeight (roundPt p) p ≤ 1 / 2 := by
  let h := CubeCompletion.exists_minimal_cube p
  let t := h.choose_spec.choose_spec.choose
  have hspec := h.choose_spec.choose_spec.choose_spec
  have ht_Icc : ∀ i, t i ∈ Icc (0 : ℝ) 1 :=
    fun i ↦ ⟨(hspec.2.1 i).1.le, (hspec.2.1 i).2.le⟩
  have hvh := CubeCompletion.vertexHeight_eq_finset_sup hspec.1 ht_Icc hspec.2.2.1
    (fun i ↦ decide ((1 / 2 : ℝ) ≤ t i))
  change CubeCompletion.vertexHeight (roundPt p) p = _ at hvh
  rw [hvh, Finset.fold_max_le]
  refine ⟨by norm_num, fun i _ ↦ ?_⟩
  simp only [CubeCompletion.relCoord_def]
  by_cases hi : (1 / 2 : ℝ) ≤ t i
  · simp only [decide_eq_true hi, ↓reduceIte]; linarith
  · simp only [decide_eq_false_iff_not.2 hi, Bool.false_eq_true, ↓reduceIte]; linarith

private lemma roundPt_vertex (v : V) : roundPt (CubeCompletion.vertex (G := G) v) = v := by
  have hm := roundPt_mem_supp (CubeCompletion.vertex (G := G) v)
  rw [CubeCompletion.mem_supp_iff] at hm
  by_contra hne
  rw [CubeCompletion.vertex_weight_of_ne (Ne.symm hne)] at hm
  exact lt_irrefl 0 hm

private lemma roundPt_edgePt_of_lt {u v : V} (hadj : G.Adj u v) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hlt : t < 1 / 2) :
    roundPt (CubeCompletion.edgePt hadj t ht) = u := by
  have hm := roundPt_mem_supp (CubeCompletion.edgePt hadj t ht)
  have hmem_range : roundPt (CubeCompletion.edgePt hadj t ht) ∈
      Set.range (CubeCompletion.edgeEmb hadj) := by
    by_contra hn
    rw [CubeCompletion.mem_supp_iff] at hm
    change 0 < cubePoint (CubeCompletion.edgeEmb hadj) (fun _ ↦ t) _ at hm
    rw [cubePoint_apply_of_not_mem _ _ hn] at hm
    exact lt_irrefl 0 hm
  obtain ⟨a, ha⟩ := hmem_range
  rw [CubeCompletion.edgeEmb_apply] at ha
  cases ha0 : a 0
  · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at ha; exact ha.symm
  · simp only [ha0, ↓reduceIte] at ha
    have hvh := vertexHeight_roundPt_le (CubeCompletion.edgePt hadj t ht)
    rw [← ha, CubeCompletion.vertexHeight_edgePt_tgt hadj ht] at hvh
    linarith

private lemma roundPt_edgePt_of_gt {u v : V} (hadj : G.Adj u v) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hgt : 1 / 2 < t) :
    roundPt (CubeCompletion.edgePt hadj t ht) = v := by
  have hm := roundPt_mem_supp (CubeCompletion.edgePt hadj t ht)
  have hmem_range : roundPt (CubeCompletion.edgePt hadj t ht) ∈
      Set.range (CubeCompletion.edgeEmb hadj) := by
    by_contra hn
    rw [CubeCompletion.mem_supp_iff] at hm
    change 0 < cubePoint (CubeCompletion.edgeEmb hadj) (fun _ ↦ t) _ at hm
    rw [cubePoint_apply_of_not_mem _ _ hn] at hm
    exact lt_irrefl 0 hm
  obtain ⟨a, ha⟩ := hmem_range
  rw [CubeCompletion.edgeEmb_apply] at ha
  cases ha0 : a 0
  · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at ha
    have hvh := vertexHeight_roundPt_le (CubeCompletion.edgePt hadj t ht)
    rw [← ha, CubeCompletion.vertexHeight_edgePt hadj ht] at hvh
    linarith
  · simp only [ha0, ↓reduceIte] at ha; exact ha.symm

private lemma exists_path_in_cubeInterval {n : ℕ} {φ : (Fin n → Bool) ↪ V}
    (hφ : IsInducedCube G φ) {u w : V} (hu : u ∈ Set.range φ) (hw : w ∈ Set.range φ) :
    ∃ π : List (FourCycleEdge G), (fourCycleSquareComplex G).IsPath u π w ∧
      ∀ e ∈ π, e.src ∈ cubeInterval φ u w ∧ e.dst ∈ cubeInterval φ u w := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hw
  have hind : ∀ k : ℕ, ∀ x y : Fin n → Bool, hammingCard x y = k →
      ∃ π : List (FourCycleEdge G), (fourCycleSquareComplex G).IsPath (φ x) π (φ y) ∧
        ∀ e ∈ π, e.src ∈ cubeInterval φ (φ x) (φ y) ∧
          e.dst ∈ cubeInterval φ (φ x) (φ y) := by
    intro k; induction k with
    | zero =>
      intro x y hk
      rw [eq_of_hammingCard_eq_zero hk]
      exact ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    | succ k ih =>
      intro x y hk
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < hammingCard x y)
      have hne : x i ≠ y i := (Finset.mem_filter.1 hi).2
      let x' := PaperLib.CubicalComplex.flipCoord x i
      have hcard' : hammingCard x' y = k := by
        have hfl := hammingCard_flipCoord_of_ne (a := x) (b := y) hne
        change hammingCard x' y + 1 = hammingCard x y at hfl; omega
      obtain ⟨π', hpath', hin'⟩ := ih x' y hcard'
      let e₀ : FourCycleEdge G := ⟨φ x, φ x', (hφ x x').2 ⟨i, rfl⟩⟩
      have hsub : cubeInterval φ (φ x') (φ y) ⊆ cubeInterval φ (φ x) (φ y) := by
        rintro v ⟨a', b', c, ha', hb', rfl, hc⟩
        have ha_eq : a' = x' := φ.injective ha'; subst a'
        have hb_eq : b' = y := φ.injective hb'; subst b'
        refine ⟨x, y, c, rfl, rfl, rfl, fun j hxy ↦ ?_⟩
        have hji : j ≠ i := fun h ↦ hne (h ▸ hxy)
        have hx'j : x' j = y j := by
          dsimp only [x']; rw [PaperLib.CubicalComplex.flipCoord_ne _ hji]; exact hxy
        rw [hc j hx'j]; dsimp only [x']; rw [PaperLib.CubicalComplex.flipCoord_ne _ hji]
      refine ⟨e₀ :: π', ⟨rfl, hpath'⟩, fun e he ↦ ?_⟩
      rcases List.mem_cons.1 he with rfl | ht
      · exact ⟨⟨x, y, x, rfl, rfl, rfl, fun _ _ ↦ rfl⟩,
          ⟨x, y, x', rfl, rfl, rfl, fun j hxy ↦
            PaperLib.CubicalComplex.flipCoord_ne x (fun h ↦ hne (h ▸ hxy))⟩⟩
      · exact ⟨hsub (hin' e ht).1, hsub (hin' e ht).2⟩
  exact hind _ a b rfl

private noncomputable def gridPath (hconn : G.Connected) (p q : CubeCompletion G)
    (hpq : CubeCompletion.chainDist p q < 1 / 8) : List (FourCycleEdge G) :=
  @dite _ (roundPt p = roundPt q) (Classical.propDecidable _) (fun _ ↦ []) fun _ ↦
    @dite _ (G.Adj (roundPt p) (roundPt q)) (Classical.propDecidable _)
      (fun hadj ↦ [⟨roundPt p, roundPt q, hadj⟩]) fun _ ↦
      let h := CubeCompletion.exists_minimal_cube p
      have hspec := h.choose_spec.choose_spec.choose_spec
      have hu : roundPt p ∈ Set.range h.choose_spec.choose :=
        hspec.2.2.2.symm ▸ roundPt_mem_supp p
      have hw : roundPt q ∈ Set.range h.choose_spec.choose := by
        rw [hspec.2.2.2, ← CubeCompletion.vertexHeight_lt_one_iff]
        have h1 := CubeCompletion.abs_vertexHeight_sub_le_chainDist hconn (roundPt q) q p
        have h2 := vertexHeight_roundPt_le q
        rw [CubeCompletion.chainDist_comm] at h1
        linarith [(abs_le.1 h1).1]
      (exists_path_in_cubeInterval hspec.1 hu hw).choose

private lemma gridPath_spec (hconn : G.Connected) {p q : CubeCompletion G}
    (hpq : CubeCompletion.chainDist p q < 1 / 8) :
    (fourCycleSquareComplex G).IsPath (roundPt p) (gridPath hconn p q hpq) (roundPt q) ∧
      ∀ e ∈ gridPath hconn p q hpq,
        e.src ∈ suppInterval p (roundPt p) (roundPt q) ∧
          e.dst ∈ suppInterval p (roundPt p) (roundPt q) := by
  unfold gridPath
  split_ifs with hEq hadj
  · exact ⟨hEq, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  · let h := CubeCompletion.exists_minimal_cube p
    have hspec := h.choose_spec.choose_spec.choose_spec
    obtain ⟨a, ha⟩ : roundPt p ∈ Set.range h.choose_spec.choose :=
      hspec.2.2.2.symm ▸ roundPt_mem_supp p
    have hq_mem : roundPt q ∈ p.supp := by
      rw [← CubeCompletion.vertexHeight_lt_one_iff]
      have h1 := CubeCompletion.abs_vertexHeight_sub_le_chainDist hconn (roundPt q) q p
      have h2 := vertexHeight_roundPt_le q
      rw [CubeCompletion.chainDist_comm] at hpq
      linarith [(abs_le.1 h1).1]
    obtain ⟨b, hb⟩ : roundPt q ∈ Set.range h.choose_spec.choose := hspec.2.2.2.symm ▸ hq_mem
    refine ⟨⟨rfl, rfl⟩, fun e he ↦ ?_⟩
    rw [List.mem_singleton] at he; subst he
    exact ⟨⟨a, b, a, ha, hb, ha, fun _ _ ↦ rfl⟩,
      ⟨a, b, b, ha, hb, hb, fun _ hab ↦ hab.symm⟩⟩
  · let h := CubeCompletion.exists_minimal_cube p
    have hspec := h.choose_spec.choose_spec.choose_spec
    have hu : roundPt p ∈ Set.range h.choose_spec.choose :=
      hspec.2.2.2.symm ▸ roundPt_mem_supp p
    have hw : roundPt q ∈ Set.range h.choose_spec.choose := by
      rw [hspec.2.2.2, ← CubeCompletion.vertexHeight_lt_one_iff]
      have h1 := CubeCompletion.abs_vertexHeight_sub_le_chainDist hconn (roundPt q) q p
      have h2 := vertexHeight_roundPt_le q
      rw [CubeCompletion.chainDist_comm] at hpq
      linarith [(abs_le.1 h1).1]
    exact (exists_path_in_cubeInterval hspec.1 hu hw).choose_spec

/-- If `CubeCompletion G` is $\mathrm{CAT}(0)$ (for connected `G`), then `fourCycleSquareComplex G`
is simply connected (`SquareComplex.IsSimplyConnected`). -/
theorem isSimplyConnected_fourCycleSquareComplex_of_isCATZeroSpace_cubeCompletion
    (hconn : G.Connected)
    (hcat : let _ : MetricSpace (CubeCompletion G) := cubeCompletionMetricSpace hconn
      TauCeti.IsCATZeroSpace (CubeCompletion G)) :
    (fourCycleSquareComplex G).IsSimplyConnected := by
  let _ : MetricSpace (CubeCompletion G) := cubeCompletionMetricSpace hconn
  have : TauCeti.IsCATZeroSpace (CubeCompletion G) := hcat
  let X := fourCycleSquareComplex G
  obtain ⟨v₀⟩ := hconn.nonempty
  refine SquareComplex.isSimplyConnected_of_connected_basepoint
    (by simpa only [oneSkeleton_fourCycleSquareComplex] using hconn) v₀ fun w hw ↦ ?_
  set L := w.length
  by_cases hL0 : L = 0
  · cases w with
    | nil => exact .refl _
    | cons _ _ => simp [L] at hL0
  set N : ℕ := 12 * (L + 1) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hget_path : ∀ (k : ℕ) (hk : k < L),
      (k = 0 → (w[k]).src = v₀) ∧
      (∀ (hk1 : k + 1 < L), (w[k]).dst = (w[k + 1]).src) ∧
      (k + 1 = L → (w[k]).dst = v₀) := by
    have haux : ∀ (u : V) (l : List (FourCycleEdge G)), X.IsPath u l v₀ →
        ∀ (k : ℕ) (hk : k < l.length),
          (k = 0 → (l[k]).src = u) ∧
          (∀ (hk1 : k + 1 < l.length), (l[k]).dst = (l[k + 1]).src) ∧
          (k + 1 = l.length → (l[k]).dst = v₀) := by
      intro u l; induction l generalizing u with
      | nil => intro _ k hk; simp at hk
      | cons e t ih =>
        intro hp k hk
        cases k with
        | zero =>
          refine ⟨fun _ ↦ hp.1, fun hk1 ↦ ?_, fun hlen ↦ ?_⟩
          · cases t with
            | nil => simp at hk1
            | cons e' t' => exact hp.2.1.symm
          · cases t with
            | nil => exact hp.2
            | cons _ _ => simp at hlen
        | succ k' =>
          have hk' : k' < t.length := by simp only [List.length_cons] at hk; omega
          have hr := ih e.dst hp.2 k' hk'
          refine ⟨fun h0 ↦ by omega,
            fun hk1 ↦ hr.2.1 (by simp only [List.length_cons] at hk1; omega),
            fun hlen ↦ hr.2.2 (by simp only [List.length_cons] at hlen; omega)⟩
    exact haux v₀ w hw
  let γ : ℕ → CubeCompletion G := fun i ↦
    if hi : i < N * L then
      let k := i / N
      let m := i % N
      have hk : k < L := Nat.div_lt_of_lt_mul (mul_comm N L ▸ hi)
      have hm_lt : m < N := Nat.mod_lt i (by omega)
      CubeCompletion.edgePt (w[k]'hk).adj ((m : ℝ) / (N : ℝ))
        ⟨by positivity, (div_le_one hN_pos).2 (by exact_mod_cast hm_lt.le)⟩
    else CubeCompletion.vertex v₀
  have hγ_zero : γ 0 = CubeCompletion.vertex v₀ := by
    have h0lt : 0 < N * L := Nat.mul_pos (by omega) (by omega)
    simp only [γ, dite_eq_left h0lt, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, zero_div]
    rw [CubeCompletion.edgePt_zero, (hget_path 0 (by omega)).1 rfl]
  have hγ_end : γ (N * L) = CubeCompletion.vertex v₀ := by
    simp only [γ, lt_irrefl, ↓reduceDIte]
  have hγ_step : ∀ i : ℕ, i < N * L →
      Dist.dist (γ i) (γ (i + 1)) ≤ 1 / (N : ℝ) := by
    intro i hi
    have hk : i / N < L := Nat.div_lt_of_lt_mul (mul_comm N L ▸ hi)
    have hm_lt : i % N < N := Nat.mod_lt i (by omega)
    have hle_i : γ i = CubeCompletion.edgePt (w[i / N]'hk).adj (((i % N : ℕ) : ℝ) / (N : ℝ))
        ⟨by positivity, (div_le_one hN_pos).2 (by exact_mod_cast hm_lt.le)⟩ := by
      simp only [γ, dite_eq_left hi]
    by_cases hwrap : i % N + 1 < N
    · have hi1 : i + 1 < N * L := by
        have hdiv := Nat.div_add_mod i N
        have : i / N + 1 ≤ L := hk
        nlinarith
      have hdiv1 : (i + 1) / N = i / N := by
        have h1 : i + 1 = N * (i / N) + (i % N + 1) := by have := Nat.div_add_mod i N; omega
        rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hwrap, add_zero]
      have hmod1 : (i + 1) % N = i % N + 1 := by
        have h1 : i + 1 = N * (i / N) + (i % N + 1) := by have := Nat.div_add_mod i N; omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      have hle_i1 : γ (i + 1) =
          CubeCompletion.edgePt (w[i / N]'hk).adj ((((i % N + 1 : ℕ) : ℝ)) / (N : ℝ))
            ⟨by positivity, (div_le_one hN_pos).2 (by exact_mod_cast hwrap.le)⟩ := by
        simp only [γ, dite_eq_left hi1, hdiv1, hmod1]
      rw [hle_i, hle_i1]
      have hcd := CubeCompletion.chainDist_edgePt_le (w[i / N]'hk).adj
        (t₁ := ((i % N : ℕ) : ℝ) / (N : ℝ))
        (t₂ := (((i % N + 1 : ℕ) : ℝ)) / (N : ℝ))
        ⟨by positivity, (div_le_one hN_pos).2 (by exact_mod_cast hm_lt.le)⟩
        ⟨by positivity, (div_le_one hN_pos).2 (by exact_mod_cast hwrap.le)⟩
      have habs : |((i % N : ℕ) : ℝ) / (N : ℝ) - ((i % N + 1 : ℕ) : ℝ) / (N : ℝ)| =
          1 / (N : ℝ) := by
        have hsub : ((i % N : ℕ) : ℝ) / (N : ℝ) - ((i % N + 1 : ℕ) : ℝ) / (N : ℝ) =
            -(1 / (N : ℝ)) := by push_cast; ring
        rw [hsub, abs_neg, abs_of_pos (one_div_pos.2 hN_pos)]
      exact hcd.trans_eq habs
    · have hmod_eq : i % N + 1 = N := by omega
      have hnext_eq : γ (i + 1) = CubeCompletion.vertex (w[i / N]'hk).dst := by
        by_cases hi1 : i + 1 < N * L
        · have h1 : i + 1 = N * (i / N + 1) := by
            have := Nat.div_add_mod i N; rw [Nat.mul_add, Nat.mul_one]; omega
          have hdiv1 : (i + 1) / N = i / N + 1 := by
            rw [h1, Nat.mul_div_cancel_left _ (by omega)]
          have hmod1 : (i + 1) % N = 0 := by
            rw [h1, Nat.mul_mod_right]
          have hk1 : i / N + 1 < L := Nat.lt_of_mul_lt_mul_left (h1 ▸ hi1)
          simp only [γ, dite_eq_left hi1, hdiv1, hmod1, Nat.cast_zero, zero_div]
          rw [CubeCompletion.edgePt_zero, (hget_path (i / N) hk).2.1 hk1]
        · have hdiv_end : i / N + 1 = L := by
            have h1 : i + 1 = N * (i / N + 1) := by
              have := Nat.div_add_mod i N; rw [Nat.mul_add, Nat.mul_one]; omega
            nlinarith
          simp only [γ, dite_eq_right hi1, (hget_path (i / N) hk).2.2 hdiv_end]
      rw [hle_i, hnext_eq, ← CubeCompletion.edgePt_one (w[i / N]'hk).adj]
      have hcd := CubeCompletion.chainDist_edgePt_le (w[i / N]'hk).adj
        (t₁ := ((i % N : ℕ) : ℝ) / (N : ℝ)) (t₂ := 1)
        ⟨by positivity, (div_le_one hN_pos).2 (by exact_mod_cast hm_lt.le)⟩
        (right_mem_Icc.2 zero_le_one)
      have habs : |((i % N : ℕ) : ℝ) / (N : ℝ) - 1| = 1 / (N : ℝ) := by
        have hcast : ((i % N : ℕ) : ℝ) = (N : ℝ) - 1 := by
          have : ((i % N + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hmod_eq
          push_cast at this; linarith
        rw [hcast, sub_div, div_self hN_pos.ne', sub_sub_cancel_left, abs_neg,
          abs_of_pos (one_div_pos.2 hN_pos)]
      exact hcd.trans_eq habs
  have hγ_bound : ∀ i : ℕ, i ≤ N * L →
      Dist.dist (CubeCompletion.vertex (G := G) v₀) (γ i) ≤ L := by
    have hstep_sum : ∀ i : ℕ, i ≤ N * L →
        Dist.dist (CubeCompletion.vertex (G := G) v₀) (γ i) ≤ (i : ℝ) / (N : ℝ) := by
      intro i; induction i with
      | zero => intro _; rw [hγ_zero, _root_.dist_self]; simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hγ_step i (by omega)
        have htr := _root_.dist_triangle (CubeCompletion.vertex (G := G) v₀) (γ i) (γ (i + 1))
        push_cast; rw [add_div]; linarith
    intro i hi
    exact (hstep_sum i hi).trans ((div_le_iff₀ hN_pos).2 (by
      have hmul : i ≤ L * N := by rwa [mul_comm]
      exact_mod_cast hmul))
  let geo : ℕ → ℝ → CubeCompletion G := fun i ↦
    (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment
      (CubeCompletion.vertex (G := G) v₀) (γ i)).choose
  have hgeo : ∀ i,
      TauCeti.IsGeodesicSegment (geo i) (CubeCompletion.vertex (G := G) v₀) (γ i) :=
    fun i ↦ (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment _ _).choose_spec
  let H : ℕ → ℕ → CubeCompletion G := fun i j ↦ geo i ((j : ℝ) / (N : ℝ))
  have hH_zero_j : ∀ i, H i 0 = CubeCompletion.vertex v₀ := fun i ↦ by
    simp only [H, Nat.cast_zero, zero_div, (hgeo i).source]
  have hH_N_j : ∀ i, H i N = γ i := fun i ↦ by
    simp only [H, div_self hN_pos.ne', (hgeo i).target]
  have hH_zero_i : ∀ j ≤ N, H 0 j = CubeCompletion.vertex v₀ := fun j hj ↦ by
    have ht : (j : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_pos).2 (by exact_mod_cast hj)⟩
    have hd := (hgeo 0).dist_source_apply ht
    rw [hγ_zero, _root_.dist_self, mul_zero] at hd
    exact (dist_eq_zero.1 hd).symm
  have hH_end_i : ∀ j ≤ N, H (N * L) j = CubeCompletion.vertex v₀ := fun j hj ↦ by
    have ht : (j : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_pos).2 (by exact_mod_cast hj)⟩
    have hd := (hgeo (N * L)).dist_source_apply ht
    rw [hγ_end, _root_.dist_self, mul_zero] at hd
    exact (dist_eq_zero.1 hd).symm
  have hhoriz : ∀ i j, i < N * L → j ≤ N →
      CubeCompletion.chainDist (H i j) (H (i + 1) j) < 1 / 8 := by
    intro i j hi hj
    have ht : (j : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_pos).2 (by exact_mod_cast hj)⟩
    have h1 := geodesic_dist_le_of_isCATZeroSpace (hgeo i) (hgeo (i + 1)) ht
    have h2 := hγ_step i hi
    have h3 : (j : ℝ) / (N : ℝ) * Dist.dist (γ i) (γ (i + 1)) ≤ 1 * (1 / (N : ℝ)) :=
      mul_le_mul ht.2 h2 dist_nonneg zero_le_one
    have h4 : 1 / (N : ℝ) < 1 / 8 := by
      have hN8 : (8 : ℝ) < (N : ℝ) := by
        have : 8 < N := by omega
        exact_mod_cast this
      exact one_div_lt_one_div_of_lt (by norm_num) hN8
    exact lt_of_le_of_lt (h1.trans h3) (by linarith)
  have hvert : ∀ i j, i ≤ N * L → j < N →
      CubeCompletion.chainDist (H i j) (H i (j + 1)) < 1 / 8 := by
    intro i j hi hj
    have ht1 : (j : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_pos).2 (by exact_mod_cast hj.le)⟩
    have ht2 : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_pos).2 (by exact_mod_cast hj)⟩
    have hd := (hgeo i).dist_eq ((j : ℝ) / (N : ℝ)) ht1 (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ht2
    have hdiff : |(j : ℝ) / (N : ℝ) - ((j + 1 : ℕ) : ℝ) / (N : ℝ)| = 1 / (N : ℝ) := by
      have hsub : (j : ℝ) / (N : ℝ) - ((j + 1 : ℕ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by
        push_cast; ring
      rw [hsub, abs_neg, abs_of_pos (one_div_pos.2 hN_pos)]
    change Dist.dist (H i j) (H i (j + 1)) < 1 / 8
    rw [hd, hdiff]
    have hbd := hγ_bound i hi
    have hN12 : (8 : ℝ) * (L : ℝ) < (N : ℝ) := by
      have : 8 * L < N := by omega
      exact_mod_cast this
    calc 1 / (N : ℝ) * Dist.dist (CubeCompletion.vertex (G := G) v₀) (γ i)
        ≤ 1 / (N : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (L : ℝ) / (N : ℝ) := by ring
      _ < 1 / 8 := by rw [div_lt_div_iff₀ hN_pos (by norm_num)]; linarith
  have hsquare : ∀ i j (hi : i < N * L) (hj : j < N),
      X.Homotopic (roundPt (H i j)) (roundPt (H (i + 1) (j + 1)))
        (gridPath hconn (H i j) (H (i + 1) j) (hhoriz i j hi hj.le) ++
          gridPath hconn (H (i + 1) j) (H (i + 1) (j + 1)) (hvert (i + 1) j hi hj))
        (gridPath hconn (H i j) (H i (j + 1)) (hvert i j hi.le hj) ++
          gridPath hconn (H i (j + 1)) (H (i + 1) (j + 1)) (hhoriz i (j + 1) hi hj)) := by
    intro i j hi hj
    let p₀₀ := H i j; let p₁₀ := H (i + 1) j
    let p₀₁ := H i (j + 1); let p₁₁ := H (i + 1) (j + 1)
    let hm := CubeCompletion.exists_minimal_cube p₀₀
    have hspec := hm.choose_spec.choose_spec.choose_spec
    have hbot := gridPath_spec hconn (hhoriz i j hi hj.le)
    have hrgt := gridPath_spec hconn (hvert (i + 1) j hi hj)
    have hlft := gridPath_spec hconn (hvert i j hi.le hj)
    have htop := gridPath_spec hconn (hhoriz i (j + 1) hi hj)
    have hsub_rgt : suppInterval p₁₀ (roundPt p₁₀) (roundPt p₁₁) ⊆ p₀₀.supp := by
      have hd := hhoriz i j hi hj.le
      have hne_ch : {L | CubeCompletion.HasChain p₀₀ p₁₀ L}.Nonempty :=
        CubeCompletion.exists_hasChain_of_connected hconn p₀₀ p₁₀
      obtain ⟨L₀, hch, hL₀⟩ := exists_lt_of_csInf_lt hne_ch hd
      have hvh1 : CubeCompletion.vertexHeight (roundPt p₁₀) p₀₀ + L₀ < 1 := by
        have h1 :=
          CubeCompletion.abs_vertexHeight_sub_le_chainDist hconn (roundPt p₁₀) p₁₀ p₀₀
        have h2 := vertexHeight_roundPt_le p₁₀
        rw [CubeCompletion.chainDist_comm] at hd
        linarith [(abs_le.1 h1).1]
      have hvh2 : CubeCompletion.vertexHeight (roundPt p₁₁) p₀₀ + L₀ < 1 := by
        have h1 :=
          CubeCompletion.abs_vertexHeight_sub_le_chainDist hconn (roundPt p₁₁) p₁₁ p₀₀
        have h2 := vertexHeight_roundPt_le p₁₁
        have htr := CubeCompletion.chainDist_triangle hconn p₀₀ p₁₀ p₁₁
        have hv1 := hvert (i + 1) j hi hj
        rw [CubeCompletion.chainDist_comm p₁₁ p₀₀] at h1
        linarith [(abs_le.1 h1).1]
      rw [← suppInterval_eq_of_hasChain hch hvh1 hvh2]
      exact suppInterval_subset_supp p₀₀
    have hsub_top : suppInterval p₀₁ (roundPt p₀₁) (roundPt p₁₁) ⊆ p₀₀.supp := by
      have hd := hvert i j hi.le hj
      have hne_ch : {L | CubeCompletion.HasChain p₀₀ p₀₁ L}.Nonempty :=
        CubeCompletion.exists_hasChain_of_connected hconn p₀₀ p₀₁
      obtain ⟨L₀, hch, hL₀⟩ := exists_lt_of_csInf_lt hne_ch hd
      have hvh1 : CubeCompletion.vertexHeight (roundPt p₀₁) p₀₀ + L₀ < 1 := by
        have h1 :=
          CubeCompletion.abs_vertexHeight_sub_le_chainDist hconn (roundPt p₀₁) p₀₁ p₀₀
        have h2 := vertexHeight_roundPt_le p₀₁
        rw [CubeCompletion.chainDist_comm] at hd
        linarith [(abs_le.1 h1).1]
      have hvh2 : CubeCompletion.vertexHeight (roundPt p₁₁) p₀₀ + L₀ < 1 := by
        have h1 :=
          CubeCompletion.abs_vertexHeight_sub_le_chainDist hconn (roundPt p₁₁) p₁₁ p₀₀
        have h2 := vertexHeight_roundPt_le p₁₁
        have htr := CubeCompletion.chainDist_triangle hconn p₀₀ p₀₁ p₁₁
        have hh1 := hhoriz i (j + 1) hi hj
        rw [CubeCompletion.chainDist_comm p₁₁ p₀₀] at h1
        linarith [(abs_le.1 h1).1]
      rw [← suppInterval_eq_of_hasChain hch hvh1 hvh2]
      exact suppInterval_subset_supp p₀₀
    refine homotopic_of_paths_in_cube hspec.1 (hbot.1.append hrgt.1) (hlft.1.append htop.1)
      (fun e he ↦ ?_) (fun e he ↦ ?_)
    · rw [hspec.2.2.2]
      rcases List.mem_append.1 he with h1 | h2
      · exact ⟨suppInterval_subset_supp p₀₀ (hbot.2 e h1).1,
          suppInterval_subset_supp p₀₀ (hbot.2 e h1).2⟩
      · exact ⟨hsub_rgt (hrgt.2 e h2).1, hsub_rgt (hrgt.2 e h2).2⟩
    · rw [hspec.2.2.2]
      rcases List.mem_append.1 he with h1 | h2
      · exact ⟨suppInterval_subset_supp p₀₀ (hlft.2 e h1).1,
          suppInterval_subset_supp p₀₀ (hlft.2 e h1).2⟩
      · exact ⟨hsub_top (htop.2 e h2).1, hsub_top (htop.2 e h2).2⟩
  let rowPref : ∀ (j : ℕ), j ≤ N → ∀ (k : ℕ), k ≤ N * L → List (FourCycleEdge G) :=
    fun j hj k hk ↦
      Nat.rec (motive := fun m ↦ m ≤ N * L → List (FourCycleEdge G))
        (fun _ ↦ [])
        (fun m ih hm ↦ ih (Nat.le_of_succ_le hm) ++
          gridPath hconn (H m j) (H (m + 1) j) (hhoriz m j hm hj))
        k hk
  have hrowPref_path : ∀ j hj k hk,
      X.IsPath (roundPt (H 0 j)) (rowPref j hj k hk) (roundPt (H k j)) := by
    intro j hj k; induction k with
    | zero => intro _; exact rfl
    | succ k ih =>
      intro hk
      exact (ih (Nat.le_of_succ_le hk)).append (gridPath_spec hconn (hhoriz k j hk hj)).1
  have hrow_step : ∀ j (hj : j < N) k (hk : k ≤ N * L),
      X.Homotopic (roundPt (H 0 j)) (roundPt (H k (j + 1)))
        (rowPref j hj.le k hk ++ gridPath hconn (H k j) (H k (j + 1)) (hvert k j hk hj))
        (gridPath hconn (H 0 j) (H 0 (j + 1)) (hvert 0 j (Nat.zero_le _) hj) ++
          rowPref (j + 1) hj k hk) := by
    intro j hj k; induction k with
    | zero =>
      intro _
      change X.Homotopic _ _ ([] ++ _) (_ ++ [])
      rw [List.nil_append, List.append_nil]; exact .refl _
    | succ k ih =>
      intro hk
      have hih := ih (Nat.le_of_succ_le hk)
      have hsq := hsquare k j hk hj
      have h1 : X.Homotopic (roundPt (H 0 j)) (roundPt (H (k + 1) (j + 1)))
          (rowPref j hj.le k (Nat.le_of_succ_le hk) ++
            (gridPath hconn (H k j) (H (k + 1) j) (hhoriz k j hk hj.le) ++
              gridPath hconn (H (k + 1) j) (H (k + 1) (j + 1)) (hvert (k + 1) j hk hj)))
          (rowPref j hj.le k (Nat.le_of_succ_le hk) ++
            (gridPath hconn (H k j) (H k (j + 1)) (hvert k j (Nat.le_of_succ_le hk) hj) ++
              gridPath hconn (H k (j + 1)) (H (k + 1) (j + 1)) (hhoriz k (j + 1) hk hj))) :=
        hsq.append_left (hrowPref_path j hj.le k (Nat.le_of_succ_le hk))
      have h2 : X.Homotopic (roundPt (H 0 j)) (roundPt (H (k + 1) (j + 1)))
          ((rowPref j hj.le k (Nat.le_of_succ_le hk) ++
              gridPath hconn (H k j) (H k (j + 1)) (hvert k j (Nat.le_of_succ_le hk) hj)) ++
            gridPath hconn (H k (j + 1)) (H (k + 1) (j + 1)) (hhoriz k (j + 1) hk hj))
          ((gridPath hconn (H 0 j) (H 0 (j + 1)) (hvert 0 j (Nat.zero_le _) hj) ++
              rowPref (j + 1) hj k (Nat.le_of_succ_le hk)) ++
            gridPath hconn (H k (j + 1)) (H (k + 1) (j + 1)) (hhoriz k (j + 1) hk hj)) :=
        hih.append_right (gridPath_spec hconn (hhoriz k (j + 1) hk hj)).1
      rw [List.append_assoc] at h2
      simpa only [rowPref, List.append_assoc] using h1.trans h2
  have hrow_hom : ∀ j (hj : j ≤ N),
      X.Homotopic v₀ v₀ (rowPref 0 (Nat.zero_le _) (N * L) le_rfl)
        (rowPref j hj (N * L) le_rfl) := by
    intro j; induction j with
    | zero => intro _; exact .refl _
    | succ j ih =>
      intro hj
      have hprev := ih (Nat.le_of_succ_le hj)
      have hst := hrow_step j hj (N * L) le_rfl
      have h0j : roundPt (H 0 j) = v₀ := by
        rw [hH_zero_i j (Nat.le_of_succ_le hj), roundPt_vertex]
      have h0j1 : roundPt (H 0 (j + 1)) = v₀ := by
        rw [hH_zero_i (j + 1) hj, roundPt_vertex]
      have hej : roundPt (H (N * L) j) = v₀ := by
        rw [hH_end_i j (Nat.le_of_succ_le hj), roundPt_vertex]
      have hej1 : roundPt (H (N * L) (j + 1)) = v₀ := by
        rw [hH_end_i (j + 1) hj, roundPt_vertex]
      have hcol0 : gridPath hconn (H 0 j) (H 0 (j + 1)) (hvert 0 j (Nat.zero_le _) hj) = [] := by
        unfold gridPath; rw [dite_eq_left (h0j.trans h0j1.symm)]
      have hcolE : gridPath hconn (H (N * L) j) (H (N * L) (j + 1)) (hvert (N * L) j le_rfl hj) =
          [] := by
        unfold gridPath; rw [dite_eq_left (hej.trans hej1.symm)]
      rw [h0j, hej1, hcol0, hcolE, List.append_nil, List.nil_append] at hst
      exact hprev.trans hst
  have hrow_bot : rowPref 0 (Nat.zero_le _) (N * L) le_rfl = [] := by
    have hall : ∀ k (hk : k ≤ N * L), rowPref 0 (Nat.zero_le _) k hk = [] := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        change rowPref 0 (Nat.zero_le _) k (Nat.le_of_succ_le hk) ++
          gridPath hconn (H k 0) (H (k + 1) 0) (hhoriz k 0 hk (Nat.zero_le _)) = []
        rw [ih (Nat.le_of_succ_le hk), List.nil_append]
        have heq : roundPt (H k 0) = roundPt (H (k + 1) 0) := by rw [hH_zero_j, hH_zero_j]
        unfold gridPath; rw [dite_eq_left heq]
    exact hall (N * L) le_rfl
  have hrow_top : rowPref N le_rfl (N * L) le_rfl = w := by
    have hseg : ∀ k (hk : k ≤ L),
        rowPref N le_rfl (N * k) (Nat.mul_le_mul_left N hk) = w.take k := by
      intro k; induction k with
      | zero => intro _; simp [rowPref]
      | succ k ih =>
        intro hk
        have hstep_m : ∀ m (hm : m ≤ N),
            rowPref N le_rfl (N * k + m) (by nlinarith) =
              w.take k ++ if N < 2 * m then [w[k]'hk] else [] := by
          intro m; induction m with
          | zero =>
            intro _
            have hnot0 : ¬ N < 0 := by omega
            simpa only [Nat.add_zero, mul_zero, hnot0, ↓reduceIte,
              List.append_nil] using ih (Nat.le_of_succ_le hk)
          | succ m ihm =>
            intro hm
            have hprev := ihm (Nat.le_of_succ_le hm)
            have hi_lt : N * k + m < N * L := by nlinarith
            have hdiv : (N * k + m) / N = k := by
              rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm, add_zero]
            have hmod : (N * k + m) % N = m := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
            have hγm : H (N * k + m) N =
                CubeCompletion.edgePt (w[k]'hk).adj ((m : ℝ) / (N : ℝ))
                  ⟨by positivity,
                    (div_le_one hN_pos).2 (by exact_mod_cast (Nat.le_of_succ_le hm))⟩ := by
              rw [hH_N_j]; simp only [γ, dite_eq_left hi_lt, hdiv, hmod]
            have hrm : roundPt (H (N * k + m) N) =
                if 2 * m < N then (w[k]'hk).src else (w[k]'hk).dst := by
              rw [hγm]
              by_cases hlt : 2 * m < N
              · simp only [hlt, ↓reduceIte]
                refine roundPt_edgePt_of_lt (w[k]'hk).adj _ ?_
                rw [div_lt_div_iff₀ hN_pos (by norm_num)]
                have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast hlt
                linarith
              · simp only [hlt, ↓reduceIte]
                refine roundPt_edgePt_of_gt (w[k]'hk).adj _ ?_
                rw [div_lt_div_iff₀ (by norm_num) hN_pos]
                have hgt : N < 2 * m := by omega
                have : (N : ℝ) < (2 * m : ℝ) := by exact_mod_cast hgt
                linarith
            have hrm1 : roundPt (H (N * k + m + 1) N) =
                if 2 * (m + 1) < N then (w[k]'hk).src else (w[k]'hk).dst := by
              by_cases hmlt : m + 1 < N
              · have hi1 : N * k + m + 1 < N * L := by nlinarith
                have hdiv1 : (N * k + m + 1) / N = k := by
                  rw [add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmlt, add_zero]
                have hmod1 : (N * k + m + 1) % N = m + 1 := by
                  rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hmlt]
                have hγm1 : H (N * k + m + 1) N =
                    CubeCompletion.edgePt (w[k]'hk).adj (((m + 1 : ℕ) : ℝ) / (N : ℝ))
                      ⟨by positivity, (div_le_one hN_pos).2 (by exact_mod_cast hmlt.le)⟩ := by
                  rw [hH_N_j]; simp only [γ, dite_eq_left hi1, hdiv1, hmod1]
                rw [hγm1]
                by_cases hlt : 2 * (m + 1) < N
                · simp only [hlt, ↓reduceIte]
                  refine roundPt_edgePt_of_lt (w[k]'hk).adj _ ?_
                  rw [div_lt_div_iff₀ hN_pos (by norm_num)]
                  have : (2 * (m + 1) : ℝ) < (N : ℝ) := by exact_mod_cast hlt
                  push_cast at this ⊢; linarith
                · simp only [hlt, ↓reduceIte]
                  refine roundPt_edgePt_of_gt (w[k]'hk).adj _ ?_
                  rw [div_lt_div_iff₀ (by norm_num) hN_pos]
                  have hgt : N < 2 * (m + 1) := by omega
                  have : (N : ℝ) < (2 * (m + 1) : ℝ) := by exact_mod_cast hgt
                  push_cast at this ⊢; linarith
              · have hnot : ¬ 2 * (m + 1) < N := by omega
                simp only [hnot, ↓reduceIte]
                rw [hH_N_j]
                have hEqIdx : N * k + m + 1 = N * (k + 1) := by
                  rw [Nat.mul_add, Nat.mul_one]; omega
                rw [hEqIdx]
                by_cases hk1 : k + 1 < L
                · have hi1 : N * (k + 1) < N * L := Nat.mul_lt_mul_of_pos_left hk1 (by omega)
                  have hdivk : N * (k + 1) / N = k + 1 := Nat.mul_div_cancel_left (k + 1) (by omega)
                  simp only [γ, dite_eq_left hi1, hdivk, Nat.mul_mod_right,
                    Nat.cast_zero, zero_div]
                  rw [CubeCompletion.edgePt_zero, roundPt_vertex, (hget_path k hk).2.1 hk1]
                · have hk_end : k + 1 = L := by omega
                  rw [hk_end, hγ_end, roundPt_vertex, (hget_path k hk).2.2 hk_end]
            change rowPref N le_rfl (N * k + m) (Nat.le_of_succ_le hi_lt) ++
              gridPath hconn (H (N * k + m) N) (H (N * k + m + 1) N)
                (hhoriz (N * k + m) N hi_lt le_rfl) = _
            rw [hprev]
            by_cases hlt1 : 2 * (m + 1) < N
            · have hlt0 : 2 * m < N := by omega
              have hnot0 : ¬ N < 2 * m := by omega
              have hnot1 : ¬ N < 2 * (m + 1) := by omega
              have hgp : gridPath hconn (H (N * k + m) N) (H (N * k + m + 1) N)
                  (hhoriz (N * k + m) N hi_lt le_rfl) = [] := by
                unfold gridPath
                rw [dite_eq_left (by rw [hrm, hrm1]; simp only [hlt0, hlt1, ↓reduceIte])]
              simp only [hgp, hnot0, hnot1, ↓reduceIte, List.append_nil]
            · by_cases hlt0 : 2 * m < N
              · have hnot0 : ¬ N < 2 * m := by omega
                have hgt1 : N < 2 * (m + 1) := by omega
                have hgp : gridPath hconn (H (N * k + m) N) (H (N * k + m + 1) N)
                    (hhoriz (N * k + m) N hi_lt le_rfl) = [w[k]'hk] := by
                  unfold gridPath
                  have hne_r : roundPt (H (N * k + m) N) ≠ roundPt (H (N * k + m + 1) N) := by
                    rw [hrm, hrm1]; simp only [hlt0, hlt1, ↓reduceIte]; exact (w[k]'hk).adj.ne
                  have hadj_r : G.Adj (roundPt (H (N * k + m) N))
                      (roundPt (H (N * k + m + 1) N)) := by
                    rw [hrm, hrm1]; simp only [hlt0, hlt1, ↓reduceIte]; exact (w[k]'hk).adj
                  rw [dite_eq_right hne_r, dite_eq_left hadj_r]
                  refine congrArg (fun x ↦ [x]) (FourCycleEdge.ext ?_ ?_)
                  · dsimp only; rw [hrm]; simp only [hlt0, ↓reduceIte]
                  · dsimp only; rw [hrm1]; simp only [hlt1, ↓reduceIte]
                simp only [hgp, hnot0, hgt1, ↓reduceIte, List.append_nil]
              · have hgt0 : N < 2 * m := by omega
                have hgt1 : N < 2 * (m + 1) := by omega
                have hgp : gridPath hconn (H (N * k + m) N) (H (N * k + m + 1) N)
                    (hhoriz (N * k + m) N hi_lt le_rfl) = [] := by
                  unfold gridPath
                  rw [dite_eq_left (by rw [hrm, hrm1]; simp only [hlt0, hlt1, ↓reduceIte])]
                simp only [hgp, hgt0, hgt1, ↓reduceIte, List.append_nil]
        have hfinal := hstep_m N le_rfl
        have hgtN : N < 2 * N := by omega
        have hmul : N * k + N = N * (k + 1) := by ring
        have htake : w.take (k + 1) = w.take k ++ [w[k]'hk] := List.take_succ_eq_append_getElem hk
        simp only [hgtN, ↓reduceIte, ← htake] at hfinal
        simpa only [hmul] using hfinal
    simpa only [L, List.take_length] using hseg L le_rfl
  have hmain := hrow_hom N le_rfl
  rw [hrow_bot, hrow_top] at hmain
  exact hmain.symm

end SimpleConnectivity

/-! ### 2. Chepoi's Theorem and Three-Way Equivalence -/

section ChepoiTheorem

universe u

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- **Converse Geometric Chepoi Theorem.** If `G` is a connected simple graph whose intrinsic
piecewise-Euclidean cube completion `CubeCompletion G` is a $\mathrm{CAT}(0)$ metric space, then its
canonical $4$-cycle square complex `fourCycleSquareComplex G` satisfies `SquareComplex.IsCATZero`.
-/
theorem isCATZero_fourCycleSquareComplex_of_isCATZeroSpace_cubeCompletion (hconn : G.Connected)
    (hcat : let _ : MetricSpace (CubeCompletion G) := cubeCompletionMetricSpace hconn
      TauCeti.IsCATZeroSpace (CubeCompletion G)) :
    (fourCycleSquareComplex G).IsCATZero :=
  ⟨isSimplyConnected_fourCycleSquareComplex_of_isCATZeroSpace_cubeCompletion hconn hcat,
    isEmbeddedSquares_fourCycleSquareComplex G,
    noSharedConsecutiveEdges_of_isCATZeroSpace_cubeCompletion hconn hcat,
    threeSquareCyclesSpanCube_of_isCATZeroSpace_cubeCompletion hconn hcat⟩

/-- **Chepoi's Theorem.** A connected simple graph `G` is a median graph if and only if its
intrinsic piecewise-Euclidean cube completion `CubeCompletion G` is a $\mathrm{CAT}(0)$ metric
space. -/
theorem isMedianGraph_iff_isCATZeroSpace_cubeCompletion (hconn : G.Connected) :
    IsMedianGraph G ↔
      (let _ : MetricSpace (CubeCompletion G) := cubeCompletionMetricSpace hconn
      TauCeti.IsCATZeroSpace (CubeCompletion G)) :=
  ⟨fun h ↦ h.isCATZeroSpace_cubeCompletion, fun h ↦
    (isMedianGraph_iff_isCATZero_fourCycleSquareComplex G).2
      (isCATZero_fourCycleSquareComplex_of_isCATZeroSpace_cubeCompletion hconn h)⟩

/-- **Three-way Chepoi equivalence (`List.TFAE`).** For any connected simple graph `G`, the
following are equivalent:
1. `G` is a median graph (`PaperLib.SimpleGraph.IsMedianGraph G`),
2. its canonical $4$-cycle square complex is combinatorially $\mathrm{CAT}(0)$
   (`(fourCycleSquareComplex G).IsCATZero`),
3. its intrinsic cube completion is a $\mathrm{CAT}(0)$ metric space
   (`TauCeti.IsCATZeroSpace (CubeCompletion G)`). -/
theorem isMedianGraph_tfae (hconn : G.Connected) :
    List.TFAE [IsMedianGraph G, (fourCycleSquareComplex G).IsCATZero,
      (let _ : MetricSpace (CubeCompletion G) := cubeCompletionMetricSpace hconn
      TauCeti.IsCATZeroSpace (CubeCompletion G))] := by
  tfae_have 1 ↔ 2 := isMedianGraph_iff_isCATZero_fourCycleSquareComplex G
  tfae_have 1 ↔ 3 := isMedianGraph_iff_isCATZeroSpace_cubeCompletion hconn
  tfae_finish

end ChepoiTheorem

/-! ### 3. Positive and Sharpness Counterexample Witnesses -/

section Witnesses

/-- The $6$-cycle `SquareComplex.cycleSixComplex.oneSkeleton` is connected. -/
lemma connected_cycleSix : SquareComplex.cycleSixComplex.oneSkeleton.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hstep : ∀ k : ℕ, ∀ a : ZMod 6,
      SquareComplex.cycleSixComplex.oneSkeleton.Reachable a (a + k) := by
    intro k; induction k with
    | zero =>
      intro a; simp only [Nat.cast_zero, add_zero]; exact _root_.SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro a
      have hadj : SquareComplex.cycleSixComplex.oneSkeleton.Adj (a + k) (a + k + 1) :=
        ⟨(a + k, true), rfl, rfl⟩
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using (ih a).trans hadj.reachable
  have h := hstep (v - u).val u
  simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using h

/-- The complete bipartite graph $K_{2,3}$ (`SquareComplex.k23SquareComplex.oneSkeleton`) is
connected. -/
lemma connected_k23 : SquareComplex.k23SquareComplex.oneSkeleton.Connected := by
  have ha : ∀ {u v : Fin 5},
      ((u = 0 ∨ u = 2) ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨
      ((v = 0 ∨ v = 2) ∧ (u = 1 ∨ u = 3 ∨ u = 4)) →
      SquareComplex.k23SquareComplex.oneSkeleton.Adj u v :=
    fun {u v} h ↦ ⟨⟨u, v, h⟩, rfl, rfl⟩
  have h0 : ∀ v : Fin 5,
      SquareComplex.k23SquareComplex.oneSkeleton.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact _root_.SimpleGraph.Reachable.refl _
    · exact (ha (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩)).reachable
    · exact (ha (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩)).reachable.trans
        (ha (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)).reachable
    · exact (ha (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)).reachable
    · exact (ha (Or.inl ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩)).reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- Positive witness: the cube completion of the $n$-cube graph `(cubeSquareComplex n).oneSkeleton`
is a $\mathrm{CAT}(0)$ metric space for every `n : ℕ`. -/
theorem isCATZeroSpace_cubeCompletion_cubeSquareComplex (n : ℕ) :
    let _ : MetricSpace (CubeCompletion (SquareComplex.cubeSquareComplex n).oneSkeleton) :=
      cubeCompletionMetricSpace (SquareComplex.isMedianGraph_cubeSquareComplex n).connected
    TauCeti.IsCATZeroSpace (CubeCompletion (SquareComplex.cubeSquareComplex n).oneSkeleton) :=
  (SquareComplex.isMedianGraph_cubeSquareComplex n).isCATZeroSpace_cubeCompletion

/-- Sharpness witness (triangle obstruction): the cube completion of $K_3$ is not $\mathrm{CAT}(0)$.
-/
theorem not_isCATZeroSpace_cubeCompletion_completeGraph_three :
    let _ : MetricSpace (CubeCompletion (_root_.SimpleGraph.completeGraph (Fin 3))) :=
      cubeCompletionMetricSpace _root_.SimpleGraph.connected_top
    ¬ TauCeti.IsCATZeroSpace (CubeCompletion (_root_.SimpleGraph.completeGraph (Fin 3))) :=
  fun h ↦ SquareComplex.not_isMedianGraph_completeGraph_three
    ((isMedianGraph_iff_isCATZeroSpace_cubeCompletion _root_.SimpleGraph.connected_top).2 h)

/-- Sharpness witness (non-simply-connected obstruction): the cube completion of the $6$-cycle
`cycleSixComplex.oneSkeleton` is not $\mathrm{CAT}(0)$. -/
theorem not_isCATZeroSpace_cubeCompletion_cycleSix :
    let _ : MetricSpace (CubeCompletion SquareComplex.cycleSixComplex.oneSkeleton) :=
      cubeCompletionMetricSpace connected_cycleSix
    ¬ TauCeti.IsCATZeroSpace (CubeCompletion SquareComplex.cycleSixComplex.oneSkeleton) :=
  fun h ↦ SquareComplex.not_isMedianGraph_cycleSixComplex
    ((isMedianGraph_iff_isCATZeroSpace_cubeCompletion connected_cycleSix).2 h)

/-- Sharpness witness (shared-consecutive-edges obstruction): the cube completion of $K_{2,3}$
(`k23SquareComplex.oneSkeleton`) is not $\mathrm{CAT}(0)$. -/
theorem not_isCATZeroSpace_cubeCompletion_k23 :
    let _ : MetricSpace (CubeCompletion SquareComplex.k23SquareComplex.oneSkeleton) :=
      cubeCompletionMetricSpace connected_k23
    ¬ TauCeti.IsCATZeroSpace (CubeCompletion SquareComplex.k23SquareComplex.oneSkeleton) :=
  fun h ↦ SquareComplex.not_isMedianGraph_k23SquareComplex
    ((isMedianGraph_iff_isCATZeroSpace_cubeCompletion connected_k23).2 h)

/-- Sharpness witness (non-flag link / missing $3$-cube obstruction): the cube completion of the
punctured $3$-cube `cornerCubeThree.oneSkeleton` is not $\mathrm{CAT}(0)$. -/
theorem not_isCATZeroSpace_cubeCompletion_cornerCubeThree :
    let _ : MetricSpace (CubeCompletion SquareComplex.cornerCubeThree.oneSkeleton) :=
      cubeCompletionMetricSpace
        SquareComplex.not_threeSquareCyclesSpanCube_cornerCubeThree.2.1.1
    ¬ TauCeti.IsCATZeroSpace (CubeCompletion SquareComplex.cornerCubeThree.oneSkeleton) :=
  fun h ↦ SquareComplex.not_isMedianGraph_cornerCubeThree
    ((isMedianGraph_iff_isCATZeroSpace_cubeCompletion
      SquareComplex.not_threeSquareCyclesSpanCube_cornerCubeThree.2.1.1).2 h)

end Witnesses

end PaperLib.SimpleGraph
