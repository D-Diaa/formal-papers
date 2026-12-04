module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Structural
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Open Conjectures on Graph Bootstrap Percolation Running Times

This module formalizes three open conjectures on extremal $H$-bootstrap percolation running times
(`maxBootstrapTime H n`) as `Prop` predicates, together with unconditional base cases and
conditional consequences:

1. **Conjecture predicates**: `SimpleGraph.TreeBootstrapLinearConjecture` (every $t$-vertex tree
   has $M_T(n) \le t - 1$ for sufficiently large $n$),
   `SimpleGraph.TreeBootstrapGrowthConjecture` (every finite graph with $M_H(n) = o(n)$ has
   $M_H(n) = O(1)$ or $M_H(n) = \Theta(\log n)$), and
   `SimpleGraph.TreewidthTwoBootstrapLinearConjecture` (every finite graph of treewidth $\le 2$
   has $M_H(n) = O(n)$).
2. **Unconditional base cases & conditional consequences**: elementary asymptotic
   characterizations (`SimpleGraph.isLittleO_maxBootstrapTime_iff`,
   `SimpleGraph.isBigO_maxBootstrapTime_one_iff`), unconditional proofs for trees on at most $3$
   vertices, stars, and graphs of treewidth $0$, conditional consequences over arbitrary
   `[Finite W]` vertex types, and basic examples separating `treewidth ≤ 2` from `treewidth > 2`.

## Main declarations

- `SimpleGraph.TreeBootstrapLinearConjecture`, `SimpleGraph.treeBootstrapLinearConjecture_def`,
  `SimpleGraph.treeBootstrapLinearConjecture_iff`
- `SimpleGraph.TreeBootstrapGrowthConjecture`, `SimpleGraph.treeBootstrapGrowthConjecture_def`,
  `SimpleGraph.treeBootstrapGrowthConjecture_iff`
- `SimpleGraph.TreewidthTwoBootstrapLinearConjecture`,
  `SimpleGraph.treewidthTwoBootstrapLinearConjecture_def`,
  `SimpleGraph.treewidthTwoBootstrapLinearConjecture_iff`
- `SimpleGraph.isBigO_maxBootstrapTime_one_of_bounded`,
  `SimpleGraph.isLittleO_maxBootstrapTime_of_bounded`,
  `SimpleGraph.isBigO_maxBootstrapTime_id_of_bounded`,
  `SimpleGraph.isLittleO_maxBootstrapTime_iff`, `SimpleGraph.isBigO_maxBootstrapTime_one_iff`
- `SimpleGraph.isTree_fin_two_eq_starGraph`, `SimpleGraph.isTree_fin_three_eq_starGraph`,
  `SimpleGraph.maxBootstrapTime_le_sub_one_of_isTree_le_three`,
  `SimpleGraph.eventually_maxBootstrapTime_starGraph_le`,
  `SimpleGraph.isBigO_maxBootstrapTime_starGraph_one`,
  `SimpleGraph.isBigO_maxBootstrapTime_starGraph_id`,
  `SimpleGraph.isBigO_maxBootstrapTime_of_treewidth_eq_zero`
- `SimpleGraph.TreeBootstrapLinearConjecture.eventually_maxBootstrapTime_le_of_isTree`,
  `SimpleGraph.TreeBootstrapLinearConjecture.isBigO_one_of_isTree`,
  `SimpleGraph.TreeBootstrapGrowthConjecture.isTheta_log_of_not_isBigO_one`,
  `SimpleGraph.TreewidthTwoBootstrapLinearConjecture.isBigO_of_treewidth_le_two`,
  `SimpleGraph.TreewidthTwoBootstrapLinearConjecture.isBigO_of_treewidth_eq_two`
- `SimpleGraph.exists_nontrivial_treewidth_le_two_and_not`
-/

public section

open Filter

namespace SimpleGraph

/-! ### 1. Open Conjecture Predicates -/

section Conjectures

/-- **Linear Tree Bootstrap Conjecture**: for all `t : ℕ` and all sufficiently large `n`, every
`t`-vertex tree `T` satisfies `maxBootstrapTime T n ≤ t - 1`. -/
@[expose] def TreeBootstrapLinearConjecture : Prop :=
  ∀ t : ℕ, ∀ᶠ n in Filter.atTop, ∀ {T : SimpleGraph (Fin t)}, T.IsTree →
    maxBootstrapTime T n ≤ t - 1

/-- Definitional expansion of `SimpleGraph.TreeBootstrapLinearConjecture`. -/
lemma treeBootstrapLinearConjecture_def :
    TreeBootstrapLinearConjecture = (∀ t : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ {T : SimpleGraph (Fin t)}, T.IsTree → maxBootstrapTime T n ≤ t - 1) := rfl

/-- Logical characterization of `SimpleGraph.TreeBootstrapLinearConjecture`. -/
theorem treeBootstrapLinearConjecture_iff :
    TreeBootstrapLinearConjecture ↔ ∀ t : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ {T : SimpleGraph (Fin t)}, T.IsTree → maxBootstrapTime T n ≤ t - 1 := Iff.rfl

/-- **Sublinear Bootstrap Growth Dichotomy Conjecture**: every finite graph `H` with
`maxBootstrapTime H n = o(n)` satisfies either `maxBootstrapTime H n = O(1)` or
`maxBootstrapTime H n = Θ(log n)`. -/
@[expose] def TreeBootstrapGrowthConjecture : Prop :=
  ∀ {W : Type} [Fintype W] {H : SimpleGraph W},
    (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) →
      (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∨
        (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =Θ[Filter.atTop] fun n : ℕ ↦ Real.log (n : ℝ)

/-- Definitional expansion of `SimpleGraph.TreeBootstrapGrowthConjecture`. -/
lemma treeBootstrapGrowthConjecture_def :
    TreeBootstrapGrowthConjecture = (∀ {W : Type} [Fintype W] {H : SimpleGraph W},
      (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) →
        (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∨
          (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =Θ[Filter.atTop]
            fun n : ℕ ↦ Real.log (n : ℝ)) := rfl

/-- Logical characterization of `SimpleGraph.TreeBootstrapGrowthConjecture`. -/
theorem treeBootstrapGrowthConjecture_iff :
    TreeBootstrapGrowthConjecture ↔ ∀ {W : Type} [Fintype W] {H : SimpleGraph W},
      (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) →
        (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∨
          (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =Θ[Filter.atTop]
            fun n : ℕ ↦ Real.log (n : ℝ) := Iff.rfl

/-- **Treewidth-Two Linear Bootstrap Conjecture**: every finite graph `H` with
`H.treewidth ≤ 2` satisfies `maxBootstrapTime H n = O(n)`. -/
@[expose] def TreewidthTwoBootstrapLinearConjecture : Prop :=
  ∀ {W : Type} [Fintype W] {H : SimpleGraph W},
    H.treewidth ≤ 2 →
      (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)

/-- Definitional expansion of `SimpleGraph.TreewidthTwoBootstrapLinearConjecture`. -/
lemma treewidthTwoBootstrapLinearConjecture_def :
    TreewidthTwoBootstrapLinearConjecture = (∀ {W : Type} [Fintype W] {H : SimpleGraph W},
      H.treewidth ≤ 2 →
        (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) := rfl

/-- Logical characterization of `SimpleGraph.TreewidthTwoBootstrapLinearConjecture`. -/
theorem treewidthTwoBootstrapLinearConjecture_iff :
    TreewidthTwoBootstrapLinearConjecture ↔ ∀ {W : Type} [Fintype W] {H : SimpleGraph W},
      H.treewidth ≤ 2 →
        (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) := Iff.rfl

/-! ### 2. Asymptotic Helpers, Unconditional Base Cases, and Conditional Consequences -/

variable {W : Type*}

/-- Uniformly bounded `maxBootstrapTime H` is `O(1)`. -/
theorem isBigO_maxBootstrapTime_one_of_bounded {H : SimpleGraph W} {C : ℕ}
    (hC : ∀ n, maxBootstrapTime H n ≤ C) :
    (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun n ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), norm_one, mul_one]; exact Nat.cast_le.mpr (hC n))

/-- Uniformly bounded `maxBootstrapTime H` is `o(n)`. -/
theorem isLittleO_maxBootstrapTime_of_bounded {H : SimpleGraph W} {C : ℕ}
    (hC : ∀ n, maxBootstrapTime H n ≤ C) :
    (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil ((C : ℝ) / c) + 1, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : (C : ℝ) / c ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hn))
  exact (Nat.cast_le.mpr (hC n)).trans ((div_le_iff₀ hc).mp hle |>.trans_eq (mul_comm _ _))

/-- Uniformly bounded `maxBootstrapTime H` is `O(n)`. -/
theorem isBigO_maxBootstrapTime_id_of_bounded {H : SimpleGraph W} {C : ℕ}
    (hC : ∀ n, maxBootstrapTime H n ≤ C) :
    (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨C, fun n hn ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact Nat.cast_le.mpr ((hC n).trans hn)⟩)

/-- Elementary `=o(n)` characterization for `maxBootstrapTime`. -/
theorem isLittleO_maxBootstrapTime_iff {H : SimpleGraph W} :
    ((fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, (maxBootstrapTime H n : ℝ) ≤ ε * n := by
  rw [Asymptotics.isLittleO_iff]
  refine ⟨fun h ε hε ↦ (h hε).mono fun n hn ↦ ?_, fun h ε hε ↦ (h ε hε).mono fun n hn ↦ ?_⟩ <;>
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hn

/-- Elementary `=O(1)` characterization for `maxBootstrapTime`. -/
theorem isBigO_maxBootstrapTime_one_iff {H : SimpleGraph W} :
    ((fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] fun _ : ℕ ↦ (1 : ℝ)) ↔
      ∃ C : ℝ, ∀ᶠ n in Filter.atTop, (maxBootstrapTime H n : ℝ) ≤ C := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨fun ⟨C, h⟩ ↦ ⟨C, h.mono fun n hn ↦ ?_⟩, fun ⟨C, h⟩ ↦ ⟨C, h.mono fun n hn ↦ ?_⟩⟩ <;>
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hn

/-- Every tree on `Fin 2` equals `starGraph 0`. -/
theorem isTree_fin_two_eq_starGraph {T : SimpleGraph (Fin 2)} (hT : T.IsTree) :
    T = starGraph (0 : Fin 2) := by
  obtain ⟨p⟩ := hT.connected (0 : Fin 2) (1 : Fin 2)
  have h01 : T.Adj 0 1 := by
    cases p with | @cons _ v _ hadj _ => fin_cases v; exacts [absurd rfl (T.ne_of_adj hadj), hadj]
  ext x y; fin_cases x <;> fin_cases y <;> simp [starGraph_adj, h01, h01.symm]

private lemma eq_starGraph_fin3 {T : SimpleGraph (Fin 3)} {r a b : Fin 3}
    (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b) (h1 : T.Adj r a) (h2 : T.Adj r b)
    (hno : ¬ T.Adj a b) : T = starGraph r := by
  have hall : ∀ x : Fin 3, x = r ∨ x = a ∨ x = b := fun x ↦ by
    fin_cases r <;> fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all
  ext x y; rw [starGraph_adj]; constructor
  · intro h; rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl
    exacts [absurd h (T.loopless.irrefl _), ⟨hra, .inl rfl⟩, ⟨hrb, .inl rfl⟩,
      ⟨hra.symm, .inr rfl⟩, absurd h (T.loopless.irrefl _), absurd h hno,
      ⟨hrb.symm, .inr rfl⟩, absurd h.symm hno, absurd h (T.loopless.irrefl _)]
  · rintro ⟨hne, rfl | rfl⟩
    · rcases hall y with rfl | rfl | rfl; exacts [absurd rfl hne, h1, h2]
    · rcases hall x with rfl | rfl | rfl; exacts [absurd rfl hne, h1.symm, h2.symm]

/-- Every tree on `Fin 3` is a star graph `starGraph r`. -/
theorem isTree_fin_three_eq_starGraph {T : SimpleGraph (Fin 3)} (hT : T.IsTree) :
    ∃ r : Fin 3, T = starGraph r := by
  have has_nbr : ∀ u : Fin 3, ∃ v : Fin 3, T.Adj u v := fun u ↦ by
    obtain ⟨w, hw⟩ : ∃ w : Fin 3, w ≠ u := by
      fin_cases u <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    obtain ⟨p⟩ := hT.connected u w
    cases p with | nil => exact absurd rfl hw.symm | @cons _ v _ hadj _ => exact ⟨v, hadj⟩
  have hnot_tri : ¬ (T.Adj 0 1 ∧ T.Adj 1 2 ∧ T.Adj 2 0) := fun ⟨h01, h12, h20⟩ ↦
    hT.isAcyclic _ (by rw [Walk.isCycle_def, Walk.isTrail_def]; simp :
      (Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))).IsCycle)
  obtain ⟨v0, hv0⟩ := has_nbr 0; obtain ⟨v1, hv1⟩ := has_nbr 1; obtain ⟨v2, hv2⟩ := has_nbr 2
  have hcases : (T.Adj 0 1 ∧ T.Adj 0 2) ∨ (T.Adj 1 0 ∧ T.Adj 1 2) ∨ (T.Adj 2 0 ∧ T.Adj 2 1) := by
    fin_cases v0 <;> fin_cases v1 <;> fin_cases v2 <;>
      first | exact absurd rfl (T.ne_of_adj hv0) | exact absurd rfl (T.ne_of_adj hv1) |
        exact absurd rfl (T.ne_of_adj hv2) | exact .inl ⟨hv0, hv2.symm⟩ |
        exact .inl ⟨hv1.symm, hv0⟩ | exact .inr (.inl ⟨hv0.symm, hv1⟩) |
        exact .inr (.inl ⟨hv1, hv2.symm⟩) | exact .inr (.inr ⟨hv0.symm, hv2⟩) |
        exact .inr (.inr ⟨hv2, hv1.symm⟩)
  rcases hcases with ⟨h01, h02⟩ | ⟨h10, h12⟩ | ⟨h20, h21⟩
  · exact ⟨0, eq_starGraph_fin3 (by decide) (by decide) (by decide) h01 h02 fun h ↦
      hnot_tri ⟨h01, h, h02.symm⟩⟩
  · exact ⟨1, eq_starGraph_fin3 (by decide) (by decide) (by decide) h10 h12 fun h ↦
      hnot_tri ⟨h10.symm, h12, h.symm⟩⟩
  · exact ⟨2, eq_starGraph_fin3 (by decide) (by decide) (by decide) h20 h21 fun h ↦
      hnot_tri ⟨h, h21.symm, h20⟩⟩

/-- Unconditional `t ≤ 3` base case of `TreeBootstrapLinearConjecture`. -/
theorem maxBootstrapTime_le_sub_one_of_isTree_le_three {t : ℕ} (ht3 : t ≤ 3)
    {T : SimpleGraph (Fin t)} (hT : T.IsTree) (n : ℕ) : maxBootstrapTime T n ≤ t - 1 := by
  have hne : t ≠ 0 := by rintro rfl; exact Fin.elim0 hT.connected.nonempty.some
  rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl
  · have hbot : T = ⊥ := Subsingleton.elim _ _; simp [hbot]
  · rw [isTree_fin_two_eq_starGraph hT]; exact maxBootstrapTime_starGraph_le n
  · obtain ⟨r, rfl⟩ := isTree_fin_three_eq_starGraph hT
    simpa using maxBootstrapTime_starGraph_le_of_finite r n

/-- Unconditional star base case of `TreeBootstrapLinearConjecture`. -/
theorem eventually_maxBootstrapTime_starGraph_le {t : ℕ} [NeZero t] :
    ∀ᶠ n in Filter.atTop, maxBootstrapTime (starGraph (0 : Fin t)) n ≤ t - 1 :=
  Filter.Eventually.of_forall maxBootstrapTime_starGraph_le

/-- Stars satisfy the `O(1)` conclusion of `TreeBootstrapGrowthConjecture` unconditionally. -/
theorem isBigO_maxBootstrapTime_starGraph_one [Finite W] (r : W) :
    (fun n : ℕ ↦ (maxBootstrapTime (starGraph r) n : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
  isBigO_maxBootstrapTime_one_of_bounded (maxBootstrapTime_starGraph_le_of_finite r)

/-- Stars satisfy the `O(n)` conclusion of `TreewidthTwoBootstrapLinearConjecture`
unconditionally. -/
theorem isBigO_maxBootstrapTime_starGraph_id [Finite W] (r : W) :
    (fun n : ℕ ↦ (maxBootstrapTime (starGraph r) n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) :=
  isBigO_maxBootstrapTime_id_of_bounded (maxBootstrapTime_starGraph_le_of_finite r)

/-- Graphs of treewidth `0` satisfy `TreewidthTwoBootstrapLinearConjecture` unconditionally. -/
theorem isBigO_maxBootstrapTime_of_treewidth_eq_zero [Finite W] {H : SimpleGraph W}
    (htw : H.treewidth = 0) :
    (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [treewidth_eq_zero_iff.mp htw]
  exact isBigO_maxBootstrapTime_id_of_bounded (C := 0) fun n ↦ by simp

/-- Conditional on `TreeBootstrapLinearConjecture`, every finite tree `T` satisfies
`maxBootstrapTime T n ≤ Nat.card W - 1` for all sufficiently large `n`. -/
theorem TreeBootstrapLinearConjecture.eventually_maxBootstrapTime_le_of_isTree
    (hc : TreeBootstrapLinearConjecture) [Finite W] {T : SimpleGraph W} (hT : T.IsTree) :
    ∀ᶠ n in Filter.atTop, maxBootstrapTime T n ≤ Nat.card W - 1 := by
  let _ : Fintype W := Fintype.ofFinite W
  let e := Fintype.equivFin W; let T' : SimpleGraph (Fin (Fintype.card W)) := T.comap e.symm
  let iso : T ≃g T' := ⟨e, by simp [T']⟩
  simpa [Nat.card_eq_fintype_card, maxBootstrapTime_congr iso] using
    (hc (Fintype.card W)).mono fun n hn ↦ hn (iso.isTree_iff.mp hT)

/-- Conditional on `TreeBootstrapLinearConjecture`, every finite tree satisfies
`maxBootstrapTime T n = O(1)`. -/
theorem TreeBootstrapLinearConjecture.isBigO_one_of_isTree
    (hc : TreeBootstrapLinearConjecture) [Finite W] {T : SimpleGraph W} (hT : T.IsTree) :
    (fun n : ℕ ↦ (maxBootstrapTime T n : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  isBigO_maxBootstrapTime_one_iff.mpr ⟨(Nat.card W - 1 : ℕ),
    (hc.eventually_maxBootstrapTime_le_of_isTree hT).mono fun _ ↦ Nat.cast_le.mpr⟩

/-- Conditional on `TreeBootstrapGrowthConjecture`, any finite graph with sublinear extremal time
that is not `O(1)` has `maxBootstrapTime H n = Θ(log n)`. -/
theorem TreeBootstrapGrowthConjecture.isTheta_log_of_not_isBigO_one
    (hc : TreeBootstrapGrowthConjecture) [Finite W] {H : SimpleGraph W}
    (ho : (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot : ¬ (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =Θ[Filter.atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
  let _ := Fintype.ofFinite W; let e := Fintype.equivFin W
  have hcongr : (fun n : ℕ ↦ (maxBootstrapTime (H.comap e.symm) n : ℝ)) =
      (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) := by
    funext n; simp [maxBootstrapTime_congr (⟨e, by simp⟩ : H ≃g H.comap e.symm)]
  rw [← hcongr] at ho hnot ⊢; exact (hc ho).resolve_left hnot

/-- Conditional on `TreewidthTwoBootstrapLinearConjecture`, every finite graph with
`H.treewidth ≤ 2` satisfies `maxBootstrapTime H n = O(n)`. -/
theorem TreewidthTwoBootstrapLinearConjecture.isBigO_of_treewidth_le_two
    (hc : TreewidthTwoBootstrapLinearConjecture) [Finite W] {H : SimpleGraph W}
    (htw : H.treewidth ≤ 2) :
    (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  let _ := Fintype.ofFinite W; let e := Fintype.equivFin W
  let iso : H ≃g H.comap e.symm := ⟨e, by simp⟩
  have hcongr : (fun n : ℕ ↦ (maxBootstrapTime (H.comap e.symm) n : ℝ)) =
      (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) := by
    funext n; simp [maxBootstrapTime_congr iso]
  rw [← hcongr]; exact hc (by rwa [← iso.treewidth_eq])

/-- Conditional on `TreewidthTwoBootstrapLinearConjecture`, every finite graph with
`H.treewidth = 2` satisfies `maxBootstrapTime H n = O(n)`. -/
theorem TreewidthTwoBootstrapLinearConjecture.isBigO_of_treewidth_eq_two
    (hc : TreewidthTwoBootstrapLinearConjecture) [Finite W] {H : SimpleGraph W}
    (htw : H.treewidth = 2) :
    (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  hc.isBigO_of_treewidth_le_two htw.le

end Conjectures

/-! ### 3. Basic Examples -/

section Examples

/-- On the nontrivial vertex type `Fin 4`, the empty graph satisfies `treewidth ≤ 2` whereas the
complete graph `K₄` does not. -/
theorem exists_nontrivial_treewidth_le_two_and_not :
    Nontrivial (Fin 4) ∧
      (⊥ : SimpleGraph (Fin 4)).treewidth ≤ 2 ∧
      ¬ (completeGraph (Fin 4)).treewidth ≤ 2 := by
  refine ⟨inferInstance, by simp, ?_⟩
  rw [treewidth_completeGraph_fin_four]; omega

end Examples

end SimpleGraph
