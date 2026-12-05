module

public import PaperLib.Topology.Cardinal.SplitInterval
public import Mathlib.Topology.Order.Cadlag

import Mathlib.Analysis.Real.Cardinality

/-!
# The Asymmetric Split Unit Interval and Its Topological Invariants

This module constructs the *asymmetric split unit interval* (or asymmetric arrow space)
$\widehat{I} = \{t- : t \in (0, 1]\} \cup \{t+ : t \in [0, 1]\}$
(`TopologicalSpace.SplitUnitInterval`), obtained by doubling each $t \in (0, 1]$ into a left point
$t-$ and a right point $t+$ while retaining only $0+$ at $0$. We equip $\widehat{I}$ with its
lexicographic complete linear order ($\bot = 0+$, $\top = 1+$) and order topology, identify
$\widehat{I}$ order-isomorphically and homeomorphically with $(\bot, \top] \subseteq S$ in
`TopologicalSpace.SplitInterval`, establish clopen interval bases and endpoint limits, prove
zero-dimensionality, separability, first-countability, density of right points, discontinuity of
$t \mapsto t+$, and non-metrizability, and define the natural left-limit extension
`TopologicalSpace.SplitUnitInterval.extend` of functions $[0, 1] \to E$ to $\widehat{I}$.

## Main declarations

- `TopologicalSpace.SplitUnitInterval`, `SplitUnitInterval.rightPt`, `SplitUnitInterval.leftPt`,
  `SplitUnitInterval.toLexPair`: carrier, point embeddings, and lexicographic coordinate map.
- `SplitUnitInterval.instLinearOrder`, `SplitUnitInterval.instBoundedOrder`,
  `SplitUnitInterval.exists_isLUB`, `SplitUnitInterval.instCompleteLinearOrder`,
  `SplitUnitInterval.instTopologicalSpace`, `SplitUnitInterval.instOrderTopology`:
  complete linear order and order topology on $\widehat{I}$.
- `SplitUnitInterval.orderIsoIoiBot`, `SplitUnitInterval.homeomorphIoiBot`: canonical order
  isomorphism and homeomorphism $\widehat{I} \simeq (\bot, \top]$ into
  `TopologicalSpace.SplitInterval`.
- `SplitUnitInterval.hasBasis_nhds_leftPt`, `SplitUnitInterval.hasBasis_nhds_rightPt_of_lt_one`,
  `SplitUnitInterval.tendsto_rightPt_nhdsGT`, `SplitUnitInterval.tendsto_rightPt_nhdsLT`,
  `SplitUnitInterval.tendsto_leftPt_nhds_rightPt_zero`, `SplitUnitInterval.nhds_rightPt_one`:
  clopen interval bases and endpoint convergence.
- `SplitUnitInterval.instZeroDimensionalSpace`, `SplitUnitInterval.instSeparableSpace`,
  `SplitUnitInterval.instFirstCountableTopology`, `SplitUnitInterval.denseRange_rightPt`,
  `SplitUnitInterval.not_continuous_rightPt`, `SplitUnitInterval.induced_rightPt_ne`,
  `TopologicalSpace.not_secondCountableTopology_splitUnitInterval`,
  `TopologicalSpace.not_pseudoMetrizableSpace_splitUnitInterval`,
  `TopologicalSpace.not_metrizableSpace_splitUnitInterval`, `SplitUnitInterval.extend`,
  `SplitUnitInterval.range_extend_eq`: topological invariants and natural left-limit extension.
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace TopologicalSpace

private lemma nhdsGT_one_unitInterval : 𝓝[>] (1 : I) = ⊥ := by
  have hIoi : Set.Ioi (1 : I) = ∅ := by ext t; simp [unitInterval.le_one']
  simp [nhdsWithin, hIoi]

private lemma nhdsLT_neBot_unitInterval {t : I} (ht : 0 < t) : (𝓝[<] t).NeBot :=
  nhdsLT_neBot_of_exists_lt ⟨0, ht⟩

/-- The *asymmetric split unit interval* (or asymmetric arrow space)
$\widehat{I} = \{t- : t \in (0, 1]\} \cup \{t+ : t \in [0, 1]\}$, representing each $t \in (0, 1]$
by a left point $t-$ and a right point $t+$, while retaining only $0+$ at the left endpoint $0$. -/
@[ext]
structure SplitUnitInterval where
  /-- Underlying time coordinate $t \in [0, 1]$. -/
  time : I
  /-- Sheet indicator (`true` for the right point $t+$, `false` for the left point $t-$). -/
  isRight : Bool
  /-- Endpoint asymmetry: $0- \notin \widehat{I}$, so `isRight = false` implies $0 < t$. -/
  pos_of_isLeft : isRight = false → (0 : I) < time

namespace SplitUnitInterval

/-- The right point $t+ \in \widehat{I}$ associated with $t \in [0, 1]$. -/
@[expose] def rightPt (t : I) : SplitUnitInterval := ⟨t, true, by simp⟩

lemma rightPt_def (t : I) : rightPt t = ⟨t, true, by simp⟩ := rfl

/-- The left point $t- \in \widehat{I}$ associated with $t \in (0, 1]$. -/
@[expose] def leftPt (t : I) (ht : (0 : I) < t) : SplitUnitInterval := ⟨t, false, fun _ ↦ ht⟩

lemma leftPt_def (t : I) (ht : (0 : I) < t) : leftPt t ht = ⟨t, false, fun _ ↦ ht⟩ := rfl

@[simp, grind =] lemma time_rightPt (t : I) : (rightPt t).time = t := rfl

@[simp, grind =] lemma isRight_rightPt (t : I) : (rightPt t).isRight = true := rfl

@[simp, grind =] lemma time_leftPt (t : I) (ht : (0 : I) < t) : (leftPt t ht).time = t := rfl

@[simp, grind =] lemma isRight_leftPt (t : I) (ht : (0 : I) < t) :
    (leftPt t ht).isRight = false := rfl

/-- The right-point embedding $t \mapsto t+$ is injective. -/
theorem rightPt_injective : Function.Injective rightPt :=
  fun _ _ h ↦ congrArg SplitUnitInterval.time h

@[simp, grind =]
lemma rightPt_inj {t u : I} : rightPt t = rightPt u ↔ t = u := rightPt_injective.eq_iff

/-- Left points $t-$ and $u-$ in $\widehat{I}$ agree only when $t = u$. -/
theorem leftPt_injective {t u : I} {ht : (0 : I) < t} {hu : (0 : I) < u}
    (h : leftPt t ht = leftPt u hu) : t = u :=
  congrArg SplitUnitInterval.time h

@[simp, grind =]
lemma leftPt_inj {t u : I} {ht : (0 : I) < t} {hu : (0 : I) < u} :
    leftPt t ht = leftPt u hu ↔ t = u :=
  ⟨leftPt_injective, fun h ↦ by subst h; rfl⟩

@[simp]
lemma rightPt_ne_leftPt (t u : I) (hu : (0 : I) < u) : rightPt t ≠ leftPt u hu := by
  intro h
  have := congrArg SplitUnitInterval.isRight h
  simp at this

@[simp]
lemma leftPt_ne_rightPt (t : I) (ht : (0 : I) < t) (u : I) : leftPt t ht ≠ rightPt u :=
  (rightPt_ne_leftPt u t ht).symm

/-- A point of $\widehat{I}$ with `isRight = true` is `rightPt x.time`. -/
theorem eq_rightPt_of_isRight {x : SplitUnitInterval} (hx : x.isRight = true) :
    x = rightPt x.time :=
  SplitUnitInterval.ext rfl hx

/-- A point of $\widehat{I}$ with `isRight = false` is `leftPt x.time _`. -/
theorem eq_leftPt_of_isLeft {x : SplitUnitInterval} (hx : x.isRight = false) :
    x = leftPt x.time (x.pos_of_isLeft hx) :=
  SplitUnitInterval.ext rfl hx

/-- Every element of $\widehat{I}$ is either $t+$ for some $t \in [0, 1]$ or $t-$ for some
$t \in (0, 1]$. -/
theorem eq_rightPt_or_leftPt (x : SplitUnitInterval) :
    (∃ t : I, x = rightPt t) ∨ (∃ (t : I) (ht : (0 : I) < t), x = leftPt t ht) := by
  cases hx : x.isRight
  · exact Or.inr ⟨x.time, x.pos_of_isLeft hx, eq_leftPt_of_isLeft hx⟩
  · exact Or.inl ⟨x.time, eq_rightPt_of_isRight hx⟩

/-- Endpoint asymmetry of $\widehat{I}$: no element has time coordinate $0$ and `isRight = false`
($0- \notin \widehat{I}$). -/
theorem not_exists_zero_isLeft : ¬ ∃ x : SplitUnitInterval, x.time = 0 ∧ x.isRight = false := by
  rintro ⟨x, htime, hleft⟩
  exact lt_irrefl (0 : I) (htime ▸ x.pos_of_isLeft hleft)

/-- Any element of $\widehat{I}$ with time coordinate $0$ has `isRight = true`. -/
theorem isRight_eq_true_of_time_eq_zero {x : SplitUnitInterval} (hx : x.time = 0) :
    x.isRight = true := by
  cases h : x.isRight
  · exact False.elim (not_exists_zero_isLeft ⟨x, hx, h⟩)
  · rfl

@[simp]
lemma eq_rightPt_zero_iff {x : SplitUnitInterval} : x = rightPt 0 ↔ x.time = 0 :=
  ⟨fun h ↦ by simp [h], fun h ↦ SplitUnitInterval.ext h (isRight_eq_true_of_time_eq_zero h)⟩

/-! #### Linear order, complete linear order, and order topology on $\widehat{I}$ -/

/-- Order-embedding coordinate map from $\widehat{I}$ into the lexicographic product
$[0, 1] \times_{\mathrm{lex}} \mathrm{Bool}$. -/
@[expose] def toLexPair (x : SplitUnitInterval) : I ×ₗ Bool := toLex (x.time, x.isRight)

lemma toLexPair_def (x : SplitUnitInterval) : toLexPair x = toLex (x.time, x.isRight) := rfl

/-- `toLexPair` is injective. -/
theorem toLexPair_injective : Function.Injective toLexPair := by
  intro x y h
  have h' : (x.time, x.isRight) = (y.time, y.isRight) := ofLex_inj.mpr h
  exact SplitUnitInterval.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

/-- Lexicographic linear order on $\widehat{I}$ extending the standard order on $[0, 1]$. -/
noncomputable instance instLinearOrder : LinearOrder SplitUnitInterval :=
  LinearOrder.lift' toLexPair toLexPair_injective

@[grind =]
lemma le_iff {x y : SplitUnitInterval} :
    x ≤ y ↔ x.time < y.time ∨ x.time = y.time ∧ x.isRight ≤ y.isRight :=
  Prod.Lex.le_iff

@[grind =]
lemma lt_iff {x y : SplitUnitInterval} :
    x < y ↔ x.time < y.time ∨ x.time = y.time ∧ x.isRight < y.isRight :=
  Prod.Lex.lt_iff

@[simp, grind =]
lemma rightPt_lt_rightPt {t u : I} : rightPt t < rightPt u ↔ t < u := by simp [lt_iff]

@[simp, grind =]
lemma leftPt_lt_leftPt {t u : I} {ht : (0 : I) < t} {hu : (0 : I) < u} :
    leftPt t ht < leftPt u hu ↔ t < u := by simp [lt_iff]

@[simp, grind =]
lemma rightPt_lt_leftPt {t u : I} {hu : (0 : I) < u} : rightPt t < leftPt u hu ↔ t < u := by
  simp [lt_iff]

@[simp, grind =]
lemma leftPt_lt_rightPt {t u : I} {ht : (0 : I) < t} : leftPt t ht < rightPt u ↔ t ≤ u := by
  simp [lt_iff, le_iff_lt_or_eq]

@[simp, grind =]
lemma rightPt_le_rightPt {t u : I} : rightPt t ≤ rightPt u ↔ t ≤ u := by simp [le_iff_lt_or_eq]

@[simp, grind =]
lemma leftPt_le_leftPt {t u : I} {ht : (0 : I) < t} {hu : (0 : I) < u} :
    leftPt t ht ≤ leftPt u hu ↔ t ≤ u := by simp [le_iff_lt_or_eq]

@[simp, grind =]
lemma rightPt_le_leftPt {t u : I} {hu : (0 : I) < u} : rightPt t ≤ leftPt u hu ↔ t < u := by
  simp [le_iff]

@[simp, grind =]
lemma leftPt_le_rightPt {t u : I} {ht : (0 : I) < t} : leftPt t ht ≤ rightPt u ↔ t ≤ u := by
  simp [le_iff_lt_or_eq]

/-- Bounded order on $\widehat{I}$ with minimum $0+$ and maximum $1+$. -/
instance instBoundedOrder : BoundedOrder SplitUnitInterval where
  top := rightPt 1
  le_top x := by
    rcases (unitInterval.le_one' (t := x.time)).lt_or_eq with hlt | heq
    · exact le_iff.mpr (.inl hlt)
    · exact le_iff.mpr (.inr ⟨heq, Bool.le_true x.isRight⟩)
  bot := rightPt 0
  bot_le x := by
    rcases (unitInterval.nonneg' (t := x.time)).lt_or_eq with hlt | heq
    · exact le_iff.mpr (.inl hlt)
    · exact le_iff.mpr (.inr ⟨heq, by simp [isRight_eq_true_of_time_eq_zero heq.symm]⟩)

lemma bot_def : (⊥ : SplitUnitInterval) = rightPt 0 := rfl

lemma top_def : (⊤ : SplitUnitInterval) = rightPt 1 := rfl

@[simp, grind =] lemma time_bot : (⊥ : SplitUnitInterval).time = 0 := rfl

@[simp, grind =] lemma isRight_bot : (⊥ : SplitUnitInterval).isRight = true := rfl

@[simp, grind =] lemma time_top : (⊤ : SplitUnitInterval).time = 1 := rfl

@[simp, grind =] lemma isRight_top : (⊤ : SplitUnitInterval).isRight = true := rfl

/-- Default point $0+ \in \widehat{I}$. -/
instance instInhabited : Inhabited SplitUnitInterval := ⟨rightPt 0⟩

/-- $\widehat{I}$ has at least two distinct points ($0+ \ne 1+$). -/
instance instNontrivial : Nontrivial SplitUnitInterval :=
  ⟨⟨rightPt 0, rightPt 1, fun h ↦ zero_ne_one (rightPt_injective h)⟩⟩

/-- Every subset of $\widehat{I}$ admits a least upper bound. -/
theorem exists_isLUB (S : Set SplitUnitInterval) : ∃ s : SplitUnitInterval, IsLUB S s := by
  classical
  by_cases hS : S.Nonempty
  · set xs : Set ℝ := (fun p : SplitUnitInterval ↦ (p.time : ℝ)) '' S
    have hs_lub : IsLUB xs (sSup xs) :=
      isLUB_csSup (hS.image _) ⟨1, fun _ ⟨q, _, hq⟩ ↦ hq ▸ q.time.2.2⟩
    let t : I :=
      ⟨sSup xs, hS.elim fun p hp ↦ p.time.2.1.trans (hs_lub.1 ⟨p, hp, rfl⟩),
        hs_lub.2 fun _ ⟨q, _, hq⟩ ↦ hq ▸ q.time.2.2⟩
    by_cases hmem : rightPt t ∈ S
    · refine ⟨rightPt t, fun p hp ↦ ?_, fun u hu ↦ hu hmem⟩
      have htime : p.time ≤ t := Subtype.coe_le_coe.mp (hs_lub.1 ⟨p, hp, rfl⟩)
      rcases htime.lt_or_eq with hlt | heq
      · exact le_iff.mpr (.inl hlt)
      · exact le_iff.mpr (.inr ⟨heq, Bool.le_true p.isRight⟩)
    · have ht_pos : (0 : I) < t := by
        rcases (unitInterval.nonneg' (t := t)).lt_or_eq with hlt | hzero
        · exact hlt
        · obtain ⟨p₀, hp₀⟩ := hS
          have hp₀_le : p₀.time ≤ 0 :=
            hzero ▸ Subtype.coe_le_coe.mp (hs_lub.1 ⟨p₀, hp₀, rfl⟩)
          have hp₀_zero : p₀.time = 0 := le_antisymm hp₀_le unitInterval.nonneg'
          exact False.elim (hmem (hzero ▸ eq_rightPt_zero_iff.mpr hp₀_zero ▸ hp₀))
      refine ⟨leftPt t ht_pos, fun p hp ↦ ?_, fun u hu ↦ ?_⟩
      · have htime : p.time ≤ t := Subtype.coe_le_coe.mp (hs_lub.1 ⟨p, hp, rfl⟩)
        rcases htime.lt_or_eq with hlt | heq
        · exact le_iff.mpr (.inl hlt)
        · have hleft : p.isRight = false := by
            cases hb : p.isRight
            · rfl
            · exact False.elim (hmem (heq ▸ eq_rightPt_of_isRight hb ▸ hp))
          exact le_iff.mpr (.inr ⟨heq, by simp [hleft]⟩)
      · have htime : t ≤ u.time := Subtype.coe_le_coe.mp <|
          hs_lub.2 fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ (le_iff.mp (hu hp)).elim le_of_lt fun h ↦ h.1.le
        rcases htime.lt_or_eq with hlt | heq
        · exact le_iff.mpr (.inl hlt)
        · exact le_iff.mpr (.inr ⟨heq, by simp⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact ⟨⊥, fun _ h ↦ False.elim h, fun _ _ ↦ bot_le⟩

/-- Complete linear order on $\widehat{I}$ with $\bot = 0+$ and $\top = 1+$. -/
noncomputable instance instCompleteLinearOrder : CompleteLinearOrder SplitUnitInterval :=
  { __ := instLinearOrder
    __ := instBoundedOrder
    __ := LinearOrder.toBiheytingAlgebra _
    sSup := fun S ↦ (exists_isLUB S).choose
    isLUB_sSup := fun S ↦ (exists_isLUB S).choose_spec
    sInf := fun S ↦ (exists_isLUB (lowerBounds S)).choose
    isGLB_sInf := fun S ↦ isLUB_lowerBounds.mp (exists_isLUB (lowerBounds S)).choose_spec }

/-- Order topology on $\widehat{I}$ generated by its linear order. -/
noncomputable instance instTopologicalSpace : TopologicalSpace SplitUnitInterval :=
  Preorder.topology SplitUnitInterval

/-- $\widehat{I}$ carries the order topology of its linear order. -/
instance instOrderTopology : OrderTopology SplitUnitInterval := ⟨rfl⟩

/-! #### Equivalence with `Set.Ioi (⊥ : SplitInterval)` -/

/-- Canonical order isomorphism identifying $\widehat{I}$ with the open final segment
$(\bot, \top]$ of Alexandroff's double-arrow split interval `TopologicalSpace.SplitInterval`. -/
def orderIsoIoiBot : SplitUnitInterval ≃o Set.Ioi (⊥ : SplitInterval) where
  toFun x := ⟨SplitInterval.mk x.time x.isRight, by
    rw [Set.mem_Ioi, SplitInterval.lt_iff, SplitInterval.coord_bot, SplitInterval.side_bot,
      SplitInterval.coord_mk, SplitInterval.side_mk]
    cases hx : x.isRight
    · exact Or.inl (x.pos_of_isLeft hx)
    · rcases (unitInterval.nonneg' (t := x.time)).lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, Bool.false_lt_true⟩⟩
  invFun q := ⟨q.1.coord, q.1.side, fun hs ↦ by
    have hlt := q.2
    rw [Set.mem_Ioi, SplitInterval.lt_iff, SplitInterval.coord_bot, SplitInterval.side_bot] at hlt
    rcases hlt with h | ⟨_, h⟩
    · exact h
    · rw [hs] at h
      exact False.elim (Bool.lt_irrefl false h)⟩
  left_inv x := SplitUnitInterval.ext rfl rfl
  right_inv q := Subtype.ext (SplitInterval.mk_coord_side q.1)
  map_rel_iff' {x y} := by
    change SplitInterval.mk x.time x.isRight ≤ SplitInterval.mk y.time y.isRight ↔ x ≤ y
    rw [SplitInterval.le_iff, SplitInterval.coord_mk, SplitInterval.side_mk,
      SplitInterval.coord_mk, SplitInterval.side_mk, le_iff]

@[simp, grind =]
lemma coe_orderIsoIoiBot_apply (x : SplitUnitInterval) :
    (orderIsoIoiBot x : SplitInterval) = SplitInterval.mk x.time x.isRight := by rfl

@[simp, grind =]
lemma time_orderIsoIoiBot_symm_apply (q : Set.Ioi (⊥ : SplitInterval)) :
    (orderIsoIoiBot.symm q).time = q.1.coord := by rfl

@[simp, grind =]
lemma isRight_orderIsoIoiBot_symm_apply (q : Set.Ioi (⊥ : SplitInterval)) :
    (orderIsoIoiBot.symm q).isRight = q.1.side := by rfl

/-- Canonical homeomorphism identifying $\widehat{I}$ with the open subspace
`Set.Ioi (⊥ : SplitInterval)` of Alexandroff's double-arrow split interval. -/
noncomputable def homeomorphIoiBot : SplitUnitInterval ≃ₜ Set.Ioi (⊥ : SplitInterval) :=
  orderIsoIoiBot.toHomeomorph

@[simp, grind =]
lemma homeomorphIoiBot_apply (x : SplitUnitInterval) :
    homeomorphIoiBot x = orderIsoIoiBot x := by rfl

@[simp, grind =]
lemma homeomorphIoiBot_symm_apply (q : Set.Ioi (⊥ : SplitInterval)) :
    homeomorphIoiBot.symm q = orderIsoIoiBot.symm q := by rfl

/-! #### Clopen intervals, neighborhood bases, and endpoint convergence -/

/-- For $t \in (0, 1]$, the closed initial ray $(-\infty, t-]$ coincides with the open ray
$(-\infty, t+)$. -/
theorem Iic_leftPt_eq_Iio_rightPt (t : I) (ht : 0 < t) :
    Set.Iic (leftPt t ht) = Set.Iio (rightPt t) := by
  ext x
  simp only [mem_Iic, mem_Iio, le_iff, lt_iff, time_leftPt, isRight_leftPt, time_rightPt,
    isRight_rightPt]
  have hb : (x.isRight ≤ false) ↔ x.isRight < true := by cases x.isRight <;> decide
  rw [hb]

/-- For $t \in (0, 1]$, the closed final ray $[t+, \infty)$ coincides with the open ray
$(t-, \infty)$. -/
theorem Ici_rightPt_eq_Ioi_leftPt {t : I} (ht : 0 < t) :
    Set.Ici (rightPt t) = Set.Ioi (leftPt t ht) := by
  ext x
  simp only [mem_Ici, mem_Ioi, le_iff, lt_iff, time_rightPt, isRight_rightPt, time_leftPt,
    isRight_leftPt]
  have hb : (true ≤ x.isRight) ↔ false < x.isRight := by cases x.isRight <;> decide
  rw [hb]

/-- Half-open left-point intervals $(s-, t-]$ coincide with open intervals $(s-, t+)$. -/
theorem Ioc_leftPt_eq_Ioo {s t : I} (hs : 0 < s) (ht : 0 < t) :
    Set.Ioc (leftPt s hs) (leftPt t ht) = Set.Ioo (leftPt s hs) (rightPt t) := by
  rw [← Ioi_inter_Iic, Iic_leftPt_eq_Iio_rightPt, Ioi_inter_Iio]

/-- For $t > 0$, half-open right-point intervals $[t+, u+)$ coincide with open intervals
$(t-, u+)$. -/
theorem Ico_rightPt_eq_Ioo {t u : I} (ht : 0 < t) :
    Set.Ico (rightPt t) (rightPt u) = Set.Ioo (leftPt t ht) (rightPt u) := by
  rw [← Ici_inter_Iio, Ici_rightPt_eq_Ioi_leftPt ht, Ioi_inter_Iio]

/-- At $t = 0$, the half-open interval $[0+, u+)$ coincides with the open initial ray
$(-\infty, u+)$. -/
theorem Ico_rightPt_zero_eq_Iio (u : I) :
    Set.Ico (rightPt 0) (rightPt u) = Set.Iio (rightPt u) := by
  rw [← bot_def, Ico_bot]

/-- The final ray $[1+, \infty)$ reduces to the singleton $\{1+\}$. -/
@[simp, grind =]
theorem Ici_rightPt_one : Set.Ici (rightPt 1) = {rightPt 1} := by
  rw [← top_def, Ici_top]

/-- The open ray $(1-, \infty)$ reduces to the singleton $\{1+\}$. -/
@[simp, grind =]
theorem Ioi_leftPt_one : Set.Ioi (leftPt 1 zero_lt_one) = {rightPt 1} := by
  rw [← Ici_rightPt_eq_Ioi_leftPt zero_lt_one, Ici_rightPt_one]

/-- Every initial ray $(-\infty, t-]$ ($t > 0$) is clopen in $\widehat{I}$. -/
theorem isClopen_Iic_leftPt (t : I) (ht : 0 < t) : IsClopen (Set.Iic (leftPt t ht)) :=
  ⟨isClosed_Iic, Iic_leftPt_eq_Iio_rightPt t ht ▸ isOpen_Iio⟩

/-- Every final ray $[t+, \infty)$ ($t \in [0, 1]$) is clopen in $\widehat{I}$. -/
theorem isClopen_Ici_rightPt (t : I) : IsClopen (Set.Ici (rightPt t)) := by
  rcases (unitInterval.nonneg' (t := t)).lt_or_eq with ht | hzero
  · exact ⟨isClosed_Ici, Ici_rightPt_eq_Ioi_leftPt ht ▸ isOpen_Ioi⟩
  · subst hzero
    rw [← bot_def, Ici_bot]
    exact isClopen_univ

/-- Every half-open interval $(s-, t-]$ ($s, t \in (0, 1]$) is clopen in $\widehat{I}$. -/
theorem isClopen_Ioc_leftPt {s t : I} (hs : 0 < s) (ht : 0 < t) :
    IsClopen (Set.Ioc (leftPt s hs) (leftPt t ht)) := by
  have heq : Set.Ioc (leftPt s hs) (leftPt t ht) =
      Set.Iic (leftPt t ht) \ Set.Iic (leftPt s hs) := by
    ext x; simp [Set.mem_Ioc]
  rw [heq]
  exact (isClopen_Iic_leftPt t ht).diff (isClopen_Iic_leftPt s hs)

/-- Every half-open interval $[t+, u+)$ ($t, u \in [0, 1]$) is clopen in $\widehat{I}$. -/
theorem isClopen_Ico_rightPt (t u : I) : IsClopen (Set.Ico (rightPt t) (rightPt u)) := by
  have heq : Set.Ico (rightPt t) (rightPt u) =
      Set.Ici (rightPt t) \ Set.Ici (rightPt u) := by
    ext x; simp [Set.mem_Ico]
  rw [heq]
  exact (isClopen_Ici_rightPt t).diff (isClopen_Ici_rightPt u)

/-- The singleton $\{1+\}$ is clopen in $\widehat{I}$. -/
theorem isClopen_singleton_rightPt_one : IsClopen ({rightPt 1} : Set SplitUnitInterval) := by
  rw [← Ici_rightPt_one]
  exact isClopen_Ici_rightPt 1

/-- The right endpoint $\{1+\}$ is an isolated open singleton in $\widehat{I}$. -/
theorem isOpen_singleton_rightPt_one : IsOpen ({rightPt 1} : Set SplitUnitInterval) :=
  isClopen_singleton_rightPt_one.isOpen

/-- At $t- \in \widehat{I}$ ($t \in (0, 1]$), the clopen intervals $(s-, t-]$ for $0 < s < t$ form a
neighborhood basis. -/
theorem hasBasis_nhds_leftPt (t : I) (ht : 0 < t) :
    (𝓝 (leftPt t ht)).HasBasis (fun s : {s : I // 0 < s} ↦ s.1 < t)
      (fun s ↦ Set.Ioc (leftPt s.1 s.2) (leftPt t ht)) := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨s, hst, hsU⟩ ↦ mem_of_superset
    ((isClopen_Ioc_leftPt s.2 ht).isOpen.mem_nhds ⟨leftPt_lt_leftPt.mpr hst, le_rfl⟩) hsU⟩⟩
  obtain ⟨l, hlt, hlU⟩ :=
    exists_Ioc_subset_of_mem_nhds hU ⟨rightPt 0, rightPt_lt_leftPt.mpr ht⟩
  rcases eq_rightPt_or_leftPt l with ⟨r, rfl⟩ | ⟨s, hs, rfl⟩
  · have hrt : r < t := rightPt_lt_leftPt.mp hlt
    obtain ⟨s, hrs, hst⟩ := exists_between hrt
    have hs_pos : (0 : I) < s := lt_of_le_of_lt unitInterval.nonneg' hrs
    refine ⟨⟨s, hs_pos⟩, hst, Subset.trans (Ioc_subset_Ioc_left ?_) hlU⟩
    exact (rightPt_lt_leftPt.mpr hrs).le
  · exact ⟨⟨s, hs⟩, leftPt_lt_leftPt.mp hlt, hlU⟩

/-- At $t+ \in \widehat{I}$ with $t < 1$, the clopen intervals $[t+, u+)$ for $t < u \le 1$ form a
neighborhood basis. -/
theorem hasBasis_nhds_rightPt_of_lt_one {t : I} (ht : t < 1) :
    (𝓝 (rightPt t)).HasBasis (fun u : I ↦ t < u)
      (fun u ↦ Set.Ico (rightPt t) (rightPt u)) := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨u, htu, huU⟩ ↦ mem_of_superset
    ((isClopen_Ico_rightPt t u).isOpen.mem_nhds ⟨le_rfl, rightPt_lt_rightPt.mpr htu⟩) huU⟩⟩
  obtain ⟨v, htv, hvU⟩ :=
    exists_Ico_subset_of_mem_nhds hU ⟨rightPt 1, rightPt_lt_rightPt.mpr ht⟩
  rcases eq_rightPt_or_leftPt v with ⟨u, rfl⟩ | ⟨w, hw, rfl⟩
  · exact ⟨u, rightPt_lt_rightPt.mp htv, hvU⟩
  · have htw : t < w := rightPt_lt_leftPt.mp htv
    obtain ⟨u, htu, huw⟩ := exists_between htw
    refine ⟨u, htu, Subset.trans (Ico_subset_Ico_right ?_) hvU⟩
    exact (rightPt_lt_leftPt.mpr huw).le

/-- As $s \searrow t$ in $[0, 1]$, $s+ \to t+$ in $\widehat{I}$. -/
theorem tendsto_rightPt_nhdsGT (t : I) :
    Tendsto rightPt (𝓝[>] t) (𝓝 (rightPt t)) := by
  rcases (unitInterval.le_one' (t := t)).lt_or_eq with ht | rfl
  · rw [(hasBasis_nhds_rightPt_of_lt_one ht).tendsto_right_iff]
    intro u htu
    filter_upwards [Ioo_mem_nhdsGT htu] with s hs
    exact ⟨rightPt_le_rightPt.mpr hs.1.le, rightPt_lt_rightPt.mpr hs.2⟩
  · simp [nhdsGT_one_unitInterval]

/-- For $t \in (0, 1]$, as $s \nearrow t$ in $[0, 1]$, $s+ \to t-$ in $\widehat{I}$. -/
theorem tendsto_rightPt_nhdsLT {t : I} (ht : 0 < t) :
    Tendsto rightPt (𝓝[<] t) (𝓝 (leftPt t ht)) := by
  rw [(hasBasis_nhds_leftPt t ht).tendsto_right_iff]
  intro s hst
  filter_upwards [Ioo_mem_nhdsLT hst] with r hr
  exact ⟨leftPt_lt_rightPt.mpr hr.1.le, rightPt_le_leftPt.mpr hr.2⟩

/-- Along any filter where $u_n > 0$ and $u_n \to 0$ in $[0, 1]$, the left points $u_n-$ converge to
$0+$ in $\widehat{I}$. -/
theorem tendsto_leftPt_nhds_rightPt_zero {α : Type*} {l : Filter α} {u : α → I}
    (hu : ∀ n, 0 < u n) (hlim : Tendsto u l (𝓝 0)) :
    Tendsto (fun n ↦ leftPt (u n) (hu n)) l (𝓝 (rightPt 0)) := by
  rw [(hasBasis_nhds_rightPt_of_lt_one (zero_lt_one : (0 : I) < 1)).tendsto_right_iff]
  intro v hv
  filter_upwards [hlim (Iio_mem_nhds hv)] with n hn
  exact ⟨bot_def ▸ bot_le, leftPt_lt_rightPt.mpr (le_of_lt hn)⟩

/-- Since $\{1+\}$ is open in $\widehat{I}$, the neighborhood filter at $1+$ is principal. -/
@[simp, grind =]
theorem nhds_rightPt_one : 𝓝 (rightPt 1) = pure (rightPt 1) :=
  le_antisymm (fun _ hU ↦ mem_of_superset
    (isOpen_singleton_rightPt_one.mem_nhds rfl) (singleton_subset_iff.mpr hU))
    (pure_le_nhds _)

/-! #### Zero-dimensionality, separability, and first-countability of $\widehat{I}$ -/

/-- $\widehat{I}$ is zero-dimensional, since every point admits a clopen interval neighborhood
basis (and hence $\widehat{I}$ is also totally disconnected). -/
instance instZeroDimensionalSpace : ZeroDimensionalSpace SplitUnitInterval := by
  refine ZeroDimensionalSpace.of_hasBasis fun x ↦ ?_
  rcases eq_rightPt_or_leftPt x with ⟨t, rfl⟩ | ⟨t, ht, rfl⟩
  · rcases (unitInterval.le_one' (t := t)).lt_or_eq with ht | rfl
    · exact ⟨I, fun u ↦ t < u, fun u ↦ Set.Ico (rightPt t) (rightPt u),
        fun u _ ↦ isClopen_Ico_rightPt t u, hasBasis_nhds_rightPt_of_lt_one ht⟩
    · refine ⟨Unit, fun _ ↦ True, fun _ ↦ {rightPt 1},
        fun _ _ ↦ isClopen_singleton_rightPt_one, ?_⟩
      rw [nhds_rightPt_one]
      exact hasBasis_pure (rightPt 1)
  · exact ⟨{s : I // 0 < s}, fun s ↦ s.1 < t,
      fun s ↦ Set.Ioc (leftPt s.1 s.2) (leftPt t ht),
      fun s _ ↦ isClopen_Ioc_leftPt s.2 ht, hasBasis_nhds_leftPt t ht⟩

/-- $\widehat{I}$ is separable. -/
instance instSeparableSpace : SeparableSpace SplitUnitInterval := by
  obtain ⟨D, hDcnt, hDdense⟩ := exists_countable_dense I
  refine ⟨⟨rightPt '' insert (1 : I) D, (hDcnt.insert 1).image rightPt, ?_⟩⟩
  rw [dense_iff_inter_open]
  rintro U hUo ⟨x, hxU⟩
  rcases eq_rightPt_or_leftPt x with ⟨t, rfl⟩ | ⟨t, ht, rfl⟩
  · rcases (unitInterval.le_one' (t := t)).lt_or_eq with ht | rfl
    · obtain ⟨u, htu, huU⟩ := (hasBasis_nhds_rightPt_of_lt_one ht).mem_iff.mp (hUo.mem_nhds hxU)
      obtain ⟨r, htr, hru⟩ := exists_between htu
      obtain ⟨q, hqIoo, hqD⟩ :=
        dense_iff_inter_open.mp hDdense (Set.Ioo t u) isOpen_Ioo ⟨r, htr, hru⟩
      exact ⟨rightPt q, huU ⟨rightPt_le_rightPt.mpr hqIoo.1.le, rightPt_lt_rightPt.mpr hqIoo.2⟩,
        mem_image_of_mem _ (Or.inr hqD)⟩
    · exact ⟨rightPt 1, hxU, mem_image_of_mem _ (Or.inl rfl)⟩
  · obtain ⟨s, hst, hsU⟩ := (hasBasis_nhds_leftPt t ht).mem_iff.mp (hUo.mem_nhds hxU)
    obtain ⟨r, hsr, hrt⟩ := exists_between hst
    obtain ⟨q, hqIoo, hqD⟩ :=
      dense_iff_inter_open.mp hDdense (Set.Ioo s.1 t) isOpen_Ioo ⟨r, hsr, hrt⟩
    exact ⟨rightPt q, hsU ⟨leftPt_lt_rightPt.mpr hqIoo.1.le, rightPt_le_leftPt.mpr hqIoo.2⟩,
      mem_image_of_mem _ (Or.inr hqD)⟩

/-- $\widehat{I}$ is first-countable. -/
instance instFirstCountableTopology : FirstCountableTopology SplitUnitInterval where
  nhds_generated_countable x := by
    obtain ⟨D, hDcnt, hDdense⟩ := exists_countable_dense I
    rcases eq_rightPt_or_leftPt x with ⟨t, rfl⟩ | ⟨t, ht, rfl⟩
    · rcases (unitInterval.le_one' (t := t)).lt_or_eq with ht | rfl
      · have hbasis : (𝓝 (rightPt t)).HasBasis (fun q : ↥D ↦ t < q.1)
            (fun q ↦ Set.Ico (rightPt t) (rightPt q.1)) := by
          refine (hasBasis_nhds_rightPt_of_lt_one ht).to_hasBasis' ?_ ?_
          · intro u htu
            obtain ⟨r, htr, hru⟩ := exists_between htu
            obtain ⟨q, hqIoo, hqD⟩ :=
              dense_iff_inter_open.mp hDdense (Set.Ioo t u) isOpen_Ioo ⟨r, htr, hru⟩
            exact ⟨⟨q, hqD⟩, hqIoo.1, Ico_subset_Ico_right (rightPt_le_rightPt.mpr hqIoo.2.le)⟩
          · intro q hq
            exact (isClopen_Ico_rightPt t q.1).isOpen.mem_nhds ⟨le_rfl, rightPt_lt_rightPt.mpr hq⟩
        have : Countable ↥D := hDcnt.to_subtype
        exact hbasis.isCountablyGenerated
      · rw [nhds_rightPt_one]
        infer_instance
    · let Dpos : Set I := {q ∈ D | 0 < q}
      have hDpos_cnt : Dpos.Countable := hDcnt.mono fun _ h ↦ h.1
      have hbasis : (𝓝 (leftPt t ht)).HasBasis (fun q : ↥Dpos ↦ q.1 < t)
          (fun q ↦ Set.Ioc (leftPt q.1 q.2.2) (leftPt t ht)) := by
        refine (hasBasis_nhds_leftPt t ht).to_hasBasis' ?_ ?_
        · intro s hst
          obtain ⟨r, hsr, hrt⟩ := exists_between hst
          obtain ⟨q, hqIoo, hqD⟩ :=
            dense_iff_inter_open.mp hDdense (Set.Ioo s.1 t) isOpen_Ioo ⟨r, hsr, hrt⟩
          have hq_pos : 0 < q := lt_trans s.2 hqIoo.1
          exact ⟨⟨q, hqD, hq_pos⟩, hqIoo.2,
            Ioc_subset_Ioc_left (leftPt_le_leftPt.mpr hqIoo.1.le)⟩
        · intro q hq
          exact (isClopen_Ioc_leftPt q.2.2 ht).isOpen.mem_nhds ⟨leftPt_lt_leftPt.mpr hq, le_rfl⟩
      have : Countable ↥Dpos := hDpos_cnt.to_subtype
      exact hbasis.isCountablyGenerated

/-! #### Natural extension of functions $[0, 1] \to E$ to $\widehat{I}$ -/

/-- Natural extension of a function $f : [0, 1] \to E$ to $\widehat{I}$, mapping $t+$ to $f(t)$
and $t-$ ($t > 0$) to `Function.leftLim f t`. -/
@[expose] noncomputable def extend {E : Type*} [TopologicalSpace E] (f : I → E)
    (x : SplitUnitInterval) : E :=
  if x.isRight then f x.time else Function.leftLim f x.time

lemma extend_def {E : Type*} [TopologicalSpace E] (f : I → E) (x : SplitUnitInterval) :
    extend f x = if x.isRight then f x.time else Function.leftLim f x.time := rfl

@[simp, grind =]
lemma extend_rightPt {E : Type*} [TopologicalSpace E] (f : I → E) (t : I) :
    extend f (rightPt t) = f t := rfl

@[simp, grind =]
lemma extend_leftPt {E : Type*} [TopologicalSpace E] (f : I → E) (t : I) (ht : 0 < t) :
    extend f (leftPt t ht) = Function.leftLim f t := rfl

/-- The range of `SplitUnitInterval.extend f` on $\widehat{I}$ is
$f([0, 1]) \cup \{f(t-) : t \in (0, 1]\}$. -/
theorem range_extend_eq {E : Type*} [TopologicalSpace E] (f : I → E) :
    Set.range (extend f) = Set.range f ∪ {y : E | ∃ t : I, 0 < t ∧ y = Function.leftLim f t} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rcases eq_rightPt_or_leftPt x with ⟨t, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨t, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro (⟨t, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨rightPt t, rfl⟩
    · exact ⟨leftPt t ht, rfl⟩

/-! #### Density and subspace topology of $\{t+ : t \in [0, 1]\}$ -/

/-- The embedded unit interval $\{t+ : t \in [0, 1]\}$ is dense in $\widehat{I}$. -/
theorem denseRange_rightPt : DenseRange rightPt := by
  intro x
  rcases eq_rightPt_or_leftPt x with ⟨t, rfl⟩ | ⟨t, ht, rfl⟩
  · exact subset_closure ⟨t, rfl⟩
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_unitInterval ht
    exact mem_closure_of_tendsto (tendsto_rightPt_nhdsLT ht)
      (Filter.Eventually.of_forall fun s ↦ ⟨s, rfl⟩)

/-- The canonical inclusion $t \mapsto t+$ from $[0, 1]$ (with its standard topology) into
$\widehat{I}$ is not continuous. -/
theorem not_continuous_rightPt : ¬ Continuous rightPt := by
  intro hc
  have hpre : rightPt ⁻¹' {rightPt 1} = {(1 : I)} := by
    ext t
    simp
  have hclopen : IsClopen ({(1 : I)} : Set I) :=
    ⟨isClosed_singleton, hpre ▸ isOpen_singleton_rightPt_one.preimage hc⟩
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · exact Set.singleton_ne_empty (1 : I) hempty
  · have hzero : (0 : I) ∈ ({(1 : I)} : Set I) := huniv.symm ▸ Set.mem_univ 0
    exact zero_ne_one (Set.mem_singleton_iff.mp hzero)

/-- The subspace topology induced on $[0, 1]$ via $t \mapsto t+ \in \widehat{I}$ differs from the
standard topology on $[0, 1]$. -/
theorem induced_rightPt_ne :
    TopologicalSpace.induced rightPt inferInstance ≠
      (inferInstance : TopologicalSpace I) := by
  intro heq
  exact not_continuous_rightPt (continuous_iff_le_induced.mpr heq.symm.le)

end SplitUnitInterval

/-! #### Density, subspace topology, and non-metrizability of $\widehat{I}$ -/

/-- The embedded unit interval $\{t+ : t \in [0, 1]\}$ is dense in $\widehat{I}$. -/
theorem denseRange_rightPt : DenseRange SplitUnitInterval.rightPt :=
  SplitUnitInterval.denseRange_rightPt

/-- The canonical inclusion $t \mapsto t+$ from $[0, 1]$ (with its standard topology) into
$\widehat{I}$ is not continuous. -/
theorem not_continuous_rightPt : ¬ Continuous SplitUnitInterval.rightPt :=
  SplitUnitInterval.not_continuous_rightPt

/-- The subspace topology induced on $[0, 1]$ via $t \mapsto t+ \in \widehat{I}$ differs from the
standard topology on $[0, 1]$. -/
theorem induced_rightPt_ne :
    TopologicalSpace.induced SplitUnitInterval.rightPt inferInstance ≠
      (inferInstance : TopologicalSpace I) :=
  SplitUnitInterval.induced_rightPt_ne

/-- $\widehat{I}$ is not second-countable. -/
theorem not_secondCountableTopology_splitUnitInterval :
    ¬ SecondCountableTopology SplitUnitInterval := by
  intro _
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis SplitUnitInterval
  let toI : Set.Ioo (0 : ℝ) 1 → I := fun t ↦ ⟨t.1, t.2.1.le, t.2.2.le⟩
  have hex : ∀ t : Set.Ioo (0 : ℝ) 1, ∃ U : ↥B,
      SplitUnitInterval.rightPt (toI t) ∈ U.1 ∧
        U.1 ⊆ Set.Ici (SplitUnitInterval.rightPt (toI t)) := by
    intro t
    obtain ⟨U, hUB, htU, hUsub⟩ := hBbasis.exists_subset_of_mem_open
      Set.self_mem_Ici (SplitUnitInterval.isClopen_Ici_rightPt (toI t)).isOpen
    exact ⟨⟨U, hUB⟩, htU, hUsub⟩
  choose f hf_mem hf_sub using hex
  have hle_of_eq : ∀ {a b : Set.Ioo (0 : ℝ) 1}, f a = f b → (b : ℝ) ≤ (a : ℝ) := by
    intro a b hab
    have hmem : SplitUnitInterval.rightPt (toI a) ∈ Set.Ici (SplitUnitInterval.rightPt (toI b)) :=
      hf_sub b (hab ▸ hf_mem a)
    exact Subtype.coe_le_coe.mpr (SplitUnitInterval.rightPt_le_rightPt.mp hmem)
  have hfinj : Function.Injective f := fun a b hab ↦
    Subtype.ext (le_antisymm (hle_of_eq hab.symm) (hle_of_eq hab))
  have : Countable ↥B := hBcnt.to_subtype
  have hcnt : Countable (Set.Ioo (0 : ℝ) 1) := hfinj.countable
  have hIoo_cnt : (Set.Ioo (0 : ℝ) 1).Countable := Set.countable_coe_iff.mp hcnt
  have hle : (1 : ℝ) ≤ 0 := Cardinal.Real.Ioo_countable_iff.mp hIoo_cnt
  exact not_lt_of_ge hle zero_lt_one

/-- $\widehat{I}$ is not pseudometrizable. -/
theorem not_pseudoMetrizableSpace_splitUnitInterval :
    ¬ PseudoMetrizableSpace SplitUnitInterval := by
  intro _
  exact not_secondCountableTopology_splitUnitInterval inferInstance

/-- $\widehat{I}$ is not metrizable. -/
theorem not_metrizableSpace_splitUnitInterval :
    ¬ MetrizableSpace SplitUnitInterval :=
  fun _ ↦ not_pseudoMetrizableSpace_splitUnitInterval inferInstance

end TopologicalSpace
