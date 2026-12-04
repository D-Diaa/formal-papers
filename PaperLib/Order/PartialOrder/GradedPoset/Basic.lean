module

public import PaperLib.Order.Lattice.ModularHeightTwo
public import PaperLib.Order.MobiusInversion.CrapoComplement
public import Mathlib.Data.Finset.Grade
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Order.Catenary

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Graded Posets, Rank Functions, and Finite-Type $\mathbb{N}$-Graded Orders

Intrinsic rank theory on catenary partial orders with bottom (`PaperLib.Order.gradedRank`),
equivalence with `GradeMinOrder ℕ`, finite-type $\mathbb{N}$-graded posets
(`PaperLib.Order.IsFiniteTypeNatGraded`), finite graded poset characterization via maximal-chain
length, canonical models (`Finset (Fin n)`, `ModularM (Fin n)`, `Fin n → ℕ`), and sharpness
counterexamples (`Order.CrapoPentagon`, `Fin 0 → ℕ`, `Bool`, `PaperLib.Order.InfiniteRayFan`).

## Main definitions

- `PaperLib.Order.gradedRank`: intrinsic rank function on a catenary partial order with bottom.
- `PaperLib.Order.toGradeMinOrder`: `GradeMinOrder ℕ` structure induced by
  `PaperLib.Order.gradedRank`.
- `PaperLib.Order.IsFiniteTypeNatGraded`: catenary partial orders with bottom, no maximal
  elements, and finite rank layers.
- `PaperLib.Order.rankFinset`, `PaperLib.Order.locallyFiniteOrderOfFiniteTypeNatGraded`: rank
  layers as finsets and the induced `LocallyFiniteOrder` instance.
- `PaperLib.ModularM.toGradeMinOrder`, `PaperLib.Order.piNatGradeMinOrder`,
  `PaperLib.Order.InfiniteRayFan`: canonical grading models and sharpness witness.

## Main results

- Rank API (`PaperLib.Order.gradedRank_eq_length_of_covBy`, `PaperLib.Order.gradedRank_bot`,
  `PaperLib.Order.gradedRank_eq_krullDim_Icc`, `PaperLib.Order.gradedRank_strictMono`,
  `PaperLib.CovBy.gradedRank_eq_succ`, `PaperLib.Order.covBy_iff_le_and_gradedRank_eq_succ`,
  `PaperLib.Order.gradedRank_eq_zero_iff`, `PaperLib.Order.gradedRank_eq_one_iff_isAtom`,
  `PaperLib.Order.exists_covBy_of_gradedRank_eq_succ`, `PaperLib.OrderIso.map_gradedRank`,
  `PaperLib.Order.gradedRank_Ici`, `PaperLib.Order.gradedRank_Icc`,
  `PaperLib.Order.gradedRank_Iic`) and `GradeMinOrder ℕ` bridge
  (`PaperLib.Order.isCatenary_of_gradeOrder`, `PaperLib.Order.isCatenary_of_gradeMinOrder`,
  `PaperLib.Order.grade_eq_gradedRank`).
- Finite-type $\mathbb{N}$-graded posets (`PaperLib.Order.isFiniteTypeNatGraded_iff_maximalChain`,
  `PaperLib.Order.infinite_of_isFiniteTypeNatGraded`,
  `PaperLib.Order.countable_of_isFiniteTypeNatGraded`,
  `PaperLib.Order.finite_Icc_of_isFiniteTypeNatGraded`, `PaperLib.OrderIso.isFiniteTypeNatGraded`,
  `PaperLib.OrderIso.map_rankFinset`, `PaperLib.Set.Ici.isFiniteTypeNatGraded`,
  `PaperLib.Order.exists_covBy_succ_of_isFiniteTypeNatGraded`,
  `PaperLib.Order.exists_covBy_of_rank_succ`).
- Finite characterization (`PaperLib.Order.isCatenary_iff_maximalChain_length`,
  `PaperLib.Order.isCatenary_iff_flag_card_eq`), canonical models (`Finset`, `ModularM`,
  `PaperLib.Order.isFiniteTypeNatGraded_piNat`, `PaperLib.Order.isFiniteTypeNatGraded_finFun`,
  `PaperLib.Order.gradedRank_finFun`), and sharpness witnesses
  (`PaperLib.Order.not_isCatenary_crapoPentagon`,
  `PaperLib.Order.not_isFiniteTypeNatGraded_fin_zero_fun`,
  `PaperLib.Order.not_isFiniteTypeNatGraded_bool`,
  `PaperLib.Order.not_isFiniteTypeNatGraded_infiniteRayFan`).

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012.
-/

public section

open TauCeti.Order

open scoped Finset

namespace PaperLib

/-! ### 1. Intrinsic Rank Function on Catenary Partial Orders with Bottom -/

namespace Order

section GradedRank

variable {P : Type*} [PartialOrder P] [OrderBot P] [IsCatenary P]

/-- The intrinsic rank `gradedRank x` of an element `x` in a catenary partial order with least
element `⊥`, defined as the length of any saturated covering chain from `⊥` to `x`. -/
@[expose]
noncomputable def gradedRank (x : P) : ℕ :=
  (IsCatenary.exists_covBy_series (bot_le : (⊥ : P) ≤ x)).choose.length

/-- Definitional unfolding of `PaperLib.Order.gradedRank`. -/
theorem gradedRank_def (x : P) :
    gradedRank x = (IsCatenary.exists_covBy_series (bot_le : (⊥ : P) ≤ x)).choose.length := rfl

/-- Every saturated covering chain from `⊥` to `x` has length equal to `gradedRank x`. -/
theorem gradedRank_eq_length_of_covBy {x : P}
    (s : RelSeries {(a, b) : P × P | a ⋖ b}) (hhead : s.head = ⊥) (hlast : s.last = x) :
    gradedRank x = s.length :=
  have hs := (IsCatenary.exists_covBy_series (bot_le : (⊥ : P) ≤ x)).choose_spec
  IsCatenary.length_eq_of_covBy (hs.1.trans hhead.symm) (hs.2.trans hlast.symm)

/-- The least element `⊥` has rank `0`. -/
@[simp]
theorem gradedRank_bot : gradedRank (⊥ : P) = 0 :=
  gradedRank_eq_length_of_covBy (RelSeries.singleton _ (⊥ : P)) rfl rfl

/-- The Krull dimension of the principal interval `[⊥, x]` equals `gradedRank x`. -/
theorem gradedRank_eq_krullDim_Icc (x : P) :
    _root_.Order.krullDim (Set.Icc (⊥ : P) x) = gradedRank x := by
  let s := (IsCatenary.exists_covBy_series (bot_le : (⊥ : P) ≤ x)).choose
  have hs := (IsCatenary.exists_covBy_series (bot_le : (⊥ : P) ≤ x)).choose_spec
  have hdim : _root_.Order.krullDim (Set.Icc s.head s.last) = s.length :=
    IsCatenary.krullDim_Icc_eq_length s
  rwa [hs.1, hs.2] at hdim

/-- Along any saturated covering chain `s`, `gradedRank s.last = gradedRank s.head + s.length`. -/
theorem gradedRank_add_length_of_covBy (s : RelSeries {(a, b) : P × P | a ⋖ b}) :
    gradedRank s.last = gradedRank s.head + s.length := by
  obtain ⟨t, ht_head, ht_last⟩ := IsCatenary.exists_covBy_series (bot_le : (⊥ : P) ≤ s.head)
  have hconcat := gradedRank_eq_length_of_covBy (x := s.last) (t.smash s ht_last)
    (by simp [ht_head]) (by simp)
  rwa [RelSeries.smash_length, ← gradedRank_eq_length_of_covBy t ht_head ht_last] at hconcat

private lemma pos_length_of_head_lt_last {Q : Type*} [PartialOrder Q]
    {s : RelSeries {(a, b) : Q × Q | a ⋖ b}} (h : s.head < s.last) : 0 < s.length :=
  by_contra fun h0 ↦ h.ne (congrArg s (Fin.ext (by simp [Nat.eq_zero_of_not_pos h0])))

/-- `PaperLib.Order.gradedRank` is strictly monotone. -/
theorem gradedRank_strictMono : StrictMono (gradedRank : P → ℕ) := fun a b hab ↦ by
  obtain ⟨s, hs_head, hs_last⟩ := IsCatenary.exists_covBy_series hab.le
  have hadd := gradedRank_add_length_of_covBy s
  have hpos := pos_length_of_head_lt_last (hs_head.symm ▸ hs_last.symm ▸ hab)
  rw [hs_head, hs_last] at hadd; omega

/-- `PaperLib.Order.gradedRank` is monotone. -/
theorem gradedRank_mono : Monotone (gradedRank : P → ℕ) := gradedRank_strictMono.monotone

end GradedRank
end Order

namespace CovBy
variable {P : Type*} [PartialOrder P] [OrderBot P] [IsCatenary P]

/-- If `a ⋖ b` in a catenary partial order with `⊥`, then `gradedRank b = gradedRank a + 1`. -/
theorem gradedRank_eq_succ {a b : P} (h : a ⋖ b) : Order.gradedRank b = Order.gradedRank a + 1 :=
  Order.gradedRank_add_length_of_covBy ((RelSeries.singleton _ a).snoc b h)

end CovBy

namespace Order
section GradedRankExtra
variable {P : Type*} [PartialOrder P] [OrderBot P] [IsCatenary P]

/-- In a catenary partial order with `⊥`, `a ⋖ b` iff `a ≤ b` and `gradedRank b = gradedRank a + 1`.
-/
theorem covBy_iff_le_and_gradedRank_eq_succ {a b : P} :
    a ⋖ b ↔ a ≤ b ∧ gradedRank b = gradedRank a + 1 :=
  ⟨fun h ↦ ⟨h.le, PaperLib.CovBy.gradedRank_eq_succ h⟩, fun ⟨hab, hrank⟩ ↦
    ⟨hab.lt_of_ne fun h ↦ by subst h; omega, fun c hac hcb ↦ by
      have h1 := gradedRank_strictMono hac; have h2 := gradedRank_strictMono hcb; omega⟩⟩

/-- In a catenary partial order with `⊥`, `a ⋖ b` iff `a < b` and `gradedRank b = gradedRank a + 1`.
-/
theorem covBy_iff_lt_and_gradedRank_eq_succ {a b : P} :
    a ⋖ b ↔ a < b ∧ gradedRank b = gradedRank a + 1 := by
  rw [covBy_iff_le_and_gradedRank_eq_succ]
  exact ⟨fun ⟨hle, hr⟩ ↦ ⟨hle.lt_of_ne fun h ↦ by subst h; omega, hr⟩,
    fun ⟨hlt, hr⟩ ↦ ⟨hlt.le, hr⟩⟩

/-- An element has `gradedRank` equal to `0` iff it equals `⊥`. -/
@[simp]
theorem gradedRank_eq_zero_iff {x : P} : gradedRank x = 0 ↔ x = ⊥ := by
  refine ⟨fun hx ↦ by_contra fun hne ↦ ?_, fun hx ↦ hx ▸ gradedRank_bot⟩
  have hr := gradedRank_strictMono (bot_lt_iff_ne_bot.mpr hne); rw [gradedRank_bot, hx] at hr
  exact lt_irrefl 0 hr

/-- An element has positive `gradedRank` iff it is distinct from `⊥`. -/
theorem gradedRank_pos_iff_ne_bot {x : P} : 0 < gradedRank x ↔ x ≠ ⊥ := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, gradedRank_eq_zero_iff]

/-- An element has `gradedRank` equal to `1` iff it is an atom. -/
@[simp]
theorem gradedRank_eq_one_iff_isAtom {x : P} : gradedRank x = 1 ↔ IsAtom x := by
  simpa [← bot_covBy_iff] using (covBy_iff_le_and_gradedRank_eq_succ (a := (⊥ : P)) (b := x)).symm

/-- Every element of rank `n + 1` covers some element of rank `n`. -/
theorem exists_covBy_of_gradedRank_eq_succ {x : P} {n : ℕ} (hx : gradedRank x = n + 1) :
    ∃ y : P, y ⋖ x ∧ gradedRank y = n := by
  obtain ⟨s, hs_head, hs_last⟩ := IsCatenary.exists_covBy_series (bot_le : (⊥ : P) ≤ x)
  have hlen : s.length = n + 1 := by rw [← gradedRank_eq_length_of_covBy s hs_head hs_last, hx]
  let i : Fin s.length := ⟨n, by omega⟩
  have hlast : s i.succ = x := by
    rw [show i.succ = Fin.last s.length from Fin.ext (by simp [i, hlen])]; exact hs_last
  have hstep := hlast ▸ s.step i
  have hr := PaperLib.CovBy.gradedRank_eq_succ hstep
  exact ⟨s i.castSucc, hstep, by omega⟩

/-- In a catenary partial order, `a < b` factors through an element covering `a` below `b`. -/
theorem exists_covBy_le_of_lt_of_isCatenary {Q : Type*} [PartialOrder Q] [IsCatenary Q]
    {a b : Q} (hab : a < b) : ∃ c : Q, a ⋖ c ∧ c ≤ b := by
  obtain ⟨s, hs_head, hs_last⟩ := IsCatenary.exists_covBy_series hab.le
  let i : Fin s.length := ⟨0, pos_length_of_head_lt_last (hs_head.symm ▸ hs_last.symm ▸ hab)⟩
  let t : LTSeries Q := s.map ⟨id, fun h ↦ _root_.CovBy.lt h⟩
  have hlt := t.monotone (Fin.le_last i.succ)
  change s i.succ ≤ s (Fin.last s.length) at hlt; rw [RelSeries.apply_last, hs_last] at hlt
  exact ⟨s i.succ, by simpa [i, RelSeries.apply_zero, hs_head] using s.step i, hlt⟩

/-- In a catenary partial order, `a < b` factors through an element covered by `b` above `a`. -/
theorem exists_le_covBy_of_lt_of_isCatenary {Q : Type*} [PartialOrder Q] [IsCatenary Q]
    {a b : Q} (hab : a < b) : ∃ c : Q, a ≤ c ∧ c ⋖ b := by
  obtain ⟨s, hs_head, hs_last⟩ := IsCatenary.exists_covBy_series hab.le
  have hpos := pos_length_of_head_lt_last (hs_head.symm ▸ hs_last.symm ▸ hab)
  let i : Fin s.length := ⟨s.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hlast : s i.succ = b := by
    rw [show i.succ = Fin.last s.length from Fin.ext (by simp [i]; omega)]; exact hs_last
  let t : LTSeries Q := s.map ⟨id, fun h ↦ _root_.CovBy.lt h⟩
  have hmon := t.monotone (Fin.zero_le i.castSucc)
  change s 0 ≤ s i.castSucc at hmon; rw [RelSeries.apply_zero, hs_head] at hmon
  exact ⟨s i.castSucc, hmon, by simpa [hlast] using s.step i⟩

/-- Every catenary partial order is strongly atomic. -/
theorem isStronglyAtomic_of_isCatenary (Q : Type*) [PartialOrder Q] [IsCatenary Q] :
    IsStronglyAtomic Q := ⟨fun _ _ hab ↦ exists_covBy_le_of_lt_of_isCatenary hab⟩

/-- Every catenary partial order with `⊥` is atomic. -/
theorem isAtomic_of_isCatenary : IsAtomic P :=
  let _ : IsStronglyAtomic P := isStronglyAtomic_of_isCatenary P
  inferInstance

end GradedRankExtra

end Order

namespace OrderIso

/-- Order isomorphisms preserve `PaperLib.Order.gradedRank`. -/
@[simp]
theorem map_gradedRank {P Q : Type*} [PartialOrder P] [OrderBot P] [IsCatenary P]
    [PartialOrder Q] [OrderBot Q] [IsCatenary Q] (e : P ≃o Q) (x : P) :
    Order.gradedRank (e x) = Order.gradedRank x := by
  obtain ⟨s, hs_head, hs_last⟩ := IsCatenary.exists_covBy_series (bot_le : (⊥ : P) ≤ x)
  let g : SetRel.Hom {(a, b) : P × P | a ⋖ b} {(a, b) : Q × Q | a ⋖ b} :=
    ⟨e, fun h ↦ (apply_covBy_apply_iff e).2 h⟩
  have hs' := Order.gradedRank_eq_length_of_covBy (x := e x) (s.map g)
    (by simp [g, hs_head]) (by simp [g, hs_last])
  simpa [g, Order.gradedRank_eq_length_of_covBy s hs_head hs_last] using hs'

end OrderIso

namespace Order

section Intervals

variable {P : Type*} [PartialOrder P]

private lemma gradedRank_coe_ordConnected [OrderBot P] [IsCatenary P] {U : Set P}
    (hU : U.OrdConnected) [OrderBot U] (x : U) :
    gradedRank (x : P) = gradedRank ((⊥ : U) : P) + gradedRank x := by
  obtain ⟨s, hs_head, hs_last⟩ := IsCatenary.exists_covBy_series (bot_le : (⊥ : U) ≤ x)
  let f : U ↪o P := OrderEmbedding.subtype (· ∈ U)
  have hf : (Set.range f).OrdConnected := by
    rw [OrderEmbedding.coe_subtype, Subtype.range_coe]; exact hU
  let g : SetRel.Hom {(a, b) : U × U | a ⋖ b} {(a, b) : P × P | a ⋖ b} :=
    ⟨f, fun h ↦ _root_.CovBy.image f h hf⟩
  have hadd := gradedRank_add_length_of_covBy (s.map g)
  have h1 : (s.map g).head = ((⊥ : U) : P) := by simpa [g, f] using congrArg Subtype.val hs_head
  have h2 : (s.map g).last = x.1 := by simpa [g, f] using congrArg Subtype.val hs_last
  rw [h1, h2, RelSeries.map_length, ← gradedRank_eq_length_of_covBy s hs_head hs_last] at hadd
  exact hadd

/-- In a catenary partial order with `⊥`, the intrinsic rank of `x` in `Set.Ici p` equals
`gradedRank x.1 - gradedRank p`. -/
theorem gradedRank_Ici [OrderBot P] [IsCatenary P] (p : P) (x : Set.Ici p) :
    gradedRank x = gradedRank x.1 - gradedRank p := by
  have h := gradedRank_coe_ordConnected Set.ordConnected_Ici x
  change gradedRank (x : P) = gradedRank p + gradedRank x at h; omega

/-- Ambient rank decomposition on `Set.Ici p`. -/
theorem gradedRank_coe_Ici [OrderBot P] [IsCatenary P] (p : P) (x : Set.Ici p) :
    gradedRank (x : P) = gradedRank p + gradedRank x :=
  gradedRank_coe_ordConnected Set.ordConnected_Ici x

/-- Ambient rank decomposition on `Set.Icc a b`. -/
theorem gradedRank_coe_Icc [OrderBot P] [IsCatenary P] {a b : P} [Fact (a ≤ b)]
    (x : Set.Icc a b) : gradedRank (x : P) = gradedRank a + gradedRank x :=
  gradedRank_coe_ordConnected Set.ordConnected_Icc x

/-- Intrinsic rank of `x` in `Set.Icc a b` equals `gradedRank x.1 - gradedRank a`. -/
theorem gradedRank_Icc [OrderBot P] [IsCatenary P] {a b : P} [Fact (a ≤ b)] (x : Set.Icc a b) :
    gradedRank x = gradedRank x.1 - gradedRank a := by rw [gradedRank_coe_Icc x]; omega

/-- Top element of `Set.Icc a b` has rank `gradedRank b - gradedRank a`. -/
theorem gradedRank_top_Icc [OrderBot P] [IsCatenary P] {a b : P} [Fact (a ≤ b)] :
    gradedRank (⊤ : Set.Icc a b) = gradedRank b - gradedRank a := gradedRank_Icc _

/-- In a catenary partial order with `⊥`, intrinsic rank in `Set.Iic b` agrees with `gradedRank`. -/
@[simp] theorem gradedRank_Iic [OrderBot P] [IsCatenary P] (b : P) (x : Set.Iic b) :
    gradedRank x = gradedRank (x : P) := by
  have h := gradedRank_coe_ordConnected Set.ordConnected_Iic x
  change gradedRank (x : P) = gradedRank (⊥ : P) + gradedRank x at h
  rw [gradedRank_bot, zero_add] at h; exact h.symm

end Intervals

/-! ### 2. Bridge to Mathlib's `GradeMinOrder ℕ P` -/

section GradeBridge

/-- Every catenary partial order with `⊥` admits a `GradeMinOrder ℕ P` structure given by
`PaperLib.Order.gradedRank` (not an instance, avoiding typeclass diamonds). -/
@[expose, instance_reducible]
noncomputable def toGradeMinOrder (P : Type*) [PartialOrder P] [OrderBot P] [IsCatenary P] :
    GradeMinOrder ℕ P where
  grade := gradedRank
  grade_strictMono := gradedRank_strictMono
  covBy_grade _ _ h := Nat.covBy_iff_add_one_eq.mpr (PaperLib.CovBy.gradedRank_eq_succ h).symm
  isMin_grade a ha := by rw [ha.eq_bot, gradedRank_bot]; exact isMin_bot

/-- Evaluation of `grade` under `PaperLib.Order.toGradeMinOrder`. -/
@[simp] theorem toGradeMinOrder_grade {P : Type*} [PartialOrder P] [OrderBot P] [IsCatenary P]
    (x : P) : @grade ℕ P _ _ (toGradeMinOrder P).toGradeOrder x = gradedRank x := rfl

private lemma grade_last_eq_add_length {P : Type*} [PartialOrder P] [GradeOrder ℕ P]
    (s : RelSeries {(x, y) : P × P | x ⋖ y}) : grade ℕ s.last = grade ℕ s.head + s.length := by
  induction hn : s.length generalizing s with
  | zero => rw [show s.last = s.head from congrArg s (Fin.ext (by simp [hn])), add_zero]
  | succ n ih =>
    have hpos : s.length ≠ 0 := by omega
    have h01 : s.head ⋖ (s.tail hpos).head := by
      have h := s.step ⟨0, Nat.pos_of_ne_zero hpos⟩
      have e : (Fin.succ ⟨0, Nat.pos_of_ne_zero hpos⟩ : Fin (s.length + 1)) = 1 :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < s.length + 1 by omega)])
      rw [e] at h; rwa [RelSeries.head_tail]
    have hcov := Nat.covBy_iff_add_one_eq.mp (h01.grade ℕ)
    have htail := ih (s.tail hpos) (by simp [hn])
    rw [RelSeries.last_tail] at htail; rw [htail, ← hcov]; omega

/-- Any `ℕ`-graded partial order (`GradeOrder ℕ P`) is catenary. -/
theorem isCatenary_of_gradeOrder (P : Type*) [PartialOrder P] [GradeOrder ℕ P] : IsCatenary P where
  exists_length_le a b := ⟨grade ℕ b - grade ℕ a, fun s hsa hsb ↦ by
    have hnat := (s.map (grade ℕ) grade_strictMono).head_add_length_le_nat
    simp only [LTSeries.head_map, LTSeries.last_map, LTSeries.map_length, hsa, hsb] at hnat
    omega⟩
  length_eq_of_covBy {s t} hst hst' := by
    have hs := grade_last_eq_add_length s; have ht := grade_last_eq_add_length t
    rw [hst, hst'] at hs; omega

/-- Any partial order equipped with `GradeMinOrder ℕ P` is catenary. -/
theorem isCatenary_of_gradeMinOrder (P : Type*) [PartialOrder P] [GradeMinOrder ℕ P] :
    IsCatenary P := isCatenary_of_gradeOrder P

/-- Uniqueness of `ℕ`-grading: in any catenary partial order with `⊥` and `[GradeMinOrder ℕ P]`,
`grade ℕ x` coincides with `gradedRank x`. -/
theorem grade_eq_gradedRank {P : Type*} [PartialOrder P] [OrderBot P] [GradeMinOrder ℕ P]
    [IsCatenary P] (x : P) : grade ℕ x = gradedRank x := by
  obtain ⟨s, hs_head, hs_last⟩ := IsCatenary.exists_covBy_series (bot_le : (⊥ : P) ≤ x)
  have h1 := grade_last_eq_add_length s; have h2 := gradedRank_eq_length_of_covBy s hs_head hs_last
  rw [hs_head, hs_last, grade_bot, bot_eq_zero, zero_add] at h1; rw [h1, h2]

end GradeBridge

/-! ### 3. Finite-Type $\mathbb{N}$-Graded Posets -/

/-- A partial order `P` with `⊥` is *finite-type $\mathbb{N}$-graded* if it is catenary, has no
maximal elements (`NoMaxOrder P`), and has finite rank levels `{x : P // gradedRank x = n}`. -/
class IsFiniteTypeNatGraded (P : Type*) [PartialOrder P] [OrderBot P] : Prop where
  /-- `P` is catenary. -/
  toIsCatenary : IsCatenary P
  /-- `P` has no maximal elements. -/
  toNoMaxOrder : NoMaxOrder P
  /-- Every rank layer `{x : P // gradedRank x = n}` is finite. -/
  finite_rank (n : ℕ) : let _ := toIsCatenary; Finite {x : P // gradedRank x = n}

namespace GradedPoset
/-- Scoped `IsCatenary` instance induced by `PaperLib.Order.IsFiniteTypeNatGraded`. -/
scoped instance instIsCatenaryOfIsFiniteTypeNatGraded {P : Type*} [PartialOrder P] [OrderBot P]
    [h : IsFiniteTypeNatGraded P] : IsCatenary P := h.toIsCatenary

/-- Scoped `NoMaxOrder` instance induced by `PaperLib.Order.IsFiniteTypeNatGraded`. -/
scoped instance instNoMaxOrderOfIsFiniteTypeNatGraded {P : Type*} [PartialOrder P] [OrderBot P]
    [h : IsFiniteTypeNatGraded P] : NoMaxOrder P := h.toNoMaxOrder
end GradedPoset

open scoped PaperLib.Order.GradedPoset

/-- The finite set of elements of rank `n` in a finite-type $\mathbb{N}$-graded poset `P`. -/
@[expose]
noncomputable def rankFinset (P : Type*) [PartialOrder P] [OrderBot P] [IsFiniteTypeNatGraded P]
    (n : ℕ) : Finset P :=
  (Set.finite_coe_iff.mp (IsFiniteTypeNatGraded.finite_rank (P := P) n) :
    ({x : P | gradedRank x = n} : Set P).Finite).toFinset

/-- Noncomputable `LocallyFiniteOrder` instance induced by
`PaperLib.Order.IsFiniteTypeNatGraded`. -/
@[expose, instance_reducible]
noncomputable def locallyFiniteOrderOfFiniteTypeNatGraded (P : Type*) [PartialOrder P] [OrderBot P]
    [IsFiniteTypeNatGraded P] : LocallyFiniteOrder P :=
  LocallyFiniteOrder.ofFiniteIcc fun a b ↦ by
    have hsub : Set.Icc a b ⊆ ⋃ n ∈ Finset.range (gradedRank b + 1), {x : P | gradedRank x = n} :=
      fun x ⟨_, hxb⟩ ↦ Set.mem_iUnion₂.mpr
        ⟨gradedRank x, Finset.mem_range.mpr (Nat.lt_succ_of_le (gradedRank_mono hxb)), rfl⟩
    exact ((Finset.finite_toSet _).biUnion fun n _ ↦
      Set.finite_coe_iff.mp (IsFiniteTypeNatGraded.finite_rank (P := P) n)).subset hsub

section FiniteTypeNatGraded

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- Definitional unfolding of `PaperLib.Order.rankFinset`. -/
theorem rankFinset_def [IsFiniteTypeNatGraded P] (n : ℕ) :
    rankFinset P n =
      (Set.finite_coe_iff.mp (IsFiniteTypeNatGraded.finite_rank (P := P) n) :
        ({x : P | gradedRank x = n} : Set P).Finite).toFinset := rfl

/-- Membership in `PaperLib.Order.rankFinset P n` holds iff `gradedRank x = n`. -/
@[simp, grind =]
theorem mem_rankFinset [IsFiniteTypeNatGraded P] {n : ℕ} {x : P} :
    x ∈ rankFinset P n ↔ gradedRank x = n := by
  change x ∈ (Set.finite_coe_iff.mp (IsFiniteTypeNatGraded.finite_rank (P := P) n) :
    ({y : P | gradedRank y = n} : Set P).Finite).toFinset ↔ gradedRank x = n
  rw [Set.Finite.mem_toFinset]; rfl

/-- The rank-`0` finset of a finite-type $\mathbb{N}$-graded poset is `{⊥}`. -/
@[simp]
theorem rankFinset_zero [IsFiniteTypeNatGraded P] : rankFinset P 0 = {(⊥ : P)} := by ext x; simp

/-- Every element of a finite-type $\mathbb{N}$-graded poset is covered by some element of rank one
higher. -/
theorem exists_covBy_succ_of_isFiniteTypeNatGraded [IsFiniteTypeNatGraded P] (x : P) :
    ∃ y : P, x ⋖ y ∧ gradedRank y = gradedRank x + 1 := by
  obtain ⟨z, hxz⟩ := exists_gt x
  obtain ⟨y, hxy, _⟩ := exists_covBy_le_of_lt_of_isCatenary hxz
  exact ⟨y, hxy, PaperLib.CovBy.gradedRank_eq_succ hxy⟩

/-- Every element of `rankFinset P (n + 1)` covers some element of `rankFinset P n`. -/
theorem exists_covBy_of_rank_succ [IsFiniteTypeNatGraded P] {n : ℕ} {x : P}
    (hx : x ∈ rankFinset P (n + 1)) : ∃ y ∈ rankFinset P n, y ⋖ x :=
  let ⟨y, hyx, hy⟩ := exists_covBy_of_gradedRank_eq_succ (mem_rankFinset.mp hx)
  ⟨y, mem_rankFinset.mpr hy, hyx⟩

/-- Every element of `rankFinset P n` is covered by some element of `rankFinset P (n + 1)`. -/
theorem exists_succ_covBy_of_mem_rankFinset [IsFiniteTypeNatGraded P] {n : ℕ} {x : P}
    (hx : x ∈ rankFinset P n) : ∃ y ∈ rankFinset P (n + 1), x ⋖ y :=
  let ⟨y, hxy, hy⟩ := exists_covBy_succ_of_isFiniteTypeNatGraded x
  ⟨y, mem_rankFinset.mpr ((mem_rankFinset.mp hx) ▸ hy), hxy⟩

/-- A finite-type $\mathbb{N}$-graded poset is infinite. -/
theorem infinite_of_isFiniteTypeNatGraded [IsFiniteTypeNatGraded P] : Infinite P := by
  let f : ℕ → P := Nat.rec (⊥ : P) fun _ x ↦ (exists_gt x).choose
  exact Infinite.of_injective f
    (strictMono_nat_of_lt_succ fun n ↦ (exists_gt (f n)).choose_spec).injective

/-- A finite-type $\mathbb{N}$-graded poset is countable. -/
theorem countable_of_isFiniteTypeNatGraded [IsFiniteTypeNatGraded P] : Countable P := by
  have : ∀ n : ℕ, Countable {x : P // gradedRank x = n} := fun n ↦
    let _ := IsFiniteTypeNatGraded.finite_rank (P := P) n; inferInstance
  let f : P → (n : ℕ) × {x : P // gradedRank x = n} := fun x ↦ ⟨gradedRank x, ⟨x, rfl⟩⟩
  exact Function.Injective.countable (f := f) fun _ _ h ↦
    congrArg (fun p : (n : ℕ) × {z : P // gradedRank z = n} ↦ p.2.1) h

/-- Every closed interval `Set.Icc a b` in a finite-type $\mathbb{N}$-graded poset is finite. -/
theorem finite_Icc_of_isFiniteTypeNatGraded [IsFiniteTypeNatGraded P] (a b : P) :
    (Set.Icc a b).Finite :=
  @Finset.finite_toSet _ (@Finset.Icc P _ (locallyFiniteOrderOfFiniteTypeNatGraded P) a b)
    |> fun h ↦ by simpa [locallyFiniteOrderOfFiniteTypeNatGraded] using h

/-- Every principal lower set `Set.Iic b` in a finite-type $\mathbb{N}$-graded poset is finite. -/
theorem finite_Iic_of_isFiniteTypeNatGraded [IsFiniteTypeNatGraded P] (b : P) :
    (Set.Iic b).Finite :=
  (finite_Icc_of_isFiniteTypeNatGraded (⊥ : P) b).subset fun _ hx ↦ ⟨bot_le, hx⟩

namespace GradedPoset

/-- Principal lower sets `Set.Iic b` in a finite-type $\mathbb{N}$-graded poset are `Finite`. -/
scoped instance instFiniteIicOfIsFiniteTypeNatGraded
    [IsFiniteTypeNatGraded P] (b : P) : Finite (Set.Iic b) :=
  Set.finite_coe_iff.mpr (finite_Iic_of_isFiniteTypeNatGraded b)

end GradedPoset

private lemma flag_orderIso_nat_of_finiteType [IsFiniteTypeNatGraded P] (C : Flag P) :
    ∃ e : ℕ ≃o C, (e 0 : P) = ⊥ ∧ (∀ i, (e i : P) ⋖ (e (i + 1) : P)) ∧
      (∀ i, gradedRank (e i : P) = i) := by
  have hsurj : ∀ n : ℕ, ∃ x : C, gradedRank (x : P) = n := by
    intro n; induction n with
    | zero => exact ⟨⟨⊥, C.bot_mem⟩, gradedRank_bot⟩
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih
      have hno_max : ∃ y : C, x < y := by
        by_contra hmax; push Not at hmax
        have hx_max : ∀ z ∈ (C : Set P), z ≤ (x : P) := fun z hz ↦
          (C.le_or_le hz x.2).elim id fun hxz ↦ (hxz.eq_or_lt.resolve_right (hmax ⟨z, hz⟩)).ge
        obtain ⟨w, hxw⟩ := exists_gt (x : P)
        have hchain : IsChain (· ≤ ·) (insert w (C : Set P)) :=
          C.chain_le.insert fun z hz _ ↦ Or.inr ((hx_max z hz).trans hxw.le)
        exact hxw.not_ge (hx_max w ((C.maxChain.2 hchain (Set.subset_insert w (C : Set P))) ▸
          Set.mem_insert w (C : Set P)))
      have hwf : WellFounded (fun a b : C ↦ gradedRank (a : P) < gradedRank (b : P)) :=
        InvImage.wf (fun a : C ↦ gradedRank (a : P)) wellFounded_lt
      let y := hwf.min {y : C | x < y} hno_max
      have hy_cov : (x : P) ⋖ (y : P) := by
        refine ⟨hwf.min_mem {y : C | x < y} hno_max, fun z hxz hzy ↦ ?_⟩
        have hz_not : z ∉ (C : Set P) := fun hz ↦
          hwf.not_lt_min {y : C | x < y} (show (⟨z, hz⟩ : C) ∈ {y : C | x < y} from hxz)
            (gradedRank_strictMono hzy)
        have hchain : IsChain (· ≤ ·) (insert z (C : Set P)) :=
          C.chain_le.insert fun w hw _ ↦ (C.le_or_le hw x.2).elim
            (fun hwx ↦ Or.inr (hwx.trans hxz.le)) fun hxw ↦ hxw.eq_or_lt.elim
            (fun heq ↦ Or.inr (heq ▸ hxz.le)) fun hxw_lt ↦
              have hwx' : ¬ (w < (y : P)) := fun hwy ↦ hwf.not_lt_min {y : C | x < y}
                (show (⟨w, hw⟩ : C) ∈ {y : C | x < y} from hxw_lt) (gradedRank_strictMono hwy)
              Or.inl (hzy.le.trans ((C.le_or_le y.2 hw).elim id fun hwy ↦
                (hwy.eq_or_lt.resolve_right hwx').ge))
        exact hz_not ((C.maxChain.2 hchain (Set.subset_insert z (C : Set P))) ▸
          Set.mem_insert z (C : Set P))
      exact ⟨y, by rw [PaperLib.CovBy.gradedRank_eq_succ hy_cov, hx]⟩
  have hf_inj : Function.Injective (fun x : C ↦ gradedRank (x : P)) := fun a b hab ↦
    Subtype.ext ((C.le_or_le a.2 b.2).elim
      (fun h ↦ h.eq_of_not_lt fun hlt ↦ (gradedRank_strictMono hlt).ne hab)
      (fun h ↦ (h.eq_of_not_lt fun hlt ↦ (gradedRank_strictMono hlt).ne hab.symm).symm))
  let eC : C ≃o ℕ :=
    { toEquiv := Equiv.ofBijective (fun x : C ↦ gradedRank (x : P)) ⟨hf_inj, hsurj⟩
      map_rel_iff' := @fun a b ↦ ⟨fun h ↦ (C.le_or_le a.2 b.2).elim id fun hba ↦
        (eq_of_le_of_not_lt hba fun hlt ↦ (gradedRank_strictMono hlt).not_ge h).ge,
        fun h ↦ gradedRank_mono h⟩ }
  refine ⟨eC.symm, gradedRank_eq_zero_iff.mp (eC.apply_symm_apply 0), fun i ↦ ?_,
    fun i ↦ eC.apply_symm_apply i⟩
  have h1 : gradedRank ((eC.symm i : C) : P) = i := eC.apply_symm_apply i
  have h2 : gradedRank ((eC.symm (i + 1) : C) : P) = i + 1 := eC.apply_symm_apply (i + 1)
  exact covBy_iff_lt_and_gradedRank_eq_succ.mpr ⟨eC.symm.strictMono (Nat.lt_succ_self i), by omega⟩

private lemma isFiniteTypeNatGraded_of_partition (L : ℕ → Set P)
    (hdisj : Pairwise (fun i j ↦ Disjoint (L i) (L j))) (huniv : (⋃ i, L i) = Set.univ)
    (hfin : ∀ i, (L i).Finite) (hflag : ∀ C : Flag P, ∃ e : ℕ ≃o C,
      (e 0 : P) = ⊥ ∧ (∀ i, (e i : P) ⋖ (e (i + 1) : P)) ∧ (∀ i, (e i : P) ∈ L i)) :
    IsFiniteTypeNatGraded P := by
  classical
  have hex_layer : ∀ x : P, ∃ i : ℕ, x ∈ L i := fun x ↦ Set.mem_iUnion.mp (huniv ▸ Set.mem_univ x)
  let g : P → ℕ := fun x ↦ (hex_layer x).choose
  have hg_mem : ∀ x : P, x ∈ L (g x) := fun x ↦ (hex_layer x).choose_spec
  have hg_eq : ∀ {x : P} {i : ℕ}, x ∈ L i → g x = i := fun {x i} hxi ↦
    by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) (hg_mem x) hxi
  let hgrade : GradeMinOrder ℕ P :=
    { grade := g
      grade_strictMono := fun a b hab ↦ by
        obtain ⟨C, haC, hbC⟩ := Flag.exists_mem_mem hab.le; obtain ⟨e, _, _, heL⟩ := hflag C
        obtain ⟨i, hi⟩ := e.surjective ⟨a, haC⟩; obtain ⟨j, hj⟩ := e.surjective ⟨b, hbC⟩
        rw [hg_eq (by simpa [hi] using heL i), hg_eq (by simpa [hj] using heL j)]
        exact e.lt_iff_lt.mp (by rw [hi, hj]; exact hab)
      covBy_grade := fun a b hab ↦ by
        obtain ⟨C, haC, hbC⟩ := Flag.exists_mem_mem hab.le; obtain ⟨e, _, _, heL⟩ := hflag C
        obtain ⟨i, hi⟩ := e.surjective ⟨a, haC⟩; obtain ⟨j, hj⟩ := e.surjective ⟨b, hbC⟩
        have hij : i < j := e.lt_iff_lt.mp (by rw [hi, hj]; exact hab.lt)
        have ha_eq : a = (e i : P) := (congrArg Subtype.val hi).symm
        have hb_eq : b = (e j : P) := (congrArg Subtype.val hj).symm
        have hj_eq : j = i + 1 := by_contra fun hne ↦ hab.2
          (by rw [ha_eq]; exact e.strictMono (Nat.lt_succ_self i))
          (by rw [hb_eq]; exact e.strictMono (lt_of_le_of_ne hij (Ne.symm hne)))
        rw [hg_eq (by simpa [hi] using heL i), hg_eq (by simpa [hj] using heL j), hj_eq]
        exact Nat.covBy_iff_add_one_eq.mpr rfl
      isMin_grade := fun a ha ↦ by
        obtain ⟨C⟩ := (inferInstance : Nonempty (Flag P)); obtain ⟨e, he0, _, heL⟩ := hflag C
        rw [ha.eq_bot, hg_eq (he0 ▸ heL 0)]; exact isMin_bot }
  have hcat : IsCatenary P := @isCatenary_of_gradeMinOrder P _ hgrade
  have hnoMax : NoMaxOrder P := ⟨fun x ↦ by
    obtain ⟨C, hxC⟩ := Flag.exists_mem x; obtain ⟨e, _, _, _⟩ := hflag C
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hxC⟩
    have hx_eq : x = (e i : P) := (congrArg Subtype.val hi).symm
    exact ⟨(e (i + 1) : P), by rw [hx_eq]; exact e.strictMono (Nat.lt_succ_self i)⟩⟩
  refine { toIsCatenary := hcat, toNoMaxOrder := hnoMax, finite_rank := fun n ↦ ?_ }
  have hset : {x : P // @gradedRank P _ _ hcat x = n} ≃ {x : P // x ∈ L n} :=
    Equiv.subtypeEquivRight fun x ↦ by
      have hgr : g x = @gradedRank P _ _ hcat x := @grade_eq_gradedRank P _ _ hgrade hcat x
      rw [← hgr]; exact ⟨fun h ↦ h ▸ hg_mem x, fun h ↦ hg_eq h⟩
  let _ : Finite {x : P // x ∈ L n} := Set.finite_coe_iff.mp (hfin n)
  exact Finite.of_equiv _ hset.symm

/-- Maximal-chain partition characterization of `PaperLib.Order.IsFiniteTypeNatGraded`: `P` is
finite-type $\mathbb{N}$-graded iff it partitions into finite layers `L i` (`i : ℕ`) such that
every maximal chain (`Flag P`) is isomorphic to `ℕ` via `e : ℕ ≃o C` with `(e 0 : P) = ⊥`,
`(e i : P) ⋖ (e (i + 1) : P)`, and `(e i : P) ∈ L i`. -/
theorem isFiniteTypeNatGraded_iff_maximalChain :
    IsFiniteTypeNatGraded P ↔
      ∃ L : ℕ → Set P, Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧ (⋃ i, L i) = Set.univ ∧
        (∀ i, (L i).Finite) ∧ ∀ C : Flag P, ∃ e : ℕ ≃o C,
          (e 0 : P) = ⊥ ∧ (∀ i, (e i : P) ⋖ (e (i + 1) : P)) ∧ (∀ i, (e i : P) ∈ L i) :=
  ⟨fun _ ↦ ⟨fun i ↦ {x : P | gradedRank x = i},
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.symm.trans h2),
    Set.ext fun x ↦ by simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
                       exact ⟨gradedRank x, rfl⟩,
    fun i ↦ Set.finite_coe_iff.mp (IsFiniteTypeNatGraded.finite_rank (P := P) i),
    flag_orderIso_nat_of_finiteType⟩,
    fun ⟨L, hdisj, huniv, hfin, hflag⟩ ↦
      isFiniteTypeNatGraded_of_partition L hdisj huniv hfin hflag⟩

end FiniteTypeNatGraded

end Order

namespace OrderIso

open scoped PaperLib.Order.GradedPoset

/-- Order isomorphisms pull back `PaperLib.Order.IsFiniteTypeNatGraded`. -/
theorem isFiniteTypeNatGraded {P Q : Type*} [PartialOrder P] [OrderBot P]
    [PartialOrder Q] [OrderBot Q] [Order.IsFiniteTypeNatGraded Q] (e : P ≃o Q) :
    Order.IsFiniteTypeNatGraded P := by
  have hcat : IsCatenary P := e.isCatenary
  have hnoMax : NoMaxOrder P := ⟨fun x ↦ let ⟨y, hy⟩ := exists_gt (e x)
    ⟨e.symm y, (e.lt_iff_lt.mp (by simpa using hy))⟩⟩
  refine { toIsCatenary := hcat, toNoMaxOrder := hnoMax, finite_rank := fun n ↦ ?_ }
  have heq : {x : P // @Order.gradedRank P _ _ hcat x = n} ≃ {y : Q // Order.gradedRank y = n} :=
    e.toEquiv.subtypeEquiv fun x ↦ by
      rw [← @PaperLib.OrderIso.map_gradedRank P Q _ _ hcat _ _ _ e x]; rfl
  let _ := Order.IsFiniteTypeNatGraded.finite_rank (P := Q) n
  exact Finite.of_equiv _ heq.symm

/-- Order isomorphisms preserve and reflect `PaperLib.Order.IsFiniteTypeNatGraded`. -/
theorem isFiniteTypeNatGraded_iff {P Q : Type*} [PartialOrder P] [OrderBot P]
    [PartialOrder Q] [OrderBot Q] (e : P ≃o Q) :
    Order.IsFiniteTypeNatGraded P ↔ Order.IsFiniteTypeNatGraded Q :=
  ⟨fun _ ↦ isFiniteTypeNatGraded e.symm, fun _ ↦ isFiniteTypeNatGraded e⟩

/-- Order isomorphisms commute with `PaperLib.Order.rankFinset`. -/
@[simp] theorem map_rankFinset {P Q : Type*} [PartialOrder P] [OrderBot P]
    [Order.IsFiniteTypeNatGraded P] [PartialOrder Q] [OrderBot Q]
    [Order.IsFiniteTypeNatGraded Q] (e : P ≃o Q) (n : ℕ) :
    (Order.rankFinset P n).map e.toEmbedding = Order.rankFinset Q n := by
  ext y; simp only [Finset.mem_map_equiv, Order.mem_rankFinset]
  rw [← map_gradedRank e.symm y]; rfl

end OrderIso

namespace Set.Ici

open scoped PaperLib.Order.GradedPoset

/-- Every principal upper filter `Set.Ici p` in a finite-type $\mathbb{N}$-graded poset is again
finite-type $\mathbb{N}$-graded. -/
instance isFiniteTypeNatGraded {P : Type*} [PartialOrder P] [OrderBot P]
    [Order.IsFiniteTypeNatGraded P] (p : P) :
    Order.IsFiniteTypeNatGraded (_root_.Set.Ici p) where
  toIsCatenary := inferInstance
  toNoMaxOrder := ⟨fun x ↦ let ⟨y, hy⟩ := exists_gt x.1; ⟨⟨y, x.2.trans hy.le⟩, hy⟩⟩
  finite_rank n := by
    let f : {x : _root_.Set.Ici p // Order.gradedRank x = n} →
        {y : P // Order.gradedRank y = Order.gradedRank p + n} :=
      fun x ↦ ⟨x.1.1, by rw [Order.gradedRank_coe_Ici p x.1, x.2]⟩
    let _ := Order.IsFiniteTypeNatGraded.finite_rank (P := P) (Order.gradedRank p + n)
    exact Finite.of_injective f fun a b h ↦ Subtype.ext (Subtype.ext
      (congrArg (Subtype.val : {y : P // Order.gradedRank y = Order.gradedRank p + n} → P) h))

end Set.Ici

/-! ### 4. Finite Graded Posets, Canonical Models, and Sharpness Witnesses -/

namespace Order

section FiniteGraded

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]

omit [BoundedOrder P] in
private lemma exists_covBy_series_of_finite {a b : P} (hab : a ≤ b) :
    ∃ s : RelSeries {(x, y) : P × P | x ⋖ y}, s.head = a ∧ s.last = b := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  suffices ∀ m (u v : P), u ≤ v →
      (Finset.univ.filter fun z : P ↦ u ≤ z ∧ z ≤ v).card = m →
      ∃ s : RelSeries {(p, q) : P × P | p ⋖ q}, s.head = u ∧ s.last = v from
    this _ a b hab rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u v huv hm; rcases huv.eq_or_lt with rfl | hlt
    · exact ⟨RelSeries.singleton _ u, rfl, rfl⟩
    · obtain ⟨z, hz, hzmin⟩ := (Finset.univ.filter fun w : P ↦ u < w ∧ w ≤ v).exists_minimal
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, le_rfl⟩⟩
      obtain ⟨huz, hzv⟩ := (Finset.mem_filter.mp hz).2
      have hcov : u ⋖ z := ⟨huz, fun w huw hwz ↦ hwz.not_ge
        (hzmin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, hwz.le.trans hzv⟩) hwz.le)⟩
      have hsub : (Finset.univ.filter fun w : P ↦ z ≤ w ∧ w ≤ v) ⊂
          (Finset.univ.filter fun w : P ↦ u ≤ w ∧ w ≤ v) := by
        rw [Finset.ssubset_iff_of_subset fun w hw ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz.le.trans (Finset.mem_filter.mp hw).2.1,
            (Finset.mem_filter.mp hw).2.2⟩]
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, huv⟩,
          fun h ↦ huz.not_ge (Finset.mem_filter.mp h).2.1⟩
      obtain ⟨s', hs'_head, hs'_last⟩ := ih _ (hm ▸ Finset.card_lt_card hsub) z v hzv rfl
      exact ⟨s'.cons u (by simpa [hs'_head] using hcov), rfl, by simpa using hs'_last⟩

/-- A finite bounded partial order is catenary iff all saturated covering chains from `⊥` to `⊤`
have the same length `n`. -/
theorem isCatenary_iff_maximalChain_length :
    IsCatenary P ↔
      ∃ n : ℕ, ∀ s : RelSeries {(x, y) : P × P | x ⋖ y},
        s.head = (⊥ : P) → s.last = (⊤ : P) → s.length = n := by
  constructor
  · intro _
    obtain ⟨s₀, hs₀_head, hs₀_last⟩ := IsCatenary.exists_covBy_series (bot_le : (⊥ : P) ≤ ⊤)
    exact ⟨s₀.length, fun s hs_head hs_last ↦
      IsCatenary.length_eq_of_covBy (hs_head.trans hs₀_head.symm) (hs_last.trans hs₀_last.symm)⟩
  · rintro ⟨n, hn⟩; let _ : Fintype P := Fintype.ofFinite P
    refine ⟨fun a b ↦ ⟨Fintype.card P, fun s _ _ ↦ s.length_lt_card.le⟩, fun {s t} hst hst' ↦ ?_⟩
    obtain ⟨u, hu_head, hu_last⟩ := exists_covBy_series_of_finite (bot_le : (⊥ : P) ≤ s.head)
    obtain ⟨v, hv_head, hv_last⟩ := exists_covBy_series_of_finite (le_top : s.last ≤ ⊤)
    have hs_len := hn ((u.smash s hu_last).smash v (by simpa using hv_head.symm))
      (by simp [hu_head]) (by simp [hv_last])
    have ht_len := hn ((u.smash t (hu_last.trans hst)).smash v (by simpa [hst'] using hv_head.symm))
      (by simp [hu_head]) (by simp [hv_last])
    simp only [RelSeries.smash_length] at hs_len ht_len; omega

/-- A finite bounded partial order is catenary iff all maximal chains (`Flag P`) have the same
cardinality `n + 1`. -/
theorem isCatenary_iff_flag_card_eq :
    IsCatenary P ↔ ∃ n : ℕ, ∀ c : Flag P, Nat.card c = n + 1 := by
  rw [isCatenary_iff_maximalChain_length]
  classical
  let _ : Fintype P := Fintype.ofFinite P
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, fun c ↦ ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, fun s hs_head hs_last ↦ ?_⟩⟩
  · let _ : LinearOrder c := inferInstance
    have hk_pos : 0 < Fintype.card c := Fintype.card_pos_iff.mpr ⟨⟨⊥, c.bot_mem⟩⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    let e : Fin (m + 1) ≃o c :=
      ((Finset.univ : Finset c).orderIsoOfFin (by rw [Finset.card_univ, hm])).trans
        ⟨Equiv.subtypeUnivEquiv (fun _ ↦ Finset.mem_univ _), Iff.rfl⟩
    let s : RelSeries {(x, y) : P × P | x ⋖ y} := ⟨m, fun i ↦ (e i : P), fun i ↦
      ⟨e.strictMono Fin.castSucc_lt_succ, fun z h1 h2 ↦
        (fun (hz : z ∈ (c : Set P)) ↦ by
          have hj1 : i.castSucc < e.symm ⟨z, hz⟩ := by
            rw [← e.symm_apply_apply i.castSucc]; exact e.symm.strictMono (Subtype.coe_lt_coe.mp h1)
          have hj2 : e.symm ⟨z, hz⟩ < i.succ := by
            rw [← e.symm_apply_apply i.succ]; exact e.symm.strictMono (Subtype.coe_lt_coe.mp h2)
          have hj1' : i.1 < (e.symm ⟨z, hz⟩).1 := hj1
          have hj2' : (e.symm ⟨z, hz⟩).1 < i.1 + 1 := hj2; omega)
          ((c.maxChain.2 (c.chain_le.insert fun w hw _ ↦ by
            have hw_eq : (e (e.symm ⟨w, hw⟩) : P) = w :=
              congrArg (Subtype.val : c → P) (e.apply_symm_apply ⟨w, hw⟩)
            exact (le_or_gt (e.symm ⟨w, hw⟩) i.castSucc).elim
              (fun hji ↦ Or.inr (hw_eq ▸ (Subtype.coe_le_coe.mpr (e.monotone hji)).trans h1.le))
              fun hij ↦ Or.inl (h2.le.trans (hw_eq ▸ Subtype.coe_le_coe.mpr (e.monotone hij))))
            (Set.subset_insert z (c : Set P))) ▸ Set.mem_insert z (c : Set P))⟩⟩
    have hs_head : s.head = (⊥ : P) := le_antisymm
      ((Subtype.coe_le_coe.mpr (e.monotone (Fin.zero_le (e.symm ⟨⊥, c.bot_mem⟩)))).trans
        (le_of_eq (congrArg (Subtype.val : c → P) (e.apply_symm_apply ⟨⊥, c.bot_mem⟩)))) bot_le
    have hs_last : s.last = (⊤ : P) := le_antisymm le_top
      ((le_of_eq (congrArg (Subtype.val : c → P) (e.apply_symm_apply ⟨⊤, c.top_mem⟩)).symm).trans
        (Subtype.coe_le_coe.mpr (e.monotone (Fin.le_last (e.symm ⟨⊤, c.top_mem⟩)))))
    have hmlen : m = n := hn s hs_head hs_last; rw [Nat.card_eq_fintype_card, hm, hmlen]
  · let t : LTSeries P := s.map ⟨id, fun h ↦ _root_.CovBy.lt h⟩
    let c₀ : Set P := Set.range s
    have hmax : IsMaxChain (· ≤ ·) c₀ := by
      refine ⟨fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ _ ↦ hi ▸ hj ▸ (le_total i j).elim
        (fun h ↦ Or.inl (t.monotone h)) (fun h ↦ Or.inr (t.monotone h)),
        fun u hu hcu ↦ Set.Subset.antisymm hcu fun x hx ↦ by_contra fun hx_not ↦ ?_⟩
      let S := Finset.univ.filter fun i : Fin (s.length + 1) ↦ s i < x
      have h0_eq : s 0 = (⊥ : P) := hs_head
      have h0_mem : (0 : Fin (s.length + 1)) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_ne (h0_eq ▸ bot_le) fun h ↦ hx_not ⟨0, h⟩⟩
      let i0 := S.max' ⟨0, h0_mem⟩
      have hi0_lt : s i0 < x := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0_mem⟩)).2
      have hi0_ne : i0 ≠ Fin.last s.length := fun h ↦
        (show (⊤ : P) < x by rw [← hs_last, ← RelSeries.apply_last, ← h]; exact hi0_lt).not_ge
          le_top
      let j : Fin s.length :=
        ⟨i0.1, Nat.lt_of_le_of_ne (Fin.is_le i0) (Fin.val_ne_of_ne hi0_ne)⟩
      have hx_le : x ≤ s j.succ := (hu.total hx (hcu ⟨j.succ, rfl⟩)).elim id fun h2 ↦
        h2.eq_or_lt.elim (fun heq ↦ (hx_not ⟨j.succ, heq⟩).elim) fun hlt ↦ by
          have hle : (j.succ : ℕ) ≤ i0.1 :=
            Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          change i0.1 + 1 ≤ i0.1 at hle; omega
      exact (s.step j).2 hi0_lt (hx_le.lt_of_ne fun heq ↦ hx_not ⟨j.succ, heq.symm⟩)
    let C : Flag P := Flag.ofIsMaxChain c₀ hmax
    have heq : Fin (s.length + 1) ≃ C := Equiv.ofBijective (fun i ↦ ⟨s i, ⟨i, rfl⟩⟩)
      ⟨fun _ _ h ↦ t.strictMono.injective (congrArg Subtype.val h),
        fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
    have hcard := hn C
    rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard; omega

end FiniteGraded

/-! ### 5. Canonical Models and Sharpness Counterexamples -/

section Models

/-- The Boolean powerset lattice `Finset α` is catenary for every type `α`. -/
theorem isCatenary_finset (α : Type*) : IsCatenary (Finset α) := isCatenary_of_gradeMinOrder _

namespace GradedPoset
/-- Canonical `IsCatenary` instance on `Finset α` (scoped to `PaperLib.Order.GradedPoset`). -/
scoped instance instIsCatenaryFinset {α : Type*} : IsCatenary (Finset α) :=
  isCatenary_finset α
end GradedPoset

open scoped PaperLib.Order.GradedPoset

/-- The finite Boolean cube `Finset (Fin n)` is catenary for every `n : ℕ`. -/
theorem isCatenary_finset_bool (n : ℕ) : IsCatenary (Finset (Fin n)) := isCatenary_finset (Fin n)

/-- On `Finset α`, `PaperLib.Order.gradedRank s` equals the cardinality `#s`. -/
@[simp] theorem gradedRank_finset {α : Type*} (s : Finset α) : gradedRank s = #s :=
  (grade_eq_gradedRank s).symm

end Models
end Order

namespace ModularM

/-- For any nonempty `I`, `ModularM I` carries a `GradeMinOrder ℕ` (`bot↦0, atom↦1, top↦2`). -/
@[expose, instance_reducible]
def toGradeMinOrder (I : Type*) [Nonempty I] :
    GradeMinOrder ℕ (_root_.ModularM I) where
  grade | .bot => 0 | .atom _ => 1 | .top => 2
  grade_strictMono x y hxy := by
    rcases hxy with ⟨hle, hnot⟩
    cases x <;> cases y
    · exact (hnot (Or.inl rfl)).elim
    · exact Nat.zero_lt_one
    · exact Nat.zero_lt_two
    · exact (hnot (Or.inl rfl)).elim
    · rcases hle with h | h | h <;> cases h; exact (hnot (Or.inr (Or.inr rfl))).elim
    · exact Nat.one_lt_two
    all_goals exact (hnot (Or.inr (Or.inl rfl))).elim
  covBy_grade x y hxy := by
    rcases hxy with ⟨hlt, hno⟩
    cases x <;> cases y
    · exact (lt_irrefl _ hlt).elim
    · exact Nat.covBy_iff_add_one_eq.mpr rfl
    · obtain ⟨k⟩ := ‹Nonempty I›
      exact (hno (show _root_.ModularM.bot < _root_.ModularM.atom k from ⟨Or.inl rfl, by simp⟩)
        ⟨Or.inr (Or.inl rfl), by simp⟩).elim
    · exact (hlt.not_ge bot_le).elim
    · rcases hlt with ⟨h1 | h1 | h1, h2⟩ <;> cases h1; exact (h2 (Or.inr (Or.inr rfl))).elim
    · exact Nat.covBy_iff_add_one_eq.mpr rfl
    · exact (hlt.not_ge le_top).elim
    · exact (hlt.not_ge le_top).elim
    · exact (lt_irrefl _ hlt).elim
  isMin_grade x hx := by rw [hx.eq_bot]; exact isMin_bot

/-- For every nonempty index type `I`, `ModularM I` is catenary. -/
theorem isCatenary (I : Type*) [Nonempty I] : IsCatenary (_root_.ModularM I) :=
  let _ := toGradeMinOrder I; Order.isCatenary_of_gradeMinOrder (_root_.ModularM I)

end ModularM

namespace Order.GradedPoset

/-- Canonical `IsCatenary` instance on `ModularM I` for `[Nonempty I]` (scoped to
`PaperLib.Order.GradedPoset`). -/
scoped instance instIsCatenaryModularM {I : Type*} [Nonempty I] :
    IsCatenary (_root_.ModularM I) :=
  PaperLib.ModularM.isCatenary I

/-- Finite enumeration of `ModularM I` whenever `I` is finite with decidable equality (scoped to
`PaperLib.Order.GradedPoset`). -/
scoped instance instFintypeModularM {I : Type*} [Fintype I] [DecidableEq I] :
    Fintype (_root_.ModularM I) where
  elems := insert .bot (insert .top (Finset.univ.image _root_.ModularM.atom))
  complete x := by cases x <;> simp

/-- `ModularM I` is finite whenever `I` is finite (scoped to `PaperLib.Order.GradedPoset`). -/
scoped instance instFiniteModularM {I : Type*} [Finite I] : Finite (_root_.ModularM I) :=
  let _ := Fintype.ofFinite I; let _ := Classical.decEq I; inferInstance

end Order.GradedPoset

namespace Order
section Models

open scoped PaperLib.Order.GradedPoset

/-- For `n ≥ 1`, `ModularM (Fin n)` is catenary. -/
theorem isCatenary_modularM (n : ℕ) (hn : 1 ≤ n) : IsCatenary (_root_.ModularM (Fin n)) :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; PaperLib.ModularM.isCatenary (Fin n)

/-- On `ModularM I` with `[Nonempty I]`, `gradedRank` sends `bot ↦ 0`, `atom i ↦ 1`, `top ↦ 2`. -/
theorem gradedRank_modularM {I : Type*} [Nonempty I] :
    gradedRank (_root_.ModularM.bot : _root_.ModularM I) = 0 ∧
      (∀ i : I, gradedRank (_root_.ModularM.atom i : _root_.ModularM I) = 1) ∧
      gradedRank (_root_.ModularM.top : _root_.ModularM I) = 2 :=
  ⟨gradedRank_bot,
    fun i ↦ (@grade_eq_gradedRank _ _ _ (PaperLib.ModularM.toGradeMinOrder I) _ (.atom i)).symm,
    (@grade_eq_gradedRank _ _ _ (PaperLib.ModularM.toGradeMinOrder I) _ .top).symm⟩

/-- The coordinate sum `∑ i, x i` defines a `GradeMinOrder ℕ` on `ι → ℕ` for any finite `ι`. -/
@[expose, instance_reducible]
noncomputable def piNatGradeMinOrder (ι : Type*) [Finite ι] : GradeMinOrder ℕ (ι → ℕ) :=
  let _ : Fintype ι := Fintype.ofFinite ι
  { grade := fun x ↦ ∑ i : ι, x i
    grade_strictMono := fun x y hxy ↦ by
      obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.mp hxy
      exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    covBy_grade := fun x y hxy ↦ by
      classical
      rcases hxy with ⟨hlt, hno⟩; obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.mp hlt
      let z : ι → ℕ := Function.update x i₀ (x i₀ + 1)
      have hxz : x < z := Pi.lt_def.mpr ⟨fun i ↦ by by_cases hi : i = i₀ <;> simp [z, hi],
        i₀, by simp [z]⟩
      have hzy : z ≤ y := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simpa [z] using Nat.succ_le_of_lt hi₀
        · simpa [z, hi] using hle i
      have hrest : ∑ i ∈ Finset.univ.erase i₀, z i = ∑ i ∈ Finset.univ.erase i₀, x i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [z, (Finset.mem_erase.mp hi).1]
      rw [Nat.covBy_iff_add_one_eq, ← hzy.eq_of_not_lt (hno hxz),
        ← Finset.add_sum_erase _ z (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ x (Finset.mem_univ i₀), hrest]
      simp only [z, Function.update_self]; omega
    isMin_grade := fun x hx ↦ by
      have hzero : (∑ i : ι, (⊥ : ι → ℕ) i) = 0 := Finset.sum_eq_zero fun _ _ ↦ rfl
      rw [hx.eq_bot, hzero]; exact isMin_bot }

/-- `ι → ℕ` is catenary for every finite type `ι`. -/
theorem isCatenary_piNat (ι : Type*) [Finite ι] : IsCatenary (ι → ℕ) :=
  let _ := piNatGradeMinOrder ι; isCatenary_of_gradeMinOrder (ι → ℕ)

namespace GradedPoset
/-- Canonical `IsCatenary` instance on `ι → ℕ` for `[Finite ι]` (scoped to
`PaperLib.Order.GradedPoset`). -/
scoped instance instIsCatenaryPiNat {ι : Type*} [Finite ι] :
    IsCatenary (ι → ℕ) := isCatenary_piNat ι
end GradedPoset

open scoped PaperLib.Order.GradedPoset

/-- On `ι → ℕ` (`[Fintype ι]`), `gradedRank x = ∑ i, x i`. -/
@[simp] theorem gradedRank_piNat {ι : Type*} [Fintype ι] (x : ι → ℕ) : gradedRank x = ∑ i, x i := by
  have h := (@grade_eq_gradedRank (ι → ℕ) _ _ (piNatGradeMinOrder ι) _ x).symm
  have hgr : @grade ℕ (ι → ℕ) _ _ (piNatGradeMinOrder ι).toGradeOrder x = ∑ i, x i :=
    congrArg (fun inst : Fintype ι ↦ @Finset.sum ι ℕ _ (@Finset.univ ι inst) x)
      (Subsingleton.elim _ _)
  rw [← hgr]; exact h

/-- For every finite nonempty index type `ι`, `ι → ℕ` is finite-type $\mathbb{N}$-graded. -/
theorem isFiniteTypeNatGraded_piNat (ι : Type*) [Finite ι] [Nonempty ι] :
    IsFiniteTypeNatGraded (ι → ℕ) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : IsCatenary (ι → ℕ) := isCatenary_piNat ι
  refine { toIsCatenary := inferInstance, toNoMaxOrder := inferInstance, finite_rank := fun n ↦ ?_ }
  let f : {x : ι → ℕ // gradedRank x = n} → (ι → Fin (n + 1)) := fun x i ↦ ⟨x.1 i, by
    have hle := Finset.single_le_sum (f := x.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hr : ∑ j, x.1 j = n := by simpa [gradedRank_piNat] using x.2
    omega⟩
  exact Finite.of_injective f fun _ _ h ↦
    Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i))

namespace GradedPoset
/-- Canonical `IsFiniteTypeNatGraded` instance on `ι → ℕ` for `[Finite ι] [Nonempty ι]`
(scoped to `PaperLib.Order.GradedPoset`). -/
scoped instance instIsFiniteTypeNatGradedPiNat {ι : Type*} [Finite ι] [Nonempty ι] :
    IsFiniteTypeNatGraded (ι → ℕ) := isFiniteTypeNatGraded_piNat ι
end GradedPoset

/-- For `n ≥ 1`, `Fin n → ℕ` is finite-type $\mathbb{N}$-graded. -/
theorem isFiniteTypeNatGraded_finFun (n : ℕ) (hn : 1 ≤ n) : IsFiniteTypeNatGraded (Fin n → ℕ) :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; isFiniteTypeNatGraded_piNat (Fin n)

/-- On `Fin n → ℕ`, `gradedRank x = ∑ i, x i`. -/
theorem gradedRank_finFun {n : ℕ} (x : Fin n → ℕ) : gradedRank x = ∑ i, x i := gradedRank_piNat x

end Models

section SharpnessWitnesses

open scoped PaperLib.Order.GradedPoset

/-- Negative witness: the five-element pentagon lattice `Order.CrapoPentagon` ($N_5$) fails
`IsCatenary`, because `⊥ ⋖ a ⋖ b ⋖ ⊤` has length `3` whereas `⊥ ⋖ c ⋖ ⊤` has length `2`. -/
theorem not_isCatenary_crapoPentagon : ¬ IsCatenary _root_.Order.CrapoPentagon := by
  intro _
  let hcov (u v : _root_.Order.CrapoPentagon) (h1 : u < v)
      (h2 : ∀ z : _root_.Order.CrapoPentagon, u < z → ¬ z < v) : u ⋖ v := ⟨h1, h2⟩
  let d := _root_.Order.CrapoPentagon.bot
  have hab : d ⋖ .a := hcov _ _ (by decide) fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide
  have hbc : _root_.Order.CrapoPentagon.a ⋖ .b :=
    hcov _ _ (by decide) fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide
  have hbt : _root_.Order.CrapoPentagon.b ⋖ .top :=
    hcov _ _ (by decide) fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide
  have hcb : d ⋖ .c := hcov _ _ (by decide) fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide
  have hct : _root_.Order.CrapoPentagon.c ⋖ .top :=
    hcov _ _ (by decide) fun z h1 h2 ↦ by cases z <;> revert h1 h2 <;> decide
  let s₁ : RelSeries {(x, y) : _root_.Order.CrapoPentagon × _root_.Order.CrapoPentagon | x ⋖ y} :=
    (((RelSeries.singleton _ d).snoc .a (by simpa using hab)).snoc .b (by simpa using hbc)).snoc
      .top (by simpa using hbt)
  let s₂ : RelSeries {(x, y) : _root_.Order.CrapoPentagon × _root_.Order.CrapoPentagon | x ⋖ y} :=
    ((RelSeries.singleton _ d).snoc .c (by simpa using hcb)).snoc .top (by simpa using hct)
  have heq := IsCatenary.length_eq_of_covBy (s := s₁) (t := s₂) rfl rfl; simp [s₁, s₂] at heq

/-- Negative witness: `Fin 0 → ℕ` fails `PaperLib.Order.IsFiniteTypeNatGraded`
(fails `NoMaxOrder`). -/
theorem not_isFiniteTypeNatGraded_fin_zero_fun : ¬ IsFiniteTypeNatGraded (Fin 0 → ℕ) :=
  fun _ ↦ let ⟨_, hy⟩ := exists_gt (0 : Fin 0 → ℕ); hy.ne (Subsingleton.elim _ _)

/-- Negative witness: `Bool` fails `PaperLib.Order.IsFiniteTypeNatGraded` (fails `NoMaxOrder`). -/
theorem not_isFiniteTypeNatGraded_bool : ¬ IsFiniteTypeNatGraded Bool :=
  fun _ ↦ let ⟨_, hy⟩ := exists_gt (true : Bool); hy.not_ge le_top

/-- An infinite catenary poset with `⊥` and `NoMaxOrder` consisting of `⊥` and countably many
disjoint infinite rays `node i k` (`i, k : ℕ`), failing finite rank levels. -/
inductive InfiniteRayFan : Type
  /-- Bottom element `⊥`. -/ | bot : InfiniteRayFan
  /-- The `k`-th step along the `i`-th ray (`i, k : ℕ`). -/ | node (i k : ℕ) : InfiniteRayFan

namespace InfiniteRayFan

instance : Bot InfiniteRayFan := ⟨.bot⟩

instance : PartialOrder InfiniteRayFan where
  le x y := match x, y with
    | .bot, _ => True | .node i k, .node j l => i = j ∧ k ≤ l | .node _ _, .bot => False
  le_refl x := by cases x <;> simp
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all; omega
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all; omega

instance : OrderBot InfiniteRayFan where bot := .bot; bot_le x := by cases x <;> trivial

private def rankAux : InfiniteRayFan → ℕ
  | .bot => 0 | .node _ k => k + 1

private instance : GradeMinOrder ℕ InfiniteRayFan where
  grade := rankAux
  grade_strictMono x y hxy := by
    cases x <;> cases y
    · exact (hxy.2 trivial).elim
    · simp [rankAux]
    · exact False.elim hxy.1
    · rcases hxy with ⟨⟨rfl, hkl⟩, hnot⟩
      simpa [rankAux] using Nat.succ_lt_succ (hkl.lt_of_ne fun h ↦ hnot ⟨rfl, h.ge⟩)
  covBy_grade x y hxy := by
    rcases hxy with ⟨hlt, hno⟩; cases x with
    | bot => cases y with
      | bot => exact (lt_irrefl _ hlt).elim
      | node j l => cases l with
        | zero => exact Nat.covBy_iff_add_one_eq.mpr rfl
        | succ l => exact (hno (c := .node j l) ⟨trivial, fun h ↦ h⟩
            ⟨⟨rfl, Nat.le_succ l⟩, fun ⟨_, h⟩ ↦ Nat.not_succ_le_self l h⟩).elim
    | node i k => cases y with
      | bot => exact (hlt.not_ge trivial).elim
      | node j l =>
        rcases hlt with ⟨⟨rfl, hkl⟩, hnot⟩
        have hlt' : k < l := hkl.lt_of_ne fun h ↦ hnot ⟨rfl, h.ge⟩
        have hsucc : l = k + 1 := by_contra fun hne ↦ hno (c := .node i (k + 1))
          ⟨⟨rfl, Nat.le_succ k⟩, fun ⟨_, h⟩ ↦ Nat.not_succ_le_self k h⟩
          ⟨⟨rfl, (lt_of_le_of_ne hlt' (Ne.symm hne)).le⟩,
            fun ⟨_, h⟩ ↦ hne (Nat.le_antisymm h (Nat.succ_le_of_lt hlt'))⟩
        subst hsucc; exact Nat.covBy_iff_add_one_eq.mpr rfl
  isMin_grade x hx := by rw [hx.eq_bot]; exact isMin_bot

/-- `PaperLib.Order.InfiniteRayFan` is catenary. -/
theorem isCatenary : IsCatenary InfiniteRayFan := isCatenary_of_gradeMinOrder InfiniteRayFan

/-- `PaperLib.Order.InfiniteRayFan` has no maximal elements. -/
instance : NoMaxOrder InfiniteRayFan where
  exists_gt x := match x with
    | .bot => ⟨.node 0 0, ⟨trivial, fun h ↦ h⟩⟩
    | .node i k => ⟨.node i (k + 1), ⟨⟨rfl, Nat.le_succ k⟩, fun ⟨_, h⟩ ↦ Nat.not_succ_le_self k h⟩⟩

end InfiniteRayFan

/-- Sharpness witness: `PaperLib.Order.InfiniteRayFan` fails `IsFiniteTypeNatGraded` at rank `1`.
-/
theorem not_isFiniteTypeNatGraded_infiniteRayFan : ¬ IsFiniteTypeNatGraded InfiniteRayFan := by
  intro h; let _ := InfiniteRayFan.isCatenary; have hfin := h.finite_rank 1
  let f : ℕ → {x : InfiniteRayFan // gradedRank x = 1} :=
    fun i ↦ ⟨.node i 0, by rw [← grade_eq_gradedRank]; rfl⟩
  let _ := Finite.of_injective f fun _ _ hij ↦ by cases congrArg Subtype.val hij; rfl
  exact not_finite (α := ℕ)

end SharpnessWitnesses
end Order

end PaperLib
