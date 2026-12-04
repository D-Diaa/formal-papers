module

public import PaperLib.Analysis.Convex.KreinMilman
public import PaperLib.Optimization.Combinatorial.Greedy
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Bisubmodular Functions, Bisubmodular Polyhedra, and Extreme Points

Combinatorial and polyhedral theory of bisubmodular functions on finite bisets (`3^E`): biset
operations (`Biset.redUnion`, `Biset.inter`, `Biset.Subset`, `Biset.ofSign`, `Biset.IsOrthant`),
tight-biset uncrossing (`IsTightBiset.uncross`), saturation and dependence bisets (`posSatSet`,
`negSatSet`, `depPos`, `depNeg`) over `ℝ` and `ℤ`, orthant projections and Fujishige's Lemma 3.60
(`orthantProjFn`, `orthantPolymatroid`, `orthantBasePolyhedron`), Dunstan–Welsh signed greedy
optimality (`signedGreedyVec`, `dunstan_welsh_greedy_bisubmodularPolyhedron`), Ando–Fujishige
extreme points (`exists_signedGreedyVec_of_mem_extremePoints_bisubmodularPolyhedron`), discrete
`L₁`-stepwise hole-freeness (`exists_unitStep_mem_bisubmodularPolyhedron_lt_l1Dist`), and `Fin 2`
witnesses.
-/

public section

open scoped BigOperators

namespace Optimization

/-! ### Bisets, reduced union, intersection, and sign representation -/

section BisetBasic
variable {E : Type*}

/-- A *biset* `(S, T)` of `E` consists of two disjoint finite subsets `pos, neg : Finset E`. -/
@[ext]
structure Biset (E : Type*) where
  /-- The positive part `S` of the biset `(S, T)`. -/
  pos : Finset E
  /-- The negative part `T` of the biset `(S, T)`. -/
  neg : Finset E
  /-- Disjointness of `pos` and `neg`. -/
  disjoint : Disjoint pos neg

namespace Biset

/-- The empty biset `(∅, ∅)`. -/
def empty : Biset E := ⟨∅, ∅, Finset.disjoint_empty_left ∅⟩
instance instEmptyCollectionBiset : EmptyCollection (Biset E) := ⟨Biset.empty⟩
instance instInhabitedBiset : Inhabited (Biset E) := ⟨∅⟩
theorem empty_def : (∅ : Biset E) = ⟨∅, ∅, Finset.disjoint_empty_left ∅⟩ := by
  dsimp only [EmptyCollection.emptyCollection, instEmptyCollectionBiset, Biset.empty]
@[simp, grind =] theorem pos_empty : (∅ : Biset E).pos = ∅ := by
  dsimp only [EmptyCollection.emptyCollection, instEmptyCollectionBiset, Biset.empty]
@[simp, grind =] theorem neg_empty : (∅ : Biset E).neg = ∅ := by
  dsimp only [EmptyCollection.emptyCollection, instEmptyCollectionBiset, Biset.empty]

/-- Componentwise inclusion `(S₁, T₁) ⊑ (S₂, T₂)` defined by `S₁ ⊆ S₂ ∧ T₁ ⊆ T₂`. -/
def Subset (u v : Biset E) : Prop := u.pos ⊆ v.pos ∧ u.neg ⊆ v.neg
theorem subset_def (u v : Biset E) : u.Subset v = (u.pos ⊆ v.pos ∧ u.neg ⊆ v.neg) := by
  dsimp only [Subset]
@[simp, grind =] theorem subset_iff {u v : Biset E} :
    u.Subset v ↔ u.pos ⊆ v.pos ∧ u.neg ⊆ v.neg := by dsimp only [Subset]; exact Iff.rfl
instance instLEBiset : LE (Biset E) := ⟨Biset.Subset⟩
theorem le_def (u v : Biset E) : (u ≤ v) = u.Subset v := by dsimp only [LE.le, instLEBiset]
@[simp, grind =] theorem le_iff {u v : Biset E} : u ≤ v ↔ u.pos ⊆ v.pos ∧ u.neg ⊆ v.neg := by
  dsimp only [LE.le, instLEBiset, Subset]; exact Iff.rfl
instance instPartialOrderBiset : PartialOrder (Biset E) where
  le_refl _ := le_iff.mpr ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ h1 h2 := le_iff.mpr
    ⟨(le_iff.mp h1).1.trans (le_iff.mp h2).1, (le_iff.mp h1).2.trans (le_iff.mp h2).2⟩
  le_antisymm _ _ h1 h2 := Biset.ext
    ((le_iff.mp h1).1.antisymm (le_iff.mp h2).1) ((le_iff.mp h1).2.antisymm (le_iff.mp h2).2)
instance instOrderBotBiset : OrderBot (Biset E) where
  bot := ∅; bot_le _ := by rw [le_iff, pos_empty, neg_empty]; simp

/-- Sign-reversal involution `(S, T) ↦ (T, S)` on bisets. -/
def swap (u : Biset E) : Biset E := ⟨u.neg, u.pos, u.disjoint.symm⟩
theorem swap_def (u : Biset E) : u.swap = ⟨u.neg, u.pos, u.disjoint.symm⟩ := by dsimp only [swap]
@[simp, grind =] theorem pos_swap (u : Biset E) : u.swap.pos = u.neg := by dsimp only [swap]
@[simp, grind =] theorem neg_swap (u : Biset E) : u.swap.neg = u.pos := by dsimp only [swap]
@[simp, grind =] theorem swap_swap (u : Biset E) : u.swap.swap = u := by ext <;> simp
private lemma swap_le_swap_iff {u v : Biset E} : u.swap ≤ v.swap ↔ u ≤ v := by
  simp only [le_iff, pos_swap, neg_swap, and_comm]

section DecidableOps
variable [DecidableEq E]
instance instDecidableEqBiset : DecidableEq (Biset E) :=
  fun u v ↦ decidable_of_iff (u.pos = v.pos ∧ u.neg = v.neg) Biset.ext_iff.symm
instance instDecidableRelBisetLE : DecidableRel (α := Biset E) (· ≤ ·) :=
  fun u v ↦ decidable_of_iff (u.pos ⊆ v.pos ∧ u.neg ⊆ v.neg) Biset.le_iff.symm

/-- Intersection `(S₁ ∩ S₂, T₁ ∩ T₂)` of two bisets. -/
def inter (u v : Biset E) : Biset E :=
  ⟨u.pos ∩ v.pos, u.neg ∩ v.neg,
    u.disjoint.mono Finset.inter_subset_left Finset.inter_subset_left⟩
theorem inter_def (u v : Biset E) : u.inter v = ⟨u.pos ∩ v.pos, u.neg ∩ v.neg,
    u.disjoint.mono Finset.inter_subset_left Finset.inter_subset_left⟩ := by dsimp only [inter]
@[simp, grind =] theorem pos_inter (u v : Biset E) : (u.inter v).pos = u.pos ∩ v.pos := by
  dsimp only [inter]
@[simp, grind =] theorem neg_inter (u v : Biset E) : (u.inter v).neg = u.neg ∩ v.neg := by
  dsimp only [inter]
private lemma swap_inter (u v : Biset E) : (u.inter v).swap = u.swap.inter v.swap := by
  ext <;> simp

/-- Reduced union `((S₁ ∪ S₂) \ (T₁ ∪ T₂), (T₁ ∪ T₂) \ (S₁ ∪ S₂))` of two bisets. -/
def redUnion (u v : Biset E) : Biset E :=
  ⟨(u.pos ∪ v.pos) \ (u.neg ∪ v.neg), (u.neg ∪ v.neg) \ (u.pos ∪ v.pos),
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1⟩
theorem redUnion_def (u v : Biset E) : u.redUnion v =
    ⟨(u.pos ∪ v.pos) \ (u.neg ∪ v.neg), (u.neg ∪ v.neg) \ (u.pos ∪ v.pos),
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1⟩ := by dsimp only [redUnion]
@[simp, grind =] theorem pos_redUnion (u v : Biset E) :
    (u.redUnion v).pos = (u.pos ∪ v.pos) \ (u.neg ∪ v.neg) := by dsimp only [redUnion]
@[simp, grind =] theorem neg_redUnion (u v : Biset E) :
    (u.redUnion v).neg = (u.neg ∪ v.neg) \ (u.pos ∪ v.pos) := by dsimp only [redUnion]
private lemma swap_redUnion (u v : Biset E) : (u.redUnion v).swap = u.swap.redUnion v.swap := by
  ext <;> simp
end DecidableOps

/-- Signed biset `X | s = ({e ∈ X | s e = 1}, {e ∈ X | s e = -1})` induced by `s : E → ℤ`. -/
def ofSign (X : Finset E) (s : E → ℤ) : Biset E :=
  ⟨X.filter (fun e ↦ s e = 1), X.filter (fun e ↦ s e = -1), Finset.disjoint_left.mpr fun _ h1 h2 ↦
    by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega⟩
theorem ofSign_def (X : Finset E) (s : E → ℤ) : ofSign X s =
    ⟨X.filter (fun e ↦ s e = 1), X.filter (fun e ↦ s e = -1),
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2; omega⟩ := by dsimp only [ofSign]
@[simp, grind =] theorem pos_ofSign (X : Finset E) (s : E → ℤ) :
    (ofSign X s).pos = X.filter (fun e ↦ s e = 1) := by dsimp only [ofSign]
@[simp, grind =] theorem neg_ofSign (X : Finset E) (s : E → ℤ) :
    (ofSign X s).neg = X.filter (fun e ↦ s e = -1) := by dsimp only [ofSign]

section OrthantDefs
variable [Fintype E] [DecidableEq E]
/-- A biset `u : Biset E` on finite `E` is an *orthant* if `u.pos ∪ u.neg = univ`. -/
def IsOrthant (u : Biset E) : Prop := u.pos ∪ u.neg = Finset.univ
theorem isOrthant_def (u : Biset E) : u.IsOrthant = (u.pos ∪ u.neg = Finset.univ) := by
  dsimp only [IsOrthant]
@[simp, grind =] theorem isOrthant_iff {u : Biset E} :
    u.IsOrthant ↔ u.pos ∪ u.neg = Finset.univ := by dsimp only [IsOrthant]; exact Iff.rfl
theorem IsOrthant.mem_pos_or_neg {u : Biset E} (hu : u.IsOrthant) (e : E) :
    e ∈ u.pos ∨ e ∈ u.neg :=
  Finset.mem_union.mp (by rw [isOrthant_iff.mp hu]; exact Finset.mem_univ e)
theorem isOrthant_ofSign_univ {s : E → ℤ} (hs : ∀ e, s e = 1 ∨ s e = -1) :
    (ofSign Finset.univ s).IsOrthant := by rw [isOrthant_iff]; ext e; simp [hs e]
instance instDecidablePredIsOrthant : DecidablePred (α := Biset E) Biset.IsOrthant :=
  fun u ↦ decidable_of_iff (u.pos ∪ u.neg = Finset.univ) Biset.isOrthant_iff.symm
end OrthantDefs

private def sign [DecidableEq E] (u : Biset E) (e : E) : ℤ :=
  if e ∈ u.pos then 1 else if e ∈ u.neg then -1 else 0
private lemma sign_of_mem_pos [DecidableEq E] {u : Biset E} {e : E} (he : e ∈ u.pos) :
    u.sign e = 1 := by simp [sign, he]
private lemma sign_of_mem_neg [DecidableEq E] {u : Biset E} {e : E} (he : e ∈ u.neg) :
    u.sign e = -1 := by simp [sign, Finset.disjoint_right.mp u.disjoint he, he]
private lemma sign_of_notMem [DecidableEq E] {u : Biset E} {e : E} (hp : e ∉ u.pos)
    (hn : e ∉ u.neg) : u.sign e = 0 := by simp [sign, hp, hn]
private lemma sign_bounds [DecidableEq E] (u : Biset E) (e : E) : -1 ≤ u.sign e ∧ u.sign e ≤ 1 :=
  by rw [sign]; split_ifs <;> decide
private lemma sign_nonpos_of_notMem_pos [DecidableEq E] {u : Biset E} {e : E} (h : e ∉ u.pos) :
    u.sign e ≤ 0 := by rw [sign]; split_ifs <;> decide
private lemma mem_pos_of_sign_eq_one [DecidableEq E] {u : Biset E} {e : E} (h : u.sign e = 1) :
    e ∈ u.pos := by by_contra hp; have := sign_nonpos_of_notMem_pos hp; omega
private lemma mem_neg_of_sign_eq_neg_one [DecidableEq E] {u : Biset E} {e : E}
    (h : u.sign e = -1) : e ∈ u.neg := by rw [sign] at h; split_ifs at h; assumption

/-- Equivalence between `Biset E` and `{p : Finset E × Finset E // p.1 ∩ p.2 = ∅}`. -/
def equivInterEmpty (E : Type*) [DecidableEq E] :
    Biset E ≃ {p : Finset E × Finset E // p.1 ∩ p.2 = ∅} where
  toFun u := ⟨(u.pos, u.neg), Finset.disjoint_iff_inter_eq_empty.mp u.disjoint⟩
  invFun p := ⟨p.1.1, p.1.2, Finset.disjoint_iff_inter_eq_empty.mpr p.2⟩
  left_inv _ := rfl; right_inv _ := rfl
instance instFintypeBiset [Fintype E] [DecidableEq E] : Fintype (Biset E) :=
  Fintype.ofEquiv _ (equivInterEmpty E).symm
instance instFiniteBiset [Finite E] : Finite (Biset E) :=
  @Finite.of_fintype _ (@instFintypeBiset E (Fintype.ofFinite E) (Classical.decEq E))

private def bisetEquivFinThree (E : Type*) [Fintype E] [DecidableEq E] : Biset E ≃ (E → Fin 3)
  where
  toFun u e := if e ∈ u.pos then 1 else if e ∈ u.neg then 2 else 0
  invFun f := ⟨Finset.univ.filter (fun e ↦ f e = 1), Finset.univ.filter (fun e ↦ f e = 2),
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega⟩
  left_inv u := by
    ext e <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;>
      by_cases hp : e ∈ u.pos <;> by_cases hn : e ∈ u.neg <;>
      first | exact absurd hn (Finset.disjoint_left.mp u.disjoint hp) | simp [hp, hn]
  right_inv f := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases f e with ⟨_ | _ | _ | k, hk⟩ <;> simp; omega

/-- There are `3 ^ Fintype.card E` bisets on a finite ground type `E`. -/
theorem card_biset [Fintype E] [DecidableEq E] : Fintype.card (Biset E) = 3 ^ Fintype.card E := by
  rw [Fintype.card_congr (bisetEquivFinThree E), Fintype.card_fun, Fintype.card_fin]

private lemma sum_sub_eq_sum_ite [DecidableEq E] {K : Type*} [AddCommGroup K]
    {A B U : Finset E} (hA : A ⊆ U) (hB : B ⊆ U) (x : E → K) :
    ∑ e ∈ A, x e - ∑ e ∈ B, x e =
      ∑ e ∈ U, ((if e ∈ A then x e else 0) - (if e ∈ B then x e else 0)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hA, Finset.inter_eq_right.mpr hB]

/-- **Coordinatewise Valuation Identity**: evaluating `x` on `u.redUnion v` and `u.inter v`
equals evaluating `x` on `u` and `v`. -/
theorem sum_sub_redUnion_add_inter [DecidableEq E] {K : Type*} [AddCommGroup K]
    (u v : Biset E) (x : E → K) :
    ((∑ e ∈ (u.redUnion v).pos, x e - ∑ e ∈ (u.redUnion v).neg, x e) +
      (∑ e ∈ (u.inter v).pos, x e - ∑ e ∈ (u.inter v).neg, x e)) =
    ((∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e) + (∑ e ∈ v.pos, x e - ∑ e ∈ v.neg, x e)) := by
  let U : Finset E := u.pos ∪ u.neg ∪ v.pos ∪ v.neg
  have hU {A : Finset E} (hA : ∀ e ∈ A, e ∈ u.pos ∨ e ∈ u.neg ∨ e ∈ v.pos ∨ e ∈ v.neg) : A ⊆ U :=
    fun e he ↦ by simp only [U, Finset.mem_union]; obtain h | h | h | h := hA e he <;> tauto
  rw [sum_sub_eq_sum_ite (hU fun _ h ↦ by simp at h; tauto) (hU fun _ h ↦ by simp at h; tauto),
    sum_sub_eq_sum_ite (hU fun _ h ↦ by simp at h; tauto) (hU fun _ h ↦ by simp at h; tauto),
    sum_sub_eq_sum_ite (hU fun _ h ↦ Or.inl h) (hU fun _ h ↦ Or.inr (Or.inl h)),
    sum_sub_eq_sum_ite (hU fun _ h ↦ Or.inr (Or.inr (Or.inl h)))
      (hU fun _ h ↦ Or.inr (Or.inr (Or.inr h))),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [pos_redUnion, neg_redUnion, pos_inter, neg_inter, Finset.mem_sdiff,
    Finset.mem_inter, Finset.mem_union]
  by_cases hp1 : e ∈ u.pos <;> by_cases hn1 : e ∈ u.neg <;>
    by_cases hp2 : e ∈ v.pos <;> by_cases hn2 : e ∈ v.neg <;>
    first
      | exact absurd hn1 (Finset.disjoint_left.mp u.disjoint hp1)
      | exact absurd hn2 (Finset.disjoint_left.mp v.disjoint hp2)
      | simp [hp1, hn1, hp2, hn2]

end Biset
end BisetBasic

/-! ### Bisubmodular functions, bisubmodular polyhedra, and tight-biset uncrossing -/

section BisubmodularDefs
variable {E K : Type*}

/-- A biset function `h : Biset E → K` is *bisubmodular* if `h ∅ = 0` and
`h (u.redUnion v) + h (u.inter v) ≤ h u + h v` for all bisets `u, v : Biset E`. -/
def IsBisubmodular [DecidableEq E] [Add K] [LE K] [Zero K] (h : Biset E → K) : Prop :=
  h ∅ = 0 ∧ ∀ u v : Biset E, h (u.redUnion v) + h (u.inter v) ≤ h u + h v
theorem isBisubmodular_def [DecidableEq E] [Add K] [LE K] [Zero K] (h : Biset E → K) :
    IsBisubmodular h = (h ∅ = 0 ∧ ∀ u v : Biset E, h (u.redUnion v) + h (u.inter v) ≤ h u + h v)
  := by dsimp only [IsBisubmodular]
theorem isBisubmodular_iff [DecidableEq E] [Add K] [LE K] [Zero K]
    {h : Biset E → K} : IsBisubmodular h ↔
      h ∅ = 0 ∧ ∀ u v : Biset E, h (u.redUnion v) + h (u.inter v) ≤ h u + h v := by
  dsimp only [IsBisubmodular]; exact Iff.rfl

namespace IsBisubmodular
variable [DecidableEq E] [Add K] [LE K] [Zero K] {h : Biset E → K}
theorem map_empty (hh : IsBisubmodular h) : h ∅ = 0 := (isBisubmodular_iff.mp hh).1
theorem apply (hh : IsBisubmodular h) (u v : Biset E) :
    h (u.redUnion v) + h (u.inter v) ≤ h u + h v := (isBisubmodular_iff.mp hh).2 u v
theorem swap (hh : IsBisubmodular h) : IsBisubmodular (fun u ↦ h u.swap) := by
  rw [isBisubmodular_iff]; refine ⟨?_, fun u v ↦ ?_⟩
  · rw [show (∅ : Biset E).swap = ∅ by ext <;> simp]; exact hh.map_empty
  · rw [Biset.swap_redUnion, Biset.swap_inter]; exact hh.apply u.swap v.swap
end IsBisubmodular

/-- The *bisubmodular polyhedron*
`B̃(h) = {x : E → K | ∀ u, ∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e ≤ h u}`. -/
def bisubmodularPolyhedron [AddCommGroup K] [LE K] (h : Biset E → K) : Set (E → K) :=
  {x | ∀ u : Biset E, ∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e ≤ h u}
theorem bisubmodularPolyhedron_def [AddCommGroup K] [LE K] (h : Biset E → K) :
    bisubmodularPolyhedron h = {x | ∀ u : Biset E, ∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e ≤ h u} :=
  by dsimp only [bisubmodularPolyhedron]
theorem mem_bisubmodularPolyhedron_iff [AddCommGroup K] [LE K]
    {h : Biset E → K} {x : E → K} :
    x ∈ bisubmodularPolyhedron h ↔ ∀ u : Biset E, ∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e ≤ h u := by
  dsimp only [bisubmodularPolyhedron]; exact Iff.rfl

private lemma sum_neg_sub_sum_neg [AddCommGroup K] (u : Biset E) (x : E → K) :
    (∑ e ∈ u.pos, (-x e) - ∑ e ∈ u.neg, (-x e)) =
      ∑ e ∈ u.swap.pos, x e - ∑ e ∈ u.swap.neg, x e := by
  simp only [Biset.pos_swap, Biset.neg_swap, Finset.sum_neg_distrib]; abel
private lemma neg_mem_bisubmodularPolyhedron_swap_iff [AddCommGroup K] [LE K] {h : Biset E → K}
    {x : E → K} :
    -x ∈ bisubmodularPolyhedron (fun u ↦ h u.swap) ↔ x ∈ bisubmodularPolyhedron h := by
  simp only [mem_bisubmodularPolyhedron_iff, Pi.neg_apply, sum_neg_sub_sum_neg]
  exact ⟨fun H u ↦ by simpa using H u.swap, fun H u ↦ H u.swap⟩

/-- `bisubmodularPolyhedron h` is convex over any ordered module. -/
theorem convex_bisubmodularPolyhedron {R : Type*} [Semiring R] [PartialOrder R] [AddCommGroup K]
    [PartialOrder K] [IsOrderedAddMonoid K] [Module R K] [PosSMulMono R K] (h : Biset E → K) :
    Convex R (bisubmodularPolyhedron h) := by
  rw [convex_iff_add_mem]; intro x hx y hy a b ha hb hab
  rw [mem_bisubmodularPolyhedron_iff] at hx hy ⊢; intro u
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
  calc (a • ∑ e ∈ u.pos, x e + b • ∑ e ∈ u.pos, y e) -
        (a • ∑ e ∈ u.neg, x e + b • ∑ e ∈ u.neg, y e)
      = a • (∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e) +
          b • (∑ e ∈ u.pos, y e - ∑ e ∈ u.neg, y e) := by rw [smul_sub, smul_sub, sub_add_sub_comm]
    _ ≤ a • h u + b • h u :=
        add_le_add (smul_le_smul_of_nonneg_left (hx u) ha) (smul_le_smul_of_nonneg_left (hy u) hb)
    _ = h u := by rw [← add_smul, hab, one_smul]

/-- `bisubmodularPolyhedron h` is closed in the product topology on `E → ℝ`. -/
theorem isClosed_bisubmodularPolyhedron (h : Biset E → ℝ) :
    IsClosed (bisubmodularPolyhedron h) := by
  classical
  have hc (S : Finset E) : Continuous (fun x : E → ℝ ↦ ∑ e ∈ S, x e) := by
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      rw [show (fun x : E → ℝ ↦ ∑ e ∈ insert a s, x e) = (fun x ↦ x a + ∑ e ∈ s, x e) by
        ext x; simp [Finset.sum_insert ha]]
      exact (continuous_apply a).add ih
  rw [show bisubmodularPolyhedron h =
      ⋂ u : Biset E, {x : E → ℝ | ∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e ≤ h u} by
    ext x; simp [mem_bisubmodularPolyhedron_iff]]
  exact isClosed_iInter fun u ↦ isClosed_le ((hc u.pos).sub (hc u.neg)) continuous_const

/-- `bisubmodularPolyhedron h` is compact in the product topology on `E → ℝ`. -/
theorem isCompact_bisubmodularPolyhedron (h : Biset E → ℝ) :
    IsCompact (bisubmodularPolyhedron h) := by
  have hsub : bisubmodularPolyhedron h ⊆ {x : E → ℝ | ∀ e : E,
      x e ∈ Set.Icc (-h ⟨∅, {e}, Finset.disjoint_empty_left {e}⟩)
        (h ⟨{e}, ∅, Finset.disjoint_empty_right {e}⟩)} := fun x hx e ↦ by
    have h1 := mem_bisubmodularPolyhedron_iff.mp hx ⟨∅, {e}, Finset.disjoint_empty_left {e}⟩
    have h2 := mem_bisubmodularPolyhedron_iff.mp hx ⟨{e}, ∅, Finset.disjoint_empty_right {e}⟩
    simp only [Finset.sum_empty, Finset.sum_singleton, zero_sub, sub_zero] at h1 h2
    exact ⟨neg_le.mp h1, h2⟩
  exact IsCompact.of_isClosed_subset (isCompact_pi_infinite fun _ ↦ isCompact_Icc)
    (isClosed_bisubmodularPolyhedron h) hsub

/-- A biset `u : Biset E` is *tight* (`h`-saturated) for `x : E → K` if
`∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e = h u`. -/
def IsTightBiset [AddCommGroup K] (h : Biset E → K) (x : E → K) (u : Biset E) : Prop :=
  ∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e = h u
theorem isTightBiset_def [AddCommGroup K] (h : Biset E → K) (x : E → K) (u : Biset E) :
    IsTightBiset h x u = (∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e = h u) := by
  dsimp only [IsTightBiset]
@[simp, grind =] theorem isTightBiset_iff [AddCommGroup K] {h : Biset E → K} {x : E → K}
    {u : Biset E} : IsTightBiset h x u ↔ ∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e = h u := by
  dsimp only [IsTightBiset]; exact Iff.rfl
private lemma isTightBiset_swap_iff [AddCommGroup K] {h : Biset E → K} {x : E → K} {u : Biset E} :
    IsTightBiset (fun v ↦ h v.swap) (-x) u.swap ↔ IsTightBiset h x u := by
  simp only [isTightBiset_iff, Pi.neg_apply, sum_neg_sub_sum_neg, Biset.swap_swap]

namespace IsTightBiset
variable [DecidableEq E] [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- **Uncrossing of Tight Bisets**: if `h` is bisubmodular and `x ∈ bisubmodularPolyhedron h`,
then for any two tight bisets `u` and `v`, both `u.redUnion v` and `u.inter v` are tight. -/
theorem uncross {h : Biset E → K} {x : E → K} {u v : Biset E} (hh : IsBisubmodular h)
    (hx : x ∈ bisubmodularPolyhedron h) (hu : IsTightBiset h x u) (hv : IsTightBiset h x v) :
    IsTightBiset h x (u.redUnion v) ∧ IsTightBiset h x (u.inter v) := by
  have hx' := mem_bisubmodularPolyhedron_iff.mp hx
  have h1 := hx' (u.redUnion v); have h2 := hx' (u.inter v)
  have hle := add_le_add h1 h2
  rw [Biset.sum_sub_redUnion_add_inter, isTightBiset_iff.mp hu, isTightBiset_iff.mp hv] at hle
  have heq := le_antisymm (hh.apply u v) hle
  rw [← isTightBiset_iff.mp hu, ← isTightBiset_iff.mp hv,
    ← Biset.sum_sub_redUnion_add_inter u v x] at heq
  rw [isTightBiset_iff, isTightBiset_iff]
  exact ⟨le_antisymm h1 (le_of_add_le_add_right ((add_le_add le_rfl h2).trans_eq heq)),
    le_antisymm h2 (le_of_add_le_add_left ((add_le_add h1 le_rfl).trans_eq heq))⟩
theorem redUnion {h : Biset E → K} {x : E → K} {u v : Biset E} (hh : IsBisubmodular h)
    (hx : x ∈ bisubmodularPolyhedron h) (hu : IsTightBiset h x u) (hv : IsTightBiset h x v) :
    IsTightBiset h x (u.redUnion v) := (hu.uncross hh hx hv).1
theorem inter {h : Biset E → K} {x : E → K} {u v : Biset E} (hh : IsBisubmodular h)
    (hx : x ∈ bisubmodularPolyhedron h) (hu : IsTightBiset h x u) (hv : IsTightBiset h x v) :
    IsTightBiset h x (u.inter v) := (hu.uncross hh hx hv).2

end IsTightBiset
end BisubmodularDefs

/-! ### Directional saturation and dependence bisets -/

section SaturationDependence
variable {E K : Type*} [DecidableEq E]

/-- Componentwise intersection `⊓ ℱ` of a nonempty finite family of bisets `ℱ`. -/
noncomputable def Biset.sInf [Fintype E] (ℱ : Finset (Biset E)) (hℱ : ℱ.Nonempty) : Biset E :=
  ⟨Finset.univ.filter (fun e : E ↦ ∀ u ∈ ℱ, e ∈ u.pos),
    Finset.univ.filter (fun e : E ↦ ∀ u ∈ ℱ, e ∈ u.neg),
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ let ⟨u₀, hu₀⟩ := hℱ
      Finset.disjoint_left.mp u₀.disjoint
        ((Finset.mem_filter.mp h1).2 u₀ hu₀) ((Finset.mem_filter.mp h2).2 u₀ hu₀)⟩
@[simp, grind =] theorem Biset.pos_sInf [Fintype E] (ℱ : Finset (Biset E)) (hℱ : ℱ.Nonempty) :
    (Biset.sInf ℱ hℱ).pos = Finset.univ.filter (fun e : E ↦ ∀ u ∈ ℱ, e ∈ u.pos) := by
  dsimp only [Biset.sInf]
@[simp, grind =] theorem Biset.neg_sInf [Fintype E] (ℱ : Finset (Biset E)) (hℱ : ℱ.Nonempty) :
    (Biset.sInf ℱ hℱ).neg = Finset.univ.filter (fun e : E ↦ ∀ u ∈ ℱ, e ∈ u.neg) := by
  dsimp only [Biset.sInf]
private lemma biset_sInf_le [Fintype E] {ℱ : Finset (Biset E)} (hℱ : ℱ.Nonempty) {u : Biset E}
    (hu : u ∈ ℱ) : Biset.sInf ℱ hℱ ≤ u := by
  rw [Biset.le_iff, Biset.pos_sInf, Biset.neg_sInf]
  exact ⟨fun _ h ↦ (Finset.mem_filter.mp h).2 u hu, fun _ h ↦ (Finset.mem_filter.mp h).2 u hu⟩
private lemma biset_sInf_mem_of_inter_closed [Fintype E] (ℱ : Finset (Biset E))
    (hℱ : ℱ.Nonempty) (hinter : ∀ u ∈ ℱ, ∀ v ∈ ℱ, u.inter v ∈ ℱ) : Biset.sInf ℱ hℱ ∈ ℱ := by
  obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image ℱ (fun u ↦ u.pos.card + u.neg.card) hℱ
  have hsub (v) (hv : v ∈ ℱ) : u₀ ≤ v := by
    have hc := hmin (u₀.inter v) (hinter u₀ hu₀ v hv)
    rw [Biset.pos_inter, Biset.neg_inter] at hc
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := u₀.pos) (s₂ := v.pos))
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := u₀.neg) (s₂ := v.neg))
    exact Biset.le_iff.mpr
      ⟨(Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega) :
          u₀.pos ∩ v.pos = u₀.pos) ▸ Finset.inter_subset_right,
       (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega) :
          u₀.neg ∩ v.neg = u₀.neg) ▸ Finset.inter_subset_right⟩
  exact (le_antisymm (biset_sInf_le hℱ hu₀) (Biset.le_iff.mpr
    ⟨fun _ h ↦ by
        rw [Biset.pos_sInf, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun v hv ↦ (Biset.le_iff.mp (hsub v hv)).1 h⟩,
     fun _ h ↦ by
        rw [Biset.neg_sInf, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun v hv ↦ (Biset.le_iff.mp (hsub v hv)).2 h⟩⟩)) ▸ hu₀

section SatGroup
variable [AddCommGroup K]

/-- Positive saturation set `sat⁺(x) = {i ∈ E | ¬ ∃ α > 0, x + α e_i ∈ B̃(h)}`. -/
def posSatSet [Preorder K] (h : Biset E → K) (x : E → K) : Set E :=
  {i : E | ¬ ∃ α : K, 0 < α ∧ Function.update x i (x i + α) ∈ bisubmodularPolyhedron h}
theorem posSatSet_def [Preorder K] (h : Biset E → K) (x : E → K) : posSatSet h x =
    {i : E | ¬ ∃ α : K, 0 < α ∧ Function.update x i (x i + α) ∈ bisubmodularPolyhedron h} := by
  dsimp only [posSatSet]
theorem mem_posSatSet_iff [Preorder K] {h : Biset E → K} {x : E → K} {i : E} :
    i ∈ posSatSet h x ↔
      ¬ ∃ α : K, 0 < α ∧ Function.update x i (x i + α) ∈ bisubmodularPolyhedron h := by
  dsimp only [posSatSet]; exact Iff.rfl

/-- Negative saturation set `sat⁻(x) = {i ∈ E | ¬ ∃ α > 0, x - α e_i ∈ B̃(h)}`. -/
def negSatSet [Preorder K] (h : Biset E → K) (x : E → K) : Set E :=
  {i : E | ¬ ∃ α : K, 0 < α ∧ Function.update x i (x i - α) ∈ bisubmodularPolyhedron h}
theorem negSatSet_def [Preorder K] (h : Biset E → K) (x : E → K) : negSatSet h x =
    {i : E | ¬ ∃ α : K, 0 < α ∧ Function.update x i (x i - α) ∈ bisubmodularPolyhedron h} := by
  dsimp only [negSatSet]
theorem mem_negSatSet_iff [Preorder K] {h : Biset E → K} {x : E → K} {i : E} :
    i ∈ negSatSet h x ↔
      ¬ ∃ α : K, 0 < α ∧ Function.update x i (x i - α) ∈ bisubmodularPolyhedron h := by
  dsimp only [negSatSet]; exact Iff.rfl

private lemma neg_update_sub (x : E → K) (i : E) (α : K) :
    -(Function.update x i (x i - α)) = Function.update (-x) i ((-x) i + α) := by
  ext e; by_cases he : e = i <;> simp [he, sub_eq_add_neg, add_comm]
private lemma mem_negSatSet_iff_mem_posSatSet_swap [Preorder K] {h : Biset E → K} {x : E → K}
    {i : E} : i ∈ negSatSet h x ↔ i ∈ posSatSet (fun u ↦ h u.swap) (-x) := by
  rw [mem_negSatSet_iff, mem_posSatSet_iff]
  exact not_congr (exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    rw [← neg_mem_bisubmodularPolyhedron_swap_iff, neg_update_sub])
private lemma sum_sub_update (x : E → K) (u : Biset E) (i : E) (δ : K) :
    (∑ e ∈ u.pos, Function.update x i (x i + δ) e -
        ∑ e ∈ u.neg, Function.update x i (x i + δ) e) =
      (∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e) + u.sign i • δ := by
  have hs (S : Finset E) : ∑ e ∈ S, Function.update x i (x i + δ) e =
      (∑ e ∈ S, x e) + if i ∈ S then δ else 0 := by
    rw [← Finset.sum_ite_eq' S i (fun _ ↦ δ), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : e = i <;> simp [h]
  rw [hs u.pos, hs u.neg, Biset.sign]
  by_cases hp : i ∈ u.pos
  · simp [hp, Finset.disjoint_left.mp u.disjoint hp]; abel
  · by_cases hn : i ∈ u.neg <;> simp [hp, hn]; abel

/-- **Positive Saturation Characterization**: `i ∈ posSatSet h x` iff `i ∈ u.pos` for some
tight biset `u`. -/
theorem mem_posSatSet_iff_exists_tight [Finite E] [LinearOrder K] [IsOrderedAddMonoid K]
    {h : Biset E → K} {x : E → K} (hx : x ∈ bisubmodularPolyhedron h) (i : E) :
    i ∈ posSatSet h x ↔ ∃ u : Biset E, i ∈ u.pos ∧ IsTightBiset h x u := by
  have := Fintype.ofFinite E; have hx' := mem_bisubmodularPolyhedron_iff.mp hx
  rw [mem_posSatSet_iff]; refine ⟨fun hi ↦ ?_, ?_⟩
  · by_contra hno; push Not at hno
    let S : Finset (Biset E) := Finset.univ.filter (fun u : Biset E ↦ i ∈ u.pos)
    have hS : S.Nonempty := ⟨⟨{i}, ∅, Finset.disjoint_empty_right {i}⟩, by simp [S]⟩
    let α : K := S.inf' hS (fun u ↦ h u - (∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e))
    have hα : 0 < α := (Finset.lt_inf'_iff hS).mpr fun u hu ↦
      sub_pos.mpr ((hx' u).lt_of_ne (hno u (Finset.mem_filter.mp hu).2))
    refine hi ⟨α, hα, mem_bisubmodularPolyhedron_iff.mpr fun u ↦ ?_⟩; rw [sum_sub_update]
    by_cases hp : i ∈ u.pos
    · rw [Biset.sign_of_mem_pos hp, one_zsmul]
      exact add_le_of_le_sub_left (Finset.inf'_le (f := fun v ↦ h v - (∑ e ∈ v.pos, x e -
        ∑ e ∈ v.neg, x e)) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hp⟩))
    · have hnp : u.sign i • α ≤ 0 := neg_nonneg.mp (by
        rw [← neg_smul]
        exact smul_nonneg (neg_nonneg.mpr (Biset.sign_nonpos_of_notMem_pos hp)) hα.le)
      exact (add_le_of_nonpos_right hnp).trans (hx' u)
  · rintro ⟨u, hip, hu⟩ ⟨α, hα, hfeas⟩
    have hle := mem_bisubmodularPolyhedron_iff.mp hfeas u
    rw [sum_sub_update, Biset.sign_of_mem_pos hip, one_zsmul, isTightBiset_iff.mp hu] at hle
    exact hα.not_ge (le_of_add_le_add_left (hle.trans_eq (add_zero (h u)).symm))

/-- **Negative Saturation Characterization**: `i ∈ negSatSet h x` iff `i ∈ u.neg` for some
tight biset `u`. -/
theorem mem_negSatSet_iff_exists_tight [Finite E] [LinearOrder K] [IsOrderedAddMonoid K]
    {h : Biset E → K} {x : E → K} (hx : x ∈ bisubmodularPolyhedron h) (i : E) :
    i ∈ negSatSet h x ↔ ∃ u : Biset E, i ∈ u.neg ∧ IsTightBiset h x u := by
  rw [mem_negSatSet_iff_mem_posSatSet_swap,
    mem_posSatSet_iff_exists_tight (neg_mem_bisubmodularPolyhedron_swap_iff.mpr hx) i]
  exact ⟨fun ⟨u, h1, h2⟩ ↦ ⟨u.swap, h1, isTightBiset_swap_iff.mp (by simpa using h2)⟩,
    fun ⟨u, h1, h2⟩ ↦ ⟨u.swap, h1, isTightBiset_swap_iff.mpr h2⟩⟩

/-- **Discrete Unit-Step Positive Saturation (`ℤ`)**: `x + e_i ∈ B̃(h)` iff
`i ∉ posSatSet h x`. -/
theorem update_add_one_mem_bisubmodularPolyhedron_iff [Finite E] {h : Biset E → ℤ} {x : E → ℤ}
    (hx : x ∈ bisubmodularPolyhedron h) (i : E) :
    Function.update x i (x i + 1) ∈ bisubmodularPolyhedron h ↔ i ∉ posSatSet h x := by
  have hx' := mem_bisubmodularPolyhedron_iff.mp hx
  refine ⟨fun h1 hs ↦ (mem_posSatSet_iff.mp hs) ⟨1, zero_lt_one, h1⟩, fun hns ↦ ?_⟩
  rw [mem_posSatSet_iff_exists_tight hx] at hns; push Not at hns
  rw [mem_bisubmodularPolyhedron_iff]; intro u; rw [sum_sub_update]
  by_cases hp : i ∈ u.pos
  · rw [Biset.sign_of_mem_pos hp, one_zsmul]; have := (hx' u).lt_of_ne (hns u hp); omega
  · have := Biset.sign_nonpos_of_notMem_pos hp; have := hx' u
    simp only [zsmul_eq_mul, Int.cast_id, mul_one]; omega

/-- **Discrete Unit-Step Negative Saturation (`ℤ`)**: `x - e_i ∈ B̃(h)` iff
`i ∉ negSatSet h x`. -/
theorem update_sub_one_mem_bisubmodularPolyhedron_iff [Finite E] {h : Biset E → ℤ} {x : E → ℤ}
    (hx : x ∈ bisubmodularPolyhedron h) (i : E) :
    Function.update x i (x i - 1) ∈ bisubmodularPolyhedron h ↔ i ∉ negSatSet h x := by
  rw [mem_negSatSet_iff_mem_posSatSet_swap, ← update_add_one_mem_bisubmodularPolyhedron_iff
      (neg_mem_bisubmodularPolyhedron_swap_iff.mpr hx) i,
    ← neg_mem_bisubmodularPolyhedron_swap_iff, neg_update_sub]

/-- Two-coordinate perturbation `x + a e_i + b e_j` of a vector `x : E → K`. -/
def unitPerturb (x : E → K) (i j : E) (a b : K) (e : E) : K :=
  x e + (if e = i then a else 0) + (if e = j then b else 0)
theorem unitPerturb_def (x : E → K) (i j : E) (a b : K) : unitPerturb x i j a b =
    fun e ↦ x e + (if e = i then a else 0) + (if e = j then b else 0) := by
  funext e; dsimp only [unitPerturb]
@[simp, grind =] theorem unitPerturb_apply (x : E → K) (i j : E) (a b : K) (e : E) :
    unitPerturb x i j a b e = x e + (if e = i then a else 0) + (if e = j then b else 0) := by
  dsimp only [unitPerturb]
private lemma unitPerturb_neg_mem_swap_iff [LE K] (h : Biset E → K) (x : E → K) (i j : E)
    (a b : K) : unitPerturb x i j (-a) (-b) ∈ bisubmodularPolyhedron h ↔
      unitPerturb (-x) i j a b ∈ bisubmodularPolyhedron (fun u ↦ h u.swap) := by
  rw [← neg_mem_bisubmodularPolyhedron_swap_iff, show -(unitPerturb x i j (-a) (-b)) =
    unitPerturb (-x) i j a b by ext e; simp only [Pi.neg_apply, unitPerturb_apply]
                                split_ifs <;> abel]
private lemma sum_sub_unitPerturb (x : E → K) (u : Biset E) (i j : E) (a b : K) :
    (∑ e ∈ u.pos, unitPerturb x i j a b e - ∑ e ∈ u.neg, unitPerturb x i j a b e) =
      (∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e) + (u.sign i • a + u.sign j • b) := by
  have heq : unitPerturb x i j a b = Function.update (Function.update x i (x i + a)) j
      (Function.update x i (x i + a) j + b) := by
    ext e; by_cases hej : e = j <;> by_cases hei : e = i <;> simp_all
  rw [heq, sum_sub_update, sum_sub_update, add_assoc]

/-- Finite family of `x`-tight bisets containing `i` in their positive part. -/
noncomputable def tightPosBisets [Fintype E] (h : Biset E → K) (x : E → K) (i : E) :
    Finset (Biset E) :=
  @Finset.filter (Biset E) (fun u ↦ i ∈ u.pos ∧ IsTightBiset h x u) (Classical.decPred _)
    Finset.univ
@[simp, grind =] theorem mem_tightPosBisets_iff [Fintype E] {h : Biset E → K} {x : E → K}
    {i : E} {u : Biset E} : u ∈ tightPosBisets h x i ↔ i ∈ u.pos ∧ IsTightBiset h x u := by
  dsimp only [tightPosBisets]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨And.right, fun H ↦ ⟨Finset.mem_univ u, H⟩⟩

/-- Positive dependence biset `dep(x, +i)`, the minimal tight biset containing `i` in its
positive part when `i ∈ posSatSet h x` (and `∅` otherwise). -/
noncomputable def depPos [Fintype E] (h : Biset E → K) (x : E → K) (i : E) : Biset E :=
  if hℱ : (tightPosBisets h x i).Nonempty then Biset.sInf (tightPosBisets h x i) hℱ else ∅
theorem depPos_def [Fintype E] (h : Biset E → K) (x : E → K) (i : E) : depPos h x i =
    if hℱ : (tightPosBisets h x i).Nonempty then Biset.sInf (tightPosBisets h x i) hℱ else ∅ :=
  by dsimp only [depPos]

/-- Negative dependence biset `dep(x, -i)`, the minimal tight biset containing `i` in its
negative part when `i ∈ negSatSet h x` (and `∅` otherwise). -/
noncomputable def depNeg [Fintype E] (h : Biset E → K) (x : E → K) (i : E) : Biset E :=
  (depPos (fun u ↦ h u.swap) (-x) i).swap
theorem depNeg_def [Fintype E] (h : Biset E → K) (x : E → K) (i : E) :
    depNeg h x i = (depPos (fun u ↦ h u.swap) (-x) i).swap := by dsimp only [depNeg]

private lemma tightPosBisets_nonempty_iff [Fintype E] [LinearOrder K] [IsOrderedAddMonoid K]
    {h : Biset E → K} {x : E → K} (hx : x ∈ bisubmodularPolyhedron h) (i : E) :
    (tightPosBisets h x i).Nonempty ↔ i ∈ posSatSet h x := by
  rw [mem_posSatSet_iff_exists_tight hx]; simp [Finset.Nonempty]

theorem depPos_mem_tight [Fintype E] [LinearOrder K] [IsOrderedAddMonoid K] {h : Biset E → K}
    (hh : IsBisubmodular h) {x : E → K} (hx : x ∈ bisubmodularPolyhedron h) {i : E}
    (hi : i ∈ posSatSet h x) : IsTightBiset h x (depPos h x i) := by
  have hℱ := (tightPosBisets_nonempty_iff hx i).mpr hi; rw [depPos_def]; split_ifs
  exact (mem_tightPosBisets_iff.mp (biset_sInf_mem_of_inter_closed _ hℱ fun u hu v hv ↦
    mem_tightPosBisets_iff.mpr ⟨Finset.mem_inter.mpr
      ⟨(mem_tightPosBisets_iff.mp hu).1, (mem_tightPosBisets_iff.mp hv).1⟩,
      (mem_tightPosBisets_iff.mp hu).2.inter hh hx (mem_tightPosBisets_iff.mp hv).2⟩)).2
theorem mem_depPos_pos [Fintype E] [LinearOrder K] [IsOrderedAddMonoid K] {h : Biset E → K}
    {x : E → K} (hx : x ∈ bisubmodularPolyhedron h) {i : E} (hi : i ∈ posSatSet h x) :
    i ∈ (depPos h x i).pos := by
  have hℱ := (tightPosBisets_nonempty_iff hx i).mpr hi; rw [depPos_def]; split_ifs
  rw [Biset.pos_sInf, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun u hu ↦ (mem_tightPosBisets_iff.mp hu).1⟩
theorem depPos_le_of_isTightBiset [Fintype E] {h : Biset E → K} {x : E → K} {i : E} {u : Biset E}
    (hip : i ∈ u.pos) (hu : IsTightBiset h x u) : depPos h x i ≤ u := by
  have huℱ : u ∈ tightPosBisets h x i := mem_tightPosBisets_iff.mpr ⟨hip, hu⟩
  rw [depPos_def]; split_ifs with hℱ; { exact biset_sInf_le hℱ huℱ }; exact absurd ⟨u, huℱ⟩ hℱ
theorem depPos_eq_empty_of_notMem [Fintype E] [LinearOrder K] [IsOrderedAddMonoid K]
    {h : Biset E → K} {x : E → K} (hx : x ∈ bisubmodularPolyhedron h) {i : E}
    (hi : i ∉ posSatSet h x) : depPos h x i = ∅ := by
  rw [depPos_def]; split_ifs with hℱ; { exact absurd ((tightPosBisets_nonempty_iff hx i).mp hℱ) hi }
  rfl
theorem depNeg_mem_tight [Fintype E] [LinearOrder K] [IsOrderedAddMonoid K] {h : Biset E → K}
    (hh : IsBisubmodular h) {x : E → K} (hx : x ∈ bisubmodularPolyhedron h) {i : E}
    (hi : i ∈ negSatSet h x) : IsTightBiset h x (depNeg h x i) := by
  rw [depNeg_def, ← isTightBiset_swap_iff]
  simpa using depPos_mem_tight hh.swap (neg_mem_bisubmodularPolyhedron_swap_iff.mpr hx)
    (mem_negSatSet_iff_mem_posSatSet_swap.mp hi)
theorem mem_depNeg_neg [Fintype E] [LinearOrder K] [IsOrderedAddMonoid K] {h : Biset E → K}
    {x : E → K} (hx : x ∈ bisubmodularPolyhedron h) {i : E} (hi : i ∈ negSatSet h x) :
    i ∈ (depNeg h x i).neg := by
  rw [depNeg_def, Biset.neg_swap]
  exact mem_depPos_pos (neg_mem_bisubmodularPolyhedron_swap_iff.mpr hx)
    (mem_negSatSet_iff_mem_posSatSet_swap.mp hi)
theorem depNeg_le_of_isTightBiset [Fintype E] {h : Biset E → K} {x : E → K} {i : E} {u : Biset E}
    (hin : i ∈ u.neg) (hu : IsTightBiset h x u) : depNeg h x i ≤ u := by
  rw [depNeg_def, ← Biset.swap_le_swap_iff, Biset.swap_swap]
  exact depPos_le_of_isTightBiset hin (isTightBiset_swap_iff.mpr hu)

private def depPosMem [Fintype E] (h : Biset E → K) (x : E → K) (i j : E) (s₂ : ℤ) : Prop :=
  if s₂ = 1 then j ∈ (depPos h x i).neg else j ∈ (depPos h x i).pos
private lemma mem_redUnion_pos_left {u v : Biset E} {i : E} (hu : i ∈ u.pos) (hv : i ∉ v.neg) :
    i ∈ (u.redUnion v).pos := by
  simp only [Biset.pos_redUnion, Finset.mem_sdiff, Finset.mem_union, not_or]
  exact ⟨Or.inl hu, Finset.disjoint_left.mp u.disjoint hu, hv⟩
private lemma sign_add_mul_sign_le_zero_of_tight_depPos [Fintype E] [LinearOrder K]
    [IsOrderedAddMonoid K] {h : Biset E → K} (hh : IsBisubmodular h) {x : E → K}
    (hx : x ∈ bisubmodularPolyhedron h) {i j : E} (hi : i ∈ posSatSet h x) {s₂ : ℤ}
    (hs₂ : s₂ = 1 ∨ s₂ = -1) (hj : depPosMem h x i j s₂) {u : Biset E} (hu : IsTightBiset h x u) :
    u.sign i + s₂ * u.sign j ≤ 0 := by
  by_cases hip : i ∈ u.pos
  · rw [Biset.sign_of_mem_pos hip]; have hle := Biset.le_iff.mp (depPos_le_of_isTightBiset hip hu)
    rcases hs₂ with rfl | rfl
    · rw [Biset.sign_of_mem_neg (hle.2 (by simpa [depPosMem] using hj))]; norm_num
    · rw [Biset.sign_of_mem_pos (hle.1 (by simpa [depPosMem] using hj))]; norm_num
  · by_cases hin : i ∈ u.neg
    · rw [Biset.sign_of_mem_neg hin]; have := Biset.sign_bounds u j
      rcases hs₂ with rfl | rfl <;> omega
    · rw [Biset.sign_of_notMem hip hin]
      have hle := Biset.le_iff.mp (depPos_le_of_isTightBiset (mem_redUnion_pos_left
        (mem_depPos_pos hx hi) hin) ((depPos_mem_tight hh hx hi).redUnion hh hx hu))
      rcases hs₂ with rfl | rfl
      · by_cases hjp : j ∈ u.pos
        · exact absurd (Finset.mem_union_right _ hjp)
            (Finset.mem_sdiff.mp (hle.2 (by simpa [depPosMem] using hj))).2
        · have := Biset.sign_nonpos_of_notMem_pos hjp; omega
      · by_cases hjn : j ∈ u.neg
        · exact absurd (Finset.mem_union_right _ hjn)
            (Finset.mem_sdiff.mp (hle.1 (by simpa [depPosMem] using hj))).2
        · by_cases hjp : j ∈ u.pos
          · rw [Biset.sign_of_mem_pos hjp]; norm_num
          · rw [Biset.sign_of_notMem hjp hjn]; norm_num
private lemma depPosMem_of_unitPerturb_mem [Fintype E] [LinearOrder K] [IsOrderedAddMonoid K]
    {h : Biset E → K} (hh : IsBisubmodular h) {x : E → K} (hx : x ∈ bisubmodularPolyhedron h)
    {i : E} (hi : i ∈ posSatSet h x) (j : E) {s₂ : ℤ} (hs₂ : s₂ = 1 ∨ s₂ = -1) {a : K}
    (ha : 0 < a) (hfeas : unitPerturb x i j a (s₂ • a) ∈ bisubmodularPolyhedron h) :
    depPosMem h x i j s₂ := by
  have hle := mem_bisubmodularPolyhedron_iff.mp hfeas (depPos h x i)
  rw [sum_sub_unitPerturb, Biset.sign_of_mem_pos (mem_depPos_pos hx hi), one_zsmul,
    isTightBiset_iff.mp (depPos_mem_tight hh hx hi)] at hle
  have hnp : (1 + (depPos h x i).sign j * s₂) • a ≤ 0 := by
    rw [add_zsmul, one_zsmul, mul_zsmul]
    exact le_of_add_le_add_left (hle.trans_eq (add_zero _).symm)
  have hz : 1 + s₂ * (depPos h x i).sign j ≤ 0 := by
    rw [mul_comm s₂]; by_contra! hpos; exact hnp.not_gt (zsmul_pos ha hpos)
  have := Biset.sign_bounds (depPos h x i) j
  rcases hs₂ with rfl | rfl
  · simpa [depPosMem] using Biset.mem_neg_of_sign_eq_neg_one (by omega)
  · simpa [depPosMem] using Biset.mem_pos_of_sign_eq_one (by omega)
end SatGroup

private lemma exists_pos_unitPerturb_of_tight_le_zero [Finite E] {h : Biset E → ℝ} {x : E → ℝ}
    (hx : x ∈ bisubmodularPolyhedron h) {i j : E} {s₂ : ℤ} (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (htight : ∀ u : Biset E, IsTightBiset h x u → u.sign i + s₂ * u.sign j ≤ 0) :
    ∃ α : ℝ, 0 < α ∧ unitPerturb x i j α ((s₂ : ℝ) * α) ∈ bisubmodularPolyhedron h := by
  classical
  have := Fintype.ofFinite E; have hx' := mem_bisubmodularPolyhedron_iff.mp hx
  let S := Finset.univ.filter (fun u : Biset E ↦ ¬ IsTightBiset h x u)
  let α : ℝ := if hS : S.Nonempty then
    S.inf' hS (fun u ↦ (h u - (∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e)) / 2) else 1
  have hα : 0 < α := by
    dsimp only [α]; split_ifs with hS
    · exact (Finset.lt_inf'_iff hS).mpr fun u hu ↦ by
        linarith [(hx' u).lt_of_ne (Finset.mem_filter.mp hu).2]
    · exact zero_lt_one
  refine ⟨α, hα, mem_bisubmodularPolyhedron_iff.mpr fun u ↦ ?_⟩
  rw [sum_sub_unitPerturb, show u.sign i • α + u.sign j • ((s₂ : ℝ) * α) =
      ((u.sign i + s₂ * u.sign j : ℤ) : ℝ) * α by
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul]; ring]
  by_cases hu : IsTightBiset h x u
  · have : ((u.sign i + s₂ * u.sign j : ℤ) : ℝ) ≤ 0 := by exact_mod_cast htight u hu
    linarith [mul_nonpos_of_nonpos_of_nonneg this hα.le, hx' u]
  · have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    have hα_le : α ≤ (h u - (∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e)) / 2 := by
      dsimp only [α]; split_ifs with hS
      · exact Finset.inf'_le (f := fun v ↦ (h v - (∑ e ∈ v.pos, x e - ∑ e ∈ v.neg, x e)) / 2) huS
      · exact absurd ⟨u, huS⟩ hS
    have := Biset.sign_bounds u i; have := Biset.sign_bounds u j
    have h2 : ((u.sign i + s₂ * u.sign j : ℤ) : ℝ) ≤ 2 := by
      exact_mod_cast (by rcases hs₂ with rfl | rfl <;> omega : u.sign i + s₂ * u.sign j ≤ 2)
    linarith [mul_le_mul_of_nonneg_right h2 hα.le]

private lemma depPosMem_iff_real [Fintype E] {h : Biset E → ℝ} (hh : IsBisubmodular h)
    {x : E → ℝ} (hx : x ∈ bisubmodularPolyhedron h) {i : E} (hi : i ∈ posSatSet h x) (j : E)
    {s₂ : ℤ} (hs₂ : s₂ = 1 ∨ s₂ = -1) : depPosMem h x i j s₂ ↔
      ∃ α : ℝ, 0 < α ∧ unitPerturb x i j α ((s₂ : ℝ) * α) ∈ bisubmodularPolyhedron h :=
  ⟨fun hj ↦ exists_pos_unitPerturb_of_tight_le_zero hx hs₂
      (fun _ hu ↦ sign_add_mul_sign_le_zero_of_tight_depPos hh hx hi hs₂ hj hu),
   fun ⟨_, hα, hfeas⟩ ↦ depPosMem_of_unitPerturb_mem hh hx hi j hs₂ hα
      (by simpa only [zsmul_eq_mul] using hfeas)⟩
/-- **Continuous Positive-Part Dependence (`ℝ`)**: for `i ∈ posSatSet h x`,
`j ∈ (depPos h x i).pos` iff `x + α e_i - α e_j ∈ B̃(h)` for some `α > 0`. -/
theorem mem_depPos_pos_iff [Fintype E] {h : Biset E → ℝ} (hh : IsBisubmodular h) {x : E → ℝ}
    (hx : x ∈ bisubmodularPolyhedron h) {i : E} (hi : i ∈ posSatSet h x) (j : E) :
    j ∈ (depPos h x i).pos ↔
      ∃ α : ℝ, 0 < α ∧ unitPerturb x i j α (-α) ∈ bisubmodularPolyhedron h := by
  simpa [depPosMem] using depPosMem_iff_real hh hx hi j (s₂ := -1) (Or.inr rfl)
/-- **Continuous Negative-Part Dependence (`ℝ`)**: for `i ∈ posSatSet h x`,
`j ∈ (depPos h x i).neg` iff `x + α e_i + α e_j ∈ B̃(h)` for some `α > 0`. -/
theorem mem_depPos_neg_iff [Fintype E] {h : Biset E → ℝ} (hh : IsBisubmodular h) {x : E → ℝ}
    (hx : x ∈ bisubmodularPolyhedron h) {i : E} (hi : i ∈ posSatSet h x) (j : E) :
    j ∈ (depPos h x i).neg ↔
      ∃ α : ℝ, 0 < α ∧ unitPerturb x i j α α ∈ bisubmodularPolyhedron h := by
  simpa [depPosMem] using depPosMem_iff_real hh hx hi j (s₂ := 1) (Or.inl rfl)
/-- **Continuous Positive-Part Dependence for `depNeg` (`ℝ`)**: for `i ∈ negSatSet h x`,
`j ∈ (depNeg h x i).pos` iff `x - α e_i - α e_j ∈ B̃(h)` for some `α > 0`. -/
theorem mem_depNeg_pos_iff [Fintype E] {h : Biset E → ℝ} (hh : IsBisubmodular h) {x : E → ℝ}
    (hx : x ∈ bisubmodularPolyhedron h) {i : E} (hi : i ∈ negSatSet h x) (j : E) :
    j ∈ (depNeg h x i).pos ↔
      ∃ α : ℝ, 0 < α ∧ unitPerturb x i j (-α) (-α) ∈ bisubmodularPolyhedron h := by
  rw [depNeg_def, Biset.pos_swap, mem_depPos_neg_iff hh.swap
    (neg_mem_bisubmodularPolyhedron_swap_iff.mpr hx)
    (mem_negSatSet_iff_mem_posSatSet_swap.mp hi) j]
  exact exists_congr fun α ↦ and_congr_right fun _ ↦ (unitPerturb_neg_mem_swap_iff h x i j α α).symm
/-- **Continuous Negative-Part Dependence for `depNeg` (`ℝ`)**: for `i ∈ negSatSet h x`,
`j ∈ (depNeg h x i).neg` iff `x - α e_i + α e_j ∈ B̃(h)` for some `α > 0`. -/
theorem mem_depNeg_neg_iff [Fintype E] {h : Biset E → ℝ} (hh : IsBisubmodular h) {x : E → ℝ}
    (hx : x ∈ bisubmodularPolyhedron h) {i : E} (hi : i ∈ negSatSet h x) (j : E) :
    j ∈ (depNeg h x i).neg ↔
      ∃ α : ℝ, 0 < α ∧ unitPerturb x i j (-α) α ∈ bisubmodularPolyhedron h := by
  rw [depNeg_def, Biset.neg_swap, mem_depPos_pos_iff hh.swap
    (neg_mem_bisubmodularPolyhedron_swap_iff.mpr hx)
    (mem_negSatSet_iff_mem_posSatSet_swap.mp hi) j]
  exact exists_congr fun α ↦ and_congr_right fun _ ↦ by
    simpa only [neg_neg] using (unitPerturb_neg_mem_swap_iff h x i j α (-α)).symm
private lemma depPosMem_iff_int [Fintype E] {h : Biset E → ℤ} (hh : IsBisubmodular h)
    {x : E → ℤ} (hx : x ∈ bisubmodularPolyhedron h) {i : E} (hi : i ∈ posSatSet h x) (j : E)
    {s₂ : ℤ} (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    depPosMem h x i j s₂ ↔ unitPerturb x i j 1 s₂ ∈ bisubmodularPolyhedron h := by
  refine ⟨fun hj ↦ ?_,
    fun hfeas ↦ depPosMem_of_unitPerturb_mem hh hx hi j hs₂ zero_lt_one (by simpa using hfeas)⟩
  have hx' := mem_bisubmodularPolyhedron_iff.mp hx
  rw [mem_bisubmodularPolyhedron_iff]; intro u; rw [sum_sub_unitPerturb]
  simp only [zsmul_eq_mul, Int.cast_id, mul_one]
  by_cases hu : IsTightBiset h x u
  · linarith [sign_add_mul_sign_le_zero_of_tight_depPos hh hx hi hs₂ hj hu, hx' u]
  · have := Biset.sign_bounds u i; have := Biset.sign_bounds u j
    by_cases hslack : ∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e = h u - 1
    · by_cases h2 : u.sign i = 1 ∧ s₂ * u.sign j = 1
      · exfalso; have hip := Biset.mem_pos_of_sign_eq_one h2.1
        have hor : IsTightBiset h x ((depPos h x i).redUnion u) ∨
            IsTightBiset h x ((depPos h x i).inter u) := by
          by_contra! hnot
          have := Int.add_one_le_iff.mpr ((hx' ((depPos h x i).redUnion u)).lt_of_ne hnot.1)
          have := Int.add_one_le_iff.mpr ((hx' ((depPos h x i).inter u)).lt_of_ne hnot.2)
          have := hh.apply (depPos h x i) u
          have := Biset.sum_sub_redUnion_add_inter (depPos h x i) u x
          have := isTightBiset_iff.mp (depPos_mem_tight hh hx hi); linarith
        rcases hor with ht | ht
        · have hle := Biset.le_iff.mp (depPos_le_of_isTightBiset (mem_redUnion_pos_left
            (mem_depPos_pos hx hi) (Finset.disjoint_left.mp u.disjoint hip)) ht)
          rcases hs₂ with rfl | rfl
          · exact (Finset.mem_sdiff.mp (hle.2 (by simpa [depPosMem] using hj))).2
              (Finset.mem_union_right _ (Biset.mem_pos_of_sign_eq_one (by omega)))
          · exact (Finset.mem_sdiff.mp (hle.1 (by simpa [depPosMem] using hj))).2
              (Finset.mem_union_right _ (Biset.mem_neg_of_sign_eq_neg_one (by omega)))
        · have hle := Biset.le_iff.mp (depPos_le_of_isTightBiset
            (by rw [Biset.pos_inter]; exact Finset.mem_inter.mpr ⟨mem_depPos_pos hx hi, hip⟩) ht)
          rcases hs₂ with rfl | rfl
          · exact Finset.disjoint_left.mp u.disjoint
              (Biset.mem_pos_of_sign_eq_one (e := j) (by omega))
              (Finset.mem_inter.mp (hle.2 (by simpa [depPosMem] using hj))).2
          · exact Finset.disjoint_left.mp u.disjoint
              (Finset.mem_inter.mp (hle.1 (by simpa [depPosMem] using hj))).2
              (Biset.mem_neg_of_sign_eq_neg_one (e := j) (by omega))
      · rcases hs₂ with rfl | rfl <;> omega
    · have := Int.add_one_le_iff.mpr
        (lt_of_le_of_ne (Int.le_sub_one_iff.mpr ((hx' u).lt_of_ne hu)) hslack)
      have : u.sign i + s₂ * u.sign j ≤ 2 := by rcases hs₂ with rfl | rfl <;> omega
      linarith
/-- **Discrete Unit-Step Positive-Part Dependence (`ℤ`)**: for `i ∈ posSatSet h x`,
`j ∈ (depPos h x i).pos` iff `x + e_i - e_j ∈ B̃(h)`. -/
theorem mem_depPos_pos_iff_int [Fintype E] {h : Biset E → ℤ} (hh : IsBisubmodular h) {x : E → ℤ}
    (hx : x ∈ bisubmodularPolyhedron h) {i : E} (hi : i ∈ posSatSet h x) (j : E) :
    j ∈ (depPos h x i).pos ↔ unitPerturb x i j 1 (-1) ∈ bisubmodularPolyhedron h := by
  simpa [depPosMem] using depPosMem_iff_int hh hx hi j (s₂ := -1) (Or.inr rfl)
/-- **Discrete Unit-Step Negative-Part Dependence (`ℤ`)**: for `i ∈ posSatSet h x`,
`j ∈ (depPos h x i).neg` iff `x + e_i + e_j ∈ B̃(h)`. -/
theorem mem_depPos_neg_iff_int [Fintype E] {h : Biset E → ℤ} (hh : IsBisubmodular h) {x : E → ℤ}
    (hx : x ∈ bisubmodularPolyhedron h) {i : E} (hi : i ∈ posSatSet h x) (j : E) :
    j ∈ (depPos h x i).neg ↔ unitPerturb x i j 1 1 ∈ bisubmodularPolyhedron h := by
  simpa [depPosMem] using depPosMem_iff_int hh hx hi j (s₂ := 1) (Or.inl rfl)
/-- **Discrete Unit-Step Positive-Part Dependence for `depNeg` (`ℤ`)**: for
`i ∈ negSatSet h x`, `j ∈ (depNeg h x i).pos` iff `x - e_i - e_j ∈ B̃(h)`. -/
theorem mem_depNeg_pos_iff_int [Fintype E] {h : Biset E → ℤ} (hh : IsBisubmodular h) {x : E → ℤ}
    (hx : x ∈ bisubmodularPolyhedron h) {i : E} (hi : i ∈ negSatSet h x) (j : E) :
    j ∈ (depNeg h x i).pos ↔ unitPerturb x i j (-1) (-1) ∈ bisubmodularPolyhedron h := by
  rw [depNeg_def, Biset.pos_swap, mem_depPos_neg_iff_int hh.swap
    (neg_mem_bisubmodularPolyhedron_swap_iff.mpr hx)
    (mem_negSatSet_iff_mem_posSatSet_swap.mp hi) j]
  exact (unitPerturb_neg_mem_swap_iff h x i j 1 1).symm
/-- **Discrete Unit-Step Negative-Part Dependence for `depNeg` (`ℤ`)**: for
`i ∈ negSatSet h x`, `j ∈ (depNeg h x i).neg` iff `x - e_i + e_j ∈ B̃(h)`. -/
theorem mem_depNeg_neg_iff_int [Fintype E] {h : Biset E → ℤ} (hh : IsBisubmodular h) {x : E → ℤ}
    (hx : x ∈ bisubmodularPolyhedron h) {i : E} (hi : i ∈ negSatSet h x) (j : E) :
    j ∈ (depNeg h x i).neg ↔ unitPerturb x i j (-1) 1 ∈ bisubmodularPolyhedron h := by
  rw [depNeg_def, Biset.neg_swap, mem_depPos_pos_iff_int hh.swap
    (neg_mem_bisubmodularPolyhedron_swap_iff.mpr hx)
    (mem_negSatSet_iff_mem_posSatSet_swap.mp hi) j]
  simpa only [neg_neg] using (unitPerturb_neg_mem_swap_iff h x i j 1 (-1)).symm
end SaturationDependence

/-! ### Orthant projections, reflection equivalences, and Fujishige's Lemma 3.60 -/

section OrthantProjections
variable {E K : Type*} [DecidableEq E]

/-- Restriction `u.restrictFinset X = (u.pos ∩ X, u.neg ∩ X)` of a biset `u` to `X`. -/
def Biset.restrictFinset (u : Biset E) (X : Finset E) : Biset E :=
  ⟨u.pos ∩ X, u.neg ∩ X, u.disjoint.mono Finset.inter_subset_left Finset.inter_subset_left⟩
theorem Biset.restrictFinset_def (u : Biset E) (X : Finset E) : u.restrictFinset X =
    ⟨u.pos ∩ X, u.neg ∩ X, u.disjoint.mono Finset.inter_subset_left Finset.inter_subset_left⟩ :=
  by dsimp only [Biset.restrictFinset]
@[simp, grind =] theorem Biset.pos_restrictFinset (u : Biset E) (X : Finset E) :
    (u.restrictFinset X).pos = u.pos ∩ X := by dsimp only [Biset.restrictFinset]
@[simp, grind =] theorem Biset.neg_restrictFinset (u : Biset E) (X : Finset E) :
    (u.restrictFinset X).neg = u.neg ∩ X := by dsimp only [Biset.restrictFinset]
@[simp, grind =] theorem Biset.restrictFinset_empty (u : Biset E) :
    u.restrictFinset ∅ = ∅ := by ext <;> simp
@[simp, grind =] theorem Biset.restrictFinset_univ [Fintype E] (u : Biset E) :
    u.restrictFinset Finset.univ = u := by ext <;> simp
/-- Orthant projection `orthantProjFn h u X = h (u.pos ∩ X, u.neg ∩ X)` of `h : Biset E → K`. -/
def orthantProjFn (h : Biset E → K) (u : Biset E) (X : Finset E) : K := h (u.restrictFinset X)
theorem orthantProjFn_def (h : Biset E → K) (u : Biset E) :
    orthantProjFn h u = fun X ↦ h (u.restrictFinset X) := by
  funext X; dsimp only [orthantProjFn]
@[simp, grind =] theorem orthantProjFn_apply (h : Biset E → K) (u : Biset E) (X : Finset E) :
    orthantProjFn h u X = h (u.restrictFinset X) := by dsimp only [orthantProjFn]
theorem orthantProjFn_empty (h : Biset E → K) (u : Biset E) : orthantProjFn h u ∅ = h ∅ := by simp
theorem orthantProjFn_univ [Fintype E] (h : Biset E → K) (u : Biset E) :
    orthantProjFn h u Finset.univ = h u := by simp
/-- For any bisubmodular `h` and biset `u`, `orthantProjFn h u` is submodular on `Finset E`. -/
theorem isSubmodular_orthantProjFn [AddCommMonoid K] [Preorder K] {h : Biset E → K}
    (hh : IsBisubmodular h) (u : Biset E) : TauCeti.IsSubmodular (orthantProjFn h u) := by
  rw [TauCeti.isSubmodular_def]; intro X Y
  have hd : ∀ e, ¬ (e ∈ u.pos ∧ e ∈ u.neg) := fun _ h ↦ Finset.disjoint_left.mp u.disjoint h.1 h.2
  have hru : (u.restrictFinset X).redUnion (u.restrictFinset Y) = u.restrictFinset (X ∪ Y) := by
    ext e <;> simp <;> have := hd e <;> tauto
  have hin : (u.restrictFinset X).inter (u.restrictFinset Y) = u.restrictFinset (X ∩ Y) := by
    ext e <;> simp <;> have := hd e <;> tauto
  simpa only [orthantProjFn_apply, hru, hin] using
    hh.apply (u.restrictFinset X) (u.restrictFinset Y)
/-- Orthant sign reflection `u.reflect x` negating coordinates in `u.neg` (zero outside
`u.pos ∪ u.neg`). -/
def Biset.reflect [AddCommGroup K] (u : Biset E) (x : E → K) (e : E) : K :=
  if e ∈ u.pos then x e else if e ∈ u.neg then -x e else 0
theorem Biset.reflect_def [AddCommGroup K] (u : Biset E) (x : E → K) :
    u.reflect x = fun e ↦ if e ∈ u.pos then x e else if e ∈ u.neg then -x e else 0 := by
  funext e; dsimp only [Biset.reflect]
@[simp, grind =] theorem Biset.reflect_apply [AddCommGroup K] (u : Biset E) (x : E → K) (e : E) :
    u.reflect x e = if e ∈ u.pos then x e else if e ∈ u.neg then -x e else 0 := by
  dsimp only [Biset.reflect]
private lemma reflect_of_mem_pos [AddCommGroup K] {u : Biset E} (x : E → K) {e : E}
    (he : e ∈ u.pos) : u.reflect x e = x e := by simp [he]
private lemma reflect_of_mem_neg [AddCommGroup K] {u : Biset E} (x : E → K) {e : E}
    (he : e ∈ u.neg) : u.reflect x e = -x e := by
  simp [Finset.disjoint_right.mp u.disjoint he, he]
theorem Biset.IsOrthant.reflect_reflect [Fintype E] [AddCommGroup K] {u : Biset E}
    (hu : u.IsOrthant) (x : E → K) : u.reflect (u.reflect x) = x := by
  ext e; rcases hu.mem_pos_or_neg e with hp | hn
  · rw [reflect_of_mem_pos _ hp, reflect_of_mem_pos _ hp]
  · rw [reflect_of_mem_neg _ hn, reflect_of_mem_neg _ hn, neg_neg]
/-- Sign reflection equivalence `(E → K) ≃ (E → K)` induced by an orthant `u`. -/
def Biset.reflectEquiv [Fintype E] [AddCommGroup K] {u : Biset E} (hu : u.IsOrthant) :
    (E → K) ≃ (E → K) where
  toFun := u.reflect; invFun := u.reflect
  left_inv := hu.reflect_reflect; right_inv := hu.reflect_reflect
theorem Biset.sum_reflect [AddCommGroup K] (u : Biset E) (x : E → K) (X : Finset E) :
    ∑ e ∈ X, u.reflect x e = ∑ e ∈ u.pos ∩ X, x e - ∑ e ∈ u.neg ∩ X, x e := by
  rw [sum_sub_eq_sum_ite Finset.inter_subset_right Finset.inter_subset_right]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  by_cases hp : e ∈ u.pos
  · simp [hp, Finset.disjoint_left.mp u.disjoint hp, he]
  · by_cases hn : e ∈ u.neg <;> simp [hp, hn, he]
/-- The orthant extended polymatroid `P_u(h)` for `h : Biset E → K` and `u : Biset E`. -/
def orthantPolymatroid [AddCommGroup K] [LE K] (h : Biset E → K) (u : Biset E) : Set (E → K) :=
  {x | ∀ X : Finset E, ∑ e ∈ u.pos ∩ X, x e - ∑ e ∈ u.neg ∩ X, x e ≤ orthantProjFn h u X}
theorem orthantPolymatroid_def [AddCommGroup K] [LE K] (h : Biset E → K) (u : Biset E) :
    orthantPolymatroid h u = {x | ∀ X : Finset E,
      ∑ e ∈ u.pos ∩ X, x e - ∑ e ∈ u.neg ∩ X, x e ≤ orthantProjFn h u X} := by
  dsimp only [orthantPolymatroid]
@[simp, grind =] theorem mem_orthantPolymatroid_iff [AddCommGroup K] [LE K] {h : Biset E → K}
    {u : Biset E} {x : E → K} : x ∈ orthantPolymatroid h u ↔ ∀ X : Finset E,
      ∑ e ∈ u.pos ∩ X, x e - ∑ e ∈ u.neg ∩ X, x e ≤ orthantProjFn h u X := by
  dsimp only [orthantPolymatroid]; exact Iff.rfl
/-- The orthant base polyhedron `B_u(h)` for `h : Biset E → K` and `u : Biset E`. -/
def orthantBasePolyhedron [AddCommGroup K] [LE K] (h : Biset E → K) (u : Biset E) : Set (E → K) :=
  {x | x ∈ orthantPolymatroid h u ∧ ∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e = h u}
theorem orthantBasePolyhedron_def [AddCommGroup K] [LE K] (h : Biset E → K) (u : Biset E) :
    orthantBasePolyhedron h u =
      {x | x ∈ orthantPolymatroid h u ∧ ∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e = h u} := by
  dsimp only [orthantBasePolyhedron]
@[simp, grind =] theorem mem_orthantBasePolyhedron_iff [AddCommGroup K] [LE K] {h : Biset E → K}
    {u : Biset E} {x : E → K} : x ∈ orthantBasePolyhedron h u ↔
      x ∈ orthantPolymatroid h u ∧ ∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e = h u := by
  dsimp only [orthantBasePolyhedron]; exact Iff.rfl
theorem mem_orthantPolymatroid_iff_reflect_mem_extendedPolymatroid [AddCommGroup K] [LE K]
    {h : Biset E → K} {u : Biset E} {x : E → K} :
    x ∈ orthantPolymatroid h u ↔ u.reflect x ∈ extendedPolymatroid (orthantProjFn h u) := by
  simp only [mem_orthantPolymatroid_iff, mem_extendedPolymatroid_iff, Biset.sum_reflect]
theorem mem_orthantBasePolyhedron_iff_reflect_mem_basePolyhedron [Fintype E] [AddCommGroup K]
    [LE K] {h : Biset E → K} {u : Biset E} (_hu : u.IsOrthant) {x : E → K} :
    x ∈ orthantBasePolyhedron h u ↔ u.reflect x ∈ basePolyhedron (orthantProjFn h u) := by
  rw [mem_orthantBasePolyhedron_iff, mem_basePolyhedron_iff,
    mem_orthantPolymatroid_iff_reflect_mem_extendedPolymatroid, Biset.sum_reflect,
    Finset.inter_univ, Finset.inter_univ, orthantProjFn_univ]
/-- Bijection `orthantPolymatroid h u ≃ extendedPolymatroid (orthantProjFn h u)` for an orthant. -/
def orthantPolymatroidEquivExtendedPolymatroid [Fintype E] [AddCommGroup K] [LE K]
    (h : Biset E → K) {u : Biset E} (hu : u.IsOrthant) :
    orthantPolymatroid h u ≃ extendedPolymatroid (orthantProjFn h u) where
  toFun x := ⟨u.reflect x.1, mem_orthantPolymatroid_iff_reflect_mem_extendedPolymatroid.mp x.2⟩
  invFun y := ⟨u.reflect y.1, mem_orthantPolymatroid_iff_reflect_mem_extendedPolymatroid.mpr
    (by simpa only [hu.reflect_reflect] using y.2)⟩
  left_inv x := Subtype.ext (hu.reflect_reflect x.1)
  right_inv y := Subtype.ext (hu.reflect_reflect y.1)
/-- Bijection `orthantBasePolyhedron h u ≃ basePolyhedron (orthantProjFn h u)` for an orthant. -/
def orthantBasePolyhedronEquivBasePolyhedron [Fintype E] [AddCommGroup K] [LE K]
    (h : Biset E → K) {u : Biset E} (hu : u.IsOrthant) :
    orthantBasePolyhedron h u ≃ basePolyhedron (orthantProjFn h u) where
  toFun x := ⟨u.reflect x.1, (mem_orthantBasePolyhedron_iff_reflect_mem_basePolyhedron hu).mp x.2⟩
  invFun y := ⟨u.reflect y.1, (mem_orthantBasePolyhedron_iff_reflect_mem_basePolyhedron hu).mpr
    (by simpa only [hu.reflect_reflect] using y.2)⟩
  left_inv x := Subtype.ext (hu.reflect_reflect x.1)
  right_inv y := Subtype.ext (hu.reflect_reflect y.1)
/-- **Orthant Intersection Theorem**: `bisubmodularPolyhedron h` equals the intersection of
`orthantPolymatroid h u` over all orthants `u : Biset E`. -/
theorem bisubmodularPolyhedron_eq_iInter_orthantPolymatroid [Fintype E] [AddCommGroup K] [LE K]
    (h : Biset E → K) :
    bisubmodularPolyhedron h = ⋂ (u : Biset E) (_ : u.IsOrthant), orthantPolymatroid h u := by
  ext x; simp only [mem_bisubmodularPolyhedron_iff, Set.mem_iInter, mem_orthantPolymatroid_iff,
    orthantProjFn_apply]
  refine ⟨fun hx u _ X ↦ hx (u.restrictFinset X), fun H v ↦ ?_⟩
  let u : Biset E := ⟨v.pos, Finset.univ \ v.pos,
    Finset.disjoint_left.mpr fun _ hp hn ↦ (Finset.mem_sdiff.mp hn).2 hp⟩
  have hu : u.IsOrthant := by rw [Biset.isOrthant_iff]; ext e; simp [u]
  have hrestr : u.restrictFinset (v.pos ∪ v.neg) = v := by
    have hd : ∀ e, ¬ (e ∈ v.pos ∧ e ∈ v.neg) := fun _ h ↦ Finset.disjoint_left.mp v.disjoint h.1 h.2
    ext e; · simp [u]
    · simp [u]; have := hd e; tauto
  simpa only [← Biset.pos_restrictFinset, ← Biset.neg_restrictFinset, hrestr] using
    H u hu (v.pos ∪ v.neg)
/-- **Fujishige's Lemma 3.60**: for bisubmodular `h` and any orthant `u`,
`orthantBasePolyhedron h u ⊆ bisubmodularPolyhedron h`. -/
theorem orthantBasePolyhedron_subset_bisubmodularPolyhedron [Fintype E] [AddCommGroup K]
    [PartialOrder K] [IsOrderedAddMonoid K] {h : Biset E → K} (hh : IsBisubmodular h)
    {u : Biset E} (hu : u.IsOrthant) :
    orthantBasePolyhedron h u ⊆ bisubmodularPolyhedron h := by
  intro x hx; obtain ⟨hxP, hxB⟩ := mem_orthantBasePolyhedron_iff.mp hx
  rw [mem_bisubmodularPolyhedron_iff]; intro v
  have hor := hu.mem_pos_or_neg
  have hd : ∀ e, ¬ (e ∈ u.pos ∧ e ∈ u.neg) := fun _ h ↦ Finset.disjoint_left.mp u.disjoint h.1 h.2
  have hru : v.redUnion u = u.restrictFinset ((u.pos \ v.neg) ∪ (u.neg \ v.pos)) := by
    ext e <;> simp <;> have := hor e <;> have := hd e <;> tauto
  have hin : v.inter u = u.restrictFinset ((v.pos ∩ u.pos) ∪ (v.neg ∩ u.neg)) := by
    ext e <;> simp <;> have := hd e <;> tauto
  have hr (X : Finset E) : ∑ e ∈ (u.restrictFinset X).pos, x e -
      ∑ e ∈ (u.restrictFinset X).neg, x e ≤ h (u.restrictFinset X) :=
    mem_orthantPolymatroid_iff.mp hxP X
  refine le_of_add_le_add_right (a := h u) ?_
  calc (∑ e ∈ v.pos, x e - ∑ e ∈ v.neg, x e) + h u
      = (∑ e ∈ (v.redUnion u).pos, x e - ∑ e ∈ (v.redUnion u).neg, x e) +
          (∑ e ∈ (v.inter u).pos, x e - ∑ e ∈ (v.inter u).neg, x e) := by
        rw [← hxB, ← Biset.sum_sub_redUnion_add_inter v u x]
    _ ≤ h (v.redUnion u) + h (v.inter u) := by rw [hru, hin]; exact add_le_add (hr _) (hr _)
    _ ≤ h v + h u := hh.apply v u
end OrthantProjections

/-! ### Dunstan–Welsh signed greedy algorithm, extreme points, and integral hole-freeness -/

section SignedGreedyAndExtreme
variable {E K : Type*}

private def boolSign (b : E → Bool) (e : E) : ℤ := if b e then 1 else -1

/-- Dunstan–Welsh signed greedy vector `y^{σ, s} : E → K` associated with `h : Biset E → K`,
enumeration `σ : Fin n ≃ E`, and sign vector `s : E → ℤ`. -/
def signedGreedyVec [AddCommGroup K] {n : ℕ} (h : Biset E → K) (σ : Fin n ≃ E) (s : E → ℤ)
    (e : E) : K :=
  s e • (h (Biset.ofSign (chainPrefix σ (σ.symm e).succ) s) -
    h (Biset.ofSign (chainPrefix σ (σ.symm e).castSucc) s))
theorem signedGreedyVec_def [AddCommGroup K] {n : ℕ} (h : Biset E → K) (σ : Fin n ≃ E)
    (s : E → ℤ) : signedGreedyVec h σ s = fun e ↦ s e •
      (h (Biset.ofSign (chainPrefix σ (σ.symm e).succ) s) -
        h (Biset.ofSign (chainPrefix σ (σ.symm e).castSucc) s)) := by
  funext e; dsimp only [signedGreedyVec]
theorem signedGreedyVec_apply [AddCommGroup K] {n : ℕ} (h : Biset E → K) (σ : Fin n ≃ E)
    (s : E → ℤ) (e : E) : signedGreedyVec h σ s e = s e •
      (h (Biset.ofSign (chainPrefix σ (σ.symm e).succ) s) -
        h (Biset.ofSign (chainPrefix σ (σ.symm e).castSucc) s)) := by
  dsimp only [signedGreedyVec]
@[simp, grind =] theorem signedGreedyVec_sigma [AddCommGroup K] {n : ℕ} (h : Biset E → K)
    (σ : Fin n ≃ E) (s : E → ℤ) (i : Fin n) : signedGreedyVec h σ s (σ i) = s (σ i) •
      (h (Biset.ofSign (chainPrefix σ i.succ) s) -
        h (Biset.ofSign (chainPrefix σ i.castSucc) s)) := by
  rw [signedGreedyVec_apply, Equiv.symm_apply_apply]

private lemma restrictFinset_ofSign_univ [Fintype E] [DecidableEq E] (s : E → ℤ) (X : Finset E) :
    (Biset.ofSign Finset.univ s).restrictFinset X = Biset.ofSign X s := by
  ext e <;> simp [and_comm]

theorem signedGreedyVec_eq_reflect_greedyVec [Fintype E] [DecidableEq E] [AddCommGroup K]
    {n : ℕ} (h : Biset E → K) (σ : Fin n ≃ E) {s : E → ℤ} (hs : ∀ e, s e = 1 ∨ s e = -1) :
    signedGreedyVec h σ s = (Biset.ofSign Finset.univ s).reflect
      (greedyVec (orthantProjFn h (Biset.ofSign Finset.univ s)) σ) := by
  let u := Biset.ofSign Finset.univ s; funext e
  obtain ⟨i, rfl⟩ : ∃ i, σ i = e := ⟨σ.symm e, σ.apply_symm_apply e⟩
  rw [signedGreedyVec_sigma]
  have hg : greedyVec (orthantProjFn h u) σ (σ i) = h (Biset.ofSign (chainPrefix σ i.succ) s) -
      h (Biset.ofSign (chainPrefix σ i.castSucc) s) := by
    simp only [u, greedyVec_sigma, orthantProjFn_apply, restrictFinset_ofSign_univ]
  rcases hs (σ i) with h1 | hm1
  · rw [reflect_of_mem_pos _ (by simp [h1]), hg, h1, one_zsmul]
  · rw [reflect_of_mem_neg _ (by simp [hm1]), hg, hm1, neg_one_zsmul]

theorem signedGreedyVec_mem_orthantBasePolyhedron [Fintype E] [DecidableEq E] [AddCommGroup K]
    [PartialOrder K] [IsOrderedAddMonoid K] {n : ℕ} {h : Biset E → K} (hh : IsBisubmodular h)
    (σ : Fin n ≃ E) {s : E → ℤ} (hs : ∀ e, s e = 1 ∨ s e = -1) :
    signedGreedyVec h σ s ∈ orthantBasePolyhedron h (Biset.ofSign Finset.univ s) := by
  let u := Biset.ofSign Finset.univ s; have hu := Biset.isOrthant_ofSign_univ hs
  rw [signedGreedyVec_eq_reflect_greedyVec h σ hs,
    mem_orthantBasePolyhedron_iff_reflect_mem_basePolyhedron hu, hu.reflect_reflect]
  exact greedyVec_mem_basePolyhedron (by simp [hh.map_empty])
    (isSubmodular_orthantProjFn hh u) σ

theorem signedGreedyVec_mem_bisubmodularPolyhedron [Finite E] [DecidableEq E] [AddCommGroup K]
    [PartialOrder K] [IsOrderedAddMonoid K] {n : ℕ} {h : Biset E → K} (hh : IsBisubmodular h)
    (σ : Fin n ≃ E) {s : E → ℤ} (hs : ∀ e, s e = 1 ∨ s e = -1) :
    signedGreedyVec h σ s ∈ bisubmodularPolyhedron h := by
  have := Fintype.ofFinite E
  exact orthantBasePolyhedron_subset_bisubmodularPolyhedron hh (Biset.isOrthant_ofSign_univ hs)
    (signedGreedyVec_mem_orthantBasePolyhedron hh σ hs)

theorem isTightBiset_signedGreedyVec_chainPrefix [Finite E] [AddCommGroup K] {n : ℕ}
    {h : Biset E → K} (hh : h ∅ = 0) (σ : Fin n ≃ E) {s : E → ℤ}
    (hs : ∀ e, s e = 1 ∨ s e = -1) (k : Fin (n + 1)) :
    IsTightBiset h (signedGreedyVec h σ s) (Biset.ofSign (chainPrefix σ k) s) := by
  have := Fintype.ofFinite E; classical
  have hr := restrictFinset_ofSign_univ s (chainPrefix σ k)
  rw [isTightBiset_iff, signedGreedyVec_eq_reflect_greedyVec h σ hs, ← hr,
    Biset.pos_restrictFinset, Biset.neg_restrictFinset,
    ← (Biset.ofSign Finset.univ s).sum_reflect, (Biset.isOrthant_ofSign_univ hs).reflect_reflect,
    sum_greedyVec_chainPrefix_of_map_empty (by simp [hh]) σ k, orthantProjFn_apply, hr]

/-- **Dunstan–Welsh Signed Greedy Optimality**: for bisubmodular `h`, weight `w : E → K`, sign
`s ∈ {-1, 1}^E` aligned with `w`, and `σ` sorting `|w|` nonincreasingly, `signedGreedyVec h σ s`
maximizes `∑ e, w e * x e` over `bisubmodularPolyhedron h`. -/
theorem sum_mul_le_sum_mul_signedGreedyVec_of_mem_bisubmodularPolyhedron [Fintype E]
    [DecidableEq E] [CommRing K] [LinearOrder K] [IsOrderedRing K] {n : ℕ} {h : Biset E → K}
    (hh : IsBisubmodular h) {w : E → K} {s : E → ℤ} (hs : ∀ e, s e = 1 ∨ s e = -1)
    (hsw : ∀ e, 0 ≤ (s e : K) * w e) {σ : Fin n ≃ E} (hwσ : Antitone (fun i ↦ |w (σ i)|))
    {x : E → K} (hx : x ∈ bisubmodularPolyhedron h) :
    ∑ e : E, w e * x e ≤ ∑ e : E, w e * signedGreedyVec h σ s e := by
  let u := Biset.ofSign Finset.univ s
  have hxP : u.reflect x ∈ extendedPolymatroid (orthantProjFn h u) :=
    mem_orthantPolymatroid_iff_reflect_mem_extendedPolymatroid.mp
      fun X ↦ (mem_bisubmodularPolyhedron_iff.mp hx) (u.restrictFinset X)
  have hmatch (y : E → K) : ∑ e : E, w e * y e = ∑ e : E, |w e| * u.reflect y e :=
    Finset.sum_congr rfl fun e _ ↦ by
      rcases hs e with h1 | hm1
      · rw [reflect_of_mem_pos _ (by simp [u, h1]), abs_of_nonneg (by simpa [h1] using hsw e)]
      · rw [reflect_of_mem_neg _ (by simp [u, hm1]),
          abs_of_nonpos (by simpa [hm1] using hsw e)]; ring
  rw [hmatch x, hmatch (signedGreedyVec h σ s), signedGreedyVec_eq_reflect_greedyVec h σ hs,
    (Biset.isOrthant_ofSign_univ hs).reflect_reflect]
  exact (edmonds_greedy_extendedPolymatroid (by simp [hh.map_empty])
    (isSubmodular_orthantProjFn hh u) (w := fun e ↦ |w e|) (fun _ ↦ abs_nonneg _) hwσ).2 _ hxP

/-- **Dunstan–Welsh Greedy Theorem**: for bisubmodular `h` and signed weight `w : E → K`, taking
`s e = if 0 ≤ w e then 1 else -1` and sorting `|w|` yields an optimal signed greedy vector in
`bisubmodularPolyhedron h`. -/
theorem dunstan_welsh_greedy_bisubmodularPolyhedron [Fintype E] [DecidableEq E] [CommRing K]
    [LinearOrder K] [IsOrderedRing K] {h : Biset E → K} (hh : IsBisubmodular h) (w : E → K) :
    ∃ σ : Fin (Fintype.card E) ≃ E, let s : E → ℤ := fun e ↦ if 0 ≤ w e then 1 else -1
      Antitone (fun i ↦ |w (σ i)|) ∧ signedGreedyVec h σ s ∈ bisubmodularPolyhedron h ∧
        ∀ x ∈ bisubmodularPolyhedron h,
          ∑ e : E, w e * x e ≤ ∑ e : E, w e * signedGreedyVec h σ s e := by
  let s : E → ℤ := fun e ↦ if 0 ≤ w e then 1 else -1
  have hs : ∀ e, s e = 1 ∨ s e = -1 := fun e ↦ by dsimp only [s]; split_ifs <;> simp
  have hsw : ∀ e, 0 ≤ (s e : K) * w e := fun e ↦ by
    dsimp only [s]; split_ifs with hwe; { simp [hwe] }; push Not at hwe; simp [le_of_lt hwe]
  obtain ⟨σ, hwσ⟩ := exists_equiv_antitone (fun e ↦ |w e|)
  exact ⟨σ, hwσ, signedGreedyVec_mem_bisubmodularPolyhedron hh σ hs,
    fun x hx ↦ sum_mul_le_sum_mul_signedGreedyVec_of_mem_bisubmodularPolyhedron hh hs hsw hwσ hx⟩

private def signedGreedySet [Fintype E] [AddCommGroup K] (h : Biset E → K) : Set (E → K) :=
  {y : E → K | ∃ (σ : Fin (Fintype.card E) ≃ E) (s : E → ℤ),
    (∀ e, s e = 1 ∨ s e = -1) ∧ y = signedGreedyVec h σ s}
private lemma signedGreedySet_finite [Fintype E] [AddCommGroup K] (h : Biset E → K) :
    (signedGreedySet h).Finite := by
  have heq : signedGreedySet h = Set.range (fun p : (Fin (Fintype.card E) ≃ E) × (E → Bool) ↦
      signedGreedyVec h p.1 (boolSign p.2)) := by
    ext y; simp only [signedGreedySet, Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
    refine ⟨fun ⟨σ, s, hs, hy⟩ ↦ ⟨σ, fun e ↦ decide (s e = 1), ?_⟩,
      fun ⟨σ, b, hy⟩ ↦ ⟨σ, boolSign b, fun e ↦ by dsimp [boolSign]; cases b e <;> simp, hy.symm⟩⟩
    rw [show boolSign (fun e ↦ decide (s e = 1)) = s by
      ext e; dsimp [boolSign]; rcases hs e with h | h <;> simp [h], hy]
  rw [heq]; exact Set.finite_range _

/-- **Convex-Hull Representation of Bisubmodular Polyhedra**: on a finite ground type `E`,
`bisubmodularPolyhedron h` equals the convex hull of all signed greedy vectors. -/
theorem bisubmodularPolyhedron_eq_convexHull_signedGreedyVec [Fintype E] [DecidableEq E]
    {h : Biset E → ℝ} (hh : IsBisubmodular h) : bisubmodularPolyhedron h = convexHull ℝ
      {y : E → ℝ | ∃ (σ : Fin (Fintype.card E) ≃ E) (s : E → ℤ),
        (∀ e, s e = 1 ∨ s e = -1) ∧ y = signedGreedyVec h σ s} := by
  change bisubmodularPolyhedron h = convexHull ℝ (signedGreedySet h)
  have hG : signedGreedySet h ⊆ bisubmodularPolyhedron h :=
    fun _ ⟨σ, s, hs, hy⟩ ↦ hy ▸ signedGreedyVec_mem_bisubmodularPolyhedron hh σ hs
  refine Set.Subset.antisymm ?_ (convexHull_min hG (convex_bisubmodularPolyhedron h))
  intro x hx; by_contra hx_not
  obtain ⟨f, _, hfu, hux⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (signedGreedySet h))
    ((signedGreedySet_finite h).isCompact_convexHull ℝ).isClosed hx_not
  let w : E → ℝ := fun e ↦ f (Pi.single e 1)
  have hf_eq (y : E → ℝ) : f y = ∑ e : E, w e * y e := by
    conv_lhs => rw [show y = ∑ e : E, y e • Pi.single e (1 : ℝ) by ext e'; simp [Pi.single_apply]]
    simp [map_sum, map_smul, w, mul_comm]
  obtain ⟨σ, _, _, hopt⟩ := dunstan_welsh_greedy_bisubmodularPolyhedron hh w
  let s : E → ℤ := fun e ↦ if 0 ≤ w e then 1 else -1
  have hs : ∀ e, s e = 1 ∨ s e = -1 := fun e ↦ by dsimp only [s]; split_ifs <;> simp
  exact ((by rw [hf_eq, hf_eq]; exact hopt x hx : f x ≤ f (signedGreedyVec h σ s)).trans_lt
    (hfu _ (subset_convexHull ℝ (signedGreedySet h) ⟨σ, s, hs, rfl⟩))).not_ge hux.le

private noncomputable def bisetDual (u : Biset E) : Module.Dual ℝ (E → ℝ) where
  toFun w := ∑ e ∈ u.neg, w e - ∑ e ∈ u.pos, w e
  map_add' _ _ := by simp only [Pi.add_apply, Finset.sum_add_distrib]; abel
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring
private lemma bisubmodularPolyhedron_eq_tauCeti_polyhedron (h : Biset E → ℝ) :
    bisubmodularPolyhedron h = TauCeti.polyhedron (bisetDual (E := E)) (fun u ↦ -h u) := by
  ext x; simp only [mem_bisubmodularPolyhedron_iff, TauCeti.mem_polyhedron, bisetDual,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun hx u ↦ by linarith [hx u], fun hx u ↦ by linarith [hx u]⟩

/-- **Active-Constraint Kernel Characterization of Extreme Points**: `x` is an extreme point of
`bisubmodularPolyhedron h` iff `x ∈ bisubmodularPolyhedron h` and only `w = 0` is orthogonal to
all `x`-tight bisets. -/
theorem mem_extremePoints_bisubmodularPolyhedron_iff [Finite E] {h : Biset E → ℝ} {x : E → ℝ} :
    x ∈ (bisubmodularPolyhedron h).extremePoints ℝ ↔ x ∈ bisubmodularPolyhedron h ∧
      ∀ w : E → ℝ, (∀ u : Biset E, IsTightBiset h x u →
        ∑ e ∈ u.pos, w e - ∑ e ∈ u.neg, w e = 0) → w = 0 := by
  rw [bisubmodularPolyhedron_eq_tauCeti_polyhedron h, TauCeti.mem_extremePoints_polyhedron_iff,
    ← bisubmodularPolyhedron_eq_tauCeti_polyhedron h]
  refine and_congr_right fun _ ↦ ⟨fun H w hw ↦ H w fun u hu ↦ ?_, fun H w hw ↦ H w fun u hu ↦ ?_⟩
  all_goals
    have := hw u (by simp only [TauCeti.mem_activeSet, isTightBiset_iff, bisetDual,
      LinearMap.coe_mk, AddHom.coe_mk] at hu ⊢; linarith)
    simp only [bisetDual, LinearMap.coe_mk, AddHom.coe_mk] at *; linarith

/-- Every signed greedy vector `signedGreedyVec h σ s` (`s ∈ {-1, 1}^E`) is an extreme point of
`bisubmodularPolyhedron h`. -/
theorem signedGreedyVec_mem_extremePoints_bisubmodularPolyhedron [Fintype E] [DecidableEq E]
    {h : Biset E → ℝ} (hh : IsBisubmodular h) (σ : Fin (Fintype.card E) ≃ E) {s : E → ℤ}
    (hs : ∀ e, s e = 1 ∨ s e = -1) :
    signedGreedyVec h σ s ∈ (bisubmodularPolyhedron h).extremePoints ℝ := by
  rw [mem_extremePoints_bisubmodularPolyhedron_iff]
  refine ⟨signedGreedyVec_mem_bisubmodularPolyhedron hh σ hs, fun w hw ↦ ?_⟩
  let u := Biset.ofSign Finset.univ s
  have hpref (k : Fin (Fintype.card E + 1)) : ∑ e ∈ chainPrefix σ k, u.reflect w e = 0 := by
    rw [u.sum_reflect, ← Biset.pos_restrictFinset, ← Biset.neg_restrictFinset,
      restrictFinset_ofSign_univ]
    exact hw _ (isTightBiset_signedGreedyVec_chainPrefix hh.map_empty σ hs k)
  have href0 : u.reflect w = 0 := by
    ext e; obtain ⟨i, rfl⟩ : ∃ i, σ i = e := ⟨σ.symm e, σ.apply_symm_apply e⟩
    have hsuc := hpref i.succ
    rwa [chainPrefix_succ, Finset.sum_insert (notMem_chainPrefix_castSucc σ i),
      hpref i.castSucc, add_zero] at hsuc
  rw [← (Biset.isOrthant_ofSign_univ hs).reflect_reflect w, href0]; ext e; simp

/-- **Ando–Fujishige Theorem 3.4**: every extreme point `z` of `bisubmodularPolyhedron h` is a
signed greedy vector `signedGreedyVec h σ s` (`s ∈ {-1, 1}^E`). -/
theorem exists_signedGreedyVec_of_mem_extremePoints_bisubmodularPolyhedron [Fintype E]
    [DecidableEq E] {h : Biset E → ℝ} (hh : IsBisubmodular h) {z : E → ℝ}
    (hz : z ∈ (bisubmodularPolyhedron h).extremePoints ℝ) :
    ∃ (σ : Fin (Fintype.card E) ≃ E) (s : E → ℤ),
      (∀ e, s e = 1 ∨ s e = -1) ∧ z = signedGreedyVec h σ s :=
  Convex.extremePoints_subset_of_isCompact_of_closure_convexHull_eq
    (isCompact_bisubmodularPolyhedron h) (convex_bisubmodularPolyhedron h)
    (signedGreedySet_finite h).isCompact
    (fun _ ⟨σ, s, hs, hy⟩ ↦ hy ▸ signedGreedyVec_mem_bisubmodularPolyhedron hh σ hs)
    (by change closure (convexHull ℝ {y : E → ℝ | ∃ (σ : Fin (Fintype.card E) ≃ E) (s : E → ℤ),
          (∀ e, s e = 1 ∨ s e = -1) ∧ y = signedGreedyVec h σ s}) = bisubmodularPolyhedron h
        rw [← bisubmodularPolyhedron_eq_convexHull_signedGreedyVec hh,
          (isCompact_bisubmodularPolyhedron h).isClosed.closure_eq]) hz

/-- **Complete Extreme-Point Characterization**: `z` is an extreme point of
`bisubmodularPolyhedron h` iff `z = signedGreedyVec h σ s` for some `σ` and `s ∈ {-1, 1}^E`. -/
theorem mem_extremePoints_bisubmodularPolyhedron_iff_exists_signedGreedyVec [Fintype E]
    [DecidableEq E] {h : Biset E → ℝ} (hh : IsBisubmodular h) {z : E → ℝ} :
    z ∈ (bisubmodularPolyhedron h).extremePoints ℝ ↔ ∃ (σ : Fin (Fintype.card E) ≃ E)
      (s : E → ℤ), (∀ e, s e = 1 ∨ s e = -1) ∧ z = signedGreedyVec h σ s :=
  ⟨exists_signedGreedyVec_of_mem_extremePoints_bisubmodularPolyhedron hh,
    fun ⟨σ, _, hs, hy⟩ ↦ hy ▸ signedGreedyVec_mem_extremePoints_bisubmodularPolyhedron hh σ hs⟩

/-! #### Integrality and hole-freeness for integer-valued bisubmodular functions -/

private lemma unit_step_box_dist {a b s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : if s = 1 then a < b else b < a) :
    min a b ≤ a + s ∧ a + s ≤ max a b ∧ |b - (a + s)| < |b - a| := by
  rcases hs with rfl | rfl <;> simp only [↓reduceIte, Int.reduceNeg, reduceCtorEq] at h
  · exact ⟨by omega, by omega, by rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]; omega⟩
  · exact ⟨by omega, by omega, by rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]; omega⟩

section IntegralityHoleFree
variable [DecidableEq E]

private lemma isBisubmodular_cast_real {h : Biset E → ℤ} (hh : IsBisubmodular h) :
    IsBisubmodular (fun u : Biset E ↦ (h u : ℝ)) :=
  isBisubmodular_iff.mpr ⟨by simp [hh.map_empty], fun u v ↦ by norm_cast; exact hh.apply u v⟩

/-- **Integrality of Extreme Points**: when `h : Biset E → ℤ` is bisubmodular, every extreme
point of `bisubmodularPolyhedron (fun u ↦ (h u : ℝ))` has integer coordinates. -/
theorem exists_int_of_mem_extremePoints_bisubmodularPolyhedron [Finite E] {h : Biset E → ℤ}
    (hh : IsBisubmodular h) {z : E → ℝ}
    (hz : z ∈ (bisubmodularPolyhedron (fun u ↦ (h u : ℝ))).extremePoints ℝ) :
    ∃ z₀ : E → ℤ, z₀ ∈ bisubmodularPolyhedron h ∧ z = fun e ↦ (z₀ e : ℝ) := by
  have := Fintype.ofFinite E
  obtain ⟨σ, s, hs, rfl⟩ := exists_signedGreedyVec_of_mem_extremePoints_bisubmodularPolyhedron
    (isBisubmodular_cast_real hh) hz
  exact ⟨signedGreedyVec h σ s, signedGreedyVec_mem_bisubmodularPolyhedron hh σ hs,
    funext fun e ↦ by simp [signedGreedyVec_apply]⟩

/-- **Integral Polyhedron Property**: when `h : Biset E → ℤ` is bisubmodular, its real
bisubmodular polyhedron equals the convex hull of its integer points. -/
theorem bisubmodularPolyhedron_real_eq_convexHull_int [Finite E] {h : Biset E → ℤ}
    (hh : IsBisubmodular h) : bisubmodularPolyhedron (fun u ↦ (h u : ℝ)) =
      convexHull ℝ ((fun z₀ : E → ℤ ↦ fun e ↦ (z₀ e : ℝ)) '' bisubmodularPolyhedron h) := by
  have := Fintype.ofFinite E
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_bisubmodularPolyhedron _))
  · rw [bisubmodularPolyhedron_eq_convexHull_signedGreedyVec (isBisubmodular_cast_real hh)]
    exact convexHull_mono fun _ ⟨σ, s, hs, hy⟩ ↦ ⟨signedGreedyVec h σ s,
      signedGreedyVec_mem_bisubmodularPolyhedron hh σ hs,
      hy ▸ funext fun e ↦ by simp [signedGreedyVec_apply]⟩
  · rintro _ ⟨z₀, hz₀, rfl⟩; rw [mem_bisubmodularPolyhedron_iff]; intro u; dsimp only
    norm_cast; exact mem_bisubmodularPolyhedron_iff.mp hz₀ u

/-- Elementary bisubmodular unit step `d ∈ {±e_i} ∪ {±e_i ± e_j | i ≠ j}` on `E → ℤ`. -/
def IsUnitBisubStep (d : E → ℤ) : Prop :=
  (∃ i : E, d = Pi.single i 1 ∨ d = Pi.single i (-1)) ∨ ∃ i j : E, i ≠ j ∧
    (d = Pi.single i 1 - Pi.single j 1 ∨ d = Pi.single i 1 + Pi.single j 1 ∨
      d = -Pi.single i 1 - Pi.single j 1 ∨ d = -Pi.single i 1 + Pi.single j 1)
theorem isUnitBisubStep_def (d : E → ℤ) : IsUnitBisubStep d =
    ((∃ i : E, d = Pi.single i 1 ∨ d = Pi.single i (-1)) ∨ ∃ i j : E, i ≠ j ∧
      (d = Pi.single i 1 - Pi.single j 1 ∨ d = Pi.single i 1 + Pi.single j 1 ∨
        d = -Pi.single i 1 - Pi.single j 1 ∨ d = -Pi.single i 1 + Pi.single j 1)) := by
  dsimp only [IsUnitBisubStep]

private lemma isUnitBisubStep_neg {d : E → ℤ} (hd : IsUnitBisubStep d) :
    IsUnitBisubStep (-d) := by
  have hs (a : ℤ) (i : E) : -(Pi.single i a : E → ℤ) = Pi.single i (-a) := by
    ext e; by_cases h : e = i <;> simp [h]
  rw [isUnitBisubStep_def] at hd ⊢
  rcases hd with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl | rfl | rfl⟩
  · exact Or.inl ⟨i, Or.inr (hs 1 i)⟩
  · exact Or.inl ⟨i, Or.inl (by simpa using hs (-1) i)⟩
  · exact Or.inr ⟨i, j, hij, Or.inr (Or.inr (Or.inr (by abel)))⟩
  · exact Or.inr ⟨i, j, hij, Or.inr (Or.inr (Or.inl (by abel)))⟩
  · exact Or.inr ⟨i, j, hij, Or.inr (Or.inl (by abel))⟩
  · exact Or.inr ⟨i, j, hij, Or.inl (by abel)⟩
private lemma isUnitBisubStep_abs_le_one {d : E → ℤ} (hd : IsUnitBisubStep d) (e : E) :
    |d e| ≤ 1 := by
  rw [isUnitBisubStep_def] at hd
  rcases hd with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl | rfl | rfl⟩
  · simp only [Pi.single_apply]; split_ifs <;> decide
  · simp only [Pi.single_apply]; split_ifs <;> decide
  all_goals
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.single_apply]
    by_cases h1 : e = i <;> by_cases h2 : e = j <;>
      first | exact absurd (h1.symm.trans h2) hij | simp [h1, h2, hij, hij.symm]
private lemma isUnitBisubStep_unitPerturb_sub (x : E → ℤ) {i j : E} (hij : i ≠ j) :
    IsUnitBisubStep (unitPerturb x i j 1 (-1) - x) := by
  refine Or.inr ⟨i, j, hij, Or.inl ?_⟩
  ext e; simp only [Pi.sub_apply, unitPerturb_apply, Pi.single_apply]
  by_cases h1 : e = i <;> by_cases h2 : e = j <;>
    first | exact absurd (h1.symm.trans h2) hij | simp [h1, h2, hij, hij.symm]
private lemma isUnitBisubStep_unitPerturb_add (x : E → ℤ) {i j : E} (hij : i ≠ j) :
    IsUnitBisubStep (unitPerturb x i j 1 1 - x) := by
  refine Or.inr ⟨i, j, hij, Or.inr (Or.inl ?_)⟩
  ext e; simp only [Pi.sub_apply, Pi.add_apply, unitPerturb_apply, Pi.single_apply]
  by_cases h1 : e = i <;> by_cases h2 : e = j <;>
    first | exact absurd (h1.symm.trans h2) hij | simp [h1, h2, hij, hij.symm]
private lemma isUnitBisubStep_update_add_one (x : E → ℤ) (i : E) :
    IsUnitBisubStep (Function.update x i (x i + 1) - x) := by
  refine Or.inl ⟨i, Or.inl ?_⟩
  ext e; simp only [Pi.sub_apply, Function.update_apply, Pi.single_apply]
  split_ifs with h <;> simp [h]
private lemma unitPerturb_box_and_dist [Fintype E] (x y : E → ℤ) {i j : E} (hij : i ≠ j)
    (hi : x i < y i) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hj : if s = 1 then x j < y j else y j < x j) :
    (∀ e : E, min (x e) (y e) ≤ unitPerturb x i j 1 s e ∧
      unitPerturb x i j 1 s e ≤ max (x e) (y e)) ∧
    ∑ e : E, |y e - unitPerturb x i j 1 s e| < ∑ e : E, |y e - x e| := by
  have hstep (e : E) : min (x e) (y e) ≤ unitPerturb x i j 1 s e ∧
      unitPerturb x i j 1 s e ≤ max (x e) (y e) ∧
      |y e - unitPerturb x i j 1 s e| ≤ |y e - x e| := by
    by_cases hei : e = i
    · subst hei; have h := unit_step_box_dist (Or.inl rfl) (by simpa using hi)
      simp [hij, h.1, h.2.1, h.2.2.le]
    · by_cases hej : e = j
      · subst hej; have h := unit_step_box_dist hs hj; simp [Ne.symm hij, h.1, h.2.1, h.2.2.le]
      · simp [hei, hej]
  exact ⟨fun e ↦ ⟨(hstep e).1, (hstep e).2.1⟩, Finset.sum_lt_sum (fun e _ ↦ (hstep e).2.2)
    ⟨i, Finset.mem_univ i,
      by simpa [hij] using (unit_step_box_dist (Or.inl rfl) (by simpa using hi)).2.2⟩⟩
private lemma exists_unitStep_of_exists_lt [Fintype E] {h : Biset E → ℤ} (hh : IsBisubmodular h)
    {x y : E → ℤ} (hx : x ∈ bisubmodularPolyhedron h) (hy : y ∈ bisubmodularPolyhedron h)
    {i₀ : E} (hi₀ : x i₀ < y i₀) : ∃ z ∈ bisubmodularPolyhedron h, IsUnitBisubStep (z - x) ∧
      (∀ e : E, min (x e) (y e) ≤ z e ∧ z e ≤ max (x e) (y e)) ∧
      ∑ e : E, |y e - z e| < ∑ e : E, |y e - x e| := by
  by_cases hsat : i₀ ∈ posSatSet h x
  · set u := depPos h x i₀
    by_cases hpos : ∃ j : E, y j < x j ∧ j ∈ u.pos
    · obtain ⟨j, hj_lt, hj_mem⟩ := hpos; have hij : i₀ ≠ j := fun heq ↦ by subst heq; omega
      obtain ⟨hbox, hdist⟩ :=
        unitPerturb_box_and_dist x y hij hi₀ (Or.inr rfl) (by simpa using hj_lt)
      exact ⟨unitPerturb x i₀ j 1 (-1), (mem_depPos_pos_iff_int hh hx hsat j).mp hj_mem,
        isUnitBisubStep_unitPerturb_sub x hij, hbox, hdist⟩
    · by_cases hneg : ∃ i' : E, x i' < y i' ∧ i' ∈ u.neg
      · obtain ⟨i', hi'_lt, hi'_mem⟩ := hneg
        have hii' : i₀ ≠ i' := fun heq ↦
          Finset.disjoint_left.mp u.disjoint (mem_depPos_pos hx hsat) (heq ▸ hi'_mem)
        obtain ⟨hbox, hdist⟩ :=
          unitPerturb_box_and_dist x y hii' hi₀ (Or.inl rfl) (by simpa using hi'_lt)
        exact ⟨unitPerturb x i₀ i' 1 1, (mem_depPos_neg_iff_int hh hx hsat i').mp hi'_mem,
          isUnitBisubStep_unitPerturb_add x hii', hbox, hdist⟩
      · exfalso; push Not at hpos hneg
        have h1 : ∑ e ∈ u.pos, x e < ∑ e ∈ u.pos, y e :=
          Finset.sum_lt_sum (fun e he ↦ not_lt.mp (fun hlt ↦ hpos e hlt he))
            ⟨i₀, mem_depPos_pos hx hsat, hi₀⟩
        have h2 : ∑ e ∈ u.neg, y e ≤ ∑ e ∈ u.neg, x e :=
          Finset.sum_le_sum fun e he ↦ not_lt.mp (fun hlt ↦ hneg e hlt he)
        have ht : ∑ e ∈ u.pos, x e - ∑ e ∈ u.neg, x e = h u :=
          isTightBiset_iff.mp (depPos_mem_tight hh hx hsat)
        have hhy : ∑ e ∈ u.pos, y e - ∑ e ∈ u.neg, y e ≤ h u :=
          mem_bisubmodularPolyhedron_iff.mp hy u
        linarith
  · have hb := unit_step_box_dist (Or.inl rfl) (by simpa using hi₀)
    refine ⟨Function.update x i₀ (x i₀ + 1),
      (update_add_one_mem_bisubmodularPolyhedron_iff hx i₀).mpr hsat,
      isUnitBisubStep_update_add_one x i₀, fun e ↦ ?_,
      Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, by simpa using hb.2.2⟩⟩
    · by_cases he : e = i₀; { subst he; exact ⟨by simp [hb.1], by simp [hb.2.1]⟩ }
      rw [Function.update_of_ne he]; exact ⟨min_le_left _ _, le_max_left _ _⟩
    · by_cases he : e = i₀; { subst he; simpa using hb.2.2.le }; rw [Function.update_of_ne he]
/-- **Ando–Fujishige Theorem 4.2 (Discrete `L₁`-Stepwise Exchange / Hole-Freeness)**:
for integer bisubmodular `h` and distinct `x, y ∈ B̃(h)`, there exists `z ∈ B̃(h)` with
`IsUnitBisubStep (z - x)`, `min x y ≤ z ≤ max x y`, and `‖y - z‖₁ < ‖y - x‖₁`. -/
theorem exists_unitStep_mem_bisubmodularPolyhedron_lt_l1Dist [Fintype E] {h : Biset E → ℤ}
    (hh : IsBisubmodular h) {x y : E → ℤ} (hx : x ∈ bisubmodularPolyhedron h)
    (hy : y ∈ bisubmodularPolyhedron h) (hxy : x ≠ y) :
    ∃ z ∈ bisubmodularPolyhedron h, IsUnitBisubStep (z - x) ∧
      (∀ e : E, min (x e) (y e) ≤ z e ∧ z e ≤ max (x e) (y e)) ∧
      ∑ e : E, |y e - z e| < ∑ e : E, |y e - x e| := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : E, x i₀ ≠ y i₀ := by by_contra! hall; exact hxy (funext hall)
  rcases lt_or_gt_of_ne hi₀ with hlt | hgt
  · exact exists_unitStep_of_exists_lt hh hx hy hlt
  · obtain ⟨z', hzm, hzs, hzb, hzd⟩ := exists_unitStep_of_exists_lt hh.swap
      (neg_mem_bisubmodularPolyhedron_swap_iff.mpr hx)
      (neg_mem_bisubmodularPolyhedron_swap_iff.mpr hy) (neg_lt_neg hgt)
    refine ⟨-z', neg_mem_bisubmodularPolyhedron_swap_iff.mp (by simpa using hzm),
      by rw [show -z' - x = -(z' - (-x)) by ext e; simp [sub_eq_add_neg, add_comm]]
         exact isUnitBisubStep_neg hzs, fun e ↦ ?_, ?_⟩
    · have := hzb e; simp only [Pi.neg_apply, min_def, max_def] at *; split_ifs at * <;> omega
    · refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans_lt
        (hzd.trans_eq (Finset.sum_congr rfl fun e _ ↦ ?_)) <;>
        · simp only [Pi.neg_apply]; rw [← abs_neg]; congr 1; ring
/-- **Interval Hole-Freeness**: if `x, y ∈ bisubmodularPolyhedron h` (`h : Biset E → ℤ`
bisubmodular) satisfy `2 ≤ |y e₀ - x e₀|`, there is a strictly intermediate `z ∈ B̃(h)` inside
`[min x y, max x y]`. -/
theorem exists_strict_between_mem_bisubmodularPolyhedron_of_two_le_abs_sub [Finite E]
    {h : Biset E → ℤ} (hh : IsBisubmodular h) {x y : E → ℤ} (hx : x ∈ bisubmodularPolyhedron h)
    (hy : y ∈ bisubmodularPolyhedron h) {e₀ : E} (h2 : 2 ≤ |y e₀ - x e₀|) :
    ∃ z ∈ bisubmodularPolyhedron h, z ≠ x ∧ z ≠ y ∧
      ∀ e : E, min (x e) (y e) ≤ z e ∧ z e ≤ max (x e) (y e) := by
  have := Fintype.ofFinite E
  obtain ⟨z, hzm, hzs, hzb, hzd⟩ := exists_unitStep_mem_bisubmodularPolyhedron_lt_l1Dist hh hx hy
    (fun heq ↦ by subst heq; simp at h2)
  refine ⟨z, hzm, fun heq ↦ by subst heq; exact lt_irrefl _ hzd, fun heq ↦ ?_, hzb⟩
  subst heq; have h1 := isUnitBisubStep_abs_le_one hzs e₀; simp only [Pi.sub_apply] at h1; omega
end IntegralityHoleFree
end SignedGreedyAndExtreme

/-! ### Non-vacuity and separation witnesses on `Fin 2` -/

section Witnesses
/-- `L₁`-ball support function `u ↦ min (u.pos.card + u.neg.card) 1` on `Biset (Fin 2)`. -/
def l1BallBisubFnFinTwo (u : Biset (Fin 2)) : ℤ := min ((u.pos.card + u.neg.card : ℤ)) 1
@[simp, grind =] theorem l1BallBisubFnFinTwo_apply (u : Biset (Fin 2)) :
    l1BallBisubFnFinTwo u = min ((u.pos.card + u.neg.card : ℤ)) 1 := by
  dsimp only [l1BallBisubFnFinTwo]
theorem isBisubmodular_l1BallBisubFnFinTwo : IsBisubmodular l1BallBisubFnFinTwo := by
  rw [isBisubmodular_def]; decide
/-- Non-vacuity witness: integer bisubmodular function on `Fin 2` with nonempty polyhedron. -/
theorem exists_isBisubmodular_bisubmodularPolyhedron_nonempty_fin_two :
    ∃ h : Biset (Fin 2) → ℤ, IsBisubmodular h ∧ (bisubmodularPolyhedron h).Nonempty :=
  ⟨l1BallBisubFnFinTwo, isBisubmodular_l1BallBisubFnFinTwo,
    ⟨![1, 0], by rw [mem_bisubmodularPolyhedron_iff]; decide⟩⟩
/-- Asymmetric `Fin 2` bisubmodular function where `depPos h ![1, 0] 0` equals `({0, 1}, ∅)`. -/
def asymTightBisubFnFinTwo (u : Biset (Fin 2)) : ℤ :=
  if u = ∅ then 0 else if u.pos = {0, 1} then 1
  else if u.pos.Nonempty ∧ u.neg.Nonempty then 3 else 2
@[simp, grind =] theorem asymTightBisubFnFinTwo_apply (u : Biset (Fin 2)) :
    asymTightBisubFnFinTwo u = if u = ∅ then 0 else if u.pos = {0, 1} then 1
      else if u.pos.Nonempty ∧ u.neg.Nonempty then 3 else 2 := by
  dsimp only [asymTightBisubFnFinTwo]
theorem isBisubmodular_asymTightBisubFnFinTwo : IsBisubmodular asymTightBisubFnFinTwo := by
  rw [isBisubmodular_def]; decide
/-- Tight-biset dependence witness on `Fin 2`: at `x = (1, 0)`, `0 ∈ posSatSet`,
`depPos = ({0, 1}, ∅)`, and `(1, 0) + e_0 - e_1 ∈ bisubmodularPolyhedron`. -/
theorem depPos_asymTight_zero_and_exchange_feasible :
    (0 : Fin 2) ∈ posSatSet asymTightBisubFnFinTwo (![1, 0] : Fin 2 → ℤ) ∧
      depPos asymTightBisubFnFinTwo (![1, 0] : Fin 2 → ℤ) 0 =
        ⟨{0, 1}, ∅, Finset.disjoint_empty_right {0, 1}⟩ ∧
      unitPerturb (![1, 0] : Fin 2 → ℤ) 0 1 1 (-1) ∈
        bisubmodularPolyhedron asymTightBisubFnFinTwo := by
  let x₀ : Fin 2 → ℤ := ![1, 0]
  let u₀ : Biset (Fin 2) := ⟨{0, 1}, ∅, Finset.disjoint_empty_right {0, 1}⟩
  have hx : x₀ ∈ bisubmodularPolyhedron asymTightBisubFnFinTwo := by
    rw [mem_bisubmodularPolyhedron_iff]; decide
  have hsat : (0 : Fin 2) ∈ posSatSet asymTightBisubFnFinTwo x₀ :=
    (mem_posSatSet_iff_exists_tight hx 0).mpr ⟨u₀, by simp [u₀], by rw [isTightBiset_iff]; decide⟩
  have hdep : depPos asymTightBisubFnFinTwo x₀ 0 = u₀ := le_antisymm
    (depPos_le_of_isTightBiset (by simp [u₀]) (by rw [isTightBiset_iff]; decide))
    ((by decide : ∀ u : Biset (Fin 2),
      (∑ e ∈ u.pos, x₀ e - ∑ e ∈ u.neg, x₀ e = asymTightBisubFnFinTwo u) →
      (0 : Fin 2) ∈ u.pos → u₀ ≤ u) _ (isTightBiset_iff.mp
        (depPos_mem_tight isBisubmodular_asymTightBisubFnFinTwo hx hsat)) (mem_depPos_pos hx hsat))
  refine ⟨hsat, hdep, ?_⟩
  rw [← mem_depPos_pos_iff_int isBisubmodular_asymTightBisubFnFinTwo hx hsat 1, hdep]; simp [u₀]
/-- Quadratic positive-part cardinality function `u ↦ (u.pos.card : ℤ) ^ 2` on `Biset (Fin 2)`. -/
def cardSqBisubFnFinTwo (u : Biset (Fin 2)) : ℤ := (u.pos.card : ℤ) ^ 2
@[simp, grind =] theorem cardSqBisubFnFinTwo_apply (u : Biset (Fin 2)) :
    cardSqBisubFnFinTwo u = (u.pos.card : ℤ) ^ 2 := by dsimp only [cardSqBisubFnFinTwo]
/-- Separation witness: a normalized integer biset function on `Fin 2` failing bisubmodularity. -/
theorem exists_not_isBisubmodular_fin_two :
    ∃ h : Biset (Fin 2) → ℤ, h ∅ = 0 ∧ ¬ IsBisubmodular h :=
  ⟨cardSqBisubFnFinTwo, by dsimp only [cardSqBisubFnFinTwo]; decide, fun hh ↦ absurd
    (hh.apply ⟨{0}, ∅, Finset.disjoint_empty_right {0}⟩
      ⟨{1}, ∅, Finset.disjoint_empty_right {1}⟩) (by decide)⟩
/-- Single-orthant indicator `u ↦ if u.pos = {0} ∧ u.neg = {1} then -1 else 0` on
`Biset (Fin 2)`. -/
def singleOrthantNegFinTwo (u : Biset (Fin 2)) : ℤ :=
  if u.pos = {0} ∧ u.neg = {1} then -1 else 0
@[simp, grind =] theorem singleOrthantNegFinTwo_apply (u : Biset (Fin 2)) :
    singleOrthantNegFinTwo u = if u.pos = {0} ∧ u.neg = {1} then -1 else 0 := by
  dsimp only [singleOrthantNegFinTwo]
/-- `singleOrthantNegFinTwo` is submodular on every orthant of `Fin 2`, yet not bisubmodular. -/
theorem exists_orthantSubmodular_not_isBisubmodular_fin_two :
    ∃ h : Biset (Fin 2) → ℤ, h ∅ = 0 ∧
      (∀ u : Biset (Fin 2), u.IsOrthant → TauCeti.IsSubmodular (orthantProjFn h u)) ∧
      ¬ IsBisubmodular h := by
  refine ⟨singleOrthantNegFinTwo, by decide, fun u hu ↦ ?_, fun hh ↦ absurd
    (hh.apply ⟨{0}, {1}, by decide⟩ ⟨{1}, ∅, Finset.disjoint_empty_right {1}⟩) (by decide)⟩
  rw [TauCeti.isSubmodular_def]
  exact (by decide : ∀ u : Biset (Fin 2), u.IsOrthant → ∀ X Y : Finset (Fin 2),
    orthantProjFn singleOrthantNegFinTwo u (X ∪ Y) +
        orthantProjFn singleOrthantNegFinTwo u (X ∩ Y) ≤
      orthantProjFn singleOrthantNegFinTwo u X + orthantProjFn singleOrthantNegFinTwo u Y) u hu
end Witnesses
end Optimization
