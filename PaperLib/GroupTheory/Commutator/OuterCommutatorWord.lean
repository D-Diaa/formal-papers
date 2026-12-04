module

public import PaperLib.GroupTheory.Subgroup.Variety.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.Group

/-!
# Outer Commutator Words and Outer Commutator Varieties

This module develops disjoint-alphabet outer commutators of free-group words, finitary word
composition, polynilpotent words, the inductive class of outer commutator words, and outer
commutator varieties of groups.

## Main declarations

* `PaperLib.FreeGroup.outerComm`, `PaperLib.FreeGroup.outerComm_def`,
  `PaperLib.FreeGroup.evalWord_outerComm`: disjoint-alphabet outer commutator
  `⁅FreeGroup.map Sum.inl u, FreeGroup.map Sum.inr w⁆` in `FreeGroup (α ⊕ β)`.
* `PaperLib.FreeGroup.outerCommFin`, `PaperLib.FreeGroup.outerCommFin_def`,
  `PaperLib.FreeGroup.evalWord_outerCommFin`, `PaperLib.FreeGroup.map_finSumFinEquiv_outerComm`:
  finitary block outer commutator in `FreeGroup (Fin (s + t))` and compatibility with
  `finSumFinEquiv`.
* `PaperLib.FreeGroup.compWord`, `PaperLib.FreeGroup.compWord_def`,
  `PaperLib.FreeGroup.evalWord_compWord`: composite word `u ∘ v : FreeGroup (Fin (s * t))`
  substituting disjoint `t`-variable blocks of `v` into `u`.
* `PaperLib.FreeGroup.polynilpotentArity`, `PaperLib.FreeGroup.polynilpotentWord`,
  `PaperLib.FreeGroup.evalWord_polynilpotentWord_cons`: iterated composites of
  `FreeGroup.nilpotentWord` associated to a class tuple `cs : List ℕ`.
* `PaperLib.FreeGroup.IsOuterCommutator`: inductive predicate characterizing outer commutator words
  in `FreeGroup (Fin m)`, with weight positivity (`PaperLib.FreeGroup.IsOuterCommutator.pos`),
  weight-`1` uniqueness (`PaperLib.FreeGroup.IsOuterCommutator.eq_of_one`), conjugation and
  inversion closure of value sets (`PaperLib.FreeGroup.conj_mem_range_evalWord`,
  `PaperLib.FreeGroup.IsOuterCommutator.inv_mem_range`), neutrality at `1` in weight at least `2`
  (`PaperLib.FreeGroup.IsOuterCommutator.evalWord_eq_one_of_eq_one`), closure under composition
  (`PaperLib.FreeGroup.IsOuterCommutator.compWord`), positive benchmarks
  (`PaperLib.FreeGroup.isOuterCommutator_commutatorWord`,
  `PaperLib.FreeGroup.isOuterCommutator_nilpotentWord`,
  `PaperLib.FreeGroup.isOuterCommutator_solvableWord`,
  `PaperLib.FreeGroup.isOuterCommutator_polynilpotentWord`), and negative witness
  `PaperLib.FreeGroup.not_isOuterCommutator_exponentWord_two`.
* `PaperLib.Group.Variety.IsOuterCommutator`, `PaperLib.Group.Variety.isOuterCommutator_def`,
  `PaperLib.Group.Variety.isOuterCommutator_iff`: mixin class for varieties whose defining laws are
  outer commutator words, with instances on `top`, `bot`, `abelian`, `nilpotent c`, and
  `solvable d`, and negative witness `PaperLib.Group.Variety.not_isOuterCommutator_exponent_two`.
-/

public section

open scoped commutatorElement

namespace PaperLib

namespace FreeGroup

section OuterCommAndComp

/-- Evaluating `FreeGroup.map f w` at `g : β → G` equals evaluating `w` at `g ∘ f`. -/
@[simp, grind =]
theorem evalWord_map {α β G : Type*} [Group G] (f : α → β) (w : FreeGroup α) (g : β → G) :
    _root_.FreeGroup.evalWord (_root_.FreeGroup.map f w) g =
      _root_.FreeGroup.evalWord w (g ∘ f) := by
  rw [_root_.FreeGroup.map_eq_lift, _root_.FreeGroup.evalWord_lift_of_comp]

/-- For any word `w : FreeGroup α` and group `G`, the value set `Set.range (evalWord w)` is closed
under conjugation in `G`. -/
theorem conj_mem_range_evalWord {α G : Type*} [Group G] (w : FreeGroup α) {x : G}
    (hx : x ∈ Set.range (_root_.FreeGroup.evalWord w : (α → G) → G)) (c : G) :
    c * x * c⁻¹ ∈ Set.range (_root_.FreeGroup.evalWord w : (α → G) → G) := by
  rcases hx with ⟨g, rfl⟩
  refine ⟨(MulAut.conj c).toMonoidHom ∘ g, ?_⟩
  exact (_root_.FreeGroup.map_evalWord (MulAut.conj c).toMonoidHom w g).symm

/-- The outer commutator `[u, w]_out` of two words `u : FreeGroup α` and `w : FreeGroup β` on
disjoint variable alphabets, formed inside `FreeGroup (α ⊕ β)`. -/
def outerComm {α β : Type*} (u : FreeGroup α) (w : FreeGroup β) : FreeGroup (α ⊕ β) :=
  ⁅_root_.FreeGroup.map (Sum.inl : α → α ⊕ β) u, _root_.FreeGroup.map (Sum.inr : β → α ⊕ β) w⁆

/-- Definitional unfolding of `PaperLib.FreeGroup.outerComm`. -/
theorem outerComm_def {α β : Type*} (u : FreeGroup α) (w : FreeGroup β) :
    outerComm u w =
      ⁅_root_.FreeGroup.map (Sum.inl : α → α ⊕ β) u,
        _root_.FreeGroup.map (Sum.inr : β → α ⊕ β) w⁆ := by
  rfl

/-- Evaluating `PaperLib.FreeGroup.outerComm u w` at `g : α ⊕ β → G` gives the group commutator of
the evaluations of `u` on `g ∘ Sum.inl` and `w` on `g ∘ Sum.inr`. -/
@[simp, grind =]
theorem evalWord_outerComm {α β G : Type*} [Group G] (u : FreeGroup α) (w : FreeGroup β)
    (g : α ⊕ β → G) :
    _root_.FreeGroup.evalWord (outerComm u w) g =
      ⁅_root_.FreeGroup.evalWord u (g ∘ Sum.inl), _root_.FreeGroup.evalWord w (g ∘ Sum.inr)⁆ := by
  rw [outerComm_def, _root_.FreeGroup.evalWord_commutatorElement, evalWord_map, evalWord_map]

/-- The finitary outer commutator of `u : FreeGroup (Fin s)` and `w : FreeGroup (Fin t)` on the
concatenated variable block `Fin (s + t)` via `Fin.castAdd t` and `Fin.natAdd s`. -/
def outerCommFin {s t : ℕ} (u : FreeGroup (Fin s)) (w : FreeGroup (Fin t)) :
    FreeGroup (Fin (s + t)) :=
  ⁅_root_.FreeGroup.lift (_root_.FreeGroup.of ∘ Fin.castAdd t) u,
    _root_.FreeGroup.lift (_root_.FreeGroup.of ∘ Fin.natAdd s) w⁆

/-- Definitional unfolding of `PaperLib.FreeGroup.outerCommFin`. -/
theorem outerCommFin_def {s t : ℕ} (u : FreeGroup (Fin s)) (w : FreeGroup (Fin t)) :
    outerCommFin u w =
      ⁅_root_.FreeGroup.lift (_root_.FreeGroup.of ∘ Fin.castAdd t) u,
        _root_.FreeGroup.lift (_root_.FreeGroup.of ∘ Fin.natAdd s) w⁆ := by
  rfl

/-- Evaluating `PaperLib.FreeGroup.outerCommFin u w` at `g : Fin (s + t) → G` gives the group
commutator of `u` on the initial `s` coordinates and `w` on the final `t` coordinates. -/
@[simp, grind =]
theorem evalWord_outerCommFin {s t : ℕ} (u : FreeGroup (Fin s)) (w : FreeGroup (Fin t))
    {G : Type*} [Group G] (g : Fin (s + t) → G) :
    _root_.FreeGroup.evalWord (outerCommFin u w) g =
      ⁅_root_.FreeGroup.evalWord u (g ∘ Fin.castAdd t),
        _root_.FreeGroup.evalWord w (g ∘ Fin.natAdd s)⁆ := by
  rw [outerCommFin_def, _root_.FreeGroup.evalWord_commutatorElement,
    _root_.FreeGroup.evalWord_lift_of_comp, _root_.FreeGroup.evalWord_lift_of_comp]

/-- Mapping `PaperLib.FreeGroup.outerComm u w` along `finSumFinEquiv` yields
`PaperLib.FreeGroup.outerCommFin u w`. -/
theorem map_finSumFinEquiv_outerComm {s t : ℕ} (u : FreeGroup (Fin s)) (w : FreeGroup (Fin t)) :
    _root_.FreeGroup.map finSumFinEquiv (outerComm u w) = outerCommFin u w := by
  rw [outerComm_def, outerCommFin_def, _root_.map_commutatorElement, _root_.FreeGroup.map.comp,
    _root_.FreeGroup.map.comp, ← _root_.FreeGroup.map_eq_lift, ← _root_.FreeGroup.map_eq_lift]
  rfl

/-- The composite word `u ∘ v` in `FreeGroup (Fin (s * t))`, substituting into each variable
`i : Fin s` of `u` a copy of `v` on the `i`-th disjoint block of `t` variables indexed via
`finProdFinEquiv`. -/
def compWord {s t : ℕ} (u : FreeGroup (Fin s)) (v : FreeGroup (Fin t)) :
    FreeGroup (Fin (s * t)) :=
  _root_.FreeGroup.lift (fun i : Fin s ↦
    _root_.FreeGroup.lift (fun j : Fin t ↦ _root_.FreeGroup.of (finProdFinEquiv (i, j))) v) u

/-- Definitional unfolding of `PaperLib.FreeGroup.compWord`. -/
theorem compWord_def {s t : ℕ} (u : FreeGroup (Fin s)) (v : FreeGroup (Fin t)) :
    compWord u v =
      _root_.FreeGroup.lift (fun i : Fin s ↦
        _root_.FreeGroup.lift
          (fun j : Fin t ↦ _root_.FreeGroup.of (finProdFinEquiv (i, j))) v) u := by
  rfl

/-- Evaluating `PaperLib.FreeGroup.compWord u v` at `g : Fin (s * t) → G` evaluates `v` on each
`t`-variable block `j ↦ g (finProdFinEquiv (i, j))` and feeds the resulting `s`-tuple into `u`. -/
@[simp, grind =]
theorem evalWord_compWord {s t : ℕ} (u : FreeGroup (Fin s)) (v : FreeGroup (Fin t))
    {G : Type*} [Group G] (g : Fin (s * t) → G) :
    _root_.FreeGroup.evalWord (compWord u v) g =
      _root_.FreeGroup.evalWord u
        (fun i ↦ _root_.FreeGroup.evalWord v (fun j ↦ g (finProdFinEquiv (i, j)))) := by
  rw [compWord_def, _root_.FreeGroup.evalWord_def, _root_.FreeGroup.evalWord_def]
  have hhom :
      (_root_.FreeGroup.lift g).comp
          (_root_.FreeGroup.lift fun i : Fin s ↦
            _root_.FreeGroup.lift
              (fun j : Fin t ↦ _root_.FreeGroup.of (finProdFinEquiv (i, j))) v) =
        _root_.FreeGroup.lift (fun i : Fin s ↦
          _root_.FreeGroup.evalWord v (fun j ↦ g (finProdFinEquiv (i, j)))) := by
    ext i
    simp only [MonoidHom.comp_apply, _root_.FreeGroup.lift_apply_of]
    exact _root_.FreeGroup.evalWord_lift_of_comp (fun j : Fin t ↦ finProdFinEquiv (i, j)) v g
  exact DFunLike.congr_fun hhom u

/-- The variable arity `∏ (cᵢ + 1)` of the polynilpotent word associated to a list of nilpotency
classes `cs : List ℕ`. -/
@[expose]
def polynilpotentArity : List ℕ → ℕ
  | [] => 1
  | c :: cs => (c + 1) * polynilpotentArity cs

/-- The polynilpotent arity of the empty class list is `1`. -/
@[simp, grind =]
theorem polynilpotentArity_nil : polynilpotentArity [] = 1 := by
  rfl

/-- Recursive unfolding of `PaperLib.FreeGroup.polynilpotentArity` on `c :: cs`. -/
@[simp, grind =]
theorem polynilpotentArity_cons (c : ℕ) (cs : List ℕ) :
    polynilpotentArity (c :: cs) = (c + 1) * polynilpotentArity cs := by
  rfl

/-- Every polynilpotent arity `polynilpotentArity cs` is nonzero. -/
instance instNeZeroPolynilpotentArity : ∀ cs : List ℕ, NeZero (polynilpotentArity cs)
  | [] => ⟨Nat.one_ne_zero⟩
  | c :: cs => ⟨Nat.mul_ne_zero (Nat.succ_ne_zero c) (instNeZeroPolynilpotentArity cs).out⟩

/-- The iterated composite word `γ_{c₁} ∘ ⋯ ∘ γ_{cₖ}` defining the polynilpotent variety for the
class list `cs : List ℕ`. -/
def polynilpotentWord : (cs : List ℕ) → FreeGroup (Fin (polynilpotentArity cs))
  | [] => _root_.FreeGroup.of 0
  | c :: cs => compWord (_root_.FreeGroup.nilpotentWord c) (polynilpotentWord cs)

/-- Base case of `PaperLib.FreeGroup.polynilpotentWord` on the empty class list. -/
@[simp, grind =]
theorem polynilpotentWord_nil : polynilpotentWord [] = _root_.FreeGroup.of 0 := by
  rfl

/-- Recursive unfolding of `PaperLib.FreeGroup.polynilpotentWord` on `c :: cs`. -/
@[grind =]
theorem polynilpotentWord_cons (c : ℕ) (cs : List ℕ) :
    polynilpotentWord (c :: cs) =
      compWord (_root_.FreeGroup.nilpotentWord c) (polynilpotentWord cs) := by
  rfl

/-- Evaluation formula for `PaperLib.FreeGroup.polynilpotentWord (c :: cs)` in terms of
`FreeGroup.nilpotentWord c` and `PaperLib.FreeGroup.polynilpotentWord cs`. -/
@[simp, grind =]
theorem evalWord_polynilpotentWord_cons (c : ℕ) (cs : List ℕ) {G : Type*} [Group G]
    (g : Fin (polynilpotentArity (c :: cs)) → G) :
    _root_.FreeGroup.evalWord (polynilpotentWord (c :: cs)) g =
      _root_.FreeGroup.evalWord (_root_.FreeGroup.nilpotentWord c)
        (fun i ↦
          _root_.FreeGroup.evalWord (polynilpotentWord cs)
            (fun j ↦ g (finProdFinEquiv (i, j)))) := by
  rw [polynilpotentWord_cons]
  exact evalWord_compWord (_root_.FreeGroup.nilpotentWord c) (polynilpotentWord cs) g

end OuterCommAndComp

section IsOuterCommutator

/-- Inductive predicate characterizing outer commutator words `w : FreeGroup (Fin m)`, generated
from the single variable `x₀ : FreeGroup (Fin 1)` under disjoint-block outer commutators and
bijective variable reindexings. -/
inductive IsOuterCommutator : ∀ {m : ℕ}, FreeGroup (Fin m) → Prop
  | /-- The single generator `x₀` in `FreeGroup (Fin 1)` is an outer commutator word of weight `1`.
    -/
    var : IsOuterCommutator (_root_.FreeGroup.of (0 : Fin 1))
  | /-- If `u` and `v` are outer commutator words, then their disjoint-block outer commutator
    `outerCommFin u v` is an outer commutator word. -/
    comm {s t : ℕ} {u : FreeGroup (Fin s)} {v : FreeGroup (Fin t)} :
      IsOuterCommutator u → IsOuterCommutator v → IsOuterCommutator (outerCommFin u v)
  | /-- Bijective variable reindexing along `e : Fin m ≃ Fin n` preserves outer commutator words. -/
    reindex {m n : ℕ} (e : Fin m ≃ Fin n) {w : FreeGroup (Fin m)} :
      IsOuterCommutator w → IsOuterCommutator (_root_.FreeGroup.map e w)

/-- Every outer commutator word `w : FreeGroup (Fin m)` has positive arity `0 < m`. -/
theorem IsOuterCommutator.pos {m : ℕ} {w : FreeGroup (Fin m)} (hw : IsOuterCommutator w) :
    0 < m := by
  induction hw with
  | var => exact Nat.one_pos
  | comm _ _ ihu _ => exact Nat.add_pos_left ihu _
  | reindex e _ ih => exact Nat.zero_lt_of_lt (e ⟨0, ih⟩).isLt

private lemma IsOuterCommutator.exists_eq_of_of_arity_one {m : ℕ} {w : FreeGroup (Fin m)}
    (hw : IsOuterCommutator w) (hm : m = 1) : ∃ i : Fin m, w = _root_.FreeGroup.of i := by
  induction hw with
  | var => exact ⟨0, rfl⟩
  | comm hu hv _ _ =>
    have hs := hu.pos
    have ht := hv.pos
    omega
  | @reindex m₀ n e _ _ ih =>
    have hm₀ : m₀ = 1 := by
      have hcard := Fin.equiv_iff_eq.mp ⟨e⟩
      omega
    obtain ⟨i, rfl⟩ := ih hm₀
    exact ⟨e i, _root_.FreeGroup.map.of⟩

/-- Every outer commutator word of weight `1` in `FreeGroup (Fin 1)` is equal to the single
generator `FreeGroup.of 0`. -/
theorem IsOuterCommutator.eq_of_one {w : FreeGroup (Fin 1)} (hw : IsOuterCommutator w) :
    w = _root_.FreeGroup.of 0 := by
  obtain ⟨i, rfl⟩ := hw.exists_eq_of_of_arity_one rfl
  rw [Subsingleton.elim i 0]

private lemma inv_commutatorElement_eq_conj {G : Type*} [Group G] (U W : G) :
    ⁅U, W⁆⁻¹ = ⁅W * U * W⁻¹, W⁻¹⁆ := by
  group

/-- The value set `Set.range (evalWord w)` of an outer commutator word `w` in any group `G` is
closed under group inversion, via the identity `⁅U, W⁆⁻¹ = ⁅W * U * W⁻¹, W⁻¹⁆`. -/
theorem IsOuterCommutator.inv_mem_range {m : ℕ} {w : FreeGroup (Fin m)}
    (hw : IsOuterCommutator w) {G : Type*} [Group G] {x : G}
    (hx : x ∈ Set.range (_root_.FreeGroup.evalWord w : (Fin m → G) → G)) :
    x⁻¹ ∈ Set.range (_root_.FreeGroup.evalWord w : (Fin m → G) → G) := by
  induction hw generalizing x with
  | var =>
    rcases hx with ⟨g, rfl⟩
    exact ⟨fun _ ↦ (g 0)⁻¹, by simp⟩
  | @comm s t u v _ _ _ ihv =>
    rcases hx with ⟨g, rfl⟩
    rw [evalWord_outerCommFin, inv_commutatorElement_eq_conj]
    set U := _root_.FreeGroup.evalWord u (g ∘ Fin.castAdd t)
    set W := _root_.FreeGroup.evalWord v (g ∘ Fin.natAdd s)
    obtain ⟨g₁, hg₁⟩ := conj_mem_range_evalWord u ⟨g ∘ Fin.castAdd t, rfl⟩ W
    obtain ⟨g₂, hg₂⟩ := ihv ⟨g ∘ Fin.natAdd s, rfl⟩
    refine ⟨Fin.append g₁ g₂, ?_⟩
    have hL : Fin.append g₁ g₂ ∘ Fin.castAdd t = g₁ := funext (Fin.append_left g₁ g₂)
    have hR : Fin.append g₁ g₂ ∘ Fin.natAdd s = g₂ := funext (Fin.append_right g₁ g₂)
    rw [evalWord_outerCommFin, hL, hR, hg₁, hg₂]
  | reindex e _ ih =>
    rcases hx with ⟨g, rfl⟩
    rw [evalWord_map]
    obtain ⟨g₀, hg₀⟩ := ih ⟨g ∘ e, rfl⟩
    refine ⟨g₀ ∘ e.symm, ?_⟩
    have hcomp : (g₀ ∘ e.symm) ∘ e = g₀ := funext fun i ↦ congrArg g₀ (e.symm_apply_apply i)
    rw [evalWord_map, hcomp, hg₀]

/-- Every outer commutator word `w : FreeGroup (Fin m)` of weight `2 ≤ m` evaluates to `1` whenever
at least one coordinate of `g : Fin m → G` equals `1`. -/
theorem IsOuterCommutator.evalWord_eq_one_of_eq_one {m : ℕ} {w : FreeGroup (Fin m)}
    (hw : IsOuterCommutator w) (hm : 2 ≤ m) {G : Type*} [Group G] (g : Fin m → G)
    {i : Fin m} (hi : g i = 1) : _root_.FreeGroup.evalWord w g = 1 := by
  induction hw with
  | var => omega
  | @comm s t u v hu hv ihu ihv =>
    rw [evalWord_outerCommFin]
    rcases hp : finSumFinEquiv.symm i with i₁ | i₂
    · have hi₁ : (g ∘ Fin.castAdd t) i₁ = 1 := by
        have heq : Fin.castAdd t i₁ = i := by
          rw [← finSumFinEquiv_apply_left, ← hp, finSumFinEquiv.apply_symm_apply]
        simp only [Function.comp_apply, heq, hi]
      have hs : s = 1 ∨ 2 ≤ s := by
        have hpos := hu.pos
        omega
      rcases hs with rfl | hs2
      · rw [hu.eq_of_one, _root_.FreeGroup.evalWord_of, Subsingleton.elim 0 i₁, hi₁,
          commutatorElement_one_left]
      · rw [ihu hs2 (g ∘ Fin.castAdd t) hi₁, commutatorElement_one_left]
    · have hi₂ : (g ∘ Fin.natAdd s) i₂ = 1 := by
        have heq : Fin.natAdd s i₂ = i := by
          rw [← finSumFinEquiv_apply_right, ← hp, finSumFinEquiv.apply_symm_apply]
        simp only [Function.comp_apply, heq, hi]
      have ht : t = 1 ∨ 2 ≤ t := by
        have hpos := hv.pos
        omega
      rcases ht with rfl | ht2
      · rw [hv.eq_of_one, _root_.FreeGroup.evalWord_of, Subsingleton.elim 0 i₂, hi₂,
          commutatorElement_one_right]
      · rw [ihv ht2 (g ∘ Fin.natAdd s) hi₂, commutatorElement_one_right]
  | @reindex m₀ _ e _ _ ih =>
    rw [evalWord_map]
    have hm₀ : 2 ≤ m₀ := by
      have hcard := Fin.equiv_iff_eq.mp ⟨e⟩
      omega
    have hie : (g ∘ e) (e.symm i) = 1 := by
      simp [hi]
    exact ih hm₀ (g ∘ e) hie

/-- The binary commutator word `FreeGroup.commutatorWord` is an outer commutator word. -/
theorem isOuterCommutator_commutatorWord : IsOuterCommutator _root_.FreeGroup.commutatorWord := by
  have h : outerCommFin (_root_.FreeGroup.of (0 : Fin 1)) (_root_.FreeGroup.of (0 : Fin 1)) =
      _root_.FreeGroup.commutatorWord := by
    rw [outerCommFin_def, _root_.FreeGroup.commutatorWord_def,
      _root_.FreeGroup.lift_apply_of, _root_.FreeGroup.lift_apply_of]
    rfl
  exact h ▸ IsOuterCommutator.var.comm IsOuterCommutator.var

/-- For every `c : ℕ`, the left-normed simple commutator word `FreeGroup.nilpotentWord c` is an
outer commutator word. -/
theorem isOuterCommutator_nilpotentWord :
    ∀ c : ℕ, IsOuterCommutator (_root_.FreeGroup.nilpotentWord c)
  | 0 => IsOuterCommutator.var
  | c + 1 => by
    have h : outerCommFin (_root_.FreeGroup.nilpotentWord c) (_root_.FreeGroup.of (0 : Fin 1)) =
        _root_.FreeGroup.nilpotentWord (c + 1) := by
      rw [outerCommFin_def, _root_.FreeGroup.nilpotentWord_succ, _root_.FreeGroup.lift_apply_of]
      rfl
    exact h ▸ (isOuterCommutator_nilpotentWord c).comm IsOuterCommutator.var

/-- For every `d : ℕ`, the derived-series commutator word `FreeGroup.solvableWord d` is an outer
commutator word. -/
theorem isOuterCommutator_solvableWord :
    ∀ d : ℕ, IsOuterCommutator (_root_.FreeGroup.solvableWord d)
  | 0 => IsOuterCommutator.var
  | d + 1 => by
    let e : Fin (2 ^ d + 2 ^ d) ≃ Fin (2 ^ (d + 1)) := finCongr (Nat.two_pow_succ d).symm
    have h : _root_.FreeGroup.map e
        (outerCommFin (_root_.FreeGroup.solvableWord d) (_root_.FreeGroup.solvableWord d)) =
        _root_.FreeGroup.solvableWord (d + 1) := by
      rw [outerCommFin_def, _root_.FreeGroup.solvableWord_succ, _root_.map_commutatorElement,
        ← _root_.FreeGroup.map_eq_lift, ← _root_.FreeGroup.map_eq_lift,
        ← _root_.FreeGroup.map_eq_lift, ← _root_.FreeGroup.map_eq_lift,
        _root_.FreeGroup.map.comp, _root_.FreeGroup.map.comp]
      rfl
    have ih := isOuterCommutator_solvableWord d
    exact h ▸ (ih.comm ih).reindex e

private lemma map_compWord_eq_compWord_lift {m n t : ℕ} (f : Fin m → Fin n)
    (g : Fin (m * t) → Fin (n * t))
    (hfg : ∀ (i : Fin m) (j : Fin t), g (finProdFinEquiv (i, j)) = finProdFinEquiv (f i, j))
    (u : FreeGroup (Fin m)) (v : FreeGroup (Fin t)) :
    _root_.FreeGroup.map g (compWord u v) =
      compWord (_root_.FreeGroup.lift (_root_.FreeGroup.of ∘ f) u) v := by
  rw [compWord_def, compWord_def]
  have hhom :
      (_root_.FreeGroup.map g).comp
          (_root_.FreeGroup.lift fun i : Fin m ↦
            _root_.FreeGroup.lift
              (fun j : Fin t ↦ _root_.FreeGroup.of (finProdFinEquiv (i, j))) v) =
        (_root_.FreeGroup.lift fun k : Fin n ↦
            _root_.FreeGroup.lift
              (fun j : Fin t ↦ _root_.FreeGroup.of (finProdFinEquiv (k, j))) v).comp
          (_root_.FreeGroup.lift (_root_.FreeGroup.of ∘ f)) := by
    ext i
    simp only [MonoidHom.comp_apply, _root_.FreeGroup.lift_apply_of, Function.comp_apply]
    have hhomv :
        (_root_.FreeGroup.map g).comp
            (_root_.FreeGroup.lift
              fun j : Fin t ↦ _root_.FreeGroup.of (finProdFinEquiv (i, j))) =
          _root_.FreeGroup.lift fun j : Fin t ↦ _root_.FreeGroup.of (finProdFinEquiv (f i, j)) := by
      ext j
      simp [hfg i j]
    exact DFunLike.congr_fun hhomv v
  exact DFunLike.congr_fun hhom u

/-- The composite `compWord u v` of two outer commutator words is an outer commutator word. -/
theorem IsOuterCommutator.compWord {s t : ℕ} {u : FreeGroup (Fin s)} {v : FreeGroup (Fin t)}
    (hu : IsOuterCommutator u) (hv : IsOuterCommutator v) :
    IsOuterCommutator (compWord u v) := by
  induction hu with
  | var =>
    let e₁ : Fin t ≃ Fin 1 × Fin t :=
      { toFun := fun j ↦ (0, j)
        invFun := Prod.snd
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨i, _⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl }
    let e : Fin t ≃ Fin (1 * t) := e₁.trans finProdFinEquiv
    have h : _root_.FreeGroup.map e v = FreeGroup.compWord (_root_.FreeGroup.of (0 : Fin 1)) v := by
      rw [compWord_def, _root_.FreeGroup.lift_apply_of, _root_.FreeGroup.map_eq_lift]
      rfl
    exact h ▸ hv.reindex e
  | @comm s₁ s₂ u₁ u₂ _ _ ih₁ ih₂ =>
    let e : Fin (s₁ * t + s₂ * t) ≃ Fin ((s₁ + s₂) * t) :=
      finCongr (Nat.add_mul s₁ s₂ t).symm
    have hL :
        _root_.FreeGroup.map e
            (_root_.FreeGroup.lift (_root_.FreeGroup.of ∘ Fin.castAdd (s₂ * t))
              (FreeGroup.compWord u₁ v)) =
          FreeGroup.compWord
            (_root_.FreeGroup.lift (_root_.FreeGroup.of ∘ Fin.castAdd s₂) u₁) v := by
      rw [← _root_.FreeGroup.map_eq_lift, _root_.FreeGroup.map.comp]
      refine map_compWord_eq_compWord_lift (Fin.castAdd s₂) (e ∘ Fin.castAdd (s₂ * t)) ?_ u₁ v
      intro i₁ j
      exact Fin.ext rfl
    have hR :
        _root_.FreeGroup.map e
            (_root_.FreeGroup.lift (_root_.FreeGroup.of ∘ Fin.natAdd (s₁ * t))
              (FreeGroup.compWord u₂ v)) =
          FreeGroup.compWord
            (_root_.FreeGroup.lift (_root_.FreeGroup.of ∘ Fin.natAdd s₁) u₂) v := by
      rw [← _root_.FreeGroup.map_eq_lift, _root_.FreeGroup.map.comp]
      refine map_compWord_eq_compWord_lift (Fin.natAdd s₁) (e ∘ Fin.natAdd (s₁ * t)) ?_ u₂ v
      intro i₂ j
      apply Fin.ext
      change s₁ * t + (j.1 + t * i₂.1) = j.1 + t * (s₁ + i₂.1)
      rw [Nat.mul_add, Nat.mul_comm t s₁]
      ac_rfl
    have h : _root_.FreeGroup.map e
        (outerCommFin (FreeGroup.compWord u₁ v) (FreeGroup.compWord u₂ v)) =
        FreeGroup.compWord (outerCommFin u₁ u₂) v := by
      rw [outerCommFin_def, outerCommFin_def, _root_.map_commutatorElement, hL, hR, compWord_def,
        compWord_def, compWord_def, _root_.map_commutatorElement]
    exact h ▸ (ih₁.comm ih₂).reindex e
  | @reindex m₀ n e₀ w₀ _ ih =>
    let e : Fin (m₀ * t) ≃ Fin (n * t) :=
      finProdFinEquiv.symm.trans ((Equiv.prodCongr e₀ (Equiv.refl (Fin t))).trans finProdFinEquiv)
    have h : _root_.FreeGroup.map e (FreeGroup.compWord w₀ v) =
        FreeGroup.compWord (_root_.FreeGroup.map e₀ w₀) v := by
      rw [_root_.FreeGroup.map_eq_lift (f := e₀)]
      refine map_compWord_eq_compWord_lift e₀ e ?_ w₀ v
      intro i j
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
        Equiv.coe_refl, Prod.map_apply, id_eq]
    exact h ▸ ih.reindex e

/-- Every polynilpotent word `PaperLib.FreeGroup.polynilpotentWord cs` is an outer commutator word.
-/
theorem isOuterCommutator_polynilpotentWord :
    ∀ cs : List ℕ, IsOuterCommutator (polynilpotentWord cs)
  | [] => by
    rw [polynilpotentWord_nil]
    exact IsOuterCommutator.var
  | c :: cs => (isOuterCommutator_nilpotentWord c).compWord (isOuterCommutator_polynilpotentWord cs)

/-- The Burnside exponent-`2` word `x₀ ^ 2 : FreeGroup (Fin 1)` is not an outer commutator word. -/
theorem not_isOuterCommutator_exponentWord_two :
    ¬ IsOuterCommutator (_root_.FreeGroup.exponentWord 2) := by
  intro h
  have heval := congrArg
    (fun w ↦ _root_.FreeGroup.evalWord w (fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ℤ)))
    h.eq_of_one
  simp only [_root_.FreeGroup.evalWord_exponentWord, sq, _root_.FreeGroup.evalWord_of,
    ← ofAdd_add] at heval
  have h21 : (1 + 1 : ℤ) = 1 := Multiplicative.ofAdd.injective heval
  omega

end IsOuterCommutator

end FreeGroup

namespace Group.Variety

/-- Mixin class asserting that a variety of groups `V` is an outer commutator variety, meaning
every defining law in `V.laws` is an outer commutator word. -/
class IsOuterCommutator (V : Variety) : Prop where
  /-- Every defining law `(m, w) ∈ V.laws` satisfies `PaperLib.FreeGroup.IsOuterCommutator w`. -/
  out : ∀ w ∈ V.laws, FreeGroup.IsOuterCommutator w.2

/-- Definitional unfolding of `PaperLib.Group.Variety.IsOuterCommutator`. -/
theorem isOuterCommutator_def (V : Variety) :
    V.IsOuterCommutator ↔ ∀ w ∈ V.laws, FreeGroup.IsOuterCommutator w.2 :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `PaperLib.Group.Variety.IsOuterCommutator`. -/
@[grind =]
theorem isOuterCommutator_iff {V : Variety} :
    V.IsOuterCommutator ↔ ∀ w ∈ V.laws, FreeGroup.IsOuterCommutator w.2 :=
  isOuterCommutator_def V

/-- The variety `PaperLib.Group.Variety.top` of all groups is an outer commutator variety. -/
instance instIsOuterCommutatorTop : Variety.top.IsOuterCommutator :=
  ⟨fun _ hw ↦ by
    rw [top_def] at hw
    exact False.elim hw⟩

/-- The trivial variety `PaperLib.Group.Variety.bot` is an outer commutator variety. -/
instance instIsOuterCommutatorBot : Variety.bot.IsOuterCommutator :=
  ⟨by
    rw [bot_def, Set.forall_mem_singleton]
    exact FreeGroup.IsOuterCommutator.var⟩

/-- The variety `PaperLib.Group.Variety.abelian` of abelian groups is an outer commutator variety.
-/
instance instIsOuterCommutatorAbelian : Variety.abelian.IsOuterCommutator :=
  ⟨by
    rw [abelian_def, Set.forall_mem_singleton]
    exact FreeGroup.isOuterCommutator_commutatorWord⟩

/-- For every `c : ℕ`, the nilpotent variety `PaperLib.Group.Variety.nilpotent c` is an outer
commutator variety. -/
instance instIsOuterCommutatorNilpotent (c : ℕ) : (Variety.nilpotent c).IsOuterCommutator :=
  ⟨by
    rw [nilpotent_def, Set.forall_mem_singleton]
    exact FreeGroup.isOuterCommutator_nilpotentWord c⟩

/-- For every `d : ℕ`, the solvable variety `PaperLib.Group.Variety.solvable d` is an outer
commutator variety. -/
instance instIsOuterCommutatorSolvable (d : ℕ) : (Variety.solvable d).IsOuterCommutator :=
  ⟨by
    rw [solvable_def, Set.forall_mem_singleton]
    exact FreeGroup.isOuterCommutator_solvableWord d⟩

/-- The Burnside variety `PaperLib.Group.Variety.exponent 2` of groups of exponent dividing `2` is
not an outer commutator variety. -/
theorem not_isOuterCommutator_exponent_two : ¬ (Variety.exponent 2).IsOuterCommutator := by
  rw [isOuterCommutator_iff, exponent_def, Set.forall_mem_singleton]
  exact FreeGroup.not_isOuterCommutator_exponentWord_two

end Group.Variety

end PaperLib
