module

public import PaperLib.GroupTheory.Coxeter.Universal
public import Mathlib.GroupTheory.Rank

import Mathlib.Algebra.Group.Conj
import Mathlib.Data.List.Chain
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FreeGroup.Rank

/-!
# Universal Coxeter Involution Words, Parity Kernel, and Torsion Classification

Word-combinatorial and structural theory of universal Coxeter groups `W_I = *_{i ∈ I} (ℤ/2ℤ)`:

1. `UniversalCoxeterWord I`: adjacent-distinct reduced words with universal property `lift` and
   canonical isomorphisms `alternatingWord_reducedNormalForm_equiv` and
   `universalCoxeterNormalFormEquiv`.
2. Exact parity homomorphism `parityHom` and index-`2` kernel
   `parityKer I ≃* FreeGroup {i : I // i ≠ i₀}` (`rank = |I| - 1` for finite `I`).
3. Finite-order classification `universalCoxeter_torsionConjugateGenerator`: order `2`, unique
   simple conjugacy class, odd-palindrome normal form, and cyclic centralizer `Subgroup.zpowers w`.

## Main declarations

- `GroupTheory.InvolutionCoxeterTree.UniversalCoxeterWord`
- `GroupTheory.InvolutionCoxeterTree.alternatingWord_reducedNormalForm_equiv`
- `GroupTheory.InvolutionCoxeterTree.universalCoxeterNormalFormEquiv`
- `GroupTheory.InvolutionCoxeterTree.UniversalCoxeterWord.parityKerFreeGroupEquiv`
- `GroupTheory.InvolutionCoxeterTree.universalCoxeter_torsionConjugateGenerator`

## Formalization notes

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
for arbitrary index types `I : Type u`. Right-angled Coxeter quotients and Tits deletion/exchange
live in sibling module `RightAngledTrace`.
-/

public section

namespace GroupTheory.InvolutionCoxeterTree
universe u v
private lemma zmod2_eq_one_or_gen (z : Multiplicative (ZMod 2)) :
    z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) z.toAdd with h | h
  · exact Or.inl (Multiplicative.toAdd.injective h)
  · exact Or.inr (Multiplicative.toAdd.injective h)

private lemma ofAdd_one_zmod2_ne_one : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := fun h ↦ by
  have : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h; revert this; decide

private lemma ofAdd_one_mul_self :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
  rw [← ofAdd_add]; decide

/-! ### 1. Adjacent-Distinct Reduced Words and Universal Coxeter Group Structure -/
/-- Adjacent-distinct (stutter-free) reduced words over an alphabet `I : Type u`, equipped with
adjacent-pair cancellation multiplication and reversal inversion. -/
structure UniversalCoxeterWord (I : Type u) where
  /-- Underlying adjacent-distinct list of generator letters. -/
  toList : List I
  /-- Stutter-free invariant: consecutive letters in `toList` are distinct. -/
  isChain : toList.IsChain (· ≠ ·)

namespace UniversalCoxeterWord
section Basic
variable {I : Type u}
/-- Extensionality on `UniversalCoxeterWord`: equal underlying lists imply equal words. -/
@[ext] theorem ext {u w : UniversalCoxeterWord I} (h : u.toList = w.toList) : u = w := by
  cases u; cases w; simp only [mk.injEq]; exact h

/-- Injectivity of `UniversalCoxeterWord.toList`. -/
theorem toList_injective : Function.Injective (UniversalCoxeterWord.toList (I := I)) :=
  fun _ _ h ↦ ext h

/-- Word length of a reduced word in `UniversalCoxeterWord I`. -/
@[expose] def length (w : UniversalCoxeterWord I) : ℕ := w.toList.length

/-- Definitional equation for `UniversalCoxeterWord.length`. -/
theorem length_def (w : UniversalCoxeterWord I) : w.length = w.toList.length := rfl

private lemma coxeterReduce_congr_dec {α : Type u} (d₁ d₂ : DecidableEq α) (ω : List α) :
    @List.coxeterReduce α d₁ ω = @List.coxeterReduce α d₂ ω := by
  induction ω with
  | nil => rfl
  | cons a l ih =>
    rw [@List.coxeterReduce_cons α d₁, @List.coxeterReduce_cons α d₂, ih]
    cases @List.coxeterReduce α d₂ l with
    | nil => rfl
    | cons b tl => dsimp only; by_cases hab : a = b <;> simp [hab]

private lemma coxeterReduce_append_reverse_self [DecidableEq I] (ω : List I) :
    (ω.reverse ++ ω).coxeterReduce = [] := by
  induction ω with
  | nil => rfl
  | cons a tl ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append,
      ← List.coxeterReduce_append_coxeterReduce_right tl.reverse (a :: a :: tl),
      List.coxeterReduce_cons_cons_self a tl, List.coxeterReduce_append_coxeterReduce_right, ih]

/-- Group structure on `UniversalCoxeterWord I` with multiplication by Coxeter reduction and
inverse by reversal. -/
noncomputable instance instGroup : Group (UniversalCoxeterWord I) where
  mul u w := ⟨@List.coxeterReduce I (Classical.decEq I) (u.toList ++ w.toList),
    @List.isChain_ne_coxeterReduce I (Classical.decEq I) _⟩
  one := ⟨[], List.isChain_nil⟩
  inv u := ⟨u.toList.reverse, List.isChain_reverse.mpr (u.isChain.imp fun _ _ h ↦ h.symm)⟩
  mul_assoc a b c := by
    let _ := Classical.decEq I; apply ext
    exact (List.coxeterReduce_append_coxeterReduce_left _ _).trans
      ((congrArg List.coxeterReduce (List.append_assoc _ _ _)).trans
        (List.coxeterReduce_append_coxeterReduce_right _ _).symm)
  one_mul a := by
    let _ := Classical.decEq I; exact ext (List.coxeterReduce_eq_self_of_isChain_ne a.isChain)
  mul_one a := by
    let _ := Classical.decEq I; apply ext
    change (a.toList ++ []).coxeterReduce = a.toList
    rw [List.append_nil]; exact List.coxeterReduce_eq_self_of_isChain_ne a.isChain
  inv_mul_cancel a := by
    let _ := Classical.decEq I; exact ext (coxeterReduce_append_reverse_self a.toList)

/-- The identity word has empty underlying list. -/
@[simp, grind =] theorem toList_one : (1 : UniversalCoxeterWord I).toList = [] := rfl

/-- The identity word has length `0`. -/
@[simp, grind =] theorem length_one : (1 : UniversalCoxeterWord I).length = 0 := rfl

/-- A reduced involution word has length `0` if and only if it is the identity. -/
@[simp, grind =] theorem length_eq_zero_iff {w : UniversalCoxeterWord I} :
    w.length = 0 ↔ w = 1 := by
  rw [length_def, List.length_eq_zero_iff, ← toList_one, toList_injective.eq_iff]

/-- Inversion reverses the underlying reduced list. -/
@[simp, grind =] theorem toList_inv (w : UniversalCoxeterWord I) :
    w⁻¹.toList = w.toList.reverse := rfl

/-- Inversion preserves reduced word length. -/
@[simp, grind =] theorem length_inv (w : UniversalCoxeterWord I) : w⁻¹.length = w.length := by
  simp [length_def]

/-- The underlying list of a product is the Coxeter reduction of the concatenation. -/
@[simp, grind =] theorem toList_mul [DecidableEq I] (u w : UniversalCoxeterWord I) :
    (u * w).toList = (u.toList ++ w.toList).coxeterReduce :=
  coxeterReduce_congr_dec (Classical.decEq I) _ _

/-- Canonical involution generator `s_i` of `UniversalCoxeterWord I`. -/
@[expose] def of (i : I) : UniversalCoxeterWord I := ⟨[i], List.isChain_singleton i⟩

/-- The underlying list of generator `of i` is `[i]`. -/
@[simp, grind =] theorem toList_of (i : I) : (of i).toList = [i] := rfl

/-- Every generator `of i` has reduced length `1`. -/
@[simp, grind =] theorem length_of (i : I) : (of i).length = 1 := rfl

/-- Every generator `of i` is distinct from `1`. -/
@[simp] theorem of_ne_one (i : I) : of i ≠ 1 := fun h ↦ by simpa using congrArg toList h

/-- The generator map `of : I → UniversalCoxeterWord I` is injective. -/
theorem of_injective : Function.Injective (of (I := I)) :=
  fun _ _ h ↦ by simpa using congrArg toList h

/-- Generator embedding `of` is injective as an equivalence. -/
@[simp] theorem of_inj {i j : I} : of i = of j ↔ i = j := of_injective.eq_iff

/-- Every generator `of i` squares to `1`. -/
@[simp, grind =] theorem of_mul_self (i : I) : of i * of i = 1 := by
  let _ := Classical.decEq I; apply ext
  rw [toList_mul, toList_of, toList_one]; exact List.coxeterReduce_cons_cons_self i []

/-- Every generator `of i` satisfies `of i ^ 2 = 1`. -/
@[simp, grind =] theorem of_sq (i : I) : of i ^ 2 = 1 := by rw [sq, of_mul_self]

/-- Every generator `of i` is self-inverse. -/
@[simp, grind =] theorem inv_of (i : I) : (of i)⁻¹ = of i :=
  inv_eq_of_mul_eq_one_left (of_mul_self i)

/-- Every reduced word equals the product of generators along its `toList`. -/
theorem prod_map_of_toList (w : UniversalCoxeterWord I) : (w.toList.map of).prod = w := by
  let _ := Classical.decEq I; rcases w with ⟨ω, hω⟩; induction ω with
  | nil => rfl
  | cons a tl ih =>
    have hmul : (⟨a :: tl, hω⟩ : UniversalCoxeterWord I) = of a * ⟨tl, hω.tail⟩ := by
      apply ext; rw [toList_mul, toList_of, List.singleton_append]
      exact (List.coxeterReduce_eq_self_of_isChain_ne hω).symm
    rw [List.map_cons, List.prod_cons, ih hω.tail, hmul]

/-- Computable reduction from `List I` into `UniversalCoxeterWord I`. -/
@[expose] def ofList [DecidableEq I] (ω : List I) : UniversalCoxeterWord I :=
  ⟨ω.coxeterReduce, List.isChain_ne_coxeterReduce ω⟩

/-- The underlying list of `ofList ω` is `ω.coxeterReduce`. -/
@[simp, grind =] theorem toList_ofList [DecidableEq I] (ω : List I) :
    (ofList ω).toList = ω.coxeterReduce := rfl

/-- Evaluating `ofList` on `w.toList` recovers `w`. -/
@[simp, grind =] theorem ofList_toList [DecidableEq I] (w : UniversalCoxeterWord I) :
    ofList w.toList = w := ext (List.coxeterReduce_eq_self_of_isChain_ne w.isChain)

/-- Evaluating `ofList` on the empty list gives `1`. -/
@[simp, grind =] theorem ofList_nil [DecidableEq I] : ofList ([] : List I) = 1 := rfl

/-- Evaluating `ofList` on a singleton list `[i]` gives `of i`. -/
@[simp, grind =] theorem ofList_singleton [DecidableEq I] (i : I) : ofList [i] = of i := rfl

/-- Evaluating `ofList` on `a :: ω` multiplies `of a` on the left. -/
@[simp, grind =] theorem ofList_cons [DecidableEq I] (a : I) (ω : List I) :
    ofList (a :: ω) = of a * ofList ω := by
  apply ext; rw [toList_mul, toList_of, toList_ofList, toList_ofList, List.singleton_append]
  exact (List.coxeterReduce_append_coxeterReduce_right [a] ω).symm

/-- `ofList` sends list concatenation to multiplication in `UniversalCoxeterWord I`. -/
@[simp, grind =] theorem ofList_append [DecidableEq I] (ω₁ ω₂ : List I) :
    ofList (ω₁ ++ ω₂) = ofList ω₁ * ofList ω₂ := by
  apply ext; rw [toList_mul, toList_ofList, toList_ofList, toList_ofList]
  exact (List.coxeterReduce_append_coxeterReduce ω₁ ω₂).symm

/-- Subadditivity of reduced word length under multiplication. -/
theorem length_mul_le (u w : UniversalCoxeterWord I) : (u * w).length ≤ u.length + w.length := by
  classical
  simpa [length_def, List.length_append] using List.length_coxeterReduce_le (u.toList ++ w.toList)

/-- Multiplication preserves total word length modulo `2`. -/
theorem length_mul_mod_two (u w : UniversalCoxeterWord I) :
    (u * w).length % 2 = (u.length + w.length) % 2 := by
  classical
  simp [length_def, List.length_append, List.length_coxeterReduce_mod_two]

/-- Left-multiplying by `of i` prepends `i` when `i` differs from the first letter. -/
theorem toList_of_mul_of_head?_ne {i : I} {w : UniversalCoxeterWord I}
    (h : w.toList.head? ≠ some i) : (of i * w).toList = i :: w.toList := by
  classical
  rw [toList_mul, toList_of, List.singleton_append]
  apply List.coxeterReduce_eq_self_of_isChain_ne
  cases hw : w.toList with
  | nil => exact List.isChain_singleton i
  | cons j tl =>
    exact List.isChain_cons_cons.mpr ⟨fun heq ↦ h (by simp [hw, heq]), hw ▸ w.isChain⟩

/-- Right-multiplying by `of i` appends `i` when `i` differs from the last letter. -/
theorem toList_mul_of_of_getLast?_ne {w : UniversalCoxeterWord I} {i : I}
    (h : w.toList.getLast? ≠ some i) : (w * of i).toList = w.toList ++ [i] := by
  classical
  rw [toList_mul, toList_of]
  apply List.coxeterReduce_eq_self_of_isChain_ne
  refine List.isChain_append.mpr ⟨w.isChain, List.isChain_singleton i, fun a ha b hb ↦ ?_⟩
  simp only [List.head?_cons, Option.mem_some_iff] at hb; subst hb
  exact fun hab ↦ h (by simpa [hab] using ha)

/-- Right-multiplying by `of i` drops the last letter when it equals `i`. -/
theorem toList_mul_of_of_getLast?_eq {w : UniversalCoxeterWord I} {i : I}
    (h : w.toList.getLast? = some i) : (w * of i).toList = w.toList.dropLast := by
  classical
  have hne : w.toList ≠ [] := by intro hn; simp [hn] at h
  have hlast : w.toList.getLast hne = i :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans h)
  have hdl : w.toList.dropLast ++ [i] = w.toList := hlast ▸ List.dropLast_append_getLast hne
  have hchain : w.toList.dropLast.IsChain (· ≠ ·) :=
    (List.isChain_append.mp (hdl.symm ▸ w.isChain)).1
  rw [toList_mul, toList_of]
  conv_lhs => rw [← hdl, List.append_assoc]
  change (w.toList.dropLast ++ [i, i]).coxeterReduce = w.toList.dropLast
  rw [← List.coxeterReduce_append_coxeterReduce_right w.toList.dropLast [i, i],
    List.coxeterReduce_cons_cons_self i [], List.coxeterReduce_nil, List.append_nil,
    List.coxeterReduce_eq_self_of_isChain_ne hchain]

/-- Multiplying two adjacent-distinct words whose concatenation stays adjacent-distinct
concatenates their lists. -/
theorem prod_append_of_isChain_ne {ω₁ ω₂ : List I} (h : (ω₁ ++ ω₂).IsChain (· ≠ ·)) :
    ∀ h₁ h₂, (⟨ω₁, h₁⟩ : UniversalCoxeterWord I) * ⟨ω₂, h₂⟩ = ⟨ω₁ ++ ω₂, h⟩ := fun _ _ ↦ by
  classical
  apply ext; rw [toList_mul]; exact List.coxeterReduce_eq_self_of_isChain_ne h

private lemma prod_map_coxeterReduce {G : Type*} [Monoid G] [DecidableEq I] (f : I → G)
    (hf : ∀ i : I, f i * f i = 1) (ω : List I) :
    (ω.coxeterReduce.map f).prod = (ω.map f).prod := by
  induction ω with
  | nil => rfl
  | cons a l ih =>
    rw [List.coxeterReduce_cons, List.map_cons, List.prod_cons, ← ih]
    cases l.coxeterReduce with
    | nil => simp
    | cons b tl =>
      dsimp only; split_ifs with hab
      · subst hab; simp only [List.map_cons, List.prod_cons, ← mul_assoc, hf a, one_mul]
      · simp

/-- Universal property of `UniversalCoxeterWord I`: any map `f : I → G` with `f i * f i = 1` lifts
uniquely to `UniversalCoxeterWord I →* G`. -/
def lift {G : Type*} [Monoid G] (f : I → G) (hf : ∀ i : I, f i * f i = 1) :
    UniversalCoxeterWord I →* G where
  toFun w := (w.toList.map f).prod
  map_one' := by simp
  map_mul' u w := by
    classical
    rw [toList_mul, prod_map_coxeterReduce f hf, List.map_append, List.prod_append]

/-- Formula evaluating `UniversalCoxeterWord.lift f hf` on a reduced word. -/
theorem lift_apply {G : Type*} [Monoid G] (f : I → G)
    (hf : ∀ i : I, f i * f i = 1) (w : UniversalCoxeterWord I) :
    lift f hf w = (w.toList.map f).prod := by rfl

/-- `UniversalCoxeterWord.lift f hf` sends generator `of i` to `f i`. -/
@[simp, grind =] theorem lift_of {G : Type*} [Monoid G] (f : I → G)
    (hf : ∀ i : I, f i * f i = 1) (i : I) : lift f hf (of i) = f i := by
  simp [lift_apply]

/-- Two homomorphisms out of `UniversalCoxeterWord I` agree iff they agree on all generators
`of i`. -/
theorem hom_ext {G : Type*} [Monoid G] {φ ψ : UniversalCoxeterWord I →* G}
    (h : ∀ i : I, φ (of i) = ψ (of i)) : φ = ψ := by
  ext w; rw [← w.prod_map_of_toList]; simp only [map_list_prod, List.map_map, Function.comp_def]
  congr 1; exact List.map_congr_left fun i _ ↦ h i

/-- Bijection between involutive generator families `I → G` and `UniversalCoxeterWord I →* G`. -/
def liftEquiv (G : Type*) [Monoid G] :
    {f : I → G // ∀ i : I, f i * f i = 1} ≃ (UniversalCoxeterWord I →* G) where
  toFun f := lift f.1 f.2
  invFun φ := ⟨fun i ↦ φ (of i), fun i ↦ by rw [← map_mul, of_mul_self, map_one]⟩
  left_inv f := Subtype.ext <| funext fun i ↦ lift_of f.1 f.2 i
  right_inv φ := hom_ext fun i ↦ lift_of _ _ i

/-- Forward evaluation of `UniversalCoxeterWord.liftEquiv`. -/
@[simp, grind =] theorem liftEquiv_apply {G : Type*} [Monoid G]
    (f : {f : I → G // ∀ i : I, f i * f i = 1}) : liftEquiv G f = lift f.1 f.2 := by rfl

/-- Inverse evaluation of `UniversalCoxeterWord.liftEquiv` on a generator `of i`. -/
@[simp, grind =] theorem liftEquiv_symm_apply {G : Type*} [Monoid G]
    (φ : UniversalCoxeterWord I →* G) (i : I) : ((liftEquiv G).symm φ).1 i = φ (of i) := by rfl
end Basic
end UniversalCoxeterWord

section NormalFormEquivs
open UniversalCoxeterWord
/-- Canonical involution generator `s_i` of `Monoid.CoprodI` over `Multiplicative (ZMod 2)`. -/
@[expose] def involutionGen {I : Type u} (i : I) :
    Monoid.CoprodI (fun _ : I ↦ Multiplicative (ZMod 2)) :=
  Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod 2))

/-- Every canonical coproduct generator `involutionGen i` satisfies `s_i * s_i = 1`. -/
@[simp, grind =] theorem involutionGen_sq {I : Type u} (i : I) :
    involutionGen i * involutionGen i = 1 := by
  rw [involutionGen, ← map_mul, ofAdd_one_mul_self, map_one]

/-- Every canonical coproduct generator `involutionGen i` is nontrivial. -/
@[simp] theorem involutionGen_ne_one {I : Type u} (i : I) : involutionGen i ≠ 1 := fun h ↦
  ofAdd_one_zmod2_ne_one (Monoid.CoprodI.of_injective i (h.trans (map_one _).symm))

private noncomputable def zmod2ToWordHom {G : Type*} [Monoid G] (g : G) (hg : g * g = 1) :
    Multiplicative (ZMod 2) →* G where
  toFun x := if x = 1 then 1 else g
  map_one' := by simp
  map_mul' x y := by
    rcases zmod2_eq_one_or_gen x with rfl | rfl <;> rcases zmod2_eq_one_or_gen y with rfl | rfl
    · simp
    · simp
    · simp
    · simp [ofAdd_one_mul_self, hg]

/-- Canonical group isomorphism identifying `UniversalCoxeterWord I` with
`Monoid.CoprodI (fun _ : I ↦ Multiplicative (ZMod 2))`. -/
@[nolint defsWithUnderscore]
noncomputable def alternatingWord_reducedNormalForm_equiv (I : Type u) :
    UniversalCoxeterWord I ≃* Monoid.CoprodI (fun _ : I ↦ Multiplicative (ZMod 2)) :=
  let fwd := UniversalCoxeterWord.lift involutionGen involutionGen_sq
  let bwd := Monoid.CoprodI.lift fun i ↦ zmod2ToWordHom (UniversalCoxeterWord.of i) (of_mul_self i)
  MonoidHom.toMulEquiv fwd bwd
    (UniversalCoxeterWord.hom_ext fun i ↦ by simp [fwd, bwd, involutionGen, zmod2ToWordHom])
    (Monoid.CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ by
      rcases zmod2_eq_one_or_gen x with rfl | rfl
      · simp [fwd, bwd]
      · simp [fwd, bwd, zmod2ToWordHom, involutionGen])

/-- `alternatingWord_reducedNormalForm_equiv` sends `of i` to `involutionGen i`. -/
@[simp, grind =] theorem alternatingWord_reducedNormalForm_equiv_of {I : Type u} (i : I) :
    alternatingWord_reducedNormalForm_equiv I (UniversalCoxeterWord.of i) = involutionGen i := by
  change UniversalCoxeterWord.lift involutionGen involutionGen_sq (UniversalCoxeterWord.of i) = _
  exact UniversalCoxeterWord.lift_of _ _ i

/-- Definitional unfolding of `alternatingWord_reducedNormalForm_equiv` on generators. -/
theorem alternatingWord_reducedNormalForm_equiv_def (I : Type u) :
    (alternatingWord_reducedNormalForm_equiv I : UniversalCoxeterWord I →*
        Monoid.CoprodI (fun _ : I ↦ Multiplicative (ZMod 2))) =
      UniversalCoxeterWord.lift involutionGen involutionGen_sq :=
  UniversalCoxeterWord.hom_ext fun i ↦ by simp

/-- The inverse of `alternatingWord_reducedNormalForm_equiv` sends `involutionGen i` to `of i`. -/
@[simp, grind =] theorem alternatingWord_reducedNormalForm_equiv_symm_involutionGen {I : Type u}
    (i : I) : (alternatingWord_reducedNormalForm_equiv I).symm (involutionGen i) =
      UniversalCoxeterWord.of i :=
  (alternatingWord_reducedNormalForm_equiv I).symm_apply_eq.mpr
    (alternatingWord_reducedNormalForm_equiv_of i).symm

private lemma isChain_map_sigma {I : Type u} {ω : List I} (h : ω.IsChain (· ≠ ·)) :
    (ω.map fun i ↦ (⟨i, Multiplicative.ofAdd (1 : ZMod 2)⟩ :
      Σ _ : I, Multiplicative (ZMod 2))).IsChain (fun a b ↦ a.1 ≠ b.1) := by
  induction ω with
  | nil => exact List.isChain_nil
  | cons a tl ih =>
    cases tl with
    | nil => exact List.isChain_singleton _
    | cons b bs =>
      obtain ⟨hab, htl⟩ := List.isChain_cons_cons.mp h
      exact List.isChain_cons_cons.mpr ⟨hab, ih htl⟩

private def toCoprodIWord {I : Type u} (w : UniversalCoxeterWord I) :
    Monoid.CoprodI.Word (fun _ : I ↦ Multiplicative (ZMod 2)) where
  toList := w.toList.map fun i ↦ ⟨i, Multiplicative.ofAdd 1⟩
  ne_one := by
    rintro ⟨i, x⟩ hx; obtain ⟨j, _, h⟩ := List.mem_map.mp hx; cases h; exact ofAdd_one_zmod2_ne_one
  chain_ne := isChain_map_sigma w.isChain

/-- The coproduct normal-form list matches `w.toList` letter by letter. -/
@[simp] theorem coprodIWord_equiv_alternatingWord_toList {I : Type u} [DecidableEq I]
    (w : UniversalCoxeterWord I) :
    (Monoid.CoprodI.Word.equiv (alternatingWord_reducedNormalForm_equiv I w)).toList =
      w.toList.map fun i ↦ ⟨i, Multiplicative.ofAdd (1 : ZMod 2)⟩ := by
  have hprod : (toCoprodIWord w).prod = alternatingWord_reducedNormalForm_equiv I w := by
    have h1 : (toCoprodIWord w).prod = (w.toList.map involutionGen).prod := by
      simp only [Monoid.CoprodI.Word.prod, toCoprodIWord, List.map_map, Function.comp_def]
      rfl
    rw [h1]
    exact (congrFun (congrArg DFunLike.coe (alternatingWord_reducedNormalForm_equiv_def I)) w).symm
  rw [← hprod, show (toCoprodIWord w).prod =
    Monoid.CoprodI.Word.equiv.symm (toCoprodIWord w) from rfl,
    Monoid.CoprodI.Word.equiv.apply_symm_apply]; rfl

/-- Reduced length equals the coproduct normal-form length. -/
theorem length_eq_wordLen_alternatingWord {I : Type u} [DecidableEq I]
    (w : UniversalCoxeterWord I) :
    w.length =
      (Monoid.CoprodI.Word.equiv (alternatingWord_reducedNormalForm_equiv I w)).toList.length := by
  simp [UniversalCoxeterWord.length_def]

/-- Canonical group isomorphism `W ≃* UniversalCoxeterWord I` for any universal Coxeter system
`cs : CoxeterSystem M W` (`hM : M.IsUniversal`). -/
noncomputable def universalCoxeterNormalFormEquiv {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W) (hM : M.IsUniversal) :
    W ≃* UniversalCoxeterWord I :=
  (cs.universalCoprodIEquiv hM).trans (alternatingWord_reducedNormalForm_equiv I).symm

/-- `universalCoxeterNormalFormEquiv` sends simple reflections `cs.simple i` to `of i`. -/
@[simp, grind =] theorem universalCoxeterNormalFormEquiv_simple {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W) (hM : M.IsUniversal) (i : I) :
    universalCoxeterNormalFormEquiv cs hM (cs.simple i) = UniversalCoxeterWord.of i := by
  rw [universalCoxeterNormalFormEquiv, MulEquiv.trans_apply, cs.universalCoprodIEquiv_simple hM i]
  exact alternatingWord_reducedNormalForm_equiv_symm_involutionGen i

/-- `universalCoxeterNormalFormEquiv` matches `cs.universalWord hM w`. -/
@[simp, grind =] theorem toList_universalCoxeterNormalFormEquiv {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W) (hM : M.IsUniversal) (w : W) :
    (universalCoxeterNormalFormEquiv cs hM w).toList = cs.universalWord hM w := by
  let e := universalCoxeterNormalFormEquiv cs hM
  have hprod : cs.wordProd (e w).toList = w := by
    have hmap : ∀ u : UniversalCoxeterWord I, cs.wordProd u.toList = e.symm u := fun u ↦ by
      conv_rhs => rw [← u.prod_map_of_toList]
      rw [map_list_prod]
      have hsymm : ∀ i : I, e.symm (UniversalCoxeterWord.of i) = cs.simple i := fun i ↦
        e.symm_apply_eq.mpr (universalCoxeterNormalFormEquiv_simple cs hM i).symm
      simp [CoxeterSystem.wordProd, List.map_map, Function.comp_def, hsymm]
    simpa [e] using hmap (e w)
  exact cs.eq_universalWord_of_isReduced hM
    ((cs.isReduced_iff_isChain_ne hM).mpr (e w).isChain) hprod

/-- `universalCoxeterNormalFormEquiv` preserves Coxeter word length. -/
@[simp, grind =] theorem length_universalCoxeterNormalFormEquiv {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W) (hM : M.IsUniversal) (w : W) :
    (universalCoxeterNormalFormEquiv cs hM w).length = cs.length w := by
  rw [UniversalCoxeterWord.length_def, toList_universalCoxeterNormalFormEquiv,
    cs.length_universalWord hM]
end NormalFormEquivs

/-! ### 2. Word-Length Parity Homomorphism and Free-Group Kernel `F_{|I|-1}` -/

namespace UniversalCoxeterWord
section Parity
/-- Subset generator-count parity homomorphism
`UniversalCoxeterWord I →* Multiplicative (ZMod 2)`. -/
noncomputable def subsetParityHom {I : Type u} (S : Set I) :
    UniversalCoxeterWord I →* Multiplicative (ZMod 2) := by
  classical
  exact lift (fun i ↦ if i ∈ S then Multiplicative.ofAdd (1 : ZMod 2) else 1) fun i ↦ by
    by_cases hi : i ∈ S <;> simp [hi, ofAdd_one_mul_self]

/-- Evaluation of `subsetParityHom S` on a generator `of i`. -/
@[simp, grind =] theorem subsetParityHom_of {I : Type u} (S : Set I) (i : I) [Decidable (i ∈ S)] :
    subsetParityHom S (of i) = if i ∈ S then Multiplicative.ofAdd (1 : ZMod 2) else 1 := by
  classical
  simp only [subsetParityHom, lift_of]; by_cases hi : i ∈ S <;> simp [hi]

/-- Exact word-length parity homomorphism `UniversalCoxeterWord I →* Multiplicative (ZMod 2)`. -/
def parityHom (I : Type u) : UniversalCoxeterWord I →* Multiplicative (ZMod 2) :=
  lift (fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)) fun _ ↦ by rw [← ofAdd_add]; decide

/-- Definitional unfolding of `parityHom I`. -/
theorem parityHom_def (I : Type u) :
    parityHom I = lift (fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2))
      fun _ ↦ by rw [← ofAdd_add]; decide := by rfl

/-- Every generator `of i` has odd parity under `parityHom I`. -/
@[simp, grind =] theorem parityHom_of {I : Type u} (i : I) :
    parityHom I (of i) = Multiplicative.ofAdd (1 : ZMod 2) := lift_of _ _ i

private lemma zmod2_natCast_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ by
      have h2 : (2 : ZMod 2) = 0 := by decide
      push_cast; rw [← two_mul, h2, zero_mul]⟩
  · exact ⟨fun h ↦ by
      have h2 : (2 : ZMod 2) = 0 := by decide
      push_cast at h; rw [h2, zero_mul, zero_add] at h; exact absurd h (by decide),
      fun h ↦ absurd h (by simp)⟩

/-- `parityHom I w` equals the parity of the reduced length `w.length`. -/
theorem parityHom_eq_ofAdd_length {I : Type u} (w : UniversalCoxeterWord I) :
    parityHom I w = Multiplicative.ofAdd ((w.length : ℕ) : ZMod 2) := by
  rcases w with ⟨ω, hω⟩; induction ω with
  | nil => change parityHom I 1 = Multiplicative.ofAdd ((0 : ℕ) : ZMod 2); rw [map_one]; rfl
  | cons a tl ih =>
    have hsplit : (⟨a :: tl, hω⟩ : UniversalCoxeterWord I) = of a * ⟨tl, hω.tail⟩ :=
      (prod_append_of_isChain_ne (ω₁ := [a]) (ω₂ := tl) hω (List.isChain_singleton a) hω.tail).symm
    conv_lhs => rw [hsplit]
    rw [map_mul, parityHom_of, ih hω.tail, ← ofAdd_add, length_def, length_def, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_comm]

/-- Kernel subgroup of even-length reduced words in `UniversalCoxeterWord I`. -/
noncomputable def parityKer (I : Type u) : Subgroup (UniversalCoxeterWord I) := (parityHom I).ker

/-- Definitional unfolding of `parityKer I` as `(parityHom I).ker`. -/
theorem parityKer_def (I : Type u) : parityKer I = (parityHom I).ker := by rfl

/-- A reduced word lies in `parityKer I` if and only if its length is even. -/
@[simp, grind =] theorem mem_parityKer_iff_even_length {I : Type u} {w : UniversalCoxeterWord I} :
    w ∈ parityKer I ↔ Even w.length := by
  change parityHom I w = 1 ↔ Even w.length
  rw [parityHom_eq_ofAdd_length, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
    zmod2_natCast_eq_zero_iff]

/-- `parityHom I` is surjective whenever `I` is nonempty. -/
theorem parityHom_surjective_of_nonempty {I : Type u} (hI : Nonempty I) :
    Function.Surjective (parityHom I) := by
  obtain ⟨i₀⟩ := hI; intro y
  rcases zmod2_eq_one_or_gen y with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨of i₀, parityHom_of i₀⟩

/-- For nonempty `I`, the even-length kernel `parityKer I` has index `2`. -/
theorem index_parityKer_of_nonempty {I : Type u} (hI : Nonempty I) : (parityKer I).index = 2 := by
  rw [parityKer_def, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (parityHom I)
      (parityHom_surjective_of_nonempty hI)).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

/-- For empty `I`, the parity kernel `parityKer I` is the whole trivial group. -/
theorem parityKer_eq_top_of_isEmpty {I : Type u} [IsEmpty I] : parityKer I = ⊤ :=
  eq_top_iff.mpr fun w _ ↦ mem_parityKer_iff_even_length.mpr <| match hw : w.toList with
    | [] => by simp [length_def, hw]
    | a :: _ => isEmptyElim a

/-- Canonical pair generator `of i₀ * of j` of `parityKer I`. -/
noncomputable def evenPairGen {I : Type u} (i₀ : I) (j : {i : I // i ≠ i₀}) : parityKer I :=
  ⟨of i₀ * of j.1, by
    change parityHom I (of i₀ * of j.1) = 1; rw [map_mul, parityHom_of, parityHom_of]; decide⟩

/-- Underlying word of the pair generator `evenPairGen i₀ j`. -/
@[simp, grind =] theorem coe_evenPairGen {I : Type u} (i₀ : I) (j : {i : I // i ≠ i₀}) :
    (evenPairGen i₀ j : UniversalCoxeterWord I) = of i₀ * of j.1 := by rfl

private def freePairExpand {I : Type u} (i₀ : I) : {i : I // i ≠ i₀} × Bool → List I
  | (j, true) => [i₀, j.1] | (j, false) => [j.1, i₀]

private def freeWordExpand {I : Type u} (i₀ : I) (L : List ({i : I // i ≠ i₀} × Bool)) : List I :=
  (L.map (freePairExpand i₀)).flatten

private lemma isReduced_freeWordExpand_aux {I : Type u} [DecidableEq I] (i₀ : I) :
    ∀ L : List ({i : I // i ≠ i₀} × Bool), FreeGroup.IsReduced L →
      match L with
      | [] => (freeWordExpand i₀ L).coxeterReduce = []
      | (j, true) :: _ => ∃ r : List I, (freeWordExpand i₀ L).coxeterReduce = i₀ :: j.1 :: r
      | (j, false) :: _ =>
        ∃ r : List I, (freeWordExpand i₀ L).coxeterReduce = j.1 :: r ∧ r ≠ [] := by
  intro L hL; induction L with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨j, b⟩; have ihtl := ih hL.tail
    cases tl with
    | nil =>
      cases b
      · exact ⟨[i₀], List.coxeterReduce_eq_self_of_isChain_ne
          (List.isChain_cons_cons.mpr ⟨j.2, List.isChain_singleton i₀⟩), List.cons_ne_nil _ _⟩
      · exact ⟨[], List.coxeterReduce_eq_self_of_isChain_ne
          (List.isChain_cons_cons.mpr ⟨j.2.symm, List.isChain_singleton j.1⟩)⟩
    | cons p₁ tl₁ =>
      rcases p₁ with ⟨j₁, b₁⟩
      have hne_adj : j = j₁ → b = b₁ := by
        simpa [FreeGroup.IsReduced] using (List.isChain_cons_cons.mp hL).1
      have happ : (freeWordExpand i₀ ((j, b) :: (j₁, b₁) :: tl₁)).coxeterReduce =
          ((freePairExpand i₀ (j, b)) ++
            (freeWordExpand i₀ ((j₁, b₁) :: tl₁)).coxeterReduce).coxeterReduce :=
        (List.coxeterReduce_append_coxeterReduce_right _ _).symm
      cases b <;> cases b₁
      · obtain ⟨r, hr, _⟩ := ihtl; refine ⟨i₀ :: j₁.1 :: r, ?_, List.cons_ne_nil _ _⟩
        rw [happ, hr]
        exact List.coxeterReduce_eq_self_of_isChain_ne (List.isChain_cons_cons.mpr
          ⟨j.2, List.isChain_cons_cons.mpr ⟨j₁.2.symm, hr ▸ List.isChain_ne_coxeterReduce _⟩⟩)
      · obtain ⟨r, hr⟩ := ihtl
        have hjj₁ : j.1 ≠ j₁.1 := fun h ↦ Bool.noConfusion (hne_adj (Subtype.ext h))
        refine ⟨j₁.1 :: r, ?_, List.cons_ne_nil _ _⟩; rw [happ, hr]
        have hsub : (j₁.1 :: r).IsChain (· ≠ ·) := (hr ▸ List.isChain_ne_coxeterReduce _).tail
        change ([j.1, i₀] ++ i₀ :: j₁.1 :: r).coxeterReduce = j.1 :: j₁.1 :: r
        rw [List.cons_append, List.singleton_append, List.coxeterReduce_cons,
          List.coxeterReduce_cons_cons_self, List.coxeterReduce_eq_self_of_isChain_ne hsub]
        have heq := List.coxeterReduce_eq_self_of_isChain_ne
          (List.isChain_cons_cons.mpr ⟨hjj₁, hsub⟩)
        rwa [List.coxeterReduce_cons, List.coxeterReduce_eq_self_of_isChain_ne hsub] at heq
      · obtain ⟨r, hr, _⟩ := ihtl
        have hjj₁ : j.1 ≠ j₁.1 := fun h ↦ Bool.noConfusion (hne_adj (Subtype.ext h))
        refine ⟨j₁.1 :: r, ?_⟩; rw [happ, hr]
        exact List.coxeterReduce_eq_self_of_isChain_ne (List.isChain_cons_cons.mpr
          ⟨j.2.symm, List.isChain_cons_cons.mpr ⟨hjj₁, hr ▸ List.isChain_ne_coxeterReduce _⟩⟩)
      · obtain ⟨r, hr⟩ := ihtl; refine ⟨i₀ :: j₁.1 :: r, ?_⟩; rw [happ, hr]
        exact List.coxeterReduce_eq_self_of_isChain_ne (List.isChain_cons_cons.mpr
          ⟨j.2.symm, List.isChain_cons_cons.mpr ⟨j.2, hr ▸ List.isChain_ne_coxeterReduce _⟩⟩)

/-- Explicit isomorphism identifying `UniversalCoxeterWord.parityKer I` with
`FreeGroup {i : I // i ≠ i₀}` via `j ↦ of i₀ * of j`. -/
noncomputable def parityKerFreeGroupEquiv {I : Type u} (i₀ : I) :
    parityKer I ≃* FreeGroup {i : I // i ≠ i₀} := by
  classical
  let φ : FreeGroup {i : I // i ≠ i₀} →* parityKer I := FreeGroup.lift (evenPairGen i₀)
  have hsurj : Function.Surjective φ := by
    rintro ⟨u, hu⟩
    let mk : I → FreeGroup {i : I // i ≠ i₀} := fun c ↦
      if hc : c = i₀ then 1 else FreeGroup.of ⟨c, hc⟩
    have hmk : ∀ c : I, (φ (mk c) : UniversalCoxeterWord I) = of i₀ * of c := fun c ↦ by
      by_cases hc : c = i₀
      · subst hc; simp [mk, of_mul_self]
      · simp [mk, hc, φ]
    suffices H : ∀ ω : List I, Even ω.length → ∃ x : FreeGroup {i : I // i ≠ i₀},
        (φ x : UniversalCoxeterWord I) = (ω.map of).prod by
      obtain ⟨x, hx⟩ := H u.toList (mem_parityKer_iff_even_length.mp hu)
      exact ⟨x, Subtype.ext (hx.trans u.prod_map_of_toList)⟩
    intro ω hω; induction ω using List.twoStepInduction with
    | nil => exact ⟨1, by simp⟩
    | singleton a => simp at hω
    | cons_cons a b tl ih =>
      obtain ⟨x₂, hx₂⟩ := ih (by simpa [Nat.even_add_one] using hω)
      refine ⟨(mk a)⁻¹ * mk b * x₂, ?_⟩
      simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hmk a, hmk b, mul_inv_rev,
        inv_of, hx₂, List.map_cons, List.prod_cons, mul_assoc]
      rw [← mul_assoc (of i₀), of_mul_self, one_mul]
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx; rw [MonoidHom.mem_ker] at hx; rw [Subgroup.mem_bot]; by_contra hx1
    have hL_ne : x.toWord ≠ [] := fun hnil ↦ hx1 (by rw [← FreeGroup.mk_toWord (x := x), hnil]; rfl)
    have hexp_ne : (freeWordExpand i₀ x.toWord).coxeterReduce ≠ [] := by
      have haux := isReduced_freeWordExpand_aux i₀ x.toWord FreeGroup.isReduced_toWord
      cases hL : x.toWord with
      | nil => exact absurd hL hL_ne
      | cons p tl =>
        rcases p with ⟨j, b⟩; rw [hL] at haux
        cases b
        · obtain ⟨r, hr, _⟩ := haux; rw [hr]; exact List.cons_ne_nil _ _
        · obtain ⟨r, hr⟩ := haux; rw [hr]; exact List.cons_ne_nil _ _
    have hmap : ∀ L : List ({i : I // i ≠ i₀} × Bool),
        (φ (FreeGroup.mk L) : UniversalCoxeterWord I) = ofList (freeWordExpand i₀ L) := fun L ↦ by
      induction L with
      | nil => exact congrArg Subtype.val (map_one φ)
      | cons p tl ih =>
        rcases p with ⟨j, b⟩
        have hmk : FreeGroup.mk ((j, b) :: tl) =
            (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹) * FreeGroup.mk tl := by
          cases b
          · change FreeGroup.mk ([(j, false)] ++ tl) =
              (FreeGroup.mk [(j, true)])⁻¹ * FreeGroup.mk tl
            rw [← FreeGroup.mul_mk, FreeGroup.inv_mk]; rfl
          · change FreeGroup.mk ([(j, true)] ++ tl) = FreeGroup.mk [(j, true)] * FreeGroup.mk tl
            rw [← FreeGroup.mul_mk]
        rw [hmk, map_mul, Subgroup.coe_mul, ih]
        have hpair : (φ (if b then FreeGroup.of j else (FreeGroup.of j)⁻¹) :
              UniversalCoxeterWord I) = ofList (freePairExpand i₀ (j, b)) := by
          cases b <;> simp [φ, freePairExpand]
        rw [hpair]; apply ext
        rw [toList_mul, toList_ofList, toList_ofList, toList_ofList,
          List.coxeterReduce_append_coxeterReduce]; rfl
    have hmk_x := hmap x.toWord
    rw [FreeGroup.mk_toWord, congrArg Subtype.val hx] at hmk_x
    exact hexp_ne (congrArg toList hmk_x.symm)
  exact (MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- The inverse of `parityKerFreeGroupEquiv i₀` sends `FreeGroup.of j` to `evenPairGen i₀ j`. -/
@[simp, grind =] theorem parityKerFreeGroupEquiv_symm_of {I : Type u} (i₀ : I)
    (j : {i : I // i ≠ i₀}) :
    (parityKerFreeGroupEquiv i₀).symm (FreeGroup.of j) = evenPairGen i₀ j := by
  classical
  change FreeGroup.lift (evenPairGen i₀) (FreeGroup.of j) = evenPairGen i₀ j
  exact FreeGroup.lift_apply_of

/-- For `I = Fin (n + 1)`, `parityKer` is isomorphic to `FreeGroup (Fin n)`. -/
theorem parityKer_fin_succ_mulEquiv_freeGroup (n : ℕ) :
    Nonempty (parityKer (Fin (n + 1)) ≃* FreeGroup (Fin n)) := by
  let eIdx : {i : Fin (n + 1) // i ≠ 0} ≃ Fin n :=
    { toFun := fun i ↦ i.1.pred i.2, invFun := fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩,
      left_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2),
      right_inv := fun k ↦ Fin.pred_succ k }
  exact ⟨(parityKerFreeGroupEquiv (0 : Fin (n + 1))).trans (FreeGroup.freeGroupCongr eIdx)⟩

/-- For `I = Fin (n + 1)`, `parityKer` is finitely generated of group rank `n`. -/
theorem rank_parityKer_fin_succ (n : ℕ) :
    ∃ hFG : Group.FG (parityKer (Fin (n + 1))), @Group.rank _ _ hFG = n := by
  obtain ⟨iso⟩ := parityKer_fin_succ_mulEquiv_freeGroup n
  let b : FreeGroupBasis (Fin n) (parityKer (Fin (n + 1))) := FreeGroupBasis.ofRepr iso
  have hFG : Group.FG (parityKer (Fin (n + 1))) := b.fg_iff_finite.mpr inferInstance
  exact ⟨hFG, by rw [@FreeGroupBasis.rank_eq_nat_card _ _ _ b hFG, Nat.card_fin]⟩
end Parity
end UniversalCoxeterWord

/-! ### 3. Cyclically Reduced Words, Torsion Classification, and Reflection Centralizers -/

namespace UniversalCoxeterWord
section TorsionAndCentralizers
variable {I : Type u}
/-- A word `w : UniversalCoxeterWord I` is *cyclically reduced* if every cyclic rotation of
`w.toList` remains stutter-free (`IsChain (· ≠ ·)`). -/
def IsCyclicallyReduced (w : UniversalCoxeterWord I) : Prop :=
  ∀ t : ℕ, (w.toList.rotate t).IsChain (· ≠ ·)

/-- Definitional unfolding of `IsCyclicallyReduced`. -/
theorem isCyclicallyReduced_def (w : UniversalCoxeterWord I) :
    w.IsCyclicallyReduced = ∀ t : ℕ, (w.toList.rotate t).IsChain (· ≠ ·) := by rfl

/-- Characterization of cyclic reduction via head/last distinctness for length `≥ 2`. -/
@[simp, grind =] theorem isCyclicallyReduced_iff {w : UniversalCoxeterWord I} :
    w.IsCyclicallyReduced ↔ ∀ t : ℕ, (w.toList.rotate t).IsChain (· ≠ ·) := Iff.rfl

/-- The identity word `1` is cyclically reduced. -/
theorem isCyclicallyReduced_one : (1 : UniversalCoxeterWord I).IsCyclicallyReduced :=
  fun _ ↦ by simp

/-- Every single generator `of i` is cyclically reduced. -/
theorem isCyclicallyReduced_of (i : I) : (of i).IsCyclicallyReduced := fun _ ↦ by simp

/-- A cyclically reduced word of length `≥ 2` has distinct first and last letters. -/
theorem head_ne_getLast_of_isCyclicallyReduced {w : UniversalCoxeterWord I}
    (hc : w.IsCyclicallyReduced) (h2 : 2 ≤ w.length) :
    w.toList.head (by intro h; simp [length_def, h] at h2) ≠
      w.toList.getLast (by intro h; simp [length_def, h] at h2) := by
  rcases w with ⟨ω, hω⟩
  cases ω with
  | nil => simp [length_def] at h2
  | cons a tl =>
    have htl_ne : tl ≠ [] := by intro h; simp [length_def, h] at h2
    let mid := tl.dropLast; let b := tl.getLast htl_ne
    have hlist : a :: tl = (a :: mid) ++ [b] := by
      simpa [List.cons_append] using congrArg (a :: ·) (List.dropLast_append_getLast htl_ne).symm
    have hrot : (a :: tl).rotate ((a :: tl).length - 1) = b :: a :: mid := by
      rw [List.rotate_eq_drop_append_take (by omega), hlist]
      have hlen : ((a :: mid) ++ [b]).length - 1 = (a :: mid).length := by simp
      rw [hlen, List.drop_left, List.take_left]; rfl
    have hba : b ≠ a := (List.isChain_cons_cons.mp (hrot ▸ hc ((a :: tl).length - 1))).1
    have hlast : (a :: tl).getLast (List.cons_ne_nil a tl) = b := by
      simpa [b] using List.getLast_cons htl_ne
    exact hlast ▸ hba.symm

/-- A reduced word whose first and last letters differ is cyclically reduced. -/
theorem isCyclicallyReduced_of_head_ne_getLast {w : UniversalCoxeterWord I}
    (hne : w.toList ≠ []) (h : w.toList.head hne ≠ w.toList.getLast hne) :
    w.IsCyclicallyReduced := by
  intro t
  rw [← List.rotate_mod w.toList t,
    List.rotate_eq_drop_append_take (Nat.mod_lt t (List.length_pos_of_ne_nil hne)).le]
  set k := t % w.toList.length
  cases hd : w.toList.drop k with
  | nil =>
    have := congrArg List.length hd; simp only [List.length_drop, List.length_nil] at this
    have := Nat.mod_lt t (List.length_pos_of_ne_nil hne); omega
  | cons x xs =>
    cases ht : w.toList.take k with
    | nil => rw [List.append_nil, ← hd]; exact w.isChain.drop k
    | cons y ys =>
      have hx_last : (x :: xs).getLast (List.cons_ne_nil x xs) = w.toList.getLast hne := by
        have hdn : w.toList.drop k ≠ [] := by simp [hd]
        exact (show (x :: xs).getLast _ = (w.toList.drop k).getLast hdn by simp [hd]).trans
          (List.getLast_drop hdn)
      have hy_head : y = w.toList.head hne := by
        have htn : w.toList.take k ≠ [] := by simp [ht]
        exact (show y = (w.toList.take k).head htn by simp [ht]).trans (List.head_take htn)
      refine List.isChain_append.mpr ⟨hd ▸ w.isChain.drop k, ht ▸ w.isChain.take k,
        fun _ ha _ hb ↦ ?_⟩
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x xs), Option.mem_some_iff] at ha
      rw [List.head?_cons, Option.mem_some_iff] at hb
      subst ha; subst hb; rw [hx_last, hy_head]; exact h.symm

/-- Every `w : UniversalCoxeterWord I` admits `w = u * c * u⁻¹` with `c` cyclically reduced and
`w.toList = u.toList ++ c.toList ++ u.toList.reverse`. -/
theorem exists_conj_isCyclicallyReduced (w : UniversalCoxeterWord I) :
    ∃ (u c : UniversalCoxeterWord I), c.IsCyclicallyReduced ∧
      w = u * c * u⁻¹ ∧ w.toList = u.toList ++ c.toList ++ u.toList.reverse := by
  suffices H : ∀ n : ℕ, ∀ w : UniversalCoxeterWord I, w.length = n →
      ∃ (u c : UniversalCoxeterWord I), c.IsCyclicallyReduced ∧
        w = u * c * u⁻¹ ∧ w.toList = u.toList ++ c.toList ++ u.toList.reverse from
    H w.length w rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hlen; rcases w with ⟨ω, hω⟩
    cases ω with
    | nil => exact ⟨1, 1, isCyclicallyReduced_one, by simp; rfl, by simp⟩
    | cons a tl =>
      cases tl with
      | nil => exact ⟨1, of a, isCyclicallyReduced_of a, by simp; rfl, by simp [of]⟩
      | cons b bs =>
        have htl_ne : b :: bs ≠ [] := List.cons_ne_nil b bs
        have hne : a :: b :: bs ≠ [] := List.cons_ne_nil a _
        by_cases hhl : (a :: b :: bs).head hne ≠ (a :: b :: bs).getLast hne
        · exact ⟨1, ⟨a :: b :: bs, hω⟩, isCyclicallyReduced_of_head_ne_getLast hne hhl,
            by simp, by simp⟩
        · have ha_eq : a = (b :: bs).getLast htl_ne := by
            simpa [List.getLast_cons htl_ne] using Classical.not_not.mp hhl
          let mid := (b :: bs).dropLast
          have hw_split : a :: b :: bs = [a] ++ mid ++ [a] := by
            rw [List.singleton_append]
            simpa [mid, ha_eq, List.cons_append] using
              congrArg (a :: ·) (List.dropLast_append_getLast htl_ne).symm
          have hmid_chain : mid.IsChain (· ≠ ·) := by
            have htail : (b :: bs).IsChain (· ≠ ·) := hω.tail
            rw [← List.dropLast_append_getLast htl_ne, ← ha_eq] at htail
            exact (List.isChain_append.mp htail).1
          let w' : UniversalCoxeterWord I := ⟨mid, hmid_chain⟩
          have hw'_lt : w'.length < n := by
            have h1 : (a :: b :: bs).length = mid.length + 2 := by simp [hw_split]
            have h2 : (a :: b :: bs).length = n := hlen
            change mid.length < n; omega
          obtain ⟨u', c, hc, hw'_eq, hw'_list⟩ := ih w'.length hw'_lt w' rfl
          have hw_as_mul :
              (⟨a :: b :: bs, hω⟩ : UniversalCoxeterWord I) = of a * w' * (of a)⁻¹ := by
            classical
            apply ext
            rw [toList_mul, toList_mul, inv_of, toList_of, List.singleton_append]
            have hleft : (a :: mid).IsChain (· ≠ ·) :=
              (List.isChain_append.mp (hw_split ▸ hω)).1
            rw [List.coxeterReduce_eq_self_of_isChain_ne hleft,
              List.coxeterReduce_eq_self_of_isChain_ne (by simpa [hw_split] using hω)]
            exact hw_split
          have hu_list : (of a * u').toList = a :: u'.toList := by
            apply toList_of_mul_of_head?_ne; intro hhead_u
            cases hu' : u'.toList with
            | nil => simp [hu'] at hhead_u
            | cons x xs =>
              rw [hu'] at hhead_u; have hxa : x = a := Option.some.inj hhead_u
              have hchain_w : ([a] ++ (a :: xs ++ c.toList ++ u'.toList.reverse) ++ [a]).IsChain
                  (· ≠ ·) := by
                have hmid_eq : mid = a :: xs ++ c.toList ++ u'.toList.reverse := by
                  simpa [w', hu', hxa] using hw'_list
                rwa [hw_split, hmid_eq] at hω
              simp [List.append_assoc] at hchain_w
          refine ⟨of a * u', c, hc, by rw [hw_as_mul, hw'_eq]; group, ?_⟩
          change a :: b :: bs = (of a * u').toList ++ c.toList ++ (of a * u').toList.reverse
          rw [hu_list, List.reverse_cons, hw_split]
          have hmid_eq : mid = u'.toList ++ c.toList ++ u'.toList.reverse := hw'_list
          rw [hmid_eq]; simp [List.append_assoc]

private lemma isChain_replicate_flatten {ω : List I} (hω : ω.IsChain (· ≠ ·)) (hne : ω ≠ [])
    (hhl : ω.head hne ≠ ω.getLast hne) :
    ∀ n : ℕ, ((List.replicate n ω).flatten).IsChain (· ≠ ·)
  | 0 => List.isChain_nil
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons]
    have ih := isChain_replicate_flatten hω hne hhl n
    cases n with
    | zero => simpa using hω
    | succ m =>
      rw [List.replicate_succ, List.flatten_cons] at ih ⊢
      refine List.isChain_append.mpr ⟨hω, ih, fun a ha b hb ↦ ?_⟩
      rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at ha
      have hhead : (ω ++ (List.replicate m ω).flatten).head? = some (ω.head hne) := by
        cases ω with | nil => exact absurd rfl hne | cons _ _ => rfl
      rw [hhead, Option.mem_some_iff] at hb; subst ha; subst hb; exact hhl.symm

/-- Powers of a cyclically reduced word of length `≥ 2` have linear length `k * c.length`. -/
theorem length_pow_of_isCyclicallyReduced {c : UniversalCoxeterWord I}
    (hc : c.IsCyclicallyReduced) (h2 : 2 ≤ c.length) (k : ℕ) : (c ^ k).length = k * c.length := by
  have hne : c.toList ≠ [] := by intro h; simp [length_def, h] at h2
  have hhl := head_ne_getLast_of_isCyclicallyReduced hc h2
  have hpow : ∀ m : ℕ, (c ^ m).toList = (List.replicate m c.toList).flatten := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hchain : (c.toList ++ (c ^ m).toList).IsChain (· ≠ ·) := by
        rw [ih]; simpa [List.replicate_succ, List.flatten_cons] using
          isChain_replicate_flatten c.isChain hne hhl (m + 1)
      classical
      rw [pow_succ', toList_mul, List.coxeterReduce_eq_self_of_isChain_ne hchain, ih,
        List.replicate_succ, List.flatten_cons]
  rw [length_def, hpow k, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
    length_def]

/-- Every cyclically reduced word of length `≥ 2` has infinite order. -/
theorem not_isOfFinOrder_of_isCyclicallyReduced_two_le {c : UniversalCoxeterWord I}
    (hc : c.IsCyclicallyReduced) (h2 : 2 ≤ c.length) : ¬ IsOfFinOrder c := by
  intro hfin; obtain ⟨k, hk_pos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hlen := congrArg length hk
  rw [length_pow_of_isCyclicallyReduced hc h2 k, length_one] at hlen
  rcases Nat.mul_eq_zero.mp hlen with rfl | hc0
  · exact Nat.lt_irrefl 0 hk_pos
  · omega

/-- An element of `UniversalCoxeterWord I` has finite order iff its square is `1`. -/
theorem isOfFinOrder_iff_sq_eq_one (w : UniversalCoxeterWord I) : IsOfFinOrder w ↔ w ^ 2 = 1 := by
  refine ⟨fun hw ↦ ?_, fun hsq ↦ isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hsq⟩⟩
  obtain ⟨u, c, hc, rfl, _⟩ := w.exists_conj_isCyclicallyReduced
  have hc_fin : IsOfFinOrder c := (isConj_iff.mpr ⟨u⁻¹, by group⟩).isOfFinOrder hw
  by_cases h2 : 2 ≤ c.length
  · exact absurd hc_fin (not_isOfFinOrder_of_isCyclicallyReduced_two_le hc h2)
  · rcases c with ⟨ω, hω⟩
    cases ω with
    | nil => have hc1 : (⟨[], hω⟩ : UniversalCoxeterWord I) = 1 := rfl; rw [hc1]; simp
    | cons a tl =>
      cases tl with
      | nil =>
        have hca : (⟨[a], hω⟩ : UniversalCoxeterWord I) = of a := rfl
        rw [hca, conj_pow, of_sq, mul_one, mul_inv_cancel]
      | cons b bs => simp [length_def] at h2

/-- The centralizer of a simple reflection `of i` in `UniversalCoxeterWord I` is `⟨of i⟩`. -/
theorem centralizer_of_eq_zpowers (i : I) :
    Subgroup.centralizer {of i} = Subgroup.zpowers (of i) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le_of_mem (Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by
    rcases Set.mem_singleton_iff.mp h with rfl; rfl))
  intro x hx
  have hcomm : of i * x = x * of i := Subgroup.mem_centralizer_iff.mp hx (of i) rfl
  suffices H : ∀ n : ℕ, ∀ x : UniversalCoxeterWord I, x.length = n →
      of i * x = x * of i → x ∈ Subgroup.zpowers (of i) from H x.length x rfl hcomm
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hlen hc; rcases x with ⟨ω, hω⟩
    cases ω with
    | nil => exact one_mem _
    | cons a tl =>
      by_cases hai : a = i
      · subst hai
        let y : UniversalCoxeterWord I := ⟨tl, hω.tail⟩
        have hxy : (⟨a :: tl, hω⟩ : UniversalCoxeterWord I) = of a * y :=
          (prod_append_of_isChain_ne (ω₁ := [a]) (ω₂ := tl) hω
            (List.isChain_singleton a) hω.tail).symm
        have hy_comm : of a * y = y * of a := by
          calc of a * y = ⟨a :: tl, hω⟩ := hxy.symm
            _ = (of a * ⟨a :: tl, hω⟩) * of a := by rw [hc, mul_assoc, of_mul_self, mul_one]
            _ = y * of a := by rw [hxy, ← mul_assoc, of_mul_self, one_mul]
        rw [hxy]; exact Subgroup.mul_mem _ (Subgroup.mem_zpowers (of a))
          (ih y.length (by simp [y, length_def, ← hlen]) y rfl hy_comm)
      · exfalso
        let x' : UniversalCoxeterWord I := ⟨a :: tl, hω⟩
        have hl : (of i * x').toList = i :: a :: tl :=
          toList_of_mul_of_head?_ne (by simp [x', hai])
        have hlen_l : (x' * of i).length = x'.length + 1 := by
          rw [← hc, length_def, hl, length_def]; rfl
        have hlast_ne : x'.toList.getLast? ≠ some i := fun hlast ↦ by
          have hlen_r : (x' * of i).length = x'.length - 1 := by
            rw [length_def, toList_mul_of_of_getLast?_eq hlast, List.length_dropLast, length_def]
          have : 0 < x'.length := by simp [x', length_def]
          omega
        have heq :=
          hl.symm.trans ((congrArg toList hc).trans (toList_mul_of_of_getLast?_ne hlast_ne))
        exact hai (List.cons.inj heq).1.symm

/-- The centralizer of any conjugate `u * of i * u⁻¹` is the cyclic subgroup it generates. -/
theorem centralizer_conj_of_eq_zpowers (u : UniversalCoxeterWord I) (i : I) :
    Subgroup.centralizer {u * of i * u⁻¹} = Subgroup.zpowers (u * of i * u⁻¹) := by
  ext z; simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
    Subgroup.mem_zpowers_iff]
  refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ (Commute.zpow_self _ k).eq.symm⟩
  have hconj : (u⁻¹ * z * u) ∈ Subgroup.centralizer {of i} :=
    Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by
      rcases Set.mem_singleton_iff.mp h with rfl
      calc of i * (u⁻¹ * z * u) = u⁻¹ * ((u * of i * u⁻¹) * z) * u := by group
        _ = u⁻¹ * (z * (u * of i * u⁻¹)) * u := by rw [hz]
        _ = (u⁻¹ * z * u) * of i := by group
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (centralizer_of_eq_zpowers i ▸ hconj)
  exact ⟨k, by rw [conj_zpow, hk]; group⟩
end TorsionAndCentralizers
end UniversalCoxeterWord

/-- **Complete Classification of Finite-Order Elements in Universal Coxeter Systems**:
`IsOfFinOrder w ↔ w * w = 1`, and every nontrivial torsion element has order `2`, is a reflection
conjugate to a unique simple generator, has odd-palindrome form, and has cyclic centralizer. -/
theorem universalCoxeter_torsionConjugateGenerator {I : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W) (hM : M.IsUniversal) (w : W) :
    (IsOfFinOrder w ↔ w * w = 1) ∧
      (IsOfFinOrder w → w ≠ 1 →
        orderOf w = 2 ∧ cs.IsReflection w ∧
        (∃! i : I, ∃ u : W, w = u * cs.simple i * u⁻¹) ∧
        (∃ (ρ : List I) (i : I), cs.universalWord hM w = ρ ++ [i] ++ ρ.reverse ∧
          (ρ ++ [i] ++ ρ.reverse).IsChain (· ≠ ·)) ∧
        Subgroup.centralizer {w} = Subgroup.zpowers w) := by
  let e := universalCoxeterNormalFormEquiv cs hM
  have he_fin : IsOfFinOrder (e w) ↔ IsOfFinOrder w := by
    simp only [isOfFinOrder_iff_pow_eq_one]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, e.injective (by rw [map_pow, h, map_one])⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨k, hk, by rw [← map_pow, h, map_one]⟩⟩
  have hfin_iff : IsOfFinOrder w ↔ w * w = 1 := by
    rw [← he_fin, UniversalCoxeterWord.isOfFinOrder_iff_sq_eq_one, sq, ← map_mul, ← map_one e,
      e.injective.eq_iff]
  refine ⟨hfin_iff, fun hfin hne ↦ ?_⟩
  have hrefl : cs.IsReflection w :=
    (cs.isReflection_iff_mul_self_eq_one_and_ne_one hM).mpr ⟨hfin_iff.mp hfin, hne⟩
  have ⟨u₀, i₀, hconj₀⟩ := hrefl
  have hconj_uniq : ∃! i : I, ∃ u : W, w = u * cs.simple i * u⁻¹ := by
    refine ⟨i₀, ⟨u₀, hconj₀⟩, fun j ⟨u₁, hconj₁⟩ ↦ by_contra fun hij ↦ ?_⟩
    let φ := (UniversalCoxeterWord.subsetParityHom ({i₀} : Set I)).comp e.toMonoidHom
    have hval : ∀ (u : W) (k : I), φ (u * cs.simple k * u⁻¹) =
        UniversalCoxeterWord.subsetParityHom ({i₀} : Set I) (UniversalCoxeterWord.of k) :=
      fun u k ↦ by
        simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, map_inv]
        rw [mul_right_comm, mul_inv_cancel, one_mul, universalCoxeterNormalFormEquiv_simple]
    have h1 : φ (u₀ * cs.simple i₀ * u₀⁻¹) = φ (u₁ * cs.simple j * u₁⁻¹) := by
      rw [← hconj₀, ← hconj₁]
    rw [hval, hval] at h1
    classical
    simp only [UniversalCoxeterWord.subsetParityHom_of, Set.mem_singleton_iff, ↓reduceIte,
      hij] at h1
    exact ofAdd_one_zmod2_ne_one h1
  have hpal : ∃ (ρ : List I) (i : I), cs.universalWord hM w = ρ ++ [i] ++ ρ.reverse ∧
      (ρ ++ [i] ++ ρ.reverse).IsChain (· ≠ ·) := by
    have hodd_rev := (cs.isReflection_wordProd_iff_odd_and_reverse hM
      (cs.isReduced_universalWord hM w)).mp (by simpa using hrefl)
    obtain ⟨r, hr⟩ := hodd_rev.1
    let L := cs.universalWord hM w; have hlen_L : L.length = 2 * r + 1 := hr
    let ρ := L.take r; have hlt : r < L.length := by omega
    let i := L[r]'hlt; have hlen_ρ : ρ.length = r := by simp [ρ]; omega
    have hlist : L = ρ ++ [i] ++ ρ.reverse := by
      refine List.ext_getElem (by simp [hlen_ρ, hlen_L]; omega) fun k hk₁ _ ↦ ?_
      rcases lt_trichotomy k r with hk_lt | rfl | hk_gt
      · rw [List.getElem_append_left (by simp [hlen_ρ]; omega),
          List.getElem_append_left (by simp [hlen_ρ]; omega)]; simp [ρ]
      · rw [List.getElem_append_left (by simp [hlen_ρ]),
          List.getElem_append_right (by simp [hlen_ρ])]; simp [hlen_ρ, i]
      · rw [List.getElem_append_right (by simp [hlen_ρ]; omega)]
        simp only [List.length_append, hlen_ρ, List.length_singleton, List.getElem_reverse]
        have heq_rev : L[k]'hk₁ = L.reverse[k]'(by simp [hk₁]) := by congr 1; exact hodd_rev.2.symm
        rw [heq_rev, List.getElem_reverse]; simp only [ρ, List.getElem_take]; congr 1; omega
    exact ⟨ρ, i, hlist, hlist ▸ cs.isChain_ne_universalWord hM w⟩
  have hcent : Subgroup.centralizer {w} = Subgroup.zpowers w := by
    have hcent_e := UniversalCoxeterWord.centralizer_conj_of_eq_zpowers (e u₀) i₀
    have hew : e w = e u₀ * UniversalCoxeterWord.of i₀ * (e u₀)⁻¹ := by
      rw [hconj₀, map_mul, map_mul, map_inv, universalCoxeterNormalFormEquiv_simple]
    rw [← hew] at hcent_e
    ext z; simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
      Subgroup.mem_zpowers_iff]
    refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ (Commute.zpow_self w k).eq.symm⟩
    have hze : e z ∈ Subgroup.centralizer {e w} := Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by
      rcases Set.mem_singleton_iff.mp h with rfl; rw [← map_mul, ← map_mul, hz]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hcent_e ▸ hze)
    exact ⟨k, e.injective (by rw [map_zpow, hk])⟩
  exact ⟨(cs.isReflection_iff_orderOf_eq_two hM).mp hrefl, hrefl, hconj_uniq, hpal, hcent⟩

end GroupTheory.InvolutionCoxeterTree
