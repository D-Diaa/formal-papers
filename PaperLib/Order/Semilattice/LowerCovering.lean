module

public import PaperLib.Order.Semilattice.Breadth
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Topped Antichains, Forbidden Join-Embeddings, and Lower Coverings

This module develops topped antichain join-semilattices `Order.AntichainTop α`
($\mathcal{J}(\alpha) = \alpha \sqcup \{\mathbf{1}\}$), forbidden join-embeddings
`Order.IsAntichainTopFree P n` ($\mathcal{J}(n)$-freeness), and ideal lower coverings
`Order.IsLowerCovering x ℐ` (`Set.Iio x = ⋃ I ∈ ℐ, I`), proving:

1. Uniqueness up to `OrderIso` of `Order.AntichainTop (Fin n)` among $(n + 1)$-element
   join-semilattices of chain length at most $1$, and the $n$-tuple characterization of
   `Order.IsAntichainTopFree P n`.
2. Principality of upper-bounded ideals in lower-finite join-semilattices
   (`Order.Ideal.exists_eq_principal_of_bddAbove_of_finite_Iic`), the equivalence between
   $\mathcal{J}(n + 1)$-freeness and existence of lower coverings of size at most $n$
   (`Order.isAntichainTopFree_succ_iff_exists_isLowerCovering`), the breadth bound
   `Order.IsAntichainTopFree.hasBreadthLE`, existence and uniqueness of the canonical least finite
   lower covering (`Order.existsUnique_least_finite_isLowerCovering`), and the product law
   `Order.IsAntichainTopFree.prod`.
3. Concrete `[Nontrivial]` witnesses on `ℚ` ($\mathcal{J}(2)$-free with zero lower covers) and
   `ModularM (Fin 3)` ($\mathcal{J}(4)$-free, not $\mathcal{J}(3)$-free, while having exact breadth
   $2$).

## Main declarations

- `Order.AntichainTop`, `Order.AntichainTop.instDecidableEq`, `Order.AntichainTop.instPartialOrder`,
  `Order.AntichainTop.instOrderTop`, `Order.AntichainTop.instSemilatticeSup`,
  `Order.AntichainTop.card_eq_and_not_lt_lt_iff_nonempty_orderIso`: topped antichain
  join-semilattices $\mathcal{J}(\alpha)$ and uniqueness of $\mathcal{J}(n)$ up to `OrderIso`.
- `Order.IsAntichainTopFree`, `Order.IsAntichainTopFree.mono`, `OrderIso.isAntichainTopFree_iff`,
  `Order.IsAntichainTopFree.of_injective_supHom`, `Order.isAntichainTopFree_iff_forall_tuple`,
  `Order.isAntichainTopFree_zero_iff`, `Order.isAntichainTopFree_one_iff`,
  `Order.isAntichainTopFree_two_iff_isTotal`: $\mathcal{J}(n)$-free join-semilattices and their
  tuple and small-$n$ characterizations.
- `Order.IsLowerCovering`, `Order.Ideal.exists_eq_principal_of_bddAbove_of_finite_Iic`,
  `Order.IsLowerCovering.exists_eq_principal_of_finite_Iic`,
  `Order.isAntichainTopFree_succ_iff_exists_isLowerCovering`,
  `Order.IsAntichainTopFree.exists_fin_isLowerCovering`: lower coverings by ideals, lower-finite
  principality, and the equivalence with $\mathcal{J}(n + 1)$-freeness.
- `Order.IsAntichainTopFree.hasBreadthLE`, `Order.existsUnique_least_finite_isLowerCovering`,
  `Order.Ideal.prod`, `Order.IsAntichainTopFree.prod`: breadth upper bound, canonical least finite
  lower covering, and product preservation.
- `Order.isAntichainTopFree_rat_two`, `Order.not_covBy_rat`,
  `Order.isAntichainTopFree_modularM_fin_three_four`,
  `Order.not_isAntichainTopFree_modularM_fin_three_three`: concrete `[Nontrivial]` separation
  witnesses.
-/

@[expose] public section

section AntichainTopFoundations

namespace Order

/-- The topped antichain join-semilattice $\mathcal{J}(\alpha) = \alpha \sqcup \{\mathbf{1}\}$,
consisting of pairwise incomparable elements `of a` (`a : α`) below a greatest element `top`. -/
inductive AntichainTop (α : Type*) : Type _
  /-- An element coming from the underlying antichain `α`. -/
  | of (a : α) : AntichainTop α
  /-- The adjoined greatest element `⊤`. -/
  | top : AntichainTop α

namespace AntichainTop

variable {α : Type*}

/-- Computable kernel-reducible decidable equality on `Order.AntichainTop α` when
`[DecidableEq α]`. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (AntichainTop α)
  | .of a, .of b =>
    match decEq a b with
    | isTrue h => isTrue (congrArg AntichainTop.of h)
    | isFalse h => isFalse (fun heq ↦ h (AntichainTop.of.inj heq))
  | .of _, .top => isFalse (fun h ↦ nomatch h)
  | .top, .of _ => isFalse (fun h ↦ nomatch h)
  | .top, .top => isTrue rfl

/-- Canonical bijection between `Option α` and `Order.AntichainTop α`. -/
def optionEquiv : Option α ≃ AntichainTop α where
  toFun
    | none => .top
    | some a => .of a
  invFun
    | .top => none
    | .of a => some a
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Underlying forward map of `Order.AntichainTop.optionEquiv`. -/
lemma optionEquiv_def :
    (optionEquiv : Option α → AntichainTop α) = fun x ↦ Option.casesOn x .top .of := by
  ext (_ | _) <;> rfl

/-- `Order.AntichainTop.optionEquiv` maps `none` to `.top`. -/
@[simp, grind =]
lemma optionEquiv_none : optionEquiv (none : Option α) = .top := rfl

/-- `Order.AntichainTop.optionEquiv` maps `some a` to `.of a`. -/
@[simp, grind =]
lemma optionEquiv_some (a : α) : optionEquiv (some a) = .of a := rfl

/-- Inverse of `Order.AntichainTop.optionEquiv` at `.top`. -/
@[simp, grind =]
lemma optionEquiv_symm_top : (optionEquiv (α := α)).symm .top = none := rfl

/-- Inverse of `Order.AntichainTop.optionEquiv` at `.of a`. -/
@[simp, grind =]
lemma optionEquiv_symm_of (a : α) : optionEquiv.symm (.of a) = some a := rfl

/-- Computable `Fintype` structure on `Order.AntichainTop α` when `[Fintype α]`. -/
instance instFintype [Fintype α] : Fintype (AntichainTop α) :=
  Fintype.ofEquiv (Option α) optionEquiv

/-- Cardinality of `Order.AntichainTop α` when `[Fintype α]`. -/
@[simp, grind =]
theorem card [Fintype α] : Fintype.card (AntichainTop α) = Fintype.card α + 1 := by
  rw [← Fintype.card_congr optionEquiv, Fintype.card_option]

/-- Top element of `Order.AntichainTop α`. -/
instance instTop : Top (AntichainTop α) := ⟨top⟩

/-- Inhabited instance on `Order.AntichainTop α` pointed at `top`. -/
instance instInhabited : Inhabited (AntichainTop α) := ⟨top⟩

/-- When `α` is nonempty, `Order.AntichainTop α` is nontrivial. -/
instance instNontrivial [Nonempty α] : Nontrivial (AntichainTop α) :=
  let ⟨a⟩ := ‹Nonempty α›
  ⟨⟨of a, top, fun h ↦ nomatch h⟩⟩

/-- The top element `⊤` of `Order.AntichainTop α` equals `AntichainTop.top`. -/
@[simp]
lemma top_eq : (⊤ : AntichainTop α) = top := rfl

/-- Partial order on `Order.AntichainTop α`: `x ≤ y ↔ x = y ∨ y = top`. -/
instance instPartialOrder : PartialOrder (AntichainTop α) where
  le x y := x = y ∨ y = top
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | rfl
    · exact hyz
    · rcases hyz with h | rfl
      · exact Or.inr h.symm
      · exact Or.inr rfl
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | rfl
    · rfl
    · rcases hyx with h | rfl <;> first | exact h.symm | rfl

/-- Definitional characterization of `≤` on `Order.AntichainTop α`. -/
@[grind =]
lemma le_def {x y : AntichainTop α} : x ≤ y ↔ x = y ∨ y = top := Iff.rfl

/-- Greatest element instance on `Order.AntichainTop α`. -/
instance instOrderTop : OrderTop (AntichainTop α) where
  top := top
  le_top _ := Or.inr rfl

/-- Elements coming from `α` compare in `Order.AntichainTop α` only by equality. -/
@[simp, grind =]
lemma of_le_of_iff {a b : α} : (of a : AntichainTop α) ≤ of b ↔ a = b := by
  simp [le_def]

/-- Every element `of a` is strictly below `top`. -/
@[simp]
lemma of_lt_top (a : α) : (of a : AntichainTop α) < top :=
  lt_of_le_of_ne (Or.inr rfl) (fun h ↦ nomatch h)

/-- Characterization of strict inequality `<` on `Order.AntichainTop α`. -/
lemma lt_iff {x y : AntichainTop α} : x < y ↔ (∃ a : α, x = of a) ∧ y = top := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  rcases x with a | _ <;> rcases y with b | _ <;> simp [eq_comm]

/-- Every strict chain in `Order.AntichainTop α` has at most two elements (length at most `1`). -/
theorem not_lt_and_lt (x y z : AntichainTop α) : ¬ (x < y ∧ y < z) := by
  rintro ⟨hxy, hyz⟩
  rw [(lt_iff.mp hxy).2] at hyz
  exact (lt_iff.mp hyz).1.elim fun _ h ↦ nomatch h

/-- Binary join operation on `Order.AntichainTop α`: distinct elements join to `top`. -/
noncomputable def sup : AntichainTop α → AntichainTop α → AntichainTop α
  | of a, of b => @ite _ (a = b) (Classical.propDecidable _) (of a) top
  | of _, top => top
  | top, of _ => top
  | top, top => top

/-- Join inequality characterization for `Order.AntichainTop.sup`. -/
lemma sup_le_iff_aux (x y z : AntichainTop α) : sup x y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  classical
  rcases x with a | _ <;> rcases y with b | _ <;> rcases z with c | _ <;>
    simp only [sup, le_def, reduceCtorEq, of.injEq, or_false, or_true, and_true, false_and,
      and_false]
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ite_false, reduceCtorEq, false_iff, not_and]
    rintro rfl
    exact Ne.symm hab

/-- Join-semilattice structure on `Order.AntichainTop α`. -/
noncomputable instance instSemilatticeSup : SemilatticeSup (AntichainTop α) where
  sup := sup
  le_sup_left x y := ((sup_le_iff_aux x y (sup x y)).mp le_rfl).1
  le_sup_right x y := ((sup_le_iff_aux x y (sup x y)).mp le_rfl).2
  sup_le x y z h₁ h₂ := (sup_le_iff_aux x y z).mpr ⟨h₁, h₂⟩

/-- Definitional equation for `⊔` on `Order.AntichainTop α`. -/
lemma sup_def (x y : AntichainTop α) : x ⊔ y = sup x y := rfl

/-- Joining `top` on the left yields `top`. -/
@[simp, grind =]
lemma top_sup (x : AntichainTop α) : top ⊔ x = top := by
  rcases x <;> rfl

/-- Joining `top` on the right yields `top`. -/
@[simp, grind =]
lemma sup_top (x : AntichainTop α) : x ⊔ top = top := by
  rcases x <;> rfl

/-- Idempotence of `⊔` on `AntichainTop.of a`. -/
@[grind =]
lemma of_sup_of_self (a : α) : (of a ⊔ of a : AntichainTop α) = of a :=
  sup_idem (of a)

/-- Distinct elements `of a` and `of b` in `Order.AntichainTop α` join to `top`. -/
@[simp, grind =]
lemma of_sup_of_of_ne {a b : α} (h : a ≠ b) : (of a ⊔ of b : AntichainTop α) = top := by
  classical
  simp [sup_def, sup, h]

/-- Uniqueness up to `OrderIso` of `Order.AntichainTop (Fin n)`: a finite join-semilattice `Q` has
cardinality `n + 1` and chain length at most `1` (`∀ x y z : Q, ¬ (x < y ∧ y < z)`) if and only if
`Nonempty (Q ≃o AntichainTop (Fin n))`. -/
theorem card_eq_and_not_lt_lt_iff_nonempty_orderIso {Q : Type*} [SemilatticeSup Q] [Fintype Q]
    {n : ℕ} :
    (Fintype.card Q = n + 1 ∧ ∀ x y z : Q, ¬ (x < y ∧ y < z)) ↔
      Nonempty (Q ≃o AntichainTop (Fin n)) := by
  refine ⟨fun ⟨hcard, hlen⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · classical
    have hQne : (Finset.univ : Finset Q).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ, hcard]
      exact Nat.succ_pos n
    let t : Q := Finset.univ.sup' hQne id
    have hle_t : ∀ q : Q, q ≤ t := fun q ↦ Finset.le_sup' (f := id) (Finset.mem_univ q)
    let S : Finset Q := Finset.univ.erase t
    have hScard : S.card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, hcard]
      omega
    have hQ_le : ∀ x y : Q, x ≤ y ↔ x = y ∨ y = t := by
      intro x y
      refine ⟨fun hxy ↦ ?_, fun h ↦ h.elim (fun hxy ↦ hxy.le) (fun hyt ↦ hyt ▸ hle_t x)⟩
      by_cases hyt : y = t
      · exact Or.inr hyt
      · left
        by_contra hxy_ne
        exact hlen x y t ⟨lt_of_le_of_ne hxy hxy_ne, lt_of_le_of_ne (hle_t y) hyt⟩
    let eS : S ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hScard])
    let toF : Q → AntichainTop (Fin n) := fun q ↦
      if hq : q = t then .top else .of (eS ⟨q, Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩⟩)
    let invF : AntichainTop (Fin n) → Q := fun
      | .top => t
      | .of i => (eS.symm i).1
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun q ↦ by
        dsimp only [toF, invF]
        by_cases hq : q = t <;> simp [hq]
      right_inv := fun u ↦ by
        rcases u with i | _
        · have hne : ((eS.symm i).1 : Q) ≠ t := (Finset.mem_erase.mp (eS.symm i).2).1
          simp [toF, invF, hne]
        · simp [toF, invF]
      map_rel_iff' := fun {x y} ↦ by
        change toF x ≤ toF y ↔ x ≤ y
        dsimp only [toF]
        by_cases hxt : x = t <;> by_cases hyt : y = t
        · subst hxt; subst hyt; simp
        · subst hxt
          simp only [↓reduceDIte, hyt, le_def, reduceCtorEq, false_or, false_iff]
          exact fun hty ↦ hyt (le_antisymm (hle_t y) hty)
        · subst hyt
          simp only [↓reduceDIte]
          exact ⟨fun _ ↦ hle_t x, fun _ ↦ le_def.mpr (Or.inr rfl)⟩
        · simp only [hxt, hyt, ↓reduceDIte, of_le_of_iff, EmbeddingLike.apply_eq_iff_eq,
            Subtype.mk.injEq, hQ_le x y, or_false] }⟩
  · refine ⟨by rw [Fintype.card_congr e.toEquiv, card, Fintype.card_fin],
      fun x y z ⟨hxy, hyz⟩ ↦ ?_⟩
    exact not_lt_and_lt (e x) (e y) (e z) ⟨e.strictMono hxy, e.strictMono hyz⟩

end AntichainTop

end Order

end AntichainTopFoundations

section AntichainTopFree

namespace Order

/-- A join-semilattice `P` is $\mathcal{J}(n)$-free (`Order.IsAntichainTopFree P n`) if there exists
no injective join-semilattice homomorphism from `Order.AntichainTop (Fin n)` into `P`. -/
def IsAntichainTopFree (P : Type*) [SemilatticeSup P] (n : ℕ) : Prop :=
  ¬ ∃ f : SupHom (AntichainTop (Fin n)) P, Function.Injective f

/-- Definitional unfolding of `Order.IsAntichainTopFree`. -/
lemma isAntichainTopFree_def (P : Type*) [SemilatticeSup P] (n : ℕ) :
    IsAntichainTopFree P n = ¬ ∃ f : SupHom (AntichainTop (Fin n)) P, Function.Injective f := rfl

/-- Explicit criterion for `Order.IsAntichainTopFree P n`. -/
@[grind =]
lemma isAntichainTopFree_iff {P : Type*} [SemilatticeSup P] {n : ℕ} :
    IsAntichainTopFree P n ↔ ¬ ∃ f : SupHom (AntichainTop (Fin n)) P, Function.Injective f :=
  Iff.rfl

private def castLESupHom {m n : ℕ} (hmn : m ≤ n) :
    SupHom (AntichainTop (Fin m)) (AntichainTop (Fin n)) where
  toFun
    | .top => .top
    | .of i => .of (Fin.castLE hmn i)
  map_sup' u v := by
    rcases u with i | _ <;> rcases v with j | _
    · by_cases hij : i = j
      · subst hij; simp
      · have hij' : Fin.castLE hmn i ≠ Fin.castLE hmn j := by simpa using hij
        rw [AntichainTop.of_sup_of_of_ne hij, AntichainTop.of_sup_of_of_ne hij']
    · simp
    · simp
    · simp

private lemma castLESupHom_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (castLESupHom hmn) := by
  rintro (i | _) (j | _) h
  · change AntichainTop.of (Fin.castLE hmn i) = AntichainTop.of (Fin.castLE hmn j) at h
    have hinj : i = j := by simpa using AntichainTop.of.inj h
    exact congrArg AntichainTop.of hinj
  · cases h
  · cases h
  · rfl

/-- Monotonicity of `Order.IsAntichainTopFree` in `n`: if `m ≤ n` and `P` is $\mathcal{J}(m)$-free,
then `P` is $\mathcal{J}(n)$-free. -/
theorem IsAntichainTopFree.mono {P : Type*} [SemilatticeSup P] {m n : ℕ}
    (hmn : m ≤ n) (hm : IsAntichainTopFree P m) : IsAntichainTopFree P n :=
  fun ⟨f, hf⟩ ↦ hm ⟨f.comp (castLESupHom hmn), hf.comp (castLESupHom_injective hmn)⟩

/-- Inheritance of `Order.IsAntichainTopFree` along any injective join-semilattice homomorphism
(and in particular by join-subsemilattices). -/
theorem IsAntichainTopFree.of_injective_supHom {P Q F : Type*} [SemilatticeSup P]
    [SemilatticeSup Q] [FunLike F P Q] [SupHomClass F P Q] {n : ℕ}
    (hQ : IsAntichainTopFree Q n) (g : F) (hg : Function.Injective g) :
    IsAntichainTopFree P n :=
  fun ⟨f, hf⟩ ↦ hQ ⟨(g : SupHom P Q).comp f, hg.comp hf⟩

end Order

/-- `Order.IsAntichainTopFree` is invariant across order isomorphisms. -/
theorem OrderIso.isAntichainTopFree_iff {P Q : Type*} [SemilatticeSup P] [SemilatticeSup Q]
    (e : P ≃o Q) {n : ℕ} :
    Order.IsAntichainTopFree P n ↔ Order.IsAntichainTopFree Q n :=
  ⟨fun hP ↦ hP.of_injective_supHom e.symm e.symm.injective,
    fun hQ ↦ hQ.of_injective_supHom e e.injective⟩

namespace Order

private def mkEmbOfTuple {P : Type*} [SemilatticeSup P] {n : ℕ} {x : P} {f : Fin n → P}
    (hlt : ∀ i : Fin n, f i < x) (hsup : ∀ i j : Fin n, i ≠ j → f i ⊔ f j = x) :
    SupHom (AntichainTop (Fin n)) P where
  toFun
    | .top => x
    | .of i => f i
  map_sup' u v := by
    rcases u with i | _ <;> rcases v with j | _
    · by_cases hij : i = j
      · subst hij; simp
      · rw [AntichainTop.of_sup_of_of_ne hij]
        exact (hsup i j hij).symm
    · exact (sup_eq_right.mpr (hlt i).le).symm
    · exact (sup_eq_left.mpr (hlt j).le).symm
    · exact (sup_idem x).symm

private lemma mkEmbOfTuple_injective {P : Type*} [SemilatticeSup P] {n : ℕ} {x : P} {f : Fin n → P}
    (hlt : ∀ i : Fin n, f i < x) (hsup : ∀ i j : Fin n, i ≠ j → f i ⊔ f j = x) :
    Function.Injective (mkEmbOfTuple hlt hsup) := by
  rintro (i | _) (j | _) h
  · by_contra hij
    have hne : i ≠ j := fun heq ↦ hij (congrArg AntichainTop.of heq)
    have hfx : f i = x := by
      calc f i = f i ⊔ f i := (sup_idem (f i)).symm
        _ = f i ⊔ f j := by rw [show f i = f j from h]
        _ = x := hsup i j hne
    exact (hlt i).ne hfx
  · exact ((hlt i).ne h).elim
  · exact ((hlt j).ne h.symm).elim
  · rfl

private lemma exists_fin_ne {k : ℕ} (i : Fin (k + 2)) : ∃ j : Fin (k + 2), i ≠ j := by
  refine ⟨if i = 0 then 1 else 0, fun heq ↦ ?_⟩
  split_ifs at heq with h
  · subst h; exact absurd (congrArg Fin.val heq) (by simp)
  · exact h heq

/-- Tuple characterization of `Order.IsAntichainTopFree P n` (valid for all `n : ℕ`): `P` is
$\mathcal{J}(n)$-free if and only if for every `x : P` and `f : Fin n → P`, pairwise joins
`f i ⊔ f j = x` (`i ≠ j`) force `f i = x` for some `i : Fin n`. -/
theorem isAntichainTopFree_iff_forall_tuple {P : Type*} [SemilatticeSup P] {n : ℕ} :
    IsAntichainTopFree P n ↔
      ∀ (x : P) (f : Fin n → P), (∀ i j, i ≠ j → f i ⊔ f j = x) → ∃ i, f i = x := by
  rw [isAntichainTopFree_iff]
  refine ⟨fun hfree x f hsup ↦ ?_, fun htuple ⟨φ, hφ⟩ ↦ ?_⟩
  · by_contra! hne
    apply hfree
    rcases n with _ | _ | k
    · refine ⟨⟨fun _ ↦ x, fun _ _ ↦ (sup_idem x).symm⟩, ?_⟩
      rintro (i | _) (j | _) _; exacts [i.elim0, i.elim0, j.elim0, rfl]
    · have h0x : f 0 ≠ x := hne 0
      by_cases hle : f 0 ≤ x
      · have hlt : ∀ i : Fin 1, f i < x := fun i ↦ by
          rw [Fin.eq_zero i]; exact lt_of_le_of_ne hle h0x
        exact ⟨mkEmbOfTuple hlt (fun i j hij ↦ (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim),
          mkEmbOfTuple_injective hlt _⟩
      · have hlt : ∀ _ : Fin 1, x < f 0 ⊔ x := fun _ ↦
          lt_of_le_of_ne le_sup_right fun h ↦ hle (le_sup_left.trans_eq h.symm)
        exact ⟨mkEmbOfTuple hlt (fun i j hij ↦ (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim),
          mkEmbOfTuple_injective hlt _⟩
    · have hlt : ∀ i : Fin (k + 2), f i < x := fun i ↦
        let ⟨j, hij⟩ := exists_fin_ne i
        lt_of_le_of_ne (le_sup_left.trans_eq (hsup i j hij)) (hne i)
      exact ⟨mkEmbOfTuple hlt hsup, mkEmbOfTuple_injective hlt hsup⟩
  · obtain ⟨i, hi⟩ := htuple (φ .top) (fun i ↦ φ (.of i)) fun i j hij ↦ by
      rw [← map_sup, AntichainTop.of_sup_of_of_ne hij]
    exact nomatch hφ hi

/-- A join-semilattice `P` is $\mathcal{J}(0)$-free if and only if `IsEmpty P`. -/
@[simp, grind =]
theorem isAntichainTopFree_zero_iff {P : Type*} [SemilatticeSup P] :
    IsAntichainTopFree P 0 ↔ IsEmpty P := by
  rw [isAntichainTopFree_iff_forall_tuple]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun h x ↦ h.elim x⟩
  obtain ⟨i, _⟩ := h x Fin.elim0 fun i ↦ i.elim0
  exact i.elim0

/-- A join-semilattice `P` is $\mathcal{J}(1)$-free if and only if `Subsingleton P`. -/
@[simp, grind =]
theorem isAntichainTopFree_one_iff {P : Type*} [SemilatticeSup P] :
    IsAntichainTopFree P 1 ↔ Subsingleton P := by
  rw [isAntichainTopFree_iff_forall_tuple]
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, fun _ x f _ ↦ ⟨0, Subsingleton.elim (f 0) x⟩⟩
  obtain ⟨i, hi⟩ := h b (fun _ ↦ a) fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  exact hi

/-- A join-semilattice `P` is $\mathcal{J}(2)$-free if and only if its order is total
(`Std.Total (α := P) (· ≤ ·)`). -/
theorem isAntichainTopFree_two_iff_isTotal {P : Type*} [SemilatticeSup P] :
    IsAntichainTopFree P 2 ↔ Std.Total (α := P) (· ≤ ·) := by
  rw [isAntichainTopFree_iff_forall_tuple]
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, fun h x f hsup ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h (a ⊔ b) ![a, b] (by
      intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => rw [Fin.eq_zero j]; rfl
      | succ i =>
        rw [Fin.eq_zero i] at hij ⊢
        induction j using Fin.cases with
        | zero => exact sup_comm b a
        | succ j => rw [Fin.eq_zero j] at hij; exact (hij rfl).elim)
    induction i using Fin.cases with
    | zero => exact Or.inr (le_sup_right.trans_eq hi.symm)
    | succ i =>
      rw [Fin.eq_zero i] at hi
      exact Or.inl (le_sup_left.trans_eq hi.symm)
  · have h01 : f 0 ⊔ f 1 = x := hsup 0 1 (by decide)
    rcases h.total (f 0) (f 1) with hle | hle
    · exact ⟨1, by rw [← h01, sup_eq_right.mpr hle]⟩
    · exact ⟨0, by rw [← h01, sup_eq_left.mpr hle]⟩

end Order

end AntichainTopFree

section LowerCoverings

namespace Order.Ideal

/-- In a lower-finite join-semilattice (`∀ p : P, (Set.Iic p).Finite`), every upper-bounded ideal is
principal. -/
theorem exists_eq_principal_of_bddAbove_of_finite_Iic {P : Type*} [SemilatticeSup P]
    (hfin : ∀ p : P, (Set.Iic p).Finite) {I : Order.Ideal P} (hbdd : BddAbove (I : Set P)) :
    ∃ y : P, I = Order.Ideal.principal y := by
  obtain ⟨p, hp⟩ := hbdd
  have hIfin : (I : Set P).Finite := (hfin p).subset hp
  let F : Finset P := hIfin.toFinset
  have hF : F.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := I.nonempty
    exact ⟨x₀, hIfin.mem_toFinset.mpr hx₀⟩
  let y : P := F.sup' hF id
  have hyI : y ∈ I :=
    Finset.sup'_mem I (fun _ ha _ hb ↦ I.sup_mem ha hb) F hF id fun z hz ↦
      hIfin.mem_toFinset.mp hz
  refine ⟨y, Order.Ideal.ext ?_⟩
  ext z
  simp only [SetLike.mem_coe, Order.Ideal.mem_principal]
  exact ⟨fun hz ↦ Finset.le_sup' (f := id) (hIfin.mem_toFinset.mpr hz), fun hzy ↦ I.lower hzy hyI⟩

/-- Product of two order ideals `I : Order.Ideal P` and `J : Order.Ideal Q` as an order ideal of
`P × Q`. -/
def prod {P Q : Type*} [LE P] [LE Q] (I : Order.Ideal P) (J : Order.Ideal Q) :
    Order.Ideal (P × Q) where
  carrier := (I : Set P) ×ˢ (J : Set Q)
  lower' := fun {_ _} hxy ⟨hx, hy⟩ ↦ ⟨I.lower hxy.1 hx, J.lower hxy.2 hy⟩
  nonempty' := I.nonempty.prod J.nonempty
  directed' := fun ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ ↦ by
    obtain ⟨x, hx, hx₁x, hx₂x⟩ := I.directed x₁ hx₁ x₂ hx₂
    obtain ⟨y, hy, hy₁y, hy₂y⟩ := J.directed y₁ hy₁ y₂ hy₂
    exact ⟨(x, y), ⟨hx, hy⟩, ⟨hx₁x, hy₁y⟩, ⟨hx₂x, hy₂y⟩⟩

/-- Carrier of `Order.Ideal.prod I J`. -/
lemma prod_def {P Q : Type*} [LE P] [LE Q] (I : Order.Ideal P) (J : Order.Ideal Q) :
    (I.prod J : Set (P × Q)) = (I : Set P) ×ˢ (J : Set Q) := rfl

/-- Membership in `Order.Ideal.prod I J`. -/
@[simp, grind =]
lemma mem_prod_iff {P Q : Type*} [LE P] [LE Q] {I : Order.Ideal P} {J : Order.Ideal Q}
    {z : P × Q} : z ∈ I.prod J ↔ z.1 ∈ I ∧ z.2 ∈ J := Iff.rfl

end Order.Ideal

namespace Order

/-- A family `ℐ : Set (Order.Ideal P)` is a lower covering of `x : P` (`Order.IsLowerCovering x ℐ`)
if `{y : P | y < x} = ⋃ I ∈ ℐ, (I : Set P)`. -/
def IsLowerCovering {P : Type*} [SemilatticeSup P] (x : P) (ℐ : Set (Order.Ideal P)) : Prop :=
  Set.Iio x = ⋃ I ∈ ℐ, (I : Set P)

/-- Definitional unfolding of `Order.IsLowerCovering`. -/
lemma isLowerCovering_def {P : Type*} [SemilatticeSup P] (x : P) (ℐ : Set (Order.Ideal P)) :
    IsLowerCovering x ℐ = (Set.Iio x = ⋃ I ∈ ℐ, (I : Set P)) := rfl

/-- Explicit criterion for `Order.IsLowerCovering x ℐ`. -/
@[simp, grind =]
lemma isLowerCovering_iff {P : Type*} [SemilatticeSup P] {x : P} {ℐ : Set (Order.Ideal P)} :
    IsLowerCovering x ℐ ↔ Set.Iio x = ⋃ I ∈ ℐ, (I : Set P) := Iff.rfl

/-- In a lower-finite join-semilattice, every ideal in a lower covering of `x` is a principal ideal
`Order.Ideal.principal y` for some `y < x`. -/
theorem IsLowerCovering.exists_eq_principal_of_finite_Iic {P : Type*} [SemilatticeSup P]
    (hfin : ∀ p : P, (Set.Iic p).Finite) {x : P} {ℐ : Set (Order.Ideal P)}
    (hcov : IsLowerCovering x ℐ) {I : Order.Ideal P} (hI : I ∈ ℐ) :
    ∃ y < x, I = Order.Ideal.principal y := by
  have hsub : (I : Set P) ⊆ Set.Iio x := by
    rw [hcov]
    exact Set.subset_biUnion_of_mem hI
  have hbdd : BddAbove (I : Set P) := ⟨x, fun z hz ↦ (hsub hz).le⟩
  obtain ⟨y, hy⟩ := Order.Ideal.exists_eq_principal_of_bddAbove_of_finite_Iic hfin hbdd
  have hyI : y ∈ I := by
    rw [hy]
    exact Order.Ideal.mem_principal_self
  exact ⟨y, hsub hyI, hy⟩

private def HasEmbAt {P : Type*} [SemilatticeSup P] (x : P) (k : ℕ) : Prop :=
  ∃ φ : SupHom (AntichainTop (Fin k)) P, Function.Injective φ ∧ φ .top = x

private lemma hasEmbAt_zero {P : Type*} [SemilatticeSup P] (x : P) : HasEmbAt x 0 :=
  ⟨⟨fun _ ↦ x, fun _ _ ↦ (sup_idem x).symm⟩,
    ⟨by rintro (i | _) (j | _) _; exacts [i.elim0, i.elim0, j.elim0, rfl], rfl⟩⟩

private lemma ncard_range_le_card {α β : Type*} [Fintype α] (f : α → β) :
    (Set.range f).ncard ≤ Fintype.card α := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans_eq (by simp)

private lemma lastCases_hasEmbAt {P : Type*} [SemilatticeSup P] {m : ℕ} {x a : P} {f : Fin m → P}
    (ha : a < x) (hf : ∀ i, f i < x) (haf : ∀ i, a ⊔ f i = x)
    (hff : ∀ i j, i ≠ j → f i ⊔ f j = x) : HasEmbAt x (m + 1) := by
  let g : Fin (m + 1) → P := Fin.lastCases a f
  have hg_lt : ∀ j : Fin (m + 1), g j < x :=
    Fin.lastCases (by dsimp only [g]; rw [Fin.lastCases_last]; exact ha) fun i ↦ by
      dsimp only [g]; rw [Fin.lastCases_castSucc]; exact hf i
  have hg_sup : ∀ j₁ j₂ : Fin (m + 1), j₁ ≠ j₂ → g j₁ ⊔ g j₂ = x := by
    intro j₁ j₂ hj
    induction j₁ using Fin.lastCases with
    | last =>
      induction j₂ using Fin.lastCases with
      | last => exact (hj rfl).elim
      | cast i₂ => dsimp only [g]; rw [Fin.lastCases_last, Fin.lastCases_castSucc]; exact haf i₂
    | cast i₁ =>
      induction j₂ using Fin.lastCases with
      | last =>
        dsimp only [g]; rw [Fin.lastCases_castSucc, Fin.lastCases_last, sup_comm]; exact haf i₁
      | cast i₂ =>
        dsimp only [g]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        exact hff i₁ i₂ fun h ↦ hj (congrArg Fin.castSucc h)
  exact ⟨mkEmbOfTuple hg_lt hg_sup, mkEmbOfTuple_injective hg_lt hg_sup, rfl⟩

private theorem exists_fin_lowerCovering_of_free {P : Type*} [SemilatticeSup P] {n : ℕ}
    (hfree : IsAntichainTopFree P (n + 1)) (x : P) :
    ∃ m ≤ n, ∃ I : Fin m → Order.Ideal P,
      Set.Iio x = ⋃ i : Fin m, (I i : Set P) := by
  classical
  have hnot_n : ¬ HasEmbAt x (n + 1) := fun ⟨φ, hφ, _⟩ ↦ hfree ⟨φ, hφ⟩
  have hex : ∃ k : ℕ, ¬ HasEmbAt x (k + 1) := ⟨n, hnot_n⟩
  let m : ℕ := Nat.find hex
  have hm_le : m ≤ n := Nat.find_min' hex hnot_n
  have hnot_succ : ¬ HasEmbAt x (m + 1) := Nat.find_spec hex
  have hm_emb : HasEmbAt x m := by
    rcases hm_eq : m with _ | m'
    · exact hasEmbAt_zero x
    · have hlt_m : m' < m := hm_eq ▸ Nat.lt_succ_self m'
      exact not_not.mp (Nat.find_min hex hlt_m)
  obtain ⟨φ, hφ_inj, hφ_top⟩ := hm_emb
  have hφ_lt : ∀ k : Fin m, φ (.of k) < x := fun k ↦
    lt_of_le_of_ne (hφ_top ▸ OrderHomClass.mono φ (AntichainTop.of_lt_top k).le)
      fun heq ↦ nomatch hφ_inj (heq.trans hφ_top.symm)
  have hφ_sup : ∀ i j : Fin m, i ≠ j → φ (.of i) ⊔ φ (.of j) = x := fun i j hij ↦ by
    rw [← map_sup, AntichainTop.of_sup_of_of_ne hij, hφ_top]
  let I : Fin m → Order.Ideal P := fun k ↦
    { carrier := {y : P | y ⊔ φ (.of k) < x}
      lower' := fun {_ _} hzy hy ↦ (sup_le_sup_right hzy _).trans_lt hy
      nonempty' := ⟨φ (.of k), by simpa using hφ_lt k⟩
      directed' := fun y₀ hy₀ y₁ hy₁ ↦ by
        refine ⟨y₀ ⊔ y₁, ?_, le_sup_left, le_sup_right⟩
        have hy₀' : y₀ ⊔ φ (.of k) < x := hy₀
        have hy₁' : y₁ ⊔ φ (.of k) < x := hy₁
        have hle : (y₀ ⊔ y₁) ⊔ φ (.of k) ≤ x := by
          have hcalc : (y₀ ⊔ y₁) ⊔ φ (.of k) = (y₀ ⊔ φ (.of k)) ⊔ (y₁ ⊔ φ (.of k)) := by ac_rfl
          exact hcalc ▸ sup_le hy₀'.le hy₁'.le
        refine lt_of_le_of_ne hle fun heq ↦ hnot_succ ?_
        let f : Fin m → P := fun i ↦ if i = k then y₀ ⊔ φ (.of k) else φ (.of i)
        have hfk : ∀ {y : P} (hy : y ⊔ φ (.of k) < x) {i : Fin m} (hik : i ≠ k),
            (y ⊔ φ (.of k)) ⊔ φ (.of i) = x := fun {y} hy {i} hik ↦ by
          calc (y ⊔ φ (.of k)) ⊔ φ (.of i) = y ⊔ (φ (.of k) ⊔ φ (.of i)) := by ac_rfl
            _ = y ⊔ x := by rw [hφ_sup k i hik.symm]
            _ = x := sup_eq_right.mpr (le_sup_left.trans hy.le)
        refine lastCases_hasEmbAt (f := f) hy₁' (fun i ↦ ?_) (fun i ↦ ?_) (fun i₁ i₂ hi₁₂ ↦ ?_)
        · dsimp only [f]; split_ifs; exacts [hy₀', hφ_lt i]
        · dsimp only [f]
          by_cases hik : i = k
          · subst hik; simp only [↓reduceIte]
            calc (y₁ ⊔ φ (.of i)) ⊔ (y₀ ⊔ φ (.of i))
                = (y₀ ⊔ y₁) ⊔ φ (.of i) := by ac_rfl
              _ = x := heq
          · simp only [hik, ↓reduceIte]; exact hfk hy₁' hik
        · dsimp only [f]
          by_cases hi₁ : i₁ = k
          · subst hi₁; simp only [↓reduceIte, hi₁₂.symm]; exact hfk hy₀' hi₁₂.symm
          · by_cases hi₂ : i₂ = k
            · subst hi₂; simp only [hi₁, ↓reduceIte]; rw [sup_comm]; exact hfk hy₀' hi₁
            · simp only [hi₁, hi₂, ↓reduceIte]; exact hφ_sup i₁ i₂ hi₁₂ }
  refine ⟨m, hm_le, I, ?_⟩
  ext y
  simp only [Set.mem_Iio, Set.mem_iUnion, SetLike.mem_coe]
  refine ⟨fun hyx ↦ ?_, fun ⟨k, hyk⟩ ↦ le_sup_left.trans_lt hyk⟩
  by_contra! hall
  refine hnot_succ (lastCases_hasEmbAt hyx hφ_lt (fun k ↦ ?_) hφ_sup)
  by_contra hne
  exact hall k (lt_of_le_of_ne (sup_le hyx.le (hφ_lt k).le) hne)

/-- **Lower-Covering Characterization of $\mathcal{J}(n + 1)$-Freeness**: a join-semilattice `P` is
`Order.IsAntichainTopFree P (n + 1)` if and only if every element `x : P` admits a finite lower
covering `ℐ` with `ℐ.ncard ≤ n`. -/
theorem isAntichainTopFree_succ_iff_exists_isLowerCovering {P : Type*} [SemilatticeSup P] {n : ℕ} :
    IsAntichainTopFree P (n + 1) ↔
      ∀ x : P, ∃ ℐ : Set (Order.Ideal P), ℐ.Finite ∧ ℐ.ncard ≤ n ∧ IsLowerCovering x ℐ := by
  refine ⟨fun hfree x ↦ ?_, fun hcov ⟨φ, hφ⟩ ↦ ?_⟩
  · obtain ⟨m, hm, I, hI⟩ := exists_fin_lowerCovering_of_free hfree x
    refine ⟨Set.range I, Set.finite_range I, ?_, ?_⟩
    · exact (ncard_range_le_card I).trans (by simpa using hm)
    · rw [isLowerCovering_iff, Set.biUnion_range, hI]
  · classical
    let x : P := φ .top
    obtain ⟨ℐ, hfin, hcard, hcovx⟩ := hcov x
    let F : Finset (Order.Ideal P) := hfin.toFinset
    have hFcard : F.card ≤ n := by
      rw [← Set.ncard_eq_toFinset_card ℐ hfin]
      exact hcard
    have hmem : ∀ i : Fin (n + 1), ∃ I : F, φ (.of i) ∈ I.1 := by
      intro i
      have hlt : φ (.of i) < x :=
        lt_of_le_of_ne (OrderHomClass.mono φ (AntichainTop.of_lt_top i).le)
          fun heq ↦ nomatch hφ heq
      have hin : φ (.of i) ∈ ⋃ I ∈ ℐ, (I : Set P) := hcovx ▸ hlt
      obtain ⟨I, hIℐ, hiI⟩ := Set.mem_iUnion₂.mp hin
      exact ⟨⟨I, hfin.mem_toFinset.mpr hIℐ⟩, hiI⟩
    let g : Fin (n + 1) → F := fun i ↦ (hmem i).choose
    have hlt_card : Fintype.card F < Fintype.card (Fin (n + 1)) := by
      simp only [Fintype.card_coe, Fintype.card_fin]
      omega
    obtain ⟨i, j, hij, hgij⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt_card
    let I₀ : Order.Ideal P := (g i).1
    have hi₀ : φ (.of i) ∈ I₀ := (hmem i).choose_spec
    have hj₀ : φ (.of j) ∈ I₀ := by
      change φ (.of j) ∈ (g i).1
      rw [hgij]
      exact (hmem j).choose_spec
    have hxI₀ : x ∈ I₀ := by
      have hsup : φ (.of i) ⊔ φ (.of j) = x := by
        rw [← map_sup, AntichainTop.of_sup_of_of_ne hij]
      exact hsup ▸ I₀.sup_mem hi₀ hj₀
    have hI₀ℐ : I₀ ∈ ℐ := hfin.mem_toFinset.mp (g i).2
    have hxx : x ∈ Set.Iio x := by
      rw [hcovx]
      exact Set.mem_iUnion₂.mpr ⟨I₀, hI₀ℐ, hxI₀⟩
    exact lt_irrefl x hxx

/-- Indexed `Fin m` lower-covering corollary for `Order.IsAntichainTopFree P (n + 1)`. -/
theorem IsAntichainTopFree.exists_fin_isLowerCovering {P : Type*} [SemilatticeSup P] {n : ℕ}
    (hfree : IsAntichainTopFree P (n + 1)) (x : P) :
    ∃ m ≤ n, ∃ I : Fin m → Order.Ideal P,
      Set.Iio x = ⋃ i : Fin m, (I i : Set P) := by
  obtain ⟨m, hm, I, hI⟩ := exists_fin_lowerCovering_of_free hfree x
  exact ⟨m, hm, I, hI⟩

/-- Every $\mathcal{J}(n + 1)$-free join-semilattice has breadth at most `n`. -/
theorem IsAntichainTopFree.hasBreadthLE {P : Type*} [SemilatticeSup P] {n : ℕ}
    (hfree : IsAntichainTopFree P (n + 1)) : HasBreadthLE P n := by
  rcases n with _ | m
  · exact hasBreadthLE_zero_iff.mpr (isAntichainTopFree_one_iff.mp hfree)
  · rw [hasBreadthLE_succ_iff_forall_card_eq]
    intro X hX
    classical
    have hXne : X.Nonempty := Finset.card_pos.mp (hX ▸ Nat.succ_pos (m + 1))
    let x : P := X.sup' hXne id
    let e : Fin (m + 2) ≃ X := (Fintype.equivFinOfCardEq (by simp [hX])).symm
    have hYcard : ∀ i : Fin (m + 2), (X.erase (e i).1).card = m + 1 := fun i ↦ by
      rw [Finset.card_erase_of_mem (e i).2, hX]
      omega
    have hYne : ∀ i : Fin (m + 2), (X.erase (e i).1).Nonempty := fun i ↦
      Finset.card_pos.mp ((hYcard i) ▸ Nat.succ_pos m)
    let f : Fin (m + 2) → P := fun i ↦ (X.erase (e i).1).sup' (hYne i) id
    have hsup : ∀ i j : Fin (m + 2), i ≠ j → f i ⊔ f j = x := by
      intro i j hij
      have hne_val : (e i : P) ≠ (e j : P) :=
        fun heq ↦ hij (e.injective (Subtype.ext heq))
      have hunion : X.erase (e i).1 ∪ X.erase (e j).1 = X := by
        ext z
        simp only [Finset.mem_union, Finset.mem_erase]
        refine ⟨fun h ↦ h.elim And.right And.right, fun hz ↦ ?_⟩
        by_cases hzi : z = (e i).1
        · exact Or.inr ⟨hzi ▸ hne_val, hz⟩
        · exact Or.inl ⟨hzi, hz⟩
      calc f i ⊔ f j
          = (X.erase (e i).1 ∪ X.erase (e j).1).sup'
              ((hYne i).mono Finset.subset_union_left) id :=
              (Finset.sup'_union (hYne i) (hYne j) id).symm
        _ = X.sup' hXne id := by congr 1
    obtain ⟨i, hi⟩ := (isAntichainTopFree_iff_forall_tuple.mp hfree) x f hsup
    exact ⟨X.erase (e i).1, hYne i, Finset.erase_subset _ X, hYcard i, hi⟩

private lemma exists_le_of_finite_isLowerCovering {P : Type*} [SemilatticeSup P] {p : P}
    {I : Order.Ideal P} (hIsub : (I : Set P) ⊆ Set.Iio p) {𝒥 : Set (Order.Ideal P)}
    (h𝒥_fin : 𝒥.Finite) (h𝒥_cov : IsLowerCovering p 𝒥) :
    ∃ J ∈ 𝒥, I ≤ J := by
  classical
  obtain ⟨x₀, hx₀⟩ := I.nonempty
  have hx₀_mem : x₀ ∈ ⋃ J ∈ 𝒥, (J : Set P) := h𝒥_cov ▸ hIsub hx₀
  obtain ⟨J₀, hJ₀, _⟩ := Set.mem_iUnion₂.mp hx₀_mem
  let F : Finset (Order.Ideal P) := h𝒥_fin.toFinset
  have hFne : F.Nonempty := ⟨J₀, h𝒥_fin.mem_toFinset.mpr hJ₀⟩
  by_contra! hno
  have hex : ∀ J : F, ∃ x ∈ I, x ∉ J.1 := fun J ↦ by
    by_contra! hle
    exact hno J.1 (h𝒥_fin.mem_toFinset.mp J.2) hle
  let w : F → P := fun J ↦ (hex J).choose
  let z : P := F.attach.sup' hFne.attach w
  have hzI : z ∈ I :=
    Finset.sup'_mem I (fun _ ha _ hb ↦ I.sup_mem ha hb) F.attach hFne.attach w
      fun J _ ↦ (hex J).choose_spec.1
  have hz_mem : z ∈ ⋃ W ∈ 𝒥, (W : Set P) := h𝒥_cov ▸ hIsub hzI
  obtain ⟨W, hW𝒥, hzW⟩ := Set.mem_iUnion₂.mp hz_mem
  let W_F : F := ⟨W, h𝒥_fin.mem_toFinset.mpr hW𝒥⟩
  have hw_le : w W_F ≤ z := Finset.le_sup' (f := w) (Finset.mem_attach F W_F)
  exact (hex W_F).choose_spec.2 (W.lower hw_le hzW)

/-- **Canonical Least Finite Lower Covering**: if `p : P` admits a finite lower covering, then there
exists a unique finite lower covering `ℐ` of `p` contained in every finite lower covering `𝒥` of
`p`. -/
theorem existsUnique_least_finite_isLowerCovering {P : Type*} [SemilatticeSup P] {p : P}
    (h : ∃ ℐ : Set (Order.Ideal P), ℐ.Finite ∧ IsLowerCovering p ℐ) :
    ∃! ℐ : Set (Order.Ideal P), ℐ.Finite ∧ IsLowerCovering p ℐ ∧
      ∀ 𝒥 : Set (Order.Ideal P), 𝒥.Finite → IsLowerCovering p 𝒥 → ℐ ⊆ 𝒥 := by
  classical
  have hex : ∃ k : ℕ, ∃ ℐ : Set (Order.Ideal P),
      ℐ.Finite ∧ IsLowerCovering p ℐ ∧ ℐ.ncard = k := by
    obtain ⟨ℐ₀, hfin₀, hcov₀⟩ := h
    exact ⟨ℐ₀.ncard, ℐ₀, hfin₀, hcov₀, rfl⟩
  let k : ℕ := Nat.find hex
  obtain ⟨ℐ, hℐ_fin, hℐ_cov, hℐ_card⟩ := Nat.find_spec hex
  have hleast : ∀ 𝒥 : Set (Order.Ideal P), 𝒥.Finite → IsLowerCovering p 𝒥 → ℐ ⊆ 𝒥 := by
    intro 𝒥 h𝒥_fin h𝒥_cov I hIℐ
    have hI_sub : (I : Set P) ⊆ Set.Iio p := by
      rw [hℐ_cov]
      exact Set.subset_biUnion_of_mem hIℐ
    obtain ⟨J, hJ𝒥, hIJ⟩ := exists_le_of_finite_isLowerCovering hI_sub h𝒥_fin h𝒥_cov
    have hJ_sub : (J : Set P) ⊆ Set.Iio p := by
      rw [h𝒥_cov]
      exact Set.subset_biUnion_of_mem hJ𝒥
    obtain ⟨I', hI'ℐ, hJI'⟩ := exists_le_of_finite_isLowerCovering hJ_sub hℐ_fin hℐ_cov
    by_cases hII' : I = I'
    · subst hII'
      exact le_antisymm hIJ hJI' ▸ hJ𝒥
    · exfalso
      let ℐ' : Set (Order.Ideal P) := ℐ \ {I}
      have hℐ'_ssub : ℐ' ⊂ ℐ :=
        ⟨Set.sdiff_subset, fun hsub ↦ (hsub hIℐ).2 rfl⟩
      have hℐ'_fin : ℐ'.Finite := hℐ_fin.subset Set.sdiff_subset
      have hℐ'_cov : IsLowerCovering p ℐ' := by
        rw [isLowerCovering_iff]
        ext y
        refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
        · rw [hℐ_cov] at hy
          obtain ⟨K, hKℐ, hyK⟩ := Set.mem_iUnion₂.mp hy
          by_cases hKI : K = I
          · subst hKI
            exact Set.mem_iUnion₂.mpr ⟨I', ⟨hI'ℐ, Ne.symm hII'⟩, hJI' (hIJ hyK)⟩
          · exact Set.mem_iUnion₂.mpr ⟨K, ⟨hKℐ, hKI⟩, hyK⟩
        · obtain ⟨K, ⟨hKℐ, _⟩, hyK⟩ := Set.mem_iUnion₂.mp hy
          rw [hℐ_cov]
          exact Set.mem_iUnion₂.mpr ⟨K, hKℐ, hyK⟩
      have hlt_card : ℐ'.ncard < k :=
        (Set.ncard_lt_ncard hℐ'_ssub hℐ_fin).trans_eq hℐ_card
      exact Nat.find_min hex hlt_card ⟨ℐ', hℐ'_fin, hℐ'_cov, rfl⟩
  refine ⟨ℐ, ⟨hℐ_fin, hℐ_cov, hleast⟩, ?_⟩
  rintro ℐ₂ ⟨hℐ₂_fin, hℐ₂_cov, hleast₂⟩
  exact Set.Subset.antisymm (hleast₂ ℐ hℐ_fin hℐ_cov) (hleast ℐ₂ hℐ₂_fin hℐ₂_cov)

/-- Product preservation of `Order.IsAntichainTopFree`: if `1 ≤ n`, `1 ≤ m`, `P` is
$\mathcal{J}(n)$-free, and `Q` is $\mathcal{J}(m)$-free, then `P × Q` is
$\mathcal{J}(n + m - 1)$-free. -/
theorem IsAntichainTopFree.prod {P Q : Type*} [SemilatticeSup P] [SemilatticeSup Q] {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hP : IsAntichainTopFree P n) (hQ : IsAntichainTopFree Q m) :
    IsAntichainTopFree (P × Q) (n + m - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hnm : n' + 1 + (m' + 1) - 1 = (n' + m') + 1 := by omega
  rw [hnm, isAntichainTopFree_succ_iff_exists_isLowerCovering]
  rintro ⟨p, q⟩
  obtain ⟨a, ha, I, hI⟩ := hP.exists_fin_isLowerCovering p
  obtain ⟨b, hb, J, hJ⟩ := hQ.exists_fin_isLowerCovering q
  let ℐ₁ : Set (Order.Ideal (P × Q)) :=
    Set.range fun i : Fin a ↦ (I i).prod (Order.Ideal.principal q)
  let ℐ₂ : Set (Order.Ideal (P × Q)) :=
    Set.range fun j : Fin b ↦ (Order.Ideal.principal p).prod (J j)
  refine ⟨ℐ₁ ∪ ℐ₂, (Set.finite_range _).union (Set.finite_range _), ?_, ?_⟩
  · calc (ℐ₁ ∪ ℐ₂).ncard ≤ ℐ₁.ncard + ℐ₂.ncard :=
          Set.ncard_union_le ℐ₁ ℐ₂
      _ ≤ Fintype.card (Fin a) + Fintype.card (Fin b) :=
          Nat.add_le_add (ncard_range_le_card _) (ncard_range_le_card _)
      _ = a + b := by simp
      _ ≤ n' + m' := Nat.add_le_add ha hb
  · rw [isLowerCovering_iff]
    ext ⟨x, y⟩
    rw [Set.mem_Iio, Prod.lt_iff, Set.biUnion_union]
    dsimp only [ℐ₁, ℐ₂]
    rw [Set.biUnion_range, Set.biUnion_range, Set.mem_union, Set.mem_iUnion, Set.mem_iUnion]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨hxp, hyq⟩ | ⟨hxp, hyq⟩
      · have hxU : x ∈ ⋃ i : Fin a, (I i : Set P) := hI ▸ hxp
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxU
        exact Or.inl ⟨i, Order.Ideal.mem_prod_iff.mpr ⟨hxi, hyq⟩⟩
      · have hyU : y ∈ ⋃ j : Fin b, (J j : Set Q) := hJ ▸ hyq
        obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hyU
        exact Or.inr ⟨j, Order.Ideal.mem_prod_iff.mpr ⟨hxp, hyj⟩⟩
    · rcases h with ⟨i, hxy⟩ | ⟨j, hxy⟩
      · obtain ⟨hxi, hyq⟩ := Order.Ideal.mem_prod_iff.mp hxy
        refine Or.inl ⟨?_, hyq⟩
        change x ∈ Set.Iio p
        rw [hI]
        exact Set.mem_iUnion.mpr ⟨i, hxi⟩
      · obtain ⟨hxp, hyj⟩ := Order.Ideal.mem_prod_iff.mp hxy
        refine Or.inr ⟨hxp, ?_⟩
        change y ∈ Set.Iio q
        rw [hJ]
        exact Set.mem_iUnion.mpr ⟨j, hyj⟩

end Order

end LowerCoverings

section SeparationWitnesses

namespace Order

/-- Positive witness: `ℚ` is $\mathcal{J}(2)$-free (`Order.IsAntichainTopFree ℚ 2`). -/
theorem isAntichainTopFree_rat_two : IsAntichainTopFree ℚ 2 :=
  isAntichainTopFree_two_iff_isTotal.mpr inferInstance

/-- Non-tautology witness: `ℚ` is not $\mathcal{J}(1)$-free. -/
theorem not_isAntichainTopFree_rat_one : ¬ IsAntichainTopFree ℚ 1 := by
  rw [isAntichainTopFree_one_iff]
  exact not_subsingleton ℚ

/-- Dense-order witness: `ℚ` has zero lower covers (`∀ q r : ℚ, ¬ (r ⋖ q)`), separating lower
covers from finite lower coverings (`Order.IsAntichainTopFree ℚ 2`). -/
theorem not_covBy_rat (q r : ℚ) : ¬ (r ⋖ q) := by
  intro h
  obtain ⟨x, hrx, hxq⟩ := exists_between h.lt
  exact h.2 hrx hxq

/-- Non-tautology witness: the five-element modular diamond `ModularM (Fin 3)` ($\mathcal{M}_3$) is
not $\mathcal{J}(3)$-free (even though it has exact breadth `2`). -/
theorem not_isAntichainTopFree_modularM_fin_three_three :
    ¬ IsAntichainTopFree (ModularM (Fin 3)) 3 := by
  rw [isAntichainTopFree_iff_forall_tuple]
  push Not
  refine ⟨.top, ModularM.atom, fun i j hij ↦ ModularM.atom_sup_atom_of_ne hij, ?_⟩
  intro i h
  cases h

/-- Positive witness: the five-element modular diamond `ModularM (Fin 3)` ($\mathcal{M}_3$) is
$\mathcal{J}(4)$-free (`Order.IsAntichainTopFree (ModularM (Fin 3)) 4`). -/
theorem isAntichainTopFree_modularM_fin_three_four :
    IsAntichainTopFree (ModularM (Fin 3)) 4 := by
  rw [isAntichainTopFree_iff_forall_tuple]
  intro x f hsup
  by_contra! hne
  have hlt : ∀ i : Fin 4, f i < x := fun i ↦
    let ⟨j, hij⟩ := exists_fin_ne i
    lt_of_le_of_ne (le_sup_left.trans_eq (hsup i j hij)) (hne i)
  rcases x with _ | k | _
  · rcases ModularM.le_def.mp (hlt 0).le with h | h | h
    · exact (hne 0 h).elim
    · cases h
    · exact (hne 0 h).elim
  · have hbot : ∀ i : Fin 4, f i = .bot := fun i ↦ by
      rcases ModularM.le_def.mp (hlt i).le with h | h | h
      · exact h
      · cases h
      · exact (hne i h).elim
    have h01 := hsup 0 1 (by decide)
    rw [hbot 0, hbot 1, ModularM.bot_sup] at h01
    cases h01
  · have hatom : ∀ i : Fin 4, ∃ a : Fin 3, f i = .atom a := by
      intro i
      rcases hi : f i with _ | a | _
      · exfalso
        obtain ⟨j, hij⟩ := exists_fin_ne i
        have htop := hsup i j hij
        rw [hi, ModularM.bot_sup] at htop
        exact hne j htop
      · exact ⟨a, rfl⟩
      · exact (hne i hi).elim
    let g : Fin 4 → Fin 3 := fun i ↦ (hatom i).choose
    obtain ⟨i, j, hij, hgij⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by decide)
    have hfi : f i = .atom (g i) := (hatom i).choose_spec
    have hfj : f j = .atom (g i) := by rw [hgij]; exact (hatom j).choose_spec
    have htop := hsup i j hij
    rw [hfi, hfj, sup_idem] at htop
    cases htop

end Order

end SeparationWitnesses
