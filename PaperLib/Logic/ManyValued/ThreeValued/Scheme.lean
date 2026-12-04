module

public import PaperLib.Logic.ManyValued.ThreeValued

/-!
# Classification of Boolean Normal, Informationally Monotonic Three-Valued Schemes

This module extends `PaperLib.Logic.ManyValued.ThreeValued` with classical-value equivalences,
strict/tolerant designated truth-value sets on `KleeneThreeChain`, forced non-classical truth-table
entries, the four Kleene conjunction/disjunction families (`ConjKind`, `DisjKind`), and the
complete $16$-scheme classification of Boolean normal, informationally monotonic three-valued
schemes under standard Lean axioms:

1. **Classical values, involution symmetries, and strict/tolerant sets on `KleeneThreeChain`**:
   - Maximal stability under Fitting's information order
     (`PaperLib.KleeneThreeChain.eq_of_ne_mid_of_fittingLE`), De Morgan involution characterizations
     and order symmetry (`PaperLib.KleeneThreeChain.inv_eq_mid_iff`,
     `PaperLib.KleeneThreeChain.inv_eq_top_iff`, `PaperLib.KleeneThreeChain.inv_eq_bot_iff`,
     `PaperLib.KleeneThreeChain.inv_fittingLE_inv_iff`), and the canonical equivalence
     `PaperLib.KleeneThreeChain.classicalEquivBool` between `{x : KleeneThreeChain //
     IsBooleanVal x}` and `Bool`.
   - Strict truth set `PaperLib.KleeneThreeChain.strictSet` ($\{1\}$) and tolerant truth set
     `PaperLib.KleeneThreeChain.tolerantSet` ($\{1, \tfrac{1}{2}\}$), bridging to
     `KleeneThreeChain.IsDesignated` and characterizing the truth order $\le$ on `KleeneThreeChain`
     (`PaperLib.KleeneThreeChain.le_iff_strictSet_and_tolerantSet`).
2. **Forced non-classical entries and unsettled-cell dichotomies on `ThreeValuedScheme`**:
   - Boolean-cell evaluation lemmas for `IsBooleanNormal` schemes and monotonicity helpers for
     `IsMonotonic` schemes.
   - Forced non-classical entries (`negOp_eq_inv`, `negOp_mid`, `conjOp_top_mid`, `conjOp_mid_top`,
     `conjOp_mid_mid`, `disjOp_bot_mid`, `disjOp_mid_bot`, `disjOp_mid_mid`) and the four
     unsettled-cell dichotomies under Boolean normality and informational monotonicity.
3. **Kleene conjunction/disjunction families and the $16$-scheme classification**:
   - Strong, Weak, Left-Middle, and Right-Middle Kleene conjunction
     (`PaperLib.ThreeValuedLogic.ThreeValuedScheme.ConjKind`) and disjunction
     (`PaperLib.ThreeValuedLogic.ThreeValuedScheme.DisjKind`) truth tables, paired schemes
     `PaperLib.ThreeValuedLogic.ThreeValuedScheme.ofKinds`, the Right-Middle Kleene scheme
     `PaperLib.ThreeValuedLogic.ThreeValuedScheme.rightMiddleKleeneScheme`, and exact bridges to
     `strongKleeneScheme`, `weakKleeneScheme`, and `lispScheme`.
   - Exhaustive bijection `PaperLib.ThreeValuedLogic.ThreeValuedScheme.equivConjDisjKind` between
     Boolean normal monotonic schemes and `ConjKind × DisjKind`, yielding exact cardinality $16$
     (`PaperLib.ThreeValuedLogic.ThreeValuedScheme.card_booleanNormal_monotonic`), together with
     independence witnesses for Boolean normality and informational monotonicity.

## Main definitions

- `PaperLib.KleeneThreeChain.classicalEquivBool`: canonical equivalence between the subtype of
  Boolean truth values in `KleeneThreeChain` and `Bool`.
- `PaperLib.KleeneThreeChain.strictSet`, `PaperLib.KleeneThreeChain.tolerantSet`: strict ($\{1\}$)
  and tolerant ($\{1, \tfrac{1}{2}\}$) designated truth-value sets on `KleeneThreeChain`.
- `PaperLib.ThreeValuedLogic.ThreeValuedScheme.ConjKind`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.DisjKind`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.ofKinds`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.rightMiddleKleeneScheme`: the four Kleene
  conjunction and disjunction kinds, paired schemes, and the Right-Middle Kleene scheme.
- `PaperLib.ThreeValuedLogic.ThreeValuedScheme.conjKindOfScheme`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.disjKindOfScheme`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.equivConjDisjKind`: inverse extraction maps and
  bijection classifying Boolean normal monotonic three-valued schemes.

## Main results

- `PaperLib.KleeneThreeChain.le_iff_strictSet_and_tolerantSet`: truth-order characterization on
  `KleeneThreeChain` in terms of strict and tolerant designated truth sets.
- `PaperLib.ThreeValuedLogic.ThreeValuedScheme.negOp_eq_inv`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.conjOp_top_mid`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.conjOp_mid_top`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.conjOp_mid_mid`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.disjOp_bot_mid`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.disjOp_mid_bot`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.disjOp_mid_mid`: forced truth-table entries under
  Boolean normality and informational monotonicity.
- `PaperLib.ThreeValuedLogic.ThreeValuedScheme.isBooleanNormal_and_isMonotonic_iff_exists_ofKinds`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.card_booleanNormal_monotonic`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.exists_isBooleanNormal_and_not_isMonotonic`,
  `PaperLib.ThreeValuedLogic.ThreeValuedScheme.exists_isMonotonic_and_not_isBooleanNormal`:
  complete $16$-scheme classification and independence witnesses under standard Lean axioms.

## References

- B. Da Ré, D. Szmuc, E. Chemla, and P. Égré, *On three-valued presentations of classical logic*,
  The Review of Symbolic Logic **17** (2024), no. 3, 682–704, `DOI: 10.1017/s1755020323000114`.
- P. Cobreros, P. Égré, D. Ripley, and R. van Rooij, *Tolerant, Classical, Strict*, Journal of
  Philosophical Logic **41** (2012), no. 2, 347–385, `DOI: 10.1007/s10992-010-9165-z`.
- S. C. Kleene, *Introduction to Metamathematics*, North-Holland, 1952.
- D. A. Bochvar, *On a three-valued logical calculus and its application to the analysis of the
  paradoxes of the classical extended functional calculus*, History and Philosophy of Logic (1981),
  `DOI: 10.1080/01445348108837023`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, `ISBN 0-521-78451-4`, `DOI: 10.1017/cbo9780511809088`.
-/

public section

namespace PaperLib

namespace KleeneThreeChain

/-! ### Fitting information order symmetries, Boolean values, and strict/tolerant sets -/

/-- Any classical (non-middle) truth value is maximal under `KleeneThreeChain.fittingLE`: if
$x \neq \tfrac{1}{2}$ and $x \le_I y$, then $x = y$. -/
theorem eq_of_ne_mid_of_fittingLE {x y : KleeneThreeChain} (hx : x ≠ .mid) (hxy : fittingLE x y) :
    x = y :=
  hxy.resolve_left hx

/-- The Kleene involution fixes `KleeneThreeChain.mid` as its unique fixed point. -/
@[simp, grind =]
theorem inv_eq_mid_iff (x : KleeneThreeChain) : x.inv = .mid ↔ x = .mid := by
  cases x <;> decide

/-- The Kleene involution sends `KleeneThreeChain.bot` to `KleeneThreeChain.top` and conversely. -/
@[simp, grind =]
theorem inv_eq_top_iff (x : KleeneThreeChain) : x.inv = .top ↔ x = .bot := by
  cases x <;> decide

/-- The Kleene involution sends `KleeneThreeChain.top` to `KleeneThreeChain.bot` and conversely. -/
@[simp, grind =]
theorem inv_eq_bot_iff (x : KleeneThreeChain) : x.inv = .bot ↔ x = .top := by
  cases x <;> decide

/-- The Kleene involution is an order automorphism of Fitting's information order `fittingLE`. -/
@[simp, grind =]
theorem inv_fittingLE_inv_iff (x y : KleeneThreeChain) :
    fittingLE x.inv y.inv ↔ fittingLE x y := by
  cases x <;> cases y <;> decide

/-- `KleeneThreeChain.bot` is a Boolean (classical) truth value. -/
@[simp]
theorem isBooleanVal_bot : IsBooleanVal .bot :=
  Or.inr rfl

/-- `KleeneThreeChain.top` is a Boolean (classical) truth value. -/
@[simp]
theorem isBooleanVal_top : IsBooleanVal .top :=
  Or.inl rfl

/-- A truth value in `KleeneThreeChain` is Boolean if and only if it equals `KleeneThreeChain.bot`
or `KleeneThreeChain.top`. -/
@[grind =]
theorem isBooleanVal_iff_eq_bot_or_top (x : KleeneThreeChain) :
    IsBooleanVal x ↔ x = .bot ∨ x = .top := by
  cases x <;> decide

/-- `KleeneThreeChain.fromBool` equals `KleeneThreeChain.top` if and only if the input is `true`. -/
@[simp, grind =]
theorem fromBool_eq_top_iff (b : Bool) : fromBool b = .top ↔ b = true := by
  cases b <;> decide

/-- `KleeneThreeChain.fromBool` equals `KleeneThreeChain.bot` if and only if the input is
`false`. -/
@[simp, grind =]
theorem fromBool_eq_bot_iff (b : Bool) : fromBool b = .bot ↔ b = false := by
  cases b <;> decide

/-- Every image of `KleeneThreeChain.fromBool` is distinct from `KleeneThreeChain.mid`. -/
@[simp]
theorem fromBool_ne_mid (b : Bool) : fromBool b ≠ .mid := by
  cases b <;> decide

/-- Every Boolean element of `KleeneThreeChain` lies in the image of `KleeneThreeChain.fromBool`. -/
theorem eq_fromBool_of_isBooleanVal {x : KleeneThreeChain} (hx : IsBooleanVal x) :
    ∃ b : Bool, x = fromBool b := by
  rcases (isBooleanVal_iff_eq_bot_or_top x).mp hx with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- Canonical equivalence between the subtype of Boolean truth values in `KleeneThreeChain` and
`Bool`. -/
@[expose] def classicalEquivBool : {x : KleeneThreeChain // IsBooleanVal x} ≃ Bool where
  toFun x := match x.1 with
    | .top => true
    | .bot => false
    | .mid => false
  invFun b := ⟨fromBool b, isBooleanVal_fromBool b⟩
  left_inv := by
    rintro ⟨x, hx⟩
    cases x with
    | bot => rfl
    | mid => exact absurd hx not_isBooleanVal_mid
    | top => rfl
  right_inv b := by
    cases b <;> rfl

/-- Evaluation of `KleeneThreeChain.classicalEquivBool` on `KleeneThreeChain.top`. -/
@[simp, grind =]
theorem classicalEquivBool_apply_top :
    classicalEquivBool ⟨.top, isBooleanVal_top⟩ = true :=
  rfl

/-- Evaluation of `KleeneThreeChain.classicalEquivBool` on `KleeneThreeChain.bot`. -/
@[simp, grind =]
theorem classicalEquivBool_apply_bot :
    classicalEquivBool ⟨.bot, isBooleanVal_bot⟩ = false :=
  rfl

/-- Evaluation of `KleeneThreeChain.classicalEquivBool` on `KleeneThreeChain.fromBool`. -/
@[simp, grind =]
theorem classicalEquivBool_apply_fromBool (b : Bool) :
    classicalEquivBool ⟨fromBool b, isBooleanVal_fromBool b⟩ = b :=
  classicalEquivBool.right_inv b

/-- Underlying truth value of the inverse of `KleeneThreeChain.classicalEquivBool`. -/
theorem classicalEquivBool_symm_apply_coe (b : Bool) :
    (classicalEquivBool.symm b : KleeneThreeChain) = fromBool b :=
  rfl

/-- Evaluation of `KleeneThreeChain.classicalEquivBool.symm` on a Boolean `b`. -/
@[simp, grind =]
theorem classicalEquivBool_symm_apply (b : Bool) :
    classicalEquivBool.symm b = ⟨fromBool b, isBooleanVal_fromBool b⟩ :=
  rfl

/-- The strict designated truth-value set $\{1\}$ on `KleeneThreeChain`. -/
@[expose] def strictSet : Set KleeneThreeChain :=
  {.top}

/-- The tolerant designated truth-value set $\{1, \tfrac{1}{2}\}$ on `KleeneThreeChain`. -/
@[expose] def tolerantSet : Set KleeneThreeChain :=
  {.top, .mid}

/-- Membership in `KleeneThreeChain.strictSet` is equality with `KleeneThreeChain.top`. -/
@[simp, grind =]
theorem mem_strictSet_iff (x : KleeneThreeChain) : x ∈ strictSet ↔ x = .top :=
  Set.mem_singleton_iff

/-- Membership in `KleeneThreeChain.tolerantSet` is inequality with `KleeneThreeChain.bot`. -/
@[simp, grind =]
theorem mem_tolerantSet_iff (x : KleeneThreeChain) : x ∈ tolerantSet ↔ x ≠ .bot := by
  cases x <;> simp [tolerantSet]

/-- Explicit disjunctive characterization of `KleeneThreeChain.tolerantSet`. -/
@[grind =]
theorem mem_tolerantSet_iff_eq (x : KleeneThreeChain) :
    x ∈ tolerantSet ↔ x = .top ∨ x = .mid := by
  cases x <;> simp [tolerantSet]

/-- `KleeneThreeChain.tolerantSet` coincides with the paraconsistent designated predicate
`KleeneThreeChain.IsDesignated`. -/
theorem mem_tolerantSet_iff_isDesignated (x : KleeneThreeChain) :
    x ∈ tolerantSet ↔ x.IsDesignated := by
  rw [mem_tolerantSet_iff_eq, _root_.KleeneThreeChain.isDesignated_iff]

/-- Every strictly designated truth value is tolerantly designated. -/
theorem strictSet_subset_tolerantSet : strictSet ⊆ tolerantSet := by
  intro x hx
  rw [mem_strictSet_iff] at hx
  subst hx
  simp

/-- A Boolean truth value embedded via `KleeneThreeChain.fromBool` is strictly designated if and
only if it is `true`. -/
theorem fromBool_mem_strictSet_iff (b : Bool) : fromBool b ∈ strictSet ↔ b = true := by
  simp

/-- A Boolean truth value embedded via `KleeneThreeChain.fromBool` is tolerantly designated if and
only if it is `true`. -/
theorem fromBool_mem_tolerantSet_iff (b : Bool) : fromBool b ∈ tolerantSet ↔ b = true := by
  cases b <;> simp

/-- Truth-order characterization on `KleeneThreeChain` in terms of `strictSet` and `tolerantSet`:
$x \le y$ holds if and only if strict truth of $x$ implies strict truth of $y$ and tolerant truth
of $x$ implies tolerant truth of $y$. -/
theorem le_iff_strictSet_and_tolerantSet (x y : KleeneThreeChain) :
    x ≤ y ↔ (x ∈ strictSet → y ∈ strictSet) ∧ (x ∈ tolerantSet → y ∈ tolerantSet) := by
  rw [mem_strictSet_iff, mem_strictSet_iff, mem_tolerantSet_iff, mem_tolerantSet_iff]
  cases x <;> cases y <;> decide

end KleeneThreeChain

/-! ### Boolean-cell lemmas, forced entries, and Kleene scheme classification -/

namespace ThreeValuedLogic

namespace ThreeValuedScheme

namespace IsBooleanNormal

variable {X : ThreeValuedScheme}

/-- In a Boolean normal scheme, `negOp` commutes with `KleeneThreeChain.fromBool` and Boolean
negation. -/
theorem negOp_fromBool (hbn : X.IsBooleanNormal) (b : Bool) :
    X.negOp (KleeneThreeChain.fromBool b) = KleeneThreeChain.fromBool (!b) :=
  hbn.negOp b

/-- In a Boolean normal scheme, `conjOp` commutes with `KleeneThreeChain.fromBool` and Boolean
conjunction. -/
theorem conjOp_fromBool (hbn : X.IsBooleanNormal) (b₁ b₂ : Bool) :
    X.conjOp (KleeneThreeChain.fromBool b₁) (KleeneThreeChain.fromBool b₂) =
      KleeneThreeChain.fromBool (b₁ && b₂) :=
  hbn.conjOp b₁ b₂

/-- In a Boolean normal scheme, `disjOp` commutes with `KleeneThreeChain.fromBool` and Boolean
disjunction. -/
theorem disjOp_fromBool (hbn : X.IsBooleanNormal) (b₁ b₂ : Bool) :
    X.disjOp (KleeneThreeChain.fromBool b₁) (KleeneThreeChain.fromBool b₂) =
      KleeneThreeChain.fromBool (b₁ || b₂) :=
  hbn.disjOp b₁ b₂

/-- Classical evaluation $f_\neg(1) = 0$ in a Boolean normal scheme. -/
theorem negOp_top (hbn : X.IsBooleanNormal) : X.negOp .top = .bot :=
  hbn.negOp_fromBool true

/-- Classical evaluation $f_\neg(0) = 1$ in a Boolean normal scheme. -/
theorem negOp_bot (hbn : X.IsBooleanNormal) : X.negOp .bot = .top :=
  hbn.negOp_fromBool false

/-- Classical evaluation $f_\wedge(1, 1) = 1$ in a Boolean normal scheme. -/
theorem conjOp_top_top (hbn : X.IsBooleanNormal) : X.conjOp .top .top = .top :=
  hbn.conjOp_fromBool true true

/-- Classical evaluation $f_\wedge(1, 0) = 0$ in a Boolean normal scheme. -/
theorem conjOp_top_bot (hbn : X.IsBooleanNormal) : X.conjOp .top .bot = .bot :=
  hbn.conjOp_fromBool true false

/-- Classical evaluation $f_\wedge(0, 1) = 0$ in a Boolean normal scheme. -/
theorem conjOp_bot_top (hbn : X.IsBooleanNormal) : X.conjOp .bot .top = .bot :=
  hbn.conjOp_fromBool false true

/-- Classical evaluation $f_\wedge(0, 0) = 0$ in a Boolean normal scheme. -/
theorem conjOp_bot_bot (hbn : X.IsBooleanNormal) : X.conjOp .bot .bot = .bot :=
  hbn.conjOp_fromBool false false

/-- Classical evaluation $f_\vee(1, 1) = 1$ in a Boolean normal scheme. -/
theorem disjOp_top_top (hbn : X.IsBooleanNormal) : X.disjOp .top .top = .top :=
  hbn.disjOp_fromBool true true

/-- Classical evaluation $f_\vee(1, 0) = 1$ in a Boolean normal scheme. -/
theorem disjOp_top_bot (hbn : X.IsBooleanNormal) : X.disjOp .top .bot = .top :=
  hbn.disjOp_fromBool true false

/-- Classical evaluation $f_\vee(0, 1) = 1$ in a Boolean normal scheme. -/
theorem disjOp_bot_top (hbn : X.IsBooleanNormal) : X.disjOp .bot .top = .top :=
  hbn.disjOp_fromBool false true

/-- Classical evaluation $f_\vee(0, 0) = 0$ in a Boolean normal scheme. -/
theorem disjOp_bot_bot (hbn : X.IsBooleanNormal) : X.disjOp .bot .bot = .bot :=
  hbn.disjOp_fromBool false false

/-- In a Boolean normal scheme, `negOp` preserves Boolean truth values. -/
theorem isBooleanVal_negOp (hbn : X.IsBooleanNormal) {x : KleeneThreeChain}
    (hx : KleeneThreeChain.IsBooleanVal x) : KleeneThreeChain.IsBooleanVal (X.negOp x) := by
  obtain ⟨b, rfl⟩ := KleeneThreeChain.eq_fromBool_of_isBooleanVal hx
  rw [hbn.negOp_fromBool]
  exact KleeneThreeChain.isBooleanVal_fromBool (!b)

/-- In a Boolean normal scheme, `conjOp` preserves Boolean truth values. -/
theorem isBooleanVal_conjOp (hbn : X.IsBooleanNormal) {x y : KleeneThreeChain}
    (hx : KleeneThreeChain.IsBooleanVal x) (hy : KleeneThreeChain.IsBooleanVal y) :
    KleeneThreeChain.IsBooleanVal (X.conjOp x y) := by
  obtain ⟨b₁, rfl⟩ := KleeneThreeChain.eq_fromBool_of_isBooleanVal hx
  obtain ⟨b₂, rfl⟩ := KleeneThreeChain.eq_fromBool_of_isBooleanVal hy
  rw [hbn.conjOp_fromBool]
  exact KleeneThreeChain.isBooleanVal_fromBool (b₁ && b₂)

/-- In a Boolean normal scheme, `disjOp` preserves Boolean truth values. -/
theorem isBooleanVal_disjOp (hbn : X.IsBooleanNormal) {x y : KleeneThreeChain}
    (hx : KleeneThreeChain.IsBooleanVal x) (hy : KleeneThreeChain.IsBooleanVal y) :
    KleeneThreeChain.IsBooleanVal (X.disjOp x y) := by
  obtain ⟨b₁, rfl⟩ := KleeneThreeChain.eq_fromBool_of_isBooleanVal hx
  obtain ⟨b₂, rfl⟩ := KleeneThreeChain.eq_fromBool_of_isBooleanVal hy
  rw [hbn.disjOp_fromBool]
  exact KleeneThreeChain.isBooleanVal_fromBool (b₁ || b₂)

end IsBooleanNormal

/-- Informational monotonicity of `negOp` in a monotonic scheme. -/
theorem IsMonotonic.negOp_fittingLE {X : ThreeValuedScheme} (hmono : X.IsMonotonic)
    {x y : KleeneThreeChain} (hxy : KleeneThreeChain.fittingLE x y) :
    KleeneThreeChain.fittingLE (X.negOp x) (X.negOp y) :=
  hmono.negOp x y hxy

/-- Informational monotonicity of `conjOp` in a monotonic scheme. -/
theorem IsMonotonic.conjOp_fittingLE {X : ThreeValuedScheme} (hmono : X.IsMonotonic)
    {x₁ x₂ y₁ y₂ : KleeneThreeChain}
    (hx : KleeneThreeChain.fittingLE x₁ x₂) (hy : KleeneThreeChain.fittingLE y₁ y₂) :
    KleeneThreeChain.fittingLE (X.conjOp x₁ y₁) (X.conjOp x₂ y₂) :=
  hmono.conjOp x₁ x₂ y₁ y₂ hx hy

/-- Informational monotonicity of `disjOp` in a monotonic scheme. -/
theorem IsMonotonic.disjOp_fittingLE {X : ThreeValuedScheme} (hmono : X.IsMonotonic)
    {x₁ x₂ y₁ y₂ : KleeneThreeChain}
    (hx : KleeneThreeChain.fittingLE x₁ x₂) (hy : KleeneThreeChain.fittingLE y₁ y₂) :
    KleeneThreeChain.fittingLE (X.disjOp x₁ y₁) (X.disjOp x₂ y₂) :=
  hmono.disjOp x₁ x₂ y₁ y₂ hx hy

/-! ### Forced truth-table entries and unsettled-cell dichotomies -/

private lemma eq_mid_of_fittingLE_top_and_bot {z : KleeneThreeChain}
    (ht : KleeneThreeChain.fittingLE z .top) (hb : KleeneThreeChain.fittingLE z .bot) :
    z = .mid := by
  cases z with
  | bot => cases ht <;> contradiction
  | mid => rfl
  | top => cases hb <;> contradiction

private lemma eq_bot_or_mid_of_fittingLE_bot {z : KleeneThreeChain}
    (hb : KleeneThreeChain.fittingLE z .bot) : z = .bot ∨ z = .mid := by
  rcases hb with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma eq_mid_or_top_of_fittingLE_top {z : KleeneThreeChain}
    (ht : KleeneThreeChain.fittingLE z .top) : z = .mid ∨ z = .top := by
  rcases ht with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In any Boolean normal monotonic scheme, $f_\neg(\tfrac{1}{2}) = \tfrac{1}{2}$. -/
theorem negOp_mid {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.negOp .mid = .mid :=
  eq_mid_of_fittingLE_top_and_bot
    (hbn.negOp_bot ▸ hmono.negOp_fittingLE (KleeneThreeChain.mid_fittingLE .bot))
    (hbn.negOp_top ▸ hmono.negOp_fittingLE (KleeneThreeChain.mid_fittingLE .top))

/-- In any Boolean normal monotonic scheme, `X.negOp` coincides with `KleeneThreeChain.inv`. -/
theorem negOp_eq_inv {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.negOp = KleeneThreeChain.inv := by
  funext x
  cases x with
  | bot => exact hbn.negOp_bot
  | mid => exact negOp_mid hbn hmono
  | top => exact hbn.negOp_top

/-- In any Boolean normal monotonic scheme, $f_\wedge(1, \tfrac{1}{2}) = \tfrac{1}{2}$. -/
theorem conjOp_top_mid {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.conjOp .top .mid = .mid :=
  eq_mid_of_fittingLE_top_and_bot
    (by have h := hmono.conjOp_fittingLE (KleeneThreeChain.fittingLE_refl .top)
          (KleeneThreeChain.mid_fittingLE .top)
        rwa [hbn.conjOp_top_top] at h)
    (by have h := hmono.conjOp_fittingLE (KleeneThreeChain.fittingLE_refl .top)
          (KleeneThreeChain.mid_fittingLE .bot)
        rwa [hbn.conjOp_top_bot] at h)

/-- In any Boolean normal monotonic scheme, $f_\wedge(\tfrac{1}{2}, 1) = \tfrac{1}{2}$. -/
theorem conjOp_mid_top {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.conjOp .mid .top = .mid :=
  eq_mid_of_fittingLE_top_and_bot
    (by have h := hmono.conjOp_fittingLE (KleeneThreeChain.mid_fittingLE .top)
          (KleeneThreeChain.fittingLE_refl .top)
        rwa [hbn.conjOp_top_top] at h)
    (by have h := hmono.conjOp_fittingLE (KleeneThreeChain.mid_fittingLE .bot)
          (KleeneThreeChain.fittingLE_refl .top)
        rwa [hbn.conjOp_bot_top] at h)

/-- In any Boolean normal monotonic scheme,
$f_\wedge(\tfrac{1}{2}, \tfrac{1}{2}) = \tfrac{1}{2}$. -/
theorem conjOp_mid_mid {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.conjOp .mid .mid = .mid :=
  eq_mid_of_fittingLE_top_and_bot
    (by have h := hmono.conjOp_fittingLE (KleeneThreeChain.mid_fittingLE .top)
          (KleeneThreeChain.mid_fittingLE .top)
        rwa [hbn.conjOp_top_top] at h)
    (by have h := hmono.conjOp_fittingLE (KleeneThreeChain.mid_fittingLE .bot)
          (KleeneThreeChain.mid_fittingLE .bot)
        rwa [hbn.conjOp_bot_bot] at h)

/-- In any Boolean normal monotonic scheme, $f_\vee(0, \tfrac{1}{2}) = \tfrac{1}{2}$. -/
theorem disjOp_bot_mid {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.disjOp .bot .mid = .mid :=
  eq_mid_of_fittingLE_top_and_bot
    (by have h := hmono.disjOp_fittingLE (KleeneThreeChain.fittingLE_refl .bot)
          (KleeneThreeChain.mid_fittingLE .top)
        rwa [hbn.disjOp_bot_top] at h)
    (by have h := hmono.disjOp_fittingLE (KleeneThreeChain.fittingLE_refl .bot)
          (KleeneThreeChain.mid_fittingLE .bot)
        rwa [hbn.disjOp_bot_bot] at h)

/-- In any Boolean normal monotonic scheme, $f_\vee(\tfrac{1}{2}, 0) = \tfrac{1}{2}$. -/
theorem disjOp_mid_bot {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.disjOp .mid .bot = .mid :=
  eq_mid_of_fittingLE_top_and_bot
    (by have h := hmono.disjOp_fittingLE (KleeneThreeChain.mid_fittingLE .top)
          (KleeneThreeChain.fittingLE_refl .bot)
        rwa [hbn.disjOp_top_bot] at h)
    (by have h := hmono.disjOp_fittingLE (KleeneThreeChain.mid_fittingLE .bot)
          (KleeneThreeChain.fittingLE_refl .bot)
        rwa [hbn.disjOp_bot_bot] at h)

/-- In any Boolean normal monotonic scheme,
$f_\vee(\tfrac{1}{2}, \tfrac{1}{2}) = \tfrac{1}{2}$. -/
theorem disjOp_mid_mid {X : ThreeValuedScheme} (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.disjOp .mid .mid = .mid :=
  eq_mid_of_fittingLE_top_and_bot
    (by have h := hmono.disjOp_fittingLE (KleeneThreeChain.mid_fittingLE .top)
          (KleeneThreeChain.mid_fittingLE .top)
        rwa [hbn.disjOp_top_top] at h)
    (by have h := hmono.disjOp_fittingLE (KleeneThreeChain.mid_fittingLE .bot)
          (KleeneThreeChain.mid_fittingLE .bot)
        rwa [hbn.disjOp_bot_bot] at h)

/-- In any Boolean normal monotonic scheme, $f_\wedge(0, \tfrac{1}{2}) \in \{0, \tfrac{1}{2}\}$. -/
theorem conjOp_bot_mid_eq_bot_or_mid {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.conjOp .bot .mid = .bot ∨ X.conjOp .bot .mid = .mid :=
  eq_bot_or_mid_of_fittingLE_bot
    (by have h := hmono.conjOp_fittingLE (KleeneThreeChain.fittingLE_refl .bot)
          (KleeneThreeChain.mid_fittingLE .bot)
        rwa [hbn.conjOp_bot_bot] at h)

/-- In any Boolean normal monotonic scheme, $f_\wedge(\tfrac{1}{2}, 0) \in \{0, \tfrac{1}{2}\}$. -/
theorem conjOp_mid_bot_eq_bot_or_mid {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.conjOp .mid .bot = .bot ∨ X.conjOp .mid .bot = .mid :=
  eq_bot_or_mid_of_fittingLE_bot
    (by have h := hmono.conjOp_fittingLE (KleeneThreeChain.mid_fittingLE .bot)
          (KleeneThreeChain.fittingLE_refl .bot)
        rwa [hbn.conjOp_bot_bot] at h)

/-- In any Boolean normal monotonic scheme, $f_\vee(1, \tfrac{1}{2}) \in \{\tfrac{1}{2}, 1\}$. -/
theorem disjOp_top_mid_eq_mid_or_top {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.disjOp .top .mid = .mid ∨ X.disjOp .top .mid = .top :=
  eq_mid_or_top_of_fittingLE_top
    (by have h := hmono.disjOp_fittingLE (KleeneThreeChain.fittingLE_refl .top)
          (KleeneThreeChain.mid_fittingLE .top)
        rwa [hbn.disjOp_top_top] at h)

/-- In any Boolean normal monotonic scheme, $f_\vee(\tfrac{1}{2}, 1) \in \{\tfrac{1}{2}, 1\}$. -/
theorem disjOp_mid_top_eq_mid_or_top {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.disjOp .mid .top = .mid ∨ X.disjOp .mid .top = .top :=
  eq_mid_or_top_of_fittingLE_top
    (by have h := hmono.disjOp_fittingLE (KleeneThreeChain.mid_fittingLE .top)
          (KleeneThreeChain.fittingLE_refl .top)
        rwa [hbn.disjOp_top_top] at h)

/-! ### Kleene conjunction and disjunction families -/

/-- The four Boolean normal, informationally monotone conjunction kinds on `KleeneThreeChain`:
Strong Kleene (`sk`), Weak Kleene (`wk`), Left-Middle Kleene (`lmk`), and Right-Middle Kleene
(`rmk`). -/
inductive ConjKind : Type
  /-- Strong Kleene conjunction: $0 \wedge \tfrac{1}{2} = 0$ and $\tfrac{1}{2} \wedge 0 = 0$. -/
  | sk
  /-- Weak Kleene conjunction: $0 \wedge \tfrac{1}{2} = \tfrac{1}{2}$ and
  $\tfrac{1}{2} \wedge 0 = \tfrac{1}{2}$. -/
  | wk
  /-- Left-Middle Kleene conjunction: $0 \wedge \tfrac{1}{2} = 0$ and
  $\tfrac{1}{2} \wedge 0 = \tfrac{1}{2}$ (infectious on the left). -/
  | lmk
  /-- Right-Middle Kleene conjunction: $0 \wedge \tfrac{1}{2} = \tfrac{1}{2}$ and
  $\tfrac{1}{2} \wedge 0 = 0$ (infectious on the right). -/
  | rmk
  deriving DecidableEq

/-- The four Boolean normal, informationally monotone disjunction kinds on `KleeneThreeChain`:
Strong Kleene (`sk`), Weak Kleene (`wk`), Left-Middle Kleene (`lmk`), and Right-Middle Kleene
(`rmk`). -/
inductive DisjKind : Type
  /-- Strong Kleene disjunction: $1 \vee \tfrac{1}{2} = 1$ and $\tfrac{1}{2} \vee 1 = 1$. -/
  | sk
  /-- Weak Kleene disjunction: $1 \vee \tfrac{1}{2} = \tfrac{1}{2}$ and
  $\tfrac{1}{2} \vee 1 = \tfrac{1}{2}$. -/
  | wk
  /-- Left-Middle Kleene disjunction: $1 \vee \tfrac{1}{2} = 1$ and
  $\tfrac{1}{2} \vee 1 = \tfrac{1}{2}$ (infectious on the left). -/
  | lmk
  /-- Right-Middle Kleene disjunction: $1 \vee \tfrac{1}{2} = \tfrac{1}{2}$ and
  $\tfrac{1}{2} \vee 1 = 1$ (infectious on the right). -/
  | rmk
  deriving DecidableEq

namespace ConjKind

/-- Finite enumeration of the four Kleene conjunction kinds. -/
instance instFintype : Fintype ConjKind where
  elems := {.sk, .wk, .lmk, .rmk}
  complete c := by cases c <;> simp

/-- There are exactly $4$ Kleene conjunction kinds. -/
theorem card_eq_four : Fintype.card ConjKind = 4 :=
  rfl

/-- Truth-table evaluation of a Kleene conjunction kind `c` on `KleeneThreeChain`. -/
@[expose] def eval : ConjKind → KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | _, .top, y => y
  | _, x, .top => x
  | _, .bot, .bot => .bot
  | _, .mid, .mid => .mid
  | .sk, .bot, .mid => .bot
  | .sk, .mid, .bot => .bot
  | .wk, .bot, .mid => .mid
  | .wk, .mid, .bot => .mid
  | .lmk, .bot, .mid => .bot
  | .lmk, .mid, .bot => .mid
  | .rmk, .bot, .mid => .mid
  | .rmk, .mid, .bot => .bot

/-- Left identity of `KleeneThreeChain.top` for `ConjKind.eval`. -/
@[simp, grind =] theorem eval_top_left (c : ConjKind) (y : KleeneThreeChain) :
    c.eval .top y = y := rfl

/-- Right identity of `KleeneThreeChain.top` for `ConjKind.eval`. -/
@[simp, grind =] theorem eval_top_right (c : ConjKind) (x : KleeneThreeChain) :
    c.eval x .top = x := by cases c <;> cases x <;> rfl

/-- Evaluation $0 \wedge 0 = 0$ for every `ConjKind`. -/
@[simp, grind =] theorem eval_bot_bot (c : ConjKind) : c.eval .bot .bot = .bot := by
  cases c <;> rfl

/-- Evaluation $\tfrac{1}{2} \wedge \tfrac{1}{2} = \tfrac{1}{2}$ for every `ConjKind`. -/
@[simp, grind =] theorem eval_mid_mid (c : ConjKind) : c.eval .mid .mid = .mid := by
  cases c <;> rfl

/-- Left zero `KleeneThreeChain.bot` for Strong Kleene conjunction. -/
@[simp, grind =] theorem eval_sk_bot_left (y : KleeneThreeChain) :
    sk.eval .bot y = .bot := by cases y <;> rfl

/-- Right zero `KleeneThreeChain.bot` for Strong Kleene conjunction. -/
@[simp, grind =] theorem eval_sk_bot_right (x : KleeneThreeChain) :
    sk.eval x .bot = .bot := by cases x <;> rfl

/-- Left infectiousness of `KleeneThreeChain.mid` for Weak Kleene conjunction. -/
@[simp, grind =] theorem eval_wk_mid_left (y : KleeneThreeChain) :
    wk.eval .mid y = .mid := by cases y <;> rfl

/-- Right infectiousness of `KleeneThreeChain.mid` for Weak Kleene conjunction. -/
@[simp, grind =] theorem eval_wk_mid_right (x : KleeneThreeChain) :
    wk.eval x .mid = .mid := by cases x <;> rfl

/-- Left infectiousness of `KleeneThreeChain.mid` for Left-Middle Kleene conjunction. -/
@[simp, grind =] theorem eval_lmk_mid_left (y : KleeneThreeChain) :
    lmk.eval .mid y = .mid := by cases y <;> rfl

/-- Evaluation $0 \wedge \tfrac{1}{2} = 0$ for Left-Middle Kleene conjunction. -/
@[simp, grind =] theorem eval_lmk_bot_mid : lmk.eval .bot .mid = .bot := rfl

/-- Right infectiousness of `KleeneThreeChain.mid` for Right-Middle Kleene conjunction. -/
@[simp, grind =] theorem eval_rmk_mid_right (x : KleeneThreeChain) :
    rmk.eval x .mid = .mid := by cases x <;> rfl

/-- Evaluation $\tfrac{1}{2} \wedge 0 = 0$ for Right-Middle Kleene conjunction. -/
@[simp, grind =] theorem eval_rmk_mid_bot : rmk.eval .mid .bot = .bot := rfl

/-- Strong Kleene conjunction coincides with `min` on `KleeneThreeChain`. -/
theorem eval_sk_eq_min (x y : KleeneThreeChain) : sk.eval x y = min x y := by
  cases x <;> cases y <;> rfl

/-- Strong Kleene conjunction coincides with lattice meet `⊓` on `KleeneThreeChain`. -/
theorem eval_sk_eq_inf (x y : KleeneThreeChain) : sk.eval x y = x ⊓ y := by
  cases x <;> cases y <;> rfl

/-- Weak Kleene conjunction coincides with `ThreeValuedLogic.weakKleeneConj`. -/
theorem eval_wk_eq_weakKleeneConj (x y : KleeneThreeChain) :
    wk.eval x y = weakKleeneConj x y := by
  cases x <;> cases y <;> rfl

/-- Left-Middle Kleene conjunction coincides with `ThreeValuedLogic.lispConj`. -/
theorem eval_lmk_eq_lispConj (x y : KleeneThreeChain) :
    lmk.eval x y = lispConj x y := by
  cases x <;> cases y <;> rfl

/-- Every Kleene conjunction kind extends classical Boolean conjunction along
`KleeneThreeChain.fromBool`. -/
@[simp, grind =]
theorem eval_fromBool (c : ConjKind) (b₁ b₂ : Bool) :
    c.eval (KleeneThreeChain.fromBool b₁) (KleeneThreeChain.fromBool b₂) =
      KleeneThreeChain.fromBool (b₁ && b₂) := by
  cases c <;> cases b₁ <;> cases b₂ <;> rfl

/-- Every Kleene conjunction kind evaluates to `KleeneThreeChain.top` if and only if both arguments
are `KleeneThreeChain.top`. -/
@[grind =]
theorem eval_eq_top_iff (c : ConjKind) (x y : KleeneThreeChain) :
    c.eval x y = .top ↔ x = .top ∧ y = .top := by
  cases c <;> cases x <;> cases y <;> decide

/-- Strong Kleene conjunction evaluates to `KleeneThreeChain.bot` if and only if at least one
argument is `KleeneThreeChain.bot`. -/
@[grind =]
theorem eval_sk_eq_bot_iff (x y : KleeneThreeChain) :
    sk.eval x y = .bot ↔ x = .bot ∨ y = .bot := by
  cases x <;> cases y <;> decide

/-- Weak Kleene conjunction evaluates to `KleeneThreeChain.mid` if and only if at least one
argument is `KleeneThreeChain.mid`. -/
@[grind =]
theorem eval_wk_eq_mid_iff (x y : KleeneThreeChain) :
    wk.eval x y = .mid ↔ x = .mid ∨ y = .mid := by
  cases x <;> cases y <;> decide

/-- Every Kleene conjunction kind is Boolean normal with respect to `(· && ·)`. -/
theorem isBooleanNormalBinary (c : ConjKind) :
    KleeneThreeChain.IsBooleanNormalBinary c.eval (· && ·) :=
  eval_fromBool c

/-- Every Kleene conjunction kind is informationally monotone. -/
theorem isInfoMonotonicBinary (c : ConjKind) :
    KleeneThreeChain.IsInfoMonotonicBinary c.eval := by
  intro x₁ x₂ y₁ y₂
  cases c <;> cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> decide

end ConjKind

namespace DisjKind

/-- Finite enumeration of the four Kleene disjunction kinds. -/
instance instFintype : Fintype DisjKind where
  elems := {.sk, .wk, .lmk, .rmk}
  complete d := by cases d <;> simp

/-- There are exactly $4$ Kleene disjunction kinds. -/
theorem card_eq_four : Fintype.card DisjKind = 4 :=
  rfl

/-- Truth-table evaluation of a Kleene disjunction kind `d` on `KleeneThreeChain`. -/
@[expose] def eval : DisjKind → KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | _, .bot, y => y
  | _, x, .bot => x
  | _, .top, .top => .top
  | _, .mid, .mid => .mid
  | .sk, .top, .mid => .top
  | .sk, .mid, .top => .top
  | .wk, .top, .mid => .mid
  | .wk, .mid, .top => .mid
  | .lmk, .top, .mid => .top
  | .lmk, .mid, .top => .mid
  | .rmk, .top, .mid => .mid
  | .rmk, .mid, .top => .top

/-- Left identity of `KleeneThreeChain.bot` for `DisjKind.eval`. -/
@[simp, grind =] theorem eval_bot_left (d : DisjKind) (y : KleeneThreeChain) :
    d.eval .bot y = y := rfl

/-- Right identity of `KleeneThreeChain.bot` for `DisjKind.eval`. -/
@[simp, grind =] theorem eval_bot_right (d : DisjKind) (x : KleeneThreeChain) :
    d.eval x .bot = x := by cases d <;> cases x <;> rfl

/-- Evaluation $1 \vee 1 = 1$ for every `DisjKind`. -/
@[simp, grind =] theorem eval_top_top (d : DisjKind) : d.eval .top .top = .top := by
  cases d <;> rfl

/-- Evaluation $\tfrac{1}{2} \vee \tfrac{1}{2} = \tfrac{1}{2}$ for every `DisjKind`. -/
@[simp, grind =] theorem eval_mid_mid (d : DisjKind) : d.eval .mid .mid = .mid := by
  cases d <;> rfl

/-- Left absorption of `KleeneThreeChain.top` for Strong Kleene disjunction. -/
@[simp, grind =] theorem eval_sk_top_left (y : KleeneThreeChain) :
    sk.eval .top y = .top := by cases y <;> rfl

/-- Right absorption of `KleeneThreeChain.top` for Strong Kleene disjunction. -/
@[simp, grind =] theorem eval_sk_top_right (x : KleeneThreeChain) :
    sk.eval x .top = .top := by cases x <;> rfl

/-- Left infectiousness of `KleeneThreeChain.mid` for Weak Kleene disjunction. -/
@[simp, grind =] theorem eval_wk_mid_left (y : KleeneThreeChain) :
    wk.eval .mid y = .mid := by cases y <;> rfl

/-- Right infectiousness of `KleeneThreeChain.mid` for Weak Kleene disjunction. -/
@[simp, grind =] theorem eval_wk_mid_right (x : KleeneThreeChain) :
    wk.eval x .mid = .mid := by cases x <;> rfl

/-- Left infectiousness of `KleeneThreeChain.mid` for Left-Middle Kleene disjunction. -/
@[simp, grind =] theorem eval_lmk_mid_left (y : KleeneThreeChain) :
    lmk.eval .mid y = .mid := by cases y <;> rfl

/-- Evaluation $1 \vee \tfrac{1}{2} = 1$ for Left-Middle Kleene disjunction. -/
@[simp, grind =] theorem eval_lmk_top_mid : lmk.eval .top .mid = .top := rfl

/-- Right infectiousness of `KleeneThreeChain.mid` for Right-Middle Kleene disjunction. -/
@[simp, grind =] theorem eval_rmk_mid_right (x : KleeneThreeChain) :
    rmk.eval x .mid = .mid := by cases x <;> rfl

/-- Evaluation $\tfrac{1}{2} \vee 1 = 1$ for Right-Middle Kleene disjunction. -/
@[simp, grind =] theorem eval_rmk_mid_top : rmk.eval .mid .top = .top := rfl

/-- Strong Kleene disjunction coincides with `max` on `KleeneThreeChain`. -/
theorem eval_sk_eq_max (x y : KleeneThreeChain) : sk.eval x y = max x y := by
  cases x <;> cases y <;> rfl

/-- Strong Kleene disjunction coincides with lattice join `⊔` on `KleeneThreeChain`. -/
theorem eval_sk_eq_sup (x y : KleeneThreeChain) : sk.eval x y = x ⊔ y := by
  cases x <;> cases y <;> rfl

/-- Weak Kleene disjunction coincides with `ThreeValuedLogic.weakKleeneDisj`. -/
theorem eval_wk_eq_weakKleeneDisj (x y : KleeneThreeChain) :
    wk.eval x y = weakKleeneDisj x y := by
  cases x <;> cases y <;> rfl

/-- Left-Middle Kleene disjunction coincides with `ThreeValuedLogic.lispDisj`. -/
theorem eval_lmk_eq_lispDisj (x y : KleeneThreeChain) :
    lmk.eval x y = lispDisj x y := by
  cases x <;> cases y <;> rfl

/-- Every Kleene disjunction kind extends classical Boolean disjunction along
`KleeneThreeChain.fromBool`. -/
@[simp, grind =]
theorem eval_fromBool (d : DisjKind) (b₁ b₂ : Bool) :
    d.eval (KleeneThreeChain.fromBool b₁) (KleeneThreeChain.fromBool b₂) =
      KleeneThreeChain.fromBool (b₁ || b₂) := by
  cases d <;> cases b₁ <;> cases b₂ <;> rfl

/-- Every Kleene disjunction kind evaluates to `KleeneThreeChain.bot` if and only if both arguments
are `KleeneThreeChain.bot`. -/
@[grind =]
theorem eval_eq_bot_iff (d : DisjKind) (x y : KleeneThreeChain) :
    d.eval x y = .bot ↔ x = .bot ∧ y = .bot := by
  cases d <;> cases x <;> cases y <;> decide

/-- Strong Kleene disjunction evaluates to `KleeneThreeChain.top` if and only if at least one
argument is `KleeneThreeChain.top`. -/
@[grind =]
theorem eval_sk_eq_top_iff (x y : KleeneThreeChain) :
    sk.eval x y = .top ↔ x = .top ∨ y = .top := by
  cases x <;> cases y <;> decide

/-- Weak Kleene disjunction evaluates to `KleeneThreeChain.mid` if and only if at least one
argument is `KleeneThreeChain.mid`. -/
@[grind =]
theorem eval_wk_eq_mid_iff (x y : KleeneThreeChain) :
    wk.eval x y = .mid ↔ x = .mid ∨ y = .mid := by
  cases x <;> cases y <;> decide

/-- Every Kleene disjunction kind is Boolean normal with respect to `(· || ·)`. -/
theorem isBooleanNormalBinary (d : DisjKind) :
    KleeneThreeChain.IsBooleanNormalBinary d.eval (· || ·) :=
  eval_fromBool d

/-- Every Kleene disjunction kind is informationally monotone. -/
theorem isInfoMonotonicBinary (d : DisjKind) :
    KleeneThreeChain.IsInfoMonotonicBinary d.eval := by
  intro x₁ x₂ y₁ y₂
  cases d <;> cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> decide

end DisjKind

/-! ### Combined Kleene schemes and the $16$-scheme classification theorem -/

/-- The Boolean normal, informationally monotone scheme determined by a Kleene conjunction kind `c`
and a Kleene disjunction kind `d`, with Kleene involution for negation. -/
@[expose] def ofKinds (c : ConjKind) (d : DisjKind) : ThreeValuedScheme :=
  ⟨KleeneThreeChain.inv, c.eval, d.eval⟩

/-- Negation table of `ThreeValuedScheme.ofKinds c d`. -/
@[simp, grind =] theorem ofKinds_negOp (c : ConjKind) (d : DisjKind) :
    (ofKinds c d).negOp = KleeneThreeChain.inv := rfl

/-- Conjunction table of `ThreeValuedScheme.ofKinds c d`. -/
@[simp, grind =] theorem ofKinds_conjOp (c : ConjKind) (d : DisjKind) :
    (ofKinds c d).conjOp = c.eval := rfl

/-- Disjunction table of `ThreeValuedScheme.ofKinds c d`. -/
@[simp, grind =] theorem ofKinds_disjOp (c : ConjKind) (d : DisjKind) :
    (ofKinds c d).disjOp = d.eval := rfl

/-- The Right-Middle Kleene (right-sequential) scheme $\mathrm{RMK}$. -/
@[expose] def rightMiddleKleeneScheme : ThreeValuedScheme :=
  ofKinds .rmk .rmk

/-- Negation table of `ThreeValuedScheme.rightMiddleKleeneScheme`. -/
@[simp, grind =] theorem rightMiddleKleeneScheme_negOp :
    rightMiddleKleeneScheme.negOp = KleeneThreeChain.inv := rfl

/-- Conjunction table of `ThreeValuedScheme.rightMiddleKleeneScheme`. -/
@[simp, grind =] theorem rightMiddleKleeneScheme_conjOp :
    rightMiddleKleeneScheme.conjOp = ConjKind.rmk.eval := rfl

/-- Disjunction table of `ThreeValuedScheme.rightMiddleKleeneScheme`. -/
@[simp, grind =] theorem rightMiddleKleeneScheme_disjOp :
    rightMiddleKleeneScheme.disjOp = DisjKind.rmk.eval := rfl

/-- `ofKinds .sk .sk` coincides with `ThreeValuedLogic.strongKleeneScheme`. -/
theorem ofKinds_sk_sk : ofKinds .sk .sk = strongKleeneScheme := by
  ext x y
  · rfl
  · exact ConjKind.eval_sk_eq_inf x y
  · exact DisjKind.eval_sk_eq_sup x y

/-- `ofKinds .wk .wk` coincides with `ThreeValuedLogic.weakKleeneScheme`. -/
theorem ofKinds_wk_wk : ofKinds .wk .wk = weakKleeneScheme := by
  ext x y
  · rfl
  · exact ConjKind.eval_wk_eq_weakKleeneConj x y
  · exact DisjKind.eval_wk_eq_weakKleeneDisj x y

/-- `ofKinds .lmk .lmk` coincides with `ThreeValuedLogic.lispScheme`. -/
theorem ofKinds_lmk_lmk : ofKinds .lmk .lmk = lispScheme := by
  ext x y
  · rfl
  · exact ConjKind.eval_lmk_eq_lispConj x y
  · exact DisjKind.eval_lmk_eq_lispDisj x y

/-- Every scheme `ThreeValuedScheme.ofKinds c d` is Boolean normal. -/
theorem isBooleanNormal_ofKinds (c : ConjKind) (d : DisjKind) :
    (ofKinds c d).IsBooleanNormal :=
  ⟨fun b ↦ (KleeneThreeChain.fromBool_not b).symm,
    c.isBooleanNormalBinary, d.isBooleanNormalBinary⟩

/-- Every scheme `ThreeValuedScheme.ofKinds c d` is informationally monotonic. -/
theorem isMonotonic_ofKinds (c : ConjKind) (d : DisjKind) :
    (ofKinds c d).IsMonotonic :=
  ⟨fun x y h ↦ (KleeneThreeChain.inv_fittingLE_inv_iff x y).mpr h,
    c.isInfoMonotonicBinary, d.isInfoMonotonicBinary⟩

/-- `ThreeValuedScheme.rightMiddleKleeneScheme` is Boolean normal. -/
theorem isBooleanNormal_rightMiddleKleeneScheme : rightMiddleKleeneScheme.IsBooleanNormal :=
  isBooleanNormal_ofKinds .rmk .rmk

/-- `ThreeValuedScheme.rightMiddleKleeneScheme` is informationally monotonic. -/
theorem isMonotonic_rightMiddleKleeneScheme : rightMiddleKleeneScheme.IsMonotonic :=
  isMonotonic_ofKinds .rmk .rmk

/-- Conjunction kind extracted from the two unsettled cells `(0, 1/2)` and `(1/2, 0)` of a
scheme `X`. -/
@[expose] def conjKindOfScheme (X : ThreeValuedScheme) : ConjKind :=
  match X.conjOp .bot .mid, X.conjOp .mid .bot with
  | .bot, .bot => .sk
  | .mid, .mid => .wk
  | .bot, .mid => .lmk
  | _, _ => .rmk

/-- Disjunction kind extracted from the two unsettled cells `(1, 1/2)` and `(1/2, 1)` of a
scheme `X`. -/
@[expose] def disjKindOfScheme (X : ThreeValuedScheme) : DisjKind :=
  match X.disjOp .top .mid, X.disjOp .mid .top with
  | .top, .top => .sk
  | .mid, .mid => .wk
  | .top, .mid => .lmk
  | _, _ => .rmk

/-- Extracting `conjKindOfScheme` from `ofKinds c d` recovers `c`. -/
@[simp, grind =] theorem conjKindOfScheme_ofKinds (c : ConjKind) (d : DisjKind) :
    conjKindOfScheme (ofKinds c d) = c := by cases c <;> rfl

/-- Extracting `disjKindOfScheme` from `ofKinds c d` recovers `d`. -/
@[simp, grind =] theorem disjKindOfScheme_ofKinds (c : ConjKind) (d : DisjKind) :
    disjKindOfScheme (ofKinds c d) = d := by cases d <;> rfl

private lemma conjOp_eq_eval_conjKindOfScheme {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.conjOp = (conjKindOfScheme X).eval := by
  have hbm := conjOp_bot_mid_eq_bot_or_mid hbn hmono
  have hmb := conjOp_mid_bot_eq_bot_or_mid hbn hmono
  have htm := conjOp_top_mid hbn hmono
  have hmt := conjOp_mid_top hbn hmono
  have hmm := conjOp_mid_mid hbn hmono
  funext x y
  unfold conjKindOfScheme
  rcases hbm with h₁ | h₁ <;> rcases hmb with h₂ | h₂ <;> rw [h₁, h₂] <;>
    cases x <;> cases y <;>
      first
      | exact hbn.conjOp_bot_bot
      | exact hbn.conjOp_bot_top
      | exact hbn.conjOp_top_bot
      | exact hbn.conjOp_top_top
      | exact htm
      | exact hmt
      | exact hmm
      | exact h₁
      | exact h₂

private lemma disjOp_eq_eval_disjKindOfScheme {X : ThreeValuedScheme}
    (hbn : X.IsBooleanNormal) (hmono : X.IsMonotonic) :
    X.disjOp = (disjKindOfScheme X).eval := by
  have htm := disjOp_top_mid_eq_mid_or_top hbn hmono
  have hmt := disjOp_mid_top_eq_mid_or_top hbn hmono
  have hbm := disjOp_bot_mid hbn hmono
  have hmb := disjOp_mid_bot hbn hmono
  have hmm := disjOp_mid_mid hbn hmono
  funext x y
  unfold disjKindOfScheme
  rcases htm with h₁ | h₁ <;> rcases hmt with h₂ | h₂ <;> rw [h₁, h₂] <;>
    cases x <;> cases y <;>
      first
      | exact hbn.disjOp_bot_bot
      | exact hbn.disjOp_bot_top
      | exact hbn.disjOp_top_bot
      | exact hbn.disjOp_top_top
      | exact hbm
      | exact hmb
      | exact hmm
      | exact h₁
      | exact h₂

/-- The parameterization `(c, d) ↦ ThreeValuedScheme.ofKinds c d` is injective. -/
theorem ofKinds_injective : Function.Injective (Function.uncurry ofKinds) := by
  rintro ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ h
  exact Prod.ext
    (by simpa only [Function.uncurry, conjKindOfScheme_ofKinds] using congrArg conjKindOfScheme h)
    (by simpa only [Function.uncurry, disjKindOfScheme_ofKinds] using congrArg disjKindOfScheme h)

/-- Injectivity characterization for `ThreeValuedScheme.ofKinds`. -/
@[simp, grind =]
theorem ofKinds_inj (c₁ c₂ : ConjKind) (d₁ d₂ : DisjKind) :
    ofKinds c₁ d₁ = ofKinds c₂ d₂ ↔ c₁ = c₂ ∧ d₁ = d₂ := by
  constructor
  · intro h
    have heq := @ofKinds_injective (c₁, d₁) (c₂, d₂) h
    exact Prod.mk.inj heq
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Classification theorem for three-valued schemes: a scheme `X` is both Boolean normal and
informationally monotonic if and only if `X = ThreeValuedScheme.ofKinds c d` for some
`c : ConjKind` and `d : DisjKind`. -/
theorem isBooleanNormal_and_isMonotonic_iff_exists_ofKinds (X : ThreeValuedScheme) :
    X.IsBooleanNormal ∧ X.IsMonotonic ↔ ∃ (c : ConjKind) (d : DisjKind), X = ofKinds c d := by
  constructor
  · rintro ⟨hbn, hmono⟩
    refine ⟨conjKindOfScheme X, disjKindOfScheme X, ?_⟩
    ext x y
    · exact congrFun (negOp_eq_inv hbn hmono) x
    · exact congrFun₂ (conjOp_eq_eval_conjKindOfScheme hbn hmono) x y
    · exact congrFun₂ (disjOp_eq_eval_disjKindOfScheme hbn hmono) x y
  · rintro ⟨c, d, rfl⟩
    exact ⟨isBooleanNormal_ofKinds c d, isMonotonic_ofKinds c d⟩

/-- Canonical bijection between the subtype of Boolean normal, informationally monotonic
three-valued schemes and `ConjKind × DisjKind`. -/
@[expose] def equivConjDisjKind :
    {X : ThreeValuedScheme // X.IsBooleanNormal ∧ X.IsMonotonic} ≃ ConjKind × DisjKind where
  toFun X := (conjKindOfScheme X.1, disjKindOfScheme X.1)
  invFun p := ⟨ofKinds p.1 p.2, isBooleanNormal_ofKinds p.1 p.2, isMonotonic_ofKinds p.1 p.2⟩
  left_inv := by
    rintro ⟨X, hbn, hmono⟩
    apply Subtype.ext
    ext x y
    · exact (congrFun (negOp_eq_inv hbn hmono) x).symm
    · exact (congrFun₂ (conjOp_eq_eval_conjKindOfScheme hbn hmono) x y).symm
    · exact (congrFun₂ (disjOp_eq_eval_disjKindOfScheme hbn hmono) x y).symm
  right_inv := by
    rintro ⟨c, d⟩
    exact Prod.ext (conjKindOfScheme_ofKinds c d) (disjKindOfScheme_ofKinds c d)

/-- Evaluation of `ThreeValuedScheme.equivConjDisjKind` on `ThreeValuedScheme.ofKinds c d`. -/
@[simp, grind =]
theorem equivConjDisjKind_apply_ofKinds (c : ConjKind) (d : DisjKind)
    (h : (ofKinds c d).IsBooleanNormal ∧ (ofKinds c d).IsMonotonic :=
      ⟨isBooleanNormal_ofKinds c d, isMonotonic_ofKinds c d⟩) :
    equivConjDisjKind ⟨ofKinds c d, h⟩ = (c, d) :=
  equivConjDisjKind.right_inv (c, d)

/-- Underlying scheme of `ThreeValuedScheme.equivConjDisjKind.symm`. -/
theorem equivConjDisjKind_symm_apply_coe (p : ConjKind × DisjKind) :
    (equivConjDisjKind.symm p : ThreeValuedScheme) = ofKinds p.1 p.2 :=
  rfl

/-- Evaluation of `ThreeValuedScheme.equivConjDisjKind.symm`. -/
@[simp, grind =]
theorem equivConjDisjKind_symm_apply (p : ConjKind × DisjKind) :
    equivConjDisjKind.symm p =
      ⟨ofKinds p.1 p.2, isBooleanNormal_ofKinds p.1 p.2, isMonotonic_ofKinds p.1 p.2⟩ :=
  rfl

/-- There are exactly $16$ Boolean normal, informationally monotonic three-valued schemes on
`KleeneThreeChain`. -/
theorem card_booleanNormal_monotonic :
    Fintype.card {X : ThreeValuedScheme // X.IsBooleanNormal ∧ X.IsMonotonic} = 16 := by
  rw [Fintype.card_congr equivConjDisjKind, Fintype.card_prod,
    ConjKind.card_eq_four, DisjKind.card_eq_four]

/-- Independence witness: there exists a Boolean normal three-valued scheme (equipped with
Cantwell's negation sending $\tfrac{1}{2}$ to $0$) that is not informationally monotonic. -/
theorem exists_isBooleanNormal_and_not_isMonotonic :
    ∃ X : ThreeValuedScheme, X.IsBooleanNormal ∧ ¬X.IsMonotonic :=
  ⟨cantwellScheme, isBooleanNormal_cantwellScheme, not_isMonotonic_cantwellScheme⟩

/-- Independence witness: there exists an informationally monotonic three-valued scheme (the
constant-$\tfrac{1}{2}$ scheme) that is not Boolean normal. -/
theorem exists_isMonotonic_and_not_isBooleanNormal :
    ∃ X : ThreeValuedScheme, X.IsMonotonic ∧ ¬X.IsBooleanNormal := by
  let X : ThreeValuedScheme := ⟨fun _ ↦ .mid, fun _ _ ↦ .mid, fun _ _ ↦ .mid⟩
  refine ⟨X, ⟨fun _ _ _ ↦ KleeneThreeChain.fittingLE_refl .mid,
    fun _ _ _ _ _ _ ↦ KleeneThreeChain.fittingLE_refl .mid,
    fun _ _ _ _ _ _ ↦ KleeneThreeChain.fittingLE_refl .mid⟩, fun hbn ↦ ?_⟩
  have htop : X.negOp .top = .bot := hbn.negOp_top
  exact absurd htop (by decide)

end ThreeValuedScheme

end ThreeValuedLogic

end PaperLib
