module

public import PaperLib.Logic.ManyValued.ThreeValued.Scheme
public import PaperLib.Order.Lattice.LukasiewiczAlgebra.Basic

/-!
# Three-Valued Unary Modalities, Implications, Equivalences, and Infinitary Operations

This module develops the functional repertoire of unary assertion/modality operators, three-valued
implications and equivalences, designated-set calculus, and infinitary complete-lattice operations
on the three-element Kleene chain `KleeneThreeChain` ($\mathcal{K}_3 = \{0 < \tfrac{1}{2} < 1\}$):

1. **Unary assertion and modality operators**:
   - Indicator modalities `KleeneThreeChain.modT` ($T$), `KleeneThreeChain.modF` ($F$), and
     `KleeneThreeChain.modB` ($B$) detecting $\top$, $\bot$, and $\mathrm{mid}$ respectively,
     together with dual pairwise-disjunctive modalities `KleeneThreeChain.modTB` ($TB$, matching
     `KleeneThreeChain.nabla`), `KleeneThreeChain.modTF` ($TF$, classicality indicator), and
     `KleeneThreeChain.modFB` ($FB$, non-strictness indicator).
   - Equivalent five-fold characterization `KleeneThreeChain.tfae_isClassical` of classicality
     `PaperLib.KleeneThreeChain.IsBooleanVal` via `modTF`, `modTB`, `modT`, `modFB`, and `modF`.
2. **Binary implications and equivalences**:
   - Weak material implication `KleeneThreeChain.weakImp` ($p' \sqcup q$), strong implication
     `KleeneThreeChain.strongImp` ($p' \sqcup T q$), validity-preserving implication
     `KleeneThreeChain.validImp` ($(TB\,p)' \sqcup q$), order connective
     `KleeneThreeChain.orderConn` characterizing `p ≤ q` in
     `PaperLib.KleeneThreeChain.tolerantSet`, symmetric weak, validity, and strong biconditionals
     (`KleeneThreeChain.weakIff`, `KleeneThreeChain.validIff`, `KleeneThreeChain.strongIff`), and
     crisp literal equality `KleeneThreeChain.literalEq`.
3. **Designated-set calculus**:
   - Exact preservation rules of `PaperLib.KleeneThreeChain.tolerantSet` and
     `PaperLib.KleeneThreeChain.strictSet` under `⊔`, `⊓`, and `KleeneThreeChain.inv`, tolerant
     excluded middle (`KleeneThreeChain.sup_inv_mem_tolerantSet`), and paraconsistent tolerant
     contradiction (`KleeneThreeChain.exists_inf_inv_mem_tolerantSet`).
4. **Infinitary lattice operations**:
   - Explicit set supremum `KleeneThreeChain.kSup` and set infimum `KleeneThreeChain.kInf`,
     order and designated-set characterizations, classicality preservation, commutation with
     `KleeneThreeChain.inv`, `modT`, and `modTB`, and the non-global constructor
     `KleeneThreeChain.mkCompleteLattice` inheriting the existing `DistribLattice` and
     `BoundedOrder` instances without order diamonds.

## Main declarations

- `KleeneThreeChain.modT`, `KleeneThreeChain.modF`, `KleeneThreeChain.modB`,
  `KleeneThreeChain.modTB`, `KleeneThreeChain.modTF`, `KleeneThreeChain.modFB`,
  `KleeneThreeChain.tfae_isClassical`: unary indicator/modality operators and five-fold
  classicality characterization.
- `KleeneThreeChain.weakImp`, `KleeneThreeChain.strongImp`, `KleeneThreeChain.validImp`,
  `KleeneThreeChain.orderConn`, `KleeneThreeChain.weakIff`, `KleeneThreeChain.validIff`,
  `KleeneThreeChain.strongIff`, `KleeneThreeChain.literalEq`: three-valued implications,
  biconditionals, order connective, and literal equality.
- `KleeneThreeChain.sup_mem_tolerantSet_iff`, `KleeneThreeChain.inf_mem_tolerantSet_iff`,
  `KleeneThreeChain.sup_mem_strictSet_iff`, `KleeneThreeChain.inf_mem_strictSet_iff`,
  `KleeneThreeChain.inv_mem_tolerantSet_iff`, `KleeneThreeChain.sup_inv_mem_tolerantSet`,
  `KleeneThreeChain.exists_inf_inv_mem_tolerantSet`: designated-set calculus.
- `KleeneThreeChain.kSup`, `KleeneThreeChain.kInf`, `KleeneThreeChain.mkCompleteLattice`,
  `KleeneThreeChain.mkCompleteLattice_toPartialOrder`, `KleeneThreeChain.sSup_eq_kSup`,
  `KleeneThreeChain.sInf_eq_kInf`: infinitary lattice operations and diamond-free
  `CompleteLattice` constructor.
-/

public section

namespace KleeneThreeChain

open PaperLib.KleeneThreeChain

/-! ### Unary assertion and modality operators -/

/-- Strict truth modality $T$ on `KleeneThreeChain`: maps `.top` to `.top` and all other values
to `.bot`. -/
@[expose] def modT : KleeneThreeChain → KleeneThreeChain
  | .bot => .bot
  | .mid => .bot
  | .top => .top

/-- Definitional unfolding of `KleeneThreeChain.modT`. -/
theorem modT_def (p : KleeneThreeChain) :
    p.modT = match p with | .bot => .bot | .mid => .bot | .top => .top :=
  rfl

/-- Evaluation of `KleeneThreeChain.modT` at `.bot`. -/
@[simp, grind =] theorem modT_bot : modT .bot = .bot := rfl

/-- Evaluation of `KleeneThreeChain.modT` at `.mid`. -/
@[simp, grind =] theorem modT_mid : modT .mid = .bot := rfl

/-- Evaluation of `KleeneThreeChain.modT` at `.top`. -/
@[simp, grind =] theorem modT_top : modT .top = .top := rfl

/-- `p.modT = .top` if and only if `p = .top`. -/
@[simp, grind =]
theorem modT_eq_top_iff (p : KleeneThreeChain) : p.modT = .top ↔ p = .top := by
  cases p <;> decide

/-- `p.modT = .bot` if and only if `p ≠ .top`. -/
@[simp, grind =]
theorem modT_eq_bot_iff (p : KleeneThreeChain) : p.modT = .bot ↔ p ≠ .top := by
  cases p <;> decide

/-- Membership of `p.modT` in `tolerantSet` characterizes `p = .top`. -/
theorem modT_mem_tolerantSet_iff (p : KleeneThreeChain) : p.modT ∈ tolerantSet ↔ p = .top := by
  simp only [mem_tolerantSet_iff]
  cases p <;> decide

/-- Membership of `p.modT` in `strictSet` characterizes `p = .top`. -/
theorem modT_mem_strictSet_iff (p : KleeneThreeChain) : p.modT ∈ strictSet ↔ p = .top := by
  simp only [mem_strictSet_iff]
  cases p <;> decide

/-- Every output of `KleeneThreeChain.modT` is a classical truth value. -/
@[simp]
theorem isClassical_modT (p : KleeneThreeChain) : IsBooleanVal p.modT := by
  cases p <;> decide

/-- `KleeneThreeChain.modT` coincides with the Łukasiewicz necessity operator `delta`. -/
theorem modT_eq_delta (p : KleeneThreeChain) :
    p.modT = Order.ThreeValuedLukasiewiczAlgebra.delta p := by
  cases p <;> rfl

/-- Strict falsity modality $F$ on `KleeneThreeChain`: maps `.bot` to `.top` and all other
values to `.bot`. -/
@[expose] def modF : KleeneThreeChain → KleeneThreeChain
  | .bot => .top
  | .mid => .bot
  | .top => .bot

/-- Definitional unfolding of `KleeneThreeChain.modF`. -/
theorem modF_def (p : KleeneThreeChain) :
    p.modF = match p with | .bot => .top | .mid => .bot | .top => .bot :=
  rfl

/-- Evaluation of `KleeneThreeChain.modF` at `.bot`. -/
@[simp, grind =] theorem modF_bot : modF .bot = .top := rfl

/-- Evaluation of `KleeneThreeChain.modF` at `.mid`. -/
@[simp, grind =] theorem modF_mid : modF .mid = .bot := rfl

/-- Evaluation of `KleeneThreeChain.modF` at `.top`. -/
@[simp, grind =] theorem modF_top : modF .top = .bot := rfl

/-- `p.modF = .top` if and only if `p = .bot`. -/
@[simp, grind =]
theorem modF_eq_top_iff (p : KleeneThreeChain) : p.modF = .top ↔ p = .bot := by
  cases p <;> decide

/-- `p.modF = .bot` if and only if `p ≠ .bot`. -/
@[simp, grind =]
theorem modF_eq_bot_iff (p : KleeneThreeChain) : p.modF = .bot ↔ p ≠ .bot := by
  cases p <;> decide

/-- Membership of `p.modF` in `tolerantSet` characterizes `p = .bot`. -/
theorem modF_mem_tolerantSet_iff (p : KleeneThreeChain) : p.modF ∈ tolerantSet ↔ p = .bot := by
  simp only [mem_tolerantSet_iff]
  cases p <;> decide

/-- Membership of `p.modF` in `strictSet` characterizes `p = .bot`. -/
theorem modF_mem_strictSet_iff (p : KleeneThreeChain) : p.modF ∈ strictSet ↔ p = .bot := by
  simp only [mem_strictSet_iff]
  cases p <;> decide

/-- Every output of `KleeneThreeChain.modF` is a classical truth value. -/
@[simp]
theorem isClassical_modF (p : KleeneThreeChain) : IsBooleanVal p.modF := by
  cases p <;> decide

/-- `KleeneThreeChain.modF` is the composition of `KleeneThreeChain.modT` with involution. -/
theorem modF_eq_modT_inv (p : KleeneThreeChain) : p.modF = p.inv.modT := by
  cases p <;> rfl

/-- Indeterminacy modality $B$ on `KleeneThreeChain`: maps `.mid` to `.top` and all other
values to `.bot`. -/
@[expose] def modB : KleeneThreeChain → KleeneThreeChain
  | .bot => .bot
  | .mid => .top
  | .top => .bot

/-- Definitional unfolding of `KleeneThreeChain.modB`. -/
theorem modB_def (p : KleeneThreeChain) :
    p.modB = match p with | .bot => .bot | .mid => .top | .top => .bot :=
  rfl

/-- Evaluation of `KleeneThreeChain.modB` at `.bot`. -/
@[simp, grind =] theorem modB_bot : modB .bot = .bot := rfl

/-- Evaluation of `KleeneThreeChain.modB` at `.mid`. -/
@[simp, grind =] theorem modB_mid : modB .mid = .top := rfl

/-- Evaluation of `KleeneThreeChain.modB` at `.top`. -/
@[simp, grind =] theorem modB_top : modB .top = .bot := rfl

/-- `p.modB = .top` if and only if `p = .mid`. -/
@[simp, grind =]
theorem modB_eq_top_iff (p : KleeneThreeChain) : p.modB = .top ↔ p = .mid := by
  cases p <;> decide

/-- `p.modB = .bot` if and only if `p ≠ .mid`. -/
@[simp, grind =]
theorem modB_eq_bot_iff (p : KleeneThreeChain) : p.modB = .bot ↔ p ≠ .mid := by
  cases p <;> decide

/-- Membership of `p.modB` in `tolerantSet` characterizes `p = .mid`. -/
theorem modB_mem_tolerantSet_iff (p : KleeneThreeChain) : p.modB ∈ tolerantSet ↔ p = .mid := by
  simp only [mem_tolerantSet_iff]
  cases p <;> decide

/-- Membership of `p.modB` in `strictSet` characterizes `p = .mid`. -/
theorem modB_mem_strictSet_iff (p : KleeneThreeChain) : p.modB ∈ strictSet ↔ p = .mid := by
  simp only [mem_strictSet_iff]
  cases p <;> decide

/-- Every output of `KleeneThreeChain.modB` is a classical truth value. -/
@[simp]
theorem isClassical_modB (p : KleeneThreeChain) : IsBooleanVal p.modB := by
  cases p <;> decide

/-- Tolerant truth modality $TB$ on `KleeneThreeChain`: maps `.top` and `.mid` to `.top`, and
`.bot` to `.bot`. -/
@[expose] def modTB : KleeneThreeChain → KleeneThreeChain
  | .bot => .bot
  | .mid => .top
  | .top => .top

/-- Definitional unfolding of `KleeneThreeChain.modTB`. -/
theorem modTB_def (p : KleeneThreeChain) :
    p.modTB = match p with | .bot => .bot | .mid => .top | .top => .top :=
  rfl

/-- Evaluation of `KleeneThreeChain.modTB` at `.bot`. -/
@[simp, grind =] theorem modTB_bot : modTB .bot = .bot := rfl

/-- Evaluation of `KleeneThreeChain.modTB` at `.mid`. -/
@[simp, grind =] theorem modTB_mid : modTB .mid = .top := rfl

/-- Evaluation of `KleeneThreeChain.modTB` at `.top`. -/
@[simp, grind =] theorem modTB_top : modTB .top = .top := rfl

/-- `p.modTB = .top` if and only if `p ≠ .bot`. -/
@[simp, grind =]
theorem modTB_eq_top_iff (p : KleeneThreeChain) : p.modTB = .top ↔ p ≠ .bot := by
  cases p <;> decide

/-- `p.modTB = .bot` if and only if `p = .bot`. -/
@[simp, grind =]
theorem modTB_eq_bot_iff (p : KleeneThreeChain) : p.modTB = .bot ↔ p = .bot := by
  cases p <;> decide

/-- `p.modTB ∈ tolerantSet` if and only if `p ∈ tolerantSet`. -/
theorem modTB_mem_tolerantSet_iff (p : KleeneThreeChain) :
    p.modTB ∈ tolerantSet ↔ p ∈ tolerantSet := by
  simp only [mem_tolerantSet_iff]
  cases p <;> decide

/-- `p.modTB ∈ strictSet` if and only if `p ∈ tolerantSet`. -/
theorem modTB_mem_strictSet_iff (p : KleeneThreeChain) :
    p.modTB ∈ strictSet ↔ p ∈ tolerantSet := by
  simp only [mem_strictSet_iff, mem_tolerantSet_iff]
  cases p <;> decide

/-- Every output of `KleeneThreeChain.modTB` is a classical truth value. -/
@[simp]
theorem isClassical_modTB (p : KleeneThreeChain) : IsBooleanVal p.modTB := by
  cases p <;> decide

/-- `KleeneThreeChain.modTB` coincides with the Łukasiewicz possibility operator `nabla`. -/
theorem modTB_eq_nabla (p : KleeneThreeChain) : p.modTB = p.nabla := by
  cases p <;> rfl

/-- `KleeneThreeChain.modTB` is the De Morgan dual of `KleeneThreeChain.modT`. -/
theorem modTB_eq_inv_modT_inv (p : KleeneThreeChain) : p.modTB = p.inv.modT.inv := by
  cases p <;> rfl

/-- Classicality modality $TF$ on `KleeneThreeChain`: maps `.top` and `.bot` to `.top`, and
`.mid` to `.bot`. -/
@[expose] def modTF : KleeneThreeChain → KleeneThreeChain
  | .bot => .top
  | .mid => .bot
  | .top => .top

/-- Definitional unfolding of `KleeneThreeChain.modTF`. -/
theorem modTF_def (p : KleeneThreeChain) :
    p.modTF = match p with | .bot => .top | .mid => .bot | .top => .top :=
  rfl

/-- Evaluation of `KleeneThreeChain.modTF` at `.bot`. -/
@[simp, grind =] theorem modTF_bot : modTF .bot = .top := rfl

/-- Evaluation of `KleeneThreeChain.modTF` at `.mid`. -/
@[simp, grind =] theorem modTF_mid : modTF .mid = .bot := rfl

/-- Evaluation of `KleeneThreeChain.modTF` at `.top`. -/
@[simp, grind =] theorem modTF_top : modTF .top = .top := rfl

/-- `p.modTF = .top` if and only if `p ≠ .mid`. -/
@[simp, grind =]
theorem modTF_eq_top_iff (p : KleeneThreeChain) : p.modTF = .top ↔ p ≠ .mid := by
  cases p <;> decide

/-- `p.modTF = .bot` if and only if `p = .mid`. -/
@[simp, grind =]
theorem modTF_eq_bot_iff (p : KleeneThreeChain) : p.modTF = .bot ↔ p = .mid := by
  cases p <;> decide

/-- Membership of `p.modTF` in `tolerantSet` characterizes `p ≠ .mid`. -/
theorem modTF_mem_tolerantSet_iff (p : KleeneThreeChain) : p.modTF ∈ tolerantSet ↔ p ≠ .mid := by
  simp only [mem_tolerantSet_iff]
  cases p <;> decide

/-- Membership of `p.modTF` in `strictSet` characterizes `p ≠ .mid`. -/
theorem modTF_mem_strictSet_iff (p : KleeneThreeChain) : p.modTF ∈ strictSet ↔ p ≠ .mid := by
  simp only [mem_strictSet_iff]
  cases p <;> decide

/-- `p.modTF ∈ tolerantSet` if and only if `p` is classical. -/
theorem modTF_mem_tolerantSet_iff_isClassical (p : KleeneThreeChain) :
    p.modTF ∈ tolerantSet ↔ IsBooleanVal p := by
  simp only [mem_tolerantSet_iff]
  cases p <;> decide

/-- Every output of `KleeneThreeChain.modTF` is a classical truth value. -/
@[simp]
theorem isClassical_modTF (p : KleeneThreeChain) : IsBooleanVal p.modTF := by
  cases p <;> decide

/-- `KleeneThreeChain.modTF` equals the lattice join `p.modT ⊔ p.modF`. -/
theorem modTF_eq_sup_modT_modF (p : KleeneThreeChain) : p.modTF = p.modT ⊔ p.modF := by
  cases p <;> rfl

/-- Non-strictness modality $FB$ on `KleeneThreeChain`: maps `.bot` and `.mid` to `.top`, and
`.top` to `.bot`. -/
@[expose] def modFB : KleeneThreeChain → KleeneThreeChain
  | .bot => .top
  | .mid => .top
  | .top => .bot

/-- Definitional unfolding of `KleeneThreeChain.modFB`. -/
theorem modFB_def (p : KleeneThreeChain) :
    p.modFB = match p with | .bot => .top | .mid => .top | .top => .bot :=
  rfl

/-- Evaluation of `KleeneThreeChain.modFB` at `.bot`. -/
@[simp, grind =] theorem modFB_bot : modFB .bot = .top := rfl

/-- Evaluation of `KleeneThreeChain.modFB` at `.mid`. -/
@[simp, grind =] theorem modFB_mid : modFB .mid = .top := rfl

/-- Evaluation of `KleeneThreeChain.modFB` at `.top`. -/
@[simp, grind =] theorem modFB_top : modFB .top = .bot := rfl

/-- `p.modFB = .top` if and only if `p ≠ .top`. -/
@[simp, grind =]
theorem modFB_eq_top_iff (p : KleeneThreeChain) : p.modFB = .top ↔ p ≠ .top := by
  cases p <;> decide

/-- `p.modFB = .bot` if and only if `p = .top`. -/
@[simp, grind =]
theorem modFB_eq_bot_iff (p : KleeneThreeChain) : p.modFB = .bot ↔ p = .top := by
  cases p <;> decide

/-- Membership of `p.modFB` in `tolerantSet` characterizes `p ≠ .top`. -/
theorem modFB_mem_tolerantSet_iff (p : KleeneThreeChain) : p.modFB ∈ tolerantSet ↔ p ≠ .top := by
  simp only [mem_tolerantSet_iff]
  cases p <;> decide

/-- Membership of `p.modFB` in `strictSet` characterizes `p ≠ .top`. -/
theorem modFB_mem_strictSet_iff (p : KleeneThreeChain) : p.modFB ∈ strictSet ↔ p ≠ .top := by
  simp only [mem_strictSet_iff]
  cases p <;> decide

/-- Every output of `KleeneThreeChain.modFB` is a classical truth value. -/
@[simp]
theorem isClassical_modFB (p : KleeneThreeChain) : IsBooleanVal p.modFB := by
  cases p <;> decide

/-- `KleeneThreeChain.modFB` equals the lattice join `p.modF ⊔ p.modB`. -/
theorem modFB_eq_sup_modF_modB (p : KleeneThreeChain) : p.modFB = p.modF ⊔ p.modB := by
  cases p <;> rfl

/-- `KleeneThreeChain.modFB` equals the involution of `p.modT`. -/
theorem modFB_eq_inv_modT (p : KleeneThreeChain) : p.modFB = p.modT.inv := by
  cases p <;> rfl

/-- `p.modTB = p.modT` if and only if `p` is classical. -/
theorem modTB_eq_modT_iff_isClassical (p : KleeneThreeChain) :
    p.modTB = p.modT ↔ IsBooleanVal p := by
  cases p <;> decide

/-- `p.modT = p` if and only if `p` is classical. -/
theorem modT_eq_self_iff_isClassical (p : KleeneThreeChain) :
    p.modT = p ↔ IsBooleanVal p := by
  cases p <;> decide

/-- `p.modFB = p.modF` if and only if `p` is classical. -/
theorem modFB_eq_modF_iff_isClassical (p : KleeneThreeChain) :
    p.modFB = p.modF ↔ IsBooleanVal p := by
  cases p <;> decide

/-- `p.modF = p.inv` if and only if `p` is classical. -/
theorem modF_eq_inv_iff_isClassical (p : KleeneThreeChain) :
    p.modF = p.inv ↔ IsBooleanVal p := by
  cases p <;> decide

/-- Five-fold characterization of classicality on `KleeneThreeChain`. -/
theorem tfae_isClassical (p : KleeneThreeChain) :
    [p.modTF ∈ tolerantSet, p.modTB = p.modT, p.modT = p,
      p.modFB = p.modF, p.modF = p.inv].TFAE := by
  tfae_have 1 ↔ 2 :=
    (modTF_mem_tolerantSet_iff_isClassical p).trans (modTB_eq_modT_iff_isClassical p).symm
  tfae_have 2 ↔ 3 :=
    (modTB_eq_modT_iff_isClassical p).trans (modT_eq_self_iff_isClassical p).symm
  tfae_have 3 ↔ 4 :=
    (modT_eq_self_iff_isClassical p).trans (modFB_eq_modF_iff_isClassical p).symm
  tfae_have 4 ↔ 5 :=
    (modFB_eq_modF_iff_isClassical p).trans (modF_eq_inv_iff_isClassical p).symm
  tfae_finish

/-! ### Binary implications, biconditionals, order connective, and literal equality -/

/-- Weak material implication on `KleeneThreeChain`: $p \to_w q := p' \sqcup q$. -/
@[expose] def weakImp (p q : KleeneThreeChain) : KleeneThreeChain :=
  p.inv ⊔ q

/-- Definitional unfolding of `KleeneThreeChain.weakImp`. -/
theorem weakImp_def (p q : KleeneThreeChain) : p.weakImp q = p.inv ⊔ q :=
  rfl

/-- Evaluation of `KleeneThreeChain.weakImp` when the antecedent is `.bot`. -/
@[simp, grind =] theorem weakImp_bot_left (q : KleeneThreeChain) : weakImp .bot q = .top := by
  cases q <;> rfl

/-- Evaluation of `KleeneThreeChain.weakImp` when the consequent is `.top`. -/
@[simp, grind =] theorem weakImp_top_right (p : KleeneThreeChain) :
    weakImp p .top = .top := by
  cases p <;> rfl

/-- Evaluation of `KleeneThreeChain.weakImp` when the antecedent is `.top`. -/
@[simp, grind =] theorem weakImp_top_left (q : KleeneThreeChain) : weakImp .top q = q := by
  cases q <;> rfl

/-- Evaluation of `KleeneThreeChain.weakImp` at `(.mid, .bot)`. -/
@[simp, grind =] theorem weakImp_mid_bot : weakImp .mid .bot = .mid := rfl

/-- Evaluation of `KleeneThreeChain.weakImp` at `(.mid, .mid)`. -/
@[simp, grind =] theorem weakImp_mid_mid : weakImp .mid .mid = .mid := rfl

/-- `p.weakImp q = .top` if and only if `p = .bot ∨ q = .top`. -/
@[simp, grind =]
theorem weakImp_eq_top_iff (p q : KleeneThreeChain) :
    p.weakImp q = .top ↔ p = .bot ∨ q = .top := by
  cases p <;> cases q <;> decide

/-- `p.weakImp q = .bot` if and only if `p = .top ∧ q = .bot`. -/
@[simp, grind =]
theorem weakImp_eq_bot_iff (p q : KleeneThreeChain) :
    p.weakImp q = .bot ↔ p = .top ∧ q = .bot := by
  cases p <;> cases q <;> decide

/-- Tolerant truth of `p.weakImp q` characterizes `p ∈ strictSet → q ∈ tolerantSet`. -/
theorem weakImp_mem_tolerantSet_iff (p q : KleeneThreeChain) :
    p.weakImp q ∈ tolerantSet ↔ (p ∈ strictSet → q ∈ tolerantSet) := by
  simp only [mem_tolerantSet_iff, mem_strictSet_iff]
  cases p <;> cases q <;> decide

/-- Strict truth of `p.weakImp q` characterizes `p ∈ tolerantSet → q ∈ strictSet`. -/
theorem weakImp_mem_strictSet_iff (p q : KleeneThreeChain) :
    p.weakImp q ∈ strictSet ↔ (p ∈ tolerantSet → q ∈ strictSet) := by
  simp only [mem_strictSet_iff, mem_tolerantSet_iff]
  cases p <;> cases q <;> decide

/-- Strong implication on `KleeneThreeChain`: $p \to_s q := p \to_w T q = p' \sqcup T q$. -/
@[expose] def strongImp (p q : KleeneThreeChain) : KleeneThreeChain :=
  p.weakImp q.modT

/-- Definitional unfolding of `KleeneThreeChain.strongImp`. -/
theorem strongImp_def (p q : KleeneThreeChain) : p.strongImp q = p.weakImp q.modT :=
  rfl

/-- Evaluation of `KleeneThreeChain.strongImp` when the antecedent is `.bot`. -/
@[simp, grind =] theorem strongImp_bot_left (q : KleeneThreeChain) :
    strongImp .bot q = .top := by
  cases q <;> rfl

/-- Evaluation of `KleeneThreeChain.strongImp` when the consequent is `.top`. -/
@[simp, grind =] theorem strongImp_top_right (p : KleeneThreeChain) :
    strongImp p .top = .top := by
  cases p <;> rfl

/-- Evaluation of `KleeneThreeChain.strongImp` at `(.mid, .bot)`. -/
@[simp, grind =] theorem strongImp_mid_bot : strongImp .mid .bot = .mid := rfl

/-- Evaluation of `KleeneThreeChain.strongImp` at `(.mid, .mid)`. -/
@[simp, grind =] theorem strongImp_mid_mid : strongImp .mid .mid = .mid := rfl

/-- Evaluation of `KleeneThreeChain.strongImp` at `(.top, .bot)`. -/
@[simp, grind =] theorem strongImp_top_bot : strongImp .top .bot = .bot := rfl

/-- Evaluation of `KleeneThreeChain.strongImp` at `(.top, .mid)`. -/
@[simp, grind =] theorem strongImp_top_mid : strongImp .top .mid = .bot := rfl

/-- Evaluation of `KleeneThreeChain.strongImp` when the antecedent is `.top`. -/
theorem strongImp_top_left (q : KleeneThreeChain) : strongImp .top q = q.modT := by
  cases q <;> rfl

/-- `p.strongImp q = .top` if and only if `p = .bot ∨ q = .top`. -/
@[simp, grind =]
theorem strongImp_eq_top_iff (p q : KleeneThreeChain) :
    p.strongImp q = .top ↔ p = .bot ∨ q = .top := by
  cases p <;> cases q <;> decide

/-- `p.strongImp q = .bot` if and only if `p = .top ∧ q ≠ .top`. -/
@[simp, grind =]
theorem strongImp_eq_bot_iff (p q : KleeneThreeChain) :
    p.strongImp q = .bot ↔ p = .top ∧ q ≠ .top := by
  cases p <;> cases q <;> decide

/-- Tolerant truth of `p.strongImp q` characterizes `p ∈ strictSet → q ∈ strictSet`. -/
theorem strongImp_mem_tolerantSet_iff (p q : KleeneThreeChain) :
    p.strongImp q ∈ tolerantSet ↔ (p ∈ strictSet → q ∈ strictSet) := by
  simp only [mem_tolerantSet_iff, mem_strictSet_iff]
  cases p <;> cases q <;> decide

/-- Strict truth of `p.strongImp q` characterizes `p ∈ tolerantSet → q ∈ strictSet`. -/
theorem strongImp_mem_strictSet_iff (p q : KleeneThreeChain) :
    p.strongImp q ∈ strictSet ↔ (p ∈ tolerantSet → q ∈ strictSet) := by
  simp only [mem_strictSet_iff, mem_tolerantSet_iff]
  cases p <;> cases q <;> decide

/-- Validity-preserving implication on `KleeneThreeChain`:
$p \to_v q := (TB\,p) \to_w q = (TB\,p)' \sqcup q$. -/
@[expose] def validImp (p q : KleeneThreeChain) : KleeneThreeChain :=
  p.modTB.weakImp q

/-- Definitional unfolding of `KleeneThreeChain.validImp`. -/
theorem validImp_def (p q : KleeneThreeChain) : p.validImp q = p.modTB.weakImp q :=
  rfl

/-- Evaluation of `KleeneThreeChain.validImp` when the antecedent is `.bot`. -/
@[simp, grind =] theorem validImp_bot_left (q : KleeneThreeChain) :
    validImp .bot q = .top := by
  cases q <;> rfl

/-- Evaluation of `KleeneThreeChain.validImp` when the antecedent is `.mid`. -/
@[simp, grind =] theorem validImp_mid_left (q : KleeneThreeChain) : validImp .mid q = q := by
  cases q <;> rfl

/-- Evaluation of `KleeneThreeChain.validImp` when the antecedent is `.top`. -/
@[simp, grind =] theorem validImp_top_left (q : KleeneThreeChain) : validImp .top q = q := by
  cases q <;> rfl

/-- Evaluation of `KleeneThreeChain.validImp` when the consequent is `.top`. -/
@[simp, grind =] theorem validImp_top_right (p : KleeneThreeChain) :
    validImp p .top = .top := by
  cases p <;> rfl

/-- `p.validImp q = .top` if and only if `p = .bot ∨ q = .top`. -/
@[simp, grind =]
theorem validImp_eq_top_iff (p q : KleeneThreeChain) :
    p.validImp q = .top ↔ p = .bot ∨ q = .top := by
  cases p <;> cases q <;> decide

/-- `p.validImp q = .bot` if and only if `p ≠ .bot ∧ q = .bot`. -/
@[simp, grind =]
theorem validImp_eq_bot_iff (p q : KleeneThreeChain) :
    p.validImp q = .bot ↔ p ≠ .bot ∧ q = .bot := by
  cases p <;> cases q <;> decide

/-- Tolerant truth of `p.validImp q` characterizes `p ∈ tolerantSet → q ∈ tolerantSet`. -/
theorem validImp_mem_tolerantSet_iff (p q : KleeneThreeChain) :
    p.validImp q ∈ tolerantSet ↔ (p ∈ tolerantSet → q ∈ tolerantSet) := by
  simp only [mem_tolerantSet_iff]
  cases p <;> cases q <;> decide

/-- Strict truth of `p.validImp q` characterizes `p ∈ tolerantSet → q ∈ strictSet`. -/
theorem validImp_mem_strictSet_iff (p q : KleeneThreeChain) :
    p.validImp q ∈ strictSet ↔ (p ∈ tolerantSet → q ∈ strictSet) := by
  simp only [mem_strictSet_iff, mem_tolerantSet_iff]
  cases p <;> cases q <;> decide

/-- Contrapositive duality between `validImp` and `strongImp`. -/
theorem validImp_eq_strongImp_inv (p q : KleeneThreeChain) :
    p.validImp q = q.inv.strongImp p.inv := by
  cases p <;> cases q <;> rfl

/-- Order connective on `KleeneThreeChain`: conjunction of `strongImp` and `validImp`. -/
@[expose] def orderConn (p q : KleeneThreeChain) : KleeneThreeChain :=
  p.strongImp q ⊓ p.validImp q

/-- Definitional unfolding of `KleeneThreeChain.orderConn`. -/
theorem orderConn_def (p q : KleeneThreeChain) :
    p.orderConn q = p.strongImp q ⊓ p.validImp q :=
  rfl

/-- Evaluation of `KleeneThreeChain.orderConn` when the left argument is `.bot`. -/
@[simp, grind =] theorem orderConn_bot_left (q : KleeneThreeChain) :
    orderConn .bot q = .top := by
  cases q <;> rfl

/-- Evaluation of `KleeneThreeChain.orderConn` when the right argument is `.top`. -/
@[simp, grind =] theorem orderConn_top_right (p : KleeneThreeChain) :
    orderConn p .top = .top := by
  cases p <;> rfl

/-- Evaluation of `KleeneThreeChain.orderConn` at `(.mid, .bot)`. -/
@[simp, grind =] theorem orderConn_mid_bot : orderConn .mid .bot = .bot := rfl

/-- Evaluation of `KleeneThreeChain.orderConn` at `(.mid, .mid)`. -/
@[simp, grind =] theorem orderConn_mid_mid : orderConn .mid .mid = .mid := rfl

/-- Evaluation of `KleeneThreeChain.orderConn` at `(.top, .bot)`. -/
@[simp, grind =] theorem orderConn_top_bot : orderConn .top .bot = .bot := rfl

/-- Evaluation of `KleeneThreeChain.orderConn` at `(.top, .mid)`. -/
@[simp, grind =] theorem orderConn_top_mid : orderConn .top .mid = .bot := rfl

/-- `p.orderConn q = .top` if and only if `p = .bot ∨ q = .top`. -/
@[simp, grind =]
theorem orderConn_eq_top_iff (p q : KleeneThreeChain) :
    p.orderConn q = .top ↔ p = .bot ∨ q = .top := by
  cases p <;> cases q <;> decide

/-- `p.orderConn q = .bot` if and only if `q < p`. -/
@[simp, grind =]
theorem orderConn_eq_bot_iff (p q : KleeneThreeChain) : p.orderConn q = .bot ↔ q < p := by
  cases p <;> cases q <;> decide

/-- Tolerant truth of `p.orderConn q` characterizes the truth order `p ≤ q`. -/
theorem orderConn_mem_tolerantSet_iff (p q : KleeneThreeChain) :
    p.orderConn q ∈ tolerantSet ↔ p ≤ q := by
  simp only [mem_tolerantSet_iff]
  cases p <;> cases q <;> decide

/-- Strict truth of `p.orderConn q` characterizes `p ∈ tolerantSet → q ∈ strictSet`. -/
theorem orderConn_mem_strictSet_iff (p q : KleeneThreeChain) :
    p.orderConn q ∈ strictSet ↔ (p ∈ tolerantSet → q ∈ strictSet) := by
  simp only [mem_strictSet_iff, mem_tolerantSet_iff]
  cases p <;> cases q <;> decide

/-- Weak biconditional on `KleeneThreeChain`: $(p \to_w q) \sqcap (q \to_w p)$. -/
@[expose] def weakIff (p q : KleeneThreeChain) : KleeneThreeChain :=
  p.weakImp q ⊓ q.weakImp p

/-- Definitional unfolding of `KleeneThreeChain.weakIff`. -/
theorem weakIff_def (p q : KleeneThreeChain) : p.weakIff q = p.weakImp q ⊓ q.weakImp p :=
  rfl

/-- Evaluation of `KleeneThreeChain.weakIff` when the left argument is `.mid`. -/
@[simp, grind =] theorem weakIff_mid_left (q : KleeneThreeChain) : weakIff .mid q = .mid := by
  cases q <;> rfl

/-- Evaluation of `KleeneThreeChain.weakIff` when the right argument is `.mid`. -/
@[simp, grind =] theorem weakIff_mid_right (p : KleeneThreeChain) : weakIff p .mid = .mid := by
  cases p <;> rfl

/-- Evaluation of `KleeneThreeChain.weakIff` at `(.bot, .bot)`. -/
@[simp, grind =] theorem weakIff_bot_bot : weakIff .bot .bot = .top := rfl

/-- Evaluation of `KleeneThreeChain.weakIff` at `(.bot, .top)`. -/
@[simp, grind =] theorem weakIff_bot_top : weakIff .bot .top = .bot := rfl

/-- Evaluation of `KleeneThreeChain.weakIff` at `(.top, .bot)`. -/
@[simp, grind =] theorem weakIff_top_bot : weakIff .top .bot = .bot := rfl

/-- Evaluation of `KleeneThreeChain.weakIff` at `(.top, .top)`. -/
@[simp, grind =] theorem weakIff_top_top : weakIff .top .top = .top := rfl

/-- Symmetry of `KleeneThreeChain.weakIff`. -/
theorem weakIff_comm (p q : KleeneThreeChain) : p.weakIff q = q.weakIff p := by
  cases p <;> cases q <;> rfl

/-- `p.weakIff q = .top` if and only if both arguments are `.top` or both are `.bot`. -/
@[simp, grind =]
theorem weakIff_eq_top_iff (p q : KleeneThreeChain) :
    p.weakIff q = .top ↔ (p = .top ∧ q = .top) ∨ (p = .bot ∧ q = .bot) := by
  cases p <;> cases q <;> decide

/-- `p.weakIff q = .bot` if and only if `{p, q} = {.bot, .top}`. -/
@[simp, grind =]
theorem weakIff_eq_bot_iff (p q : KleeneThreeChain) :
    p.weakIff q = .bot ↔ (p = .bot ∧ q = .top) ∨ (p = .top ∧ q = .bot) := by
  cases p <;> cases q <;> decide

/-- Tolerant truth of `p.weakIff q` holds if and only if strict truth of each implies tolerant
truth of the other. -/
theorem weakIff_mem_tolerantSet_iff (p q : KleeneThreeChain) :
    p.weakIff q ∈ tolerantSet ↔
      (p ∈ strictSet → q ∈ tolerantSet) ∧ (q ∈ strictSet → p ∈ tolerantSet) := by
  simp only [mem_tolerantSet_iff, mem_strictSet_iff]
  cases p <;> cases q <;> decide

/-- Strict truth of `p.weakIff q` holds if and only if both arguments agree classically. -/
theorem weakIff_mem_strictSet_iff (p q : KleeneThreeChain) :
    p.weakIff q ∈ strictSet ↔ (p = .top ∧ q = .top) ∨ (p = .bot ∧ q = .bot) := by
  simp only [mem_strictSet_iff]
  cases p <;> cases q <;> decide

/-- Validity biconditional on `KleeneThreeChain`: $(p \to_v q) \sqcap (q \to_v p)$. -/
@[expose] def validIff (p q : KleeneThreeChain) : KleeneThreeChain :=
  p.validImp q ⊓ q.validImp p

/-- Definitional unfolding of `KleeneThreeChain.validIff`. -/
theorem validIff_def (p q : KleeneThreeChain) : p.validIff q = p.validImp q ⊓ q.validImp p :=
  rfl

/-- Evaluation of `KleeneThreeChain.validIff` at `(.bot, .bot)`. -/
@[simp, grind =] theorem validIff_bot_bot : validIff .bot .bot = .top := rfl

/-- Evaluation of `KleeneThreeChain.validIff` at `(.bot, .mid)`. -/
@[simp, grind =] theorem validIff_bot_mid : validIff .bot .mid = .bot := rfl

/-- Evaluation of `KleeneThreeChain.validIff` at `(.bot, .top)`. -/
@[simp, grind =] theorem validIff_bot_top : validIff .bot .top = .bot := rfl

/-- Evaluation of `KleeneThreeChain.validIff` at `(.mid, .bot)`. -/
@[simp, grind =] theorem validIff_mid_bot : validIff .mid .bot = .bot := rfl

/-- Evaluation of `KleeneThreeChain.validIff` at `(.mid, .mid)`. -/
@[simp, grind =] theorem validIff_mid_mid : validIff .mid .mid = .mid := rfl

/-- Evaluation of `KleeneThreeChain.validIff` at `(.mid, .top)`. -/
@[simp, grind =] theorem validIff_mid_top : validIff .mid .top = .mid := rfl

/-- Evaluation of `KleeneThreeChain.validIff` at `(.top, .bot)`. -/
@[simp, grind =] theorem validIff_top_bot : validIff .top .bot = .bot := rfl

/-- Evaluation of `KleeneThreeChain.validIff` at `(.top, .mid)`. -/
@[simp, grind =] theorem validIff_top_mid : validIff .top .mid = .mid := rfl

/-- Evaluation of `KleeneThreeChain.validIff` at `(.top, .top)`. -/
@[simp, grind =] theorem validIff_top_top : validIff .top .top = .top := rfl

/-- Symmetry of `KleeneThreeChain.validIff`. -/
theorem validIff_comm (p q : KleeneThreeChain) : p.validIff q = q.validIff p := by
  cases p <;> cases q <;> rfl

/-- Tolerant truth of `p.validIff q` characterizes `p ∈ tolerantSet ↔ q ∈ tolerantSet`. -/
theorem validIff_mem_tolerantSet_iff (p q : KleeneThreeChain) :
    p.validIff q ∈ tolerantSet ↔ (p ∈ tolerantSet ↔ q ∈ tolerantSet) := by
  simp only [mem_tolerantSet_iff]
  cases p <;> cases q <;> decide

/-- Strict truth of `p.validIff q` holds if and only if both arguments agree classically. -/
theorem validIff_mem_strictSet_iff (p q : KleeneThreeChain) :
    p.validIff q ∈ strictSet ↔ (p = .top ∧ q = .top) ∨ (p = .bot ∧ q = .bot) := by
  simp only [mem_strictSet_iff]
  cases p <;> cases q <;> decide

/-- Strong biconditional on `KleeneThreeChain`: $(p \to_s q) \sqcap (q \to_s p)$. -/
@[expose] def strongIff (p q : KleeneThreeChain) : KleeneThreeChain :=
  p.strongImp q ⊓ q.strongImp p

/-- Definitional unfolding of `KleeneThreeChain.strongIff`. -/
theorem strongIff_def (p q : KleeneThreeChain) :
    p.strongIff q = p.strongImp q ⊓ q.strongImp p :=
  rfl

/-- Evaluation of `KleeneThreeChain.strongIff` at `(.bot, .bot)`. -/
@[simp, grind =] theorem strongIff_bot_bot : strongIff .bot .bot = .top := rfl

/-- Evaluation of `KleeneThreeChain.strongIff` at `(.bot, .mid)`. -/
@[simp, grind =] theorem strongIff_bot_mid : strongIff .bot .mid = .mid := rfl

/-- Evaluation of `KleeneThreeChain.strongIff` at `(.bot, .top)`. -/
@[simp, grind =] theorem strongIff_bot_top : strongIff .bot .top = .bot := rfl

/-- Evaluation of `KleeneThreeChain.strongIff` at `(.mid, .bot)`. -/
@[simp, grind =] theorem strongIff_mid_bot : strongIff .mid .bot = .mid := rfl

/-- Evaluation of `KleeneThreeChain.strongIff` at `(.mid, .mid)`. -/
@[simp, grind =] theorem strongIff_mid_mid : strongIff .mid .mid = .mid := rfl

/-- Evaluation of `KleeneThreeChain.strongIff` at `(.mid, .top)`. -/
@[simp, grind =] theorem strongIff_mid_top : strongIff .mid .top = .bot := rfl

/-- Evaluation of `KleeneThreeChain.strongIff` at `(.top, .bot)`. -/
@[simp, grind =] theorem strongIff_top_bot : strongIff .top .bot = .bot := rfl

/-- Evaluation of `KleeneThreeChain.strongIff` at `(.top, .mid)`. -/
@[simp, grind =] theorem strongIff_top_mid : strongIff .top .mid = .bot := rfl

/-- Evaluation of `KleeneThreeChain.strongIff` at `(.top, .top)`. -/
@[simp, grind =] theorem strongIff_top_top : strongIff .top .top = .top := rfl

/-- Symmetry of `KleeneThreeChain.strongIff`. -/
theorem strongIff_comm (p q : KleeneThreeChain) : p.strongIff q = q.strongIff p := by
  cases p <;> cases q <;> rfl

/-- `p.strongIff q = .top` if and only if both arguments are `.top` or both are `.bot`. -/
@[simp, grind =]
theorem strongIff_eq_top_iff (p q : KleeneThreeChain) :
    p.strongIff q = .top ↔ (p = .top ∧ q = .top) ∨ (p = .bot ∧ q = .bot) := by
  cases p <;> cases q <;> decide

/-- `p.strongIff q = .bot` if and only if exactly one argument equals `.top`. -/
@[simp, grind =]
theorem strongIff_eq_bot_iff (p q : KleeneThreeChain) :
    p.strongIff q = .bot ↔ (p = .top ∧ q ≠ .top) ∨ (p ≠ .top ∧ q = .top) := by
  cases p <;> cases q <;> decide

/-- Tolerant truth of `p.strongIff q` characterizes `p ∈ strictSet ↔ q ∈ strictSet`. -/
theorem strongIff_mem_tolerantSet_iff (p q : KleeneThreeChain) :
    p.strongIff q ∈ tolerantSet ↔ (p ∈ strictSet ↔ q ∈ strictSet) := by
  simp only [mem_tolerantSet_iff, mem_strictSet_iff]
  cases p <;> cases q <;> decide

/-- Strict truth of `p.strongIff q` holds if and only if both arguments agree classically. -/
theorem strongIff_mem_strictSet_iff (p q : KleeneThreeChain) :
    p.strongIff q ∈ strictSet ↔ (p = .top ∧ q = .top) ∨ (p = .bot ∧ q = .bot) := by
  simp only [mem_strictSet_iff]
  cases p <;> cases q <;> decide

/-- Crisp literal equality on `KleeneThreeChain`:
$(T p \sqcap T q) \sqcup (B p \sqcap B q) \sqcup (F p \sqcap F q)$. -/
@[expose] def literalEq (p q : KleeneThreeChain) : KleeneThreeChain :=
  ((p.modT ⊓ q.modT) ⊔ (p.modB ⊓ q.modB)) ⊔ (p.modF ⊓ q.modF)

/-- Definitional unfolding of `KleeneThreeChain.literalEq`. -/
theorem literalEq_def (p q : KleeneThreeChain) :
    p.literalEq q = ((p.modT ⊓ q.modT) ⊔ (p.modB ⊓ q.modB)) ⊔ (p.modF ⊓ q.modF) :=
  rfl

/-- `KleeneThreeChain.literalEq` evaluates to `.top` on equal arguments. -/
@[simp, grind =] theorem literalEq_self (p : KleeneThreeChain) : literalEq p p = .top := by
  cases p <;> rfl

/-- Evaluation of `KleeneThreeChain.literalEq` at `(.bot, .mid)`. -/
@[simp, grind =] theorem literalEq_bot_mid : literalEq .bot .mid = .bot := rfl

/-- Evaluation of `KleeneThreeChain.literalEq` at `(.bot, .top)`. -/
@[simp, grind =] theorem literalEq_bot_top : literalEq .bot .top = .bot := rfl

/-- Evaluation of `KleeneThreeChain.literalEq` at `(.mid, .bot)`. -/
@[simp, grind =] theorem literalEq_mid_bot : literalEq .mid .bot = .bot := rfl

/-- Evaluation of `KleeneThreeChain.literalEq` at `(.mid, .top)`. -/
@[simp, grind =] theorem literalEq_mid_top : literalEq .mid .top = .bot := rfl

/-- Evaluation of `KleeneThreeChain.literalEq` at `(.top, .bot)`. -/
@[simp, grind =] theorem literalEq_top_bot : literalEq .top .bot = .bot := rfl

/-- Evaluation of `KleeneThreeChain.literalEq` at `(.top, .mid)`. -/
@[simp, grind =] theorem literalEq_top_mid : literalEq .top .mid = .bot := rfl

/-- Symmetry of `KleeneThreeChain.literalEq`. -/
theorem literalEq_comm (p q : KleeneThreeChain) : p.literalEq q = q.literalEq p := by
  cases p <;> cases q <;> rfl

/-- `p.literalEq q = .top` if and only if `p = q`. -/
@[simp, grind =]
theorem literalEq_eq_top_iff (p q : KleeneThreeChain) : p.literalEq q = .top ↔ p = q := by
  cases p <;> cases q <;> decide

/-- `p.literalEq q = .bot` if and only if `p ≠ q`. -/
@[simp, grind =]
theorem literalEq_eq_bot_iff (p q : KleeneThreeChain) : p.literalEq q = .bot ↔ p ≠ q := by
  cases p <;> cases q <;> decide

/-- Membership of `p.literalEq q` in `tolerantSet` characterizes `p = q`. -/
theorem literalEq_mem_tolerantSet_iff (p q : KleeneThreeChain) :
    p.literalEq q ∈ tolerantSet ↔ p = q := by
  simp only [mem_tolerantSet_iff]
  cases p <;> cases q <;> decide

/-- Membership of `p.literalEq q` in `strictSet` characterizes `p = q`. -/
theorem literalEq_mem_strictSet_iff (p q : KleeneThreeChain) :
    p.literalEq q ∈ strictSet ↔ p = q := by
  simp only [mem_strictSet_iff]
  cases p <;> cases q <;> decide

/-- Every output of `KleeneThreeChain.literalEq` is a classical truth value. -/
@[simp]
theorem isClassical_literalEq (p q : KleeneThreeChain) : IsBooleanVal (p.literalEq q) := by
  cases p <;> cases q <;> decide

/-! ### Designated-set calculus -/

/-- Tolerant truth of a lattice join `p ⊔ q` is equivalent to tolerant truth of `p` or `q`. -/
theorem sup_mem_tolerantSet_iff (p q : KleeneThreeChain) :
    p ⊔ q ∈ tolerantSet ↔ p ∈ tolerantSet ∨ q ∈ tolerantSet := by
  simp only [mem_tolerantSet_iff]
  cases p <;> cases q <;> decide

/-- Tolerant truth of a lattice meet `p ⊓ q` is equivalent to tolerant truth of both `p` and
`q`. -/
theorem inf_mem_tolerantSet_iff (p q : KleeneThreeChain) :
    p ⊓ q ∈ tolerantSet ↔ p ∈ tolerantSet ∧ q ∈ tolerantSet := by
  simp only [mem_tolerantSet_iff]
  cases p <;> cases q <;> decide

/-- Strict truth of a lattice join `p ⊔ q` is equivalent to strict truth of `p` or `q`. -/
theorem sup_mem_strictSet_iff (p q : KleeneThreeChain) :
    p ⊔ q ∈ strictSet ↔ p ∈ strictSet ∨ q ∈ strictSet := by
  simp only [mem_strictSet_iff]
  cases p <;> cases q <;> decide

/-- Strict truth of a lattice meet `p ⊓ q` is equivalent to strict truth of both `p` and `q`. -/
theorem inf_mem_strictSet_iff (p q : KleeneThreeChain) :
    p ⊓ q ∈ strictSet ↔ p ∈ strictSet ∧ q ∈ strictSet := by
  simp only [mem_strictSet_iff]
  cases p <;> cases q <;> decide

/-- `p.inv ∈ tolerantSet` if and only if `p ∉ strictSet`. -/
theorem inv_mem_tolerantSet_iff (p : KleeneThreeChain) :
    p.inv ∈ tolerantSet ↔ p ∉ strictSet := by
  simp only [mem_tolerantSet_iff, mem_strictSet_iff]
  cases p <;> decide

/-- `p.inv ∈ strictSet` if and only if `p ∉ tolerantSet`. -/
theorem inv_mem_strictSet_iff (p : KleeneThreeChain) :
    p.inv ∈ strictSet ↔ p ∉ tolerantSet := by
  simp only [mem_strictSet_iff, mem_tolerantSet_iff]
  cases p <;> decide

/-- Tolerant excluded middle: `p ⊔ p.inv ∈ tolerantSet` for every `p : KleeneThreeChain`. -/
theorem sup_inv_mem_tolerantSet (p : KleeneThreeChain) : p ⊔ p.inv ∈ tolerantSet := by
  simp only [mem_tolerantSet_iff]
  cases p <;> decide

/-- Paraconsistency of `tolerantSet`: `KleeneThreeChain.mid` satisfies
`p ⊓ p.inv ∈ tolerantSet`. -/
theorem exists_inf_inv_mem_tolerantSet : ∃ p : KleeneThreeChain, p ⊓ p.inv ∈ tolerantSet :=
  ⟨.mid, by rw [mem_tolerantSet_iff]; decide⟩

/-! ### Infinitary lattice operations and non-global complete lattice constructor -/

/-- Infinitary supremum on `KleeneThreeChain`. -/
noncomputable def kSup (S : Set KleeneThreeChain) : KleeneThreeChain := by
  classical exact if .top ∈ S then .top else if .mid ∈ S then .mid else .bot

/-- Definitional unfolding of `KleeneThreeChain.kSup`. -/
theorem kSup_def (S : Set KleeneThreeChain) :
    kSup S = by classical exact if .top ∈ S then .top else if .mid ∈ S then .mid else .bot := by
  rfl

/-- Infinitary infimum on `KleeneThreeChain`. -/
noncomputable def kInf (S : Set KleeneThreeChain) : KleeneThreeChain := by
  classical exact if .bot ∈ S then .bot else if .mid ∈ S then .mid else .top

/-- Definitional unfolding of `KleeneThreeChain.kInf`. -/
theorem kInf_def (S : Set KleeneThreeChain) :
    kInf S = by classical exact if .bot ∈ S then .bot else if .mid ∈ S then .mid else .top := by
  rfl

/-- Every element of `S` is bounded above by `kSup S`. -/
theorem le_kSup {S : Set KleeneThreeChain} {x : KleeneThreeChain} (hx : x ∈ S) : x ≤ kSup S := by
  rw [kSup_def]
  split_ifs with ht hm
  · exact le_top
  · cases x with
    | bot => exact bot_le
    | mid => exact le_rfl
    | top => exact absurd hx ht
  · cases x with
    | bot => exact le_rfl
    | mid => exact absurd hx hm
    | top => exact absurd hx ht

/-- `kSup S` is the least upper bound of `S`. -/
theorem kSup_le {S : Set KleeneThreeChain} {x : KleeneThreeChain} (hx : ∀ y ∈ S, y ≤ x) :
    kSup S ≤ x := by
  rw [kSup_def]
  split_ifs with ht hm
  · exact hx .top ht
  · exact hx .mid hm
  · exact bot_le

/-- `kInf S` bounds every element of `S` from below. -/
theorem kInf_le {S : Set KleeneThreeChain} {x : KleeneThreeChain} (hx : x ∈ S) : kInf S ≤ x := by
  rw [kInf_def]
  split_ifs with hb hm
  · exact bot_le
  · cases x with
    | bot => exact absurd hx hb
    | mid => exact le_rfl
    | top => exact le_top
  · cases x with
    | bot => exact absurd hx hb
    | mid => exact absurd hx hm
    | top => exact le_rfl

/-- `kInf S` is the greatest lower bound of `S`. -/
theorem le_kInf {S : Set KleeneThreeChain} {x : KleeneThreeChain} (hx : ∀ y ∈ S, x ≤ y) :
    x ≤ kInf S := by
  rw [kInf_def]
  split_ifs with hb hm
  · exact hx .bot hb
  · exact hx .mid hm
  · exact le_top

/-- `kSup ∅ = .bot`. -/
@[simp]
theorem kSup_empty : kSup (∅ : Set KleeneThreeChain) = .bot := by
  rw [kSup_def]
  simp

/-- `kSup Set.univ = .top`. -/
@[simp]
theorem kSup_univ : kSup (Set.univ : Set KleeneThreeChain) = .top := by
  rw [kSup_def]
  simp

/-- `kSup {p} = p`. -/
@[simp]
theorem kSup_singleton (p : KleeneThreeChain) : kSup ({p} : Set KleeneThreeChain) = p := by
  rw [kSup_def]
  cases p <;> simp

/-- `kSup {p, q} = p ⊔ q`. -/
@[simp]
theorem kSup_pair (p q : KleeneThreeChain) : kSup ({p, q} : Set KleeneThreeChain) = p ⊔ q :=
  le_antisymm
    (kSup_le fun _ hx ↦ by
      rcases hx with rfl | rfl
      · exact le_sup_left
      · exact le_sup_right)
    (sup_le (le_kSup (Set.mem_insert p {q}))
      (le_kSup (Set.mem_insert_of_mem p (Set.mem_singleton q))))

/-- `kInf ∅ = .top`. -/
@[simp]
theorem kInf_empty : kInf (∅ : Set KleeneThreeChain) = .top := by
  rw [kInf_def]
  simp

/-- `kInf Set.univ = .bot`. -/
@[simp]
theorem kInf_univ : kInf (Set.univ : Set KleeneThreeChain) = .bot := by
  rw [kInf_def]
  simp

/-- `kInf {p} = p`. -/
@[simp]
theorem kInf_singleton (p : KleeneThreeChain) : kInf ({p} : Set KleeneThreeChain) = p := by
  rw [kInf_def]
  cases p <;> simp

/-- `kInf {p, q} = p ⊓ q`. -/
@[simp]
theorem kInf_pair (p q : KleeneThreeChain) : kInf ({p, q} : Set KleeneThreeChain) = p ⊓ q :=
  le_antisymm
    (le_inf (kInf_le (Set.mem_insert p {q}))
      (kInf_le (Set.mem_insert_of_mem p (Set.mem_singleton q))))
    (le_kInf fun _ hx ↦ by
      rcases hx with rfl | rfl
      · exact inf_le_left
      · exact inf_le_right)

/-- Monotonicity of `KleeneThreeChain.kSup` with respect to set inclusion. -/
theorem kSup_mono {S T : Set KleeneThreeChain} (h : S ⊆ T) : kSup S ≤ kSup T :=
  kSup_le fun _ hy ↦ le_kSup (h hy)

/-- Antitonicity of `KleeneThreeChain.kInf` with respect to set inclusion. -/
theorem kInf_mono {S T : Set KleeneThreeChain} (h : S ⊆ T) : kInf T ≤ kInf S :=
  le_kInf fun _ hy ↦ kInf_le (h hy)

/-- `kSup S = .top` if and only if `.top ∈ S`. -/
@[simp, grind =]
theorem kSup_eq_top_iff (S : Set KleeneThreeChain) : kSup S = .top ↔ .top ∈ S := by
  rw [kSup_def]
  split_ifs with ht hm <;> simp [ht]

/-- `kSup S = .mid` if and only if `.top ∉ S` and `.mid ∈ S`. -/
theorem kSup_eq_mid_iff (S : Set KleeneThreeChain) : kSup S = .mid ↔ .top ∉ S ∧ .mid ∈ S := by
  rw [kSup_def]
  split_ifs with ht hm
  · simp [ht]
  · simp [ht, hm]
  · simp [hm]

/-- `kSup S = .bot` if and only if every element of `S` equals `.bot`. -/
@[simp, grind =]
theorem kSup_eq_bot_iff (S : Set KleeneThreeChain) :
    kSup S = .bot ↔ ∀ x ∈ S, x = .bot := by
  rw [kSup_def]
  split_ifs with ht hm
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (h .top ht) (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (h .mid hm) (by decide)⟩
  · simp only [true_iff]
    intro x hx
    cases x with
    | bot => rfl
    | mid => exact absurd hx hm
    | top => exact absurd hx ht

/-- `kSup S ∈ tolerantSet` if and only if some element of `S` lies in `tolerantSet`. -/
theorem kSup_mem_tolerantSet_iff (S : Set KleeneThreeChain) :
    kSup S ∈ tolerantSet ↔ ∃ x ∈ S, x ∈ tolerantSet := by
  rw [mem_tolerantSet_iff, ne_eq, kSup_eq_bot_iff]
  constructor
  · intro h
    push Not at h
    rcases h with ⟨x, hx, hxbot⟩
    exact ⟨x, hx, (mem_tolerantSet_iff x).mpr hxbot⟩
  · rintro ⟨x, hx, hxt⟩ hbot
    exact (mem_tolerantSet_iff x).mp hxt (hbot x hx)

/-- `kSup S ∈ strictSet` if and only if some element of `S` lies in `strictSet`. -/
theorem kSup_mem_strictSet_iff (S : Set KleeneThreeChain) :
    kSup S ∈ strictSet ↔ ∃ x ∈ S, x ∈ strictSet := by
  rw [mem_strictSet_iff, kSup_eq_top_iff]
  exact ⟨fun ht ↦ ⟨.top, ht, rfl⟩, fun ⟨x, hx, hxt⟩ ↦ by
    rw [mem_strictSet_iff] at hxt; subst hxt; exact hx⟩

/-- `kInf S = .bot` if and only if `.bot ∈ S`. -/
@[simp, grind =]
theorem kInf_eq_bot_iff (S : Set KleeneThreeChain) : kInf S = .bot ↔ .bot ∈ S := by
  rw [kInf_def]
  split_ifs with hb hm <;> simp [hb]

/-- `kInf S = .mid` if and only if `.bot ∉ S` and `.mid ∈ S`. -/
theorem kInf_eq_mid_iff (S : Set KleeneThreeChain) : kInf S = .mid ↔ .bot ∉ S ∧ .mid ∈ S := by
  rw [kInf_def]
  split_ifs with hb hm
  · simp [hb]
  · simp [hb, hm]
  · simp [hm]

/-- `kInf S = .top` if and only if every element of `S` equals `.top`. -/
@[simp, grind =]
theorem kInf_eq_top_iff (S : Set KleeneThreeChain) :
    kInf S = .top ↔ ∀ x ∈ S, x = .top := by
  rw [kInf_def]
  split_ifs with hb hm
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (h .bot hb) (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (h .mid hm) (by decide)⟩
  · simp only [true_iff]
    intro x hx
    cases x with
    | bot => exact absurd hx hb
    | mid => exact absurd hx hm
    | top => rfl

/-- `kInf S ∈ tolerantSet` if and only if every element of `S` lies in `tolerantSet`. -/
theorem kInf_mem_tolerantSet_iff (S : Set KleeneThreeChain) :
    kInf S ∈ tolerantSet ↔ ∀ x ∈ S, x ∈ tolerantSet := by
  simp only [mem_tolerantSet_iff, ne_eq, kInf_eq_bot_iff]
  exact ⟨fun h x hx hxb ↦ h (hxb ▸ hx), fun h hb ↦ h .bot hb rfl⟩

/-- `kInf S ∈ strictSet` if and only if every element of `S` lies in `strictSet`. -/
theorem kInf_mem_strictSet_iff (S : Set KleeneThreeChain) :
    kInf S ∈ strictSet ↔ ∀ x ∈ S, x ∈ strictSet := by
  simp only [mem_strictSet_iff, kInf_eq_top_iff]

/-- If every element of `S` is classical, then `kSup S` is classical. -/
theorem isClassical_kSup {S : Set KleeneThreeChain} (hS : ∀ x ∈ S, IsBooleanVal x) :
    IsBooleanVal (kSup S) := by
  rw [isBooleanVal_iff_ne_mid, ne_eq]
  intro hm
  exact not_isBooleanVal_mid (hS .mid (kSup_eq_mid_iff S |>.mp hm).2)

/-- If every element of `S` is classical, then `kInf S` is classical. -/
theorem isClassical_kInf {S : Set KleeneThreeChain} (hS : ∀ x ∈ S, IsBooleanVal x) :
    IsBooleanVal (kInf S) := by
  rw [isBooleanVal_iff_ne_mid, ne_eq]
  intro hm
  exact not_isBooleanVal_mid (hS .mid (kInf_eq_mid_iff S |>.mp hm).2)

/-- De Morgan law for `inv` and `kSup`: `(kSup S).inv = kInf (inv '' S)`. -/
theorem inv_kSup (S : Set KleeneThreeChain) : (kSup S).inv = kInf (inv '' S) := by
  rw [kSup_def, kInf_def]
  have hbot : .bot ∈ inv '' S ↔ .top ∈ S :=
    ⟨fun ⟨x, hx, hfx⟩ ↦ by rwa [(inv_eq_bot_iff x).mp hfx] at hx,
      fun ht ↦ ⟨.top, ht, inv_top⟩⟩
  have hmid : .mid ∈ inv '' S ↔ .mid ∈ S :=
    ⟨fun ⟨x, hx, hfx⟩ ↦ by rwa [(inv_eq_mid_iff x).mp hfx] at hx,
      fun hm ↦ ⟨.mid, hm, inv_mid⟩⟩
  by_cases ht : .top ∈ S
  · simp [ht, hbot.mpr ht]
  · have hbot' : .bot ∉ inv '' S := by simp [hbot, ht]
    by_cases hm : .mid ∈ S
    · simp [ht, hm, hbot', hmid.mpr hm]
    · have hmid' : .mid ∉ inv '' S := by simp [hmid, hm]
      simp [ht, hm, hbot', hmid']

/-- De Morgan law for `inv` and `kInf`: `(kInf S).inv = kSup (inv '' S)`. -/
theorem inv_kInf (S : Set KleeneThreeChain) : (kInf S).inv = kSup (inv '' S) := by
  rw [kInf_def, kSup_def]
  have htop : .top ∈ inv '' S ↔ .bot ∈ S :=
    ⟨fun ⟨x, hx, hfx⟩ ↦ by rwa [(inv_eq_top_iff x).mp hfx] at hx,
      fun hb ↦ ⟨.bot, hb, inv_bot⟩⟩
  have hmid : .mid ∈ inv '' S ↔ .mid ∈ S :=
    ⟨fun ⟨x, hx, hfx⟩ ↦ by rwa [(inv_eq_mid_iff x).mp hfx] at hx,
      fun hm ↦ ⟨.mid, hm, inv_mid⟩⟩
  by_cases hb : .bot ∈ S
  · simp [hb, htop.mpr hb]
  · have htop' : .top ∉ inv '' S := by simp [htop, hb]
    by_cases hm : .mid ∈ S
    · simp [hb, hm, htop', hmid.mpr hm]
    · have hmid' : .mid ∉ inv '' S := by simp [hmid, hm]
      simp [hb, hm, htop', hmid']

/-- `modT` commutes with `kSup`: `(kSup S).modT = kSup (modT '' S)`. -/
theorem modT_kSup (S : Set KleeneThreeChain) : (kSup S).modT = kSup (modT '' S) := by
  rw [kSup_def, kSup_def]
  have htop : .top ∈ modT '' S ↔ .top ∈ S :=
    ⟨fun ⟨x, hx, hfx⟩ ↦ by rwa [(modT_eq_top_iff x).mp hfx] at hx,
      fun ht ↦ ⟨.top, ht, modT_top⟩⟩
  have hmid : .mid ∉ modT '' S := by
    rintro ⟨x, _, hfx⟩
    cases x <;> simp at hfx
  by_cases ht : .top ∈ S
  · simp [ht, htop.mpr ht]
  · have htop' : .top ∉ modT '' S := by simp [htop, ht]
    by_cases hm : .mid ∈ S <;> simp [ht, hm, htop', hmid]

/-- `modT` commutes with `kInf`: `(kInf S).modT = kInf (modT '' S)`. -/
theorem modT_kInf (S : Set KleeneThreeChain) : (kInf S).modT = kInf (modT '' S) := by
  rw [kInf_def, kInf_def]
  have hbot : .bot ∈ modT '' S ↔ .bot ∈ S ∨ .mid ∈ S := by
    constructor
    · rintro ⟨x, hx, hfx⟩
      cases x with
      | bot => exact Or.inl hx
      | mid => exact Or.inr hx
      | top => simp at hfx
    · rintro (hb | hm)
      · exact ⟨.bot, hb, modT_bot⟩
      · exact ⟨.mid, hm, modT_mid⟩
  have hmid : .mid ∉ modT '' S := by
    rintro ⟨x, _, hfx⟩
    cases x <;> simp at hfx
  by_cases hb : .bot ∈ S
  · have hb' : .bot ∈ modT '' S := hbot.mpr (Or.inl hb)
    simp [hb, hb']
  · by_cases hm : .mid ∈ S
    · have hb' : .bot ∈ modT '' S := hbot.mpr (Or.inr hm)
      simp [hb, hm, hb']
    · have hb' : .bot ∉ modT '' S := by simp [hbot, hb, hm]
      simp [hb, hm, hb', hmid]

/-- `modTB` commutes with `kSup`: `(kSup S).modTB = kSup (modTB '' S)`. -/
theorem modTB_kSup (S : Set KleeneThreeChain) : (kSup S).modTB = kSup (modTB '' S) := by
  rw [kSup_def, kSup_def]
  have htop : .top ∈ modTB '' S ↔ .top ∈ S ∨ .mid ∈ S := by
    constructor
    · rintro ⟨x, hx, hfx⟩
      cases x with
      | bot => simp at hfx
      | mid => exact Or.inr hx
      | top => exact Or.inl hx
    · rintro (ht | hm)
      · exact ⟨.top, ht, modTB_top⟩
      · exact ⟨.mid, hm, modTB_mid⟩
  have hmid : .mid ∉ modTB '' S := by
    rintro ⟨x, _, hfx⟩
    cases x <;> simp at hfx
  by_cases ht : .top ∈ S
  · have ht' : .top ∈ modTB '' S := htop.mpr (Or.inl ht)
    simp [ht, ht']
  · by_cases hm : .mid ∈ S
    · have ht' : .top ∈ modTB '' S := htop.mpr (Or.inr hm)
      simp [ht, hm, ht']
    · have ht' : .top ∉ modTB '' S := by simp [htop, ht, hm]
      simp [ht, hm, ht', hmid]

/-- `modTB` commutes with `kInf`: `(kInf S).modTB = kInf (modTB '' S)`. -/
theorem modTB_kInf (S : Set KleeneThreeChain) : (kInf S).modTB = kInf (modTB '' S) := by
  rw [kInf_def, kInf_def]
  have hbot : .bot ∈ modTB '' S ↔ .bot ∈ S :=
    ⟨fun ⟨x, hx, hfx⟩ ↦ by rwa [(modTB_eq_bot_iff x).mp hfx] at hx,
      fun hb ↦ ⟨.bot, hb, modTB_bot⟩⟩
  have hmid : .mid ∉ modTB '' S := by
    rintro ⟨x, _, hfx⟩
    cases x <;> simp at hfx
  by_cases hb : .bot ∈ S
  · simp [hb, hbot.mpr hb]
  · have hb' : .bot ∉ modTB '' S := by simp [hbot, hb]
    by_cases hm : .mid ∈ S <;> simp [hb, hm, hb', hmid]

/-- Non-global `CompleteLattice` constructor on `KleeneThreeChain`, inheriting the existing
`DistribLattice` and `BoundedOrder` instances without creating order diamonds. -/
@[expose, instance_reducible]
noncomputable def mkCompleteLattice : CompleteLattice KleeneThreeChain where
  __ := (inferInstance : DistribLattice KleeneThreeChain)
  __ := (inferInstance : BoundedOrder KleeneThreeChain)
  sSup := kSup
  sInf := kInf
  isLUB_sSup S := ⟨fun x hx ↦ @le_kSup S x hx, fun x hx ↦ @kSup_le S x hx⟩
  isGLB_sInf S := ⟨fun x hx ↦ @kInf_le S x hx, fun x hx ↦ @le_kInf S x hx⟩

/-- Definitional unfolding of `KleeneThreeChain.mkCompleteLattice`. -/
theorem mkCompleteLattice_def :
    mkCompleteLattice =
      { __ := (inferInstance : DistribLattice KleeneThreeChain)
        __ := (inferInstance : BoundedOrder KleeneThreeChain)
        sSup := kSup
        sInf := kInf
        isLUB_sSup := fun S ↦ ⟨fun x hx ↦ @le_kSup S x hx, fun x hx ↦ @kSup_le S x hx⟩
        isGLB_sInf := fun S ↦ ⟨fun x hx ↦ @kInf_le S x hx, fun x hx ↦ @le_kInf S x hx⟩ } :=
  rfl

/-- Definitional compatibility of `KleeneThreeChain.mkCompleteLattice` with
`KleeneThreeChain.instLinearOrder`. -/
theorem mkCompleteLattice_toPartialOrder :
    mkCompleteLattice.toPartialOrder = instLinearOrder.toPartialOrder := by
  rfl

section CompleteLatticeBridge

attribute [local instance] mkCompleteLattice

/-- Under `KleeneThreeChain.mkCompleteLattice`, `sSup` coincides with `KleeneThreeChain.kSup`. -/
theorem sSup_eq_kSup (S : Set KleeneThreeChain) : sSup S = kSup S := by
  rfl

/-- Under `KleeneThreeChain.mkCompleteLattice`, `sInf` coincides with `KleeneThreeChain.kInf`. -/
theorem sInf_eq_kInf (S : Set KleeneThreeChain) : sInf S = kInf S := by
  rfl

end CompleteLatticeBridge

end KleeneThreeChain
