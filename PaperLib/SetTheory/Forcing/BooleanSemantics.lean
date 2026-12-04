module

public import PaperLib.SetTheory.Forcing.BooleanCompletion
public import PaperLib.SetTheory.Forcing.GenericValuation
public import PaperLib.SetTheory.InnerModel.Defs

/-!
# Boolean-Valued First-Order Semantics, $\Delta_0$-Absoluteness, and the Maximum Principle

We develop full first-order $\mathcal{L}_{\in}$-semantics in the Boolean-valued universe
$V^{(B)}$ (`Forcing.BVSet`), together with the poset-valued name interface `Forcing.PName` over
arbitrary forcing preorders `(P, ≤)` via the regular-open Boolean completion
`Forcing.RegularOpenAlgebra P`.

## Main declarations

- `Forcing.SetSentence`: closed sentences in the first-order language `FirstOrder.Language.set`.
- `Forcing.PName`, `Forcing.PName.toBVSet`, `Forcing.exists_pname_bvEq_eq_top`,
  `Forcing.PName.checkPSet`, `Forcing.PName.checkPName`, `Forcing.PName.toBVSet_checkPName`:
  $\mathbb{P}$-names, their embedding into $V^{(\mathrm{RO}(\mathbb{P}))}$, surjectivity up to
  Boolean equality `⊤`, and check names of ground sets.
- `Forcing.BVSet.bvTermVal`, `Forcing.BVSet.bvVal`, `Forcing.bvTruth`: recursive first-order
  Boolean truth valuation $\llbracket \varphi \rrbracket_B \in B$ and its substitution,
  variable-lifting, and quantifier-collapse laws.
- `Forcing.BVSet.le_bvVal_of_le_bvEq`, `Forcing.BVSet.bvVal_congr_snoc`,
  `Forcing.BVSet.isExtensional_bvVal_snoc`, `Forcing.BVSet.bvVal_bdAll_eq_iInf_dom`,
  `Forcing.BVSet.bvVal_bdEx_eq_iSup_dom`, `Forcing.BVSet.bvVal_ex_witness`: general Boolean
  equality congruence, bounded-quantifier domain collapse, and the Maximum Principle for
  first-order formulas.
- `Forcing.BVSet.bvMem_checkZF_eq_biSup`, `Forcing.BVSet.bvVal_checkZF_delta0_dichotomy`,
  `Forcing.BVSet.bvVal_checkZF_isDelta0_eq_top_iff`, `Forcing.bvTruth_isDelta0_eq_top_iff`:
  $\Delta_0$-absoluteness on check names.
- `Forcing.BVSet.bvPowerset`, `Forcing.BVSet.bvMem_bvPowerset`, `Forcing.BVSet.bvOPair`,
  `Forcing.BVSet.bvEq_pair_of_le`, `Forcing.BVSet.bvEq_bvOPair_of_le`,
  `Forcing.BVSet.bvEq_bvOPair_le`: Boolean powerset and Kuratowski ordered-pair names in $V^{(B)}$.
- Concrete non-degenerate witnesses on `RegularOpenAlgebra BinaryTreeCond` exhibiting both
  two-valued $\Delta_0$ sentence truth values and genuinely intermediate Boolean truth values
  strictly between `⊥` and `⊤`.
-/

public section

universe u v w

namespace Forcing

open FirstOrder FirstOrder.Language

/-- Sentences in the first-order language $\mathcal{L}_{\in}$ of set theory. -/
abbrev SetSentence : Type := Language.Sentence Language.set

/-! ### Poset-valued names (`PName`) and embedding into $V^{(\mathbb{B}(\mathbb{P}))}$ -/

section PNames

/-- A $\mathbb{P}$-name over a forcing preorder `P`, pairing each subname index with a forcing
condition `p : P`. -/
inductive PName (P : Type u) : Type (u + 1)
  | mk (dom : Type u) (elem : dom → PName P) (cond : dom → P) : PName P

/-- Underlying index type of a $\mathbb{P}$-name. -/
@[expose] def PName.dom {P : Type u} : PName P → Type u | .mk α _ _ => α

/-- Constituent $\mathbb{P}$-name family of a $\mathbb{P}$-name. -/
@[expose] def PName.elem {P : Type u} : (x : PName P) → x.dom → PName P | .mk _ f _ => f

/-- Forcing-condition weight map of a $\mathbb{P}$-name. -/
@[expose] def PName.cond {P : Type u} : (x : PName P) → x.dom → P | .mk _ _ c => c

@[simp] theorem PName.dom_mk {P : Type u} (α : Type u) (f : α → PName P) (c : α → P) :
    (PName.mk α f c).dom = α := rfl

@[simp] theorem PName.elem_mk {P : Type u} (α : Type u) (f : α → PName P) (c : α → P) :
    (PName.mk α f c).elem = f := rfl

@[simp] theorem PName.cond_mk {P : Type u} (α : Type u) (f : α → PName P) (c : α → P) :
    (PName.mk α f c).cond = c := rfl

@[simp] theorem PName.eta {P : Type u} (x : PName P) :
    PName.mk x.dom x.elem x.cond = x := by cases x; rfl

/-- Canonical embedding of a `PName P` into $V^{(\mathbb{B}(\mathbb{P}))}$ via
`toRegularOpen`. -/
@[expose] def PName.toBVSet {P : Type u} [Preorder P] :
    PName P → BVSet.{u, u} (RegularOpenAlgebra P)
  | .mk α f c => ⟨α, fun i ↦ (f i).toBVSet, fun i ↦ toRegularOpen (c i)⟩

@[simp] theorem PName.toBVSet_mk {P : Type u} [Preorder P]
    (α : Type u) (f : α → PName P) (c : α → P) :
    (PName.mk α f c).toBVSet = ⟨α, fun i ↦ (f i).toBVSet, fun i ↦ toRegularOpen (c i)⟩ := rfl

@[simp] theorem PName.dom_toBVSet {P : Type u} [Preorder P] (x : PName P) :
    x.toBVSet.dom = x.dom := by cases x; rfl

/-- Every `RegularOpenAlgebra P`-valued name is Boolean-equal to `y.toBVSet` for some `PName P`. -/
theorem exists_pname_bvEq_eq_top {P : Type u} [Preorder P]
    (x : BVSet.{u, u} (RegularOpenAlgebra P)) :
    ∃ y : PName P, BVSet.bvEq y.toBVSet x = ⊤ := by
  induction x with
  | mk α f w ih =>
    choose g hg using ih
    let β : Type u := Σ i : α, ((w i : RegularOpenAlgebra P) : LowerSet P)
    refine ⟨PName.mk β (fun p ↦ g p.1) (fun p ↦ p.2.1), ?_⟩
    rw [PName.toBVSet_mk, BVSet.bvEq_mk]
    refine eq_top_iff.mpr (le_inf (le_iInf fun p ↦ le_himp_iff.mpr ?_)
      (le_iInf fun i ↦ le_himp_iff.mpr ?_))
    · rw [top_inf_eq]
      exact le_iSup_of_le p.1
        (le_inf (toRegularOpen_le_iff_mem.mpr p.2.2) (le_top.trans (hg p.1).ge))
    · rw [top_inf_eq]
      calc w i
        _ = ⨆ (q : P) (_ : q ∈ ((w i : RegularOpenAlgebra P) : LowerSet P)),
              toRegularOpen q :=
          eq_biSup_toRegularOpen (w i)
        _ ≤ ⨆ p : β, toRegularOpen p.2.1 ⊓ BVSet.bvEq (g p.1).toBVSet (f i) :=
          iSup₂_le fun q hq ↦ le_iSup_of_le ⟨i, ⟨q, hq⟩⟩ (by rw [hg i, inf_top_eq])

/-- Canonical pre-set check name in `PName P` assigning top condition `⊤` to every
constituent. -/
def PName.checkPSet {P : Type u} [Top P] : PSet.{u} → PName P
  | ⟨α, A⟩ => PName.mk α (fun i ↦ PName.checkPSet (A i)) (fun _ ↦ ⊤)

/-- Unfolding equation for `PName.checkPSet` on an explicit `PSet` constructor. -/
theorem PName.checkPSet_mk {P : Type u} [Top P] (α : Type u) (A : α → PSet.{u}) :
    PName.checkPSet (P := P) ⟨α, A⟩ =
      PName.mk α (fun i ↦ PName.checkPSet (A i)) (fun _ ↦ ⊤) := by rfl

@[simp] theorem PName.dom_checkPSet {P : Type u} [Top P] (x : PSet.{u}) :
    (PName.checkPSet (P := P) x).dom = x.Type := by cases x; rfl

/-- Embedding `PName.checkPSet x` into $V^{(\mathrm{RO}(\mathbb{P}))}$ recovers `BVSet.check x`
exactly when `[OrderTop P]`. -/
theorem PName.toBVSet_checkPSet {P : Type u} [Preorder P] [OrderTop P] (x : PSet.{u}) :
    (PName.checkPSet (P := P) x).toBVSet = BVSet.check x := by
  induction x with
  | mk α A ih =>
    rw [PName.checkPSet_mk, PName.toBVSet_mk, BVSet.check_mk]
    congr 1
    · exact funext ih
    · exact funext fun _ ↦ toRegularOpen_top

/-- Canonical check name $\check{x} \in \mathrm{PName}(\mathbb{P})$ of an extensional ground set
`x : ZFSet.{u}`. -/
noncomputable def PName.checkPName {P : Type u} [Top P] (x : ZFSet.{u}) : PName P :=
  PName.checkPSet x.out

/-- Definition unfolding equation for `PName.checkPName`. -/
theorem PName.checkPName_def {P : Type u} [Top P] (x : ZFSet.{u}) :
    PName.checkPName (P := P) x = PName.checkPSet x.out := by rfl

/-- Embedding `PName.checkPName x` into $V^{(\mathrm{RO}(\mathbb{P}))}$ recovers `BVSet.checkZF x`
exactly when `[OrderTop P]`. -/
theorem PName.toBVSet_checkPName {P : Type u} [Preorder P] [OrderTop P] (x : ZFSet.{u}) :
    (PName.checkPName (P := P) x).toBVSet = BVSet.checkZF x := by
  rw [PName.checkPName_def, PName.toBVSet_checkPSet, BVSet.checkZF_def]

/-- Boolean equality between `(PName.checkPName x).toBVSet` and `BVSet.checkZF x` equals `⊤`. -/
theorem PName.bvEq_toBVSet_checkPName {P : Type u} [Preorder P] [OrderTop P] (x : ZFSet.{u}) :
    BVSet.bvEq (PName.checkPName (P := P) x).toBVSet (BVSet.checkZF x) = ⊤ := by
  rw [PName.toBVSet_checkPName, BVSet.bvEq_refl]

end PNames

namespace BVSet

/-! ### Recursive first-order Boolean truth value `bvVal` -/

section Semantics

/-- Evaluates a `Language.set` term with variables in `α` inside `BVSet.{u, v} B`. -/
@[expose] def bvTermVal {α : Type*} {B : Type v} (v : α → BVSet.{u, v} B) :
    Language.set.Term α → BVSet.{u, v} B
  | .var a => v a
  | .func f _ => Empty.elim f

theorem bvTermVal_def {α : Type*} {B : Type v} (v : α → BVSet.{u, v} B) :
    bvTermVal v = fun t ↦ match t with | .var a => v a | .func f _ => Empty.elim f := rfl

@[simp] theorem bvTermVal_var {α : Type*} {B : Type v} (v : α → BVSet.{u, v} B) (a : α) :
    bvTermVal v (.var a) = v a := rfl

@[simp] theorem bvTermVal_relabel {α β : Type*} {B : Type v} (g : α → β)
    (v : β → BVSet.{u, v} B) (t : Language.set.Term α) :
    bvTermVal v (t.relabel g) = bvTermVal (v ∘ g) t := by
  cases t with | var _ => rfl | func f _ => exact Empty.elim f

theorem bvTermVal_liftAt_one_self {α : Type*} {B : Type v} {n : ℕ}
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → BVSet.{u, v} B)
    (xs : Fin n → BVSet.{u, v} B) (a : BVSet.{u, v} B) :
    bvTermVal (Sum.elim v (Fin.snoc xs a)) (t.liftAt 1 n) = bvTermVal (Sum.elim v xs) t := by
  cases t with
  | var x =>
    rcases x with _ | i
    · rfl
    · simp only [Term.liftAt, Term.relabel, bvTermVal_var, Sum.map_inr, Sum.elim_inr,
        i.is_lt, ↓reduceIte]
      exact @Fin.snoc_castSucc n (fun _ ↦ BVSet.{u, v} B) a xs i
  | func f _ => exact Empty.elim f

/-- Recursive Boolean truth value $\llbracket \varphi \rrbracket_B \in B$ of an
$\mathcal{L}_{\in}$-bounded formula evaluated in $V^{(B)}$ (`BVSet.{u, u} B`). -/
@[expose] def bvVal {α : Type*} {B : Type u} [CompleteBooleanAlgebra B] :
    ∀ {n : ℕ}, Language.set.BoundedFormula α n →
      (α → BVSet.{u, u} B) → (Fin n → BVSet.{u, u} B) → B
  | _, .falsum, _, _ => ⊥
  | _, .equal t₁ t₂, v, xs =>
    bvEq (bvTermVal (Sum.elim v xs) t₁) (bvTermVal (Sum.elim v xs) t₂)
  | _, .rel R ts, v, xs =>
    match R with
    | .mem => bvMem (bvTermVal (Sum.elim v xs) (ts 0)) (bvTermVal (Sum.elim v xs) (ts 1))
  | _, .imp φ₁ φ₂, v, xs => bvVal φ₁ v xs ⇨ bvVal φ₂ v xs
  | _, .all ψ, v, xs => ⨅ a : BVSet.{u, u} B, bvVal ψ v (Fin.snoc xs a)

section BasicSimp

variable {α : Type*} {B : Type u} [CompleteBooleanAlgebra B] {n : ℕ}
  (v : α → BVSet.{u, u} B) (xs : Fin n → BVSet.{u, u} B)

@[simp] theorem bvVal_falsum :
    bvVal (.falsum : Language.set.BoundedFormula α n) v xs = ⊥ := rfl

@[simp] theorem bvVal_bot : bvVal (⊥ : Language.set.BoundedFormula α n) v xs = ⊥ := rfl

@[simp] theorem bvVal_equal (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    bvVal (.equal t₁ t₂) v xs =
      bvEq (bvTermVal (Sum.elim v xs) t₁) (bvTermVal (Sum.elim v xs) t₂) := rfl

theorem bvVal_bdEqual (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    bvVal (t₁.bdEqual t₂) v xs =
      bvEq (bvTermVal (Sum.elim v xs) t₁) (bvTermVal (Sum.elim v xs) t₂) := rfl

@[simp] theorem bvVal_rel_mem (ts : Fin 2 → Language.set.Term (α ⊕ Fin n)) :
    bvVal (.rel memSymb ts) v xs =
      bvMem (bvTermVal (Sum.elim v xs) (ts 0)) (bvTermVal (Sum.elim v xs) (ts 1)) := rfl

@[simp] theorem bvVal_bdMem (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    bvVal (t₁.bdMem t₂) v xs =
      bvMem (bvTermVal (Sum.elim v xs) t₁) (bvTermVal (Sum.elim v xs) t₂) := rfl

@[simp] theorem bvVal_imp (φ₁ φ₂ : Language.set.BoundedFormula α n) :
    bvVal (φ₁.imp φ₂) v xs = bvVal φ₁ v xs ⇨ bvVal φ₂ v xs := rfl

@[simp] theorem bvVal_all (ψ : Language.set.BoundedFormula α (n + 1)) :
    bvVal ψ.all v xs = ⨅ a : BVSet.{u, u} B, bvVal ψ v (Fin.snoc xs a) := rfl

@[simp] theorem bvVal_not (φ : Language.set.BoundedFormula α n) :
    bvVal φ.not v xs = (bvVal φ v xs)ᶜ := by
  change bvVal (φ.imp ⊥) v xs = _; rw [bvVal_imp, bvVal_bot, himp_bot]

@[simp] theorem bvVal_top : bvVal (⊤ : Language.set.BoundedFormula α n) v xs = ⊤ := by
  change bvVal (⊥ : Language.set.BoundedFormula α n).not v xs = ⊤
  rw [bvVal_not, bvVal_bot, compl_bot]

@[simp] theorem bvVal_inf (φ₁ φ₂ : Language.set.BoundedFormula α n) :
    bvVal (φ₁ ⊓ φ₂) v xs = bvVal φ₁ v xs ⊓ bvVal φ₂ v xs := by
  change bvVal ((φ₁.imp φ₂.not).not) v xs = _
  rw [bvVal_not, bvVal_imp, bvVal_not, himp_eq, compl_sup, compl_compl, compl_compl, inf_comm]

@[simp] theorem bvVal_sup (φ₁ φ₂ : Language.set.BoundedFormula α n) :
    bvVal (φ₁ ⊔ φ₂) v xs = bvVal φ₁ v xs ⊔ bvVal φ₂ v xs := by
  change bvVal (φ₁.not.imp φ₂) v xs = _
  rw [bvVal_imp, bvVal_not, himp_eq, compl_compl, sup_comm]

@[simp] theorem bvVal_iff (φ₁ φ₂ : Language.set.BoundedFormula α n) :
    bvVal (φ₁.iff φ₂) v xs =
      (bvVal φ₁ v xs ⇨ bvVal φ₂ v xs) ⊓ (bvVal φ₂ v xs ⇨ bvVal φ₁ v xs) := by
  change bvVal (φ₁.imp φ₂ ⊓ φ₂.imp φ₁) v xs = _; rw [bvVal_inf, bvVal_imp, bvVal_imp]

@[simp] theorem bvVal_ex (ψ : Language.set.BoundedFormula α (n + 1)) :
    bvVal ψ.ex v xs = ⨆ a : BVSet.{u, u} B, bvVal ψ v (Fin.snoc xs a) := by
  change bvVal (ψ.not.all.not) v xs = _
  simp only [bvVal_not, bvVal_all, compl_iInf, compl_compl]

@[simp] theorem bvVal_bdAll (b : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) :
    bvVal (BoundedFormula.bdAll b ψ) v xs =
      ⨅ a : BVSet.{u, u} B,
        bvMem a (bvTermVal (Sum.elim v xs) b) ⇨ bvVal ψ v (Fin.snoc xs a) := by
  rw [BoundedFormula.bdAll_def, bvVal_all]
  exact iInf_congr fun a ↦ by
    rw [bvVal_imp, bvVal_bdMem, Function.comp_apply, bvTermVal_var, Sum.elim_inr, Fin.snoc_last,
      bvTermVal_liftAt_one_self]

@[simp] theorem bvVal_bdEx (b : Language.set.Term (α ⊕ Fin n))
    (ψ : Language.set.BoundedFormula α (n + 1)) :
    bvVal (BoundedFormula.bdEx b ψ) v xs =
      ⨆ a : BVSet.{u, u} B,
        bvMem a (bvTermVal (Sum.elim v xs) b) ⊓ bvVal ψ v (Fin.snoc xs a) := by
  rw [BoundedFormula.bdEx_def, bvVal_ex]
  exact iSup_congr fun a ↦ by
    rw [bvVal_inf, bvVal_bdMem, Function.comp_apply, bvTermVal_var, Sum.elim_inr, Fin.snoc_last,
      bvTermVal_liftAt_one_self]

theorem bvVal_sup_not (φ : Language.set.BoundedFormula α n) :
    bvVal (φ ⊔ φ.not) v xs = ⊤ := by rw [bvVal_sup, bvVal_not, sup_compl_eq_top]

end BasicSimp

/-! ### Substitution, lifting, and quantifier collapse -/

section Substitution

variable {B : Type u} [CompleteBooleanAlgebra B]

@[simp] theorem bvVal_castLE_of_eq {α : Type*} {m n : ℕ} (h : m = n) (h' : m ≤ n)
    (φ : Language.set.BoundedFormula α m) (v : α → BVSet.{u, u} B)
    (xs : Fin n → BVSet.{u, u} B) :
    bvVal (φ.castLE h') v xs = bvVal φ v (xs ∘ Fin.cast h) := by
  subst h; simp only [BoundedFormula.castLE_rfl, Fin.cast_refl, Function.comp_id]

omit [CompleteBooleanAlgebra B] in
private lemma sum_elim_relabelAux {α β : Type*} {m k : ℕ} (g : α → β ⊕ Fin m)
    (v : β → BVSet.{u, u} B) (xs : Fin (m + k) → BVSet.{u, u} B) :
    Sum.elim v xs ∘ BoundedFormula.relabelAux g k =
      Sum.elim (Sum.elim v (xs ∘ Fin.castAdd k) ∘ g) (xs ∘ Fin.natAdd m) := by
  ext z
  rcases z with a | i
  · rcases ha : g a with b | j <;> simp [BoundedFormula.relabelAux, ha]
  · rfl

theorem bvVal_relabel {α β : Type*} {m k : ℕ} (g : α → β ⊕ Fin m)
    (φ : Language.set.BoundedFormula α k) (v : β → BVSet.{u, u} B)
    (xs : Fin (m + k) → BVSet.{u, u} B) :
    bvVal (φ.relabel g) v xs =
      bvVal φ (Sum.elim v (xs ∘ Fin.castAdd k) ∘ g) (xs ∘ Fin.natAdd m) := by
  induction φ generalizing m with
  | falsum => rfl
  | equal t₁ t₂ =>
    change bvVal (.equal (t₁.relabel (BoundedFormula.relabelAux g _))
      (t₂.relabel (BoundedFormula.relabelAux g _))) v xs = _
    rw [bvVal_equal, bvVal_equal, bvTermVal_relabel, bvTermVal_relabel,
      sum_elim_relabelAux]
  | rel R ts =>
    cases R
    change bvVal (.rel memSymb fun i ↦ (ts i).relabel (BoundedFormula.relabelAux g _)) v xs = _
    rw [bvVal_rel_mem, bvVal_rel_mem, bvTermVal_relabel, bvTermVal_relabel,
      sum_elim_relabelAux]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change bvVal ((φ₁.relabel g).imp (φ₂.relabel g)) v xs = _
    simp only [bvVal_imp, ih₁, ih₂]
  | @all k' ψ ih =>
    change bvVal (((ψ.relabel g).castLE (add_assoc m k' 1).le).all) v xs = _
    rw [bvVal_all, bvVal_all]
    refine iInf_congr fun a ↦ ?_
    rw [bvVal_castLE_of_eq (add_assoc m k' 1) (add_assoc m k' 1).le, ih]
    congr 1
    · ext x
      rcases ha : g x with b | j
      · simp only [Function.comp_apply, ha, Sum.elim_inl]
      · simp only [Function.comp_apply, Sum.elim_inr, ha]
        have hidx : Fin.cast (add_assoc m k' 1) (Fin.castAdd (k' + 1) j) =
            (Fin.castAdd k' j).castSucc := Fin.ext rfl
        rw [hidx]
        exact @Fin.snoc_castSucc (m + k') (fun _ ↦ BVSet.{u, u} B) a xs (Fin.castAdd k' j)
    · ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Function.comp_apply, Fin.snoc_last]
        have hidx : Fin.cast (add_assoc m k' 1) (Fin.natAdd m (Fin.last k')) =
            Fin.last (m + k') := Fin.ext (by simp)
        rw [hidx]
        exact @Fin.snoc_last (m + k') (fun _ ↦ BVSet.{u, u} B) a xs
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
        have hidx : Fin.cast (add_assoc m k' 1) (Fin.natAdd m j.castSucc) =
            (Fin.natAdd m j).castSucc := Fin.ext (by simp)
        rw [hidx]
        exact @Fin.snoc_castSucc (m + k') (fun _ ↦ BVSet.{u, u} B) a xs (Fin.natAdd m j)

theorem bvVal_liftAt_of_le {α : Type*} {n n' m : ℕ} (hmn : m ≤ n)
    (φ : Language.set.BoundedFormula α n) (v : α → BVSet.{u, u} B)
    (xs : Fin (n + n') → BVSet.{u, u} B) :
    bvVal (φ.liftAt n' m) v xs =
      bvVal φ v (xs ∘ fun i ↦ if (i : ℕ) < m then Fin.castAdd n' i else i.addNat n') := by
  let liftIdx : ∀ {k : ℕ}, Fin k → Fin (k + n') := fun i ↦
    if (i : ℕ) < m then Fin.castAdd n' i else i.addNat n'
  suffices hgen : ∀ {k : ℕ} (_ : m ≤ k) (ψ : Language.set.BoundedFormula α k)
      (ys : Fin (k + n') → BVSet.{u, u} B),
      bvVal (ψ.liftAt n' m) v ys = bvVal ψ v (ys ∘ liftIdx) from hgen hmn φ xs
  intro k hk ψ ys
  induction ψ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change bvVal (.equal (t₁.liftAt n' m) (t₂.liftAt n' m)) v ys = _
    rw [bvVal_equal, bvVal_equal]
    simp only [Term.liftAt, bvTermVal_relabel]
    have hfn : (Sum.elim v ys ∘ Sum.map id liftIdx) = Sum.elim v (ys ∘ liftIdx) := by
      ext z; rcases z with a | i <;> rfl
    rw [hfn]
  | rel R ts =>
    cases R
    change bvVal (.rel memSymb fun i ↦ (ts i).liftAt n' m) v ys = _
    rw [bvVal_rel_mem, bvVal_rel_mem]
    simp only [Term.liftAt, bvTermVal_relabel]
    have hfn : (Sum.elim v ys ∘ Sum.map id liftIdx) = Sum.elim v (ys ∘ liftIdx) := by
      ext z; rcases z with a | i <;> rfl
    rw [hfn]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    change bvVal ((ψ₁.liftAt n' m).imp (ψ₂.liftAt n' m)) v ys = _
    rw [bvVal_imp, ih₁ hk ys, ih₂ hk ys]; rfl
  | @all k' ψ ih =>
    change ⨅ a : BVSet.{u, u} B,
      bvVal ((ψ.liftAt n' m).castLE (Nat.add_right_comm k' 1 n').le) v (Fin.snoc ys a) = _
    rw [bvVal_all]
    refine iInf_congr fun a ↦ ?_
    have heq : k' + 1 + n' = k' + n' + 1 := by omega
    rw [bvVal_castLE_of_eq heq heq.le, ih (hk.trans (Nat.le_succ k'))]
    refine congrArg (fun zs ↦ bvVal ψ v zs) (funext fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hnot : ¬ (Fin.last k' : ℕ) < m := Nat.not_lt.mpr hk
      have hidx : Fin.cast heq ((Fin.last k').addNat n') = Fin.last (k' + n') := Fin.ext rfl
      simp only [Function.comp_apply, liftIdx, hnot, ↓reduceIte, hidx]
      rw [@Fin.snoc_last (k' + n') (fun _ ↦ BVSet.{u, u} B) a ys,
        @Fin.snoc_last k' (fun _ ↦ BVSet.{u, u} B) a
          (ys ∘ fun i ↦ if (i : ℕ) < m then Fin.castAdd n' i else i.addNat n')]
    · simp only [Function.comp_apply, liftIdx, Fin.val_castSucc]
      by_cases hjm : (j : ℕ) < m
      · have hidx : Fin.cast heq (Fin.castAdd n' j.castSucc) = (Fin.castAdd n' j).castSucc :=
          Fin.ext rfl
        simp only [hjm, ↓reduceIte]
        rw [hidx, @Fin.snoc_castSucc (k' + n') (fun _ ↦ BVSet.{u, u} B) a ys (Fin.castAdd n' j),
          @Fin.snoc_castSucc k' (fun _ ↦ BVSet.{u, u} B) a (ys ∘ _) j]
        simp only [Function.comp_apply, hjm, ↓reduceIte]
      · have hidx : Fin.cast heq (j.castSucc.addNat n') = (j.addNat n').castSucc := Fin.ext rfl
        simp only [hjm, ↓reduceIte]
        rw [hidx, @Fin.snoc_castSucc (k' + n') (fun _ ↦ BVSet.{u, u} B) a ys (j.addNat n'),
          @Fin.snoc_castSucc k' (fun _ ↦ BVSet.{u, u} B) a (ys ∘ _) j]
        simp only [Function.comp_apply, hjm, ↓reduceIte]

theorem bvVal_liftAt_one_self {α : Type*} {n : ℕ}
    (φ : Language.set.BoundedFormula α n) (v : α → BVSet.{u, u} B)
    (xs : Fin n → BVSet.{u, u} B) (a : BVSet.{u, u} B) :
    bvVal (φ.liftAt 1 n) v (Fin.snoc xs a) = bvVal φ v xs := by
  rw [bvVal_liftAt_of_le le_rfl]
  refine congrArg (fun zs ↦ bvVal φ v zs) (funext fun i ↦ ?_)
  simp only [Function.comp_apply, i.is_lt, ↓reduceIte]
  exact @Fin.snoc_castSucc n (fun _ ↦ BVSet.{u, u} B) a xs i

theorem bvVal_alls {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → BVSet.{u, u} B) (xs : Fin 0 → BVSet.{u, u} B) :
    bvVal φ.alls v xs = ⨅ ys : Fin n → BVSet.{u, u} B, bvVal φ v ys := by
  induction n with
  | zero =>
    exact le_antisymm (le_iInf fun ys ↦ (Subsingleton.elim xs ys) ▸ le_rfl) (iInf_le _ xs)
  | succ n ih =>
    change bvVal φ.all.alls v xs = _; rw [ih]
    refine le_antisymm (le_iInf fun ys ↦ ?_) (le_iInf fun ys ↦ ?_)
    · have h1 := iInf_le (fun zs ↦ bvVal φ.all v zs) (Fin.init ys)
      rw [bvVal_all] at h1
      exact h1.trans (iInf_le_of_le (ys (Fin.last n)) (by rw [Fin.snoc_init_self]))
    · rw [bvVal_all]
      exact le_iInf fun a ↦ iInf_le (fun zs ↦ bvVal φ v zs) (Fin.snoc ys a)

theorem bvVal_exs {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → BVSet.{u, u} B) (xs : Fin 0 → BVSet.{u, u} B) :
    bvVal φ.exs v xs = ⨆ ys : Fin n → BVSet.{u, u} B, bvVal φ v ys := by
  induction n with
  | zero =>
    exact le_antisymm (le_iSup _ xs) (iSup_le fun ys ↦ (Subsingleton.elim xs ys) ▸ le_rfl)
  | succ n ih =>
    change bvVal φ.ex.exs v xs = _; rw [ih]
    refine le_antisymm (iSup_le fun ys ↦ ?_) (iSup_le fun ys ↦ ?_)
    · rw [bvVal_ex]
      exact iSup_le fun a ↦ le_iSup (fun zs ↦ bvVal φ v zs) (Fin.snoc ys a)
    · have h1 := le_iSup (fun zs ↦ bvVal φ.ex v zs) (Fin.init ys)
      rw [bvVal_ex] at h1
      exact le_trans (le_iSup_of_le (ys (Fin.last n)) (by rw [Fin.snoc_init_self])) h1

end Substitution

/-! ### Equality congruence, bounded quantifier collapse, and the Maximum Principle -/

section CongruenceAndMaxPrinciple

variable {B : Type u} [CompleteBooleanAlgebra B]

private lemma bvTermVal_congr {α : Type*} {b : B} {v₁ v₂ : α → BVSet.{u, u} B}
    (hv : ∀ a, b ≤ bvEq (v₁ a) (v₂ a)) (t : Language.set.Term α) :
    b ≤ bvEq (bvTermVal v₁ t) (bvTermVal v₂ t) := by
  cases t with | var a => exact hv a | func f _ => exact Empty.elim f

/-- General Boolean equality congruence for `bvVal`: if `b` bounds `bvEq` between two
assignments pointwise, then `b ⊓ bvVal φ v₁ xs₁ ≤ bvVal φ v₂ xs₂`. -/
theorem le_bvVal_of_le_bvEq {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    {b : B} {v₁ v₂ : α → BVSet.{u, u} B} {xs₁ xs₂ : Fin n → BVSet.{u, u} B}
    (hv : ∀ a, b ≤ bvEq (v₁ a) (v₂ a)) (hxs : ∀ i, b ≤ bvEq (xs₁ i) (xs₂ i)) :
    b ⊓ bvVal φ v₁ xs₁ ≤ bvVal φ v₂ xs₂ := by
  induction φ generalizing v₁ v₂ with
  | falsum => simp
  | equal t₁ t₂ =>
    have hsum : ∀ x, b ≤ bvEq (Sum.elim v₁ xs₁ x) (Sum.elim v₂ xs₂ x) :=
      fun x ↦ Sum.casesOn x hv hxs
    simp only [bvVal_equal]
    refine (le_inf ?_ (inf_le_left.trans (bvTermVal_congr hsum t₂))).trans
      (bvEq_trans _ (bvTermVal (Sum.elim v₁ xs₁) t₂) _)
    exact (le_inf (inf_le_left.trans ((bvTermVal_congr hsum t₁).trans (bvEq_symm _ _).le))
      inf_le_right).trans (bvEq_trans _ (bvTermVal (Sum.elim v₁ xs₁) t₁) _)
  | rel R ts =>
    cases R
    have hsum : ∀ x, b ≤ bvEq (Sum.elim v₁ xs₁ x) (Sum.elim v₂ xs₂ x) :=
      fun x ↦ Sum.casesOn x hv hxs
    simp only [bvVal_rel_mem]
    refine (le_inf (inf_le_left.trans (bvTermVal_congr hsum (ts 1))) ?_).trans
      (bvMem_congr_right _ _ _)
    exact (le_inf (inf_le_left.trans (bvTermVal_congr hsum (ts 0))) inf_le_right).trans
      (bvMem_congr_left _ _ (bvTermVal (Sum.elim v₁ xs₁) (ts 1)))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [bvVal_imp]; refine le_himp_iff.mpr ?_
    have h1 := ih₁ (fun a ↦ (hv a).trans (bvEq_symm _ _).le)
      (fun i ↦ (hxs i).trans (bvEq_symm _ _).le)
    have h2 : b ⊓ (bvVal φ₁ v₁ xs₁ ⇨ bvVal φ₂ v₁ xs₁) ⊓ bvVal φ₁ v₂ xs₂ ≤
        b ⊓ ((bvVal φ₁ v₁ xs₁ ⇨ bvVal φ₂ v₁ xs₁) ⊓ bvVal φ₁ v₁ xs₁) :=
      le_inf (inf_le_left.trans inf_le_left) (le_inf (inf_le_left.trans inf_le_right)
        ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans h1))
    exact h2.trans ((inf_le_inf_left b himp_inf_le).trans (ih₂ hv hxs))
  | @all n' _ ih =>
    simp only [bvVal_all]
    refine le_iInf fun c ↦ (inf_le_inf_left b (iInf_le _ c)).trans (ih hv ?_)
    exact Fin.lastCases (by simp [Fin.snoc_last, bvEq_refl])
      (fun j ↦ by simp [Fin.snoc_castSucc, hxs j])

/-- Substitution congruence on the top bound variable of `bvVal`. -/
theorem bvVal_congr_snoc {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → BVSet.{u, u} B) (xs : Fin n → BVSet.{u, u} B) (x y : BVSet.{u, u} B) :
    bvEq x y ⊓ bvVal φ v (Fin.snoc xs x) ≤ bvVal φ v (Fin.snoc xs y) :=
  le_bvVal_of_le_bvEq φ (fun _ ↦ by rw [bvEq_refl]; exact le_top)
    (Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ by simp [Fin.snoc_castSucc, bvEq_refl]))

/-- Every formula evaluation `fun a ↦ bvVal φ v (Fin.snoc xs a)` is `B`-extensional. -/
theorem isExtensional_bvVal_snoc {α : Type*} {n : ℕ}
    (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → BVSet.{u, u} B) (xs : Fin n → BVSet.{u, u} B) :
    IsExtensional (fun a ↦ bvVal φ v (Fin.snoc xs a)) :=
  isExtensional_iff.mpr (bvVal_congr_snoc φ v xs)

theorem bvVal_bdAll_eq_iInf_dom {α : Type*} {n : ℕ}
    (b : Language.set.Term (α ⊕ Fin n)) (ψ : Language.set.BoundedFormula α (n + 1))
    (v : α → BVSet.{u, u} B) (xs : Fin n → BVSet.{u, u} B) :
    let y := bvTermVal (Sum.elim v xs) b
    bvVal (BoundedFormula.bdAll b ψ) v xs =
      ⨅ i : y.dom, y.val i ⇨ bvVal ψ v (Fin.snoc xs (y.elem i)) := by
  intro y; rw [bvVal_bdAll]
  refine le_antisymm (le_iInf fun i ↦ (iInf_le _ (y.elem i)).trans
    (himp_le_himp (val_le_bvMem_elem y i) le_rfl)) (le_iInf fun a ↦ ?_)
  dsimp only [y]; rw [bvMem_eq_iSup, iSup_himp_eq]
  refine le_iInf fun i ↦ le_himp_iff.mpr ?_
  have hs : (⨅ j : y.dom, y.val j ⇨ bvVal ψ v (Fin.snoc xs (y.elem j))) ⊓
      (y.val i ⊓ bvEq a (y.elem i)) ≤
      bvEq (y.elem i) a ⊓ bvVal ψ v (Fin.snoc xs (y.elem i)) := by
    rw [bvEq_symm (y.elem i) a]
    exact le_inf (inf_le_right.trans inf_le_right)
      ((le_inf (inf_le_left.trans (iInf_le _ i)) (inf_le_right.trans inf_le_left)).trans
        himp_inf_le)
  exact hs.trans (bvVal_congr_snoc ψ v xs (y.elem i) a)

theorem bvVal_bdEx_eq_iSup_dom {α : Type*} {n : ℕ}
    (b : Language.set.Term (α ⊕ Fin n)) (ψ : Language.set.BoundedFormula α (n + 1))
    (v : α → BVSet.{u, u} B) (xs : Fin n → BVSet.{u, u} B) :
    let y := bvTermVal (Sum.elim v xs) b
    bvVal (BoundedFormula.bdEx b ψ) v xs =
      ⨆ i : y.dom, y.val i ⊓ bvVal ψ v (Fin.snoc xs (y.elem i)) := by
  intro y; rw [bvVal_bdEx]
  refine le_antisymm (iSup_le fun a ↦ ?_)
    (iSup_le fun i ↦ le_iSup_of_le (y.elem i) (inf_le_inf_right _ (val_le_bvMem_elem y i)))
  dsimp only [y]; rw [bvMem_eq_iSup, iSup_inf_eq]
  refine iSup_le fun i ↦ ?_
  exact (le_inf (inf_le_left.trans inf_le_left)
    ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
      (bvVal_congr_snoc ψ v xs a (y.elem i)))).trans
    (le_iSup (fun j ↦ (bvTermVal (Sum.elim v xs) b).val j ⊓
      bvVal ψ v (Fin.snoc xs ((bvTermVal (Sum.elim v xs) b).elem j))) i)

/-- **Maximum Principle for formulas**: every existential formula in $V^{(B)}$ attains its
Boolean supremum at a concrete witnessing name `u₀ : BVSet.{u, u} B`. -/
theorem bvVal_ex_witness {α : Type*} {n : ℕ}
    (ψ : Language.set.BoundedFormula α (n + 1))
    (v : α → BVSet.{u, u} B) (xs : Fin n → BVSet.{u, u} B) :
    ∃ u₀ : BVSet.{u, u} B, bvVal ψ.ex v xs = bvVal ψ v (Fin.snoc xs u₀) := by
  rw [bvVal_ex]
  exact (exists_bvSet_eq_iSup (isExtensional_bvVal_snoc ψ v xs)).imp fun _ h ↦ h.symm

end CongruenceAndMaxPrinciple

end Semantics

end BVSet

/-- Closed Boolean truth value $\llbracket \varphi \rrbracket_B \in B$ of a sentence
`φ : SetSentence` in $V^{(B)}$. -/
@[expose] def bvTruth {B : Type u} [CompleteBooleanAlgebra B] (φ : SetSentence) : B :=
  BVSet.bvVal φ Empty.elim Fin.elim0

theorem bvTruth_def {B : Type u} [CompleteBooleanAlgebra B] (φ : SetSentence) :
    bvTruth (B := B) φ = BVSet.bvVal φ Empty.elim Fin.elim0 := rfl

@[simp] theorem bvTruth_apply {B : Type u} [CompleteBooleanAlgebra B] (φ : SetSentence) :
    bvTruth (B := B) φ = BVSet.bvVal φ Empty.elim Fin.elim0 := rfl

theorem bvTruth_eq_bvVal_default {B : Type u} [CompleteBooleanAlgebra B] (φ : SetSentence) :
    bvTruth (B := B) φ = BVSet.bvVal φ Empty.elim default := by
  rw [bvTruth_def, Subsingleton.elim Fin.elim0 default]

/-! ### $\Delta_0$-absoluteness on check names -/

section Delta0Absoluteness

private lemma bvTermVal_checkZF {α : Type*} {B : Type u} [CompleteBooleanAlgebra B]
    (v : α → ZFSet.{u}) (t : Language.set.Term α) :
    BVSet.bvTermVal (BVSet.checkZF (B := B) ∘ v) t = BVSet.checkZF (t.realize v) := by
  cases t with | var _ => rfl | func f _ => exact Empty.elim f

private lemma sum_elim_checkZF {α : Type*} {B : Type u} [CompleteBooleanAlgebra B]
    {n : ℕ} (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    Sum.elim (BVSet.checkZF (B := B) ∘ v) (BVSet.checkZF (B := B) ∘ xs) =
      BVSet.checkZF (B := B) ∘ Sum.elim v xs := by ext (a | i) <;> rfl

private lemma fin_snoc_checkZF {B : Type u} [CompleteBooleanAlgebra B]
    {n : ℕ} (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u}) :
    Fin.snoc (BVSet.checkZF (B := B) ∘ xs) (BVSet.checkZF (B := B) a) =
      BVSet.checkZF (B := B) ∘ Fin.snoc xs a := by
  ext i
  exact Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ by simp [Fin.snoc_castSucc]) i

/-- Boolean membership in a check name `BVSet.checkZF x` expands as a supremum over `a ∈ x`. -/
theorem BVSet.bvMem_checkZF_eq_biSup {B : Type u} [CompleteBooleanAlgebra B]
    (x : ZFSet.{u}) (z : BVSet.{u, u} B) :
    BVSet.bvMem z (BVSet.checkZF x) =
      ⨆ (a : ZFSet.{u}) (_ : a ∈ x), BVSet.bvEq z (BVSet.checkZF a) := by
  rw [BVSet.checkZF_def]; rcases h : x.out with ⟨α, A⟩
  have hx : x = ZFSet.mk ⟨α, A⟩ := by rw [← h, ZFSet.mk_out]
  rw [BVSet.check_mk, BVSet.bvMem_mk]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup₂_le fun a ha ↦ ?_)
  · rw [top_inf_eq]
    have hmem : ZFSet.mk (A i) ∈ x := by
      rw [hx, ZFSet.mk_mem_iff]
      exact ⟨i, PSet.Equiv.refl (A i)⟩
    refine le_iSup₂_of_le (ZFSet.mk (A i)) hmem ?_
    have he : BVSet.bvEq (BVSet.check (B := B) (A i))
        (BVSet.checkZF (ZFSet.mk (A i))) = ⊤ := by
      rw [BVSet.checkZF_def]
      exact BVSet.bvEq_check_of_equiv (ZFSet.exact (ZFSet.mk_out (ZFSet.mk (A i))).symm)
    exact (le_inf le_rfl (le_top.trans he.ge)).trans (BVSet.bvEq_trans _ _ _)
  · rw [hx, ← ZFSet.mk_out a, ZFSet.mk_mem_iff] at ha; obtain ⟨i, hi⟩ := ha
    refine le_iSup_of_le i ?_; rw [top_inf_eq]
    have he : BVSet.bvEq (BVSet.checkZF (B := B) a) (BVSet.check (A i)) = ⊤ := by
      rw [BVSet.checkZF_def]
      exact BVSet.bvEq_check_of_equiv hi
    exact (le_inf le_rfl (le_top.trans he.ge)).trans (BVSet.bvEq_trans _ _ _)

private lemma bvVal_bdAll_checkZF {α : Type*} {B : Type u} [CompleteBooleanAlgebra B] {n : ℕ}
    (b : Language.set.Term (α ⊕ Fin n)) (ψ : Language.set.BoundedFormula α (n + 1))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    BVSet.bvVal (BoundedFormula.bdAll b ψ) (BVSet.checkZF (B := B) ∘ v)
        (BVSet.checkZF (B := B) ∘ xs) =
      ⨅ (a : ZFSet.{u}) (_ : a ∈ b.realize (Sum.elim v xs)),
        BVSet.bvVal ψ (BVSet.checkZF (B := B) ∘ v)
          (BVSet.checkZF (B := B) ∘ Fin.snoc xs a) := by
  rw [BVSet.bvVal_bdAll, sum_elim_checkZF, bvTermVal_checkZF]
  refine le_antisymm (le_iInf₂ fun a ha ↦ (iInf_le _ (BVSet.checkZF a)).trans (by
    rw [BVSet.bvMem_checkZF_of_mem ha, top_himp, fin_snoc_checkZF])) (le_iInf fun u ↦ ?_)
  rw [BVSet.bvMem_checkZF_eq_biSup, iSup_himp_eq]
  refine le_iInf fun a ↦ by
    rw [iSup_himp_eq]; refine le_iInf fun ha ↦ le_himp_iff.mpr ?_
    refine (inf_le_inf_right _ (iInf₂_le a ha)).trans ?_
    rw [← fin_snoc_checkZF, inf_comm, BVSet.bvEq_symm]
    exact BVSet.bvVal_congr_snoc ψ _ _ (BVSet.checkZF a) u

private lemma bvVal_bdEx_checkZF {α : Type*} {B : Type u} [CompleteBooleanAlgebra B] {n : ℕ}
    (b : Language.set.Term (α ⊕ Fin n)) (ψ : Language.set.BoundedFormula α (n + 1))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    BVSet.bvVal (BoundedFormula.bdEx b ψ) (BVSet.checkZF (B := B) ∘ v)
        (BVSet.checkZF (B := B) ∘ xs) =
      ⨆ (a : ZFSet.{u}) (_ : a ∈ b.realize (Sum.elim v xs)),
        BVSet.bvVal ψ (BVSet.checkZF (B := B) ∘ v)
          (BVSet.checkZF (B := B) ∘ Fin.snoc xs a) := by
  rw [BVSet.bvVal_bdEx, sum_elim_checkZF, bvTermVal_checkZF]
  refine le_antisymm (iSup_le fun u ↦ ?_) (iSup₂_le fun a ha ↦ le_iSup_of_le (BVSet.checkZF a)
    (by rw [BVSet.bvMem_checkZF_of_mem ha, top_inf_eq, fin_snoc_checkZF]))
  rw [BVSet.bvMem_checkZF_eq_biSup, iSup_inf_eq]
  refine iSup_le fun a ↦ by
    rw [iSup_inf_eq]; refine iSup_le fun ha ↦ le_iSup₂_of_le a ha ?_
    rw [← fin_snoc_checkZF]; exact BVSet.bvVal_congr_snoc ψ _ _ u (BVSet.checkZF a)

/-- **$\Delta_0$-absoluteness dichotomy on `checkZF`**: every $\Delta_0$ formula evaluated on
check names has Boolean truth value $\top$ when it holds in `ZFSet.{u}` and $\bot$ when it fails,
without requiring `[Nontrivial B]`. -/
theorem BVSet.bvVal_checkZF_delta0_dichotomy {α : Type*} {B : Type u} [CompleteBooleanAlgebra B]
    {n : ℕ} {φ : Language.set.BoundedFormula α n} (hφ : φ.IsDelta0) :
    ∀ (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      (φ.Realize v xs →
        BVSet.bvVal φ (BVSet.checkZF (B := B) ∘ v) (BVSet.checkZF (B := B) ∘ xs) = ⊤) ∧
        (¬ φ.Realize v xs →
          BVSet.bvVal φ (BVSet.checkZF (B := B) ∘ v) (BVSet.checkZF (B := B) ∘ xs) = ⊥) := by
  induction hφ with
  | falsum => exact fun _ _ ↦ ⟨False.elim, fun _ ↦ rfl⟩
  | equal t₁ t₂ =>
    intro v xs
    simp only [bvVal_bdEqual, BoundedFormula.realize_bdEqual, sum_elim_checkZF, bvTermVal_checkZF]
    exact ⟨bvEq_checkZF_of_eq, bvEq_checkZF_of_ne⟩
  | mem t₁ t₂ =>
    intro v xs
    simp only [bvVal_bdMem, Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
      Matrix.cons_val_one, sum_elim_checkZF, bvTermVal_checkZF]
    exact ⟨bvMem_checkZF_of_mem, bvMem_checkZF_of_not_mem⟩
  | @imp _ φ₁ φ₂ _ _ ih₁ ih₂ =>
    intro v xs; simp only [bvVal_imp, BoundedFormula.realize_imp]
    by_cases h₁ : φ₁.Realize v xs <;> by_cases h₂ : φ₂.Realize v xs
    · exact ⟨fun _ ↦ by rw [(ih₁ v xs).1 h₁, (ih₂ v xs).1 h₂, top_himp],
        fun hn ↦ (hn fun _ ↦ h₂).elim⟩
    · exact ⟨fun h ↦ (h₂ (h h₁)).elim,
        fun _ ↦ by rw [(ih₁ v xs).1 h₁, (ih₂ v xs).2 h₂, top_himp]⟩
    · exact ⟨fun _ ↦ by rw [(ih₁ v xs).2 h₁, bot_himp],
        fun hn ↦ (hn fun h ↦ (h₁ h).elim).elim⟩
    · exact ⟨fun _ ↦ by rw [(ih₁ v xs).2 h₁, bot_himp],
        fun hn ↦ (hn fun h ↦ (h₁ h).elim).elim⟩
  | @bdAll k b ψ _ ih =>
    intro v xs; rw [bvVal_bdAll_checkZF, BoundedFormula.realize_bdAll]
    simp only [ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun h ↦ eq_top_iff.mpr (le_iInf₂ fun a ha ↦ ((ih v _).1 (h a ha)).ge), fun h ↦ ?_⟩
    push Not at h; obtain ⟨a, ha, hna⟩ := h
    exact le_bot_iff.mp ((iInf₂_le a ha).trans ((ih v _).2 hna).le)
  | @bdEx k b ψ _ ih =>
    intro v xs; rw [bvVal_bdEx_checkZF, BoundedFormula.realize_bdEx]
    simp only [ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun ⟨a, ha, hψ⟩ ↦ eq_top_iff.mpr (le_iSup₂_of_le a ha ((ih v _).1 hψ).ge),
      fun h ↦ ?_⟩
    push Not at h; exact le_bot_iff.mp (iSup₂_le fun a ha ↦ ((ih v _).2 (h a ha)).le)

theorem BVSet.bvVal_checkZF_of_isDelta0_of_realize {α : Type*} {B : Type u}
    [CompleteBooleanAlgebra B] {n : ℕ} {φ : Language.set.BoundedFormula α n} (hφ : φ.IsDelta0)
    {v : α → ZFSet.{u}} {xs : Fin n → ZFSet.{u}} (h : φ.Realize v xs) :
    BVSet.bvVal φ (BVSet.checkZF (B := B) ∘ v) (BVSet.checkZF (B := B) ∘ xs) = ⊤ :=
  (BVSet.bvVal_checkZF_delta0_dichotomy hφ v xs).1 h

theorem BVSet.bvVal_checkZF_of_isDelta0_of_not_realize {α : Type*} {B : Type u}
    [CompleteBooleanAlgebra B] {n : ℕ} {φ : Language.set.BoundedFormula α n} (hφ : φ.IsDelta0)
    {v : α → ZFSet.{u}} {xs : Fin n → ZFSet.{u}} (h : ¬ φ.Realize v xs) :
    BVSet.bvVal φ (BVSet.checkZF (B := B) ∘ v) (BVSet.checkZF (B := B) ∘ xs) = ⊥ :=
  (BVSet.bvVal_checkZF_delta0_dichotomy hφ v xs).2 h

theorem BVSet.bvVal_checkZF_isDelta0_eq_top_iff {α : Type*} {B : Type u}
    [CompleteBooleanAlgebra B] [Nontrivial B] {n : ℕ} {φ : Language.set.BoundedFormula α n}
    (hφ : φ.IsDelta0) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    BVSet.bvVal φ (BVSet.checkZF (B := B) ∘ v) (BVSet.checkZF (B := B) ∘ xs) = ⊤ ↔
      φ.Realize v xs := by
  refine ⟨fun h ↦ ?_, BVSet.bvVal_checkZF_of_isDelta0_of_realize hφ⟩
  by_contra hnot; rw [BVSet.bvVal_checkZF_of_isDelta0_of_not_realize hφ hnot] at h
  exact bot_ne_top h

theorem bvTruth_isDelta0_eq_top_iff {B : Type u} [CompleteBooleanAlgebra B] [Nontrivial B]
    {φ : SetSentence} (hφ : φ.IsDelta0) :
    bvTruth (B := B) φ = ⊤ ↔ ZFSet.{u} ⊨ φ := by
  have h := BVSet.bvVal_checkZF_isDelta0_eq_top_iff (B := B) hφ default Fin.elim0
  have hv : BVSet.checkZF (B := B) ∘ (default : Empty → ZFSet.{u}) = Empty.elim :=
    Subsingleton.elim _ _
  have hxs : BVSet.checkZF (B := B) ∘ (Fin.elim0 : Fin 0 → ZFSet.{u}) = Fin.elim0 :=
    Subsingleton.elim _ _
  rw [hv, hxs] at h
  rw [bvTruth_apply, h, Sentence.Realize]
  exact iff_of_eq (congrArg₂ (fun v xs ↦ BoundedFormula.Realize φ v xs)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _))

end Delta0Absoluteness

/-! ### Boolean powerset and Kuratowski ordered pairs in $V^{(B)}$ -/

namespace BVSet

section PowersetAndOPair

/-- Boolean powerset name $\dot{\mathcal{P}}(x) \in V^{(B)}$ indexing all `x.dom → B`-weighted
subnames of `x`. -/
@[expose] def bvPowerset {B : Type u} [Min B] [Top B] (x : BVSet.{u, u} B) : BVSet.{u, u} B :=
  ⟨x.dom → B, fun f ↦ ⟨x.dom, x.elem, fun i ↦ f i ⊓ x.val i⟩, fun _ ↦ ⊤⟩

theorem bvPowerset_def {B : Type u} [Min B] [Top B] (x : BVSet.{u, u} B) :
    bvPowerset x = ⟨x.dom → B, fun f ↦ ⟨x.dom, x.elem, fun i ↦ f i ⊓ x.val i⟩, fun _ ↦ ⊤⟩ := rfl

@[simp] theorem dom_bvPowerset {B : Type u} [Min B] [Top B] (x : BVSet.{u, u} B) :
    (bvPowerset x).dom = (x.dom → B) := rfl

theorem bvMem_bvPowerset {B : Type u} [CompleteBooleanAlgebra B] (x y : BVSet.{u, u} B) :
    bvMem y (bvPowerset x) = ⨅ z : BVSet.{u, u} B, bvMem z y ⇨ bvMem z x := by
  rw [bvPowerset_def, bvMem_mk]; refine le_antisymm ?_ ?_
  · refine iSup_le fun f ↦ by
      rw [top_inf_eq]; refine le_iInf fun z ↦ le_himp_iff.mpr ?_
      have hsub : bvMem z ⟨x.dom, x.elem, fun i ↦ f i ⊓ x.val i⟩ ≤ bvMem z x := by
        rw [bvMem_mk, bvMem_eq_iSup]
        exact iSup_le fun i ↦ le_iSup_of_le i (inf_le_inf_right _ inf_le_right)
      exact (bvMem_congr_right z y ⟨x.dom, x.elem, fun i ↦ f i ⊓ x.val i⟩).trans hsub
  · refine le_iSup_of_le (fun i ↦ bvMem (x.elem i) y) ?_; rw [top_inf_eq, bvEq_eq_inf]
    refine le_inf (le_iInf fun j ↦ le_himp_iff.mpr ?_)
      (le_iInf fun _ ↦ le_himp_iff.mpr (inf_le_right.trans inf_le_left))
    let s : B := ⨅ z : BVSet.{u, u} B, bvMem z y ⇨ bvMem z x
    have hs : s ⊓ y.val j ≤ bvMem (y.elem j) x :=
      (inf_le_inf (iInf_le _ (y.elem j)) (val_le_bvMem_elem y j)).trans himp_inf_le
    have hsup : s ⊓ y.val j =
        ⨆ i : x.dom, (s ⊓ y.val j) ⊓ (x.val i ⊓ bvEq (y.elem j) (x.elem i)) := by
      rw [← inf_iSup_eq, ← bvMem_eq_iSup, inf_eq_left.mpr hs]
    rw [hsup, bvMem_mk]
    refine iSup_le fun i ↦ le_iSup_of_le i (le_inf (le_inf ?_ (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_right))
    exact (le_inf (inf_le_right.trans inf_le_right)
      ((inf_le_left.trans inf_le_right).trans (val_le_bvMem_elem y j))).trans
      (bvMem_congr_left (y.elem j) (x.elem i) y)

/-- Kuratowski ordered pair name $\langle x, y \rangle_B = \{\{x\}_B, \{x, y\}_B\}_B$ in
$V^{(B)}$. -/
@[expose] def bvOPair {B : Type v} [Top B] (x y : BVSet.{u, v} B) : BVSet.{u, v} B :=
  pair (singleton x) (pair x y)

theorem bvOPair_def {B : Type v} [Top B] (x y : BVSet.{u, v} B) :
    bvOPair x y = pair (singleton x) (pair x y) := rfl

/-- Boolean equality congruence for unordered pairs in $V^{(B)}$. -/
theorem bvEq_pair_of_le {B : Type u} [CompleteBooleanAlgebra B]
    (x₁ x₂ y₁ y₂ : BVSet.{u, u} B) :
    bvEq x₁ x₂ ⊓ bvEq y₁ y₂ ≤ bvEq (pair x₁ y₁) (pair x₂ y₂) := by
  rw [bvEq_eq_iInf_himp (pair x₁ y₁) (pair x₂ y₂)]
  refine le_iInf fun z ↦ le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · rw [bvMem_pair, bvMem_pair, inf_sup_left]
    exact sup_le (((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans
      (bvEq_trans z x₁ x₂)).trans le_sup_left)
      (((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans
        (bvEq_trans z y₁ y₂)).trans le_sup_right)
  · rw [bvMem_pair, bvMem_pair, inf_sup_left]
    exact sup_le (((le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans
      (bvEq_symm x₁ x₂).le))).trans (bvEq_trans z x₂ x₁)).trans le_sup_left)
      (((le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans
        (bvEq_symm y₁ y₂).le))).trans (bvEq_trans z y₂ y₁)).trans le_sup_right)

theorem bvEq_bvOPair_of_le {B : Type u} [CompleteBooleanAlgebra B]
    (x₁ x₂ y₁ y₂ : BVSet.{u, u} B) :
    bvEq x₁ x₂ ⊓ bvEq y₁ y₂ ≤ bvEq (bvOPair x₁ y₁) (bvOPair x₂ y₂) := by
  rw [bvOPair_def, bvOPair_def]
  have hs : bvEq x₁ x₂ ≤ bvEq (singleton x₁) (singleton x₂) := by
    rw [singleton_def, singleton_def]
    exact (le_inf le_rfl le_rfl).trans (bvEq_pair_of_le _ _ _ _)
  exact (le_inf (inf_le_left.trans hs) (bvEq_pair_of_le _ _ _ _)).trans (bvEq_pair_of_le _ _ _ _)

theorem bvEq_bvOPair_le {B : Type u} [CompleteBooleanAlgebra B] (a b a' b' : BVSet.{u, u} B) :
    bvEq (bvOPair a b) (bvOPair a' b') ≤ bvEq a a' ⊓ bvEq b b' := by
  let d : B := bvEq (bvOPair a b) (bvOPair a' b')
  have hps : ∀ u v w : BVSet.{u, u} B, bvEq (pair u v) (singleton w) ≤ bvEq v w :=
    fun u v w ↦ by
      simpa [bvMem_pair, bvMem_singleton, bvEq_refl] using
        bvMem_congr_right v (pair u v) (singleton w)
  have hpp : ∀ u v w z : BVSet.{u, u} B, bvEq (pair u v) (pair w z) ≤ bvEq v w ⊔ bvEq v z :=
    fun u v w z ↦ by
      simpa [bvMem_pair, bvEq_refl] using bvMem_congr_right v (pair u v) (pair w z)
  have haa' : d ≤ bvEq a a' := by
    have hs : d ≤ bvEq (singleton a) (singleton a') ⊔ bvEq (singleton a) (pair a' b') := by
      simpa [d, bvOPair_def, bvMem_pair, bvEq_refl] using
        bvMem_congr_right (singleton a) (bvOPair a b) (bvOPair a' b')
    refine hs.trans (sup_le ?_ ?_)
    · rw [bvEq_symm (singleton a)]; simpa [bvMem_singleton, bvEq_refl, bvEq_symm] using
        bvMem_congr_right a' (singleton a') (singleton a)
    · rw [bvEq_symm (singleton a)]; simpa [bvMem_pair, bvMem_singleton, bvEq_refl, bvEq_symm] using
        bvMem_congr_right a' (pair a' b') (singleton a)
  let c : B := d ⊓ (bvEq b b')ᶜ
  have hc_step : ∀ u v w z : BVSet.{u, u} B,
      d ≤ bvEq (pair u v) (singleton w) ⊔ bvEq (pair u v) (pair w z) →
      (bvEq v z ⊓ (bvEq b b')ᶜ ≤ ⊥) → d ⊓ (bvEq b b')ᶜ ≤ bvEq v w := fun u v w z h1 hbot ↦ by
    refine (inf_le_inf_right _ h1).trans ?_; rw [inf_sup_right]
    refine sup_le (inf_le_left.trans (hps u v w)) ?_
    have hle := inf_le_inf_right (bvEq b b')ᶜ (hpp u v w z); rw [inf_sup_right] at hle
    exact hle.trans (sup_le inf_le_left (hbot.trans bot_le))
  have hba' : c ≤ bvEq b a' := hc_step a b a' b' (by
    simpa [d, bvOPair_def, bvMem_pair, bvEq_refl] using
      bvMem_congr_right (pair a b) (bvOPair a b) (bvOPair a' b'))
    (by rw [inf_compl_eq_bot])
  have hb'a : c ≤ bvEq b' a := hc_step a' b' a b (by
    simpa [d, bvOPair_def, bvMem_pair, bvEq_refl, bvEq_symm] using
      bvMem_congr_right (pair a' b') (bvOPair a' b') (bvOPair a b))
    (by rw [bvEq_symm b' b, inf_compl_eq_bot])
  have hbb' : c ≤ bvEq b b' :=
    (le_inf ((le_inf hba' ((inf_le_left.trans haa').trans (bvEq_symm a a').le)).trans
      (bvEq_trans b a' a)) (hb'a.trans (bvEq_symm b' a).le)).trans (bvEq_trans b a b')
  have hc_bot : d ⊓ (bvEq b b')ᶜ = ⊥ :=
    le_bot_iff.mp ((le_inf hbb' inf_le_right).trans inf_compl_eq_bot.le)
  exact le_inf haa' (by simpa using (disjoint_iff.mpr hc_bot).le_compl_right)

end PowersetAndOPair

end BVSet

/-! ### Non-degenerate witnesses on `RegularOpenAlgebra BinaryTreeCond` -/

section Witnesses

/-- Non-triviality and ground $\Delta_0$-separation witness on `RegularOpenAlgebra BinaryTreeCond`:
`bvVal` distinguishes equality vs. inequality on `checkZF ∅` and `checkZF {∅}`. -/
theorem bvVal_checkZF_empty_singleton_witness :
    Nontrivial (RegularOpenAlgebra BinaryTreeCond) ∧
      BVSet.bvVal ((&0 : Language.set.Term (Empty ⊕ Fin 2)).bdEqual (&1))
        Empty.elim ![BVSet.checkZF (B := RegularOpenAlgebra BinaryTreeCond) (∅ : ZFSet.{0}),
          BVSet.checkZF (B := RegularOpenAlgebra BinaryTreeCond)
            ({(∅ : ZFSet.{0})} : ZFSet.{0})] = ⊥ ∧
      BVSet.bvVal ((&0 : Language.set.Term (Empty ⊕ Fin 2)).bdEqual (&1)).not
        Empty.elim ![BVSet.checkZF (B := RegularOpenAlgebra BinaryTreeCond) (∅ : ZFSet.{0}),
          BVSet.checkZF (B := RegularOpenAlgebra BinaryTreeCond)
            ({(∅ : ZFSet.{0})} : ZFSet.{0})] = ⊤ := by
  have hne : (∅ : ZFSet.{0}) ≠ {(∅ : ZFSet.{0})} := by
    intro h
    have hm : (∅ : ZFSet.{0}) ∈ ({(∅ : ZFSet.{0})} : ZFSet.{0}) := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hm
    exact ZFSet.notMem_empty _ hm
  refine ⟨nontrivial_regularOpenAlgebra_binaryTreeCond, ?_, ?_⟩
  · simp only [BVSet.bvVal_bdEqual, Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact BVSet.bvEq_checkZF_of_ne hne
  · simp only [BVSet.bvVal_not, BVSet.bvVal_bdEqual, Function.comp_apply, BVSet.bvTermVal_var,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [BVSet.bvEq_checkZF_of_ne hne, compl_bot]

/-- Non-degenerate genuinely Boolean-valued witness on `RegularOpenAlgebra BinaryTreeCond`:
the existential nonemptiness formula $\exists v_1,\, v_1 \in v_0$ evaluated at the partial
`BinaryTreeCond`-name weighted by `⟨[false]⟩` takes the intermediate truth value
`toRegularOpen ⟨[false]⟩` strictly between `⊥` and `⊤`, forming a Boolean partition with the
complementary `⟨[true]⟩`-weighted name. -/
theorem bvVal_exists_mem_intermediate_binaryTreeCond :
    let u₀ : RegularOpenAlgebra BinaryTreeCond := toRegularOpen ⟨[false]⟩
    let φ : Language.set.BoundedFormula Empty 1 :=
      ((&1 : Language.set.Term (Empty ⊕ Fin 2)).bdMem (&0)).ex
    let x₀ : PName BinaryTreeCond :=
      PName.mk PUnit (fun _ ↦ PName.checkPName (∅ : ZFSet.{0})) (fun _ ↦ ⟨[false]⟩)
    let x₁ : PName BinaryTreeCond :=
      PName.mk PUnit (fun _ ↦ PName.checkPName (∅ : ZFSet.{0})) (fun _ ↦ ⟨[true]⟩)
    ⊥ < BVSet.bvVal φ Empty.elim ![x₀.toBVSet] ∧
      BVSet.bvVal φ Empty.elim ![x₀.toBVSet] < ⊤ ∧
      BVSet.bvVal φ Empty.elim ![x₀.toBVSet] = u₀ ∧
      BVSet.bvVal φ Empty.elim ![x₀.toBVSet] ⊔
        BVSet.bvVal φ Empty.elim ![x₁.toBVSet] = ⊤ := by
  intro u₀ φ x₀ x₁
  have hval : ∀ p : BinaryTreeCond,
      BVSet.bvVal φ Empty.elim
        ![(PName.mk PUnit (fun _ ↦ PName.checkPName (∅ : ZFSet.{0})) (fun _ ↦ p)).toBVSet] =
        toRegularOpen p := by
    intro p
    dsimp only [φ]
    rw [BVSet.bvVal_ex]
    have hmem : ∀ a : BVSet.{0, 0} (RegularOpenAlgebra BinaryTreeCond),
        BVSet.bvVal ((&1 : Language.set.Term (Empty ⊕ Fin 2)).bdMem (&0)) Empty.elim
          (Fin.snoc ![(PName.mk PUnit (fun _ ↦ PName.checkPName (∅ : ZFSet.{0}))
            (fun _ ↦ p)).toBVSet] a) =
        toRegularOpen p ⊓ BVSet.bvEq a (BVSet.checkZF (∅ : ZFSet.{0})) := by
      intro a
      rw [BVSet.bvVal_bdMem, Function.comp_apply, Function.comp_apply, BVSet.bvTermVal_var,
        BVSet.bvTermVal_var, Sum.elim_inr, Sum.elim_inr]
      rw [show (1 : Fin 2) = Fin.last 1 from rfl,
        show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl]
      rw [@Fin.snoc_last 1 (fun _ ↦ BVSet.{0, 0} (RegularOpenAlgebra BinaryTreeCond)) a _,
        @Fin.snoc_castSucc 1 (fun _ ↦ BVSet.{0, 0} (RegularOpenAlgebra BinaryTreeCond)) a _ 0]
      rw [Matrix.cons_val_zero, PName.toBVSet_mk, BVSet.bvMem_mk, iSup_unique,
        PName.toBVSet_checkPName]
    simp_rw [hmem]
    refine le_antisymm (iSup_le fun _ ↦ inf_le_left) ?_
    exact le_iSup_of_le (BVSet.checkZF (∅ : ZFSet.{0})) (by rw [BVSet.bvEq_refl, inf_top_eq])
  have h0 : BVSet.bvVal φ Empty.elim ![x₀.toBVSet] = u₀ := hval ⟨[false]⟩
  have h1 : BVSet.bvVal φ Empty.elim ![x₁.toBVSet] = toRegularOpen ⟨[true]⟩ := hval ⟨[true]⟩
  obtain ⟨hbot, htop⟩ := bot_lt_and_lt_top_toRegularOpen_false_binaryTreeCond
  refine ⟨h0 ▸ hbot, h0 ▸ htop, h0, ?_⟩
  rw [h0, h1]
  exact sup_toRegularOpen_false_true_binaryTreeCond

end Witnesses

end Forcing
