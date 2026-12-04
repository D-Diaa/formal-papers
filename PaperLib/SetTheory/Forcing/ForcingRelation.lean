module

public import PaperLib.SetTheory.Forcing.BooleanSemantics
public import PaperLib.SetTheory.Forcing.CohenCollapse

/-!
# The Forcing Relation, Generic Evaluation, and the Truth Lemma

We develop the poset forcing relation $p \Vdash \varphi$ (`Forcing.Forces`) and its calculus over
arbitrary preorders via `Forcing.RegularOpenAlgebra P`, construct generic valuations
`Forcing.evalPName` of $\mathbb{P}$-names along order filters, prove the Forcing Truth Lemma
(`Forcing.truth_lemma`) and its Rasiowa–Sikorski existence corollary under standard Lean axioms,
and exhibit concrete generic Cohen real names over `Forcing.CohenPoset`.

## Main declarations

- `Forcing.Forces`, `Forcing.ForcesSentence`, `Forcing.Forces.mono_cond`, `Forcing.forces_not_iff`,
  `Forcing.forces_inf_iff`, `Forcing.forces_imp_iff_forall_le`, `Forcing.forces_iff_isDenseBelow`,
  `Forcing.forces_all_iff`, `Forcing.forces_ex_iff_isDenseBelow`, `Forcing.decisionSet`,
  `Forcing.decisionSetSentence`: forcing relation, forcing calculus, and dense decision sets.
- `Forcing.evalPName`, `Forcing.evalPName_checkPName`, `Forcing.memWitnessSet`,
  `Forcing.eqWitnessSet`, `Forcing.forallWitnessSet`, `Forcing.evalClass`,
  `Forcing.isTransitiveClass_evalClass`, `Forcing.truthDenseFamily`,
  `Forcing.evalPName_eq_iff_exists_forces`, `Forcing.evalPName_mem_iff_exists_forces`,
  `Forcing.truth_lemma`, `Forcing.exists_generic_pfilter_truth_lemma`: generic name evaluation
  and the Forcing Truth Lemma.
- `Forcing.cohenRealName`, `Forcing.evalPName_cohenRealName_eq`,
  `Forcing.forces_cohenRealName_ne_checkPName`, `Forcing.forces_cohenRealName_ne_of_ne`,
  `Forcing.cohenAvoidSet`, `Forcing.exists_generic_cohenReal`: Cohen real witnesses.
-/

public section

universe u

namespace Forcing

open FirstOrder FirstOrder.Language
open scoped Cardinal

/-! ### The forcing relation $p \Vdash \varphi$ and its calculus -/

section ForcingCalculus

variable {α : Type*} {P : Type u} [Preorder P]

/-- The **forcing relation** $p \Vdash \varphi(v, xs)$ for a condition `p : P`, bounded
$\mathcal{L}_{\in}$-formula `φ`, and $\mathbb{P}$-name parameter assignments `v`, `xs`. -/
@[expose] def Forces {n : ℕ} (p : P) (φ : Language.set.BoundedFormula α n)
    (v : α → PName P) (xs : Fin n → PName P) : Prop :=
  toRegularOpen p ≤ BVSet.bvVal φ (fun a ↦ (v a).toBVSet) (fun i ↦ (xs i).toBVSet)

theorem Forces_def {n : ℕ} (p : P) (φ : Language.set.BoundedFormula α n)
    (v : α → PName P) (xs : Fin n → PName P) : Forces p φ v xs =
      (toRegularOpen p ≤ BVSet.bvVal φ (fun a ↦ (v a).toBVSet) (fun i ↦ (xs i).toBVSet)) := rfl

@[simp, grind =] theorem Forces_iff {n : ℕ} {p : P} {φ : Language.set.BoundedFormula α n}
    {v : α → PName P} {xs : Fin n → PName P} : Forces p φ v xs ↔
      toRegularOpen p ≤ BVSet.bvVal φ (fun a ↦ (v a).toBVSet) (fun i ↦ (xs i).toBVSet) := Iff.rfl

/-- Sentence-level forcing relation $p \Vdash \varphi$ for closed sentences `φ : SetSentence`. -/
@[expose] def ForcesSentence (p : P) (φ : SetSentence) : Prop :=
  toRegularOpen p ≤ bvTruth (B := RegularOpenAlgebra P) φ

theorem ForcesSentence_def (p : P) (φ : SetSentence) :
    ForcesSentence p φ = (toRegularOpen p ≤ bvTruth (B := RegularOpenAlgebra P) φ) := rfl

@[simp, grind =] theorem ForcesSentence_iff {p : P} {φ : SetSentence} :
    ForcesSentence p φ ↔ toRegularOpen p ≤ bvTruth (B := RegularOpenAlgebra P) φ := Iff.rfl

theorem forces_empty_iff_forcesSentence {p : P} {φ : SetSentence}
    {v : Empty → PName P} {xs : Fin 0 → PName P} : Forces p φ v xs ↔ ForcesSentence p φ := by
  simp only [Forces_iff, ForcesSentence_iff, bvTruth_apply]
  rw [Subsingleton.elim (fun a ↦ (v a).toBVSet) Empty.elim,
    Subsingleton.elim (fun i ↦ (xs i).toBVSet) Fin.elim0]

/-- **Extension Lemma**: forcing is downward monotone in the condition (`q ≤ p` and `p ⊩ φ`
imply `q ⊩ φ`). -/
theorem Forces.mono_cond {n : ℕ} {q p : P} (hqp : q ≤ p)
    {φ : Language.set.BoundedFormula α n} {v : α → PName P} {xs : Fin n → PName P}
    (hp : Forces p φ v xs) : Forces q φ v xs := (toRegularOpen.monotone hqp).trans hp

private lemma exists_le_and_le_of_toRegularOpen_le {s p : P}
    (h : toRegularOpen s ≤ toRegularOpen p) : ∃ q : P, q ≤ s ∧ q ≤ p :=
  compat_iff.mp (toRegularOpen_le_iff.mp h s le_rfl)

private lemma exists_le_of_inf_ne_bot {p : P} {b : RegularOpenAlgebra P}
    (h : toRegularOpen p ⊓ b ≠ ⊥) : ∃ q ≤ p, toRegularOpen q ≤ b := by
  obtain ⟨s, hs⟩ := exists_toRegularOpen_le h
  obtain ⟨q, hqs, hqp⟩ := exists_le_and_le_of_toRegularOpen_le (hs.trans inf_le_left)
  exact ⟨q, hqp, (toRegularOpen.monotone hqs).trans (hs.trans inf_le_right)⟩

private lemma forces_bdEqual_iff {p : P} {x y : PName P} :
    Forces p ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![x, y] ↔
      toRegularOpen p ≤ BVSet.bvEq x.toBVSet y.toBVSet := by
  simp only [Forces_iff, BVSet.bvVal_bdEqual, Function.comp_apply, BVSet.bvTermVal_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma forces_bdMem_iff {p : P} {x y : PName P} :
    Forces p ((&0 : Language.set.Term _).bdMem (&1)) Empty.elim ![x, y] ↔
      toRegularOpen p ≤ BVSet.bvMem x.toBVSet y.toBVSet := by
  simp only [Forces_iff, BVSet.bvVal_bdMem, Function.comp_apply, BVSet.bvTermVal_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma forces_not_bdMem_iff {p : P} {x y : PName P} :
    Forces p (((&0 : Language.set.Term _).bdMem (&1)).not) Empty.elim ![x, y] ↔
      toRegularOpen p ≤ (BVSet.bvMem x.toBVSet y.toBVSet)ᶜ := by
  simp only [Forces_iff, BVSet.bvVal_not, BVSet.bvVal_bdMem, Function.comp_apply,
    BVSet.bvTermVal_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **Negation Lemma**: `p ⊩ ¬φ` if and only if no strengthening `q ≤ p` forces `φ`. -/
theorem forces_not_iff {n : ℕ} {p : P} {φ : Language.set.BoundedFormula α n}
    {v : α → PName P} {xs : Fin n → PName P} :
    Forces p φ.not v xs ↔ ∀ q ≤ p, ¬ Forces q φ v xs := by
  let b := BVSet.bvVal φ (fun a ↦ (v a).toBVSet) (fun i ↦ (xs i).toBVSet)
  change toRegularOpen p ≤ bᶜ ↔ ∀ q ≤ p, ¬ (toRegularOpen q ≤ b)
  rw [le_compl_iff_disjoint_right, disjoint_iff]
  refine ⟨fun hd q hqp hq ↦ toRegularOpen_ne_bot q
    (le_bot_iff.mp (hd ▸ le_inf (toRegularOpen.monotone hqp) hq)), fun hnot ↦ ?_⟩
  by_contra hne; obtain ⟨q, hqp, hq⟩ := exists_le_of_inf_ne_bot hne; exact hnot q hqp hq

/-- **Conjunction Lemma**: `p ⊩ φ₁ ∧ φ₂` if and only if `p ⊩ φ₁` and `p ⊩ φ₂`. -/
theorem forces_inf_iff {n : ℕ} {p : P} {φ₁ φ₂ : Language.set.BoundedFormula α n}
    {v : α → PName P} {xs : Fin n → PName P} :
    Forces p (φ₁ ⊓ φ₂) v xs ↔ Forces p φ₁ v xs ∧ Forces p φ₂ v xs := by
  simp only [Forces_iff, BVSet.bvVal_inf, le_inf_iff]

/-- **Implication Lemma**: `p ⊩ φ₁ → φ₂` if and only if every strengthening `q ≤ p` forcing `φ₁`
also forces `φ₂`. -/
theorem forces_imp_iff_forall_le {n : ℕ} {p : P} {φ₁ φ₂ : Language.set.BoundedFormula α n}
    {v : α → PName P} {xs : Fin n → PName P} :
    Forces p (φ₁.imp φ₂) v xs ↔ ∀ q ≤ p, Forces q φ₁ v xs → Forces q φ₂ v xs := by
  let b₁ := BVSet.bvVal φ₁ (fun a ↦ (v a).toBVSet) (fun i ↦ (xs i).toBVSet)
  let b₂ := BVSet.bvVal φ₂ (fun a ↦ (v a).toBVSet) (fun i ↦ (xs i).toBVSet)
  change toRegularOpen p ≤ b₁ ⇨ b₂ ↔ ∀ q ≤ p, toRegularOpen q ≤ b₁ → toRegularOpen q ≤ b₂
  refine ⟨fun h q hqp hq₁ ↦ (le_inf ((toRegularOpen.monotone hqp).trans h) hq₁).trans himp_inf_le,
    fun h ↦ le_himp_iff.mpr ?_⟩
  rw [← disjoint_compl_right_iff, disjoint_iff, inf_assoc]; by_contra hne
  obtain ⟨q, hqp, hq⟩ := exists_le_of_inf_ne_bot hne
  exact toRegularOpen_ne_bot q (le_bot_iff.mp
    ((le_inf (h q hqp (hq.trans inf_le_left)) (hq.trans inf_le_right)).trans inf_compl_eq_bot.le))

/-- **Density Lemma**: `p ⊩ φ` if and only if `{q : P | Forces q φ v xs}` is dense below `p`. -/
theorem forces_iff_isDenseBelow {n : ℕ} {p : P} {φ : Language.set.BoundedFormula α n}
    {v : α → PName P} {xs : Fin n → PName P} :
    Forces p φ v xs ↔ IsDenseBelow p {q : P | Forces q φ v xs} := by
  let u : RegularOpenAlgebra P := BVSet.bvVal φ (fun a ↦ (v a).toBVSet) (fun i ↦ (xs i).toBVSet)
  have hset : {q : P | Forces q φ v xs} = ((u : LowerSet P) : Set P) :=
    Set.ext fun _ ↦ toRegularOpen_le_iff_mem
  rw [hset, Forces_iff, toRegularOpen_le_iff_mem]
  exact ⟨fun hp q hqp ↦ ⟨q, le_rfl, (u : LowerSet P).lower hqp hp⟩,
    fun hd ↦ LowerSet.isRegular_iff.mp u.2 p hd⟩

private lemma toBVSet_snoc {n : ℕ} (xs : Fin n → PName P) (u : PName P) :
    (fun i ↦ (Fin.snoc (α := fun _ ↦ PName P) xs u i).toBVSet) =
      Fin.snoc (fun i ↦ (xs i).toBVSet) u.toBVSet :=
  funext (Fin.lastCases (by simp) (fun j ↦ by simp))

/-- **Universal Quantifier Lemma**: `p ⊩ ∀ vₙ, ψ` if and only if `p ⊩ ψ[u]` for every
`u : PName P`. -/
theorem forces_all_iff {n : ℕ} {p : P} {ψ : Language.set.BoundedFormula α (n + 1)}
    {v : α → PName P} {xs : Fin n → PName P} :
    Forces p ψ.all v xs ↔ ∀ u : PName P, Forces p ψ v (Fin.snoc xs u) := by
  simp only [Forces_iff, BVSet.bvVal_all, toBVSet_snoc]
  refine ⟨fun h u ↦ h.trans (iInf_le _ u.toBVSet), fun h ↦ le_iInf fun a ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_pname_bvEq_eq_top a
  have hc := BVSet.bvVal_congr_snoc ψ (fun x ↦ (v x).toBVSet) (fun i ↦ (xs i).toBVSet) u.toBVSet a
  rw [hu, top_inf_eq] at hc; exact (h u).trans hc

/-- **Existential Quantifier Lemma**: `p ⊩ ∃ vₙ, ψ` if and only if the set of conditions forcing
`ψ[u]` for some `u : PName P` is dense below `p`. -/
theorem forces_ex_iff_isDenseBelow {n : ℕ} {p : P} {ψ : Language.set.BoundedFormula α (n + 1)}
    {v : α → PName P} {xs : Fin n → PName P} : Forces p ψ.ex v xs ↔
      IsDenseBelow p {q : P | ∃ u : PName P, Forces q ψ v (Fin.snoc xs u)} := by
  refine ⟨fun h q hqp ↦ ?_, fun h ↦ forces_iff_isDenseBelow.mpr fun q hqp ↦ ?_⟩
  · have hq : toRegularOpen q ≤ ⨆ a : BVSet.{u, u} (RegularOpenAlgebra P),
        BVSet.bvVal ψ (fun x ↦ (v x).toBVSet) (Fin.snoc (fun i ↦ (xs i).toBVSet) a) :=
      (toRegularOpen.monotone hqp).trans (by simpa [Forces_iff, BVSet.bvVal_ex] using h)
    have hne : toRegularOpen q ⊓ ⨆ a : BVSet.{u, u} (RegularOpenAlgebra P),
        BVSet.bvVal ψ (fun x ↦ (v x).toBVSet) (Fin.snoc (fun i ↦ (xs i).toBVSet) a) ≠ ⊥ := by
      rw [inf_eq_left.mpr hq]; exact toRegularOpen_ne_bot q
    rw [inf_iSup_eq] at hne
    obtain ⟨a, ha⟩ : ∃ a, toRegularOpen q ⊓ BVSet.bvVal ψ (fun x ↦ (v x).toBVSet)
        (Fin.snoc (fun i ↦ (xs i).toBVSet) a) ≠ ⊥ := by
      by_contra! hall; exact hne (iSup_eq_bot.mpr hall)
    obtain ⟨u, hu⟩ := exists_pname_bvEq_eq_top a
    have hc := BVSet.bvVal_congr_snoc ψ (fun x ↦ (v x).toBVSet) (fun i ↦ (xs i).toBVSet) a u.toBVSet
    rw [BVSet.bvEq_symm a u.toBVSet, hu, top_inf_eq] at hc
    obtain ⟨r, hrq, hr⟩ := exists_le_of_inf_ne_bot (fun hbot ↦
      ha (le_bot_iff.mp ((inf_le_inf_left _ hc).trans_eq hbot)))
    exact ⟨r, hrq, u, by rw [Forces_iff, toBVSet_snoc]; exact hr⟩
  · obtain ⟨r, hrq, u, hru⟩ := h q hqp; refine ⟨r, hrq, ?_⟩
    change Forces r ψ.ex v xs; rw [Forces_iff, BVSet.bvVal_ex]; rw [Forces_iff, toBVSet_snoc] at hru
    exact hru.trans (le_iSup (fun a ↦
      BVSet.bvVal ψ (fun x ↦ (v x).toBVSet) (Fin.snoc (fun i ↦ (xs i).toBVSet) a)) u.toBVSet)

/-- The decision set `{p : P | Forces p φ v xs ∨ Forces p φ.not v xs}` of conditions deciding
`φ`. -/
def decisionSet {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → PName P) (xs : Fin n → PName P) : Set P :=
  {p : P | Forces p φ v xs ∨ Forces p φ.not v xs}

theorem decisionSet_def {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → PName P) (xs : Fin n → PName P) :
    decisionSet φ v xs = {p : P | Forces p φ v xs ∨ Forces p φ.not v xs} := by rfl

@[simp, grind =] theorem mem_decisionSet_iff {n : ℕ} {p : P} {φ : Language.set.BoundedFormula α n}
    {v : α → PName P} {xs : Fin n → PName P} :
    p ∈ decisionSet φ v xs ↔ Forces p φ v xs ∨ Forces p φ.not v xs := Iff.rfl

/-- Every `decisionSet φ v xs` is a lower (open) set in `P`. -/
theorem isLowerSet_decisionSet {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → PName P) (xs : Fin n → PName P) : IsLowerSet (decisionSet φ v xs) :=
  fun _ _ hqp hp ↦ hp.elim (fun h ↦ Or.inl (h.mono_cond hqp)) (fun h ↦ Or.inr (h.mono_cond hqp))

/-- Every `decisionSet φ v xs` is dense in `P`. -/
theorem isDense_decisionSet {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → PName P) (xs : Fin n → PName P) : IsDense (decisionSet φ v xs) := by
  rw [isDense_iff]; intro p; classical
  by_cases h : ∃ q ≤ p, Forces q φ v xs
  · obtain ⟨q, hqp, hq⟩ := h; exact ⟨q, hqp, Or.inl hq⟩
  · push Not at h; exact ⟨p, le_rfl, Or.inr (forces_not_iff.mpr h)⟩

/-- Sentence-level decision set `{p : P | ForcesSentence p φ ∨ ForcesSentence p φ.not}`. -/
def decisionSetSentence (φ : SetSentence) : Set P :=
  {p : P | ForcesSentence p φ ∨ ForcesSentence p φ.not}

theorem decisionSetSentence_def (φ : SetSentence) : decisionSetSentence (P := P) φ =
    {p : P | ForcesSentence p φ ∨ ForcesSentence p φ.not} := by rfl

@[simp, grind =] theorem mem_decisionSetSentence_iff {p : P} {φ : SetSentence} :
    p ∈ decisionSetSentence φ ↔ ForcesSentence p φ ∨ ForcesSentence p φ.not := Iff.rfl

theorem decisionSetSentence_eq_decisionSet (φ : SetSentence) :
    decisionSetSentence (P := P) φ = decisionSet φ Empty.elim Fin.elim0 :=
  Set.ext fun _ ↦ by simp only [mem_decisionSetSentence_iff, mem_decisionSet_iff,
    forces_empty_iff_forcesSentence]

/-- Every `decisionSetSentence φ` is a lower (open) set in `P`. -/
theorem isLowerSet_decisionSetSentence (φ : SetSentence) :
    IsLowerSet (decisionSetSentence (P := P) φ) := by
  rw [decisionSetSentence_eq_decisionSet]; exact isLowerSet_decisionSet φ Empty.elim Fin.elim0

/-- Every `decisionSetSentence φ` is dense in `P`. -/
theorem isDense_decisionSetSentence (φ : SetSentence) :
    IsDense (decisionSetSentence (P := P) φ) := by
  rw [decisionSetSentence_eq_decisionSet]; exact isDense_decisionSet φ Empty.elim Fin.elim0

end ForcingCalculus

/-! ### Generic evaluation of $\mathbb{P}$-names, witness sets, and the Truth Lemma -/

section GenericEvaluationAndTruth

/-- Generic evaluation $x^G \in \mathrm{ZFSet}$ of a $\mathbb{P}$-name `x : PName P` along an
order filter `G : Order.PFilter P`. -/
noncomputable def evalPName {P : Type u} [Preorder P] (G : Order.PFilter P) : PName P → ZFSet.{u}
  | .mk α f c => ZFSet.mk (PSet.mk {i : α // c i ∈ G} fun p ↦ (evalPName G (f p.1)).out)

theorem evalPName_mk {P : Type u} [Preorder P] (G : Order.PFilter P) (α : Type u)
    (f : α → PName P) (c : α → P) : evalPName G (PName.mk α f c) =
      ZFSet.mk (PSet.mk {i : α // c i ∈ G} fun p ↦ (evalPName G (f p.1)).out) := by rfl

@[simp, grind =] theorem mem_evalPName_iff {P : Type u} [Preorder P] {G : Order.PFilter P}
    {z : ZFSet.{u}} {x : PName P} :
    z ∈ evalPName G x ↔ ∃ i : x.dom, x.cond i ∈ G ∧ z = evalPName G (x.elem i) := by
  cases x with
  | mk α f c =>
    conv_lhs => rw [← ZFSet.mk_out z]
    rw [evalPName_mk, ZFSet.mk_mem_iff, PSet.mem_def]
    exact ⟨fun ⟨⟨i, hi⟩, h⟩ ↦ ⟨i, hi, by have hs := ZFSet.sound h; rwa [ZFSet.mk_out,
      ZFSet.mk_out] at hs⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, ZFSet.exact (by rwa [ZFSet.mk_out,
      ZFSet.mk_out])⟩⟩

/-- Generic evaluation of `PName.checkPSet x` recovers `ZFSet.mk x` whenever `[OrderTop P]`. -/
@[simp] theorem evalPName_checkPSet {P : Type u} [Preorder P] [OrderTop P]
    (G : Order.PFilter P) (x : PSet.{u}) : evalPName G (PName.checkPSet x) = ZFSet.mk x := by
  induction x with
  | mk α A ih =>
    ext z; rw [PName.checkPSet_mk, mem_evalPName_iff]
    simp only [PName.dom_mk, PName.cond_mk, PName.elem_mk]
    rw [← ZFSet.mk_out z, ZFSet.mk_mem_iff, PSet.mem_def]
    exact ⟨fun ⟨i, _, hzi⟩ ↦ ⟨i, ZFSet.exact (by rw [hzi, ih i])⟩,
      fun ⟨i, hzi⟩ ↦ ⟨i, G.top_mem, by rw [ih i]; exact ZFSet.sound hzi⟩⟩

/-- Generic evaluation of `PName.checkPName x` recovers `x` whenever `[OrderTop P]`. -/
@[simp, grind =] theorem evalPName_checkPName {P : Type u} [Preorder P] [OrderTop P]
    (G : Order.PFilter P) (x : ZFSet.{u}) : evalPName G (PName.checkPName x) = x := by
  rw [PName.checkPName_def, evalPName_checkPSet, ZFSet.mk_out]

section WitnessSets

variable {P : Type u} [Preorder P]

/-- Witness set for atomic membership $y \in x$, whose genericity decouples `∃ p ∈ G, p ⊩ y ∈ x`
into a constituent `i : x.dom` with `x.cond i ∈ G` and `y = x.elem i`. -/
def memWitnessSet (y x : PName P) : Set P :=
  {r : P | (∃ i : x.dom, r ≤ x.cond i ∧
      Forces r ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![y, x.elem i]) ∨
    Forces r (((&0 : Language.set.Term _).bdMem (&1)).not) Empty.elim ![y, x]}

theorem memWitnessSet_def (y x : PName P) : memWitnessSet y x =
    {r : P | (∃ i : x.dom, r ≤ x.cond i ∧
        Forces r ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![y, x.elem i]) ∨
      Forces r (((&0 : Language.set.Term _).bdMem (&1)).not) Empty.elim ![y, x]} := by rfl

@[simp, grind =] theorem mem_memWitnessSet_iff {r : P} {y x : PName P} : r ∈ memWitnessSet y x ↔
    (∃ i : x.dom, r ≤ x.cond i ∧
        Forces r ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![y, x.elem i]) ∨
      Forces r (((&0 : Language.set.Term _).bdMem (&1)).not) Empty.elim ![y, x] := Iff.rfl

theorem isLowerSet_memWitnessSet (y x : PName P) : IsLowerSet (memWitnessSet y x) :=
  fun _ _ hsr hp ↦ hp.elim (fun ⟨i, hrc, hr⟩ ↦ Or.inl ⟨i, hsr.trans hrc, hr.mono_cond hsr⟩)
    (fun hr ↦ Or.inr (hr.mono_cond hsr))

theorem isDense_memWitnessSet (y x : PName P) : IsDense (memWitnessSet y x) := by
  rw [isDense_iff]; intro p
  by_cases h : Forces p (((&0 : Language.set.Term _).bdMem (&1)).not) Empty.elim ![y, x]
  · exact ⟨p, le_rfl, Or.inr h⟩
  · have hq_ex : ∃ q ≤ p, Forces q ((&0 : Language.set.Term _).bdMem (&1)) Empty.elim ![y, x] :=
      by by_contra! hall; exact h (forces_not_iff.mpr hall)
    obtain ⟨q, hqp, hq⟩ := hq_ex; rw [forces_bdMem_iff] at hq
    have hx : x.toBVSet = ⟨x.dom, fun i ↦ (x.elem i).toBVSet, fun i ↦ toRegularOpen (x.cond i)⟩ :=
      by cases x; rfl
    rw [hx, BVSet.bvMem_mk] at hq
    have hne : toRegularOpen q ⊓ ⨆ i : x.dom,
        toRegularOpen (x.cond i) ⊓ BVSet.bvEq y.toBVSet (x.elem i).toBVSet ≠ ⊥ := by
      rw [inf_eq_left.mpr hq]; exact toRegularOpen_ne_bot q
    rw [inf_iSup_eq] at hne
    obtain ⟨i, hi⟩ : ∃ i : x.dom, toRegularOpen q ⊓
        (toRegularOpen (x.cond i) ⊓ BVSet.bvEq y.toBVSet (x.elem i).toBVSet) ≠ ⊥ := by
      by_contra! hall; exact hne (iSup_eq_bot.mpr hall)
    obtain ⟨t, htq, ht⟩ := exists_le_of_inf_ne_bot hi
    obtain ⟨r, hrt, hrc⟩ := exists_le_and_le_of_toRegularOpen_le (ht.trans inf_le_left)
    exact ⟨r, (hrt.trans htq).trans hqp, Or.inl ⟨i, hrc, forces_bdEqual_iff.mpr
      ((toRegularOpen.monotone hrt).trans (ht.trans inf_le_right))⟩⟩

/-- Witness set for atomic equality $x = y$, whose genericity exhibits a failing constituent
witness whenever `x = y` is not forced. -/
def eqWitnessSet (x y : PName P) : Set P :=
  {r : P | Forces r ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![x, y] ∨
    (∃ i : x.dom, r ≤ x.cond i ∧
      Forces r (((&0 : Language.set.Term _).bdMem (&1)).not) Empty.elim ![x.elem i, y]) ∨
    (∃ j : y.dom, r ≤ y.cond j ∧
      Forces r (((&0 : Language.set.Term _).bdMem (&1)).not) Empty.elim ![y.elem j, x])}

theorem eqWitnessSet_def (x y : PName P) : eqWitnessSet x y =
    {r : P | Forces r ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![x, y] ∨
      (∃ i : x.dom, r ≤ x.cond i ∧
        Forces r (((&0 : Language.set.Term _).bdMem (&1)).not) Empty.elim ![x.elem i, y]) ∨
      (∃ j : y.dom, r ≤ y.cond j ∧
        Forces r (((&0 : Language.set.Term _).bdMem (&1)).not) Empty.elim ![y.elem j, x])} :=
  by rfl

@[simp, grind =] theorem mem_eqWitnessSet_iff {r : P} {x y : PName P} : r ∈ eqWitnessSet x y ↔
    Forces r ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![x, y] ∨
      (∃ i : x.dom, r ≤ x.cond i ∧
        Forces r (((&0 : Language.set.Term _).bdMem (&1)).not) Empty.elim ![x.elem i, y]) ∨
      (∃ j : y.dom, r ≤ y.cond j ∧
        Forces r (((&0 : Language.set.Term _).bdMem (&1)).not) Empty.elim ![y.elem j, x]) :=
  Iff.rfl

theorem isLowerSet_eqWitnessSet (x y : PName P) : IsLowerSet (eqWitnessSet x y) := by
  rintro r s hsr (h | ⟨i, hrc, hr⟩ | ⟨j, hrc, hr⟩)
  · exact Or.inl (h.mono_cond hsr)
  · exact Or.inr (Or.inl ⟨i, hsr.trans hrc, hr.mono_cond hsr⟩)
  · exact Or.inr (Or.inr ⟨j, hsr.trans hrc, hr.mono_cond hsr⟩)

private lemma eqWitness_branch {p c : P} {a : RegularOpenAlgebra P}
    (hnot : ¬ toRegularOpen p ≤ toRegularOpen c ⇨ a) :
    ∃ r ≤ p, r ≤ c ∧ toRegularOpen r ≤ aᶜ := by
  have hne : toRegularOpen p ⊓ (toRegularOpen c ⊓ aᶜ) ≠ ⊥ := fun hbot ↦ by
    apply hnot; rw [le_himp_iff, ← disjoint_compl_right_iff, disjoint_iff, inf_assoc]; exact hbot
  obtain ⟨t, htp, ht⟩ := exists_le_of_inf_ne_bot hne
  obtain ⟨r, hrt, hrc⟩ := exists_le_and_le_of_toRegularOpen_le (ht.trans inf_le_left)
  exact ⟨r, hrt.trans htp, hrc, (toRegularOpen.monotone hrt).trans (ht.trans inf_le_right)⟩

theorem isDense_eqWitnessSet (x y : PName P) : IsDense (eqWitnessSet x y) := by
  rw [isDense_iff]; intro p
  by_cases h : Forces p ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![x, y]
  · exact ⟨p, le_rfl, Or.inl h⟩
  · have h' := forces_bdEqual_iff.not.mp h
    have hx : x.toBVSet = ⟨x.dom, fun i ↦ (x.elem i).toBVSet, fun i ↦ toRegularOpen (x.cond i)⟩ :=
      by cases x; rfl
    have hy : y.toBVSet = ⟨y.dom, fun j ↦ (y.elem j).toBVSet, fun j ↦ toRegularOpen (y.cond j)⟩ :=
      by cases y; rfl
    rw [hx, hy, BVSet.bvEq_mk, le_inf_iff, le_iInf_iff, le_iInf_iff] at h'
    by_cases hl : ∀ i : x.dom, toRegularOpen p ≤ toRegularOpen (x.cond i) ⇨
        ⨆ j : y.dom, toRegularOpen (y.cond j) ⊓ BVSet.bvEq (x.elem i).toBVSet (y.elem j).toBVSet
    · have hr : ¬ ∀ j : y.dom, toRegularOpen p ≤ toRegularOpen (y.cond j) ⇨ ⨆ i : x.dom,
          toRegularOpen (x.cond i) ⊓ BVSet.bvEq (x.elem i).toBVSet (y.elem j).toBVSet :=
        fun hr ↦ h' ⟨hl, hr⟩
      push Not at hr; obtain ⟨j, hj⟩ := hr; obtain ⟨r, hrp, hrc, hrm⟩ := eqWitness_branch hj
      simp_rw [BVSet.bvEq_symm (x.elem _).toBVSet (y.elem j).toBVSet] at hrm
      rw [← BVSet.bvMem_mk, ← hx] at hrm
      exact ⟨r, hrp, Or.inr (Or.inr ⟨j, hrc, forces_not_bdMem_iff.mpr hrm⟩)⟩
    · push Not at hl; obtain ⟨i, hi⟩ := hl; obtain ⟨r, hrp, hrc, hrm⟩ := eqWitness_branch hi
      rw [← BVSet.bvMem_mk, ← hy] at hrm
      exact ⟨r, hrp, Or.inr (Or.inl ⟨i, hrc, forces_not_bdMem_iff.mpr hrm⟩)⟩

/-- Witness set for universal quantification `ψ.all`, forcing either `ψ.all` or a concrete
counterexample `ψ.not[u]` with `u ∈ N`. -/
def forallWitnessSet (N : Set (PName P)) {n : ℕ}
    (ψ : Language.set.BoundedFormula Empty (n + 1)) (xs : Fin n → PName P) : Set P :=
  {q : P | Forces q ψ.all Empty.elim xs ∨ ∃ u ∈ N, Forces q ψ.not Empty.elim (Fin.snoc xs u)}

theorem forallWitnessSet_def (N : Set (PName P)) {n : ℕ}
    (ψ : Language.set.BoundedFormula Empty (n + 1)) (xs : Fin n → PName P) :
    forallWitnessSet N ψ xs = {q : P | Forces q ψ.all Empty.elim xs ∨
      ∃ u ∈ N, Forces q ψ.not Empty.elim (Fin.snoc xs u)} := by rfl

@[simp, grind =] theorem mem_forallWitnessSet_iff {q : P} {N : Set (PName P)} {n : ℕ}
    {ψ : Language.set.BoundedFormula Empty (n + 1)} {xs : Fin n → PName P} :
    q ∈ forallWitnessSet N ψ xs ↔
      Forces q ψ.all Empty.elim xs ∨ ∃ u ∈ N, Forces q ψ.not Empty.elim (Fin.snoc xs u) := Iff.rfl

theorem isLowerSet_forallWitnessSet (N : Set (PName P)) {n : ℕ}
    (ψ : Language.set.BoundedFormula Empty (n + 1)) (xs : Fin n → PName P) :
    IsLowerSet (forallWitnessSet N ψ xs) :=
  fun _ _ hrq hq ↦ hq.elim (fun h ↦ Or.inl (h.mono_cond hrq))
    (fun ⟨u, huN, hqu⟩ ↦ Or.inr ⟨u, huN, hqu.mono_cond hrq⟩)

/-- Over the full name universe `N = Set.univ`, every `forallWitnessSet Set.univ ψ xs` is dense. -/
theorem isDense_forallWitnessSet_univ {n : ℕ}
    (ψ : Language.set.BoundedFormula Empty (n + 1)) (xs : Fin n → PName P) :
    IsDense (forallWitnessSet Set.univ ψ xs) := by
  rw [isDense_iff]; intro p
  by_cases h : Forces p ψ.all Empty.elim xs
  · exact ⟨p, le_rfl, Or.inl h⟩
  · rw [forces_all_iff] at h; push Not at h; obtain ⟨u, hu⟩ := h; rw [Forces_iff] at hu
    have hne : toRegularOpen p ⊓ (BVSet.bvVal ψ (fun a ↦ (Empty.elim a : PName P).toBVSet)
        (fun i ↦ (Fin.snoc (α := fun _ ↦ PName P) xs u i).toBVSet))ᶜ ≠ ⊥ := fun hbot ↦
      hu (disjoint_compl_right_iff.mp (disjoint_iff.mpr hbot))
    obtain ⟨q, hqp, hq⟩ := exists_le_of_inf_ne_bot hne
    exact ⟨q, hqp, Or.inr ⟨u, trivial, by rw [Forces_iff, BVSet.bvVal_not]; exact hq⟩⟩

end WitnessSets

section TruthLemma

variable {P : Type u} [Preorder P]

/-- Generic extension class $N^G = \{\mathrm{val}_G(x) \mid x \in N\} \subseteq \mathrm{ZFSet}$
associated to a name set `N : Set (PName P)` and filter `G : Order.PFilter P`. -/
def evalClass (G : Order.PFilter P) (N : Set (PName P)) : ZFClass.{u} :=
  {z : ZFSet.{u} | ∃ x ∈ N, evalPName G x = z}

theorem evalClass_def (G : Order.PFilter P) (N : Set (PName P)) :
    evalClass G N = {z : ZFSet.{u} | ∃ x ∈ N, evalPName G x = z} := by rfl

@[simp, grind =] theorem mem_evalClass_iff {G : Order.PFilter P} {N : Set (PName P)}
    {z : ZFSet.{u}} : z ∈ evalClass G N ↔ ∃ x ∈ N, evalPName G x = z := Iff.rfl

theorem mem_evalPName_evalClass {G : Order.PFilter P} {N : Set (PName P)}
    {x : PName P} (hx : x ∈ N) : evalPName G x ∈ evalClass G N :=
  mem_evalClass_iff.mpr ⟨x, hx, rfl⟩

/-- Whenever `N` is closed under `.elem`, `evalClass G N` is a transitive class in `ZFSet.{u}`. -/
theorem isTransitiveClass_evalClass (G : Order.PFilter P) (N : Set (PName P))
    (hN : ∀ ⦃x : PName P⦄, x ∈ N → ∀ i : x.dom, x.elem i ∈ N) :
    ZFClass.IsTransitiveClass (evalClass G N) := by
  rintro z hz w hw; rw [mem_evalClass_iff] at hz ⊢
  obtain ⟨x, hxN, rfl⟩ := hz; obtain ⟨i, _, rfl⟩ := mem_evalPName_iff.mp hw
  exact ⟨x.elem i, hN hxN i, rfl⟩

private lemma forces_not_forces_false {n : ℕ} {G : Order.PFilter P}
    {φ : Language.set.BoundedFormula Empty n} {xs : Fin n → PName P} {p q : P}
    (hpG : p ∈ G) (hqG : q ∈ G) (hp : Forces p φ Empty.elim xs)
    (hq : Forces q φ.not Empty.elim xs) : False := by
  obtain ⟨r, _, hrp, hrq⟩ := G.directed p hpG q hqG
  have hr₁ := hp.mono_cond hrp; have hr₂ := hq.mono_cond hrq
  rw [Forces_iff] at hr₁; rw [Forces_iff, BVSet.bvVal_not] at hr₂
  exact toRegularOpen_ne_bot r (le_bot_iff.mp ((le_inf hr₁ hr₂).trans inf_compl_eq_bot.le))

private lemma forces_bdEqual_symm {p : P} {x y : PName P} :
    Forces p ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![x, y] ↔
      Forces p ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![y, x] := by
  rw [forces_bdEqual_iff, forces_bdEqual_iff, BVSet.bvEq_symm x.toBVSet y.toBVSet]

private lemma forces_bdMem_of_le_cond {G : Order.PFilter P} {p : P} {α : Type u}
    {f : α → PName P} {c : α → P} {z : PName P} {i : α} (hpG : p ∈ G) (hiG : c i ∈ G)
    (hp : Forces p ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![z, f i]) : ∃ r ∈ G,
      Forces r ((&0 : Language.set.Term _).bdMem (&1)) Empty.elim ![z, PName.mk α f c] := by
  obtain ⟨r, hrG, hrp, hrc⟩ := G.directed p hpG (c i) hiG
  refine ⟨r, hrG, forces_bdMem_iff.mpr ?_⟩; rw [PName.toBVSet_mk, BVSet.bvMem_mk]
  exact le_iSup_of_le i
    (le_inf (toRegularOpen.monotone hrc) (forces_bdEqual_iff.mp (hp.mono_cond hrp)))

private lemma forces_bdMem_of_forces_bdEqual {G : Order.PFilter P} {p : P} {α : Type u}
    {f : α → PName P} {c : α → P} {y : PName P} {i : α} (hpG : p ∈ G) (hiG : c i ∈ G)
    (hp : Forces p ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![PName.mk α f c, y]) :
    ∃ q ∈ G, Forces q ((&0 : Language.set.Term _).bdMem (&1)) Empty.elim ![f i, y] := by
  obtain ⟨q, hqG, hqp, hqc⟩ := G.directed p hpG (c i) hiG
  refine ⟨q, hqG, forces_bdMem_iff.mpr ?_⟩
  have hval : toRegularOpen (c i) ≤ BVSet.bvMem (f i).toBVSet (PName.mk α f c).toBVSet := by
    rw [PName.toBVSet_mk]
    exact BVSet.val_le_bvMem_elem ⟨α, fun j ↦ (f j).toBVSet, fun j ↦ toRegularOpen (c j)⟩ i
  exact (le_inf ((toRegularOpen.monotone hqp).trans (forces_bdEqual_iff.mp hp))
    ((toRegularOpen.monotone hqc).trans hval)).trans (BVSet.bvMem_congr_right _ _ _)

private lemma atomic_mem_step {G : Order.PFilter P} {α : Type u} {f : α → PName P} {c : α → P}
    {y : PName P} (hmem_wit : (memWitnessSet y (PName.mk α f c) ∩ (G : Set P)).Nonempty)
    (ih : ∀ i : α, evalPName G (f i) = evalPName G y ↔
      ∃ p ∈ G, Forces p ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![f i, y]) :
    evalPName G y ∈ evalPName G (PName.mk α f c) ↔ ∃ p ∈ G,
      Forces p ((&0 : Language.set.Term _).bdMem (&1)) Empty.elim ![y, PName.mk α f c] := by
  refine ⟨fun hmem ↦ ?_, fun ⟨p, hpG, hp⟩ ↦ ?_⟩
  · obtain ⟨i, hiG, hyeq⟩ := mem_evalPName_iff.mp hmem
    obtain ⟨p, hpG, hp⟩ := (ih i).mp hyeq.symm
    rw [← forces_bdEqual_symm] at hp; exact forces_bdMem_of_le_cond hpG hiG hp
  · obtain ⟨r, hrwit, hrG⟩ := hmem_wit
    rcases mem_memWitnessSet_iff.mp hrwit with ⟨i, hrc, hr_eq⟩ | hr_not
    · rw [forces_bdEqual_symm] at hr_eq
      exact mem_evalPName_iff.mpr ⟨i, G.mem_of_le hrc hrG, ((ih i).mpr ⟨r, hrG, hr_eq⟩).symm⟩
    · exact False.elim (forces_not_forces_false hpG hrG hp hr_not)

private lemma atomic_truth_aux (G : Order.PFilter P) (N : Set (PName P))
    (hN : ∀ ⦃x : PName P⦄, x ∈ N → ∀ i : x.dom, x.elem i ∈ N)
    (hdec_eq : ∀ x ∈ N, ∀ y ∈ N, (decisionSet ((&0 : Language.set.Term _).bdEqual (&1))
      Empty.elim ![x, y] ∩ (G : Set P)).Nonempty)
    (hmem_wit : ∀ y ∈ N, ∀ x ∈ N, (memWitnessSet y x ∩ (G : Set P)).Nonempty)
    (heq_wit : ∀ x ∈ N, ∀ y ∈ N, (eqWitnessSet x y ∩ (G : Set P)).Nonempty) :
    ∀ x ∈ N, ∀ y ∈ N,
      (evalPName G x = evalPName G y ↔ ∃ p ∈ G,
        Forces p ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![x, y]) ∧
      (evalPName G y ∈ evalPName G x ↔ ∃ p ∈ G,
        Forces p ((&0 : Language.set.Term _).bdMem (&1)) Empty.elim ![y, x]) ∧
      (evalPName G x ∈ evalPName G y ↔ ∃ p ∈ G,
        Forces p ((&0 : Language.set.Term _).bdMem (&1)) Empty.elim ![x, y]) := by
  intro x; induction x with
  | mk α f c ih_x =>
    intro hxN y; induction y with
    | mk β g d ih_y =>
      intro hyN; have hfi : ∀ i : α, f i ∈ N := fun i ↦ hN hxN i
      have hgj : ∀ j : β, g j ∈ N := fun j ↦ hN hyN j
      have hmem_yx := atomic_mem_step (hmem_wit _ hyN _ hxN) fun i ↦ (ih_x i (hfi i) _ hyN).1
      have hmem_xy := atomic_mem_step (hmem_wit _ hxN _ hyN) fun j ↦
        (eq_comm.trans (ih_y j (hgj j)).1).trans
          (exists_congr fun _ ↦ and_congr_right fun _ ↦ forces_bdEqual_symm)
      refine ⟨⟨fun heq ↦ ?_, fun ⟨p, hpG, hp⟩ ↦ ?_⟩, hmem_yx, hmem_xy⟩
      · obtain ⟨r, hrdec, hrG⟩ := hdec_eq (PName.mk α f c) hxN (PName.mk β g d) hyN
        rcases mem_decisionSet_iff.mp hrdec with hr_pos | hr_neg
        · exact ⟨r, hrG, hr_pos⟩
        · obtain ⟨s, hswit, hsG⟩ := heq_wit (PName.mk α f c) hxN (PName.mk β g d) hyN
          rcases mem_eqWitnessSet_iff.mp hswit with hs_eq | ⟨i, hsc, hs_not⟩ | ⟨j, hsd, hs_not⟩
          · exact False.elim (forces_not_forces_false hsG hrG hs_eq hr_neg)
          · obtain ⟨p, hpG, hp⟩ := (ih_x i (hfi i) (PName.mk β g d) hyN).2.2.mp
              (heq ▸ mem_evalPName_iff.mpr ⟨i, G.mem_of_le hsc hsG, rfl⟩)
            exact False.elim (forces_not_forces_false hpG hsG hp hs_not)
          · obtain ⟨p, hpG, hp⟩ := (ih_y j (hgj j)).2.1.mp
              (heq.symm ▸ mem_evalPName_iff.mpr ⟨j, G.mem_of_le hsd hsG, rfl⟩)
            exact False.elim (forces_not_forces_false hpG hsG hp hs_not)
      · ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · obtain ⟨i, hiG, rfl⟩ := mem_evalPName_iff.mp hz
          exact (ih_x i (hfi i) (PName.mk β g d) hyN).2.2.mpr
            (forces_bdMem_of_forces_bdEqual hpG hiG hp)
        · obtain ⟨j, hjG, rfl⟩ := mem_evalPName_iff.mp hz; rw [forces_bdEqual_symm] at hp
          exact (ih_y j (hgj j)).2.1.mpr (forces_bdMem_of_forces_bdEqual hpG hjG hp)

/-- Canonical family of dense open subsets of `P` associated to a name set `N` and a formula
family `ℱ : Set (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P))` for the
Forcing Truth Lemma. -/
def truthDenseFamily (N : Set (PName P))
    (ℱ : Set (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P))) : Set (Set P) :=
  (fun xy : PName P × PName P ↦
      decisionSet ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![xy.1, xy.2]) ''
      (N ×ˢ N) ∪
    (fun xy : PName P × PName P ↦ memWitnessSet xy.1 xy.2) '' (N ×ˢ N) ∪
    (fun xy : PName P × PName P ↦ eqWitnessSet xy.1 xy.2) '' (N ×ˢ N) ∪
    (fun item : Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P) ↦
      decisionSet item.2.1 Empty.elim item.2.2) '' ℱ ∪
    {D : Set P | ∃ (n : ℕ) (ψ : Language.set.BoundedFormula Empty (n + 1))
      (xs : Fin n → PName P), ⟨n, ψ.all, xs⟩ ∈ ℱ ∧ D = forallWitnessSet N ψ xs}

theorem truthDenseFamily_def (N : Set (PName P))
    (ℱ : Set (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P))) :
    truthDenseFamily N ℱ = (fun xy : PName P × PName P ↦
        decisionSet ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![xy.1, xy.2]) ''
        (N ×ˢ N) ∪
      (fun xy : PName P × PName P ↦ memWitnessSet xy.1 xy.2) '' (N ×ˢ N) ∪
      (fun xy : PName P × PName P ↦ eqWitnessSet xy.1 xy.2) '' (N ×ˢ N) ∪
      (fun item : Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P) ↦
        decisionSet item.2.1 Empty.elim item.2.2) '' ℱ ∪
      {D : Set P | ∃ (n : ℕ) (ψ : Language.set.BoundedFormula Empty (n + 1))
        (xs : Fin n → PName P), ⟨n, ψ.all, xs⟩ ∈ ℱ ∧ D = forallWitnessSet N ψ xs} := by rfl

/-- Whenever `N` and `ℱ` are countable, `truthDenseFamily N ℱ` is countable. -/
theorem countable_truthDenseFamily {N : Set (PName P)}
    {ℱ : Set (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P))}
    (hN : N.Countable) (hℱ : ℱ.Countable) : (truthDenseFamily N ℱ).Countable := by
  have hNN := hN.prod hN
  let g : (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P)) → Set P := fun
    | ⟨_, .all ψ, xs⟩ => forallWitnessSet N ψ xs | _ => ∅
  have h5 : ({D : Set P | ∃ (n : ℕ) (ψ : Language.set.BoundedFormula Empty (n + 1))
      (xs : Fin n → PName P), ⟨n, ψ.all, xs⟩ ∈ ℱ ∧ D = forallWitnessSet N ψ xs} :
      Set (Set P)).Countable := by
    refine Set.Countable.mono ?_ (hℱ.image g)
    rintro _ ⟨n, ψ, xs, hmem, hD⟩
    exact ⟨⟨n, ψ.all, xs⟩, hmem, hD.symm⟩
  exact ((((hNN.image _).union (hNN.image _)).union (hNN.image _)).union (hℱ.image _)).union h5

private lemma mem_truthDenseFamily_dec_eq {N : Set (PName P)}
    {ℱ : Set (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P))}
    {x y : PName P} (hx : x ∈ N) (hy : y ∈ N) :
    decisionSet ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![x, y] ∈
      truthDenseFamily N ℱ := Or.inl (Or.inl (Or.inl (Or.inl ⟨(x, y), ⟨hx, hy⟩, rfl⟩)))

private lemma mem_truthDenseFamily_memWit {N : Set (PName P)}
    {ℱ : Set (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P))}
    {y x : PName P} (hy : y ∈ N) (hx : x ∈ N) :
    memWitnessSet y x ∈ truthDenseFamily N ℱ :=
  Or.inl (Or.inl (Or.inl (Or.inr ⟨(y, x), ⟨hy, hx⟩, rfl⟩)))

private lemma mem_truthDenseFamily_eqWit {N : Set (PName P)}
    {ℱ : Set (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P))}
    {x y : PName P} (hx : x ∈ N) (hy : y ∈ N) :
    eqWitnessSet x y ∈ truthDenseFamily N ℱ := Or.inl (Or.inl (Or.inr ⟨(x, y), ⟨hx, hy⟩, rfl⟩))

private lemma mem_truthDenseFamily_dec {N : Set (PName P)}
    {ℱ : Set (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P))} {n : ℕ}
    {φ : Language.set.BoundedFormula Empty n} {xs : Fin n → PName P} (hmem : ⟨n, φ, xs⟩ ∈ ℱ) :
    decisionSet φ Empty.elim xs ∈ truthDenseFamily N ℱ := Or.inl (Or.inr ⟨⟨n, φ, xs⟩, hmem, rfl⟩)

private lemma mem_truthDenseFamily_forallWit {N : Set (PName P)}
    {ℱ : Set (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P))} {n : ℕ}
    {ψ : Language.set.BoundedFormula Empty (n + 1)} {xs : Fin n → PName P}
    (hmem : ⟨n, ψ.all, xs⟩ ∈ ℱ) : forallWitnessSet N ψ xs ∈ truthDenseFamily N ℱ :=
  Or.inr ⟨n, ψ, xs, hmem, rfl⟩

/-- **Atomic Forcing Truth Lemma for Equality**: for any `.elem`-closed `N` and any
`(truthDenseFamily N ℱ)`-generic filter `G`, `x^G = y^G` iff some `p ∈ G` forces `x = y`. -/
theorem evalPName_eq_iff_exists_forces {G : Order.PFilter P} {N : Set (PName P)}
    {ℱ : Set (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P))}
    (hN : ∀ ⦃x : PName P⦄, x ∈ N → ∀ i : x.dom, x.elem i ∈ N)
    (hG : G.IsGeneric (truthDenseFamily N ℱ)) {x y : PName P} (hx : x ∈ N) (hy : y ∈ N) :
    evalPName G x = evalPName G y ↔
      ∃ p ∈ G, Forces p ((&0 : Language.set.Term _).bdEqual (&1)) Empty.elim ![x, y] :=
  (atomic_truth_aux G N hN (fun _ ha _ hb ↦ hG _ (mem_truthDenseFamily_dec_eq ha hb))
    (fun _ ha _ hb ↦ hG _ (mem_truthDenseFamily_memWit ha hb))
    (fun _ ha _ hb ↦ hG _ (mem_truthDenseFamily_eqWit ha hb)) x hx y hy).1

/-- **Atomic Forcing Truth Lemma for Membership**: for any `.elem`-closed `N` and any
`(truthDenseFamily N ℱ)`-generic filter `G`, `x^G ∈ y^G` iff some `p ∈ G` forces `x ∈ y`. -/
theorem evalPName_mem_iff_exists_forces {G : Order.PFilter P} {N : Set (PName P)}
    {ℱ : Set (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P))}
    (hN : ∀ ⦃x : PName P⦄, x ∈ N → ∀ i : x.dom, x.elem i ∈ N)
    (hG : G.IsGeneric (truthDenseFamily N ℱ)) {x y : PName P} (hx : x ∈ N) (hy : y ∈ N) :
    evalPName G x ∈ evalPName G y ↔
      ∃ p ∈ G, Forces p ((&0 : Language.set.Term _).bdMem (&1)) Empty.elim ![x, y] :=
  (atomic_truth_aux G N hN (fun _ ha _ hb ↦ hG _ (mem_truthDenseFamily_dec_eq ha hb))
    (fun _ ha _ hb ↦ hG _ (mem_truthDenseFamily_memWit ha hb))
    (fun _ ha _ hb ↦ hG _ (mem_truthDenseFamily_eqWit ha hb)) x hx y hy).2.2

private def termPName {n : ℕ} (xs : Fin n → PName P) : Language.set.Term (Empty ⊕ Fin n) → PName P
  | .var (.inl a) => Empty.elim a | .var (.inr i) => xs i | .func f _ => Empty.elim f

omit [Preorder P] in
private lemma termPName_mem {N : Set (PName P)} {n : ℕ} {xs : Fin n → PName P}
    (hxs : ∀ i, xs i ∈ N) : ∀ t : Language.set.Term (Empty ⊕ Fin n), termPName xs t ∈ N
  | .var (.inl a) => Empty.elim a | .var (.inr i) => hxs i | .func f _ => Empty.elim f

private lemma bvTermVal_termPName {n : ℕ} (xs : Fin n → PName P) :
    ∀ t : Language.set.Term (Empty ⊕ Fin n),
      BVSet.bvTermVal (Sum.elim Empty.elim fun i ↦ (xs i).toBVSet) t = (termPName xs t).toBVSet
  | .var (.inl a) => Empty.elim a | .var (.inr _) => rfl | .func f _ => Empty.elim f

private lemma realize_termPName {G : Order.PFilter P} {N : Set (PName P)} {n : ℕ}
    {xs : Fin n → PName P} (hxs : ∀ i, xs i ∈ N) : ∀ t : Language.set.Term (Empty ⊕ Fin n),
      (t.realize (Sum.elim Empty.elim
        (fun i ↦ (⟨evalPName G (xs i), mem_evalPName_evalClass (hxs i)⟩ : evalClass G N)))).1 =
        evalPName G (termPName xs t)
  | .var (.inl a) => Empty.elim a | .var (.inr _) => rfl | .func f _ => Empty.elim f

private lemma snoc_evalClass_eq {G : Order.PFilter P} {N : Set (PName P)} {n : ℕ}
    {xs : Fin n → PName P} (hxs : ∀ i, xs i ∈ N) {u : PName P} (hu : u ∈ N)
    (hsnoc : ∀ i, Fin.snoc (α := fun _ ↦ PName P) xs u i ∈ N) :
    Fin.snoc (α := fun _ ↦ ↥(evalClass G N))
        (fun i ↦ ⟨evalPName G (xs i), mem_evalPName_evalClass (hxs i)⟩)
        ⟨evalPName G u, mem_evalPName_evalClass hu⟩ =
      fun i ↦ ⟨evalPName G (Fin.snoc (α := fun _ ↦ PName P) xs u i),
        mem_evalPName_evalClass (hsnoc i)⟩ := by
  funext i; apply Subtype.ext; dsimp only; induction i using Fin.lastCases with
  | last => simp | cast j => simp

/-- **Forcing Truth Lemma**: for any `.elem`-closed `N : Set (PName P)`, any
subformula-and-`N`-instantiation-closed family `ℱ`, and any `(truthDenseFamily N ℱ)`-generic filter
`G : Order.PFilter P`, satisfaction in the generic class `N^G = evalClass G N` coincides with
being forced by a condition `p ∈ G`. -/
theorem truth_lemma {G : Order.PFilter P} {N : Set (PName P)}
    {ℱ : Set (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P))}
    (hN : ∀ ⦃x : PName P⦄, x ∈ N → ∀ i : x.dom, x.elem i ∈ N)
    (himp : ∀ ⦃n : ℕ⦄ ⦃φ₁ φ₂ : Language.set.BoundedFormula Empty n⦄ ⦃xs : Fin n → PName P⦄,
      ⟨n, φ₁.imp φ₂, xs⟩ ∈ ℱ → ⟨n, φ₁, xs⟩ ∈ ℱ ∧ ⟨n, φ₂, xs⟩ ∈ ℱ)
    (hall : ∀ ⦃n : ℕ⦄ ⦃ψ : Language.set.BoundedFormula Empty (n + 1)⦄ ⦃xs : Fin n → PName P⦄,
      ⟨n, ψ.all, xs⟩ ∈ ℱ → ∀ u ∈ N, ⟨n + 1, ψ, Fin.snoc xs u⟩ ∈ ℱ)
    (hG : G.IsGeneric (truthDenseFamily N ℱ)) :
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty n) (xs : Fin n → PName P),
      ⟨n, φ, xs⟩ ∈ ℱ → (hxs : ∀ i, xs i ∈ N) →
        (φ.Realize (M := (evalClass G N : ZFClass.{u})) Empty.elim
            (fun i ↦ ⟨evalPName G (xs i), mem_evalPName_evalClass (hxs i)⟩) ↔
          ∃ p ∈ G, Forces p φ Empty.elim xs) := by
  have hfn : (fun a : Empty ↦ (Empty.elim a : PName P).toBVSet) =
      (Empty.elim : Empty → BVSet.{u, u} (RegularOpenAlgebra P)) := funext fun a ↦ Empty.elim a
  intro n φ; induction φ with
  | falsum =>
    intro xs _ _; refine ⟨False.elim, fun ⟨p, _, hp⟩ ↦ ?_⟩
    rw [Forces_iff, BVSet.bvVal_falsum] at hp; exact toRegularOpen_ne_bot p (le_bot_iff.mp hp)
  | equal t₁ t₂ =>
    intro xs _ hxs; simp only [BoundedFormula.Realize]
    rw [Subtype.ext_iff, realize_termPName hxs t₁, realize_termPName hxs t₂,
      evalPName_eq_iff_exists_forces hN hG (termPName_mem hxs t₁) (termPName_mem hxs t₂)]
    refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
    rw [forces_bdEqual_iff, Forces_iff, BVSet.bvVal_equal, hfn, bvTermVal_termPName,
      bvTermVal_termPName]
  | rel R ts =>
    intro xs _ hxs; cases R
    change (BoundedFormula.rel memSymb ts).Realize Empty.elim
        (fun i ↦ (⟨evalPName G (xs i), mem_evalPName_evalClass (hxs i)⟩ : evalClass G N)) ↔
      ∃ p ∈ G, Forces p (BoundedFormula.rel memSymb ts) Empty.elim xs
    simp only [BoundedFormula.Realize, ZFClass.relMap_memSymb, realize_termPName hxs (ts 0),
      realize_termPName hxs (ts 1)]
    rw [evalPName_mem_iff_exists_forces hN hG (termPName_mem hxs (ts 0)) (termPName_mem hxs (ts 1))]
    refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
    rw [forces_bdMem_iff, Forces_iff, BVSet.bvVal_rel_mem, hfn, bvTermVal_termPName,
      bvTermVal_termPName]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs hmem hxs; obtain ⟨hmem₁, hmem₂⟩ := himp hmem
    rw [BoundedFormula.realize_imp, ih₁ xs hmem₁ hxs, ih₂ xs hmem₂ hxs]
    refine ⟨fun himpG ↦ ?_, fun ⟨r, hrG, hr⟩ ⟨p, hpG, hp⟩ ↦ ?_⟩
    · by_cases hex : ∃ p ∈ G, Forces p φ₁ Empty.elim xs
      · obtain ⟨q, hqG, hq⟩ := himpG hex
        exact ⟨q, hqG, by rw [Forces_iff, BVSet.bvVal_imp]; exact (Forces_iff.mp hq).trans le_himp⟩
      · obtain ⟨r, hrdec, hrG⟩ := hG _ (mem_truthDenseFamily_dec hmem₁)
        rcases mem_decisionSet_iff.mp hrdec with hr₁ | hr₁
        · exact False.elim (hex ⟨r, hrG, hr₁⟩)
        · refine ⟨r, hrG, ?_⟩; rw [Forces_iff, BVSet.bvVal_imp]
          rw [Forces_iff, BVSet.bvVal_not] at hr₁
          exact hr₁.trans (by rw [himp_eq]; exact le_sup_right)
    · obtain ⟨q, hqG, hqr, hqp⟩ := G.directed r hrG p hpG
      exact ⟨q, hqG, (forces_imp_iff_forall_le.mp hr) q hqr (hp.mono_cond hqp)⟩
  | @all k ψ ih =>
    intro xs hmem hxs; rw [BoundedFormula.realize_all]
    have hmem_snoc : ∀ u ∈ N, ∀ i, Fin.snoc (α := fun _ ↦ PName P) xs u i ∈ N := fun u hu ↦
      Fin.lastCases (motive := fun i ↦ Fin.snoc (α := fun _ ↦ PName P) xs u i ∈ N)
        (by simpa [Fin.snoc_last] using hu) (fun j ↦ by simpa [Fin.snoc_castSucc] using hxs j)
    have hforall : (∀ a : evalClass G N, ψ.Realize Empty.elim
        (Fin.snoc (fun i ↦ ⟨evalPName G (xs i), mem_evalPName_evalClass (hxs i)⟩) a)) ↔
        ∀ u ∈ N, ∃ p ∈ G, Forces p ψ Empty.elim (Fin.snoc xs u) := by
      refine ⟨fun ha u huN ↦ ?_, fun huN ⟨z, hz⟩ ↦ ?_⟩
      · have hsnoc := ha ⟨evalPName G u, mem_evalPName_evalClass huN⟩
        rw [snoc_evalClass_eq hxs huN (hmem_snoc u huN)] at hsnoc
        exact (ih (Fin.snoc xs u) (hall hmem u huN) (hmem_snoc u huN)).mp hsnoc
      · rw [mem_evalClass_iff] at hz; obtain ⟨u, huN', rfl⟩ := hz
        rw [snoc_evalClass_eq hxs huN' (hmem_snoc u huN')]
        exact (ih (Fin.snoc xs u) (hall hmem u huN') (hmem_snoc u huN')).mpr (huN u huN')
    rw [hforall]; refine ⟨fun hinst ↦ ?_, fun ⟨p, hpG, hp⟩ u _ ↦ ⟨p, hpG, forces_all_iff.mp hp u⟩⟩
    obtain ⟨q, hqwit, hqG⟩ := hG _ (mem_truthDenseFamily_forallWit hmem)
    rcases mem_forallWitnessSet_iff.mp hqwit with hq_all | ⟨u, huN, hq_not⟩
    · exact ⟨q, hqG, hq_all⟩
    · obtain ⟨p, hpG, hp⟩ := hinst u huN
      exact False.elim (forces_not_forces_false hpG hqG hp hq_not)

/-- **Rasiowa–Sikorski Existence Corollary for the Truth Lemma**: for any countable `.elem`-closed
name set `N` and countable subformula-and-`N`-instantiation-closed family `ℱ` such that every
universal formula in `ℱ` has dense `forallWitnessSet N ψ xs`, every condition `p : P` extends
to a filter `G : Order.PFilter P` satisfying the Truth Lemma on `(N, ℱ)`. -/
theorem exists_generic_pfilter_truth_lemma {N : Set (PName P)}
    {ℱ : Set (Σ n : ℕ, Language.set.BoundedFormula Empty n × (Fin n → PName P))}
    (hN_cnt : N.Countable) (hℱ_cnt : ℱ.Countable)
    (hN : ∀ ⦃x : PName P⦄, x ∈ N → ∀ i : x.dom, x.elem i ∈ N)
    (himp : ∀ ⦃n : ℕ⦄ ⦃φ₁ φ₂ : Language.set.BoundedFormula Empty n⦄ ⦃xs : Fin n → PName P⦄,
      ⟨n, φ₁.imp φ₂, xs⟩ ∈ ℱ → ⟨n, φ₁, xs⟩ ∈ ℱ ∧ ⟨n, φ₂, xs⟩ ∈ ℱ)
    (hall : ∀ ⦃n : ℕ⦄ ⦃ψ : Language.set.BoundedFormula Empty (n + 1)⦄ ⦃xs : Fin n → PName P⦄,
      ⟨n, ψ.all, xs⟩ ∈ ℱ → ∀ u ∈ N, ⟨n + 1, ψ, Fin.snoc xs u⟩ ∈ ℱ)
    (hfor : ∀ ⦃n : ℕ⦄ ⦃ψ : Language.set.BoundedFormula Empty (n + 1)⦄ ⦃xs : Fin n → PName P⦄,
      ⟨n, ψ.all, xs⟩ ∈ ℱ → IsDense (forallWitnessSet N ψ xs)) (p : P) :
    ∃ G : Order.PFilter P, p ∈ G ∧ G.IsGeneric (truthDenseFamily N ℱ) ∧
      ∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty n) (xs : Fin n → PName P),
        ⟨n, φ, xs⟩ ∈ ℱ → (hxs : ∀ i, xs i ∈ N) →
          (φ.Realize (M := (evalClass G N : ZFClass.{u})) Empty.elim
              (fun i ↦ ⟨evalPName G (xs i), mem_evalPName_evalClass (hxs i)⟩) ↔
            ∃ q ∈ G, Forces q φ Empty.elim xs) := by
  have hd : ∀ D ∈ truthDenseFamily N ℱ, IsDense D := by
    intro D hD; rw [truthDenseFamily_def] at hD
    rcases hD with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
      ⟨_, _, _, hmem, rfl⟩)
    · exact isDense_decisionSet _ _ _
    · exact isDense_memWitnessSet _ _
    · exact isDense_eqWitnessSet _ _
    · exact isDense_decisionSet _ _ _
    · exact hfor hmem
  obtain ⟨G, hpG, hG⟩ := exists_generic_pfilter (truthDenseFamily N ℱ)
    (countable_truthDenseFamily hN_cnt hℱ_cnt) hd p
  exact ⟨G, hpG, hG, fun φ xs hmem hxs ↦ truth_lemma hN himp hall hG φ xs hmem hxs⟩

end TruthLemma

end GenericEvaluationAndTruth

/-! ### Non-degenerate witness: generic Cohen real names over `CohenPoset I` -/

section CohenRealWitness

private noncomputable def zfNat (n : ℕ) : ZFSet.{u} := ((n : ℕ) : Ordinal.{u}).toZFSet

private lemma zfNat_mem_omega (n : ℕ) : zfNat.{u} n ∈ ZFSet.omega.{u} := by
  rw [zfNat, ZFSet.omega_eq_toZFSet_omega0, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.natCast_lt_omega0 n

private lemma zfNat_inj {n m : ℕ} (h : zfNat.{u} n = zfNat.{u} m) : n = m :=
  Nat.cast_injective (Ordinal.toZFSet_injective h)

/-- Canonical `CohenPoset I`-name for the `i`-th generic Cohen real as a subset of `ω`, pairing
each check name `ň` with the single-point condition `{(i, n) ↦ true}`. -/
noncomputable def cohenRealName {I : Type u} (i : I) : PName (CohenPoset I) :=
  PName.mk (ULift.{u} ℕ) (fun n ↦ PName.checkPName ((n.down : Ordinal.{u}).toZFSet))
    (fun n ↦ AddPoset.single Cardinal.one_lt_aleph0 (i, n.down) true)

theorem cohenRealName_def {I : Type u} (i : I) :
    cohenRealName i = PName.mk (ULift.{u} ℕ)
      (fun n ↦ PName.checkPName ((n.down : Ordinal.{u}).toZFSet))
      (fun n ↦ AddPoset.single Cardinal.one_lt_aleph0 (i, n.down) true) := by rfl

/-- Along any filter `G` meeting `cohenTotalitySet i n` for all `n`, `evalPName G (cohenRealName i)`
equals `{ň ∈ ω | cohenReal G htot i n = true}`. -/
theorem evalPName_cohenRealName_eq {I : Type u} (G : Order.PFilter (CohenPoset I))
    (htot : ∀ (j : I) (n : ℕ), (cohenTotalitySet j n ∩ (G : Set (CohenPoset I))).Nonempty)
    (i : I) :
    evalPName G (cohenRealName i) = ZFSet.omega.sep fun z ↦
      ∃ n : ℕ, z = ((n : ℕ) : Ordinal.{u}).toZFSet ∧ cohenReal G htot i n = true := by
  ext z; rw [cohenRealName_def, mem_evalPName_iff]
  simp only [PName.dom_mk, PName.elem_mk, PName.cond_mk, ZFSet.mem_sep]
  refine ⟨fun ⟨⟨n⟩, hnG, hzn⟩ ↦ ?_, fun ⟨_, n, hzn, hc⟩ ↦ ?_⟩
  · rw [evalPName_checkPName] at hzn
    have hdom := AddPoset.mem_dom_single_self Cardinal.one_lt_aleph0 (i, n) true
    have hval := cohenReal_eq_fn G htot hnG hdom; rw [AddPoset.fn_single_self] at hval
    exact ⟨hzn ▸ zfNat_mem_omega n, n, hzn, hval⟩
  · obtain ⟨p, hpdom, hpG⟩ := htot i n
    have hfn : p.toPFun.fn (i, n) hpdom = true := (cohenReal_eq_fn G htot hpG hpdom).symm.trans hc
    refine ⟨⟨n⟩, G.mem_of_le ((AddPoset.le_single_iff Cardinal.one_lt_aleph0).mpr
      ((Part.get_eq_iff_mem hpdom).mp hfn)) hpG, by rw [evalPName_checkPName]; exact hzn⟩

private lemma exists_nat_not_mem_dom_snd {I : Type u} (q : CohenPoset I) :
    ∃ n : ℕ, ∀ i : I, (i, n) ∉ q.toPFun.Dom := by
  have hfin := Cardinal.lt_aleph0_iff_set_finite.mp q.card_dom_lt
  have hlt : #(Prod.snd '' q.toPFun.Dom) < #(ℕ) :=
    (Cardinal.lt_aleph0_iff_set_finite.mpr (hfin.image Prod.snd)).trans_eq
      (Cardinal.mk_denumerable ℕ).symm
  obtain ⟨n, hn⟩ := Cardinal.compl_nonempty_of_mk_lt_mk hlt
  exact ⟨n, fun i h ↦ hn ⟨(i, n), h, rfl⟩⟩

private lemma toRegularOpen_le_bvMem_cohenRealName {I : Type u} {r : CohenPoset I} {i : I}
    {n : ℕ} (hr : r ≤ AddPoset.single Cardinal.one_lt_aleph0 (i, n) true) :
    toRegularOpen r ≤ BVSet.bvMem (BVSet.checkZF (zfNat.{u} n)) (cohenRealName i).toBVSet := by
  rw [cohenRealName_def, PName.toBVSet_mk, BVSet.bvMem_mk]
  refine le_iSup_of_le ⟨n⟩ (le_inf (toRegularOpen.monotone hr) ?_)
  dsimp only [zfNat]; rw [BVSet.bvEq_symm]
  exact le_top.trans
    (PName.bvEq_toBVSet_checkPName (P := CohenPoset I) ((n : Ordinal.{u}).toZFSet)).ge

private lemma eq_of_toRegularOpen_le_bvMem_cohenRealName_false {I : Type u}
    {r : CohenPoset I} {i : I} {n : ℕ} (hnr : (i, n) ∈ r.toPFun.Dom)
    (hfn : r.toPFun.fn (i, n) hnr = false) (hle : toRegularOpen r ≤
      BVSet.bvMem (BVSet.checkZF (zfNat.{u} n)) (cohenRealName i).toBVSet) : False := by
  rw [cohenRealName_def, PName.toBVSet_mk, BVSet.bvMem_mk] at hle
  have hne : toRegularOpen r ⊓ ⨆ m : ULift.{u} ℕ,
      toRegularOpen (AddPoset.single Cardinal.one_lt_aleph0 (i, m.down) true) ⊓
        BVSet.bvEq (BVSet.checkZF (zfNat.{u} n))
          (PName.checkPName ((m.down : Ordinal.{u}).toZFSet)).toBVSet ≠ ⊥ := by
    rw [inf_eq_left.mpr hle]; exact toRegularOpen_ne_bot r
  rw [inf_iSup_eq] at hne
  obtain ⟨⟨m⟩, hm⟩ : ∃ m : ULift.{u} ℕ, toRegularOpen r ⊓
      (toRegularOpen (AddPoset.single Cardinal.one_lt_aleph0 (i, m.down) true) ⊓
        BVSet.bvEq (BVSet.checkZF (zfNat.{u} n))
          (PName.checkPName ((m.down : Ordinal.{u}).toZFSet)).toBVSet) ≠ ⊥ := by
    by_contra! hall; exact hne (iSup_eq_bot.mpr hall)
  by_cases hmn : n = m
  · subst hmn
    have hc := toRegularOpen_inf_ne_bot_iff.mp fun hbot ↦
      hm (le_bot_iff.mp ((inf_le_inf_left _ inf_le_left).trans_eq hbot))
    have hsingle := fn_eq_of_compat hc (i, n) hnr
      (AddPoset.mem_dom_single_self Cardinal.one_lt_aleph0 (i, n) true)
    rw [hfn, AddPoset.fn_single_self] at hsingle; exact Bool.false_ne_true hsingle
  · have hbot : BVSet.bvEq (BVSet.checkZF (B := RegularOpenAlgebra (CohenPoset I)) (zfNat.{u} n))
        (PName.checkPName ((m : Ordinal.{u}).toZFSet)).toBVSet = ⊥ := by
      rw [PName.toBVSet_checkPName]; exact BVSet.bvEq_checkZF_of_ne fun h ↦ hmn (zfNat_inj h)
    rw [hbot, inf_bot_eq, inf_bot_eq] at hm; exact hm rfl

/-- The top condition forces `cohenRealName i ≠ PName.checkPName S` for every ground set `S`. -/
theorem forces_cohenRealName_ne_checkPName {I : Type u} (i : I) (S : ZFSet.{u}) :
    Forces (⊤ : CohenPoset I) (((&0 : Language.set.Term _).bdEqual (&1)).not)
      Empty.elim ![cohenRealName i, PName.checkPName S] := by
  rw [forces_not_iff]; intro q _ hq
  rw [forces_bdEqual_iff, PName.toBVSet_checkPName] at hq
  obtain ⟨n, hn⟩ := exists_nat_not_mem_dom_snd q
  by_cases hnS : zfNat.{u} n ∈ S
  · let r := q.extend le_rfl (i, n) false; have hrq : r ≤ q := q.extend_le le_rfl (i, n) false
    have h1 : BVSet.bvEq (BVSet.checkZF (B := RegularOpenAlgebra (CohenPoset I)) S)
        (cohenRealName i).toBVSet ⊓ BVSet.bvMem (BVSet.checkZF (zfNat.{u} n))
          (BVSet.checkZF S) ≤ BVSet.bvMem (BVSet.checkZF (zfNat.{u} n))
            (cohenRealName i).toBVSet := BVSet.bvMem_congr_right _ _ _
    rw [BVSet.bvEq_symm (BVSet.checkZF S), BVSet.bvMem_checkZF_of_mem hnS, inf_top_eq] at h1
    have hnr := q.mem_dom_extend_self le_rfl (i, n) false
    exact eq_of_toRegularOpen_le_bvMem_cohenRealName_false hnr
      (q.fn_extend_self le_rfl (hn i) false hnr) (((toRegularOpen.monotone hrq).trans hq).trans h1)
  · let r := q.extend le_rfl (i, n) true; have hrq : r ≤ q := q.extend_le le_rfl (i, n) true
    have hnr := q.mem_dom_extend_self le_rfl (i, n) true
    have hrs : r ≤ AddPoset.single Cardinal.one_lt_aleph0 (i, n) true :=
      (AddPoset.le_single_iff Cardinal.one_lt_aleph0).mpr
        ((Part.get_eq_iff_mem hnr).mp (q.fn_extend_self le_rfl (hn i) true hnr))
    have hmem_r := (le_inf ((toRegularOpen.monotone hrq).trans hq)
      (toRegularOpen_le_bvMem_cohenRealName hrs)).trans (BVSet.bvMem_congr_right _ _ _)
    rw [BVSet.bvMem_checkZF_of_not_mem hnS] at hmem_r
    exact toRegularOpen_ne_bot r (le_bot_iff.mp hmem_r)

/-- Distinct indices `i ≠ j` in `I` yield forced-distinct generic Cohen real names:
`⊤ ⊩ cohenRealName i ≠ cohenRealName j`. -/
theorem forces_cohenRealName_ne_of_ne {I : Type u} {i j : I} (hij : i ≠ j) :
    Forces (⊤ : CohenPoset I) (((&0 : Language.set.Term _).bdEqual (&1)).not)
      Empty.elim ![cohenRealName i, cohenRealName j] := by
  rw [forces_not_iff]; intro q _ hq; rw [forces_bdEqual_iff] at hq
  obtain ⟨n, hn⟩ := exists_nat_not_mem_dom_snd q; let q₁ := q.extend le_rfl (i, n) true
  have hnj : (j, n) ∉ q₁.toPFun.Dom := by
    rw [AddPoset.dom_extend]; rintro (heq | hmem)
    · exact hij (Prod.mk.inj heq).1.symm
    · exact hn j hmem
  let r := q₁.extend le_rfl (j, n) false
  have hrq : r ≤ q := (q₁.extend_le le_rfl (j, n) false).trans (q.extend_le le_rfl (i, n) true)
  have hni₁ := q.mem_dom_extend_self le_rfl (i, n) true
  have hrs : r ≤ AddPoset.single Cardinal.one_lt_aleph0 (i, n) true :=
    (q₁.extend_le le_rfl (j, n) false).trans ((AddPoset.le_single_iff _).mpr
      ((Part.get_eq_iff_mem hni₁).mp (q.fn_extend_self le_rfl (hn i) true hni₁)))
  have hmem_j := (le_inf ((toRegularOpen.monotone hrq).trans hq)
    (toRegularOpen_le_bvMem_cohenRealName hrs)).trans (BVSet.bvMem_congr_right _ _ _)
  have hnr := q₁.mem_dom_extend_self le_rfl (j, n) false
  exact eq_of_toRegularOpen_le_bvMem_cohenRealName_false hnr
    (q₁.fn_extend_self le_rfl hnj false hnr) hmem_j

/-- Dense avoidance set forcing the `i`-th generic Cohen real to disagree with a fixed binary
sequence `f : ℕ → Bool`. -/
def cohenAvoidSet {I : Type u} (i : I) (f : ℕ → Bool) : Set (CohenPoset I) :=
  {p | ∃ n : ℕ, ∃ hn : (i, n) ∈ p.toPFun.Dom, p.toPFun.fn (i, n) hn ≠ f n}

theorem cohenAvoidSet_def {I : Type u} (i : I) (f : ℕ → Bool) : cohenAvoidSet i f =
    {p : CohenPoset I | ∃ n : ℕ, ∃ hn : (i, n) ∈ p.toPFun.Dom, p.toPFun.fn (i, n) hn ≠ f n} :=
  by rfl

@[simp, grind =] theorem mem_cohenAvoidSet_iff {I : Type u} {i : I} {f : ℕ → Bool}
    {p : CohenPoset I} : p ∈ cohenAvoidSet i f ↔
      ∃ n : ℕ, ∃ hn : (i, n) ∈ p.toPFun.Dom, p.toPFun.fn (i, n) hn ≠ f n := Iff.rfl

theorem isLowerSet_cohenAvoidSet {I : Type u} (i : I) (f : ℕ → Bool) :
    IsLowerSet (cohenAvoidSet i f) := by
  rintro p q hqp ⟨n, hn, hne⟩; have hn' := AddPoset.dom_subset_of_le hqp hn
  exact ⟨n, hn', fun h ↦ hne ((AddPoset.fn_eq_of_le hqp hn hn').symm.trans h)⟩

theorem isDense_cohenAvoidSet {I : Type u} (i : I) (f : ℕ → Bool) :
    IsDense (cohenAvoidSet i f) := by
  rw [isDense_iff]; intro p; obtain ⟨n, hn⟩ := exists_nat_not_mem_dom_snd p
  have hnq := p.mem_dom_extend_self le_rfl (i, n) (!(f n))
  refine ⟨p.extend le_rfl (i, n) (!(f n)), p.extend_le le_rfl (i, n) (!(f n)), n, hnq, ?_⟩
  rw [p.fn_extend_self le_rfl (hn i) (!(f n)) hnq]; cases f n <;> decide

/-- **Generic Cohen Real Existence Witness**: for any countable family `ℱ : Set (ℕ → Bool)` of
binary sequences, there exists an order filter `G : Order.PFilter (CohenPoset PUnit.{u + 1})`
meeting every totality set whose induced Cohen real `cohenReal G htot PUnit.unit` avoids every
`f ∈ ℱ` (and whose evaluated name `evalPName G (cohenRealName PUnit.unit)` avoids every
corresponding subset of `ω`). -/
theorem exists_generic_cohenReal (ℱ : Set (ℕ → Bool)) (hℱ : ℱ.Countable) :
    ∃ (G : Order.PFilter (CohenPoset PUnit.{u + 1}))
      (htot : ∀ (j : PUnit.{u + 1}) (n : ℕ),
        (cohenTotalitySet j n ∩ (G : Set (CohenPoset PUnit.{u + 1}))).Nonempty),
      ∀ f ∈ ℱ, cohenReal G htot PUnit.unit ≠ f ∧ evalPName G (cohenRealName PUnit.unit) ≠
        ZFSet.omega.sep fun z ↦ ∃ n : ℕ, z = ((n : ℕ) : Ordinal.{u}).toZFSet ∧ f n = true := by
  let 𝒟 : Set (Set (CohenPoset PUnit.{u + 1})) :=
    Set.range (cohenTotalitySet PUnit.unit) ∪ cohenAvoidSet PUnit.unit '' ℱ
  have hd : ∀ D ∈ 𝒟, IsDense D := by
    rintro D (⟨n, rfl⟩ | ⟨f, _, rfl⟩)
    · exact isDense_cohenTotalitySet PUnit.unit n
    · exact isDense_cohenAvoidSet PUnit.unit f
  obtain ⟨G, _, hG⟩ := exists_generic_pfilter 𝒟 ((Set.countable_range _).union (hℱ.image _)) hd ⊤
  have htot : ∀ (j : PUnit.{u + 1}) (n : ℕ),
      (cohenTotalitySet j n ∩ (G : Set (CohenPoset PUnit.{u + 1}))).Nonempty := by
    rintro ⟨⟩ n; exact hG (cohenTotalitySet PUnit.unit n) (Or.inl ⟨n, rfl⟩)
  refine ⟨G, htot, fun f hf ↦ ?_⟩
  obtain ⟨p, ⟨n, hn, hne⟩, hpG⟩ := hG (cohenAvoidSet PUnit.unit f) (Or.inr ⟨f, hf, rfl⟩)
  have hc : cohenReal G htot PUnit.unit n ≠ f n := (cohenReal_eq_fn G htot hpG hn).trans_ne hne
  refine ⟨fun heq ↦ hc (congrFun heq n), fun heq ↦ ?_⟩
  have heval := evalPName_cohenRealName_eq G htot PUnit.unit
  rw [heq, ZFSet.ext_iff] at heval; have hiff := heval (zfNat.{u} n)
  simp only [ZFSet.mem_sep, zfNat_mem_omega, true_and] at hiff
  have hk : ∀ g : ℕ → Bool,
      (∃ m : ℕ, zfNat.{u} n = ((m : ℕ) : Ordinal.{u}).toZFSet ∧ g m = true) ↔ g n = true :=
    fun g ↦ ⟨fun ⟨m, hm, hg⟩ ↦ by cases zfNat_inj hm; exact hg, fun hg ↦ ⟨n, rfl, hg⟩⟩
  rw [hk _, hk _] at hiff
  cases hf1 : f n <;> cases hc2 : cohenReal G htot PUnit.unit n <;> simp_all

end CohenRealWitness

end Forcing
