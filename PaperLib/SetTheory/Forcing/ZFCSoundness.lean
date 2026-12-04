module

public import PaperLib.SetTheory.Forcing.BooleanSemantics

/-!
# standard Lean axioms and Soundness in the Boolean-Valued Universe $V^{(B)}$

We formalize the first-order standard Lean axioms and schemas in $\mathcal{L}_{\in}$
(`FirstOrder.Language.set`), prove Boolean-valued soundness of every standard Lean axioms in
$V^{(B)}$
(`Forcing.BVSet`) using standard Lean axioms, and certify the de Bruijn encodings by proving
satisfaction of every axiom in `ZFSet.{u}`.

## Main declarations

- `Forcing.axExtensionality`, `Forcing.axEmpty`, `Forcing.axPairing`, `Forcing.axUnion`,
  `Forcing.axPowerset`, `Forcing.axInfinity`, `Forcing.axFoundation`, `Forcing.axSeparation`,
  `Forcing.axReplacement`, `Forcing.axChoice`, `Forcing.zfcAxioms`, `Forcing.mem_zfcAxioms_iff`:
  standard Lean axioms, schemas, and membership characterization.
- `Forcing.bvTruth_eq_top_of_mem_zfcAxioms`, `Forcing.BVSet.bvVal_zfcAxiom_eq_top`,
  `Forcing.realize_zfcAxioms_zfSet`: ZFC soundness in $V^{(B)}$ and `ZFSet` realization check.
-/

public section

universe u

namespace Forcing

open FirstOrder FirstOrder.Language

/-! ### Canonical standard Lean axioms in $\mathcal{L}_{\in}$ -/

section ZFCAxioms

/-- Axiom of Extensionality:
$\forall x\, \forall y\, ((\forall z,\, z \in x \leftrightarrow z \in y) \to x = y)$. -/
@[expose] def axExtensionality : SetSentence :=
  (((((&2 : Language.set.Term (Empty ⊕ Fin 3)).bdMem (&0)).iff
    ((&2 : Language.set.Term (Empty ⊕ Fin 3)).bdMem (&1))).all).imp
      ((&0 : Language.set.Term (Empty ⊕ Fin 2)).bdEqual (&1))).all.all

/-- Axiom of the Empty Set: $\exists e\, \forall z,\, \neg(z \in e)$. -/
@[expose] def axEmpty : SetSentence :=
  ((((&1 : Language.set.Term (Empty ⊕ Fin 2)).bdMem (&0)).not).all).ex

/-- Axiom of Pairing:
$\forall x\, \forall y\, \exists p\, \forall z,\, (z \in p \leftrightarrow (z = x \lor z = y))$. -/
@[expose] def axPairing : SetSentence :=
  (((((&3 : Language.set.Term (Empty ⊕ Fin 4)).bdMem (&2)).iff
    (((&3 : Language.set.Term (Empty ⊕ Fin 4)).bdEqual (&0)) ⊔
      ((&3 : Language.set.Term (Empty ⊕ Fin 4)).bdEqual (&1)))).all).ex).all.all

/-- Axiom of Union:
$\forall x\, \exists u\, \forall z,\, (z \in u \leftrightarrow \exists y \in x,\, z \in y)$. -/
@[expose] def axUnion : SetSentence :=
  (((((&2 : Language.set.Term (Empty ⊕ Fin 3)).bdMem (&1)).iff
    (BoundedFormula.bdEx (&0) ((&2 : Language.set.Term (Empty ⊕ Fin 4)).bdMem (&3)))).all).ex).all

/-- Axiom of Powerset:
$\forall x\, \exists p\, \forall y,\, (y \in p \leftrightarrow \forall z \in y,\, z \in x)$. -/
@[expose] def axPowerset : SetSentence :=
  (((((&2 : Language.set.Term (Empty ⊕ Fin 3)).bdMem (&1)).iff
    (BoundedFormula.bdAll (&2) ((&3 : Language.set.Term (Empty ⊕ Fin 4)).bdMem (&0)))).all).ex).all

/-- Axiom of Infinity: existence of an inductive set containing $\emptyset$ and closed under
$x \mapsto x \cup \{x\}$. -/
@[expose] def axInfinity : SetSentence :=
  ((BoundedFormula.bdEx (&0) ((((&2 : Language.set.Term (Empty ⊕ Fin 3)).bdMem (&1)).not).all)) ⊓
    (BoundedFormula.bdAll (&0) (BoundedFormula.bdEx (&0)
      (((((&3 : Language.set.Term (Empty ⊕ Fin 4)).bdMem (&2)).iff
        (((&3 : Language.set.Term (Empty ⊕ Fin 4)).bdMem (&1)) ⊔
          ((&3 : Language.set.Term (Empty ⊕ Fin 4)).bdEqual (&1)))).all))))).ex

/-- Axiom of Foundation (Regularity):
$\forall x\, ((\exists y,\, y \in x) \to \exists y \in x,\, \forall z \in y,\, z \notin x)$. -/
@[expose] def axFoundation : SetSentence :=
  ((((&1 : Language.set.Term (Empty ⊕ Fin 2)).bdMem (&0)).ex).imp
    (BoundedFormula.bdEx (&0) (BoundedFormula.bdAll (&1)
      (((&2 : Language.set.Term (Empty ⊕ Fin 3)).bdMem (&0)).not)))).all

/-- Axiom schema of Separation for a formula `φ` with `n` free parameter variables and `1`
separated element variable. -/
@[expose] def axSeparation {n : ℕ} (φ : Language.set.BoundedFormula Empty (n + 1)) :
    SetSentence :=
  let x : Language.set.Term (Empty ⊕ Fin (n + 3)) := &(Fin.castSucc (Fin.castSucc (Fin.last n)))
  let y : Language.set.Term (Empty ⊕ Fin (n + 3)) := &(Fin.castSucc (Fin.last (n + 1)))
  let z : Language.set.Term (Empty ⊕ Fin (n + 3)) := &(Fin.last (n + 2))
  (((z.bdMem y).iff ((z.bdMem x) ⊓ φ.liftAt 2 n)).all.ex.all).alls

/-- Axiom schema of Replacement for a formula `φ` with `n` free parameter variables, input
variable at index `n`, and output variable at index `n + 1`. -/
@[expose] def axReplacement {n : ℕ} (φ : Language.set.BoundedFormula Empty (n + 2)) :
    SetSentence :=
  let x1 : Language.set.Term (Empty ⊕ Fin (n + 1)) := &(Fin.last n)
  let x2 : Language.set.Term (Empty ⊕ Fin (n + 2)) := &(Fin.castSucc (Fin.last n))
  let v4 : Language.set.Term (Empty ⊕ Fin (n + 4)) := &(Fin.castSucc (Fin.last (n + 2)))
  let w4 : Language.set.Term (Empty ⊕ Fin (n + 4)) := &(Fin.last (n + 3))
  let r3 : Language.set.Term (Empty ⊕ Fin (n + 3)) := &(Fin.castSucc (Fin.last (n + 1)))
  let r4 : Language.set.Term (Empty ⊕ Fin (n + 4)) :=
    &(Fin.castSucc (Fin.castSucc (Fin.last (n + 1))))
  let v3 : Language.set.Term (Empty ⊕ Fin (n + 3)) := &(Fin.last (n + 2))
  let x3 : Language.set.Term (Empty ⊕ Fin (n + 3)) := &(Fin.castSucc (Fin.castSucc (Fin.last n)))
  let hyp := BoundedFormula.bdAll x1 ((((((φ.liftAt 1 n).liftAt 1 (n + 3)) ⊓
    ((φ.liftAt 1 n).liftAt 1 (n + 2))).imp (v4.bdEqual w4)).all).all)
  let fwd := BoundedFormula.bdAll x2 (((φ.liftAt 2 n).imp (w4.bdMem r4)).all)
  let bwd := ((v3.bdMem r3).imp (BoundedFormula.bdEx x3
    ((((&(Fin.last (n + 4))).bdEqual (v3.liftAt 2 (n + 3))) ⊓ φ.liftAt 3 n).ex))).all
  ((hyp.imp (fwd ⊓ bwd).ex).all).alls

/-- First-order formula expressing that `s = {a}`. -/
@[expose] def isSingFormula {k : ℕ} (a s : Language.set.Term (Empty ⊕ Fin k)) :
    Language.set.BoundedFormula Empty k :=
  (((&(Fin.last k)).bdMem (s.liftAt 1 k)).iff ((&(Fin.last k)).bdEqual (a.liftAt 1 k))).all

/-- First-order formula expressing that `p = {a, b}`. -/
@[expose] def isPairFormula {k : ℕ} (a b p : Language.set.Term (Empty ⊕ Fin k)) :
    Language.set.BoundedFormula Empty k :=
  (((&(Fin.last k)).bdMem (p.liftAt 1 k)).iff
    (((&(Fin.last k)).bdEqual (a.liftAt 1 k)) ⊔ ((&(Fin.last k)).bdEqual (b.liftAt 1 k)))).all

/-- First-order formula expressing that `p` is the Kuratowski ordered pair `{{a}, {a, b}}`. -/
@[expose] def isOPairFormula {k : ℕ} (a b p : Language.set.Term (Empty ⊕ Fin k)) :
    Language.set.BoundedFormula Empty k :=
  let a1 := a.liftAt 1 k; let b1 := b.liftAt 1 k; let p1 := p.liftAt 1 k
  let s1 : Language.set.Term (Empty ⊕ Fin (k + 1)) := &(Fin.last k)
  let s2 : Language.set.Term (Empty ⊕ Fin (k + 2)) := &(Fin.last (k + 1))
  (isSingFormula a1 s1 ⊓ (isPairFormula (a1.liftAt 1 (k + 1)) (b1.liftAt 1 (k + 1)) s2 ⊓
    isPairFormula (s1.liftAt 1 (k + 1)) s2 (p1.liftAt 1 (k + 1))).ex).ex

/-- Axiom of Choice: every family of nonempty sets admits a single-valued choice function of
Kuratowski ordered pairs. -/
@[expose] def axChoice : SetSentence :=
  let hyp := BoundedFormula.bdAll (&0 : Language.set.Term (Empty ⊕ Fin 1))
    (((&2 : Language.set.Term (Empty ⊕ Fin 3)).bdMem (&1)).ex)
  let domCond := BoundedFormula.bdAll (&0 : Language.set.Term (Empty ⊕ Fin 2))
    (BoundedFormula.bdEx (&2) (BoundedFormula.bdEx (&1) (isOPairFormula (&2) (&3) (&4))))
  let funcCond := BoundedFormula.bdAll (&1 : Language.set.Term (Empty ⊕ Fin 2))
    (BoundedFormula.bdEx (&0) (BoundedFormula.bdEx (&3) (isOPairFormula (&3) (&4) (&2) ⊓
      (((BoundedFormula.bdEx (&1) (isOPairFormula (&3) (&5) (&6))).imp
        ((&5 : Language.set.Term (Empty ⊕ Fin 6)).bdEqual (&4))).all))))
  (hyp.imp (domCond ⊓ funcCond).ex).all

/-- The full set of Zermelo–Fraenkel axioms with Choice in $\mathcal{L}_{\in}$, including all
instances of the Separation and Replacement schemas. -/
@[expose] def zfcAxioms : Set SetSentence :=
  {axExtensionality, axEmpty, axPairing, axUnion, axPowerset, axInfinity, axFoundation,
    axChoice} ∪
    Set.range (fun p : Σ n : ℕ, Language.set.BoundedFormula Empty (n + 1) ↦ axSeparation p.2) ∪
    Set.range (fun p : Σ n : ℕ, Language.set.BoundedFormula Empty (n + 2) ↦ axReplacement p.2)

/-- Membership characterization for `Forcing.zfcAxioms`. -/
@[simp, grind =] theorem mem_zfcAxioms_iff {φ : SetSentence} :
    φ ∈ zfcAxioms ↔ φ = axExtensionality ∨ φ = axEmpty ∨ φ = axPairing ∨ φ = axUnion ∨
      φ = axPowerset ∨ φ = axInfinity ∨ φ = axFoundation ∨ φ = axChoice ∨
      (∃ (n : ℕ) (ψ : Language.set.BoundedFormula Empty (n + 1)), φ = axSeparation ψ) ∨
      (∃ (n : ℕ) (ψ : Language.set.BoundedFormula Empty (n + 2)), φ = axReplacement ψ) := by
  simp only [zfcAxioms, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
    Sigma.exists]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (h | ⟨n, ψ, rfl⟩) | ⟨n, ψ, rfl⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨n, ψ, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨n, ψ, rfl⟩))))))))
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨n, ψ, rfl⟩ | ⟨n, ψ, rfl⟩
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    · exact Or.inl (Or.inr ⟨n, ψ, rfl⟩)
    · exact Or.inr ⟨n, ψ, rfl⟩

end ZFCAxioms

/-! ### Soundness of all standard Lean axioms in $V^{(B)}$ and sanity check in `ZFSet` -/

section ZFCSoundness

private lemma snoc_of_lt {T : Type*} {n : ℕ} (ps : Fin n → T) (x : T) (i : Fin (n + 1))
    (h : (i : ℕ) < n) : Fin.snoc (α := fun _ ↦ T) ps x i = ps ⟨i, h⟩ :=
  Fin.lastCases (fun h ↦ absurd h (Nat.lt_irrefl n))
    (fun j _ ↦ @Fin.snoc_castSucc n (fun _ ↦ T) x ps j) i h

private lemma snoc_of_eq {T : Type*} {n : ℕ} (ps : Fin n → T) (x : T) (i : Fin (n + 1))
    (h : (i : ℕ) = n) : Fin.snoc (α := fun _ ↦ T) ps x i = x :=
  Fin.lastCases (fun _ ↦ @Fin.snoc_last n (fun _ ↦ T) x ps)
    (fun j h ↦ absurd h (Nat.ne_of_lt j.is_lt)) i h

private lemma ite_castAdd {k m : ℕ} (n : ℕ) {i : Fin k} (h : (i : ℕ) < n) :
    (if (i : ℕ) < n then Fin.castAdd m i else i.addNat m) = Fin.castAdd m i :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_addNat {k m : ℕ} (n : ℕ) {i : Fin k} (h : ¬ (i : ℕ) < n) :
    (if (i : ℕ) < n then Fin.castAdd m i else i.addNat m) = i.addNat m :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma snoc3_lift2 {T : Type*} {n : ℕ} (ps : Fin n → T) (x r z : T) :
    (Fin.snoc (Fin.snoc (Fin.snoc ps x) r) z ∘
      fun i : Fin (n + 1) ↦ if (i : ℕ) < n then Fin.castAdd 2 i else i.addNat 2) =
      Fin.snoc ps z := by
  ext i; dsimp only [Function.comp_apply]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.is_lt) with h | h
  · rw [ite_castAdd n h, snoc_of_lt _ _ _ (by simp), snoc_of_lt _ _ _ (by simp; omega),
      snoc_of_lt _ _ _ (by simp; omega), snoc_of_lt _ _ _ h]; rfl
  · rw [ite_addNat n (by omega), snoc_of_eq _ _ _ (by simp; omega), snoc_of_eq _ _ _ h]

private lemma snoc4_lift11_left {T : Type*} {n : ℕ} (ps : Fin n → T) (x u v w : T) :
    ((Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) u) v) w ∘
      fun i : Fin (n + 3) ↦ if (i : ℕ) < n + 3 then Fin.castAdd 1 i else i.addNat 1) ∘
      fun i : Fin (n + 2) ↦ if (i : ℕ) < n then Fin.castAdd 1 i else i.addNat 1) =
      Fin.snoc (Fin.snoc ps u) v := by
  ext i; dsimp only [Function.comp_apply]; rw [ite_castAdd (n + 3) (Fin.is_lt _)]
  rcases (by omega : (i : ℕ) < n ∨ (i : ℕ) = n ∨ (i : ℕ) = n + 1) with h | h | h
  · rw [ite_castAdd n h, snoc_of_lt _ _ _ (by simp), snoc_of_lt _ _ _ (by simp; omega),
      snoc_of_lt _ _ _ (by simp; omega), snoc_of_lt _ _ _ (by simp; omega),
      snoc_of_lt _ _ _ (by omega), snoc_of_lt _ _ _ h]; rfl
  · rw [ite_addNat n (by omega), snoc_of_lt _ _ _ (by simp; omega),
      snoc_of_lt _ _ _ (by simp; omega), snoc_of_eq _ _ _ (by simp; omega),
      snoc_of_lt _ _ _ (by omega), snoc_of_eq _ _ _ h]
  · rw [ite_addNat n (by omega), snoc_of_lt _ _ _ (by simp; omega),
      snoc_of_eq _ _ _ (by simp; omega), snoc_of_eq _ _ _ h]

private lemma snoc4_lift11_right {T : Type*} {n : ℕ} (ps : Fin n → T) (x u v w : T) :
    ((Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) u) v) w ∘
      fun i : Fin (n + 3) ↦ if (i : ℕ) < n + 2 then Fin.castAdd 1 i else i.addNat 1) ∘
      fun i : Fin (n + 2) ↦ if (i : ℕ) < n then Fin.castAdd 1 i else i.addNat 1) =
      Fin.snoc (Fin.snoc ps u) w := by
  ext i; dsimp only [Function.comp_apply]
  rcases (by omega : (i : ℕ) < n ∨ (i : ℕ) = n ∨ (i : ℕ) = n + 1) with h | h | h
  · rw [ite_castAdd n h, ite_castAdd (n + 2) (by simp), snoc_of_lt _ _ _ (by simp),
      snoc_of_lt _ _ _ (by simp; omega), snoc_of_lt _ _ _ (by simp; omega),
      snoc_of_lt _ _ _ (by simp; omega), snoc_of_lt _ _ _ (by omega), snoc_of_lt _ _ _ h]; rfl
  · rw [ite_addNat n (by omega), ite_castAdd (n + 2) (by simp; omega),
      snoc_of_lt _ _ _ (by simp; omega), snoc_of_lt _ _ _ (by simp; omega),
      snoc_of_eq _ _ _ (by simp; omega), snoc_of_lt _ _ _ (by omega), snoc_of_eq _ _ _ h]
  · rw [ite_addNat n (by omega), ite_addNat (n + 2) (by simp; omega),
      snoc_of_eq _ _ _ (by simp; omega), snoc_of_eq _ _ _ h]

private lemma snoc4_lift2 {T : Type*} {n : ℕ} (ps : Fin n → T) (x r u v : T) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) r) u) v ∘
      fun i : Fin (n + 2) ↦ if (i : ℕ) < n then Fin.castAdd 2 i else i.addNat 2) =
      Fin.snoc (Fin.snoc ps u) v := by
  ext i; dsimp only [Function.comp_apply]
  rcases (by omega : (i : ℕ) < n ∨ (i : ℕ) = n ∨ (i : ℕ) = n + 1) with h | h | h
  · rw [ite_castAdd n h, snoc_of_lt _ _ _ (by simp), snoc_of_lt _ _ _ (by simp; omega),
      snoc_of_lt _ _ _ (by simp; omega), snoc_of_lt _ _ _ (by simp; omega),
      snoc_of_lt _ _ _ (by omega), snoc_of_lt _ _ _ h]; rfl
  · rw [ite_addNat n (by omega), snoc_of_lt _ _ _ (by simp; omega),
      snoc_of_eq _ _ _ (by simp; omega), snoc_of_lt _ _ _ (by omega), snoc_of_eq _ _ _ h]
  · rw [ite_addNat n (by omega), snoc_of_eq _ _ _ (by simp; omega), snoc_of_eq _ _ _ h]

private lemma snoc5_lift3 {T : Type*} {n : ℕ} (ps : Fin n → T) (x r v u v' : T) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps x) r) v) u) v' ∘
      fun i : Fin (n + 2) ↦ if (i : ℕ) < n then Fin.castAdd 3 i else i.addNat 3) =
      Fin.snoc (Fin.snoc ps u) v' := by
  ext i; dsimp only [Function.comp_apply]
  rcases (by omega : (i : ℕ) < n ∨ (i : ℕ) = n ∨ (i : ℕ) = n + 1) with h | h | h
  · rw [ite_castAdd n h, snoc_of_lt _ _ _ (by simp; omega), snoc_of_lt _ _ _ (by simp),
      snoc_of_lt _ _ _ (by simp; omega), snoc_of_lt _ _ _ (by simp; omega),
      snoc_of_lt _ _ _ (by simp; omega), snoc_of_lt _ _ _ (by omega), snoc_of_lt _ _ _ h]; rfl
  · rw [ite_addNat n (by omega), snoc_of_lt _ _ _ (by simp; omega),
      snoc_of_eq _ _ _ (by simp; omega), snoc_of_lt _ _ _ (by omega), snoc_of_eq _ _ _ h]
  · rw [ite_addNat n (by omega), snoc_of_eq _ _ _ (by simp; omega), snoc_of_eq _ _ _ h]

private lemma bvVal_isSingFormula {B : Type u} [CompleteBooleanAlgebra B] {k : ℕ}
    (a s : Language.set.Term (Empty ⊕ Fin k)) (xs : Fin k → BVSet.{u, u} B) :
    BVSet.bvVal (isSingFormula a s) Empty.elim xs =
      BVSet.bvEq (BVSet.bvTermVal (Sum.elim Empty.elim xs) s)
        (BVSet.singleton (BVSet.bvTermVal (Sum.elim Empty.elim xs) a)) := by
  simp only [isSingFormula, BVSet.bvVal_all, BVSet.bvVal_iff, BVSet.bvVal_bdMem,
    BVSet.bvVal_bdEqual, Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr, Fin.snoc_last,
    BVSet.bvTermVal_liftAt_one_self]
  rw [BVSet.bvEq_eq_iInf_himp]; exact iInf_congr fun _ ↦ by rw [BVSet.bvMem_singleton]

private lemma bvVal_isPairFormula {B : Type u} [CompleteBooleanAlgebra B] {k : ℕ}
    (a b p : Language.set.Term (Empty ⊕ Fin k)) (xs : Fin k → BVSet.{u, u} B) :
    BVSet.bvVal (isPairFormula a b p) Empty.elim xs =
      BVSet.bvEq (BVSet.bvTermVal (Sum.elim Empty.elim xs) p)
        (BVSet.pair (BVSet.bvTermVal (Sum.elim Empty.elim xs) a)
          (BVSet.bvTermVal (Sum.elim Empty.elim xs) b)) := by
  simp only [isPairFormula, BVSet.bvVal_all, BVSet.bvVal_iff, BVSet.bvVal_bdMem, BVSet.bvVal_sup,
    BVSet.bvVal_bdEqual, Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr, Fin.snoc_last,
    BVSet.bvTermVal_liftAt_one_self]
  rw [BVSet.bvEq_eq_iInf_himp]; exact iInf_congr fun _ ↦ by rw [BVSet.bvMem_pair]

private lemma bvVal_isOPairFormula {B : Type u} [CompleteBooleanAlgebra B] {k : ℕ}
    (a b p : Language.set.Term (Empty ⊕ Fin k)) (xs : Fin k → BVSet.{u, u} B) :
    BVSet.bvVal (isOPairFormula a b p) Empty.elim xs =
      BVSet.bvEq (BVSet.bvTermVal (Sum.elim Empty.elim xs) p)
        (BVSet.bvOPair (BVSet.bvTermVal (Sum.elim Empty.elim xs) a)
          (BVSet.bvTermVal (Sum.elim Empty.elim xs) b)) := by
  let xa := BVSet.bvTermVal (Sum.elim Empty.elim xs) a
  let xb := BVSet.bvTermVal (Sum.elim Empty.elim xs) b
  let xp := BVSet.bvTermVal (Sum.elim Empty.elim xs) p
  simp only [isOPairFormula, BVSet.bvVal_ex, BVSet.bvVal_inf, bvVal_isSingFormula,
    bvVal_isPairFormula, Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr, Fin.snoc_last,
    BVSet.bvTermVal_liftAt_one_self]
  refine le_antisymm (iSup_le fun s1 ↦ ?_) (le_iSup_of_le (BVSet.singleton xa) (le_inf
    (by rw [BVSet.bvEq_refl]; exact le_top) (le_iSup_of_le (BVSet.pair xa xb)
      (le_inf (by rw [BVSet.bvEq_refl]; exact le_top) le_rfl))))
  rw [inf_iSup_eq]; refine iSup_le fun s2 ↦ (le_inf (inf_le_right.trans inf_le_right)
    ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
      (BVSet.bvEq_pair_of_le s1 (BVSet.singleton xa) s2 (BVSet.pair xa xb)))).trans
    (BVSet.bvEq_trans xp (BVSet.pair s1 s2) (BVSet.bvOPair xa xb))

private lemma bvMem_checkZF_insert {B : Type u} [CompleteBooleanAlgebra B]
    (a u : ZFSet.{u}) (z : BVSet.{u, u} B) : BVSet.bvMem z (BVSet.checkZF (insert a u)) =
      BVSet.bvEq z (BVSet.checkZF a) ⊔ BVSet.bvMem z (BVSet.checkZF u) := by
  rw [BVSet.bvMem_checkZF_eq_biSup, BVSet.bvMem_checkZF_eq_biSup]
  refine le_antisymm (iSup₂_le fun w hw ↦ ?_) (sup_le (le_iSup₂_of_le a (ZFSet.mem_insert a u)
    le_rfl) (iSup₂_le fun w hw ↦ le_iSup₂_of_le w (ZFSet.mem_insert_of_mem a hw) le_rfl))
  rcases ZFSet.mem_insert_iff.mp hw with rfl | hwu
  · exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le w hwu le_rfl)

private lemma bvTruth_axExtensionality {B : Type u} [CompleteBooleanAlgebra B] :
    bvTruth (B := B) axExtensionality = ⊤ := by
  simp only [bvTruth_apply, axExtensionality, BVSet.bvVal_all, BVSet.bvVal_imp, BVSet.bvVal_iff,
    BVSet.bvVal_bdMem, BVSet.bvVal_bdEqual, Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr]
  simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
  exact eq_top_iff.mpr (le_iInf fun _ ↦ le_iInf fun _ ↦
    le_himp_iff.mpr (by rw [top_inf_eq, BVSet.bvEq_eq_iInf_himp]))

private lemma bvTruth_axEmpty {B : Type u} [CompleteBooleanAlgebra B] :
    bvTruth (B := B) axEmpty = ⊤ := by
  simp only [bvTruth_apply, axEmpty, BVSet.bvVal_ex, BVSet.bvVal_all, BVSet.bvVal_not,
    BVSet.bvVal_bdMem, Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr]
  simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
  refine eq_top_iff.mpr (le_iSup_of_le BVSet.empty (le_iInf fun z ↦ ?_))
  change (BVSet.bvMem z BVSet.empty)ᶜ ≥ ⊤; rw [BVSet.bvMem_empty, compl_bot]

private lemma bvTruth_axPairing {B : Type u} [CompleteBooleanAlgebra B] :
    bvTruth (B := B) axPairing = ⊤ := by
  simp only [bvTruth_apply, axPairing, BVSet.bvVal_all, BVSet.bvVal_ex, BVSet.bvVal_iff,
    BVSet.bvVal_sup, BVSet.bvVal_bdMem, BVSet.bvVal_bdEqual, Function.comp_apply,
    BVSet.bvTermVal_var, Sum.elim_inr]
  simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
  exact eq_top_iff.mpr (le_iInf fun x ↦ le_iInf fun y ↦ le_iSup_of_le (BVSet.pair x y)
    (le_iInf fun z ↦ by rw [BVSet.bvMem_pair, himp_self, top_inf_eq]))

private lemma bvTruth_axUnion {B : Type u} [CompleteBooleanAlgebra B] :
    bvTruth (B := B) axUnion = ⊤ := by
  simp only [bvTruth_apply, axUnion, BVSet.bvVal_all, BVSet.bvVal_ex, BVSet.bvVal_iff,
    BVSet.bvVal_bdEx, BVSet.bvVal_bdMem, Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr]
  simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
  exact eq_top_iff.mpr (le_iInf fun x ↦ le_iSup_of_le (BVSet.bvUnion x)
    (le_iInf fun z ↦ by rw [BVSet.bvMem_bvUnion_eq_iSup, himp_self, top_inf_eq]))

private lemma bvTruth_axPowerset {B : Type u} [CompleteBooleanAlgebra B] :
    bvTruth (B := B) axPowerset = ⊤ := by
  simp only [bvTruth_apply, axPowerset, BVSet.bvVal_all, BVSet.bvVal_ex, BVSet.bvVal_iff,
    BVSet.bvVal_bdAll, BVSet.bvVal_bdMem, Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr]
  simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
  exact eq_top_iff.mpr (le_iInf fun x ↦ le_iSup_of_le (BVSet.bvPowerset x)
    (le_iInf fun y ↦ by rw [BVSet.bvMem_bvPowerset, himp_self, top_inf_eq]))

private lemma bvTruth_axInfinity {B : Type u} [CompleteBooleanAlgebra B] :
    bvTruth (B := B) axInfinity = ⊤ := by
  simp only [bvTruth_apply, axInfinity, BVSet.bvVal_ex, BVSet.bvVal_inf]
  refine eq_top_iff.mpr (le_iSup_of_le (BVSet.checkZF (B := B) ZFSet.omega) (le_inf ?_ ?_))
  · simp only [BVSet.bvVal_bdEx, BVSet.bvVal_all, BVSet.bvVal_not, BVSet.bvVal_bdMem,
      Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr]
    simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
    refine le_iSup_of_le (BVSet.checkZF (B := B) ∅) (le_inf
      (by rw [BVSet.bvMem_checkZF_of_mem ZFSet.omega_zero]) (le_iInf fun z ↦ ?_))
    change (BVSet.bvMem z (BVSet.checkZF ∅))ᶜ ≥ ⊤
    rw [BVSet.bvMem_checkZF_eq_biSup, iSup₂_eq_bot.mpr fun _ h ↦ (ZFSet.notMem_empty _ h).elim,
      compl_bot]
  · rw [BVSet.bvVal_bdAll]; simp only [Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr]
    simp (disch := decide) only [snoc_of_eq]
    refine le_iInf fun x ↦ ?_; rw [BVSet.bvMem_checkZF_eq_biSup, iSup_himp_eq]
    refine le_iInf fun a ↦ ?_; rw [iSup_himp_eq]; refine le_iInf fun ha ↦ le_himp_iff.mpr ?_
    rw [top_inf_eq, BVSet.bvVal_bdEx]; simp only [BVSet.bvTermVal_var, Sum.elim_inr]
    simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
    refine le_iSup_of_le (BVSet.checkZF (insert a a))
      (le_inf (by rw [BVSet.bvMem_checkZF_of_mem (ZFSet.omega_succ ha)]; exact le_top) ?_)
    simp only [BVSet.bvVal_all, BVSet.bvVal_iff, BVSet.bvVal_sup, BVSet.bvVal_bdMem,
      BVSet.bvVal_bdEqual, BVSet.bvTermVal_var, Sum.elim_inr]
    simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
    refine le_iInf fun z ↦ le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
    · rw [bvMem_checkZF_insert, sup_comm, inf_sup_left, BVSet.bvEq_symm x]
      exact sup_le ((BVSet.bvMem_congr_right z (BVSet.checkZF a) x).trans le_sup_left)
        (by rw [inf_comm]; exact (BVSet.bvEq_trans z (BVSet.checkZF a) x).trans le_sup_right)
    · rw [bvMem_checkZF_insert, inf_sup_left]
      exact sup_le ((BVSet.bvMem_congr_right z x (BVSet.checkZF a)).trans le_sup_right)
        (by rw [inf_comm]; exact (BVSet.bvEq_trans z x (BVSet.checkZF a)).trans le_sup_left)

private lemma bvTruth_axFoundation {B : Type u} [CompleteBooleanAlgebra B] :
    bvTruth (B := B) axFoundation = ⊤ := by
  simp only [bvTruth_apply, axFoundation, BVSet.bvVal_all, BVSet.bvVal_imp, BVSet.bvVal_ex,
    BVSet.bvVal_bdEx, BVSet.bvVal_bdAll, BVSet.bvVal_not, BVSet.bvVal_bdMem, Function.comp_apply,
    BVSet.bvTermVal_var, Sum.elim_inr]
  simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
  refine eq_top_iff.mpr (le_iInf fun x ↦ le_himp_iff.mpr ?_); rw [top_inf_eq]
  let c : B := ⨆ y : BVSet.{u, u} B,
    BVSet.bvMem y x ⊓ ⨅ z : BVSet.{u, u} B, BVSet.bvMem z y ⇨ (BVSet.bvMem z x)ᶜ
  suffices hbot : cᶜ ⊓ (⨆ y : BVSet.{u, u} B, BVSet.bvMem y x) = ⊥ from
    disjoint_compl_left_iff.mp (disjoint_iff.mpr hbot)
  rw [inf_iSup_eq]; refine iSup_eq_bot.mpr fun y ↦ ?_; induction y with
  | mk α f w ih =>
    have h1 := compl_le_compl (le_iSup (fun y : BVSet.{u, u} B ↦
      BVSet.bvMem y x ⊓ ⨅ z : BVSet.{u, u} B, BVSet.bvMem z y ⇨ (BVSet.bvMem z x)ᶜ) ⟨α, f, w⟩)
    rw [compl_inf, compl_iInf] at h1
    have h2 : cᶜ ⊓ BVSet.bvMem ⟨α, f, w⟩ x ≤ ⨆ z, BVSet.bvMem z ⟨α, f, w⟩ ⊓ BVSet.bvMem z x := by
      refine (inf_le_inf_right _ h1).trans ?_; rw [inf_sup_right]
      exact (sup_le (compl_inf_eq_bot.le.trans bot_le) inf_le_left).trans (iSup_le fun z ↦
        le_iSup_of_le z (by rw [himp_eq, compl_sup, compl_compl, compl_compl, inf_comm]))
    rw [← le_bot_iff]; refine (le_inf inf_le_left h2).trans ?_; rw [inf_iSup_eq]
    refine iSup_le fun z ↦ ?_; rw [BVSet.bvMem_mk, iSup_inf_eq, inf_iSup_eq]
    exact iSup_le fun i ↦ (inf_le_inf_left cᶜ
      ((inf_le_inf_right _ inf_le_right).trans (BVSet.bvMem_congr_left z (f i) x))).trans
        (ih i).le

private lemma bvTruth_axSeparation {B : Type u} [CompleteBooleanAlgebra B] {n : ℕ}
    (φ : Language.set.BoundedFormula Empty (n + 1)) :
    bvTruth (B := B) (axSeparation φ) = ⊤ := by
  rw [bvTruth_apply, axSeparation, BVSet.bvVal_alls]; refine eq_top_iff.mpr (le_iInf fun ps ↦ ?_)
  simp only [BVSet.bvVal_all, BVSet.bvVal_ex, BVSet.bvVal_iff, BVSet.bvVal_inf, BVSet.bvVal_bdMem]
  refine le_iInf fun x ↦ le_iSup_of_le
    (BVSet.bvSep (fun a ↦ BVSet.bvVal φ Empty.elim (Fin.snoc ps a)) x) (le_iInf fun z ↦ ?_)
  rw [BVSet.bvVal_liftAt_of_le (by omega), snoc3_lift2]
  simp only [Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr, Fin.snoc_last,
    Fin.snoc_castSucc]
  rw [BVSet.bvMem_bvSep_of_isExtensional (BVSet.isExtensional_bvVal_snoc φ Empty.elim ps) x z,
    himp_self, top_inf_eq]

private lemma bvTruth_axReplacement {B : Type u} [CompleteBooleanAlgebra B] {n : ℕ}
    (φ : Language.set.BoundedFormula Empty (n + 2)) :
    bvTruth (B := B) (axReplacement φ) = ⊤ := by
  rw [bvTruth_apply, axReplacement, BVSet.bvVal_alls]; refine eq_top_iff.mpr (le_iInf fun ps ↦ ?_)
  rw [BVSet.bvVal_all]; refine le_iInf fun x ↦ ?_
  let Φ : BVSet.{u, u} B → BVSet.{u, u} B → B :=
    fun u v ↦ BVSet.bvVal φ Empty.elim (Fin.snoc (Fin.snoc ps u) v)
  have hw : ∀ i : x.dom, ∃ w₀, (⨆ v, Φ (x.elem i) v) = Φ (x.elem i) w₀ := fun i ↦
    (BVSet.exists_bvSet_eq_iSup (BVSet.isExtensional_bvVal_snoc φ Empty.elim
      (Fin.snoc ps (x.elem i)))).imp fun _ h ↦ h.symm
  choose w hw using hw
  let r : BVSet.{u, u} B := ⟨x.dom, w, fun i ↦ x.val i ⊓ Φ (x.elem i) (w i)⟩
  rw [BVSet.bvVal_imp, BVSet.bvVal_ex]; refine le_himp_iff.mpr ?_
  rw [top_inf_eq]; refine le_iSup_of_le r ?_; rw [BVSet.bvVal_inf]
  let hyp := BVSet.bvVal (BoundedFormula.bdAll (&(Fin.last n) : Language.set.Term
      (Empty ⊕ Fin (n + 1))) ((((((φ.liftAt 1 n).liftAt 1 (n + 3)) ⊓
      ((φ.liftAt 1 n).liftAt 1 (n + 2))).imp
      ((&(Fin.castSucc (Fin.last (n + 2)))).bdEqual (&(Fin.last (n + 3))))).all).all))
    Empty.elim (Fin.snoc ps x)
  have hhyp : ∀ (i : x.dom) (v : BVSet.{u, u} B),
      hyp ⊓ x.val i ⊓ (Φ (x.elem i) v ⊓ Φ (x.elem i) (w i)) ≤ BVSet.bvEq v (w i) := fun i v ↦ by
    have h0 : hyp ≤ BVSet.bvMem (x.elem i) x ⇨
        (Φ (x.elem i) v ⊓ Φ (x.elem i) (w i) ⇨ BVSet.bvEq v (w i)) := by
      dsimp only [hyp]; rw [BVSet.bvVal_bdAll]; refine (iInf_le _ (x.elem i)).trans ?_
      simp only [Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr, Fin.snoc_last]
      refine himp_le_himp le_rfl ?_
      simp only [BVSet.bvVal_all, BVSet.bvVal_imp, BVSet.bvVal_inf, BVSet.bvVal_bdEqual]
      refine (iInf_le _ v).trans ((iInf_le _ (w i)).trans ?_)
      rw [BVSet.bvVal_liftAt_of_le (by omega), BVSet.bvVal_liftAt_of_le (by omega),
        BVSet.bvVal_liftAt_of_le (by omega), BVSet.bvVal_liftAt_of_le (by omega),
        snoc4_lift11_left, snoc4_lift11_right]
      simp only [BVSet.bvTermVal_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]; rfl
    exact (le_inf (inf_le_left.trans ((inf_le_inf h0 (BVSet.val_le_bvMem_elem x i)).trans
      himp_inf_le)) inf_le_right).trans himp_inf_le
  refine le_inf ?_ ?_
  · change hyp ≤ _; rw [BVSet.bvVal_bdAll]; refine le_iInf fun u ↦ le_himp_iff.mpr ?_
    rw [BVSet.bvVal_all]; refine le_iInf fun v ↦ le_himp_iff.mpr ?_
    rw [BVSet.bvVal_liftAt_of_le (by omega), snoc4_lift2]
    simp only [BVSet.bvVal_bdMem, Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc]
    rw [inf_assoc, BVSet.bvMem_eq_iSup, iSup_inf_eq, inf_iSup_eq]; refine iSup_le fun i ↦ ?_
    have hphi_i : (x.val i ⊓ BVSet.bvEq u (x.elem i)) ⊓ Φ u v ≤ x.val i ⊓ Φ (x.elem i) v :=
      le_inf (inf_le_left.trans inf_le_left) ((le_inf (inf_le_left.trans inf_le_right)
        inf_le_right).trans (BVSet.le_bvVal_of_le_bvEq φ (fun e ↦ e.elim) (Fin.lastCases
          (by simp [Fin.snoc_last, BVSet.bvEq_refl]) (Fin.lastCases
            (by simp [Fin.snoc_castSucc, Fin.snoc_last])
            (fun _ ↦ by simp [Fin.snoc_castSucc, BVSet.bvEq_refl])))))
    have hwi := (le_iSup (fun v' ↦ Φ (x.elem i) v') v).trans (hw i).le
    refine (inf_le_inf_left hyp hphi_i).trans ?_; rw [BVSet.bvMem_mk]
    exact le_iSup_of_le i (le_inf (le_inf (inf_le_right.trans inf_le_left)
      ((inf_le_right.trans inf_le_right).trans hwi)) ((le_inf (le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (le_inf (inf_le_right.trans inf_le_right)
      ((inf_le_right.trans inf_le_right).trans hwi))).trans (hhyp i v)))
  · rw [BVSet.bvVal_all]; refine le_iInf fun v ↦ le_himp_iff.mpr ?_
    simp only [BVSet.bvVal_bdMem, Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc]
    rw [BVSet.bvMem_mk, inf_iSup_eq]; refine iSup_le fun i ↦ ?_; rw [BVSet.bvVal_bdEx]
    refine le_iSup_of_le (x.elem i) (le_inf ?_ ?_)
    · simp only [BVSet.bvTermVal_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
      exact inf_le_right.trans (inf_le_left.trans (inf_le_left.trans (BVSet.val_le_bvMem_elem x i)))
    · rw [BVSet.bvVal_ex]; refine le_iSup_of_le (w i) ?_
      rw [BVSet.bvVal_inf, BVSet.bvVal_bdEqual, BVSet.bvVal_liftAt_of_le (by omega), snoc5_lift3]
      simp only [Term.liftAt, Term.relabel, BVSet.bvTermVal_var, Sum.map_inr, Sum.elim_inr]
      rw [ite_castAdd (n + 3) (Fin.is_lt _), snoc_of_eq _ _ (Fin.last (n + 4)) (by simp),
        snoc_of_lt _ _ _ (by simp), snoc_of_lt _ _ _ (by simp), snoc_of_eq _ _ _ (by simp)]
      exact le_inf (by rw [BVSet.bvEq_symm]; exact inf_le_right.trans inf_le_right)
        (inf_le_right.trans (inf_le_left.trans inf_le_right))

private lemma bvTruth_axChoice {B : Type u} [CompleteBooleanAlgebra B] :
    bvTruth (B := B) axChoice = ⊤ := by
  rw [bvTruth_apply, axChoice, BVSet.bvVal_all]; refine eq_top_iff.mpr (le_iInf fun x ↦ ?_)
  rw [BVSet.bvVal_imp, BVSet.bvVal_ex]; refine le_himp_iff.mpr ?_; rw [top_inf_eq]
  let a : (i : x.dom) → (x.elem i).dom → B := fun i j ↦ (x.elem i).val j ⊓
    ⨅ (k : (x.elem i).dom), ⨅ (_ : WellOrderingRel k j), ((x.elem i).val k)ᶜ
  let c : x.dom → BVSet.{u, u} B := fun i ↦ BVSet.mix (a i) (x.elem i).elem
  have ha_disj : ∀ i, Pairwise (Function.onFun Disjoint (a i)) := fun i j₁ j₂ hne ↦ by
    rw [Function.onFun, disjoint_iff]
    rcases trichotomous_of WellOrderingRel j₁ j₂ with hlt | rfl | hgt
    · exact le_bot_iff.mp ((inf_le_inf inf_le_left
        (inf_le_right.trans (iInf₂_le j₁ hlt))).trans inf_compl_eq_bot.le)
    · exact (hne rfl).elim
    · exact le_bot_iff.mp ((inf_le_inf (inf_le_right.trans (iInf₂_le j₂ hgt))
        inf_le_left).trans compl_inf_eq_bot.le)
  have ha_cov : ∀ i j, (x.elem i).val j ≤ ⨆ m, a i m := fun i j ↦
    WellFounded.induction (C := fun j ↦ (x.elem i).val j ≤ ⨆ m, a i m)
      (WellOrderingRel.isWellOrder (α := (x.elem i).dom)).wf j fun j ih ↦ by
      let s := ⨅ (k : (x.elem i).dom), ⨅ (_ : WellOrderingRel k j), ((x.elem i).val k)ᶜ
      have hsplit : (x.elem i).val j = a i j ⊔ ((x.elem i).val j ⊓ sᶜ) := by
        dsimp only [a]; rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
      rw [hsplit]; refine sup_le (le_iSup (a i) j) ?_
      have hsc : sᶜ = ⨆ (k : (x.elem i).dom) (_ : WellOrderingRel k j), (x.elem i).val k := by
        simp only [s, compl_iInf, compl_compl]
      exact (inf_le_right.trans hsc.le).trans (iSup₂_le ih)
  let hyp := BVSet.bvVal (BoundedFormula.bdAll (&0 : Language.set.Term (Empty ⊕ Fin 1))
    (((&2 : Language.set.Term (Empty ⊕ Fin 3)).bdMem (&1)).ex)) Empty.elim ![x]
  have hmem_c : ∀ i : x.dom, hyp ⊓ x.val i ≤ BVSet.bvMem (c i) (x.elem i) := fun i ↦ by
    have h0 : hyp ≤ BVSet.bvMem (x.elem i) x ⇨ ⨆ z, BVSet.bvMem z (x.elem i) := by
      dsimp only [hyp]; rw [BVSet.bvVal_bdAll]; refine (iInf_le _ (x.elem i)).trans ?_
      simp only [BVSet.bvTermVal_var, Sum.elim_inr, Matrix.cons_val_zero, BVSet.bvVal_ex,
        BVSet.bvVal_bdMem, Function.comp_apply]
      refine himp_le_himp le_rfl (iSup_le fun z ↦ le_iSup_of_le z ?_)
      simp (disch := decide) only [snoc_of_lt, snoc_of_eq]; exact le_rfl
    have hmem_ex : (⨆ z, BVSet.bvMem z (x.elem i)) ≤ ⨆ m, a i m := iSup_le fun z ↦ by
      rw [BVSet.bvMem_eq_iSup]; exact iSup_le fun j ↦ inf_le_left.trans (ha_cov i j)
    refine (((inf_le_inf h0 (BVSet.val_le_bvMem_elem x i)).trans himp_inf_le).trans hmem_ex).trans
      (iSup_le fun m ↦ ?_)
    have h1 := BVSet.le_bvEq_mix (ha_disj i) (x.elem i).elem m; rw [BVSet.bvEq_symm] at h1
    exact (le_inf h1 (inf_le_left.trans (BVSet.val_le_bvMem_elem (x.elem i) m))).trans
      (BVSet.bvMem_congr_left ((x.elem i).elem m) (c i) (x.elem i))
  let e : x.dom → B := fun i ↦ x.val i ⊓
    ⨅ (k : x.dom), ⨅ (_ : WellOrderingRel k i), (x.val k ⊓ BVSet.bvEq (x.elem k) (x.elem i))ᶜ
  have he_cov : ∀ i : x.dom, x.val i ≤ ⨆ k : x.dom, e k ⊓ BVSet.bvEq (x.elem k) (x.elem i) :=
    fun i ↦ WellFounded.induction
      (C := fun i ↦ x.val i ≤ ⨆ k : x.dom, e k ⊓ BVSet.bvEq (x.elem k) (x.elem i))
      (WellOrderingRel.isWellOrder (α := x.dom)).wf i fun i ih ↦ by
      let s := ⨅ (k : x.dom), ⨅ (_ : WellOrderingRel k i),
        (x.val k ⊓ BVSet.bvEq (x.elem k) (x.elem i))ᶜ
      have hsplit : x.val i = e i ⊔ (x.val i ⊓ sᶜ) := by
        dsimp only [e]; rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
      rw [hsplit]; refine sup_le (le_iSup_of_le i (by rw [BVSet.bvEq_refl, inf_top_eq])) ?_
      have hsc : sᶜ = ⨆ (k : x.dom) (_ : WellOrderingRel k i),
          x.val k ⊓ BVSet.bvEq (x.elem k) (x.elem i) := by simp only [s, compl_iInf, compl_compl]
      refine (inf_le_right.trans hsc.le).trans (iSup₂_le fun k hki ↦ ?_)
      refine ((inf_le_inf_right _ (ih k hki)).trans (iSup_inf_eq _ _).le).trans
        (iSup_le fun m ↦ le_iSup_of_le m (le_inf (inf_le_left.trans inf_le_left)
          ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
            (BVSet.bvEq_trans (x.elem m) (x.elem k) (x.elem i)))))
  have he_disj : ∀ {i k : x.dom}, i ≠ k → e i ⊓ e k ⊓ BVSet.bvEq (x.elem i) (x.elem k) = ⊥ :=
    fun {i k} hik ↦ by
      rw [← le_bot_iff]; rcases trichotomous_of WellOrderingRel i k with hlt | rfl | hgt
      · exact (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right)
          (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans (iInf₂_le i hlt))))).trans
          inf_compl_eq_bot.le
      · exact (hik rfl).elim
      · rw [BVSet.bvEq_symm (x.elem i) (x.elem k)]
        exact (le_inf (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left)) inf_le_right)
          (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (iInf₂_le k hgt))))).trans
          inf_compl_eq_bot.le
  let f : BVSet.{u, u} B := ⟨x.dom, fun i ↦ BVSet.bvOPair (x.elem i) (c i), e⟩
  refine le_iSup_of_le f ?_; rw [BVSet.bvVal_inf]; refine le_inf ?_ ?_
  · change hyp ≤ _; simp only [BVSet.bvVal_bdAll, BVSet.bvVal_bdEx, bvVal_isOPairFormula,
      Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr]
    simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
    refine le_iInf fun y ↦ le_himp_iff.mpr ?_; rw [BVSet.bvMem_eq_iSup, inf_iSup_eq]
    refine iSup_le fun i ↦ ?_
    have hy : hyp ⊓ (x.val i ⊓ BVSet.bvEq y (x.elem i)) ≤
        ⨆ k : x.dom, (hyp ⊓ e k) ⊓ BVSet.bvEq y (x.elem k) := by
      refine (inf_le_inf_left hyp (inf_le_inf_right _ (he_cov i))).trans ?_
      rw [iSup_inf_eq, inf_iSup_eq]; refine iSup_le fun k ↦ le_iSup_of_le k (le_inf (le_inf
        inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_left))) ?_)
      rw [BVSet.bvEq_symm (x.elem k)]
      exact (le_inf (inf_le_right.trans inf_le_right) (inf_le_right.trans
        (inf_le_left.trans inf_le_right))).trans (BVSet.bvEq_trans y (x.elem i) (x.elem k))
    refine hy.trans (iSup_le fun k ↦ le_iSup_of_le (c k) (le_inf ?_ ?_))
    · rw [BVSet.bvEq_symm y (x.elem k)]
      exact (le_inf inf_le_right (inf_le_left.trans
        ((inf_le_inf_left hyp inf_le_left).trans (hmem_c k)))).trans
        (BVSet.bvMem_congr_right (c k) (x.elem k) y)
    · refine le_iSup_of_le (BVSet.bvOPair (x.elem k) (c k))
        (le_inf (inf_le_left.trans (inf_le_right.trans (BVSet.val_le_bvMem_elem f k))) ?_)
      rw [BVSet.bvEq_symm y (x.elem k)]
      exact (le_inf inf_le_right (le_top.trans (BVSet.bvEq_refl (c k)).ge)).trans
        (BVSet.bvEq_bvOPair_of_le (x.elem k) y (c k) (c k))
  · change hyp ≤ _; simp only [BVSet.bvVal_bdAll, BVSet.bvVal_bdEx, BVSet.bvVal_inf,
      bvVal_isOPairFormula, BVSet.bvVal_all, BVSet.bvVal_imp, BVSet.bvVal_bdEqual,
      Function.comp_apply, BVSet.bvTermVal_var, Sum.elim_inr]
    simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
    refine le_iInf fun p ↦ le_himp_iff.mpr ?_; rw [BVSet.bvMem_mk, inf_iSup_eq]
    refine iSup_le fun i ↦ le_iSup_of_le (x.elem i) (le_inf
      (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans (BVSet.val_le_bvMem_elem x i))))
      (le_iSup_of_le (c i) (le_inf ((inf_le_inf_left hyp (inf_le_left.trans inf_le_left)).trans
        (hmem_c i)) (le_inf (inf_le_right.trans inf_le_right)
          (le_iInf fun w ↦ le_himp_iff.mpr ?_)))))
    rw [inf_iSup_eq]; refine iSup_le fun q ↦ ?_; rw [BVSet.bvMem_mk, iSup_inf_eq, inf_iSup_eq]
    refine iSup_le fun k ↦ ?_; by_cases hki : i = k
    · subst hki
      have h1 : BVSet.bvEq q (BVSet.bvOPair (x.elem i) (c i)) ⊓
          BVSet.bvEq q (BVSet.bvOPair (x.elem i) w) ≤
          BVSet.bvEq (BVSet.bvOPair (x.elem i) w) (BVSet.bvOPair (x.elem i) (c i)) := by
        rw [inf_comm, BVSet.bvEq_symm q]; exact BVSet.bvEq_trans _ q _
      exact (inf_le_right.trans (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).trans
        (h1.trans ((BVSet.bvEq_bvOPair_le _ _ _ _).trans inf_le_right))
    · refine le_trans ?_ bot_le; rw [← he_disj hki]
      refine le_inf (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
        (inf_le_right.trans (inf_le_left.trans inf_le_left)))
        (((le_inf (by rw [BVSet.bvEq_symm ((x.elem i).bvOPair w) q]; exact
            inf_le_right.trans inf_le_right)
          (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans
          (BVSet.bvEq_trans ((x.elem i).bvOPair w) q ((x.elem k).bvOPair (c k)))).trans
          ((BVSet.bvEq_bvOPair_le (x.elem i) w (x.elem k) (c k)).trans inf_le_left))

/-- Every axiom in `Forcing.zfcAxioms` has Boolean truth value `⊤` in `V^{(B)}` for every
complete Boolean algebra `B` (without requiring `[Nontrivial B]`). -/
theorem bvTruth_eq_top_of_mem_zfcAxioms {B : Type u} [CompleteBooleanAlgebra B]
    {φ : SetSentence} (hφ : φ ∈ zfcAxioms) : bvTruth (B := B) φ = ⊤ := by
  rcases hφ with (hmem | ⟨⟨_, ψ⟩, rfl⟩) | ⟨⟨_, ψ⟩, rfl⟩
  · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact bvTruth_axExtensionality | exact bvTruth_axEmpty | exact bvTruth_axPairing
      | exact bvTruth_axUnion | exact bvTruth_axPowerset | exact bvTruth_axInfinity
      | exact bvTruth_axFoundation | exact bvTruth_axChoice
  · exact bvTruth_axSeparation ψ
  · exact bvTruth_axReplacement ψ

/-- **ZFC Soundness in $V^{(B)}$**: for every nontrivial complete Boolean algebra `B` and every
sentence `phi ∈ Forcing.zfcAxioms`, `Forcing.bvTruth (B := B) phi = ⊤`. -/
@[nolint unusedArguments]
theorem BVSet.bvVal_zfcAxiom_eq_top {B : Type u} [CompleteBooleanAlgebra B] [Nontrivial B]
    (phi : Forcing.SetSentence) (hphi : phi ∈ Forcing.zfcAxioms) :
    Forcing.bvTruth (B := B) phi = ⊤ := bvTruth_eq_top_of_mem_zfcAxioms hphi

private lemma realize_setSentence_iff {φ : SetSentence} :
    ZFSet.{u} ⊨ φ ↔ Formula.Realize (M := ZFSet.{u}) φ Empty.elim := by
  rw [Sentence.Realize]; exact ⟨fun h ↦ by convert h, fun h ↦ by convert h⟩

/-- Every sentence in `Forcing.zfcAxioms` is satisfied by the ambient set universe `ZFSet.{u}`
(certifying every de Bruijn encoding). -/
theorem realize_zfcAxioms_zfSet {φ : SetSentence} (hφ : φ ∈ zfcAxioms) : ZFSet.{u} ⊨ φ := by
  have hreal_sing : ∀ {k : ℕ} (v : Empty → ZFSet.{u}) (a s : Language.set.Term (Empty ⊕ Fin k))
      (xs : Fin k → ZFSet.{u}), (isSingFormula a s).Realize v xs ↔
        s.realize (Sum.elim v xs) = {a.realize (Sum.elim v xs)} := fun v a s xs ↦ by
    simp [isSingFormula, Term.realize_bdMem, Term.realize_liftAt_one_self, ZFSet.ext_iff,
      ZFSet.mem_singleton]
  have hreal_pair : ∀ {k : ℕ} (v : Empty → ZFSet.{u}) (a b p : Language.set.Term (Empty ⊕ Fin k))
      (xs : Fin k → ZFSet.{u}), (isPairFormula a b p).Realize v xs ↔ p.realize (Sum.elim v xs) =
        {a.realize (Sum.elim v xs), b.realize (Sum.elim v xs)} := fun v a b p xs ↦ by
    simp [isPairFormula, Term.realize_bdMem, Term.realize_liftAt_one_self, ZFSet.ext_iff]
  have hreal_opair : ∀ {k : ℕ} (v : Empty → ZFSet.{u}) (a b p : Language.set.Term (Empty ⊕ Fin k))
      (xs : Fin k → ZFSet.{u}), (isOPairFormula a b p).Realize v xs ↔
        p.realize (Sum.elim v xs) =
          (a.realize (Sum.elim v xs)).pair (b.realize (Sum.elim v xs)) := fun v a b p xs ↦ by
    simp only [isOPairFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf, hreal_sing,
      hreal_pair, Term.realize_liftAt_one_self, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last]
    exact ⟨fun ⟨_, rfl, _, rfl, hp⟩ ↦ hp, fun h ↦ ⟨_, rfl, _, rfl, h⟩⟩
  rw [realize_setSentence_iff]; rcases hφ with (hmem | ⟨⟨n, ψ⟩, rfl⟩) | ⟨⟨n, ψ⟩, rfl⟩
  · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Formula.Realize, axExtensionality, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
        Term.realize_bdMem, ZFSet.relMap_memSymb, Function.comp_apply, Term.realize_var,
        Sum.elim_inr]
      simp (disch := decide) only [snoc_of_lt, snoc_of_eq]; exact fun _ _ h ↦ ZFSet.ext h
    · simp only [Formula.Realize, axEmpty, BoundedFormula.realize_ex, BoundedFormula.realize_all,
        BoundedFormula.realize_not, Term.realize_bdMem, ZFSet.relMap_memSymb, Function.comp_apply,
        Term.realize_var, Sum.elim_inr]
      simp (disch := decide) only [snoc_of_lt, snoc_of_eq]; exact ⟨∅, ZFSet.notMem_empty⟩
    · simp only [Formula.Realize, axPairing, BoundedFormula.realize_all, BoundedFormula.realize_ex,
        BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
        Term.realize_bdMem, ZFSet.relMap_memSymb, Function.comp_apply, Term.realize_var,
        Sum.elim_inr]
      simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
      exact fun x y ↦ ⟨{x, y}, fun _ ↦ ZFSet.mem_pair⟩
    · simp only [Formula.Realize, axUnion, BoundedFormula.realize_all, BoundedFormula.realize_ex,
        BoundedFormula.realize_iff, BoundedFormula.realize_bdEx, Term.realize_bdMem,
        ZFSet.relMap_memSymb, Function.comp_apply, Term.realize_var, Sum.elim_inr]
      simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
      exact fun x ↦ ⟨x.sUnion, fun _ ↦ ZFSet.mem_sUnion⟩
    · simp only [Formula.Realize, axPowerset, BoundedFormula.realize_all,
        BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_bdAll,
        Term.realize_bdMem, ZFSet.relMap_memSymb, Function.comp_apply, Term.realize_var,
        Sum.elim_inr]
      simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
      exact fun x ↦ ⟨x.powerset, fun _ ↦ ZFSet.mem_powerset⟩
    · simp only [Formula.Realize, axInfinity, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdEx, BoundedFormula.realize_bdAll, BoundedFormula.realize_all,
        BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
        BoundedFormula.realize_bdEqual, Term.realize_bdMem, ZFSet.relMap_memSymb,
        Function.comp_apply, Term.realize_var, Sum.elim_inr]
      simp (disch := decide) only [snoc_of_lt, snoc_of_eq]
      refine ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, ZFSet.notMem_empty⟩, fun a ha ↦
        ⟨insert a a, ZFSet.omega_succ ha, fun _ ↦ by simp [ZFSet.mem_insert_iff, or_comm]⟩⟩
    · simp only [Formula.Realize, axFoundation, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_bdEx,
        BoundedFormula.realize_bdAll, BoundedFormula.realize_not, Term.realize_bdMem,
        ZFSet.relMap_memSymb, Function.comp_apply, Term.realize_var, Sum.elim_inr]
      simp (disch := decide) only [snoc_of_lt, snoc_of_eq]; intro x ⟨y, hy⟩
      obtain ⟨m, hm, hdisj⟩ :=
        ZFSet.regularity x (fun he ↦ by subst he; exact ZFSet.notMem_empty y hy)
      exact ⟨m, hm, fun z hzm hzx ↦ ZFSet.notMem_empty z (hdisj ▸ ZFSet.mem_inter.mpr ⟨hzx, hzm⟩)⟩
    · simp only [Formula.Realize, axChoice, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdAll, BoundedFormula.realize_bdEx, BoundedFormula.realize_bdEqual,
        Term.realize_bdMem, ZFSet.relMap_memSymb, hreal_opair, Function.comp_apply,
        Term.realize_var, Sum.elim_inr]
      simp (disch := decide) only [snoc_of_lt, snoc_of_eq]; intro x hx
      refine ⟨ZFSet.range fun y : ↥x ↦ y.1.pair (Classical.epsilon fun z ↦ z ∈ y.1),
        ⟨fun y hy ↦ ⟨_, Classical.epsilon_spec (hx y hy), _, ZFSet.mem_range.mpr ⟨⟨y, hy⟩, rfl⟩,
          rfl⟩, fun p hp ↦ ?_⟩⟩
      obtain ⟨⟨y, hy⟩, rfl⟩ := ZFSet.mem_range.mp hp
      refine ⟨y, hy, _, Classical.epsilon_spec (hx y hy), rfl, fun w ⟨q, hq, hqw⟩ ↦ ?_⟩
      obtain ⟨⟨y', hy'⟩, rfl⟩ := ZFSet.mem_range.mp hq
      obtain ⟨hyy', hzw⟩ := ZFSet.pair_inj.mp hqw; subst hyy'; exact hzw.symm
  · dsimp only [axSeparation]; rw [BoundedFormula.realize_alls]
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
      Matrix.cons_val_one, Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
      Fin.snoc_castSucc]
    intro ps x; refine ⟨x.sep fun z ↦ ψ.Realize Empty.elim (Fin.snoc ps z), fun z ↦ ?_⟩
    rw [ZFSet.mem_sep, BoundedFormula.realize_liftAt (by omega), snoc3_lift2]
  · dsimp only [axReplacement]; rw [BoundedFormula.realize_alls]
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_bdAll, BoundedFormula.realize_bdEx,
      BoundedFormula.realize_bdEqual, Term.realize_bdMem, ZFSet.relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    intro ps x hyp
    let x' := x.sep fun u ↦ ∃ v, ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps u) v)
    let r := ZFSet.range fun u : ↥x' ↦
      Classical.epsilon fun v ↦ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps u.1) v)
    refine ⟨r, ⟨fun u hu v hψ ↦ ?_, fun v hv ↦ ?_⟩⟩
    · rw [BoundedFormula.realize_liftAt (by omega), snoc4_lift2] at hψ
      have hu' : u ∈ x' := ZFSet.mem_sep.mpr ⟨hu, v, hψ⟩
      let w := Classical.epsilon fun v' ↦ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps u) v')
      have hw := Classical.epsilon_spec
        (p := fun v' ↦ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps u) v')) ⟨v, hψ⟩
      have hvw : v = w := hyp u hu v w (by
        rw [BoundedFormula.realize_liftAt (by omega), BoundedFormula.realize_liftAt (by omega),
          BoundedFormula.realize_liftAt (by omega), BoundedFormula.realize_liftAt (by omega),
          snoc4_lift11_left, snoc4_lift11_right]
        exact ⟨hψ, hw⟩)
      rw [hvw]; exact ZFSet.mem_range.mpr ⟨⟨u, hu'⟩, rfl⟩
    · obtain ⟨⟨u, hu'⟩, rfl⟩ := ZFSet.mem_range.mp hv; obtain ⟨hu, hux⟩ := ZFSet.mem_sep.mp hu'
      refine ⟨u, hu,
        Classical.epsilon fun v' ↦ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps u) v'), ?_⟩
      simp only [Term.liftAt, Term.relabel, Term.realize_var, Sum.map_inr, Sum.elim_inr]
      rw [ite_castAdd (n + 3) (Fin.is_lt _), snoc_of_lt _ _ _ (by simp),
        snoc_of_lt _ _ _ (by simp), snoc_of_eq _ _ _ (by simp),
        BoundedFormula.realize_liftAt (by omega), snoc5_lift3]
      exact ⟨rfl, Classical.epsilon_spec hux⟩

end ZFCSoundness

end Forcing
