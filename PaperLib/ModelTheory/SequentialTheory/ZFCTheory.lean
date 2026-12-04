module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Decidability.ProofSystem
public import PaperLib.ModelTheory.SequentialTheory.KripkePlatek
public import PaperLib.SetTheory.CumulativeHierarchy.VonNeumannModels

import PaperLib.ModelTheory.Decidability.EffectiveProof
import TauCeti.Computability.RE

/-!
# First-Order ZFC Set Theory: Axiomatization, Soundness, and Effective Enumerability

This module formalizes full first-order Zermelo–Fraenkel set theory with Choice ($\mathrm{ZFC}$)
in the relational membership language `FirstOrder.Language.setTheory` on top of Kripke–Platek set
theory (`FirstOrder.SetTheory.kripkePlatekTheory`), characterizes the realization of every
$\mathrm{ZFC}$ axiom and schema in arbitrary `Language.setTheory`-structures, establishes
soundness on induced substructures of uncountable Grothendieck universes and universe-lifted von
Neumann stages (`V_ Ordinal.univ.{u, u + 1}`), deduces satisfiability and syntactic consistency
(`not_provable_bot_zfcTheory`), proves recursive enumerability (`zfcTheory_isRE`), and records
membership and $V_\omega$ separation witnesses under standard Lean axioms.

## Main declarations

- `FirstOrder.SetTheory.zfcPowerset`, `FirstOrder.SetTheory.zfcInfinity`,
  `FirstOrder.SetTheory.zfcSeparationSentence`, `FirstOrder.SetTheory.zfcCollectionSentence`,
  `FirstOrder.SetTheory.zfcReplacementSentence`, `FirstOrder.SetTheory.zfcFoundationSentence`,
  `FirstOrder.SetTheory.relKuratowskiPairFormula`, `FirstOrder.SetTheory.zfcChoice`,
  `FirstOrder.SetTheory.zfcTheory`, `FirstOrder.SetTheory.mem_zfcTheory_iff`,
  `FirstOrder.SetTheory.kripkePlatekTheory_subset_zfcTheory`:
  first-order $\mathrm{ZFC}$ sentences, axiom schemas, and Kuratowski ordered-pair formula.
- `FirstOrder.SetTheory.realize_zfcPowerset_iff`, `FirstOrder.SetTheory.realize_zfcInfinity_iff`,
  `FirstOrder.SetTheory.realize_zfcSeparationSentence_iff`,
  `FirstOrder.SetTheory.realize_zfcCollectionSentence_iff`,
  `FirstOrder.SetTheory.realize_zfcReplacementSentence_iff`,
  `FirstOrder.SetTheory.realize_zfcFoundationSentence_iff`,
  `FirstOrder.SetTheory.realize_relKuratowskiPairFormula_iff`,
  `FirstOrder.SetTheory.realize_relKuratowskiPairFormula_substructure`,
  `FirstOrder.SetTheory.realize_zfcChoice_iff`: realization equivalences on arbitrary
  `Language.setTheory`-structures and set-induced substructures.
- `FirstOrder.SetTheory.models_zfcTheory_of_isGrothendieckUniverse`,
  `FirstOrder.SetTheory.vonNeumann_univ_models_zfcTheory`,
  `FirstOrder.SetTheory.zfcTheory_isSatisfiable`, `FirstOrder.SetTheory.not_provable_bot_zfcTheory`,
  `FirstOrder.SetTheory.zfcTheory_isRE`: Grothendieck-universe and von Neumann soundness,
  satisfiability, syntactic consistency, and recursive enumerability.
- Positive and negative witnesses: `FirstOrder.SetTheory.zfcPowerset_mem_zfcTheory`,
  `FirstOrder.SetTheory.zfcInfinity_mem_zfcTheory`,
  `FirstOrder.SetTheory.zfcChoice_mem_zfcTheory`,
  `FirstOrder.SetTheory.not_vonNeumann_omega0_models_zfcInfinity`,
  `FirstOrder.SetTheory.not_vonNeumann_omega0_models_zfcTheory`.
-/

public section

namespace FirstOrder.SetTheory

open FirstOrder FirstOrder.Language BoundedFormula

universe u

/-! ### 1. standard Lean axioms, Schemas, and Kuratowski Ordered-Pair Formula -/

section ZFCDefinitions

/-- Power set axiom of $\mathrm{ZFC}$ in `Language.setTheory`. -/
def zfcPowerset : Language.setTheory.Sentence :=
  ∀' ∃' ∀' (memFormula (&2) (&1) ⇔ ∀' (memFormula (&3) (&2) ⟹ memFormula (&3) (&0)))

/-- Definitional equation for `zfcPowerset`. -/
theorem zfcPowerset_def : zfcPowerset = ∀' ∃' ∀'
    (memFormula (&2) (&1) ⇔ ∀' (memFormula (&3) (&2) ⟹ memFormula (&3) (&0))) := by rfl

/-- Axiom of Infinity of $\mathrm{ZFC}$ in `Language.setTheory`. -/
def zfcInfinity : Language.setTheory.Sentence :=
  ∃' ((∃' (memFormula (&1) (&0) ⊓ ∀' ∼(memFormula (&2) (&1)))) ⊓
    ∀' (memFormula (&1) (&0) ⟹ ∃' (memFormula (&2) (&0) ⊓
      ∀' (memFormula (&3) (&2) ⇔ (memFormula (&3) (&1) ⊔ (&3 =' &1))))))

/-- Definitional equation for `zfcInfinity`. -/
theorem zfcInfinity_def : zfcInfinity =
    ∃' ((∃' (memFormula (&1) (&0) ⊓ ∀' ∼(memFormula (&2) (&1)))) ⊓
      ∀' (memFormula (&1) (&0) ⟹ ∃' (memFormula (&2) (&0) ⊓
        ∀' (memFormula (&3) (&2) ⇔ (memFormula (&3) (&1) ⊔ (&3 =' &1)))))) := by rfl

/-- Full Separation schema instance of $\mathrm{ZFC}$ for an arbitrary formula `φ`. -/
def zfcSeparationSentence (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    Language.setTheory.Sentence :=
  kpSeparationSentence k φ

/-- Definitional equation for `zfcSeparationSentence`. -/
theorem zfcSeparationSentence_def (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    zfcSeparationSentence k φ = kpSeparationSentence k φ := by rfl

/-- Full Collection schema instance of $\mathrm{ZFC}$ for an arbitrary formula `φ`. -/
def zfcCollectionSentence (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    Language.setTheory.Sentence :=
  kpCollectionSentence k φ

/-- Definitional equation for `zfcCollectionSentence`. -/
theorem zfcCollectionSentence_def (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    zfcCollectionSentence k φ = kpCollectionSentence k φ := by rfl

/-- Full Replacement schema instance of $\mathrm{ZFC}$ for an arbitrary formula `φ` with `k`
parameters, input `&k`, and output `&(k + 1)`. -/
def zfcReplacementSentence (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    Language.setTheory.Sentence :=
  (∀' (bdAllMem (&(Fin.last k))
      (∀' ∀' ((φ.liftAt 1 k).liftAt 1 (k + 3) ⟹ ((φ.liftAt 1 k).liftAt 1 (k + 2) ⟹
          (&(Fin.castSucc (Fin.last (k + 2))) =' &(Fin.last (k + 3)))))) ⟹
    ∃' ∀' (memFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.last (k + 1)))) ⇔
      bdExMem (&(Fin.castSucc (Fin.castSucc (Fin.last k))))
        (∃' ((&(Fin.last (k + 4)) =' &(Fin.castSucc (Fin.castSucc (Fin.last (k + 2))))) ⊓
          (((φ.liftAt 1 k).liftAt 1 k).liftAt 1 k)))))).alls

/-- Definitional equation for `zfcReplacementSentence`. -/
theorem zfcReplacementSentence_def (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) : zfcReplacementSentence k φ =
    (∀' (bdAllMem (&(Fin.last k))
        (∀' ∀' ((φ.liftAt 1 k).liftAt 1 (k + 3) ⟹ ((φ.liftAt 1 k).liftAt 1 (k + 2) ⟹
            (&(Fin.castSucc (Fin.last (k + 2))) =' &(Fin.last (k + 3)))))) ⟹
      ∃' ∀' (memFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.last (k + 1)))) ⇔
        bdExMem (&(Fin.castSucc (Fin.castSucc (Fin.last k))))
          (∃' ((&(Fin.last (k + 4)) =' &(Fin.castSucc (Fin.castSucc (Fin.last (k + 2))))) ⊓
            (((φ.liftAt 1 k).liftAt 1 k).liftAt 1 k)))))).alls := by rfl

/-- Full Foundation (Regularity) schema instance of $\mathrm{ZFC}$ for an arbitrary formula
`φ`. -/
def zfcFoundationSentence (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    Language.setTheory.Sentence :=
  kpFoundationSentence k φ

/-- Definitional equation for `zfcFoundationSentence`. -/
theorem zfcFoundationSentence_def (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    zfcFoundationSentence k φ = kpFoundationSentence k φ := by rfl

/-- First-order Kuratowski ordered-pair formula `p = {{a}, {a, b}}` in scope `k`. -/
def relKuratowskiPairFormula {k : ℕ} (p a b : Fin k) :
    Language.setTheory.BoundedFormula Empty k :=
  ∃' ∃'
    ((∀' (memFormula (&(Fin.last (k + 2))) (&(Fin.castAdd 2 (Fin.last k))) ⇔
        (&(Fin.last (k + 2)) =' &(a.castAdd 3)))) ⊓
      (∀' (memFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.last (k + 1)))) ⇔
        (&(Fin.last (k + 2)) =' &(a.castAdd 3) ⊔
          &(Fin.last (k + 2)) =' &(b.castAdd 3)))) ⊓
      (∀' (memFormula (&(Fin.last (k + 2))) (&(p.castAdd 3)) ⇔
        (&(Fin.last (k + 2)) =' &(Fin.castAdd 2 (Fin.last k)) ⊔
          &(Fin.last (k + 2)) =' &(Fin.castSucc (Fin.last (k + 1)))))))

/-- Definitional equation for `relKuratowskiPairFormula`. -/
theorem relKuratowskiPairFormula_def {k : ℕ} (p a b : Fin k) :
    relKuratowskiPairFormula p a b = ∃' ∃'
      ((∀' (memFormula (&(Fin.last (k + 2))) (&(Fin.castAdd 2 (Fin.last k))) ⇔
          (&(Fin.last (k + 2)) =' &(a.castAdd 3)))) ⊓
        (∀' (memFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.last (k + 1)))) ⇔
          (&(Fin.last (k + 2)) =' &(a.castAdd 3) ⊔
            &(Fin.last (k + 2)) =' &(b.castAdd 3)))) ⊓
        (∀' (memFormula (&(Fin.last (k + 2))) (&(p.castAdd 3)) ⇔
          (&(Fin.last (k + 2)) =' &(Fin.castAdd 2 (Fin.last k)) ⊔
            &(Fin.last (k + 2)) =' &(Fin.castSucc (Fin.last (k + 1))))))) := by rfl

/-- Choice-function formulation of the Axiom of Choice in `Language.setTheory` via Kuratowski
ordered pairs. -/
def zfcChoice : Language.setTheory.Sentence :=
  ∀' ((∀' (memFormula (&1) (&0) ⟹ ∃' (memFormula (&2) (&1)))) ⟹ ∃' (
    (∀' (memFormula (&2) (&1) ⟹ ∃' (memFormula (&3) (&0) ⊓
        ∃' (memFormula (&4) (&3) ⊓ relKuratowskiPairFormula (2 : Fin 5) 3 4)))) ⊓
    (∀' (memFormula (&2) (&0) ⟹ ∃' (memFormula (&3) (&2) ⊓
        ∃' (memFormula (&4) (&1) ⊓ relKuratowskiPairFormula (4 : Fin 5) 2 3)))) ⊓
    (∀' ∀' ∀' ∀' ∀' (memFormula (&5) (&1) ⟹ memFormula (&6) (&1) ⟹
      relKuratowskiPairFormula (5 : Fin 7) 2 3 ⟹
      relKuratowskiPairFormula (6 : Fin 7) 2 4 ⟹ (&3 =' &4)))))

/-- Definitional equation for `zfcChoice`. -/
theorem zfcChoice_def : zfcChoice =
    ∀' ((∀' (memFormula (&1) (&0) ⟹ ∃' (memFormula (&2) (&1)))) ⟹ ∃' (
      (∀' (memFormula (&2) (&1) ⟹ ∃' (memFormula (&3) (&0) ⊓
          ∃' (memFormula (&4) (&3) ⊓ relKuratowskiPairFormula (2 : Fin 5) 3 4)))) ⊓
      (∀' (memFormula (&2) (&0) ⟹ ∃' (memFormula (&3) (&2) ⊓
          ∃' (memFormula (&4) (&1) ⊓ relKuratowskiPairFormula (4 : Fin 5) 2 3)))) ⊓
      (∀' ∀' ∀' ∀' ∀' (memFormula (&5) (&1) ⟹ memFormula (&6) (&1) ⟹
        relKuratowskiPairFormula (5 : Fin 7) 2 3 ⟹
        relKuratowskiPairFormula (6 : Fin 7) 2 4 ⟹ (&3 =' &4))))) := by rfl

/-- First-order $\mathrm{ZFC}$ set theory in `Language.setTheory`. -/
def zfcTheory : Language.setTheory.Theory :=
  kripkePlatekTheory ∪
    ({zfcPowerset, zfcInfinity, zfcChoice} : Set Language.setTheory.Sentence) ∪
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
      σ = zfcSeparationSentence k φ} ∪
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
      σ = zfcReplacementSentence k φ} ∪
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 1)),
      σ = zfcFoundationSentence k φ}

/-- Definitional equation for `zfcTheory`. -/
theorem zfcTheory_def : zfcTheory =
    kripkePlatekTheory ∪
      ({zfcPowerset, zfcInfinity, zfcChoice} : Set Language.setTheory.Sentence) ∪
      {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
        σ = zfcSeparationSentence k φ} ∪
      {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
        σ = zfcReplacementSentence k φ} ∪
      {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 1)),
        σ = zfcFoundationSentence k φ} := by rfl

/-- Membership characterization in `zfcTheory`. -/
theorem mem_zfcTheory_iff (σ : Language.setTheory.Sentence) :
    σ ∈ zfcTheory ↔
      σ ∈ kripkePlatekTheory ∨ σ = zfcPowerset ∨ σ = zfcInfinity ∨ σ = zfcChoice ∨
        (∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
          σ = zfcSeparationSentence k φ) ∨
        (∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
          σ = zfcReplacementSentence k φ) ∨
        (∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 1)),
          σ = zfcFoundationSentence k φ) := by
  rw [zfcTheory_def]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    or_assoc]

/-- Kripke–Platek set theory `kripkePlatekTheory` is contained in `zfcTheory`. -/
theorem kripkePlatekTheory_subset_zfcTheory : kripkePlatekTheory ⊆ zfcTheory := by
  rw [zfcTheory_def]; intro σ hσ; exact Or.inl (Or.inl (Or.inl (Or.inl hσ)))

end ZFCDefinitions

/-! ### 2. Realization Characterization of ZFC Formulas and Soundness in Standard Models -/

section RealizeHelpers

private lemma fin_snoc_default1 {α : Type*} (a : α) :
    Fin.snoc (default : Fin 0 → α) a = ![a] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_quad {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_five {α : Type*} (a b c d e f : α) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_six {α : Type*} (a b c d e f g : α) :
    Fin.snoc ![a, b, c, d, e, f] g = ![a, b, c, d, e, f, g] := by
  ext i; fin_cases i <;> rfl

private lemma realize_bvar_M {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i :=
  rfl

private lemma snoc_comp_remove0 {M : Type*} {k : ℕ} (p : Fin k → M) (x y : M) :
    (Fin.snoc (Fin.snoc p x) y ∘
      fun i : Fin (k + 1) ↦ if i.val < k then Fin.castSucc i else i.succ) = Fin.snoc p y := by
  ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp [j.isLt]) i

private lemma snoc_comp_remove1 {M : Type*} {k : ℕ} (p : Fin k → M) (a b z : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc p a) b) z ∘
      fun i : Fin (k + 2) ↦ if i.val < k + 1 then Fin.castSucc i else i.succ) =
      Fin.snoc (Fin.snoc p a) z := by
  ext i
  exact Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j) i

private lemma snoc_comp_remove2 {M : Type*} {k : ℕ} (p : Fin k → M) (a b x y : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p a) b) x) y ∘
      fun i : Fin (k + 3) ↦ if i.val < k + 1 then Fin.castSucc i else i.succ) =
      Fin.snoc (Fin.snoc (Fin.snoc p a) x) y := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases ?_ (fun r ↦ Fin.lastCases (by simp)
    (fun _ ↦ by simp) r) j) i
  have h2 : (Fin.last (k + 1)).castSucc.succ = (Fin.last (k + 2)).castSucc := rfl
  simp [h2]

private lemma snoc_comp_remove_k4 {M : Type*} {k : ℕ} (p : Fin k → M) (b y x z : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p b) y) x) z ∘
      fun i : Fin (k + 3) ↦ if i.val < k then Fin.castSucc i else i.succ) =
      Fin.snoc (Fin.snoc (Fin.snoc p y) x) z := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases ?_ (fun r ↦ Fin.lastCases ?_
    (fun _ ↦ by simp) r) j) i
  · have h : (Fin.last (k + 1)).castSucc.succ = (Fin.last (k + 2)).castSucc := Fin.ext rfl
    simp [h]
  · have h : (Fin.last k).castSucc.castSucc.succ = (Fin.last (k + 1)).castSucc.castSucc :=
      Fin.ext rfl
    simp [h]

private lemma snoc_comp_remove_k3 {M : Type*} {k : ℕ} (p : Fin k → M) (a x z : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc p a) x) z ∘
      fun i : Fin (k + 2) ↦ if i.val < k then Fin.castSucc i else i.succ) =
      Fin.snoc (Fin.snoc p x) z := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases ?_ (fun _ ↦ by simp) j) i
  have h : (Fin.last k).castSucc.succ = (Fin.last (k + 1)).castSucc := Fin.ext rfl
  simp [h]

private lemma snoc_comp_remove_k5 {M : Type*} {k : ℕ} (p : Fin k → M) (a b y x z : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p a) b) y) x) z ∘
      fun i : Fin (k + 4) ↦ if i.val < k then Fin.castSucc i else i.succ) =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p b) y) x) z := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases ?_ (fun r ↦ Fin.lastCases ?_
    (fun q ↦ Fin.lastCases ?_ (fun _ ↦ by simp) q) r) j) i
  · have h : (Fin.last (k + 2)).castSucc.succ = (Fin.last (k + 3)).castSucc := Fin.ext rfl
    simp [h]
  · have h : (Fin.last (k + 1)).castSucc.castSucc.succ =
        (Fin.last (k + 2)).castSucc.castSucc := Fin.ext rfl
    simp [h]
  · have h : (Fin.last k).castSucc.castSucc.castSucc.succ =
        (Fin.last (k + 1)).castSucc.castSucc.castSucc := Fin.ext rfl
    simp [h]

private lemma snoc_comp_remove_mid {M : Type*} {k : ℕ} (p : Fin k → M) (a x y₁ y₂ : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y₁) y₂ ∘
      fun i : Fin (k + 3) ↦ if i.val < k + 2 then Fin.castSucc i else i.succ) =
      Fin.snoc (Fin.snoc (Fin.snoc p a) x) y₂ := by
  ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

private lemma snoc3_castAdd {M : Type*} {k : ℕ} (xs : Fin k → M) (s t z : M) (i : Fin k) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs s) t) z : Fin (k + 3) → M) (i.castAdd 3) = xs i := by
  have h : (i.castAdd 3 : Fin (k + 3)) = i.castSucc.castSucc.castSucc := rfl
  rw [h]; simp only [Fin.snoc_castSucc]

private lemma snoc3_castAdd_last {M : Type*} {k : ℕ} (xs : Fin k → M) (s t z : M) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs s) t) z : Fin (k + 3) → M)
      (Fin.castAdd 2 (Fin.last k)) = s := by
  have h : (Fin.castAdd 2 (Fin.last k) : Fin (k + 3)) = (Fin.last k).castSucc.castSucc := rfl
  rw [h]; simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma realize_kpExtensionality_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ kpExtensionality) ↔
      ∀ x y : M, (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, x] ↔
        Structure.RelMap Language.setTheory.memSymb ![z, y]) → x = y := by
  rw [kpExtensionality_def]; simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_memFormula,
    BoundedFormula.realize_bdEqual, fin_snoc_default1, fin_snoc_single, fin_snoc_pair,
    realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

private lemma realize_kpEmptySet_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ kpEmptySet) ↔
      ∃ x : M, ∀ y : M, ¬ Structure.RelMap Language.setTheory.memSymb ![y, x] := by
  rw [kpEmptySet_def]; simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_not, realize_memFormula, fin_snoc_default1,
    fin_snoc_single, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma realize_kpPairing_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ kpPairing) ↔
      ∀ x y : M, ∃ p : M, ∀ z : M,
        Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ z = x ∨ z = y := by
  rw [kpPairing_def]; simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_memFormula, fin_snoc_default1, fin_snoc_single,
    fin_snoc_pair, fin_snoc_triple, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

private lemma realize_kpUnion_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ kpUnion) ↔
      ∀ x : M, ∃ u : M, ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, u] ↔
        ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] ∧
          Structure.RelMap Language.setTheory.memSymb ![z, y] := by
  rw [kpUnion_def]; simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_memFormula, fin_snoc_default1, fin_snoc_single, fin_snoc_pair, fin_snoc_triple,
    realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

end RealizeHelpers

section RealizeZFC

/-- Realization of `zfcPowerset` in an arbitrary `Language.setTheory`-structure `M`. -/
theorem realize_zfcPowerset_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ zfcPowerset) ↔
      ∀ x : M, ∃ p : M, ∀ z : M,
        Structure.RelMap Language.setTheory.memSymb ![z, p] ↔
          ∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, z] →
            Structure.RelMap Language.setTheory.memSymb ![w, x] := by
  rw [zfcPowerset_def]; simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_imp,
    realize_memFormula, fin_snoc_default1, fin_snoc_single, fin_snoc_pair, fin_snoc_triple,
    realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Realization of `zfcInfinity` in an arbitrary `Language.setTheory`-structure `M`. -/
theorem realize_zfcInfinity_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ zfcInfinity) ↔
      ∃ I : M, (∃ e : M, Structure.RelMap Language.setTheory.memSymb ![e, I] ∧
          ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, e]) ∧
        ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, I] →
          ∃ s : M, Structure.RelMap Language.setTheory.memSymb ![s, I] ∧
            ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, s] ↔
              Structure.RelMap Language.setTheory.memSymb ![z, x] ∨ z = x := by
  rw [zfcInfinity_def]; simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_not,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_memFormula, fin_snoc_default1, fin_snoc_single,
    fin_snoc_pair, fin_snoc_triple, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Realization of `zfcSeparationSentence k φ` in an arbitrary `Language.setTheory`-structure
`M`. -/
theorem realize_zfcSeparationSentence_iff (M : Type*) [Language.setTheory.Structure M]
    (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    (M ⊨ zfcSeparationSentence k φ) ↔
      ∀ (p : Fin k → M) (a : M), ∃ b : M, ∀ z : M,
        Structure.RelMap Language.setTheory.memSymb ![z, b] ↔
          Structure.RelMap Language.setTheory.memSymb ![z, a] ∧
            φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) z) := by
  rw [zfcSeparationSentence_def, kpSeparationSentence_def, Sentence.Realize,
    BoundedFormula.realize_alls, Subsingleton.elim (default : Empty → M) Empty.elim]
  refine forall_congr' fun _ ↦ ?_
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memFormula, realize_bvar_M, Fin.snoc_last,
    Fin.snoc_castSucc, realize_liftAt_one (Nat.le_succ (k + 1)), snoc_comp_remove1]

/-- Realization of `zfcCollectionSentence k φ` in an arbitrary `Language.setTheory`-structure
`M`. -/
theorem realize_zfcCollectionSentence_iff (M : Type*) [Language.setTheory.Structure M]
    (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    (M ⊨ zfcCollectionSentence k φ) ↔
      ∀ (p : Fin k → M) (a : M),
        (∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] →
          ∃ y : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y)) →
        ∃ b : M, ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] →
          ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, b] ∧
            φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y) := by
  rw [zfcCollectionSentence_def, kpCollectionSentence_def, Sentence.Realize,
    BoundedFormula.realize_alls, Subsingleton.elim (default : Empty → M) Empty.elim]
  refine forall_congr' fun _ ↦ ?_
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_bdAllMem,
    BoundedFormula.realize_ex, realize_bdExMem, realize_bvar_M, Fin.snoc_last,
    Fin.snoc_castSucc, realize_liftAt_one (show k + 1 ≤ k + 3 by omega), snoc_comp_remove2]

/-- Realization of `zfcReplacementSentence k φ` in an arbitrary `Language.setTheory`-structure
`M`. -/
theorem realize_zfcReplacementSentence_iff (M : Type*) [Language.setTheory.Structure M]
    (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    (M ⊨ zfcReplacementSentence k φ) ↔
      ∀ (p : Fin k → M) (a : M),
        (∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] →
          ∀ y₁ y₂ : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y₁) →
            φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y₂) → y₁ = y₂) →
        ∃ b : M, ∀ y : M,
          Structure.RelMap Language.setTheory.memSymb ![y, b] ↔
            ∃ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] ∧
              φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y) := by
  rw [zfcReplacementSentence_def, Sentence.Realize, BoundedFormula.realize_alls,
    Subsingleton.elim (default : Empty → M) Empty.elim]
  refine forall_congr' fun _ ↦ ?_
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_bdAllMem,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_bdExMem,
    BoundedFormula.realize_inf, realize_memFormula, BoundedFormula.realize_bdEqual,
    realize_bvar_M, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_comp_castSucc,
    realize_liftAt_one_self, realize_liftAt_one (show k + 2 ≤ k + 3 by omega),
    snoc_comp_remove_mid, realize_liftAt_one (show k ≤ k + 2 by omega), snoc_comp_remove_k3,
    realize_liftAt_one (show k ≤ k + 4 by omega), snoc_comp_remove_k5,
    realize_liftAt_one (show k ≤ k + 3 by omega), snoc_comp_remove_k4, exists_eq_left]

/-- Realization of `zfcFoundationSentence k φ` in an arbitrary `Language.setTheory`-structure
`M`. -/
theorem realize_zfcFoundationSentence_iff (M : Type*) [Language.setTheory.Structure M]
    (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    (M ⊨ zfcFoundationSentence k φ) ↔
      ∀ p : Fin k → M, (∃ x : M, φ.Realize Empty.elim (Fin.snoc p x)) →
        ∃ x : M, φ.Realize Empty.elim (Fin.snoc p x) ∧
          ∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
            ¬ φ.Realize Empty.elim (Fin.snoc p y) := by
  rw [zfcFoundationSentence_def, kpFoundationSentence_def, Sentence.Realize,
    BoundedFormula.realize_alls, Subsingleton.elim (default : Empty → M) Empty.elim]
  refine forall_congr' fun _ ↦ ?_
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bdAllMem, BoundedFormula.realize_not, realize_bvar_M, Fin.snoc_last,
    realize_liftAt_one (Nat.le_succ k), snoc_comp_remove0]

/-- Realization of `relKuratowskiPairFormula p a b` in an arbitrary
`Language.setTheory`-structure `M`. -/
theorem realize_relKuratowskiPairFormula_iff (M : Type*) [Language.setTheory.Structure M]
    {k : ℕ} (p a b : Fin k) (xs : Fin k → M) :
    (relKuratowskiPairFormula p a b).Realize Empty.elim xs ↔
      ∃ s t : M,
        (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, s] ↔ z = xs a) ∧
        (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, t] ↔
          z = xs a ∨ z = xs b) ∧
        (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, xs p] ↔ z = s ∨ z = t) := by
  rw [relKuratowskiPairFormula_def]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_memFormula, realize_bvar_M, Fin.snoc_last, Fin.snoc_castSucc, snoc3_castAdd,
    snoc3_castAdd_last, and_assoc]

private lemma sub_mem_iff {U : ZFSet.{u}} (x y : U.toSubstructure) :
    Structure.RelMap Language.setTheory.memSymb ![x, y] ↔ x.1 ∈ y.1 := by
  simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- On any set-induced substructure `U.toSubstructure`, `relKuratowskiPairFormula p a b` matches
`ZFSet.RelKuratowskiPair U`. -/
theorem realize_relKuratowskiPairFormula_substructure (U : ZFSet.{u}) {k : ℕ} (p a b : Fin k)
    (xs : Fin k → U.toSubstructure) :
    (relKuratowskiPairFormula p a b).Realize Empty.elim xs ↔
      ZFSet.RelKuratowskiPair U (xs p).1 (xs a).1 (xs b).1 := by
  rw [realize_relKuratowskiPairFormula_iff, ZFSet.relKuratowskiPair_def]; constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    exact ⟨s.1, s.2, t.1, t.2,
      fun z hz ↦ by simpa only [sub_mem_iff, Subtype.ext_iff] using hs ⟨z, hz⟩,
      fun z hz ↦ by simpa only [sub_mem_iff, Subtype.ext_iff] using ht ⟨z, hz⟩,
      fun z hz ↦ by simpa only [sub_mem_iff, Subtype.ext_iff] using hp ⟨z, hz⟩⟩
  · rintro ⟨s, hsU, t, htU, hs, ht, hp⟩
    exact ⟨⟨s, hsU⟩, ⟨t, htU⟩,
      fun z ↦ by simpa only [sub_mem_iff, Subtype.ext_iff] using hs z.1 z.2,
      fun z ↦ by simpa only [sub_mem_iff, Subtype.ext_iff] using ht z.1 z.2,
      fun z ↦ by simpa only [sub_mem_iff, Subtype.ext_iff] using hp z.1 z.2⟩

/-- Realization of `zfcChoice` in an arbitrary `Language.setTheory`-structure `M`. -/
theorem realize_zfcChoice_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ zfcChoice) ↔
      ∀ x : M, (∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
          ∃ z : M, Structure.RelMap Language.setTheory.memSymb ![z, y]) →
        ∃ f : M,
          (∀ p : M, Structure.RelMap Language.setTheory.memSymb ![p, f] →
            ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] ∧
              ∃ z : M, Structure.RelMap Language.setTheory.memSymb ![z, y] ∧ ∃ s t : M,
                (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, s] ↔ w = y) ∧
                (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, t] ↔
                  w = y ∨ w = z) ∧
                (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, p] ↔
                  w = s ∨ w = t)) ∧
          (∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
            ∃ z : M, Structure.RelMap Language.setTheory.memSymb ![z, y] ∧
              ∃ p : M, Structure.RelMap Language.setTheory.memSymb ![p, f] ∧ ∃ s t : M,
                (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, s] ↔ w = y) ∧
                (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, t] ↔
                  w = y ∨ w = z) ∧
                (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, p] ↔
                  w = s ∨ w = t)) ∧
          (∀ y z₁ z₂ p₁ p₂ : M,
            Structure.RelMap Language.setTheory.memSymb ![p₁, f] →
            Structure.RelMap Language.setTheory.memSymb ![p₂, f] →
            (∃ s t : M,
              (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, s] ↔ w = y) ∧
              (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, t] ↔ w = y ∨ w = z₁) ∧
              (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, p₁] ↔ w = s ∨ w = t)) →
            (∃ s t : M,
              (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, s] ↔ w = y) ∧
              (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, t] ↔ w = y ∨ w = z₂) ∧
              (∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, p₂] ↔ w = s ∨ w = t)) →
            z₁ = z₂) := by
  rw [zfcChoice_def]; simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_memFormula, realize_relKuratowskiPairFormula_iff,
    fin_snoc_default1, fin_snoc_single, fin_snoc_pair, fin_snoc_triple, fin_snoc_quad,
    fin_snoc_five, fin_snoc_six, realize_bvar_M, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
    Matrix.cons_val, and_assoc]

private lemma substructure_models_zfcSeparation {U : ZFSet.{u}}
    [ZFSet.IsGrothendieckUniverse U] (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    U.toSubstructure ⊨ zfcSeparationSentence k φ := by
  rw [realize_zfcSeparationSentence_iff]; intro p a
  let S : ZFSet.{u} := a.1.sep fun z ↦
    ∃ hz : z ∈ U, φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) ⟨z, hz⟩)
  refine ⟨⟨S, ZFSet.IsGrothendieckUniverse.sep_mem _ a.2⟩, fun z ↦ ?_⟩
  simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    S, ZFSet.mem_sep]
  exact ⟨fun ⟨hza, _, hφ⟩ ↦ ⟨hza, hφ⟩, fun ⟨hza, hφ⟩ ↦ ⟨hza, z.2, hφ⟩⟩

private lemma substructure_models_zfcCollection {U : ZFSet.{u}}
    [ZFSet.IsGrothendieckUniverse U] (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    U.toSubstructure ⊨ zfcCollectionSentence k φ := by
  classical
  rw [realize_zfcCollectionSentence_iff]; intro p a hcol
  let P (x : ZFSet.{u}) : Prop := ∃ hx : x ∈ U, ∃ y : U.toSubstructure,
    φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) ⟨x, hx⟩) y)
  let g : ZFSet.{u} → ZFSet.{u} := fun x ↦ if h : P x then (Classical.choose h.2).1 else ∅
  let b : ZFSet.{u} := @ZFSet.image g (Classical.allZFSetDefinable _) a.1
  have hbU : b ∈ U := by
    refine @ZFSet.IsGrothendieckUniverse.image_mem U _ g (Classical.allZFSetDefinable _) a.1 a.2
      fun x hxa ↦ ?_
    have hxU : x ∈ U := ZFSet.IsGrothendieckUniverse.isTransitive.mem_trans hxa a.2
    obtain ⟨y, hy⟩ := hcol ⟨x, hxU⟩ hxa; have hPx : P x := ⟨hxU, y, hy⟩
    simp only [g, hPx, ↓reduceDIte]; exact (Classical.choose hPx.2).2
  refine ⟨⟨b, hbU⟩, fun x hxa ↦ ?_⟩
  obtain ⟨y, hy⟩ := hcol x hxa; have hPx : P x.1 := ⟨x.2, y, hy⟩
  refine ⟨Classical.choose hPx.2, ?_, Classical.choose_spec hPx.2⟩
  simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, b,
    @ZFSet.mem_image g (Classical.allZFSetDefinable _)]
  exact ⟨x.1, hxa, by simp only [g, hPx, ↓reduceDIte]⟩

private lemma substructure_models_zfcFoundation {U : ZFSet.{u}} (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    U.toSubstructure ⊨ zfcFoundationSentence k φ := by
  rw [realize_zfcFoundationSentence_iff]; intro p ⟨x, hx⟩
  let S : Set ZFSet.{u} :=
    {z : ZFSet.{u} | ∃ hz : z ∈ U, φ.Realize Empty.elim (Fin.snoc p ⟨z, hz⟩)}
  obtain ⟨hmU, hφm⟩ := WellFounded.min_mem ZFSet.mem_wf S ⟨x.1, x.2, hx⟩
  exact ⟨⟨WellFounded.min ZFSet.mem_wf S ⟨x.1, x.2, hx⟩, hmU⟩, hφm,
    fun y hyx hφy ↦ WellFounded.not_lt_min ZFSet.mem_wf S ⟨y.2, hφy⟩ hyx⟩

private lemma sub_kpair_fwd {U : ZFSet.{u}} {p y z : U.toSubstructure}
    (h : ∃ s ∈ U, ∃ t ∈ U, (∀ w ∈ U, w ∈ s ↔ w = y.1) ∧
      (∀ w ∈ U, w ∈ t ↔ w = y.1 ∨ w = z.1) ∧ (∀ w ∈ U, w ∈ p.1 ↔ w = s ∨ w = t)) :
    ∃ s t : U.toSubstructure,
      (∀ w : U.toSubstructure, Structure.RelMap Language.setTheory.memSymb ![w, s] ↔ w = y) ∧
      (∀ w : U.toSubstructure,
        Structure.RelMap Language.setTheory.memSymb ![w, t] ↔ w = y ∨ w = z) ∧
      (∀ w : U.toSubstructure,
        Structure.RelMap Language.setTheory.memSymb ![w, p] ↔ w = s ∨ w = t) := by
  obtain ⟨s, hsU, t, htU, h1s, h1t, h1p⟩ := h
  exact ⟨⟨s, hsU⟩, ⟨t, htU⟩,
    fun w ↦ by simp only [sub_mem_iff, Subtype.ext_iff]; exact h1s w.1 w.2,
    fun w ↦ by simp only [sub_mem_iff, Subtype.ext_iff]; exact h1t w.1 w.2,
    fun w ↦ by simp only [sub_mem_iff, Subtype.ext_iff]; exact h1p w.1 w.2⟩

private lemma sub_kpair_bwd {U : ZFSet.{u}} {p y z : U.toSubstructure}
    (h : ∃ s t : U.toSubstructure,
      (∀ w : U.toSubstructure, Structure.RelMap Language.setTheory.memSymb ![w, s] ↔ w = y) ∧
      (∀ w : U.toSubstructure,
        Structure.RelMap Language.setTheory.memSymb ![w, t] ↔ w = y ∨ w = z) ∧
      (∀ w : U.toSubstructure,
        Structure.RelMap Language.setTheory.memSymb ![w, p] ↔ w = s ∨ w = t)) :
    ∃ s ∈ U, ∃ t ∈ U, (∀ w ∈ U, w ∈ s ↔ w = y.1) ∧
      (∀ w ∈ U, w ∈ t ↔ w = y.1 ∨ w = z.1) ∧ (∀ w ∈ U, w ∈ p.1 ↔ w = s ∨ w = t) := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  exact ⟨s.1, s.2, t.1, t.2,
    fun w hw ↦ by simpa only [sub_mem_iff, Subtype.ext_iff] using hs ⟨w, hw⟩,
    fun w hw ↦ by simpa only [sub_mem_iff, Subtype.ext_iff] using ht ⟨w, hw⟩,
    fun w hw ↦ by simpa only [sub_mem_iff, Subtype.ext_iff] using hp ⟨w, hw⟩⟩

/-- **Standard-model soundness for `zfcTheory`**: every uncountable Grothendieck universe
(`ZFSet.omega ∈ U`) is a model of `zfcTheory` as an induced `Language.setTheory`-substructure. -/
theorem models_zfcTheory_of_isGrothendieckUniverse {U : ZFSet.{u}}
    [ZFSet.IsGrothendieckUniverse U] (hω : ZFSet.omega.{u} ∈ U) :
    U.toSubstructure ⊨ zfcTheory := by
  classical
  have hZFC : ZFSet.SatisfiesZFC U :=
    ZFSet.satisfiesZFC_of_isGrothendieckUniverse_of_omega_mem hω
  rw [zfcTheory_def, Theory.model_iff]
  rintro σ ((((hKP | hfin) | ⟨k, φ, rfl⟩) | ⟨k, φ, rfl⟩) | ⟨k, φ, rfl⟩)
  · rw [kripkePlatekTheory_def] at hKP
    rcases hKP with (((h | ⟨k, φ, _, rfl⟩) | ⟨k, φ, _, rfl⟩) | ⟨k, φ, _, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl | rfl | rfl
      · rw [realize_kpExtensionality_iff]; intro x y hxy
        exact Subtype.ext (hZFC .extensionality x.1 x.2 y.1 y.2 fun z hz ↦ by
          simpa only [sub_mem_iff] using hxy ⟨z, hz⟩)
      · rw [realize_kpEmptySet_iff]
        exact ⟨⟨∅, ZFSet.IsGrothendieckUniverse.empty_mem_of_nonempty ⟨ZFSet.omega, hω⟩⟩,
          fun y hy ↦ ZFSet.notMem_empty y.1 hy⟩
      · rw [realize_kpPairing_iff]; intro x y
        obtain ⟨p, hpU, hp⟩ := hZFC .pairing x.1 x.2 y.1 y.2
        exact ⟨⟨p, hpU⟩, fun z ↦ by simpa only [sub_mem_iff, Subtype.ext_iff] using hp z.1 z.2⟩
      · rw [realize_kpUnion_iff]; intro x
        obtain ⟨u, huU, hu⟩ := hZFC .union x.1 x.2
        refine ⟨⟨u, huU⟩, fun z ↦ ?_⟩; simp only [sub_mem_iff, hu z.1 z.2]
        exact ⟨fun ⟨y, hyU, hyx, hzy⟩ ↦ ⟨⟨y, hyU⟩, hyx, hzy⟩,
          fun ⟨y, hyx, hzy⟩ ↦ ⟨y.1, y.2, hyx, hzy⟩⟩
    · exact substructure_models_zfcSeparation k φ
    · exact substructure_models_zfcCollection k φ
    · exact substructure_models_zfcFoundation k φ
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfin
    rcases hfin with rfl | rfl | rfl
    · rw [realize_zfcPowerset_iff]; intro x
      obtain ⟨p, hpU, hp⟩ := hZFC .powerset x.1 x.2
      refine ⟨⟨p, hpU⟩, fun z ↦ ?_⟩; simp only [sub_mem_iff, hp z.1 z.2]
      exact ⟨fun h w ↦ h w.1 w.2, fun h w hw ↦ h ⟨w, hw⟩⟩
    · rw [realize_zfcInfinity_iff]
      obtain ⟨I, hIU, ⟨e, heU, heI, he⟩, hstep⟩ := hZFC .infinity
      refine ⟨⟨I, hIU⟩, ⟨⟨e, heU⟩, heI, fun z hz ↦ he z.1 z.2 hz⟩, fun x hx ↦ ?_⟩
      obtain ⟨s, hsU, hsI, hs⟩ := hstep x.1 x.2 hx
      exact ⟨⟨s, hsU⟩, hsI,
        fun z ↦ by simpa only [sub_mem_iff, Subtype.ext_iff] using hs z.1 z.2⟩
    · rw [realize_zfcChoice_iff]; intro x hne
      obtain ⟨f, hfU, hf1, hf2, hf3⟩ := hZFC .choice x.1 x.2 fun y hyU hyx ↦ by
        obtain ⟨z, hz⟩ := hne ⟨y, hyU⟩ hyx; exact ⟨z.1, z.2, hz⟩
      refine ⟨⟨f, hfU⟩, fun p hpf ↦ ?_, fun y hyx ↦ ?_,
        fun y z₁ z₂ p₁ p₂ hp₁ hp₂ h1 h2 ↦ ?_⟩
      · obtain ⟨y, hyU, hyx, z, hzU, hzy, hpair⟩ := hf1 p.1 p.2 hpf
        exact ⟨⟨y, hyU⟩, hyx, ⟨z, hzU⟩, hzy, sub_kpair_fwd hpair⟩
      · obtain ⟨z, hzU, hzy, p, hpU, hpf, hpair⟩ := hf2 y.1 y.2 hyx
        exact ⟨⟨z, hzU⟩, hzy, ⟨p, hpU⟩, hpf, sub_kpair_fwd hpair⟩
      · exact Subtype.ext (hf3 y.1 y.2 z₁.1 z₁.2 z₂.1 z₂.2 p₁.1 p₁.2 p₂.1 p₂.2
          hp₁ hp₂ (sub_kpair_bwd h1) (sub_kpair_bwd h2))
  · exact substructure_models_zfcSeparation k φ
  · rw [realize_zfcReplacementSentence_iff]; intro p a hfunc
    let dom : ZFSet.{u} := a.1.sep fun x ↦
      ∃ hx : x ∈ U, ∃ y : U.toSubstructure,
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc p ⟨x, hx⟩) y)
    have hdomU : dom ∈ U := ZFSet.IsGrothendieckUniverse.sep_mem _ a.2
    let g : ZFSet.{u} → ZFSet.{u} := fun x ↦
      if h : ∃ hx : x ∈ U, ∃ y : U.toSubstructure,
          φ.Realize Empty.elim (Fin.snoc (Fin.snoc p ⟨x, hx⟩) y) then
        (Classical.choose h.2).1
      else ∅
    let b : ZFSet.{u} := @ZFSet.image g (Classical.allZFSetDefinable _) dom
    have hbU : b ∈ U := by
      refine @ZFSet.IsGrothendieckUniverse.image_mem U _ g (Classical.allZFSetDefinable _)
        dom hdomU fun x hxdom ↦ ?_
      have hex := (ZFSet.mem_sep.mp hxdom).2
      have hgx : g x = (Classical.choose hex.2).1 := by simp only [g, hex, ↓reduceDIte]
      rw [hgx]; exact (Classical.choose hex.2).2
    refine ⟨⟨b, hbU⟩, fun y ↦ ?_⟩
    simp only [sub_mem_iff, b, @ZFSet.mem_image g (Classical.allZFSetDefinable _)]
    constructor
    · rintro ⟨x, hxdom, hgxy⟩; obtain ⟨hxa, hex⟩ := ZFSet.mem_sep.mp hxdom
      have hgx : g x = (Classical.choose hex.2).1 := by simp only [g, hex, ↓reduceDIte]
      exact ⟨⟨x, hex.1⟩, hxa, (Subtype.ext (hgx ▸ hgxy)) ▸ Classical.choose_spec hex.2⟩
    · rintro ⟨x, hxa, hφ⟩
      have hex : ∃ hx : x.1 ∈ U, ∃ y' : U.toSubstructure,
          φ.Realize Empty.elim (Fin.snoc (Fin.snoc p ⟨x.1, hx⟩) y') := ⟨x.2, y, hφ⟩
      refine ⟨x.1, ZFSet.mem_sep.mpr ⟨hxa, hex⟩, ?_⟩
      have heq : Classical.choose hex.2 = y :=
        hfunc x hxa (Classical.choose hex.2) y (Classical.choose_spec hex.2) hφ
      exact (by simp only [g, hex, ↓reduceDIte] : g x.1 = (Classical.choose hex.2).1).trans
        (congrArg Subtype.val heq)
  · exact substructure_models_zfcFoundation k φ

/-- Unconditionally in `ZFSet.{u + 1}`, the universe-lifted stage `V_ (Ordinal.univ.{u, u + 1})`
models `zfcTheory`. -/
theorem vonNeumann_univ_models_zfcTheory :
    (ZFSet.vonNeumann Ordinal.univ.{u, u + 1}).toSubstructure ⊨ zfcTheory :=
  models_zfcTheory_of_isGrothendieckUniverse ZFSet.omega_mem_vonNeumann_univ

/-- First-order $\mathrm{ZFC}$ (`zfcTheory`) is satisfiable. -/
theorem zfcTheory_isSatisfiable : zfcTheory.IsSatisfiable :=
  @Theory.Model.isSatisfiable _ zfcTheory
    (ZFSet.vonNeumann Ordinal.univ.{0, 1}).toSubstructure
    ⟨⟨ZFSet.omega.{1}, ZFSet.omega_mem_vonNeumann_univ⟩⟩ _ vonNeumann_univ_models_zfcTheory.{0}

/-- First-order $\mathrm{ZFC}$ (`zfcTheory`) is syntactically consistent (`¬ zfcTheory.Provable ⊥`).
-/
theorem not_provable_bot_zfcTheory :
    ¬ zfcTheory.Provable (⊥ : Language.setTheory.Sentence) :=
  (Theory.isSatisfiable_iff_not_provable_bot zfcTheory).mp zfcTheory_isSatisfiable

end RealizeZFC

/-! ### 3. Effective Enumerability of ZFC -/

section ZFCIsRE

private lemma primrec_unpair1 : Primrec (fun n : ℕ ↦ n.unpair.1) :=
  Primrec.fst.comp Primrec.unpair

private lemma primrec_unpair2 : Primrec (fun n : ℕ ↦ n.unpair.2) :=
  Primrec.snd.comp Primrec.unpair

private lemma list_getD_range_map {α : Type*} (f : ℕ → α) (d : α) (c x : ℕ) :
    ((List.range c).map f).getD x d = if x < c then f x else d := by
  by_cases hx : x < c <;> simp [hx, List.getD_eq_getElem?_getD]

private def iffCode (c₁ c₂ : ℕ) : ℕ := andCode (impCode c₁ c₂) (impCode c₂ c₁)

private lemma primrec₂_iffCode : Primrec₂ iffCode :=
  (primrec₂_andCode.comp (primrec₂_impCode.comp Primrec.fst Primrec.snd)
    (primrec₂_impCode.comp Primrec.snd Primrec.fst)).to₂

private def setVarCode (j : ℕ) : ℕ := varCode (2 * j + 1)

private lemma primrec_setVarCode : Primrec setVarCode :=
  primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))

private def setMemCode (c₁ c₂ : ℕ) : ℕ := relCode 2 0 (Encodable.encode [c₁, c₂])

private lemma primrec₂_setMemCode : Primrec₂ setMemCode :=
  (primrec_relCode.comp (((Primrec.const 2).pair (Primrec.const 0)).pair
    (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

private lemma encodeBoundedFormula_memFormula {k : ℕ}
    (t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (memFormula t₁ t₂) = setMemCode (encodeTerm t₁) (encodeTerm t₂) := by
  rw [memFormula_def, encodeBoundedFormula_rel, encodeRel_setTheory_memSymb]; rfl

private def setBdAllMemCode (j k body : ℕ) : ℕ :=
  allCode (impCode (setMemCode (setVarCode k) (setVarCode j)) body)

private lemma primrec_setBdAllMemCode :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ setBdAllMemCode q.1.1 q.1.2 q.2 :=
  primrec_allCode.comp (primrec₂_impCode.comp (primrec₂_setMemCode.comp
    (primrec_setVarCode.comp (Primrec.snd.comp Primrec.fst))
    (primrec_setVarCode.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)

private def setBdExMemCode (j k body : ℕ) : ℕ := negCode (setBdAllMemCode j k (negCode body))

private lemma primrec_setBdExMemCode :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ setBdExMemCode q.1.1 q.1.2 q.2 :=
  primrec_negCode.comp (primrec_setBdAllMemCode.comp (Primrec.fst.pair
    (primrec_negCode.comp Primrec.snd)))

private lemma encodeBoundedFormula_bdAllMem_bvar {k : ℕ} (j : Fin k)
    (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    encodeBoundedFormula (bdAllMem (&j) ψ) =
      setBdAllMemCode j.val k (encodeBoundedFormula ψ) := by
  rw [bdAllMem_def, encodeBoundedFormula_all, encodeBoundedFormula_imp,
    encodeBoundedFormula_rel, encodeRel_setTheory_memSymb]; rfl

private lemma encodeBoundedFormula_bdExMem_bvar {k : ℕ} (j : Fin k)
    (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    encodeBoundedFormula (bdExMem (&j) ψ) =
      setBdExMemCode j.val k (encodeBoundedFormula ψ) := by
  rw [bdExMem_def, encodeBoundedFormula_not, encodeBoundedFormula_bdAllMem_bvar,
    encodeBoundedFormula_not]; rfl

private def allsCode (k c : ℕ) : ℕ := Nat.rec c (fun _ acc ↦ allCode acc) k

private lemma primrec₂_allsCode : Primrec₂ allsCode :=
  (Primrec.nat_rec' Primrec.fst Primrec.snd
    (primrec_allCode.comp (Primrec.snd.comp Primrec.snd)).to₂).to₂

private lemma encodeBoundedFormula_alls :
    ∀ {k : ℕ} (φ : Language.setTheory.BoundedFormula Empty k),
      encodeBoundedFormula φ.alls = allsCode k (encodeBoundedFormula φ)
  | 0, _ => rfl
  | k + 1, φ => by
    have hind : ∀ m c, allsCode m (allCode c) = allCode (allsCode m c) := fun m c ↦ by
      induction m with | zero => rfl | succ m ih => exact congrArg allCode ih
    change encodeBoundedFormula φ.all.alls = allCode (allsCode k (encodeBoundedFormula φ))
    rw [encodeBoundedFormula_alls φ.all, encodeBoundedFormula_all, hind]

private def liftAtSetTermCode (m c : ℕ) : ℕ :=
  match c.unpair.1 with
  | 0 => if c.unpair.2 % 2 = 1 then
      varCode (if c.unpair.2 / 2 < m then c.unpair.2 else 2 * (c.unpair.2 / 2 + 1) + 1)
    else c
  | _ => c

private lemma primrec₂_liftAtSetTermCode : Primrec₂ liftAtSetTermCode := by
  let htag := primrec_unpair1.comp (Primrec.snd (α := ℕ) (β := ℕ))
  let hbody := primrec_unpair2.comp (Primrec.snd (α := ℕ) (β := ℕ))
  let hdiv := Primrec.nat_div.comp hbody (Primrec.const 2)
  let hbr := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hbody (Primrec.const 2)) (Primrec.const 1))
    (primrec_varCode.comp (Primrec.ite (Primrec.nat_lt.comp hdiv Primrec.fst) hbody
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hdiv)))))
    Primrec.snd
  exact (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hbr Primrec.snd).to₂.of_eq
    fun _ c ↦ by rcases h : c.unpair.1 with _ | _ <;> simp [liftAtSetTermCode, h]

private lemma liftAtSetTermCode_encodeTerm {k m : ℕ}
    (t : Language.setTheory.Term (Empty ⊕ Fin k)) :
    liftAtSetTermCode m (encodeTerm t) = encodeTerm (t.liftAt 1 m) := by
  cases t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rw [liftAtSetTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair]
    have ho : Encodable.encode (Sum.inr i : Empty ⊕ Fin k) = 2 * i.val + 1 := rfl
    simp only [ho, Nat.mul_add_mod_self_left, Nat.mod_succ, ↓reduceIte,
      show (2 * i.val + 1) / 2 = i.val by omega, Term.liftAt, Term.relabel, Sum.map_inr]
    split_ifs <;> rfl
  | func f _ => exact f.elim

private def liftAtSetFormulaCode (m c : ℕ) : ℕ :=
  let b := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (liftAtSetTermCode m b.unpair.1) (liftAtSetTermCode m b.unpair.2)
  | 2 => relCode b.unpair.1 b.unpair.2.unpair.1
      (Encodable.encode ((Denumerable.ofNat (List ℕ) b.unpair.2.unpair.2).map
        (liftAtSetTermCode m)))
  | 3 => impCode (if _ : b.unpair.1 < c then liftAtSetFormulaCode m b.unpair.1 else 0)
      (if _ : b.unpair.2 < c then liftAtSetFormulaCode m b.unpair.2 else 0)
  | 4 => allCode (if _ : b < c then liftAtSetFormulaCode m b else 0)
  | _ => c
termination_by c

private lemma primrec₂_liftAtSetFormulaCode : Primrec₂ liftAtSetFormulaCode := by
  let hm : Primrec fun p : ℕ × List ℕ ↦ p.1 := Primrec.fst
  let hc : Primrec fun p : ℕ × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  let htag := primrec_unpair1.comp hc; let hbody := primrec_unpair2.comp hc
  let hb1 := primrec_unpair1.comp hbody; let hb2 := primrec_unpair2.comp hbody
  let heq := primrec₂_equalCode.comp (primrec₂_liftAtSetTermCode.comp hm hb1)
    (primrec₂_liftAtSetTermCode.comp hm hb2)
  let hl := (Primrec.ofNat (List ℕ)).comp (primrec_unpair2.comp hb2)
  let hmap := Primrec.list_map hl
    (primrec₂_liftAtSetTermCode.comp (hm.comp Primrec.fst) Primrec.snd).to₂
  let hrel := primrec_relCode.comp
    ((hb1.pair (primrec_unpair1.comp hb2)).pair (Primrec.encode.comp hmap))
  let himp := primrec₂_impCode.comp
    ((Primrec.list_getD 0).comp Primrec.snd hb1) ((Primrec.list_getD 0).comp Primrec.snd hb2)
  let hall := primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.snd hbody)
  let hstep := (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hc
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heq
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrel
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himp
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hall hc)))))).to₂
  refine Primrec.nat_strong_rec liftAtSetFormulaCode hstep fun m c ↦ ?_
  conv_rhs => rw [liftAtSetFormulaCode]
  simp only [List.length_map, List.length_range, Option.some.injEq, list_getD_range_map]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;> simp

private lemma liftAtSetFormulaCode_encodeBoundedFormula {k m : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty k) :
    liftAtSetFormulaCode m (encodeBoundedFormula φ) = encodeBoundedFormula (φ.liftAt 1 m) := by
  induction φ with
  | falsum =>
    rw [liftAtSetFormulaCode, encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair]; rfl
  | equal t₁ t₂ =>
    rw [liftAtSetFormulaCode, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair, liftAtSetTermCode_encodeTerm, liftAtSetTermCode_encodeTerm]
    rfl
  | rel R ts =>
    rw [liftAtSetFormulaCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
    dsimp only; simp only [Nat.unpair_pair, Denumerable.ofNat_encode, BoundedFormula.liftAt,
      mapTermRel, List.map_ofFn]
    congr 2; exact congrArg List.ofFn (funext fun i ↦ liftAtSetTermCode_encodeTerm (ts i))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [liftAtSetFormulaCode, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    have h₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have h₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    simp only [impCode_def] at h₁ h₂; simp only [h₁, h₂, ↓reduceDIte, ih₁, ih₂]; rfl
  | all φ ih =>
    rw [liftAtSetFormulaCode, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
    dsimp only; have hlt := lt_allCode (encodeBoundedFormula φ); simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte, ih]
    change allCode (encodeBoundedFormula (φ.liftAt 1 m)) =
      encodeBoundedFormula (((φ.liftAt 1 m).castLE _).all)
    rw [encodeBoundedFormula_all, encodeBoundedFormula_castLE]

private def liftAtSet2 (n k c : ℕ) : ℕ :=
  liftAtSetFormulaCode (k + n) (liftAtSetFormulaCode k c)

private lemma primrec₂_liftAtSet2 (n : ℕ) : Primrec₂ (liftAtSet2 n) :=
  (primrec₂_liftAtSetFormulaCode.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const n))
    (primrec₂_liftAtSetFormulaCode.comp Primrec.fst Primrec.snd)).to₂

private def liftAtSet3 (k c : ℕ) : ℕ :=
  liftAtSetFormulaCode k (liftAtSetFormulaCode k (liftAtSetFormulaCode k c))

private lemma primrec₂_liftAtSet3 : Primrec₂ liftAtSet3 :=
  (primrec₂_liftAtSetFormulaCode.comp Primrec.fst
    (primrec₂_liftAtSetFormulaCode.comp Primrec.fst
      (primrec₂_liftAtSetFormulaCode.comp Primrec.fst Primrec.snd))).to₂

private def zfcSepSchemaCode (k c : ℕ) : ℕ :=
  allsCode k (allCode (exCode (allCode (iffCode
    (setMemCode (setVarCode (k + 2)) (setVarCode (k + 1)))
    (andCode (setMemCode (setVarCode (k + 2)) (setVarCode k))
      (liftAtSetFormulaCode (k + 1) c))))))

private def zfcRepUniqCode (k c : ℕ) : ℕ :=
  setBdAllMemCode k (k + 1) (allCode (allCode
    (impCode (liftAtSet2 3 k c) (impCode (liftAtSet2 2 k c)
      (equalCode (setVarCode (k + 2)) (setVarCode (k + 3)))))))

private def zfcRepImgCode (k c : ℕ) : ℕ :=
  exCode (allCode (iffCode (setMemCode (setVarCode (k + 2)) (setVarCode (k + 1)))
    (setBdExMemCode k (k + 3) (exCode (andCode
      (equalCode (setVarCode (k + 4)) (setVarCode (k + 2))) (liftAtSet3 k c))))))

private def zfcRepSchemaCode (k c : ℕ) : ℕ :=
  allsCode k (allCode (impCode (zfcRepUniqCode k c) (zfcRepImgCode k c)))

private def zfcFoundSchemaCode (k c : ℕ) : ℕ :=
  allsCode k (impCode (exCode c)
    (exCode (andCode c (setBdAllMemCode k (k + 1) (negCode (liftAtSetFormulaCode k c))))))

private lemma primrec₂_zfcSepSchemaCode : Primrec₂ zfcSepSchemaCode := by
  let a := Primrec.fst (α := ℕ) (β := ℕ); let b := Primrec.snd (α := ℕ) (β := ℕ)
  let s (n : ℕ) := primrec_setVarCode.comp (Primrec.nat_add.comp a (Primrec.const n))
  refine (primrec₂_allsCode.comp a (primrec_allCode.comp (primrec_exCode.comp
    (primrec_allCode.comp (primrec₂_iffCode.comp (primrec₂_setMemCode.comp (s 2) (s 1))
      (primrec₂_andCode.comp (primrec₂_setMemCode.comp (s 2) (primrec_setVarCode.comp a))
        (primrec₂_liftAtSetFormulaCode.comp (Primrec.nat_add.comp a (Primrec.const 1))
          b))))))).to₂.of_eq fun _ _ ↦ ?_
  rw [zfcSepSchemaCode]

private lemma primrec₂_zfcRepUniqCode : Primrec₂ zfcRepUniqCode := by
  let a := Primrec.fst (α := ℕ) (β := ℕ); let b := Primrec.snd (α := ℕ) (β := ℕ)
  let s (n : ℕ) := primrec_setVarCode.comp (Primrec.nat_add.comp a (Primrec.const n))
  refine (primrec_setBdAllMemCode.comp
    ((a.pair (Primrec.nat_add.comp a (Primrec.const 1))).pair
      (primrec_allCode.comp (primrec_allCode.comp (primrec₂_impCode.comp
        ((primrec₂_liftAtSet2 3).comp a b) (primrec₂_impCode.comp
          ((primrec₂_liftAtSet2 2).comp a b)
          (primrec₂_equalCode.comp (s 2) (s 3)))))))).to₂.of_eq fun _ _ ↦ ?_
  rw [zfcRepUniqCode]

private lemma primrec₂_zfcRepImgCode : Primrec₂ zfcRepImgCode := by
  let a := Primrec.fst (α := ℕ) (β := ℕ); let b := Primrec.snd (α := ℕ) (β := ℕ)
  let s (n : ℕ) := primrec_setVarCode.comp (Primrec.nat_add.comp a (Primrec.const n))
  refine (primrec_exCode.comp (primrec_allCode.comp (primrec₂_iffCode.comp
    (primrec₂_setMemCode.comp (s 2) (s 1))
    (primrec_setBdExMemCode.comp ((a.pair (Primrec.nat_add.comp a (Primrec.const 3))).pair
      (primrec_exCode.comp (primrec₂_andCode.comp (primrec₂_equalCode.comp (s 4) (s 2))
        (primrec₂_liftAtSet3.comp a b)))))))).to₂.of_eq fun _ _ ↦ ?_
  rw [zfcRepImgCode]

private lemma primrec₂_zfcRepSchemaCode : Primrec₂ zfcRepSchemaCode := by
  let a := Primrec.fst (α := ℕ) (β := ℕ); let b := Primrec.snd (α := ℕ) (β := ℕ)
  refine (primrec₂_allsCode.comp a (primrec_allCode.comp (primrec₂_impCode.comp
    (primrec₂_zfcRepUniqCode.comp a b) (primrec₂_zfcRepImgCode.comp a b)))).to₂.of_eq
    fun _ _ ↦ ?_
  rw [zfcRepSchemaCode]

private lemma primrec₂_zfcFoundSchemaCode : Primrec₂ zfcFoundSchemaCode := by
  let a := Primrec.fst (α := ℕ) (β := ℕ); let b := Primrec.snd (α := ℕ) (β := ℕ)
  refine (primrec₂_allsCode.comp a (primrec₂_impCode.comp (primrec_exCode.comp b)
    (primrec_exCode.comp (primrec₂_andCode.comp b (primrec_setBdAllMemCode.comp
      ((a.pair (Primrec.nat_add.comp a (Primrec.const 1))).pair (primrec_negCode.comp
        (primrec₂_liftAtSetFormulaCode.comp a b)))))))).to₂.of_eq fun _ _ ↦ ?_
  rw [zfcFoundSchemaCode]

private lemma zfcSepSchemaCode_eq (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    zfcSepSchemaCode k (encodeBoundedFormula φ) =
      encodeSentence (zfcSeparationSentence k φ) := by
  simp only [zfcSepSchemaCode, zfcSeparationSentence_def, kpSeparationSentence_def,
    encodeSentence_def, encodeFormula_def, encodeBoundedFormula_alls, encodeBoundedFormula_all,
    encodeBoundedFormula_ex, iffCode, BoundedFormula.iff, encodeBoundedFormula_inf,
    encodeBoundedFormula_imp, encodeBoundedFormula_memFormula,
    liftAtSetFormulaCode_encodeBoundedFormula]; rfl

private lemma zfcRepSchemaCode_eq (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    zfcRepSchemaCode k (encodeBoundedFormula φ) =
      encodeSentence (zfcReplacementSentence k φ) := by
  simp only [zfcRepSchemaCode, zfcRepUniqCode, zfcRepImgCode, liftAtSet2, liftAtSet3,
    zfcReplacementSentence_def, encodeSentence_def, encodeFormula_def, encodeBoundedFormula_alls,
    encodeBoundedFormula_all, encodeBoundedFormula_imp, encodeBoundedFormula_bdAllMem_bvar,
    encodeBoundedFormula_bdEqual, encodeBoundedFormula_ex, iffCode, BoundedFormula.iff,
    encodeBoundedFormula_inf, encodeBoundedFormula_memFormula, encodeBoundedFormula_bdExMem_bvar,
    liftAtSetFormulaCode_encodeBoundedFormula]; rfl

private lemma zfcFoundSchemaCode_eq (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    zfcFoundSchemaCode k (encodeBoundedFormula φ) =
      encodeSentence (zfcFoundationSentence k φ) := by
  simp only [zfcFoundSchemaCode, zfcFoundationSentence_def, kpFoundationSentence_def,
    encodeSentence_def, encodeFormula_def, encodeBoundedFormula_alls, encodeBoundedFormula_imp,
    encodeBoundedFormula_ex, encodeBoundedFormula_inf, encodeBoundedFormula_bdAllMem_bvar,
    encodeBoundedFormula_not, liftAtSetFormulaCode_encodeBoundedFormula]; rfl

private lemma rePred_schema_unrestricted {r : ℕ}
    (f : ∀ k : ℕ, Language.setTheory.BoundedFormula Empty (k + r) → Language.setTheory.Sentence)
    (code : ℕ → ℕ → ℕ) (hcode : Primrec₂ code)
    (hcode_eq : ∀ k (φ : Language.setTheory.BoundedFormula Empty (k + r)),
      code k (encodeBoundedFormula φ) = encodeSentence (f k φ)) : Theory.IsRE
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + r)), σ = f k φ} := by
  classical
  have hk : Computable fun p : ℕ × ℕ ↦ p.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hc : Computable fun p : ℕ × ℕ ↦ p.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hp1 : ComputablePred fun p : ℕ × ℕ ↦
      isBoundedFormulaCode Language.setTheory (p.2.unpair.1 + r) p.2.unpair.2 :=
    Computable.computablePred
      ((computablePred_isBoundedFormulaCode Language.setTheory).decide.comp
        ((Primrec.nat_add.to_comp.comp hk (Computable.const r)).pair hc))
  have hp2 : ComputablePred fun p : ℕ × ℕ ↦ code p.2.unpair.1 p.2.unpair.2 = p.1 :=
    Computable.computablePred (Primrec.eq.decide.to_comp.comp
      (hcode.to_comp.comp hk hc) Computable.fst)
  refine (ComputablePred.rePred_exists (p := fun c w ↦
      isBoundedFormulaCode Language.setTheory (w.unpair.1 + r) w.unpair.2 ∧
        code w.unpair.1 w.unpair.2 = c) (ComputablePred.and hp1 hp2)).of_eq fun c ↦ ?_
  rw [theoryCodes_iff]
  exact ⟨fun ⟨w, ⟨φ, hφ⟩, hceq⟩ ↦
      ⟨f w.unpair.1 φ, ⟨w.unpair.1, φ, rfl⟩, by rw [← hcode_eq, hφ, hceq]⟩,
    fun ⟨_, ⟨k, φ, rfl⟩, hc'⟩ ↦ by
      subst hc'; exact ⟨Nat.pair k (encodeBoundedFormula φ),
        by simpa only [Nat.unpair_pair] using ⟨φ, rfl⟩,
        by simp only [Nat.unpair_pair, hcode_eq]⟩⟩

/-- First-order $\mathrm{ZFC}$ is recursively enumerable (`Theory.IsRE`). -/
theorem zfcTheory_isRE : zfcTheory.IsRE := by
  rw [zfcTheory_def]
  have hfin : Theory.IsRE ({zfcPowerset, zfcInfinity, zfcChoice} :
      Set Language.setTheory.Sentence) := Theory.IsRE.of_finite (by simp)
  exact (((kripkePlatekTheory_isRE.union hfin).union
    (rePred_schema_unrestricted zfcSeparationSentence zfcSepSchemaCode
      primrec₂_zfcSepSchemaCode zfcSepSchemaCode_eq)).union
    (rePred_schema_unrestricted zfcReplacementSentence zfcRepSchemaCode
      primrec₂_zfcRepSchemaCode zfcRepSchemaCode_eq)).union
    (rePred_schema_unrestricted zfcFoundationSentence zfcFoundSchemaCode
      primrec₂_zfcFoundSchemaCode zfcFoundSchemaCode_eq)

end ZFCIsRE

/-! ### 4. Membership and Separation Witnesses -/

section ZFCWitnesses

/-- The Power Set axiom `zfcPowerset` belongs to `zfcTheory`. -/
theorem zfcPowerset_mem_zfcTheory : zfcPowerset ∈ zfcTheory := by
  rw [zfcTheory_def]
  exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_insert _ _))))

/-- The Axiom of Infinity `zfcInfinity` belongs to `zfcTheory`. -/
theorem zfcInfinity_mem_zfcTheory : zfcInfinity ∈ zfcTheory := by
  rw [zfcTheory_def]
  exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))

/-- The Axiom of Choice `zfcChoice` belongs to `zfcTheory`. -/
theorem zfcChoice_mem_zfcTheory : zfcChoice ∈ zfcTheory := by
  rw [zfcTheory_def]
  exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))))))

/-- The hereditarily finite universe `V_ Ordinal.omega0` does not model `zfcInfinity`. -/
theorem not_vonNeumann_omega0_models_zfcInfinity :
    ¬ ((ZFSet.vonNeumann Ordinal.omega0.{u}).toSubstructure ⊨ zfcInfinity) := by
  intro hinf
  rw [realize_zfcInfinity_iff] at hinf
  rcases hinf with ⟨I, ⟨e, heI, he⟩, hstep⟩
  refine ZFSet.not_satisfiesZFCAxiom_vonNeumann_omega0_infinity.{u} ?_
  refine ⟨I.1, I.2, ⟨e.1, e.2, (sub_mem_iff e I).mp heI, fun z hz hze ↦ ?_⟩,
    fun x hx hxI ↦ ?_⟩
  · exact he ⟨z, hz⟩ ((sub_mem_iff ⟨z, hz⟩ e).mpr hze)
  · obtain ⟨s, hsI, hs⟩ := hstep ⟨x, hx⟩ ((sub_mem_iff ⟨x, hx⟩ I).mpr hxI)
    refine ⟨s.1, s.2, (sub_mem_iff s I).mp hsI, fun z hz ↦ ?_⟩
    simpa only [sub_mem_iff, Subtype.ext_iff] using hs ⟨z, hz⟩

/-- The hereditarily finite universe `V_ Ordinal.omega0` does not model `zfcTheory`. -/
theorem not_vonNeumann_omega0_models_zfcTheory :
    ¬ ((ZFSet.vonNeumann Ordinal.omega0.{u}).toSubstructure ⊨ zfcTheory) := fun h ↦
  not_vonNeumann_omega0_models_zfcInfinity (h.realize_of_mem _ zfcInfinity_mem_zfcTheory)

end ZFCWitnesses

end FirstOrder.SetTheory
