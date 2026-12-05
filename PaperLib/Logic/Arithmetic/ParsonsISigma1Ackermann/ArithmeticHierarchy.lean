module

public import PaperLib.ModelTheory.Decidability.ProofSystem
public import PaperLib.ModelTheory.SequentialTheory.ISigma1
public import Mathlib.Computability.Ackermann

import PaperLib.ModelTheory.Arithmetic.EndExtension
import PaperLib.ModelTheory.Arithmetic.GodelCoding
import PaperLib.ModelTheory.Arithmetic.NonstandardModel
import PaperLib.ModelTheory.Arithmetic.PeanoTheory
import PaperLib.ModelTheory.Arithmetic.RobinsonSemiring
import PaperLib.ModelTheory.Arithmetic.SemiringLanguage
import PaperLib.ModelTheory.SequentialTheory.ExpCoding
import PaperLib.ModelTheory.SequentialTheory.Hierarchy
import PaperLib.ModelTheory.SequentialTheory.IDelta0Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Godel.GodelBetaFunction
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.ModelTheory.Semantics

/-!
# Induction and Collection Hierarchy and Ackermann–Péter Totality in $\mathrm{I}\Sigma_2$

Develops the induction and collection hierarchy over `FirstOrder.Language.arithmetic` and proves
totality of the Ackermann–Péter function in $\mathrm{I}\Sigma_2$ under standard Lean axioms:
1. **Induction and collection schemas**: `sigmaInductionSchema`, `piInductionSchema`,
   `iSigmaTheory`, `iPiTheory`, `collectionSentence`, `sigmaCollectionSchema`, `bSigmaTheory`,
   dual induction ($\mathrm{I}\Sigma_n \leftrightarrow \mathrm{I}\Pi_n$),
   $\mathrm{I}\Sigma_n \models \mathrm{B}\Sigma_n$ ($n \ge 1$), Hájek–Pudlák
   $\mathrm{B}\Sigma_2 \models \mathrm{I}\Sigma_1$, exponentiation in $\mathrm{I}\Sigma_1$,
   syntactic schema inclusions $\mathrm{I}\Delta_0 \subseteq \mathrm{B}\Sigma_1$,
   $\mathrm{I}\Sigma_1 \subseteq \mathrm{B}\Sigma_2 \models \mathrm{I}\Sigma_1$,
   $\mathrm{I}\Sigma_2 \models \mathrm{B}\Sigma_2$, and semantic separation
   $\mathrm{I}\Delta_0 \not\models \mathrm{I}\Sigma_1$.
2. **Ackermann–Péter totality in $\mathrm{I}\Sigma_2$**: `ackTraceFormula`, `ackGraphFormula`,
   `existsUnique_ackGraphFormula_of_models_iSigma2`, `ackGraphFormula_nat_iff`,
   `ackTotalSentence`, `ackDiagTotalSentence`, and `hilbertProves_ackDiagTotalSentence_iSigma2`.
-/

public section

namespace Logic.ParsonsGLDialectica

open FirstOrder Language Structure BoundedFormula FirstOrder.Arithmetic

private abbrev ATerm (k : ℕ) := Language.arithmetic.Term (Empty ⊕ Fin k)

private abbrev AForm (k : ℕ) := Language.arithmetic.BoundedFormula Empty k

private abbrev bf {M : Type*} [Language.arithmetic.Structure M] (c i r : M) : Prop :=
  betaFormula.Realize Empty.elim ![c, i, r]

private abbrev pf {M : Type*} [Language.arithmetic.Structure M] (a b c : M) : Prop :=
  pairFormula.Realize Empty.elim ![a, b, c]

section HierarchySchemas

private lemma rsub {M : Type*} [Language.arithmetic.Structure M] {k m : ℕ} (φ : AForm k)
    (σ : Fin k → ATerm m) {xs : Fin m → M} {ys : Fin k → M}
    (h : ∀ i, (σ i).realize (Sum.elim Empty.elim xs) = ys i) :
    (φ.substBound σ).Realize Empty.elim xs ↔ φ.Realize Empty.elim ys := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (funext h))

private lemma rvar {M : Type*} [Language.arithmetic.Structure M] {n : ℕ} (xs : Fin n → M)
    (i : Fin n) : Term.realize (Sum.elim Empty.elim xs) (&i : ATerm n) = xs i := rfl

private lemma rsub2 {M : Type*} [Language.arithmetic.Structure M] {n : ℕ} (φ : AForm 2)
    (t₀ t₁ : ATerm n) (xs : Fin n → M) : (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := rsub φ _ (fun k ↦ by fin_cases k <;> rfl)

private lemma rsub3 {M : Type*} [Language.arithmetic.Structure M] {n : ℕ} (φ : AForm 3)
    (t₀ t₁ t₂ : ATerm n) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs)] := rsub φ _ (fun k ↦ by fin_cases k <;> rfl)

private lemma rsub5 {M : Type*} [Language.arithmetic.Structure M] {n : ℕ} (φ : AForm 5)
    (t₀ t₁ t₂ t₃ t₄ : ATerm n) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃, t₄]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs),
        t₄.realize (Sum.elim Empty.elim xs)] := rsub φ _ (fun k ↦ by fin_cases k <;> rfl)

private lemma d0_eq {k : ℕ} (a b : ATerm k) : (a =' b).IsOrderDelta0 :=
  (BoundedFormula.IsAtomic.equal a b).isOrderDelta0

private lemma d0_le {k : ℕ} (a b : ATerm k) : (a.le b).IsOrderDelta0 :=
  (BoundedFormula.IsAtomic.rel leSymb ![a, b]).isOrderDelta0

private lemma d0_lt {k : ℕ} (a b : ATerm k) : (a.lt b).IsOrderDelta0 :=
  (d0_le a b).inf (d0_le b a).not

private lemma isArithDepth_substBound {L : Language} [L.IsOrdered] {α : Type*} :
    ∀ {n m d : ℕ} {φ : L.BoundedFormula α n} (σ : Fin n → L.Term (α ⊕ Fin m)),
      (φ.IsArithSigma d → (φ.substBound σ).IsArithSigma d) ∧
      (φ.IsArithPi d → (φ.substBound σ).IsArithPi d) := by
  have hc : ∀ {n m : ℕ} (φ : L.BoundedFormula α n) (σ : Fin n → L.Term (α ⊕ Fin m)),
      (arithDepth (φ.substBound σ)).1 ≤ (arithDepth φ).1 ∧
      (arithDepth (φ.substBound σ)).2 ≤ (arithDepth φ).2 := by
    intro n m φ; induction φ generalizing m with
    | falsum | equal _ _ | rel _ _ => intro _; simp [arithDepth, substBound, collapseDepth]
    | imp φ₁ φ₂ ih₁ ih₂ =>
      intro σ; by_cases hs : ((φ₁.imp φ₂).substBound σ).IsOrderDelta0
      · simp [arithDepth, collapseDepth_of _ hs]
      · by_cases hd : (φ₁.imp φ₂).IsOrderDelta0
        · exact absurd (hd.substBound σ) hs
        · have i1 := ih₁ σ; have i2 := ih₂ σ; simp only [arithDepth_def, substBound] at hs hd ⊢
          rw [collapseDepth_imp_of_not _ hs, collapseDepth_imp_of_not _ hd]
          exact ⟨max_le_max i1.2 i2.1, max_le_max i1.1 i2.2⟩
    | all φ ih =>
      intro σ; by_cases hs : (φ.all.substBound σ).IsOrderDelta0
      · simp [arithDepth, collapseDepth_of _ hs]
      · by_cases hd : φ.all.IsOrderDelta0
        · exact absurd (hd.substBound σ) hs
        · have ih' := ih (Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc))
            (Term.var (.inr (Fin.last m))))
          simp only [arithDepth_def, substBound] at hs hd ⊢
          rw [collapseDepth_all_of_not _ hs, collapseDepth_all_of_not _ hd]
          exact ⟨Nat.add_le_add_right (max_le_max le_rfl ih'.2) 1, max_le_max le_rfl ih'.2⟩
  intro _ _ _ φ σ; exact ⟨fun h ↦ le_trans (hc φ σ).1 h, fun h ↦ le_trans (hc φ σ).2 h⟩

private lemma bdExLe_sigma {m l : ℕ} (t : ATerm l) {ψ : AForm (l + 1)} (hψ : ψ.IsArithSigma m) :
    (bdExLe t ψ).IsArithSigma m := by
  cases m with
  | zero => rw [isArithSigma_zero_iff] at hψ ⊢; exact .bdExLe t hψ
  | succ m => exact IsArithSigma.bdExLe (Nat.succ_pos m) t hψ

private lemma bdAllLe_pi {m l : ℕ} (t : ATerm l) {ψ : AForm (l + 1)} (hψ : ψ.IsArithPi m) :
    (bdAllLe t ψ).IsArithPi m := by
  cases m with
  | zero => rw [isArithPi_zero_iff] at hψ ⊢; exact .bdAllLe t hψ
  | succ m => exact IsArithPi.bdAllLe (Nat.succ_pos m) t hψ

private lemma one_le_pos {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] {x : M} (hx : 0 < x) : (1 : M) ≤ x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simpa only [zero_add] using Order.add_one_le_iff.mpr hx

private lemma pos_nz {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] {x : M} (hx : x ≠ 0) : (0 : M) < x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact lt_of_le_of_ne zero_le hx.symm

private lemma le_mul_one {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] {a b : M} (hb : 1 ≤ b) : a ≤ a * b := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hb zero_le

/-- The $\Sigma_n$-induction schema consisting of `inductionSentence φ` for `φ.IsArithSigma n`. -/
def sigmaInductionSchema (n : ℕ) : Language.arithmetic.Theory :=
  {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
    φ.IsArithSigma n ∧ σ = inductionSentence φ}

theorem sigmaInductionSchema_def (n : ℕ) : sigmaInductionSchema n =
    {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
      φ.IsArithSigma n ∧ σ = inductionSentence φ} := by rfl

@[simp, grind =] theorem mem_sigmaInductionSchema_iff {n : ℕ} {σ : Language.arithmetic.Sentence} :
    σ ∈ sigmaInductionSchema n ↔ ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
      φ.IsArithSigma n ∧ σ = inductionSentence φ := Iff.rfl

/-- The $\Pi_n$-induction schema consisting of `inductionSentence φ` for `φ.IsArithPi n`. -/
def piInductionSchema (n : ℕ) : Language.arithmetic.Theory :=
  {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
    φ.IsArithPi n ∧ σ = inductionSentence φ}

theorem piInductionSchema_def (n : ℕ) : piInductionSchema n =
    {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
      φ.IsArithPi n ∧ σ = inductionSentence φ} := by rfl

@[simp, grind =] theorem mem_piInductionSchema_iff {n : ℕ} {σ : Language.arithmetic.Sentence} :
    σ ∈ piInductionSchema n ↔ ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
      φ.IsArithPi n ∧ σ = inductionSentence φ := Iff.rfl

/-- Arithmetical induction fragment $\mathrm{I}\Sigma_n$. -/
def iSigmaTheory (n : ℕ) : Language.arithmetic.Theory := paMinusTheory ∪ sigmaInductionSchema n

theorem iSigmaTheory_def (n : ℕ) :
    iSigmaTheory n = paMinusTheory ∪ sigmaInductionSchema n := by rfl

@[simp, grind =] theorem mem_iSigmaTheory_iff {n : ℕ} {σ : Language.arithmetic.Sentence} :
    σ ∈ iSigmaTheory n ↔ σ ∈ paMinusTheory ∨ σ ∈ sigmaInductionSchema n := Iff.rfl

theorem models_iSigmaTheory_iff {M : Type*} [Language.arithmetic.Structure M] {n : ℕ} :
    M ⊨ iSigmaTheory n ↔ M ⊨ paMinusTheory ∧ M ⊨ sigmaInductionSchema n :=
  Language.Theory.model_union_iff

/-- Dual induction fragment $\mathrm{I}\Pi_n$. -/
def iPiTheory (n : ℕ) : Language.arithmetic.Theory := paMinusTheory ∪ piInductionSchema n

theorem iPiTheory_def (n : ℕ) : iPiTheory n = paMinusTheory ∪ piInductionSchema n := by rfl

@[simp, grind =] theorem mem_iPiTheory_iff {n : ℕ} {σ : Language.arithmetic.Sentence} :
    σ ∈ iPiTheory n ↔ σ ∈ paMinusTheory ∨ σ ∈ piInductionSchema n := Iff.rfl

theorem models_iPiTheory_iff {M : Type*} [Language.arithmetic.Structure M] {n : ℕ} :
    M ⊨ iPiTheory n ↔ M ⊨ paMinusTheory ∧ M ⊨ piInductionSchema n :=
  Language.Theory.model_union_iff

@[simp] theorem sigmaInductionSchema_zero : sigmaInductionSchema 0 = delta0InductionSchema := by
  ext; simp

@[simp] theorem sigmaInductionSchema_one : sigmaInductionSchema 1 = sigma1InductionSchema := by
  ext; simp

@[simp] theorem iSigmaTheory_zero : iSigmaTheory 0 = iDelta0Theory := by
  simp [iSigmaTheory_def, iDelta0Theory_def]

@[simp] theorem iSigmaTheory_one : iSigmaTheory 1 = iSigma1Theory := by
  simp [iSigmaTheory_def, iSigma1Theory_def]

theorem sigmaInductionSchema_mono {m n : ℕ} (hmn : m ≤ n) :
    sigmaInductionSchema m ⊆ sigmaInductionSchema n := fun _ ⟨k, φ, hφ, h⟩ ↦ ⟨k, φ, hφ.mono hmn, h⟩

theorem iSigmaTheory_mono {m n : ℕ} (hmn : m ≤ n) : iSigmaTheory m ⊆ iSigmaTheory n :=
  Set.union_subset_union_right _ (sigmaInductionSchema_mono hmn)

theorem iSigmaTheory_subset_peanoTheory (n : ℕ) : iSigmaTheory n ⊆ peanoTheory :=
  Set.union_subset paMinusTheory_subset_peanoTheory fun _ ⟨_, φ, _, h⟩ ↦
    h ▸ peanoInductionSchema_subset_peanoTheory (inductionSentence_mem_peanoInductionSchema φ)

theorem nat_models_iSigmaTheory (n : ℕ) : ℕ ⊨ iSigmaTheory n :=
  (inferInstance : ℕ ⊨ peanoTheory).mono (iSigmaTheory_subset_peanoTheory n)

private def colPrem {k : ℕ} (φ : AForm (k + 2)) : AForm (k + 1) :=
  bdAllLe (&(Fin.last k)) (φ.substBound (Fin.snoc (Fin.snoc
    (fun i : Fin k ↦ &(i.castSucc.castSucc.castSucc)) (&(Fin.castSucc (Fin.last (k + 1)))))
    (&(Fin.last (k + 2))))).ex

private def colConc {k : ℕ} (φ : AForm (k + 2)) : AForm (k + 1) :=
  (bdAllLe (&(Fin.castSucc (Fin.last k))) (bdExLe (&(Fin.castSucc (Fin.last (k + 1))))
    (φ.substBound (Fin.snoc (Fin.snoc (fun i : Fin k ↦ &(i.castSucc.castSucc.castSucc.castSucc))
      (&(Fin.castSucc (Fin.last (k + 2))))) (&(Fin.last (k + 3))))))).ex

/-- Bounded collection sentence for `φ : Language.arithmetic.BoundedFormula Empty (k + 2)`. -/
def collectionSentence {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 2)) :
    Language.arithmetic.Sentence := (colPrem φ ⟹ colConc φ).alls

theorem collectionSentence_def {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 2)) :
    collectionSentence φ = ((bdAllLe (&(Fin.last k)) (φ.substBound (Fin.snoc (Fin.snoc
      (fun i : Fin k ↦ &(i.castSucc.castSucc.castSucc))
      (&(Fin.castSucc (Fin.last (k + 1))))) (&(Fin.last (k + 2))))).ex) ⟹
      (bdAllLe (&(Fin.castSucc (Fin.last k))) (bdExLe (&(Fin.castSucc (Fin.last (k + 1))))
        (φ.substBound (Fin.snoc (Fin.snoc (fun i : Fin k ↦
          &(i.castSucc.castSucc.castSucc.castSucc))
          (&(Fin.castSucc (Fin.last (k + 2))))) (&(Fin.last (k + 3))))))).ex).alls := by rfl

private lemma realize_alls_iff {L : Language} {M : Type*} [L.Structure M] :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k), M ⊨ φ.alls ↔ ∀ xs : Fin k → M, φ.Realize Empty.elim xs
  | 0, φ => by
    have he : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.alls, he]
    exact ⟨fun h xs ↦ by simpa [Subsingleton.elim xs default] using h, fun h ↦ h default⟩
  | k + 1, φ => by
    change M ⊨ (φ.all).alls ↔ _; rw [realize_alls_iff φ.all]
    exact ⟨fun h xs ↦ by simpa [Fin.snoc_init_self] using h (Fin.init xs) (xs (Fin.last k)),
      fun h xs a ↦ h (Fin.snoc xs a)⟩

@[simp, grind =] theorem realize_collectionSentence {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 2)) :
    M ⊨ collectionSentence φ ↔ ∀ (u : Fin k → M) (a : M),
      (∀ x ≤ a, ∃ y : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) y)) →
      ∃ b : M, ∀ x ≤ a, ∃ y ≤ b, φ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) y) := by
  rw [collectionSentence_def, realize_alls_iff]
  have hb : ∀ (u : Fin k → M) (a : M), (colPrem φ ⟹ colConc φ).Realize Empty.elim (Fin.snoc u a) ↔
      ((∀ x ≤ a, ∃ y : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) y)) →
       ∃ b : M, ∀ x ≤ a, ∃ y ≤ b, φ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) y)) := fun u a ↦ by
    simp only [colPrem, colConc, BoundedFormula.realize_imp, realize_bdAllLe,
      BoundedFormula.realize_ex, realize_bdExLe, rvar, Fin.snoc_last, Fin.snoc_castSucc]
    refine imp_congr (forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ rsub φ _ ?_)
      (exists_congr fun _ ↦ forall₂_congr fun _ _ ↦ exists_congr fun _ ↦
        and_congr Iff.rfl (rsub φ _ ?_)) <;>
      exact Fin.lastCases (by simp) (Fin.lastCases (by simp [Fin.snoc_castSucc])
        fun i ↦ by simp [Fin.snoc_castSucc])
  exact ⟨fun h u a ↦ (hb u a).mp (h (Fin.snoc u a)),
    fun h xs ↦ by rw [← Fin.snoc_init_self xs]; exact (hb _ _).mpr (h _ _)⟩

/-- The $\Sigma_n$-collection schema consisting of `collectionSentence φ` for `φ.IsArithSigma n`. -/
def sigmaCollectionSchema (n : ℕ) : Language.arithmetic.Theory :=
  {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 2)),
    φ.IsArithSigma n ∧ σ = collectionSentence φ}

theorem sigmaCollectionSchema_def (n : ℕ) : sigmaCollectionSchema n =
    {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 2)),
      φ.IsArithSigma n ∧ σ = collectionSentence φ} := by rfl

@[simp, grind =] theorem mem_sigmaCollectionSchema_iff {n : ℕ} {σ : Language.arithmetic.Sentence} :
    σ ∈ sigmaCollectionSchema n ↔ ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 2)),
      φ.IsArithSigma n ∧ σ = collectionSentence φ := Iff.rfl

/-- Bounded collection fragment $\mathrm{B}\Sigma_n$. -/
def bSigmaTheory (n : ℕ) : Language.arithmetic.Theory := iDelta0Theory ∪ sigmaCollectionSchema n

theorem bSigmaTheory_def (n : ℕ) : bSigmaTheory n = iDelta0Theory ∪ sigmaCollectionSchema n := by
  rfl

@[simp, grind =] theorem mem_bSigmaTheory_iff {n : ℕ} {σ : Language.arithmetic.Sentence} :
    σ ∈ bSigmaTheory n ↔ σ ∈ iDelta0Theory ∨ σ ∈ sigmaCollectionSchema n := Iff.rfl

theorem models_bSigmaTheory_iff {M : Type*} [Language.arithmetic.Structure M] {n : ℕ} :
    M ⊨ bSigmaTheory n ↔ M ⊨ iDelta0Theory ∧ M ⊨ sigmaCollectionSchema n :=
  Language.Theory.model_union_iff

theorem iDelta0Theory_subset_bSigmaTheory (n : ℕ) : iDelta0Theory ⊆ bSigmaTheory n :=
  Set.subset_union_left

theorem sigmaCollectionSchema_mono {m n : ℕ} (hmn : m ≤ n) :
    sigmaCollectionSchema m ⊆ sigmaCollectionSchema n :=
  fun _ ⟨k, φ, hφ, h⟩ ↦ ⟨k, φ, hφ.mono hmn, h⟩

theorem bSigmaTheory_mono {m n : ℕ} (hmn : m ≤ n) : bSigmaTheory m ⊆ bSigmaTheory n :=
  Set.union_subset_union_right _ (sigmaCollectionSchema_mono hmn)

private lemma collectionSentence_bot_notMem_iSigmaTheory (n : ℕ) :
    collectionSentence (⊥ : AForm 2) ∉ iSigmaTheory n := by
  let test : Language.arithmetic.Sentence → Bool
    | .all (.imp _ (.imp (.all _) .falsum)) => true | _ => false
  have htrue : test (collectionSentence (⊥ : AForm 2)) = true := by rw [collectionSentence_def]; rfl
  rintro (hpa | ⟨k, ψ, _, hψ⟩)
  · simp only [paMinusTheory_def, Language.linearOrderTheory, Language.partialOrderTheory,
      Language.preorderTheory, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hpa
    rcases hpa with (h | h | h | h) | (h | h | h | h | h | h | h | h | h | h | h | h | h) <;>
      (rw [h] at htrue; revert htrue; decide)
  · rw [hψ, inductionSentence_def] at htrue; rcases k with _ | _ | k
    · simp [BoundedFormula.alls, test] at htrue
    · simp [BoundedFormula.alls, test] at htrue
    · have hf : ∀ {m : ℕ} (χ : AForm (m + 2)), test χ.alls = false := fun {m} ↦ by
        induction m with
        | zero => intro _; simp [BoundedFormula.alls, test]
        | succ _ ih => exact (ih ·.all)
      rw [hf] at htrue; contradiction

theorem iDelta0Theory_ne_bSigmaTheory_one : iDelta0Theory ≠ bSigmaTheory 1 := fun heq ↦
  collectionSentence_bot_notMem_iSigmaTheory 0 <| by
    rw [iSigmaTheory_zero, heq]; exact Or.inr ⟨0, ⊥, IsOrderDelta0.falsum.isArithSigma 1, rfl⟩

theorem iSigma1Theory_ne_bSigmaTheory_two : iSigma1Theory ≠ bSigmaTheory 2 := fun heq ↦
  collectionSentence_bot_notMem_iSigmaTheory 1 <| by
    rw [iSigmaTheory_one, heq]; exact Or.inr ⟨0, ⊥, IsOrderDelta0.falsum.isArithSigma 2, rfl⟩

private lemma realize_sigma_ind_c {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {n k : ℕ} [M ⊨ iSigmaTheory n] {φ : AForm (k + 1)}
    (hφ : φ.IsArithSigma n) (u : Fin k → M) (h0 : φ.Realize Empty.elim (Fin.snoc u 0))
    (hs : ∀ x : M, φ.Realize Empty.elim (Fin.snoc u x) → φ.Realize Empty.elim (Fin.snoc u (x + 1)))
    (x : M) : φ.Realize Empty.elim (Fin.snoc u x) := by
  have hind := Theory.realize_sentence_of_mem (iSigmaTheory n) (Or.inr ⟨k, φ, hφ, rfl⟩) (M := M)
  rw [realize_inductionSentence, Subsingleton.elim (default : Empty → M) Empty.elim] at hind
  exact hind u ⟨h0, hs⟩ x

private lemma realize_pi_ind_c {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {n k : ℕ} [M ⊨ iPiTheory n] {φ : AForm (k + 1)} (hφ : φ.IsArithPi n)
    (u : Fin k → M) (h0 : φ.Realize Empty.elim (Fin.snoc u 0))
    (hs : ∀ x : M, φ.Realize Empty.elim (Fin.snoc u x) → φ.Realize Empty.elim (Fin.snoc u (x + 1)))
    (x : M) : φ.Realize Empty.elim (Fin.snoc u x) := by
  have hind := Theory.realize_sentence_of_mem (iPiTheory n) (Or.inr ⟨k, φ, hφ, rfl⟩) (M := M)
  rw [realize_inductionSentence, Subsingleton.elim (default : Empty → M) Empty.elim] at hind
  exact hind u ⟨h0, hs⟩ x

/-- Dual induction equivalence: `M ⊨ iSigmaTheory n ↔ M ⊨ iPiTheory n` for every `n : ℕ`. -/
theorem models_iSigmaTheory_iff_models_iPiTheory (M : Type*) [Language.arithmetic.Structure M]
    (n : ℕ) : M ⊨ iSigmaTheory n ↔ M ⊨ iPiTheory n := by
  constructor
  · intro hM; rw [models_iPiTheory_iff]
    have hpa : M ⊨ paMinusTheory := (models_iSigmaTheory_iff.mp hM).1
    refine ⟨hpa, ⟨fun σ ⟨k, ψ, hψ, hσ⟩ ↦ ?_⟩⟩; subst hσ
    let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M; obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp hpa
    rw [realize_inductionSentence, Subsingleton.elim (default : Empty → M) Empty.elim]
    intro u ⟨h0, hs⟩ a
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact realize_sigma_ind_c (n := 0)
        (by simpa [isArithSigma_zero_iff, isArithPi_zero_iff] using hψ) u h0 hs a
    · by_contra hna
      let P : AForm (k + 2) := bdExLe (&(Fin.castSucc (Fin.last k)))
        ((((&(Fin.castSucc (Fin.last (k + 1))) : ATerm (k + 3)) + &(Fin.last (k + 2))) ='
          &(Fin.castSucc (Fin.castSucc (Fin.last k)))) ⊓
          (ψ.substBound (Fin.snoc (fun i : Fin k ↦ &(i.castSucc.castSucc.castSucc))
            &(Fin.last (k + 2)))).not)
      have hPr : ∀ x : M, P.Realize Empty.elim (Fin.snoc (Fin.snoc u a) x) ↔
          ∃ y ≤ a, x + y = a ∧ ¬ ψ.Realize Empty.elim (Fin.snoc u y) := fun x ↦ by
        simp only [P, realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
          BoundedFormula.realize_not, realize_add, rvar, Fin.snoc_last, Fin.snoc_castSucc]
        exact exists_congr fun _ ↦ and_congr Iff.rfl (and_congr Iff.rfl (not_congr (rsub ψ _
          (Fin.lastCases (by simp) fun i ↦ by simp [Fin.snoc_castSucc]))))
      obtain ⟨y, _, hay, hny⟩ := (hPr a).mp (realize_sigma_ind_c (IsArithSigma.bdExLe hn _
        (((d0_eq _ _).isArithSigma n).inf ((isArithDepth_substBound _).2 hψ).not)) (Fin.snoc u a)
        ((hPr 0).mpr ⟨a, le_rfl, zero_add a, hna⟩) (fun x hx ↦ by
          obtain ⟨y, hya, hxy, hny⟩ := (hPr x).mp hx
          rcases eq_or_ne y 0 with rfl | hy0
          · exact absurd h0 hny
          · obtain ⟨y', hy'⟩ := exists_add_of_le (one_le_pos (pos_nz hy0))
            exact (hPr (x + 1)).mpr ⟨y', (le_add_self.trans hy'.symm.le).trans hya,
              by rw [← hxy, hy']; ring, fun h ↦ hny (by
                simpa [hy', add_comm 1 y'] using hs y' h)⟩) a)
      exact hny ((by simpa using add_left_cancel (a := a) (by rw [hay, add_zero]) : y = 0) ▸ h0)
  · intro hM; rw [models_iSigmaTheory_iff]
    have hpa : M ⊨ paMinusTheory := (models_iPiTheory_iff.mp hM).1
    refine ⟨hpa, ⟨fun σ ⟨k, φ, hφ, hσ⟩ ↦ ?_⟩⟩; subst hσ
    let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M; obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp hpa
    rw [realize_inductionSentence, Subsingleton.elim (default : Empty → M) Empty.elim]
    intro u ⟨h0, hs⟩ a
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact realize_pi_ind_c (n := 0)
        (by simpa [isArithSigma_zero_iff, isArithPi_zero_iff] using hφ) u h0 hs a
    · by_contra hna
      let Q : AForm (k + 2) := bdAllLe (&(Fin.castSucc (Fin.last k)))
        ((((&(Fin.castSucc (Fin.last (k + 1))) : ATerm (k + 3)) + &(Fin.last (k + 2))) ='
          &(Fin.castSucc (Fin.castSucc (Fin.last k)))) ⟹
          (φ.substBound (Fin.snoc (fun i : Fin k ↦ &(i.castSucc.castSucc.castSucc))
            &(Fin.last (k + 2)))).not)
      have hQr : ∀ x : M, Q.Realize Empty.elim (Fin.snoc (Fin.snoc u a) x) ↔
          ∀ y ≤ a, x + y = a → ¬ φ.Realize Empty.elim (Fin.snoc u y) := fun x ↦ by
        simp only [Q, realize_bdAllLe, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
          BoundedFormula.realize_not, realize_add, rvar, Fin.snoc_last, Fin.snoc_castSucc]
        exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ not_congr (rsub φ _
          (Fin.lastCases (by simp) fun i ↦ by simp [Fin.snoc_castSucc]))
      exact (hQr a).mp (realize_pi_ind_c (IsArithPi.bdAllLe hn _ (IsArithPi.imp
        ((d0_eq _ _).isArithSigma n) ((isArithDepth_substBound _).1 hφ).not)) (Fin.snoc u a)
        ((hQr 0).mpr fun y _ hy h ↦ hna (by simpa [show y = a by simpa using hy] using h))
        (fun x hx ↦ (hQr (x + 1)).mpr fun y _ hxy hφy ↦ (hQr x).mp hx (y + 1)
          (by rw [← hxy]; calc y + 1 ≤ y + 1 + x := le_self_add
            _ = x + 1 + y := by ring) (by rw [← hxy]; ring) (hs y hφy)) a)
        0 zero_le (add_zero a) h0

private lemma weakenLast_r {M : Type*} [Language.arithmetic.Structure M] {k : ℕ} (φ : AForm k)
    (xs : Fin k → M) (z : M) :
    (φ.substBound (fun i ↦ &(Fin.castSucc i))).Realize Empty.elim (Fin.snoc xs z) ↔
      φ.Realize Empty.elim xs := rsub φ _ fun i ↦ by simp [Fin.snoc_castSucc]

private lemma pairFormula_le {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] {a b c : M} (hp : pf a b c) : a ≤ c ∧ b ≤ c := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simp only [pf, pairFormula_def, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    Term.realize_lt, Term.realize_le, BoundedFormula.realize_bdEqual, realize_add, realize_mul,
    rvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hp
  rcases hp with ⟨hlt, rfl⟩ | ⟨hle, rfl⟩
  · exact ⟨le_add_self, (le_mul_one (one_le_pos (lt_of_le_of_lt zero_le hlt))).trans le_self_add⟩
  · rcases eq_or_ne a 0 with rfl | ha0
    · exact ⟨zero_le, le_trans hle zero_le⟩
    · exact ⟨(le_mul_one (one_le_pos (pos_nz ha0))).trans le_self_add |>.trans le_self_add,
        hle.trans ((le_mul_one (one_le_pos (pos_nz ha0))).trans le_self_add |>.trans le_self_add)⟩

private lemma exists_pairFormula_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (a b : M) : ∃ c : M, pf a b c := by
  rcases lt_or_ge a b with h | h
  · exact ⟨b * b + a, by simp [pf, pairFormula_def, BoundedFormula.realize_sup,
      BoundedFormula.realize_inf, Term.realize_lt, BoundedFormula.realize_bdEqual, h]⟩
  · exact ⟨a * a + a + b, by simp [pf, pairFormula_def, BoundedFormula.realize_sup,
      BoundedFormula.realize_inf, Term.realize_le, BoundedFormula.realize_bdEqual, h]⟩

private lemma pair_eq_of_iDelta0 {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0Theory] {a₁ b₁ a₂ b₂ c : M} (h1 : pf a₁ b₁ c)
    (h2 : pf a₂ b₂ c) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨_, _, hu⟩ := existsUnique_unpair_of_models_iDelta0 c
  exact Prod.mk.inj ((hu (a₁, b₁) ⟨h1, pairFormula_le h1⟩).trans
    (hu (a₂, b₂) ⟨h2, pairFormula_le h2⟩).symm)

private lemma pairContract_of_iDelta0 {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0Theory] {n k : ℕ} (Ψ : AForm (k + 2))
    (hΨ : Ψ.IsArithSigma n) : ∃ P : AForm (k + 1), P.IsArithSigma n ∧ ∀ xs : Fin k → M,
      (∀ x z : M, Ψ.Realize Empty.elim (Fin.snoc (Fin.snoc xs x) z)) ↔
      (∀ p : M, P.Realize Empty.elim (Fin.snoc xs p)) := by
  let P := bdExLe (&(Fin.last k)) (bdExLe (&(Fin.castSucc (Fin.last k)))
    (pairFormula.substBound ![&(Fin.castSucc (Fin.last (k + 1))), &(Fin.last (k + 2)),
        &((Fin.last k).castSucc.castSucc)] ⊓
     Ψ.substBound (Fin.snoc (Fin.snoc (fun i : Fin k ↦ &(i.castSucc.castSucc.castSucc))
       (&(Fin.castSucc (Fin.last (k + 1))))) (&(Fin.last (k + 2))))))
  refine ⟨P, bdExLe_sigma _ (bdExLe_sigma _
    (((isOrderDelta0_pairFormula.substBound _).isArithSigma n).inf
      ((isArithDepth_substBound _).1 hΨ))), fun xs ↦ ?_⟩
  have hPr : ∀ p : M, P.Realize Empty.elim (Fin.snoc xs p) ↔
      ∃ x ≤ p, ∃ z ≤ p, pf x z p ∧ Ψ.Realize Empty.elim (Fin.snoc (Fin.snoc xs x) z) := fun p ↦ by
    simp only [P, realize_bdExLe, BoundedFormula.realize_inf, rsub3, rvar, Fin.snoc_last,
      Fin.snoc_castSucc]
    exact exists_congr fun _ ↦ and_congr Iff.rfl (exists_congr fun _ ↦ and_congr Iff.rfl
      (and_congr Iff.rfl (rsub Ψ _ (Fin.lastCases (by simp)
        (Fin.lastCases (by simp [Fin.snoc_castSucc]) fun i ↦ by simp [Fin.snoc_castSucc])))))
  refine ⟨fun hall p ↦ (hPr p).mpr ?_, fun hall x z ↦ ?_⟩
  · obtain ⟨⟨x, z⟩, ⟨hp, hxp, hzp⟩, _⟩ := existsUnique_unpair_of_models_iDelta0 p
    exact ⟨x, hxp, z, hzp, hp, hall x z⟩
  · obtain ⟨p, hp⟩ := exists_pairFormula_of_paMinus x z
    obtain ⟨x', _, z', _, hp', hΨ'⟩ := (hPr p).mp (hall p)
    obtain ⟨rfl, rfl⟩ := pair_eq_of_iDelta0 hp' hp; exact hΨ'

/-- Normal form for $\Sigma_n$/$\Pi_n$ formulas over any model of $\mathrm{I}\Delta_0$. -/
theorem exists_normalForm_of_iDelta0 {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0Theory] (n : ℕ) :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k),
      (φ.IsArithSigma (n + 1) → ∃ θ : Language.arithmetic.BoundedFormula Empty (k + 1),
        θ.IsArithPi n ∧ ∀ xs : Fin k → M,
          φ.Realize Empty.elim xs ↔ ∃ z : M, θ.Realize Empty.elim (Fin.snoc xs z)) ∧
      (φ.IsArithPi (n + 1) → ∃ η : Language.arithmetic.BoundedFormula Empty (k + 1),
        η.IsArithSigma n ∧ ∀ xs : Fin k → M,
          φ.Realize Empty.elim xs ↔ ∀ z : M, η.Realize Empty.elim (Fin.snoc xs z)) := by
  have of_d0 : ∀ {k : ℕ} {φ : AForm k}, φ.IsOrderDelta0 →
      (∃ θ : AForm (k + 1), θ.IsArithPi n ∧
        ∀ xs : Fin k → M, φ.Realize Empty.elim xs ↔ ∃ z : M, θ.Realize Empty.elim (Fin.snoc xs z)) ∧
      (∃ η : AForm (k + 1), η.IsArithSigma n ∧
        ∀ xs : Fin k → M, φ.Realize Empty.elim xs ↔
          ∀ z : M, η.Realize Empty.elim (Fin.snoc xs z)) := fun {k} {φ} h ↦
    ⟨⟨φ.substBound (fun i ↦ &(Fin.castSucc i)), (h.substBound _).isArithPi n,
        fun _ ↦ by simp only [weakenLast_r, exists_const]⟩,
     ⟨φ.substBound (fun i ↦ &(Fin.castSucc i)), (h.substBound _).isArithSigma n,
        fun _ ↦ by simp only [weakenLast_r, forall_const]⟩⟩
  intro k φ; induction φ with
  | falsum => exact ⟨fun _ ↦ (of_d0 isOrderDelta0_bot).1, fun _ ↦ (of_d0 isOrderDelta0_bot).2⟩
  | equal _ _ => exact ⟨fun _ ↦ (of_d0 (d0_eq _ _)).1, fun _ ↦ (of_d0 (d0_eq _ _)).2⟩
  | rel R ts => exact ⟨fun _ ↦ (of_d0 (BoundedFormula.IsAtomic.rel R ts).isOrderDelta0).1,
      fun _ ↦ (of_d0 (BoundedFormula.IsAtomic.rel R ts).isOrderDelta0).2⟩
  | @imp k φ₁ φ₂ ih₁ ih₂ =>
    constructor
    · intro h; by_cases hd : (φ₁.imp φ₂).IsOrderDelta0; · exact (of_d0 hd).1
      obtain ⟨η₁, hη₁, h1⟩ := ih₁.2 (le_trans (le_max_left _ _)
        (by simpa [isArithSigma_iff, arithSigmaDepth_imp_of_not hd] using h))
      obtain ⟨θ₂, hθ₂, h2⟩ := ih₂.1 (le_trans (le_max_right _ _)
        (by simpa [isArithSigma_iff, arithSigmaDepth_imp_of_not hd] using h))
      refine ⟨η₁.not ⊔ θ₂, hη₁.not.sup hθ₂, fun xs ↦ ?_⟩
      rw [BoundedFormula.realize_imp, h1 xs, h2 xs]
      simp only [BoundedFormula.realize_sup, BoundedFormula.realize_not]
      refine ⟨fun himp ↦ ?_, fun ⟨z, hz⟩ hall ↦ hz.elim (fun h ↦ absurd (hall z) h) (⟨z, ·⟩)⟩
      by_cases hall : ∀ z, η₁.Realize Empty.elim (Fin.snoc xs z)
      · obtain ⟨z, hz⟩ := himp hall; exact ⟨z, Or.inr hz⟩
      · push Not at hall; obtain ⟨z, hz⟩ := hall; exact ⟨z, Or.inl hz⟩
    · intro h; by_cases hd : (φ₁.imp φ₂).IsOrderDelta0; · exact (of_d0 hd).2
      obtain ⟨θ₁, hθ₁, h1⟩ := ih₁.1 (le_trans (le_max_left _ _)
        (by simpa [isArithPi_iff, arithPiDepth_imp_of_not hd] using h))
      obtain ⟨η₂, hη₂, h2⟩ := ih₂.2 (le_trans (le_max_right _ _)
        (by simpa [isArithPi_iff, arithPiDepth_imp_of_not hd] using h))
      let σ₁ : Fin (k + 1) → ATerm (k + 2) :=
        Fin.snoc (fun i ↦ &(i.castSucc.castSucc)) (&(Fin.castSucc (Fin.last k)))
      let σ₂ : Fin (k + 1) → ATerm (k + 2) :=
        Fin.snoc (fun i ↦ &(i.castSucc.castSucc)) (&(Fin.last (k + 1)))
      obtain ⟨P, hP, hPr⟩ := pairContract_of_iDelta0 (M := M)
        ((θ₁.substBound σ₁) ⟹ η₂.substBound σ₂)
        (IsArithSigma.imp ((isArithDepth_substBound _).2 hθ₁) ((isArithDepth_substBound _).1 hη₂))
      refine ⟨P, hP, fun xs ↦ ?_⟩; rw [BoundedFormula.realize_imp, h1 xs, h2 xs, ← hPr xs]
      have h1e : ∀ z₁ z₂ : M, (θ₁.substBound σ₁).Realize Empty.elim (Fin.snoc (Fin.snoc xs z₁) z₂) ↔
          θ₁.Realize Empty.elim (Fin.snoc xs z₁) := fun _ _ ↦ rsub θ₁ σ₁
        (Fin.lastCases (by simp [σ₁, Fin.snoc_castSucc]) fun i ↦ by simp [σ₁, Fin.snoc_castSucc])
      have h2e : ∀ z₁ z₂ : M, (η₂.substBound σ₂).Realize Empty.elim (Fin.snoc (Fin.snoc xs z₁) z₂) ↔
          η₂.Realize Empty.elim (Fin.snoc xs z₂) := fun _ _ ↦ rsub η₂ σ₂
        (Fin.lastCases (by simp [σ₂]) fun i ↦ by simp [σ₂, Fin.snoc_castSucc])
      exact ⟨fun himp z₁ z₂ hz₁ ↦ (h2e z₁ z₂).mpr (himp ⟨z₁, (h1e z₁ z₂).mp hz₁⟩ z₂),
        fun hall ⟨z₁, hz₁⟩ z₂ ↦ (h2e z₁ z₂).mp (hall z₁ z₂ ((h1e z₁ z₂).mpr hz₁))⟩
  | @all k φ ih =>
    constructor
    · intro h; by_cases hd : φ.all.IsOrderDelta0; · exact (of_d0 hd).1
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exfalso; rw [isArithSigma_iff, arithSigmaDepth_all_of_not hd] at h; omega
      · have hpi : φ.IsArithPi n := by
          rw [isArithSigma_iff, arithSigmaDepth_all_of_not hd] at h; rw [isArithPi_iff]; omega
        rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
        exact ⟨φ.all.substBound (fun i ↦ &(Fin.castSucc i)), (isArithDepth_substBound _).2 hpi.all,
          fun _ ↦ by simp only [weakenLast_r, exists_const]⟩
    · intro h; by_cases hd : φ.all.IsOrderDelta0; · exact (of_d0 hd).2
      obtain ⟨η, hη, h1⟩ := ih.2 (le_trans (le_max_right 1 _)
        (by simpa [isArithPi_iff, arithPiDepth_all_of_not hd] using h))
      obtain ⟨P, hP, hPr⟩ := pairContract_of_iDelta0 (M := M) η hη
      exact ⟨P, hP, fun xs ↦ by
        rw [BoundedFormula.realize_all, ← hPr xs]; exact forall_congr' fun x ↦ h1 (Fin.snoc xs x)⟩

/-- The $\Pi_1$-collection axiom schema over `FirstOrder.Language.arithmetic`. -/
def pi1CollectionSchema : Language.arithmetic.Theory :=
  {σ | ∃ (k : ℕ) (θ : Language.arithmetic.BoundedFormula Empty (k + 3)),
    θ.IsOrderDelta0 ∧ σ = collectionSentence (∀' θ)}

/-- Definitional unfolding of `pi1CollectionSchema`. -/
theorem pi1CollectionSchema_def : pi1CollectionSchema =
    {σ | ∃ (k : ℕ) (θ : Language.arithmetic.BoundedFormula Empty (k + 3)),
      θ.IsOrderDelta0 ∧ σ = collectionSentence (∀' θ)} := by rfl

private lemma pi1CollectionSchema_subset_sigmaCollectionSchema_two :
    pi1CollectionSchema ⊆ sigmaCollectionSchema 2 := fun _ ⟨k, θ, hθ, h⟩ ↦
  ⟨k, ∀' θ, ((hθ.isArithPi 1).all).isArithSigma_succ, h⟩

/-- **Hájek–Pudlák (Theorem I.2.23)**: every model of $\mathrm{B}\Sigma_2$ models
$\mathrm{I}\Sigma_1$. -/
theorem models_iSigma1Theory_of_models_bSigmaTheory_two (M : Type*)
    [Language.arithmetic.Structure M] [M ⊨ bSigmaTheory 2] : M ⊨ iSigma1Theory := by
  have : M ⊨ iDelta0Theory := (models_bSigmaTheory_iff.mp ‹M ⊨ bSigmaTheory 2›).1
  have : M ⊨ pi1CollectionSchema := (models_bSigmaTheory_iff.mp ‹M ⊨ bSigmaTheory 2›).2.mono
    pi1CollectionSchema_subset_sigmaCollectionSchema_two
  have hpa : M ⊨ paMinusTheory := inferInstance
  let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M; obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp hpa
  rw [models_iSigma1Theory_iff]; refine ⟨hpa, ⟨fun σ ⟨k, φ, hφ, hσ⟩ ↦ ?_⟩⟩; subst hσ
  obtain ⟨θ, hθ0, hnorm⟩ := (exists_normalForm_of_iDelta0 (M := M) 0 φ).1 hφ
  have hθ : θ.IsOrderDelta0 := by simpa [isArithPi_zero_iff] using hθ0
  rw [realize_inductionSentence, Subsingleton.elim (default : Empty → M) Empty.elim]
  intro u ⟨h0, hs⟩ a
  let θ' : AForm (k + 3) := θ.substBound (fun i : Fin (k + 2) ↦ &(Fin.castSucc i)) ⊔
    (θ.substBound (Fin.snoc (fun i : Fin (k + 1) ↦ &(i.castSucc.castSucc))
      (&(Fin.last (k + 2))))).not
  have hθ'r : ∀ x w z : M, θ'.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc u x) w) z) ↔
      θ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) w) ∨
        ¬ θ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) z) := fun x w z ↦ by
    simp only [θ', BoundedFormula.realize_sup, BoundedFormula.realize_not]
    exact or_congr (rsub θ _ (fun i ↦ by simp [Fin.snoc_castSucc]))
      (not_congr (rsub θ _ (Fin.lastCases (by simp) fun i ↦ by simp [Fin.snoc_castSucc])))
  have hcol := Theory.realize_sentence_of_mem pi1CollectionSchema
    ⟨k, θ', (hθ.substBound _).sup (hθ.substBound _).not, rfl⟩ (M := M)
  rw [realize_collectionSentence] at hcol
  obtain ⟨b, hb⟩ := hcol u a fun x _ ↦ by
    by_cases hex : ∃ w : M, θ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) w)
    · obtain ⟨w, hw⟩ := hex
      exact ⟨w, BoundedFormula.realize_all.mpr fun z ↦ (hθ'r x w z).mpr (Or.inl hw)⟩
    · push Not at hex
      exact ⟨0, BoundedFormula.realize_all.mpr fun z ↦ (hθ'r x 0 z).mpr (Or.inr (hex z))⟩
  have hiff : ∀ x ≤ a, (∃ w : M, θ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) w)) ↔
      ∃ w ≤ b, θ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) w) := fun x hx ↦
    ⟨fun ⟨w, hw⟩ ↦ by
      obtain ⟨w', hw'b, hw'⟩ := hb x hx
      exact ((hθ'r x w' w).mp ((BoundedFormula.realize_all.mp hw') w)).elim
        (fun h ↦ ⟨w', hw'b, h⟩) (fun hn ↦ absurd hw hn), fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩⟩
  let δ : AForm (k + 3) := (Term.le (L := Language.arithmetic) (&(Fin.last (k + 2)))
      (&(Fin.castSucc (Fin.last (k + 1))))) ⟹
    bdExLe (&((Fin.last k).castSucc.castSucc)) (θ.substBound (Fin.snoc (Fin.snoc
      (fun i : Fin k ↦ &(i.castSucc.castSucc.castSucc.castSucc)) (&(Fin.castSucc (Fin.last (k +
        2))))) (&(Fin.last (k + 3)))))
  have hδr : ∀ x : M, δ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc u b) a) x) ↔
      x ≤ a → ∃ w ≤ b, θ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) w) := fun x ↦ by
    simp only [δ, BoundedFormula.realize_imp, Term.realize_le, realize_bdExLe, rvar, Fin.snoc_last,
      Fin.snoc_castSucc]
    exact imp_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr Iff.rfl (rsub θ _
      (Fin.lastCases (by simp)
        (Fin.lastCases (by simp [Fin.snoc_castSucc]) fun i ↦ by simp [Fin.snoc_castSucc])))
  exact (hnorm (Fin.snoc u a)).mpr ((hiff a le_rfl).mpr ((hδr a).mp (realize_delta0_induction
    ((d0_le _ _).imp (.bdExLe _ (hθ.substBound _))) (Fin.snoc (Fin.snoc u b) a)
    ((hδr 0).mpr fun h0a ↦ (hiff 0 h0a).mp ((hnorm (Fin.snoc u 0)).mp h0))
    (fun x hx ↦ (hδr (x + 1)).mpr fun hx1a ↦ (hiff (x + 1) hx1a).mp ((hnorm (Fin.snoc u (x + 1))).mp
      (hs x ((hnorm (Fin.snoc u x)).mpr ((hiff x (le_self_add.trans hx1a)).mpr
        ((hδr x).mp hx (le_self_add.trans hx1a))))))) a) le_rfl))

private lemma realize_betaFormula_M_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (c i r : M) : bf c i r ↔
      ∃ a ≤ c, ∃ b ≤ c, pf a b c ∧ r < (i + 1) * b + 1 ∧
        ∃ q ≤ a, a = q * ((i + 1) * b + 1) + r := by
  simp only [bf, pf, betaFormula_def, realize_bdExLe, BoundedFormula.realize_inf, rsub3,
    Term.realize_lt, BoundedFormula.realize_bdEqual, realize_add, realize_mul, realize_one, rvar]
  exact exists_congr fun _ ↦ and_congr Iff.rfl (exists_congr fun _ ↦ and_congr Iff.rfl and_assoc)

/-- Every value decoded by Gödel's `betaFormula` is bounded by the sequence code. -/
theorem betaFormula_le {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] {c i r : M} (h : betaFormula.Realize Empty.elim ![c, i, r]) : r ≤ c := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨_, hac, _, _, _, _, _, _, hdiv⟩ := (realize_betaFormula_M_iff c i r).mp h
  exact (hdiv ▸ le_add_self).trans hac

private lemma betaFormula_to_betaRem {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0Theory] {c a b i r : M} (hp : pf a b c) (h : bf c i r) :
    betaRemFormula.Realize Empty.elim ![a, b, i, r] ∧ r ≤ a := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨a', _, b', _, hp', hlt, q, hq, hdiv⟩ := (realize_betaFormula_M_iff c i r).mp h
  obtain ⟨rfl, rfl⟩ := pair_eq_of_iDelta0 hp' hp
  exact ⟨(realize_betaRemFormula_iff a' b' i r).mpr ⟨q, hq, by rw [hdiv]; ring,
    by rw [add_comm 1]; exact hlt⟩, hdiv ▸ le_add_self⟩

/-- A structure models $\mathrm{B}\Sigma_2$ iff it models $\mathrm{I}\Delta_0$ plus
$\Pi_1$-collection. -/
theorem models_bSigmaTheory_two_iff_models_iDelta0_pi1Col (M : Type*)
    [Language.arithmetic.Structure M] : M ⊨ bSigmaTheory 2 ↔
      M ⊨ (iDelta0Theory ∪ pi1CollectionSchema) := by
  rw [models_bSigmaTheory_iff, Language.Theory.model_union_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.mono pi1CollectionSchema_subset_sigmaCollectionSchema_two⟩,
    fun ⟨hID0, hpi1⟩ ↦ ⟨hID0, ⟨fun σ ⟨k, φ, hφ, hσ⟩ ↦ ?_⟩⟩⟩; subst hσ
  have hpa : M ⊨ paMinusTheory := inferInstance
  let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  obtain ⟨η, hη, h1⟩ := (exists_normalForm_of_iDelta0 (M := M) 1 φ).1 hφ
  obtain ⟨θ, hθ0, h2⟩ := (exists_normalForm_of_iDelta0 (M := M) 0 η).2 hη
  have hθ : θ.IsOrderDelta0 := by simpa [isArithSigma_zero_iff] using hθ0
  rw [realize_collectionSentence]; intro u a hall
  let ψ : AForm (k + 3) :=
    bdAllLe (&(Fin.castSucc (Fin.last (k + 1)))) (bdAllLe (&((Fin.last (k + 1)).castSucc.castSucc))
      (pairFormula.substBound ![&(Fin.castSucc (Fin.last (k + 3))), &(Fin.last (k + 4)),
        &((Fin.last (k + 1)).castSucc.castSucc.castSucc)] ⟹
        θ.substBound (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (fun i : Fin k ↦ &(i.castSucc.castSucc.castSucc.castSucc.castSucc))
          (&((Fin.last k).castSucc.castSucc.castSucc.castSucc))) (&(Fin.castSucc (Fin.last (k +
            3)))))
          (&(Fin.last (k + 4)))) (&((Fin.last (k + 2)).castSucc.castSucc)))))
  have hψr : ∀ x p w : M, ψ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc u x) p) w) ↔
      ∀ y ≤ p, ∀ z ≤ p, pf y z p →
        θ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc u x) y) z) w) := by
    intro x p w; simp only [ψ, pf, realize_bdAllLe, BoundedFormula.realize_imp, rsub3, rvar,
      Fin.snoc_last, Fin.snoc_castSucc]
    exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ rsub θ _
      (Fin.lastCases (by simp [Fin.snoc_castSucc]) (Fin.lastCases (by simp)
        (Fin.lastCases (by simp [Fin.snoc_castSucc])
          (Fin.lastCases (by simp [Fin.snoc_castSucc]) fun i ↦ by simp [Fin.snoc_castSucc]))))
  have hcol := Theory.realize_sentence_of_mem pi1CollectionSchema
    ⟨k, ψ, .bdAllLe _ (.bdAllLe _ ((isOrderDelta0_pairFormula.substBound _).imp (hθ.substBound _))),
      rfl⟩ (M := M)
  rw [realize_collectionSentence] at hcol
  obtain ⟨b, hb⟩ := hcol u a fun x hx ↦ by
    obtain ⟨y, hy⟩ := hall x hx; obtain ⟨z, hz⟩ := (h1 (Fin.snoc (Fin.snoc u x) y)).mp hy
    obtain ⟨p, hp⟩ := exists_pairFormula_of_paMinus y z
    refine ⟨p, BoundedFormula.realize_all.mpr fun w ↦ (hψr x p w).mpr fun y' _ z' _ hp' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := pair_eq_of_iDelta0 hp' hp
    exact ((h2 (Fin.snoc (Fin.snoc (Fin.snoc u x) y') z')).mp hz) w
  refine ⟨b, fun x hx ↦ ?_⟩; obtain ⟨p, hpb, hp⟩ := hb x hx
  obtain ⟨⟨y, z⟩, ⟨hp', hyp, hzp⟩, _⟩ := existsUnique_unpair_of_models_iDelta0 p
  exact ⟨y, hyp.trans hpb, (h1 _).mpr ⟨z,
    (h2 _).mpr fun w ↦ (hψr x p w).mp ((BoundedFormula.realize_all.mp hp) w) y hyp z hzp hp'⟩⟩

/-- For every `n ≥ 1`, $\mathrm{I}\Sigma_n$ models $\mathrm{B}\Sigma_n$. -/
theorem models_bSigmaTheory_of_models_iSigmaTheory (M : Type*) [Language.arithmetic.Structure M]
    {n : ℕ} (hn : 1 ≤ n) [M ⊨ iSigmaTheory n] : M ⊨ bSigmaTheory n := by
  have hpa : M ⊨ paMinusTheory := (models_iSigmaTheory_iff.mp ‹M ⊨ iSigmaTheory n›).1
  let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M; obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp hpa
  have hI1 : M ⊨ iSigma1Theory :=
    iSigmaTheory_one ▸ @Theory.Model.mono _ M _ _ _ ‹M ⊨ iSigmaTheory n› (iSigmaTheory_mono hn)
  have hID0 : M ⊨ iDelta0Theory := iSigmaTheory_zero ▸
    @Theory.Model.mono _ M _ _ _ ‹M ⊨ iSigmaTheory n› (iSigmaTheory_mono (Nat.zero_le n))
  rw [models_bSigmaTheory_iff]; refine ⟨hID0, ⟨fun σ ⟨k, φ, hφ, hσ⟩ ↦ ?_⟩⟩; subst hσ
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  obtain ⟨θ, hθ, hnorm⟩ := (exists_normalForm_of_iDelta0 (M := M) m φ).1 hφ
  rw [realize_collectionSentence]; intro u a hall
  let c₀ : ATerm (k + 7) := &((Fin.last (k + 2)).castSucc.castSucc.castSucc.castSucc)
  let x₀ : ATerm (k + 7) := &((Fin.last (k + 3)).castSucc.castSucc.castSucc)
  let p₀ : ATerm (k + 7) := &((Fin.last (k + 4)).castSucc.castSucc)
  let y₀ : ATerm (k + 7) := &((Fin.last (k + 5)).castSucc)
  let w₀ : ATerm (k + 7) := &(Fin.last (k + 6))
  let σθ : Fin (k + 3) → ATerm (k + 7) := Fin.snoc (Fin.snoc (Fin.snoc (fun i : Fin k ↦
    &(i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)) x₀) y₀) w₀
  let P : AForm (k + 2) := (Term.le (L := Language.arithmetic) (&(Fin.last (k + 1)))
      (&(Fin.castSucc (Fin.last k)))) ⟹
    ∃' (bdAllLe (&(Fin.castSucc (Fin.last (k + 1)))) (bdAllLe (&(Fin.castSucc (Fin.last (k + 2))))
      (bdAllLe (&((Fin.last (k + 2)).castSucc.castSucc)) (bdAllLe (&((Fin.last (k +
        2)).castSucc.castSucc.castSucc))
        (((betaFormula.substBound ![c₀, x₀, p₀]) ⊓ (pairFormula.substBound ![y₀, w₀,
          p₀])) ⟹ θ.substBound σθ)))))
  have hP_sig : P.IsArithSigma (m + 1) := IsArithSigma.imp ((d0_le _ _).isArithPi (m + 1))
    ((bdAllLe_pi _ (bdAllLe_pi _ (bdAllLe_pi _ (bdAllLe_pi _ (IsArithPi.imp
      (((isOrderDelta0_betaFormula.substBound _).inf
        (isOrderDelta0_pairFormula.substBound _)).isArithSigma m)
      ((isArithDepth_substBound _).2 hθ)))))).isArithSigma_succ).ex
  have hPr : ∀ z : M, P.Realize Empty.elim (Fin.snoc (Fin.snoc u a) z) ↔
      (z ≤ a → ∃ c : M, ∀ x ≤ z, ∀ p ≤ c, ∀ y ≤ c, ∀ w ≤ c, bf c x p → pf y w p →
        θ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc u x) y) w)) := fun z ↦ by
    simp only [P, bf, pf, c₀, x₀, p₀, y₀, w₀, BoundedFormula.realize_imp, Term.realize_le,
      BoundedFormula.realize_ex, realize_bdAllLe, BoundedFormula.realize_inf, rsub3, rvar,
      Fin.snoc_last, Fin.snoc_castSucc]
    refine imp_congr Iff.rfl (exists_congr fun _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
      forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ ?_)
    rw [and_imp]; exact imp_congr Iff.rfl (imp_congr Iff.rfl (rsub θ σθ
      (Fin.lastCases (by simp [σθ, w₀]) (Fin.lastCases (by simp [σθ, y₀, Fin.snoc_castSucc])
        (Fin.lastCases (by simp [σθ, x₀, Fin.snoc_castSucc]) fun i ↦ by
          simp [σθ, Fin.snoc_castSucc])))))
  have hbase : P.Realize Empty.elim (Fin.snoc (Fin.snoc u a) 0) := (hPr 0).mpr fun h0a ↦ by
    obtain ⟨y₀, hy₀⟩ := hall 0 h0a; obtain ⟨w₀, hw₀⟩ := (hnorm (Fin.snoc (Fin.snoc u 0) y₀)).mp hy₀
    obtain ⟨p₀, hp₀⟩ := exists_pairFormula_of_paMinus y₀ w₀
    obtain ⟨c, hc⟩ := exists_betaFormula_base_of_models_iSigma1 p₀
    refine ⟨c, fun x hx p _ y _ w _ hcx hp' ↦ ?_⟩; obtain rfl : x = 0 := le_antisymm hx zero_le
    obtain ⟨_, _, huc⟩ := existsUnique_betaFormula_of_models_iSigma1 c (0 : M)
    obtain rfl : p = p₀ := (huc p hcx).trans (huc p₀ hc).symm
    obtain ⟨rfl, rfl⟩ := pair_eq_of_iDelta0 hp' hp₀; exact hw₀
  have hstep : ∀ z : M, P.Realize Empty.elim (Fin.snoc (Fin.snoc u a) z) →
      P.Realize Empty.elim (Fin.snoc (Fin.snoc u a) (z + 1)) :=
      fun z hz ↦ (hPr (z + 1)).mpr fun hz1a ↦ by
    obtain ⟨c, hc⟩ := (hPr z).mp hz (le_self_add.trans hz1a)
    obtain ⟨y₁, hy₁⟩ := hall (z + 1) hz1a
    obtain ⟨w₁, hw₁⟩ := (hnorm (Fin.snoc (Fin.snoc u (z + 1)) y₁)).mp hy₁
    obtain ⟨p₁, hp₁⟩ := exists_pairFormula_of_paMinus y₁ w₁
    obtain ⟨c', hc'e, hc'n⟩ := exists_betaFormula_extend_of_models_iSigma1 c (z + 1) p₁
    refine ⟨c', fun x hx p _ y _ w _ hcx hp' ↦ ?_⟩
    rcases lt_or_eq_of_le hx with hlt | rfl
    · have hxz := Order.lt_add_one_iff.mp hlt
      have hcx_old := (hc'e x (lt_of_le_of_lt hxz (lt_add_one z)) p).mp hcx
      exact hc x hxz p (betaFormula_le hcx_old) y
        ((pairFormula_le hp').1.trans (betaFormula_le hcx_old))
        w ((pairFormula_le hp').2.trans (betaFormula_le hcx_old)) hcx_old hp'
    · obtain ⟨_, _, huc'⟩ := existsUnique_betaFormula_of_models_iSigma1 c' (z + 1)
      obtain rfl : p = p₁ := (huc' p hcx).trans (huc' p₁ hc'n).symm
      obtain ⟨rfl, rfl⟩ := pair_eq_of_iDelta0 hp' hp₁; exact hw₁
  obtain ⟨b, hb⟩ := (hPr a).mp (realize_sigma_ind_c hP_sig (Fin.snoc u a) hbase hstep a) le_rfl
  refine ⟨b, fun x hxa ↦ ?_⟩; obtain ⟨p, hp, _⟩ := existsUnique_betaFormula_of_models_iSigma1 b x
  obtain ⟨⟨y, w⟩, ⟨hp', hyp, hwp⟩, _⟩ := existsUnique_unpair_of_models_iDelta0 p
  exact ⟨y, hyp.trans (betaFormula_le hp), (hnorm _).mpr ⟨w, hb x hxa p (betaFormula_le hp) y
    (hyp.trans (betaFormula_le hp)) w (hwp.trans (betaFormula_le hp)) hp hp'⟩⟩

/-- Semantic inclusion $\mathrm{I}\Sigma_2 \models \mathrm{B}\Sigma_2$. -/
theorem models_bSigmaTheory_two_of_models_iSigmaTheory_two (M : Type*)
    [Language.arithmetic.Structure M] [M ⊨ iSigmaTheory 2] : M ⊨ bSigmaTheory 2 :=
  models_bSigmaTheory_of_models_iSigmaTheory M (n := 2) (by omega)

/-- Every model of $\mathrm{I}\Sigma_1$ models `expSentence` (totality of $2^x$). -/
theorem models_expSentence_of_models_iSigma1 (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ iSigma1Theory] : M ⊨ expSentence := by
  let _ : M ⊨ iSigmaTheory 1 := iSigmaTheory_one ▸ ‹M ⊨ iSigma1Theory›
  have hpa : M ⊨ paMinusTheory := (models_iSigmaTheory_iff.mp ‹M ⊨ iSigmaTheory 1›).1
  have hID0 : M ⊨ iDelta0Theory := instModelsIDelta0OfISigma1 M
  let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M; obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp hpa
  rw [realize_expSentence_iff]; intro x
  let Φ : AForm 1 := ∃' (betaFormula.substBound ![&1, 0, 1] ⊓ bdAllLe (&0)
    (Term.lt (L := Language.arithmetic) (&2) (&0) ⟹ bdExLe (&1) (bdExLe (&1)
      (betaFormula.substBound ![&1, &2, &3] ⊓ betaFormula.substBound ![&1, &2 + 1, &3 + &3]))))
  have hΦs : Φ.IsArithSigma 1 := ((isOrderDelta0_betaFormula.substBound _).inf (.bdAllLe _
    ((d0_lt _ _).imp (.bdExLe _ (.bdExLe _ ((isOrderDelta0_betaFormula.substBound _).inf
      (isOrderDelta0_betaFormula.substBound _))))))).isArithSigma 1 |>.ex
  have hΦr : ∀ z : M, Φ.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) z) ↔
      ∃ c : M, bf c 0 1 ∧ ∀ i < z, ∃ u ≤ c, ∃ _ ≤ c, bf c i u ∧ bf c (i + 1) (u + u) := fun z ↦ by
    simp only [Φ, bf, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_bdAllLe,
      BoundedFormula.realize_imp, Term.realize_lt, realize_bdExLe, rsub3, realize_zero, realize_one,
      realize_add, rvar]
    exact exists_congr fun c ↦ and_congr Iff.rfl ⟨fun h i hi ↦ h i hi.le hi, fun h i _ hi ↦ h i hi⟩
  have hbase : Φ.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) 0) :=
    (hΦr 0).mpr (let ⟨c, hc⟩ := exists_betaFormula_base_of_models_iSigma1 (1 : M)
      ⟨c, hc, fun _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩)
  have hstep : ∀ z : M, Φ.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) z) →
      Φ.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) (z + 1)) := fun z hz ↦ by
    obtain ⟨c, hc0, hcs⟩ := (hΦr z).mp hz
    obtain ⟨u, hu, _⟩ := existsUnique_betaFormula_of_models_iSigma1 c z
    obtain ⟨c', hc'e, hc'n⟩ := exists_betaFormula_extend_of_models_iSigma1 c (z + 1) (u + u)
    refine (hΦr (z + 1)).mpr
      ⟨c', (hc'e 0 (add_pos_of_nonneg_of_pos zero_le zero_lt_one) 1).mpr hc0, fun i hi ↦ ?_⟩
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hi) with hlt | rfl
    · obtain ⟨w, _, _, _, hw, hv⟩ := hcs i hlt
      have hw' := (hc'e i (hlt.trans (lt_add_one z)) w).mpr hw
      have hv' := (hc'e (i + 1) (add_lt_add_of_lt_of_le hlt le_rfl) (w + w)).mpr hv
      exact ⟨w, betaFormula_le hw', w + w, betaFormula_le hv', hw', hv'⟩
    · have hu' := (hc'e i (lt_add_one i) u).mpr hu
      exact ⟨u, betaFormula_le hu', u + u, betaFormula_le hc'n, hu', hc'n⟩
  obtain ⟨c, hc0, hcs⟩ := (hΦr x).mp (realize_sigma_ind_c (n := 1) hΦs default hbase hstep x)
  obtain ⟨y, hy, _⟩ := existsUnique_betaFormula_of_models_iSigma1 c x
  obtain ⟨⟨a, b⟩, ⟨hp, _, _⟩, _⟩ := existsUnique_unpair_of_models_iDelta0 c
  refine ⟨y, (realize_expGraphFormula_iff x y).mpr ⟨a, b,
    (realize_expWitnessFormula_iff x y a b).mpr
    ⟨(betaFormula_to_betaRem hp hc0).1, fun i hi ↦ ?_, (betaFormula_to_betaRem hp hy).1⟩⟩⟩
  obtain ⟨u, _, _, _, hu, hu2⟩ := hcs i hi
  exact ⟨u, (betaFormula_to_betaRem hp hu).2, (betaFormula_to_betaRem hp hu).1,
    (betaFormula_to_betaRem hp hu2).1⟩

/-- Every downward-closed subsemiring cut of a model of $\mathrm{I}\Delta_0$ is itself a model
of $\mathrm{I}\Delta_0$ with a downward-closed arithmetic embedding. -/
theorem models_iDelta0_of_cut {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0Theory] (S : Subsemiring M)
    (hdown : ∀ x ∈ S, ∀ y : M, y ≤ x → y ∈ S) :
    let _ : LinearOrder S := Subtype.instLinearOrder _
    let _ : CompatibleArithmetic S := compatibleArithmeticOf S
    ∃ (emb : S ↪[Language.arithmetic] M), (∀ x : S, emb x = x.1) ∧
      (∀ (x : S) (y : M), y ≤ emb x → ∃ z : S, emb z = y) ∧
      S ⊨ iDelta0Theory := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let _ : LinearOrder S := Subtype.instLinearOrder _
  let _ : IsStrictOrderedRing S :=
    { add_le_add_left := fun x y h z ↦ add_le_add_left (show x.1 ≤ y.1 from h) z.1,
      zero_le_one := zero_le_one (α := M),
      exists_pair_ne := ⟨0, 1, fun h ↦ one_ne_zero (congrArg Subtype.val h).symm⟩,
      mul_lt_mul_of_pos_left := fun x hx y z hyz ↦
        mul_lt_mul_of_pos_left (α := M) (show y.1 < z.1 from hyz) (show 0 < x.1 from hx),
      mul_lt_mul_of_pos_right := fun x hx y z hyz ↦
        mul_lt_mul_of_pos_right (α := M) (show y.1 < z.1 from hyz) (show 0 < x.1 from hx),
      le_of_add_le_add_left := fun x y z h ↦
        le_of_add_le_add_left (a := x.1) (show x.1 + y.1 ≤ x.1 + z.1 from h) }
  let _ : CanonicallyOrderedAdd S :=
    { le_self_add := fun x y ↦ le_self_add (a := x.1) (b := y.1),
      le_add_self := fun x y ↦ le_add_self (a := x.1) (b := y.1),
      exists_add_of_le := fun {x y} h ↦ let ⟨k, hk⟩ := exists_add_of_le (show x.1 ≤ y.1 from h)
        ⟨⟨k, hdown y.1 y.2 k (hk ▸ le_add_self)⟩, Subtype.ext hk⟩ }
  let _ : SuccOrder S :=
    SuccOrder.ofSuccLeIff (· + 1) fun {x y} ↦ by exact Order.add_one_le_iff (x := x.1) (y := y.1)
  let _ : SuccAddOrder S := ⟨fun _ ↦ rfl⟩
  let _ : CompatibleArithmetic S := compatibleArithmeticOf S
  let emb : S ↪[Language.arithmetic] M :=
    embeddingOfOrderRingHom S.subtype Subtype.val_injective (fun _ _ ↦ Iff.rfl)
  have hI_end : emb.IsEndExtension := fun x y hy ↦ ⟨⟨y, hdown x.1 x.2 y hy⟩, rfl⟩
  have hve : (emb ∘ Empty.elim : Empty → M) = Empty.elim := Subsingleton.elim _ _
  have hI_d0 : S ⊨ iDelta0Theory := by
    rw [iDelta0Theory_def, Language.Theory.model_union_iff]
    refine ⟨models_paMinusTheory_of_discreteOrderedSemiring S, ⟨fun σ ⟨k, φ, hφ, hσ⟩ ↦ ?_⟩⟩
    subst hσ; rw [realize_inductionSentence, Subsingleton.elim (default : Empty → S) Empty.elim]
    intro u ⟨h0s, hs⟩ b; let uM : Fin k → M := fun i ↦ (u i).1
    let Ψ := Term.le (L := Language.arithmetic) (&(Fin.last (k + 1)))
      (&(Fin.castSucc (Fin.last k))) ⟹
      φ.substBound (Fin.snoc (fun i : Fin k ↦ &(i.castSucc.castSucc)) (&(Fin.last (k + 1))))
    have hΨr : ∀ x : M, Ψ.Realize Empty.elim (Fin.snoc (Fin.snoc uM b.1) x) ↔
        x ≤ b.1 → φ.Realize Empty.elim (Fin.snoc uM x) := fun x ↦ by
      simp only [Ψ, BoundedFormula.realize_imp, Term.realize_le, rvar, Fin.snoc_last,
        Fin.snoc_castSucc]
      exact imp_congr Iff.rfl
        (rsub φ _ (Fin.lastCases (by simp) fun i ↦ by simp [Fin.snoc_castSucc]))
    have hI_sub : ∀ x : S, φ.Realize Empty.elim (Fin.snoc u x) ↔
        φ.Realize Empty.elim (Fin.snoc uM x.1) := fun x ↦ by
      have hsn : emb ∘ Fin.snoc u x = Fin.snoc uM x.1 := by
        ext i; refine Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j ↦ by
          simp [uM, Fin.snoc_castSucc]; rfl) i
      simpa [hve, hsn] using
        (hI_end.realize_isOrderDelta0_iff hφ (v := Empty.elim) (xs := Fin.snoc u x)).symm
    exact (hI_sub b).mpr ((hΨr b.1).mp (realize_delta0_induction ((d0_le _ _).imp (hφ.substBound _))
      (Fin.snoc uM b.1) ((hΨr 0).mpr fun _ ↦ (hI_sub 0).mp h0s)
      (fun x hx ↦ (hΨr (x + 1)).mpr fun hx1b ↦ have hxb := le_self_add.trans hx1b
        (hI_sub ⟨x + 1, hdown b.1 b.2 _ hx1b⟩).mp
          (hs ⟨x, hdown b.1 b.2 _ hxb⟩ ((hI_sub ⟨x,
            hdown b.1 b.2 _ hxb⟩).mpr ((hΨr x).mp hx hxb)))) b.1) le_rfl)
  exact ⟨emb, fun _ ↦ rfl, hI_end, hI_d0⟩

/-- Separation $\mathrm{I}\Delta_0 \subsetneq \mathrm{I}\Sigma_1$: there exists a nonstandard cut
modeling `iDelta0Theory` that fails `expSentence` and therefore does not model `iSigma1Theory`. -/
theorem exists_model_iDelta0_not_iSigma1 :
    ∃ (M : Type) (_ : Language.arithmetic.Structure M), Nontrivial M ∧ M ⊨ iDelta0Theory ∧
      ¬ (M ⊨ iSigma1Theory) := by
  obtain ⟨M, _, _, _, _, _, hns, _⟩ := exists_countable_nonstandard_model_trueArithmetic
  have hpa : M ⊨ paMinusTheory := inferInstance
  let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  let _ : M ⊨ iDelta0Theory := models_iDelta0Theory_of_models_peanoTheory M
  let _ : M ⊨ iDelta0ExpTheory := models_iDelta0ExpTheory_of_models_peanoTheory M
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp hpa
  have ha_ex : ∃ a : M, ∀ n : ℕ, (n : M) < a := by
    have : ∃ a : M, a ∉ Set.range (standardEmbedding M) := by
      by_contra h; push Not at h; exact hns fun x ↦ Set.mem_range.mp (h x)
    obtain ⟨a, ha⟩ := this
    exact ⟨a, fun n ↦ by
      simpa [standardEmbedding_apply] using standardEmbedding_lt_of_notMem_range ha n⟩
  obtain ⟨a, ha⟩ := ha_ex; have ha2_ge : (1 : M) ≤ a + 2 :=
    (le_add_self : (1 : M) ≤ 2).trans le_add_self
  let S : Subsemiring M :=
    { carrier := {x : M | ∃ n : ℕ, x ≤ (a + 2) ^ n}, zero_mem' := ⟨0, zero_le⟩,
      one_mem' := ⟨0, le_of_eq (_root_.pow_zero (a + 2)).symm⟩,
      add_mem' := fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ⟨max m₁ m₂ + 1, (add_le_add hm₁ hm₂).trans (by
        calc (a + 2) ^ m₁ + (a + 2) ^ m₂ ≤ (a + 2) ^ max m₁ m₂ + (a + 2) ^ max m₁ m₂ := add_le_add
              (pow_le_pow_right₀ ha2_ge (le_max_left _ _))
                (pow_le_pow_right₀ ha2_ge (le_max_right _ _))
          _ = 2 * (a + 2) ^ max m₁ m₂ := (two_mul _).symm
          _ ≤ (a + 2) * (a + 2) ^ max m₁ m₂ := mul_le_mul_of_nonneg_right le_add_self zero_le
          _ = (a + 2) ^ (max m₁ m₂ + 1) := by rw [pow_succ'])⟩,
      mul_mem' := fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ⟨m₁ + m₂, by
        rw [pow_add]; exact mul_le_mul hm₁ hm₂ zero_le zero_le⟩ }
  let _ : LinearOrder S := Subtype.instLinearOrder _
  let _ : CompatibleArithmetic S := compatibleArithmeticOf S
  obtain ⟨emb, hemb, hI_end_raw, hI_d0⟩ :=
    models_iDelta0_of_cut S (fun _ ⟨n, hn⟩ _ hy ↦ ⟨n, hy.trans hn⟩)
  have hI_end : emb.IsEndExtension := hI_end_raw
  have hve : (emb ∘ Empty.elim : Empty → M) = Empty.elim := Subsingleton.elim _ _
  have hI_not_exp : ¬ (S ⊨ expSentence) := by
    intro hexp; rw [realize_expSentence_iff] at hexp
    obtain ⟨y, hy⟩ := hexp ⟨a, ⟨1, by simp⟩⟩
    obtain ⟨cI, dI, hwit⟩ := (realize_expGraphFormula_iff _ _).mp hy
    have hwitM : expWitnessFormula.Realize Empty.elim ![a, y.1, cI.1, dI.1] := by
      have hsn : emb ∘ ![⟨a, ⟨1, by simp⟩⟩, y, cI, dI] = ![a, y.1, cI.1, dI.1] := by
        ext i; fin_cases i <;> exact hemb _
      simpa [hve, hsn] using (hI_end.realize_isOrderDelta0_iff isOrderDelta0_expWitnessFormula
        (v := Empty.elim) (xs := ![⟨a, ⟨1, by simp⟩⟩, y, cI, dI])).mpr hwit
    obtain ⟨n, hn⟩ := y.2
    rw [(expGraphFormula_iff_eq_pow2 a y.1).mp ((realize_expGraphFormula_iff a y.1).mpr ⟨cI.1, dI.1,
      hwitM⟩)] at hn
    let d : ℕ := 2 * n + 1; have hd_pos : (0 : M) < (d : M) := by
      exact_mod_cast Nat.succ_pos (2 * n)
    obtain ⟨⟨q, r⟩, ⟨hr_lt, ha_div⟩, _⟩ := existsUnique_divMod_of_models_iDelta0 (a := a) hd_pos
    have hq_ge : (d : M) + 1 ≤ q := by
      by_contra hlt; push Not at hlt
      exact (ha (d * (d + 1) + d)).not_gt (by
        calc a = (d : M) * q + r := ha_div
          _ < (d : M) * ((d : M) + 1) + (d : M) :=
            add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hlt.le zero_le) hr_lt
          _ = ((d * (d + 1) + d : ℕ) : M) := by push_cast; ring)
    have ha2_le : a + 2 ≤ q * q := by
      have h1 : r + 2 ≤ q := (show r + 2 = (r + 1) + 1 by ring) ▸
        (add_le_add (Order.add_one_le_iff.mpr hr_lt) (le_rfl : (1 : M) ≤ 1)).trans hq_ge
      calc a + 2 = (d : M) * q + (r + 2) := by rw [ha_div]; ring
        _ ≤ (d : M) * q + q := add_le_add le_rfl h1
        _ = ((d : M) + 1) * q := by ring
        _ ≤ q * q := mul_le_mul_of_nonneg_right hq_ge zero_le
    have hpow_mul : ∀ k : ℕ, (pow2 q) ^ k = pow2 ((k : M) * q) := fun k ↦ by
      induction k with
      | zero => simp [pow2_zero]
      | succ k ih => rw [_root_.pow_succ, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        pow2_add]
    have hpow_lt : (a + 2) ^ n < pow2 a := by
      have h1 : (a + 2) ^ n ≤ q ^ (2 * n) :=
        (pow_le_pow_left₀ zero_le ha2_le n).trans (by
          rw [← _root_.sq, ← _root_.pow_mul, Nat.mul_comm])
      have h3 : (pow2 q) ^ (2 * n) < (pow2 q) ^ (2 * n + 1) := by
        rw [_root_.pow_succ]
        calc (pow2 q) ^ (2 * n) = (pow2 q) ^ (2 * n) * 1 := (mul_one _).symm
          _ < (pow2 q) ^ (2 * n) * pow2 q := mul_lt_mul_of_pos_left
            (((one_le_pos hd_pos).trans_lt (lt_add_one (d : M)) |>.trans_le hq_ge).trans
              (lt_pow2 q)) (pow_pos (pow2_pos q) (2 * n))
      exact lt_of_le_of_lt (h1.trans (pow_le_pow_left₀ zero_le (lt_pow2 q).le (2 * n)))
        (lt_of_lt_of_le h3 (by rw [hpow_mul d]; exact pow2_mono (ha_div ▸ le_self_add)))
    exact hn.not_gt hpow_lt
  exact ⟨S, inferInstance, ⟨⟨0, 1, fun h ↦ one_ne_zero (congrArg Subtype.val h).symm⟩⟩,
    hI_d0, fun hI1 ↦ hI_not_exp (@models_expSentence_of_models_iSigma1 S _ hI1)⟩

end HierarchySchemas

/-! ### 2. Ackermann–Péter Function in $\mathrm{I}\Sigma_2$ -/

section AckermannISigma2

private abbrev p2t {k : ℕ} (a b : ATerm k) : ATerm k := (a + b) * (a + b) + a

private abbrev p3t {k : ℕ} (a b v : ATerm k) : ATerm k := p2t a (p2t b v)

private abbrev p2m {M : Type*} [Add M] [Mul M] (a b : M) : M := (a + b) * (a + b) + a

private abbrev p3m {M : Type*} [Add M] [Mul M] (a b v : M) : M := p2m a (p2m b v)

private lemma p3m_le {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] (a b v : M) : a ≤ p3m a b v ∧ b ≤ p3m a b v ∧ v ≤ p3m a b v := by
  have h1 := polyPairFormula_le ((realize_polyPairFormula_iff a (p2m b v) (p3m a b v)).mpr rfl)
  have h2 := polyPairFormula_le ((realize_polyPairFormula_iff b v (p2m b v)).mpr rfl)
  exact ⟨h1.1, h2.1.trans h1.2, h2.2.trans h1.2⟩

private lemma p3m_inj {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ paMinusTheory] {a₁ b₁ v₁ a₂ b₂ v₂ : M} (h : p3m a₁ b₁ v₁ = p3m a₂ b₂ v₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ v₁ = v₂ := by
  have ⟨ha, hq⟩ := polyPairFormula_injective
    ((realize_polyPairFormula_iff a₁ (p2m b₁ v₁) (p3m a₁ b₁ v₁)).mpr rfl)
    ((realize_polyPairFormula_iff a₂ (p2m b₂ v₂) (p3m a₁ b₁ v₁)).mpr h.symm)
  have ⟨hb, hv⟩ := polyPairFormula_injective
    ((realize_polyPairFormula_iff b₁ v₁ (p2m b₁ v₁)).mpr rfl)
    ((realize_polyPairFormula_iff b₂ v₂ (p2m b₁ v₁)).mpr hq.symm)
  exact ⟨ha, hb, hv⟩

private def ackStepFormula : AForm 5 :=
  ((&2 =' 0) ⊓ (&4 =' (&3 + 1))) ⊔
  ((&3 =' 0) ⊓ bdExLe (&2) ((&2 =' (&5 + 1)) ⊓
    bdExLe (&1) (Term.lt (L :=
      Language.arithmetic) (&6) (&1) ⊓ betaFormula.substBound ![&0, &6, p3t (&5) 1 (&4)]))) ⊔
  bdExLe (&2) (bdExLe (&3) ((&2 =' (&5 + 1)) ⊓ (&3 =' (&6 + 1)) ⊓
    bdExLe (&0) (bdExLe (&1) (Term.lt (L := Language.arithmetic) (&8) (&1) ⊓
        betaFormula.substBound ![&0, &8, p3t (&2) (&6) (&7)]) ⊓
      bdExLe (&1) (Term.lt (L := Language.arithmetic) (&8) (&1) ⊓
        betaFormula.substBound ![&0, &8, p3t (&5) (&7) (&4)]))))

private def ackValidFormula : AForm 2 :=
  bdAllLe (&1) (bdExLe (&0) (bdExLe (&0) (bdExLe (&0)
    (betaFormula.substBound ![&0, &2, p3t (&3) (&4) (&5)] ⊓ ackStepFormula.substBound ![&0, &2, &3,
      &4, &5]))))

/-- $\Delta_0$-formula asserting `(c, L)` encodes a valid Ackermann–Péter trace ending at
`(m, n, y)`. -/
def ackTraceFormula : Language.arithmetic.BoundedFormula Empty 5 :=
  ackValidFormula.substBound ![&3, &4] ⊓ betaFormula.substBound ![&3, &4, p3t (&0) (&1) (&2)]

private lemma isOrderDelta0_ackStepFormula : ackStepFormula.IsOrderDelta0 :=
  (((d0_eq _ _).inf (d0_eq _ _)).sup ((d0_eq _ _).inf (.bdExLe _ ((d0_eq _ _).inf
    (.bdExLe _ ((d0_lt _ _).inf (isOrderDelta0_betaFormula.substBound _))))))).sup
    (.bdExLe _ (.bdExLe _ (((d0_eq _ _).inf (d0_eq _ _)).inf (.bdExLe _
      ((IsOrderDelta0.bdExLe _ ((d0_lt _ _).inf (isOrderDelta0_betaFormula.substBound _))).inf
        (IsOrderDelta0.bdExLe _ ((d0_lt _ _).inf (isOrderDelta0_betaFormula.substBound _))))))))

private lemma isOrderDelta0_ackValidFormula : ackValidFormula.IsOrderDelta0 :=
  .bdAllLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _ ((isOrderDelta0_betaFormula.substBound _).inf
    (isOrderDelta0_ackStepFormula.substBound _)))))

theorem isOrderDelta0_ackTraceFormula : ackTraceFormula.IsOrderDelta0 :=
  (isOrderDelta0_ackValidFormula.substBound _).inf (isOrderDelta0_betaFormula.substBound _)

/-- $\Sigma_1$-graph formula `ackGraphFormula` of the Ackermann–Péter function. -/
def ackGraphFormula : Language.arithmetic.BoundedFormula Empty 3 := ∃' ∃' ackTraceFormula

theorem ackGraphFormula_def : ackGraphFormula = ∃' ∃' ackTraceFormula := by rfl

theorem isOrderSigma1_ackGraphFormula : ackGraphFormula.IsOrderSigma1 :=
  (isOrderDelta0_ackTraceFormula.isOrderSigma1.ex).ex

private lemma realize_ackStep_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (c i a b v : M) : ackStepFormula.Realize Empty.elim ![c, i, a, b, v] ↔
      ((a = 0 ∧ v = b + 1) ∨ (b = 0 ∧ ∃ a' ≤ a, a = a' + 1 ∧ ∃ j ≤ i, j < i ∧
        bf c j (p3m a' 1 v))) ∨
      (∃ a' ≤ a, ∃ b' ≤ b, (a = a' + 1 ∧ b = b' + 1) ∧ ∃ w ≤ c,
        (∃ j₁ ≤ i, j₁ < i ∧ bf c j₁ (p3m a b' w)) ∧ (∃ j₂ ≤ i, j₂ < i ∧ bf c j₂ (p3m a' w v))) := by
  simp only [ackStepFormula, bf, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_bdExLe, Term.realize_lt, rsub3,
    realize_zero, realize_one, realize_add, realize_mul, rvar]; rfl

private lemma realize_ackValid_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (c L : M) : ackValidFormula.Realize Empty.elim ![c, L] ↔
      ∀ i ≤ L, ∃ a ≤ c, ∃ b ≤ c, ∃ v ≤ c, bf c i (p3m a b v) ∧
        ackStepFormula.Realize Empty.elim ![c, i, a, b, v] := by
  simp only [ackValidFormula, bf, realize_bdAllLe, realize_bdExLe, BoundedFormula.realize_inf,
    rsub3, rsub5, realize_add, realize_mul, rvar]; rfl

private lemma realize_ackGraph_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (m n y : M) : ackGraphFormula.Realize Empty.elim ![m, n, y] ↔
      ∃ c L : M, ackValidFormula.Realize Empty.elim ![c, L] ∧ bf c L (p3m m n y) := by
  simp only [ackGraphFormula_def, bf, BoundedFormula.realize_ex, ackTraceFormula,
    BoundedFormula.realize_inf, rsub2, rsub3, realize_add, realize_mul, rvar]; rfl

private lemma ackValid_extend {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ iSigma1Theory] {c L a b v c' : M} (hv : ackValidFormula.Realize Empty.elim ![c, L])
    (hext : ∀ i < L + 1, ∀ r : M, bf c' i r ↔ bf c i r) (hnew : bf c' (L + 1) (p3m a b v))
    (hstep : ackStepFormula.Realize Empty.elim ![c', L + 1, a, b, v]) :
    ackValidFormula.Realize Empty.elim ![c', L + 1] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_ackValid_iff]; intro i hi; rcases lt_or_eq_of_le hi with hlt | rfl
  · obtain ⟨a₀, _, b₀, _, v₀, _, hq, hst⟩ :=
    (realize_ackValid_iff c L).mp hv i (Order.lt_add_one_iff.mp hlt)
    have hq' := (hext i hlt _).mpr hq; have hle := p3m_le a₀ b₀ v₀
    refine ⟨a₀, hle.1.trans (betaFormula_le hq'), b₀, hle.2.1.trans (betaFormula_le hq'),
      v₀, hle.2.2.trans (betaFormula_le hq'), hq', (realize_ackStep_iff _ _ _ _ _).mpr ?_⟩
    rcases (realize_ackStep_iff _ _ _ _ _).mp hst with (h0 | ⟨hb, a', ha, hae, j, hj, hji, htr⟩) |
        ⟨a', ha, b', hb, hab, w, _, ⟨j₁, hj₁, h1, htr₁⟩, ⟨j₂, hj₂, h2, htr₂⟩⟩
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr ⟨hb, a', ha, hae, j, hj, hji, (hext j (hji.trans hlt) _).mpr htr⟩)
    · have ht1 := (hext j₁ (h1.trans hlt) _).mpr htr₁
      exact Or.inr ⟨a', ha, b', hb, hab, w, (p3m_le a₀ b' w).2.2.trans (betaFormula_le ht1),
        ⟨j₁, hj₁, h1, ht1⟩, ⟨j₂, hj₂, h2, (hext j₂ (h2.trans hlt) _).mpr htr₂⟩⟩
  · have hle := p3m_le a b v; have hpc' := betaFormula_le hnew
    exact ⟨a, hle.1.trans hpc', b, hle.2.1.trans hpc', v, hle.2.2.trans hpc', hnew, hstep⟩

private lemma ackGraph_cases {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ iSigma1Theory] {a b v : M} (h : ackGraphFormula.Realize Empty.elim ![a, b, v]) :
    (a = 0 ∧ v = b + 1) ∨
    (∃ a' : M, a = a' + 1 ∧ b = 0 ∧ ackGraphFormula.Realize Empty.elim ![a', 1, v]) ∨
    (∃ a' b' w : M, a = a' + 1 ∧ b = b' + 1 ∧
      ackGraphFormula.Realize Empty.elim ![a, b', w] ∧
        ackGraphFormula.Realize Empty.elim ![a', w, v]) := by
  obtain ⟨c, L, hv, hbp⟩ := (realize_ackGraph_iff a b v).mp h
  obtain ⟨a₀, _, b₀, _, v₀, _, hbq, hst⟩ := (realize_ackValid_iff c L).mp hv L le_rfl
  obtain ⟨_, _, hu⟩ := existsUnique_betaFormula_of_models_iSigma1 c L
  obtain ⟨rfl, rfl, rfl⟩ := p3m_inj ((hu _ hbq).trans (hu _ hbp).symm)
  have hsub : ∀ {j : M}, j ≤ L → ackValidFormula.Realize Empty.elim ![c, j] := fun {j} hj ↦
    (realize_ackValid_iff c j).mpr fun i hi ↦ (realize_ackValid_iff c L).mp hv i (hi.trans hj)
  rcases (realize_ackStep_iff c L a₀ b₀ v₀).mp hst with
    (h0 | ⟨hb0, a', _, hae, j, hjL, _, hbp'⟩) | ⟨a', _, b', _, ⟨hae, hbe⟩, w, _, ⟨j₁, hj₁, _, hbp₁⟩,
      ⟨j₂, hj₂, _, hbp₂⟩⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨a', hae, hb0, (realize_ackGraph_iff _ _ _).mpr ⟨c, j, hsub hjL, hbp'⟩⟩)
  · exact Or.inr (Or.inr ⟨a', b', w, hae, hbe,
      (realize_ackGraph_iff _ _ _).mpr ⟨c, j₁, hsub hj₁, hbp₁⟩, (realize_ackGraph_iff _ _ _).mpr ⟨c,
        j₂, hsub hj₂, hbp₂⟩⟩)

private lemma ackGraphFormula_unique_of_models_iSigma1 {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iSigma1Theory] {m n y₁ y₂ : M}
    (h₁ : ackGraphFormula.Realize Empty.elim ![m, n, y₁])
    (h₂ : ackGraphFormula.Realize Empty.elim ![m, n, y₂]) : y₁ = y₂ := by
  have hI1 : M ⊨ iSigmaTheory 1 := iSigmaTheory_one ▸ ‹M ⊨ iSigma1Theory›
  have hP1 : M ⊨ iPiTheory 1 := (models_iSigmaTheory_iff_models_iPiTheory M 1).mp hI1
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hnz : ∀ x : M, (0 : M) ≠ x + 1 :=
    fun x h ↦ (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne h
  have hAGs : ackGraphFormula.IsArithSigma 1 :=
    ((isOrderDelta0_ackTraceFormula.isArithSigma 1).ex).ex
  let Q : AForm 1 := ∀' ∀' ∀' (ackGraphFormula.substBound ![&0, &1, &2] ⟹
    ackGraphFormula.substBound ![&0, &1, &3] ⟹ (&2 =' &3))
  have hQr : ∀ a : M, Q.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) a) ↔
      ∀ b v₁ v₂ : M, ackGraphFormula.Realize Empty.elim ![a, b, v₁] →
        ackGraphFormula.Realize Empty.elim ![a, b, v₂] → v₁ = v₂ := fun a ↦ by
    simp only [Q, BoundedFormula.realize_all, BoundedFormula.realize_imp, rsub3,
      BoundedFormula.realize_bdEqual, rvar]; rfl
  have hbase : Q.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) 0) :=
    (hQr 0).mpr fun b v₁ v₂ g₁ g₂ ↦ by
    rcases ackGraph_cases g₁ with ⟨_, rfl⟩ | ⟨a', ha, _⟩ | ⟨a', _, _, ha, _⟩
    · rcases ackGraph_cases g₂ with ⟨_, rfl⟩ | ⟨a', ha, _⟩ | ⟨a', _, _, ha, _⟩
      · rfl
      · exact absurd ha (hnz a')
      · exact absurd ha (hnz a')
    · exact absurd ha (hnz a')
    · exact absurd ha (hnz a')
  have hstep : ∀ a : M, Q.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) a) →
      Q.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) (a + 1)) :=
        fun a ha ↦ (hQr (a + 1)).mpr fun b ↦ by
    have iha := (hQr a).mp ha
    let R : AForm 2 := ∀' ∀' (ackGraphFormula.substBound ![&0 + 1, &1, &2] ⟹
      ackGraphFormula.substBound ![&0 + 1, &1, &3] ⟹ (&2 =' &3))
    have hRr : ∀ k : M, R.Realize Empty.elim (Fin.snoc ![a] k) ↔
        ∀ v₁ v₂ : M, ackGraphFormula.Realize Empty.elim ![a + 1, k, v₁] →
          ackGraphFormula.Realize Empty.elim ![a + 1, k, v₂] → v₁ = v₂ := fun k ↦ by
      simp only [R, BoundedFormula.realize_all, BoundedFormula.realize_imp, rsub3,
        BoundedFormula.realize_bdEqual, realize_add, realize_one, rvar]; rfl
    refine (hRr b).mp (realize_pi_ind_c (n := 1) (IsArithPi.all (IsArithPi.all (IsArithPi.imp
      ((isArithDepth_substBound _).1 hAGs) (IsArithPi.imp ((isArithDepth_substBound _).1 hAGs)
        ((d0_eq _ _).isArithPi 1))))) ![a] ?_ ?_ b)
    · refine (hRr 0).mpr fun v₁ v₂ g₁ g₂ ↦ ?_
      rcases ackGraph_cases g₁ with ⟨h0, _⟩ | ⟨a₁, ha1, _, g1'⟩ | ⟨_, b₁, _, _, hb1, _⟩
      · exact absurd h0.symm (hnz a)
      · rcases ackGraph_cases g₂ with ⟨h0, _⟩ | ⟨a₂, ha2, _, g2'⟩ | ⟨_, b₂, _, _, hb2, _⟩
        · exact absurd h0.symm (hnz a)
        · obtain rfl := add_right_cancel ha1; obtain rfl :=
          add_right_cancel ha2; exact iha 1 v₁ v₂ g1' g2'
        · exact absurd hb2 (hnz b₂)
      · exact absurd hb1 (hnz b₁)
    · intro k hk; refine (hRr (k + 1)).mpr fun v₁ v₂ g₁ g₂ ↦ ?_
      rcases ackGraph_cases g₁ with ⟨h0, _⟩ | ⟨_, _, hb0, _⟩ | ⟨a₁, b₁, w₁, ha1, hb1, gw1, gv1⟩
      · exact absurd h0.symm (hnz a)
      · exact absurd hb0.symm (hnz k)
      · rcases ackGraph_cases g₂ with ⟨h0, _⟩ | ⟨_, _, hb0, _⟩ | ⟨a₂, b₂, w₂, ha2, hb2, gw2, gv2⟩
        · exact absurd h0.symm (hnz a)
        · exact absurd hb0.symm (hnz k)
        · obtain rfl := add_right_cancel ha1; obtain rfl := add_right_cancel ha2
          obtain rfl := add_right_cancel hb1; obtain rfl := add_right_cancel hb2
          obtain rfl : w₁ = w₂ := (hRr k).mp hk w₁ w₂ gw1 gw2; exact iha w₁ v₁ v₂ gv1 gv2
  exact (hQr m).mp (realize_pi_ind_c (n := 1) (IsArithPi.all (IsArithPi.all (IsArithPi.all
    (IsArithPi.imp ((isArithDepth_substBound _).1 hAGs) (IsArithPi.imp
      ((isArithDepth_substBound _).1 hAGs)
        ((d0_eq _ _).isArithPi 1)))))) default hbase hstep m) n y₁ y₂ h₁ h₂

/-- Every model of $\mathrm{I}\Sigma_2$ proves totality and uniqueness of the Ackermann–Péter
function `ackGraphFormula`. -/
theorem existsUnique_ackGraphFormula_of_models_iSigma2 (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ iSigmaTheory 2] (m n : M) : ∃! y : M, ackGraphFormula.Realize Empty.elim ![m, n, y] := by
  have hpa : M ⊨ paMinusTheory := (models_iSigmaTheory_iff.mp ‹M ⊨ iSigmaTheory 2›).1
  let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M; obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp hpa
  have hI1 : M ⊨ iSigma1Theory :=
    iSigmaTheory_one ▸ @Theory.Model.mono _ M _ _ _ ‹M ⊨ iSigmaTheory 2›
      (iSigmaTheory_mono (by omega))
  have hI1' : M ⊨ iSigmaTheory 1 := iSigmaTheory_one ▸ hI1
  have hP2 : M ⊨ iPiTheory 2 := (models_iSigmaTheory_iff_models_iPiTheory M 2).mp inferInstance
  let ExtBody : AForm 7 := ackValidFormula.substBound ![&4, &5] ⊓ Term.le (L :=
    Language.arithmetic) (&3) (&5) ⊓
    bdAllLe (&3) (bdAllLe (&2) (betaFormula.substBound ![&2, &7, &8] ⟹ betaFormula.substBound ![&4,
      &7, &8])) ⊓
    betaFormula.substBound ![&4, &5, p3t (&0) (&1) (&6)]
  let ExtF : AForm 4 := ackValidFormula.substBound ![&2, &3] ⟹ ∃' ∃' ∃' ExtBody
  have hExtS1 : ExtF.IsArithSigma 1 :=
    IsArithSigma.imp ((isOrderDelta0_ackValidFormula.substBound _).isArithPi 1)
    (((((isOrderDelta0_ackValidFormula.substBound _).inf (d0_le _ _)).inf
      (.bdAllLe _ (.bdAllLe _ ((isOrderDelta0_betaFormula.substBound _).imp
        (isOrderDelta0_betaFormula.substBound _))))).inf
      (isOrderDelta0_betaFormula.substBound _) |>.isArithSigma 1).ex.ex.ex)
  have hExtR : ∀ m₀ n₀ c₀ L₀ : M, ExtF.Realize Empty.elim ![m₀, n₀, c₀, L₀] ↔
      (ackValidFormula.Realize Empty.elim ![c₀, L₀] →
        ∃ c L y : M, ackValidFormula.Realize Empty.elim ![c, L] ∧ L₀ ≤ L ∧
        (∀ i ≤ L₀, ∀ r ≤ c₀, bf c₀ i r → bf c i r) ∧ bf c L (p3m m₀ n₀ y)) := fun m₀ n₀ c₀ L₀ ↦ by
    simp only [ExtF, ExtBody, bf, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, Term.realize_le, realize_bdAllLe, rsub2, rsub3, realize_add,
        realize_mul, rvar]
    exact imp_congr Iff.rfl (exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ by
      simp only [and_assoc]; rfl)
  let Φ : AForm 1 := ∀' ∀' ∀' ExtF
  have hΦr : ∀ m₀ : M, Φ.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) m₀) ↔
      ∀ n₀ c₀ L₀ : M, ExtF.Realize Empty.elim ![m₀, n₀, c₀, L₀] := fun m₀ ↦ by
    simp only [Φ, BoundedFormula.realize_all]
    exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      iff_of_eq (congrArg _ (by ext i; fin_cases i <;> rfl))
  have hbase : Φ.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) 0) :=
    (hΦr 0).mpr fun n₀ c₀ L₀ ↦ (hExtR 0 n₀ c₀ L₀).mpr fun hv₀ ↦ by
      obtain ⟨c, hce, hcn⟩ :=
        exists_betaFormula_extend_of_models_iSigma1 c₀ (L₀ + 1) (p3m 0 n₀ (n₀ + 1))
      exact ⟨c, L₀ + 1, n₀ +
        1, ackValid_extend hv₀ hce hcn ((realize_ackStep_iff _ _ _ _ _).mpr (Or.inl (Or.inl ⟨rfl,
          rfl⟩))),
        le_self_add, fun i hi r _ hr ↦ (hce i (lt_of_le_of_lt hi (lt_add_one L₀)) r).mpr hr, hcn⟩
  have hstep : ∀ m₀ : M, Φ.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) m₀) →
      Φ.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) (m₀ + 1)) := fun m₀ hm₀ ↦
    (hΦr (m₀ + 1)).mpr fun n₀ c₀ L₀ ↦ by
      have ihm := fun n' c' L' ↦ (hExtR m₀ n' c' L').mp ((hΦr m₀).mp hm₀ n' c' L')
      let Ψ : AForm 4 := ExtF.substBound ![&0 + 1, &3, &1, &2]
      have hΨr : ∀ k : M, Ψ.Realize Empty.elim (Fin.snoc ![m₀, c₀, L₀] k) ↔
        ExtF.Realize Empty.elim ![m₀ + 1, k, c₀, L₀] :=
        fun k ↦ rsub ExtF _ (fun i ↦ by fin_cases i <;> simp)
      refine (hΨr n₀).mp (realize_sigma_ind_c (n :=
        1) ((isArithDepth_substBound _).1 hExtS1) ![m₀, c₀, L₀] ?_ ?_ n₀)
      · refine (hΨr 0).mpr ((hExtR (m₀ + 1) 0 c₀ L₀).mpr fun hv₀ ↦ ?_)
        obtain ⟨c₁, L₁, y, hv₁, hL01, he1, hy1⟩ := ihm 1 c₀ L₀ hv₀
        obtain ⟨c₂, hce, hcn⟩ :=
          exists_betaFormula_extend_of_models_iSigma1 c₁ (L₁ + 1) (p3m (m₀ + 1) 0 y)
        exact ⟨c₂, L₁ + 1, y, ackValid_extend hv₁ hce hcn ((realize_ackStep_iff _ _ _ _ _).mpr
          (Or.inl (Or.inr ⟨rfl, m₀, le_self_add, rfl, L₁, le_self_add, lt_add_one L₁,
            (hce L₁ (lt_add_one L₁) _).mpr hy1⟩))), hL01.trans le_self_add,
          fun i hi r hr0 hr ↦ (hce i (lt_of_le_of_lt (hi.trans hL01) (lt_add_one L₁)) r).mpr
            (he1 i hi r hr0 hr), hcn⟩
      · intro k hk; refine (hΨr (k + 1)).mpr ((hExtR (m₀ + 1) (k + 1) c₀ L₀).mpr fun hv₀ ↦ ?_)
        obtain ⟨c₁, L₁, w, hv₁, hL01, he1, hw1⟩ := (hExtR (m₀ + 1) k c₀ L₀).mp ((hΨr k).mp hk) hv₀
        obtain ⟨c₂, L₂, y, hv₂, hL12, he2, hy2⟩ := ihm w c₁ L₁ hv₁
        obtain ⟨c₃, hce, hcn⟩ :=
          exists_betaFormula_extend_of_models_iSigma1 c₂ (L₂ + 1) (p3m (m₀ + 1) (k + 1) y)
        have hw3 := (hce L₁ (lt_of_le_of_lt hL12 (lt_add_one L₂)) _).mpr
          (he2 L₁ le_rfl _ (betaFormula_le hw1) hw1)
        exact ⟨c₃, L₂ + 1, y, ackValid_extend hv₂ hce hcn ((realize_ackStep_iff _ _ _ _ _).mpr
          (Or.inr ⟨m₀, le_self_add, k, le_self_add, ⟨rfl, rfl⟩, w, (p3m_le (m₀ +
            1) k w).2.2.trans (betaFormula_le hw3),
            ⟨L₁, hL12.trans le_self_add, lt_of_le_of_lt hL12 (lt_add_one L₂), hw3⟩,
            ⟨L₂, le_self_add, lt_add_one L₂, (hce L₂ (lt_add_one L₂) _).mpr hy2⟩⟩)),
              (hL01.trans hL12).trans le_self_add,
          fun i hi r hr0 hr ↦
            (hce i (lt_of_le_of_lt (hi.trans (hL01.trans hL12)) (lt_add_one L₂)) r).mpr
            (he2 i (hi.trans hL01) r (betaFormula_le (he1 i hi r hr0 hr)) (he1 i hi r hr0 hr)), hcn⟩
  obtain ⟨c₀, hc₀⟩ := exists_betaFormula_base_of_models_iSigma1 (p3m (0 : M) 0 1)
  have hv₀ : ackValidFormula.Realize Empty.elim ![c₀, 0] :=
    (realize_ackValid_iff c₀ 0).mpr fun i hi ↦ by
    obtain rfl : i = 0 := le_antisymm hi zero_le; have hle := p3m_le (0 : M) 0 1; have hc :=
      betaFormula_le hc₀
    exact ⟨0, hle.1.trans hc, 0, hle.2.1.trans hc, 1, hle.2.2.trans hc, hc₀,
      (realize_ackStep_iff _ _ _ _ _).mpr (Or.inl (Or.inl ⟨rfl, (zero_add 1).symm⟩))⟩
  obtain ⟨c, L, y, hv, _, _, hy⟩ := (hExtR m n c₀ 0).mp ((hΦr m).mp
    (realize_pi_ind_c (n :=
      2) (hExtS1.isArithPi_succ.all.all.all) default hbase hstep m) n c₀ 0) hv₀
  exact ⟨y, (realize_ackGraph_iff m n y).mpr ⟨c, L, hv, hy⟩,
    fun _ hy' ↦ ackGraphFormula_unique_of_models_iSigma1 hy' ((realize_ackGraph_iff m n y).mpr ⟨c,
      L, hv, hy⟩)⟩

/-- On the standard model $\mathbb{N}$, `ackGraphFormula` defines the exact graph of `ack`. -/
theorem ackGraphFormula_nat_iff (m n y : ℕ) : ackGraphFormula.Realize Empty.elim ![m, n, y] ↔
    y = ack m n := by
  have hsound : ∀ m n y : ℕ, ackGraphFormula.Realize Empty.elim ![m, n, y] → y = ack m n := by
    intro m; induction m with
    | zero =>
      intro n y h; rcases ackGraph_cases h with ⟨_, rfl⟩ | ⟨a', ha, _⟩ | ⟨a', _, _, ha, _⟩
      · exact (ack_zero n).symm
      · exact absurd ha (Nat.succ_ne_zero a').symm
      · exact absurd ha (Nat.succ_ne_zero a').symm
    | succ m ihm =>
      intro n; induction n with
      | zero =>
        intro y h; rcases ackGraph_cases h with ⟨ha, _⟩ | ⟨a', ha, _, g⟩ | ⟨_, b', _, _, hb, _⟩
        · exact absurd ha (Nat.succ_ne_zero m)
        · obtain rfl : m = a' := Nat.succ.inj ha; rw [ihm 1 y g, ack_succ_zero]
        · exact absurd hb (Nat.succ_ne_zero b').symm
      | succ n ihn =>
        intro y h; rcases ackGraph_cases h with ⟨ha, _⟩ | ⟨_, _, hb, _⟩ | ⟨a', b', w, ha, hb, gw,
          gv⟩
        · exact absurd ha (Nat.succ_ne_zero m)
        · exact absurd hb (Nat.succ_ne_zero n)
        · obtain rfl : m = a' := Nat.succ.inj ha; obtain rfl : n = b' :=
          Nat.succ.inj hb; rw [ihm w y gv, ihn w gw, ack_succ_succ]
  refine ⟨hsound m n y, fun h ↦ ?_⟩
  have : ℕ ⊨ iSigmaTheory 2 := nat_models_iSigmaTheory 2
  obtain ⟨y', hy', _⟩ := existsUnique_ackGraphFormula_of_models_iSigma2 ℕ m n
  exact (h.trans (hsound m n y' hy').symm) ▸ hy'

/-- Sentence asserting totality of the two-argument Ackermann–Péter function. -/
def ackTotalSentence : Language.arithmetic.Sentence := ∀' ∀' ∃' ackGraphFormula

theorem ackTotalSentence_def : ackTotalSentence = ∀' ∀' ∃' ackGraphFormula := by rfl

/-- Sentence asserting totality of the diagonal Ackermann–Péter function $n \mapsto A(n, n)$. -/
def ackDiagTotalSentence : Language.arithmetic.Sentence :=
    ∀' ∃' (ackGraphFormula.substBound ![&0, &0, &1])

theorem ackDiagTotalSentence_def : ackDiagTotalSentence =
    ∀' ∃' (ackGraphFormula.substBound ![&0, &0, &1]) := by rfl

theorem models_ackTotalSentence_of_models_iSigma2 (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ iSigmaTheory 2] : M ⊨ ackTotalSentence := by
  rw [ackTotalSentence_def]; change (∀' ∀' ∃' ackGraphFormula : AForm 0).Realize default ![]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex]
  intro m n; obtain ⟨y, hy, _⟩ := existsUnique_ackGraphFormula_of_models_iSigma2 M m n
  exact ⟨y, by convert hy using 2; ext i; fin_cases i <;> rfl⟩

theorem models_ackDiagTotalSentence_of_models_iSigma2 (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ iSigmaTheory 2] : M ⊨ ackDiagTotalSentence := by
  rw [ackDiagTotalSentence_def]; change (∀' ∃' (ackGraphFormula.substBound ![&0, &0,
    &1]) : AForm 0).Realize default ![]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex]
  intro n; obtain ⟨y, hy, _⟩ := existsUnique_ackGraphFormula_of_models_iSigma2 M n n
  refine ⟨y, ?_⟩; rw [Subsingleton.elim (default : Empty → M) Empty.elim, rsub3]; exact hy

theorem hilbertProves_ackDiagTotalSentence_iSigma2 :
    (iSigmaTheory 2).Provable ackDiagTotalSentence := by
  rw [Theory.provable_iff_models]
  intro M v xs; rw [Subsingleton.elim v default, Subsingleton.elim xs (![] : Fin 0 → M)]
  exact models_ackDiagTotalSentence_of_models_iSigma2 M

end AckermannISigma2

end Logic.ParsonsGLDialectica
