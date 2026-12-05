module

public import PaperLib.ModelTheory.SequentialTheory.Hierarchy
public import PaperLib.ModelTheory.SequentialTheory.IDelta0Exp
public import PaperLib.ModelTheory.SequentialTheory.Sequential

import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding
import PaperLib.ModelTheory.SequentialTheory.ExpCoding
import TauCeti.ModelTheory.Semantics

/-!
# Fragment $\mathrm{I}\Sigma_1$ and Sequentiality via Gödel's $\beta$-Function

This module formalizes the first-order arithmetic fragment `FirstOrder.Arithmetic.iSigma1Theory`
($\mathrm{I}\Sigma_1$) over `FirstOrder.Language.arithmetic`, serving as the sequential base theory
for iterated compositional truth extensions
$\mathsf{CT}_\omega^-[\mathrm{I}\Sigma_1] + \mathsf{Int}$:

1. **Axiomatization and subtheory hierarchy**: defines `sigma1InductionSchema` (parametric
   induction for `IsArithSigma 1` formulas) and `iSigma1Theory` (`paMinusTheory ∪
   sigma1InductionSchema`), proves `iDelta0Theory ⊆ iSigma1Theory ⊆ peanoTheory`, sound modeling
   on `ℕ`, and uniform arithmetical complexity bound `isArithSigma_four_of_mem_iSigma1Theory`.
2. **Coding and Pudlák sequentiality**: proves $\Pi_1$-induction, the $\Sigma_1$ least-number
   principle, Bézout's identity and two-modulus Chinese Remainder Theorem, totality and uniqueness
   of Gödel's `betaFormula` (`existsUnique_betaFormula_of_models_iSigma1`), $\beta$-base and
   $\beta$-sequence extension (`exists_betaFormula_base_of_models_iSigma1`,
   `exists_betaFormula_extend_of_models_iSigma1`), and sequentiality (`iSigma1Theory_isSequential`).
3. **Nontrivial separation witnesses**: establishes `Nat.models_iSigma1Theory` (`ℕ ⊨ iSigma1Theory`)
   and refutes `iSigma1Theory` on Kaye's nonstandard polynomial semiring `NonnegIntPoly`
   (`NonnegIntPoly.not_models_iSigma1Theory`, `not_entails_iSigma1Theory_paMinusTheory`).

## Main declarations

- `FirstOrder.Arithmetic.sigma1InductionSchema`, `FirstOrder.Arithmetic.sigma1InductionSchema_def`,
  `FirstOrder.Arithmetic.mem_sigma1InductionSchema_iff`,
  `FirstOrder.Arithmetic.delta0InductionSchema_subset_sigma1InductionSchema`,
  `FirstOrder.Arithmetic.sigma1InductionSchema_subset_peanoInductionSchema`.
- `FirstOrder.Arithmetic.iSigma1Theory`, `FirstOrder.Arithmetic.iSigma1Theory_def`,
  `FirstOrder.Arithmetic.mem_iSigma1Theory_iff`, `FirstOrder.Arithmetic.models_iSigma1Theory_iff`,
  `FirstOrder.Arithmetic.iDelta0Theory_subset_iSigma1Theory`,
  `FirstOrder.Arithmetic.iSigma1Theory_subset_peanoTheory`,
  `FirstOrder.Arithmetic.isArithSigma_four_of_mem_iSigma1Theory`.
- `FirstOrder.Arithmetic.existsUnique_betaFormula_of_models_iSigma1`,
  `FirstOrder.Arithmetic.exists_betaFormula_base_of_models_iSigma1`,
  `FirstOrder.Arithmetic.exists_betaFormula_extend_of_models_iSigma1`,
  `FirstOrder.Arithmetic.iSigma1Theory_isSequential`.
- `Nat.models_iSigma1Theory`, `FirstOrder.Arithmetic.NonnegIntPoly.not_models_iSigma1Theory`,
  `FirstOrder.Arithmetic.iSigma1Theory_ne_paMinusTheory`,
  `FirstOrder.Arithmetic.not_entails_iSigma1Theory_paMinusTheory`.
-/

@[expose] public section

/-! ### 1. Fragment $\mathrm{I}\Sigma_1$, $\Pi_1$-Induction, $\beta$-Extension, and Sequentiality -/

namespace FirstOrder.Arithmetic

open FirstOrder Language Structure BoundedFormula

private lemma realize_bvar_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) =
      xs i := rfl

private lemma realize_subst3_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k <;> rfl

private lemma d0_eq {k : ℕ} (a b : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (a =' b).IsOrderDelta0 := (BoundedFormula.IsAtomic.equal a b).isOrderDelta0

private lemma d0_le {k : ℕ} (a b : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (a.le b).IsOrderDelta0 := (BoundedFormula.IsAtomic.rel leSymb ![a, b]).isOrderDelta0

private lemma d0_lt {k : ℕ} (a b : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (a.lt b).IsOrderDelta0 := (d0_le a b).inf (d0_le b a).not

/-- The $\Sigma_1$-induction schema consisting of `inductionSentence φ` for all
`φ.IsArithSigma 1`. -/
def sigma1InductionSchema : Language.arithmetic.Theory :=
  {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
    φ.IsArithSigma 1 ∧ σ = inductionSentence φ}

/-- Definitional equation unfolding `sigma1InductionSchema`. -/
theorem sigma1InductionSchema_def : sigma1InductionSchema =
    {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
      φ.IsArithSigma 1 ∧ σ = inductionSentence φ} := rfl

/-- Membership characterization for `sigma1InductionSchema`. -/
@[simp, grind =] theorem mem_sigma1InductionSchema_iff {σ : Language.arithmetic.Sentence} :
    σ ∈ sigma1InductionSchema ↔ ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
      φ.IsArithSigma 1 ∧ σ = inductionSentence φ := Iff.rfl

/-- Every `IsArithSigma 1` induction sentence belongs to `sigma1InductionSchema`. -/
theorem inductionSentence_mem_sigma1InductionSchema {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty (k + 1)} (hφ : φ.IsArithSigma 1) :
    inductionSentence φ ∈ sigma1InductionSchema := ⟨k, φ, hφ, rfl⟩

/-- `delta0InductionSchema` is contained in `sigma1InductionSchema`. -/
theorem delta0InductionSchema_subset_sigma1InductionSchema :
    delta0InductionSchema ⊆ sigma1InductionSchema :=
  fun _ ⟨k, φ, hφ, h⟩ ↦ ⟨k, φ, hφ.isArithSigma 1, h⟩

/-- `sigma1InductionSchema` is contained in `peanoInductionSchema`. -/
theorem sigma1InductionSchema_subset_peanoInductionSchema :
    sigma1InductionSchema ⊆ peanoInductionSchema :=
  fun _ ⟨_, φ, _, h⟩ ↦ h ▸ inductionSentence_mem_peanoInductionSchema φ

/-- First-order arithmetic fragment `iSigma1Theory` ($\mathrm{I}\Sigma_1$): `paMinusTheory` together
with `sigma1InductionSchema`. -/
def iSigma1Theory : Language.arithmetic.Theory := paMinusTheory ∪ sigma1InductionSchema

/-- Definitional equation unfolding `iSigma1Theory`. -/
theorem iSigma1Theory_def : iSigma1Theory = paMinusTheory ∪ sigma1InductionSchema := rfl

/-- Membership characterization for `iSigma1Theory`. -/
@[simp, grind =] theorem mem_iSigma1Theory_iff {σ : Language.arithmetic.Sentence} :
    σ ∈ iSigma1Theory ↔ σ ∈ paMinusTheory ∨ σ ∈ sigma1InductionSchema := Iff.rfl

/-- Model characterization for `iSigma1Theory`. -/
theorem models_iSigma1Theory_iff {M : Type*} [Language.arithmetic.Structure M] :
    M ⊨ iSigma1Theory ↔ M ⊨ paMinusTheory ∧ M ⊨ sigma1InductionSchema :=
  Language.Theory.model_union_iff

/-- `paMinusTheory` is a subtheory of `iSigma1Theory`. -/
theorem paMinusTheory_subset_iSigma1Theory : paMinusTheory ⊆ iSigma1Theory := Set.subset_union_left

/-- `sigma1InductionSchema` is a subtheory of `iSigma1Theory`. -/
theorem sigma1InductionSchema_subset_iSigma1Theory :
    sigma1InductionSchema ⊆ iSigma1Theory := Set.subset_union_right

/-- Every `IsArithSigma 1` induction sentence belongs to `iSigma1Theory`. -/
theorem inductionSentence_mem_iSigma1Theory {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty (k + 1)} (hφ : φ.IsArithSigma 1) :
    inductionSentence φ ∈ iSigma1Theory :=
  sigma1InductionSchema_subset_iSigma1Theory (inductionSentence_mem_sigma1InductionSchema hφ)

/-- `iDelta0Theory` is a subtheory of `iSigma1Theory`. -/
theorem iDelta0Theory_subset_iSigma1Theory : iDelta0Theory ⊆ iSigma1Theory :=
  Set.union_subset paMinusTheory_subset_iSigma1Theory
    (delta0InductionSchema_subset_sigma1InductionSchema.trans
      sigma1InductionSchema_subset_iSigma1Theory)

/-- `iSigma1Theory` is a subtheory of `peanoTheory`. -/
theorem iSigma1Theory_subset_peanoTheory : iSigma1Theory ⊆ peanoTheory :=
  Set.union_subset paMinusTheory_subset_peanoTheory
    (sigma1InductionSchema_subset_peanoInductionSchema.trans
      peanoInductionSchema_subset_peanoTheory)

/-- Every model of `iSigma1Theory` canonically models `paMinusTheory`. -/
instance instModelsPaMinusOfISigma1 (M : Type*) [Language.arithmetic.Structure M]
    [h : M ⊨ iSigma1Theory] : M ⊨ paMinusTheory := h.mono paMinusTheory_subset_iSigma1Theory

/-- Every model of `iSigma1Theory` canonically models `iDelta0Theory`. -/
instance instModelsIDelta0OfISigma1 (M : Type*) [Language.arithmetic.Structure M]
    [h : M ⊨ iSigma1Theory] : M ⊨ iDelta0Theory := h.mono iDelta0Theory_subset_iSigma1Theory

/-- Every model of `peanoTheory` models `iSigma1Theory`. -/
theorem models_iSigma1Theory_of_models_peanoTheory (M : Type*) [Language.arithmetic.Structure M]
    [h : M ⊨ peanoTheory] : M ⊨ iSigma1Theory := h.mono iSigma1Theory_subset_peanoTheory
end FirstOrder.Arithmetic

namespace Nat
/-- Standard arithmetic `ℕ` models `FirstOrder.Arithmetic.iSigma1Theory`. -/
instance models_iSigma1Theory : ℕ ⊨ FirstOrder.Arithmetic.iSigma1Theory :=
  (inferInstance : ℕ ⊨ FirstOrder.Arithmetic.peanoTheory).mono
    FirstOrder.Arithmetic.iSigma1Theory_subset_peanoTheory
end Nat

namespace FirstOrder.Arithmetic
open Language Structure BoundedFormula
section ISigma1ArithDepth

private lemma isArithSigma_substBound {L : Language} [L.IsOrdered] {α : Type*} :
    ∀ {n m d : ℕ} {φ : L.BoundedFormula α n} (σ : Fin n → L.Term (α ⊕ Fin m)),
      (φ.IsArithSigma d → (φ.substBound σ).IsArithSigma d) ∧
      (φ.IsArithPi d → (φ.substBound σ).IsArithPi d) := by
  intro n m d φ σ
  have hc : ∀ {n m : ℕ} (φ : L.BoundedFormula α n) (σ : Fin n → L.Term (α ⊕ Fin m)),
      (arithDepth (φ.substBound σ)).1 ≤ (arithDepth φ).1 ∧
      (arithDepth (φ.substBound σ)).2 ≤ (arithDepth φ).2 := by
    intro n m φ; induction φ generalizing m with
    | falsum | equal _ _ | rel _ _ => intro _; simp [arithDepth, substBound, collapseDepth]
    | imp φ₁ φ₂ ih₁ ih₂ =>
      intro σ; by_cases hd : (φ₁.imp φ₂).IsOrderDelta0
      · simp [arithDepth, collapseDepth_of _ (hd.substBound σ)]
      · have i1 := ih₁ σ; have i2 := ih₂ σ
        by_cases hs : ((φ₁.imp φ₂).substBound σ).IsOrderDelta0
        · simp [arithDepth, collapseDepth_of _ hs]
        · simp only [arithDepth_def, substBound] at hs hd ⊢
          rw [collapseDepth_imp_of_not _ hs, collapseDepth_imp_of_not _ hd]
          exact ⟨max_le_max i1.2 i2.1, max_le_max i1.1 i2.2⟩
    | all φ ih =>
      intro σ; by_cases hd : φ.all.IsOrderDelta0
      · simp [arithDepth, collapseDepth_of _ (hd.substBound σ)]
      · have ih' := ih (Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))
        by_cases hs : (φ.all.substBound σ).IsOrderDelta0
        · simp [arithDepth, collapseDepth_of _ hs]
        · simp only [arithDepth_def, substBound] at hs hd ⊢
          rw [collapseDepth_all_of_not _ hs, collapseDepth_all_of_not _ hd]
          exact ⟨Nat.add_le_add_right (max_le_max le_rfl ih'.2) 1, max_le_max le_rfl ih'.2⟩
  exact ⟨fun h ↦ le_trans (hc φ σ).1 h, fun h ↦ le_trans (hc φ σ).2 h⟩

private lemma isArithPi_alls {L : Language} [L.IsOrdered] {α : Type*} {n : ℕ} :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k), φ.IsArithPi (n + 1) → φ.alls.IsArithPi (n + 1)
  | 0, _, hφ => hφ
  | _ + 1, φ, hφ => isArithPi_alls φ.all hφ.all

private lemma isArithSigma_four_of_paMinusTheory : ∀ σ ∈ paMinusTheory, σ.IsArithSigma 4 := by
  intro σ hσ; refine IsArithPi.isArithSigma_succ ?_
  simp only [paMinusTheory_def, Language.linearOrderTheory, Language.partialOrderTheory,
    Language.preorderTheory, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl)
  · exact ((d0_le _ _).sup (d0_le _ _)).isArithPi 3 |>.all.all
  · exact (IsArithPi.imp ((d0_le _ _).isArithSigma 3)
      (IsArithPi.imp ((d0_le _ _).isArithSigma 3) ((d0_eq _ _).isArithPi 3))).all.all
  · exact ((d0_le _ _).isArithPi 3).all
  · exact (IsArithPi.imp ((d0_le _ _).isArithSigma 3)
      (IsArithPi.imp ((d0_le _ _).isArithSigma 3) ((d0_le _ _).isArithPi 3))).all.all.all
  · exact ((d0_eq _ _).isArithPi 3).all.all.all
  · exact ((d0_eq _ _).isArithPi 3).all.all
  · exact ((d0_eq _ _).isArithPi 3).all
  · exact ((d0_eq _ _).isArithPi 3).all.all.all
  · exact ((d0_eq _ _).isArithPi 3).all.all
  · exact ((d0_eq _ _).isArithPi 3).all
  · exact ((d0_eq _ _).isArithPi 3).all
  · exact ((d0_eq _ _).isArithPi 3).all.all.all
  · exact (d0_eq _ _).not.isArithPi 3
  · exact (IsArithPi.imp ((d0_lt _ _).isArithSigma 3) ((d0_lt _ _).isArithPi 3)).all.all.all
  · exact (IsArithPi.imp (((d0_lt _ _).inf (d0_lt _ _)).isArithSigma 3)
      ((d0_lt _ _).isArithPi 3)).all.all.all
  · exact (IsArithPi.inf (IsArithPi.imp ((d0_le _ _).isArithSigma 3)
        ((d0_eq _ _).isArithSigma 2).ex.isArithPi_succ)
      (IsArithPi.imp (((d0_eq _ _).isArithSigma 2).ex.mono (by omega : 2 ≤ 3))
        ((d0_le _ _).isArithPi 3))).all.all
  · exact (IsArithPi.inf (IsArithPi.imp ((d0_lt _ _).isArithSigma 3) ((d0_le _ _).isArithPi 3))
      (IsArithPi.imp ((d0_le _ _).isArithSigma 3) ((d0_lt _ _).isArithPi 3))).all.all

/-- Every sentence in `iSigma1Theory` belongs to `IsArithSigma 4`. -/
theorem isArithSigma_four_of_mem_iSigma1Theory : ∀ σ ∈ iSigma1Theory, σ.IsArithSigma 4 := by
  rintro σ (hpa | ⟨k, φ, hφ, rfl⟩)
  · exact isArithSigma_four_of_paMinusTheory σ hpa
  · have hz := (isArithSigma_substBound (σ := Fin.snoc (fun i : Fin k ↦ &i) 0)).1 hφ
    have hs := (isArithSigma_substBound (σ := Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i))
      (&(Fin.last k) + 1))).1 hφ
    have hprem : (substLastZero φ ⊓ ∀' (φ ⟹ substLastSucc φ)).IsArithSigma 3 :=
      (hz.mono (by omega : 1 ≤ 3)).inf (IsArithPi.imp (hφ.mono (by omega))
        hs.isArithPi_succ).all.isArithSigma_succ
    exact (isArithPi_alls (n := 2) _ (IsArithPi.imp hprem
      (hφ.isArithPi_succ.all.mono (by omega)))).isArithSigma_succ

end ISigma1ArithDepth

section ISigma1Coding

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
  [M ⊨ iSigma1Theory]

private lemma one_le_pos {x : M} (hx : 0 < x) : (1 : M) ≤ x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simpa only [zero_add] using Order.add_one_le_iff.mpr hx

private lemma pos_nz {x : M} (hx : x ≠ 0) : (0 : M) < x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact lt_of_le_of_ne zero_le hx.symm

private lemma le_mul_one {a b : M} (hb : 1 ≤ b) : a ≤ a * b := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hb zero_le

private lemma iSigma1_ind {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty (k + 1)}
    (hφ : φ.IsArithSigma 1) (u : Fin k → M) (h0 : φ.Realize Empty.elim (Fin.snoc u 0))
    (hs : ∀ x : M, φ.Realize Empty.elim (Fin.snoc u x) →
      φ.Realize Empty.elim (Fin.snoc u (x + 1))) (x : M) :
    φ.Realize Empty.elim (Fin.snoc u x) := by
  have hind := Theory.realize_sentence_of_mem iSigma1Theory (inductionSentence_mem_iSigma1Theory hφ)
    (M := M)
  rw [realize_inductionSentence, Subsingleton.elim (default : Empty → M) Empty.elim] at hind
  exact hind u ⟨h0, hs⟩ x

private lemma iSigma1_pi1_ind {k : ℕ} {ψ : Language.arithmetic.BoundedFormula Empty (k + 1)}
    (hψ : ψ.IsArithPi 1) (u : Fin k → M) (h0 : ψ.Realize Empty.elim (Fin.snoc u 0))
    (hs : ∀ x : M, ψ.Realize Empty.elim (Fin.snoc u x) →
      ψ.Realize Empty.elim (Fin.snoc u (x + 1))) (a : M) :
    ψ.Realize Empty.elim (Fin.snoc u a) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  by_contra hna
  let u' : Fin (k + 1) → M := Fin.snoc u a
  let P : Language.arithmetic.BoundedFormula Empty (k + 2) := bdExLe (&(Fin.castSucc (Fin.last k)))
    ((((&(Fin.castSucc (Fin.last (k + 1))) : Language.arithmetic.Term (Empty ⊕ Fin (k + 3))) +
        &(Fin.last (k + 2))) =' &(Fin.castSucc (Fin.castSucc (Fin.last k)))) ⊓
      (ψ.substBound (Fin.snoc (fun i : Fin k ↦ &(i.castSucc.castSucc.castSucc))
        &(Fin.last (k + 2)))).not)
  have hPs1 : P.IsArithSigma 1 := IsArithSigma.bdExLe le_rfl _
    ((d0_eq _ _).isArithSigma 1 |>.inf ((isArithSigma_substBound _).2 hψ).not)
  have hPr : ∀ x : M, P.Realize Empty.elim (Fin.snoc u' x) ↔
      ∃ y ≤ a, x + y = a ∧ ¬ ψ.Realize Empty.elim (Fin.snoc u y) := fun x ↦ by
    simp only [P, u', realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_not, realize_add, realize_bvar_M, realize_substBound]
    refine exists_congr fun y ↦ and_congr (by simp) (and_congr (by simp) (not_congr (iff_of_eq
      (congrArg (ψ.Realize Empty.elim) (funext (Fin.lastCases (by simp) fun i ↦ ?_))))))
    simp [Fin.snoc_castSucc]
  have hPstep : ∀ x : M, P.Realize Empty.elim (Fin.snoc u' x) →
      P.Realize Empty.elim (Fin.snoc u' (x + 1)) := fun x hx ↦ by
    obtain ⟨y, hya, hxy, hny⟩ := (hPr x).mp hx
    rcases eq_or_ne y 0 with rfl | hy0
    · exact absurd h0 hny
    · obtain ⟨y', hy'⟩ := exists_add_of_le (one_le_pos (pos_nz hy0))
      refine (hPr (x + 1)).mpr ⟨y', (le_add_self.trans hy'.symm.le).trans hya,
        by rw [← hxy, hy']; ring, fun hψy' ↦ hny ?_⟩
      simpa only [hy', add_comm 1 y'] using hs y' hψy'
  obtain ⟨y, _, hay, hny⟩ := (hPr a).mp (iSigma1_ind hPs1 u'
    ((hPr 0).mpr ⟨a, le_rfl, zero_add a, hna⟩) hPstep a)
  exact hny ((by simpa using add_left_cancel (a := a) (by rw [hay, add_zero]) : y = 0) ▸ h0)

private lemma iSigma1_least_sigma1 {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty (k + 1)} (hφ : φ.IsArithSigma 1)
    (u : Fin k → M) (hne : ∃ x : M, φ.Realize Empty.elim (Fin.snoc u x)) :
    ∃ m : M, φ.Realize Empty.elim (Fin.snoc u m) ∧
      ∀ x : M, φ.Realize Empty.elim (Fin.snoc u x) → m ≤ x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  by_contra hno; push Not at hno
  let Lf : Language.arithmetic.BoundedFormula Empty (k + 1) := bdAllLe (&(Fin.last k))
    (φ.substBound (Fin.snoc (fun i : Fin k ↦ &(i.castSucc.castSucc)) &(Fin.last (k + 1)))).not
  have hLpi1 : Lf.IsArithPi 1 := IsArithPi.bdAllLe le_rfl _ ((isArithSigma_substBound _).1 hφ).not
  have hLr : ∀ x : M, Lf.Realize Empty.elim (Fin.snoc u x) ↔
      ∀ y ≤ x, ¬ φ.Realize Empty.elim (Fin.snoc u y) := fun x ↦ by
    simp only [Lf, realize_bdAllLe, BoundedFormula.realize_not, realize_substBound,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
    refine forall₂_congr fun y _ ↦ not_congr (iff_of_eq (congrArg
      (φ.Realize (L := Language.arithmetic) (M := M) Empty.elim) ?_))
    ext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i; simp [Fin.snoc_castSucc]
  have h0 : Lf.Realize Empty.elim (Fin.snoc u 0) := (hLr 0).mpr fun y hy0 hyφ ↦ by
    have hy : y = 0 := le_antisymm hy0 zero_le; subst hy
    obtain ⟨z, _, hz0⟩ := hno 0 hyφ; exact not_lt_of_ge zero_le hz0
  have hstep : ∀ x : M, Lf.Realize Empty.elim (Fin.snoc u x) →
      Lf.Realize Empty.elim (Fin.snoc u (x + 1)) := fun x hx ↦
    (hLr (x + 1)).mpr fun y hy hyφ ↦ by
    rcases lt_or_eq_of_le hy with hlt | rfl
    · exact (hLr x).mp hx y (Order.lt_add_one_iff.mp hlt) hyφ
    · obtain ⟨z, hzφ, hzx1⟩ := hno (x + 1) hyφ
      exact (hLr x).mp hx z (Order.lt_add_one_iff.mp hzx1) hzφ
  obtain ⟨x₀, hx₀⟩ := hne
  exact (hLr x₀).mp (iSigma1_pi1_ind hLpi1 u h0 hstep x₀) x₀ le_rfl hx₀

private lemma pairFormula_le_S1 {a b p : M}
    (h : pairFormula.Realize Empty.elim ![a, b, p]) : a ≤ p ∧ b ≤ p := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rcases (realize_pairFormula_iff_of_models_peanoTheory a b p).mp h with ⟨hlt, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨le_add_self, (le_mul_one (one_le_pos (lt_of_le_of_lt zero_le hlt))).trans le_self_add⟩
  · exact ⟨le_add_self.trans le_self_add, le_add_self⟩

omit [M ⊨ iSigma1Theory] in
private lemma realize_betaFormula_M (c i r : M) :
    betaFormula.Realize Empty.elim ![c, i, r] ↔ ∃ a ≤ c, ∃ b ≤ c,
      (pairFormula.Realize Empty.elim ![a, b, c] ∧ r < (i + 1) * b + 1) ∧
      ∃ q ≤ a, a = q * ((i + 1) * b + 1) + r := by
  rw [betaFormula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M, Term.realize_lt,
    BoundedFormula.realize_bdEqual, realize_add, realize_mul, realize_one, realize_bvar_M]; rfl

private lemma realize_betaFormula_div_S1 {a b c i q r : M}
    (hpair : pairFormula.Realize Empty.elim ![a, b, c]) (hr : r < (i + 1) * b + 1)
    (hdiv : a = q * ((i + 1) * b + 1) + r) : betaFormula.Realize Empty.elim ![c, i, r] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hle := pairFormula_le_S1 hpair
  exact (realize_betaFormula_M c i r).mpr ⟨a, hle.1, b, hle.2, ⟨hpair, hr⟩, q,
    (le_mul_one (le_add_self : (1 : M) ≤ (i + 1) * b + 1)).trans (hdiv.symm ▸ le_self_add), hdiv⟩

/-- `betaFormula` is provably total and functional in every compatible model `M ⊨ iSigma1Theory`. -/
theorem existsUnique_betaFormula_of_models_iSigma1 (c i : M) :
    ∃! r : M, betaFormula.Realize Empty.elim ![c, i, r] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨⟨a, b⟩, ⟨hpair, _, _⟩, hunp_uniq⟩ := existsUnique_unpair_of_models_iDelta0 c
  obtain ⟨⟨q, r⟩, ⟨hr_lt, hdiv⟩, hdiv_uniq⟩ := existsUnique_divMod_of_models_iDelta0 (a := a)
    (add_pos_of_nonneg_of_pos zero_le zero_lt_one : (0 : M) < (i + 1) * b + 1)
  refine ⟨r, realize_betaFormula_div_S1 hpair hr_lt (mul_comm _ q ▸ hdiv), fun r' hr' ↦ ?_⟩
  obtain ⟨a', ha', b', hb', ⟨hpair', hr'⟩, q', _, hdiv'⟩ := (realize_betaFormula_M c i r').mp hr'
  cases hunp_uniq (a', b') ⟨hpair', ha', hb'⟩
  exact congrArg Prod.snd (hdiv_uniq (q', r') ⟨hr', mul_comm q' _ ▸ hdiv'⟩)

private lemma eq_one_dvd_one_S1 {d : M} (hd : d ∣ 1) : d = 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨k, hk⟩ := hd
  have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hk
  have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hk
  exact le_antisymm ((le_mul_one (one_le_pos (pos_nz hk0))).trans hk.symm.le)
    (one_le_pos (pos_nz hd0))

private lemma dvd_add_S1 {d a b : M} (h1 : d ∣ a) (h2 : d ∣ a + b) : d ∣ b := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨k₁, rfl⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
  rcases eq_or_ne d 0 with rfl | hd_ne
  · simp only [zero_mul, zero_add] at hk₂; exact ⟨0, by simp [hk₂]⟩
  · have hk_le : k₁ ≤ k₂ := by_contra fun hlt ↦
      not_lt_of_ge (hk₂ ▸ le_self_add : d * k₁ ≤ d * k₂)
        (mul_lt_mul_of_pos_left (lt_of_not_ge hlt) (pos_nz hd_ne))
    obtain ⟨k, hk⟩ := exists_add_of_le hk_le
    exact ⟨k, add_left_cancel (a := d * k₁) (by rw [hk₂, hk, mul_add])⟩

private lemma bezout_S1 {u v : M} (hu : 0 < u) (hv : 0 < v)
    (hcop : ∀ d : M, d ∣ u → d ∣ v → d = 1) : ∃ x y : M, x * u = y * v + 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let φ : Language.arithmetic.BoundedFormula Empty 3 :=
    Term.lt (L := Language.arithmetic) 0 (&2) ⊓
      ∃' ∃' ((((&3 : Language.arithmetic.Term (Empty ⊕ Fin 5)) * &0) =' (&4 * &1 + &2)) ⊔
        (((&4 : Language.arithmetic.Term (Empty ⊕ Fin 5)) * &1) =' (&3 * &0 + &2)))
  have hφs : φ.IsArithSigma 1 :=
    (d0_lt _ _).isArithSigma 1 |>.inf (((d0_eq _ _).sup (d0_eq _ _)).isArithSigma 1 |>.ex.ex)
  have hφ : ∀ z : M, φ.Realize Empty.elim (Fin.snoc ![u, v] z) ↔
      0 < z ∧ ∃ x y : M, x * u = y * v + z ∨ y * v = x * u + z := fun z ↦ by simp [φ]
  obtain ⟨z, hz, hz_min⟩ := iSigma1_least_sigma1 hφs ![u, v]
    ⟨u, (hφ u).mpr ⟨hu, 1, 0, Or.inl (by simp)⟩⟩
  obtain ⟨hz_pos, x, y, hxy⟩ := (hφ z).mp hz
  have hz_dvd : ∀ {a b x' y' : M}, (x' * a = y' * b + z ∨ y' * b = x' * a + z) →
      (∀ r : M, 0 < r → (∃ x'' y'' : M, x'' * a = y'' * b + r ∨ y'' * b = x'' * a + r) → z ≤ r) →
      0 < a → z ∣ a := by
    intro a b x' y' hcomb hmin ha_pos
    obtain ⟨⟨q, r⟩, ⟨hr_lt, hdiv⟩, _⟩ := existsUnique_divMod_of_models_iDelta0 (a := a) hz_pos
    rcases eq_or_ne r 0 with rfl | hr_ne
    · exact ⟨q, by rw [hdiv, add_zero]⟩
    · exfalso; refine not_lt_of_ge (hmin r (pos_nz hr_ne) ?_) hr_lt
      rcases hcomb with h1 | h2
      · have hq0 : q ≠ 0 := fun hq ↦ by
          rw [hq, mul_zero, zero_add] at hdiv
          exact not_lt_of_ge (hdiv ▸ hmin a ha_pos ⟨1, 0, Or.inl (by simp)⟩) hr_lt
        have hx0 : x' ≠ 0 := fun hx ↦ by
          rw [hx, zero_mul] at h1; exact (add_pos_of_nonneg_of_pos zero_le hz_pos).ne' h1.symm
        obtain ⟨k, hk⟩ := exists_add_of_le (one_le_pos (mul_pos (pos_nz hq0) (pos_nz hx0)))
        refine ⟨k, q * y', Or.inr (add_right_cancel (b := a) ?_)⟩
        calc (q * y') * b + a = q * (y' * b + z) + r := by rw [hdiv]; ring
          _ = (1 + k) * a + r := by rw [← h1, ← mul_assoc, hk]
          _ = (k * a + r) + a := by ring
      · exact ⟨q * x' + 1, q * y', Or.inl <| by
          calc (q * x' + 1) * a = q * (x' * a + z) + r := by rw [hdiv]; ring
            _ = (q * y') * b + r := by rw [← h2]; ring⟩
  have hz1 : z = 1 := hcop z (hz_dvd hxy (fun r hr hc ↦ hz_min r ((hφ r).mpr ⟨hr, hc⟩)) hu)
    (hz_dvd hxy.symm (fun r hr ⟨a, b, hc⟩ ↦ hz_min r ((hφ r).mpr ⟨hr, b, a, hc.symm⟩)) hv)
  subst hz1; rcases hxy with h1 | h2
  · exact ⟨x, y, h1⟩
  · obtain ⟨x', hx'⟩ := exists_add_of_le
      ((le_self_add.trans le_self_add : x ≤ x + y + 1).trans (le_mul_one (one_le_pos hv)))
    obtain ⟨y', hy'⟩ := exists_add_of_le
      ((le_add_self.trans le_self_add : y ≤ x + y + 1).trans (le_mul_one (one_le_pos hu)))
    refine ⟨x', y', add_right_cancel (b := x * u) ?_⟩
    calc x' * u + x * u = (x + x') * u := by ring
      _ = (y + y') * v := by rw [← hx', ← hy']; ring
      _ = (y' * v + 1) + x * u := by rw [add_mul, h2]; ring

private lemma dvd_mul_coprime_S1 {u v w : M} (hu : 0 < u) (hv : 0 < v)
    (hcop : ∀ d : M, d ∣ u → d ∣ v → d = 1) (hdvd : u ∣ v * w) : u ∣ w := by
  obtain ⟨x, y, hxy⟩ := bezout_S1 hu hv hcop; obtain ⟨k, hk⟩ := hdvd
  exact dvd_add_S1 (a := y * (v * w)) ⟨y * k, by rw [hk]; ring⟩
    ⟨x * w, by calc y * (v * w) + w = (y * v + 1) * w := by ring
      _ = u * (x * w) := by rw [← hxy]; ring⟩

private lemma crt_two_S1 {m₁ m₂ : M} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hcop : ∀ d : M, d ∣ m₁ → d ∣ m₂ → d = 1) (r₁ r₂ : M) :
    ∃ a : M, (∃ q₁ : M, a = q₁ * m₁ + r₁) ∧ (∃ q₂ : M, a = q₂ * m₂ + r₂) := by
  obtain ⟨x, y, hxy⟩ := bezout_S1 hm₁ hm₂ hcop
  obtain ⟨x', y', hxy'⟩ := bezout_S1 hm₂ hm₁ fun d h2 h1 ↦ hcop d h1 h2
  exact ⟨r₂ * (x * m₁) + r₁ * (x' * m₂),
    ⟨r₂ * x + r₁ * y', by rw [hxy']; ring⟩, ⟨r₂ * y + r₁ * x', by rw [hxy]; ring⟩⟩

private lemma exists_lcm_S1 (n : M) : ∃ d : M, 0 < d ∧ ∀ k : M, 0 < k → k ≤ n → k ∣ d := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let φ : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (Term.lt (L := Language.arithmetic) 0 (&1) ⊓
      bdAllLe (&0) (Term.lt (L := Language.arithmetic) 0 (&2) ⟹
        bdExLe (&1) (&1 =' ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 4)) * &3))))
  have hφs : φ.IsArithSigma 1 :=
    ((d0_lt _ _).inf (.bdAllLe _ ((d0_lt _ _).imp (.bdExLe _ (d0_eq _ _))))).isArithSigma 1 |>.ex
  have hφ : ∀ m : M, φ.Realize Empty.elim (Fin.snoc ![] m) ↔
      ∃ d : M, 0 < d ∧ ∀ k ≤ m, 0 < k → ∃ q ≤ d, d = k * q := fun m ↦ by
    simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_bdAllLe,
      BoundedFormula.realize_imp, Term.realize_lt, realize_bdExLe, BoundedFormula.realize_bdEqual,
      realize_zero, realize_mul, realize_bvar_M]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ Iff.rfl
  obtain ⟨d, hd, hdiv⟩ := (hφ n).mp <| iSigma1_ind hφs ![]
    ((hφ 0).mpr ⟨1, zero_lt_one, fun _ hk0 hk ↦
      absurd (le_antisymm hk0 zero_le ▸ hk) (lt_irrefl 0)⟩)
    (fun m hm ↦ by
      obtain ⟨d, hd, hdiv⟩ := (hφ m).mp hm
      refine (hφ (m + 1)).mpr
        ⟨d * (m + 1), mul_pos hd (add_pos_of_nonneg_of_pos zero_le zero_lt_one), fun k hk hkp ↦ ?_⟩
      rcases lt_or_eq_of_le hk with hlt | rfl
      · obtain ⟨q, hq_le, hq⟩ := hdiv k (Order.lt_add_one_iff.mp hlt) hkp
        exact ⟨q * (m + 1), mul_le_mul_of_nonneg_right hq_le zero_le, by rw [hq]; ring⟩
      · exact ⟨d, le_mul_one (one_le_pos hkp), mul_comm d (m + 1)⟩) n
  exact ⟨d, hd, fun k hk hkn ↦ let ⟨q, _, hq⟩ := hdiv k hkn hk; ⟨q, hq⟩⟩

private lemma coprime_beta_mod_S1 {b n i j : M}
    (hb : ∀ k : M, 0 < k → k ≤ n → k ∣ b) (hij : i < j) (hj : j ≤ n) :
    ∀ p : M, p ∣ (i + 1) * b + 1 → p ∣ (j + 1) * b + 1 → p = 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  intro p hpi hpj; obtain ⟨d, hd⟩ := exists_add_of_le hij.le
  have hd_pos : 0 < d := pos_nz fun h0 ↦ by rw [h0, add_zero] at hd; exact hij.ne hd.symm
  have hp_db : p ∣ d * b := dvd_add_S1 hpi
    ((show (j + 1) * b + 1 = ((i + 1) * b + 1) + d * b by rw [hd]; ring) ▸ hpj)
  have hp_pos : 0 < p := pos_nz fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hpi; exact (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne' hpi
  rcases eq_or_ne b 0 with rfl | hb_ne
  · simp only [mul_zero, zero_add] at hpi; exact eq_one_dvd_one_S1 hpi
  · have hcop : ∀ q : M, q ∣ p → q ∣ b → q = 1 := fun q hqp hqb ↦
      eq_one_dvd_one_S1 (dvd_add_S1 (dvd_mul_of_dvd_right hqb _) (dvd_trans hqp hpi))
    exact hcop p dvd_rfl <| dvd_trans (dvd_mul_coprime_S1 hp_pos (pos_nz hb_ne) hcop
      (mul_comm d b ▸ hp_db)) (hb d hd_pos ((le_add_self.trans hd.symm.le).trans hj))

/-- Base case of Gödel's $\beta$-sequence construction in every compatible `M ⊨ iSigma1Theory`. -/
theorem exists_betaFormula_base_of_models_iSigma1 (v₀ : M) :
    ∃ c : M, betaFormula.Realize Empty.elim ![c, 0, v₀] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨c, hc, _⟩ := existsUnique_pairFormula_of_models_peanoTheory v₀ v₀
  exact ⟨c, realize_betaFormula_div_S1 hc (q := 0)
    (by rw [zero_add, one_mul]; exact lt_add_of_pos_right v₀ zero_lt_one) (by ring)⟩

/-- **Gödel's $\beta$-Sequence-Extension Lemma in $\mathrm{I}\Sigma_1$**: in every compatible
model `M ⊨ iSigma1Theory`, any sequence code `c : M` can be extended at index `n : M` to `val : M`
while preserving all entries at indices `i < n`. -/
theorem exists_betaFormula_extend_of_models_iSigma1 (c n val : M) :
    ∃ c' : M,
      (∀ i < n, ∀ r : M,
        betaFormula.Realize Empty.elim ![c', i, r] ↔ betaFormula.Realize Empty.elim ![c, i, r]) ∧
      betaFormula.Realize Empty.elim ![c', n, val] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨⟨a₀, _⟩, ⟨_, _, _⟩, hunp₀⟩ := existsUnique_unpair_of_models_iDelta0 c
  let B : M := a₀ + val + n + 1
  obtain ⟨b, hb_pos, hb_dvd⟩ := exists_lcm_S1 B
  have hB_le : B ≤ b := by
    obtain ⟨q, hq⟩ := hb_dvd B (add_pos_of_nonneg_of_pos zero_le zero_lt_one) le_rfl
    exact (le_mul_one (one_le_pos (pos_nz fun h0 ↦ by
      rw [h0, mul_zero] at hq; exact hb_pos.ne' hq))).trans hq.symm.le
  have hlt_m : ∀ {x : M} (i : M), x < B → x < (i + 1) * b + 1 := fun {x} i hx ↦ by
    have hbm : b ≤ (i + 1) * b := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_add_self : (1 : M) ≤ i + 1) zero_le
    exact ((hx.le.trans hB_le).trans hbm).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hb_n : ∀ k : M, 0 < k → k ≤ n → k ∣ b := fun k hk hkn ↦
    hb_dvd k hk (hkn.trans (le_add_self.trans le_self_add))
  have hr_lt : ∀ i r : M, betaFormula.Realize Empty.elim ![c, i, r] → r < (i + 1) * b + 1 := by
    intro i r hr
    obtain ⟨a', ha', b', hb', ⟨hpair', _⟩, _, _, hdiv'⟩ := (realize_betaFormula_M c i r).mp hr
    cases hunp₀ (a', b') ⟨hpair', ha', hb'⟩
    exact hlt_m i ((hdiv'.symm ▸ le_add_self : r ≤ a₀).trans_lt
      ((le_self_add.trans le_self_add : a₀ ≤ a₀ + val + n).trans_lt
        (lt_add_of_pos_right _ zero_lt_one)))
  let T8 (j : Fin 8) : Language.arithmetic.Term (Empty ⊕ Fin 8) := &j
  let T9 (j : Fin 9) : Language.arithmetic.Term (Empty ⊕ Fin 9) := &j
  let φ : Language.arithmetic.BoundedFormula Empty 4 :=
    Term.le (L := Language.arithmetic) (&3) (&1) ⟹
      ∃' ∃' (Term.lt (L := Language.arithmetic) 0 (&5) ⊓
      bdAllLe (&3) (Term.lt (L := Language.arithmetic) (&6) (&3) ⟹
        bdExLe (&5) (&5 =' (((T8 6 + 1) * &2 + 1) * &7))) ⊓
      bdAllLe (&1) (Term.le (L := Language.arithmetic) (&3) (&6) ⟹
        bdAllLe (&5) (bdExLe (&5) (&5 =' (T9 7 * &8)) ⟹
          bdExLe ((T8 6 + 1) * &2 + 1) (((T9 6 + 1) * &2 + 1) =' (T9 7 * &8)) ⟹ (&7 =' 1))) ⊓
      bdAllLe (&3) (Term.lt (L := Language.arithmetic) (&6) (&3) ⟹ bdAllLe (&0)
        (betaFormula.substBound ![&0, &6, &7] ⟹
          bdExLe (&4) (&4 =' (T9 8 * ((T9 6 + 1) * &2 + 1) + &7)))))
  have hφs : φ.IsArithSigma 1 := IsArithSigma.imp ((d0_le (&3) (&1)).isArithPi 1)
    (((((d0_lt _ _).inf (.bdAllLe _ ((d0_lt _ _).imp (.bdExLe _ (d0_eq _ _))))).inf
      (.bdAllLe _ ((d0_le _ _).imp (.bdAllLe _ ((IsOrderDelta0.bdExLe _ (d0_eq _ _)).imp
        ((IsOrderDelta0.bdExLe _ (d0_eq _ _)).imp (d0_eq _ _))))))).inf
      (.bdAllLe _ ((d0_lt _ _).imp (.bdAllLe _
        ((isOrderDelta0_betaFormula.substBound _).imp (.bdExLe _ (d0_eq _ _))))))).isArithSigma
      1).ex.ex
  have hφ : ∀ k : M, φ.Realize Empty.elim (Fin.snoc ![c, n, b] k) ↔
      k ≤ n → ∃ a P : M, 0 < P ∧ (∀ i ≤ k, i < k → ∃ t ≤ P, P = ((i + 1) * b + 1) * t) ∧
        (∀ i ≤ n, k ≤ i → ∀ p ≤ P, (∃ t₁ ≤ P, P = p * t₁) →
          (∃ t₂ ≤ (i + 1) * b + 1, (i + 1) * b + 1 = p * t₂) → p = 1) ∧
        (∀ i ≤ k, i < k → ∀ r ≤ c, betaFormula.Realize Empty.elim ![c, i, r] →
          ∃ q ≤ a, a = q * ((i + 1) * b + 1) + r) := fun k ↦ by
    simp only [φ, T8, T9, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_bdAllLe,
      realize_bdExLe, BoundedFormula.realize_imp, Term.realize_lt, Term.realize_le,
      BoundedFormula.realize_bdEqual, realize_subst3_M, realize_zero, realize_one, realize_add,
      realize_mul, realize_bvar_M]
    exact imp_congr_right fun _ ↦ ⟨fun ⟨a, P, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ ↦ ⟨a, P, h1, h2, h3, h4⟩,
      fun ⟨a, P, h1, h2, h3, h4⟩ ↦ ⟨a, P, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩⟩
  have hbase : φ.Realize Empty.elim (Fin.snoc ![c, n, b] 0) := (hφ 0).mpr fun _ ↦
    ⟨0, 1, zero_lt_one, fun _ _ hi ↦ absurd hi (not_lt_of_ge zero_le),
      fun _ _ _ _ _ ⟨t₁, _, ht₁⟩ _ ↦ eq_one_dvd_one_S1 ⟨t₁, ht₁⟩,
      fun _ _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩
  have hdle : ∀ {p t q : M}, 0 < q → q = p * t → p ≤ q ∧ t ≤ q := fun {p t q} hq heq ↦
    ⟨heq ▸ le_mul_one (one_le_pos (pos_nz fun h0 ↦ by rw [h0, mul_zero] at heq; exact hq.ne' heq)),
     heq ▸ (mul_comm p t ▸ le_mul_one (one_le_pos (pos_nz fun h0 ↦ by
        rw [h0, zero_mul] at heq; exact hq.ne' heq)))⟩
  have hstep : ∀ k : M, φ.Realize Empty.elim (Fin.snoc ![c, n, b] k) →
      φ.Realize Empty.elim (Fin.snoc ![c, n, b] (k + 1)) := fun k hk ↦ (hφ (k + 1)).mpr fun hk1 ↦ by
    have hkn : k < n := Order.add_one_le_iff.mp hk1
    obtain ⟨a, P, hP, hdiv, hcop, hrem⟩ := (hφ k).mp hk hkn.le
    let m : M := (k + 1) * b + 1
    have hm : 0 < m := add_pos_of_nonneg_of_pos zero_le zero_lt_one
    obtain ⟨rk, _, hrk_uniq⟩ := existsUnique_betaFormula_of_models_iSigma1 c k
    have hcop_Pm : ∀ p : M, p ∣ P → p ∣ m → p = 1 := fun p ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦
      hcop k hkn.le le_rfl p (hdle hP ht₁).1 ⟨t₁, (hdle hP ht₁).2, ht₁⟩ ⟨t₂, (hdle hm ht₂).2, ht₂⟩
    obtain ⟨a', ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := crt_two_S1 hP hm hcop_Pm a rk
    refine ⟨a', P * m, mul_pos hP hm, fun i _ hik ↦ ?_,
      fun i hin hki p _ ⟨t₁, _, ht₁⟩ ⟨t₂, _, ht₂⟩ ↦ ?_, fun i _ hik r hrc hr ↦ ?_⟩
    · rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hik) with hlt | rfl
      · obtain ⟨t, htl, ht⟩ := hdiv i hlt.le hlt
        exact ⟨t * m, mul_le_mul_of_nonneg_right htl zero_le, by rw [ht]; ring⟩
      · exact ⟨P, le_mul_one (one_le_pos hm), mul_comm P m⟩
    · have hki' : k < i := Order.add_one_le_iff.mp hki
      have hp0 : 0 < p := pos_nz fun h0 ↦ by
        rw [h0, zero_mul] at ht₂; exact (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne' ht₂
      obtain ⟨u₁, hu₁⟩ := dvd_mul_coprime_S1 hp0 hm
        (fun q hqp hqm ↦ coprime_beta_mod_S1 hb_n hki' hin q hqm (dvd_trans hqp ⟨t₂, ht₂⟩))
        (mul_comm P m ▸ (⟨t₁, ht₁⟩ : p ∣ P * m))
      exact hcop i hin hki'.le p (hdle hP hu₁).1 ⟨u₁, (hdle hP hu₁).2, hu₁⟩
        ⟨t₂, (hdle (add_pos_of_nonneg_of_pos zero_le zero_lt_one) ht₂).2, ht₂⟩
    · rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hik) with hlt | rfl
      · obtain ⟨q, _, hq⟩ := hrem i hlt.le hlt r hrc hr; obtain ⟨t, _, ht⟩ := hdiv i hlt.le hlt
        have he : a' = (q₁ * t + q) * ((i + 1) * b + 1) + r := by rw [hq₁, ht, hq]; ring
        exact ⟨q₁ * t + q,
          (le_mul_one (one_le_pos (add_pos_of_nonneg_of_pos zero_le zero_lt_one))).trans
            (he.symm ▸ le_self_add), he⟩
      · exact ⟨q₂, (le_mul_one (one_le_pos hm)).trans (hq₂.symm ▸ le_self_add), hrk_uniq r hr ▸ hq₂⟩
  obtain ⟨a, P, hP, hdiv, hcop, hrem⟩ :=
    (hφ n).mp (iSigma1_ind hφs ![c, n, b] hbase hstep n) le_rfl
  let mn : M := (n + 1) * b + 1
  have hmn : 0 < mn := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  obtain ⟨a', ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := crt_two_S1 hP hmn
    (fun p ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ hcop n le_rfl le_rfl p (hdle hP ht₁).1
      ⟨t₁, (hdle hP ht₁).2, ht₁⟩ ⟨t₂, (hdle hmn ht₂).2, ht₂⟩) a val
  obtain ⟨c', hc', _⟩ := existsUnique_pairFormula_of_models_peanoTheory a' b
  refine ⟨c', fun i hin r ↦ ?_, realize_betaFormula_div_S1 hc'
    (hlt_m n ((le_add_self.trans le_self_add : val ≤ a₀ + val + n).trans_lt
      (lt_add_of_pos_right _ zero_lt_one))) hq₂⟩
  obtain ⟨rc, hrc, _⟩ := existsUnique_betaFormula_of_models_iSigma1 c i
  have hrc_le : rc ≤ c := by
    obtain ⟨a₁, ha₁, _, _, _, _, _, hdiv₁⟩ := (realize_betaFormula_M c i rc).mp hrc
    exact (hdiv₁.symm ▸ le_add_self).trans ha₁
  obtain ⟨q, _, hq⟩ := hrem i hin.le hin rc hrc_le hrc; obtain ⟨t, _, ht⟩ := hdiv i hin.le hin
  have hrc' : betaFormula.Realize Empty.elim ![c', i, rc] :=
    realize_betaFormula_div_S1 hc' (hr_lt i rc hrc) (q := q₁ * t + q) (by rw [hq₁, ht, hq]; ring)
  exact ⟨fun hr' ↦ (existsUnique_betaFormula_of_models_iSigma1 c' i).unique hr' hrc' ▸ hrc,
    fun hr ↦ (existsUnique_betaFormula_of_models_iSigma1 c i).unique hr hrc ▸ hrc'⟩

/-- **$\mathrm{I}\Sigma_1$ is Sequential**: `iSigma1Theory` is sequential via the identity
interpretation and Gödel's $\beta$-function `betaFormula.substBound ![&2, &1, &0]`. -/
theorem iSigma1Theory_isSequential : iSigma1Theory.IsSequential := by
  refine ⟨SyntacticInterpretation.id Language.arithmetic, betaFormula.substBound ![&2, &1, &0],
    paMinusTheory_interpretsVia_robinsonQ.mono_left paMinusTheory_subset_iSigma1Theory,
    Theory.models_sentence_iff.2 fun M ↦ ?_⟩
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  rw [realize_pudlakSeqExtensionSentence_iff (SyntacticInterpretation.interprets_id M)]
  intro w x k; obtain ⟨w', hpres, hval⟩ := exists_betaFormula_extend_of_models_iSigma1 w k x
  refine ⟨w', fun i y _ _ hle ↦ ?_⟩
  have hsub : ∀ c : M, (betaFormula.substBound ![&2, &1, &0]).Realize Empty.elim ![y, i, c] ↔
      betaFormula.Realize Empty.elim ![c, i, y] := fun c ↦
    (realize_substBound _ _ _ _).trans <| iff_of_eq <|
      congrArg (betaFormula.Realize Empty.elim) (funext fun j ↦ by fin_cases j <;> rfl)
  rw [hsub w', hsub w]
  simp only [relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, ← lt_iff_le_not_ge]
  rcases lt_or_eq_of_le (by simpa [relMap_le] using hle : i ≤ k) with hlt | rfl
  · simp only [hlt, true_and, ne_of_lt hlt, false_and, or_false]; exact hpres i hlt y
  · simp only [lt_irrefl, false_and, true_and, false_or]
    obtain ⟨_, _, huniq⟩ := existsUnique_betaFormula_of_models_iSigma1 w' i
    exact ⟨fun hy ↦ (huniq y hy).trans (huniq x hval).symm, fun hy ↦ hy ▸ hval⟩

end ISigma1Coding

/-! ### 2. Nontrivial Positive and Negative Witnesses -/

/-- Kaye's polynomial semiring `NonnegIntPoly` does not model `iSigma1Theory`. -/
theorem NonnegIntPoly.not_models_iSigma1Theory : ¬ (NonnegIntPoly ⊨ iSigma1Theory) := fun h ↦
  NonnegIntPoly.not_models_iDelta0Theory (@instModelsIDelta0OfISigma1 NonnegIntPoly _ h)

/-- `iSigma1Theory` is strictly stronger than `paMinusTheory`. -/
theorem iSigma1Theory_ne_paMinusTheory : iSigma1Theory ≠ paMinusTheory := fun heq ↦
  NonnegIntPoly.not_models_iSigma1Theory (heq ▸ NonnegIntPoly.models_paMinusTheory)

/-- Semantic separation witness: `ℕ` is a nontrivial model of `iSigma1Theory`, while
`NonnegIntPoly` is a nontrivial model of `paMinusTheory` refuting `iSigma1Theory`. -/
theorem not_entails_iSigma1Theory_paMinusTheory :
    (Nontrivial ℕ ∧ ℕ ⊨ iSigma1Theory) ∧
      (Nontrivial NonnegIntPoly ∧ NonnegIntPoly ⊨ paMinusTheory ∧
        ¬ (NonnegIntPoly ⊨ iSigma1Theory)) :=
  ⟨⟨inferInstance, inferInstance⟩,
    inferInstance, inferInstance, NonnegIntPoly.not_models_iSigma1Theory⟩

end FirstOrder.Arithmetic
