module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.SequentialTheory.TheoryR

import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding
import PaperLib.ModelTheory.Decidability.EffectiveProof
import TauCeti.Computability.RE
import TauCeti.ModelTheory.Semantics

/-!
# Bounded Arithmetic $\mathrm{I}\Delta_0$ and Exponentiation $\mathsf{Exp}$

Formalizes `FirstOrder.Arithmetic.iDelta0Theory` ($\mathrm{I}\Delta_0$) and
`FirstOrder.Arithmetic.iDelta0ExpTheory` ($\mathrm{I}\Delta_0 + \mathsf{Exp}$) over
`FirstOrder.Language.arithmetic`: soundness on `ℕ` and `peanoTheory`, interpretability of
`robinsonQ` and `theoryR`, computable enumerability (`Theory.IsRE`), $\Delta_0$-induction,
Euclidean division (`divM`, `modM`), and internal exponentiation `pow2`.

## Main declarations

- `delta0InductionSchema`, `iDelta0Theory`, `betaRemFormula`, `expWitnessFormula`,
  `expGraphFormula`, `expSentence`, `iDelta0ExpTheory`.
- `Nat.models_iDelta0Theory`, `Nat.models_iDelta0ExpTheory`,
  `models_iDelta0ExpTheory_of_models_peanoTheory`, `iDelta0Theory_interpretsVia_robinsonQ`,
  `iDelta0ExpTheory_interpretsVia_robinsonQ`, `iDelta0ExpTheory_interpretsVia_theoryR`,
  `delta0InductionSchema_isRE`, `iDelta0Theory_isRE`, `iDelta0ExpTheory_isRE`.
- `realize_delta0_induction`, `existsUnique_divMod_of_models_iDelta0`, `divM`, `modM`,
  `betaRemFormula_exists`, `betaRemFormula_unique`, `expGraphFormula_zero_iff`,
  `expGraphFormula_unique`, `expGraphFormula_succ_iff`, `expGraphFormula_nat_iff`.
- `pow2`, `pow2_zero`, `pow2_succ`, `pow2_pos`, `pow2_add`, `pow2_strictMono`, `lt_pow2`,
  `pow2_natCast`, `pow2_le_of_expWitness`.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

private lemma realize_bvar_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) =
      xs i := rfl

private lemma fin_snoc_0 {α : Type*} (x : α) : Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_1 {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_2 {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_3 {α : Type*} (a b c d : α) : Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_4 {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by ext i; fin_cases i <;> rfl

private lemma fin_snoc_5 {α : Type*} (a b c d e f : α) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by ext i; fin_cases i <;> rfl

private lemma fin_snoc_6 {α : Type*} (a b c d e f g : α) :
    Fin.snoc ![a, b, c, d, e, f] g = ![a, b, c, d, e, f, g] := by ext i; fin_cases i <;> rfl

private lemma realize_subst2_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))

private lemma realize_subst3_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))

private lemma realize_subst4_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))

private lemma isOrderDelta0_bdEqual_M {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁ =' t₂).IsOrderDelta0 := (BoundedFormula.IsAtomic.equal t₁ t₂).isOrderDelta0

private lemma isOrderDelta0_term_le_M {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁.le t₂).IsOrderDelta0 := (BoundedFormula.IsAtomic.rel leSymb ![t₁, t₂]).isOrderDelta0

private lemma isOrderDelta0_term_lt_M {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁.lt t₂).IsOrderDelta0 :=
  (isOrderDelta0_term_le_M t₁ t₂).inf (isOrderDelta0_term_le_M t₂ t₁).not

/-! ### 1. Theories $\mathrm{I}\Delta_0$, Exponentiation $\mathsf{Exp}$, and Interpretations -/

/-- The $\Delta_0$-induction schema consisting of `inductionSentence φ` for every ordered
$\Delta_0$-formula `φ : Language.arithmetic.BoundedFormula Empty (k + 1)`. -/
def delta0InductionSchema : Language.arithmetic.Theory :=
  {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
    φ.IsOrderDelta0 ∧ σ = inductionSentence φ}

theorem delta0InductionSchema_def : delta0InductionSchema =
    {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
      φ.IsOrderDelta0 ∧ σ = inductionSentence φ} := rfl

@[simp, grind =] theorem mem_delta0InductionSchema_iff {σ : Language.arithmetic.Sentence} :
    σ ∈ delta0InductionSchema ↔ ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
      φ.IsOrderDelta0 ∧ σ = inductionSentence φ := Iff.rfl

theorem inductionSentence_mem_delta0InductionSchema {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty (k + 1)} (hφ : φ.IsOrderDelta0) :
    inductionSentence φ ∈ delta0InductionSchema := ⟨k, φ, hφ, rfl⟩

theorem delta0InductionSchema_subset_peanoInductionSchema :
    delta0InductionSchema ⊆ peanoInductionSchema := fun _ ⟨_, φ, _, h⟩ ↦
  h ▸ inductionSentence_mem_peanoInductionSchema φ

/-- Bounded arithmetic `iDelta0Theory` ($\mathrm{I}\Delta_0$): `paMinusTheory` together with
`delta0InductionSchema`. -/
def iDelta0Theory : Language.arithmetic.Theory := paMinusTheory ∪ delta0InductionSchema

theorem iDelta0Theory_def : iDelta0Theory = paMinusTheory ∪ delta0InductionSchema := rfl

theorem paMinusTheory_subset_iDelta0Theory : paMinusTheory ⊆ iDelta0Theory := Set.subset_union_left

theorem delta0InductionSchema_subset_iDelta0Theory : delta0InductionSchema ⊆ iDelta0Theory :=
  Set.subset_union_right

theorem inductionSentence_mem_iDelta0Theory {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty (k + 1)} (hφ : φ.IsOrderDelta0) :
    inductionSentence φ ∈ iDelta0Theory :=
  delta0InductionSchema_subset_iDelta0Theory (inductionSentence_mem_delta0InductionSchema hφ)

theorem iDelta0Theory_subset_peanoTheory : iDelta0Theory ⊆ peanoTheory :=
  Set.union_subset paMinusTheory_subset_peanoTheory
    (delta0InductionSchema_subset_peanoInductionSchema.trans
      peanoInductionSchema_subset_peanoTheory)

/-- Every model of `iDelta0Theory` canonically models `paMinusTheory`. -/
instance instModelsPaMinusOfIDelta0 (M : Type*) [Language.arithmetic.Structure M]
    [h : M ⊨ iDelta0Theory] : M ⊨ paMinusTheory := h.mono paMinusTheory_subset_iDelta0Theory

/-- Every model of `peanoTheory` models `iDelta0Theory`. -/
theorem models_iDelta0Theory_of_models_peanoTheory (M : Type*) [Language.arithmetic.Structure M]
    [h : M ⊨ peanoTheory] : M ⊨ iDelta0Theory := h.mono iDelta0Theory_subset_peanoTheory

/-- $\Delta_0$-formula `betaRemFormula` (`&0 = c, &1 = d, &2 = i, &3 = v`) asserting that `v` is the
remainder of `c` modulo `1 + (i + 1) * d` with quotient bounded by `c`. -/
def betaRemFormula : Language.arithmetic.BoundedFormula Empty 4 :=
  bdExLe (&0) ((&0 =' (&4 * (1 + (&2 + 1) * &1) + &3)) ⊓
    Term.lt (L := Language.arithmetic) (&3) (1 + (&2 + 1) * &1))

theorem betaRemFormula_def : betaRemFormula = bdExLe (&0) ((&0 =' (&4 * (1 + (&2 + 1) * &1) + &3))
    ⊓ Term.lt (L := Language.arithmetic) (&3) (1 + (&2 + 1) * &1)) := rfl

theorem isOrderDelta0_betaRemFormula : betaRemFormula.IsOrderDelta0 :=
  .bdExLe _ ((isOrderDelta0_bdEqual_M _ _).inf (isOrderDelta0_term_lt_M _ _))

@[simp, grind =] theorem realize_betaRemFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (c d i v : M) :
    betaRemFormula.Realize Empty.elim ![c, d, i, v] ↔
      ∃ q ≤ c, c = q * (1 + (i + 1) * d) + v ∧ v < 1 + (i + 1) * d := by
  rw [betaRemFormula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    Term.realize_lt, realize_add, realize_mul, realize_one, realize_bvar_M, fin_snoc_4]
  exact exists_congr fun _ ↦ Iff.rfl

/-- In any model of `paMinusTheory`, the quotient bound `q ≤ c` in `betaRemFormula` is automatic. -/
theorem realize_betaRemFormula_iff_of_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] (c d i v : M) :
    betaRemFormula.Realize Empty.elim ![c, d, i, v] ↔
      v < 1 + (i + 1) * d ∧ ∃ q : M, c = q * (1 + (i + 1) * d) + v := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_betaRemFormula_iff]
  refine ⟨fun ⟨q, _, hdiv, hlt⟩ ↦ ⟨hlt, q, hdiv⟩, fun ⟨hlt, q, hdiv⟩ ↦ ⟨q, ?_, hdiv, hlt⟩⟩
  have h1 : q * 1 ≤ q * (1 + (i + 1) * d) := mul_le_mul_of_nonneg_left le_self_add zero_le
  rw [mul_one] at h1; exact h1.trans (hdiv.symm ▸ le_self_add)

/-- $\Delta_0$-formula `expWitnessFormula` (`&0 = x, &1 = y, &2 = c, &3 = d`) stating that `(c, d)`
encodes via `betaRemFormula` the doubling sequence `1, 2, ..., y` of length `x`. -/
def expWitnessFormula : Language.arithmetic.BoundedFormula Empty 4 :=
  betaRemFormula.substBound ![&2, &3, 0, 1] ⊓
    bdAllLe (&0) (Term.lt (L := Language.arithmetic) (&4) (&0) ⟹
      bdExLe (&2) (betaRemFormula.substBound ![&2, &3, &4, &5] ⊓
        betaRemFormula.substBound ![&2, &3, &4 + 1, &5 + &5])) ⊓
    betaRemFormula.substBound ![&2, &3, &0, &1]

theorem expWitnessFormula_def : expWitnessFormula = (betaRemFormula.substBound ![&2, &3, 0, 1] ⊓
    bdAllLe (&0) (Term.lt (L := Language.arithmetic) (&4) (&0) ⟹
      bdExLe (&2) (betaRemFormula.substBound ![&2, &3, &4, &5] ⊓
        betaRemFormula.substBound ![&2, &3, &4 + 1, &5 + &5])) ⊓
    betaRemFormula.substBound ![&2, &3, &0, &1]) := rfl

theorem isOrderDelta0_expWitnessFormula : expWitnessFormula.IsOrderDelta0 :=
  ((isOrderDelta0_betaRemFormula.substBound _).inf (.bdAllLe _ ((isOrderDelta0_term_lt_M _ _).imp
    (.bdExLe _ ((isOrderDelta0_betaRemFormula.substBound _).inf
      (isOrderDelta0_betaRemFormula.substBound _)))))).inf
    (isOrderDelta0_betaRemFormula.substBound _)

@[simp, grind =] theorem realize_expWitnessFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (x y c d : M) :
    expWitnessFormula.Realize Empty.elim ![x, y, c, d] ↔
      betaRemFormula.Realize Empty.elim ![c, d, 0, 1] ∧
        (∀ i < x, ∃ u ≤ c, betaRemFormula.Realize Empty.elim ![c, d, i, u] ∧
          betaRemFormula.Realize Empty.elim ![c, d, i + 1, u + u]) ∧
        betaRemFormula.Realize Empty.elim ![c, d, x, y] := by
  rw [expWitnessFormula_def]
  simp only [BoundedFormula.realize_inf, realize_bdAllLe, BoundedFormula.realize_imp,
    Term.realize_lt, realize_bdExLe, realize_subst4_M, realize_zero, realize_one, realize_add,
    realize_bvar_M, fin_snoc_4, fin_snoc_5]
  exact ⟨fun ⟨⟨h0, hstep⟩, hx⟩ ↦ ⟨h0, fun i hi ↦ hstep i hi.le hi, hx⟩,
    fun ⟨h0, hstep, hx⟩ ↦ ⟨⟨h0, fun i _ hi ↦ hstep i hi⟩, hx⟩⟩

/-- $\Sigma_1$-formula `expGraphFormula` (`&0 = x, &1 = y`) defining the graph of $y = 2^x$. -/
def expGraphFormula : Language.arithmetic.BoundedFormula Empty 2 := ∃' ∃' expWitnessFormula

theorem expGraphFormula_def : expGraphFormula = ∃' ∃' expWitnessFormula := rfl

theorem isOrderSigma1_expGraphFormula : expGraphFormula.IsOrderSigma1 :=
  isOrderDelta0_expWitnessFormula.isOrderSigma1.ex.ex

@[simp, grind =] theorem realize_expGraphFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (x y : M) :
    expGraphFormula.Realize Empty.elim ![x, y] ↔
      ∃ c d : M, expWitnessFormula.Realize Empty.elim ![x, y, c, d] := by
  rw [expGraphFormula_def]; simp only [BoundedFormula.realize_ex, fin_snoc_2, fin_snoc_3]

/-- The totality axiom $\mathsf{Exp}$ (`∀ x, ∃ y, expGraphFormula(x, y)`). -/
def expSentence : Language.arithmetic.Sentence := ∀' ∃' expGraphFormula

theorem expSentence_def : expSentence = (∀' ∃' expGraphFormula) := rfl

@[simp, grind =] theorem realize_expSentence_iff {M : Type*} [Language.arithmetic.Structure M] :
    M ⊨ expSentence ↔ ∀ x : M, ∃ y : M, expGraphFormula.Realize Empty.elim ![x, y] := by
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [expSentence_def]; simp only [Sentence.Realize, Formula.Realize, hemp,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, fin_snoc_0, fin_snoc_1]

/-- Bounded arithmetic with exponentiation `iDelta0ExpTheory` ($\mathrm{I}\Delta_0 + \mathsf{Exp}$).
-/
def iDelta0ExpTheory : Language.arithmetic.Theory := insert expSentence iDelta0Theory

theorem iDelta0ExpTheory_def : iDelta0ExpTheory = insert expSentence iDelta0Theory := rfl

theorem iDelta0Theory_subset_iDelta0ExpTheory : iDelta0Theory ⊆ iDelta0ExpTheory :=
  Set.subset_insert _ _

theorem expSentence_mem_iDelta0ExpTheory : expSentence ∈ iDelta0ExpTheory := Set.mem_insert _ _

/-- Every model of `iDelta0ExpTheory` canonically models `iDelta0Theory`. -/
instance instModelsIDelta0OfIDelta0Exp (M : Type*) [Language.arithmetic.Structure M]
    [h : M ⊨ iDelta0ExpTheory] : M ⊨ iDelta0Theory := h.mono iDelta0Theory_subset_iDelta0ExpTheory

private lemma betaRem_of_betaFormula_pa {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {code c d i v : M}
    (hpair : pairFormula.Realize Empty.elim ![c, d, code]) :
    betaFormula.Realize Empty.elim ![code, i, v] ↔
      betaRemFormula.Realize Empty.elim ![c, d, i, v] := by
  have hle := pairFormula_le_of_models_peanoTheory hpair
  have hunp := existsUnique_unpair_of_models_peanoTheory code
  rw [betaFormula_def, realize_betaRemFormula_iff]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M, Term.realize_lt,
    BoundedFormula.realize_bdEqual, realize_add, realize_mul, realize_one, realize_bvar_M]
  change (∃ a ≤ code, ∃ b ≤ code, (pairFormula.Realize Empty.elim ![a, b, code] ∧
    v < (i + 1) * b + 1) ∧ ∃ q ≤ a, a = q * ((i + 1) * b + 1) + v) ↔ _
  refine ⟨fun ⟨a, ha, b, hb, ⟨hp, hlt⟩, q, hqa, hdiv⟩ ↦ ?_, fun ⟨q, hqc, hdiv, hlt⟩ ↦
    ⟨c, hle.1, d, hle.2, ⟨hpair, add_comm 1 ((i + 1) * d) ▸ hlt⟩,
      q, hqc, add_comm 1 ((i + 1) * d) ▸ hdiv⟩⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hunp.unique ⟨hp, ha, hb⟩ ⟨hpair, hle.1, hle.2⟩)
  rw [add_comm ((i + 1) * _) 1] at hdiv hlt; exact ⟨q, hqa, hdiv, hlt⟩

/-- Every model of full Peano arithmetic `peanoTheory` models `iDelta0ExpTheory`. -/
theorem models_iDelta0ExpTheory_of_models_peanoTheory (M : Type*)
    [Language.arithmetic.Structure M] [M ⊨ peanoTheory] : M ⊨ iDelta0ExpTheory := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [iDelta0ExpTheory_def, Theory.model_insert_iff]
  refine ⟨?_, models_iDelta0Theory_of_models_peanoTheory M⟩; rw [realize_expSentence_iff]
  let φ : Language.arithmetic.BoundedFormula Empty 1 := ∃' expGraphFormula
  have hind : M ⊨ inductionSentence φ :=
    Theory.realize_sentence_of_mem peanoTheory (inductionSentence_mem_peanoTheory φ)
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [realize_inductionSentence, hemp] at hind
  have hφ : ∀ x : M, φ.Realize Empty.elim (Fin.snoc (default : Fin 0 → M) x) ↔
      ∃ y : M, expGraphFormula.Realize Empty.elim ![x, y] := fun x ↦ by
    simp only [φ, BoundedFormula.realize_ex, fin_snoc_0, fin_snoc_1]
  refine fun x ↦ (hφ x).mp (hind default ⟨(hφ 0).mpr ?_, fun n hn ↦ (hφ (n + 1)).mpr ?_⟩ x)
  · have hbr : betaRemFormula.Realize Empty.elim ![(1 : M), 1, 0, 1] :=
      (realize_betaRemFormula_iff_of_paMinus (1 : M) 1 0 1).mpr ⟨by simp, 0, by simp⟩
    exact ⟨1, (realize_expGraphFormula_iff (0 : M) 1).mpr ⟨1, 1,
      (realize_expWitnessFormula_iff (0 : M) 1 1 1).mpr
        ⟨hbr, fun _ hi ↦ absurd hi (not_lt_of_ge zero_le), hbr⟩⟩⟩
  · obtain ⟨y, hy⟩ := (hφ n).mp hn
    obtain ⟨c, d, hw⟩ := (realize_expGraphFormula_iff n y).mp hy
    obtain ⟨h0, hstep, hny⟩ := (realize_expWitnessFormula_iff n y c d).mp hw
    obtain ⟨code, hpair, _⟩ := existsUnique_pairFormula_of_models_peanoTheory c d
    obtain ⟨code', hpres, hnew⟩ :=
      exists_betaFormula_extend_of_models_peanoTheory code (n + 1) (y + y)
    obtain ⟨⟨c', d'⟩, ⟨hpair', _, _⟩, _⟩ := existsUnique_unpair_of_models_peanoTheory code'
    have heq : ∀ i ≤ n, ∀ v : M, betaRemFormula.Realize Empty.elim ![c', d', i, v] ↔
        betaRemFormula.Realize Empty.elim ![c, d, i, v] := fun i hi v ↦ by
      rw [← betaRem_of_betaFormula_pa hpair', ← betaRem_of_betaFormula_pa hpair]
      exact hpres i (Order.lt_add_one_iff.mpr hi) v
    have hnew' := (betaRem_of_betaFormula_pa hpair').mp hnew
    refine ⟨y + y, (realize_expGraphFormula_iff (n + 1) (y + y)).mpr ⟨c', d',
      (realize_expWitnessFormula_iff (n + 1) (y + y) c' d').mpr
        ⟨(heq 0 zero_le 1).mpr h0, fun i hi ↦ ?_, hnew'⟩⟩⟩
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hi) with hlt | rfl
    · obtain ⟨u, _, hu, hu2⟩ := hstep i hlt; have hu' := (heq i hlt.le u).mpr hu
      obtain ⟨_, _, hdiv, _⟩ := (realize_betaRemFormula_iff c' d' i u).mp hu'
      exact ⟨u, hdiv.symm ▸ le_add_self, hu',
        (heq (i + 1) (Order.add_one_le_iff.mpr hlt) (u + u)).mpr hu2⟩
    · have hy' := (heq i le_rfl y).mpr hny
      obtain ⟨_, _, hdiv, _⟩ := (realize_betaRemFormula_iff c' d' i y).mp hy'
      exact ⟨y, hdiv.symm ▸ le_add_self, hy', hnew'⟩

end FirstOrder.Arithmetic

namespace Nat
/-- Standard arithmetic `ℕ` models `FirstOrder.Arithmetic.iDelta0Theory`. -/
instance models_iDelta0Theory : ℕ ⊨ FirstOrder.Arithmetic.iDelta0Theory :=
  FirstOrder.Arithmetic.models_iDelta0Theory_of_models_peanoTheory ℕ

/-- Standard arithmetic `ℕ` models `FirstOrder.Arithmetic.iDelta0ExpTheory`. -/
instance models_iDelta0ExpTheory : ℕ ⊨ FirstOrder.Arithmetic.iDelta0ExpTheory :=
  FirstOrder.Arithmetic.models_iDelta0ExpTheory_of_models_peanoTheory ℕ
end Nat

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

/-- `iDelta0Theory` interprets `robinsonQ` via the identity interpretation. -/
theorem iDelta0Theory_interpretsVia_robinsonQ :
    iDelta0Theory.InterpretsVia robinsonQ (SyntacticInterpretation.id Language.arithmetic) :=
  paMinusTheory_interpretsVia_robinsonQ.mono_left paMinusTheory_subset_iDelta0Theory

/-- `iDelta0ExpTheory` interprets `robinsonQ` via the identity interpretation. -/
theorem iDelta0ExpTheory_interpretsVia_robinsonQ :
    iDelta0ExpTheory.InterpretsVia robinsonQ (SyntacticInterpretation.id Language.arithmetic) :=
  iDelta0Theory_interpretsVia_robinsonQ.mono_left iDelta0Theory_subset_iDelta0ExpTheory

/-- `iDelta0Theory` interprets `theoryR` via the identity interpretation. -/
theorem iDelta0Theory_interpretsVia_theoryR :
    iDelta0Theory.InterpretsVia theoryR (SyntacticInterpretation.id Language.arithmetic) :=
  robinsonQ_interpretsVia_theoryR.of_entails fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦
    @Theory.realize_sentence_of_mem _ M _ robinsonQ
      (models_robinsonQ_of_models_paMinusTheory M) σ hσ

/-- `iDelta0ExpTheory` interprets `theoryR` via the identity interpretation. -/
theorem iDelta0ExpTheory_interpretsVia_theoryR :
    iDelta0ExpTheory.InterpretsVia theoryR (SyntacticInterpretation.id Language.arithmetic) :=
  iDelta0Theory_interpretsVia_theoryR.mono_left iDelta0Theory_subset_iDelta0ExpTheory

/-! ### 2. Computable Enumerability of $\mathrm{I}\Delta_0$ and $\mathrm{I}\Delta_0 + \mathsf{Exp}$
-/

section EffectiveRE

private def zeroTermCode : ℕ :=
  Language.funcCode 0 (ComputableLanguage.encodeFunc (L := Language.arithmetic) zeroFunc)
    (Encodable.encode ([] : List ℕ))

private def oneTermCode : ℕ :=
  Language.funcCode 0 (ComputableLanguage.encodeFunc (L := Language.arithmetic) oneFunc)
    (Encodable.encode ([] : List ℕ))

private def addTermCode (a b : ℕ) : ℕ := Language.funcCode 2
  (ComputableLanguage.encodeFunc (L := Language.arithmetic) addFunc) (Encodable.encode [a, b])

private def leAtomCode (a b : ℕ) : ℕ := Language.relCode 2
  (ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb) (Encodable.encode [a, b])

private def substAtZero (k d : ℕ) :
    Fin (k + 1 + d) → Language.arithmetic.Term (Empty ⊕ Fin (k + d)) :=
  fun i ↦ if h : i.val < k then &⟨i.val, Nat.lt_add_right d h⟩
    else if _ : i.val = k then 0 else &⟨i.val - 1, by omega⟩

private def substAtSucc (k d : ℕ) :
    Fin (k + 1 + d) → Language.arithmetic.Term (Empty ⊕ Fin (k + 1 + d)) :=
  fun i ↦ if i.val = k then (&⟨k, Nat.lt_add_right d (Nat.lt_succ_self k)⟩ + 1) else &i

private lemma substAtZero_lift (k d : ℕ) :
    Fin.snoc (fun i : Fin (k + 1 + d) ↦ (substAtZero k d i).relabel (Sum.map id Fin.castSucc))
      (Term.var (Sum.inr (Fin.last (k + d)))) = substAtZero k (d + 1) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [substAtZero, show ¬ (k + 1 + d < k) by omega, show k + 1 + d ≠ k by omega]; rfl
  · simp only [Fin.snoc_castSucc, substAtZero, Fin.val_castSucc]; split_ifs <;> try rfl
    rw [zero_def, Constants.term, Term.relabel]; congr 1; ext s; exact Fin.elim0 s

private lemma substAtSucc_lift (k d : ℕ) :
    Fin.snoc (fun i : Fin (k + 1 + d) ↦ (substAtSucc k d i).relabel (Sum.map id Fin.castSucc))
      (Term.var (Sum.inr (Fin.last (k + 1 + d)))) = substAtSucc k (d + 1) := by
  ext i; refine Fin.lastCases (by simp [substAtSucc, show k + 1 + d ≠ k by omega]) (fun j ↦ ?_) i
  simp only [Fin.snoc_castSucc, substAtSucc, Fin.val_castSucc]; split_ifs <;> try rfl
  simp only [add_def, one_def, Functions.apply₂, Constants.term, Term.relabel]
  congr 1; funext r; fin_cases r; · rfl
  · change Term.relabel _ (Term.func oneFunc Fin.elim0) = Term.func oneFunc Fin.elim0
    rw [Term.relabel]; congr 1; ext s; exact Fin.elim0 s

private lemma substLastZero_eq_substAtZero {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    substLastZero φ = φ.substBound (substAtZero k 0) := by
  rw [substLastZero_def]; congr 1; ext i
  exact Fin.lastCases (by simp [substAtZero]) (fun j ↦ by simp [substAtZero, j.isLt]) i

private lemma substLastSucc_eq_substAtSucc {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    substLastSucc φ = φ.substBound (substAtSucc k 0) := by
  rw [substLastSucc_def]; congr 1; ext i
  exact Fin.lastCases (by simp [substAtSucc]; rfl) (fun j ↦ by simp [substAtSucc, j.isLt.ne]) i

private lemma list_map_range_getD (f : ℕ → ℕ) (c x : ℕ) :
    ((List.range c).map f).getD x 0 = if x < c then f x else 0 := by
  by_cases hlt : x < c <;> simp [hlt, List.getD_eq_getElem?_getD]

private def substAtTermCode (isSucc : Bool) (k c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => if body % 2 = 1 then
      let v := body / 2
      if isSucc then if v = k then addTermCode (Language.varCode (2 * k + 1)) oneTermCode else c
      else if v < k then c else if v = k then zeroTermCode else Language.varCode (2 * (v - 1) + 1)
    else c
  | 1 => Language.funcCode body.unpair.1 body.unpair.2.unpair.1 (Encodable.encode
      ((Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2).map
        fun x ↦ if _ : x < c then substAtTermCode isSucc k x else 0))
  | _ => c
termination_by c

private lemma primrec₂_substAtTermCode (isSucc : Bool) : Primrec₂ (substAtTermCode isSucc) := by
  have hlen : Primrec fun p : ℕ × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hk : Primrec fun p : ℕ × List ℕ ↦ p.1 := Primrec.fst
  have hdiv := Primrec.nat_div.comp hbody (Primrec.const 2)
  have hvarS2 : Primrec fun p : ℕ × List ℕ ↦
      if isSucc then if p.2.length.unpair.2 / 2 = p.1 then
        addTermCode (Language.varCode (2 * p.1 + 1)) oneTermCode else p.2.length
      else if p.2.length.unpair.2 / 2 < p.1 then p.2.length
        else if p.2.length.unpair.2 / 2 = p.1 then zeroTermCode
        else Language.varCode (2 * (p.2.length.unpair.2 / 2 - 1) + 1) := by
    have ha := Language.primrec_funcCode.comp (((Primrec.const 2).pair (Primrec.const
      (ComputableLanguage.encodeFunc (L := Language.arithmetic) addFunc))).pair
      (Primrec.encode.comp (Primrec.list_cons.comp (Language.primrec_varCode.comp
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hk)))
        (Primrec.const [oneTermCode]))))
    have hb := Language.primrec_varCode.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.pred.comp hdiv)))
    cases isSucc <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact Primrec.ite (Primrec.nat_lt.comp hdiv hk) hlen
        (Primrec.ite (Primrec.eq.comp hdiv hk) (Primrec.const zeroTermCode) hb)
    · exact Primrec.ite (Primrec.eq.comp hdiv hk) ha hlen
  have hvar := Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hbody (Primrec.const 2))
    (Primrec.const 1)) hvarS2 hlen
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hmap := Primrec.list_map ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp
    (Primrec.unpair.comp hb2))) ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
    Primrec.snd).to₂
  have hfunc := Language.primrec_funcCode.comp (((Primrec.fst.comp (Primrec.unpair.comp
    hbody)).pair (Primrec.fst.comp (Primrec.unpair.comp hb2))).pair (Primrec.encode.comp hmap))
  refine Primrec.nat_strong_rec (substAtTermCode isSucc) (Primrec.option_some.comp (Primrec.ite
    (Primrec.eq.comp htag (Primrec.const 0)) hvar
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfunc hlen))).to₂ fun k c ↦ ?_
  conv_rhs => rw [substAtTermCode]
  dsimp only
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte, dite_eq_ite]; congr 2
    exact List.map_congr_left fun x _ ↦ by
      simpa [List.getD_eq_getElem?_getD] using list_map_range_getD _ c x
  · simp

private lemma substAtTermCode_encodeTerm (isSucc : Bool) {k d : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin (k + 1 + d))) :
    substAtTermCode isSucc k (Language.encodeTerm t) =
      if isSucc then Language.encodeTerm (t.subst (Sum.elim (Term.var ∘ Sum.inl) (substAtSucc k d)))
      else Language.encodeTerm (t.subst (Sum.elim (Term.var ∘ Sum.inl) (substAtZero k d))) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    have henc : Language.encodeTerm (L := Language.arithmetic) (α := Empty ⊕ Fin (k + 1 + d))
        (Term.var (Sum.inr i)) = Nat.pair 0 (2 * i.val + 1) := by
      rw [Language.encodeTerm_var, Language.varCode_def]; rfl
    rw [substAtTermCode, henc, Nat.unpair_pair]; dsimp only
    simp only [show (2 * i.val + 1) % 2 = 1 by omega, show (2 * i.val + 1) / 2 = i.val by omega,
      ↓reduceIte]
    cases isSucc <;> simp only [Bool.false_eq_true, ↓reduceIte, Term.subst, Sum.elim_inr]
    · dsimp [substAtZero]; split_ifs
      · rw [Language.encodeTerm_var, Language.varCode_def]; rfl
      · rw [zero_def, Constants.term, Language.encodeTerm_func]; rfl
      · rw [Language.encodeTerm_var]; rfl
    · dsimp [substAtSucc]; split_ifs
      · simp only [add_def, one_def, Functions.apply₂, Constants.term, Language.encodeTerm_func,
          Fin.isValue, Matrix.cons_val_zero, List.ofFn_succ, List.ofFn_zero]; rfl
      · rw [Language.encodeTerm_var, Language.varCode_def]; rfl
  | @func n f ts ih =>
    rw [substAtTermCode, Language.encodeTerm_func, Language.funcCode_def, Nat.unpair_pair]
    dsimp only; simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
    have hargs : ((List.ofFn fun i ↦ Language.encodeTerm (ts i)).map fun x ↦
        if _ : x < Language.funcCode n (ComputableLanguage.encodeFunc f)
            (Encodable.encode (List.ofFn fun i ↦ Language.encodeTerm (ts i))) then
          substAtTermCode isSucc k x else 0) = List.ofFn fun i ↦
          if isSucc then Language.encodeTerm ((ts i).subst (Sum.elim (Term.var ∘ Sum.inl)
            (substAtSucc k d)))
          else Language.encodeTerm ((ts i).subst (Sum.elim (Term.var ∘ Sum.inl)
            (substAtZero k d))) := by
      rw [List.map_ofFn]; refine congrArg List.ofFn (funext fun i ↦ ?_)
      have hlt : Language.encodeTerm (ts i) < Language.encodeTerm (Term.func f ts) := by
        rw [Language.encodeTerm_func]; exact Language.lt_funcCode_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩)
      rw [Language.encodeTerm_func] at hlt; simp only [Function.comp_apply, hlt, ↓reduceDIte, ih i]
    rw [← Language.funcCode_def, hargs]
    cases isSucc <;> simp [Term.subst, Language.encodeTerm_func]

private def substAtFormulaCode (isSucc : Bool) (k c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => Language.equalCode (substAtTermCode isSucc k body.unpair.1)
      (substAtTermCode isSucc k body.unpair.2)
  | 2 => Language.relCode body.unpair.1 body.unpair.2.unpair.1 (Encodable.encode
      ((Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2).map (substAtTermCode isSucc k)))
  | 3 => Language.impCode
      (if _ : body.unpair.1 < c then substAtFormulaCode isSucc k body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then substAtFormulaCode isSucc k body.unpair.2 else 0)
  | 4 => Language.allCode (if _ : body < c then substAtFormulaCode isSucc k body else 0)
  | _ => c
termination_by c

private lemma primrec₂_substAtFormulaCode (isSucc : Bool) :
    Primrec₂ (substAtFormulaCode isSucc) := by
  have ht := primrec₂_substAtTermCode isSucc
  have hlen : Primrec fun p : ℕ × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have hk : Primrec fun p : ℕ × List ℕ ↦ p.1 := Primrec.fst
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hrelB := Language.primrec_relCode.comp ((hb1.pair (Primrec.fst.comp
    (Primrec.unpair.comp hb2))).pair (Primrec.encode.comp (Primrec.list_map
    ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2)))
    (ht.comp (hk.comp Primrec.fst) Primrec.snd).to₂)))
  refine Primrec.nat_strong_rec (substAtFormulaCode isSucc) (Primrec.option_some.comp
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hlen
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
      (Language.primrec₂_equalCode.comp (ht.comp hk hb1) (ht.comp hk hb2))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrelB
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) (Language.primrec₂_impCode.comp
      ((Primrec.list_getD 0).comp Primrec.snd hb1) ((Primrec.list_getD 0).comp Primrec.snd hb2))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Language.primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.snd hbody))
      hlen)))))).to₂ fun k c ↦ ?_
  conv_rhs => rw [substAtFormulaCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;> first
    | rfl | simp only [Nat.reduceEqDiff, ↓reduceIte, list_map_range_getD, dite_eq_ite]

private lemma substAtFormulaCode_encodeBoundedFormula (isSucc : Bool) (k d : ℕ)
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1 + d)) :
    substAtFormulaCode isSucc k (Language.encodeBoundedFormula φ) =
      if isSucc then Language.encodeBoundedFormula (φ.substBound (substAtSucc k d))
      else Language.encodeBoundedFormula (φ.substBound (substAtZero k d)) := by
  have hgen : ∀ (m : ℕ) (ψ : Language.arithmetic.BoundedFormula Empty m) (k d : ℕ)
      (hm : m = k + 1 + d), substAtFormulaCode isSucc k (Language.encodeBoundedFormula (hm ▸ ψ)) =
        if isSucc then Language.encodeBoundedFormula ((hm ▸ ψ).substBound (substAtSucc k d))
        else Language.encodeBoundedFormula ((hm ▸ ψ).substBound (substAtZero k d)) := by
    intro m ψ; induction ψ with
    | falsum => intro k d hm; subst hm; cases isSucc <;> rw [substAtFormulaCode] <;> rfl
    | equal _ _ =>
      intro k d hm; subst hm; rw [substAtFormulaCode, Language.encodeBoundedFormula_equal,
        Language.equalCode_def, Nat.unpair_pair]; dsimp only
      rw [Nat.unpair_pair, substAtTermCode_encodeTerm, substAtTermCode_encodeTerm]
      cases isSucc <;> rfl
    | rel _ ts =>
      intro k d hm; subst hm; rw [substAtFormulaCode, Language.encodeBoundedFormula_rel,
        Language.relCode_def, Nat.unpair_pair]; dsimp only
      simp only [Nat.unpair_pair, Denumerable.ofNat_encode, List.map_ofFn]
      cases isSucc <;> simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.substBound,
        Language.encodeBoundedFormula_rel]
      · exact congrArg (Language.relCode _ _) (congrArg Encodable.encode (congrArg List.ofFn
          (funext fun i ↦ by
            simpa using substAtTermCode_encodeTerm false (k := k) (d := d) (ts i))))
      · exact congrArg (Language.relCode _ _) (congrArg Encodable.encode (congrArg List.ofFn
          (funext fun i ↦ by
            simpa using substAtTermCode_encodeTerm true (k := k) (d := d) (ts i))))
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro k d hm; subst hm; rw [substAtFormulaCode, Language.encodeBoundedFormula_imp,
        Language.impCode_def, Nat.unpair_pair]; dsimp only; rw [Nat.unpair_pair]
      have h1 := Language.lt_impCode_left (Language.encodeBoundedFormula ψ₁)
        (Language.encodeBoundedFormula ψ₂)
      have h2 := Language.lt_impCode_right (Language.encodeBoundedFormula ψ₁)
        (Language.encodeBoundedFormula ψ₂)
      simp only [Language.impCode_def] at h1 h2; have i1 := ih₁ k d rfl; have i2 := ih₂ k d rfl
      cases isSucc <;> simp only [h1, h2, ↓reduceDIte, i1, i2] <;> rfl
    | all ψ ih =>
      intro k d hm; subst hm; rw [substAtFormulaCode, Language.encodeBoundedFormula_all,
        Language.allCode_def, Nat.unpair_pair]; dsimp only
      have hlt := Language.lt_allCode (Language.encodeBoundedFormula ψ)
      simp only [Language.allCode_def] at hlt; have hrec := ih k (d + 1) (by omega)
      cases isSucc <;> simp only [hlt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
      · rw [hrec, BoundedFormula.substBound, substAtZero_lift, Language.encodeBoundedFormula_all]
      · rw [hrec, BoundedFormula.substBound, substAtSucc_lift, Language.encodeBoundedFormula_all]
  exact hgen (k + 1 + d) φ k d rfl

private lemma leAtomCode_encode {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    Language.encodeBoundedFormula
      ((Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc))) =
      leAtomCode (Language.varCode (2 * k + 1)) (Language.encodeTerm t) := by
  have hrel : Language.encodeTerm (t.relabel (Sum.map id Fin.castSucc)) =
      Language.encodeTerm t := Language.encodeTerm_relabel_castLE (Nat.le_succ k) t
  have hvar : Language.encodeTerm (L := Language.arithmetic) (α := Empty ⊕ Fin (k + 1))
      (Term.var (Sum.inr (Fin.last k))) = Language.varCode (2 * k + 1) := by
    rw [Language.encodeTerm_var]; rfl
  rw [Term.le, Relations.boundedFormula₂, Relations.boundedFormula,
    Language.encodeBoundedFormula_rel, leAtomCode]
  congr 1; congr 1
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
    Fin.succ_zero_eq_one, Matrix.cons_val_one, hvar, hrel]

private def extractExPair (c : ℕ) : ℕ :=
  c.unpair.2.unpair.1.unpair.2.unpair.2.unpair.1.unpair.2.unpair.1.unpair.2

private def extractLeSnd (lhs : ℕ) : ℕ :=
  (Denumerable.ofNat (List ℕ) lhs.unpair.2.unpair.2.unpair.2)[1]?.getD 0

private def bdExLeCode (k t inner : ℕ) : ℕ :=
  Language.exCode (Language.andCode (leAtomCode (Language.varCode (2 * k + 1)) t) inner)

private def bdAllLeCode (k t rhs : ℕ) : ℕ :=
  Language.allCode (Language.impCode (leAtomCode (Language.varCode (2 * k + 1)) t) rhs)

private lemma extractLeSnd_leAtomCode (a b : ℕ) : extractLeSnd (leAtomCode a b) = b := by
  simp [extractLeSnd, leAtomCode, Language.relCode_def]

private lemma extractExPair_bdExLeCode (k t inner : ℕ) :
    extractExPair (bdExLeCode k t inner) = Nat.pair
      (leAtomCode (Language.varCode (2 * k + 1)) t)
      (Language.impCode inner Language.falsumCode) := by
  simp [extractExPair, bdExLeCode, Language.exCode_def, Language.andCode_def,
    Language.negCode_def, Language.allCode_def, Language.impCode_def]

private lemma primrec₂_leAtomCode : Primrec₂ leAtomCode :=
  (Language.primrec_relCode.comp (((Primrec.const 2).pair (Primrec.const
    (ComputableLanguage.encodeRel (L := Language.arithmetic) leSymb))).pair
    (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

private lemma primrec_extractExPair : Primrec extractExPair := by
  unfold extractExPair
  have u1 := Primrec.fst.comp Primrec.unpair; have u2 := Primrec.snd.comp Primrec.unpair
  exact u2.comp (u1.comp (u2.comp (u1.comp (u2.comp (u2.comp (u1.comp u2))))))

private lemma primrec_extractLeSnd : Primrec extractLeSnd := by
  unfold extractLeSnd; have u2 := Primrec.snd.comp Primrec.unpair
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp ((Primrec.ofNat (List ℕ)).comp
    (u2.comp (u2.comp u2))) (Primrec.const 1)) (Primrec.const 0)

private lemma primrec_bdExLeCode : Primrec fun p : (ℕ × ℕ) × ℕ ↦ bdExLeCode p.1.1 p.1.2 p.2 :=
  Language.primrec_exCode.comp (Language.primrec₂_andCode.comp (primrec₂_leAtomCode.comp
    (Language.primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp Primrec.fst)))) (Primrec.snd.comp Primrec.fst)) Primrec.snd)

private lemma primrec_bdAllLeCode : Primrec fun p : (ℕ × ℕ) × ℕ ↦ bdAllLeCode p.1.1 p.1.2 p.2 :=
  Language.primrec_allCode.comp (Language.primrec₂_impCode.comp (primrec₂_leAtomCode.comp
    (Language.primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp Primrec.fst)))) (Primrec.snd.comp Primrec.fst)) Primrec.snd)

private lemma lt_bdExLeCode (k t inner : ℕ) : inner < bdExLeCode k t inner :=
  (Language.lt_impCode_left _ _).trans <| (Language.lt_impCode_right _ _).trans <|
  (Language.lt_impCode_left _ _).trans <| (Language.lt_impCode_left _ _).trans <|
  (Language.lt_allCode _).trans (Language.lt_impCode_left _ _)

private def d0LeAtom (tDec : ℕ × ℕ → Bool) (k c : ℕ) : Bool :=
  let args := Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2
  decide (c = leAtomCode (args[0]?.getD 0) (args[1]?.getD 0)) &&
    tDec (k, args[0]?.getD 0) && tDec (k, args[1]?.getD 0)

private lemma computable_d0LeAtom {tDec : ℕ × ℕ → Bool} (ht : Computable tDec) :
    Computable (fun p : ℕ × ℕ ↦ d0LeAtom tDec p.1 p.2) := by
  have hk := Computable.fst (α := ℕ) (β := ℕ); have hc := Computable.snd (α := ℕ) (β := ℕ)
  have hargs := (Primrec.ofNat (List ℕ)).to_comp.comp (Computable.snd.comp (Computable.unpair.comp
    (Computable.snd.comp (Computable.unpair.comp
      (Computable.snd.comp (Computable.unpair.comp hc))))))
  have ha0 := Primrec.option_getD.to_comp.comp
    (Computable.list_getElem?.comp hargs (Computable.const 0)) (Computable.const 0)
  have ha1 := Primrec.option_getD.to_comp.comp
    (Computable.list_getElem?.comp hargs (Computable.const 1)) (Computable.const 0)
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp hc (primrec₂_leAtomCode.to_comp.comp ha0 ha1))
    (ht.comp (hk.pair ha0))) (ht.comp (hk.pair ha1))).of_eq fun _ ↦ rfl

private def isD0Bool (tDec : ℕ × ℕ → Bool) (k c : ℕ) : Bool :=
  let body := c.unpair.2
  if c.unpair.1 = 0 then decide (c = Language.falsumCode)
  else if c.unpair.1 = 1 then decide (c = Language.equalCode body.unpair.1 body.unpair.2) &&
    tDec (k, body.unpair.1) && tDec (k, body.unpair.2)
  else if c.unpair.1 = 2 then d0LeAtom tDec k c
  else if c.unpair.1 = 3 then
    let a := body.unpair.1; let b := body.unpair.2
    let hImp := decide (c = Language.impCode a b) &&
      (if _ : a < c then isD0Bool tDec k a else false) &&
      (if _ : b < c then isD0Bool tDec k b else false)
    let ep := extractExPair c; let t := extractLeSnd ep.unpair.1
    let inner := ep.unpair.2.unpair.2.unpair.1
    hImp || (decide (c = bdExLeCode k t inner) && tDec (k, t) &&
      (if _ : inner < c then isD0Bool tDec (k + 1) inner else false))
  else if c.unpair.1 = 4 then
    let t := extractLeSnd body.unpair.2.unpair.1; let rhs := body.unpair.2.unpair.2
    decide (c = bdAllLeCode k t rhs) && tDec (k, t) &&
      (if _ : rhs < c then isD0Bool tDec (k + 1) rhs else false)
  else false
termination_by c

private def histAt (off : ℕ) (hist : List Bool) (k x : ℕ) : Bool :=
  hist[Nat.pair (2 * x + (k + off)) (k + off)]?.getD false

private lemma computable_histAt (off : ℕ) :
    Computable (fun q : List Bool × (ℕ × ℕ) ↦ histAt off q.1 q.2.1 q.2.2) := by
  have hk := Computable.fst.comp (Computable.snd (α := List Bool) (β := ℕ × ℕ))
  have hx := Computable.snd.comp (Computable.snd (α := List Bool) (β := ℕ × ℕ))
  have hidx := Primrec₂.natPair.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hx)
      (Primrec.nat_add.to_comp.comp hk (Computable.const off)))
    (Primrec.nat_add.to_comp.comp hk (Computable.const off))
  exact (Primrec.option_getD.to_comp.comp
    (Computable.list_getElem?.comp Computable.fst hidx) (Computable.const false)).of_eq fun _ ↦ rfl

private def d0StepImp (tDec : ℕ × ℕ → Bool) (hist : List Bool) (k c : ℕ) : Bool :=
  let a := c.unpair.2.unpair.1; let b := c.unpair.2.unpair.2
  let hImp := decide (c = Language.impCode a b) && histAt 0 hist k a && histAt 0 hist k b
  let ep := extractExPair c; let t := extractLeSnd ep.unpair.1
  let inner := ep.unpair.2.unpair.2.unpair.1
  hImp || (decide (c = bdExLeCode k t inner) && tDec (k, t) && histAt 1 hist k inner)

private lemma computable_d0StepImp {tDec : ℕ × ℕ → Bool} (ht : Computable tDec) :
    Computable (fun q : List Bool × (ℕ × ℕ) ↦ d0StepImp tDec q.1 q.2.1 q.2.2) := by
  have hfst := Computable.fst (α := List Bool) (β := ℕ × ℕ)
  have hk := Computable.fst.comp (Computable.snd (α := List Bool) (β := ℕ × ℕ))
  have hc := Computable.snd.comp (Computable.snd (α := List Bool) (β := ℕ × ℕ))
  have ha := Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp
    (Computable.unpair.comp hc)))
  have hb := Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp
    (Computable.unpair.comp hc)))
  have hImp := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp hc (Language.primrec₂_impCode.to_comp.comp ha hb))
    ((computable_histAt 0).comp (hfst.pair (hk.pair ha))))
    ((computable_histAt 0).comp (hfst.pair (hk.pair hb)))
  have hep := primrec_extractExPair.to_comp.comp hc
  have ht3 := primrec_extractLeSnd.to_comp.comp (Computable.fst.comp (Computable.unpair.comp hep))
  have hin := Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp
    (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp hep)))))
  have hEx := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp hc (primrec_bdExLeCode.to_comp.comp ((hk.pair ht3).pair hin)))
    (ht.comp (hk.pair ht3))) ((computable_histAt 1).comp (hfst.pair (hk.pair hin)))
  exact (Primrec.or.to_comp.comp hImp hEx).of_eq fun _ ↦ by simp only [d0StepImp]

private def d0StepAll (tDec : ℕ × ℕ → Bool) (hist : List Bool) (k c : ℕ) : Bool :=
  let t := extractLeSnd c.unpair.2.unpair.2.unpair.1; let rhs := c.unpair.2.unpair.2.unpair.2
  decide (c = bdAllLeCode k t rhs) && tDec (k, t) && histAt 1 hist k rhs

private lemma computable_d0StepAll {tDec : ℕ × ℕ → Bool} (ht : Computable tDec) :
    Computable (fun q : List Bool × (ℕ × ℕ) ↦ d0StepAll tDec q.1 q.2.1 q.2.2) := by
  have hfst := Computable.fst (α := List Bool) (β := ℕ × ℕ)
  have hk := Computable.fst.comp (Computable.snd (α := List Bool) (β := ℕ × ℕ))
  have hc := Computable.snd.comp (Computable.snd (α := List Bool) (β := ℕ × ℕ))
  have hb := Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp
    (Computable.unpair.comp hc)))
  have ht4 := primrec_extractLeSnd.to_comp.comp (Computable.fst.comp (Computable.unpair.comp hb))
  have hr4 := Computable.snd.comp (Computable.unpair.comp hb)
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp hc (primrec_bdAllLeCode.to_comp.comp ((hk.pair ht4).pair hr4)))
    (ht.comp (hk.pair ht4))) ((computable_histAt 1).comp (hfst.pair (hk.pair hr4)))).of_eq
    fun _ ↦ by simp only [d0StepAll]

private def d0Step (tDec : ℕ × ℕ → Bool) (hist : List Bool) : Bool :=
  let m := hist.length.unpair.1; let k := hist.length.unpair.2; let c := (m - k) / 2
  let a := c.unpair.2.unpair.1; let b := c.unpair.2.unpair.2
  if k ≤ m then
    if c.unpair.1 = 0 then decide (c = Language.falsumCode)
    else if c.unpair.1 = 1 then decide (c = Language.equalCode a b) && tDec (k, a) && tDec (k, b)
    else if c.unpair.1 = 2 then d0LeAtom tDec k c
    else if c.unpair.1 = 3 then d0StepImp tDec hist k c
    else if c.unpair.1 = 4 then d0StepAll tDec hist k c
    else false
  else false

private lemma computable_d0Step {tDec : ℕ × ℕ → Bool} (ht : Computable tDec) :
    Computable (d0Step tDec) := by
  have hm := Computable.fst.comp (Computable.unpair.comp (Computable.list_length (α := Bool)))
  have hk := Computable.snd.comp (Computable.unpair.comp (Computable.list_length (α := Bool)))
  have hc := Primrec.nat_div.to_comp.comp (Primrec.nat_sub.to_comp.comp hm hk) (Computable.const 2)
  have htag := Computable.fst.comp (Computable.unpair.comp hc)
  have hbody := Computable.snd.comp (Computable.unpair.comp hc)
  have ha := Computable.fst.comp (Computable.unpair.comp hbody)
  have hb := Computable.snd.comp (Computable.unpair.comp hbody)
  have h0 := Primrec.eq.decide.to_comp.comp hc (Computable.const Language.falsumCode)
  have h1 := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp hc (Language.primrec₂_equalCode.to_comp.comp ha hb))
    (ht.comp (hk.pair ha))) (ht.comp (hk.pair hb))
  have h2 := (computable_d0LeAtom ht).comp (hk.pair hc)
  have h3 := (computable_d0StepImp ht).comp (Computable.id.pair (hk.pair hc))
  have h4 := (computable_d0StepAll ht).comp (Computable.id.pair (hk.pair hc))
  exact (Computable.cond (Primrec.nat_le.decide.to_comp.comp hk hm)
    (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 0)) h0
    (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 1)) h1
    (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 2)) h2
    (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 3)) h3
    (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 4)) h4
      (Computable.const false)))))) (Computable.const false)).of_eq fun hist ↦ by
    dsimp only; rw [d0Step]; simp only [Bool.cond_decide]; rfl

private lemma pair_step_lt {p x off : ℕ} (hkm : p.unpair.2 ≤ p.unpair.1)
    (hx : x < (p.unpair.1 - p.unpair.2) / 2) (hoff : off ≤ 1) :
    Nat.pair (2 * x + (p.unpair.2 + off)) (p.unpair.2 + off) < p := by
  set m := p.unpair.1; set k := p.unpair.2
  have hlt_m : 2 * x + (k + off) < m := by
    have hdiv : 2 * ((m - k) / 2) ≤ m - k := Nat.mul_div_le (m - k) 2; omega
  have hle_b : k + off ≤ 2 * x + (k + off) := by omega
  have hp1 : Nat.pair (2 * x + (k + off)) (k + off) < (2 * x + (k + off) + 1) *
      (2 * x + (k + off) + 1) := by simp only [Nat.pair, not_lt_of_ge hle_b, ↓reduceIte]; nlinarith
  have hp2 : (2 * x + (k + off) + 1) * (2 * x + (k + off) + 1) ≤ m * m :=
    Nat.mul_le_mul hlt_m hlt_m
  have hp3 : m * m ≤ Nat.pair m k := by simp only [Nat.pair, not_lt_of_ge hkm, ↓reduceIte]; omega
  exact (hp1.trans_le (hp2.trans hp3)).trans_eq (Nat.pair_unpair p)

private lemma d0Step_eq_isD0Bool (tDec : ℕ × ℕ → Bool) (hist : List Bool) (p : ℕ)
    (hlen : hist.length = p) (hkm : p.unpair.2 ≤ p.unpair.1)
    (hrec : ∀ x off, x < (p.unpair.1 - p.unpair.2) / 2 → off ≤ 1 →
      histAt off hist p.unpair.2 x = isD0Bool tDec (p.unpair.2 + off) x) :
    d0Step tDec hist = isD0Bool tDec p.unpair.2 ((p.unpair.1 - p.unpair.2) / 2) := by
  rw [d0Step, hlen]; simp only [hkm, ↓reduceIte]; conv_rhs => rw [isD0Bool]
  set k := p.unpair.2; set c := (p.unpair.1 - k) / 2
  have h1 : ∀ a b, (decide (c = Language.impCode a b) && histAt 0 hist k a && histAt 0 hist k b) =
      (decide (c = Language.impCode a b) && (if _ : a < c then isD0Bool tDec k a else false) &&
        (if _ : b < c then isD0Bool tDec k b else false)) := fun a b ↦ by
    by_cases hce : c = Language.impCode a b
    · have ha := Language.lt_impCode_left a b; have hb := Language.lt_impCode_right a b
      rw [hce]; simp only [ha, hb, ↓reduceDIte, hrec _ 0 (hce ▸ ha) zero_le,
        hrec _ 0 (hce ▸ hb) zero_le, Nat.add_zero]
    · simp [hce]
  have h2 : ∀ t inner, (decide (c = bdExLeCode k t inner) && tDec (k, t) &&
        histAt 1 hist k inner) = (decide (c = bdExLeCode k t inner) && tDec (k, t) &&
        (if _ : inner < c then isD0Bool tDec (k + 1) inner else false)) := fun t inner ↦ by
    by_cases hce : c = bdExLeCode k t inner
    · have hin := lt_bdExLeCode k t inner
      rw [hce]; simp only [hin, ↓reduceDIte, hrec _ 1 (hce ▸ hin) le_rfl]
    · simp [hce]
  have h3 : ∀ t rhs, (decide (c = bdAllLeCode k t rhs) && tDec (k, t) &&
        histAt 1 hist k rhs) = (decide (c = bdAllLeCode k t rhs) && tDec (k, t) &&
        (if _ : rhs < c then isD0Bool tDec (k + 1) rhs else false)) := fun t rhs ↦ by
    by_cases hce : c = bdAllLeCode k t rhs
    · have hr : rhs < bdAllLeCode k t rhs :=
        (Language.lt_impCode_right _ _).trans (Language.lt_allCode _)
      rw [hce]; simp only [hr, ↓reduceDIte, hrec _ 1 (hce ▸ hr) le_rfl]
    · simp [hce]
  by_cases c0 : c.unpair.1 = 0; · simp [c0]
  by_cases c1 : c.unpair.1 = 1; · simp [c1]
  by_cases c2 : c.unpair.1 = 2; · simp [c2]
  by_cases c3 : c.unpair.1 = 3; · simp only [c3, ↓reduceIte, d0StepImp]; rw [h1, h2]
  by_cases c4 : c.unpair.1 = 4; · simp only [c4, ↓reduceIte, d0StepAll]; exact h3 _ _
  simp [c0, c1, c2, c3, c4]

private lemma computable_isD0Bool {tDec : ℕ × ℕ → Bool} (ht : Computable tDec) :
    Computable (fun p : ℕ × ℕ ↦ isD0Bool tDec p.1 p.2) := by
  let g (p : ℕ) : Bool := if p.unpair.2 ≤ p.unpair.1 then
    isD0Bool tDec p.unpair.2 ((p.unpair.1 - p.unpair.2) / 2) else false
  have hg : Computable g := (Computable.nat_strong_rec (fun (_ : Unit) p ↦ g p)
    ((Computable.option_some.comp (computable_d0Step ht)).comp Computable.snd).to₂
    fun _ p ↦ by
      dsimp only [g]; rw [Option.some.injEq]
      by_cases hkm : p.unpair.2 ≤ p.unpair.1
      · simp only [hkm, ↓reduceIte]
        refine d0Step_eq_isD0Bool tDec _ p (by simp) hkm fun x off hx hoff ↦ ?_
        simp [histAt, pair_step_lt hkm hx hoff, Nat.unpair_pair,
          show p.unpair.2 + off ≤ 2 * x + (p.unpair.2 + off) by omega]
      · simp only [hkm, ↓reduceIte, d0Step]; simp [hkm]).comp
    (Computable.const ()) Computable.id
  exact (hg.comp (Primrec₂.natPair.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd) Computable.fst)
    Computable.fst)).of_eq fun ⟨k, c⟩ ↦ by simp [g, Nat.unpair_pair, show k ≤ 2 * c + k by omega]

private lemma arithmetic_rel_cast {k l : ℕ} (R : Language.arithmetic.Relations l)
    (ts : Fin l → Language.arithmetic.Term (Empty ⊕ Fin k)) :
    ∃ t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin k),
      (BoundedFormula.rel R ts : Language.arithmetic.BoundedFormula Empty k) = t₀.le t₁ := by
  rcases R with r | r; · exact r.elim
  cases r; exact ⟨ts 0, ts 1, by
    simp only [Term.le, Relations.boundedFormula₂, Relations.boundedFormula]
    congr 1; ext i; fin_cases i <;> rfl⟩

private lemma isD0Bool_iff {tDec : ℕ × ℕ → Bool}
    (ht : ∀ k c, tDec (k, c) = true ↔ Language.isTermCode Language.arithmetic k c) {k c : ℕ} :
    isD0Bool tDec k c = true ↔ ∃ φ : Language.arithmetic.BoundedFormula Empty k,
      φ.IsOrderDelta0 ∧ Language.encodeBoundedFormula φ = c := by
  constructor
  · induction c using Nat.strong_induction_on generalizing k with
    | ind c ih =>
      intro hc; rw [isD0Bool] at hc
      rcases htag : c.unpair.1 with _ | _ | _ | _ | _ | _ <;> simp only [htag] at hc
      · simp only [decide_eq_true_eq, ↓reduceIte] at hc; subst hc
        exact ⟨BoundedFormula.falsum, .falsum, rfl⟩
      · simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, ht] at hc
        obtain ⟨⟨hce, ⟨t₁, ht₁⟩⟩, ⟨t₂, ht₂⟩⟩ := hc
        exact ⟨t₁.bdEqual t₂, isOrderDelta0_bdEqual_M t₁ t₂,
          by rw [Language.encodeBoundedFormula_bdEqual, ht₁, ht₂, ← hce]⟩
      · simp only [Nat.reduceEqDiff, ↓reduceIte, d0LeAtom, Bool.and_eq_true,
          decide_eq_true_eq, ht] at hc
        obtain ⟨⟨hce, ⟨t₀, ht₀⟩⟩, ⟨t₁, ht₁⟩⟩ := hc
        refine ⟨Term.le t₀ t₁, isOrderDelta0_term_le_M t₀ t₁, ?_⟩
        rw [hce, Term.le, Relations.boundedFormula₂, Relations.boundedFormula,
          Language.encodeBoundedFormula_rel, leAtomCode]; congr 1; congr 1; simp [ht₀, ht₁]
      · simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hc
        rcases hc with ⟨⟨hce, ha⟩, hb⟩ | ⟨⟨hce, ht1⟩, hin⟩
        · split_ifs at ha with hla; split_ifs at hb with hlb
          obtain ⟨φ₁, h1d, h1e⟩ := ih _ hla ha; obtain ⟨φ₂, h2d, h2e⟩ := ih _ hlb hb
          exact ⟨φ₁.imp φ₂, h1d.imp h2d, by rw [Language.encodeBoundedFormula_imp, h1e, h2e, ← hce]⟩
        · split_ifs at hin with hlin; obtain ⟨t, ht'⟩ := (ht k _).mp ht1
          obtain ⟨ψ, hψd, hψe⟩ := ih _ hlin hin
          refine ⟨BoundedFormula.bdExLe t ψ, .bdExLe t hψd, ?_⟩
          rw [BoundedFormula.bdExLe_def, Language.encodeBoundedFormula_ex,
            Language.encodeBoundedFormula_inf, leAtomCode_encode, ht', hψe]; exact hce.symm
      · simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, ht] at hc
        obtain ⟨⟨hce, ⟨t, ht'⟩⟩, hrhs⟩ := hc
        split_ifs at hrhs with hlrh; obtain ⟨ψ, hψd, hψe⟩ := ih _ hlrh hrhs
        refine ⟨BoundedFormula.bdAllLe t ψ, .bdAllLe t hψd, ?_⟩
        rw [BoundedFormula.bdAllLe_def, Language.encodeBoundedFormula_all,
          Language.encodeBoundedFormula_imp, leAtomCode_encode, ht', hψe]; exact hce.symm
      · simp at hc
  · rintro ⟨φ, hφ, rfl⟩; induction hφ with
    | falsum => rw [isD0Bool]; simp [Language.encodeBoundedFormula_falsum, Language.falsumCode_def]
    | @of_isAtomic k φ ha =>
      cases ha with
      | equal t₁ t₂ =>
        rw [isD0Bool]; simp [Language.encodeBoundedFormula_bdEqual, Language.equalCode_def, ht]
      | rel R ts =>
        obtain ⟨t₀, t₁, heq⟩ := arithmetic_rel_cast R ts
        change isD0Bool tDec k (Language.encodeBoundedFormula (BoundedFormula.rel R ts)) = true
        rw [heq]
        have henc : Language.encodeBoundedFormula (t₀.le t₁) =
            leAtomCode (Language.encodeTerm t₀) (Language.encodeTerm t₁) := by
          rw [Term.le, Relations.boundedFormula₂, Relations.boundedFormula,
            Language.encodeBoundedFormula_rel, leAtomCode]; congr 1
        have htag : (Language.encodeBoundedFormula (t₀.le t₁)).unpair.1 = 2 := by
          rw [henc, leAtomCode, Language.relCode_def, Nat.unpair_pair]
        rw [isD0Bool, htag]; simp only [Nat.reduceEqDiff, ↓reduceIte, d0LeAtom, henc, leAtomCode,
          Language.relCode_def, Nat.unpair_pair, Denumerable.ofNat_encode,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, decide_true,
          Bool.true_and, Bool.and_eq_true, ht]
        exact ⟨⟨t₀, rfl⟩, ⟨t₁, rfl⟩⟩
    | @imp k φ₁ φ₂ _ _ ih1 ih2 =>
      have h1 := Language.lt_impCode_left (Language.encodeBoundedFormula φ₁)
        (Language.encodeBoundedFormula φ₂)
      have h2 := Language.lt_impCode_right (Language.encodeBoundedFormula φ₁)
        (Language.encodeBoundedFormula φ₂)
      have htag : (Language.encodeBoundedFormula (φ₁.imp φ₂)).unpair.1 = 3 := by
        rw [Language.encodeBoundedFormula_imp, Language.impCode_def, Nat.unpair_pair]
      rw [isD0Bool, htag]; simp only [Nat.reduceEqDiff, ↓reduceIte,
        Language.encodeBoundedFormula_imp, Language.impCode_def, Nat.unpair_pair, decide_true,
        Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inl ⟨by simpa [Language.impCode_def] using ⟨h1, ih1⟩,
        by simpa [Language.impCode_def] using ⟨h2, ih2⟩⟩
    | @bdAllLe k t ψ _ ih =>
      rw [BoundedFormula.bdAllLe_def, Language.encodeBoundedFormula_all,
        Language.encodeBoundedFormula_imp, leAtomCode_encode]
      have hlt : Language.encodeBoundedFormula ψ < bdAllLeCode k (Language.encodeTerm t)
          (Language.encodeBoundedFormula ψ) :=
        (Language.lt_impCode_right _ _).trans (Language.lt_allCode _)
      have htag : (bdAllLeCode k (Language.encodeTerm t)
          (Language.encodeBoundedFormula ψ)).unpair.1 = 4 := by
        rw [bdAllLeCode, Language.allCode_def, Nat.unpair_pair]
      change isD0Bool tDec (k + 1) (Language.encodeBoundedFormula ψ) = true at ih
      change isD0Bool tDec k (bdAllLeCode k (Language.encodeTerm t)
        (Language.encodeBoundedFormula ψ)) = true
      rw [isD0Bool, htag]; simp only [Nat.reduceEqDiff, ↓reduceIte, bdAllLeCode,
        Language.allCode_def, Language.impCode_def, Nat.unpair_pair, extractLeSnd_leAtomCode,
        decide_true, Bool.true_and, Bool.and_eq_true, ht]
      exact ⟨⟨t, rfl⟩, by simpa [bdAllLeCode, Language.allCode_def, Language.impCode_def] using
        ⟨hlt, ih⟩⟩
    | @bdExLe k t ψ _ ih =>
      rw [BoundedFormula.bdExLe_def, Language.encodeBoundedFormula_ex,
        Language.encodeBoundedFormula_inf, leAtomCode_encode]
      have hlt := lt_bdExLeCode k (Language.encodeTerm t) (Language.encodeBoundedFormula ψ)
      have htag : (bdExLeCode k (Language.encodeTerm t)
          (Language.encodeBoundedFormula ψ)).unpair.1 = 3 := by
        simp [bdExLeCode, Language.exCode_def, Language.negCode_def, Language.impCode_def]
      change isD0Bool tDec (k + 1) (Language.encodeBoundedFormula ψ) = true at ih
      change isD0Bool tDec k (bdExLeCode k (Language.encodeTerm t)
        (Language.encodeBoundedFormula ψ)) = true
      rw [isD0Bool, htag]; simp only [Nat.reduceEqDiff, ↓reduceIte, extractExPair_bdExLeCode,
        Nat.unpair_pair, extractLeSnd_leAtomCode, Language.impCode_def, decide_true, Bool.true_and,
        Bool.or_eq_true, Bool.and_eq_true, ht]
      exact Or.inr ⟨⟨t, rfl⟩, by simpa using ⟨hlt, ih⟩⟩

private def indCode (k cφ : ℕ) : ℕ :=
  (Language.allCode^[k]) (Language.impCode (Language.andCode (substAtFormulaCode false k cφ)
    (Language.allCode (Language.impCode cφ (substAtFormulaCode true k cφ)))) (Language.allCode cφ))

private lemma primrec₂_indCode : Primrec₂ indCode := by
  have hBody : Primrec fun p : ℕ × ℕ ↦
      Language.impCode (Language.andCode (substAtFormulaCode false p.1 p.2)
        (Language.allCode (Language.impCode p.2 (substAtFormulaCode true p.1 p.2))))
        (Language.allCode p.2) :=
    Language.primrec₂_impCode.comp (Language.primrec₂_andCode.comp
      ((primrec₂_substAtFormulaCode false).comp Primrec.fst Primrec.snd)
      (Language.primrec_allCode.comp (Language.primrec₂_impCode.comp Primrec.snd
        ((primrec₂_substAtFormulaCode true).comp Primrec.fst Primrec.snd))))
      (Language.primrec_allCode.comp Primrec.snd)
  exact ((Primrec.nat_iterate Primrec.fst hBody
    (Language.primrec_allCode.comp Primrec.snd).to₂).of_eq fun _ ↦ rfl).to₂

private lemma indCode_encode {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    indCode k (Language.encodeBoundedFormula φ) =
      Language.encodeSentence (inductionSentence φ) := by
  have halls : ∀ {m : ℕ} (ψ : Language.arithmetic.BoundedFormula Empty m),
      Language.encodeSentence ψ.alls = (Language.allCode^[m]) (Language.encodeBoundedFormula ψ) :=
    fun {m} ↦ by induction m with | zero => intro _; rfl | succ m ih =>
      intro ψ; change Language.encodeSentence ψ.all.alls = _
      rw [ih ψ.all, Language.encodeBoundedFormula_all, Function.iterate_succ_apply]
  rw [indCode, inductionSentence_def, halls, Language.encodeBoundedFormula_imp,
    Language.encodeBoundedFormula_inf, Language.encodeBoundedFormula_all,
    Language.encodeBoundedFormula_imp, Language.encodeBoundedFormula_all,
    substLastZero_eq_substAtZero, substLastSucc_eq_substAtSucc,
    substAtFormulaCode_encodeBoundedFormula false k 0 φ,
    substAtFormulaCode_encodeBoundedFormula true k 0 φ]; rfl

/-- The $\Delta_0$-induction schema `delta0InductionSchema` is recursively enumerable. -/
theorem delta0InductionSchema_isRE :
    Language.Theory.IsRE (L := Language.arithmetic) delta0InductionSchema := by
  classical
  let tDec : ℕ × ℕ → Bool := fun p ↦ decide (Language.isTermCode Language.arithmetic p.1 p.2)
  have htComp := (Language.computablePred_isTermCode Language.arithmetic).decide
  have hpred : ComputablePred fun p : ℕ × ℕ ↦
      isD0Bool tDec (p.2.unpair.1 + 1) p.2.unpair.2 = true ∧
        indCode p.2.unpair.1 p.2.unpair.2 = p.1 := by
    have hk := Computable.fst.comp (Computable.unpair.comp (Computable.snd (α := ℕ) (β := ℕ)))
    have hc := Computable.snd.comp (Computable.unpair.comp (Computable.snd (α := ℕ) (β := ℕ)))
    have hp1 := (computable_isD0Bool htComp).comp ((Primrec.succ.to_comp.comp hk).pair hc)
    have hp2 := Primrec.eq.decide.to_comp.comp (primrec₂_indCode.to_comp.comp hk hc) Computable.fst
    exact (Computable.computablePred (p := fun p : ℕ × ℕ ↦
        (isD0Bool tDec (p.2.unpair.1 + 1) p.2.unpair.2 &&
          decide (indCode p.2.unpair.1 p.2.unpair.2 = p.1)) = true)
      (Primrec.and.to_comp.comp hp1 hp2)).of_eq fun _ ↦ by simp
  have ht_iff : ∀ k c, tDec (k, c) = true ↔ Language.isTermCode Language.arithmetic k c :=
    fun _ _ ↦ decide_eq_true_iff
  exact (ComputablePred.rePred_exists (p := fun c p ↦
      isD0Bool tDec (p.unpair.1 + 1) p.unpair.2 = true ∧
        indCode p.unpair.1 p.unpair.2 = c) hpred).of_eq fun c ↦ by
    simp only [Language.theoryCodes_iff, mem_delta0InductionSchema_iff]; constructor
    · rintro ⟨p, hd0, rfl⟩
      obtain ⟨φ, hφ_d0, hφ_e⟩ := (isD0Bool_iff ht_iff).mp hd0
      exact ⟨inductionSentence φ, ⟨p.unpair.1, φ, hφ_d0, rfl⟩, by rw [← indCode_encode φ, hφ_e]⟩
    · rintro ⟨_, ⟨k, φ, hφ_d0, rfl⟩, rfl⟩
      exact ⟨Nat.pair k (Language.encodeBoundedFormula φ), by
        rw [Nat.unpair_pair]; exact ⟨(isD0Bool_iff ht_iff).mpr ⟨φ, hφ_d0, rfl⟩,
          indCode_encode φ⟩⟩

/-- `iDelta0Theory` ($\mathrm{I}\Delta_0$) is recursively enumerable. -/
theorem iDelta0Theory_isRE : Language.Theory.IsRE (L := Language.arithmetic) iDelta0Theory :=
  (Language.Theory.IsRE.of_finite paMinusTheory_finite).union delta0InductionSchema_isRE

/-- `iDelta0ExpTheory` ($\mathrm{I}\Delta_0 + \mathsf{Exp}$) is recursively enumerable. -/
theorem iDelta0ExpTheory_isRE :
    Language.Theory.IsRE (L := Language.arithmetic) iDelta0ExpTheory := by
  rw [iDelta0ExpTheory_def, ← Set.singleton_union]
  exact (Language.Theory.IsRE.of_finite (Set.finite_singleton expSentence)).union iDelta0Theory_isRE

end EffectiveRE

section IDelta0Arithmetic

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ iDelta0Theory]

private lemma one_le_of_pos_M {x : M} (hx : 0 < x) : (1 : M) ≤ x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simpa only [zero_add] using Order.add_one_le_iff.mpr hx

private lemma pos_of_ne_zero_M {x : M} (hx : x ≠ 0) : (0 : M) < x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact lt_of_le_of_ne zero_le hx.symm

/-- **$\Delta_0$-Induction Principle** in any compatible model `M ⊨ iDelta0Theory`. -/
theorem realize_delta0_induction {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty (k + 1)}
    (hφ : φ.IsOrderDelta0) (xs : Fin k → M) (h0 : φ.Realize Empty.elim (Fin.snoc xs 0))
    (hstep : ∀ x : M, φ.Realize Empty.elim (Fin.snoc xs x) →
      φ.Realize Empty.elim (Fin.snoc xs (x + 1))) (x : M) :
    φ.Realize Empty.elim (Fin.snoc xs x) := by
  have hind : M ⊨ inductionSentence φ :=
    Theory.realize_sentence_of_mem iDelta0Theory (inductionSentence_mem_iDelta0Theory hφ)
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [realize_inductionSentence, hemp] at hind; exact hind xs ⟨h0, hstep⟩ x

/-- **Euclidean Division in $\mathrm{I}\Delta_0$**: for `0 < b`, there exist unique `q, r : M` with
`r < b` and `a = b * q + r`. -/
theorem existsUnique_divMod_of_models_iDelta0 {a b : M} (hb : 0 < b) :
    ∃! qr : M × M, qr.2 < b ∧ a = b * qr.1 + qr.2 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let φ : Language.arithmetic.BoundedFormula Empty 2 := bdExLe (&1) (bdExLe (&1)
    (Term.lt (L := Language.arithmetic) (&3) (&0) ⊓ (&1 =' (&0 * &2 + &3))))
  have hφ_d0 : φ.IsOrderDelta0 :=
    .bdExLe _ (.bdExLe _ ((isOrderDelta0_term_lt_M _ _).inf (isOrderDelta0_bdEqual_M _ _)))
  have hφ : ∀ x : M, φ.Realize Empty.elim (Fin.snoc ![b] x) ↔
      ∃ q ≤ x, ∃ r ≤ x, r < b ∧ x = b * q + r := fun x ↦ by
    simp only [φ, realize_bdExLe, BoundedFormula.realize_inf, Term.realize_lt,
      BoundedFormula.realize_bdEqual, realize_add, realize_mul, realize_bvar_M, fin_snoc_1,
      fin_snoc_2, fin_snoc_3]; rfl
  obtain ⟨q, _, r, _, hrb, hdiv⟩ := (hφ a).mp <| realize_delta0_induction hφ_d0 ![b]
    ((hφ 0).mpr ⟨0, le_rfl, 0, le_rfl, hb, by simp⟩) (fun x hx ↦ by
      obtain ⟨q, hqx, r, hrx, hrb, hdiv⟩ := (hφ x).mp hx
      rcases lt_or_eq_of_le (Order.add_one_le_iff.mpr hrb) with hlt | heq
      · exact (hφ (x + 1)).mpr ⟨q, hqx.trans le_self_add, r + 1, add_le_add hrx le_rfl,
          hlt, by rw [hdiv, add_assoc]⟩
      · exact (hφ (x + 1)).mpr ⟨q + 1, add_le_add hqx le_rfl, 0, zero_le, hb, by
          rw [hdiv, add_assoc, heq, mul_add, mul_one, add_zero]⟩) a
  have hle_eq : ∀ {q₁ q₂ r₁ r₂ : M}, b * q₁ + r₁ = b * q₂ + r₂ → r₁ < b → q₁ < q₂ → False :=
    fun {q₁ q₂ r₁ r₂} heq hr₁ hlt ↦ not_le_of_gt hr₁ <| le_of_add_le_add_left <| calc
      b * q₁ + b = b * (q₁ + 1) := by ring
      _ ≤ b * q₂ := mul_le_mul_of_nonneg_left (Order.add_one_le_iff.mpr hlt) hb.le
      _ ≤ b * q₁ + r₁ := heq ▸ le_self_add
  refine ⟨(q, r), ⟨hrb, hdiv⟩, fun ⟨q', r'⟩ ⟨hr'b, hdiv'⟩ ↦ ?_⟩
  have hq_eq : q' = q := (lt_trichotomy q' q).elim
    (fun h ↦ (hle_eq (hdiv'.symm.trans hdiv) hr'b h).elim)
    (fun h ↦ h.elim id fun h' ↦ (hle_eq (hdiv.symm.trans hdiv') hrb h').elim)
  subst hq_eq; exact Prod.ext rfl (add_left_cancel (hdiv'.symm.trans hdiv))

/-- Euclidean quotient `divM a b` in a model of `iDelta0Theory` (returning `0` when `b = 0`). -/
noncomputable def divM (a b : M) : M := by
  classical exact if h : 0 < b then (existsUnique_divMod_of_models_iDelta0 (a := a) h).choose.1
    else 0

/-- Euclidean remainder `modM a b` in a model of `iDelta0Theory` (returning `a` when `b = 0`). -/
noncomputable def modM (a b : M) : M := by
  classical exact if h : 0 < b then (existsUnique_divMod_of_models_iDelta0 (a := a) h).choose.2
    else a

theorem divMod_spec {a b : M} (hb : 0 < b) : modM a b < b ∧ a = b * divM a b + modM a b := by
  classical simp only [divM, modM]; split_ifs
  exact (existsUnique_divMod_of_models_iDelta0 (a := a) hb).choose_spec.1

private theorem divMod_eq {a b q r : M} (hr : r < b) (hdiv : a = b * q + r) :
    (divM a b, modM a b) = (q, r) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hb : 0 < b := lt_of_le_of_lt zero_le hr
  exact (existsUnique_divMod_of_models_iDelta0 (a := a) hb).unique (divMod_spec hb) ⟨hr, hdiv⟩

theorem divM_eq {a b q r : M} (hr : r < b) (hdiv : a = b * q + r) : divM a b = q :=
  congrArg Prod.fst (divMod_eq hr hdiv)

theorem modM_eq {a b q r : M} (hr : r < b) (hdiv : a = b * q + r) : modM a b = r :=
  congrArg Prod.snd (divMod_eq hr hdiv)

theorem divM_of_lt {a b : M} (hab : a < b) : divM a b = 0 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact divM_eq hab (by rw [mul_zero, zero_add])

theorem modM_of_lt {a b : M} (hab : a < b) : modM a b = a := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact modM_eq hab (by rw [mul_zero, zero_add])

theorem divM_add_mul {a b k : M} (hb : 0 < b) : divM (a + b * k) b = divM a b + k := by
  obtain ⟨hr, hdiv⟩ := divMod_spec (a := a) hb
  exact divM_eq hr (by rw [mul_add, add_right_comm, ← hdiv])

theorem modM_add_mul {a b k : M} (hb : 0 < b) : modM (a + b * k) b = modM a b := by
  obtain ⟨hr, hdiv⟩ := divMod_spec (a := a) hb
  exact modM_eq hr (by rw [mul_add, add_right_comm, ← hdiv])

/-- Existence of a remainder in `betaRemFormula` for any `c d i : M`. -/
theorem betaRemFormula_exists (c d i : M) :
    ∃ v : M, betaRemFormula.Realize Empty.elim ![c, d, i, v] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨hr, hdiv⟩ := divMod_spec (a := c)
    (add_pos_of_pos_of_nonneg zero_lt_one zero_le : (0 : M) < 1 + (i + 1) * d)
  exact ⟨modM c _, (realize_betaRemFormula_iff_of_paMinus c d i _).mpr
    ⟨hr, divM c _, by rw [mul_comm]; exact hdiv⟩⟩

/-- Uniqueness of the remainder `v` in `betaRemFormula`. -/
theorem betaRemFormula_unique {c d i v₁ v₂ : M}
    (h₁ : betaRemFormula.Realize Empty.elim ![c, d, i, v₁])
    (h₂ : betaRemFormula.Realize Empty.elim ![c, d, i, v₂]) : v₁ = v₂ := by
  obtain ⟨hlt₁, _, hdiv₁⟩ := (realize_betaRemFormula_iff_of_paMinus c d i v₁).mp h₁
  obtain ⟨hlt₂, _, hdiv₂⟩ := (realize_betaRemFormula_iff_of_paMinus c d i v₂).mp h₂
  rw [mul_comm] at hdiv₁ hdiv₂; exact (modM_eq hlt₁ hdiv₁).symm.trans (modM_eq hlt₂ hdiv₂)

/-- Base value of `expGraphFormula`: `expGraphFormula(0, y) ↔ y = 1`. -/
theorem expGraphFormula_zero_iff (y : M) :
    expGraphFormula.Realize Empty.elim ![0, y] ↔ y = 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_expGraphFormula_iff]; refine ⟨fun ⟨c, d, hw⟩ ↦ ?_, fun hy ↦ hy ▸ ?_⟩
  · obtain ⟨h0, _, h0y⟩ := (realize_expWitnessFormula_iff 0 y c d).mp hw
    exact betaRemFormula_unique h0y h0
  · have hbr : betaRemFormula.Realize Empty.elim ![(1 : M), 1, 0, 1] :=
      (realize_betaRemFormula_iff_of_paMinus (1 : M) 1 0 1).mpr ⟨by simp, 0, by simp⟩
    exact ⟨1, 1, (realize_expWitnessFormula_iff (0 : M) 1 1 1).mpr
      ⟨hbr, fun _ hi ↦ absurd hi (not_lt_of_ge zero_le), hbr⟩⟩

/-- Functionality (uniqueness) of `expGraphFormula` in every model of `iDelta0Theory`. -/
theorem expGraphFormula_unique {x y₁ y₂ : M}
    (h₁ : expGraphFormula.Realize Empty.elim ![x, y₁])
    (h₂ : expGraphFormula.Realize Empty.elim ![x, y₂]) : y₁ = y₂ := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨c₁, d₁, hw₁⟩ := (realize_expGraphFormula_iff x y₁).mp h₁
  obtain ⟨c₂, d₂, hw₂⟩ := (realize_expGraphFormula_iff x y₂).mp h₂
  obtain ⟨h0₁, hstep₁, hx₁⟩ := (realize_expWitnessFormula_iff x y₁ c₁ d₁).mp hw₁
  obtain ⟨h0₂, hstep₂, hx₂⟩ := (realize_expWitnessFormula_iff x y₂ c₂ d₂).mp hw₂
  let φ : Language.arithmetic.BoundedFormula Empty 6 :=
    Term.le (L := Language.arithmetic) (&5) (&0) ⟹ bdExLe (&1)
      (betaRemFormula.substBound ![&1, &2, &5, &6] ⊓ betaRemFormula.substBound ![&3, &4, &5, &6])
  have hφ_d0 : φ.IsOrderDelta0 := (isOrderDelta0_term_le_M _ _).imp (.bdExLe _
    ((isOrderDelta0_betaRemFormula.substBound _).inf (isOrderDelta0_betaRemFormula.substBound _)))
  have hφ : ∀ i : M, φ.Realize Empty.elim (Fin.snoc ![x, c₁, d₁, c₂, d₂] i) ↔
      i ≤ x → ∃ u ≤ c₁, betaRemFormula.Realize Empty.elim ![c₁, d₁, i, u] ∧
        betaRemFormula.Realize Empty.elim ![c₂, d₂, i, u] := fun i ↦ by
    simp only [φ, BoundedFormula.realize_imp, Term.realize_le, realize_bdExLe,
      BoundedFormula.realize_inf, realize_subst4_M, realize_bvar_M, fin_snoc_5, fin_snoc_6]
    exact imp_congr_right fun _ ↦ exists_congr fun _ ↦ Iff.rfl
  obtain ⟨u, _, hu₁, hu₂⟩ := (hφ x).mp (realize_delta0_induction hφ_d0 ![x, c₁, d₁, c₂, d₂]
    ((hφ 0).mpr fun _ ↦ by
      obtain ⟨_, _, hdiv, _⟩ := (realize_betaRemFormula_iff c₁ d₁ 0 1).mp h0₁
      exact ⟨1, hdiv.symm ▸ le_add_self, h0₁, h0₂⟩)
    (fun i hi ↦ (hφ (i + 1)).mpr fun hi1 ↦ by
      have hix : i < x := Order.add_one_le_iff.mp hi1
      obtain ⟨u, _, hu₁, hu₂⟩ := (hφ i).mp hi hix.le
      obtain ⟨u₁, _, hb₁, hb₁'⟩ := hstep₁ i hix; obtain ⟨u₂, _, hb₂, hb₂'⟩ := hstep₂ i hix
      rw [betaRemFormula_unique hb₁ hu₁] at hb₁'; rw [betaRemFormula_unique hb₂ hu₂] at hb₂'
      obtain ⟨_, _, hdiv, _⟩ := (realize_betaRemFormula_iff c₁ d₁ (i + 1) (u + u)).mp hb₁'
      exact ⟨u + u, hdiv.symm ▸ le_add_self, hb₁', hb₂'⟩) x) le_rfl
  exact (betaRemFormula_unique hx₁ hu₁).trans (betaRemFormula_unique hu₂ hx₂)

/-- Forward step of `expGraphFormula` in `iDelta0Theory`. -/
theorem expGraphFormula_succ_mp {x y : M}
    (h : expGraphFormula.Realize Empty.elim ![x + 1, y]) :
    ∃ z : M, expGraphFormula.Realize Empty.elim ![x, z] ∧ y = z + z := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨c, d, hw⟩ := (realize_expGraphFormula_iff (x + 1) y).mp h
  obtain ⟨h0, hstep, hxy⟩ := (realize_expWitnessFormula_iff (x + 1) y c d).mp hw
  obtain ⟨u, _, hux, hu2⟩ := hstep x (lt_add_of_pos_right x zero_lt_one)
  refine ⟨u, (realize_expGraphFormula_iff x u).mpr ⟨c, d,
    (realize_expWitnessFormula_iff x u c d).mpr ⟨h0, fun i hi ↦
      hstep i (hi.trans (lt_add_of_pos_right x zero_lt_one)), hux⟩⟩,
    betaRemFormula_unique hxy hu2⟩

end IDelta0Arithmetic

section IDelta0ExpArithmetic

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
  [M ⊨ iDelta0ExpTheory]

/-- In every model of `iDelta0ExpTheory`, `expGraphFormula` is total and functional. -/
theorem existsUnique_expGraphFormula (x : M) :
    ∃! y : M, expGraphFormula.Realize Empty.elim ![x, y] := by
  obtain ⟨y, hy⟩ := realize_expSentence_iff.mp (Theory.realize_sentence_of_mem iDelta0ExpTheory
    expSentence_mem_iDelta0ExpTheory) x
  exact ⟨y, hy, fun _ hy' ↦ expGraphFormula_unique hy' hy⟩

/-- Successor equivalence for `expGraphFormula` in `iDelta0ExpTheory`. -/
theorem expGraphFormula_succ_iff (x y : M) :
    expGraphFormula.Realize Empty.elim ![x + 1, y] ↔
      ∃ z : M, expGraphFormula.Realize Empty.elim ![x, z] ∧ y = z + z := by
  refine ⟨expGraphFormula_succ_mp, fun ⟨z, hz, hy⟩ ↦ ?_⟩
  obtain ⟨y', hy', _⟩ := existsUnique_expGraphFormula (x + 1)
  obtain ⟨z', hz', hy'z⟩ := expGraphFormula_succ_mp hy'
  rw [hy, ← expGraphFormula_unique hz' hz, ← hy'z]; exact hy'

/-- Internal base-2 exponential function `pow2 x` (`2^x`) in any model of `iDelta0ExpTheory`. -/
noncomputable def pow2 (x : M) : M := (existsUnique_expGraphFormula x).choose

theorem pow2_def (x : M) : pow2 x = (existsUnique_expGraphFormula x).choose := rfl

theorem pow2_spec (x : M) : expGraphFormula.Realize Empty.elim ![x, pow2 x] :=
  (existsUnique_expGraphFormula x).choose_spec.1

@[grind =] theorem expGraphFormula_iff_eq_pow2 (x y : M) :
    expGraphFormula.Realize Empty.elim ![x, y] ↔ y = pow2 x :=
  ⟨fun h ↦ expGraphFormula_unique h (pow2_spec x), fun h ↦ h ▸ pow2_spec x⟩

@[simp, grind =] theorem pow2_zero : pow2 (0 : M) = 1 :=
  (expGraphFormula_zero_iff (pow2 (0 : M))).mp (pow2_spec 0)

theorem pow2_succ (x : M) : pow2 (x + 1) = pow2 x + pow2 x := by
  obtain ⟨z, hz, h⟩ := (expGraphFormula_succ_iff x (pow2 (x + 1))).mp (pow2_spec (x + 1))
  rw [(expGraphFormula_iff_eq_pow2 x z).mp hz] at h; exact h

theorem pow2_succ_eq_two_mul (x : M) : pow2 (x + 1) = 2 * pow2 x := by rw [pow2_succ, two_mul]

/-- Any witness `(c, d)` for `expWitnessFormula(x, pow2 x, c, d)` evaluates to `pow2 j` at `j ≤ x`.
-/
theorem betaRem_of_expWitness_le {x c d j : M}
    (hw : expWitnessFormula.Realize Empty.elim ![x, pow2 x, c, d]) (hj : j ≤ x) :
    betaRemFormula.Realize Empty.elim ![c, d, j, pow2 j] := by
  obtain ⟨h0, hstep, _⟩ := (realize_expWitnessFormula_iff x (pow2 x) c d).mp hw
  obtain ⟨v, hv⟩ := betaRemFormula_exists c d j
  have hgj : expGraphFormula.Realize Empty.elim ![j, v] :=
    (realize_expGraphFormula_iff j v).mpr ⟨c, d,
      (realize_expWitnessFormula_iff j v c d).mpr ⟨h0, fun i hi ↦ hstep i (hi.trans_le hj), hv⟩⟩
  rwa [(expGraphFormula_iff_eq_pow2 j v).mp hgj] at hv

/-- Any witness `(c, d)` for `expWitnessFormula(x, pow2 x, c, d)` bounds `pow2 j ≤ c` for
`j ≤ x`. -/
theorem pow2_le_of_expWitness {x c d j : M}
    (hw : expWitnessFormula.Realize Empty.elim ![x, pow2 x, c, d]) (hj : j ≤ x) :
    pow2 j ≤ c ∧ betaRemFormula.Realize Empty.elim ![c, d, j, pow2 j] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hbr := betaRem_of_expWitness_le hw hj
  obtain ⟨_, _, hdiv, _⟩ := (realize_betaRemFormula_iff c d j (pow2 j)).mp hbr
  exact ⟨hdiv.symm ▸ le_add_self, hbr⟩

/-- `x < pow2 x` for every `x : M`. -/
theorem lt_pow2 (x : M) : x < pow2 x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨c, d, hw⟩ := (realize_expGraphFormula_iff x (pow2 x)).mp (pow2_spec x)
  let φ : Language.arithmetic.BoundedFormula Empty 4 :=
    Term.le (L := Language.arithmetic) (&3) (&0) ⟹ bdExLe (&1)
      (Term.lt (L := Language.arithmetic) (&3) (&4) ⊓ betaRemFormula.substBound ![&1, &2, &3, &4])
  have hφ_d0 : φ.IsOrderDelta0 := (isOrderDelta0_term_le_M _ _).imp (.bdExLe _
    ((isOrderDelta0_term_lt_M _ _).inf (isOrderDelta0_betaRemFormula.substBound _)))
  have hφ : ∀ j : M, φ.Realize Empty.elim (Fin.snoc ![x, c, d] j) ↔
      j ≤ x → ∃ u ≤ c, j < u ∧ betaRemFormula.Realize Empty.elim ![c, d, j, u] := fun j ↦ by
    simp only [φ, BoundedFormula.realize_imp, Term.realize_le, realize_bdExLe,
      BoundedFormula.realize_inf, Term.realize_lt, realize_subst4_M, realize_bvar_M,
      fin_snoc_3, fin_snoc_4]; exact imp_congr_right fun _ ↦ exists_congr fun _ ↦ Iff.rfl
  obtain ⟨u, _, hxu, hu_br⟩ := (hφ x).mp (realize_delta0_induction hφ_d0 ![x, c, d]
    ((hφ 0).mpr fun _ ↦ by
      obtain ⟨hc, h0⟩ := pow2_le_of_expWitness hw zero_le; rw [pow2_zero] at hc h0
      exact ⟨1, hc, zero_lt_one, h0⟩)
    (fun j hj ↦ (hφ (j + 1)).mpr fun hj1 ↦ by
      have hjx : j < x := Order.add_one_le_iff.mp hj1
      obtain ⟨u, _, hju, hu_br⟩ := (hφ j).mp hj hjx.le
      obtain ⟨hc', hbr'⟩ := pow2_le_of_expWitness hw hj1
      rw [pow2_succ, ← betaRemFormula_unique hu_br (betaRem_of_expWitness_le hw hjx.le)] at hc' hbr'
      exact ⟨u + u, hc', (Order.add_one_le_iff.mpr hju).trans_lt
        (lt_add_of_pos_right u (zero_le.trans_lt hju)), hbr'⟩) x) le_rfl
  rwa [betaRemFormula_unique hu_br (betaRem_of_expWitness_le hw le_rfl)] at hxu

/-- `0 < pow2 x` for every `x : M`. -/
theorem pow2_pos (x : M) : 0 < pow2 x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact zero_le.trans_lt (lt_pow2 x)

/-- Law of exponents `pow2 (a + b) = pow2 a * pow2 b` in every model of `iDelta0ExpTheory`. -/
theorem pow2_add (a b : M) : pow2 (a + b) = pow2 a * pow2 b := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨c₁, d₁, hw₁⟩ := (realize_expGraphFormula_iff (a + b) (pow2 (a + b))).mp (pow2_spec _)
  obtain ⟨c₂, d₂, hw₂⟩ := (realize_expGraphFormula_iff b (pow2 b)).mp (pow2_spec b)
  let φ : Language.arithmetic.BoundedFormula Empty 8 :=
    Term.le (L := Language.arithmetic) (&7) (&2) ⟹ bdExLe (&5)
      (betaRemFormula.substBound ![&5, &6, &7, &8] ⊓
        betaRemFormula.substBound ![&3, &4, &0 + &7, &1 * &8])
  have hφ_d0 : φ.IsOrderDelta0 := (isOrderDelta0_term_le_M _ _).imp (.bdExLe _
    ((isOrderDelta0_betaRemFormula.substBound _).inf (isOrderDelta0_betaRemFormula.substBound _)))
  let u : Fin 7 → M := ![a, pow2 a, b, c₁, d₁, c₂, d₂]
  have hφ : ∀ j : M, φ.Realize Empty.elim (Fin.snoc u j) ↔
      j ≤ b → ∃ v ≤ c₂, betaRemFormula.Realize Empty.elim ![c₂, d₂, j, v] ∧
        betaRemFormula.Realize Empty.elim ![c₁, d₁, a + j, pow2 a * v] := fun j ↦ by
    simp only [φ, u, BoundedFormula.realize_imp, Term.realize_le, realize_bdExLe,
      BoundedFormula.realize_inf, realize_subst4_M, realize_add, realize_mul, realize_bvar_M]
    exact imp_congr_right fun _ ↦ exists_congr fun _ ↦ Iff.rfl
  obtain ⟨v, _, hv₂, hv₁⟩ := (hφ b).mp (realize_delta0_induction hφ_d0 u
    ((hφ 0).mpr fun _ ↦ by
      obtain ⟨hc, h0₂⟩ := pow2_le_of_expWitness hw₂ zero_le; rw [pow2_zero] at hc h0₂
      exact ⟨1, hc, h0₂, by simpa only [add_zero, mul_one] using
        betaRem_of_expWitness_le hw₁ (le_self_add : a ≤ a + b)⟩)
    (fun j hj ↦ (hφ (j + 1)).mpr fun hj1 ↦ by
      have hjb : j < b := Order.add_one_le_iff.mp hj1
      obtain ⟨v, _, hv₂, hv₁⟩ := (hφ j).mp hj hjb.le
      have hv_eq := betaRemFormula_unique hv₂ (betaRem_of_expWitness_le hw₂ hjb.le)
      obtain ⟨hc₂, hbr₂⟩ := pow2_le_of_expWitness hw₂ hj1
      have hbr₁ := betaRem_of_expWitness_le hw₁ (add_le_add le_rfl hj1)
      have heq₁ := betaRemFormula_unique
        (betaRem_of_expWitness_le hw₁ (add_le_add le_rfl hjb.le)) hv₁
      rw [pow2_succ, ← hv_eq] at hc₂ hbr₂
      rw [← add_assoc, pow2_succ, heq₁, ← mul_add, add_assoc] at hbr₁
      exact ⟨v + v, hc₂, hbr₂, hbr₁⟩) b) le_rfl
  rw [betaRemFormula_unique hv₂ (betaRem_of_expWitness_le hw₂ le_rfl)] at hv₁
  exact betaRemFormula_unique (betaRem_of_expWitness_le hw₁ le_rfl) hv₁

/-- `pow2` is strictly monotone in every model of `iDelta0ExpTheory`. -/
theorem pow2_strictMono : StrictMono (pow2 (M := M)) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  intro a b hab; obtain ⟨d, hd⟩ := exists_add_of_le (Order.add_one_le_iff.mpr hab)
  have hpa : 0 < pow2 a := pow2_pos a
  calc pow2 a = pow2 a * 1 := (mul_one _).symm
    _ ≤ pow2 a * pow2 d := mul_le_mul_of_nonneg_left (one_le_of_pos_M (pow2_pos d)) hpa.le
    _ < pow2 a * pow2 d + pow2 a * pow2 d := lt_add_of_pos_right _ (mul_pos hpa (pow2_pos d))
    _ = pow2 b := by rw [← mul_two, mul_assoc, mul_comm (pow2 d) 2, ← pow2_succ_eq_two_mul,
        ← pow2_add, hd, add_assoc, add_comm 1 d]

theorem pow2_mono : Monotone (pow2 (M := M)) := pow2_strictMono.monotone

/-- `pow2` agrees with `2 ^ n` on standard numerals `(n : M)`. -/
theorem pow2_natCast (n : ℕ) : pow2 (n : M) = ((2 ^ n : ℕ) : M) := by
  induction n with | zero => simp | succ n ih =>
    rw [Nat.cast_succ, pow2_succ, ih, pow_succ', two_mul, Nat.cast_add]

end IDelta0ExpArithmetic

/-- On `ℕ`, `expGraphFormula` defines the exact graph of `2 ^ x`. -/
theorem expGraphFormula_nat_iff (x y : ℕ) :
    expGraphFormula.Realize Empty.elim ![x, y] ↔ y = 2 ^ x := by
  rw [expGraphFormula_iff_eq_pow2, show pow2 x = 2 ^ x from by simpa using pow2_natCast (M := ℕ) x]

end FirstOrder.Arithmetic
