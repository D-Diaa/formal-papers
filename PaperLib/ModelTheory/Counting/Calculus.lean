module

public import PaperLib.ModelTheory.Scott.IsolatingSentence
public import PaperLib.ModelTheory.Scott.SentenceRank
public import TauCeti.ModelTheory.Counting.Vaught
public import TauCeti.ModelTheory.Scott.NatPredicate

import PaperLib.ModelTheory.Scott.Complexity
import TauCeti.ModelTheory.Counting.Scattered.Thin
import TauCeti.ModelTheory.ModelExistence.LowenheimSkolem
import TauCeti.ModelTheory.Scott.DenseLinearOrder

/-!
# Disjunction Calculus, Scott Decomposition, and Exact Countable Model Spectra

Boolean and lattice calculus of `TauCeti.CountableModelClasses` and `TauCeti.countableModelCount`,
downward Löwenheim–Skolem countable reflection over arbitrary relational languages, the
Makkai–Scott countable-disjunction characterization of $\mathcal{L}_{\omega_1\omega}$ sentences
with `countableModelCount φ ≤ ℵ₀`, and exact spectrum realizations across finite, countable,
$\aleph_0$-categorical, and singleton-continuum tiers.

## Main declarations

- `TauCeti.countableModelCount_bot`, `TauCeti.isEmpty_countableModelClasses_iff`,
  `TauCeti.countableModelCount_eq_zero_iff_forall`, `TauCeti.countableModelCount_eq_zero_iff`,
  `TauCeti.countableModelCount_pos_iff`,
  `FirstOrder.Language.exists_countable_model_iff_exists_model`,
  `TauCeti.countableModelCount_pos_iff_exists_model`,
  `TauCeti.countableModelCount_eq_zero_iff_forall_not_realize`,
  `FirstOrder.Language.forall_realize_iff_of_forall_countable`,
  `TauCeti.countableModelClassesCongr`, `TauCeti.countableModelCount_congr`,
  `TauCeti.hasPerfectlyManyCountableModels_congr`, `TauCeti.hasVaughtDichotomy_congr`,
  `TauCeti.hasVaughtCount_congr`.
- `TauCeti.countableModelCount_sup_le`, `TauCeti.lift_countableModelCount_iSup_le`,
  `TauCeti.countableModelCount_iSup_le`, `TauCeti.countableModelCount_iSup_nat_le`,
  `TauCeti.countableModelClassesSupEquiv`, `TauCeti.countableModelCount_sup_of_disjoint`,
  `TauCeti.countableModelCount_inf_not_infiniteSentence`,
  `TauCeti.countableModelCount_eq_inf_infiniteSentence_add`,
  `TauCeti.hasPerfectlyManyCountableModels_iSup_iff`,
  `TauCeti.hasPerfectlyManyCountableModels_sup_iff`, `TauCeti.HasVaughtDichotomy.iSup`,
  `TauCeti.HasVaughtDichotomy.sup`, `TauCeti.HasVaughtCount.iSup`, `TauCeti.HasVaughtCount.sup`.
- `TauCeti.IsScottSentence.countableModelCount_eq_one`, `TauCeti.countableModelCount_scottSentence`,
  `TauCeti.countableModelCount_le_aleph0_tfae`,
  `TauCeti.countableModelCount_le_aleph0_iff_exists_scottSentence_iSup`,
  `TauCeti.countableModelCount_le_aleph0_iff_exists_le_one_iSup`,
  `TauCeti.emptySizeSpectrumSentence`, `TauCeti.countableModelClassesEmptySizeSpectrumEquiv`,
  `TauCeti.countableModelCount_emptySizeSpectrumSentence`,
  `TauCeti.countableModelCount_nonemptyDloSentence`,
  `TauCeti.countableModelCount_randomGraphSentence`, `TauCeti.singletonPredicateSentence`,
  `TauCeti.countableModelCount_singletonPredicateSentence`.
-/

@[expose] public section

universe u v w uι uι'

open FirstOrder FirstOrder.Language Cardinal Set

namespace TauCeti

open RelationalConfiguration

section GeneralRelational

variable {L : Language.{u, v}} [L.IsRelational] {ι : Type uι} {ι' : Type uι'}

/-- `CountableModelClasses φ` is empty iff no countable $\mathcal{L}$-structure in universe `w`
satisfies `φ`. -/
theorem isEmpty_countableModelClasses_iff {φ : L.SentenceInf ι} :
    IsEmpty (CountableModelClasses φ) ↔
      ∀ (M : Type w) [L.Structure M] [Countable M], ¬ φ.Realize M :=
  ⟨fun h _ _ _ hM ↦ h.false (classOf φ hM), fun h ↦ ⟨fun q ↦
    let ⟨M, s, c, hM, _⟩ := classOf_surjective.{u, v, w} (φ := φ) q; @h M s c hM⟩⟩

/-- Universe-polymorphic zero-count criterion: `countableModelCount φ = 0` iff no countable
$\mathcal{L}$-structure in universe `w` satisfies `φ`. -/
theorem countableModelCount_eq_zero_iff_forall {φ : L.SentenceInf ι} :
    countableModelCount φ = 0 ↔ ∀ (M : Type w) [L.Structure M] [Countable M], ¬ φ.Realize M := by
  rw [countableModelCount_def, mk_eq_zero_iff, isEmpty_countableModelClasses_iff.{u, v, w}]

/-- `countableModelCount φ = 0` iff no countable $\mathcal{L}$-structure in `Type` satisfies `φ`. -/
@[simp, grind =]
theorem countableModelCount_eq_zero_iff {φ : L.SentenceInf ι} :
    countableModelCount φ = 0 ↔ ∀ (M : Type) [L.Structure M] [Countable M], ¬ φ.Realize M :=
  countableModelCount_eq_zero_iff_forall.{u, v, 0}

/-- `0 < countableModelCount φ` iff `φ` admits a countable model in universe `w`. -/
theorem countableModelCount_pos_iff {φ : L.SentenceInf ι} :
    0 < countableModelCount φ ↔
      ∃ (M : Type w) (_ : L.Structure M) (_ : Countable M), φ.Realize M := by
  rw [pos_iff_ne_zero, ne_eq, countableModelCount_eq_zero_iff_forall.{u, v, w}]
  exact ⟨fun h ↦ by push Not at h; obtain ⟨M, s, c, hM⟩ := h; exact ⟨M, s, c, hM⟩,
    fun ⟨M, s, c, hM⟩ h0 ↦ @h0 M s c hM⟩

/-- The false sentence `⊥` has zero countable models up to isomorphism. -/
@[simp, grind =]
theorem countableModelCount_bot : countableModelCount (⊥ : L.SentenceInf ι) = 0 := by
  rw [countableModelCount_eq_zero_iff]; intro M _ _; simp

/-- **Downward Löwenheim–Skolem countable reflection over arbitrary relational languages**: an
$\mathcal{L}_{\omega_1\omega}$ sentence `φ` over any relational language has a countable model in
`Type` if and only if it has a model in universe `w`. -/
theorem _root_.FirstOrder.Language.exists_countable_model_iff_exists_model {φ : L.Sentenceω} :
    (∃ (M : Type) (_ : L.Structure M) (_ : Countable M), SentenceInf.Realize φ M) ↔
      ∃ (M : Type w) (_ : L.Structure M), SentenceInf.Realize φ M := by
  refine ⟨fun ⟨M, instS, instC, hM⟩ ↦ ?_, fun ⟨M, instS, hM⟩ ↦ ?_⟩
  · let _ : L.Structure M := instS; have : Countable M := instC
    obtain ⟨N, instSN, _, hN, -⟩ := classOf_surjective.{u, v, w} (classOf φ hM)
    exact ⟨N, instSN, hN⟩
  · let _ : L.Structure M := instS
    have : IsEmpty (Σ n, L.Functions n) := ⟨fun s ↦ isEmptyElim s.2⟩
    obtain ⟨N, -, hN_elem, _⟩ := exists_countable_aElementary_substructure
      (Fragment.ofSentence φ) (Fragment.ofSentence_countable φ) (X := (∅ : Set M))
      Set.countable_empty
    let e : N ≃ Shrink.{0} N := equivShrink.{0} N
    let _ : L.Structure (Shrink.{0} N) := e.inducedStructure
    exact ⟨Shrink.{0} N, inferInstance, Countable.of_equiv N e,
      (StrongHomClass.realize_sentenceInf e.inducedStructureEquiv φ).mp
        ((hN_elem.realize_sentenceInf_iff (Fragment.mem_ofSentence φ)).mp hM)⟩

/-- Over any relational language, `0 < countableModelCount φ` iff `φ : L.Sentenceω` admits a model
in universe `w`. -/
theorem countableModelCount_pos_iff_exists_model {φ : L.Sentenceω} :
    0 < countableModelCount φ ↔ ∃ (M : Type w) (_ : L.Structure M), SentenceInf.Realize φ M := by
  rw [countableModelCount_pos_iff.{u, v, 0},
    FirstOrder.Language.exists_countable_model_iff_exists_model.{u, v, w}]

/-- Over any relational language, `countableModelCount φ = 0` iff `φ : L.Sentenceω` has no model in
universe `w`. -/
theorem countableModelCount_eq_zero_iff_forall_not_realize {φ : L.Sentenceω} :
    countableModelCount φ = 0 ↔ ∀ (M : Type w) [L.Structure M], ¬ SentenceInf.Realize φ M :=
  ⟨fun h M s hM ↦ (countableModelCount_pos_iff_exists_model.{u, v, w}.mpr ⟨M, s, hM⟩).ne' h,
   fun h ↦ by
    by_contra hne
    obtain ⟨M, s, hM⟩ :=
      countableModelCount_pos_iff_exists_model.{u, v, w}.mp (pos_iff_ne_zero.mpr hne)
    exact @h M s hM⟩

/-- Over any relational language, `φ, ψ : L.Sentenceω` hold in the exact same
$\mathcal{L}$-structures in universe `w` iff they hold in the same countable
$\mathcal{L}$-structures in `Type`. -/
theorem _root_.FirstOrder.Language.forall_realize_iff_of_forall_countable {φ ψ : L.Sentenceω} :
    (∀ (M : Type w) [L.Structure M], SentenceInf.Realize φ M ↔ SentenceInf.Realize ψ M) ↔
      ∀ (M : Type) [L.Structure M] [Countable M],
        SentenceInf.Realize φ M ↔ SentenceInf.Realize ψ M := by
  have hiff_w (N : Type w) [L.Structure N] :
      (SentenceInf.Realize φ N ↔ SentenceInf.Realize ψ N) ↔
        ¬ SentenceInf.Realize (φ.iff ψ).not N := by
    simp [SentenceInf.realize_def, FormulaInf.realize_def]
  have hiff_0 (N : Type) [L.Structure N] :
      (SentenceInf.Realize φ N ↔ SentenceInf.Realize ψ N) ↔
        ¬ SentenceInf.Realize (φ.iff ψ).not N := by
    simp [SentenceInf.realize_def, FormulaInf.realize_def]
  refine ⟨fun h M _ _ ↦ (hiff_0 M).mpr ?_, fun h M _ ↦ (hiff_w M).mpr ?_⟩
  · exact countableModelCount_eq_zero_iff.mp
      (countableModelCount_eq_zero_iff_forall_not_realize.{u, v, w}.mpr
        fun N _ ↦ (hiff_w N).mp (h N)) M
  · exact countableModelCount_eq_zero_iff_forall_not_realize.{u, v, w}.mp
      (countableModelCount_eq_zero_iff.mpr fun N _ _ ↦ (hiff_0 N).mp (h N)) M

private theorem modelsOf_eq_of_forall_countable {V : Type} [Countable V]
    {φ : L.SentenceInf ι} {ψ : L.SentenceInf ι'}
    (h : ∀ (M : Type) [L.Structure M] [Countable M], φ.Realize M ↔ ψ.Realize M) :
    modelsOf (V := V) φ = modelsOf (V := V) ψ :=
  Set.ext fun c ↦ mem_modelsOf.trans ((@h V c.toStructure ‹_›).trans mem_modelsOf.symm)

/-- Canonical bijection `CountableModelClasses φ ≃ CountableModelClasses ψ` induced by identity on
configurations whenever `φ` and `ψ` agree on all countable $\mathcal{L}$-structures in `Type`. -/
noncomputable def countableModelClassesCongr {φ : L.SentenceInf ι} {ψ : L.SentenceInf ι'}
    (h : ∀ (M : Type) [L.Structure M] [Countable M], φ.Realize M ↔ ψ.Realize M) :
    CountableModelClasses φ ≃ CountableModelClasses ψ :=
  (Quotient.congr (Equiv.subtypeEquivRight fun c : RelationalConfiguration L ℕ ↦
    mem_modelsOf.trans ((@h ℕ c.toStructure inferInstance).trans mem_modelsOf.symm))
    fun _ _ ↦ Iff.rfl).sumCongr (Equiv.sigmaCongrRight fun n ↦ Quotient.congr
    (Equiv.subtypeEquivRight fun c : RelationalConfiguration L (Fin n) ↦
      mem_modelsOf.trans ((@h (Fin n) c.toStructure inferInstance).trans mem_modelsOf.symm))
    fun _ _ ↦ Iff.rfl)

/-- Explicit tiered definition of `countableModelClassesCongr`. -/
theorem countableModelClassesCongr_def {φ : L.SentenceInf ι} {ψ : L.SentenceInf ι'}
    (h : ∀ (M : Type) [L.Structure M] [Countable M], φ.Realize M ↔ ψ.Realize M) :
    countableModelClassesCongr h =
      (Quotient.congr (Equiv.subtypeEquivRight fun c : RelationalConfiguration L ℕ ↦
        mem_modelsOf.trans ((@h ℕ c.toStructure inferInstance).trans mem_modelsOf.symm))
        fun _ _ ↦ Iff.rfl).sumCongr (Equiv.sigmaCongrRight fun n ↦ Quotient.congr
        (Equiv.subtypeEquivRight fun c : RelationalConfiguration L (Fin n) ↦
          mem_modelsOf.trans ((@h (Fin n) c.toStructure inferInstance).trans mem_modelsOf.symm))
        fun _ _ ↦ Iff.rfl) := rfl

/-- The inverse of `countableModelClassesCongr h` is the congruence for the symmetric
equivalence. -/
@[simp, grind =]
theorem countableModelClassesCongr_symm {φ : L.SentenceInf ι} {ψ : L.SentenceInf ι'}
    (h : ∀ (M : Type) [L.Structure M] [Countable M], φ.Realize M ↔ ψ.Realize M) :
    (countableModelClassesCongr h).symm = countableModelClassesCongr fun M _ _ ↦ (h M).symm := by
  ext (q | ⟨n, q⟩) <;> induction q using Quotient.inductionOn <;> rfl

/-- `countableModelClassesCongr h` commutes with `classOf` across every universe `w`. -/
@[simp, grind =]
theorem countableModelClassesCongr_apply_classOf {φ : L.SentenceInf ι} {ψ : L.SentenceInf ι'}
    (h : ∀ (M : Type) [L.Structure M] [Countable M], φ.Realize M ↔ ψ.Realize M)
    {M : Type w} [L.Structure M] [Countable M] (hM : φ.Realize M) (hM' : ψ.Realize M) :
    countableModelClassesCongr h (classOf φ hM) = classOf ψ hM' := by
  rcases finite_or_infinite M with _ | _
  · rw [classOf_eq_inr hM (Finite.equivFin M), classOf_eq_inr hM' (Finite.equivFin M)]; rfl
  · let e : M ≃ ℕ := nonempty_equiv_of_countable.some
    rw [classOf_eq_inl hM e, classOf_eq_inl hM' e]; rfl

/-- The inverse of `countableModelClassesCongr h` commutes with `classOf` across every universe
`w`. -/
@[grind =]
theorem countableModelClassesCongr_symm_apply_classOf {φ : L.SentenceInf ι} {ψ : L.SentenceInf ι'}
    (h : ∀ (M : Type) [L.Structure M] [Countable M], φ.Realize M ↔ ψ.Realize M)
    {M : Type w} [L.Structure M] [Countable M] (hM' : ψ.Realize M) (hM : φ.Realize M) :
    (countableModelClassesCongr h).symm (classOf ψ hM') = classOf φ hM := by
  rw [countableModelClassesCongr_symm, countableModelClassesCongr_apply_classOf _ hM' hM]

/-- Sentences agreeing on countable $\mathcal{L}$-structures in `Type` have equal counts. -/
theorem countableModelCount_congr {φ : L.SentenceInf ι} {ψ : L.SentenceInf ι'}
    (h : ∀ (M : Type) [L.Structure M] [Countable M], φ.Realize M ↔ ψ.Realize M) :
    countableModelCount φ = countableModelCount ψ := by
  rw [countableModelCount_def, countableModelCount_def]
  exact Cardinal.mk_congr (countableModelClassesCongr h)

/-- Countable equivalence preserves `HasPerfectlyManyCountableModels`. -/
theorem hasPerfectlyManyCountableModels_congr {φ : L.SentenceInf ι} {ψ : L.SentenceInf ι'}
    (h : ∀ (M : Type) [L.Structure M] [Countable M], φ.Realize M ↔ ψ.Realize M) :
    HasPerfectlyManyCountableModels φ ↔ HasPerfectlyManyCountableModels ψ := by
  simp only [hasPerfectlyManyCountableModels_iff, modelsOf_eq_of_forall_countable h]

/-- Countable equivalence preserves `HasVaughtDichotomy`. -/
theorem hasVaughtDichotomy_congr {φ : L.SentenceInf ι} {ψ : L.SentenceInf ι'}
    (h : ∀ (M : Type) [L.Structure M] [Countable M], φ.Realize M ↔ ψ.Realize M) :
    HasVaughtDichotomy φ ↔ HasVaughtDichotomy ψ := by
  rw [hasVaughtDichotomy_iff, hasVaughtDichotomy_iff, countableModelCount_congr h,
    hasPerfectlyManyCountableModels_congr h]

/-- Sentences agreeing on countable $\mathcal{L}$-structures in `Type` agree on `HasVaughtCount`. -/
theorem hasVaughtCount_congr {φ : L.SentenceInf ι} {ψ : L.SentenceInf ι'}
    (h : ∀ (M : Type) [L.Structure M] [Countable M], φ.Realize M ↔ ψ.Realize M) :
    HasVaughtCount φ ↔ HasVaughtCount ψ := by
  rw [hasVaughtCount_iff, hasVaughtCount_iff, countableModelCount_congr h]

private def mapCountableModelClasses {φ : L.SentenceInf ι} {ψ : L.SentenceInf ι'}
    (hℕ : modelsOf (V := ℕ) φ ⊆ modelsOf ψ) (hfin : ∀ n, modelsOf (V := Fin n) φ ⊆ modelsOf ψ) :
    CountableModelClasses φ → CountableModelClasses ψ
  | .inl q => .inl (Quotient.map (Set.inclusion hℕ) (fun _ _ h ↦ h) q)
  | .inr ⟨n, q⟩ => .inr ⟨n, Quotient.map (Set.inclusion (hfin n)) (fun _ _ h ↦ h) q⟩

/-- Binary disjunction subadditivity for `countableModelCount`. -/
theorem countableModelCount_sup_le (φ ψ : L.SentenceInf ι) :
    countableModelCount (φ ⊔ ψ) ≤ countableModelCount φ + countableModelCount ψ := by
  have hsurj : Function.Surjective
      (Sum.elim
        (mapCountableModelClasses (φ := φ) (ψ := φ ⊔ ψ)
          (by rw [modelsOf_sup]; exact subset_union_left)
          (fun n ↦ by rw [modelsOf_sup]; exact subset_union_left))
        (mapCountableModelClasses (φ := ψ) (ψ := φ ⊔ ψ)
          (by rw [modelsOf_sup]; exact subset_union_right)
          (fun n ↦ by rw [modelsOf_sup]; exact subset_union_right))) := by
    rintro (q | ⟨n, q⟩) <;> refine Quotient.inductionOn q fun c ↦ ?_
    · exact (modelsOf_sup (V := ℕ) φ ψ ▸ c.2 : c.1 ∈ modelsOf φ ∪ modelsOf ψ).elim
        (fun hφ ↦ ⟨.inl (.inl ⟦⟨c.1, hφ⟩⟧), rfl⟩) (fun hψ ↦ ⟨.inr (.inl ⟦⟨c.1, hψ⟩⟧), rfl⟩)
    · exact (modelsOf_sup (V := Fin n) φ ψ ▸ c.2 : c.1 ∈ modelsOf φ ∪ modelsOf ψ).elim
        (fun hφ ↦ ⟨.inl (.inr ⟨n, ⟦⟨c.1, hφ⟩⟧⟩), rfl⟩)
        (fun hψ ↦ ⟨.inr (.inr ⟨n, ⟦⟨c.1, hψ⟩⟧⟩), rfl⟩)
  rw [countableModelCount_def, countableModelCount_def, countableModelCount_def]
  simpa only [mk_sum, lift_id] using mk_le_of_surjective hsurj

/-- Universe-polymorphic indexed disjunction subadditivity for `countableModelCount`. -/
theorem lift_countableModelCount_iSup_le (φs : ι → L.SentenceInf ι) :
    lift.{uι} (countableModelCount (BoundedFormulaInf.iSup φs)) ≤
      Cardinal.sum fun j : ι ↦ countableModelCount (φs j) := by
  have hsurj : Function.Surjective
      (fun p : Σ j : ι, CountableModelClasses (φs j) ↦
        mapCountableModelClasses (φ := φs p.1) (ψ := BoundedFormulaInf.iSup φs)
          (by rw [modelsOf_iSup]; exact subset_iUnion (fun i ↦ modelsOf (φs i)) p.1)
          (fun n ↦ by rw [modelsOf_iSup]; exact subset_iUnion (fun i ↦ modelsOf (φs i)) p.1)
          p.2) := by
    rintro (q | ⟨n, q⟩) <;> refine Quotient.inductionOn q fun c ↦ ?_
    · let _ : L.Structure ℕ := c.1.toStructure
      obtain ⟨j, hj⟩ := SentenceInf.realize_iSup.mp (mem_modelsOf.mp c.2)
      exact ⟨⟨j, .inl ⟦⟨c.1, mem_modelsOf.mpr hj⟩⟧⟩, rfl⟩
    · let _ : L.Structure (Fin n) := c.1.toStructure
      obtain ⟨j, hj⟩ := SentenceInf.realize_iSup.mp (mem_modelsOf.mp c.2)
      exact ⟨⟨j, .inr ⟨n, ⟦⟨c.1, mem_modelsOf.mpr hj⟩⟧⟩⟩, rfl⟩
  have hle := lift_mk_le_lift_mk_of_surjective hsurj
  have hrhs : lift.{v, max uι v} #((j : ι) × CountableModelClasses (φs j)) =
      Cardinal.sum fun j : ι ↦ countableModelCount (φs j) := by
    rw [mk_sigma, lift_id']; simp only [countableModelCount_def]
  rw [congrFun lift_umax.{v, uι} _, hrhs] at hle
  simpa only [countableModelCount_def] using hle

/-- Indexed disjunction subadditivity for `countableModelCount` when `ι : Type v`. -/
theorem countableModelCount_iSup_le {ι : Type v} (φs : ι → L.SentenceInf ι) :
    countableModelCount (BoundedFormulaInf.iSup φs) ≤
      Cardinal.sum fun j : ι ↦ countableModelCount (φs j) := by
  simpa only [lift_id] using lift_countableModelCount_iSup_le φs

/-- Countable indexed disjunction subadditivity for $\mathcal{L}_{\omega_1\omega}$ sentences. -/
theorem countableModelCount_iSup_nat_le (φs : ℕ → L.Sentenceω) :
    countableModelCount (BoundedFormulaInf.iSup φs) ≤
      Cardinal.sum fun j : ℕ ↦ countableModelCount (φs j) := by
  simpa only [lift_uzero] using lift_countableModelCount_iSup_le φs

/-- Carrier-level coproduct bijection on isomorphism quotients for disjoint sentences. -/
noncomputable def quotientIsoSetoidOnSupEquiv {V : Type} [Countable V] {φ ψ : L.SentenceInf ι}
    (hdisj : ∀ (M : Type) [L.Structure M] [Countable M], ¬ (φ.Realize M ∧ ψ.Realize M)) :
    Quotient (isoSetoidOn V (φ ⊔ ψ)) ≃
      Quotient (isoSetoidOn V φ) ⊕ Quotient (isoSetoidOn V ψ) := by
  classical
  have hmem_right {c : RelationalConfiguration L V} (hc : c ∈ modelsOf (φ ⊔ ψ))
      (hnot : c ∉ modelsOf φ) : c ∈ modelsOf ψ := (modelsOf_sup (V := V) φ ψ ▸ hc).resolve_left hnot
  have hrel_iff (c d : modelsOf (V := V) (φ ⊔ ψ)) (hcd : isoSetoidOn V (φ ⊔ ψ) c d) :
      c.1 ∈ modelsOf φ ↔ d.1 ∈ modelsOf φ :=
    (isoSetoid_apply.mp hcd).elim fun e ↦ e.mem_modelsOf_iff φ
  refine
    { toFun := Quotient.lift
        (fun c ↦
          if hc : c.1 ∈ modelsOf φ then .inl ⟦⟨c.1, hc⟩⟧ else .inr ⟦⟨c.1, hmem_right c.2 hc⟩⟧)
        fun c d hcd ↦ by
          by_cases hc : c.1 ∈ modelsOf φ
          · simp only [hc, (hrel_iff c d hcd).mp hc, ↓reduceDIte, Sum.inl.injEq]
            exact Quotient.sound hcd
          · have hd : d.1 ∉ modelsOf φ := fun hd ↦ hc ((hrel_iff c d hcd).mpr hd)
            simp only [hc, hd, ↓reduceDIte, Sum.inr.injEq]; exact Quotient.sound hcd
      invFun := Sum.elim
        (Quotient.map (Set.inclusion (by rw [modelsOf_sup]; exact subset_union_left)) fun _ _ h ↦ h)
        (Quotient.map (Set.inclusion (by rw [modelsOf_sup]; exact subset_union_right))
          fun _ _ h ↦ h)
      left_inv := fun q ↦ Quotient.inductionOn q fun c ↦ by
        dsimp only [Quotient.lift_mk]; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with q | q <;> refine Quotient.inductionOn q fun c ↦ ?_
        · exact dite_eq_left c.2
        · exact dite_eq_right fun hφ ↦
            @hdisj V c.1.toStructure ‹_› ⟨mem_modelsOf.mp hφ, mem_modelsOf.mp c.2⟩ }

/-- Canonical coproduct bijection
`CountableModelClasses (φ ⊔ ψ) ≃ CountableModelClasses φ ⊕ CountableModelClasses ψ` when `φ` and
`ψ` admit no common countable model in `Type`. -/
noncomputable def countableModelClassesSupEquiv {φ ψ : L.SentenceInf ι}
    (hdisj : ∀ (M : Type) [L.Structure M] [Countable M], ¬ (φ.Realize M ∧ ψ.Realize M)) :
    CountableModelClasses (φ ⊔ ψ) ≃ CountableModelClasses φ ⊕ CountableModelClasses ψ :=
  ((quotientIsoSetoidOnSupEquiv (V := ℕ) hdisj).sumCongr
    ((Equiv.sigmaCongrRight fun n ↦ quotientIsoSetoidOnSupEquiv (V := Fin n) hdisj).trans
      (Equiv.sigmaSumDistrib _ _))).trans (Equiv.sumSumSumComm _ _ _ _)

/-- The inverse of `countableModelClassesSupEquiv hdisj` maps left classes `classOf φ hM` to
`classOf (φ ⊔ ψ)`. -/
@[simp, grind =]
theorem countableModelClassesSupEquiv_symm_inl_classOf {φ ψ : L.SentenceInf ι}
    (hdisj : ∀ (M : Type) [L.Structure M] [Countable M], ¬ (φ.Realize M ∧ ψ.Realize M))
    {M : Type w} [L.Structure M] [Countable M] (hM : φ.Realize M) :
    (countableModelClassesSupEquiv hdisj).symm (.inl (classOf φ hM)) =
      classOf (φ ⊔ ψ) (SentenceInf.realize_sup.mpr (.inl hM)) := by
  rcases finite_or_infinite M with _ | _
  · rw [classOf_eq_inr hM (Finite.equivFin M), classOf_eq_inr _ (Finite.equivFin M)]; rfl
  · let e : M ≃ ℕ := nonempty_equiv_of_countable.some
    rw [classOf_eq_inl hM e, classOf_eq_inl _ e]; rfl

/-- The inverse of `countableModelClassesSupEquiv hdisj` maps right classes `classOf ψ hM` to
`classOf (φ ⊔ ψ)`. -/
@[simp, grind =]
theorem countableModelClassesSupEquiv_symm_inr_classOf {φ ψ : L.SentenceInf ι}
    (hdisj : ∀ (M : Type) [L.Structure M] [Countable M], ¬ (φ.Realize M ∧ ψ.Realize M))
    {M : Type w} [L.Structure M] [Countable M] (hM : ψ.Realize M) :
    (countableModelClassesSupEquiv hdisj).symm (.inr (classOf ψ hM)) =
      classOf (φ ⊔ ψ) (SentenceInf.realize_sup.mpr (.inr hM)) := by
  rcases finite_or_infinite M with _ | _
  · rw [classOf_eq_inr hM (Finite.equivFin M), classOf_eq_inr _ (Finite.equivFin M)]; rfl
  · let e : M ≃ ℕ := nonempty_equiv_of_countable.some
    rw [classOf_eq_inl hM e, classOf_eq_inl _ e]; rfl

/-- `countableModelClassesSupEquiv hdisj` sends the disjunction class of a model of `φ` into the
left summand `.inl (classOf φ hM)`. -/
@[simp, grind =]
theorem countableModelClassesSupEquiv_apply_classOf_left {φ ψ : L.SentenceInf ι}
    (hdisj : ∀ (M : Type) [L.Structure M] [Countable M], ¬ (φ.Realize M ∧ ψ.Realize M))
    {M : Type w} [L.Structure M] [Countable M] (hM : φ.Realize M) :
    countableModelClassesSupEquiv hdisj (classOf (φ ⊔ ψ) (SentenceInf.realize_sup.mpr (.inl hM))) =
      .inl (classOf φ hM) := by
  rw [← countableModelClassesSupEquiv_symm_inl_classOf hdisj hM, Equiv.apply_symm_apply]

/-- `countableModelClassesSupEquiv hdisj` sends the disjunction class of a model of `ψ` into the
right summand `.inr (classOf ψ hM)`. -/
@[simp, grind =]
theorem countableModelClassesSupEquiv_apply_classOf_right {φ ψ : L.SentenceInf ι}
    (hdisj : ∀ (M : Type) [L.Structure M] [Countable M], ¬ (φ.Realize M ∧ ψ.Realize M))
    {M : Type w} [L.Structure M] [Countable M] (hM : ψ.Realize M) :
    countableModelClassesSupEquiv hdisj (classOf (φ ⊔ ψ) (SentenceInf.realize_sup.mpr (.inr hM))) =
      .inr (classOf ψ hM) := by
  rw [← countableModelClassesSupEquiv_symm_inr_classOf hdisj hM, Equiv.apply_symm_apply]

/-- **Disjoint additivity of `countableModelCount`**: if `φ` and `ψ` share no countable model in
`Type`, then `countableModelCount (φ ⊔ ψ) = countableModelCount φ + countableModelCount ψ`. -/
theorem countableModelCount_sup_of_disjoint {φ ψ : L.SentenceInf ι}
    (hdisj : ∀ (M : Type) [L.Structure M] [Countable M], ¬ (φ.Realize M ∧ ψ.Realize M)) :
    countableModelCount (φ ⊔ ψ) = countableModelCount φ + countableModelCount ψ := by
  rw [countableModelCount_def, countableModelCount_def, countableModelCount_def,
    Cardinal.mk_congr (countableModelClassesSupEquiv hdisj), mk_sum, lift_id, lift_id]

/-- Conjoining `L.infiniteSentence.not` removes the countably infinite tier `ℕ` and counts the
finite-carrier isomorphism classes summed across all `Fin n`. -/
@[simp, grind =]
theorem countableModelCount_inf_not_infiniteSentence (φ : L.Sentenceω) :
    countableModelCount (φ ⊓ L.infiniteSentence.not) =
      Cardinal.sum fun n : ℕ ↦ #(Quotient (isoSetoidOn (Fin n) φ)) := by
  have : IsEmpty (modelsOf (V := ℕ) (φ ⊓ L.infiniteSentence.not)) :=
    ⟨fun c ↦ by have hc := c.2; simp at hc⟩
  rw [countableModelCount_eq_add_sum, mk_eq_zero _, zero_add]
  refine congrArg Cardinal.sum (funext fun n ↦ Cardinal.mk_congr ?_)
  exact Quotient.congr (Equiv.subtypeEquivRight fun _ ↦ by simp) fun _ _ ↦ Iff.rfl

/-- **Canonical infinite–finite decomposition of `countableModelCount`**: `countableModelCount φ`
equals `countableModelCount (φ ⊓ L.infiniteSentence)` plus
`countableModelCount (φ ⊓ L.infiniteSentence.not)`. -/
theorem countableModelCount_eq_inf_infiniteSentence_add (φ : L.Sentenceω) :
    countableModelCount φ =
      countableModelCount (φ ⊓ L.infiniteSentence) +
        countableModelCount (φ ⊓ L.infiniteSentence.not) :=
  (countableModelCount_congr fun M _ _ ↦ by
    simp only [SentenceInf.realize_sup, SentenceInf.realize_inf, SentenceInf.realize_not]
    by_cases hinf : SentenceInf.Realize L.infiniteSentence M <;> tauto).trans
    (countableModelCount_sup_of_disjoint fun M _ _ ⟨h1, h2⟩ ↦
      (SentenceInf.realize_not.mp (SentenceInf.realize_inf.mp h2).2)
        (SentenceInf.realize_inf.mp h1).2)

/-- For any countable $\mathcal{L}$-structure `M` and Scott sentence `σ` of `M`,
`CountableModelClasses σ` has `classOf σ hσ.realize_self` as its unique element. -/
theorem IsScottSentence.existsUnique_countableModelClasses {M : Type w} [L.Structure M]
    [Countable M] {σ : L.Sentenceω} (hσ : TauCeti.IsScottSentence (L := L) M σ) :
    ∃! q : CountableModelClasses σ, q = classOf σ hσ.realize_self ∧
      ∀ r : CountableModelClasses σ, r = q := by
  have hall : ∀ r : CountableModelClasses σ, r = classOf σ hσ.realize_self := fun r ↦ by
    obtain ⟨N, instS, instC, hN, rfl⟩ := classOf_surjective.{u, v, 0} r
    let _ : L.Structure N := instS; have : Countable N := instC
    obtain ⟨e⟩ := hσ.realize_iff.mp hN
    exact (classOf_eq_classOf_iff hN hσ.realize_self).mpr ⟨e.symm⟩
  exact ⟨classOf σ hσ.realize_self, ⟨rfl, hall⟩, fun _ hq ↦ hq.1⟩

/-- Every Scott sentence `σ` of a countable $\mathcal{L}$-structure `M` in any universe `w` has
`countableModelCount σ = 1`. -/
theorem IsScottSentence.countableModelCount_eq_one {M : Type w} [L.Structure M] [Countable M]
    {σ : L.Sentenceω} (hσ : TauCeti.IsScottSentence (L := L) M σ) :
    countableModelCount σ = 1 := by
  have : Nonempty (CountableModelClasses σ) := ⟨classOf σ hσ.realize_self⟩
  obtain ⟨_, ⟨-, hall⟩, -⟩ := hσ.existsUnique_countableModelClasses
  have : Subsingleton (CountableModelClasses σ) := ⟨fun p q ↦ (hall p).trans (hall q).symm⟩
  rw [countableModelCount_def]; exact mk_eq_one _

/-- Over a relational language with countably many relation symbols in total, `scottSentence M` of
any countable structure `M` has `countableModelCount = 1`. -/
@[simp, grind =]
theorem countableModelCount_scottSentence [Countable (Σ n, L.Relations n)]
    (M : Type w) [L.Structure M] [Countable M] :
    countableModelCount (scottSentence (L := L) M) = 1 :=
  (TauCeti.isScottSentence_scottSentence (L := L) (M := M)).countableModelCount_eq_one

/-- **Makkai–Scott countable-disjunction characterization (`List.TFAE`)**: over a relational
language with countably many relation symbols in total, `countableModelCount φ ≤ ℵ₀` iff `φ` is
equivalent across all structures in universe `w` to a countable disjunction of `⊥` and canonical
Scott sentences of countable models of `φ`, iff `φ` agrees on countable structures in `Type` with a
countable disjunction of sentences each having `countableModelCount ≤ 1`. -/
theorem countableModelCount_le_aleph0_tfae [Countable (Σ n, L.Relations n)] (φ : L.Sentenceω) :
    List.TFAE
      [ countableModelCount φ ≤ ℵ₀,
        ∃ σ : ℕ → L.Sentenceω,
          (∀ k, σ k = ⊥ ∨ ∃ (M : Type) (_ : L.Structure M) (_ : Countable M),
            SentenceInf.Realize φ M ∧ σ k = scottSentence (L := L) M) ∧
          ∀ (N : Type w) [L.Structure N],
            SentenceInf.Realize φ N ↔ SentenceInf.Realize (BoundedFormulaInf.iSup σ) N,
        ∃ σ : ℕ → L.Sentenceω,
          (∀ k, countableModelCount (σ k) ≤ 1) ∧
          ∀ (N : Type) [L.Structure N] [Countable N],
            SentenceInf.Realize φ N ↔ SentenceInf.Realize (BoundedFormulaInf.iSup σ) N ] := by
  tfae_have 1 → 2 := by
    intro hle; rw [countableModelCount_def] at hle
    have : Countable (CountableModelClasses φ) := mk_le_aleph0_iff.mp hle
    by_cases hemp : IsEmpty (CountableModelClasses φ)
    · refine ⟨fun _ ↦ ⊥, fun _ ↦ .inl rfl,
        (FirstOrder.Language.forall_realize_iff_of_forall_countable.{u, v, w}).mpr fun N _ _ ↦ ?_⟩
      simp [(isEmpty_countableModelClasses_iff.{u, v, 0}.mp hemp) N]
    · rw [not_isEmpty_iff] at hemp
      obtain ⟨e, he⟩ := exists_surjective_nat (CountableModelClasses φ)
      choose M instS instC hM hclass using fun k : ℕ ↦ classOf_surjective.{u, v, 0} (e k)
      refine ⟨fun k ↦
        let _ : L.Structure (M k) := instS k; have : Countable (M k) := instC k
        scottSentence (L := L) (M k),
        fun k ↦ .inr ⟨M k, instS k, instC k, hM k, rfl⟩,
        (FirstOrder.Language.forall_realize_iff_of_forall_countable.{u, v, w}).mpr fun N _ _ ↦ ?_⟩
      rw [SentenceInf.realize_iSup]
      refine ⟨fun hN ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · obtain ⟨k, hk⟩ := he (classOf φ hN)
        let _ : L.Structure (M k) := instS k; have : Countable (M k) := instC k
        obtain ⟨iso⟩ := (classOf_eq_classOf_iff (hM k) hN).mp ((hclass k).trans hk)
        exact ⟨k, (TauCeti.isScottSentence_scottSentence (L := L) (M := M k)).realize_iff.mpr ⟨iso⟩⟩
      · let _ : L.Structure (M k) := instS k; have : Countable (M k) := instC k
        obtain ⟨iso⟩ :=
          (TauCeti.isScottSentence_scottSentence (L := L) (M := M k)).realize_iff.mp hk
        exact (StrongHomClass.realize_sentenceInf iso φ).mp (hM k)
  tfae_have 2 → 3 := by
    rintro ⟨σ, hσ, heq⟩
    refine ⟨σ, fun k ↦ ?_,
      (FirstOrder.Language.forall_realize_iff_of_forall_countable.{u, v, w}).mp heq⟩
    rcases hσ k with hbot | ⟨M, instS, instC, -, hscott⟩
    · rw [hbot]; simp
    · let _ : L.Structure M := instS; have : Countable M := instC; rw [hscott]; simp
  tfae_have 3 → 1 := by
    rintro ⟨σ, hσ, heq⟩; rw [countableModelCount_congr heq]
    exact (countableModelCount_iSup_nat_le σ).trans ((sum_le_sum _ (fun _ ↦ 1) hσ).trans (by simp))
  tfae_finish

/-- Equivalence between `countableModelCount φ ≤ ℵ₀` and all-universe Scott disjunction. -/
theorem countableModelCount_le_aleph0_iff_exists_scottSentence_iSup
    [Countable (Σ n, L.Relations n)] {φ : L.Sentenceω} :
    countableModelCount φ ≤ ℵ₀ ↔
      ∃ σ : ℕ → L.Sentenceω,
        (∀ k, σ k = ⊥ ∨ ∃ (M : Type) (_ : L.Structure M) (_ : Countable M),
          SentenceInf.Realize φ M ∧ σ k = scottSentence (L := L) M) ∧
        ∀ (N : Type w) [L.Structure N],
          SentenceInf.Realize φ N ↔ SentenceInf.Realize (BoundedFormulaInf.iSup σ) N :=
  (countableModelCount_le_aleph0_tfae.{u, v, w} φ).out 1 2

/-- Equivalence between `countableModelCount φ ≤ ℵ₀` and countable-model disjunction of `≤ 1`-count
sentences. -/
theorem countableModelCount_le_aleph0_iff_exists_le_one_iSup
    [Countable (Σ n, L.Relations n)] {φ : L.Sentenceω} :
    countableModelCount φ ≤ ℵ₀ ↔
      ∃ σ : ℕ → L.Sentenceω,
        (∀ k, countableModelCount (σ k) ≤ 1) ∧
        ∀ (N : Type) [L.Structure N] [Countable N],
          SentenceInf.Realize φ N ↔ SentenceInf.Realize (BoundedFormulaInf.iSup σ) N :=
  (countableModelCount_le_aleph0_tfae.{u, v, 0} φ).out 1 3

end GeneralRelational

section DisjunctionDichotomies

variable {L : Language.{u, v}} [L.IsRelational] {ι : Type uι} [Countable ι]

private theorem bfScattered_iUnion {K : ι → Set (RelationalConfiguration L ℕ)}
    (hK : ∀ j, BFScattered (K j)) : BFScattered (⋃ j, K j) :=
  bfScattered_iff_countable_image.mpr fun α hα ↦ by
    rw [image_iUnion]; exact countable_iUnion fun j ↦ bfScattered_iff_countable_image.mp (hK j) α hα

private theorem countableModelCount_iSup_le_aleph0_of_forall {φs : ι → L.SentenceInf ι}
    (h : ∀ j, countableModelCount (φs j) ≤ ℵ₀) :
    countableModelCount (BoundedFormulaInf.iSup φs) ≤ ℵ₀ := by
  rw [← lift_le_aleph0.{v, uι}]
  refine (lift_countableModelCount_iSup_le φs).trans ((sum_le_sum _ (fun _ ↦ ℵ₀) h).trans ?_)
  rw [sum_const, lift_aleph0]
  exact (mul_le_mul' (lift_le_aleph0.mpr mk_le_aleph0) le_rfl).trans_eq aleph0_mul_aleph0

variable [∀ n, Countable (L.Relations n)]

private theorem isThinOn_of_countable_image_fin (n : ℕ)
    {K : Set (RelationalConfiguration L (Fin n))}
    (hK : (Quotient.mk (isoSetoid L (Fin n)) '' K).Countable) :
    (isoSetoid L (Fin n)).IsThinOn K := by
  rw [Setoid.isThinOn_iff_not_hasCantorAntichainOn]
  intro hcantor
  have : Countable (Quotient ((isoSetoid L (Fin n)).comap (Subtype.val : K → _))) :=
    Setoid.countable_quotient_comap_val_iff.mpr hK
  exact aleph0_lt_continuum.not_ge (hcantor.continuum_le_mk_quotient_comap.trans mk_le_aleph0)

/-- Over countable `ι` and arity-wise countable relations, `BoundedFormulaInf.iSup φs` has perfectly
many countable models iff some disjunct `φs j` does. -/
@[simp, grind =]
theorem hasPerfectlyManyCountableModels_iSup_iff {φs : ι → L.SentenceInf ι} :
    HasPerfectlyManyCountableModels (BoundedFormulaInf.iSup φs) ↔
      ∃ j, HasPerfectlyManyCountableModels (φs j) := by
  refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · by_contra hnone; push Not at hnone
    have hthinℕ : IsThinOnNatModels (BoundedFormulaInf.iSup φs) := by
      rw [isThinOnNatModels_iff_isThinOn, modelsOf_iSup]
      exact (bfScattered_iUnion fun j ↦
        (IsThinOnNatModels.of_not_hasPerfectlyManyCountableModels
          (hnone j)).bfScattered_modelsOf).isThinOn
    refine (not_hasPerfectlyManyCountableModels_iff.mpr ⟨hthinℕ, fun n ↦ ?_⟩) h
    rw [modelsOf_iSup]
    exact isThinOn_of_countable_image_fin n (by
      rw [image_iUnion]
      exact countable_iUnion fun j ↦ Setoid.countable_quotient_comap_val_iff.mp
        (countable_quotient_isoSetoidOn_fin_of_not_hasPerfectlyManyCountableModels (hnone j) n))
  · rw [hasPerfectlyManyCountableModels_iff] at hj ⊢
    exact hj.imp
      (fun h ↦ h.mono (by rw [modelsOf_iSup]; exact subset_iUnion (fun i ↦ modelsOf (φs i)) j))
      fun ⟨n, h⟩ ↦
        ⟨n, h.mono (by rw [modelsOf_iSup]; exact subset_iUnion (fun i ↦ modelsOf (φs i)) j)⟩

/-- Over countable `ι` and arity-wise countable relations, `φ ⊔ ψ` has perfectly many countable
models iff `φ` or `ψ` does. -/
@[simp, grind =]
theorem hasPerfectlyManyCountableModels_sup_iff {φ ψ : L.SentenceInf ι} :
    HasPerfectlyManyCountableModels (φ ⊔ ψ) ↔
      HasPerfectlyManyCountableModels φ ∨ HasPerfectlyManyCountableModels ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnone; rw [not_or] at hnone
    have hscatℕ : BFScattered (modelsOf (V := ℕ) (φ ⊔ ψ)) :=
      bfScattered_iff_countable_image.mpr fun α hα ↦ by
        rw [modelsOf_sup, image_union]
        exact (bfScattered_iff_countable_image.mp
          (IsThinOnNatModels.of_not_hasPerfectlyManyCountableModels hnone.1).bfScattered_modelsOf
          α hα).union
          (bfScattered_iff_countable_image.mp
            (IsThinOnNatModels.of_not_hasPerfectlyManyCountableModels hnone.2).bfScattered_modelsOf
            α hα)
    refine (not_hasPerfectlyManyCountableModels_iff.mpr
      ⟨isThinOnNatModels_iff_isThinOn.mpr hscatℕ.isThinOn, fun n ↦ ?_⟩) h
    rw [modelsOf_sup]
    exact isThinOn_of_countable_image_fin n (by
      rw [image_union]
      exact (Setoid.countable_quotient_comap_val_iff.mp
        (countable_quotient_isoSetoidOn_fin_of_not_hasPerfectlyManyCountableModels hnone.1 n)).union
        (Setoid.countable_quotient_comap_val_iff.mp
          (countable_quotient_isoSetoidOn_fin_of_not_hasPerfectlyManyCountableModels hnone.2 n)))
  · rcases h with hφ | hψ
    · rw [hasPerfectlyManyCountableModels_iff] at hφ ⊢
      exact hφ.imp (fun h ↦ h.mono (by rw [modelsOf_sup]; exact subset_union_left))
        fun ⟨n, h⟩ ↦ ⟨n, h.mono (by rw [modelsOf_sup]; exact subset_union_left)⟩
    · rw [hasPerfectlyManyCountableModels_iff] at hψ ⊢
      exact hψ.imp (fun h ↦ h.mono (by rw [modelsOf_sup]; exact subset_union_right))
        fun ⟨n, h⟩ ↦ ⟨n, h.mono (by rw [modelsOf_sup]; exact subset_union_right)⟩

/-- Closure of `HasVaughtDichotomy` under countable indexed disjunctions. -/
theorem HasVaughtDichotomy.iSup {φs : ι → L.SentenceInf ι}
    (h : ∀ j, HasVaughtDichotomy (φs j)) : HasVaughtDichotomy (BoundedFormulaInf.iSup φs) := by
  by_cases hp : ∃ j, HasPerfectlyManyCountableModels (φs j)
  · exact hasVaughtDichotomy_iff.mpr (.inr (hasPerfectlyManyCountableModels_iSup_iff.mpr hp))
  · push Not at hp
    exact hasVaughtDichotomy_iff.mpr (.inl (countableModelCount_iSup_le_aleph0_of_forall
      fun j ↦ (hasVaughtDichotomy_iff.mp (h j)).resolve_right (hp j)))

/-- Closure of `HasVaughtDichotomy` under binary disjunction. -/
theorem HasVaughtDichotomy.sup {φ ψ : L.SentenceInf ι}
    (hφ : HasVaughtDichotomy φ) (hψ : HasVaughtDichotomy ψ) : HasVaughtDichotomy (φ ⊔ ψ) := by
  rcases hasVaughtDichotomy_iff.mp hφ with hcφ | hpφ
  · rcases hasVaughtDichotomy_iff.mp hψ with hcψ | hpψ
    · exact hasVaughtDichotomy_iff.mpr (.inl ((countableModelCount_sup_le φ ψ).trans
        ((add_le_add hcφ hcψ).trans_eq aleph0_add_aleph0)))
    · exact hasVaughtDichotomy_iff.mpr
        (.inr (hasPerfectlyManyCountableModels_sup_iff.mpr (.inr hpψ)))
  · exact hasVaughtDichotomy_iff.mpr (.inr (hasPerfectlyManyCountableModels_sup_iff.mpr (.inl hpφ)))

/-- Closure of `HasVaughtCount` under countable indexed disjunctions. -/
theorem HasVaughtCount.iSup {φs : ι → L.SentenceInf ι}
    (h : ∀ j, HasVaughtCount (φs j)) : HasVaughtCount (BoundedFormulaInf.iSup φs) := by
  by_cases hc : ∃ j, countableModelCount (φs j) = 𝔠
  · obtain ⟨j, hj⟩ := hc
    exact hasVaughtCount_iff.mpr (.inr ((countableModelCount_le_continuum _).antisymm
      (hj ▸ countableModelCount_le_of_subset
        (by rw [modelsOf_iSup]; exact subset_iUnion (fun i ↦ modelsOf (φs i)) j)
        fun _ ↦ by rw [modelsOf_iSup]; exact subset_iUnion (fun i ↦ modelsOf (φs i)) j)))
  · push Not at hc
    exact hasVaughtCount_iff.mpr (.inl (countableModelCount_iSup_le_aleph0_of_forall
      fun j ↦ (hasVaughtCount_iff.mp (h j)).resolve_right (hc j)))

end DisjunctionDichotomies

section BinaryVaughtCount

variable {L : Language.{u, v}} [L.IsRelational] {ι : Type uι} [∀ n, Countable (L.Relations n)]

/-- Closure of `HasVaughtCount` under binary disjunction. -/
theorem HasVaughtCount.sup {φ ψ : L.SentenceInf ι}
    (hφ : HasVaughtCount φ) (hψ : HasVaughtCount ψ) : HasVaughtCount (φ ⊔ ψ) := by
  rcases hasVaughtCount_iff.mp hφ with hcφ | hcontφ
  · rcases hasVaughtCount_iff.mp hψ with hcψ | hcontψ
    · exact hasVaughtCount_iff.mpr (.inl ((countableModelCount_sup_le φ ψ).trans
        ((add_le_add hcφ hcψ).trans_eq aleph0_add_aleph0)))
    · exact hasVaughtCount_iff.mpr (.inr ((countableModelCount_le_continuum _).antisymm
        (hcontψ ▸ countableModelCount_le_of_subset (by rw [modelsOf_sup]; exact subset_union_right)
          fun _ ↦ by rw [modelsOf_sup]; exact subset_union_right)))
  · exact hasVaughtCount_iff.mpr (.inr ((countableModelCount_le_continuum _).antisymm
      (hcontφ ▸ countableModelCount_le_of_subset (by rw [modelsOf_sup]; exact subset_union_left)
        fun _ ↦ by rw [modelsOf_sup]; exact subset_union_left)))

end BinaryVaughtCount

/-- For `S : Set ℕ`, the $(\mathcal{L}_\emptyset)_{\omega_1\omega}$ sentence taking the countable
disjunction over `m : ℕ` of `(characteristicSentence (Fin m)).toOmega` when `m ∈ S` and `⊥` when
`m ∉ S`. -/
noncomputable def emptySizeSpectrumSentence (S : Set ℕ) : Language.empty.Sentenceω :=
  BoundedFormulaInf.iSup fun m : ℕ ↦
    @ite _ (m ∈ S) (Classical.propDecidable (m ∈ S))
      (let _ : Language.empty.Structure (Fin m) := Language.emptyStructure
       (characteristicSentence (L := Language.empty) (Fin m)).toOmega) ⊥

/-- Explicit indexed-disjunction definition of `emptySizeSpectrumSentence`. -/
theorem emptySizeSpectrumSentence_def (S : Set ℕ) :
    emptySizeSpectrumSentence S =
      BoundedFormulaInf.iSup fun m : ℕ ↦
        @ite _ (m ∈ S) (Classical.propDecidable (m ∈ S))
          (let _ : Language.empty.Structure (Fin m) := Language.emptyStructure
           (characteristicSentence (L := Language.empty) (Fin m)).toOmega) ⊥ :=
  rfl

/-- A pure-set structure `M` in any universe `w` satisfies `emptySizeSpectrumSentence S` iff `M` is
finite and `Nat.card M ∈ S`. -/
@[simp, grind =]
theorem realize_emptySizeSpectrumSentence_iff {S : Set ℕ} {M : Type w}
    [Language.empty.Structure M] :
    SentenceInf.Realize (emptySizeSpectrumSentence S) M ↔ Finite M ∧ Nat.card M ∈ S := by
  rw [emptySizeSpectrumSentence_def, SentenceInf.realize_iSup]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨hfin, hcard⟩ ↦ ⟨Nat.card M, ?_⟩⟩
  · by_cases hmS : m ∈ S
    · rw [ite_eq_left hmS, Sentence.realize_toInf] at hm
      let _ : Language.empty.Structure (Fin m) := Language.emptyStructure
      obtain ⟨e⟩ := (realize_characteristicSentence_iff (L := Language.empty) (Fin m)).mp hm
      exact ⟨Finite.of_equiv (Fin m) e.toEquiv,
        ((Nat.card_congr e.toEquiv.symm).trans (Nat.card_fin m)) ▸ hmS⟩
    · rw [ite_eq_right hmS] at hm; exact absurd hm SentenceInf.realize_bot.mp
  · rw [ite_eq_left hcard, Sentence.realize_toInf]
    let _ : Language.empty.Structure (Fin (Nat.card M)) := Language.emptyStructure
    rw [realize_characteristicSentence_iff (L := Language.empty) (Fin (Nat.card M)),
      Language.empty.nonempty_equiv_iff]
    exact Cardinal.lift_mk_eq'.mpr ⟨(Finite.equivFin M).symm⟩

/-- Explicit bijection `CountableModelClasses (emptySizeSpectrumSentence S) ≃ S` sending each
finite pure-set isomorphism class on `Fin m` to `⟨m, _⟩ : S`. -/
noncomputable def countableModelClassesEmptySizeSpectrumEquiv (S : Set ℕ) :
    CountableModelClasses (emptySizeSpectrumSentence S) ≃ S :=
  have hnat (c : modelsOf (V := ℕ) (emptySizeSpectrumSentence S)) : False :=
    @not_finite ℕ _ ((@realize_emptySizeSpectrumSentence_iff S ℕ c.1.toStructure).mp
      (mem_modelsOf.mp c.2)).1
  { toFun
      | .inl q => Quotient.lift (fun c ↦ (hnat c).elim) (fun c _ _ ↦ (hnat c).elim) q
      | .inr ⟨m, q⟩ => ⟨m, Quotient.lift (fun c ↦ by
          simpa [Nat.card_fin] using ((@realize_emptySizeSpectrumSentence_iff S (Fin m)
            c.1.toStructure).mp (mem_modelsOf.mp c.2)).2) (fun _ _ _ ↦ rfl) q⟩
    invFun := fun s ↦ .inr ⟨s.1,
      let _ : Language.empty.Structure (Fin s.1) := Language.emptyStructure
      ⟦⟨ofStructure Language.empty (Fin s.1), by
        rw [mem_modelsOf, toStructure_ofStructure, realize_emptySizeSpectrumSentence_iff]
        exact ⟨inferInstance, by simp⟩⟩⟧⟩
    left_inv := fun
      | .inl q => Quotient.inductionOn q fun c ↦ (hnat c).elim
      | .inr ⟨m, q⟩ => Quotient.inductionOn q fun c ↦ congrArg Sum.inr <| congrArg (Sigma.mk m) <|
          Quotient.sound <| isoSetoidOn_apply.mpr <| isoSetoid_apply.mpr <|
            (@Language.empty.nonempty_equiv_iff (Fin m) (Fin m)
              ((@ofStructure Language.empty (Fin m) Language.emptyStructure).toStructure)
              c.1.toStructure).mpr rfl
    right_inv := fun _ ↦ rfl }

/-- `countableModelClassesEmptySizeSpectrumEquiv S` maps the class of a model `M` to its
cardinality `Nat.card M`. -/
@[simp, grind =]
theorem countableModelClassesEmptySizeSpectrumEquiv_apply_classOf {S : Set ℕ} {M : Type w}
    [Language.empty.Structure M] [Countable M]
    (hM : SentenceInf.Realize (emptySizeSpectrumSentence S) M) :
    (countableModelClassesEmptySizeSpectrumEquiv S (classOf (emptySizeSpectrumSentence S) hM)).1 =
      Nat.card M := by
  have : Finite M := (realize_emptySizeSpectrumSentence_iff.mp hM).1
  rw [classOf_eq_inr hM (Finite.equivFin M)]; rfl

/-- The inverse of `countableModelClassesEmptySizeSpectrumEquiv S` maps `s : S` to the
isomorphism class of `Fin s.1`. -/
@[simp, grind =]
theorem countableModelClassesEmptySizeSpectrumEquiv_symm_apply {S : Set ℕ} (s : S) :
    (countableModelClassesEmptySizeSpectrumEquiv S).symm s =
      let _ : Language.empty.Structure (Fin s.1) := Language.emptyStructure
      classOf (emptySizeSpectrumSentence S)
        ((realize_emptySizeSpectrumSentence_iff (M := Fin s.1)).mpr ⟨inferInstance, by simp⟩) := by
  let _ : Language.empty.Structure (Fin s.1) := Language.emptyStructure
  have hreal : SentenceInf.Realize (emptySizeSpectrumSentence S) (Fin s.1) :=
    (realize_emptySizeSpectrumSentence_iff (M := Fin s.1)).mpr ⟨inferInstance, by simp⟩
  rw [classOf_eq_inr hreal (Equiv.refl (Fin s.1))]
  simp [countableModelClassesEmptySizeSpectrumEquiv]

/-- For every subset `S : Set ℕ`, `emptySizeSpectrumSentence S` has countable model count `#S`. -/
@[simp, grind =]
theorem countableModelCount_emptySizeSpectrumSentence (S : Set ℕ) :
    countableModelCount (emptySizeSpectrumSentence S) = #S := by
  rw [countableModelCount_def]
  exact Cardinal.mk_congr (countableModelClassesEmptySizeSpectrumEquiv S)

/-- Every finite cardinal `(n : Cardinal.{0})` is realized over `Language.empty`. -/
theorem exists_sentence_countableModelCount_eq_nat (n : ℕ) :
    ∃ θ : Language.empty.Sentenceω, countableModelCount θ = n :=
  ⟨emptySizeSpectrumSentence (Set.Iio n), by simp⟩

/-- `emptySizeSpectrumSentence Set.univ` has countable model count `ℵ₀`. -/
@[grind =]
theorem countableModelCount_emptySizeSpectrumSentence_univ :
    countableModelCount (emptySizeSpectrumSentence Set.univ) = ℵ₀ := by simp

/-- Nontrivial positive witness: `Bool` satisfies `emptySizeSpectrumSentence {2}`. -/
theorem exists_nontrivial_realize_emptySizeSpectrumSentence :
    ∃ (M : Type) (_ : Language.empty.Structure M) (_ : Nontrivial M),
      SentenceInf.Realize (emptySizeSpectrumSentence {2}) M :=
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  ⟨Bool, inferInstance, inferInstance,
    realize_emptySizeSpectrumSentence_iff.mpr ⟨inferInstance, by simp⟩⟩

/-- Nontrivial negative witness: `Bool` does not satisfy `emptySizeSpectrumSentence {3}`. -/
theorem exists_nontrivial_not_realize_emptySizeSpectrumSentence :
    ∃ (M : Type) (_ : Language.empty.Structure M) (_ : Nontrivial M),
      ¬ SentenceInf.Realize (emptySizeSpectrumSentence {3}) M :=
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  ⟨Bool, inferInstance, inferInstance, by simp⟩

/-- `nonemptyDloSentence` has countable model count `1`. -/
@[simp, grind =]
theorem countableModelCount_nonemptyDloSentence : countableModelCount nonemptyDloSentence = 1 :=
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  (isScottSentence_nonemptyDloSentence ℚ).countableModelCount_eq_one

/-- `randomGraphSentence` has countable model count `1`. -/
@[simp, grind =]
theorem countableModelCount_randomGraphSentence : countableModelCount randomGraphSentence = 1 :=
  let _ : Language.graph.Structure ℕ := radoGraph.structure
  hasExtensionProperty_radoGraph.isScottSentence_randomGraphSentence.countableModelCount_eq_one

/-- The first-order sentence `(∃ x, x = x) ∧ (∀ x ∀ y, x = y)` in `natPredicateLanguage.Sentenceω`,
asserting that the carrier has cardinality `1`. -/
def singletonPredicateSentence : natPredicateLanguage.Sentenceω :=
  (((&0).bdEqual &0 : natPredicateLanguage.BoundedFormula Empty 1).ex ⊓
    (((&0).bdEqual &1 : natPredicateLanguage.BoundedFormula Empty 2).all).all).toOmega

/-- Explicit formula definition of `singletonPredicateSentence`. -/
theorem singletonPredicateSentence_def :
    singletonPredicateSentence =
      (((&0).bdEqual &0 : natPredicateLanguage.BoundedFormula Empty 1).ex ⊓
        (((&0).bdEqual &1 : natPredicateLanguage.BoundedFormula Empty 2).all).all).toOmega :=
  rfl

/-- A structure `M` in `natPredicateLanguage` satisfies `singletonPredicateSentence` iff `M` is
nonempty and a subsingleton. -/
@[simp, grind =]
theorem realize_singletonPredicateSentence_iff {M : Type w} [natPredicateLanguage.Structure M] :
    SentenceInf.Realize singletonPredicateSentence M ↔ Nonempty M ∧ Subsingleton M := by
  rw [singletonPredicateSentence_def, Sentence.realize_toInf, Sentence.realize_inf]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_bdEqual, Term.realize_var,
    Function.comp_apply, Sum.elim_inr]
  exact ⟨fun ⟨⟨x, _⟩, hall⟩ ↦ ⟨⟨x⟩, ⟨hall⟩⟩,
    fun ⟨⟨x₀⟩, _⟩ ↦ ⟨⟨x₀, trivial⟩, fun x y ↦ Subsingleton.elim x y⟩⟩

/-- `singletonPredicateSentence` has no models on `ℕ`. -/
@[simp, grind =]
theorem modelsOf_singletonPredicateSentence_nat :
    modelsOf (V := ℕ) singletonPredicateSentence = ∅ := by
  ext c
  simp only [mem_modelsOf, realize_singletonPredicateSentence_iff, mem_empty_iff_false, iff_false,
    not_and]
  exact fun _ hsub ↦ Nat.zero_ne_one (@Subsingleton.elim ℕ hsub 0 1)

/-- `singletonPredicateSentence` has no models on `Fin n` whenever `n ≠ 1`. -/
@[simp]
theorem modelsOf_singletonPredicateSentence_fin_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    modelsOf (V := Fin n) singletonPredicateSentence = ∅ := by
  ext c
  simp only [mem_modelsOf, realize_singletonPredicateSentence_iff, mem_empty_iff_false, iff_false,
    not_and]
  rintro hne hsub
  rcases n with _ | _ | m
  · exact isEmptyElim hne.some
  · exact hn rfl
  · exact Fin.zero_ne_one (@Subsingleton.elim (Fin (m + 2)) hsub 0 1)

/-- Every relational configuration on `Fin 1` satisfies `singletonPredicateSentence`. -/
@[simp, grind =]
theorem modelsOf_singletonPredicateSentence_fin_one :
    modelsOf (V := Fin 1) singletonPredicateSentence = Set.univ := by
  ext c
  simp only [mem_modelsOf, realize_singletonPredicateSentence_iff, mem_univ, iff_true]
  exact ⟨inferInstance, inferInstance⟩

/-- Topological homeomorphism `(ℕ → Bool) ≃ₜ RelationalConfiguration natPredicateLanguage (Fin 1)`
encoding each Boolean sequence `z` by the truth values assigned to the unary atoms `P_k(0)` on
`Fin 1`. -/
noncomputable def singletonPredicateConfigHomeomorph :
    (ℕ → Bool) ≃ₜ RelationalConfiguration natPredicateLanguage (Fin 1) :=
  have heval : ∀ (z : ℕ → Bool) (k : ℕ) (x : Fin 1 → Fin 1),
      (@Equiv.encodeVia natPredicateLanguage Unit (Fin 1)
        (natPredicateStructure {j | z j = true}) (Equiv.ofUnique Unit (Fin 1))).eval
        (atom (NatPredicateRel.pred k) x) = z k := fun z k x ↦
    (@Equiv.eval_encodeVia natPredicateLanguage Unit (Fin 1)
      (natPredicateStructure {j | z j = true}) (Equiv.ofUnique Unit (Fin 1)) 1
      (NatPredicateRel.pred k) x).trans (by simp [relMap_natPredicateStructure])
  { toFun := fun z ↦ @Equiv.encodeVia natPredicateLanguage Unit (Fin 1)
      (natPredicateStructure {j | z j = true}) (Equiv.ofUnique Unit (Fin 1))
    invFun := fun c k ↦ c.eval (atom (NatPredicateRel.pred k) fun _ : Fin 1 ↦ (0 : Fin 1))
    left_inv := fun z ↦ funext fun k ↦ heval z k _
    right_inv := fun c ↦ RelationalConfiguration.ext fun a ↦
      Atom.induction_atom (fun R x ↦ by
        cases R with
        | pred k => rw [heval, Subsingleton.elim x fun _ : Fin 1 ↦ (0 : Fin 1)]) a
    continuous_toFun := continuous_iff.mpr fun a ↦
      Atom.induction_atom (fun R x ↦ by
        cases R with
        | pred k =>
          simpa only [heval] using (continuous_apply k : Continuous fun z : ℕ → Bool ↦ z k)) a
    continuous_invFun := continuous_pi fun k ↦
      continuous_eval (L := natPredicateLanguage) (V := Fin 1)
        (atom (NatPredicateRel.pred k) fun _ : Fin 1 ↦ (0 : Fin 1)) }

/-- Evaluating `singletonPredicateConfigHomeomorph z` on the `k`-th unary atom returns `z k`. -/
@[simp, grind =]
theorem eval_singletonPredicateConfigHomeomorph (z : ℕ → Bool) (k : ℕ) (x : Fin 1 → Fin 1) :
    (singletonPredicateConfigHomeomorph z).eval (atom (NatPredicateRel.pred k) x) = z k :=
  (@Equiv.eval_encodeVia natPredicateLanguage Unit (Fin 1)
    (natPredicateStructure {j | z j = true}) (Equiv.ofUnique Unit (Fin 1)) 1
    (NatPredicateRel.pred k) x).trans (by simp [relMap_natPredicateStructure])

/-- The inverse of `singletonPredicateConfigHomeomorph` evaluates a configuration on the `k`-th
unary atom at `0`. -/
@[simp, grind =]
theorem singletonPredicateConfigHomeomorph_symm_apply
    (c : RelationalConfiguration natPredicateLanguage (Fin 1)) (k : ℕ) :
    singletonPredicateConfigHomeomorph.symm c k =
      c.eval (atom (NatPredicateRel.pred k) fun _ : Fin 1 ↦ (0 : Fin 1)) :=
  rfl

/-- On `Fin 1`, `isoSetoid natPredicateLanguage (Fin 1)` is discrete. -/
@[simp, grind =]
theorem isoSetoid_singletonPredicate_fin_one_iff
    {c d : RelationalConfiguration natPredicateLanguage (Fin 1)} :
    isoSetoid natPredicateLanguage (Fin 1) c d ↔ c = d := by
  rw [isoSetoid_iff_exists_perm_smul_eq]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun h ↦ ⟨1, by rw [one_smul, h]⟩⟩
  rwa [Subsingleton.elim σ 1, one_smul] at hσ

/-- `modelsOf (V := Fin 1) singletonPredicateSentence` carries a Cantor antichain. -/
theorem hasCantorAntichainOn_singletonPredicateSentence_fin_one :
    (isoSetoid natPredicateLanguage (Fin 1)).HasCantorAntichainOn
      (modelsOf singletonPredicateSentence) :=
  Setoid.hasCantorAntichainOn_iff.mpr
    ⟨singletonPredicateConfigHomeomorph, singletonPredicateConfigHomeomorph.continuous,
      fun _ ↦ by simp, fun _ _ hzw hiso ↦
        hzw (singletonPredicateConfigHomeomorph.injective
          (isoSetoid_singletonPredicate_fin_one_iff.mp hiso))⟩

/-- `modelsOf (V := Fin 1) singletonPredicateSentence` carries a perfect antichain. -/
theorem hasPerfectAntichainOn_singletonPredicateSentence_fin_one :
    (isoSetoid natPredicateLanguage (Fin 1)).HasPerfectAntichainOn
      (modelsOf singletonPredicateSentence) :=
  hasCantorAntichainOn_singletonPredicateSentence_fin_one.hasPerfectAntichainOn

/-- The tier `ℕ` contributes `0` isomorphism classes to `singletonPredicateSentence`. -/
@[simp, grind =]
theorem mk_quotient_isoSetoidOn_nat_singletonPredicateSentence :
    #(Quotient (isoSetoidOn ℕ singletonPredicateSentence)) = 0 := by
  have : IsEmpty (modelsOf (V := ℕ) singletonPredicateSentence) := by
    rw [modelsOf_singletonPredicateSentence_nat]; infer_instance
  exact mk_eq_zero _

/-- The tier `Fin 1` contributes `𝔠` isomorphism classes to `singletonPredicateSentence`. -/
@[simp, grind =]
theorem mk_quotient_isoSetoidOn_fin_one_singletonPredicateSentence :
    #(Quotient (isoSetoidOn (Fin 1) singletonPredicateSentence)) = 𝔠 :=
  (mk_quotient_isoSetoidOn_le_continuum (Fin 1) singletonPredicateSentence).antisymm
    hasCantorAntichainOn_singletonPredicateSentence_fin_one.continuum_le_mk_quotient_comap

/-- `singletonPredicateSentence` has perfectly many countable models (concentrated on `Fin 1`). -/
theorem hasPerfectlyManyCountableModels_singletonPredicateSentence :
    HasPerfectlyManyCountableModels singletonPredicateSentence :=
  .of_fin hasPerfectAntichainOn_singletonPredicateSentence_fin_one

/-- `singletonPredicateSentence` has countable model count equal to the continuum `𝔠`. -/
@[simp, grind =]
theorem countableModelCount_singletonPredicateSentence :
    countableModelCount singletonPredicateSentence = 𝔠 :=
  hasPerfectlyManyCountableModels_singletonPredicateSentence.countableModelCount_eq

/-- Nontrivial negative witness: `Bool` does not satisfy `singletonPredicateSentence`. -/
theorem exists_nontrivial_not_realize_singletonPredicateSentence :
    ∃ (M : Type) (_ : natPredicateLanguage.Structure M) (_ : Nontrivial M),
      ¬ SentenceInf.Realize singletonPredicateSentence M := by
  let _ : natPredicateLanguage.Structure Bool :=
    { funMap := fun f _ ↦ isEmptyElim f, RelMap := fun _ _ ↦ False }
  exact ⟨Bool, inferInstance, inferInstance, fun h ↦
    Bool.false_ne_true
      (@Subsingleton.elim Bool (realize_singletonPredicateSentence_iff.mp h).2 false true)⟩

end TauCeti
