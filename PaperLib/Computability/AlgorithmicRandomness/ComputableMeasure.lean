module

public import PaperLib.Computability.AlgorithmicRandomness.EffectiveSpace
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.ComputableAnalysis.LeftComputableReal

import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.RE

/-!
# Computable Probability Measures and Measure-Relative Algorithmic Randomness

This module develops computable probability measures on `EffectiveRegularSpace X`, measure-relative
Martin-Löf tests and randomness (`MLR^μ`), universal `μ`-Martin-Löf tests via stage-trimmed
`\Sigma^0_1` enumerations, and monotone closed randomness layers, following Martin-Löf (1966),
Grubba--Schröder--Weihrauch (2007), and Hoyrup--Rojas (2009).

## Main declarations

- `Computability.IsComputableProbabilityMeasure`,
  `Computability.IsComputableProbabilityMeasure.rePred_lt_measure_of_isUniformSigma01`,
  `Computability.IsComputableProbabilityMeasure.isLeftComputableReal_measure_of_isSigma01`,
  `Computability.IsComputableProbabilityMeasure.rePred_measure_biUnion_closedApprox_lt`.
- `Computability.IsMeasureMLTest`, `Computability.IsMeasureMLRandom`,
  `Computability.countable_isMeasureMLTest`,
  `Computability.measure_not_isMeasureMLRandom_eq_zero`,
  `Computability.measure_isMeasureMLRandom_eq_one`, `Computability.exists_isMeasureMLRandom`.
- `Computability.trimmedSigma01`, `Computability.universalMeasureMLTest`,
  `Computability.randomnessLayer`, `Computability.isMeasureMLTest_universalMeasureMLTest`,
  `Computability.computable_shift_subset_universalMeasureMLTest`,
  `Computability.isMeasureMLRandom_iff_not_mem_universalMeasureMLTest`,
  `Computability.iUnion_randomnessLayer_eq`.
-/

public section

namespace Computability

open scoped ENNReal

section ComputableHelpers

private lemma computablePred_eq_true {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) : ComputablePred fun a ↦ f a = true :=
  Computable.computablePred (p := fun a ↦ f a = true) (hf.of_eq fun _ ↦ by simp)

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} (hp : ComputablePred p) {f : β → α} (hf : Computable f) :
    ComputablePred fun b ↦ p (f b) := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hp
  exact ComputablePred.computable_iff.mpr ⟨g ∘ f, hg.comp hf, rfl⟩

private lemma computablePred_encode_eq {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a ↦ f a = g a :=
  (Computable.computablePred (Primrec.eq.decide.to_comp.comp (Computable.encode.comp hf)
    (Computable.encode.comp hg))).of_eq fun _ ↦ Encodable.encode_inj

private lemma computablePred_mem_list {α β : Type*} [Primcodable α] [Primcodable β]
    {x : α → β} {L : α → List β} (hx : Computable x) (hL : Computable L) :
    ComputablePred fun a ↦ x a ∈ L a := by
  have hget : ComputablePred fun q : α × ℕ ↦ (L q.1)[q.2]? = some (x q.1) :=
    computablePred_encode_eq (Computable.list_getElem?.comp (hL.comp Computable.fst) Computable.snd)
      (Computable.option_some.comp (hx.comp Computable.fst))
  have hbound := ComputablePred.exists_lt (p := fun a i ↦ (L a)[i]? = some (x a)) hget
  refine (computablePred_comp hbound (Computable.id.pair (Computable.list_length.comp hL))).of_eq
    fun a ↦ ?_
  simp only [List.mem_iff_getElem]; refine ⟨fun ⟨i, hi, h⟩ ↦ ?_, fun ⟨i, hi, h⟩ ↦ ?_⟩
  · dsimp only [id] at h; exact ⟨i, hi, Option.some.inj (by rwa [← List.getElem?_eq_getElem hi])⟩
  · dsimp only [id]; exact ⟨i, hi, by rw [List.getElem?_eq_getElem hi, h]⟩


private lemma exists_code_rePred {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ c : Nat.Partrec.Code, ∀ a : α, p a ↔ (c.eval (Encodable.encode a)).Dom := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hp
  refine ⟨c, fun a ↦ ?_⟩
  have hev := congr_fun hc (Encodable.encode a)
  simp only [Encodable.encodek] at hev; rw [hev, Part.dom_iff_mem]; simp

private lemma dom_assert_unit {P : Prop} : (Part.assert P fun _ ↦ Part.some ()).Dom ↔ P := by
  rw [Part.dom_iff_mem]; simp

private lemma rePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a ↦ p a ∧ q a :=
  (hp.bind (hq.comp Computable.fst).to₂).dom_re.of_eq fun _ ↦ by simp [dom_assert_unit]

private lemma rePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a ↦ p a ∨ q a := by
  obtain ⟨k, hk, hdom⟩ := Partrec.merge' hp hq
  exact hk.dom_re.of_eq fun a ↦ by simpa [dom_assert_unit] using (hdom a).2

private lemma rePred_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α × β → Prop} (hp : REPred p) : REPred fun a ↦ ∃ b : β, p (a, b) := by
  have hstep : Partrec fun x : α × ℕ ↦
      (Part.ofOption (Encodable.decode (α := β) x.2)).bind fun b ↦
        Part.assert (p (x.1, b)) fun _ ↦ Part.some () :=
    (Computable.ofOption (Computable.decode.comp Computable.snd)).bind
      (hp.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  obtain ⟨c, hdom⟩ := exists_code_rePred hstep.dom_re
  have hprim : Primrec fun x : α × ℕ ↦
      (c.evaln x.2.unpair.1 (Encodable.encode (x.1, x.2.unpair.2))).isSome :=
    Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
      ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const c)).pair
        (Primrec.encode.comp
          (Primrec.fst.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))
  refine (ComputablePred.rePred_exists (p := fun (a : α) (m : ℕ) ↦
    (c.evaln m.unpair.1 (Encodable.encode (a, m.unpair.2))).isSome = true)
    (computablePred_eq_true hprim.to_comp)).of_eq fun a ↦ ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨b, hpb⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨hd₁, hd₂⟩ := Part.bind_dom.mp ((hdom (a, m.unpair.2)).mpr
      (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩))
    rw [dom_assert_unit] at hd₂
    exact ⟨(Part.ofOption (Encodable.decode (α := β) m.unpair.2)).get hd₁, hd₂⟩
  · have hd : (c.eval (Encodable.encode (a, Encodable.encode b))).Dom := by
      rw [← hdom]
      exact Part.bind_dom.mpr ⟨by simp [Encodable.encodek],
        by simp [Encodable.encodek, dom_assert_unit, hpb]⟩
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hv
    exact ⟨Nat.pair s (Encodable.encode b), by
      simp only [Nat.unpair_pair, Option.isSome_iff_exists]; exact ⟨v, hs⟩⟩

private lemma rePred_forall_mem_list {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α × β → Prop} (hp : REPred p) :
    REPred fun q : α × List β ↦ ∀ b ∈ q.2, p (q.1, b) := by
  obtain ⟨c, hc_dom⟩ := exists_code_rePred hp
  have hdom : ∀ a b, p (a, b) ↔ ∃ s : ℕ, (c.evaln s (Encodable.encode (a, b))).isSome = true :=
    fun a b ↦ by
      rw [hc_dom (a, b), Part.dom_iff_mem]
      simp only [Nat.Partrec.Code.evaln_complete, Option.isSome_iff_exists]
      exact ⟨fun ⟨v, s, hs⟩ ↦ ⟨s, v, hs⟩, fun ⟨s, v, hs⟩ ↦ ⟨v, s, hs⟩⟩
  have hstep : Primrec₂ fun (x : (α × List β) × ℕ) (b_acc : β × Bool) ↦
      (c.evaln x.2 (Encodable.encode (x.1.1, b_acc.1))).isSome && b_acc.2 :=
    (Primrec.and.comp
      (Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
        ((Primrec.snd.comp Primrec.fst).pair (Primrec.const c)).pair
          (Primrec.encode.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
            (Primrec.fst.comp Primrec.snd)))) (Primrec.snd.comp Primrec.snd)).to₂
  have hprim : Primrec fun x : (α × List β) × ℕ ↦
      x.1.2.foldr (fun b acc ↦ (c.evaln x.2 (Encodable.encode (x.1.1, b))).isSome && acc) true :=
    Primrec.list_foldr (Primrec.snd.comp Primrec.fst) (Primrec.const true) hstep
  refine (ComputablePred.rePred_exists (p := fun (q : α × List β) (s : ℕ) ↦ q.2.foldr
    (fun b acc ↦ (c.evaln s (Encodable.encode (q.1, b))).isSome && acc) true = true)
    (computablePred_eq_true hprim.to_comp)).of_eq fun ⟨a, L⟩ ↦ ?_
  have hfold_iff : ∀ (M : List β) (s : ℕ), M.foldr
      (fun b acc ↦ (c.evaln s (Encodable.encode (a, b))).isSome && acc) true = true ↔
      ∀ b ∈ M, (c.evaln s (Encodable.encode (a, b))).isSome = true := fun M s ↦ by
    induction M with | nil => simp | cons b M ih => simp only [List.foldr_cons, Bool.and_eq_true,
      ih, List.mem_cons, forall_eq_or_imp]
  simp only [hfold_iff]; refine ⟨fun ⟨s, hs⟩ b hb ↦ (hdom a b).mpr ⟨s, hs b hb⟩, fun h ↦ ?_⟩
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons b M ih =>
    obtain ⟨s₁, hs₁⟩ := (hdom a b).mp (h b List.mem_cons_self)
    obtain ⟨s₂, hs₂⟩ := ih fun b' hb' ↦ h b' (List.mem_cons_of_mem b hb')
    refine ⟨max s₁ s₂, fun b' hb' ↦ ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hbM
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs₁
      exact Option.isSome_iff_exists.mpr ⟨v, Nat.Partrec.Code.evaln_mono (le_max_left s₁ s₂) hv⟩
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hs₂ b' hbM)
      exact Option.isSome_iff_exists.mpr ⟨v, Nat.Partrec.Code.evaln_mono (le_max_right s₁ s₂) hv⟩

private lemma eq_zero_of_forall_le_two_inv_pow {x : ℝ≥0∞}
    (h : ∀ m : ℕ, x ≤ (2 : ℝ≥0∞)⁻¹ ^ m) : x = 0 :=
  nonpos_iff_eq_zero.mp (ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) h)

private lemma tsum_two_inv_pow_eq_two : (∑' e : ℕ, (2 : ℝ≥0∞)⁻¹ ^ e) = 2 := by
  rw [ENNReal.tsum_geometric,
    ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm, inv_inv]

end ComputableHelpers

section ComputableProbabilityMeasures

variable {X : Type*} [TopologicalSpace X] [EffectiveRegularSpace X] [MeasurableSpace X]

/-- A Borel probability measure `μ` on `EffectiveRegularSpace X` is computable if strict lower
rational cuts on finite basic-open unions are recursively enumerable. -/
def IsComputableProbabilityMeasure (μ : MeasureTheory.Measure X) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
    REPred fun p : List ℕ × ℚ ↦
      (p.2 : ℝ) < μ.real (⋃ k ∈ p.1, EffectiveRegularSpace.basisOpen (X := X) k)

/-- Definitional unfolding of `Computability.IsComputableProbabilityMeasure`. -/
lemma isComputableProbabilityMeasure_def (μ : MeasureTheory.Measure X) :
    IsComputableProbabilityMeasure μ = (MeasureTheory.IsProbabilityMeasure μ ∧
      REPred fun p : List ℕ × ℚ ↦
        (p.2 : ℝ) < μ.real (⋃ k ∈ p.1, EffectiveRegularSpace.basisOpen (X := X) k)) := by rfl

/-- Logical characterization of `Computability.IsComputableProbabilityMeasure`. -/
@[simp, grind =]
lemma isComputableProbabilityMeasure_iff {μ : MeasureTheory.Measure X} :
    IsComputableProbabilityMeasure μ ↔ MeasureTheory.IsProbabilityMeasure μ ∧
      REPred fun p : List ℕ × ℚ ↦
        (p.2 : ℝ) < μ.real (⋃ k ∈ p.1, EffectiveRegularSpace.basisOpen (X := X) k) := by rfl

/-- Every computable probability measure is a probability measure. -/
lemma IsComputableProbabilityMeasure.isProbabilityMeasure {μ : MeasureTheory.Measure X}
    (hμ : IsComputableProbabilityMeasure μ) : MeasureTheory.IsProbabilityMeasure μ := by
  rw [isComputableProbabilityMeasure_iff] at hμ; exact hμ.1

/-- Strict lower rational cuts on finite basic-open unions are recursively enumerable for `μ`. -/
lemma IsComputableProbabilityMeasure.rePred_lt_measure_biUnion_basisOpen
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ) :
    REPred fun p : List ℕ × ℚ ↦
      (p.2 : ℝ) < μ.real (⋃ k ∈ p.1, EffectiveRegularSpace.basisOpen (X := X) k) := by
  rw [isComputableProbabilityMeasure_iff] at hμ; exact hμ.2

/-- Strict lower rational cuts on fibers of any uniformly `\Sigma^0_1` family are c.e. for `μ`. -/
theorem IsComputableProbabilityMeasure.rePred_lt_measure_of_isUniformSigma01 {ι : Type*}
    [Primcodable ι] {μ : MeasureTheory.Measure X}
    (hμ : IsComputableProbabilityMeasure μ) {U : ι → Set X} (hU : IsUniformSigma01 U) :
    REPred fun p : ι × ℚ ↦ (p.2 : ℝ) < μ.real (U p.1) := by
  have := hμ.isProbabilityMeasure
  obtain ⟨R, hR, hEq⟩ := isUniformSigma01_iff.mp hU
  have hmem_re : REPred fun q : (ι × ℚ) × List ℕ ↦ ∀ k ∈ q.2, R (q.1.1, k) :=
    (rePred_forall_mem_list hR).comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hcut_re : REPred fun q : (ι × ℚ) × List ℕ ↦
      (q.1.2 : ℝ) < μ.real (⋃ k ∈ q.2, EffectiveRegularSpace.basisOpen (X := X) k) :=
    hμ.rePred_lt_measure_biUnion_basisOpen.comp
      (Computable.snd.pair (Computable.snd.comp Computable.fst))
  refine (rePred_exists (rePred_and hmem_re hcut_re)).of_eq fun ⟨i, q⟩ ↦ ?_
  constructor
  · rintro ⟨L, hLR, hLq⟩
    refine hLq.trans_le (MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top μ _))
    intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
    rw [hEq i]; exact Set.mem_iUnion₂.mpr ⟨k, hLR k hk, hxk⟩
  · intro hq
    classical
    let S : ℕ → Set X := fun n ↦ ⋃ k ∈ (List.range n).filter (fun k ↦ decide (R (i, k))),
      EffectiveRegularSpace.basisOpen (X := X) k
    have hmono : Monotone S := fun m n hmn x hx ↦ by
      rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
      exact Set.mem_iUnion₂.mpr ⟨k, List.mem_filter.mpr
        ⟨List.mem_range.mpr (hk.1.trans_le hmn), decide_eq_true_eq.mpr hk.2⟩, hxk⟩
    have hUnion : (⋃ n : ℕ, S n) = U i := by
      rw [hEq i]; ext x
      simp only [S, Set.mem_iUnion, List.mem_filter, List.mem_range, decide_eq_true_eq,
        exists_prop]
      exact ⟨fun ⟨_, k, ⟨_, hkR⟩, hxk⟩ ↦ ⟨k, hkR, hxk⟩,
        fun ⟨k, hkR, hxk⟩ ↦ ⟨k + 1, k, ⟨Nat.lt_succ_self k, hkR⟩, hxk⟩⟩
    have htend : Filter.Tendsto (fun n ↦ μ.real (S n)) Filter.atTop (nhds (μ.real (U i))) := by
      have ht := (ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top μ (⋃ n, S n))).comp
        (MeasureTheory.tendsto_measure_iUnion_atTop hmono)
      rwa [hUnion] at ht
    obtain ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds hq)).exists
    exact ⟨(List.range n).filter (fun k ↦ decide (R (i, k))), fun k hk ↦ by
      rw [List.mem_filter, decide_eq_true_eq] at hk; exact hk.2, hn⟩

/-- The real measure `μ.real U` of any `\Sigma^0_1` set `U` is left-computable. -/
theorem IsComputableProbabilityMeasure.isLeftComputableReal_measure_of_isSigma01
    {μ : MeasureTheory.Measure X}
    (hμ : IsComputableProbabilityMeasure μ) {U : Set X} (hU : IsSigma01 U) :
    IsLeftComputableReal (μ.real U) := by
  obtain ⟨R, hR, hEq⟩ := isSigma01_iff.mp hU
  have hUnif : IsUniformSigma01 (fun _ : Unit ↦ U) :=
    isUniformSigma01_iff.mpr ⟨fun p ↦ R p.2, hR.comp Computable.snd, fun _ ↦ hEq⟩
  exact isLeftComputableReal_iff_rePred_lt.mpr <|
    (hμ.rePred_lt_measure_of_isUniformSigma01 hUnif).comp
      ((Computable.const ()).pair Computable.id)

/-- Strict upper rational cuts on finite unions of `closedApprox` sets are c.e. -/
theorem IsComputableProbabilityMeasure.rePred_measure_biUnion_closedApprox_lt
    [OpensMeasurableSpace X] {μ : MeasureTheory.Measure X}
    (hμ : IsComputableProbabilityMeasure μ) :
    REPred fun p : List (ℕ × ℕ) × ℚ ↦
      μ.real (⋃ q ∈ p.1, EffectiveRegularSpace.closedApprox (X := X) q.1 q.2) < (p.2 : ℝ) := by
  have := hμ.isProbabilityMeasure
  have hcomp : REPred fun p : List (ℕ × ℕ) × ℚ ↦ ((1 - p.2 : ℚ) : ℝ) <
      μ.real (⋃ q ∈ p.1, EffectiveRegularSpace.closedApprox (X := X) q.1 q.2)ᶜ :=
    (hμ.rePred_lt_measure_of_isUniformSigma01 (isUniformSigma01_compl_biUnion_closedApprox)).comp
      (Computable.fst.pair (computable_rat_sub.comp (Computable.const (1 : ℚ)) Computable.snd))
  refine hcomp.of_eq fun ⟨P, r⟩ ↦ ?_
  have hclosed : IsClosed (⋃ q ∈ P, EffectiveRegularSpace.closedApprox (X := X) q.1 q.2) := by
    induction P with
    | nil => simp [isClosed_empty]
    | cons q P ih =>
      simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left]
      exact (isClosed_closedApprox q.1 q.2).union ih
  have hsum :
      μ.real (⋃ q ∈ P, EffectiveRegularSpace.closedApprox (X := X) q.1 q.2) +
        μ.real (⋃ q ∈ P, EffectiveRegularSpace.closedApprox (X := X) q.1 q.2)ᶜ = 1 := by
    rw [MeasureTheory.measureReal_add_measureReal_compl hclosed.measurableSet,
      MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
  push_cast; constructor <;> intro h <;> linarith

end ComputableProbabilityMeasures

section MeasureMartinLofRandomness

/-- The collection of uniformly `\Sigma^0_1` families `U : ι → Set X` is countable. -/
theorem countable_isUniformSigma01 {X ι : Type*} [TopologicalSpace X] [EffectiveRegularSpace X]
    [Primcodable ι] : {U : ι → Set X | IsUniformSigma01 U}.Countable := by
  refine (Set.countable_range (fun (c : Nat.Partrec.Code) (i : ι) ↦
    ⋃ (k : ℕ) (_ : (c.eval (Encodable.encode (i, k))).Dom),
      EffectiveRegularSpace.basisOpen (X := X) k)).mono ?_
  intro U hU; obtain ⟨R, hR, hEq⟩ := isUniformSigma01_iff.mp hU
  obtain ⟨c, hc⟩ := exists_code_rePred hR
  refine ⟨c, funext fun i ↦ ?_⟩; rw [hEq i]; ext x; simp [hc (i, _)]

variable {X : Type*} [TopologicalSpace X] [EffectiveRegularSpace X] [MeasurableSpace X]

/-- A `μ`-Martin-Löf test on `X` is a uniformly `\Sigma^0_1` sequence with `μ (V m) ≤ 2⁻¹ ^ m`. -/
def IsMeasureMLTest (μ : MeasureTheory.Measure X) (V : ℕ → Set X) : Prop :=
  IsUniformSigma01 V ∧ ∀ m : ℕ, μ (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m

/-- Definitional unfolding of `Computability.IsMeasureMLTest`. -/
lemma isMeasureMLTest_def (μ : MeasureTheory.Measure X) (V : ℕ → Set X) :
    IsMeasureMLTest μ V = (IsUniformSigma01 V ∧ ∀ m : ℕ, μ (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m) := by rfl

/-- Logical characterization of `Computability.IsMeasureMLTest`. -/
@[simp, grind =]
lemma isMeasureMLTest_iff {μ : MeasureTheory.Measure X} {V : ℕ → Set X} :
    IsMeasureMLTest μ V ↔ IsUniformSigma01 V ∧ ∀ m : ℕ, μ (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by rfl

/-- Every `μ`-Martin-Löf test is uniformly `\Sigma^0_1`. -/
lemma IsMeasureMLTest.isUniformSigma01 {μ : MeasureTheory.Measure X} {V : ℕ → Set X}
    (hV : IsMeasureMLTest μ V) : IsUniformSigma01 V := by
  rw [isMeasureMLTest_iff] at hV; exact hV.1

/-- Level-`m` measure bound `μ (V m) ≤ 2⁻¹ ^ m` for a `μ`-Martin-Löf test. -/
lemma IsMeasureMLTest.measure_le {μ : MeasureTheory.Measure X} {V : ℕ → Set X}
    (hV : IsMeasureMLTest μ V) (m : ℕ) : μ (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  rw [isMeasureMLTest_iff] at hV; exact hV.2 m

/-- Every level `V m` of a `μ`-Martin-Löf test is open in `X`. -/
lemma IsMeasureMLTest.isOpen {μ : MeasureTheory.Measure X} {V : ℕ → Set X}
    (hV : IsMeasureMLTest μ V) (m : ℕ) : IsOpen (V m) := hV.isUniformSigma01.isOpen m

/-- Every level `V m` of a `μ`-Martin-Löf test is measurable in an `OpensMeasurableSpace`. -/
lemma IsMeasureMLTest.measurableSet [OpensMeasurableSpace X] {μ : MeasureTheory.Measure X}
    {V : ℕ → Set X} (hV : IsMeasureMLTest μ V) (m : ℕ) : MeasurableSet (V m) :=
  hV.isUniformSigma01.measurableSet m

/-- For every `μ`-Martin-Löf test `V`, the captured set `⋂ m : ℕ, V m` has `μ`-measure `0`. -/
theorem IsMeasureMLTest.measure_iInter_eq_zero {μ : MeasureTheory.Measure X}
    {V : ℕ → Set X} (hV : IsMeasureMLTest μ V) : μ (⋂ m : ℕ, V m) = 0 :=
  eq_zero_of_forall_le_two_inv_pow fun m ↦
    (MeasureTheory.measure_mono (Set.iInter_subset V m)).trans (hV.measure_le m)

/-- A point `x : X` is `μ`-Martin-Löf random (`MLR^μ`) if it avoids every `μ`-Martin-Löf test. -/
def IsMeasureMLRandom (μ : MeasureTheory.Measure X) (x : X) : Prop :=
  ∀ V : ℕ → Set X, IsMeasureMLTest μ V → x ∉ ⋂ m : ℕ, V m

/-- Definitional unfolding of `Computability.IsMeasureMLRandom`. -/
lemma isMeasureMLRandom_def (μ : MeasureTheory.Measure X) (x : X) :
    IsMeasureMLRandom μ x = (∀ V : ℕ → Set X, IsMeasureMLTest μ V → x ∉ ⋂ m : ℕ, V m) := by rfl

/-- Logical characterization of `Computability.IsMeasureMLRandom`. -/
@[simp, grind =]
lemma isMeasureMLRandom_iff {μ : MeasureTheory.Measure X} {x : X} :
    IsMeasureMLRandom μ x ↔ ∀ V : ℕ → Set X, IsMeasureMLTest μ V → x ∉ ⋂ m : ℕ, V m := by rfl

/-- `x` fails `MLR^μ` iff `x ∈ ⋂ m : ℕ, V m` for some `μ`-Martin-Löf test `V`. -/
theorem not_isMeasureMLRandom_iff {μ : MeasureTheory.Measure X} {x : X} :
    ¬ IsMeasureMLRandom μ x ↔ ∃ V : ℕ → Set X, IsMeasureMLTest μ V ∧ x ∈ ⋂ m : ℕ, V m := by
  rw [isMeasureMLRandom_iff]; push Not; rfl

/-- The collection of all `μ`-Martin-Löf tests on `X` is countable. -/
theorem countable_isMeasureMLTest (μ : MeasureTheory.Measure X) :
    {V : ℕ → Set X | IsMeasureMLTest μ V}.Countable :=
  countable_isUniformSigma01.mono fun _ hV ↦ hV.isUniformSigma01

private lemma setOf_not_isMeasureMLRandom_eq (μ : MeasureTheory.Measure X) :
    {x : X | ¬ IsMeasureMLRandom μ x} =
      ⋃ V ∈ {V : ℕ → Set X | IsMeasureMLTest μ V}, ⋂ m : ℕ, V m := by
  ext x; simp only [Set.mem_ofPred_eq, not_isMeasureMLRandom_iff, Set.mem_iUnion, exists_prop]

/-- The set `{x : X | ¬ IsMeasureMLRandom μ x}` of non-`μ`-random points is measurable. -/
theorem measurableSet_not_isMeasureMLRandom [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) : MeasurableSet {x : X | ¬ IsMeasureMLRandom μ x} := by
  rw [setOf_not_isMeasureMLRandom_eq]
  exact MeasurableSet.biUnion (countable_isMeasureMLTest μ) fun _ hV ↦
    MeasurableSet.iInter hV.measurableSet

/-- The set `{x : X | IsMeasureMLRandom μ x}` of `μ`-random points is measurable. -/
theorem measurableSet_isMeasureMLRandom [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) : MeasurableSet {x : X | IsMeasureMLRandom μ x} := by
  have hcompl : {x : X | IsMeasureMLRandom μ x}ᶜ = {x : X | ¬ IsMeasureMLRandom μ x} := rfl
  rw [← compl_compl {x : X | IsMeasureMLRandom μ x}, hcompl]
  exact (measurableSet_not_isMeasureMLRandom μ).compl

/-- The set `{x : X | ¬ IsMeasureMLRandom μ x}` of non-`μ`-random points has `μ`-measure `0`. -/
theorem measure_not_isMeasureMLRandom_eq_zero (μ : MeasureTheory.Measure X) :
    μ {x : X | ¬ IsMeasureMLRandom μ x} = 0 := by
  rw [setOf_not_isMeasureMLRandom_eq,
    MeasureTheory.measure_biUnion_null_iff (countable_isMeasureMLTest μ)]
  exact fun _ hV ↦ hV.measure_iInter_eq_zero

/-- Almost every point `x : X` with respect to `μ` is `μ`-Martin-Löf random. -/
theorem ae_isMeasureMLRandom (μ : MeasureTheory.Measure X) :
    ∀ᵐ x ∂μ, IsMeasureMLRandom μ x :=
  MeasureTheory.mem_ae_iff.mpr (measure_not_isMeasureMLRandom_eq_zero μ)

/-- For any probability measure `μ`, the set of `μ`-Martin-Löf random points has measure `1`. -/
theorem measure_isMeasureMLRandom_eq_one [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ] :
    μ {x : X | IsMeasureMLRandom μ x} = 1 :=
  (MeasureTheory.prob_compl_eq_zero_iff (measurableSet_isMeasureMLRandom μ)).mp
    (measure_not_isMeasureMLRandom_eq_zero μ)

/-- Existence witness: every probability measure admits a `μ`-Martin-Löf random point. -/
theorem exists_isMeasureMLRandom (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ] : ∃ x : X, IsMeasureMLRandom μ x :=
  (ae_isMeasureMLRandom μ).exists

/-- Non-vacuity witness: there exists a `μ`-Martin-Löf test on `X`. -/
theorem exists_isMeasureMLTest (μ : MeasureTheory.Measure X) :
    ∃ V : ℕ → Set X, IsMeasureMLTest μ V :=
  ⟨fun _ ↦ ∅, isMeasureMLTest_iff.mpr ⟨isUniformSigma01_iff.mpr
    ⟨fun _ ↦ False, (Computable.computablePred (p := fun _ : ℕ × ℕ ↦ False)
      (Computable.const false)).to_re, fun _ ↦ by simp⟩, fun _ ↦ by simp⟩⟩

/-- Non-tautology witness: for any probability measure `μ`, not every sequence is a test. -/
theorem exists_not_isMeasureMLTest (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ] : ∃ V : ℕ → Set X, ¬ IsMeasureMLTest μ V := by
  refine ⟨fun _ ↦ Set.univ, fun hV ↦ ?_⟩
  have hle := hV.measure_le 1; rw [MeasureTheory.measure_univ, pow_one] at hle; norm_num at hle

end MeasureMartinLofRandomness

section UniversalMeasureMLTest

private def trimmedApproxStep (c_closed : Nat.Partrec.Code) (e r : ℕ)
    (st : List (ℕ × ℕ) × ℕ × ℕ) : List (ℕ × ℕ) × ℕ × ℕ :=
  let P := st.1; let idx := st.2.1; let step := st.2.2
  let k := idx.unpair.1.unpair.1; let t := idx.unpair.1.unpair.2; let s₁ := idx.unpair.2
  cond ((Denumerable.ofNat Nat.Partrec.Code e).evaln s₁ (Encodable.encode (r, k))).isSome
    (cond (c_closed.evaln step (Encodable.encode (P ++ [(k, t)], r))).isSome
      (P ++ [(k, t)], idx + 1, 0) (P, idx, step + 1))
    (P, idx + 1, 0)

private def trimmedApproxState (c_closed : Nat.Partrec.Code) (e r : ℕ) :
    ℕ → List (ℕ × ℕ) × ℕ × ℕ
  | 0 => ([], 0, 0)
  | s + 1 => trimmedApproxStep c_closed e r (trimmedApproxState c_closed e r s)

private lemma primrec_trimmedApproxState (c_closed : Nat.Partrec.Code) :
    Primrec fun a : (ℕ × ℕ) × ℕ ↦ trimmedApproxState c_closed a.1.1 a.1.2 a.2 := by
  let A := (ℕ × ℕ) × (List (ℕ × ℕ) × ℕ × ℕ)
  have hr : Primrec fun q : A ↦ q.1.2 := Primrec.snd.comp Primrec.fst
  have hP : Primrec fun q : A ↦ q.2.1 := Primrec.fst.comp Primrec.snd
  have hidx : Primrec fun q : A ↦ q.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec fun q : A ↦ q.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec fun q : A ↦ q.2.2.1.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hidx)))
  have ht : Primrec fun q : A ↦ q.2.2.1.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hidx)))
  have hP' := Primrec.list_append.comp hP (Primrec.list_cons.comp (hk.pair ht) (Primrec.const []))
  have hc1 := Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
    ((Primrec.snd.comp (Primrec.unpair.comp hidx)).pair
      ((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.encode.comp (hr.pair hk))
  have hc2 := Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
    (hstep.pair (Primrec.const c_closed)).pair (Primrec.encode.comp (hP'.pair hr))
  have hstepFn : Primrec fun q : A ↦ trimmedApproxStep c_closed q.1.1 q.1.2 q.2 :=
    Primrec.cond hc1
      (Primrec.cond hc2 (hP'.pair ((Primrec.succ.comp hidx).pair (Primrec.const 0)))
        (hP.pair (hidx.pair (Primrec.succ.comp hstep))))
      (hP.pair ((Primrec.succ.comp hidx).pair (Primrec.const 0)))
  have hrec : Primrec fun q : (ℕ × ℕ) × (ℕ × (List (ℕ × ℕ) × ℕ × ℕ)) ↦
      trimmedApproxStep c_closed q.1.1 q.1.2 q.2.2 :=
    hstepFn.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
  have hprim : Primrec₂ fun (er : ℕ × ℕ) (s : ℕ) ↦ trimmedApproxState c_closed er.1 er.2 s := by
    refine (Primrec.nat_rec (Primrec.const ([], 0, 0)) hrec.to₂).of_eq fun er s ↦ ?_
    induction s with
    | zero => rfl
    | succ s ih => exact congrArg (trimmedApproxStep c_closed er.1 er.2) ih
  exact hprim

private lemma mem_trimmedApproxState_of_le (c_closed : Nat.Partrec.Code) (e r : ℕ)
    {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) {q : ℕ × ℕ} (hq : q ∈ (trimmedApproxState c_closed e r s₁).1) :
    q ∈ (trimmedApproxState c_closed e r s₂).1 := by
  suffices hpref : (trimmedApproxState c_closed e r s₁).1 <+:
      (trimmedApproxState c_closed e r s₂).1 from hpref.subset hq
  induction h with
  | refl => exact List.prefix_refl _
  | @step _ _ ih =>
    dsimp only [trimmedApproxState, trimmedApproxStep]
    cases ((Denumerable.ofNat Nat.Partrec.Code e).evaln _ _).isSome
    · exact ih
    · cases (c_closed.evaln _ _).isSome <;> [exact ih; exact ih.trans (List.prefix_append _ _)]

private lemma dom_of_mem_trimmedApproxState (c_closed : Nat.Partrec.Code) {e r s : ℕ}
    {q : ℕ × ℕ} (hq : q ∈ (trimmedApproxState c_closed e r s).1) :
    ((Denumerable.ofNat Nat.Partrec.Code e).eval (Encodable.encode (r, q.1))).Dom := by
  induction s with
  | zero => simp [trimmedApproxState] at hq
  | succ s ih =>
    dsimp only [trimmedApproxState, trimmedApproxStep] at hq
    set st := trimmedApproxState c_closed e r s
    cases hc₁ : ((Denumerable.ofNat Nat.Partrec.Code e).evaln st.2.1.unpair.2
        (Encodable.encode (r, st.2.1.unpair.1.unpair.1))).isSome
    · rw [hc₁] at hq; exact ih hq
    · rw [hc₁] at hq
      cases hc₂ : (c_closed.evaln st.2.2 (Encodable.encode
          (st.1 ++ [(st.2.1.unpair.1.unpair.1, st.2.1.unpair.1.unpair.2)], r))).isSome
      · rw [hc₂] at hq; exact ih hq
      · rw [hc₂] at hq; rcases List.mem_append.mp hq with hmem | hmem
        · exact ih hmem
        · rw [List.mem_singleton] at hmem; subst hmem
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hc₁
          exact Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩

variable {X : Type*} [TopologicalSpace X] [EffectiveRegularSpace X] [MeasurableSpace X]

private noncomputable def closedApproxMeasureCode (μ : MeasureTheory.Measure X) :
    Nat.Partrec.Code := by
  classical
  exact if h : REPred (fun p : List (ℕ × ℕ) × ℕ ↦
      μ.real (⋃ q ∈ p.1, EffectiveRegularSpace.closedApprox (X := X) q.1 q.2) <
        (2 : ℝ)⁻¹ ^ p.2)
    then Classical.choose (exists_code_rePred h) else Nat.Partrec.Code.const 0

private lemma closedApproxMeasureCode_iff [OpensMeasurableSpace X]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    (P : List (ℕ × ℕ)) (r : ℕ) :
    μ.real (⋃ q ∈ P, EffectiveRegularSpace.closedApprox (X := X) q.1 q.2) < (2 : ℝ)⁻¹ ^ r ↔
      ((closedApproxMeasureCode μ).eval (Encodable.encode (P, r))).Dom := by
  classical
  have hmap : Computable fun p : List (ℕ × ℕ) × ℕ ↦ (p.1, (2⁻¹ : ℚ) ^ p.2) :=
    Computable.fst.pair (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.snd)
  have hre : REPred (fun p : List (ℕ × ℕ) × ℕ ↦
      μ.real (⋃ q ∈ p.1, EffectiveRegularSpace.closedApprox (X := X) q.1 q.2) <
        (2 : ℝ)⁻¹ ^ p.2) :=
    REPred.of_eq (hμ.rePred_measure_biUnion_closedApprox_lt.comp hmap) fun p ↦ by push_cast; rfl
  have hspec := Classical.choose_spec (exists_code_rePred hre)
  have hcode : closedApproxMeasureCode μ = Classical.choose (exists_code_rePred hre) := by
    dsimp only [closedApproxMeasureCode]; split_ifs with h
    · rfl
    · exact absurd hre h
  rw [hcode, ← hspec (P, r)]

private lemma measureReal_trimmedApproxState_lt [OpensMeasurableSpace X]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ) (e r s : ℕ) :
    μ.real (⋃ q ∈ (trimmedApproxState (closedApproxMeasureCode μ) e r s).1,
      EffectiveRegularSpace.closedApprox (X := X) q.1 q.2) < (2 : ℝ)⁻¹ ^ r := by
  have := hμ.isProbabilityMeasure
  induction s with
  | zero => simp [trimmedApproxState]
  | succ s ih =>
    dsimp only [trimmedApproxState, trimmedApproxStep]
    set st := trimmedApproxState (closedApproxMeasureCode μ) e r s
    cases ((Denumerable.ofNat Nat.Partrec.Code e).evaln st.2.1.unpair.2
        (Encodable.encode (r, st.2.1.unpair.1.unpair.1))).isSome
    · exact ih
    · cases hc₂ : ((closedApproxMeasureCode μ).evaln st.2.2 (Encodable.encode
          (st.1 ++ [(st.2.1.unpair.1.unpair.1, st.2.1.unpair.1.unpair.2)], r))).isSome
      · exact ih
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hc₂
        exact (closedApproxMeasureCode_iff hμ _ r).mpr
          (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩)

private lemma trimmedApproxState_advance [OpensMeasurableSpace X]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ) {e r : ℕ}
    (h : μ (⋃ (k : ℕ) (_ : ((Denumerable.ofNat Nat.Partrec.Code e).eval
        (Encodable.encode (r, k))).Dom), EffectiveRegularSpace.basisOpen (X := X) k) ≤
      (2 : ℝ≥0∞)⁻¹ ^ (r + 1))
    {s₀ n : ℕ} (hs₀ : (trimmedApproxState (closedApproxMeasureCode μ) e r s₀).2 = (n, 0)) :
    ∃ s' : ℕ, (trimmedApproxState (closedApproxMeasureCode μ) e r s').2 = (n + 1, 0) ∧
      (((Denumerable.ofNat Nat.Partrec.Code e).evaln n.unpair.2
          (Encodable.encode (r, n.unpair.1.unpair.1))).isSome = true →
        (n.unpair.1.unpair.1, n.unpair.1.unpair.2) ∈
          (trimmedApproxState (closedApproxMeasureCode μ) e r s').1) := by
  classical have := hμ.isProbabilityMeasure
  set c := closedApproxMeasureCode μ; set st₀ := trimmedApproxState c e r s₀
  have hidx0 : st₀.2.1 = n := congrArg Prod.fst hs₀
  have hstep0 : st₀.2.2 = 0 := congrArg Prod.snd hs₀
  let k := n.unpair.1.unpair.1; let t := n.unpair.1.unpair.2; let s₁ := n.unpair.2
  by_cases hev : ((Denumerable.ofNat Nat.Partrec.Code e).evaln s₁
      (Encodable.encode (r, k))).isSome = true
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hev
    have hkdom := Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩
    have hsub : (⋃ q ∈ st₀.1 ++ [(k, t)],
        EffectiveRegularSpace.closedApprox (X := X) q.1 q.2) ⊆
        ⋃ (k : ℕ) (_ : ((Denumerable.ofNat Nat.Partrec.Code e).eval
          (Encodable.encode (r, k))).Dom), EffectiveRegularSpace.basisOpen (X := X) k := by
      intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨q, hq, hxq⟩
      rcases List.mem_append.mp hq with hq₀ | hqeq
      · exact Set.mem_iUnion₂.mpr ⟨q.1, dom_of_mem_trimmedApproxState _ hq₀,
          EffectiveRegularSpace.closedApprox_subset_basisOpen q.1 q.2 hxq⟩
      · rw [List.mem_singleton] at hqeq; subst hqeq
        exact Set.mem_iUnion₂.mpr ⟨k, hkdom,
          EffectiveRegularSpace.closedApprox_subset_basisOpen k t hxq⟩
    have hlt : μ.real (⋃ q ∈ st₀.1 ++ [(k, t)],
        EffectiveRegularSpace.closedApprox (X := X) q.1 q.2) < (2 : ℝ)⁻¹ ^ r := by
      have hreal_le : μ.real (⋃ q ∈ st₀.1 ++ [(k, t)],
          EffectiveRegularSpace.closedApprox (X := X) q.1 q.2) ≤ (2 : ℝ)⁻¹ ^ (r + 1) := by
        rw [MeasureTheory.measureReal_def]
        refine (ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num))
          ((MeasureTheory.measure_mono hsub).trans h)).trans_eq ?_
        rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      refine hreal_le.trans_lt (by
        rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) r])
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp ((closedApproxMeasureCode_iff hμ _ r).mp hlt)
    have hex_step : ∃ step : ℕ, (c.evaln step
        (Encodable.encode (st₀.1 ++ [(k, t)], r))).isSome = true := by
      obtain ⟨step, hstep⟩ := Nat.Partrec.Code.evaln_complete.mp hv
      exact ⟨step, Option.isSome_iff_exists.mpr ⟨v, hstep⟩⟩
    let m := Nat.find hex_step
    have hwalk : ∀ j ≤ m, trimmedApproxState c e r (s₀ + j) = (st₀.1, n, j) := fun j hj ↦ by
      induction j with
      | zero => exact Prod.ext rfl hs₀
      | succ j ihj =>
        have hnot : (c.evaln j (Encodable.encode (st₀.1 ++ [(k, t)], r))).isSome = false :=
          Bool.eq_false_iff.mpr (Nat.find_min hex_step hj)
        change trimmedApproxStep c e r (trimmedApproxState c e r (s₀ + j)) = (st₀.1, n, j + 1)
        rw [ihj (Nat.le_of_succ_le hj)]; dsimp only [trimmedApproxStep]; rw [hev, hnot]; rfl
    have hm_spec : (c.evaln m (Encodable.encode (st₀.1 ++ [(k, t)], r))).isSome = true :=
      Nat.find_spec hex_step
    refine ⟨s₀ + m + 1, ?_, fun _ ↦ ?_⟩
    · change (trimmedApproxStep c e r (trimmedApproxState c e r (s₀ + m))).2 = (n + 1, 0)
      rw [hwalk m le_rfl]; dsimp only [trimmedApproxStep]; rw [hev, hm_spec]; rfl
    · change (k, t) ∈ (trimmedApproxStep c e r (trimmedApproxState c e r (s₀ + m))).1
      rw [hwalk m le_rfl]; dsimp only [trimmedApproxStep]; rw [hev, hm_spec]
      exact List.mem_append_right _ (List.mem_singleton_self _)
  · refine ⟨s₀ + 1, ?_, fun hbad ↦ False.elim (hev hbad)⟩
    change (trimmedApproxStep c e r st₀).2 = (n + 1, 0)
    dsimp only [trimmedApproxStep]; rw [hidx0, hstep0, Bool.eq_false_iff.mpr hev]; rfl

/-- Stage-trimmed `\Sigma^0_1` set enumerated by Kleene index `e` at dyadic level `r`. -/
noncomputable def trimmedSigma01 (μ : MeasureTheory.Measure X) (e r : ℕ) : Set X :=
  ⋃ s : ℕ, ⋃ q ∈ (trimmedApproxState (closedApproxMeasureCode μ) e r s).1,
    EffectiveRegularSpace.basisOpen (X := X) (EffectiveRegularSpace.basisShrink X q.1 q.2)

/-- Every `trimmedSigma01 μ e r` is open in `X`. -/
theorem isOpen_trimmedSigma01 (μ : MeasureTheory.Measure X) (e r : ℕ) :
    IsOpen (trimmedSigma01 μ e r) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_basisOpen _

/-- Every `trimmedSigma01 μ e r` is measurable in an `OpensMeasurableSpace`. -/
theorem measurableSet_trimmedSigma01 [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X)
    (e r : ℕ) : MeasurableSet (trimmedSigma01 μ e r) :=
  (isOpen_trimmedSigma01 μ e r).measurableSet

/-- Every `trimmedSigma01 μ e r` is contained in the untrimmed `\Sigma^0_1` union for `(e, r)`. -/
theorem trimmedSigma01_subset (μ : MeasureTheory.Measure X) (e r : ℕ) :
    trimmedSigma01 μ e r ⊆
      ⋃ (k : ℕ) (_ : ((Denumerable.ofNat Nat.Partrec.Code e).eval (Encodable.encode (r, k))).Dom),
        EffectiveRegularSpace.basisOpen (X := X) k := by
  intro x hx; rcases Set.mem_iUnion.mp hx with ⟨s, hs⟩
  rcases Set.mem_iUnion₂.mp hs with ⟨q, hq, hxq⟩
  exact Set.mem_iUnion₂.mpr ⟨q.1, dom_of_mem_trimmedApproxState _ hq,
    (EffectiveRegularSpace.basisOpen_basisShrink_subset_closedApprox (X := X) q.1 q.2).trans
      (EffectiveRegularSpace.closedApprox_subset_basisOpen q.1 q.2) hxq⟩

omit [MeasurableSpace X] in
private lemma isUniformSigma01_trimmedApproxUnion (c : Nat.Partrec.Code) :
    IsUniformSigma01 (fun er : ℕ × ℕ ↦
      ⋃ s : ℕ, ⋃ q ∈ (trimmedApproxState c er.1 er.2 s).1,
        EffectiveRegularSpace.basisOpen (X := X)
          (EffectiveRegularSpace.basisShrink X q.1 q.2)) := by
  let Z := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)
  have hstate : Computable fun z : Z ↦ (trimmedApproxState c z.1.1.1 z.1.1.2 z.2.1).1 :=
    (Primrec.fst.comp ((primrec_trimmedApproxState c).comp
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)))).to_comp
  have hmem : ComputablePred fun z : Z ↦
      z.2.2 ∈ (trimmedApproxState c z.1.1.1 z.1.1.2 z.2.1).1 :=
    computablePred_mem_list (Computable.snd.comp Computable.snd) hstate
  have hcode : ComputablePred fun z : Z ↦
      EffectiveRegularSpace.basisShrink X z.2.2.1 z.2.2.2 = z.1.2 :=
    computablePred_encode_eq ((EffectiveRegularSpace.computable_basisShrink (X := X)).comp
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (Computable.snd.comp Computable.fst)
  refine isUniformSigma01_iff.mpr
    ⟨fun p : (ℕ × ℕ) × ℕ ↦ ∃ w : ℕ × ℕ × ℕ,
        w.2 ∈ (trimmedApproxState c p.1.1 p.1.2 w.1).1 ∧
          EffectiveRegularSpace.basisShrink X w.2.1 w.2.2 = p.2,
      rePred_exists (rePred_and hmem.to_re hcode.to_re), fun er ↦ ?_⟩
  ext x; simp only [Set.mem_iUnion, exists_prop, Prod.exists]
  exact ⟨fun ⟨s, a, b, hmem_ab, hxb⟩ ↦
      ⟨EffectiveRegularSpace.basisShrink X a b, ⟨s, a, b, hmem_ab, rfl⟩, hxb⟩,
    fun ⟨_, ⟨s, a, b, hmem_ab, rfl⟩, hxb⟩ ↦ ⟨s, a, b, hmem_ab, hxb⟩⟩

/-- The doubly indexed family `(e, r) ↦ trimmedSigma01 μ e r` is uniformly `\Sigma^0_1`. -/
theorem isUniformSigma01_trimmedSigma01 (μ : MeasureTheory.Measure X) :
    IsUniformSigma01 (fun er : ℕ × ℕ ↦ trimmedSigma01 μ er.1 er.2) :=
  isUniformSigma01_trimmedApproxUnion (closedApproxMeasureCode μ)

/-- For computable `μ`, `trimmedSigma01 μ e r` satisfies `μ (trimmedSigma01 μ e r) ≤ 2⁻¹ ^ r`. -/
theorem measure_trimmedSigma01_le [OpensMeasurableSpace X] {μ : MeasureTheory.Measure X}
    (hμ : IsComputableProbabilityMeasure μ) (e r : ℕ) :
    μ (trimmedSigma01 μ e r) ≤ (2 : ℝ≥0∞)⁻¹ ^ r := by
  have := hμ.isProbabilityMeasure; let c := closedApproxMeasureCode μ
  let F : ℕ → Set X := fun s ↦ ⋃ q ∈ (trimmedApproxState c e r s).1,
    EffectiveRegularSpace.basisOpen (X := X) (EffectiveRegularSpace.basisShrink X q.1 q.2)
  have hmono : Monotone F := fun s₁ s₂ hle x hx ↦ by
    rcases Set.mem_iUnion₂.mp hx with ⟨q, hq, hxq⟩
    exact Set.mem_iUnion₂.mpr ⟨q, mem_trimmedApproxState_of_le c e r hle hq, hxq⟩
  change μ (⋃ s : ℕ, F s) ≤ (2 : ℝ≥0∞)⁻¹ ^ r; rw [hmono.measure_iUnion]
  refine iSup_le fun s ↦ ?_
  have hsub : F s ⊆ ⋃ q ∈ (trimmedApproxState c e r s).1,
      EffectiveRegularSpace.closedApprox (X := X) q.1 q.2 :=
    Set.iUnion₂_mono fun q _ ↦
      EffectiveRegularSpace.basisOpen_basisShrink_subset_closedApprox q.1 q.2
  have hreal_le : μ.real (F s) ≤ (2 : ℝ)⁻¹ ^ r :=
    (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top μ _)).trans
      (measureReal_trimmedApproxState_lt hμ e r s).le
  rw [← MeasureTheory.ofReal_measureReal (MeasureTheory.measure_ne_top μ _)]
  exact (ENNReal.ofReal_le_ofReal hreal_le).trans_eq (by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_ofNat])

/-- Completeness of trimming: if the untrimmed union has measure `≤ 2⁻¹ ^ (r + 1)`, trimming
recovers it exactly. -/
theorem trimmedSigma01_eq_of_measure_le [OpensMeasurableSpace X] {μ : MeasureTheory.Measure X}
    (hμ : IsComputableProbabilityMeasure μ) {e r : ℕ}
    (h : μ (⋃ (k : ℕ) (_ : ((Denumerable.ofNat Nat.Partrec.Code e).eval
        (Encodable.encode (r, k))).Dom), EffectiveRegularSpace.basisOpen (X := X) k) ≤
      (2 : ℝ≥0∞)⁻¹ ^ (r + 1)) :
    trimmedSigma01 μ e r =
      ⋃ (k : ℕ) (_ : ((Denumerable.ofNat Nat.Partrec.Code e).eval (Encodable.encode (r, k))).Dom),
        EffectiveRegularSpace.basisOpen (X := X) k := by
  have hreach : ∀ n : ℕ,
      ∃ s : ℕ, (trimmedApproxState (closedApproxMeasureCode μ) e r s).2 = (n, 0) := fun n ↦ by
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      obtain ⟨s₀, hs₀⟩ := ih
      obtain ⟨s', hs', _⟩ := trimmedApproxState_advance hμ h hs₀; exact ⟨s', hs'⟩
  refine Set.Subset.antisymm (trimmedSigma01_subset μ e r) fun x hx ↦ ?_
  rcases Set.mem_iUnion₂.mp hx with ⟨k, hdom, hxk⟩
  rw [← EffectiveRegularSpace.iUnion_basisOpen_basisShrink k, Set.mem_iUnion] at hxk
  obtain ⟨t, hxt⟩ := hxk; obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨s₁, hs₁⟩ := Nat.Partrec.Code.evaln_complete.mp hy
  let n := Nat.pair (Nat.pair k t) s₁
  obtain ⟨s₀, hs₀⟩ := hreach n
  obtain ⟨s', _, hmem_imp⟩ := trimmedApproxState_advance hμ h hs₀
  have hev : ((Denumerable.ofNat Nat.Partrec.Code e).evaln n.unpair.2
      (Encodable.encode (r, n.unpair.1.unpair.1))).isSome = true := by
    simp only [n, Nat.unpair_pair, Option.isSome_iff_exists]; exact ⟨y, hs₁⟩
  exact Set.mem_iUnion.mpr ⟨s', Set.mem_iUnion₂.mpr
    ⟨(k, t), by simpa [n] using hmem_imp hev, hxt⟩⟩

/-- Antitone universal `μ`-Martin-Löf test on `X`. -/
noncomputable def universalMeasureMLTest (μ : MeasureTheory.Measure X) (m : ℕ) : Set X :=
  ⋃ (k : ℕ) (_ : m ≤ k) (e : ℕ), trimmedSigma01 μ e (k + e + 2)

/-- Definitional unfolding of `Computability.universalMeasureMLTest`. -/
lemma universalMeasureMLTest_def (μ : MeasureTheory.Measure X) (m : ℕ) :
    universalMeasureMLTest μ m =
      ⋃ (k : ℕ) (_ : m ≤ k) (e : ℕ), trimmedSigma01 μ e (k + e + 2) := by rfl

/-- Membership characterization for `Computability.universalMeasureMLTest`. -/
@[simp, grind =]
lemma mem_universalMeasureMLTest_iff {μ : MeasureTheory.Measure X} {m : ℕ} {x : X} :
    x ∈ universalMeasureMLTest μ m ↔
      ∃ (k : ℕ) (_ : m ≤ k) (e : ℕ), x ∈ trimmedSigma01 μ e (k + e + 2) := by
  simp [universalMeasureMLTest]

/-- `Computability.universalMeasureMLTest μ` is antitone in `m : ℕ`. -/
theorem antitone_universalMeasureMLTest (μ : MeasureTheory.Measure X) :
    Antitone (universalMeasureMLTest μ) := fun _ _ hmn _ hx ↦
  let ⟨k, hnk, e, hxe⟩ := mem_universalMeasureMLTest_iff.mp hx
  mem_universalMeasureMLTest_iff.mpr ⟨k, hmn.trans hnk, e, hxe⟩

/-- Every level `universalMeasureMLTest μ m` is open in `X`. -/
theorem isOpen_universalMeasureMLTest (μ : MeasureTheory.Measure X) (m : ℕ) :
    IsOpen (universalMeasureMLTest μ m) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_trimmedSigma01 _ _ _

/-- Every level `universalMeasureMLTest μ m` is measurable in an `OpensMeasurableSpace`. -/
theorem measurableSet_universalMeasureMLTest [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) (m : ℕ) : MeasurableSet (universalMeasureMLTest μ m) :=
  (isOpen_universalMeasureMLTest μ m).measurableSet

/-- `Computability.universalMeasureMLTest μ` is uniformly `\Sigma^0_1`. -/
theorem isUniformSigma01_universalMeasureMLTest (μ : MeasureTheory.Measure X) :
    IsUniformSigma01 (universalMeasureMLTest μ) := by
  let f : ℕ × ℕ → ℕ × ℕ := fun mn ↦ (mn.2.unpair.2, mn.1 + mn.2.unpair.1 + mn.2.unpair.2 + 2)
  have hf : Computable f :=
    (Computable.snd.comp (Primrec.unpair.to_comp.comp Computable.snd)).pair
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp Computable.fst
            (Computable.fst.comp (Primrec.unpair.to_comp.comp Computable.snd)))
          (Computable.snd.comp (Primrec.unpair.to_comp.comp Computable.snd)))
        (Computable.const 2))
  obtain ⟨R, hR, hEq⟩ := isUniformSigma01_iff.mp
    (((isUniformSigma01_trimmedSigma01 μ).comp_computable hf).iUnion_nat)
  refine isUniformSigma01_iff.mpr ⟨R, hR, fun m ↦ ?_⟩
  rw [← hEq m]; ext x; rw [mem_universalMeasureMLTest_iff, Set.mem_iUnion]
  exact ⟨fun ⟨k, hmk, e, hxk⟩ ↦ let ⟨j, hj⟩ := Nat.exists_eq_add_of_le hmk
      ⟨Nat.pair j e, by simpa [f, Nat.unpair_pair, hj] using hxk⟩,
    fun ⟨n, hxn⟩ ↦ ⟨m + n.unpair.1, Nat.le_add_right m _, n.unpair.2, hxn⟩⟩

/-- For computable `μ`, `universalMeasureMLTest μ` is a `μ`-Martin-Löf test. -/
theorem isMeasureMLTest_universalMeasureMLTest [OpensMeasurableSpace X]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ) :
    IsMeasureMLTest μ (universalMeasureMLTest μ) := by
  refine isMeasureMLTest_iff.mpr ⟨isUniformSigma01_universalMeasureMLTest μ, fun m ↦ ?_⟩
  have hEq : universalMeasureMLTest μ m =
      ⋃ j : ℕ, ⋃ e : ℕ, trimmedSigma01 μ e (m + j + e + 2) := by
    ext x; rw [mem_universalMeasureMLTest_iff, Set.mem_iUnion]
    exact ⟨fun ⟨k, hmk, e, hx⟩ ↦ let ⟨j, hj⟩ := Nat.exists_eq_add_of_le hmk
        ⟨j, Set.mem_iUnion.mpr ⟨e, hj ▸ hx⟩⟩,
      fun ⟨j, hx⟩ ↦ let ⟨e, he⟩ := Set.mem_iUnion.mp hx
        ⟨m + j, Nat.le_add_right m j, e, he⟩⟩
  rw [hEq]
  have hgeom : ∀ a : ℕ, (∑' b : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (a + b + 1)) = (2 : ℝ≥0∞)⁻¹ ^ a := fun a ↦ by
    calc (∑' b : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (a + b + 1))
        = (2 : ℝ≥0∞)⁻¹ ^ (a + 1) * ∑' b : ℕ, (2 : ℝ≥0∞)⁻¹ ^ b := by
          rw [← ENNReal.tsum_mul_left]; congr 1; ext b; ring
      _ = (2 : ℝ≥0∞)⁻¹ ^ a := by
          rw [tsum_two_inv_pow_eq_two, pow_succ, mul_assoc,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  calc μ (⋃ j : ℕ, ⋃ e : ℕ, trimmedSigma01 μ e (m + j + e + 2))
      ≤ ∑' j : ℕ, μ (⋃ e : ℕ, trimmedSigma01 μ e (m + j + e + 2)) :=
        MeasureTheory.measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ∑' e : ℕ, μ (trimmedSigma01 μ e (m + j + e + 2)) :=
        tsum_le_tsum fun _ ↦ MeasureTheory.measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ∑' e : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + j + e + 2) :=
        tsum_le_tsum fun j ↦ tsum_le_tsum fun e ↦ measure_trimmedSigma01_le hμ e (m + j + e + 2)
    _ = ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + j + 1) := tsum_congr fun j ↦ by
        simpa only [show ∀ e : ℕ, m + j + e + 2 = (m + j + 1) + e + 1 from fun _ ↦ by omega] using
          hgeom (m + j + 1)
    _ = (2 : ℝ≥0∞)⁻¹ ^ m := hgeom m

/-- Monotone closed randomness layer `randomnessLayer μ d = (universalMeasureMLTest μ d)ᶜ`. -/
noncomputable def randomnessLayer (μ : MeasureTheory.Measure X) (d : ℕ) : Set X :=
  (universalMeasureMLTest μ d)ᶜ

/-- Definitional unfolding of `Computability.randomnessLayer`. -/
lemma randomnessLayer_def (μ : MeasureTheory.Measure X) (d : ℕ) :
    randomnessLayer μ d = (universalMeasureMLTest μ d)ᶜ := by rfl

/-- Membership characterization for `Computability.randomnessLayer`. -/
@[simp, grind =]
lemma mem_randomnessLayer_iff {μ : MeasureTheory.Measure X} {d : ℕ} {x : X} :
    x ∈ randomnessLayer μ d ↔ x ∉ universalMeasureMLTest μ d := by rfl

/-- `Computability.randomnessLayer μ` is monotone in `d : ℕ`. -/
theorem monotone_randomnessLayer (μ : MeasureTheory.Measure X) : Monotone (randomnessLayer μ) :=
  fun _ _ hmn _ hx hmem ↦ hx (antitone_universalMeasureMLTest μ hmn hmem)

/-- Every randomness layer `randomnessLayer μ d` is closed in `X`. -/
theorem isClosed_randomnessLayer (μ : MeasureTheory.Measure X) (d : ℕ) :
    IsClosed (randomnessLayer μ d) :=
  (isOpen_universalMeasureMLTest μ d).isClosed_compl

/-- Every randomness layer `randomnessLayer μ d` is measurable in an `OpensMeasurableSpace`. -/
theorem measurableSet_randomnessLayer [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) (d : ℕ) : MeasurableSet (randomnessLayer μ d) :=
  (isClosed_randomnessLayer μ d).measurableSet

/-- Uniform computable shift domination of any uniformly `\Sigma^0_1` test family by
`universalMeasureMLTest μ`. -/
theorem computable_shift_subset_universalMeasureMLTest [OpensMeasurableSpace X]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {V : ℕ × ℕ → Set X} (hV : IsUniformSigma01 V)
    (hmeas : ∀ d m : ℕ, μ (V (d, m)) ≤ (2 : ℝ≥0∞)⁻¹ ^ m) :
    ∃ c : ℕ → ℕ, Computable c ∧ ∀ d m : ℕ, V (d, m + c d) ⊆ universalMeasureMLTest μ m := by
  obtain ⟨R, hR, hEq⟩ := isUniformSigma01_iff.mp hV
  have hQ : REPred fun z : ℕ ↦ R ((z.unpair.1, (Denumerable.ofNat (ℕ × ℕ) z.unpair.2).1 + 1),
      (Denumerable.ofNat (ℕ × ℕ) z.unpair.2).2) :=
    hR.comp <|
      ((Primrec.fst.comp Primrec.unpair).to_comp.pair
        (Primrec.nat_add.to_comp.comp
          (Computable.fst.comp ((Computable.ofNat (ℕ × ℕ)).comp
            (Primrec.snd.comp Primrec.unpair).to_comp))
          (Computable.const 1))).pair
        (Computable.snd.comp ((Computable.ofNat (ℕ × ℕ)).comp
          (Primrec.snd.comp Primrec.unpair).to_comp))
  obtain ⟨c₀, hc₀⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp hQ
  let e : ℕ → ℕ := fun d ↦ Encodable.encode (c₀.curry d)
  let c : ℕ → ℕ := fun d ↦ e d + 3
  have he : Computable e := Computable.encode.comp
    (Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const c₀) Computable.id)
  refine ⟨c, Primrec.nat_add.to_comp.comp he (Computable.const 3), fun d m ↦ ?_⟩
  let r := m + e d + 2
  have hmc : m + c d = r + 1 := by dsimp only [c, r]; omega
  have hVr : V (d, m + c d) =
      ⋃ (k : ℕ) (_ : ((Denumerable.ofNat Nat.Partrec.Code (e d)).eval
        (Encodable.encode (r, k))).Dom), EffectiveRegularSpace.basisOpen (X := X) k := by
    have hdom : ∀ k : ℕ, R ((d, m + c d), k) ↔
        ((Denumerable.ofNat Nat.Partrec.Code (e d)).eval (Encodable.encode (r, k))).Dom := by
      intro k; rw [hmc]; dsimp only [e]
      rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, ← hc₀]
      simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
    rw [hEq (d, m + c d)]; ext x; simp [hdom]
  have htrim : trimmedSigma01 μ (e d) r = V (d, m + c d) := by
    rw [hVr]
    exact trimmedSigma01_eq_of_measure_le hμ (hVr ▸ (hmeas d (m + c d)).trans_eq (by rw [hmc]))
  rw [← htrim]; exact fun _ hx ↦ mem_universalMeasureMLTest_iff.mpr ⟨m, le_rfl, e d, hx⟩

/-- Single-test additive-shift domination by `universalMeasureMLTest μ`. -/
theorem subset_universalMeasureMLTest_of_isMeasureMLTest [OpensMeasurableSpace X]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {V : ℕ → Set X} (hV : IsMeasureMLTest μ V) :
    ∃ c : ℕ, ∀ m : ℕ, V (m + c) ⊆ universalMeasureMLTest μ m := by
  obtain ⟨c, -, hc⟩ := computable_shift_subset_universalMeasureMLTest hμ
    (hV.isUniformSigma01.comp_computable Computable.snd) (fun _ m ↦ hV.measure_le m)
  exact ⟨c 0, hc 0⟩

/-- Every `μ`-Martin-Löf test's intersection is contained in `⋂ m, universalMeasureMLTest μ m`. -/
theorem iInter_subset_iInter_universalMeasureMLTest_of_isMeasureMLTest [OpensMeasurableSpace X]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {V : ℕ → Set X} (hV : IsMeasureMLTest μ V) :
    (⋂ m : ℕ, V m) ⊆ ⋂ m : ℕ, universalMeasureMLTest μ m := by
  obtain ⟨c, hc⟩ := subset_universalMeasureMLTest_of_isMeasureMLTest hμ hV
  exact fun _ hx ↦ Set.mem_iInter.mpr fun m ↦ hc m (Set.mem_iInter.mp hx (m + c))

/-- **Universal `μ`-Martin-Löf Test Theorem**: `x` is `μ`-random iff
`x ∉ ⋂ m : ℕ, universalMeasureMLTest μ m`. -/
@[grind =]
theorem isMeasureMLRandom_iff_not_mem_universalMeasureMLTest [OpensMeasurableSpace X]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ) {x : X} :
    IsMeasureMLRandom μ x ↔ x ∉ ⋂ m : ℕ, universalMeasureMLTest μ m :=
  ⟨fun hx ↦ isMeasureMLRandom_iff.mp hx (universalMeasureMLTest μ)
      (isMeasureMLTest_universalMeasureMLTest hμ),
    fun hnot ↦ isMeasureMLRandom_iff.mpr fun _ hV hmem ↦
      hnot (iInter_subset_iInter_universalMeasureMLTest_of_isMeasureMLTest hμ hV hmem)⟩

/-- `x` is `μ`-Martin-Löf random iff it lies in some closed randomness layer. -/
theorem isMeasureMLRandom_iff_exists_mem_randomnessLayer [OpensMeasurableSpace X]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ) {x : X} :
    IsMeasureMLRandom μ x ↔ ∃ d : ℕ, x ∈ randomnessLayer μ d := by
  rw [isMeasureMLRandom_iff_not_mem_universalMeasureMLTest hμ, Set.mem_iInter]
  push Not; simp [mem_randomnessLayer_iff]

/-- The union of the closed randomness layers equals `{x : X | IsMeasureMLRandom μ x}`. -/
theorem iUnion_randomnessLayer_eq [OpensMeasurableSpace X] {μ : MeasureTheory.Measure X}
    (hμ : IsComputableProbabilityMeasure μ) :
    (⋃ d : ℕ, randomnessLayer μ d) = {x : X | IsMeasureMLRandom μ x} := by
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact (isMeasureMLRandom_iff_exists_mem_randomnessLayer hμ).symm

end UniversalMeasureMLTest

end Computability
