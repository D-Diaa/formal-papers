module

public import PaperLib.Computability.AlgorithmicRandomness.ComputableMeasure
public import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import PaperLib.Computability.ComputableAnalysis.LeftComputableReal

import Mathlib.Data.Nat.Nth
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Computability.RE

/-!
# Computable Bernoulli Measures on Cantor Space and Subsequence Invariance

This module develops computable Bernoulli measures on `Bool` and Cantor space `ℕ → Bool`, connects
`IsMeasureMLRandom fairCoinMeasure` to `IsMartinLofRandom`, and proves effective `\Sigma^0_1`
coordinate-pullback closure and computable injective subsequence invariance for Bernoulli and
fair-coin Martin-Löf randomness, following Martin-Löf (1966), Grubba--Schröder--Weihrauch (2007),
and Hoyrup--Rojas (2009).

## Main declarations

- `Computability.bernoulliProductMeasure`,
  `Computability.bernoulliProductMeasure_wordCylinder`,
  `Computability.bernoulliProductMeasure_half_eq_fairCoinMeasure`.
- `Computability.isComputableProbabilityMeasure_bernoulliMeasure_iff`,
  `Computability.isComputableProbabilityMeasure_bernoulliProductMeasure_iff`,
  `Computability.isComputableProbabilityMeasure_fairCoinMeasure`,
  `Computability.isMeasureMLTest_fairCoinMeasure_iff`,
  `Computability.isMeasureMLRandom_fairCoinMeasure_iff`.
- `Computability.isUniformSigma01_preimage_comp_of_computable`,
  `Computability.isSigma01_preimage_comp_of_computable`,
  `Computability.bernoulliProductMeasure_map_comp_of_injective`,
  `Computability.isMeasureMLTest_preimage_comp_of_computable_injective`,
  `Computability.IsMeasureMLRandom.comp_of_computable_injective`,
  `Computability.IsMeasureMLRandom.comp_of_computable_strictMono`,
  `Computability.IsMartinLofRandom.comp_of_computable_injective`,
  `Computability.IsMartinLofRandom.comp_of_computable_strictMono`.
-/

public section

namespace Computability

open scoped ENNReal

section ComputableHelpers

private lemma computable_list_foldr {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → β × σ → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a ↦ (f a).foldr (fun b s ↦ h a (b, s)) (g a) := by
  have hrev := Computable.list_reverse.comp hf
  have hstep := Computable.option_casesOn (α := α × (ℕ × σ))
    (Computable.list_getElem?.comp (hrev.comp Computable.fst)
      (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)
    (hh.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)))).to₂
  have hrec := Computable.nat_rec (α := α × ℕ) Computable.snd (hg.comp Computable.fst)
    (hstep.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  refine (hrec.comp (Computable.id.pair (Computable.list_length.comp hrev))).of_eq fun a ↦ ?_
  have hfold : ∀ (R : List β) (k : ℕ),
      Nat.rec (motive := fun _ ↦ σ) (g a)
        (fun k ih ↦ Option.rec ih (fun b ↦ h a (b, ih)) R[k]?) k =
      (R.take k).foldl (fun s b ↦ h a (b, s)) (g a) := fun R k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only; rw [ih]; by_cases hk : k < R.length
      · rw [List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      · have hle : R.length ≤ k := not_lt.mp hk
        rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
          List.take_of_length_le (hle.trans (Nat.le_succ k))]
  dsimp only [id]
  rw [hfold (f a).reverse (f a).reverse.length, List.take_length, List.foldl_reverse]

private lemma computable_list_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).map (g a) :=
  (computable_list_foldr hf (Computable.const ([] : List σ))
    (Computable.list_cons.comp (hg.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun _ ↦ by simp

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

private lemma computable_two_pow : Computable (fun n : ℕ ↦ 2 ^ n) := by
  refine (Computable.nat_rec (α := ℕ) Computable.id (Computable.const 1)
    (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.const 2)).to₂).of_eq fun n ↦ ?_
  dsimp only [id]
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ]; exact congrArg (· * 2) ih

end ComputableHelpers

section CantorAndBernoulliMeasures

/-- Product Bernoulli measure on Cantor space `ℕ → Bool` with parameter `p : unitInterval`. -/
noncomputable def bernoulliProductMeasure (p : unitInterval) : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p)

/-- Definitional unfolding of `Computability.bernoulliProductMeasure`. -/
lemma bernoulliProductMeasure_def (p : unitInterval) :
    bernoulliProductMeasure p =
      MeasureTheory.Measure.infinitePi
        (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p) := by rfl

/-- `Computability.bernoulliProductMeasure p` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureBernoulliProductMeasure (p : unitInterval) :
    MeasureTheory.IsProbabilityMeasure (bernoulliProductMeasure p) := by
  rw [bernoulliProductMeasure_def]; infer_instance

/-- The Bernoulli product measure of `Set.univ` is `1`. -/
@[grind =]
lemma bernoulliProductMeasure_univ (p : unitInterval) :
    bernoulliProductMeasure p Set.univ = 1 := MeasureTheory.measure_univ

/-- The Bernoulli measure of `{true}` equals `ENNReal.ofReal (p : ℝ)`. -/
@[grind =]
theorem bernoulliMeasure_singleton_true (p : unitInterval) :
    ProbabilityTheory.bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p
    (measurableSet_singleton true) rfl (by decide)]
  exact (ENNReal.ofReal_eq_coe_nnreal p.2.1).symm

/-- The Bernoulli measure of `{false}` equals `ENNReal.ofReal (1 - (p : ℝ))`. -/
@[grind =]
theorem bernoulliMeasure_singleton_false (p : unitInterval) :
    ProbabilityTheory.bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem p
    (measurableSet_singleton false) (by decide) rfl]
  exact (ENNReal.ofReal_eq_coe_nnreal (unitInterval.symm p).2.1).symm

/-- The real Bernoulli measure of `{true}` equals `(p : ℝ)`. -/
@[grind =]
theorem bernoulliMeasure_real_singleton_true (p : unitInterval) :
    (ProbabilityTheory.bernoulliMeasure true false p).real {true} = (p : ℝ) := by
  rw [MeasureTheory.measureReal_def, bernoulliMeasure_singleton_true, ENNReal.toReal_ofReal p.2.1]

/-- The real Bernoulli measure of `{false}` equals `1 - (p : ℝ)`. -/
@[grind =]
theorem bernoulliMeasure_real_singleton_false (p : unitInterval) :
    (ProbabilityTheory.bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) := by
  rw [MeasureTheory.measureReal_def, bernoulliMeasure_singleton_false,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]

private lemma prod_range_ite_bool (σ : List Bool) (a b : ℝ≥0∞) :
    (∏ i ∈ Finset.range σ.length, if h : i < σ.length then (if σ[i] then a else b) else 1) =
      a ^ (σ.count true) * b ^ (σ.count false) := by
  induction σ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Finset.prod_range_succ']
    have htail : (∏ i ∈ Finset.range xs.length,
        if h : i + 1 < xs.length + 1 then (if (x :: xs)[i + 1] then a else b) else 1) =
        ∏ i ∈ Finset.range xs.length,
          if h : i < xs.length then (if xs[i] then a else b) else 1 :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi; simp [hi, Nat.succ_lt_succ hi]
    rw [htail, ih]; cases x <;> simp [pow_succ] <;> ring

/-- Cylinder formula for the Bernoulli product measure on `ℕ → Bool`. -/
@[simp, grind =]
theorem bernoulliProductMeasure_wordCylinder (p : unitInterval) (σ : List Bool) :
    bernoulliProductMeasure p (PiNat.wordCylinder σ) =
      ENNReal.ofReal (p : ℝ) ^ (σ.count true) *
        ENNReal.ofReal (1 - (p : ℝ)) ^ (σ.count false) := by
  let t : ℕ → Set Bool := fun i ↦ if h : i < σ.length then {σ[i]} else Set.univ
  have hpi : PiNat.wordCylinder σ = Set.pi (Finset.range σ.length : Set ℕ) t := by
    ext X; simp only [PiNat.mem_wordCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h i hi ↦ by simp [t, hi, h i hi], fun h i hi ↦ by simpa [t, hi] using h i hi⟩
  rw [bernoulliProductMeasure_def, hpi, MeasureTheory.Measure.infinitePi_pi _
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hprod :
      (∏ i ∈ Finset.range σ.length, ProbabilityTheory.bernoulliMeasure true false p (t i)) =
      ∏ i ∈ Finset.range σ.length,
        if h : i < σ.length then
          (if σ[i] then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)))
        else 1 := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; simp only [t, hi, ↓reduceDIte]
    cases hσ : σ[i]
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact bernoulliMeasure_singleton_false p
    · simp only [↓reduceIte]; exact bernoulliMeasure_singleton_true p
  rw [hprod, prod_range_ite_bool]

/-- Real-valued cylinder formula for the Bernoulli product measure on `ℕ → Bool`. -/
@[simp, grind =]
theorem bernoulliProductMeasure_real_wordCylinder (p : unitInterval) (σ : List Bool) :
    (bernoulliProductMeasure p).real (PiNat.wordCylinder σ) =
      (p : ℝ) ^ (σ.count true) * (1 - (p : ℝ)) ^ (σ.count false) := by
  rw [MeasureTheory.measureReal_def, bernoulliProductMeasure_wordCylinder, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal p.2.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]

/-- At `p = 1 / 2`, `bernoulliProductMeasure` coincides with `fairCoinMeasure`. -/
theorem bernoulliProductMeasure_half_eq_fairCoinMeasure :
    bernoulliProductMeasure ⟨1 / 2, by constructor <;> norm_num⟩ = fairCoinMeasure := by rfl

private lemma isComputablePoint_of_left_one_sub {p : ℝ}
    (hp : IsLeftComputableReal p) (h1p : IsLeftComputableReal (1 - p)) :
    cauchyRepReal.IsComputablePoint p := by
  have heq : (1 - p) + ((-1 : ℚ) : ℝ) = -p := by push_cast; ring
  exact isComputablePoint_cauchyRepReal_iff_left_and_right.mpr
    ⟨hp, isLeftComputableReal_neg_iff.mp (heq ▸ h1p.add (isLeftComputableReal_ratCast (-1)))⟩

private def cantorBoolMemCode (b : Bool) (c : ℕ) : Bool :=
  if c = 0 then false else if c = 1 then !b else if c = 2 then b else true

private lemma cantorBoolMemCode_eq_true_iff {b : Bool} {c : ℕ} :
    cantorBoolMemCode b c = true ↔ b ∈ EffectiveRegularSpace.basisOpen (X := Bool) c := by
  rcases c with _ | _ | _ | c <;> cases b <;>
    simp [cantorBoolMemCode, basisOpen_bool_zero, basisOpen_bool_one, basisOpen_bool_two,
      basisOpen_bool_of_three_le]

private lemma primrec₂_cantorBoolMemCode : Primrec₂ cantorBoolMemCode :=
  (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const false) <|
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) (Primrec.not.comp Primrec.fst) <|
      Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 2))
        Primrec.fst (Primrec.const true)).to₂

private def boolListHas (b : Bool) (L : List ℕ) : Bool :=
  L.foldr (fun k acc ↦ cantorBoolMemCode b k || acc) false

private lemma primrec₂_boolListHas : Primrec₂ boolListHas :=
  (Primrec.list_foldr Primrec.snd (Primrec.const false)
    (Primrec.or.comp
      (primrec₂_cantorBoolMemCode.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).to₂

private lemma mem_biUnion_basisOpen_bool_iff (b : Bool) (L : List ℕ) :
    b ∈ (⋃ k ∈ L, EffectiveRegularSpace.basisOpen (X := Bool) k) ↔ boolListHas b L = true := by
  induction L with
  | nil => simp [boolListHas]
  | cons k L ih =>
    simp only [List.mem_cons, Set.mem_iUnion, boolListHas, List.foldr_cons, Bool.or_eq_true,
      cantorBoolMemCode_eq_true_iff] at ih ⊢
    exact ⟨fun ⟨m, hm, hbm⟩ ↦ hm.elim (fun heq ↦ Or.inl (heq ▸ hbm))
        (fun hmL ↦ Or.inr (ih.mp ⟨m, hmL, hbm⟩)),
      fun h ↦ h.elim (fun hk ↦ ⟨k, Or.inl rfl, hk⟩)
        (fun hL ↦ let ⟨m, hm, hbm⟩ := ih.mpr hL; ⟨m, Or.inr hm, hbm⟩)⟩

private lemma bernoulliMeasure_real_biUnion_basisOpen_bool (p : unitInterval) (L : List ℕ) :
    (ProbabilityTheory.bernoulliMeasure true false p).real
        (⋃ k ∈ L, EffectiveRegularSpace.basisOpen (X := Bool) k) =
      (if boolListHas false L then 1 - (p : ℝ) else 0) +
        (if boolListHas true L then (p : ℝ) else 0) := by
  let S := ⋃ k ∈ L, EffectiveRegularSpace.basisOpen (X := Bool) k
  have hF := mem_biUnion_basisOpen_bool_iff false L
  have hT := mem_biUnion_basisOpen_bool_iff true L
  cases hf : boolListHas false L <;> cases ht : boolListHas true L
  · have hS : S = ∅ := by
      ext b; cases b <;> [exact (by rw [hF, hf]; decide); exact (by rw [hT, ht]; decide)]
    simp [S, hS]
  · have hS : S = {true} := by
      ext b; cases b
      · simp [(by rw [hF, hf]; decide : false ∉ S)]
      · simp [(by rw [hT, ht] : true ∈ S)]
    simp [S, hS]
  · have hS : S = {false} := by
      ext b; cases b
      · simp [(by rw [hF, hf] : false ∈ S)]
      · simp [(by rw [hT, ht]; decide : true ∉ S)]
    simp [S, hS]
  · have hS : S = Set.univ := by
      ext b; cases b <;> [simp [(by rw [hF, hf] : false ∈ S)]; simp [(by rw [hT, ht] : true ∈ S)]]
    simp [S, hS, MeasureTheory.measureReal_def]

/-- Computability characterization of the single-bit Bernoulli measure on `Bool`. -/
theorem isComputableProbabilityMeasure_bernoulliMeasure_iff {p : unitInterval} :
    IsComputableProbabilityMeasure (ProbabilityTheory.bernoulliMeasure true false p) ↔
      cauchyRepReal.IsComputablePoint (p : ℝ) := by
  rw [isComputableProbabilityMeasure_iff]
  constructor
  · rintro ⟨hprob, hre⟩
    have hcomp := isComputableProbabilityMeasure_iff.mpr ⟨hprob, hre⟩
    exact isComputablePoint_of_left_one_sub
      (by simpa [bernoulliMeasure_real_singleton_true] using
        hcomp.isLeftComputableReal_measure_of_isSigma01 (isSigma01_bool {true}))
      (by simpa [bernoulliMeasure_real_singleton_false] using
        hcomp.isLeftComputableReal_measure_of_isSigma01 (isSigma01_bool {false}))
  · intro hp
    refine ⟨inferInstance, ?_⟩
    have hpL := isLeftComputableReal_iff_rePred_lt.mp
      (isLeftComputableReal_of_isComputablePoint hp)
    have h1mp : IsLeftComputableReal (1 - (p : ℝ)) := by
      have heq : ((1 : ℚ) : ℝ) + -(p : ℝ) = 1 - (p : ℝ) := by push_cast; ring
      exact heq ▸ (isLeftComputableReal_ratCast 1).add
        (isLeftComputableReal_neg_iff.mpr (isRightComputableReal_of_isComputablePoint hp))
    have h1mpL := isLeftComputableReal_iff_rePred_lt.mp h1mp
    have hrat : ∀ c : ℚ, REPred fun q : ℚ ↦ (q : ℝ) < (c : ℝ) := fun c ↦
      ((computablePred_comp computablePred_rat_lt
        ((Computable.id (α := ℚ)).pair (Computable.const c))).of_eq fun _ ↦ by norm_cast).to_re
    have hbool : ∀ b : Bool, Computable fun p : List ℕ × ℚ ↦ boolListHas b p.1 := fun b ↦
      primrec₂_boolListHas.to_comp.comp (Computable.const b)
        (Computable.fst (α := List ℕ) (β := ℚ))
    have hbT : ∀ b : Bool, ComputablePred fun p : List ℕ × ℚ ↦ boolListHas b p.1 = true :=
      fun b ↦ computablePred_eq_true (hbool b)
    have hbF : ∀ b : Bool, ComputablePred fun p : List ℕ × ℚ ↦ ¬ boolListHas b p.1 = true :=
      fun b ↦ (hbT b).not
    have hff := rePred_and (rePred_and (hbF false).to_re (hbF true).to_re)
      ((hrat 0).comp Computable.snd)
    have hft := rePred_and (rePred_and (hbF false).to_re (hbT true).to_re)
      (hpL.comp Computable.snd)
    have htf := rePred_and (rePred_and (hbT false).to_re (hbF true).to_re)
      (h1mpL.comp Computable.snd)
    have htt := rePred_and (rePred_and (hbT false).to_re (hbT true).to_re)
      ((hrat 1).comp Computable.snd)
    refine (rePred_or (rePred_or hff hft) (rePred_or htf htt)).of_eq fun ⟨L, q⟩ ↦ ?_
    rw [bernoulliMeasure_real_biUnion_basisOpen_bool]
    cases hf : boolListHas false L <;> cases ht : boolListHas true L <;> simp

private def cantorBasisCodeToWords (k : ℕ) : List (List Bool) :=
  match Denumerable.ofNat (Option (List (ℕ × ℕ))) k with
  | none => []
  | some L =>
    let N := L.foldr (fun p m ↦ max (p.1 + 1) m) 0
    (wordsOfLength N).filter fun σ ↦
      L.foldr (fun p acc ↦
        (match σ[p.1]? with | none => false | some b => cantorBoolMemCode b p.2) && acc) true

private lemma computable_cantorBasisCodeToWords : Computable cantorBasisCodeToWords := by
  have hmax : Primrec fun L : List (ℕ × ℕ) ↦ L.foldr (fun p m ↦ max (p.1 + 1) m) 0 :=
    Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.nat_max.comp
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd)).to₂
  have hsat : Primrec fun q : (List (ℕ × ℕ) × List Bool) × (ℕ × ℕ) × Bool ↦
      (Option.casesOn q.1.2[q.2.1.1]? false fun b ↦ cantorBoolMemCode b q.2.1.2) && q.2.2 :=
    Primrec.and.comp
      (Primrec.option_casesOn
        (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.const false)
        (primrec₂_cantorBoolMemCode.comp Primrec.snd
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).to₂)
      (Primrec.snd.comp Primrec.snd)
  have hall : Primrec₂ fun (L : List (ℕ × ℕ)) (σ : List Bool) ↦
      L.foldr (fun p acc ↦
        (Option.casesOn σ[p.1]? false fun b ↦ cantorBoolMemCode b p.2) && acc) true :=
    (Primrec.list_foldr Primrec.fst (Primrec.const true) hsat.to₂).to₂
  have hflt : Primrec₂ fun (L : List (ℕ × ℕ)) (σ : List Bool) ↦
      cond (L.foldr (fun p acc ↦
        (Option.casesOn σ[p.1]? false fun b ↦ cantorBoolMemCode b p.2) && acc) true)
        (some σ) (none : Option (List Bool)) :=
    (Primrec.cond (hall.comp Primrec.fst Primrec.snd)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
  have hsome : Primrec fun L : List (ℕ × ℕ) ↦
      (wordsOfLength (L.foldr (fun p m ↦ max (p.1 + 1) m) 0)).filterMap
        (fun σ ↦ cond (L.foldr (fun p acc ↦
          (Option.casesOn σ[p.1]? false fun b ↦ cantorBoolMemCode b p.2) && acc) true)
          (some σ) none) :=
    Primrec.listFilterMap (primrec_wordsOfLength.comp hmax) hflt
  refine (Primrec.option_casesOn (Primrec.ofNat (Option (List (ℕ × ℕ))))
    (Primrec.const ([] : List (List Bool))) (hsome.comp Primrec.snd).to₂).to_comp.of_eq
    fun k ↦ ?_
  dsimp only [cantorBasisCodeToWords]
  rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) k with _ | L
  · rfl
  · dsimp only
    induction wordsOfLength (L.foldr (fun p m ↦ max (p.1 + 1) m) 0) with
    | nil => rfl
    | cons σ M ih =>
      have heq : (L.foldr (fun p acc ↦
          (Option.casesOn σ[p.1]? false fun b ↦ cantorBoolMemCode b p.2) && acc) true) =
          (L.foldr (fun p acc ↦
            (match σ[p.1]? with | none => false | some b => cantorBoolMemCode b p.2) && acc)
            true) := by
        congr 1; funext p acc; rcases σ[p.1]? with _ | b <;> rfl
      simp only [List.filterMap_cons, List.filter_cons, ih]
      cases h : L.foldr (fun p acc ↦
        (match σ[p.1]? with | none => false | some b => cantorBoolMemCode b p.2) && acc) true
      · simp [heq, h]
      · simp [heq, h]

private lemma basisOpen_eq_biUnion_cantorBasisCodeToWords (k : ℕ) :
    EffectiveRegularSpace.basisOpen (X := ℕ → Bool) k =
      ⋃ σ ∈ cantorBasisCodeToWords k, PiNat.wordCylinder σ := by
  dsimp only [cantorBasisCodeToWords]
  rcases hk : Denumerable.ofNat (Option (List (ℕ × ℕ))) k with _ | L
  · rw [basisOpen_piNat_none Bool hk]; simp
  · rw [basisOpen_piNat_some Bool hk]
    set N := L.foldr (fun p m ↦ max (p.1 + 1) m) 0 with hN_def
    have hltN : ∀ p ∈ L, p.1 < N := by
      rw [hN_def]; clear hN_def N hk; induction L with
      | nil => simp
      | cons _ L ih =>
        intro q hq; rcases List.mem_cons.mp hq with rfl | hqL
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self q.1) (le_max_left _ _)
        · exact (ih q hqL).trans_le (le_max_right _ _)
    have hfold_iff : ∀ (M : List (ℕ × ℕ)) (σ : List Bool),
        M.foldr (fun p acc ↦
          (match σ[p.1]? with | none => false | some b => cantorBoolMemCode b p.2) && acc)
            true = true ↔
          ∀ p ∈ M, (match σ[p.1]? with
            | none => false | some b => cantorBoolMemCode b p.2) = true := fun M σ ↦ by
      induction M with | nil => simp | cons p M ih => simp [ih]
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_filter,
      mem_wordsOfLength, hfold_iff, exists_prop]
    refine ⟨fun hx ↦ ⟨prefixWord x N, ⟨length_prefixWord x N, fun p hp ↦ ?_⟩,
        prefixWord_self_mem_wordCylinder x N⟩, fun ⟨σ, ⟨hlen, hsat⟩, hxσ⟩ p hp ↦ ?_⟩
    · have hpN : p.1 < (prefixWord x N).length := by rw [length_prefixWord]; exact hltN p hp
      rw [List.getElem?_eq_getElem hpN, getElem_prefixWord, cantorBoolMemCode_eq_true_iff]
      exact hx p hp
    · have hpσ : p.1 < σ.length := hlen.symm ▸ hltN p hp
      have hs := hsat p hp; rw [List.getElem?_eq_getElem hpσ, cantorBoolMemCode_eq_true_iff] at hs
      exact (PiNat.mem_wordCylinder_iff.mp hxσ p.1 hpσ) ▸ hs

private def cantorWordsOfList (L : List ℕ) : List (List Bool) :=
  L.foldr (fun k acc ↦ cantorBasisCodeToWords k ++ acc) []

private lemma computable_cantorWordsOfList : Computable cantorWordsOfList :=
  computable_list_foldr (Computable.id (α := List ℕ)) (Computable.const ([] : List (List Bool)))
    (Computable.list_append.comp
      (computable_cantorBasisCodeToWords.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂

private lemma biUnion_basisOpen_eq_biUnion_cantorWordsOfList (L : List ℕ) :
    (⋃ k ∈ L, EffectiveRegularSpace.basisOpen (X := ℕ → Bool) k) =
      ⋃ σ ∈ cantorWordsOfList L, PiNat.wordCylinder σ := by
  induction L with
  | nil => simp [cantorWordsOfList]
  | cons k L ih =>
    simp only [cantorWordsOfList, List.mem_cons, Set.iUnion_iUnion_eq_left, List.foldr_cons,
      List.mem_append, Set.iUnion_or, Set.iUnion_union_distrib, ih,
      basisOpen_eq_biUnion_cantorBasisCodeToWords k]

private def cantorDisjointWords (L : List ℕ) : List (List Bool) :=
  coveredWordsOfLength (cantorWordsOfList L) (maxLenList (cantorWordsOfList L))

private lemma computable_cantorDisjointWords : Computable cantorDisjointWords :=
  primrec_coveredWordsOfLength.to_comp.comp computable_cantorWordsOfList
    (primrec_maxLenList.to_comp.comp computable_cantorWordsOfList)

private def cantorWordPoly (q : ℚ) (L : List ℕ) : ℚ :=
  (cantorDisjointWords L).foldr
    (fun σ acc ↦ q ^ (σ.count true) * (1 - q) ^ (σ.count false) + acc) 0

private lemma computable_list_bool_count (b : Bool) :
    Computable (fun σ : List Bool ↦ σ.count b) := by
  have hb0 : Primrec fun q : List Bool × (Bool × ℕ) ↦ q.2.1 := Primrec.fst.comp Primrec.snd
  have hacc : Primrec fun q : List Bool × (Bool × ℕ) ↦ q.2.2 := Primrec.snd.comp Primrec.snd
  have hstep := Primrec.cond (Primrec.eq.decide.comp hb0 (Primrec.const b))
    (Primrec.succ.comp hacc) hacc
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep.to₂).to_comp.of_eq fun σ ↦ ?_
  induction σ with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [id] at ih ⊢; rw [List.foldr_cons, ih]; cases x <;> cases b <;> simp

private lemma computable_cantorWordPoly : Computable₂ cantorWordPoly := by
  have hq : Computable fun p : (ℚ × List ℕ) × (List Bool × ℚ) ↦ p.1.1 :=
    Computable.fst.comp Computable.fst
  have hσ : Computable fun p : (ℚ × List ℕ) × (List Bool × ℚ) ↦ p.2.1 :=
    Computable.fst.comp Computable.snd
  have h1q : Computable fun p : (ℚ × List ℕ) × (List Bool × ℚ) ↦ 1 - p.1.1 :=
    computable_rat_sub.comp (Computable.const (1 : ℚ)) hq
  have hp1 := computable_rat_pow.comp hq ((computable_list_bool_count true).comp hσ)
  have hp2 := computable_rat_pow.comp h1q ((computable_list_bool_count false).comp hσ)
  have hstep : Computable₂ fun (ql : ℚ × List ℕ) (sa : List Bool × ℚ) ↦
      ql.1 ^ (sa.1.count true) * (1 - ql.1) ^ (sa.1.count false) + sa.2 :=
    (computable_rat_add.comp (computable_rat_mul.comp hp1 hp2)
      (Computable.snd.comp Computable.snd)).to₂
  exact (computable_list_foldr
    (computable_cantorDisjointWords.comp (Computable.snd (α := ℚ) (β := List ℕ)))
    (Computable.const (0 : ℚ)) hstep).to₂

private lemma count_true_add_count_false (σ : List Bool) :
    σ.count true + σ.count false = σ.length := by
  induction σ with | nil => simp | cons b σ ih => cases b <;> simp <;> omega

private lemma foldr_add_eq_sum_toFinset {α : Type*} [DecidableEq α] (f : α → ℝ)
    {M : List α} (hM : M.Nodup) : M.foldr (fun x acc ↦ f x + acc) 0 = ∑ x ∈ M.toFinset, f x := by
  induction M with
  | nil => simp
  | cons a M ih =>
    rcases List.nodup_cons.mp hM with ⟨ha, hM'⟩
    rw [List.foldr_cons, List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr ha),
      ih hM']

private lemma bernoulliProductMeasure_real_biUnion_basisOpen (p : unitInterval) (L : List ℕ) :
    (bernoulliProductMeasure p).real
        (⋃ k ∈ L, EffectiveRegularSpace.basisOpen (X := ℕ → Bool) k) =
      ∑ σ ∈ (cantorDisjointWords L).toFinset,
        (p : ℝ) ^ (σ.count true) * (1 - (p : ℝ)) ^ (σ.count false) := by
  have := instIsProbabilityMeasureBernoulliProductMeasure p
  rw [biUnion_basisOpen_eq_biUnion_cantorWordsOfList,
    biUnion_wordCylinder_eq_coveredWordsOfLength_maxLenList]
  change (bernoulliProductMeasure p).real (⋃ σ ∈ cantorDisjointWords L, PiNat.wordCylinder σ) = _
  have hEq : (⋃ σ ∈ cantorDisjointWords L, PiNat.wordCylinder σ) =
      ⋃ σ ∈ (cantorDisjointWords L).toFinset, PiNat.wordCylinder σ := by ext X; simp
  rw [hEq, MeasureTheory.measureReal_biUnion_finset]
  · exact Finset.sum_congr rfl fun σ _ ↦ bernoulliProductMeasure_real_wordCylinder p σ
  · intro σ₁ hσ₁ σ₂ hσ₂ hne
    have hpf := isPrefixFree_coveredWordsOfLength (cantorWordsOfList L)
      (maxLenList (cantorWordsOfList L))
    exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦
      h.elim (fun h1 ↦ hne (hpf σ₁ (List.mem_toFinset.mp hσ₁) σ₂ (List.mem_toFinset.mp hσ₂) h1))
        (fun h2 ↦ hne (hpf σ₂ (List.mem_toFinset.mp hσ₂) σ₁ (List.mem_toFinset.mp hσ₁) h2).symm)
  · exact fun σ _ ↦ PiNat.measurableSet_wordCylinder σ

private lemma abs_pow_sub_pow_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxy : |x - y| ≤ 1) (n : ℕ) : |x ^ n - y ^ n| ≤ (n : ℝ) * 2 ^ n * |x - y| := by
  have hy2 : |y| ≤ 2 := by
    have h1 : |y| = |(y - x) + x| := by ring_nf
    calc |y| ≤ |y - x| + |x| := h1 ▸ abs_add_le (y - x) x
      _ = |x - y| + |x| := by rw [abs_sub_comm]
      _ ≤ 1 + 1 := add_le_add hxy (abs_le.mpr ⟨by linarith, hx1⟩)
      _ = 2 := by norm_num
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n by ring]
    calc |x * (x ^ n - y ^ n) + (x - y) * y ^ n|
        ≤ |x| * |x ^ n - y ^ n| + |x - y| * |y ^ n| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ 1 * ((n : ℝ) * 2 ^ n * |x - y|) + |x - y| * 2 ^ n :=
          add_le_add (mul_le_mul (abs_le.mpr ⟨by linarith, hx1⟩) ih (abs_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_left
              (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy2 n) (abs_nonneg _))
      _ = ((n + 1 : ℕ) : ℝ) * 2 ^ n * |x - y| := by push_cast; ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * 2 ^ (n + 1) * |x - y| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) (Nat.cast_nonneg _)) (abs_nonneg _)

private lemma abs_bernoulliTerm_sub_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxy : |x - y| ≤ 1) (a b : ℕ) :
    |x ^ a * (1 - x) ^ b - y ^ a * (1 - y) ^ b| ≤
      ((a + b : ℕ) : ℝ) * 2 ^ (a + b) * |x - y| := by
  have h1xy : |(1 - x) - (1 - y)| ≤ 1 := by
    simpa [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg, abs_sub_comm] using hxy
  have h1x0 : 0 ≤ 1 - x := sub_nonneg.mpr hx1; have h1x1 : 1 - x ≤ 1 := sub_le_self _ hx0
  have ha := abs_pow_sub_pow_le hx0 hx1 hxy a
  have hb := abs_pow_sub_pow_le h1x0 h1x1 h1xy b
  rw [show |(1 - x) - (1 - y)| = |x - y| by rw [← abs_neg]; congr 1; ring] at hb
  have hy2 : |y| ≤ 2 := by
    calc |y| = |(y - x) + x| := by ring_nf
      _ ≤ |x - y| + |x| := (abs_add_le (y - x) x).trans (by rw [abs_sub_comm])
      _ ≤ 2 := by linarith [abs_le.mpr ⟨by linarith, hx1⟩]
  rw [show x ^ a * (1 - x) ^ b - y ^ a * (1 - y) ^ b =
    (x ^ a - y ^ a) * (1 - x) ^ b + y ^ a * ((1 - x) ^ b - (1 - y) ^ b) by ring]
  calc |(x ^ a - y ^ a) * (1 - x) ^ b + y ^ a * ((1 - x) ^ b - (1 - y) ^ b)|
      ≤ |x ^ a - y ^ a| * |(1 - x) ^ b| + |y ^ a| * |(1 - x) ^ b - (1 - y) ^ b| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ ((a : ℝ) * 2 ^ a * |x - y|) * 1 + 2 ^ a * ((b : ℝ) * 2 ^ b * |x - y|) :=
        add_le_add
          (mul_le_mul ha (abs_le.mpr ⟨by linarith [pow_nonneg h1x0 b], pow_le_one₀ h1x0 h1x1⟩)
            (abs_nonneg _) (by positivity))
          (mul_le_mul (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy2 a) hb
            (abs_nonneg _) (by positivity))
    _ = ((a : ℝ) * 2 ^ a + (b : ℝ) * 2 ^ (a + b)) * |x - y| := by rw [pow_add]; ring
    _ ≤ ((a : ℝ) * 2 ^ (a + b) + (b : ℝ) * 2 ^ (a + b)) * |x - y| :=
        mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right a b)) (Nat.cast_nonneg _)) le_rfl)
          (abs_nonneg _)
    _ = ((a + b : ℕ) : ℝ) * 2 ^ (a + b) * |x - y| := by push_cast; ring

private lemma cantorWordPoly_cast (q : ℚ) (L : List ℕ) :
    (cantorWordPoly q L : ℝ) = ∑ σ ∈ (cantorDisjointWords L).toFinset,
      (q : ℝ) ^ (σ.count true) * (1 - (q : ℝ)) ^ (σ.count false) := by
  have hnodup : (cantorDisjointWords L).Nodup := nodup_coveredWordsOfLength _ _
  rw [← foldr_add_eq_sum_toFinset _ hnodup]
  dsimp only [cantorWordPoly]
  induction cantorDisjointWords L with
  | nil => simp
  | cons σ M ih => simp only [List.foldr_cons, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_sub, Rat.cast_one, ih]

private lemma abs_measureReal_sub_cantorWordPoly_le (p : unitInterval) {q : ℚ}
    (hpq : |(p : ℝ) - (q : ℝ)| ≤ 1) (L : List ℕ) :
    |(bernoulliProductMeasure p).real
        (⋃ k ∈ L, EffectiveRegularSpace.basisOpen (X := ℕ → Bool) k) -
        (cantorWordPoly q L : ℝ)| ≤
      (((cantorDisjointWords L).length * maxLenList (cantorWordsOfList L) *
          2 ^ maxLenList (cantorWordsOfList L) : ℕ) : ℝ) *
        |(p : ℝ) - (q : ℝ)| := by
  let C := cantorDisjointWords L; let N := maxLenList (cantorWordsOfList L)
  have hnodup : C.Nodup := nodup_coveredWordsOfLength _ _
  have hlen : ∀ σ ∈ C, σ.length = N := fun σ hσ ↦ length_mem_coveredWordsOfLength hσ
  rw [bernoulliProductMeasure_real_biUnion_basisOpen, cantorWordPoly_cast]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σ ∈ C.toFinset,
        |(p : ℝ) ^ (σ.count true) * (1 - (p : ℝ)) ^ (σ.count false) -
          (q : ℝ) ^ (σ.count true) * (1 - (q : ℝ)) ^ (σ.count false)|
      ≤ ∑ _σ ∈ C.toFinset, (N : ℝ) * 2 ^ N * |(p : ℝ) - (q : ℝ)| := by
        refine Finset.sum_le_sum fun σ hσ ↦ ?_
        have hterm := abs_bernoulliTerm_sub_le p.2.1 p.2.2 hpq (σ.count true) (σ.count false)
        rwa [count_true_add_count_false, hlen σ (List.mem_toFinset.mp hσ)] at hterm
    _ = ((C.length * N * 2 ^ N : ℕ) : ℝ) * |(p : ℝ) - (q : ℝ)| := by
        rw [Finset.sum_const, List.toFinset_card_of_nodup hnodup, nsmul_eq_mul]; push_cast; ring

/-- Computability characterization of the Bernoulli product measure on Cantor space `ℕ → Bool`. -/
theorem isComputableProbabilityMeasure_bernoulliProductMeasure_iff {p : unitInterval} :
    IsComputableProbabilityMeasure (bernoulliProductMeasure p) ↔
      cauchyRepReal.IsComputablePoint (p : ℝ) := by
  rw [isComputableProbabilityMeasure_iff]
  constructor
  · rintro ⟨hprob, hre⟩
    have hcomp := isComputableProbabilityMeasure_iff.mpr ⟨hprob, hre⟩
    have hT_eq : EffectiveRegularSpace.basisOpen (X := ℕ → Bool) (singleCoordBasisCode 0 2) =
        PiNat.wordCylinder [true] := by
      rw [basisOpen_singleCoordBasisCode, basisOpen_bool_two]; ext y
      simp [PiNat.mem_wordCylinder_iff]
    have hF_eq : EffectiveRegularSpace.basisOpen (X := ℕ → Bool) (singleCoordBasisCode 0 1) =
        PiNat.wordCylinder [false] := by
      rw [basisOpen_singleCoordBasisCode, basisOpen_bool_one]; ext y
      simp [PiNat.mem_wordCylinder_iff]
    have hT : IsLeftComputableReal (p : ℝ) := by
      simpa [hT_eq] using
        hcomp.isLeftComputableReal_measure_of_isSigma01
          (isSigma01_basisOpen (singleCoordBasisCode 0 2))
    have hF : IsLeftComputableReal (1 - (p : ℝ)) := by
      simpa [hF_eq] using
        hcomp.isLeftComputableReal_measure_of_isSigma01
          (isSigma01_basisOpen (singleCoordBasisCode 0 1))
    exact isComputablePoint_of_left_one_sub hT hF
  · intro hp
    refine ⟨inferInstance, ?_⟩
    obtain ⟨r, hr_comp, hr_mem⟩ := Weihrauch.Representation.isComputablePoint_iff.mp hp
    let φ : ℕ → ℚ := fun n ↦ Denumerable.ofNat ℚ (r n)
    have hφ_comp : Computable φ := (Computable.ofNat ℚ).comp hr_comp
    have hφ_err : ∀ n : ℕ, |(p : ℝ) - (φ n : ℝ)| ≤ (2 : ℝ)⁻¹ ^ n := fun n ↦ by
      have herr := abs_sub_ofNat_le_of_mem_cauchyRepReal hr_mem n
      rwa [zpow_neg, zpow_natCast, ← inv_pow] at herr
    let scale : List ℕ → ℕ := fun L ↦
      (cantorDisjointWords L).length * maxLenList (cantorWordsOfList L) *
        2 ^ maxLenList (cantorWordsOfList L)
    have hscale : Computable scale := by
      have hN : Computable fun L : List ℕ ↦ maxLenList (cantorWordsOfList L) :=
        primrec_maxLenList.to_comp.comp computable_cantorWordsOfList
      have hpow : Computable fun L : List ℕ ↦ 2 ^ maxLenList (cantorWordsOfList L) :=
        computable_two_pow.comp hN
      exact Primrec.nat_mul.to_comp.comp
        (Primrec.nat_mul.to_comp.comp
          (Computable.list_length.comp computable_cantorDisjointWords) hN)
        hpow
    let errQ : List ℕ → ℕ → ℚ := fun L n ↦ (scale L : ℚ) * (2⁻¹ : ℚ) ^ n
    have herrQ : Computable₂ errQ :=
      (computable_rat_mul.comp
        (computable_rat_ofNat.comp (hscale.comp (Computable.fst (α := List ℕ) (β := ℕ))))
        (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ))
          (Computable.snd (α := List ℕ) (β := ℕ)))).to₂
    have hpred : ComputablePred fun z : (List ℕ × ℚ) × ℕ ↦
        z.1.2 + errQ z.1.1 z.2 < cantorWordPoly (φ z.2) z.1.1 :=
      computablePred_comp computablePred_rat_lt <|
        (computable_rat_add.comp (Computable.snd.comp Computable.fst)
          (herrQ.comp (Computable.fst.comp Computable.fst) Computable.snd)).pair
          (computable_cantorWordPoly.comp (hφ_comp.comp Computable.snd)
            (Computable.fst.comp Computable.fst))
    refine (ComputablePred.rePred_exists
      (p := fun (Lq : List ℕ × ℚ) (n : ℕ) ↦ Lq.2 + errQ Lq.1 n < cantorWordPoly (φ n) Lq.1)
      hpred).of_eq fun ⟨L, q⟩ ↦ ?_
    let val := (bernoulliProductMeasure p).real
      (⋃ k ∈ L, EffectiveRegularSpace.basisOpen (X := ℕ → Bool) k)
    have herr_bnd : ∀ n : ℕ, |val - (cantorWordPoly (φ n) L : ℝ)| ≤ (errQ L n : ℝ) := fun n ↦ by
      have hpq1 : |(p : ℝ) - (φ n : ℝ)| ≤ 1 :=
        (hφ_err n).trans (pow_le_one₀ (by norm_num) (by norm_num))
      have h1 := (abs_measureReal_sub_cantorWordPoly_le p hpq1 L).trans
        (mul_le_mul_of_nonneg_left (hφ_err n) (Nat.cast_nonneg _))
      simpa [val, errQ, scale, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_inv]
        using h1
    constructor
    · rintro ⟨n, hn⟩
      have hnR : (q : ℝ) + (errQ L n : ℝ) < (cantorWordPoly (φ n) L : ℝ) := by exact_mod_cast hn
      linarith [(abs_le.mp (herr_bnd n)).1]
    · intro hlt
      have htend : Filter.Tendsto (fun n ↦ (2 : ℝ) * (errQ L n : ℝ)) Filter.atTop (nhds 0) := by
        have ht : Filter.Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa [errQ, mul_assoc] using ht.const_mul ((2 : ℝ) * (scale L : ℝ))
      obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (sub_pos.mpr hlt))).exists
      have hbnd := (abs_le.mp (herr_bnd n)).2
      dsimp only [val] at hbnd
      have hlt_real : (q : ℝ) + (errQ L n : ℝ) < (cantorWordPoly (φ n) L : ℝ) := by
        dsimp only at hn; linarith
      exact ⟨n, Rat.cast_lt (K := ℝ).mp (by push_cast; exact hlt_real)⟩

/-- `fairCoinMeasure` is a computable probability measure on Cantor space `ℕ → Bool`. -/
theorem isComputableProbabilityMeasure_fairCoinMeasure :
    IsComputableProbabilityMeasure fairCoinMeasure := by
  rw [← bernoulliProductMeasure_half_eq_fairCoinMeasure,
    isComputableProbabilityMeasure_bernoulliProductMeasure_iff]
  have hhalf : ((⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval) : ℝ) =
      ((1 / 2 : ℚ) : ℝ) := by norm_num
  rw [hhalf]; exact isComputablePoint_cauchyRepReal_rat (1 / 2)

/-- Under `fairCoinMeasure`, `IsMeasureMLTest fairCoinMeasure V` equals `IsMartinLofTest V`. -/
theorem isMeasureMLTest_fairCoinMeasure_iff {V : ℕ → Set (ℕ → Bool)} :
    IsMeasureMLTest fairCoinMeasure V ↔ IsMartinLofTest V := by
  rw [isMeasureMLTest_iff, isMartinLofTest_iff, isUniformSigma01_iff_isUniformCEOpenSeq]

/-- Under `fairCoinMeasure`, `IsMeasureMLRandom fairCoinMeasure X` equals
`IsMartinLofRandom X`. -/
theorem isMeasureMLRandom_fairCoinMeasure_iff {X : ℕ → Bool} :
    IsMeasureMLRandom fairCoinMeasure X ↔ IsMartinLofRandom X := by
  simp only [isMeasureMLRandom_iff, isMartinLofRandom_iff, isMeasureMLTest_fairCoinMeasure_iff]

/-- Non-vacuity witness: there exists `p` whose Bernoulli product measure is computable. -/
theorem exists_isComputableProbabilityMeasure_cantor :
    ∃ p : unitInterval, IsComputableProbabilityMeasure (bernoulliProductMeasure p) :=
  ⟨⟨1 / 2, by constructor <;> norm_num⟩, isComputableProbabilityMeasure_fairCoinMeasure⟩

/-- Sharpness witness: there exists `p` whose Bernoulli product measure is not computable. -/
theorem exists_not_isComputableProbabilityMeasure_cantor :
    ∃ p : unitInterval, ¬ IsComputableProbabilityMeasure (bernoulliProductMeasure p) := by
  obtain ⟨x, hx⟩ := exists_not_isComputablePoint_cauchyRepReal
  let y : ℝ := (1 / 2 : ℝ) + (1 / 2 : ℝ) * (x - (⌊x⌋ : ℝ))
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith [Int.floor_le x]
  have hy1 : y ≤ 1 := by dsimp only [y]; linarith [Int.lt_floor_add_one x]
  refine ⟨⟨y, hy0, hy1⟩, fun hcomp ↦ hx ?_⟩
  have hy_comp := isComputableProbabilityMeasure_bernoulliProductMeasure_iff.mp hcomp
  have hx_eq : x = ((⌊x⌋ : ℚ) : ℝ) + ((2 : ℚ) : ℝ) * y - ((1 : ℚ) : ℝ) := by
    dsimp only [y]; push_cast; ring
  rw [hx_eq, ← mem_computableRealSubring_iff]
  exact computableRealSubring.sub_mem
    (computableRealSubring.add_mem
      (mem_computableRealSubring_iff.mpr (isComputablePoint_cauchyRepReal_rat _))
      (computableRealSubring.mul_mem
        (mem_computableRealSubring_iff.mpr (isComputablePoint_cauchyRepReal_rat _))
        (mem_computableRealSubring_iff.mpr hy_comp)))
    (mem_computableRealSubring_iff.mpr (isComputablePoint_cauchyRepReal_rat _))

/-- Existence witness: every Bernoulli product measure admits a random binary sequence. -/
theorem exists_isMeasureMLRandom_bernoulli (p : unitInterval) :
    ∃ X : ℕ → Bool, IsMeasureMLRandom (bernoulliProductMeasure p) X :=
  exists_isMeasureMLRandom (bernoulliProductMeasure p)

/-- Non-tautology witness: some binary sequence is not `fairCoinMeasure`-Martin-Löf random. -/
theorem exists_not_isMeasureMLRandom_fairCoin :
    ∃ X : ℕ → Bool, ¬ IsMeasureMLRandom fairCoinMeasure X := by
  obtain ⟨X, hX⟩ := exists_not_isMartinLofRandom
  exact ⟨X, fun h ↦ hX (isMeasureMLRandom_fairCoinMeasure_iff.mp h)⟩

end CantorAndBernoulliMeasures

section SubsequenceInvariance

private def pullBasisCode (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  Encodable.encode <|
    (Denumerable.ofNat (Option (List (ℕ × ℕ))) k).map
      (List.map fun p : ℕ × ℕ ↦ (f p.1, p.2))

private lemma computable_pullBasisCode {f : ℕ → ℕ} (hf : Computable f) :
    Computable (pullBasisCode f) := by
  have hmap : Computable fun L : List (ℕ × ℕ) ↦ L.map fun p : ℕ × ℕ ↦ (f p.1, p.2) :=
    computable_list_map Computable.id
      ((hf.comp (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd)).to₂
  exact Computable.encode.comp
    (Computable.option_map (Computable.ofNat (Option (List (ℕ × ℕ))))
      (hmap.comp Computable.snd).to₂)

private lemma preimage_basisOpen_piNat (Y : Type*) [TopologicalSpace Y] [EffectiveRegularSpace Y]
    (f : ℕ → ℕ) (k : ℕ) :
    (fun y : ℕ → Y ↦ fun n ↦ y (f n)) ⁻¹' EffectiveRegularSpace.basisOpen (X := ℕ → Y) k =
      EffectiveRegularSpace.basisOpen (X := ℕ → Y) (pullBasisCode f k) := by
  dsimp only [pullBasisCode]
  rcases hk : Denumerable.ofNat (Option (List (ℕ × ℕ))) k with _ | L
  · simp only [Option.map_none]
    rw [basisOpen_piNat_none Y hk, basisOpen_piNat_none Y (Denumerable.ofNat_encode _),
      Set.preimage_empty]
  · simp only [Option.map_some]
    rw [basisOpen_piNat_some Y hk, basisOpen_piNat_some Y (Denumerable.ofNat_encode _)]
    ext y; simp only [Set.mem_preimage, Set.mem_iInter, List.mem_map, Set.mem_ofPred_eq]
    exact ⟨fun h _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ h p hp,
      fun h p hp ↦ h (f p.1, p.2) ⟨p, hp, rfl⟩⟩

/-- Pulling back a uniformly `\Sigma^0_1` family on `ℕ → Y` along computable coordinate selection
`fun y n ↦ y (f n)` yields a uniformly `\Sigma^0_1` family. -/
theorem isUniformSigma01_preimage_comp_of_computable
    {Y ι : Type*} [TopologicalSpace Y] [EffectiveRegularSpace Y] [Primcodable ι]
    {U : ι → Set (ℕ → Y)} (hU : IsUniformSigma01 U) {f : ℕ → ℕ} (hf : Computable f) :
    IsUniformSigma01 (fun i ↦ (fun y : ℕ → Y ↦ fun n ↦ y (f n)) ⁻¹' U i) := by
  obtain ⟨R, hR, hEq⟩ := isUniformSigma01_iff.mp hU
  have heq_code : ComputablePred fun q : (ι × ℕ) × ℕ ↦ pullBasisCode f q.2 = q.1.2 :=
    computablePred_encode_eq ((computable_pullBasisCode hf).comp Computable.snd)
      (Computable.snd.comp Computable.fst)
  have hbody : REPred fun q : (ι × ℕ) × ℕ ↦ R (q.1.1, q.2) ∧ pullBasisCode f q.2 = q.1.2 :=
    rePred_and (hR.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)) heq_code.to_re
  refine isUniformSigma01_iff.mpr
    ⟨fun p : ι × ℕ ↦ ∃ k : ℕ, R (p.1, k) ∧ pullBasisCode f k = p.2,
      rePred_exists hbody, fun i ↦ ?_⟩
  rw [hEq i, Set.preimage_iUnion₂]
  simp_rw [preimage_basisOpen_piNat Y f]
  ext y; simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨k, hk, hyk⟩ ↦ ⟨pullBasisCode f k, ⟨k, hk, rfl⟩, hyk⟩,
    fun ⟨_, ⟨k, hk, rfl⟩, hyk⟩ ↦ ⟨k, hk, hyk⟩⟩

/-- Pulling back a `\Sigma^0_1` subset of `ℕ → Y` along computable coordinate selection
`fun y n ↦ y (f n)` preserves `\Sigma^0_1`-ness. -/
theorem isSigma01_preimage_comp_of_computable
    {Y : Type*} [TopologicalSpace Y] [EffectiveRegularSpace Y]
    {U : Set (ℕ → Y)} (hU : IsSigma01 U) {f : ℕ → ℕ} (hf : Computable f) :
    IsSigma01 ((fun y : ℕ → Y ↦ fun n ↦ y (f n)) ⁻¹' U) := by
  obtain ⟨R, hR, hEq⟩ := isSigma01_iff.mp hU
  have hUnif : IsUniformSigma01 (fun _ : Unit ↦ U) :=
    isUniformSigma01_iff.mpr ⟨fun p ↦ R p.2, hR.comp Computable.snd, fun _ ↦ hEq⟩
  exact (isUniformSigma01_preimage_comp_of_computable hUnif hf).isSigma01 ()

/-- Any injective coordinate selection `f : ℕ → ℕ` preserves `bernoulliProductMeasure p`. -/
theorem bernoulliProductMeasure_map_comp_of_injective (p : unitInterval)
    {f : ℕ → ℕ} (hf : Function.Injective f) :
    (bernoulliProductMeasure p).map (fun X n ↦ X (f n)) = bernoulliProductMeasure p := by
  rw [bernoulliProductMeasure_def, MeasureTheory.Measure.map_infinitePi_infinitePi_of_inj hf]

/-- Pulling back a `(bernoulliProductMeasure p)`-Martin-Löf test along a computable injective
coordinate selection `f : ℕ → ℕ` yields a `(bernoulliProductMeasure p)`-Martin-Löf test. -/
theorem isMeasureMLTest_preimage_comp_of_computable_injective (p : unitInterval)
    {f : ℕ → ℕ} (hf : Computable f) (hf_inj : Function.Injective f)
    {V : ℕ → Set (ℕ → Bool)} (hV : IsMeasureMLTest (bernoulliProductMeasure p) V) :
    IsMeasureMLTest (bernoulliProductMeasure p) (fun m ↦ (fun X n ↦ X (f n)) ⁻¹' V m) := by
  refine isMeasureMLTest_iff.mpr
    ⟨isUniformSigma01_preimage_comp_of_computable hV.isUniformSigma01 hf, fun m ↦ ?_⟩
  have hmeas : Measurable (fun X : ℕ → Bool ↦ fun n ↦ X (f n)) :=
    Measurable.of_eval fun n ↦ measurable_pi_apply (f n)
  rw [← MeasureTheory.Measure.map_apply hmeas (hV.measurableSet m),
    bernoulliProductMeasure_map_comp_of_injective p hf_inj]
  exact hV.measure_le m

/-- Computable injective subsequence invariance for Bernoulli product measures: if `X` is
`(bernoulliProductMeasure p)`-Martin-Löf random and `f : ℕ → ℕ` is computable and injective,
then `fun n ↦ X (f n)` is `(bernoulliProductMeasure p)`-Martin-Löf random. -/
theorem IsMeasureMLRandom.comp_of_computable_injective {p : unitInterval} {X : ℕ → Bool}
    (hX : IsMeasureMLRandom (bernoulliProductMeasure p) X) {f : ℕ → ℕ}
    (hf : Computable f) (hf_inj : Function.Injective f) :
    IsMeasureMLRandom (bernoulliProductMeasure p) (fun n ↦ X (f n)) := by
  rw [isMeasureMLRandom_iff] at hX ⊢
  intro V hV hmem
  refine hX _ (isMeasureMLTest_preimage_comp_of_computable_injective p hf hf_inj hV) ?_
  simpa [Set.mem_iInter] using hmem

/-- Computable strictly monotone subsequence invariance for Bernoulli product measures. -/
theorem IsMeasureMLRandom.comp_of_computable_strictMono {p : unitInterval} {X : ℕ → Bool}
    (hX : IsMeasureMLRandom (bernoulliProductMeasure p) X) {f : ℕ → ℕ}
    (hf : Computable f) (hf_mono : StrictMono f) :
    IsMeasureMLRandom (bernoulliProductMeasure p) (fun n ↦ X (f n)) :=
  hX.comp_of_computable_injective hf hf_mono.injective

/-- Computable injective subsequence invariance for fair-coin Martin-Löf randomness. -/
theorem IsMartinLofRandom.comp_of_computable_injective {X : ℕ → Bool}
    (hX : IsMartinLofRandom X) {f : ℕ → ℕ} (hf : Computable f) (hf_inj : Function.Injective f) :
    IsMartinLofRandom (fun n ↦ X (f n)) := by
  rw [← isMeasureMLRandom_fairCoinMeasure_iff,
    ← bernoulliProductMeasure_half_eq_fairCoinMeasure] at hX ⊢
  exact hX.comp_of_computable_injective hf hf_inj

/-- Computable strictly monotone subsequence invariance for fair-coin Martin-Löf randomness. -/
theorem IsMartinLofRandom.comp_of_computable_strictMono {X : ℕ → Bool}
    (hX : IsMartinLofRandom X) {f : ℕ → ℕ} (hf : Computable f) (hf_mono : StrictMono f) :
    IsMartinLofRandom (fun n ↦ X (f n)) :=
  hX.comp_of_computable_injective hf hf_mono.injective

/-- Positive witness: some Martin-Löf random sequence remains random on its even-indexed
subsequence `fun n ↦ X (2 * n)`. -/
theorem exists_isMartinLofRandom_comp_even :
    ∃ X : ℕ → Bool, IsMartinLofRandom X ∧ IsMartinLofRandom (fun n ↦ X (2 * n)) := by
  obtain ⟨X, hX⟩ := exists_isMartinLofRandom
  exact ⟨X, hX, hX.comp_of_computable_strictMono
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
    (fun _ _ h ↦ by omega)⟩

/-- Sharpness witness (injectivity required): a computable non-injective map need not preserve
Martin-Löf randomness. -/
theorem exists_isMartinLofRandom_and_not_isMartinLofRandom_comp_computable :
    ∃ (X : ℕ → Bool) (f : ℕ → ℕ),
      IsMartinLofRandom X ∧ Computable f ∧ ¬ IsMartinLofRandom (fun n ↦ X (f n)) := by
  obtain ⟨X, hX⟩ := exists_isMartinLofRandom
  exact ⟨X, fun _ ↦ 0, hX, Computable.const 0,
    not_isMartinLofRandom_of_computable (Computable.const (X 0))⟩

/-- Sharpness witness (computability required): a strictly monotone non-computable subsequence
selection need not preserve Martin-Löf randomness. -/
theorem exists_isMartinLofRandom_and_not_isMartinLofRandom_comp_strictMono :
    ∃ (X : ℕ → Bool) (f : ℕ → ℕ),
      IsMartinLofRandom X ∧ StrictMono f ∧ ¬ IsMartinLofRandom (fun n ↦ X (f n)) := by
  obtain ⟨X, hX⟩ := exists_isMartinLofRandom
  have hinf : (Set.ofPred (fun k : ℕ ↦ X k = true)).Infinite := by
    intro hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    have hev : X =ᶠ[Filter.atTop] fun _ ↦ false :=
      Filter.eventually_atTop.mpr ⟨N + 1, fun k hk ↦ by
        by_contra htrue
        have hmem : k ∈ Set.ofPred (fun k : ℕ ↦ X k = true) := by
          rw [Set.mem_ofPred_eq]
          cases hx : X k with
          | false => exact absurd hx htrue
          | true => rfl
        exact absurd (hN hmem) (by omega)⟩
    exact not_isMartinLofRandom_of_computable (Computable.const false)
      ((isMartinLofRandom_congr_atTop hev).mp hX)
  refine ⟨X, Nat.nth (fun k : ℕ ↦ X k = true), hX, Nat.nth_strictMono hinf, ?_⟩
  have hconst : (fun n ↦ X (Nat.nth (fun k : ℕ ↦ X k = true) n)) = fun _ ↦ true :=
    funext fun n ↦ Nat.nth_mem_of_infinite hinf n
  rw [hconst]
  exact not_isMartinLofRandom_of_computable (Computable.const true)

end SubsequenceInvariance

end Computability
