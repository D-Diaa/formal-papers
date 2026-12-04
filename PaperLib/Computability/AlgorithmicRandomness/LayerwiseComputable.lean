module

public import PaperLib.Computability.AlgorithmicRandomness.ComputableMeasure
public import PaperLib.Computability.AlgorithmicRandomness.EffectiveSpace
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Computability.AlgorithmicRandomness.BernoulliMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.RE

/-!
# Layerwise Computable Functions and Effective Pushforward Preservation

This module develops layerwise computable functions on effective regular second-countable
spaces, effective almost-everywhere measurability, pushforward computability and preservation of
Martin-Löf randomness under layerwise computable maps, uniform sequences with projective-limit and
independent-product representations, composition, and disjoint `\Sigma^0_1` partition indicators,
following Hoyrup--Rojas (2009) and Hoyrup--Rute (2021).

## Main declarations

- `Computability.IsLayerwiseComputable`, `Computability.IsUniformLayerwiseComputable`:
  layerwise computable maps and uniformly indexed families relative to a measure `μ`.
- `Computability.IsLayerwiseComputable.aemeasurable`,
  `Computability.IsUniformLayerwiseComputable.aemeasurable_pi`: effective almost-everywhere
  measurability relative to a computable probability measure `μ`.
- `Computability.IsLayerwiseComputable.isComputableProbabilityMeasure_map`,
  `Computability.IsLayerwiseComputable.isMeasureMLRandom_map`: Hoyrup--Rojas pushforward
  computability and preservation of `MLR^μ`.
- `Computability.IsUniformLayerwiseComputable.isLayerwiseComputable_pi`,
  `Computability.IsUniformLayerwiseComputable.isComputableProbabilityMeasure_map_pi`,
  `Computability.IsUniformLayerwiseComputable.isMeasureMLRandom_map_pi`,
  `Computability.isProjectiveLimit_map_pi`, `Computability.eq_of_isProjectiveLimit_map_pi`,
  `Computability.map_pi_eq_infinitePi_of_iIndepFun`: uniform sequence packaging, projective-limit
  uniqueness, and infinite-product factorization.
- `Computability.IsLayerwiseComputable.comp`,
  `Computability.IsLayerwiseComputable.comp_isUniformLayerwiseComputable`,
  `Computability.isUniformLayerwiseComputable_decide_of_disjoint_sigma01`,
  `Computability.isLayerwiseComputable_decide_of_disjoint_sigma01`: composition and disjoint
  `\Sigma^0_1` partition indicators.
- `Computability.exists_isLayerwiseComputable_bool_step`,
  `Computability.exists_not_isLayerwiseComputable_fairCoin`,
  `Computability.exists_not_isLayerwiseComputable_const_fairCoin`: non-vacuity and sharpness
  witnesses under standard Lean axioms.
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
  have hrev : Computable fun a ↦ (f a).reverse := Computable.list_reverse.comp hf
  have hstep := Computable.option_casesOn (α := α × (ℕ × σ))
    (Computable.list_getElem?.comp (hrev.comp Computable.fst) (Computable.fst.comp Computable.snd))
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
      dsimp only; rw [ih]
      by_cases hk : k < R.length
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

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} (hp : ComputablePred p) {f : β → α} (hf : Computable f) :
    ComputablePred fun b ↦ p (f b) := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hp
  exact ComputablePred.computable_iff.mpr ⟨g ∘ f, hg.comp hf, rfl⟩

private lemma computablePred_eq_true {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) : ComputablePred fun a ↦ f a = true :=
  Computable.computablePred (p := fun a ↦ f a = true) (hf.of_eq fun _ ↦ by simp)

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

private lemma rePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a ↦ p a ∨ q a := by
  obtain ⟨k, hk, hdom⟩ := Partrec.merge' hp hq
  exact hk.dom_re.of_eq fun a ↦ by simpa [dom_assert_unit] using (hdom a).2

private lemma computable_max_nat : Computable₂ (@max ℕ _) := Primrec.nat_max.to_comp

private lemma tendsto_two_inv_pow :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

private lemma isUniformSigma01_congr {X ι : Type*} [TopologicalSpace X] [EffectiveRegularSpace X]
    [Primcodable ι] {U V : ι → Set X} (h : ∀ i, U i = V i) (hU : IsUniformSigma01 U) :
    IsUniformSigma01 V :=
  let ⟨R, hR, hEq⟩ := isUniformSigma01_iff.mp hU
  isUniformSigma01_iff.mpr ⟨R, hR, fun i ↦ (h i).symm.trans (hEq i)⟩

end ComputableHelpers

section LayerwiseDefinitions

variable {X Y : Type*} [TopologicalSpace X] [EffectiveRegularSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [EffectiveRegularSpace Y]

/-- A map `f : X → Y` between effective regular spaces is `μ`-layerwise computable if there is a
uniformly `\Sigma^0_1` family `W : ℕ × ℕ → Set X` such that on every randomness layer
`randomnessLayer μ d`, `f ⁻¹' basisOpen j` agrees with `W (d, j)`. -/
def IsLayerwiseComputable (μ : MeasureTheory.Measure X) (f : X → Y) : Prop :=
  ∃ W : ℕ × ℕ → Set X, IsUniformSigma01 W ∧
    ∀ d j : ℕ, randomnessLayer μ d ∩ f ⁻¹' EffectiveRegularSpace.basisOpen (X := Y) j =
      randomnessLayer μ d ∩ W (d, j)

/-- Definitional unfolding of `Computability.IsLayerwiseComputable`. -/
lemma isLayerwiseComputable_def (μ : MeasureTheory.Measure X) (f : X → Y) :
    IsLayerwiseComputable μ f = (∃ W : ℕ × ℕ → Set X, IsUniformSigma01 W ∧
      ∀ d j : ℕ, randomnessLayer μ d ∩ f ⁻¹' EffectiveRegularSpace.basisOpen (X := Y) j =
        randomnessLayer μ d ∩ W (d, j)) := by rfl

/-- Logical characterization of `Computability.IsLayerwiseComputable`. -/
@[simp, grind =]
lemma isLayerwiseComputable_iff {μ : MeasureTheory.Measure X} {f : X → Y} :
    IsLayerwiseComputable μ f ↔ ∃ W : ℕ × ℕ → Set X, IsUniformSigma01 W ∧
      ∀ d j : ℕ, randomnessLayer μ d ∩ f ⁻¹' EffectiveRegularSpace.basisOpen (X := Y) j =
        randomnessLayer μ d ∩ W (d, j) := by rfl

/-- A sequence of maps `f : ℕ → X → Y` is uniformly `μ`-layerwise computable if a single
uniformly `\Sigma^0_1` family `W : (ℕ × ℕ) × ℕ → Set X` witnesses preimages of `basisOpen j`
along `f n` on every `randomnessLayer μ d`. -/
def IsUniformLayerwiseComputable (μ : MeasureTheory.Measure X) (f : ℕ → X → Y) : Prop :=
  ∃ W : (ℕ × ℕ) × ℕ → Set X, IsUniformSigma01 W ∧
    ∀ n d j : ℕ, randomnessLayer μ d ∩ (f n) ⁻¹' EffectiveRegularSpace.basisOpen (X := Y) j =
      randomnessLayer μ d ∩ W ((n, d), j)

/-- Definitional unfolding of `Computability.IsUniformLayerwiseComputable`. -/
lemma isUniformLayerwiseComputable_def (μ : MeasureTheory.Measure X) (f : ℕ → X → Y) :
    IsUniformLayerwiseComputable μ f = (∃ W : (ℕ × ℕ) × ℕ → Set X, IsUniformSigma01 W ∧
      ∀ n d j : ℕ, randomnessLayer μ d ∩ (f n) ⁻¹' EffectiveRegularSpace.basisOpen (X := Y) j =
        randomnessLayer μ d ∩ W ((n, d), j)) := by rfl

/-- Logical characterization of `Computability.IsUniformLayerwiseComputable`. -/
@[simp, grind =]
lemma isUniformLayerwiseComputable_iff {μ : MeasureTheory.Measure X} {f : ℕ → X → Y} :
    IsUniformLayerwiseComputable μ f ↔ ∃ W : (ℕ × ℕ) × ℕ → Set X, IsUniformSigma01 W ∧
      ∀ n d j : ℕ, randomnessLayer μ d ∩ (f n) ⁻¹' EffectiveRegularSpace.basisOpen (X := Y) j =
        randomnessLayer μ d ∩ W ((n, d), j) := by rfl

/-- Each member `f n` of a uniformly `μ`-layerwise computable family is `μ`-layerwise computable. -/
theorem IsUniformLayerwiseComputable.isLayerwiseComputable {μ : MeasureTheory.Measure X}
    {f : ℕ → X → Y} (hf : IsUniformLayerwiseComputable μ f) (n : ℕ) :
    IsLayerwiseComputable μ (f n) := by
  obtain ⟨W, hW, hEq⟩ := isUniformLayerwiseComputable_iff.mp hf
  refine isLayerwiseComputable_iff.mpr ⟨fun dj ↦ W ((n, dj.1), dj.2),
    hW.comp_computable (((Computable.const n).pair Computable.fst).pair Computable.snd),
    fun d j ↦ hEq n d j⟩

/-- Any effectively continuous map whose preimages of `basisOpen j` are uniformly `\Sigma^0_1`
is `μ`-layerwise computable for every measure `μ`. -/
theorem IsLayerwiseComputable.of_isUniformSigma01_preimage (μ : MeasureTheory.Measure X)
    {f : X → Y} (hf : IsUniformSigma01 (fun j : ℕ ↦ f ⁻¹' EffectiveRegularSpace.basisOpen j)) :
    IsLayerwiseComputable μ f :=
  isLayerwiseComputable_iff.mpr
    ⟨fun dj ↦ f ⁻¹' EffectiveRegularSpace.basisOpen dj.2,
      hf.comp_computable Computable.snd, fun _ _ ↦ rfl⟩

/-- Any uniformly effectively continuous sequence whose preimages `f n ⁻¹' basisOpen j` are
uniformly `\Sigma^0_1` in `(n, j)` is uniformly `μ`-layerwise computable for every `μ`. -/
theorem isUniformLayerwiseComputable_of_isUniformSigma01_preimage (μ : MeasureTheory.Measure X)
    {f : ℕ → X → Y}
    (hf : IsUniformSigma01 (fun nj : ℕ × ℕ ↦ f nj.1 ⁻¹' EffectiveRegularSpace.basisOpen nj.2)) :
    IsUniformLayerwiseComputable μ f :=
  isUniformLayerwiseComputable_iff.mpr
    ⟨fun ndj ↦ f ndj.1.1 ⁻¹' EffectiveRegularSpace.basisOpen ndj.2,
      hf.comp_computable ((Computable.fst.comp Computable.fst).pair Computable.snd),
      fun _ _ _ ↦ rfl⟩

/-- A constant map `fun _ : X ↦ y₀` is `μ`-layerwise computable whenever membership of `y₀` in
basic open sets `basisOpen j` is recursively enumerable. -/
theorem isLayerwiseComputable_const (μ : MeasureTheory.Measure X) (y₀ : Y)
    (hy₀ : REPred fun j : ℕ ↦ y₀ ∈ EffectiveRegularSpace.basisOpen (X := Y) j) :
    IsLayerwiseComputable μ (fun _ : X ↦ y₀) := by
  refine IsLayerwiseComputable.of_isUniformSigma01_preimage μ ?_
  have hk : ComputablePred fun pk : ℕ × ℕ ↦ pk.2 = EffectiveRegularSpace.basisUniv X :=
    computablePred_encode_eq Computable.snd (Computable.const (EffectiveRegularSpace.basisUniv X))
  refine isUniformSigma01_iff.mpr
    ⟨fun pk : ℕ × ℕ ↦ pk.2 = EffectiveRegularSpace.basisUniv X ∧
        y₀ ∈ EffectiveRegularSpace.basisOpen (X := Y) pk.1,
      rePred_and hk.to_re (hy₀.comp Computable.fst), fun j ↦ ?_⟩
  ext x; by_cases hyj : y₀ ∈ EffectiveRegularSpace.basisOpen (X := Y) j <;> simp [hyj]

/-- Relative to any computable probability measure `μ`, a constant map `fun _ : X ↦ y₀` is
`μ`-layerwise computable if and only if `{j : ℕ | y₀ ∈ basisOpen j}` is recursively enumerable. -/
theorem isLayerwiseComputable_const_iff [OpensMeasurableSpace X] {μ : MeasureTheory.Measure X}
    (hμ : IsComputableProbabilityMeasure μ) (y₀ : Y) :
    IsLayerwiseComputable μ (fun _ : X ↦ y₀) ↔
      REPred fun j : ℕ ↦ y₀ ∈ EffectiveRegularSpace.basisOpen (X := Y) j := by
  refine ⟨fun hconst ↦ ?_, isLayerwiseComputable_const μ y₀⟩
  have := hμ.isProbabilityMeasure
  obtain ⟨W, hW, hEq⟩ := isLayerwiseComputable_iff.mp hconst
  have hcut : REPred fun j : ℕ ↦ ((1 / 2 : ℚ) : ℝ) < μ.real (W (2, j)) :=
    (hμ.rePred_lt_measure_of_isUniformSigma01 hW).comp
      (((Computable.const 2).pair Computable.id).pair (Computable.const (1 / 2 : ℚ)))
  have hU_le : μ.real (universalMeasureMLTest μ 2) ≤ (1 / 4 : ℝ) := by
    rw [MeasureTheory.measureReal_def]
    have hm := (isMeasureMLTest_universalMeasureMLTest hμ).measure_le 2
    refine (ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num)) hm).trans_eq ?_
    norm_num
  have hR_ge : (3 / 4 : ℝ) ≤ μ.real (randomnessLayer μ 2) := by
    have hsum : μ.real (universalMeasureMLTest μ 2) +
        μ.real (randomnessLayer μ 2) = 1 := by
      rw [randomnessLayer_def,
        MeasureTheory.measureReal_add_measureReal_compl (measurableSet_universalMeasureMLTest μ 2),
        MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
    linarith
  refine hcut.of_eq fun j ↦ ?_
  have hEq2 := hEq 2 j
  by_cases hyj : y₀ ∈ EffectiveRegularSpace.basisOpen (X := Y) j
  · have hsub : randomnessLayer μ 2 ⊆ W (2, j) := fun x hx ↦ by
      have hx' : x ∈ randomnessLayer μ 2 ∩
          (fun _ : X ↦ y₀) ⁻¹' EffectiveRegularSpace.basisOpen (X := Y) j := ⟨hx, hyj⟩
      rw [hEq2] at hx'; exact hx'.2
    have hle : (3 / 4 : ℝ) ≤ μ.real (W (2, j)) :=
      hR_ge.trans (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top μ _))
    push_cast; constructor <;> intro _
    · exact hyj
    · linarith
  · have hdisj : Disjoint (randomnessLayer μ 2) (W (2, j)) :=
      Set.disjoint_iff_inter_eq_empty.mpr <| by
        rw [← hEq2]; ext x; simp [hyj]
    have hsub : W (2, j) ⊆ universalMeasureMLTest μ 2 := fun x hx ↦ by
      by_contra hxR
      rw [← mem_randomnessLayer_iff] at hxR
      exact Set.disjoint_left.mp hdisj hxR hx
    have hle : μ.real (W (2, j)) ≤ (1 / 4 : ℝ) :=
      (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top μ _)).trans hU_le
    push_cast; constructor <;> intro h
    · exact False.elim (not_lt_of_ge hle (by linarith))
    · exact False.elim (hyj h)

/-- Every `Bool`-valued constant map is `μ`-layerwise computable. -/
theorem isLayerwiseComputable_const_bool (μ : MeasureTheory.Measure X) (b : Bool) :
    IsLayerwiseComputable μ (fun _ : X ↦ b) := by
  refine isLayerwiseComputable_const μ b ?_
  have hp : Primrec fun j : ℕ ↦
      if j = 0 then false else if j = 1 then !b else if j = 2 then b else true :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const false) <|
      Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const !b) <|
        Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2)) (Primrec.const b)
          (Primrec.const true)
  refine (computablePred_eq_true hp.to_comp).to_re.of_eq fun j ↦ ?_
  rcases j with _ | _ | _ | j <;> cases b <;>
    simp [basisOpen_bool_zero, basisOpen_bool_one, basisOpen_bool_two,
      basisOpen_bool_of_three_le]

/-- The identity map on `X` is `μ`-layerwise computable for every measure `μ`. -/
theorem isLayerwiseComputable_id (μ : MeasureTheory.Measure X) :
    IsLayerwiseComputable μ (id : X → X) := by
  refine IsLayerwiseComputable.of_isUniformSigma01_preimage μ ?_
  refine isUniformSigma01_iff.mpr ⟨fun p : ℕ × ℕ ↦ p.2 = p.1,
    (computablePred_encode_eq Computable.snd Computable.fst).to_re, fun j ↦ ?_⟩
  ext x; simp

end LayerwiseDefinitions

section EffectiveAEMeasurability

variable {X Y : Type*} [TopologicalSpace X] [EffectiveRegularSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [EffectiveRegularSpace Y]

/-- Every `μ`-layerwise computable map into a Borel effective regular space is
`μ`-almost everywhere measurable when `μ` is a computable probability measure. -/
theorem IsLayerwiseComputable.aemeasurable [OpensMeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace Y] {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {f : X → Y} (hf : IsLayerwiseComputable μ f) : AEMeasurable f μ := by
  classical
  have := hμ.isProbabilityMeasure
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hX_empty : IsEmpty X := ⟨fun x ↦ hY.false (f x)⟩
    exact Measurable.aemeasurable fun s _ ↦ by
      rw [Set.eq_empty_of_isEmpty (f ⁻¹' s)]; exact MeasurableSet.empty
  · have : Nonempty Y := hY
    let y₀ : Y := Classical.arbitrary Y
    obtain ⟨W, hW, hEq⟩ := isLayerwiseComputable_iff.mp hf
    let g : X → Y := fun x ↦ if IsMeasureMLRandom μ x then f x else y₀
    have hg_meas : Measurable g := by
      refine measurable_of_isOpen fun U hU ↦ ?_
      have hU_eq : U = ⋃ (j : ℕ) (_ : EffectiveRegularSpace.basisOpen (X := Y) j ⊆ U),
          EffectiveRegularSpace.basisOpen (X := Y) j := by
        have hsU :=
          (EffectiveRegularSpace.isTopologicalBasis_range_basisOpen (X := Y)).open_eq_sUnion' hU
        ext y; nth_rw 1 [hsU]; simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_range,
          Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨_, ⟨⟨j, rfl⟩, hjU⟩, hy⟩ ↦ ⟨j, hjU, hy⟩,
          fun ⟨j, hjU, hy⟩ ↦ ⟨_, ⟨⟨j, rfl⟩, hjU⟩, hy⟩⟩
      have hrand_meas : MeasurableSet ({x : X | IsMeasureMLRandom μ x} ∩ f ⁻¹' U) := by
        have hset : {x : X | IsMeasureMLRandom μ x} ∩ f ⁻¹' U =
            ⋃ d : ℕ, ⋃ (j : ℕ) (_ : EffectiveRegularSpace.basisOpen (X := Y) j ⊆ U),
              (randomnessLayer μ d ∩ W (d, j)) := by
          rw [← iUnion_randomnessLayer_eq hμ]
          ext x
          simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage]
          constructor
          · rintro ⟨⟨d, hxd⟩, hxf⟩
            rw [hU_eq, Set.mem_iUnion] at hxf
            rcases hxf with ⟨j, hj⟩; rw [Set.mem_iUnion] at hj; rcases hj with ⟨hjU, hxj⟩
            have hxW : x ∈ randomnessLayer μ d ∩ W (d, j) := by
              rw [← hEq d j]; exact ⟨hxd, hxj⟩
            exact ⟨d, j, hjU, hxW.1, hxW.2⟩
          · rintro ⟨d, j, hjU, hxd, hxW⟩
            have hxf : x ∈ randomnessLayer μ d ∩
                f ⁻¹' EffectiveRegularSpace.basisOpen (X := Y) j := by
              rw [hEq d j]; exact ⟨hxd, hxW⟩
            exact ⟨⟨d, hxf.1⟩, hjU hxf.2⟩
        rw [hset]
        exact MeasurableSet.iUnion fun d ↦ MeasurableSet.iUnion fun j ↦
          MeasurableSet.iUnion fun _ ↦
            (measurableSet_randomnessLayer μ d).inter (hW.measurableSet (d, j))
      by_cases hyU : y₀ ∈ U
      · have hpre : g ⁻¹' U =
            ({x : X | IsMeasureMLRandom μ x} ∩ f ⁻¹' U) ∪
              {x : X | ¬ IsMeasureMLRandom μ x} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, g]
          split_ifs with hx <;> tauto
        rw [hpre]
        exact hrand_meas.union (measurableSet_not_isMeasureMLRandom μ)
      · have hpre : g ⁻¹' U = {x : X | IsMeasureMLRandom μ x} ∩ f ⁻¹' U := by
          ext x
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, g]
          split_ifs with hx <;> tauto
        rw [hpre]; exact hrand_meas
    refine ⟨g, hg_meas, (ae_isMeasureMLRandom μ).mono fun x hx ↦ ?_⟩
    dsimp only [g]; split_ifs; rfl

/-- Every uniformly `μ`-layerwise computable sequence `f : ℕ → X → Y` induces an `μ`-almost
everywhere measurable path map `fun x n ↦ f n x`. -/
theorem IsUniformLayerwiseComputable.aemeasurable_pi [OpensMeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace Y] {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {f : ℕ → X → Y} (hf : IsUniformLayerwiseComputable μ f) :
    AEMeasurable (fun x n ↦ f n x) μ :=
  aemeasurable_pi_iff.mpr fun n ↦ (hf.isLayerwiseComputable n).aemeasurable hμ

end EffectiveAEMeasurability

section HoyrupRojasPushforward

variable {X Y : Type*} [TopologicalSpace X] [EffectiveRegularSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [EffectiveRegularSpace Y]

/-- **Hoyrup--Rojas Pushforward Computability**: the pushforward `μ.map f` of a computable
probability measure along a `μ`-layerwise computable map into a Borel effective regular space is a
computable probability measure. -/
theorem IsLayerwiseComputable.isComputableProbabilityMeasure_map [OpensMeasurableSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {μ : MeasureTheory.Measure X}
    (hμ : IsComputableProbabilityMeasure μ) {f : X → Y} (hf : IsLayerwiseComputable μ f) :
    IsComputableProbabilityMeasure (μ.map f) := by
  have hf_ae : AEMeasurable f μ := hf.aemeasurable hμ
  have := hμ.isProbabilityMeasure
  have hprob : MeasureTheory.IsProbabilityMeasure (μ.map f) :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff hf_ae).mpr inferInstance
  obtain ⟨W, hW, hEq⟩ := isLayerwiseComputable_iff.mp hf
  let U : ℕ × List ℕ → Set X := fun dL ↦ ⋃ j ∈ dL.2, W (dL.1, j)
  have hU_sig : IsUniformSigma01 U := by
    have hW' : IsUniformSigma01 (fun p : (ℕ × List ℕ) × ℕ ↦ W (p.1.1, p.2)) :=
      hW.comp_computable ((Computable.fst.comp Computable.fst).pair Computable.snd)
    have hmem : ComputablePred fun p : (ℕ × List ℕ) × ℕ ↦ p.2 ∈ p.1.2 :=
      computablePred_mem_list Computable.snd (Computable.snd.comp Computable.fst)
    exact hW'.biUnion_rePred hmem.to_re
  have hcut := hμ.rePred_lt_measure_of_isUniformSigma01 hU_sig
  let pmap : (List ℕ × ℚ) × ℕ → (ℕ × List ℕ) × ℚ :=
    fun qd ↦ ((qd.2, qd.1.1), qd.1.2 + (2⁻¹ : ℚ) ^ qd.2)
  have hpmap : Computable pmap :=
    (Computable.snd.pair (Computable.fst.comp Computable.fst)).pair
      (computable_rat_add.comp (Computable.snd.comp Computable.fst)
        (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.snd))
  have hre : REPred fun Lq : List ℕ × ℚ ↦
      ∃ d : ℕ, ((Lq.2 + (2⁻¹ : ℚ) ^ d : ℚ) : ℝ) < μ.real (U (d, Lq.1)) :=
    rePred_exists (hcut.comp hpmap)
  refine isComputableProbabilityMeasure_iff.mpr ⟨hprob, hre.of_eq fun ⟨L, q⟩ ↦ ?_⟩
  let BL : Set Y := ⋃ j ∈ L, EffectiveRegularSpace.basisOpen (X := Y) j
  have hBL_meas : MeasurableSet BL := by
    dsimp only [BL]
    induction L with
    | nil => simp
    | cons j M ih =>
      simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left]
      exact (measurableSet_basisOpen j).union ih
  have hmap_real : (μ.map f).real BL = μ.real (f ⁻¹' BL) := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.map_apply_of_aemeasurable hf_ae hBL_meas]
  have hlayer_eq : ∀ d : ℕ, randomnessLayer μ d ∩ f ⁻¹' BL = randomnessLayer μ d ∩ U (d, L) := by
    intro d; ext x
    simp only [BL, U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hxR, j, hj, hxf⟩
      have hxW : x ∈ randomnessLayer μ d ∩ W (d, j) := by rw [← hEq d j]; exact ⟨hxR, hxf⟩
      exact ⟨hxR, j, hj, hxW.2⟩
    · rintro ⟨hxR, j, hj, hxW⟩
      have hxf : x ∈ randomnessLayer μ d ∩
          f ⁻¹' EffectiveRegularSpace.basisOpen (X := Y) j := by
        rw [hEq d j]; exact ⟨hxR, hxW⟩
      exact ⟨hxR, j, hj, hxf.2⟩
  have hU_le : ∀ d : ℕ, μ.real (universalMeasureMLTest μ d) ≤ (2 : ℝ)⁻¹ ^ d := fun d ↦ by
    rw [MeasureTheory.measureReal_def]
    refine (ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num))
      ((isMeasureMLTest_universalMeasureMLTest hμ).measure_le d)).trans_eq ?_
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hsub₁ : ∀ d : ℕ, U (d, L) ⊆ f ⁻¹' BL ∪ universalMeasureMLTest μ d := fun d x hxU ↦ by
    by_cases hxT : x ∈ universalMeasureMLTest μ d
    · exact Or.inr hxT
    · rw [← mem_randomnessLayer_iff] at hxT
      have hmem : x ∈ randomnessLayer μ d ∩ f ⁻¹' BL := by rw [hlayer_eq d]; exact ⟨hxT, hxU⟩
      exact Or.inl hmem.2
  have hsub₂ : ∀ d : ℕ, f ⁻¹' BL ⊆ U (d, L) ∪ universalMeasureMLTest μ d := fun d x hxf ↦ by
    by_cases hxT : x ∈ universalMeasureMLTest μ d
    · exact Or.inr hxT
    · rw [← mem_randomnessLayer_iff] at hxT
      have hmem : x ∈ randomnessLayer μ d ∩ U (d, L) := by rw [← hlayer_eq d]; exact ⟨hxT, hxf⟩
      exact Or.inl hmem.2
  rw [hmap_real]; constructor
  · rintro ⟨d, hd⟩
    have hmono : μ.real (U (d, L)) ≤
        μ.real (f ⁻¹' BL) + μ.real (universalMeasureMLTest μ d) :=
      (MeasureTheory.measureReal_mono (hsub₁ d) (MeasureTheory.measure_ne_top μ _)).trans
        (MeasureTheory.measureReal_union_le _ _)
    push_cast at hd
    linarith [hU_le d]
  · intro hlt
    obtain ⟨d, hd⟩ := (tendsto_two_inv_pow.eventually
      (gt_mem_nhds (show (0 : ℝ) < (μ.real (f ⁻¹' BL) - (q : ℝ)) / 2 by linarith))).exists
    have hmono : μ.real (f ⁻¹' BL) ≤
        μ.real (U (d, L)) + μ.real (universalMeasureMLTest μ d) :=
      (MeasureTheory.measureReal_mono (hsub₂ d) (MeasureTheory.measure_ne_top μ _)).trans
        (MeasureTheory.measureReal_union_le _ _)
    refine ⟨d, ?_⟩
    push_cast
    linarith [hU_le d]

/-- **Hoyrup--Rojas Randomness Preservation**: every `μ`-layerwise computable map `f : X → Y`
into a Borel effective regular space maps `μ`-Martin-Löf random points to `(μ.map f)`-Martin-Löf
random points. -/
theorem IsLayerwiseComputable.isMeasureMLRandom_map [OpensMeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace Y] {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {f : X → Y} (hf : IsLayerwiseComputable μ f) {x : X} (hx : IsMeasureMLRandom μ x) :
    IsMeasureMLRandom (μ.map f) (f x) := by
  have hf_ae : AEMeasurable f μ := hf.aemeasurable hμ
  have := hμ.isProbabilityMeasure
  obtain ⟨W, hW, hEq⟩ := isLayerwiseComputable_iff.mp hf
  obtain ⟨d₀, hxd₀⟩ := (isMeasureMLRandom_iff_exists_mem_randomnessLayer hμ).mp hx
  rw [isMeasureMLRandom_iff]
  intro V hV hfx
  obtain ⟨RV, hRV, hV_eq⟩ := isUniformSigma01_iff.mp hV.isUniformSigma01
  let W' : ℕ × ℕ → Set X := fun dm ↦ ⋃ (j : ℕ) (_ : RV (dm.2, j)), W (dm.1, j)
  have hW'_sig : IsUniformSigma01 W' := by
    have hW1 : IsUniformSigma01 (fun q : (ℕ × ℕ) × ℕ ↦ W (q.1.1, q.2)) :=
      hW.comp_computable ((Computable.fst.comp Computable.fst).pair Computable.snd)
    exact hW1.biUnion_rePred (hRV.comp ((Computable.snd.comp Computable.fst).pair Computable.snd))
  let Vt : ℕ → Set X := fun n ↦ W' (n + d₀ + 1, n + d₀ + 1)
  have hadd : Computable fun n : ℕ ↦ n + d₀ + 1 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const d₀)) (Computable.const 1)
  have hVt_sig : IsUniformSigma01 Vt := hW'_sig.comp_computable (hadd.pair hadd)
  have hVt_meas : ∀ n : ℕ, μ (Vt n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := fun n ↦ by
    let k := n + d₀ + 1
    have hk_sub : Vt n ⊆ f ⁻¹' V k ∪ universalMeasureMLTest μ k := fun z hz ↦ by
      by_cases hzT : z ∈ universalMeasureMLTest μ k
      · exact Or.inr hzT
      · rw [← mem_randomnessLayer_iff] at hzT
        rcases Set.mem_iUnion₂.mp hz with ⟨j, hjR, hzW⟩
        have hzf : z ∈ randomnessLayer μ k ∩
            f ⁻¹' EffectiveRegularSpace.basisOpen (X := Y) j := by
          rw [hEq k j]; exact ⟨hzT, hzW⟩
        refine Or.inl ?_
        rw [Set.mem_preimage, hV_eq k]
        exact Set.mem_iUnion₂.mpr ⟨j, hjR, hzf.2⟩
    have hV_le : μ (f ⁻¹' V k) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
      rw [← MeasureTheory.Measure.map_apply_of_aemeasurable hf_ae (hV.measurableSet k)]
      exact hV.measure_le k
    have hU_le : μ (universalMeasureMLTest μ k) ≤ (2 : ℝ≥0∞)⁻¹ ^ k :=
      (isMeasureMLTest_universalMeasureMLTest hμ).measure_le k
    have hpow : (2 : ℝ≥0∞)⁻¹ ^ k ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
      pow_le_pow_right_of_le_one' (by norm_num) (by dsimp only [k]; omega)
    calc μ (Vt n)
        ≤ μ (f ⁻¹' V k ∪ universalMeasureMLTest μ k) := MeasureTheory.measure_mono hk_sub
      _ ≤ μ (f ⁻¹' V k) + μ (universalMeasureMLTest μ k) := MeasureTheory.measure_union_le _ _
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ k + (2 : ℝ≥0∞)⁻¹ ^ k := add_le_add hV_le hU_le
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) + (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := add_le_add hpow hpow
      _ = (2 : ℝ≥0∞)⁻¹ ^ n := by
          rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  refine (isMeasureMLRandom_iff.mp hx) Vt (isMeasureMLTest_iff.mpr ⟨hVt_sig, hVt_meas⟩) ?_
  rw [Set.mem_iInter]; intro n
  have hxd : x ∈ randomnessLayer μ (n + d₀ + 1) :=
    monotone_randomnessLayer μ (by omega) hxd₀
  have hfx_mem := Set.mem_iInter.mp hfx (n + d₀ + 1)
  rw [hV_eq (n + d₀ + 1)] at hfx_mem
  rcases Set.mem_iUnion₂.mp hfx_mem with ⟨j, hjR, hfxj⟩
  have hxW : x ∈ randomnessLayer μ (n + d₀ + 1) ∩ W (n + d₀ + 1, j) := by
    rw [← hEq (n + d₀ + 1) j]; exact ⟨hxd, hfxj⟩
  exact Set.mem_iUnion₂.mpr ⟨j, hjR, hxW.2⟩

end HoyrupRojasPushforward

section UniformSequenceProjectiveLimit

variable {X Y : Type*} [TopologicalSpace X] [EffectiveRegularSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [EffectiveRegularSpace Y]

/-- A uniformly `μ`-layerwise computable sequence `f : ℕ → X → Y` packages into a single
`μ`-layerwise computable path map `fun x n ↦ f n x : X → (ℕ → Y)`. -/
theorem IsUniformLayerwiseComputable.isLayerwiseComputable_pi
    {μ : MeasureTheory.Measure X} {f : ℕ → X → Y} (hf : IsUniformLayerwiseComputable μ f) :
    IsLayerwiseComputable μ (fun x n ↦ f n x) := by
  obtain ⟨W, hW, hEq⟩ := isUniformLayerwiseComputable_iff.mp hf
  let M : (ℕ × ℕ) × (ℕ × ℕ) → Set X := fun q ↦ W ((q.2.1, q.1.1), q.2.2)
  have hM_sig : IsUniformSigma01 M :=
    hW.comp_computable
      (((Computable.fst.comp Computable.snd).pair (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.snd))
  let Lfn : ℕ × ℕ → List (ℕ × ℕ) :=
    fun dk ↦ (Denumerable.ofNat (Option (List (ℕ × ℕ))) dk.2).getD []
  have hLfn : Computable Lfn :=
    Computable.option_getD
      ((Computable.ofNat (Option (List (ℕ × ℕ)))).comp Computable.snd)
      (Computable.const ([] : List (ℕ × ℕ)))
  let F : ℕ × ℕ → Set X := fun dk ↦ ⋂ p ∈ Lfn dk, M (dk, p)
  have hF_sig : IsUniformSigma01 F := isUniformSigma01_finInter_list hM_sig hLfn
  let P : (ℕ × ℕ) × ℕ → Prop :=
    fun q ↦ q.2 = 0 ∧ (Denumerable.ofNat (Option (List (ℕ × ℕ))) q.1.2).isSome = true
  have hP_comp : ComputablePred P := by
    have h1 : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦ q.2 = 0 :=
      computablePred_encode_eq Computable.snd (Computable.const 0)
    have h2 : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦
        (Denumerable.ofNat (Option (List (ℕ × ℕ))) q.1.2).isSome = true :=
      computablePred_eq_true <|
        Primrec.option_isSome.to_comp.comp <|
          (Computable.ofNat (Option (List (ℕ × ℕ)))).comp
            (Computable.snd.comp Computable.fst)
    exact ComputablePred.and h1 h2
  let Wpi : ℕ × ℕ → Set X := fun dk ↦ ⋃ (a : ℕ) (_ : P (dk, a)), F dk
  have hWpi_sig : IsUniformSigma01 Wpi :=
    (hF_sig.comp_computable Computable.fst).biUnion_rePred hP_comp.to_re
  refine isLayerwiseComputable_iff.mpr ⟨Wpi, hWpi_sig, fun d k ↦ ?_⟩
  rcases hk : Denumerable.ofNat (Option (List (ℕ × ℕ))) k with _ | L
  · rw [basisOpen_piNat_none Y hk]
    have hW_empty : Wpi (d, k) = ∅ := by
      ext x; simp [Wpi, P, hk]
    simp [hW_empty]
  · rw [basisOpen_piNat_some Y hk]
    have hW_eq : Wpi (d, k) = ⋂ p ∈ L, W ((p.1, d), p.2) := by
      ext x
      simp only [Wpi, P, F, M, Lfn, hk, Option.isSome_some, Option.getD_some, and_true,
        Set.mem_iUnion, Set.mem_iInter, exists_prop, exists_eq_left]
    rw [hW_eq]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    refine ⟨fun ⟨hxd, hx⟩ ↦ ⟨hxd, fun p hp ↦ ?_⟩, fun ⟨hxd, hx⟩ ↦ ⟨hxd, fun p hp ↦ ?_⟩⟩
    · have hmem : x ∈ randomnessLayer μ d ∩ W ((p.1, d), p.2) := by
        rw [← hEq p.1 d p.2]; exact ⟨hxd, hx p hp⟩
      exact hmem.2
    · have hmem : x ∈ randomnessLayer μ d ∩
          (f p.1) ⁻¹' EffectiveRegularSpace.basisOpen (X := Y) p.2 := by
        rw [hEq p.1 d p.2]; exact ⟨hxd, hx p hp⟩
      exact hmem.2

/-- **Uniform-Sequence Pushforward Computability**: the path pushforward
`μ.map (fun x n ↦ f n x)` of a computable probability measure along a uniformly `μ`-layerwise
computable sequence `f : ℕ → X → Y` into a Borel effective regular space is a computable
probability measure on `ℕ → Y`. -/
theorem IsUniformLayerwiseComputable.isComputableProbabilityMeasure_map_pi
    [OpensMeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {f : ℕ → X → Y} (hf : IsUniformLayerwiseComputable μ f) :
    IsComputableProbabilityMeasure (μ.map fun x n ↦ f n x) := by
  have := secondCountableTopology_of_effectiveRegularSpace Y
  exact hf.isLayerwiseComputable_pi.isComputableProbabilityMeasure_map hμ

/-- **Uniform-Sequence Randomness Preservation**: every `μ`-Martin-Löf random point `x` is
mapped by a uniformly `μ`-layerwise computable sequence `f : ℕ → X → Y` into a
`(μ.map fun x n ↦ f n x)`-Martin-Löf random sequence `fun n ↦ f n x` in `ℕ → Y`. -/
theorem IsUniformLayerwiseComputable.isMeasureMLRandom_map_pi
    [OpensMeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {f : ℕ → X → Y} (hf : IsUniformLayerwiseComputable μ f)
    {x : X} (hx : IsMeasureMLRandom μ x) :
    IsMeasureMLRandom (μ.map fun x n ↦ f n x) (fun n ↦ f n x) := by
  have := secondCountableTopology_of_effectiveRegularSpace Y
  exact hf.isLayerwiseComputable_pi.isMeasureMLRandom_map hμ hx

/-- The path pushforward `μ.map (fun x n ↦ f n x)` is a projective limit of the
finite-dimensional marginals `fun J : Finset ℕ ↦ μ.map fun x (j : J) ↦ f j.1 x`. -/
theorem isProjectiveLimit_map_pi {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : MeasureTheory.Measure Ω} {f : ℕ → Ω → Z}
    (hf : AEMeasurable (fun x n ↦ f n x) μ) :
    MeasureTheory.IsProjectiveLimit (μ.map fun x n ↦ f n x)
      (fun J : Finset ℕ ↦ μ.map fun x (j : J) ↦ f j.1 x) :=
  ProbabilityTheory.isProjectiveLimit_map (X := f) hf

/-- Projective-limit uniqueness for a uniformly `μ`-layerwise computable sequence: any measure
`ν` on `ℕ → Y` sharing the finite-dimensional marginals of `f` equals
`μ.map (fun x n ↦ f n x)`. -/
theorem eq_of_isProjectiveLimit_map_pi [OpensMeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace Y] {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {f : ℕ → X → Y} (hf : IsUniformLayerwiseComputable μ f)
    {ν : MeasureTheory.Measure (ℕ → Y)}
    (hν : MeasureTheory.IsProjectiveLimit ν
      (fun J : Finset ℕ ↦ μ.map fun x (j : J) ↦ f j.1 x)) :
    ν = μ.map (fun x n ↦ f n x) := by
  have := hμ.isProbabilityMeasure
  exact hν.unique (isProjectiveLimit_map_pi (hf.aemeasurable_pi hμ))

/-- For an independent uniformly `μ`-layerwise computable sequence `f : ℕ → X → Y`, the path
pushforward equals the infinite product of its coordinate marginals
`MeasureTheory.Measure.infinitePi (fun n ↦ μ.map (f n))`. -/
theorem map_pi_eq_infinitePi_of_iIndepFun [OpensMeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace Y] {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {f : ℕ → X → Y} (hf : IsUniformLayerwiseComputable μ f)
    (hindep : ProbabilityTheory.iIndepFun f μ) :
    (μ.map fun x n ↦ f n x) = MeasureTheory.Measure.infinitePi (fun n ↦ μ.map (f n)) :=
  hindep.map_fun_eq_infinitePi_map₀' (fun n ↦ (hf.isLayerwiseComputable n).aemeasurable hμ)

end UniformSequenceProjectiveLimit

section CompositionAndDisjointPartitions

variable {X Y Z : Type*} [TopologicalSpace X] [EffectiveRegularSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [EffectiveRegularSpace Y] [MeasurableSpace Y]
  [TopologicalSpace Z] [EffectiveRegularSpace Z]

/-- **Composition of Layerwise Computable Maps**: if `f : X → Y` is `μ`-layerwise computable
and `g : Y → Z` is `(μ.map f)`-layerwise computable for a computable probability measure `μ`,
then `g ∘ f : X → Z` is `μ`-layerwise computable. -/
theorem IsLayerwiseComputable.comp [OpensMeasurableSpace X] [BorelSpace Y]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {f : X → Y} (hf : IsLayerwiseComputable μ f)
    {g : Y → Z} (hg : IsLayerwiseComputable (μ.map f) g) :
    IsLayerwiseComputable μ (g ∘ f) := by
  have hf_ae : AEMeasurable f μ := hf.aemeasurable hμ
  have := hμ.isProbabilityMeasure
  obtain ⟨Wf, hWf, hEqf⟩ := isLayerwiseComputable_iff.mp hf
  obtain ⟨Wg, hWg, hEqg⟩ := isLayerwiseComputable_iff.mp hg
  obtain ⟨RV, hRV, hV_eq⟩ :=
    isUniformSigma01_iff.mp (isUniformSigma01_universalMeasureMLTest (μ.map f))
  let W_V : ℕ × ℕ → Set X := fun dm ↦ ⋃ (j : ℕ) (_ : RV (dm.2, j)), Wf (dm.1, j)
  have hW_V_sig : IsUniformSigma01 W_V :=
    (hWf.comp_computable ((Computable.fst.comp Computable.fst).pair Computable.snd)).biUnion_rePred
      (hRV.comp ((Computable.snd.comp Computable.fst).pair Computable.snd))
  let V : ℕ × ℕ → Set X := fun dm ↦ W_V (max dm.1 (dm.2 + 1), dm.2 + 1)
  have hV_sig : IsUniformSigma01 V :=
    hW_V_sig.comp_computable
      ((computable_max_nat.comp Computable.fst
          (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1))).pair
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)))
  have hV_meas : ∀ d m : ℕ, μ (V (d, m)) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := fun d m ↦ by
    let k := max d (m + 1)
    have hm_le : m + 1 ≤ k := le_max_right d (m + 1)
    have hsub : V (d, m) ⊆ f ⁻¹' universalMeasureMLTest (μ.map f) (m + 1) ∪
        universalMeasureMLTest μ k := fun x hx ↦ by
      by_cases hxT : x ∈ universalMeasureMLTest μ k
      · exact Or.inr hxT
      · rw [← mem_randomnessLayer_iff] at hxT
        rcases Set.mem_iUnion₂.mp hx with ⟨j, hjR, hxW⟩
        have hxf : x ∈ randomnessLayer μ k ∩
            f ⁻¹' EffectiveRegularSpace.basisOpen (X := Y) j := by
          rw [hEqf k j]; exact ⟨hxT, hxW⟩
        refine Or.inl ?_
        rw [Set.mem_preimage, hV_eq (m + 1)]
        exact Set.mem_iUnion₂.mpr ⟨j, hjR, hxf.2⟩
    have hmap_le : μ (f ⁻¹' universalMeasureMLTest (μ.map f) (m + 1)) ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + 1) := by
      rw [← MeasureTheory.Measure.map_apply_of_aemeasurable hf_ae
        (measurableSet_universalMeasureMLTest (μ.map f) (m + 1))]
      have hmap := hf.isComputableProbabilityMeasure_map hμ
      exact (isMeasureMLTest_universalMeasureMLTest hmap).measure_le (m + 1)
    have hU_le : μ (universalMeasureMLTest μ k) ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + 1) :=
      ((isMeasureMLTest_universalMeasureMLTest hμ).measure_le k).trans
        (pow_le_pow_right_of_le_one' (by norm_num) hm_le)
    calc μ (V (d, m))
        ≤ μ (f ⁻¹' universalMeasureMLTest (μ.map f) (m + 1) ∪ universalMeasureMLTest μ k) :=
          MeasureTheory.measure_mono hsub
      _ ≤ μ (f ⁻¹' universalMeasureMLTest (μ.map f) (m + 1)) + μ (universalMeasureMLTest μ k) :=
          MeasureTheory.measure_union_le _ _
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + 1) + (2 : ℝ≥0∞)⁻¹ ^ (m + 1) := add_le_add hmap_le hU_le
      _ = (2 : ℝ≥0∞)⁻¹ ^ m := by
          rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  obtain ⟨c, hc_comp, hc_sub⟩ := computable_shift_subset_universalMeasureMLTest hμ hV_sig hV_meas
  have hc_pre : ∀ d : ℕ, ∀ x ∈ randomnessLayer μ d,
      f x ∈ randomnessLayer (μ.map f) (d + c d + 1) := by
    intro d x hxR
    rw [mem_randomnessLayer_iff]
    intro hfxU
    rw [hV_eq (d + c d + 1)] at hfxU
    rcases Set.mem_iUnion₂.mp hfxU with ⟨j, hjR, hfxj⟩
    let k := max d (d + c d + 1)
    have hxRk : x ∈ randomnessLayer μ k :=
      monotone_randomnessLayer μ (le_max_left d (d + c d + 1)) hxR
    have hxW : x ∈ randomnessLayer μ k ∩ Wf (k, j) := by
      rw [← hEqf k j]; exact ⟨hxRk, hfxj⟩
    have hxV : x ∈ V (d, d + c d) := Set.mem_iUnion₂.mpr ⟨j, hjR, hxW.2⟩
    have hxUd : x ∈ universalMeasureMLTest μ d := hc_sub d d hxV
    exact (mem_randomnessLayer_iff.mp hxR) hxUd
  obtain ⟨Rg, hRg, hWg_eq⟩ := isUniformSigma01_iff.mp hWg
  have hc'_comp : Computable fun d : ℕ ↦ d + c d + 1 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp Computable.id hc_comp)
      (Computable.const 1)
  have hWf_max : IsUniformSigma01 (fun p : (ℕ × ℕ) × ℕ ↦ Wf (p.1.1 + c p.1.1 + 1, p.2)) :=
    hWf.comp_computable ((hc'_comp.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
  have hRg_max : REPred fun p : (ℕ × ℕ) × ℕ ↦ Rg ((p.1.1 + c p.1.1 + 1, p.1.2), p.2) :=
    hRg.comp
      (((hc'_comp.comp (Computable.fst.comp Computable.fst)).pair
          (Computable.snd.comp Computable.fst)).pair
        Computable.snd)
  let Wcomp : ℕ × ℕ → Set X := fun dj ↦
    ⋃ (i : ℕ) (_ : Rg ((dj.1 + c dj.1 + 1, dj.2), i)), Wf (dj.1 + c dj.1 + 1, i)
  refine isLayerwiseComputable_iff.mpr ⟨Wcomp, hWf_max.biUnion_rePred hRg_max, fun d j ↦ ?_⟩
  let k := d + c d + 1
  have hxd_k : randomnessLayer μ d ⊆ randomnessLayer μ k :=
    monotone_randomnessLayer μ (by dsimp only [k]; omega)
  ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply]
  constructor
  · rintro ⟨hxR, hgfx⟩
    have hfxR : f x ∈ randomnessLayer (μ.map f) k := hc_pre d x hxR
    have hfxW : f x ∈ randomnessLayer (μ.map f) k ∩ Wg (k, j) := by
      rw [← hEqg k j]; exact ⟨hfxR, hgfx⟩
    rw [hWg_eq (k, j)] at hfxW
    rcases Set.mem_iUnion₂.mp hfxW.2 with ⟨i, hiR, hfxi⟩
    have hxW : x ∈ randomnessLayer μ k ∩ Wf (k, i) := by
      rw [← hEqf k i]; exact ⟨hxd_k hxR, hfxi⟩
    exact ⟨hxR, Set.mem_iUnion₂.mpr ⟨i, hiR, hxW.2⟩⟩
  · rintro ⟨hxR, hxW⟩
    rcases Set.mem_iUnion₂.mp hxW with ⟨i, hiR, hxWi⟩
    have hxf : x ∈ randomnessLayer μ k ∩
        f ⁻¹' EffectiveRegularSpace.basisOpen (X := Y) i := by
      rw [hEqf k i]; exact ⟨hxd_k hxR, hxWi⟩
    have hfxW : f x ∈ randomnessLayer (μ.map f) k ∩ Wg (k, j) := by
      refine ⟨hc_pre d x hxR, ?_⟩
      rw [hWg_eq (k, j)]
      exact Set.mem_iUnion₂.mpr ⟨i, hiR, hxf.2⟩
    rw [← hEqg k j] at hfxW
    exact ⟨hxR, hfxW.2⟩

/-- Pulling back a uniformly `(μ.map f)`-layerwise computable sequence `g : ℕ → Y → Z` along a
`μ`-layerwise computable map `f : X → Y` yields a uniformly `μ`-layerwise computable sequence
`fun n x ↦ g n (f x)`. -/
theorem IsLayerwiseComputable.comp_isUniformLayerwiseComputable [OpensMeasurableSpace X]
    [BorelSpace Y] {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {f : X → Y} (hf : IsLayerwiseComputable μ f)
    {g : ℕ → Y → Z} (hg : IsUniformLayerwiseComputable (μ.map f) g) :
    IsUniformLayerwiseComputable μ (fun n x ↦ g n (f x)) := by
  have := secondCountableTopology_of_effectiveRegularSpace Z
  have hg_pi : IsLayerwiseComputable (μ.map f) (fun y n ↦ g n y) := hg.isLayerwiseComputable_pi
  have hcomp : IsLayerwiseComputable μ ((fun y n ↦ g n y) ∘ f) := hf.comp hμ hg_pi
  obtain ⟨W, hW, hEq⟩ := isLayerwiseComputable_iff.mp hcomp
  let Wseq : (ℕ × ℕ) × ℕ → Set X := fun ndj ↦ W (ndj.1.2, singleCoordBasisCode ndj.1.1 ndj.2)
  have hWseq : IsUniformSigma01 Wseq :=
    hW.comp_computable
      ((Computable.snd.comp Computable.fst).pair
        (computable_singleCoordBasisCode.comp (Computable.fst.comp Computable.fst) Computable.snd))
  refine isUniformLayerwiseComputable_iff.mpr ⟨Wseq, hWseq, fun n d j ↦ ?_⟩
  have hEq' := hEq d (singleCoordBasisCode n j)
  rw [basisOpen_singleCoordBasisCode] at hEq'
  simpa [Set.preimage] using hEq'

/-- **Disjoint `\Sigma^0_1` Partition Indicator (Uniform)**: if `(U n, V n)` is a uniformly
`\Sigma^0_1` pair of disjoint sets whose union has full `μ`-measure for every `n : ℕ`, then the
indicator sequence `fun n x ↦ decide (x ∈ U n)` is uniformly `μ`-layerwise computable. -/
theorem isUniformLayerwiseComputable_decide_of_disjoint_sigma01 [OpensMeasurableSpace X]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {U V : ℕ → Set X} [∀ n, DecidablePred (· ∈ U n)] (hU : IsUniformSigma01 U)
    (hV : IsUniformSigma01 V) (hdisj : ∀ n : ℕ, Disjoint (U n) (V n))
    (hnull : ∀ n : ℕ, μ (U n ∪ V n)ᶜ = 0) :
    IsUniformLayerwiseComputable μ (fun n x ↦ decide (x ∈ U n)) := by
  classical
  have := hμ.isProbabilityMeasure
  obtain ⟨RU, hRU, hU_eq⟩ := isUniformSigma01_iff.mp hU
  obtain ⟨RV, hRV, hV_eq⟩ := isUniformSigma01_iff.mp hV
  let shrunkCover : List (ℕ × ℕ) → Set X := fun L ↦
    ⋃ p ∈ L, EffectiveRegularSpace.basisOpen (X := X) (EffectiveRegularSpace.basisShrink X p.1 p.2)
  let closedCover : List (ℕ × ℕ) → Set X := fun L ↦
    ⋃ p ∈ L, EffectiveRegularSpace.closedApprox (X := X) p.1 p.2
  have hshrunk_sub_closed : ∀ L : List (ℕ × ℕ), shrunkCover L ⊆ closedCover L := fun L ↦
    Set.iUnion₂_mono fun p _ ↦
      EffectiveRegularSpace.basisOpen_basisShrink_subset_closedApprox p.1 p.2
  let shrunkCode : List (ℕ × ℕ) → List ℕ :=
    List.map fun p : ℕ × ℕ ↦ EffectiveRegularSpace.basisShrink X p.1 p.2
  have hshrunkCode : Computable shrunkCode :=
    computable_list_map Computable.id
      ((EffectiveRegularSpace.computable_basisShrink (X := X)).comp
        (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂
  have hshrunk_eq : ∀ L : List (ℕ × ℕ),
      shrunkCover L = ⋃ k ∈ shrunkCode L, EffectiveRegularSpace.basisOpen (X := X) k := fun L ↦ by
    ext x; simp only [shrunkCover, shrunkCode, Set.mem_iUnion, List.mem_map, exists_prop]
    exact ⟨fun ⟨p, hp, hxp⟩ ↦ ⟨_, ⟨p, hp, rfl⟩, hxp⟩,
      fun ⟨_, ⟨p, hp, rfl⟩, hxp⟩ ↦ ⟨p, hp, hxp⟩⟩
  let GoodList : (ℕ × ℕ) × List (ℕ × ℕ × ℕ) → Prop := fun pL ↦
    (∀ t ∈ pL.2, ((t.1 = 0 ∧ RV (pL.1.1, t.2.1)) ∨ (t.1 = 1 ∧ RU (pL.1.1, t.2.1)))) ∧
      ((1 - (2⁻¹ : ℚ) ^ (pL.1.2 + 1) : ℚ) : ℝ) <
        μ.real (shrunkCover (pL.2.map Prod.snd))
  have hGoodList : REPred GoodList := by
    let pTagged : ℕ × (ℕ × ℕ × ℕ) → Prop := fun qt ↦
      (qt.2.1 = 0 ∧ RV (qt.1, qt.2.2.1)) ∨ (qt.2.1 = 1 ∧ RU (qt.1, qt.2.2.1))
    have hpTagged : REPred pTagged :=
      rePred_or
        (rePred_and
          (computablePred_encode_eq (Computable.fst.comp Computable.snd) (Computable.const 0)).to_re
          (hRV.comp
            (Computable.fst.pair (Computable.fst.comp (Computable.snd.comp Computable.snd)))))
        (rePred_and
          (computablePred_encode_eq (Computable.fst.comp Computable.snd) (Computable.const 1)).to_re
          (hRU.comp
            (Computable.fst.pair (Computable.fst.comp (Computable.snd.comp Computable.snd)))))
    have h1 : REPred fun pL : (ℕ × ℕ) × List (ℕ × ℕ × ℕ) ↦
        ∀ t ∈ pL.2, pTagged (pL.1.1, t) :=
      (rePred_forall_mem_list hpTagged).comp
        ((Computable.fst.comp Computable.fst).pair Computable.snd)
    have hmap_snd : Computable fun pL : (ℕ × ℕ) × List (ℕ × ℕ × ℕ) ↦
        shrunkCode (pL.2.map Prod.snd) :=
      hshrunkCode.comp (computable_list_map Computable.snd (Computable.snd.comp Computable.snd).to₂)
    have hq_rat : Computable fun pL : (ℕ × ℕ) × List (ℕ × ℕ × ℕ) ↦
        (1 : ℚ) - (2⁻¹ : ℚ) ^ (pL.1.2 + 1) :=
      computable_rat_sub.comp (Computable.const 1)
        (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ))
          (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const 1)))
    have h2 : REPred fun pL : (ℕ × ℕ) × List (ℕ × ℕ × ℕ) ↦
        ((1 - (2⁻¹ : ℚ) ^ (pL.1.2 + 1) : ℚ) : ℝ) <
          μ.real (shrunkCover (pL.2.map Prod.snd)) :=
      (hμ.rePred_lt_measure_biUnion_basisOpen.comp (hmap_snd.pair hq_rat)).of_eq fun pL ↦ by
        dsimp only; rw [hshrunk_eq]
    exact rePred_and h1 h2
  have hex_good : ∀ n m : ℕ, ∃ L : List (ℕ × ℕ × ℕ), GoodList ((n, m), L) := by
    intro n m
    have hU_eq_n : U n = ⋃ p : ℕ × ℕ, if RU (n, p.1) then
        EffectiveRegularSpace.basisOpen (X := X) (EffectiveRegularSpace.basisShrink X p.1 p.2)
        else ∅ := by
      rw [hU_eq n]; ext x; simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨k, hk, hxk⟩
        rw [← EffectiveRegularSpace.iUnion_basisOpen_basisShrink (X := X) k, Set.mem_iUnion] at hxk
        obtain ⟨t, hxt⟩ := hxk
        exact ⟨(k, t), by simp [hk, hxt]⟩
      · rintro ⟨⟨k, t⟩, hx⟩
        split_ifs at hx with hk
        · exact ⟨k, hk, by
            rw [← EffectiveRegularSpace.iUnion_basisOpen_basisShrink (X := X) k]
            exact Set.mem_iUnion.mpr ⟨t, hx⟩⟩
        · exact False.elim hx
    have hV_eq_n : V n = ⋃ p : ℕ × ℕ, if RV (n, p.1) then
        EffectiveRegularSpace.basisOpen (X := X) (EffectiveRegularSpace.basisShrink X p.1 p.2)
        else ∅ := by
      rw [hV_eq n]; ext x; simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨k, hk, hxk⟩
        rw [← EffectiveRegularSpace.iUnion_basisOpen_basisShrink (X := X) k, Set.mem_iUnion] at hxk
        obtain ⟨t, hxt⟩ := hxk
        exact ⟨(k, t), by simp [hk, hxt]⟩
      · rintro ⟨⟨k, t⟩, hx⟩
        split_ifs at hx with hk
        · exact ⟨k, hk, by
            rw [← EffectiveRegularSpace.iUnion_basisOpen_basisShrink (X := X) k]
            exact Set.mem_iUnion.mpr ⟨t, hx⟩⟩
        · exact False.elim hx
    let S : ℕ → Set X := fun N ↦
      ⋃ r ∈ List.range N,
        (if RV (n, r.unpair.1) then
          EffectiveRegularSpace.basisOpen (X := X)
            (EffectiveRegularSpace.basisShrink X r.unpair.1 r.unpair.2) else ∅) ∪
        (if RU (n, r.unpair.1) then
          EffectiveRegularSpace.basisOpen (X := X)
            (EffectiveRegularSpace.basisShrink X r.unpair.1 r.unpair.2) else ∅)
    have hS_mono : Monotone S := fun a b hab x hx ↦ by
      rcases Set.mem_iUnion₂.mp hx with ⟨r, hr, hxr⟩
      exact Set.mem_iUnion₂.mpr ⟨r, List.mem_range.mpr ((List.mem_range.mp hr).trans_le hab), hxr⟩
    have hS_union : (⋃ N : ℕ, S N) = U n ∪ V n := by
      rw [hU_eq_n, hV_eq_n]; ext x
      simp only [S, Set.mem_iUnion, Set.mem_union, List.mem_range, exists_prop]
      constructor
      · rintro ⟨_, r, _, hxr | hxr⟩
        · exact Or.inr ⟨(r.unpair.1, r.unpair.2), hxr⟩
        · exact Or.inl ⟨(r.unpair.1, r.unpair.2), hxr⟩
      · rintro (⟨p, hxp⟩ | ⟨p, hxp⟩)
        · exact ⟨Nat.pair p.1 p.2 + 1, Nat.pair p.1 p.2, Nat.lt_succ_self _,
            Or.inr (by simpa [Nat.unpair_pair] using hxp)⟩
        · exact ⟨Nat.pair p.1 p.2 + 1, Nat.pair p.1 p.2, Nat.lt_succ_self _,
            Or.inl (by simpa [Nat.unpair_pair] using hxp)⟩
    have hUV_one : μ.real (U n ∪ V n) = 1 := by
      have hmeas : MeasurableSet (U n ∪ V n) := (hU.isOpen n).union (hV.isOpen n) |>.measurableSet
      have hsum := MeasureTheory.measureReal_add_measureReal_compl hmeas (μ := μ)
      have hcomp_zero : μ.real (U n ∪ V n)ᶜ = 0 := by
        rw [MeasureTheory.measureReal_def, hnull n, ENNReal.toReal_zero]
      have huniv : μ.real Set.univ = 1 := by
        rw [MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
      linarith
    have htend : Filter.Tendsto (fun N ↦ μ.real (S N)) Filter.atTop (nhds 1) := by
      have ht := (ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top μ (⋃ N, S N))).comp
        (MeasureTheory.tendsto_measure_iUnion_atTop hS_mono)
      change Filter.Tendsto (fun N ↦ μ.real (S N)) Filter.atTop
        (nhds (μ.real (⋃ N, S N))) at ht
      rwa [hS_union, hUV_one] at ht
    have hlt : ((1 - (2⁻¹ : ℚ) ^ (m + 1) : ℚ) : ℝ) < 1 := by
      push_cast
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
      linarith
    obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds hlt)).exists
    let L : List (ℕ × ℕ × ℕ) :=
      ((List.range N).filter (fun r ↦ decide (RV (n, r.unpair.1)))).map
          (fun r ↦ (0, r.unpair.1, r.unpair.2)) ++
      ((List.range N).filter (fun r ↦ decide (RU (n, r.unpair.1)))).map
          (fun r ↦ (1, r.unpair.1, r.unpair.2))
    refine ⟨L, ?_, ?_⟩
    · intro t ht
      simp only [L, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at ht
      rcases ht with ⟨r, ⟨_, hr⟩, rfl⟩ | ⟨r, ⟨_, hr⟩, rfl⟩
      · exact Or.inl ⟨rfl, hr⟩
      · exact Or.inr ⟨rfl, hr⟩
    · refine hN.trans_le (MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top μ _))
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨r, hr, hxr⟩
      have hrN : r < N := List.mem_range.mp hr
      dsimp only [shrunkCover]
      rcases hxr with hxr | hxr
      · split_ifs at hxr with hrv
        · refine Set.mem_iUnion₂.mpr ⟨r.unpair, ?_, hxr⟩
          simp only [L, List.mem_map, List.mem_append, List.mem_filter, List.mem_range,
            decide_eq_true_eq]
          exact ⟨(0, r.unpair.1, r.unpair.2), Or.inl ⟨r, ⟨hrN, hrv⟩, rfl⟩, rfl⟩
        · exact False.elim hxr
      · split_ifs at hxr with hru
        · refine Set.mem_iUnion₂.mpr ⟨r.unpair, ?_, hxr⟩
          simp only [L, List.mem_map, List.mem_append, List.mem_filter, List.mem_range,
            decide_eq_true_eq]
          exact ⟨(1, r.unpair.1, r.unpair.2), Or.inr ⟨r, ⟨hrN, hru⟩, rfl⟩, rfl⟩
        · exact False.elim hxr
  obtain ⟨cG, hcG_dom⟩ := exists_code_rePred hGoodList
  have hcode_dom : ∀ (n m : ℕ) (L : List (ℕ × ℕ × ℕ)),
      GoodList ((n, m), L) ↔ (cG.eval (Encodable.encode ((n, m), L))).Dom := fun n m L ↦
    hcG_dom ((n, m), L)
  let checkList : (ℕ × ℕ) → ℕ → Option (List (ℕ × ℕ × ℕ)) := fun nm s ↦
    let L := Denumerable.ofNat (List (ℕ × ℕ × ℕ)) s.unpair.2
    if (cG.evaln s.unpair.1 (Encodable.encode (nm, L))).isSome then some L else none
  have hcheckList_comp : Computable₂ checkList := by
    have hL : Computable fun q : (ℕ × ℕ) × ℕ ↦
        Denumerable.ofNat (List (ℕ × ℕ × ℕ)) q.2.unpair.2 :=
      (Computable.ofNat (List (ℕ × ℕ × ℕ))).comp
        ((Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd)
    have hisSome : Computable fun q : (ℕ × ℕ) × ℕ ↦
        (cG.evaln q.2.unpair.1 (Encodable.encode (q.1,
          Denumerable.ofNat (List (ℕ × ℕ × ℕ)) q.2.unpair.2))).isSome :=
      (Primrec.option_isSome.to_comp.comp <| Nat.Partrec.Code.primrec_evaln.to_comp.comp <|
        ((Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd |>.pair
            (Computable.const cG)).pair <|
          Computable.encode.comp (Computable.fst.pair hL))
    exact (Computable.cond hisSome (Computable.option_some.comp hL)
      (Computable.const (none : Option (List (ℕ × ℕ × ℕ))))).to₂.of_eq fun q ↦ by
        dsimp only [checkList]
        cases (cG.evaln q.2.unpair.1 (Encodable.encode (q.1,
          Denumerable.ofNat (List (ℕ × ℕ × ℕ)) q.2.unpair.2))).isSome <;> rfl
  have hsearch_part : Partrec fun nm : ℕ × ℕ ↦ Nat.rfindOpt (checkList nm) :=
    Partrec.rfindOpt hcheckList_comp
  have hsearch_dom : ∀ nm : ℕ × ℕ, (Nat.rfindOpt (checkList nm)).Dom := by
    intro ⟨n, m⟩
    obtain ⟨L, hL⟩ := hex_good n m
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp ((hcode_dom n m L).mp hL)
    obtain ⟨st, hst⟩ := Nat.Partrec.Code.evaln_complete.mp hv
    refine Nat.rfindOpt_dom.mpr ⟨Nat.pair st (Encodable.encode L), L, ?_⟩
    have hsome : (cG.evaln st (Encodable.encode ((n, m), L))).isSome = true :=
      Option.isSome_iff_exists.mpr ⟨v, hst⟩
    dsimp only [checkList]
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, hsome, ↓reduceIte, Option.mem_def]
  let pickL : ℕ × ℕ → List (ℕ × ℕ × ℕ) := fun nm ↦
    (Nat.rfindOpt (checkList nm)).get (hsearch_dom nm)
  have hpickL_comp : Computable pickL :=
    Partrec.of_eq_tot hsearch_part fun nm ↦ Part.get_mem (hsearch_dom nm)
  have hpickL_good : ∀ n m : ℕ, GoodList ((n, m), pickL (n, m)) := by
    intro n m
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec (Part.get_mem (hsearch_dom (n, m)))
    dsimp only [checkList] at hs
    split_ifs at hs with hev
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hev
      have hL_eq : Denumerable.ofNat (List (ℕ × ℕ × ℕ)) s.unpair.2 = pickL (n, m) :=
        Option.some.inj hs
      rw [← hL_eq]
      exact (hcode_dom n m _).mpr
        (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)
    · cases hs
  let O : ℕ × ℕ → Set X := fun nm ↦ (closedCover ((pickL nm).map Prod.snd))ᶜ
  have hO_sig : IsUniformSigma01 O :=
    isUniformSigma01_compl_biUnion_closedApprox.comp_computable
      ((computable_list_map Computable.id (Computable.snd.comp Computable.snd).to₂).comp
        hpickL_comp)
  have hO_meas : ∀ n m : ℕ, μ (O (n, m)) ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + 1) := fun n m ↦ by
    have hgood := (hpickL_good n m).2
    have hsub : shrunkCover ((pickL (n, m)).map Prod.snd) ⊆
        closedCover ((pickL (n, m)).map Prod.snd) := hshrunk_sub_closed _
    have hreal_closed : ((1 - (2⁻¹ : ℚ) ^ (m + 1) : ℚ) : ℝ) <
        μ.real (closedCover ((pickL (n, m)).map Prod.snd)) :=
      hgood.trans_le (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top μ _))
    have hclosed_meas : MeasurableSet (closedCover ((pickL (n, m)).map Prod.snd)) := by
      dsimp only [closedCover]
      induction (pickL (n, m)).map Prod.snd with
      | nil => simp
      | cons p M ih =>
        simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left]
        exact (measurableSet_closedApprox p.1 p.2).union ih
    have hsum : μ.real (closedCover ((pickL (n, m)).map Prod.snd)) + μ.real (O (n, m)) = 1 := by
      dsimp only [O]
      rw [MeasureTheory.measureReal_add_measureReal_compl hclosed_meas,
        MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
    have hO_real : μ.real (O (n, m)) ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by
      push_cast at hreal_closed; linarith
    rw [← MeasureTheory.ofReal_measureReal (MeasureTheory.measure_ne_top μ _)]
    exact (ENNReal.ofReal_le_ofReal hO_real).trans_eq (by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_ofNat])
  have hO_meas' : ∀ n m : ℕ, μ (O (n, m)) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := fun n m ↦
    (hO_meas n m).trans (pow_le_pow_right_of_le_one' (by norm_num) (Nat.le_succ m))
  obtain ⟨c, hc_comp, hc_sub⟩ := computable_shift_subset_universalMeasureMLTest hμ hO_sig hO_meas'
  have hlayer_sub : ∀ n d : ℕ,
      randomnessLayer μ d ⊆ closedCover ((pickL (n, d + c n)).map Prod.snd) := by
    intro n d x hxR
    by_contra hnot
    have hxO : x ∈ O (n, d + c n) := hnot
    exact (mem_randomnessLayer_iff.mp hxR) (hc_sub n d hxO)
  let Piece : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → Set X := fun q ↦
    EffectiveRegularSpace.basisOpen (X := X) q.2.2.1
  have hPiece_sig : IsUniformSigma01 Piece := by
    refine isUniformSigma01_iff.mpr ⟨fun p ↦ p.2 = p.1.2.2.1,
      (computablePred_encode_eq Computable.snd
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))).to_re,
      fun q ↦ ?_⟩
    ext x; simp [Piece]
  let P_false : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) → Prop := fun q ↦
    q.1.2 = 1 ∧ q.2 ∈ pickL (q.1.1.1, q.1.1.2 + c q.1.1.1) ∧ q.2.1 = 0
  let P_true : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) → Prop := fun q ↦
    q.1.2 = 2 ∧ q.2 ∈ pickL (q.1.1.1, q.1.1.2 + c q.1.1.1) ∧ q.2.1 = 1
  have hmem_pick : ComputablePred fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) ↦
      q.2 ∈ pickL (q.1.1.1, q.1.1.2 + c q.1.1.1) :=
    computablePred_mem_list Computable.snd
      (hpickL_comp.comp
        ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          (Primrec.nat_add.to_comp.comp
            (Computable.snd.comp (Computable.fst.comp Computable.fst))
            (hc_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))))
  have hP_false : ComputablePred P_false :=
    ComputablePred.and
      (computablePred_encode_eq (Computable.snd.comp Computable.fst) (Computable.const 1))
      (ComputablePred.and hmem_pick
        (computablePred_encode_eq (Computable.fst.comp Computable.snd) (Computable.const 0)))
  have hP_true : ComputablePred P_true :=
    ComputablePred.and
      (computablePred_encode_eq (Computable.snd.comp Computable.fst) (Computable.const 2))
      (ComputablePred.and hmem_pick
        (computablePred_encode_eq (Computable.fst.comp Computable.snd) (Computable.const 1)))
  let A_false : (ℕ × ℕ) × ℕ → Set X := fun ndj ↦
    ⋃ (t : ℕ × ℕ × ℕ) (_ : P_false (ndj, t)), Piece (ndj.1, t)
  let A_true : (ℕ × ℕ) × ℕ → Set X := fun ndj ↦
    ⋃ (t : ℕ × ℕ × ℕ) (_ : P_true (ndj, t)), Piece (ndj.1, t)
  let A_univ : (ℕ × ℕ) × ℕ → Set X := fun ndj ↦
    ⋃ (_ : ℕ) (_ : (ndj.2 ≥ 3 : Prop)), Set.univ
  have hA_false : IsUniformSigma01 A_false :=
    (hPiece_sig.comp_computable
      ((Computable.fst.comp Computable.fst).pair Computable.snd)).biUnion_rePred hP_false.to_re
  have hA_true : IsUniformSigma01 A_true :=
    (hPiece_sig.comp_computable
      ((Computable.fst.comp Computable.fst).pair Computable.snd)).biUnion_rePred hP_true.to_re
  have hA_univ : IsUniformSigma01 A_univ := by
    have hge : ComputablePred fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ 3 ≤ p.1.2 :=
      Computable.computablePred (p := fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ 3 ≤ p.1.2)
        ((Primrec.nat_le.comp (Primrec.const 3)
          (Primrec.snd.comp Primrec.fst)).decide.to_comp.of_eq fun _ ↦ by simp)
    have huniv : IsUniformSigma01 (fun _ : ((ℕ × ℕ) × ℕ) × ℕ ↦ (Set.univ : Set X)) :=
      isUniformSigma01_iff.mpr
        ⟨fun p ↦ p.2 = EffectiveRegularSpace.basisUniv X,
          (computablePred_encode_eq Computable.snd
            (Computable.const (EffectiveRegularSpace.basisUniv X))).to_re,
          fun _ ↦ by ext x; simp⟩
    exact isUniformSigma01_congr (fun ndj ↦ by ext x; simp [A_univ])
      (huniv.biUnion_rePred hge.to_re)
  let Wres : (ℕ × ℕ) × ℕ → Set X := fun ndj ↦ (A_false ndj ∪ A_true ndj) ∪ A_univ ndj
  have hWres : IsUniformSigma01 Wres := (hA_false.union hA_true).union hA_univ
  refine isUniformLayerwiseComputable_iff.mpr ⟨Wres, hWres, fun n d j ↦ ?_⟩
  have hpick_sub_U : ∀ t ∈ pickL (n, d + c n), t.1 = 1 →
      EffectiveRegularSpace.basisOpen (X := X) t.2.1 ⊆ U n := by
    intro t ht ht1
    rcases (hpickL_good n (d + c n)).1 t ht with ⟨ht0, _⟩ | ⟨_, hru⟩
    · omega
    · rw [hU_eq n]; exact Set.subset_iUnion₂_of_subset t.2.1 hru Set.Subset.rfl
  have hpick_sub_V : ∀ t ∈ pickL (n, d + c n), t.1 = 0 →
      EffectiveRegularSpace.basisOpen (X := X) t.2.1 ⊆ V n := by
    intro t ht ht0
    rcases (hpickL_good n (d + c n)).1 t ht with ⟨_, hrv⟩ | ⟨ht1, _⟩
    · rw [hV_eq n]; exact Set.subset_iUnion₂_of_subset t.2.1 hrv Set.Subset.rfl
    · omega
  rcases j with _ | _ | _ | j
  · have hW0 : Wres ((n, d), 0) = ∅ := by
      ext x; simp [Wres, A_false, A_true, A_univ, P_false, P_true]
    rw [basisOpen_bool_zero, hW0]
    simp
  · have hW1 : Wres ((n, d), 1) =
        ⋃ (t : ℕ × ℕ × ℕ) (_ : t ∈ pickL (n, d + c n) ∧ t.1 = 0),
          EffectiveRegularSpace.basisOpen (X := X) t.2.1 := by
      ext x; simp [Wres, A_false, A_true, A_univ, P_false, P_true, Piece]
    rw [basisOpen_bool_one, hW1]
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      decide_eq_false_iff_not, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hxR, hnotU⟩
      have hcov := hlayer_sub n d hxR
      rcases Set.mem_iUnion₂.mp hcov with ⟨p, hp, hxp⟩
      simp only [List.mem_map] at hp
      rcases hp with ⟨t, htL, rfl⟩
      have hxt_open : x ∈ EffectiveRegularSpace.basisOpen (X := X) t.2.1 :=
        EffectiveRegularSpace.closedApprox_subset_basisOpen t.2.1 t.2.2 hxp
      rcases (hpickL_good n (d + c n)).1 t htL with ⟨ht0, _⟩ | ⟨ht1, _⟩
      · exact ⟨hxR, t, ⟨htL, ht0⟩, hxt_open⟩
      · exact False.elim (hnotU (hpick_sub_U t htL ht1 hxt_open))
    · rintro ⟨hxR, t, ⟨htL, ht0⟩, hxt⟩
      exact ⟨hxR, fun hxU ↦ Set.disjoint_left.mp (hdisj n) hxU (hpick_sub_V t htL ht0 hxt)⟩
  · have hW2 : Wres ((n, d), 2) =
        ⋃ (t : ℕ × ℕ × ℕ) (_ : t ∈ pickL (n, d + c n) ∧ t.1 = 1),
          EffectiveRegularSpace.basisOpen (X := X) t.2.1 := by
      ext x; simp [Wres, A_false, A_true, A_univ, P_false, P_true, Piece]
    rw [basisOpen_bool_two, hW2]
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      decide_eq_true_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hxR, hxU⟩
      have hcov := hlayer_sub n d hxR
      rcases Set.mem_iUnion₂.mp hcov with ⟨p, hp, hxp⟩
      simp only [List.mem_map] at hp
      rcases hp with ⟨t, htL, rfl⟩
      have hxt_open : x ∈ EffectiveRegularSpace.basisOpen (X := X) t.2.1 :=
        EffectiveRegularSpace.closedApprox_subset_basisOpen t.2.1 t.2.2 hxp
      rcases (hpickL_good n (d + c n)).1 t htL with ⟨ht0, _⟩ | ⟨ht1, _⟩
      · exact False.elim (Set.disjoint_left.mp (hdisj n) hxU (hpick_sub_V t htL ht0 hxt_open))
      · exact ⟨hxR, t, ⟨htL, ht1⟩, hxt_open⟩
    · rintro ⟨hxR, t, ⟨htL, ht1⟩, hxt⟩
      exact ⟨hxR, hpick_sub_U t htL ht1 hxt⟩
  · have hW3 : Wres ((n, d), j + 3) = Set.univ := by
      ext x; simp [Wres, A_univ]
    rw [basisOpen_bool_of_three_le (by omega), hW3, Set.preimage_univ]

/-- **Disjoint `\Sigma^0_1` Partition Indicator (Single Map)**: if `U, V : Set X` are disjoint
`\Sigma^0_1` sets whose union has full `μ`-measure, then `fun x ↦ decide (x ∈ U)` is
`μ`-layerwise computable. -/
theorem isLayerwiseComputable_decide_of_disjoint_sigma01 [OpensMeasurableSpace X]
    {μ : MeasureTheory.Measure X} (hμ : IsComputableProbabilityMeasure μ)
    {U V : Set X} [DecidablePred (· ∈ U)] (hU : IsSigma01 U) (hV : IsSigma01 V)
    (hdisj : Disjoint U V) (hnull : μ (U ∪ V)ᶜ = 0) :
    IsLayerwiseComputable μ (fun x ↦ decide (x ∈ U)) := by
  classical
  obtain ⟨RU, hRU, hU_eq⟩ := isSigma01_iff.mp hU
  obtain ⟨RV, hRV, hV_eq⟩ := isSigma01_iff.mp hV
  have hU_unif : IsUniformSigma01 (fun _ : ℕ ↦ U) :=
    isUniformSigma01_iff.mpr ⟨fun p ↦ RU p.2, hRU.comp Computable.snd, fun _ ↦ hU_eq⟩
  have hV_unif : IsUniformSigma01 (fun _ : ℕ ↦ V) :=
    isUniformSigma01_iff.mpr ⟨fun p ↦ RV p.2, hRV.comp Computable.snd, fun _ ↦ hV_eq⟩
  exact (isUniformLayerwiseComputable_decide_of_disjoint_sigma01 hμ hU_unif hV_unif
    (fun _ ↦ hdisj) (fun _ ↦ hnull)).isLayerwiseComputable 0

end CompositionAndDisjointPartitions

section Witnesses

/-- Non-vacuity witness: the first-coordinate projection `fun X : ℕ → Bool ↦ X 0` is
`fairCoinMeasure`-layerwise computable and takes both Boolean values. -/
theorem exists_isLayerwiseComputable_bool_step :
    ∃ f : (ℕ → Bool) → Bool,
      IsLayerwiseComputable fairCoinMeasure f ∧ (∃ X, f X = true) ∧ (∃ X, f X = false) := by
  refine ⟨fun X ↦ X 0, ?_, ⟨fun _ ↦ true, rfl⟩, ⟨fun _ ↦ false, rfl⟩⟩
  refine IsLayerwiseComputable.of_isUniformSigma01_preimage fairCoinMeasure ?_
  have hP : REPred fun p : ℕ × ℕ ↦
      (p.1 = 1 ∧ p.2 = singleCoordBasisCode 0 1) ∨
        (p.1 = 2 ∧ p.2 = singleCoordBasisCode 0 2) ∨
        (3 ≤ p.1 ∧ p.2 = EffectiveRegularSpace.basisUniv (ℕ → Bool)) := by
    have h1 := (ComputablePred.and
      (computablePred_encode_eq Computable.fst (Computable.const 1))
      (computablePred_encode_eq Computable.snd (Computable.const (singleCoordBasisCode 0 1)))).to_re
    have h2 := (ComputablePred.and
      (computablePred_encode_eq Computable.fst (Computable.const 2))
      (computablePred_encode_eq Computable.snd (Computable.const (singleCoordBasisCode 0 2)))).to_re
    have h3 := (ComputablePred.and
      (Computable.computablePred (p := fun p : ℕ × ℕ ↦ 3 ≤ p.1)
        ((Primrec.nat_le.comp (Primrec.const 3) Primrec.fst).decide.to_comp.of_eq fun _ ↦ by
          simp))
      (computablePred_encode_eq Computable.snd
        (Computable.const (EffectiveRegularSpace.basisUniv (ℕ → Bool))))).to_re
    exact rePred_or h1 (rePred_or h2 h3)
  refine isUniformSigma01_iff.mpr ⟨_, hP, fun j ↦ ?_⟩
  rcases j with _ | _ | _ | j
  · ext X; simp [basisOpen_bool_zero]
  · ext X; simp [basisOpen_bool_one]
  · ext X; simp [basisOpen_bool_two]
  · have hb : EffectiveRegularSpace.basisOpen (X := Bool) (j + 3) = Set.univ :=
      basisOpen_bool_of_three_le (by omega)
    rw [hb, Set.preimage_univ]
    ext X; simp

/-- Sharpness witness: there exists a map `f : (ℕ → Bool) → Bool` that is not
`fairCoinMeasure`-layerwise computable. -/
theorem exists_not_isLayerwiseComputable_fairCoin :
    ∃ f : (ℕ → Bool) → Bool, ¬ IsLayerwiseComputable fairCoinMeasure f := by
  classical
  let MLR : Set (ℕ → Bool) := {X : ℕ → Bool | IsMeasureMLRandom fairCoinMeasure X}
  have hnull : MeasureTheory.NullSingletonClass fairCoinMeasure :=
    ⟨fairCoinMeasure_singleton⟩
  have hMLR_unc : ¬ MLR.Countable := fun hcnt ↦ by
    have hzero : fairCoinMeasure MLR = 0 := hcnt.measure_zero fairCoinMeasure
    have hone : fairCoinMeasure MLR = 1 := measure_isMeasureMLRandom_eq_one fairCoinMeasure
    rw [hzero] at hone
    exact zero_ne_one hone
  have hunc_fn : ¬ Set.Countable (Set.univ : Set (MLR → Bool)) := by
    intro hcnt
    have hcard : Cardinal.mk (MLR → Bool) ≤ Cardinal.aleph0 := by
      rw [← Cardinal.mk_univ]
      exact Cardinal.le_aleph0_iff_set_countable.mpr hcnt
    have hcantor : Cardinal.mk MLR < Cardinal.mk (MLR → Bool) := by
      have hinj : Function.Injective (fun S : Set MLR ↦ (fun x : MLR ↦ decide (x ∈ S))) := by
        intro S₁ S₂ h
        ext x
        have hx := congr_fun h x
        simpa using hx
      have hle : Cardinal.mk (Set MLR) ≤ Cardinal.mk (MLR → Bool) :=
        Cardinal.mk_le_of_injective hinj
      rw [Cardinal.mk_set] at hle
      exact (Cardinal.cantor (Cardinal.mk MLR)).trans_le hle
    have hlt : Cardinal.mk MLR < Cardinal.aleph0 := hcantor.trans_le hcard
    exact hMLR_unc (Cardinal.le_aleph0_iff_set_countable.mp hlt.le)
  let decodeLayerFn (W : ℕ × ℕ → Set (ℕ → Bool)) : MLR → Bool := fun X ↦
    decide (∃ d : ℕ, X.1 ∈ randomnessLayer fairCoinMeasure d ∩ W (d, 2))
  have hcnt_img :
      (decodeLayerFn '' {W : ℕ × ℕ → Set (ℕ → Bool) | IsUniformSigma01 W}).Countable :=
    (countable_isUniformSigma01 (X := ℕ → Bool) (ι := ℕ × ℕ)).image decodeLayerFn
  have hnot_mem : ∃ g : MLR → Bool,
      g ∉ decodeLayerFn '' {W : ℕ × ℕ → Set (ℕ → Bool) | IsUniformSigma01 W} := by
    by_contra h
    push Not at h
    exact hunc_fn (hcnt_img.mono fun g _ ↦ h g)
  obtain ⟨g, hg_not⟩ := hnot_mem
  let f : (ℕ → Bool) → Bool := fun X ↦ if hX : X ∈ MLR then g ⟨X, hX⟩ else false
  refine ⟨f, fun hf ↦ hg_not ?_⟩
  obtain ⟨W, hW, hEq⟩ := isLayerwiseComputable_iff.mp hf
  refine ⟨W, hW, funext fun X ↦ ?_⟩
  obtain ⟨d₀, hXd₀⟩ := (isMeasureMLRandom_iff_exists_mem_randomnessLayer
    isComputableProbabilityMeasure_fairCoinMeasure).mp X.2
  have hiff : (∃ d : ℕ, X.1 ∈ randomnessLayer fairCoinMeasure d ∩ W (d, 2)) ↔
      g X = true := by
    constructor
    · rintro ⟨d, hXd, hXW⟩
      have hmem : X.1 ∈ randomnessLayer fairCoinMeasure d ∩
          f ⁻¹' EffectiveRegularSpace.basisOpen (X := Bool) 2 := by
        rw [hEq d 2]; exact ⟨hXd, hXW⟩
      have hftrue : f X.1 = true := by simpa [basisOpen_bool_two] using hmem.2
      simpa [f, X.2] using hftrue
    · intro hgtrue
      have hftrue : f X.1 = true := by simpa [f, X.2] using hgtrue
      have hmem : X.1 ∈ randomnessLayer fairCoinMeasure d₀ ∩
          f ⁻¹' EffectiveRegularSpace.basisOpen (X := Bool) 2 :=
        ⟨hXd₀, by simpa [basisOpen_bool_two] using hftrue⟩
      rw [hEq d₀ 2] at hmem
      exact ⟨d₀, hmem⟩
  dsimp only [decodeLayerFn]
  cases hgx : g X
  · rw [hgx] at hiff
    exact decide_eq_false (mt hiff.mp (by decide))
  · rw [hgx] at hiff
    exact decide_eq_true (hiff.mpr rfl)

/-- Sharpness witness for constants: relative to `fairCoinMeasure`, there exists a point `y₀` in
the effective regular space `ℕ → Bool` whose constant map is not `fairCoinMeasure`-layerwise
computable. -/
theorem exists_not_isLayerwiseComputable_const_fairCoin :
    ∃ y₀ : ℕ → Bool, ¬ IsLayerwiseComputable fairCoinMeasure (fun _ : ℕ → Bool ↦ y₀) := by
  classical
  let Φ : (ℕ → Bool) → Set ℕ := fun y ↦
    {j : ℕ | y ∈ EffectiveRegularSpace.basisOpen (X := ℕ → Bool) j}
  have hΦ_inj : Function.Injective Φ := by
    intro y₁ y₂ h
    ext n
    have hn : singleCoordBasisCode n 2 ∈ Φ y₁ ↔ singleCoordBasisCode n 2 ∈ Φ y₂ := by
      rw [h]
    simpa [Φ, basisOpen_singleCoordBasisCode, basisOpen_bool_two] using hn
  have hcnt_re : {P : Set ℕ | REPred (· ∈ P)}.Countable := by
    refine (Set.countable_range (fun c : Nat.Partrec.Code ↦ {j : ℕ | (c.eval j).Dom})).mono ?_
    rintro P hP
    obtain ⟨c, hc⟩ := exists_code_rePred hP
    exact ⟨c, Set.ext fun j ↦ (hc j).symm⟩
  have hunc_cantor : ¬ Set.Countable (Set.univ : Set (ℕ → Bool)) := by
    intro hcnt
    have hcard : Cardinal.mk (ℕ → Bool) ≤ Cardinal.aleph0 := by
      rw [← Cardinal.mk_univ]
      exact Cardinal.le_aleph0_iff_set_countable.mpr hcnt
    have hinj : Function.Injective (fun S : Set ℕ ↦ (fun n : ℕ ↦ decide (n ∈ S))) := by
      intro S₁ S₂ h
      ext n
      simpa using congr_fun h n
    have hle : Cardinal.mk (Set ℕ) ≤ Cardinal.mk (ℕ → Bool) :=
      Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_set, Cardinal.mk_nat] at hle
    have hcantor : Cardinal.aleph0 < Cardinal.mk (ℕ → Bool) :=
      (Cardinal.cantor Cardinal.aleph0).trans_le hle
    exact not_le_of_gt hcantor hcard
  have hex : ∃ y₀ : ℕ → Bool, ¬ REPred fun j : ℕ ↦
      y₀ ∈ EffectiveRegularSpace.basisOpen (X := ℕ → Bool) j := by
    by_contra h
    push Not at h
    have hsub : (Set.univ : Set (ℕ → Bool)) ⊆ Φ ⁻¹' {P : Set ℕ | REPred (· ∈ P)} :=
      fun y _ ↦ h y
    exact hunc_cantor ((hcnt_re.preimage hΦ_inj).mono hsub)
  obtain ⟨y₀, hy₀⟩ := hex
  refine ⟨y₀, fun hc ↦ hy₀ ?_⟩
  exact (isLayerwiseComputable_const_iff isComputableProbabilityMeasure_fairCoinMeasure y₀).mp hc

end Witnesses

end Computability
