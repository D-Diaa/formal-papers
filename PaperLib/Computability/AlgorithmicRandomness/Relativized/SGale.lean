module

public import PaperLib.Computability.AlgorithmicRandomness.KraftChaitin
public import PaperLib.Computability.AlgorithmicRandomness.TreeMartingale
public import PaperLib.Computability.AlgorithmicRandomness.Relativized.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Computability.ComputableAnalysis.LeftComputableReal
import PaperLib.Computability.KolmogorovComplexity.Invariance
import PaperLib.Computability.KolmogorovComplexity.Kraft
import PaperLib.Computability.KolmogorovComplexity.UpperBound
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Computability.Halting
import Mathlib.Order.Filter.AtTopBot.Tendsto
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Code
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Relative

/-!
# Relativized Left-C.E. Functions, $s$-Gales, and Domination

Relativized left-computably enumerable functions, $s$-gales and $s$-supergales, and left-c.e.
rational-exponent gale domination on `ℕ → Bool`:

1. **Relativized left-c.e. functions (`PaperLib.Computability.IsLeftCEIn`)**:
   Real-valued functions on `[Primcodable α]` with `REPredIn {seqOracle O}` strict lower cuts,
   closure under sums, positive rational scaling, computable precomposition, monotone computable
   rational approximation, and countable exponential sums.
2. **$s$-Gales, $s$-supergales, and strong success**:
   `PaperLib.Computability.IsSGale`, `PaperLib.Computability.IsSSupergale`,
   `PaperLib.Computability.IsCESGaleIn`,
   `PaperLib.Computability.IsCESSupergaleIn`, `PaperLib.Computability.StronglySucceedsOn`, rescaling
   between
   $s$-(super)gales and tree (super)martingales, and the level-$n$ weighted sum bound.
3. **Gale lift and left-c.e. gale domination**:
   `PaperLib.Computability.galeLift`, counterexample to same-exponent left-c.e. preservation
   (`PaperLib.Computability.exists_isCESSupergale_galeLift_not_isLeftCE`), and pointwise domination
   by an
   $O$-left-c.e. $q'$-gale for every rational `q' > q`
   (`PaperLib.Computability.IsCESSupergaleIn.exists_isCESGaleIn_dominating_of_lt`).
-/

public section


open _root_.Computability

namespace PaperLib.Computability

section RelativizedLeftCE

private lemma seqOracle_eq_coe (O : ℕ → Bool) :
    seqOracle O = ((fun n : ℕ ↦ (bif O n then 1 else 0 : ℕ) : ℕ → ℕ) : ℕ →. ℕ) :=
  funext fun n ↦ (seqOracle_apply O n).trans (Part.coe_some _).symm

private abbrev encodeOf {α : Type*} [Primcodable α] (a : α) : ℕ :=
  @Encodable.encode α Primcodable.toEncodable a

private abbrev ratOfNat (n : ℕ) : ℚ := Denumerable.ofNat ℚ n

private lemma computable_ratOfNat : Computable ratOfNat :=
  Computable.ofNat ℚ

private lemma ratOfNat_encodeOf (r : ℚ) : ratOfNat (encodeOf r) = r :=
  Denumerable.ofNat_encode r

private lemma rePredIn_or {α : Type*} [Primcodable α] (O : ℕ → Bool) {p q : α → Prop}
    (hp : REPredIn {seqOracle O} p) (hq : REPredIn {seqOracle O} q) :
    REPredIn {seqOracle O} (fun a ↦ p a ∨ q a) := by
  rw [seqOracle_eq_coe O] at hp hq ⊢; exact hp.or hq

private lemma rePredIn_exists_nat {α : Type*} [Primcodable α] (O : ℕ → Bool)
    {p : α × ℕ → Prop} (hp : REPredIn {seqOracle O} p) :
    REPredIn {seqOracle O} (fun a ↦ ∃ n, p (a, n)) := by
  rw [seqOracle_eq_coe O] at hp ⊢; exact hp.exists_nat

private lemma rePredIn_exists_rat {α : Type*} [Primcodable α] (O : ℕ → Bool)
    {p : α × ℚ → Prop} (hp : REPredIn {seqOracle O} p) :
    REPredIn {seqOracle O} (fun a ↦ ∃ r : ℚ, p (a, r)) :=
  (rePredIn_exists_nat O (hp.preimage (ComputableIn.fst.pair
    (computable_ratOfNat.computableIn.comp ComputableIn.snd)))).of_eq fun _ ↦
    ⟨fun ⟨n, hn⟩ ↦ ⟨ratOfNat n, hn⟩, fun ⟨r, hr⟩ ↦
      ⟨encodeOf r, by rw [ratOfNat_encodeOf]; exact hr⟩⟩

/-- Conditional selection preserves `ComputableIn`. -/
lemma computableIn_cond {α β : Type*} [Primcodable α] [Primcodable β]
    {G : Set (ℕ →. ℕ)} {c : α → Bool} {f g : α → β}
    (hc : ComputableIn G c) (hf : ComputableIn G f) (hg : ComputableIn G g) :
    ComputableIn G (fun a ↦ bif c a then f a else g a) :=
  (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).computableIn.comp (hc.pair (hf.pair hg))

private lemma computableIn_comp₂ {α β γ δ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] [Primcodable δ] {O : Set (ℕ →. ℕ)} {f : β → γ → δ}
    (hf : Computable₂ f) {g : α → β} {h : α → γ}
    (hg : ComputableIn O g) (hh : ComputableIn O h) :
    ComputableIn O (fun a ↦ f (g a) (h a)) :=
  (ComputableIn.comp hf.computableIn (hg.pair hh)).of_eq fun _ ↦ rfl

private lemma computableIn_evalnBool (O : ℕ → Bool) (c : TauCeti.Oracle.Single.Code) :
    ComputableIn {seqOracle O} (fun p : ℕ × ℕ ↦
      (TauCeti.Oracle.Single.Code.evaln
        (fun z ↦ some (bif O z then (1 : ℕ) else 0)) p.1 c p.2).isSome) :=
  have hσ : ComputableIn₂ {seqOracle O} (fun (_ : ℕ) z ↦ bif O z then (1 : ℕ) else 0) :=
    (computableIn_cond (computableIn_self O) (ComputableIn.const 1)
      (ComputableIn.const 0)).comp ComputableIn.snd
  Primrec.option_isSome.computableIn.comp ((TauCeti.Oracle.Single.Code.computableIn_evaln hσ).comp
    ((ComputableIn.const (α := ℕ × ℕ) 0).pair
      (ComputableIn.fst.pair ((ComputableIn.const (α := ℕ × ℕ) c).pair ComputableIn.snd))))

private lemma computable_ratMax : Computable (fun p : ℚ × ℚ ↦ max p.1 p.2) := by
  obtain ⟨ble, hble, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  exact (hble.cond Computable.snd Computable.fst).of_eq fun ⟨u, v⟩ ↦ by
    have hiff : ble (u, v) = true ↔ u ≤ v := by rw [← congr_fun heq (u, v)]
    by_cases hle : u ≤ v
    · have h1 : ble (u, v) = true := hiff.mpr hle
      rw [max_eq_right hle, h1]; rfl
    · have h2 : ble (u, v) = false := Bool.eq_false_iff.mpr fun h ↦ hle (hiff.mp h)
      rw [max_eq_left (not_le.mp hle).le, h2]; rfl

private lemma computableIn_natFold {α : Type*} [Primcodable α] {O : Set (ℕ →. ℕ)}
    (op : ℚ → ℚ → ℚ) (hop : Computable₂ op) (f : α → ℕ → ℚ)
    (hf : ComputableIn₂ O f) :
    ComputableIn₂ O
      (fun a s ↦ Nat.rec (motive := fun _ ↦ ℚ) (0 : ℚ) (fun k acc ↦ op acc (f a k)) s) := by
  let step : (α × ℕ) → ℕ × ℚ → ℚ := fun p q ↦ op q.2 (f p.1 q.1)
  have hp2 : ComputableIn O (fun x : (α × ℕ) × (ℕ × ℚ) ↦ x.2.2) :=
    ComputableIn.snd.comp ComputableIn.snd
  have hfarg : ComputableIn O (fun x : (α × ℕ) × (ℕ × ℚ) ↦ (x.1.1, x.2.1)) :=
    (ComputableIn.fst.comp ComputableIn.fst).pair (ComputableIn.fst.comp ComputableIn.snd)
  have hf₀ : ComputableIn O (fun y : α × ℕ ↦ f y.1 y.2) := hf
  have hf' : ComputableIn O (fun x : (α × ℕ) × (ℕ × ℚ) ↦ f x.1.1 x.2.1) :=
    (ComputableIn.comp hf₀ hfarg).of_eq fun _ ↦ rfl
  have hstep : ComputableIn₂ O step :=
    (ComputableIn.comp hop.computableIn (hp2.pair hf')).of_eq fun _ ↦ rfl
  exact (ComputableIn.nat_rec ComputableIn.snd (ComputableIn.const (0 : ℚ)) hstep).of_eq
    fun ⟨a, s⟩ ↦ rfl

/-- A predicate decided by a computable boolean function is `REPredIn {seqOracle O}`. -/
lemma rePredIn_of_computable_bool {α : Type*} [Primcodable α] (O : ℕ → Bool)
    {p : α → Prop} {b : α → Bool} (hb : Computable b) (hb_eq : ∀ a, b a = true ↔ p a) :
    REPredIn {seqOracle O} p :=
  PaperLib.Computability.REPred.rePredIn
    (ComputablePred.computable_iff.mpr
      ⟨b, hb, funext fun a ↦ propext (hb_eq a).symm⟩).to_re

/-- A real-valued function `f : α → ℝ` on `[Primcodable α]` is left-c.e. relative to `O : ℕ → Bool`
if `{(a, q) : α × ℚ | (q : ℝ) < f a}` is `REPredIn {seqOracle O}`. -/
@[expose] def IsLeftCEIn {α : Type*} [Primcodable α] (O : ℕ → Bool) (f : α → ℝ) : Prop :=
  REPredIn {seqOracle O} (fun p : α × ℚ ↦ (p.2 : ℝ) < f p.1)

/-- Definitional unfolding of `PaperLib.Computability.IsLeftCEIn`. -/
lemma isLeftCEIn_def {α : Type*} [Primcodable α] (O : ℕ → Bool) (f : α → ℝ) :
    IsLeftCEIn O f = REPredIn {seqOracle O} (fun p : α × ℚ ↦ (p.2 : ℝ) < f p.1) := rfl

/-- Logical characterization of `PaperLib.Computability.IsLeftCEIn`. -/
@[simp, grind =] lemma isLeftCEIn_iff {α : Type*} [Primcodable α] {O : ℕ → Bool} {f : α → ℝ} :
    IsLeftCEIn O f ↔ REPredIn {seqOracle O} (fun p : α × ℚ ↦ (p.2 : ℝ) < f p.1) := Iff.rfl

/-- Relative to `fun _ ↦ false`, `PaperLib.Computability.IsLeftCEIn` coincides with `IsLeftCE`. -/
theorem isLeftCEIn_const_false_iff {α : Type*} [Primcodable α] {f : α → ℝ} :
    IsLeftCEIn (fun _ ↦ false) f ↔ IsLeftCE f := by
  rw [isLeftCEIn_iff, isLeftCE_iff, rePredIn_seqOracle_const_false_iff]

/-- Every unrelativized left-c.e. function is left-c.e. relative to any oracle `O`. -/
theorem IsLeftCE.isLeftCEIn {α : Type*} [Primcodable α] (O : ℕ → Bool) {f : α → ℝ}
    (hf : IsLeftCE f) : IsLeftCEIn O f :=
  PaperLib.Computability.REPred.rePredIn (isLeftCE_iff.mp hf)

/-- Relative left-c.e. regularity transfers upward along `seqOracle O₁ ≤ᵀ seqOracle O₂`. -/
theorem IsLeftCEIn.of_turingReducible {α : Type*} [Primcodable α] {O₁ O₂ : ℕ → Bool}
    {f : α → ℝ} (hred : seqOracle O₁ ≤ᵀ seqOracle O₂) (hf : IsLeftCEIn O₁ f) :
    IsLeftCEIn O₂ f := rePredIn_of_turingReducible hred hf

/-- Rational coercion `(Rat.cast : ℚ → ℝ)` is left-c.e. relative to every oracle `O`. -/
theorem isLeftCEIn_ratCast (O : ℕ → Bool) : IsLeftCEIn O (Rat.cast : ℚ → ℝ) :=
  IsLeftCE.isLeftCEIn O isLeftCE_ratCast

/-- Precomposition of an `O`-left-c.e. function with an `O`-computable map is `O`-left-c.e. -/
theorem IsLeftCEIn.comp_computableIn {α β : Type*} [Primcodable α] [Primcodable β]
    {O : ℕ → Bool} {f : β → ℝ} (hf : IsLeftCEIn O f) {g : α → β}
    (hg : ComputableIn {seqOracle O} g) : IsLeftCEIn O (fun a ↦ f (g a)) :=
  hf.preimage ((hg.comp ComputableIn.fst).pair ComputableIn.snd)

/-- Precomposition of an `O`-left-c.e. function with a computable map is `O`-left-c.e. -/
theorem IsLeftCEIn.comp {α β : Type*} [Primcodable α] [Primcodable β]
    {O : ℕ → Bool} {f : β → ℝ} (hf : IsLeftCEIn O f) {g : α → β} (hg : Computable g) :
    IsLeftCEIn O (fun a ↦ f (g a)) := hf.comp_computableIn hg.computableIn

/-- A constant function taking a rational value is `O`-left-c.e. for every oracle `O`. -/
theorem isLeftCEIn_const_rat {α : Type*} [Primcodable α] (O : ℕ → Bool) (q : ℚ) :
    IsLeftCEIn O (fun _ : α ↦ (q : ℝ)) := (isLeftCEIn_ratCast O).comp (Computable.const q)

/-- Pointwise sum of two `O`-left-c.e. functions is `O`-left-c.e. -/
theorem IsLeftCEIn.add {α : Type*} [Primcodable α] {O : ℕ → Bool} {f g : α → ℝ}
    (hf : IsLeftCEIn O f) (hg : IsLeftCEIn O g) : IsLeftCEIn O (fun a ↦ f a + g a) := by
  have h1 : REPredIn {seqOracle O} (fun p : (α × ℚ) × ℚ ↦ (p.2 : ℝ) < f p.1.1) :=
    hf.preimage ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd)
  have h2 : REPredIn {seqOracle O} (fun p : (α × ℚ) × ℚ ↦ ((p.1.2 - p.2 : ℚ) : ℝ) < g p.1.1) :=
    hg.preimage ((ComputableIn.fst.comp ComputableIn.fst).pair
      (computable_rat_sub.computableIn.comp
        ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd)))
  refine (rePredIn_exists_rat O (h1.and h2)).of_eq fun ⟨a, q⟩ ↦ ⟨?_, ?_⟩
  · rintro ⟨r, hr₁, hr₂⟩; rw [Rat.cast_sub] at hr₂; linarith
  · intro hlt; obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (sub_lt_iff_lt_add.mpr hlt)
    exact ⟨r, hr₂, by rw [Rat.cast_sub]; linarith⟩

/-- Pointwise multiplication of an `O`-left-c.e. function by a positive rational is `O`-left-c.e. -/
theorem IsLeftCEIn.rat_mul_of_pos {α : Type*} [Primcodable α] {O : ℕ → Bool} {f : α → ℝ}
    (hf : IsLeftCEIn O f) {c : ℚ} (hc : 0 < c) : IsLeftCEIn O (fun a ↦ (c : ℝ) * f a) := by
  have hdiv : ComputableIn {seqOracle O} (fun p : α × ℚ ↦ p.2 / c) :=
    computableIn_comp₂ computable_rat_div ComputableIn.snd (ComputableIn.const c)
  refine (hf.preimage (ComputableIn.fst.pair hdiv)).of_eq fun ⟨_, _⟩ ↦ ?_
  dsimp only; rw [Rat.cast_div, div_lt_iff₀' (Rat.cast_pos.mpr hc)]

/-- Pointwise multiplication of an `O`-left-c.e. function by a nonnegative rational is
`O`-left-c.e. -/
theorem IsLeftCEIn.rat_mul_of_nonneg {α : Type*} [Primcodable α] {O : ℕ → Bool} {f : α → ℝ}
    (hf : IsLeftCEIn O f) {c : ℚ} (hc : 0 ≤ c) : IsLeftCEIn O (fun a ↦ (c : ℝ) * f a) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simpa using isLeftCEIn_const_rat O (0 : ℚ)
  · exact hf.rat_mul_of_pos hpos

/-- Lower-bounded limit criterion for `PaperLib.Computability.IsLeftCEIn` without monotonicity. -/
lemma isLeftCEIn_of_le_tendsto_computableIn_rat {α : Type*} [Primcodable α]
    {O : ℕ → Bool} {f : α → ℝ} (g : ℕ → α → ℚ) (hg : ComputableIn₂ {seqOracle O} g)
    (hle : ∀ s a, (g s a : ℝ) ≤ f a)
    (htend : ∀ a : α, Filter.Tendsto (fun s ↦ (g s a : ℝ)) Filter.atTop (nhds (f a))) :
    IsLeftCEIn O f := by
  obtain ⟨flt, hflt, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
  have hq : ComputableIn {seqOracle O} (fun x : (α × ℚ) × ℕ ↦ x.1.2) :=
    ComputableIn.snd.comp ComputableIn.fst
  have hs : ComputableIn {seqOracle O} (fun x : (α × ℚ) × ℕ ↦ x.2) := ComputableIn.snd
  have ha : ComputableIn {seqOracle O} (fun x : (α × ℚ) × ℕ ↦ x.1.1) :=
    ComputableIn.fst.comp ComputableIn.fst
  have hg₀ : ComputableIn {seqOracle O} (fun p : ℕ × α ↦ g p.1 p.2) := hg
  have hg' : ComputableIn {seqOracle O} (fun x : (α × ℚ) × ℕ ↦ g x.2 x.1.1) :=
    (ComputableIn.comp hg₀ (hs.pair ha)).of_eq fun _ ↦ rfl
  have hb : ComputableIn {seqOracle O} (fun x : (α × ℚ) × ℕ ↦ flt (x.1.2, g x.2 x.1.1)) :=
    (ComputableIn.comp hflt.computableIn (hq.pair hg')).of_eq fun _ ↦ rfl
  have hpred : ComputablePredIn {seqOracle O} (fun x : (α × ℚ) × ℕ ↦ x.1.2 < g x.2 x.1.1) :=
    computablePredIn_iff.mpr ⟨_, hb, fun x ↦ by rw [← congr_fun heq (x.1.2, g x.2 x.1.1)]⟩
  refine (rePredIn_exists_nat O hpred.rePredIn).of_eq fun ⟨a, _⟩ ↦
    ⟨fun ⟨s, hs⟩ ↦ (Rat.cast_lt.mpr hs).trans_le (hle s a),
     fun hlt ↦ let ⟨s, hs⟩ := ((htend a).eventually (Ioi_mem_nhds hlt)).exists
       ⟨s, Rat.cast_lt.mp hs⟩⟩

/-- Monotone `O`-computable rational approximation criterion for
`PaperLib.Computability.IsLeftCEIn`. -/
theorem isLeftCEIn_of_tendsto_computableIn_rat {α : Type*} [Primcodable α] {O : ℕ → Bool}
    {f : α → ℝ} (g : ℕ → α → ℚ) (hg : ComputableIn₂ {seqOracle O} g)
    (hmono : ∀ a : α, Monotone (fun s ↦ g s a))
    (htend : ∀ a : α, Filter.Tendsto (fun s ↦ (g s a : ℝ)) Filter.atTop (nhds (f a))) :
    IsLeftCEIn O f :=
  isLeftCEIn_of_le_tendsto_computableIn_rat g hg (fun s a ↦ ge_of_tendsto (htend a)
    (Filter.eventually_atTop.mpr ⟨s, fun _ hst ↦ Rat.cast_le.mpr (hmono a hst)⟩)) htend

/-- If `f` is `O`-left-c.e. and `t` is `O`-computable rational-valued, `{a | (t a : ℝ) < f a}`
is `REPredIn {seqOracle O}`. -/
theorem rePredIn_gt_rat_of_isLeftCEIn {α : Type*} [Primcodable α] {O : ℕ → Bool}
    {f : α → ℝ} (hf : IsLeftCEIn O f) {t : α → ℚ} (ht : ComputableIn {seqOracle O} t) :
    REPredIn {seqOracle O} (fun a : α ↦ (t a : ℝ) < f a) := hf.preimage (ComputableIn.id.pair ht)

private lemma exists_computableIn_rat_tendsto_of_isLeftCEIn {α : Type*} [Primcodable α]
    {O : ℕ → Bool} {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a) (hf : IsLeftCEIn O f) :
    ∃ g : ℕ → α → ℚ, ComputableIn₂ {seqOracle O} g ∧
      (∀ s a, 0 ≤ g s a) ∧ (∀ s a, (g s a : ℝ) ≤ f a) ∧
      (∀ a, Filter.Tendsto (fun s ↦ (g s a : ℝ)) Filter.atTop (nhds (f a))) := by
  obtain ⟨c, hc⟩ := rePredIn_singleton_iff_exists_code.mp hf
  have hσ : ∀ z y,
      (some (bif O z then (1 : ℕ) else 0) : Option ℕ) = some y ↔ y ∈ seqOracle O z := fun z y ↦ by
    rw [seqOracle_apply, Part.mem_some_iff, Option.some.injEq, eq_comm]
  let cand : α → ℕ → ℕ → ℚ := fun a s m ↦ let q := ratOfNat m
    if decide (0 ≤ q) &&
      (TauCeti.Oracle.Single.Code.evaln
        (fun z ↦ some (bif O z then (1 : ℕ) else 0)) s c (encodeOf (a, q))).isSome then q else 0
  let gPrefix : α → ℕ → ℕ → ℚ :=
    fun a s k ↦ Nat.rec (motive := fun _ ↦ ℚ) (0 : ℚ) (fun m acc ↦ max acc (cand a s m)) k
  obtain ⟨ble, hble, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  have hcand : ComputableIn {seqOracle O} (fun x : (α × ℕ) × ℕ ↦ cand x.1.1 x.1.2 x.2) := by
    have hq : ComputableIn {seqOracle O} (fun x : (α × ℕ) × ℕ ↦ ratOfNat x.2) :=
      (ComputableIn.comp computable_ratOfNat.computableIn ComputableIn.snd).of_eq fun _ ↦ rfl
    have hq0 : ComputableIn {seqOracle O} (fun x : (α × ℕ) × ℕ ↦ decide (0 ≤ ratOfNat x.2)) :=
      (ComputableIn.comp hble.computableIn ((ComputableIn.const (0 : ℚ)).pair hq)).of_eq fun x ↦ by
        have hiff : ble (0, ratOfNat x.2) = true ↔ 0 ≤ ratOfNat x.2 := by
          rw [← congr_fun heq (0, ratOfNat x.2)]
        exact congr_arg Part.some (Bool.eq_iff_iff.mpr (hiff.trans decide_eq_true_iff.symm))
    have henc : ComputableIn {seqOracle O}
        (fun x : (α × ℕ) × ℕ ↦ encodeOf (x.1.1, ratOfNat x.2)) :=
      (ComputableIn.comp Primrec.encode.computableIn
        ((ComputableIn.fst.comp ComputableIn.fst).pair hq)).of_eq fun _ ↦ rfl
    have hev_x : ComputableIn {seqOracle O}
        (fun x : (α × ℕ) × ℕ ↦ (TauCeti.Oracle.Single.Code.evaln
          (fun z ↦ some (bif O z then (1 : ℕ) else 0)) x.1.2 c
          (encodeOf (x.1.1, ratOfNat x.2))).isSome) :=
      (ComputableIn.comp (computableIn_evalnBool O c)
        ((ComputableIn.snd.comp ComputableIn.fst).pair henc)).of_eq fun _ ↦ rfl
    have hbool : ComputableIn {seqOracle O}
        (fun x : (α × ℕ) × ℕ ↦ decide (0 ≤ ratOfNat x.2) &&
          (TauCeti.Oracle.Single.Code.evaln
            (fun z ↦ some (bif O z then (1 : ℕ) else 0)) x.1.2 c
            (encodeOf (x.1.1, ratOfNat x.2))).isSome) :=
      (ComputableIn.comp Primrec.and.to_comp.computableIn (hq0.pair hev_x)).of_eq fun _ ↦ rfl
    exact (computableIn_cond hbool hq (ComputableIn.const (0 : ℚ))).of_eq
      fun ⟨⟨a, s⟩, m⟩ ↦ by
        dsimp only [cand]; cases decide (0 ≤ ratOfNat m) && _ <;> rfl
  have hfold : ComputableIn {seqOracle O} (fun y : (α × ℕ) × ℕ ↦ gPrefix y.1.1 y.1.2 y.2) :=
    computableIn_natFold max computable_ratMax (fun (p : α × ℕ) m ↦ cand p.1 p.2 m) hcand
  have hg_arg : ComputableIn {seqOracle O} (fun p : ℕ × α ↦ ((p.2, p.1), p.1)) :=
    (ComputableIn.snd.pair ComputableIn.fst).pair ComputableIn.fst
  have hg_comp : ComputableIn₂ {seqOracle O} (fun s a ↦ gPrefix a s s) :=
    (ComputableIn.comp hfold hg_arg).of_eq fun _ ↦ rfl
  have hcand_le (a : α) (s m : ℕ) : (cand a s m : ℝ) ≤ f a := by
    dsimp only [cand]; split_ifs with h
    · have hand := (Bool.and_eq_true _ _).mp h
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hand.2
      have hdom : (TauCeti.Oracle.Single.Code.eval (seqOracle O) c
          (encodeOf (a, ratOfNat m))).Dom :=
        Part.dom_iff_mem.mpr ⟨d.output,
          (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hσ).mpr ⟨s, d, hd, rfl⟩⟩
      exact ((hc (a, ratOfNat m)).mpr hdom).le
    · simpa using hf0 a
  have hpref_nonneg (a : α) (s k : ℕ) : 0 ≤ gPrefix a s k := by
    dsimp only [gPrefix]
    induction k with
    | zero => exact le_rfl
    | succ _ ih => exact le_max_of_le_left ih
  have hpref_le (a : α) (s k : ℕ) : (gPrefix a s k : ℝ) ≤ f a := by
    induction k with
    | zero => change ((0 : ℚ) : ℝ) ≤ f a; simpa using hf0 a
    | succ m ih =>
      change ((max (gPrefix a s m) (cand a s m) : ℚ) : ℝ) ≤ f a
      rw [Rat.cast_max]; exact max_le ih (hcand_le a s m)
  refine ⟨fun s a ↦ gPrefix a s s, hg_comp, fun s a ↦ hpref_nonneg a s s,
    fun s a ↦ hpref_le a s s, fun a ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rcases eq_or_lt_of_le (hf0 a) with ha0 | ha_pos
  · exact ⟨0, fun s _ ↦ by
      rw [Real.dist_eq, ← ha0, sub_zero, abs_of_nonneg (Rat.cast_nonneg.mpr (hpref_nonneg a s s))]
      exact (hpref_le a s s).trans_lt (by linarith)⟩
  · obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (max_lt (sub_lt_self (f a) hε) ha_pos)
    have hq0 : 0 ≤ q := Rat.cast_nonneg.mp ((le_max_right _ 0).trans hq_gt.le)
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hc (a, q)).mp hq_lt)
    obtain ⟨s₀, d, hd, _⟩ := (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hσ).mp hy
    refine ⟨max s₀ (encodeOf q + 1), fun s hs ↦ ?_⟩
    have hcand_eq : cand a s (encodeOf q) = q := by
      have hev_s : (TauCeti.Oracle.Single.Code.evaln
          (fun z ↦ some (bif O z then (1 : ℕ) else 0)) s c (encodeOf (a, q))).isSome =
          true := Option.isSome_iff_exists.mpr
        ⟨d, TauCeti.Oracle.Single.Code.evaln_mono ((le_max_left s₀ _).trans hs) hd⟩
      dsimp only [cand]; rw [ratOfNat_encodeOf, decide_eq_true hq0, hev_s]; rfl
    have hpref_mono : Monotone (fun k ↦ gPrefix a s k) :=
      monotone_nat_of_le_succ fun k ↦ le_max_left (gPrefix a s k) (cand a s k)
    have hq_le_g : (q : ℝ) ≤ (gPrefix a s s : ℝ) := Rat.cast_le.mpr <| by
      calc q = cand a s (encodeOf q) := hcand_eq.symm
        _ ≤ max (gPrefix a s (encodeOf q)) (cand a s (encodeOf q)) := le_max_right _ _
        _ = gPrefix a s (encodeOf q + 1) := rfl
        _ ≤ gPrefix a s s := hpref_mono ((le_max_right s₀ _).trans hs)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hpref_le a s s))]
    linarith [(le_max_left (f a - ε) 0).trans_lt hq_gt]

/-- Nonnegative numerator shift used for dyadic approximation of `2 ^ (p : ℝ)`. -/
@[expose] def shiftNum (p : ℚ) : ℕ := (p.num + (p.num.natAbs : ℤ) * (p.den : ℤ)).natAbs

private lemma shiftNum_eq (p : ℚ) :
    (-(p.num.natAbs : ℤ) : ℝ) + (shiftNum p : ℝ) / (p.den : ℝ) = (p : ℝ) := by
  have hnonneg : 0 ≤ p.num + (p.num.natAbs : ℤ) * (p.den : ℤ) := by
    have h1 : (1 : ℤ) ≤ p.den := by exact_mod_cast p.den_pos
    have h2 : -(p.num.natAbs : ℤ) ≤ p.num := by omega
    nlinarith
  have hnum_z : ((shiftNum p : ℕ) : ℤ) = p.num + (p.num.natAbs : ℤ) * (p.den : ℤ) := by
    dsimp only [shiftNum]; omega
  have hA : (shiftNum p : ℝ) = (p.num : ℝ) + ((p.num.natAbs : ℕ) : ℝ) * (p.den : ℝ) := by
    have h1 : ((shiftNum p : ℕ) : ℝ) = ((p.num + (p.num.natAbs : ℤ) * (p.den : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hnum_z
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using h1
  have hrat : (p : ℝ) = (p.num : ℝ) / (p.den : ℝ) := Rat.cast_def p
  rw [hrat, hA]
  have hden : (p.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_pos.ne'
  rw [show (-(p.num.natAbs : ℤ) : ℝ) = -((p.num.natAbs : ℕ) : ℝ) by norm_cast]
  field_simp [hden]
  ring

/-- Existence witness for integer root bounds approximating `2 ^ (shiftNum p / p.den)`. -/
lemma exists_rat_pow_gt (p : ℚ) (s : ℕ) :
    ∃ j : ℕ, 2 ^ (shiftNum p + s * p.den) < (j + 1) ^ p.den :=
  ⟨2 ^ (shiftNum p + s * p.den), (Nat.lt_succ_self _).trans_le (Nat.le_self_pow p.den_pos.ne' _)⟩

private def natPowGt (x : (ℕ × ℕ) × ℕ) : Bool :=
  decide (2 ^ x.1.1 < (x.2 + 1) ^ x.1.2)

private lemma primrec_natPowGt : Primrec natPowGt :=
  (Primrec.nat_lt.comp (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
    (Primrec.nat_pow.comp (Primrec.succ.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).decide

private lemma computablePred_ratPowGt :
    ComputablePred (fun x : (ℚ × ℕ) × ℕ ↦
      2 ^ (shiftNum x.1.1 + x.1.2 * x.1.1.den) < (x.2 + 1) ^ x.1.1.den) := by
  have hnum_z : Computable (fun p : ℚ ↦ p.num) := computable_rat_num
  have hden_z : Computable (fun p : ℚ ↦ (p.den : ℤ)) :=
    (Computable.comp primrec_int_ofNat.to_comp computable_rat_den).of_eq fun _ ↦ rfl
  have habs_n : Computable (fun p : ℚ ↦ p.num.natAbs) :=
    (Computable.comp primrec_int_natAbs.to_comp hnum_z).of_eq fun _ ↦ rfl
  have habs_z : Computable (fun p : ℚ ↦ (p.num.natAbs : ℤ)) :=
    (Computable.comp primrec_int_ofNat.to_comp habs_n).of_eq fun _ ↦ rfl
  have hprod_z : Computable (fun p : ℚ ↦ (p.num.natAbs : ℤ) * (p.den : ℤ)) :=
    (Computable.comp primrec_int_mul.to_comp (habs_z.pair hden_z)).of_eq fun _ ↦ rfl
  have hsum_z : Computable (fun p : ℚ ↦ p.num + (p.num.natAbs : ℤ) * (p.den : ℤ)) :=
    (Computable.comp primrec_int_add.to_comp (hnum_z.pair hprod_z)).of_eq fun _ ↦ rfl
  have hshift : Computable shiftNum :=
    (Computable.comp primrec_int_natAbs.to_comp hsum_z).of_eq fun _ ↦ rfl
  have hq : Computable (fun x : (ℚ × ℕ) × ℕ ↦ x.1.1) := Computable.fst.comp Computable.fst
  have hs : Computable (fun x : (ℚ × ℕ) × ℕ ↦ x.1.2) := Computable.snd.comp Computable.fst
  have hden : Computable (fun x : (ℚ × ℕ) × ℕ ↦ x.1.1.den) :=
    (Computable.comp computable_rat_den hq).of_eq fun _ ↦ rfl
  have hshq : Computable (fun x : (ℚ × ℕ) × ℕ ↦ shiftNum x.1.1) :=
    (Computable.comp hshift hq).of_eq fun _ ↦ rfl
  have hmul : Computable (fun x : (ℚ × ℕ) × ℕ ↦ x.1.2 * x.1.1.den) :=
    (Computable.comp Primrec.nat_mul.to_comp (hs.pair hden)).of_eq fun _ ↦ rfl
  have h1 : Computable (fun x : (ℚ × ℕ) × ℕ ↦ shiftNum x.1.1 + x.1.2 * x.1.1.den) :=
    (Computable.comp Primrec.nat_add.to_comp (hshq.pair hmul)).of_eq fun _ ↦ rfl
  have harg : Computable (fun x : (ℚ × ℕ) × ℕ ↦
      ((shiftNum x.1.1 + x.1.2 * x.1.1.den, x.1.1.den), x.2)) :=
    (h1.pair hden).pair Computable.snd
  have htot : Computable (fun x : (ℚ × ℕ) × ℕ ↦ natPowGt
      ((shiftNum x.1.1 + x.1.2 * x.1.1.den, x.1.1.den), x.2)) :=
    (Computable.comp primrec_natPowGt.to_comp harg).of_eq fun _ ↦ rfl
  exact ComputablePred.computable_iff.mpr
    ⟨_, htot, funext fun x ↦ propext (by simp [natPowGt])⟩

/-- Lower dyadic rational approximation to `2 ^ (p : ℝ)` at precision step `s`. -/
@[irreducible] noncomputable def low2PowQ (p : ℚ) (s : ℕ) : ℚ :=
  (2 : ℚ) ^ (-(p.num.natAbs : ℤ)) * ((Nat.find (exists_rat_pow_gt p s) : ℚ) / (2 : ℚ) ^ s)

private lemma computable_ratPowFind :
    Computable (fun x : ℚ × ℕ ↦ Nat.find (exists_rat_pow_gt x.1 x.2)) :=
  (Computable.find computablePred_ratPowGt (fun x ↦ exists_rat_pow_gt x.1 x.2)).of_eq
    fun _ ↦ by congr 1

/-- `PaperLib.Computability.low2PowQ` is computable. -/
lemma computable_low2PowQ : Computable (fun x : ℚ × ℕ ↦ low2PowQ x.1 x.2) := by
  have habs : Computable (fun x : ℚ × ℕ ↦ (x.1.num.natAbs : ℤ)) :=
    (Computable.comp primrec_int_ofNat.to_comp
      (Computable.comp primrec_int_natAbs.to_comp
        (Computable.comp computable_rat_num Computable.fst))).of_eq fun _ ↦ rfl
  have hneg : Computable (fun x : ℚ × ℕ ↦ -(x.1.num.natAbs : ℤ)) :=
    (Computable.comp primrec_int_neg.to_comp habs).of_eq fun _ ↦ rfl
  have hzpow : Computable (fun x : ℚ × ℕ ↦ (2 : ℚ) ^ (-(x.1.num.natAbs : ℤ))) :=
    (Computable.comp computable_rat_zpow ((Computable.const (2 : ℚ)).pair hneg)).of_eq fun _ ↦ rfl
  have hnum : Computable (fun x : ℚ × ℕ ↦ (Nat.find (exists_rat_pow_gt x.1 x.2) : ℚ)) :=
    (Computable.comp computable_rat_ofNat computable_ratPowFind).of_eq fun _ ↦ rfl
  have hpow2 : Computable (fun x : ℚ × ℕ ↦ 2 ^ x.2) :=
    (Computable.comp Primrec.nat_pow.to_comp ((Computable.const 2).pair Computable.snd)).of_eq
      fun _ ↦ rfl
  have hden : Computable (fun x : ℚ × ℕ ↦ ((2 ^ x.2 : ℕ) : ℚ)) :=
    (Computable.comp computable_rat_ofNat hpow2).of_eq fun _ ↦ rfl
  have hdiv : Computable (fun x : ℚ × ℕ ↦
      (Nat.find (exists_rat_pow_gt x.1 x.2) : ℚ) / ((2 ^ x.2 : ℕ) : ℚ)) :=
    (Computable.comp computable_rat_div (hnum.pair hden)).of_eq fun _ ↦ rfl
  exact (Computable.comp computable_rat_mul (hzpow.pair hdiv)).of_eq fun ⟨p, s⟩ ↦ by
    unfold low2PowQ; simp

private lemma low2PowQ_bound (p : ℚ) (t : ℕ) : 0 ≤ low2PowQ p t ∧
    (2 : ℝ) ^ (p : ℝ) - (2 : ℝ) ^ (-(p.num.natAbs : ℤ)) * (2 : ℝ)⁻¹ ^ t < (low2PowQ p t : ℝ) ∧
    (low2PowQ p t : ℝ) ≤ (2 : ℝ) ^ (p : ℝ) := by
  have hrpow_pow : ((2 : ℝ) ^ ((shiftNum p : ℝ) / (p.den : ℝ))) ^ p.den = (2 : ℝ) ^ shiftNum p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr p.den_pos.ne'), Real.rpow_natCast]
  have hp_eq : (2 : ℝ) ^ (p : ℝ) =
      (2 : ℝ) ^ (-(p.num.natAbs : ℤ)) * (2 : ℝ) ^ ((shiftNum p : ℝ) / (p.den : ℝ)) := by
    have hsum : (p : ℝ) = ((-(p.num.natAbs : ℤ) : ℤ) : ℝ) + (shiftNum p : ℝ) / (p.den : ℝ) := by
      simpa using (shiftNum_eq p).symm
    rw [hsum, Real.rpow_add two_pos, Real.rpow_intCast]
  let k := Nat.find (exists_rat_pow_gt p t)
  have hk_spec : 2 ^ (shiftNum p + t * p.den) < (k + 1) ^ p.den :=
    Nat.find_spec (exists_rat_pow_gt p t)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk_eq] at hk_spec; simp at hk_spec
  have hk_le : k ^ p.den ≤ 2 ^ (shiftNum p + t * p.den) := by
    by_contra hlt
    have hlt' : 2 ^ (shiftNum p + t * p.den) < (k - 1 + 1) ^ p.den := by
      rw [Nat.sub_add_cancel hk_pos]; exact lt_of_not_ge hlt
    exact Nat.find_min (exists_rat_pow_gt p t) (Nat.sub_lt hk_pos zero_lt_one) hlt'
  have hmul_pow : 2 ^ (shiftNum p + t * p.den) = 2 ^ shiftNum p * (2 ^ t) ^ p.den := by
    rw [pow_add, ← pow_mul, mul_comm t p.den, pow_mul]
  rw [hmul_pow] at hk_le hk_spec
  have hle_frac : ((k : ℝ) / (2 : ℝ) ^ t) ≤ (2 : ℝ) ^ ((shiftNum p : ℝ) / (p.den : ℝ)) := by
    have hr : (k : ℝ) ^ p.den ≤ ((2 : ℝ) ^ shiftNum p) * ((2 : ℝ) ^ t) ^ p.den := by
      exact_mod_cast hk_le
    exact le_of_pow_le_pow_left₀ p.den_pos.ne' (Real.rpow_nonneg zero_le_two _)
      (by rw [div_pow, div_le_iff₀ (by positivity), hrpow_pow]; exact hr)
  have hlt_frac : (2 : ℝ) ^ ((shiftNum p : ℝ) / (p.den : ℝ)) - (2 : ℝ)⁻¹ ^ t <
      (k : ℝ) / (2 : ℝ) ^ t := by
    have hr : ((2 : ℝ) ^ shiftNum p) * ((2 : ℝ) ^ t) ^ p.den < ((k + 1 : ℕ) : ℝ) ^ p.den := by
      exact_mod_cast hk_spec
    have hlt' : (2 : ℝ) ^ ((shiftNum p : ℝ) / (p.den : ℝ)) < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t := by
      refine lt_of_pow_lt_pow_left₀ p.den (by positivity) ?_
      rw [div_pow, lt_div_iff₀ (by positivity), hrpow_pow]; exact hr
    have hadd : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t = (k : ℝ) / (2 : ℝ) ^ t + (2 : ℝ)⁻¹ ^ t := by
      push_cast; rw [add_div, one_div, inv_pow]
    linarith
  have hcast : (low2PowQ p t : ℝ) = (2 : ℝ) ^ (-(p.num.natAbs : ℤ)) * ((k : ℝ) / (2 : ℝ) ^ t) := by
    unfold low2PowQ; push_cast; rfl
  refine ⟨by unfold low2PowQ; positivity, ?_, ?_⟩
  · rw [hcast, hp_eq, ← mul_sub]; exact mul_lt_mul_of_pos_left hlt_frac (zpow_pos zero_lt_two _)
  · rw [hcast, hp_eq]; exact mul_le_mul_of_nonneg_left hle_frac (zpow_nonneg zero_le_two _)

/-- Lower bound, upper bound, and convergence of `PaperLib.Computability.low2PowQ` to `2 ^ (p : ℝ)`.
-/
lemma low2PowQ_spec (p : ℚ) (s : ℕ) :
    0 ≤ low2PowQ p s ∧ (low2PowQ p s : ℝ) ≤ (2 : ℝ) ^ (p : ℝ) ∧
      Filter.Tendsto (fun t ↦ (low2PowQ p t : ℝ)) Filter.atTop (nhds ((2 : ℝ) ^ (p : ℝ))) := by
  have h0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by positivity
  have h1 : (2 : ℝ)⁻¹ < 1 := by norm_num
  have hlow : Filter.Tendsto
      (fun t : ℕ ↦ (2 : ℝ) ^ (p : ℝ) - (2 : ℝ) ^ (-(p.num.natAbs : ℤ)) * (2 : ℝ)⁻¹ ^ t)
      Filter.atTop (nhds ((2 : ℝ) ^ (p : ℝ))) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul ((2 : ℝ) ^ (-(p.num.natAbs : ℤ))))
  exact ⟨(low2PowQ_bound p s).1, (low2PowQ_bound p s).2.2,
    hlow.squeeze tendsto_const_nhds
      (fun t ↦ (low2PowQ_bound p t).2.1.le) (fun t ↦ (low2PowQ_bound p t).2.2)⟩

/-- Countable exponential sums over `REPredIn {seqOracle O}` relations preserve
`PaperLib.Computability.IsLeftCEIn`. -/
lemma isLeftCEIn_tsum_two_rpow_mul {O : ℕ → Bool} {P : List Bool → List Bool → Prop}
    (hP : REPredIn {seqOracle O} (fun p : List Bool × List Bool ↦ P p.1 p.2))
    {exp : List Bool → List Bool → ℚ}
    (hexp : Computable (fun p : List Bool × List Bool ↦ exp p.1 p.2))
    {w : List Bool → ℝ} (hw0 : ∀ τ, 0 ≤ w τ) (hw_ce : IsLeftCEIn O w)
    (hsum : ∀ σ, Summable (fun τ : List Bool ↦
      @ite ℝ (P τ σ) (Classical.propDecidable _) ((2 : ℝ) ^ (exp τ σ : ℝ) * w τ) 0)) :
    IsLeftCEIn O (fun σ ↦ ∑' τ : List Bool,
      @ite ℝ (P τ σ) (Classical.propDecidable _) ((2 : ℝ) ^ (exp τ σ : ℝ) * w τ) 0) := by
  classical
  let term (τ σ : List Bool) : ℝ := if P τ σ then (2 : ℝ) ^ (exp τ σ : ℝ) * w τ else 0
  have hterm_nonneg (τ σ : List Bool) : 0 ≤ term τ σ := by
    dsimp only [term]
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg zero_le_two _) (hw0 τ)
    · exact le_rfl
  rw [show (fun σ ↦ ∑' τ : List Bool, term τ σ) = fun σ ↦ ∑' k : ℕ, term (binaryWordEquiv k) σ from
    funext fun σ ↦ (binaryWordEquiv.tsum_eq (fun τ ↦ term τ σ)).symm]
  obtain ⟨c, hc⟩ := rePredIn_singleton_iff_exists_code.mp hP
  have hσ₀ : ∀ z y,
      (some (bif O z then (1 : ℕ) else 0) : Option ℕ) = some y ↔ y ∈ seqOracle O z := fun z y ↦ by
    rw [seqOracle_apply, Part.mem_some_iff, Option.some.injEq, eq_comm]
  obtain ⟨gW, hgW_comp, hgW_nonneg, hgW_le, hgW_tend⟩ :=
    exists_computableIn_rat_tendsto_of_isLeftCEIn hw0 hw_ce
  let approx : ℕ → ℕ → List Bool → ℚ := fun s k σ ↦ let τ := binaryWordEquiv k
    if (TauCeti.Oracle.Single.Code.evaln
      (fun z ↦ some (bif O z then (1 : ℕ) else 0)) s c (encodeOf (τ, σ))).isSome then
      low2PowQ (exp τ σ) s * gW s τ else 0
  have happ_comp : ComputableIn {seqOracle O}
      (fun x : (ℕ × ℕ) × List Bool ↦ approx x.1.1 x.1.2 x.2) := by
    have hs : Computable (fun x : (ℕ × ℕ) × List Bool ↦ x.1.1) := Computable.fst.comp Computable.fst
    have hk : Computable (fun x : (ℕ × ℕ) × List Bool ↦ x.1.2) := Computable.snd.comp Computable.fst
    have hτ : Computable (fun x : (ℕ × ℕ) × List Bool ↦ binaryWordEquiv x.1.2) :=
      (Computable.comp computable_binaryWordEquiv hk).of_eq fun _ ↦ rfl
    have hσ : Computable (fun x : (ℕ × ℕ) × List Bool ↦ x.2) := Computable.snd
    have henc : Computable (fun x : (ℕ × ℕ) × List Bool ↦ encodeOf (binaryWordEquiv x.1.2, x.2)) :=
      (Computable.comp Primrec.encode.to_comp (hτ.pair hσ)).of_eq fun _ ↦ rfl
    have hev : ComputableIn {seqOracle O} (fun x : (ℕ × ℕ) × List Bool ↦
        (TauCeti.Oracle.Single.Code.evaln
          (fun z ↦ some (bif O z then (1 : ℕ) else 0)) x.1.1 c
          (encodeOf (binaryWordEquiv x.1.2, x.2))).isSome) :=
      (ComputableIn.comp (computableIn_evalnBool O c)
        (hs.computableIn.pair henc.computableIn)).of_eq fun _ ↦ rfl
    have hexp_x : Computable (fun x : (ℕ × ℕ) × List Bool ↦ exp (binaryWordEquiv x.1.2) x.2) :=
      (Computable.comp hexp (hτ.pair hσ)).of_eq fun _ ↦ rfl
    have hlow : ComputableIn {seqOracle O}
        (fun x : (ℕ × ℕ) × List Bool ↦ low2PowQ (exp (binaryWordEquiv x.1.2) x.2) x.1.1) :=
      ((Computable.comp computable_low2PowQ (hexp_x.pair hs)).of_eq fun _ ↦ rfl).computableIn
    have hgW₀ : ComputableIn {seqOracle O} (fun p : ℕ × List Bool ↦ gW p.1 p.2) := hgW_comp
    have hgW' : ComputableIn {seqOracle O}
        (fun x : (ℕ × ℕ) × List Bool ↦ gW x.1.1 (binaryWordEquiv x.1.2)) :=
      (ComputableIn.comp hgW₀ (hs.computableIn.pair hτ.computableIn)).of_eq fun _ ↦ rfl
    have hmul : ComputableIn {seqOracle O}
        (fun x : (ℕ × ℕ) × List Bool ↦
          low2PowQ (exp (binaryWordEquiv x.1.2) x.2) x.1.1 * gW x.1.1 (binaryWordEquiv x.1.2)) :=
      computableIn_comp₂ computable_rat_mul hlow hgW'
    exact (computableIn_cond hev hmul (ComputableIn.const (0 : ℚ))).of_eq fun ⟨⟨s, k⟩, σ⟩ ↦ by
      dsimp only [approx]; cases (TauCeti.Oracle.Single.Code.evaln _ s c _).isSome <;> rfl
  let g : ℕ → List Bool → ℚ :=
    fun s a ↦ Nat.rec (motive := fun _ ↦ ℚ) (0 : ℚ) (fun k acc ↦ acc + approx s k a) s
  have hswap_arg : ComputableIn {seqOracle O}
      (fun q : (List Bool × ℕ) × ℕ ↦ ((q.1.2, q.2), q.1.1)) :=
    ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd).pair
      (ComputableIn.fst.comp ComputableIn.fst)
  have happrox_swap : ComputableIn₂ {seqOracle O}
      (fun (p : List Bool × ℕ) (k : ℕ) ↦ approx p.2 k p.1) :=
    (ComputableIn.comp happ_comp hswap_arg).of_eq fun _ ↦ rfl
  have hfold_g : ComputableIn {seqOracle O}
      (fun y : (List Bool × ℕ) × ℕ ↦
        Nat.rec (motive := fun _ ↦ ℚ) (0 : ℚ) (fun k acc ↦ acc + approx y.1.2 k y.1.1) y.2) :=
    computableIn_natFold (· + ·) computable_rat_add
      (fun (p : List Bool × ℕ) k ↦ approx p.2 k p.1) happrox_swap
  have hg_arg : ComputableIn {seqOracle O} (fun p : ℕ × List Bool ↦ ((p.2, p.1), p.1)) :=
    (ComputableIn.snd.pair ComputableIn.fst).pair ComputableIn.fst
  have hg_comp : ComputableIn₂ {seqOracle O} g :=
    (ComputableIn.comp hfold_g hg_arg).of_eq fun _ ↦ rfl
  have hg_eq_sum (s : ℕ) (a : List Bool) :
      (g s a : ℝ) = ∑ k ∈ Finset.range s, (approx s k a : ℝ) := by
    suffices hrec : ∀ m : ℕ,
        ((Nat.rec (motive := fun _ ↦ ℚ) (0 : ℚ) (fun k acc ↦ acc + approx s k a) m : ℚ) : ℝ) =
          ∑ k ∈ Finset.range m, (approx s k a : ℝ) from hrec s
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      change (((Nat.rec (motive := fun _ ↦ ℚ) (0 : ℚ) (fun j acc ↦ acc + approx s j a) k +
        approx s k a : ℚ) : ℝ)) = ∑ j ∈ Finset.range (k + 1), (approx s j a : ℝ)
      rw [Rat.cast_add, ih, Finset.sum_range_succ]
  have happrox_nonneg (s k : ℕ) (a : List Bool) : 0 ≤ approx s k a := by
    dsimp only [approx]
    split_ifs
    · exact mul_nonneg (low2PowQ_spec _ s).1 (hgW_nonneg s _)
    · exact le_rfl
  have happrox_le (s k : ℕ) (a : List Bool) : (approx s k a : ℝ) ≤ term (binaryWordEquiv k) a := by
    dsimp only [approx, term]; set τ := binaryWordEquiv k; split_ifs with h1 h2
    · push_cast; exact mul_le_mul (low2PowQ_spec _ s).2.1 (hgW_le s τ)
        (Rat.cast_nonneg.mpr (hgW_nonneg s τ)) (Real.rpow_nonneg zero_le_two _)
    · obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.mp h1
      have hdom : (TauCeti.Oracle.Single.Code.eval (seqOracle O) c (encodeOf (τ, a))).Dom :=
        Part.dom_iff_mem.mpr ⟨d₀.output,
          (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hσ₀).mpr ⟨s, d₀, hd₀, rfl⟩⟩
      exact absurd ((hc (τ, a)).mpr hdom) h2
    · rw [Rat.cast_zero]; exact mul_nonneg (Real.rpow_nonneg zero_le_two _) (hw0 τ)
    · rw [Rat.cast_zero]
  have happrox_tend (k : ℕ) (a : List Bool) :
      Filter.Tendsto (fun s ↦ (approx s k a : ℝ)) Filter.atTop
        (nhds (term (binaryWordEquiv k) a)) := by
    set τ := binaryWordEquiv k; by_cases h : P τ a
    · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hc (τ, a)).mp h)
      obtain ⟨s₀, d₀, hd₀, _⟩ := (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hσ₀).mp hy
      have hev : (fun s ↦ (low2PowQ (exp τ a) s : ℝ) * (gW s τ : ℝ)) =ᶠ[Filter.atTop]
          fun s ↦ (approx s k a : ℝ) :=
        Filter.eventually_atTop.mpr ⟨s₀, fun s hs ↦ by
          have hsome : (TauCeti.Oracle.Single.Code.evaln
              (fun z ↦ some (bif O z then (1 : ℕ) else 0)) s c
              (encodeOf (τ, a))).isSome = true := Option.isSome_iff_exists.mpr
            ⟨d₀, TauCeti.Oracle.Single.Code.evaln_mono hs hd₀⟩
          dsimp only [approx]; rw [ite_eq_left_iff.mpr fun h1 ↦ absurd hsome h1, Rat.cast_mul]⟩
      have hlim := ((low2PowQ_spec (exp τ a) 0).2.2.mul (hgW_tend τ)).congr' hev
      simpa [term, τ, h] using hlim
    · have hev : ∀ s, (approx s k a : ℝ) = 0 := fun s ↦ by
        dsimp only [approx]; split_ifs with h1
        · obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.mp h1
          have hdom : (TauCeti.Oracle.Single.Code.eval (seqOracle O) c (encodeOf (τ, a))).Dom :=
            Part.dom_iff_mem.mpr ⟨d₀.output,
              (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hσ₀).mpr ⟨s, d₀, hd₀, rfl⟩⟩
          exact absurd ((hc (τ, a)).mpr hdom) h
        · exact Rat.cast_zero
      have hterm0 : term τ a = 0 := by simp [term, h]
      rw [hterm0, show (fun s ↦ (approx s k a : ℝ)) = fun _ ↦ (0 : ℝ) from funext hev]
      exact tendsto_const_nhds
  have hg_le (s : ℕ) (a : List Bool) : (g s a : ℝ) ≤ ∑' k : ℕ, term (binaryWordEquiv k) a :=
    hg_eq_sum s a ▸ (Finset.sum_le_sum fun k _ ↦ happrox_le s k a).trans
      (((binaryWordEquiv.summable_iff).mpr (hsum a)).sum_le_tsum (Finset.range s)
        fun k _ ↦ hterm_nonneg _ a)
  have hg_tend (a : List Bool) : Filter.Tendsto (fun s ↦ (g s a : ℝ)) Filter.atTop
      (nhds (∑' k : ℕ, term (binaryWordEquiv k) a)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ :=
      ((((binaryWordEquiv.summable_iff (f := fun τ ↦ term τ a)).mpr
        (hsum a)).tendsto_sum_tsum_nat).eventually
          (Ioi_mem_nhds (sub_lt_self _ (half_pos hε)))).exists
    have hfin_tend : ∀ m : ℕ, Filter.Tendsto (fun s ↦ ∑ k ∈ Finset.range m, (approx s k a : ℝ))
        Filter.atTop (nhds (∑ k ∈ Finset.range m, term (binaryWordEquiv k) a)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (happrox_tend m a)
    obtain ⟨S₁, hS₁⟩ := (Metric.tendsto_atTop.mp (hfin_tend K)) (ε / 2) (half_pos hε)
    refine ⟨max K S₁, fun s hs ↦ ?_⟩
    have hsum_K_le : ∑ k ∈ Finset.range K, (approx s k a : ℝ) ≤ (g s a : ℝ) :=
      hg_eq_sum s a ▸ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ((le_max_left K S₁).trans hs))
        fun k _ _ ↦ Rat.cast_nonneg.mpr (happrox_nonneg s k a)
    have hdist_K := hS₁ s ((le_max_right K S₁).trans hs)
    rw [Real.dist_eq] at hdist_K ⊢; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hg_le s a))]
    dsimp only [Function.comp_def] at hK
    linarith [(abs_lt.mp hdist_K).1]
  exact isLeftCEIn_of_le_tendsto_computableIn_rat g hg_comp hg_le hg_tend

end RelativizedLeftCE

section SGalesAndSuccess

/-- A nonnegative function `d : List Bool → ℝ` is an *$s$-gale* if
`d (σ ++ [false]) + d (σ ++ [true]) = (2 : ℝ) ^ s * d σ` for all `σ : List Bool`. -/
@[expose] def IsSGale (s : ℝ) (d : List Bool → ℝ) : Prop :=
  (∀ σ, 0 ≤ d σ) ∧ (∀ σ, d (σ ++ [false]) + d (σ ++ [true]) = (2 : ℝ) ^ s * d σ)

/-- Definitional unfolding of `PaperLib.Computability.IsSGale`. -/
lemma isSGale_def (s : ℝ) (d : List Bool → ℝ) : IsSGale s d =
    ((∀ σ, 0 ≤ d σ) ∧ (∀ σ, d (σ ++ [false]) + d (σ ++ [true]) = (2 : ℝ) ^ s * d σ)) := rfl

/-- Logical characterization of `PaperLib.Computability.IsSGale`. -/
@[grind =] lemma isSGale_iff {s : ℝ} {d : List Bool → ℝ} : IsSGale s d ↔
    (∀ σ, 0 ≤ d σ) ∧ (∀ σ, d (σ ++ [false]) + d (σ ++ [true]) = (2 : ℝ) ^ s * d σ) := Iff.rfl

/-- Every $s$-gale takes nonnegative values on all binary strings. -/
lemma IsSGale.nonneg {s : ℝ} {d : List Bool → ℝ} (hd : IsSGale s d) (σ : List Bool) :
    0 ≤ d σ := hd.1 σ

/-- One-step scaling identity for an $s$-gale. -/
lemma IsSGale.step_eq {s : ℝ} {d : List Bool → ℝ} (hd : IsSGale s d) (σ : List Bool) :
    d (σ ++ [false]) + d (σ ++ [true]) = (2 : ℝ) ^ s * d σ := hd.2 σ

/-- A nonnegative function `d : List Bool → ℝ` is an *$s$-supergale* if
`d (σ ++ [false]) + d (σ ++ [true]) ≤ (2 : ℝ) ^ s * d σ` for all `σ : List Bool`. -/
@[expose] def IsSSupergale (s : ℝ) (d : List Bool → ℝ) : Prop :=
  (∀ σ, 0 ≤ d σ) ∧ (∀ σ, d (σ ++ [false]) + d (σ ++ [true]) ≤ (2 : ℝ) ^ s * d σ)

/-- Definitional unfolding of `PaperLib.Computability.IsSSupergale`. -/
lemma isSSupergale_def (s : ℝ) (d : List Bool → ℝ) : IsSSupergale s d =
    ((∀ σ, 0 ≤ d σ) ∧ (∀ σ, d (σ ++ [false]) + d (σ ++ [true]) ≤ (2 : ℝ) ^ s * d σ)) := rfl

/-- Logical characterization of `PaperLib.Computability.IsSSupergale`. -/
@[grind =] lemma isSSupergale_iff {s : ℝ} {d : List Bool → ℝ} : IsSSupergale s d ↔
    (∀ σ, 0 ≤ d σ) ∧ (∀ σ, d (σ ++ [false]) + d (σ ++ [true]) ≤ (2 : ℝ) ^ s * d σ) := Iff.rfl

/-- Every $s$-supergale takes nonnegative values on all binary strings. -/
lemma IsSSupergale.nonneg {s : ℝ} {d : List Bool → ℝ} (hd : IsSSupergale s d) (σ : List Bool) :
    0 ≤ d σ := hd.1 σ

/-- One-step scaling inequality for an $s$-supergale. -/
lemma IsSSupergale.step_le {s : ℝ} {d : List Bool → ℝ} (hd : IsSSupergale s d) (σ : List Bool) :
    d (σ ++ [false]) + d (σ ++ [true]) ≤ (2 : ℝ) ^ s * d σ := hd.2 σ

/-- Every $s$-gale is an $s$-supergale. -/
lemma IsSGale.isSSupergale {s : ℝ} {d : List Bool → ℝ} (hd : IsSGale s d) : IsSSupergale s d :=
  ⟨hd.1, fun σ ↦ (hd.2 σ).le⟩

/-- `1`-gales coincide with tree martingales (`Computability.IsMartingale`). -/
theorem isSGale_one_iff {d : List Bool → ℝ} : IsSGale 1 d ↔ IsMartingale d := by
  simp [isSGale_iff, isMartingale_iff]

/-- `1`-supergales coincide with tree supermartingales (`Computability.IsSupermartingale`). -/
theorem isSSupergale_one_iff {d : List Bool → ℝ} : IsSSupergale 1 d ↔ IsSupermartingale d := by
  simp [isSSupergale_iff, isSupermartingale_iff]

/-- Every $s_1$-supergale is also an $s_2$-supergale whenever `s₁ ≤ s₂`. -/
theorem IsSSupergale.mono_exp {s₁ s₂ : ℝ} {d : List Bool → ℝ} (hs : s₁ ≤ s₂)
    (hd : IsSSupergale s₁ d) : IsSSupergale s₂ d :=
  ⟨hd.nonneg, fun σ ↦ (hd.step_le σ).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two hs) (hd.nonneg σ))⟩

/-- Pointwise sum of two $s$-supergales is an $s$-supergale. -/
theorem IsSSupergale.add {s : ℝ} {d₁ d₂ : List Bool → ℝ} (hd₁ : IsSSupergale s d₁)
    (hd₂ : IsSSupergale s d₂) : IsSSupergale s (fun σ ↦ d₁ σ + d₂ σ) :=
  ⟨fun σ ↦ add_nonneg (hd₁.nonneg σ) (hd₂.nonneg σ),
    fun σ ↦ by linarith [hd₁.step_le σ, hd₂.step_le σ]⟩

/-- Pointwise sum of two $s$-gales is an $s$-gale. -/
theorem IsSGale.add {s : ℝ} {d₁ d₂ : List Bool → ℝ} (hd₁ : IsSGale s d₁) (hd₂ : IsSGale s d₂) :
    IsSGale s (fun σ ↦ d₁ σ + d₂ σ) :=
  ⟨fun σ ↦ add_nonneg (hd₁.nonneg σ) (hd₂.nonneg σ),
    fun σ ↦ by linarith [hd₁.step_eq σ, hd₂.step_eq σ]⟩

/-- Nonnegative real scaling preserves `PaperLib.Computability.IsSSupergale`. -/
theorem IsSSupergale.smul_of_nonneg {s : ℝ} {d : List Bool → ℝ} (hd : IsSSupergale s d)
    {c : ℝ} (hc : 0 ≤ c) : IsSSupergale s (fun σ ↦ c * d σ) :=
  ⟨fun σ ↦ mul_nonneg hc (hd.nonneg σ), fun σ ↦ by nlinarith [hd.step_le σ]⟩

/-- Nonnegative real scaling preserves `PaperLib.Computability.IsSGale`. -/
theorem IsSGale.smul_of_nonneg {s : ℝ} {d : List Bool → ℝ} (hd : IsSGale s d)
    {c : ℝ} (hc : 0 ≤ c) : IsSGale s (fun σ ↦ c * d σ) :=
  ⟨fun σ ↦ mul_nonneg hc (hd.nonneg σ), fun σ ↦ by nlinarith [hd.step_eq σ]⟩

/-- An $O$-left-c.e. $s$-gale (`IsSGale s d ∧ IsLeftCEIn O d`). -/
@[expose] def IsCESGaleIn (O : ℕ → Bool) (s : ℝ) (d : List Bool → ℝ) : Prop :=
  IsSGale s d ∧ IsLeftCEIn O d

/-- Definitional unfolding of `PaperLib.Computability.IsCESGaleIn`. -/
lemma isCESGaleIn_def (O : ℕ → Bool) (s : ℝ) (d : List Bool → ℝ) :
    IsCESGaleIn O s d = (IsSGale s d ∧ IsLeftCEIn O d) := rfl

/-- Logical characterization of `PaperLib.Computability.IsCESGaleIn`. -/
@[simp, grind =] lemma isCESGaleIn_iff {O : ℕ → Bool} {s : ℝ} {d : List Bool → ℝ} :
    IsCESGaleIn O s d ↔ IsSGale s d ∧ IsLeftCEIn O d := Iff.rfl

/-- Underlying $s$-gale property of an $O$-left-c.e. $s$-gale. -/
lemma IsCESGaleIn.isSGale {O : ℕ → Bool} {s : ℝ} {d : List Bool → ℝ} (hd : IsCESGaleIn O s d) :
    IsSGale s d := hd.1

/-- Underlying $O$-left-c.e. property of an $O$-left-c.e. $s$-gale. -/
lemma IsCESGaleIn.isLeftCEIn {O : ℕ → Bool} {s : ℝ} {d : List Bool → ℝ} (hd : IsCESGaleIn O s d) :
    IsLeftCEIn O d := hd.2

/-- An $O$-left-c.e. $s$-supergale (`IsSSupergale s d ∧ IsLeftCEIn O d`). -/
@[expose] def IsCESSupergaleIn (O : ℕ → Bool) (s : ℝ) (d : List Bool → ℝ) : Prop :=
  IsSSupergale s d ∧ IsLeftCEIn O d

/-- Definitional unfolding of `PaperLib.Computability.IsCESSupergaleIn`. -/
lemma isCESSupergaleIn_def (O : ℕ → Bool) (s : ℝ) (d : List Bool → ℝ) :
    IsCESSupergaleIn O s d = (IsSSupergale s d ∧ IsLeftCEIn O d) := rfl

/-- Logical characterization of `PaperLib.Computability.IsCESSupergaleIn`. -/
@[simp, grind =] lemma isCESSupergaleIn_iff {O : ℕ → Bool} {s : ℝ} {d : List Bool → ℝ} :
    IsCESSupergaleIn O s d ↔ IsSSupergale s d ∧ IsLeftCEIn O d := Iff.rfl

/-- Underlying $s$-supergale property of an $O$-left-c.e. $s$-supergale. -/
lemma IsCESSupergaleIn.isSSupergale {O : ℕ → Bool} {s : ℝ} {d : List Bool → ℝ}
    (hd : IsCESSupergaleIn O s d) : IsSSupergale s d := hd.1

/-- Underlying $O$-left-c.e. property of an $O$-left-c.e. $s$-supergale. -/
lemma IsCESSupergaleIn.isLeftCEIn {O : ℕ → Bool} {s : ℝ} {d : List Bool → ℝ}
    (hd : IsCESSupergaleIn O s d) : IsLeftCEIn O d := hd.2

/-- Every $O$-left-c.e. $s$-gale is an $O$-left-c.e. $s$-supergale. -/
lemma IsCESGaleIn.isCESSupergaleIn {O : ℕ → Bool} {s : ℝ} {d : List Bool → ℝ}
    (hd : IsCESGaleIn O s d) : IsCESSupergaleIn O s d := ⟨hd.1.isSSupergale, hd.2⟩

/-- Every $O$-left-c.e. $s_1$-supergale is an $O$-left-c.e. $s_2$-supergale when `s₁ ≤ s₂`. -/
theorem IsCESSupergaleIn.mono_exp {O : ℕ → Bool} {s₁ s₂ : ℝ} {d : List Bool → ℝ}
    (hs : s₁ ≤ s₂) (hd : IsCESSupergaleIn O s₁ d) : IsCESSupergaleIn O s₂ d :=
  ⟨hd.1.mono_exp hs, hd.2⟩

/-- `IsCESSupergaleIn` transfers upward along Turing reducibility `seqOracle O₁ ≤ᵀ seqOracle O₂`. -/
theorem IsCESSupergaleIn.of_turingReducible {O₁ O₂ : ℕ → Bool} {s : ℝ} {d : List Bool → ℝ}
    (hred : seqOracle O₁ ≤ᵀ seqOracle O₂) (hd : IsCESSupergaleIn O₁ s d) :
    IsCESSupergaleIn O₂ s d := ⟨hd.1, hd.2.of_turingReducible hred⟩

/-- `IsCESGaleIn` transfers upward along Turing reducibility `seqOracle O₁ ≤ᵀ seqOracle O₂`. -/
theorem IsCESGaleIn.of_turingReducible {O₁ O₂ : ℕ → Bool} {s : ℝ} {d : List Bool → ℝ}
    (hred : seqOracle O₁ ≤ᵀ seqOracle O₂) (hd : IsCESGaleIn O₁ s d) :
    IsCESGaleIn O₂ s d := ⟨hd.1, hd.2.of_turingReducible hred⟩

/-- Strong success of `d : List Bool → ℝ` along `X : ℕ → Bool`:
`Filter.Tendsto (fun n : ℕ ↦ d (prefixWord X n)) Filter.atTop Filter.atTop`. -/
@[expose] def StronglySucceedsOn (d : List Bool → ℝ) (X : ℕ → Bool) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ d (prefixWord X n)) Filter.atTop Filter.atTop

/-- Definitional unfolding of `PaperLib.Computability.StronglySucceedsOn`. -/
lemma stronglySucceedsOn_def (d : List Bool → ℝ) (X : ℕ → Bool) : StronglySucceedsOn d X =
    Filter.Tendsto (fun n : ℕ ↦ d (prefixWord X n)) Filter.atTop Filter.atTop := rfl

/-- Logical characterization of `PaperLib.Computability.StronglySucceedsOn`. -/
@[simp, grind =] lemma stronglySucceedsOn_iff {d : List Bool → ℝ} {X : ℕ → Bool} :
    StronglySucceedsOn d X ↔
      Filter.Tendsto (fun n : ℕ ↦ d (prefixWord X n)) Filter.atTop Filter.atTop := Iff.rfl

/-- Strong success implies success (`Computability.SucceedsOn`). -/
theorem StronglySucceedsOn.succeedsOn {d : List Bool → ℝ} {X : ℕ → Bool}
    (hd : StronglySucceedsOn d X) : SucceedsOn d X := fun B ↦ (Filter.tendsto_atTop.mp hd B).exists

/-- Positive constant-multiple domination preserves `PaperLib.Computability.StronglySucceedsOn`. -/
theorem StronglySucceedsOn.mono_const_mul {d₁ d₂ : List Bool → ℝ} {X : ℕ → Bool}
    (h : StronglySucceedsOn d₁ X) {c : ℝ} (hc : 0 < c)
    (hle : ∀ σ : List Bool, c * d₁ σ ≤ d₂ σ) : StronglySucceedsOn d₂ X := by
  rw [stronglySucceedsOn_iff, Filter.tendsto_atTop] at h ⊢; intro B
  exact (h (B / c)).mono fun n hn ↦ ((mul_div_cancel₀ B hc.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left hn hc.le)).trans (hle (prefixWord X n))

/-- Pointwise domination preserves `PaperLib.Computability.StronglySucceedsOn`. -/
theorem StronglySucceedsOn.mono {d₁ d₂ : List Bool → ℝ} {X : ℕ → Bool}
    (h : StronglySucceedsOn d₁ X) (hle : ∀ σ : List Bool, d₁ σ ≤ d₂ σ) :
    StronglySucceedsOn d₂ X := h.mono_const_mul one_pos fun σ ↦ by simpa using hle σ

private lemma rpow_mul_len_succ (a : ℝ) (σ : List Bool) (b : Bool) :
    (2 : ℝ) ^ (a * ((σ ++ [b]).length : ℝ)) = (2 : ℝ) ^ a * (2 : ℝ) ^ (a * (σ.length : ℝ)) := by
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
  rw [mul_add, mul_one, Real.rpow_add two_pos, mul_comm]

/-- Rescaling a `1`-martingale `m` to an $s$-gale `σ ↦ (2 : ℝ) ^ ((s - 1) * σ.length) * m σ`. -/
theorem IsMartingale.to_isSGale {m : List Bool → ℝ} (hm : IsMartingale m) (s : ℝ) :
    IsSGale s (fun σ ↦ (2 : ℝ) ^ ((s - 1) * σ.length) * m σ) := by
  refine ⟨fun σ ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _) (hm.nonneg σ), fun σ ↦ ?_⟩
  have htwo : (2 : ℝ) ^ (s - 1) * 2 = (2 : ℝ) ^ s := by
    conv_rhs => rw [show s = (s - 1) + 1 by ring]; rw [Real.rpow_add two_pos, Real.rpow_one]
  dsimp only; rw [rpow_mul_len_succ _ σ false, rpow_mul_len_succ _ σ true]
  calc (2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ ((s - 1) * (σ.length : ℝ)) * m (σ ++ [false]) +
        (2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ ((s - 1) * (σ.length : ℝ)) * m (σ ++ [true])
      = (2 : ℝ) ^ ((s - 1) * (σ.length : ℝ)) *
          ((2 : ℝ) ^ (s - 1) * (m (σ ++ [false]) + m (σ ++ [true]))) := by ring
    _ = (2 : ℝ) ^ ((s - 1) * (σ.length : ℝ)) * ((2 : ℝ) ^ (s - 1) * (2 * m σ)) := by
        rw [hm.step_eq σ]
    _ = (2 : ℝ) ^ s * ((2 : ℝ) ^ ((s - 1) * (σ.length : ℝ)) * m σ) := by
        rw [← mul_assoc _ (2 : ℝ), htwo]; ring

/-- Rescaling an $s$-supergale `d` to a `1`-supermartingale
`σ ↦ (2 : ℝ) ^ ((1 - s) * σ.length) * d σ`. -/
theorem IsSSupergale.to_isSupermartingale {s : ℝ} {d : List Bool → ℝ} (hd : IsSSupergale s d) :
    IsSupermartingale (fun σ ↦ (2 : ℝ) ^ ((1 - s) * σ.length) * d σ) := by
  refine ⟨fun σ ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _) (hd.nonneg σ), fun σ ↦ ?_⟩
  have htwo : (2 : ℝ) ^ (1 - s) * (2 : ℝ) ^ s = 2 := by
    rw [← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_one]
  dsimp only; rw [rpow_mul_len_succ _ σ false, rpow_mul_len_succ _ σ true]
  have h1 : (2 : ℝ) ^ (1 - s) * (d (σ ++ [false]) + d (σ ++ [true])) ≤
      (2 : ℝ) ^ (1 - s) * ((2 : ℝ) ^ s * d σ) :=
    mul_le_mul_of_nonneg_left (hd.step_le σ) (Real.rpow_nonneg zero_le_two _)
  have h2 : (2 : ℝ) ^ (1 - s) * ((2 : ℝ) ^ s * d σ) = 2 * d σ := by rw [← mul_assoc, htwo]
  have hpos := Real.rpow_nonneg zero_le_two ((1 - s) * (σ.length : ℝ)); nlinarith

/-- Level-$n$ weighted sum inequality for any $s$-supergale:
`∑ σ ∈ stringsOfLength n, (2 : ℝ) ^ (-s * n) * d σ ≤ d []`. -/
theorem IsSSupergale.sum_two_rpow_neg_mul_le {s : ℝ} {d : List Bool → ℝ}
    (hd : IsSSupergale s d) (n : ℕ) :
    ∑ σ ∈ stringsOfLength n, (2 : ℝ) ^ (-s * (n : ℝ)) * d σ ≤ d [] := by
  have hsm := hd.to_isSupermartingale.sum_stringsOfLength_le n
  simp only [List.length_nil, CharP.cast_eq_zero, mul_zero, Real.rpow_zero, one_mul] at hsm
  have hterm : ∀ σ ∈ stringsOfLength n, (2 : ℝ) ^ (-s * (n : ℝ)) * d σ =
      (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ ((1 - s) * (σ.length : ℝ)) * d σ) := fun σ hσ ↦ by
    rw [mem_stringsOfLength.mp hσ]
    have hpow : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ ((1 - s) * (n : ℝ)) = (2 : ℝ) ^ (-s * (n : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
      congr 1; ring
    rw [← mul_assoc, hpow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  calc (2 : ℝ)⁻¹ ^ n * ∑ σ ∈ stringsOfLength n, (2 : ℝ) ^ ((1 - s) * (σ.length : ℝ)) * d σ
      ≤ (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * d []) := mul_le_mul_of_nonneg_left hsm (by positivity)
    _ = d [] := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]

/-- Canonical $s$-gale lift of an $s$-supergale `d : List Bool → ℝ`, distributing one-step slack
equally between the two children `σ ++ [false]` and `σ ++ [true]`. -/
@[expose] noncomputable def galeLift (s : ℝ) (d : List Bool → ℝ) (σ : List Bool) : ℝ :=
  List.rec (d [])
    (fun b w ih ↦ d (w.reverse ++ [b]) +
      ((2 : ℝ) ^ s * ih - d (w.reverse ++ [false]) - d (w.reverse ++ [true])) / 2)
    σ.reverse

/-- Definitional unfolding of `PaperLib.Computability.galeLift`. -/
lemma galeLift_def (s : ℝ) (d : List Bool → ℝ) (σ : List Bool) : galeLift s d σ = List.rec (d [])
    (fun b w ih ↦ d (w.reverse ++ [b]) +
      ((2 : ℝ) ^ s * ih - d (w.reverse ++ [false]) - d (w.reverse ++ [true])) / 2)
    σ.reverse := rfl

/-- At the empty word `[]`, `PaperLib.Computability.galeLift s d []` equals `d []`. -/
@[simp, grind =] lemma galeLift_nil (s : ℝ) (d : List Bool → ℝ) : galeLift s d [] = d [] := rfl

/-- Step recurrence for `PaperLib.Computability.galeLift s d (σ ++ [b])`. -/
@[simp, grind =] lemma galeLift_append_singleton (s : ℝ) (d : List Bool → ℝ)
    (σ : List Bool) (b : Bool) :
    galeLift s d (σ ++ [b]) = d (σ ++ [b]) +
      ((2 : ℝ) ^ s * galeLift s d σ - d (σ ++ [false]) - d (σ ++ [true])) / 2 := by
  simp [galeLift]

/-- For every $s$-supergale `d`, `galeLift s d` pointwise dominates `d` and is an $s$-gale. -/
theorem IsSSupergale.le_and_isSGale_galeLift {s : ℝ} {d : List Bool → ℝ} (hd : IsSSupergale s d) :
    (∀ σ, d σ ≤ galeLift s d σ) ∧ IsSGale s (galeLift s d) := by
  have hle : ∀ σ, d σ ≤ galeLift s d σ := fun σ ↦ by
    induction σ using List.reverseRecOn with
    | nil => simp
    | append_singleton σ b ih =>
      rw [galeLift_append_singleton]
      linarith [hd.step_le σ, mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg zero_le_two s)]
  refine ⟨hle, ⟨fun σ ↦ (hd.nonneg σ).trans (hle σ), fun σ ↦ ?_⟩⟩
  rw [galeLift_append_singleton, galeLift_append_singleton]; ring

/-- `PaperLib.Computability.galeLift s d` pointwise dominates any $s$-supergale `d`. -/
theorem IsSSupergale.le_galeLift {s : ℝ} {d : List Bool → ℝ} (hd : IsSSupergale s d)
    (σ : List Bool) : d σ ≤ galeLift s d σ := hd.le_and_isSGale_galeLift.1 σ

/-- `PaperLib.Computability.galeLift s d` is an $s$-gale for every $s$-supergale `d`. -/
theorem IsSSupergale.isSGale_galeLift {s : ℝ} {d : List Bool → ℝ} (hd : IsSSupergale s d) :
    IsSGale s (galeLift s d) := hd.le_and_isSGale_galeLift.2

/-- Every $s$-supergale is pointwise dominated by an $s$-gale. -/
theorem IsSSupergale.exists_isSGale_dominating {s : ℝ} {d : List Bool → ℝ} (hd : IsSSupergale s d) :
    ∃ d' : List Bool → ℝ, IsSGale s d' ∧ ∀ σ, d σ ≤ d' σ :=
  ⟨galeLift s d, hd.isSGale_galeLift, hd.le_galeLift⟩

/-- Counterexample showing that `PaperLib.Computability.galeLift` does not preserve left-c.e.
regularity at
the same exponent `s = 1`. -/
theorem exists_isCESSupergale_galeLift_not_isLeftCE :
    ∃ d : List Bool → ℝ,
      IsCESSupergaleIn (fun _ ↦ false) 1 d ∧ ¬ IsLeftCEIn (fun _ ↦ false) (galeLift 1 d) := by
  obtain ⟨α, hα_left, hα_not_right⟩ := exists_isLeftComputableReal_and_not_isRightComputableReal
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self α zero_lt_one)
  let β : ℝ := α + ((-q : ℚ) : ℝ)
  have hβ_pos : 0 < β := by dsimp only [β]; push_cast; linarith
  have hβ_lt : β < 1 := by dsimp only [β]; push_cast; linarith
  have hβ_not_right : ¬ IsRightComputableReal β := fun hβr ↦
    hα_not_right ((show β + (q : ℝ) = α by dsimp only [β]; push_cast; ring) ▸
      hβr.add ((isComputablePoint_cauchyRepReal_iff_left_and_right (x := q)).mp
        (by simpa using isComputablePoint_cauchyRepReal_rat q)).2)
  let d : List Bool → ℝ := fun σ ↦ match σ with | [] => 1 | [true] => β | _ => 0
  have hd_nonneg : ∀ σ, 0 ≤ d σ := fun σ ↦ by
    rcases σ with _ | ⟨b, _ | ⟨c, τ⟩⟩ <;> [exact zero_le_one;
      cases b <;> [exact le_rfl; exact hβ_pos.le]; cases b <;> exact le_rfl]
  have hd_step : ∀ σ, d (σ ++ [false]) + d (σ ++ [true]) ≤ (2 : ℝ) ^ (1 : ℝ) * d σ := fun σ ↦ by
    rw [Real.rpow_one]
    rcases σ with _ | ⟨b, _ | ⟨c, τ⟩⟩
    · simp [d]; linarith
    · cases b
      · simp [d]
      · simp [d]; linarith
    · cases b <;> simp [d]
  have hd_ce : IsLeftCE d := by
    obtain ⟨f, hf_comp, hf_mono, hf_tend⟩ :=
      isLeftComputableReal_iff_strictMono.mp (hα_left.add (isLeftComputableReal_ratCast (-q)))
    let g : ℕ → List Bool → ℚ := fun s σ ↦ match σ with | [] => 1 | [true] => f s | _ => 0
    have hb0 : Computable (fun p : ℕ × List Bool ↦ decide (p.2 = [])) :=
      (Primrec.eq.comp Primrec.snd (Primrec.const ([] : List Bool))).decide.to_comp
    have hb1 : Computable (fun p : ℕ × List Bool ↦ decide (p.2 = [true])) :=
      (Primrec.eq.comp Primrec.snd (Primrec.const ([true] : List Bool))).decide.to_comp
    have hg_comp : Computable₂ g :=
      (hb0.cond (Computable.const (1 : ℚ))
        (hb1.cond (hf_comp.comp Computable.fst) (Computable.const (0 : ℚ)))).to₂.of_eq
        fun ⟨_, σ⟩ ↦ by
          rcases σ with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> [rfl; cases b <;> rfl; cases b <;> rfl]
    refine isLeftCE_of_tendsto_computable_rat g hg_comp (fun σ _ _ hab ↦ ?_) (fun σ ↦ ?_)
    · rcases σ with _ | ⟨c, _ | ⟨_, _⟩⟩
      · simp [g]
      · cases c
        · simp [g]
        · simp only [g]; exact hf_mono.monotone hab
      · cases c <;> simp [g]
    · rcases σ with _ | ⟨c, _ | ⟨_, _⟩⟩
      · simp [g, d]
      · cases c
        · simp [g, d]
        · exact hf_tend
      · cases c <;> simp [g, d]
  refine ⟨d, isCESSupergaleIn_iff.mpr ⟨⟨hd_nonneg, hd_step⟩, IsLeftCE.isLeftCEIn _ hd_ce⟩,
    fun hce ↦ ?_⟩
  have hval : galeLift 1 d [false] = 1 - β / 2 := by
    rw [show ([false] : List Bool) = [] ++ [false] from rfl, galeLift_append_singleton,
      galeLift_nil, Real.rpow_one]; simp only [List.nil_append, d]; ring
  have hleft_val : IsLeftComputableReal (1 - β / 2) := by
    rw [isLeftComputableReal_iff_rePred_lt]
    have h1 := (isLeftCEIn_const_false_iff.mp hce).apply [false]; rwa [hval] at h1
  have h1_right : IsRightComputableReal 1 :=
    ((isComputablePoint_cauchyRepReal_iff_left_and_right (x := 1)).mp
      (by simpa using isComputablePoint_cauchyRepReal_rat 1)).2
  have hhalf := h1_right.add (isRightComputableReal_neg_iff.mpr hleft_val)
  exact hβ_not_right ((show (1 + -(1 - β / 2)) + (1 + -(1 - β / 2)) = β by ring) ▸ hhalf.add hhalf)

private noncomputable def diracMartingale (τ σ : List Bool) : ℝ :=
  if σ <+: τ then (2 : ℝ) ^ σ.length else if τ <+: σ then (2 : ℝ) ^ τ.length else 0

private lemma isMartingale_diracMartingale (τ : List Bool) : IsMartingale (diracMartingale τ) := by
  refine ⟨fun σ ↦ by dsimp only [diracMartingale]; split_ifs <;> positivity, fun σ ↦ ?_⟩
  by_cases hστ : σ <+: τ
  · rcases hστ with ⟨r, rfl⟩; rcases r with _ | ⟨b, u⟩
    · have hf1 : ¬ (σ ++ [false] <+: σ) := fun h ↦ by have := h.length_le; simp at this
      have ht1 : ¬ (σ ++ [true] <+: σ) := fun h ↦ by have := h.length_le; simp at this
      simp only [List.append_nil, diracMartingale, hf1, ht1, List.prefix_append, ↓reduceIte,
        List.prefix_refl]; ring
    · have hself : σ <+: σ ++ b :: u := List.prefix_append σ (b :: u)
      cases b
      · have hf1 : σ ++ [false] <+: σ ++ false :: u := ⟨u, by simp⟩
        have ht1 : ¬ (σ ++ [true] <+: σ ++ false :: u) := fun ⟨v, hv⟩ ↦ by
          rw [List.append_assoc] at hv; have hc := List.append_cancel_left hv; simp at hc
        have ht2 : ¬ (σ ++ false :: u <+: σ ++ [true]) := fun ⟨v, hv⟩ ↦ by
          rw [List.append_assoc] at hv; have hc := List.append_cancel_left hv; simp at hc
        simp only [diracMartingale, hself, hf1, ht1, ht2, ↓reduceIte, List.length_append,
          List.length_singleton, pow_succ']; ring
      · have ht1 : σ ++ [true] <+: σ ++ true :: u := ⟨u, by simp⟩
        have hf1 : ¬ (σ ++ [false] <+: σ ++ true :: u) := fun ⟨v, hv⟩ ↦ by
          rw [List.append_assoc] at hv; have hc := List.append_cancel_left hv; simp at hc
        have hf2 : ¬ (σ ++ true :: u <+: σ ++ [false]) := fun ⟨v, hv⟩ ↦ by
          rw [List.append_assoc] at hv; have hc := List.append_cancel_left hv; simp at hc
        simp only [diracMartingale, hself, hf1, ht1, hf2, ↓reduceIte, List.length_append,
          List.length_singleton, pow_succ']; ring
  · have hchild_not_pref (b : Bool) : ¬ (σ ++ [b] <+: τ) :=
      fun h ↦ hστ ((List.prefix_append σ [b]).trans h)
    by_cases hτσ : τ <+: σ
    · simp only [diracMartingale, hστ, hτσ, hchild_not_pref false, hchild_not_pref true,
        hτσ.trans (List.prefix_append σ [false]), hτσ.trans (List.prefix_append σ [true]),
        ↓reduceIte]; ring
    · have hnot_child (b : Bool) : ¬ (τ <+: σ ++ [b]) := by
        rintro ⟨v, hv⟩; rcases eq_or_ne v [] with rfl | hv_ne
        · rw [List.append_nil] at hv; exact hστ (hv ▸ List.prefix_append σ [b])
        · have hdrop := congrArg List.dropLast hv
          rw [List.dropLast_append_of_ne_nil hv_ne,
            List.dropLast_append_of_ne_nil (List.cons_ne_nil b [])] at hdrop
          simp only [List.dropLast_singleton, List.append_nil] at hdrop
          exact hτσ ⟨v.dropLast, hdrop⟩
      simp only [diracMartingale, hστ, hτσ, hchild_not_pref false, hchild_not_pref true,
        hnot_child false, hnot_child true, ↓reduceIte]; ring

/-- Repaired left-c.e. gale domination lemma: for every oracle `O`, rational exponents `0 ≤ q < q'`,
and `O`-left-c.e. `q`-supergale `d`, there exists an `O`-left-c.e. `q'`-gale `d'` that pointwise
dominates `d` (`∀ σ, d σ ≤ d' σ`). -/
theorem IsCESSupergaleIn.exists_isCESGaleIn_dominating_of_lt {O : ℕ → Bool} {q q' : ℚ}
    (hq : 0 ≤ q) (hqq' : q < q') {d : List Bool → ℝ} (hd : IsCESSupergaleIn O (q : ℝ) d) :
    ∃ d' : List Bool → ℝ, IsCESGaleIn O (q' : ℝ) d' ∧ ∀ σ : List Bool, d σ ≤ d' σ := by
  let term (τ σ : List Bool) : ℝ :=
    (2 : ℝ) ^ (-(q' : ℝ) * (τ.length : ℝ)) * d τ *
      ((2 : ℝ) ^ (((q' : ℝ) - 1) * (σ.length : ℝ)) * diracMartingale τ σ)
  have hterm_nonneg (τ σ : List Bool) : 0 ≤ term τ σ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (hd.isSSupergale.nonneg τ))
      (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (by dsimp only [diracMartingale]; split_ifs <;> positivity))
  have hlevel_nil (n : ℕ) :
      ∑ τ ∈ stringsOfLength n, term τ [] ≤ ((2 : ℝ) ^ (-((q' - q : ℚ) : ℝ))) ^ n * d [] := by
    have h1 : ∀ τ ∈ stringsOfLength n, term τ [] = ((2 : ℝ) ^ (-((q' - q : ℚ) : ℝ))) ^ n *
        ((2 : ℝ) ^ (-(q : ℝ) * (n : ℝ)) * d τ) := fun τ hτ ↦ by
      dsimp only [term]; rw [mem_stringsOfLength.mp hτ]
      simp only [List.length_nil, CharP.cast_eq_zero, mul_zero, Real.rpow_zero,
        diracMartingale, List.nil_prefix, ↓reduceIte, pow_zero, mul_one]
      have hpow : ((2 : ℝ) ^ (-((q' - q : ℚ) : ℝ))) ^ n * (2 : ℝ) ^ (-(q : ℝ) * (n : ℝ)) =
          (2 : ℝ) ^ (-(q' : ℝ) * (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      rw [← mul_assoc, hpow]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hd.isSSupergale.sum_two_rpow_neg_mul_le n) (by positivity)
  have hsum_nil : Summable (fun τ : List Bool ↦ term τ []) := by
    let r : ℝ := (2 : ℝ) ^ (-((q' - q : ℚ) : ℝ))
    have hr_lt_one : r < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (neg_lt_zero.mpr (Rat.cast_pos.mpr (sub_pos.mpr hqq')))
    have hgeom :=
      (summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hr_lt_one).mul_right (d [])
    refine summable_of_sum_le (c := ∑' n : ℕ, r ^ n * d []) (fun τ ↦ hterm_nonneg τ []) fun F ↦ ?_
    let N : ℕ := F.sup List.length + 1
    have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint stringsOfLength := fun m _ k _ hmk ↦
      by rw [Function.onFun, Finset.disjoint_left]; intro τ hm hk
         exact hmk ((mem_stringsOfLength.mp hm).symm.trans (mem_stringsOfLength.mp hk))
    calc ∑ τ ∈ F, term τ []
        ≤ ∑ τ ∈ stringsLengthLt N, term τ [] := Finset.sum_le_sum_of_subset_of_nonneg
          (fun τ hτ ↦ mem_stringsLengthLt.mpr (Nat.lt_succ_of_le (Finset.le_sup hτ)))
          fun τ _ _ ↦ hterm_nonneg τ []
      _ = ∑ n ∈ Finset.range N, ∑ τ ∈ stringsOfLength n, term τ [] := by
          rw [stringsLengthLt_def, Finset.sum_biUnion hdisj]
      _ ≤ ∑ n ∈ Finset.range N, r ^ n * d [] := Finset.sum_le_sum fun n _ ↦ hlevel_nil n
      _ ≤ ∑' n : ℕ, r ^ n * d [] := hgeom.sum_le_tsum (Finset.range N) fun n _ ↦
          mul_nonneg (pow_nonneg (Real.rpow_nonneg zero_le_two _) n) (hd.isSSupergale.nonneg [])
  have hsum_apply (σ : List Bool) : Summable (fun τ : List Bool ↦ term τ σ) := by
    refine Summable.of_nonneg_of_le (fun τ ↦ hterm_nonneg τ σ) (fun τ ↦ ?_)
      (hsum_nil.mul_right ((2 : ℝ) ^ ((q' : ℝ) * (σ.length : ℝ))))
    have hnil_eq : term τ [] = (2 : ℝ) ^ (-(q' : ℝ) * (τ.length : ℝ)) * d τ := by
      simp [term, diracMartingale]
    have hmul_pow : (2 : ℝ) ^ (((q' : ℝ) - 1) * (σ.length : ℝ)) * (2 : ℝ) ^ σ.length =
        (2 : ℝ) ^ ((q' : ℝ) * (σ.length : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; ring
    have hdir_le : diracMartingale τ σ ≤ (2 : ℝ) ^ σ.length := by
      dsimp only [diracMartingale]
      split_ifs with h1 h2
      · exact le_rfl
      · exact pow_le_pow_right₀ one_le_two h2.length_le
      · positivity
    rw [hnil_eq, ← hmul_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdir_le (Real.rpow_nonneg zero_le_two _))
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (hd.isSSupergale.nonneg τ))
  let d' : List Bool → ℝ := fun σ ↦ ∑' τ : List Bool, term τ σ
  have hd'_gale : IsSGale (q' : ℝ) d' := by
    refine ⟨fun σ ↦ tsum_nonneg fun τ ↦ hterm_nonneg τ σ, fun σ ↦ ?_⟩
    dsimp only [d']; rw [← (hsum_apply (σ ++ [false])).tsum_add (hsum_apply (σ ++ [true]))]
    have hgale (τ : List Bool) :
        term τ (σ ++ [false]) + term τ (σ ++ [true]) = (2 : ℝ) ^ (q' : ℝ) * term τ σ := by
      have hstep := (IsMartingale.to_isSGale (isMartingale_diracMartingale τ) (q' : ℝ)).step_eq σ
      dsimp only [term]
      calc (2 : ℝ) ^ (-(q' : ℝ) * (τ.length : ℝ)) * d τ *
              ((2 : ℝ) ^ (((q' : ℝ) - 1) * ((σ ++ [false]).length : ℝ)) *
                diracMartingale τ (σ ++ [false])) +
            (2 : ℝ) ^ (-(q' : ℝ) * (τ.length : ℝ)) * d τ *
              ((2 : ℝ) ^ (((q' : ℝ) - 1) * ((σ ++ [true]).length : ℝ)) *
                diracMartingale τ (σ ++ [true]))
          = (2 : ℝ) ^ (-(q' : ℝ) * (τ.length : ℝ)) * d τ *
              ((2 : ℝ) ^ (((q' : ℝ) - 1) * ((σ ++ [false]).length : ℝ)) *
                diracMartingale τ (σ ++ [false]) +
               (2 : ℝ) ^ (((q' : ℝ) - 1) * ((σ ++ [true]).length : ℝ)) *
                diracMartingale τ (σ ++ [true])) := by ring
        _ = (2 : ℝ) ^ (-(q' : ℝ) * (τ.length : ℝ)) * d τ *
              ((2 : ℝ) ^ (q' : ℝ) *
                ((2 : ℝ) ^ (((q' : ℝ) - 1) * (σ.length : ℝ)) * diracMartingale τ σ)) := by
            rw [hstep]
        _ = (2 : ℝ) ^ (q' : ℝ) *
              ((2 : ℝ) ^ (-(q' : ℝ) * (τ.length : ℝ)) * d τ *
                ((2 : ℝ) ^ (((q' : ℝ) - 1) * (σ.length : ℝ)) * diracMartingale τ σ)) := by ring
    simp_rw [hgale, tsum_mul_left]
  have hd'_dom : ∀ σ : List Bool, d σ ≤ d' σ := fun σ ↦ by
    have hself : term σ σ = d σ := by
      simp only [term, diracMartingale, List.prefix_refl, ↓reduceIte]
      have hpow : (2 : ℝ) ^ (-(q' : ℝ) * (σ.length : ℝ)) *
          ((2 : ℝ) ^ (((q' : ℝ) - 1) * (σ.length : ℝ)) * (2 : ℝ) ^ σ.length) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
          ← Real.rpow_zero (2 : ℝ)]; congr 1; ring
      calc (2 : ℝ) ^ (-(q' : ℝ) * (σ.length : ℝ)) * d σ *
            ((2 : ℝ) ^ (((q' : ℝ) - 1) * (σ.length : ℝ)) * (2 : ℝ) ^ σ.length)
          = ((2 : ℝ) ^ (-(q' : ℝ) * (σ.length : ℝ)) *
              ((2 : ℝ) ^ (((q' : ℝ) - 1) * (σ.length : ℝ)) * (2 : ℝ) ^ σ.length)) * d σ := by ring
        _ = d σ := by rw [hpow, one_mul]
    exact hself ▸ (hsum_apply σ).le_tsum σ fun τ _ ↦ hterm_nonneg τ σ
  have hd'_ce : IsLeftCEIn O d' := by
    let expQ (τ σ : List Bool) : ℚ :=
      (if σ <+: τ then q' else q' - 1) * ((σ.length : ℤ) - (τ.length : ℤ))
    have hterm_eq (τ σ : List Bool) :
        term τ σ = if σ <+: τ ∨ τ <+: σ then (2 : ℝ) ^ (expQ τ σ : ℝ) * d τ else 0 := by
      dsimp only [term, expQ, diracMartingale]; by_cases h1 : σ <+: τ
      · simp only [h1, true_or, ↓reduceIte]
        have hpow : (2 : ℝ) ^ (-(q' : ℝ) * (τ.length : ℝ)) *
            ((2 : ℝ) ^ (((q' : ℝ) - 1) * (σ.length : ℝ)) * (2 : ℝ) ^ σ.length) =
            (2 : ℝ) ^ ((q' * ((σ.length : ℤ) - (τ.length : ℤ)) : ℚ) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1; push_cast; ring
        rw [mul_assoc _ (d τ), mul_comm (d τ), ← mul_assoc, hpow]
      · by_cases h2 : τ <+: σ
        · simp only [h1, h2, or_true, ↓reduceIte]
          have hpow : (2 : ℝ) ^ (-(q' : ℝ) * (τ.length : ℝ)) *
              ((2 : ℝ) ^ (((q' : ℝ) - 1) * (σ.length : ℝ)) * (2 : ℝ) ^ τ.length) =
              (2 : ℝ) ^ (((q' - 1) * ((σ.length : ℤ) - (τ.length : ℤ)) : ℚ) : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1; push_cast; ring
          rw [mul_assoc _ (d τ), mul_comm (d τ), ← mul_assoc, hpow]
        · simp [h1, h2]
    have hP : REPredIn {seqOracle O} (fun p : List Bool × List Bool ↦ p.2 <+: p.1 ∨ p.1 <+: p.2) :=
      rePredIn_or O
        (rePredIn_of_computable_bool O
          ((List.primrecRel_isPrefix (α := Bool)).comp Primrec.snd Primrec.fst).decide.to_comp
          fun _ ↦ by simp)
        (rePredIn_of_computable_bool O (List.primrecRel_isPrefix (α := Bool)).decide.to_comp
          fun _ ↦ by simp)
    have hexp : Computable (fun p : List Bool × List Bool ↦ expQ p.1 p.2) := by
      have hp1 : Computable (fun p : List Bool × List Bool ↦ decide (p.2 <+: p.1)) :=
        ((List.primrecRel_isPrefix (α := Bool)).comp Primrec.snd Primrec.fst).decide.to_comp
      have hdiff := computable_rat_ofInt.comp (primrec_int_sub.to_comp.comp
        (primrec_int_ofNat.to_comp.comp (Primrec.list_length.to_comp.comp
          (Computable.snd (α := List Bool) (β := List Bool))))
        (primrec_int_ofNat.to_comp.comp (Primrec.list_length.to_comp.comp
          (Computable.fst (α := List Bool) (β := List Bool)))))
      exact (computable_rat_mul.comp (hp1.cond (Computable.const q') (Computable.const (q' - 1)))
        hdiff).of_eq fun p ↦ by dsimp only [expQ]; by_cases h : p.2 <+: p.1 <;> simp [h]
    rw [show d' = fun σ ↦ ∑' τ : List Bool,
        @ite ℝ (σ <+: τ ∨ τ <+: σ) (Classical.propDecidable _)
          ((2 : ℝ) ^ (expQ τ σ : ℝ) * d τ) 0 from
      funext fun σ ↦ tsum_congr fun τ ↦ by convert hterm_eq τ σ]
    exact isLeftCEIn_tsum_two_rpow_mul (P := fun τ σ : List Bool ↦ σ <+: τ ∨ τ <+: σ)
      hP hexp hd.isSSupergale.nonneg hd.isLeftCEIn
      fun σ ↦ (hsum_apply σ).congr fun τ ↦ by convert hterm_eq τ σ
  have _ := hq
  exact ⟨d', isCESGaleIn_iff.mpr ⟨hd'_gale, hd'_ce⟩, hd'_dom⟩

end SGalesAndSuccess

/-- Binary bit-length of a natural number `n : ℕ`. -/
@[expose] def bitLen (n : ℕ) : ℕ :=
  if n = 0 then 0 else bitLen (n / 2) + 1
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) one_lt_two

/-- `bitLen 0 = 0`. -/
lemma bitLen_zero : bitLen 0 = 0 := by rw [bitLen]; simp

/-- One-step recurrence for `PaperLib.Computability.bitLen`. -/
lemma bitLen_succ (n : ℕ) : bitLen (n + 1) = bitLen ((n + 1) / 2) + 1 := by
  rw [bitLen]; simp

/-- `PaperLib.Computability.bitLen` is primitive recursive. -/
lemma primrec_bitLen : Primrec bitLen := by
  let g : Unit → List ℕ → Option ℕ := fun _ L ↦
    some (L.length.casesOn 0 (fun m ↦ L.getD ((m + 1) / 2) 0 + 1))
  have hlen : Primrec (fun p : Unit × List ℕ ↦ p.2.length) :=
    Primrec.list_length.comp Primrec.snd
  have hget : Primrec (fun p : (Unit × List ℕ) × ℕ ↦ p.1.2.getD ((p.2 + 1) / 2) 0 + 1) :=
    Primrec.succ.comp ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
      (Primrec.nat_div.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 2)))
  have hg : Primrec₂ g :=
    (Primrec.option_some.comp (Primrec.nat_casesOn hlen (Primrec.const 0) hget.to₂)).to₂
  have H : ∀ (_ : Unit) (n : ℕ), g () ((List.range n).map bitLen) = some (bitLen n) := by
    rintro ⟨⟩ (_ | m)
    · simp [g, bitLen_zero]
    · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) one_lt_two
      simp [g, bitLen_succ, List.getD_eq_getElem?_getD, hlt]
  exact (Primrec.nat_strong_rec (fun (_ : Unit) ↦ bitLen) hg H).comp
    (Primrec.const ()) Primrec.id

/-- Upper bound `n < 2 ^ bitLen n`. -/
lemma lt_two_pow_bitLen (n : ℕ) : n < 2 ^ bitLen n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp [bitLen_zero]
    · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) one_lt_two
      have ih1 := ih ((m + 1) / 2) hlt
      rw [bitLen_succ, pow_succ']; omega

/-- Logarithmic upper bound `bitLen n ≤ Nat.log2 n + 1`. -/
lemma bitLen_le_log2_add_one (n : ℕ) : bitLen n ≤ Nat.log2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [bitLen_zero]
    · rw [bitLen_succ, bitLen_zero]; decide
    · have hlt : (m + 2) / 2 < m + 2 := Nat.div_lt_self (Nat.succ_pos _) one_lt_two
      have ih1 := ih ((m + 2) / 2) hlt
      have hsr : (m + 2) >>> 1 ≠ 0 := by rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
      have hlog : Nat.log2 (m + 2) = Nat.log2 ((m + 2) / 2) + 1 := by
        rw [Nat.log2_eq_succ_log2_shiftRight hsr, Nat.shiftRight_eq_div_pow, pow_one]
      rw [bitLen_succ, hlog]
      change bitLen ((m + 2) / 2) + 1 ≤ Nat.log2 ((m + 2) / 2) + 1 + 1
      omega


/-- Quadratic-exponential bound `L ^ 2 ≤ 2 * 2 ^ L`. -/
lemma sq_le_two_mul_two_pow (L : ℕ) : L ^ 2 ≤ 2 * 2 ^ L := by
  induction L with
  | zero => simp
  | succ n ih =>
    rcases n with _ | _ | _ | m
    · norm_num
    · norm_num
    · norm_num
    · have h2 : (m + 4) ^ 2 ≤ 2 * (m + 3) ^ 2 := by
        have hstep : m ^ 2 + 8 * m + 16 ≤ 2 * (m ^ 2 + 6 * m + 9) := by omega
        linarith [show (m + 4) ^ 2 = m ^ 2 + 8 * m + 16 by ring,
          show 2 * (m + 3) ^ 2 = 2 * (m ^ 2 + 6 * m + 9) by ring]
      calc (m + 4) ^ 2 ≤ 2 * (m + 3) ^ 2 := h2
        _ ≤ 2 * (2 * 2 ^ (m + 3)) := Nat.mul_le_mul_left 2 ih
        _ = 2 * 2 ^ (m + 4) := by rw [pow_succ']; ring

/-- Asymptotic vanishing `(Nat.log2 n : ℝ) / n → 0` as `n → ∞`. -/
lemma tendsto_nat_log2_div_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.log2 n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (mul_pos hε (half_pos hε))
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hlog_sq : (Nat.log2 n : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
    have h1 : (Nat.log2 n) ^ 2 ≤ 2 * n :=
      (sq_le_two_mul_two_pow _).trans (Nat.mul_le_mul_left 2 (Nat.log2_self_le hn_pos.ne'))
    exact_mod_cast h1
  have hsq_lt : ((Nat.log2 n : ℝ) / (n : ℝ)) ^ 2 < ε ^ 2 := by
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hN_le : ((N + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr hn
    calc ((Nat.log2 n : ℝ) / (n : ℝ)) ^ 2 = (Nat.log2 n : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
      _ ≤ (2 * (n : ℝ)) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hlog_sq (by positivity)
      _ = 2 / (n : ℝ) := by field_simp
      _ ≤ 2 / ((N : ℝ) + 1) := by gcongr; simpa [Nat.cast_add, Nat.cast_one] using hN_le
      _ < ε ^ 2 := by
          have hN' : 2 * (1 / ((N : ℝ) + 1)) < 2 * (ε * (ε / 2)) :=
            mul_lt_mul_of_pos_left hN zero_lt_two
          linarith [show 2 * (1 / ((N : ℝ) + 1)) = 2 / ((N : ℝ) + 1) by ring,
            show 2 * (ε * (ε / 2)) = ε ^ 2 by ring]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt


/-- Partial-sum bound `∑ L < N, 2⁻¹ * (L + 1)⁻¹ ^ 2 ≤ 1`. -/
lemma sum_half_inv_sq_le_one (N : ℕ) :
    ∑ L ∈ Finset.range N, (2 : ℝ)⁻¹ * ((L + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ 1 := by
  have htele : ∑ L ∈ Finset.range N, ((L + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ 2 := by
    rcases N with _ | M
    · simp
    · rw [Finset.sum_range_succ']
      have hsub : ∀ k ∈ Finset.range M,
          ((k + 1 + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤
            (1 : ℝ) / (k + 1 : ℕ) - (1 : ℝ) / (k + 2 : ℕ) := fun k _ ↦ by
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hdiv : (1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2) =
            (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
          field_simp; ring
        have hprod : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
        have hle_inv : (((k : ℝ) + 2) ^ 2)⁻¹ ≤ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ :=
          (inv_le_inv₀ (by positivity) (by positivity)).mpr hprod
        rw [← hdiv, ← inv_pow] at hle_inv
        exact_mod_cast hle_inv
      have hsum := (Finset.sum_le_sum hsub).trans_eq
        (Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℕ)) M)
      norm_num at hsum ⊢; linarith [show (0 : ℝ) ≤ ((M : ℝ) + 1)⁻¹ by positivity]
  rw [← Finset.mul_sum]; linarith


end PaperLib.Computability
