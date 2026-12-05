/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompleteLatticeIntervals

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Use

/-!
# Complete Residuated Lattices, Fuzzy Preorders, Valverde Yoneda, and Fuzzy Concept Lattices

This module develops complete commutative residuated lattices, canonical wrapped truth-value
scales (`FrameScale`, `GodelUnit`, `LukasiewiczUnit`, `ProductUnit`, `BoolScale`), `L`-valued
fuzzy preorders and equivalences with their `α`-cut characterization, Valverde's fuzzy Yoneda
representation theorem, and Bělohlávek's fuzzy Galois connections and Fundamental Theorem of
Fuzzy Formal Concept Analysis, verified entirely under standard Lean axioms.

## Main definitions

* `PaperLib.Order.FuzzyOrder.CompleteResiduatedLattice`: complete lattice with commutative
  monoid multiplication and residuum `⇨` satisfying `a * b ≤ c ↔ a ≤ b ⇨ c`.
* `PaperLib.Order.FuzzyOrder.IsIntegralResiduated`, `IsIdempotentResiduated`: integrality
  (`∀ a, a ≤ 1`) and idempotency (`∀ a, a * a = a`).
* `FrameScale`, `GodelUnit`, `LukasiewiczUnit`, `ProductUnit`, `BoolScale`: wrapped scales
  avoiding orphan instances on upstream types.
* `FuzzyPreorder`, `FuzzyEquivalence`, `alphaCut`: `L`-valued preorders, equivalences, and cuts.
* `fuzzySubsethood`, `fuzzyYoneda`: graded subsethood and principal fuzzy downset embedding.
* `fuzzyExtentDeriv`, `fuzzyIntentDeriv`, `FuzzyConcept`, `objectConcept`, `attributeConcept`:
  fuzzy formal concept operators, complete fuzzy concept lattice, and scaled concepts.

## Main results

* `CompleteResiduatedLattice.mul_eq_inf_of_isIntegral_isIdempotent`: `a * b = a ⊓ b` in any
  integral idempotent complete residuated lattice.
* `fuzzyPreorder_alphaCut_characterization`: equivalence with all `α`-cuts being preorders for
  integral idempotent scales, plus a sharpness counterexample on `LukasiewiczUnit`.
* `valverde_fuzzyYoneda_representation` and `exists_valverde_representation_iff`: Valverde's
  fuzzy Yoneda identity and full representation theorem.
* `fuzzySubsethood_extentDeriv_eq_intentDeriv` and `belohlavek_fuzzyConceptLattice_complete`:
  graded fuzzy adjointness and Bělohlávek's Fundamental Theorem of Fuzzy FCA.

## References

* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, Elsevier, Amsterdam,
  2007, `doi:10.1016/s0049-237x(07)x8002-9`.
* Ll. Valverde, *On the structure of F-indistinguishability operators*, Fuzzy Sets and Systems
  (1985), `doi:10.1016/0165-0114(85)90096-x`.
* R. Bělohlávek, *Fuzzy Galois Connections*, Mathematical Logic Quarterly (1999),
  `doi:10.1002/malq.19990450408`.
* R. Bělohlávek, *Concept lattices and order in fuzzy logic*, Annals of Pure and Applied Logic
  (2004), `doi:10.1016/j.apal.2003.01.001`.
-/

public section

noncomputable section

universe u v w

namespace PaperLib.Order.FuzzyOrder

/-! ## Complete Residuated Lattices -/

/-- A complete commutative residuated lattice: a complete lattice with a commutative monoid
structure and residuum `⇨` satisfying `a * b ≤ c ↔ a ≤ b ⇨ c`. -/
class CompleteResiduatedLattice (L : Type u) [CompleteLattice L] [CommMonoid L] [HImp L] :
    Prop where
  /-- Residuation adjunction between multiplication and implication. -/
  mul_le_iff_le_himp : ∀ a b c : L, a * b ≤ c ↔ a ≤ b ⇨ c

/-- A complete residuated lattice is integral if every element lies below `1`. -/
def IsIntegralResiduated (L : Type u) [LE L] [One L] : Prop :=
  ∀ a : L, a ≤ 1

/-- A complete residuated lattice is idempotent if `a * a = a` for every `a`. -/
def IsIdempotentResiduated (L : Type u) [Mul L] : Prop :=
  ∀ a : L, a * a = a

theorem isIntegralResiduated_iff {L : Type u} [LE L] [One L] :
    IsIntegralResiduated L ↔ ∀ a : L, a ≤ 1 := Iff.rfl

theorem isIdempotentResiduated_iff {L : Type u} [Mul L] :
    IsIdempotentResiduated L ↔ ∀ a : L, a * a = a := Iff.rfl

namespace CompleteResiduatedLattice

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [HImp L] [CompleteResiduatedLattice L]

/-- Right multiplication by `b` is left adjoint to `b ⇨ ·`. -/
theorem galoisConnection_mul_himp (b : L) : GaloisConnection (· * b) (b ⇨ ·) :=
  fun a c => mul_le_iff_le_himp a b c

/-- Left multiplication by `a` is left adjoint to `a ⇨ ·`. -/
theorem galoisConnection_mul_left_himp (a : L) : GaloisConnection (a * ·) (a ⇨ ·) := by
  intro b c; dsimp only; rw [mul_comm]; exact mul_le_iff_le_himp b a c

/-- Multiplication is monotone in the left argument. -/
theorem mul_le_mul_right {a b : L} (h : a ≤ b) (c : L) : a * c ≤ b * c :=
  (galoisConnection_mul_himp c).monotone_l h

/-- Multiplication is monotone in the right argument. -/
theorem mul_le_mul_left {a b : L} (h : a ≤ b) (c : L) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_le_mul_right h c

/-- Multiplication is monotone in both arguments. -/
theorem mul_mono {a b c d : L} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_right hab c).trans (mul_le_mul_left hcd b)

/-- Modus ponens in the form `(a ⇨ b) * a ≤ b`. -/
theorem himp_mul_le (a b : L) : (a ⇨ b) * a ≤ b :=
  (mul_le_iff_le_himp (a ⇨ b) a b).mpr le_rfl

/-- Modus ponens in the form `a * (a ⇨ b) ≤ b`. -/
theorem mul_himp_le (a b : L) : a * (a ⇨ b) ≤ b := by
  rw [mul_comm]; exact himp_mul_le a b

/-- Unit of the residuation adjunction: `a ≤ b ⇨ (a * b)`. -/
theorem le_himp_mul (a b : L) : a ≤ b ⇨ (a * b) :=
  (mul_le_iff_le_himp a b (a * b)).mp le_rfl

/-- Right multiplication distributes over arbitrary indexed suprema. -/
theorem iSup_mul {ι : Sort*} (f : ι → L) (b : L) : (⨆ i, f i) * b = ⨆ i, f i * b :=
  (galoisConnection_mul_himp b).l_iSup

/-- Left multiplication distributes over arbitrary indexed suprema. -/
theorem mul_iSup {ι : Sort*} (a : L) (f : ι → L) : a * (⨆ i, f i) = ⨆ i, a * f i := by
  rw [mul_comm, iSup_mul]; exact iSup_congr fun i => mul_comm _ _

/-- Right multiplication distributes over arbitrary set suprema. -/
theorem sSup_mul (s : Set L) (b : L) : sSup s * b = ⨆ a ∈ s, a * b := by
  rw [sSup_eq_iSup, iSup_mul]; exact iSup_congr fun a => iSup_mul (fun _ : a ∈ s => a) b

/-- Left multiplication distributes over arbitrary set suprema. -/
theorem mul_sSup (a : L) (s : Set L) : a * sSup s = ⨆ b ∈ s, a * b := by
  rw [mul_comm, sSup_mul]; exact iSup_congr fun b => iSup_congr fun _ => mul_comm b a

/-- Multiplication on the left by `⊥` yields `⊥`. -/
@[simp] theorem bot_mul (b : L) : (⊥ : L) * b = ⊥ := (galoisConnection_mul_himp b).l_bot

/-- Multiplication on the right by `⊥` yields `⊥`. -/
@[simp] theorem mul_bot (a : L) : a * (⊥ : L) = ⊥ := by rw [mul_comm, bot_mul]

/-- The residuum preserves arbitrary indexed infima in its second argument. -/
theorem himp_iInf {ι : Sort*} (a : L) (f : ι → L) : a ⇨ (⨅ i, f i) = ⨅ i, (a ⇨ f i) :=
  (galoisConnection_mul_himp a).u_iInf

/-- The residuum turns arbitrary indexed suprema in its first argument into infima. -/
theorem iSup_himp {ι : Sort*} (f : ι → L) (b : L) : (⨆ i, f i) ⇨ b = ⨅ i, (f i ⇨ b) := by
  apply le_antisymm
  · refine le_iInf fun i => (mul_le_iff_le_himp _ _ _).mp ?_
    exact (mul_le_mul_left (le_iSup f i) _).trans (himp_mul_le (⨆ j, f j) b)
  · refine (mul_le_iff_le_himp _ _ _).mp ?_
    rw [mul_iSup]
    exact iSup_le fun i =>
      (mul_le_mul_right (iInf_le (fun j => f j ⇨ b) i) (f i)).trans (himp_mul_le (f i) b)

/-- The residuum is monotone in its right argument. -/
theorem himp_mono_right (a : L) {b c : L} (h : b ≤ c) : a ⇨ b ≤ a ⇨ c :=
  (galoisConnection_mul_himp a).monotone_u h

/-- The residuum is antitone in its left argument. -/
theorem himp_anti_left {a b : L} (h : a ≤ b) (c : L) : b ⇨ c ≤ a ⇨ c :=
  (mul_le_iff_le_himp (b ⇨ c) a c).mp ((mul_le_mul_left h (b ⇨ c)).trans (himp_mul_le b c))

/-- Residuation from the monoid unit is the identity. -/
@[simp]
theorem one_himp (a : L) : (1 : L) ⇨ a = a := by
  apply le_antisymm
  · simpa only [mul_one] using himp_mul_le (1 : L) a
  · exact (mul_le_iff_le_himp a 1 a).mp (by rw [mul_one])

/-- `1 ≤ a ⇨ b` holds if and only if `a ≤ b`. -/
theorem one_le_himp_iff (a b : L) : (1 : L) ≤ a ⇨ b ↔ a ≤ b := by
  rw [← mul_le_iff_le_himp, one_mul]

/-- Self-implication always dominates the monoid unit. -/
theorem himp_self_ge_one (a : L) : (1 : L) ≤ a ⇨ a := (one_le_himp_iff a a).mpr le_rfl

/-- Residuation from `⊥` is `⊤`. -/
@[simp]
theorem bot_himp (a : L) : (⊥ : L) ⇨ a = ⊤ :=
  top_le_iff.mp ((mul_le_iff_le_himp ⊤ ⊥ a).mp (by rw [mul_bot]; exact bot_le))

/-- Residuation into `⊤` is `⊤`. -/
@[simp] theorem himp_top (a : L) : a ⇨ (⊤ : L) = ⊤ := (galoisConnection_mul_himp a).u_top

/-- Internal transitivity of residuation: `(a ⇨ b) * (b ⇨ c) ≤ a ⇨ c`. -/
theorem himp_trans (a b c : L) : (a ⇨ b) * (b ⇨ c) ≤ a ⇨ c := by
  rw [← mul_le_iff_le_himp]
  calc
    (a ⇨ b) * (b ⇨ c) * a = ((a ⇨ b) * a) * (b ⇨ c) := by
      rw [mul_assoc, mul_comm (b ⇨ c) a, ← mul_assoc]
    _ ≤ b * (b ⇨ c) := mul_le_mul_right (himp_mul_le a b) (b ⇨ c)
    _ ≤ c := mul_himp_le b c

/-- Currying law for residuation: `a ⇨ (b ⇨ c) = (a * b) ⇨ c`. -/
theorem himp_himp_eq_mul_himp (a b c : L) : a ⇨ (b ⇨ c) = (a * b) ⇨ c := by
  apply le_antisymm
  · rw [← mul_le_iff_le_himp, ← mul_assoc]
    exact (mul_le_iff_le_himp _ b c).mpr (himp_mul_le a (b ⇨ c))
  · rw [← mul_le_iff_le_himp, ← mul_le_iff_le_himp, mul_assoc]
    exact himp_mul_le (a * b) c

/-- Exchange law for iterated residuation: `a ⇨ (b ⇨ c) = b ⇨ (a ⇨ c)`. -/
theorem himp_swap (a b c : L) : a ⇨ (b ⇨ c) = b ⇨ (a ⇨ c) := by
  rw [himp_himp_eq_mul_himp, mul_comm a b, ← himp_himp_eq_mul_himp]

/-- In an integral complete residuated lattice, `a * b ≤ a ⊓ b`. -/
theorem mul_le_inf_of_isIntegral (hI : IsIntegralResiduated L) (a b : L) : a * b ≤ a ⊓ b :=
  le_inf ((mul_le_mul_left (hI b) a).trans_eq (mul_one a))
    ((mul_le_mul_right (hI a) b).trans_eq (one_mul b))

/-- In an integral idempotent complete residuated lattice, multiplication coincides with meet. -/
theorem mul_eq_inf_of_isIntegral_isIdempotent
    (hI : IsIntegralResiduated L) (hId : IsIdempotentResiduated L) (a b : L) :
    a * b = a ⊓ b :=
  le_antisymm (mul_le_inf_of_isIntegral hI a b)
    ((hId (a ⊓ b)).symm.trans_le (mul_mono inf_le_left inf_le_right))

end CompleteResiduatedLattice

/-- Integrality is equivalent to the unit element coinciding with `⊤`. -/
theorem CompleteResiduatedLattice.isIntegralResiduated_iff_one_eq_top
    {L : Type u} [PartialOrder L] [OrderTop L] [One L] :
    IsIntegralResiduated L ↔ (1 : L) = ⊤ :=
  ⟨fun h => top_le_iff.mp (h ⊤), fun h a => by rw [h]; exact le_top⟩

/-- Every complete residuated lattice carries a canonical `IsQuantale` witness. -/
theorem CompleteResiduatedLattice.toIsQuantale (L : Type u) [CompleteLattice L] [CommMonoid L]
    [HImp L] [CompleteResiduatedLattice L] :
    IsQuantale L where
  mul_sSup_distrib x s := mul_sSup x s
  sSup_mul_distrib s x := sSup_mul s x

/-! ## Canonical Concrete Scales -/

/-- Shared complete lattice constructor for wrapped `[0, 1]` truth-value scales. -/
@[expose, instance_reducible]
def mkUnitCompleteLattice {α : Type*} (val : α → ℝ) (mk : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → α)
    (hnonneg : ∀ a, 0 ≤ val a) (hle : ∀ a, val a ≤ 1)
    (hval : ∀ x h0 h1, val (mk x h0 h1) = x) (hext : ∀ {a b}, val a = val b → a = b) :
    CompleteLattice α :=
  have : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  let e : α ≃ Set.Icc (0 : ℝ) 1 :=
    { toFun := fun a => ⟨val a, hnonneg a, hle a⟩
      invFun := fun x => mk x.1 x.2.1 x.2.2
      left_inv := fun a => hext (hval (val a) (hnonneg a) (hle a))
      right_inv := fun x => Subtype.ext (hval x.1 x.2.1 x.2.2) }
  e.completeLattice

/-! ### Frame Scale -/

/-- Wrapper equipping any `Order.Frame` with its canonical integral idempotent complete
residuated lattice structure (`* = ⊓`, `1 = ⊤`, `⇨` given by Heyting implication). -/
@[ext]
structure FrameScale (L : Type u) where
  /-- The underlying element of the frame. -/
  val : L

namespace FrameScale

variable {L : Type u} [_root_.Order.Frame L]

instance instCompleteLattice : CompleteLattice (FrameScale L) where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := FrameScale.ext (le_antisymm h₁ h₂)
  sup a b := ⟨a.val ⊔ b.val⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf a b := ⟨a.val ⊓ b.val⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂
  top := ⟨⊤⟩
  le_top _ := le_top
  bot := ⟨⊥⟩
  bot_le _ := bot_le
  sSup S := ⟨sSup (FrameScale.val '' S)⟩
  isLUB_sSup _ := ⟨fun a ha => le_sSup ⟨a, ha, rfl⟩,
    fun _ hb => sSup_le fun _ ⟨_, ha, h⟩ => h ▸ hb ha⟩
  sInf S := ⟨sInf (FrameScale.val '' S)⟩
  isGLB_sInf _ := ⟨fun a ha => sInf_le ⟨a, ha, rfl⟩,
    fun _ hb => le_sInf fun _ ⟨_, ha, h⟩ => h ▸ hb ha⟩

instance instCommMonoid : CommMonoid (FrameScale L) where
  mul a b := ⟨a.val ⊓ b.val⟩
  one := ⟨⊤⟩
  mul_assoc a b c := FrameScale.ext (inf_assoc a.val b.val c.val)
  one_mul a := FrameScale.ext (top_inf_eq a.val)
  mul_one a := FrameScale.ext (inf_top_eq a.val)
  mul_comm a b := FrameScale.ext (inf_comm a.val b.val)

instance instHImp : HImp (FrameScale L) where
  himp a b := ⟨a.val ⇨ b.val⟩

instance instCompleteResiduatedLattice : CompleteResiduatedLattice (FrameScale L) where
  mul_le_iff_le_himp _ _ _ := le_himp_iff.symm

@[simp] theorem le_iff (a b : FrameScale L) : a ≤ b ↔ a.val ≤ b.val := by rfl

@[simp] theorem lt_iff (a b : FrameScale L) : a < b ↔ a.val < b.val := by rfl

@[simp] theorem bot_val : (⊥ : FrameScale L).val = ⊥ := by rfl

@[simp] theorem top_val : (⊤ : FrameScale L).val = ⊤ := by rfl

@[simp] theorem inf_val (a b : FrameScale L) : (a ⊓ b).val = a.val ⊓ b.val := by rfl

@[simp] theorem sup_val (a b : FrameScale L) : (a ⊔ b).val = a.val ⊔ b.val := by rfl

@[simp] theorem mul_val (a b : FrameScale L) : (a * b).val = a.val ⊓ b.val := by rfl

@[simp] theorem one_val : (1 : FrameScale L).val = ⊤ := by rfl

@[simp] theorem himp_val (a b : FrameScale L) : (a ⇨ b).val = a.val ⇨ b.val := by rfl

/-- Explicit supremum characterization of the frame residuum. -/
theorem himp_val_eq_sSup (a b : FrameScale L) :
    (a ⇨ b).val = sSup {c : L | c ⊓ a.val ≤ b.val} := by
  rw [himp_val]
  exact le_antisymm
    (le_sSup (show (a.val ⇨ b.val) ⊓ a.val ≤ b.val by rw [inf_comm]; exact inf_himp_le))
    (sSup_le fun _ hc => le_himp_iff.mpr hc)

/-- Every frame scale is integral. -/
theorem isIntegral : IsIntegralResiduated (FrameScale L) :=
  fun a => (le_iff a 1).mpr le_top

/-- Every frame scale is idempotent. -/
theorem isIdempotent : IsIdempotentResiduated (FrameScale L) :=
  fun a => FrameScale.ext (by rw [mul_val]; exact inf_idem a.val)

end FrameScale

/-! ### Gödel Unit Interval Scale -/

/-- The unit interval `[0, 1]` equipped with the Gödel (minimum) t-norm and its residuum. -/
@[ext]
structure GodelUnit where
  /-- Real truth value in `[0, 1]`. -/
  val : ℝ
  /-- Lower bound `0 ≤ val`. -/
  nonneg : 0 ≤ val
  /-- Upper bound `val ≤ 1`. -/
  le_one : val ≤ 1

namespace GodelUnit

instance instCompleteLattice : CompleteLattice GodelUnit :=
  mkUnitCompleteLattice GodelUnit.val GodelUnit.mk GodelUnit.nonneg GodelUnit.le_one
    (fun _ _ _ => rfl) GodelUnit.ext

instance instCommMonoid : CommMonoid GodelUnit where
  mul a b := ⟨min a.val b.val, le_min a.nonneg b.nonneg, (min_le_left _ _).trans a.le_one⟩
  one := ⟨1, zero_le_one, le_rfl⟩
  mul_assoc a b c := GodelUnit.ext (min_assoc a.val b.val c.val)
  one_mul a := GodelUnit.ext (min_eq_right a.le_one)
  mul_one a := GodelUnit.ext (min_eq_left a.le_one)
  mul_comm a b := GodelUnit.ext (min_comm a.val b.val)

instance instHImp : HImp GodelUnit where
  himp a b := if a.val ≤ b.val then ⟨1, zero_le_one, le_rfl⟩ else b

instance instCompleteResiduatedLattice : CompleteResiduatedLattice GodelUnit where
  mul_le_iff_le_himp a b c := by
    change min a.val b.val ≤ c.val ↔
      a.val ≤ (if b.val ≤ c.val then (⟨1, zero_le_one, le_rfl⟩ : GodelUnit) else c).val
    split_ifs with hbc
    · exact ⟨fun _ => a.le_one, fun _ => (min_le_right a.val b.val).trans hbc⟩
    · refine ⟨fun h => ?_, fun hac => (min_le_left a.val b.val).trans hac⟩
      rcases min_le_iff.mp h with hac | hbc'
      · exact hac
      · exact absurd hbc' hbc

@[simp] theorem le_iff (a b : GodelUnit) : a ≤ b ↔ a.val ≤ b.val := by rfl

@[simp] theorem lt_iff (a b : GodelUnit) : a < b ↔ a.val < b.val := by rfl

@[simp] theorem bot_val : (⊥ : GodelUnit).val = 0 := by rfl

@[simp] theorem top_val : (⊤ : GodelUnit).val = 1 := by rfl

@[simp] theorem inf_val (a b : GodelUnit) : (a ⊓ b).val = min a.val b.val := by rfl

@[simp] theorem sup_val (a b : GodelUnit) : (a ⊔ b).val = max a.val b.val := by rfl

@[simp] theorem mul_val (a b : GodelUnit) : (a * b).val = min a.val b.val := by rfl

@[simp] theorem one_val : (1 : GodelUnit).val = 1 := by rfl

@[simp]
theorem himp_val (a b : GodelUnit) : (a ⇨ b).val = if a.val ≤ b.val then 1 else b.val := by
  change (if a.val ≤ b.val then (⟨1, zero_le_one, le_rfl⟩ : GodelUnit) else b).val = _
  split_ifs <;> rfl

/-- The Gödel scale is integral. -/
theorem isIntegral : IsIntegralResiduated GodelUnit := fun a => (le_iff a 1).mpr a.le_one

/-- The Gödel scale is idempotent. -/
theorem isIdempotent : IsIdempotentResiduated GodelUnit :=
  fun a => GodelUnit.ext (by rw [mul_val]; exact min_self a.val)

end GodelUnit

/-! ### Łukasiewicz Unit Interval Scale -/

/-- The unit interval `[0, 1]` equipped with the Łukasiewicz t-norm
`a * b = max 0 (a + b - 1)` and residuum `a ⇨ b = min 1 (1 - a + b)`. -/
@[ext]
structure LukasiewiczUnit where
  /-- Real truth value in `[0, 1]`. -/
  val : ℝ
  /-- Lower bound `0 ≤ val`. -/
  nonneg : 0 ≤ val
  /-- Upper bound `val ≤ 1`. -/
  le_one : val ≤ 1

namespace LukasiewiczUnit

instance instCompleteLattice : CompleteLattice LukasiewiczUnit :=
  mkUnitCompleteLattice LukasiewiczUnit.val LukasiewiczUnit.mk LukasiewiczUnit.nonneg
    LukasiewiczUnit.le_one (fun _ _ _ => rfl) LukasiewiczUnit.ext

instance instCommMonoid : CommMonoid LukasiewiczUnit where
  mul a b := ⟨max 0 (a.val + b.val - 1), le_max_left _ _,
    max_le zero_le_one (by linarith [a.le_one, b.le_one])⟩
  one := ⟨1, zero_le_one, le_rfl⟩
  mul_assoc a b c := by
    ext
    change max 0 (max 0 (a.val + b.val - 1) + c.val - 1) =
      max 0 (a.val + max 0 (b.val + c.val - 1) - 1)
    have ha := a.le_one; have hc := c.le_one
    rcases le_total 0 (a.val + b.val - 1) with hab | hab <;>
      rcases le_total 0 (b.val + c.val - 1) with hbc | hbc
    · rw [max_eq_right hab, max_eq_right hbc]; congr 1; ring
    · rw [max_eq_right hab, max_eq_left hbc, max_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [max_eq_left hab, max_eq_right hbc, max_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [max_eq_left hab, max_eq_left hbc, max_eq_left (by linarith), max_eq_left (by linarith)]
  one_mul a := by
    ext; change max 0 (1 + a.val - 1) = a.val
    rw [show (1 : ℝ) + a.val - 1 = a.val by ring, max_eq_right a.nonneg]
  mul_one a := by
    ext; change max 0 (a.val + 1 - 1) = a.val
    rw [show a.val + 1 - 1 = a.val by ring, max_eq_right a.nonneg]
  mul_comm a b := by
    ext; change max 0 (a.val + b.val - 1) = max 0 (b.val + a.val - 1); congr 1; ring

instance instHImp : HImp LukasiewiczUnit where
  himp a b := ⟨min 1 (1 - a.val + b.val),
    le_min zero_le_one (by linarith [a.le_one, b.nonneg]), min_le_left _ _⟩

instance instCompleteResiduatedLattice : CompleteResiduatedLattice LukasiewiczUnit where
  mul_le_iff_le_himp a b c := by
    change max 0 (a.val + b.val - 1) ≤ c.val ↔ a.val ≤ min 1 (1 - b.val + c.val)
    rw [max_le_iff, le_min_iff]
    exact ⟨fun ⟨_, h⟩ => ⟨a.le_one, by linarith [h]⟩,
      fun ⟨_, h⟩ => ⟨c.nonneg, by linarith [h]⟩⟩

@[simp] theorem le_iff (a b : LukasiewiczUnit) : a ≤ b ↔ a.val ≤ b.val := by rfl

@[simp] theorem lt_iff (a b : LukasiewiczUnit) : a < b ↔ a.val < b.val := by rfl

@[simp] theorem bot_val : (⊥ : LukasiewiczUnit).val = 0 := by rfl

@[simp] theorem top_val : (⊤ : LukasiewiczUnit).val = 1 := by rfl

@[simp] theorem inf_val (a b : LukasiewiczUnit) : (a ⊓ b).val = min a.val b.val := by rfl

@[simp] theorem sup_val (a b : LukasiewiczUnit) : (a ⊔ b).val = max a.val b.val := by rfl

@[simp] theorem mul_val (a b : LukasiewiczUnit) :
    (a * b).val = max 0 (a.val + b.val - 1) := by rfl

@[simp] theorem one_val : (1 : LukasiewiczUnit).val = 1 := by rfl

@[simp] theorem himp_val (a b : LukasiewiczUnit) :
    (a ⇨ b).val = min 1 (1 - a.val + b.val) := by rfl

/-- The Łukasiewicz scale is integral. -/
theorem isIntegral : IsIntegralResiduated LukasiewiczUnit := fun a => (le_iff a 1).mpr a.le_one

/-- The midpoint `1 / 2` in `LukasiewiczUnit`. -/
def half : LukasiewiczUnit := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp] theorem half_val : half.val = 1 / 2 := by unfold half; rfl

/-- The Łukasiewicz scale is not idempotent, witnessed by `(1 / 2) * (1 / 2) = 0 ≠ 1 / 2`. -/
theorem not_isIdempotent : ¬ IsIdempotentResiduated LukasiewiczUnit := by
  intro hId
  have h := congrArg LukasiewiczUnit.val (hId half)
  simp only [mul_val, half_val] at h
  norm_num at h

end LukasiewiczUnit

/-! ### Product Unit Interval Scale -/

/-- The unit interval `[0, 1]` equipped with the Goguen (product) t-norm and its residuum. -/
@[ext]
structure ProductUnit where
  /-- Real truth value in `[0, 1]`. -/
  val : ℝ
  /-- Lower bound `0 ≤ val`. -/
  nonneg : 0 ≤ val
  /-- Upper bound `val ≤ 1`. -/
  le_one : val ≤ 1

namespace ProductUnit

instance instCompleteLattice : CompleteLattice ProductUnit :=
  mkUnitCompleteLattice ProductUnit.val ProductUnit.mk ProductUnit.nonneg ProductUnit.le_one
    (fun _ _ _ => rfl) ProductUnit.ext

instance instCommMonoid : CommMonoid ProductUnit where
  mul a b := ⟨a.val * b.val, by positivity [a.nonneg, b.nonneg],
    (mul_le_mul_of_nonneg_right a.le_one b.nonneg).trans (by rw [one_mul]; exact b.le_one)⟩
  one := ⟨1, zero_le_one, le_rfl⟩
  mul_assoc a b c := ProductUnit.ext (mul_assoc a.val b.val c.val)
  one_mul a := ProductUnit.ext (one_mul a.val)
  mul_one a := ProductUnit.ext (mul_one a.val)
  mul_comm a b := ProductUnit.ext (mul_comm a.val b.val)

instance instHImp : HImp ProductUnit where
  himp a b :=
    if h : a.val ≤ b.val then ⟨1, zero_le_one, le_rfl⟩
    else ⟨b.val / a.val, div_nonneg b.nonneg a.nonneg,
      (div_le_one (by linarith [b.nonneg])).mpr (le_of_not_ge h)⟩

instance instCompleteResiduatedLattice : CompleteResiduatedLattice ProductUnit where
  mul_le_iff_le_himp a b c := by
    change a.val * b.val ≤ c.val ↔
      a.val ≤ (if _ : b.val ≤ c.val then (⟨1, zero_le_one, le_rfl⟩ : ProductUnit)
        else ⟨c.val / b.val, _, _⟩).val
    split_ifs with hbc
    · exact ⟨fun _ => a.le_one, fun _ =>
        ((mul_le_mul_of_nonneg_right a.le_one b.nonneg).trans_eq (one_mul _)).trans hbc⟩
    · have hbpos : 0 < b.val := by linarith [c.nonneg]
      exact (le_div_iff₀ hbpos).symm

@[simp] theorem le_iff (a b : ProductUnit) : a ≤ b ↔ a.val ≤ b.val := by rfl

@[simp] theorem lt_iff (a b : ProductUnit) : a < b ↔ a.val < b.val := by rfl

@[simp] theorem bot_val : (⊥ : ProductUnit).val = 0 := by rfl

@[simp] theorem top_val : (⊤ : ProductUnit).val = 1 := by rfl

@[simp] theorem inf_val (a b : ProductUnit) : (a ⊓ b).val = min a.val b.val := by rfl

@[simp] theorem sup_val (a b : ProductUnit) : (a ⊔ b).val = max a.val b.val := by rfl

@[simp] theorem mul_val (a b : ProductUnit) : (a * b).val = a.val * b.val := by rfl

@[simp] theorem one_val : (1 : ProductUnit).val = 1 := by rfl

@[simp]
theorem himp_val (a b : ProductUnit) :
    (a ⇨ b).val = if a.val ≤ b.val then 1 else b.val / a.val := by
  change (if _ : a.val ≤ b.val then (⟨1, zero_le_one, le_rfl⟩ : ProductUnit)
    else ⟨b.val / a.val, _, _⟩).val = _
  split_ifs <;> rfl

/-- The product scale is integral. -/
theorem isIntegral : IsIntegralResiduated ProductUnit :=
  fun a => (le_iff a 1).mpr a.le_one

/-- The midpoint `1 / 2` in `ProductUnit`. -/
def half : ProductUnit := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp] theorem half_val : half.val = 1 / 2 := by unfold half; rfl

/-- The product scale is not idempotent, witnessed by `(1 / 2) * (1 / 2) = 1 / 4 ≠ 1 / 2`. -/
theorem not_isIdempotent : ¬ IsIdempotentResiduated ProductUnit := by
  intro hId
  have h := congrArg ProductUnit.val (hId half)
  simp only [mul_val, half_val] at h
  norm_num at h

end ProductUnit

/-! ### Classical Boolean Scale -/

/-- Wrapper equipping `Bool` with its classical crisp complete residuated lattice structure. -/
@[ext]
structure BoolScale where
  /-- Underlying Boolean truth value. -/
  val : Bool

namespace BoolScale

/-- Complete lattice structure on `BoolScale` transferred from `Bool`. -/
@[expose, instance_reducible]
def toCompleteLattice : CompleteLattice BoolScale :=
  let e : BoolScale ≃ Bool :=
    { toFun := BoolScale.val
      invFun := BoolScale.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  e.completeLattice

instance instCompleteLattice : CompleteLattice BoolScale := toCompleteLattice

instance instCommMonoid : CommMonoid BoolScale where
  mul a b := ⟨a.val && b.val⟩
  one := ⟨true⟩
  mul_assoc a b c := BoolScale.ext (Bool.and_assoc a.val b.val c.val)
  one_mul a := BoolScale.ext (Bool.true_and a.val)
  mul_one a := BoolScale.ext (Bool.and_true a.val)
  mul_comm a b := BoolScale.ext (Bool.and_comm a.val b.val)

instance instHImp : HImp BoolScale where
  himp a b := ⟨!a.val || b.val⟩

instance instCompleteResiduatedLattice : CompleteResiduatedLattice BoolScale where
  mul_le_iff_le_himp a b c := by
    change (a.val && b.val) ≤ c.val ↔ a.val ≤ (!b.val || c.val)
    cases a.val <;> cases b.val <;> cases c.val <;> decide

@[simp] theorem le_iff (a b : BoolScale) : a ≤ b ↔ a.val ≤ b.val := by rfl

@[simp] theorem lt_iff (a b : BoolScale) : a < b ↔ a.val < b.val := by rfl

@[simp] theorem bot_val : (⊥ : BoolScale).val = false := by rfl

@[simp] theorem top_val : (⊤ : BoolScale).val = true := by rfl

@[simp] theorem inf_val (a b : BoolScale) : (a ⊓ b).val = a.val ⊓ b.val := by rfl

@[simp] theorem sup_val (a b : BoolScale) : (a ⊔ b).val = a.val ⊔ b.val := by rfl

@[simp] theorem mul_val (a b : BoolScale) : (a * b).val = (a.val && b.val) := by rfl

@[simp] theorem one_val : (1 : BoolScale).val = true := by rfl

@[simp] theorem himp_val (a b : BoolScale) : (a ⇨ b).val = (!a.val || b.val) := by rfl

/-- The Boolean scale is integral. -/
theorem isIntegral : IsIntegralResiduated BoolScale :=
  fun a => (le_iff a 1).mpr (by cases a.val <;> decide)

/-- The Boolean scale is idempotent. -/
theorem isIdempotent : IsIdempotentResiduated BoolScale :=
  fun a => BoolScale.ext (by rw [mul_val]; cases a.val <;> rfl)

end BoolScale

/-! ## `L`-Valued Fuzzy Preorders, Equivalences, and `α`-Cut Characterization -/

/-- An `L`-valued fuzzy preorder on `X`: reflexivity (`1 ≤ rel x x`) and residuated transitivity
(`rel x y * rel y z ≤ rel x z`). -/
@[ext]
structure FuzzyPreorder (L : Type u) [CompleteLattice L] [CommMonoid L] [HImp L]
    [CompleteResiduatedLattice L] (X : Type v) where
  /-- The underlying `L`-valued binary relation. -/
  rel : X → X → L
  /-- Reflexivity: diagonal entries dominate `1`. -/
  refl : ∀ x : X, 1 ≤ rel x x
  /-- Transitivity with respect to the monoid multiplication on `L`. -/
  trans : ∀ x y z : X, rel x y * rel y z ≤ rel x z

namespace FuzzyPreorder

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [HImp L]
  [CompleteResiduatedLattice L] {X : Type v}

/-- The opposite (dual) fuzzy preorder `Rᵒᵖ(x, y) = R(y, x)`. -/
def dual (R : FuzzyPreorder L X) : FuzzyPreorder L X where
  rel x y := R.rel y x
  refl x := R.refl x
  trans x y z := by rw [mul_comm]; exact R.trans z y x

@[simp]
theorem dual_rel (R : FuzzyPreorder L X) (x y : X) : R.dual.rel x y = R.rel y x := by
  unfold dual; rfl

/-- The crisp preorder induced by `1 ≤ R.rel x y`. -/
@[expose, instance_reducible]
def crispPreorder (R : FuzzyPreorder L X) : Preorder X where
  le x y := 1 ≤ R.rel x y
  le_refl x := R.refl x
  le_trans x y z hxy hyz :=
    calc
      (1 : L) = 1 * 1 := (mul_one 1).symm
      _ ≤ R.rel x y * R.rel y z := CompleteResiduatedLattice.mul_mono hxy hyz
      _ ≤ R.rel x z := R.trans x y z

/-- Symmetry predicate for a fuzzy preorder. -/
def IsSymmetric (R : FuzzyPreorder L X) : Prop :=
  ∀ x y : X, R.rel x y = R.rel y x

theorem isSymmetric_iff (R : FuzzyPreorder L X) :
    R.IsSymmetric ↔ ∀ x y : X, R.rel x y = R.rel y x := Iff.rfl

end FuzzyPreorder

/-- An `L`-valued fuzzy equivalence relation (similarity relation): a symmetric fuzzy preorder. -/
@[ext]
structure FuzzyEquivalence (L : Type u) [CompleteLattice L] [CommMonoid L] [HImp L]
    [CompleteResiduatedLattice L] (X : Type v) extends
    FuzzyPreorder L X where
  /-- Symmetry of the `L`-valued relation. -/
  symm : ∀ x y : X, rel x y = rel y x

/-- Symmetrization of a fuzzy preorder via binary meet: `E(x, y) = R(x, y) ⊓ R(y, x)`. -/
def FuzzyPreorder.symmetrize {L : Type u} [CompleteLattice L] [CommMonoid L] [HImp L]
    [CompleteResiduatedLattice L] {X : Type v}
    (R : FuzzyPreorder L X) : FuzzyEquivalence L X where
  rel x y := R.rel x y ⊓ R.rel y x
  refl x := le_inf (R.refl x) (R.refl x)
  trans x y z := by
    refine le_inf ((CompleteResiduatedLattice.mul_mono inf_le_left inf_le_left).trans
      (R.trans x y z)) ?_
    rw [mul_comm]
    exact (CompleteResiduatedLattice.mul_mono inf_le_right inf_le_right).trans (R.trans z y x)
  symm x y := inf_comm _ _

@[simp]
theorem FuzzyPreorder.symmetrize_rel {L : Type u} [CompleteLattice L] [CommMonoid L] [HImp L]
    [CompleteResiduatedLattice L] {X : Type v}
    (R : FuzzyPreorder L X) (x y : X) :
    R.symmetrize.rel x y = R.rel x y ⊓ R.rel y x := by unfold symmetrize; rfl

/-- Every fuzzy equivalence relation is symmetric as a fuzzy preorder. -/
theorem FuzzyEquivalence.isSymmetric {L : Type u} [CompleteLattice L] [CommMonoid L] [HImp L]
    [CompleteResiduatedLattice L] {X : Type v}
    (E : FuzzyEquivalence L X) : E.toFuzzyPreorder.IsSymmetric :=
  E.symm

/-- The symmetrization of any fuzzy preorder is symmetric. -/
theorem FuzzyPreorder.symmetrize_isSymmetric {L : Type u} [CompleteLattice L] [CommMonoid L]
    [HImp L] [CompleteResiduatedLattice L] {X : Type v}
    (R : FuzzyPreorder L X) : R.symmetrize.toFuzzyPreorder.IsSymmetric :=
  R.symmetrize.isSymmetric

/-- The crisp `α`-level cut of an `L`-valued relation `R`: `alphaCut R α x y ↔ α ≤ R x y`. -/
def alphaCut {L : Type u} [Preorder L] {X : Type v} (R : X → X → L) (α : L) : X → X → Prop :=
  fun x y => α ≤ R x y

/-- Pointwise evaluation of the `α`-level cut `alphaCut R α x y`. -/
theorem alphaCut_apply {L : Type u} [Preorder L] {X : Type v} (R : X → X → L) (α : L)
    (x y : X) : alphaCut R α x y ↔ α ≤ R x y := by unfold alphaCut; rfl

/-- Characterization of fuzzy preorders via `α`-cuts: over any integral idempotent complete
residuated lattice, an `L`-valued relation is a fuzzy preorder if and only if every `α`-cut is
a crisp preorder. -/
theorem fuzzyPreorder_alphaCut_characterization {L : Type u} [CompleteLattice L] [CommMonoid L]
    [HImp L] [CompleteResiduatedLattice L]
    {X : Type v} (hI : IsIntegralResiduated L) (hId : IsIdempotentResiduated L)
    (R : X → X → L) :
    ((∀ x, 1 ≤ R x x) ∧ (∀ x y z, R x y * R y z ≤ R x z)) ↔
      ∀ α : L, IsPreorder X (alphaCut R α) := by
  constructor
  · rintro ⟨hrefl, htrans⟩ α
    refine { refl := fun x => ?_, trans := fun x y z hxy hyz => ?_ }
    · rw [alphaCut_apply]; have h1 := hI α; have h2 := hrefl x; order
    · rw [alphaCut_apply] at hxy hyz ⊢
      exact (hId α).symm.trans_le
        ((CompleteResiduatedLattice.mul_mono hxy hyz).trans (htrans x y z))
  · intro h
    refine ⟨fun x => (alphaCut_apply R 1 x x).mp ((h 1).refl x), fun x y z => ?_⟩
    rw [CompleteResiduatedLattice.mul_eq_inf_of_isIntegral_isIdempotent hI hId]
    exact (alphaCut_apply R _ x z).mp ((h (R x y ⊓ R y z)).trans x y z
      ((alphaCut_apply R _ x y).mpr inf_le_left)
      ((alphaCut_apply R _ y z).mpr inf_le_right))

/-- Concrete `LukasiewiczUnit`-valued fuzzy preorder on `Fin 3` with `R(0,1) = R(1,2) = 1/2`
and `R(0,2) = 0`, witnessing that the `α`-cut characterization fails without idempotency. -/
@[expose]
def lukasiewiczCounterexample : FuzzyPreorder LukasiewiczUnit (Fin 3) where
  rel i j :=
    if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then LukasiewiczUnit.half
    else ⊥
  refl i := by simp
  trans i j k := by
    rw [LukasiewiczUnit.le_iff, LukasiewiczUnit.mul_val]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> norm_num

/-- The `(1 / 2)`-cut of `lukasiewiczCounterexample` is not transitive, demonstrating sharpness
of the idempotency hypothesis in `fuzzyPreorder_alphaCut_characterization`. -/
theorem lukasiewiczCounterexample_not_isTrans_half :
    ¬ IsTrans (Fin 3) (alphaCut lukasiewiczCounterexample.rel LukasiewiczUnit.half) := by
  by_contra hT
  have h01 : alphaCut lukasiewiczCounterexample.rel LukasiewiczUnit.half 0 1 := by
    simp [alphaCut_apply, lukasiewiczCounterexample]
  have h12 : alphaCut lukasiewiczCounterexample.rel LukasiewiczUnit.half 1 2 := by
    simp [alphaCut_apply, lukasiewiczCounterexample]
  have h02 : alphaCut lukasiewiczCounterexample.rel LukasiewiczUnit.half 0 2 :=
    hT.trans 0 1 2 h01 h12
  simp only [alphaCut_apply, lukasiewiczCounterexample, LukasiewiczUnit.le_iff] at h02
  norm_num at h02

/-- Consequently, the `(1 / 2)`-cut of `lukasiewiczCounterexample` is not a crisp preorder. -/
theorem lukasiewiczCounterexample_not_isPreorder_half :
    ¬ IsPreorder (Fin 3) (alphaCut lukasiewiczCounterexample.rel LukasiewiczUnit.half) :=
  fun hP => lukasiewiczCounterexample_not_isTrans_half hP.toIsTrans

/-! ## Residuated Subsethood and Valverde's Fuzzy Yoneda Embedding -/

section ResiduatedSubsethood

section
variable {L : Type u} [CompleteLattice L] [HImp L] {X : Type v}

/-- Residuated subsethood degree `S(A, B) = ⨅ z, A z ⇨ B z` between fuzzy subsets `A, B : X → L`. -/
def fuzzySubsethood (A B : X → L) : L :=
  ⨅ z : X, A z ⇨ B z

theorem fuzzySubsethood_def (A B : X → L) :
    fuzzySubsethood A B = ⨅ z : X, A z ⇨ B z := by unfold fuzzySubsethood; rfl

end

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [HImp L]
  [CompleteResiduatedLattice L] {X : Type v} {ι : Type w}

/-- Adjunction characterization of lower bounds on `fuzzySubsethood`. -/
theorem le_fuzzySubsethood_iff {c : L} {A B : X → L} :
    c ≤ fuzzySubsethood A B ↔ ∀ z : X, c * A z ≤ B z := by
  rw [fuzzySubsethood_def, le_iInf_iff]
  exact forall_congr' fun z => (CompleteResiduatedLattice.mul_le_iff_le_himp c (A z) (B z)).symm

/-- Crisp pointwise inclusion is captured by `1 ≤ fuzzySubsethood A B`. -/
theorem one_le_fuzzySubsethood_iff (A B : X → L) : 1 ≤ fuzzySubsethood A B ↔ A ≤ B := by
  rw [le_fuzzySubsethood_iff]; simp only [one_mul]; rfl

/-- Reflexivity of residuated subsethood. -/
theorem fuzzySubsethood_refl (A : X → L) : 1 ≤ fuzzySubsethood A A :=
  (one_le_fuzzySubsethood_iff A A).mpr le_rfl

/-- Residuated transitivity of fuzzy subsethood. -/
theorem fuzzySubsethood_trans (A B C : X → L) :
    fuzzySubsethood A B * fuzzySubsethood B C ≤ fuzzySubsethood A C := by
  rw [fuzzySubsethood_def]
  refine le_iInf fun z => ?_
  calc
    fuzzySubsethood A B * fuzzySubsethood B C
      ≤ (A z ⇨ B z) * (B z ⇨ C z) := by
        rw [fuzzySubsethood_def, fuzzySubsethood_def]
        exact CompleteResiduatedLattice.mul_mono (iInf_le _ z) (iInf_le _ z)
    _ ≤ A z ⇨ C z := CompleteResiduatedLattice.himp_trans (A z) (B z) (C z)

end ResiduatedSubsethood

/-- The canonical fuzzy preorder of residuated subsethood on `X → L`. -/
def fuzzySubsethoodPreorder (L : Type u) [CompleteLattice L] [CommMonoid L] [HImp L]
    [CompleteResiduatedLattice L] (X : Type v) :
    FuzzyPreorder L (X → L) where
  rel := fuzzySubsethood
  refl := fuzzySubsethood_refl
  trans := fuzzySubsethood_trans

@[simp]
theorem fuzzySubsethoodPreorder_rel (L : Type u) [CompleteLattice L] [CommMonoid L] [HImp L]
    [CompleteResiduatedLattice L] (X : Type v)
    (A B : X → L) : (fuzzySubsethoodPreorder L X).rel A B = fuzzySubsethood A B := by
  unfold fuzzySubsethoodPreorder; rfl

section FuzzyYoneda

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [HImp L]
  [CompleteResiduatedLattice L] {X : Type v} {ι : Type w}

/-- The fuzzy Yoneda embedding assigning to `x : X` its principal fuzzy downset `z ↦ R.rel z x`. -/
def fuzzyYoneda (R : FuzzyPreorder L X) (x : X) : X → L :=
  fun z => R.rel z x

/-- Pointwise evaluation of the fuzzy Yoneda embedding `fuzzyYoneda R x z`. -/
theorem fuzzyYoneda_apply (R : FuzzyPreorder L X) (x z : X) :
    fuzzyYoneda R x z = R.rel z x := by unfold fuzzyYoneda; rfl

/-- Valverde's Fuzzy Yoneda Representation Identity: the residuated subsethood degree between
the fuzzy Yoneda images of `x` and `y` recovers `R.rel x y` exactly. -/
theorem valverde_fuzzyYoneda_representation (R : FuzzyPreorder L X) (x y : X) :
    fuzzySubsethood (fuzzyYoneda R x) (fuzzyYoneda R y) = R.rel x y := by
  apply le_antisymm
  · calc
      fuzzySubsethood (fuzzyYoneda R x) (fuzzyYoneda R y)
        ≤ R.rel x x ⇨ R.rel x y := by
          rw [fuzzySubsethood_def]
          exact iInf_le (fun z => fuzzyYoneda R x z ⇨ fuzzyYoneda R y z) x
      _ ≤ 1 ⇨ R.rel x y := CompleteResiduatedLattice.himp_anti_left (R.refl x) (R.rel x y)
      _ = R.rel x y := CompleteResiduatedLattice.one_himp (R.rel x y)
  · rw [le_fuzzySubsethood_iff]
    intro z; rw [fuzzyYoneda_apply, fuzzyYoneda_apply, mul_comm]; exact R.trans z x y

/-- Pulling back `fuzzySubsethood` along any map `f : X → ι → L` yields a fuzzy preorder. -/
def fuzzySubsethoodPullback (f : X → ι → L) : FuzzyPreorder L X where
  rel x y := fuzzySubsethood (f x) (f y)
  refl x := fuzzySubsethood_refl (f x)
  trans x y z := fuzzySubsethood_trans (f x) (f y) (f z)

@[simp]
theorem fuzzySubsethoodPullback_rel (f : X → ι → L) (x y : X) :
    (fuzzySubsethoodPullback f).rel x y = fuzzySubsethood (f x) (f y) := by
  unfold fuzzySubsethoodPullback; rfl

/-- Full Valverde Representation Theorem: an `L`-valued relation `R` on `X` is a fuzzy preorder
if and only if it is representable as the pullback of `fuzzySubsethood` along `f : X → X → L`. -/
theorem exists_valverde_representation_iff (R : X → X → L) :
    ((∀ x, 1 ≤ R x x) ∧ (∀ x y z, R x y * R y z ≤ R x z)) ↔
      ∃ f : X → X → L, ∀ x y, R x y = fuzzySubsethood (f x) (f y) := by
  constructor
  · rintro ⟨hrefl, htrans⟩
    let P : FuzzyPreorder L X := ⟨R, hrefl, htrans⟩
    use fuzzyYoneda P
    intro x y; exact (valverde_fuzzyYoneda_representation P x y).symm
  · rintro ⟨f, hf⟩
    refine ⟨fun x => ?_, fun x y z => ?_⟩
    · rw [hf x x]; exact fuzzySubsethood_refl (f x)
    · rw [hf x y, hf y z, hf x z]; exact fuzzySubsethood_trans (f x) (f y) (f z)

end FuzzyYoneda

/-! ## Bělohlávek's Fuzzy Galois Connections and Fuzzy Concept Lattices -/

section FuzzyGalois

section
variable {L : Type u} [CompleteLattice L] [HImp L] {X : Type v} {Y : Type w}

/-- Extent-to-intent derivation operator `A^↑(y) = ⨅ x, A x ⇨ I x y`. -/
def fuzzyExtentDeriv (I : X → Y → L) (A : X → L) : Y → L :=
  fun y => ⨅ x : X, A x ⇨ I x y

/-- Intent-to-extent derivation operator `B^↓(x) = ⨅ y, B y ⇨ I x y`. -/
def fuzzyIntentDeriv (I : X → Y → L) (B : Y → L) : X → L :=
  fun x => ⨅ y : Y, B y ⇨ I x y

/-- Pointwise evaluation of the extent-to-intent derivation operator `fuzzyExtentDeriv I A y`. -/
theorem fuzzyExtentDeriv_apply (I : X → Y → L) (A : X → L) (y : Y) :
    fuzzyExtentDeriv I A y = ⨅ x : X, A x ⇨ I x y := by unfold fuzzyExtentDeriv; rfl

/-- Pointwise evaluation of the intent-to-extent derivation operator `fuzzyIntentDeriv I B x`. -/
theorem fuzzyIntentDeriv_apply (I : X → Y → L) (B : Y → L) (x : X) :
    fuzzyIntentDeriv I B x = ⨅ y : Y, B y ⇨ I x y := by unfold fuzzyIntentDeriv; rfl

end

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [HImp L]
  [CompleteResiduatedLattice L] {X : Type v} {Y : Type w}

/-- Graded fuzzy Galois adjointness: `S(A, B^↓) = S(B, A^↑)`. -/
theorem fuzzySubsethood_extentDeriv_eq_intentDeriv (I : X → Y → L) (A : X → L) (B : Y → L) :
    fuzzySubsethood A (fuzzyIntentDeriv I B) = fuzzySubsethood B (fuzzyExtentDeriv I A) := by
  simp only [fuzzySubsethood_def, fuzzyIntentDeriv_apply, fuzzyExtentDeriv_apply,
    CompleteResiduatedLattice.himp_iInf]
  rw [iInf_comm]
  exact iInf_congr fun y => iInf_congr fun x =>
    CompleteResiduatedLattice.himp_swap (A x) (B y) (I x y)

/-- Crisp antitone Galois connection between `fuzzyExtentDeriv` and `fuzzyIntentDeriv`. -/
theorem le_fuzzyIntentDeriv_iff (I : X → Y → L) (A : X → L) (B : Y → L) :
    A ≤ fuzzyIntentDeriv I B ↔ B ≤ fuzzyExtentDeriv I A := by
  rw [← one_le_fuzzySubsethood_iff, fuzzySubsethood_extentDeriv_eq_intentDeriv,
    one_le_fuzzySubsethood_iff]

/-- Extensivity of the extent closure `A ≤ A^↑↓`. -/
theorem le_fuzzyIntentDeriv_extentDeriv (I : X → Y → L) (A : X → L) :
    A ≤ fuzzyIntentDeriv I (fuzzyExtentDeriv I A) :=
  (le_fuzzyIntentDeriv_iff I A (fuzzyExtentDeriv I A)).mpr le_rfl

/-- Extensivity of the intent closure `B ≤ B^↓↑`. -/
theorem le_fuzzyExtentDeriv_intentDeriv (I : X → Y → L) (B : Y → L) :
    B ≤ fuzzyExtentDeriv I (fuzzyIntentDeriv I B) :=
  (le_fuzzyIntentDeriv_iff I (fuzzyIntentDeriv I B) B).mp le_rfl

/-- Antitonicity of `fuzzyExtentDeriv`. -/
theorem fuzzyExtentDeriv_anti (I : X → Y → L) {A₁ A₂ : X → L} (h : A₁ ≤ A₂) :
    fuzzyExtentDeriv I A₂ ≤ fuzzyExtentDeriv I A₁ := fun y => by
  rw [fuzzyExtentDeriv_apply, fuzzyExtentDeriv_apply]
  exact iInf_mono fun x => CompleteResiduatedLattice.himp_anti_left (h x) (I x y)

/-- Antitonicity of `fuzzyIntentDeriv`. -/
theorem fuzzyIntentDeriv_anti (I : X → Y → L) {B₁ B₂ : Y → L} (h : B₁ ≤ B₂) :
    fuzzyIntentDeriv I B₂ ≤ fuzzyIntentDeriv I B₁ := fun x => by
  rw [fuzzyIntentDeriv_apply, fuzzyIntentDeriv_apply]
  exact iInf_mono fun y => CompleteResiduatedLattice.himp_anti_left (h y) (I x y)

/-- Triple-derivation idempotency for extents: `A^↑↓↑ = A^↑`. -/
theorem fuzzyExtentDeriv_intentDeriv_extentDeriv (I : X → Y → L) (A : X → L) :
    fuzzyExtentDeriv I (fuzzyIntentDeriv I (fuzzyExtentDeriv I A)) = fuzzyExtentDeriv I A :=
  le_antisymm
    (fuzzyExtentDeriv_anti I (le_fuzzyIntentDeriv_extentDeriv I A))
    (le_fuzzyExtentDeriv_intentDeriv I (fuzzyExtentDeriv I A))

/-- Triple-derivation idempotency for intents: `B^↓↑↓ = B^↓`. -/
theorem fuzzyIntentDeriv_extentDeriv_intentDeriv (I : X → Y → L) (B : Y → L) :
    fuzzyIntentDeriv I (fuzzyExtentDeriv I (fuzzyIntentDeriv I B)) = fuzzyIntentDeriv I B :=
  le_antisymm
    (fuzzyIntentDeriv_anti I (le_fuzzyExtentDeriv_intentDeriv I B))
    (le_fuzzyIntentDeriv_extentDeriv I (fuzzyIntentDeriv I B))

/-- `fuzzyExtentDeriv` converts arbitrary indexed suprema into infima. -/
theorem fuzzyExtentDeriv_iSup {ι : Sort*} (I : X → Y → L) (f : ι → X → L) :
    fuzzyExtentDeriv I (⨆ i, f i) = ⨅ i, fuzzyExtentDeriv I (f i) := by
  funext y
  simp only [fuzzyExtentDeriv_apply, iSup_apply, iInf_apply, CompleteResiduatedLattice.iSup_himp]
  exact iInf_comm

/-- `fuzzyIntentDeriv` converts arbitrary indexed suprema into infima. -/
theorem fuzzyIntentDeriv_iSup {ι : Sort*} (I : X → Y → L) (g : ι → Y → L) :
    fuzzyIntentDeriv I (⨆ i, g i) = ⨅ i, fuzzyIntentDeriv I (g i) := by
  funext x
  simp only [fuzzyIntentDeriv_apply, iSup_apply, iInf_apply, CompleteResiduatedLattice.iSup_himp]
  exact iInf_comm

end FuzzyGalois

/-- A fuzzy formal concept of a fuzzy context `I : X → Y → L`: a pair `(extent, intent)` of
mutually derived fuzzy subsets `extent^↑ = intent` and `intent^↓ = extent`. -/
structure FuzzyConcept {L : Type u} [CompleteLattice L] [CommMonoid L] [HImp L]
    [CompleteResiduatedLattice L] {X : Type v} {Y : Type w}
    (I : X → Y → L) where
  /-- The fuzzy extent (fuzzy set of objects). -/
  extent : X → L
  /-- The fuzzy intent (fuzzy set of attributes). -/
  intent : Y → L
  /-- Compatibility: the derivation of the extent equals the intent. -/
  extentDeriv_eq : fuzzyExtentDeriv I extent = intent
  /-- Compatibility: the derivation of the intent equals the extent. -/
  intentDeriv_eq : fuzzyIntentDeriv I intent = extent

namespace FuzzyConcept

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [HImp L]
  [CompleteResiduatedLattice L] {X : Type v} {Y : Type w} {I : X → Y → L}

/-- Compatibility identity: the intent equals the derivation of the extent. -/
theorem intent_eq (c : FuzzyConcept I) : c.intent = fuzzyExtentDeriv I c.extent :=
  c.extentDeriv_eq.symm

/-- Compatibility identity: the extent equals the derivation of the intent. -/
theorem extent_eq (c : FuzzyConcept I) : c.extent = fuzzyIntentDeriv I c.intent :=
  c.intentDeriv_eq.symm

/-- Two fuzzy concepts are equal if and only if their extents agree. -/
@[ext]
theorem ext {c₁ c₂ : FuzzyConcept I} (h : c₁.extent = c₂.extent) : c₁ = c₂ := by
  cases c₁ with
  | mk e₁ i₁ hi₁ he₁ =>
    cases c₂ with
    | mk e₂ i₂ hi₂ he₂ =>
      simp only [mk.injEq] at *
      exact ⟨h, by rw [← hi₁, ← hi₂, h]⟩

/-- Two fuzzy concepts are equal if and only if their intents agree. -/
theorem ext_intent {c₁ c₂ : FuzzyConcept I} (h : c₁.intent = c₂.intent) : c₁ = c₂ :=
  ext (by rw [c₁.extent_eq, c₂.extent_eq, h])

/-- Pointwise infimum of a family of concept extents is closed. -/
theorem sInf_extent_closed (S : Set (FuzzyConcept I)) :
    (fun x => ⨅ c ∈ S, c.extent x) =
      fuzzyIntentDeriv I (fuzzyExtentDeriv I (fun x => ⨅ c ∈ S, c.extent x)) := by
  apply le_antisymm (le_fuzzyIntentDeriv_extentDeriv I _)
  intro x
  refine le_iInf fun c => le_iInf fun hc => ?_
  have hle : (fun z => ⨅ d ∈ S, d.extent z) ≤ c.extent := fun z => iInf₂_le c hc
  have h1 := fuzzyIntentDeriv_anti I (fuzzyExtentDeriv_anti I hle)
  have h2 : fuzzyIntentDeriv I (fuzzyExtentDeriv I c.extent) = c.extent := by
    rw [← c.intent_eq, ← c.extent_eq]
  exact (h1 x).trans_eq (congrFun h2 x)

/-- Pointwise infimum of a family of concept intents is closed. -/
theorem sSup_intent_closed (S : Set (FuzzyConcept I)) :
    (fun y => ⨅ c ∈ S, c.intent y) =
      fuzzyExtentDeriv I (fuzzyIntentDeriv I (fun y => ⨅ c ∈ S, c.intent y)) := by
  apply le_antisymm (le_fuzzyExtentDeriv_intentDeriv I _)
  intro y
  refine le_iInf fun c => le_iInf fun hc => ?_
  have hle : (fun z => ⨅ d ∈ S, d.intent z) ≤ c.intent := fun z => iInf₂_le c hc
  have h1 := fuzzyExtentDeriv_anti I (fuzzyIntentDeriv_anti I hle)
  have h2 : fuzzyExtentDeriv I (fuzzyIntentDeriv I c.intent) = c.intent := by
    rw [← c.extent_eq, ← c.intent_eq]
  exact (h1 y).trans_eq (congrFun h2 y)

/-- Binary meet of two concept extents is closed. -/
theorem inf_extent_closed (c₁ c₂ : FuzzyConcept I) :
    c₁.extent ⊓ c₂.extent = fuzzyIntentDeriv I (fuzzyExtentDeriv I (c₁.extent ⊓ c₂.extent)) := by
  apply le_antisymm (le_fuzzyIntentDeriv_extentDeriv I _)
  refine le_inf ?_ ?_
  · exact (fuzzyIntentDeriv_anti I (fuzzyExtentDeriv_anti I inf_le_left)).trans_eq
      (by rw [← c₁.intent_eq, ← c₁.extent_eq])
  · exact (fuzzyIntentDeriv_anti I (fuzzyExtentDeriv_anti I inf_le_right)).trans_eq
      (by rw [← c₂.intent_eq, ← c₂.extent_eq])

/-- Binary meet of two concept intents is closed. -/
theorem sup_intent_closed (c₁ c₂ : FuzzyConcept I) :
    c₁.intent ⊓ c₂.intent = fuzzyExtentDeriv I (fuzzyIntentDeriv I (c₁.intent ⊓ c₂.intent)) := by
  apply le_antisymm (le_fuzzyExtentDeriv_intentDeriv I _)
  refine le_inf ?_ ?_
  · exact (fuzzyExtentDeriv_anti I (fuzzyIntentDeriv_anti I inf_le_left)).trans_eq
      (by rw [← c₁.extent_eq, ← c₁.intent_eq])
  · exact (fuzzyExtentDeriv_anti I (fuzzyIntentDeriv_anti I inf_le_right)).trans_eq
      (by rw [← c₂.extent_eq, ← c₂.intent_eq])

/-- Extent inclusion between concepts is equivalent to reverse intent inclusion. -/
theorem extent_le_iff_intent_ge {c₁ c₂ : FuzzyConcept I} :
    c₁.extent ≤ c₂.extent ↔ c₂.intent ≤ c₁.intent := by
  constructor
  · intro h; rw [c₁.intent_eq, c₂.intent_eq]; exact fuzzyExtentDeriv_anti I h
  · intro h; rw [c₁.extent_eq, c₂.extent_eq]; exact fuzzyIntentDeriv_anti I h

/-- Complete lattice structure on `FuzzyConcept I`. -/
instance instCompleteLatticeFuzzyConcept (I : X → Y → L) : CompleteLattice (FuzzyConcept I) where
  le c₁ c₂ := c₁.extent ≤ c₂.extent
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)
  inf c₁ c₂ :=
    { extent := c₁.extent ⊓ c₂.extent
      intent := fuzzyExtentDeriv I (c₁.extent ⊓ c₂.extent)
      extentDeriv_eq := rfl
      intentDeriv_eq := (inf_extent_closed c₁ c₂).symm }
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf (α := X → L) h₁ h₂
  sup c₁ c₂ :=
    { extent := fuzzyIntentDeriv I (c₁.intent ⊓ c₂.intent)
      intent := c₁.intent ⊓ c₂.intent
      extentDeriv_eq := (sup_intent_closed c₁ c₂).symm
      intentDeriv_eq := rfl }
  le_sup_left _ _ := extent_le_iff_intent_ge.mpr inf_le_left
  le_sup_right _ _ := extent_le_iff_intent_ge.mpr inf_le_right
  sup_le _ _ _ h₁ h₂ :=
    extent_le_iff_intent_ge.mpr
      (le_inf (extent_le_iff_intent_ge.mp h₁) (extent_le_iff_intent_ge.mp h₂))
  top :=
    { extent := ⊤
      intent := fuzzyExtentDeriv I ⊤
      extentDeriv_eq := rfl
      intentDeriv_eq := (le_antisymm (le_fuzzyIntentDeriv_extentDeriv I ⊤) le_top).symm }
  le_top c := le_top (a := c.extent)
  bot :=
    { extent := fuzzyIntentDeriv I ⊤
      intent := ⊤
      extentDeriv_eq := (le_antisymm (le_fuzzyExtentDeriv_intentDeriv I ⊤) le_top).symm
      intentDeriv_eq := rfl }
  bot_le c := extent_le_iff_intent_ge.mpr (le_top (a := c.intent))
  sInf S :=
    { extent := fun x => ⨅ c ∈ S, c.extent x
      intent := fuzzyExtentDeriv I (fun x => ⨅ c ∈ S, c.extent x)
      extentDeriv_eq := rfl
      intentDeriv_eq := (sInf_extent_closed S).symm }
  isGLB_sInf _ :=
    ⟨fun c hc x => iInf₂_le c hc, fun _ hd x => le_iInf fun c => le_iInf fun hc => hd hc x⟩
  sSup S :=
    { extent := fuzzyIntentDeriv I (fun y => ⨅ c ∈ S, c.intent y)
      intent := fun y => ⨅ c ∈ S, c.intent y
      extentDeriv_eq := (sSup_intent_closed S).symm
      intentDeriv_eq := rfl }
  isLUB_sSup _ :=
    ⟨fun c hc => extent_le_iff_intent_ge.mpr fun y => iInf₂_le c hc,
     fun _ hd => extent_le_iff_intent_ge.mpr fun y =>
       le_iInf fun c => le_iInf fun hc => (extent_le_iff_intent_ge.mp (hd hc)) y⟩

/-- Concept order is defined by extent inclusion. -/
theorem le_iff_extent_le {c₁ c₂ : FuzzyConcept I} : c₁ ≤ c₂ ↔ c₁.extent ≤ c₂.extent := by rfl

/-- Concept order is equivalently reverse inclusion of intents. -/
theorem le_iff_intent_le {c₁ c₂ : FuzzyConcept I} : c₁ ≤ c₂ ↔ c₂.intent ≤ c₁.intent :=
  le_iff_extent_le.trans extent_le_iff_intent_ge

theorem sInf_extent (S : Set (FuzzyConcept I)) :
    (sInf S).extent = fun x => ⨅ c ∈ S, c.extent x := by rfl

@[simp] theorem sInf_extent_apply (S : Set (FuzzyConcept I)) (x : X) :
    (sInf S).extent x = ⨅ c ∈ S, c.extent x := by rfl

theorem sInf_intent (S : Set (FuzzyConcept I)) :
    (sInf S).intent = fuzzyExtentDeriv I (fun x => ⨅ c ∈ S, c.extent x) := by rfl

@[simp] theorem sInf_intent_apply (S : Set (FuzzyConcept I)) (y : Y) :
    (sInf S).intent y = fuzzyExtentDeriv I (fun x => ⨅ c ∈ S, c.extent x) y := by rfl

theorem sSup_intent (S : Set (FuzzyConcept I)) :
    (sSup S).intent = fun y => ⨅ c ∈ S, c.intent y := by rfl

@[simp] theorem sSup_intent_apply (S : Set (FuzzyConcept I)) (y : Y) :
    (sSup S).intent y = ⨅ c ∈ S, c.intent y := by rfl

theorem sSup_extent (S : Set (FuzzyConcept I)) :
    (sSup S).extent = fuzzyIntentDeriv I (fun y => ⨅ c ∈ S, c.intent y) := by rfl

@[simp] theorem sSup_extent_apply (S : Set (FuzzyConcept I)) (x : X) :
    (sSup S).extent x = fuzzyIntentDeriv I (fun y => ⨅ c ∈ S, c.intent y) x := by rfl

theorem iInf_extent {ι : Sort*} (f : ι → FuzzyConcept I) :
    (⨅ i, f i).extent = fun x => ⨅ i, (f i).extent x := by
  funext x
  change (sInf (Set.range f)).extent x = ⨅ i, (f i).extent x
  rw [sInf_extent_apply, iInf_range]

@[simp] theorem iInf_extent_apply {ι : Sort*} (f : ι → FuzzyConcept I) (x : X) :
    (⨅ i, f i).extent x = ⨅ i, (f i).extent x := congrFun (iInf_extent f) x

theorem iSup_intent {ι : Sort*} (f : ι → FuzzyConcept I) :
    (⨆ i, f i).intent = fun y => ⨅ i, (f i).intent y := by
  funext y
  change (sSup (Set.range f)).intent y = ⨅ i, (f i).intent y
  rw [sSup_intent_apply, iInf_range]

@[simp] theorem iSup_intent_apply {ι : Sort*} (f : ι → FuzzyConcept I) (y : Y) :
    (⨆ i, f i).intent y = ⨅ i, (f i).intent y := congrFun (iSup_intent f) y

@[simp] theorem bot_intent : (⊥ : FuzzyConcept I).intent = ⊤ := by rfl

@[simp] theorem bot_extent : (⊥ : FuzzyConcept I).extent = fuzzyIntentDeriv I ⊤ := by rfl

@[simp] theorem top_extent : (⊤ : FuzzyConcept I).extent = ⊤ := by rfl

@[simp] theorem top_intent : (⊤ : FuzzyConcept I).intent = fuzzyExtentDeriv I ⊤ := by rfl

@[simp] theorem inf_extent (c₁ c₂ : FuzzyConcept I) :
    (c₁ ⊓ c₂).extent = c₁.extent ⊓ c₂.extent := by rfl

@[simp] theorem inf_intent (c₁ c₂ : FuzzyConcept I) :
    (c₁ ⊓ c₂).intent = fuzzyExtentDeriv I (c₁.extent ⊓ c₂.extent) := by rfl

@[simp] theorem sup_intent (c₁ c₂ : FuzzyConcept I) :
    (c₁ ⊔ c₂).intent = c₁.intent ⊓ c₂.intent := by rfl

@[simp] theorem sup_extent (c₁ c₂ : FuzzyConcept I) :
    (c₁ ⊔ c₂).extent = fuzzyIntentDeriv I (c₁.intent ⊓ c₂.intent) := by rfl

end FuzzyConcept

/-! ### Scaled Object and Attribute Concepts and Fundamental Theorem -/

section FundamentalTheorem

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [HImp L]
  [CompleteResiduatedLattice L] {X : Type v} {Y : Type w}

/-- The scaled object concept `γ(x, a)` generated by object `x` with truth degree `a`, whose
intent is `y ↦ a ⇨ I x y`. -/
def objectConcept (I : X → Y → L) (x : X) (a : L) : FuzzyConcept I where
  extent := fuzzyIntentDeriv I (fun y => a ⇨ I x y)
  intent := fun y => a ⇨ I x y
  extentDeriv_eq := by
    apply (le_antisymm (le_fuzzyExtentDeriv_intentDeriv I _) _).symm
    intro y; rw [fuzzyExtentDeriv_apply]
    refine (iInf_le _ x).trans (CompleteResiduatedLattice.himp_anti_left ?_ (I x y))
    rw [fuzzyIntentDeriv_apply]
    exact le_iInf fun y' =>
      (CompleteResiduatedLattice.mul_le_iff_le_himp a (a ⇨ I x y') (I x y')).mp
        (CompleteResiduatedLattice.mul_himp_le a (I x y'))
  intentDeriv_eq := rfl

/-- The scaled attribute concept `μ(y, b)` generated by attribute `y` with truth degree `b`, whose
extent is `x ↦ b ⇨ I x y`. -/
def attributeConcept (I : X → Y → L) (y : Y) (b : L) : FuzzyConcept I where
  extent := fun x => b ⇨ I x y
  intent := fuzzyExtentDeriv I (fun x => b ⇨ I x y)
  extentDeriv_eq := rfl
  intentDeriv_eq := by
    apply (le_antisymm (le_fuzzyIntentDeriv_extentDeriv I _) _).symm
    intro x; rw [fuzzyIntentDeriv_apply]
    refine (iInf_le _ y).trans (CompleteResiduatedLattice.himp_anti_left ?_ (I x y))
    rw [fuzzyExtentDeriv_apply]
    exact le_iInf fun x' =>
      (CompleteResiduatedLattice.mul_le_iff_le_himp b (b ⇨ I x' y) (I x' y)).mp
        (CompleteResiduatedLattice.mul_himp_le b (I x' y))

theorem objectConcept_intent (I : X → Y → L) (x : X) (a : L) :
    (objectConcept I x a).intent = fun y => a ⇨ I x y := by unfold objectConcept; rfl

@[simp] theorem objectConcept_intent_apply (I : X → Y → L) (x : X) (a : L) (y : Y) :
    (objectConcept I x a).intent y = a ⇨ I x y := by unfold objectConcept; rfl

theorem objectConcept_extent (I : X → Y → L) (x : X) (a : L) :
    (objectConcept I x a).extent = fuzzyIntentDeriv I (fun y => a ⇨ I x y) := by
  unfold objectConcept; rfl

theorem attributeConcept_extent (I : X → Y → L) (y : Y) (b : L) :
    (attributeConcept I y b).extent = fun x => b ⇨ I x y := by unfold attributeConcept; rfl

@[simp] theorem attributeConcept_extent_apply (I : X → Y → L) (y : Y) (b : L) (x : X) :
    (attributeConcept I y b).extent x = b ⇨ I x y := by unfold attributeConcept; rfl

theorem attributeConcept_intent (I : X → Y → L) (y : Y) (b : L) :
    (attributeConcept I y b).intent = fuzzyExtentDeriv I (fun x => b ⇨ I x y) := by
  unfold attributeConcept; rfl

/-- The generating truth degree `a` lies below the extent of `objectConcept I x a` at `x`. -/
theorem le_objectConcept_extent_self (I : X → Y → L) (x : X) (a : L) :
    a ≤ (objectConcept I x a).extent x := by
  rw [objectConcept_extent, fuzzyIntentDeriv_apply]
  exact le_iInf fun y => (CompleteResiduatedLattice.mul_le_iff_le_himp a (a ⇨ I x y) (I x y)).mp
    (CompleteResiduatedLattice.mul_himp_le a (I x y))

/-- Incidence recovery between scaled object and attribute concepts:
`γ(x, a) ≤ μ(y, b) ↔ a * b ≤ I x y`. -/
theorem objectConcept_le_attributeConcept_iff (I : X → Y → L) (x : X) (y : Y) (a b : L) :
    objectConcept I x a ≤ attributeConcept I y b ↔ a * b ≤ I x y := by
  rw [FuzzyConcept.le_iff_extent_le]
  constructor
  · intro h
    have hx : a ≤ b ⇨ I x y :=
      (le_objectConcept_extent_self I x a).trans ((h x).trans_eq (attributeConcept_extent_apply ..))
    exact (CompleteResiduatedLattice.mul_le_iff_le_himp a b (I x y)).mpr hx
  · intro hab x'
    have hb : b ≤ a ⇨ I x y := by
      rw [mul_comm] at hab
      exact (CompleteResiduatedLattice.mul_le_iff_le_himp b a (I x y)).mp hab
    rw [objectConcept_extent, fuzzyIntentDeriv_apply, attributeConcept_extent_apply]
    exact (iInf_le _ y).trans (CompleteResiduatedLattice.himp_anti_left hb (I x' y))

/-- Sup-density of scaled object concepts in `FuzzyConcept I`. -/
theorem eq_iSup_objectConcept (I : X → Y → L) (c : FuzzyConcept I) :
    c = ⨆ x : X, objectConcept I x (c.extent x) := by
  apply FuzzyConcept.ext_intent
  funext y
  rw [FuzzyConcept.iSup_intent_apply, c.intent_eq, fuzzyExtentDeriv_apply]
  exact iInf_congr fun x => (objectConcept_intent_apply I x (c.extent x) y).symm

/-- Inf-density of scaled attribute concepts in `FuzzyConcept I`. -/
theorem eq_iInf_attributeConcept (I : X → Y → L) (c : FuzzyConcept I) :
    c = ⨅ y : Y, attributeConcept I y (c.intent y) := by
  apply FuzzyConcept.ext
  funext x
  rw [FuzzyConcept.iInf_extent_apply, c.extent_eq, fuzzyIntentDeriv_apply]
  exact iInf_congr fun y => (attributeConcept_extent_apply I y (c.intent y) x).symm

/-- Bělohlávek's Fundamental Theorem of Fuzzy Formal Concept Analysis: for any complete residuated
lattice `L` and fuzzy formal context `I : X → Y → L`, the fuzzy concept lattice `FuzzyConcept I`
is a complete lattice satisfying explicit infimum/supremum formulas, sup-density of scaled object
concepts, inf-density of scaled attribute concepts, and incidence recovery. -/
theorem belohlavek_fuzzyConceptLattice_complete (I : X → Y → L) :
    (∀ S : Set (FuzzyConcept I),
      (sInf S).extent = (fun x => ⨅ c ∈ S, c.extent x) ∧
      (sSup S).intent = (fun y => ⨅ c ∈ S, c.intent y)) ∧
    (∀ c : FuzzyConcept I, c = ⨆ x : X, objectConcept I x (c.extent x)) ∧
    (∀ c : FuzzyConcept I, c = ⨅ y : Y, attributeConcept I y (c.intent y)) ∧
    (∀ (x : X) (y : Y) (a b : L),
      objectConcept I x a ≤ attributeConcept I y b ↔ a * b ≤ I x y) :=
  ⟨fun S => ⟨FuzzyConcept.sInf_extent S, FuzzyConcept.sSup_intent S⟩,
   eq_iSup_objectConcept I,
   eq_iInf_attributeConcept I,
   objectConcept_le_attributeConcept_iff I⟩

end FundamentalTheorem

/-! ## Non-Vacuity Witnesses -/

/-- A concrete non-trivial `GodelUnit`-valued fuzzy formal context on `Fin 2 × Fin 2`. -/
private def godelWitnessContext : Fin 2 → Fin 2 → GodelUnit
  | 0, 0 => ⟨1, by norm_num, by norm_num⟩
  | 0, 1 => ⟨3 / 4, by norm_num, by norm_num⟩
  | 1, 0 => ⟨1 / 4, by norm_num, by norm_num⟩
  | 1, 1 => ⟨1 / 2, by norm_num, by norm_num⟩

/-- Non-vacuity witness on `GodelUnit`: `godelWitnessContext` admits two strictly ordered
non-trivial fuzzy concepts `⊥ < c₁ < c₂ < ⊤`. -/
private theorem godelWitnessContext_nontrivial_concepts :
    ∃ c₁ c₂ : FuzzyConcept godelWitnessContext, ⊥ < c₁ ∧ c₁ < c₂ ∧ c₂ < ⊤ := by
  let c₁ : FuzzyConcept godelWitnessContext := attributeConcept godelWitnessContext 0 1
  let c₂ : FuzzyConcept godelWitnessContext :=
    attributeConcept godelWitnessContext 1 ⟨3 / 4, by norm_num, by norm_num⟩
  refine ⟨c₁, c₂, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le fun h => ?_
    have h0 := congrArg (fun c : FuzzyConcept godelWitnessContext => (c.extent 0).val) h
    have hbot : ((⊥ : FuzzyConcept godelWitnessContext).extent 0).val ≤ 3 / 4 := by
      have hle : (⊥ : FuzzyConcept godelWitnessContext).extent 0 ≤
          (1 : GodelUnit) ⇨ godelWitnessContext 0 1 := by
        rw [FuzzyConcept.bot_extent, fuzzyIntentDeriv_apply]; exact iInf_le _ (1 : Fin 2)
      rw [CompleteResiduatedLattice.one_himp] at hle; exact hle
    have hc1 : (c₁.extent 0).val = 1 := by
      rw [attributeConcept_extent_apply, GodelUnit.himp_val]; norm_num [godelWitnessContext]
    linarith
  · refine lt_of_le_of_ne ?_ fun h => ?_
    · rw [FuzzyConcept.le_iff_extent_le]; intro x
      fin_cases x <;>
        (rw [attributeConcept_extent_apply, attributeConcept_extent_apply,
          GodelUnit.le_iff, GodelUnit.himp_val, GodelUnit.himp_val]
         norm_num [godelWitnessContext])
    · have h1 := congrArg (fun c : FuzzyConcept godelWitnessContext => (c.extent 1).val) h
      rw [attributeConcept_extent_apply, attributeConcept_extent_apply,
        GodelUnit.himp_val, GodelUnit.himp_val] at h1
      norm_num [godelWitnessContext] at h1
  · refine lt_of_le_of_ne le_top fun h => ?_
    have h1 := congrArg (fun c : FuzzyConcept godelWitnessContext => (c.extent 1).val) h
    rw [attributeConcept_extent_apply, FuzzyConcept.top_extent, Pi.top_apply,
      GodelUnit.himp_val, GodelUnit.top_val] at h1
    norm_num [godelWitnessContext] at h1

/-- A concrete non-trivial `LukasiewiczUnit`-valued fuzzy formal context on `Fin 2 × Fin 2`. -/
private def lukasiewiczWitnessContext : Fin 2 → Fin 2 → LukasiewiczUnit
  | 0, 0 => ⟨1, by norm_num, by norm_num⟩
  | 0, 1 => ⟨3 / 4, by norm_num, by norm_num⟩
  | 1, 0 => ⟨1 / 4, by norm_num, by norm_num⟩
  | 1, 1 => ⟨1 / 2, by norm_num, by norm_num⟩

/-- Non-vacuity witness on `LukasiewiczUnit`: `lukasiewiczWitnessContext` admits two strictly
ordered non-trivial fuzzy concepts `⊥ < c₁ < c₂ < ⊤`. -/
private theorem lukasiewiczWitnessContext_nontrivial_concepts :
    ∃ c₁ c₂ : FuzzyConcept lukasiewiczWitnessContext, ⊥ < c₁ ∧ c₁ < c₂ ∧ c₂ < ⊤ := by
  let c₁ : FuzzyConcept lukasiewiczWitnessContext := attributeConcept lukasiewiczWitnessContext 0 1
  let c₂ : FuzzyConcept lukasiewiczWitnessContext :=
    attributeConcept lukasiewiczWitnessContext 1 ⟨3 / 4, by norm_num, by norm_num⟩
  refine ⟨c₁, c₂, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le fun h => ?_
    have h0 := congrArg (fun c : FuzzyConcept lukasiewiczWitnessContext => (c.extent 0).val) h
    have hbot : ((⊥ : FuzzyConcept lukasiewiczWitnessContext).extent 0).val ≤ 3 / 4 := by
      have hle : (⊥ : FuzzyConcept lukasiewiczWitnessContext).extent 0 ≤
          (1 : LukasiewiczUnit) ⇨ lukasiewiczWitnessContext 0 1 := by
        rw [FuzzyConcept.bot_extent, fuzzyIntentDeriv_apply]; exact iInf_le _ (1 : Fin 2)
      rw [CompleteResiduatedLattice.one_himp] at hle; exact hle
    have hc1 : (c₁.extent 0).val = 1 := by
      rw [attributeConcept_extent_apply, LukasiewiczUnit.himp_val]
      norm_num [lukasiewiczWitnessContext]
    linarith
  · refine lt_of_le_of_ne ?_ fun h => ?_
    · rw [FuzzyConcept.le_iff_extent_le]; intro x
      fin_cases x <;>
        (rw [attributeConcept_extent_apply, attributeConcept_extent_apply,
          LukasiewiczUnit.le_iff, LukasiewiczUnit.himp_val, LukasiewiczUnit.himp_val]
         norm_num [lukasiewiczWitnessContext])
    · have h1 := congrArg (fun c : FuzzyConcept lukasiewiczWitnessContext => (c.extent 1).val) h
      rw [attributeConcept_extent_apply, attributeConcept_extent_apply,
        LukasiewiczUnit.himp_val, LukasiewiczUnit.himp_val] at h1
      norm_num [lukasiewiczWitnessContext] at h1
  · refine lt_of_le_of_ne le_top fun h => ?_
    have h1 := congrArg (fun c : FuzzyConcept lukasiewiczWitnessContext => (c.extent 1).val) h
    rw [attributeConcept_extent_apply, FuzzyConcept.top_extent, Pi.top_apply,
      LukasiewiczUnit.himp_val, LukasiewiczUnit.top_val] at h1
    norm_num [lukasiewiczWitnessContext] at h1

/-- Non-vacuity witness showing `LukasiewiczUnit` and `ProductUnit` fail idempotency via an
explicit counterexample while remaining integral complete residuated lattices. -/
private theorem exists_nonIdempotent_integral_scales :
    (IsIntegralResiduated LukasiewiczUnit ∧ ∃ a : LukasiewiczUnit, a * a ≠ a) ∧
    (IsIntegralResiduated ProductUnit ∧ ∃ a : ProductUnit, a * a ≠ a) := by
  refine ⟨⟨LukasiewiczUnit.isIntegral, ?_⟩, ⟨ProductUnit.isIntegral, ?_⟩⟩
  · have h := LukasiewiczUnit.not_isIdempotent
    rw [isIdempotentResiduated_iff] at h
    push Not at h
    exact h
  · have h := ProductUnit.not_isIdempotent
    rw [isIdempotentResiduated_iff] at h
    push Not at h
    exact h

end PaperLib.Order.FuzzyOrder
