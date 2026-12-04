module

public import PaperLib.Order.Hom.DiscreteFamily
public import Mathlib.Order.SuccPred.Int
public import TauCeti.Order.SuccPred.Sum

import PaperLib.Order.LinearOrder.Condensation.Basic
import PaperLib.Order.LinearOrder.LocallyFiniteBlock.Classification
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Interval.Set.SuccPred
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Order.SuccPred.Nat
import Mathlib.Order.WithBot
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Order.SuccPred.Iterate

/-!
# Orbital Decomposition of Discrete Linear Orders via Successor and Predecessor Iteration

Develops the finite-distance orbital equivalence relation on linear successor-predecessor orders,
classifies its equivalence classes into the four discrete chain types (`ℤ`, `ℕ`, `ℕᵒᵈ`, and
nonempty finite chains `Fin k`), establishes the lexicographic decomposition
`L ≃o Quotient (finiteOrbitEquiv L) ×ₗ ℤ` for endless discrete linear orders together with its
converse recovery on `Q ×ₗ ℤ`, constructs nonstandard countable discrete models `ℚ ×ₗ ℤ` and
`ℕ ⊕ₗ (ℚ ×ₗ ℤ)`, and packages orbital induction and Galois-connection compatibility under
standard Lean axioms.

## Main declarations

- `PaperLib.Order.CantorSuccMacNeille.finiteOrbitEquiv`: finite-distance orbit equivalence relation
  on a linear successor-predecessor order, characterized via `Order.succ`-iterates,
  `Order.pred`-iterates, `Order.SuccPowRel`, and `PaperLib.Order.FiniteIntervalRel Set.univ`.
- `PaperLib.Order.CantorSuccMacNeille.instLinearOrderFiniteOrbitQuotient`,
  `PaperLib.Order.CantorSuccMacNeille.finiteOrbitQuotientOrderIsoDiscreteSkeleton`: induced linear
  order on `Quotient (finiteOrbitEquiv L)` and order isomorphism with `Order.DiscreteSkeleton L`.
- `PaperLib.Order.CantorSuccMacNeille.Orbit`,
  `PaperLib.Order.CantorSuccMacNeille.orbit_classification`: complete four-way classification of
  orbital equivalence classes into `ℤ`, `ℕ`, `ℕᵒᵈ`, and `Fin k` (`0 < k`).
- `PaperLib.Order.CantorSuccMacNeille.discreteNoEndpointsEquivLexWithIntOfSection`,
  `PaperLib.Order.CantorSuccMacNeille.discreteNoEndpoints_equiv_lexWithInt`,
  `PaperLib.Order.CantorSuccMacNeille.finiteOrbitQuotientProdLexIntOrderIso`: lexicographic product
  structure theorem for endless discrete linear orders and converse quotient recovery for `Q ×ₗ ℤ`.
- `PaperLib.Order.CantorSuccMacNeille.ratLexInt_countable`,
  `PaperLib.Order.CantorSuccMacNeille.ratLexInt_discreteEndlessModel`,
  `PaperLib.Order.CantorSuccMacNeille.ratLexIntQuotientOrderIsoRat`,
  `PaperLib.Order.CantorSuccMacNeille.isEmpty_ratLexInt_orderIso_int`,
  `PaperLib.Order.CantorSuccMacNeille.natSumRatLexInt_peanoLikeModel`,
  `PaperLib.Order.CantorSuccMacNeille.natSumRatLexIntQuotientOrderIsoWithBotRat`,
  `PaperLib.Order.CantorSuccMacNeille.isEmpty_natSumRatLexInt_orderIso_nat`: nonstandard countable
  models `ℚ ×ₗ ℤ` and `ℕ ⊕ₗ (ℚ ×ₗ ℤ)` with discrete order topology.
- `PaperLib.Order.CantorSuccMacNeille.finiteOrbit_induction`,
  `PaperLib.Order.CantorSuccMacNeille.finiteOrbit_le_induction`,
  `PaperLib.Order.CantorSuccMacNeille.gc_pred_succ_linear`,
  `PaperLib.Order.CantorSuccMacNeille.pred_le_iff_le_succ`,
  `PaperLib.Order.CantorSuccMacNeille.succ_max_eq`,
  `PaperLib.Order.CantorSuccMacNeille.pred_min_eq`,
  `PaperLib.Order.CantorSuccMacNeille.pred_succ_eq_of_not_isMax`,
  `PaperLib.Order.CantorSuccMacNeille.succ_pred_eq_of_not_isMin`,
  `PaperLib.Order.CantorSuccMacNeille.pred_succ_eq`,
  `PaperLib.Order.CantorSuccMacNeille.succ_pred_eq`: orbital induction principles and
  Galois-connection compatibility.
-/

public section

namespace PaperLib.Order.CantorSuccMacNeille

/-! ### Section 1: Finite-Distance Orbit Equivalence Relation and Quotient Linear Order -/

section FiniteOrbitEquiv

section Helpers

variable {L : Type*} [LinearOrder L] [SuccOrder L] [PredOrder L]

omit [PredOrder L] in
private theorem exists_eq_succ_iterate_of_le_succ_iterate {x y : L} {n : ℕ}
    (hxy : x ≤ y) (hyn : y ≤ Order.succ^[n] x) :
    ∃ k ≤ n, y = Order.succ^[k] x := by
  induction n generalizing y with
  | zero =>
    exact ⟨0, le_rfl, le_antisymm hyn hxy⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hyn
    rcases hyn.eq_or_lt with rfl | hlt
    · exact ⟨n + 1, le_rfl, (Function.iterate_succ_apply' Order.succ n x).symm⟩
    · have hle : y ≤ Order.succ^[n] x := by
        by_contra hgt
        push Not at hgt
        exact (Order.succ_le_of_lt hgt).not_gt hlt
      obtain ⟨k, hkn, rfl⟩ := ih hxy hle
      exact ⟨k, Nat.le_succ_of_le hkn, rfl⟩

omit [PredOrder L] in
private theorem exists_succPowRel_nat_of_eq_succ_iterate {x y : L} {n : ℕ}
    (h : y = Order.succ^[n] x) :
    ∃ m : ℕ, Order.SuccPowRel (m : ℤ) x y := by
  induction n generalizing y with
  | zero =>
    rw [Function.iterate_zero_apply] at h
    rw [h]
    exact ⟨0, (Order.succPowRel_zero x x).mpr rfl⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih (y := Order.succ^[n] x) rfl
    rw [h, Function.iterate_succ_apply']
    by_cases hmax : IsMax (Order.succ^[n] x)
    · rw [Order.succ_eq_iff_isMax.mpr hmax]
      exact ⟨m, hm⟩
    · refine ⟨m + 1, ?_⟩
      rw [Order.succPowRel_natCast_succ]
      exact ⟨Order.succ^[n] x, hm, Order.covBy_succ_of_not_isMax hmax⟩

omit [PredOrder L] in
private theorem eq_succ_iterate_of_succPowRel_nat {x y : L} {n : ℕ}
    (h : Order.SuccPowRel (n : ℤ) x y) :
    y = Order.succ^[n] x := by
  induction n generalizing y with
  | zero =>
    exact ((Order.succPowRel_zero x y).mp h).symm
  | succ n ih =>
    rw [Order.succPowRel_natCast_succ] at h
    obtain ⟨z, hxz, hzy⟩ := h
    rw [Function.iterate_succ_apply', ← ih hxz]
    exact hzy.succ_eq.symm

omit [SuccOrder L] in
private theorem eq_pred_iterate_of_succPowRel_nat {x y : L} {n : ℕ}
    (h : Order.SuccPowRel (n : ℤ) x y) :
    x = Order.pred^[n] y := by
  induction n generalizing x y with
  | zero =>
    exact (Order.succPowRel_zero x y).mp h
  | succ n ih =>
    rw [Order.succPowRel_natCast_succ] at h
    obtain ⟨z, hxz, hzy⟩ := h
    rw [Function.iterate_succ_apply, hzy.pred_eq]
    exact ih hxz

omit [SuccOrder L] in
private theorem exists_succPowRel_nat_of_eq_pred_iterate {x y : L} {n : ℕ}
    (h : y = Order.pred^[n] x) :
    ∃ m : ℕ, Order.SuccPowRel (m : ℤ) y x := by
  induction n generalizing y with
  | zero =>
    rw [Function.iterate_zero_apply] at h
    rw [h]
    exact ⟨0, (Order.succPowRel_zero x x).mpr rfl⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih (y := Order.pred^[n] x) rfl
    rw [h, Function.iterate_succ_apply']
    by_cases hmin : IsMin (Order.pred^[n] x)
    · rw [Order.pred_eq_iff_isMin.mpr hmin]
      exact ⟨m, hm⟩
    · refine ⟨m + 1, ?_⟩
      have hcov : Order.pred (Order.pred^[n] x) ⋖ Order.pred^[n] x :=
        Order.pred_covBy_of_not_isMin hmin
      have h1 : Order.SuccPowRel (1 : ℤ) (Order.pred (Order.pred^[n] x)) (Order.pred^[n] x) :=
        (Order.succPowRel_one _ _).mpr hcov
      have hadd := Order.succPowRel_natCast_add 1 m h1 hm
      simpa [Nat.add_comm] using hadd

omit [PredOrder L] in
private theorem succ_iterate_mono (n : ℕ) : Monotone (Order.succ^[n] : L → L) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Order.succ_le_succ (ih hab)

omit [PredOrder L] in
private theorem le_succ_iterate_self (n : ℕ) (x : L) : x ≤ Order.succ^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (Order.le_succ _)

end Helpers

/-- The finite-distance orbit equivalence relation on a linear successor-predecessor order `L`:
`x` and `y` are equivalent iff each is bounded above by a finite `Order.succ`-iterate of the
other. -/
@[expose] def finiteOrbitEquiv (L : Type*) [LinearOrder L] [SuccOrder L] :
    Setoid L where
  r x y := ∃ n : ℕ, y ≤ Order.succ^[n] x ∧ x ≤ Order.succ^[n] y
  iseqv :=
    { refl := fun _ ↦ ⟨0, le_rfl, le_rfl⟩
      symm := fun ⟨n, h1, h2⟩ ↦ ⟨n, h2, h1⟩
      trans := fun {x y z} ⟨m, hxy, hyx⟩ ⟨n, hyz, hzy⟩ ↦ by
        refine ⟨n + m, ?_, ?_⟩
        · calc
            z ≤ Order.succ^[n] y := hyz
            _ ≤ Order.succ^[n] (Order.succ^[m] x) := succ_iterate_mono n hxy
            _ = Order.succ^[n + m] x := (Function.iterate_add_apply Order.succ n m x).symm
        · calc
            x ≤ Order.succ^[m] y := hyx
            _ ≤ Order.succ^[m] (Order.succ^[n] z) := succ_iterate_mono m hzy
            _ = Order.succ^[m + n] z := (Function.iterate_add_apply Order.succ m n z).symm
            _ = Order.succ^[n + m] z := by rw [Nat.add_comm] }

section ImplicitRel

variable {L : Type*} [LinearOrder L] [SuccOrder L]

/-- Definitional characterization of `finiteOrbitEquiv`. -/
@[grind =] theorem finiteOrbitEquiv_iff {x y : L} :
    (finiteOrbitEquiv L).r x y ↔ ∃ n : ℕ, y ≤ Order.succ^[n] x ∧ x ≤ Order.succ^[n] y :=
  Iff.rfl

/-- Two elements lie in the same finite orbit iff one is a finite `Order.succ`-iterate of the
other. -/
theorem finiteOrbitEquiv_iff_exists_succ_iterate {x y : L} :
    (finiteOrbitEquiv L).r x y ↔ ∃ n : ℕ, y = Order.succ^[n] x ∨ x = Order.succ^[n] y := by
  constructor
  · rintro ⟨n, hyx, hxy⟩
    rcases le_total x y with hle | hle
    · obtain ⟨k, _, rfl⟩ := exists_eq_succ_iterate_of_le_succ_iterate hle hyx
      exact ⟨k, Or.inl rfl⟩
    · obtain ⟨k, _, rfl⟩ := exists_eq_succ_iterate_of_le_succ_iterate hle hxy
      exact ⟨k, Or.inr rfl⟩
  · rintro ⟨n, rfl | rfl⟩
    · exact ⟨n, le_rfl, (le_succ_iterate_self n x).trans (le_succ_iterate_self n _)⟩
    · exact ⟨n, (le_succ_iterate_self n y).trans (le_succ_iterate_self n _), le_rfl⟩

/-- `Order.succ` preserves finite orbits. -/
theorem finiteOrbitEquiv_succ (x : L) :
    (finiteOrbitEquiv L).r x (Order.succ x) :=
  finiteOrbitEquiv_iff_exists_succ_iterate.mpr ⟨1, Or.inl rfl⟩

/-- Any finite `Order.succ`-iterate stays in the same orbit. -/
theorem finiteOrbitEquiv_succ_iterate (n : ℕ) (x : L) :
    (finiteOrbitEquiv L).r x (Order.succ^[n] x) :=
  finiteOrbitEquiv_iff_exists_succ_iterate.mpr ⟨n, Or.inl rfl⟩

/-- Every equivalence class of `finiteOrbitEquiv L` is order-convex (`Set.OrdConnected`). -/
theorem ordConnected_finiteOrbitClass (x : L) :
    Set.OrdConnected {y : L | (finiteOrbitEquiv L).r x y} := by
  refine ⟨fun a ha b hb z hz ↦ ?_⟩
  have h1 : (finiteOrbitEquiv L).r a b :=
    (finiteOrbitEquiv L).trans ((finiteOrbitEquiv L).symm ha) hb
  obtain ⟨n, hba, _⟩ := h1
  have haz : (finiteOrbitEquiv L).r a z :=
    ⟨n, hz.2.trans hba, hz.1.trans (le_succ_iterate_self n z)⟩
  exact (finiteOrbitEquiv L).trans ha haz

/-- Every fiber `{x : L | Quotient.mk (finiteOrbitEquiv L) x = c}` is order-convex. -/
theorem ordConnected_orbitSet (c : Quotient (finiteOrbitEquiv L)) :
    Set.OrdConnected {x : L | Quotient.mk (finiteOrbitEquiv L) x = c} := by
  refine Quotient.inductionOn c fun a ↦ ?_
  have heq : {x : L | Quotient.mk (finiteOrbitEquiv L) x = Quotient.mk (finiteOrbitEquiv L) a} =
      {x : L | (finiteOrbitEquiv L).r a x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Quotient.eq]
    exact ⟨(finiteOrbitEquiv L).symm, (finiteOrbitEquiv L).symm⟩
  rw [heq]
  exact ordConnected_finiteOrbitClass a

/-- Two elements lie in the same finite orbit iff they are linked by some integer covering power
`Order.SuccPowRel m x y`. -/
theorem finiteOrbitEquiv_iff_exists_succPowRel {x y : L} :
    (finiteOrbitEquiv L).r x y ↔ ∃ m : ℤ, Order.SuccPowRel m x y := by
  rw [finiteOrbitEquiv_iff_exists_succ_iterate]
  constructor
  · rintro ⟨n, h | h⟩
    · obtain ⟨m, hm⟩ := exists_succPowRel_nat_of_eq_succ_iterate h
      exact ⟨(m : ℤ), hm⟩
    · obtain ⟨m, hm⟩ := exists_succPowRel_nat_of_eq_succ_iterate h
      exact ⟨-(m : ℤ), (Order.succPowRel_neg_iff (m : ℤ) y x).mpr hm⟩
  · rintro ⟨m, hm⟩
    rcases le_or_gt 0 m with hnonneg | hneg
    · lift m to ℕ using hnonneg
      exact ⟨m, Or.inl (eq_succ_iterate_of_succPowRel_nat hm)⟩
    · have hpos : 0 ≤ -m := by omega
      have hnegm : Order.SuccPowRel (-m) y x := (Order.succPowRel_neg_iff m x y).mpr hm
      lift -m to ℕ using hpos with k hk
      exact ⟨k, Or.inr (eq_succ_iterate_of_succPowRel_nat hnegm)⟩

/-- The finite-distance orbit relation coincides with
`PaperLib.Order.FiniteIntervalRel Set.univ`. -/
theorem finiteOrbitEquiv_iff_finiteIntervalRel {x y : L} :
    (finiteOrbitEquiv L).r x y ↔ PaperLib.Order.FiniteIntervalRel (Set.univ : Set L) x y := by
  rw [finiteOrbitEquiv_iff_exists_succPowRel, Order.finiteIntervalRel_univ_iff_exists_succPowRel]

section WithPred

variable [PredOrder L]

/-- Two elements lie in the same finite orbit iff one is a finite `Order.pred`-iterate of the
other. -/
theorem finiteOrbitEquiv_iff_exists_pred_iterate {x y : L} :
    (finiteOrbitEquiv L).r x y ↔ ∃ n : ℕ, y = Order.pred^[n] x ∨ x = Order.pred^[n] y := by
  rw [finiteOrbitEquiv_iff_exists_succPowRel]
  constructor
  · rintro ⟨m, hm⟩
    rcases le_or_gt 0 m with hnonneg | hneg
    · lift m to ℕ using hnonneg
      exact ⟨m, Or.inr (eq_pred_iterate_of_succPowRel_nat hm)⟩
    · have hpos : 0 ≤ -m := by omega
      have hnegm : Order.SuccPowRel (-m) y x := (Order.succPowRel_neg_iff m x y).mpr hm
      lift -m to ℕ using hpos with k hk
      exact ⟨k, Or.inl (eq_pred_iterate_of_succPowRel_nat hnegm)⟩
  · rintro ⟨n, h | h⟩
    · obtain ⟨m, hm⟩ := exists_succPowRel_nat_of_eq_pred_iterate h
      exact ⟨-(m : ℤ), (Order.succPowRel_neg_iff (m : ℤ) y x).mpr hm⟩
    · obtain ⟨m, hm⟩ := exists_succPowRel_nat_of_eq_pred_iterate h
      exact ⟨(m : ℤ), hm⟩

/-- `Order.pred` preserves finite orbits. -/
theorem finiteOrbitEquiv_pred (x : L) :
    (finiteOrbitEquiv L).r x (Order.pred x) :=
  finiteOrbitEquiv_iff_exists_pred_iterate.mpr ⟨1, Or.inl rfl⟩

/-- Any finite `Order.pred`-iterate stays in the same orbit. -/
theorem finiteOrbitEquiv_pred_iterate (n : ℕ) (x : L) :
    (finiteOrbitEquiv L).r x (Order.pred^[n] x) :=
  finiteOrbitEquiv_iff_exists_pred_iterate.mpr ⟨n, Or.inl rfl⟩

end WithPred

end ImplicitRel

/-- Canonical map sending orbital quotient classes to points of `Order.DiscreteSkeleton L`. -/
@[expose] def finiteOrbitToDiscreteSkeleton
    (L : Type*) [LinearOrder L] [SuccOrder L] :
    Quotient (finiteOrbitEquiv L) → Order.DiscreteSkeleton L :=
  Quotient.lift Order.DiscreteSkeleton.mk fun _ _ h ↦
    Order.DiscreteSkeleton.mk_eq_mk_iff.mpr (finiteOrbitEquiv_iff_finiteIntervalRel.mp h)

/-- `finiteOrbitToDiscreteSkeleton L` is injective. -/
theorem finiteOrbitToDiscreteSkeleton_injective
    (L : Type*) [LinearOrder L] [SuccOrder L] :
    Function.Injective (finiteOrbitToDiscreteSkeleton L) := by
  intro c₁ c₂
  refine Quotient.inductionOn₂ c₁ c₂ fun a b h ↦ ?_
  exact Quotient.sound (finiteOrbitEquiv_iff_finiteIntervalRel.mpr
    (Order.DiscreteSkeleton.mk_eq_mk_iff.mp h))

/-- `finiteOrbitToDiscreteSkeleton L` is surjective. -/
theorem finiteOrbitToDiscreteSkeleton_surjective
    (L : Type*) [LinearOrder L] [SuccOrder L] :
    Function.Surjective (finiteOrbitToDiscreteSkeleton L) := fun c ↦
  Order.DiscreteSkeleton.inductionOn c fun a ↦ ⟨Quotient.mk (finiteOrbitEquiv L) a, rfl⟩

/-- Induced linear order on `Quotient (finiteOrbitEquiv L)`, inherited along the canonical
identification with `Order.DiscreteSkeleton L`. -/
noncomputable instance instLinearOrderFiniteOrbitQuotient
    (L : Type*) [LinearOrder L] [SuccOrder L] :
    LinearOrder (Quotient (finiteOrbitEquiv L)) :=
  LinearOrder.lift' (finiteOrbitToDiscreteSkeleton L) (finiteOrbitToDiscreteSkeleton_injective L)

/-- Canonical order isomorphism identifying `Quotient (finiteOrbitEquiv L)` with
`Order.DiscreteSkeleton L`. -/
@[expose] noncomputable def finiteOrbitQuotientOrderIsoDiscreteSkeleton
    (L : Type*) [LinearOrder L] [SuccOrder L] :
    Quotient (finiteOrbitEquiv L) ≃o Order.DiscreteSkeleton L where
  toEquiv := Equiv.ofBijective (finiteOrbitToDiscreteSkeleton L)
    ⟨finiteOrbitToDiscreteSkeleton_injective L, finiteOrbitToDiscreteSkeleton_surjective L⟩
  map_rel_iff' := Iff.rfl

section QuotientLemmas

variable {L : Type*} [LinearOrder L] [SuccOrder L]

/-- Evaluating `finiteOrbitQuotientOrderIsoDiscreteSkeleton` on a quotient class. -/
@[simp, grind =] theorem finiteOrbitQuotientOrderIsoDiscreteSkeleton_apply_mk (x : L) :
    finiteOrbitQuotientOrderIsoDiscreteSkeleton L (Quotient.mk (finiteOrbitEquiv L) x) =
      Order.DiscreteSkeleton.mk x :=
  rfl

/-- Evaluating the inverse of `finiteOrbitQuotientOrderIsoDiscreteSkeleton` on a skeleton point. -/
@[simp, grind =] theorem finiteOrbitQuotientOrderIsoDiscreteSkeleton_symm_apply_mk (x : L) :
    (finiteOrbitQuotientOrderIsoDiscreteSkeleton L).symm (Order.DiscreteSkeleton.mk x) =
      Quotient.mk (finiteOrbitEquiv L) x := by
  apply (finiteOrbitQuotientOrderIsoDiscreteSkeleton L).injective
  simp

/-- Order comparison on `Quotient (finiteOrbitEquiv L)` in terms of representatives. -/
theorem finiteOrbitMk_le_mk_iff {x y : L} :
    Quotient.mk (finiteOrbitEquiv L) x ≤ Quotient.mk (finiteOrbitEquiv L) y ↔
      x ≤ y ∨ (finiteOrbitEquiv L).r x y := by
  change Order.DiscreteSkeleton.mk x ≤ Order.DiscreteSkeleton.mk y ↔ _
  rw [Order.DiscreteSkeleton.mk_le_mk_iff, finiteOrbitEquiv_iff_finiteIntervalRel]

/-- Strict order comparison on `Quotient (finiteOrbitEquiv L)` in terms of representatives. -/
theorem finiteOrbitMk_lt_mk_iff {x y : L} :
    Quotient.mk (finiteOrbitEquiv L) x < Quotient.mk (finiteOrbitEquiv L) y ↔
      x < y ∧ ¬ (finiteOrbitEquiv L).r x y := by
  change Order.DiscreteSkeleton.mk x < Order.DiscreteSkeleton.mk y ↔ _
  rw [Order.DiscreteSkeleton.mk_lt_mk_iff, finiteOrbitEquiv_iff_finiteIntervalRel]

/-- `Order.succ` fixes the orbital quotient class. -/
@[simp, grind =] theorem finiteOrbitMk_succ (x : L) :
    Quotient.mk (finiteOrbitEquiv L) (Order.succ x) = Quotient.mk (finiteOrbitEquiv L) x :=
  Quotient.sound ((finiteOrbitEquiv L).symm (finiteOrbitEquiv_succ x))

/-- `Order.pred` fixes the orbital quotient class. -/
@[simp, grind =] theorem finiteOrbitMk_pred [PredOrder L] (x : L) :
    Quotient.mk (finiteOrbitEquiv L) (Order.pred x) = Quotient.mk (finiteOrbitEquiv L) x :=
  Quotient.sound ((finiteOrbitEquiv L).symm (finiteOrbitEquiv_pred x))

end QuotientLemmas

/-- The quotient projection `L →o Quotient (finiteOrbitEquiv L)` as an order homomorphism. -/
@[expose] noncomputable def finiteOrbitMkHom
    (L : Type*) [LinearOrder L] [SuccOrder L] :
    L →o Quotient (finiteOrbitEquiv L) where
  toFun := Quotient.mk (finiteOrbitEquiv L)
  monotone' _ _ h := finiteOrbitMk_le_mk_iff.mpr (Or.inl h)

/-- Evaluating `finiteOrbitMkHom` at an element `x : L`. -/
@[simp, grind =] theorem finiteOrbitMkHom_apply
    {L : Type*} [LinearOrder L] [SuccOrder L] (x : L) :
    finiteOrbitMkHom L x = Quotient.mk (finiteOrbitEquiv L) x :=
  rfl

/-- Any order isomorphism induces an order isomorphism on finite-orbit quotients. -/
@[expose] noncomputable def finiteOrbitQuotientCongr {L₁ L₂ : Type*}
    [LinearOrder L₁] [SuccOrder L₁]
    [LinearOrder L₂] [SuccOrder L₂]
    (e : L₁ ≃o L₂) :
    Quotient (finiteOrbitEquiv L₁) ≃o Quotient (finiteOrbitEquiv L₂) :=
  ((finiteOrbitQuotientOrderIsoDiscreteSkeleton L₁).trans e.discreteSkeleton).trans
    (finiteOrbitQuotientOrderIsoDiscreteSkeleton L₂).symm

/-- Evaluating `finiteOrbitQuotientCongr e` on a quotient class. -/
@[simp, grind =] theorem finiteOrbitQuotientCongr_apply_mk {L₁ L₂ : Type*}
    [LinearOrder L₁] [SuccOrder L₁]
    [LinearOrder L₂] [SuccOrder L₂]
    (e : L₁ ≃o L₂) (x : L₁) :
    finiteOrbitQuotientCongr e (Quotient.mk (finiteOrbitEquiv L₁) x) =
      Quotient.mk (finiteOrbitEquiv L₂) (e x) := by
  simp [finiteOrbitQuotientCongr]

end FiniteOrbitEquiv

/-! ### Section 2: Complete Classification of Orbital Equivalence Classes -/

section OrbitClassification

/-- The orbital equivalence class `c : Quotient (finiteOrbitEquiv L)` as an ordered subtype of `L`.
-/
abbrev Orbit (L : Type*) [LinearOrder L] [SuccOrder L]
    (c : Quotient (finiteOrbitEquiv L)) : Type _ :=
  {x : L // Quotient.mk (finiteOrbitEquiv L) x = c}

section OrbitClassLemmas

variable {L : Type*} [LinearOrder L] [SuccOrder L]

private theorem orbitSet_eq_block (c : Quotient (finiteOrbitEquiv L)) :
    {x : L | Quotient.mk (finiteOrbitEquiv L) x = c} =
      (finiteOrbitQuotientOrderIsoDiscreteSkeleton L c).block := by
  ext x
  rw [Set.mem_ofPred_eq, Order.DiscreteSkeleton.mem_block_iff]
  constructor
  · intro hx
    rw [← hx]
    rfl
  · intro hx
    apply (finiteOrbitQuotientOrderIsoDiscreteSkeleton L).injective
    simpa using hx

private theorem isDBlock_orbitSet (c : Quotient (finiteOrbitEquiv L)) :
    PaperLib.Order.IsDBlock (Set.univ : Set L)
      {x : L | Quotient.mk (finiteOrbitEquiv L) x = c} := by
  rw [orbitSet_eq_block]
  exact (finiteOrbitQuotientOrderIsoDiscreteSkeleton L c).isDBlock_block

private theorem exists_isMin_orbit_iff_exists_isLeast (c : Quotient (finiteOrbitEquiv L)) :
    (∃ m : Orbit L c, IsMin m) ↔
      ∃ m : L, IsLeast {x : L | Quotient.mk (finiteOrbitEquiv L) x = c} m := by
  constructor
  · rintro ⟨⟨m, hm⟩, hmin⟩
    refine ⟨m, hm, fun x hx ↦ ?_⟩
    rcases le_total m x with h | h
    · exact h
    · exact hmin (b := ⟨x, hx⟩) h
  · rintro ⟨m, hm, hmle⟩
    exact ⟨⟨m, hm⟩, fun ⟨x, hx⟩ _ ↦ hmle hx⟩

private theorem exists_isMax_orbit_iff_exists_isGreatest (c : Quotient (finiteOrbitEquiv L)) :
    (∃ M : Orbit L c, IsMax M) ↔
      ∃ M : L, IsGreatest {x : L | Quotient.mk (finiteOrbitEquiv L) x = c} M := by
  constructor
  · rintro ⟨⟨M, hM⟩, hmax⟩
    refine ⟨M, hM, fun x hx ↦ ?_⟩
    rcases le_total x M with h | h
    · exact h
    · exact hmax (b := ⟨x, hx⟩) h
  · rintro ⟨M, hM, hMge⟩
    exact ⟨⟨M, hM⟩, fun ⟨x, hx⟩ _ ↦ hMge hx⟩

/-- Every orbital equivalence class is nonempty. -/
theorem orbit_nonempty (c : Quotient (finiteOrbitEquiv L)) : Nonempty (Orbit L c) :=
  Quotient.inductionOn c fun x ↦ ⟨⟨x, rfl⟩⟩

/-- An orbital equivalence class is order-isomorphic to `ℤ` iff it has neither a minimum nor a
maximum element. -/
theorem nonempty_orbit_orderIso_int_iff (c : Quotient (finiteOrbitEquiv L)) :
    Nonempty (Orbit L c ≃o ℤ) ↔
      (¬ ∃ m : Orbit L c, IsMin m) ∧ (¬ ∃ M : Orbit L c, IsMax M) := by
  rw [exists_isMin_orbit_iff_exists_isLeast, exists_isMax_orbit_iff_exists_isGreatest]
  exact (isDBlock_orbitSet c).nonempty_orderIso_int_iff

/-- An orbital equivalence class with neither a minimum nor a maximum is order-isomorphic to `ℤ`. -/
theorem orbit_orderIso_int_of_not_isMin_not_isMax (c : Quotient (finiteOrbitEquiv L))
    (hnomin : ¬ ∃ m : Orbit L c, IsMin m) (hnomax : ¬ ∃ M : Orbit L c, IsMax M) :
    Nonempty (Orbit L c ≃o ℤ) :=
  (nonempty_orbit_orderIso_int_iff c).mpr ⟨hnomin, hnomax⟩

/-- In a linear successor-predecessor order without endpoints, every orbit is order-isomorphic to
`ℤ`. -/
theorem orbit_orderIso_int_of_noEndpoints [PredOrder L] [NoMinOrder L] [NoMaxOrder L]
    (c : Quotient (finiteOrbitEquiv L)) :
    Nonempty (Orbit L c ≃o ℤ) := by
  refine orbit_orderIso_int_of_not_isMin_not_isMax c ?_ ?_
  · rintro ⟨⟨m, hm⟩, hmin⟩
    have hlt : Order.pred m < m := Order.pred_lt_of_not_isMin (not_isMin m)
    have hmem : Quotient.mk (finiteOrbitEquiv L) (Order.pred m) = c := by
      rw [finiteOrbitMk_pred, hm]
    exact hlt.not_ge (hmin (b := ⟨Order.pred m, hmem⟩) hlt.le)
  · rintro ⟨⟨M, hM⟩, hmax⟩
    have hlt : M < Order.succ M := Order.lt_succ_of_not_isMax (not_isMax M)
    have hmem : Quotient.mk (finiteOrbitEquiv L) (Order.succ M) = c := by
      rw [finiteOrbitMk_succ, hM]
    exact hlt.not_ge (hmax (b := ⟨Order.succ M, hmem⟩) hlt.le)

/-- An orbital equivalence class is order-isomorphic to `ℕ` iff it has a minimum element and no
maximum element. -/
theorem nonempty_orbit_orderIso_nat_iff (c : Quotient (finiteOrbitEquiv L)) :
    Nonempty (Orbit L c ≃o ℕ) ↔
      (∃ m : Orbit L c, IsMin m) ∧ (¬ ∃ M : Orbit L c, IsMax M) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨⟨e.symm 0, fun x _ ↦ ?_⟩, ?_⟩
    · rw [← e.map_rel_iff]
      simp
    · rintro ⟨M, hM⟩
      have hlt : e M < e M + 1 := Nat.lt_succ_self (e M)
      have hlt' : M < e.symm (e M + 1) := by
        rw [← e.lt_iff_lt, e.apply_symm_apply]
        exact hlt
      exact hlt'.not_ge (hM hlt'.le)
  · rintro ⟨hmin, hnomax⟩
    rw [exists_isMin_orbit_iff_exists_isLeast] at hmin
    rw [exists_isMax_orbit_iff_exists_isGreatest] at hnomax
    exact (isDBlock_orbitSet c).orderIso_nat_of_isLeast_not_isGreatest hmin hnomax

/-- An orbital equivalence class with a minimum and no maximum is order-isomorphic to `ℕ`. -/
theorem orbit_orderIso_nat_of_isMin_not_isMax (c : Quotient (finiteOrbitEquiv L))
    (hmin : ∃ m : Orbit L c, IsMin m) (hnomax : ¬ ∃ M : Orbit L c, IsMax M) :
    Nonempty (Orbit L c ≃o ℕ) :=
  (nonempty_orbit_orderIso_nat_iff c).mpr ⟨hmin, hnomax⟩

/-- An orbital equivalence class is order-isomorphic to `ℕᵒᵈ` iff it has no minimum element and has
a maximum element. -/
theorem nonempty_orbit_orderIso_natDual_iff (c : Quotient (finiteOrbitEquiv L)) :
    Nonempty (Orbit L c ≃o ℕᵒᵈ) ↔
      (¬ ∃ m : Orbit L c, IsMin m) ∧ (∃ M : Orbit L c, IsMax M) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨?_, ⟨e.symm (OrderDual.toDual 0), fun x _ ↦ ?_⟩⟩
    · rintro ⟨m, hm⟩
      have hlt : OrderDual.toDual (OrderDual.ofDual (e m) + 1) < e m :=
        OrderDual.toDual_lt_toDual.mpr (Nat.lt_succ_self _)
      have hlt' : e.symm (OrderDual.toDual (OrderDual.ofDual (e m) + 1)) < m := by
        rw [← e.lt_iff_lt, e.apply_symm_apply]
        exact hlt
      exact hlt'.not_ge (hm hlt'.le)
    · rw [← e.map_rel_iff, e.apply_symm_apply]
      change OrderDual.toDual (OrderDual.ofDual (e x)) ≤ OrderDual.toDual (0 : ℕ)
      exact OrderDual.toDual_le_toDual.mpr (Nat.zero_le (OrderDual.ofDual (e x)))
  · rintro ⟨hnomin, hmax⟩
    rw [exists_isMin_orbit_iff_exists_isLeast] at hnomin
    rw [exists_isMax_orbit_iff_exists_isGreatest] at hmax
    exact (isDBlock_orbitSet c).orderIso_natDual_of_not_isLeast_isGreatest hnomin hmax

/-- An orbital equivalence class with no minimum and a maximum is order-isomorphic to `ℕᵒᵈ`. -/
theorem orbit_orderIso_natDual_of_not_isMin_isMax (c : Quotient (finiteOrbitEquiv L))
    (hnomin : ¬ ∃ m : Orbit L c, IsMin m) (hmax : ∃ M : Orbit L c, IsMax M) :
    Nonempty (Orbit L c ≃o ℕᵒᵈ) :=
  (nonempty_orbit_orderIso_natDual_iff c).mpr ⟨hnomin, hmax⟩

/-- An orbital equivalence class is order-isomorphic to `Fin k` for some `0 < k` iff it has both a
minimum and a maximum element. -/
theorem nonempty_orbit_orderIso_fin_iff (c : Quotient (finiteOrbitEquiv L)) :
    (∃ k : ℕ, 0 < k ∧ Nonempty (Orbit L c ≃o Fin k)) ↔
      (∃ m : Orbit L c, IsMin m) ∧ (∃ M : Orbit L c, IsMax M) := by
  constructor
  · rintro ⟨k, hk, ⟨e⟩⟩
    refine ⟨⟨e.symm ⟨0, hk⟩, fun x _ ↦ ?_⟩,
      ⟨e.symm ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, fun x _ ↦ ?_⟩⟩
    · rw [← e.map_rel_iff, e.apply_symm_apply]
      exact Nat.zero_le (e x).1
    · rw [← e.map_rel_iff, e.apply_symm_apply]
      exact Nat.le_sub_one_of_lt (e x).isLt
  · rintro ⟨hmin, hmax⟩
    rw [exists_isMin_orbit_iff_exists_isLeast] at hmin
    rw [exists_isMax_orbit_iff_exists_isGreatest] at hmax
    have hfin : {x : L | Quotient.mk (finiteOrbitEquiv L) x = c}.Finite :=
      (isDBlock_orbitSet c).finite_of_isLeast_isGreatest hmin hmax
    obtain ⟨m, hm, _⟩ := hmin
    have hpos : 0 < hfin.toFinset.card :=
      Finset.card_pos.mpr ⟨m, hfin.mem_toFinset.mpr hm⟩
    exact ⟨hfin.toFinset.card, hpos, PaperLib.Order.nonempty_orderIso_fin_of_finite hfin⟩

/-- An orbital equivalence class with both a minimum and a maximum is order-isomorphic to `Fin k`
for some `0 < k`. -/
theorem orbit_orderIso_fin_of_isMin_isMax (c : Quotient (finiteOrbitEquiv L))
    (hmin : ∃ m : Orbit L c, IsMin m) (hmax : ∃ M : Orbit L c, IsMax M) :
    ∃ k : ℕ, 0 < k ∧ Nonempty (Orbit L c ≃o Fin k) :=
  (nonempty_orbit_orderIso_fin_iff c).mpr ⟨hmin, hmax⟩

/-- Complete four-way classification of every orbital equivalence class of a linear
successor-predecessor order: each orbit is order-isomorphic to `ℤ`, `ℕ`, `ℕᵒᵈ`, or `Fin k` for
some positive `k`. -/
theorem orbit_classification (c : Quotient (finiteOrbitEquiv L)) :
    Nonempty (Orbit L c ≃o ℤ) ∨
    Nonempty (Orbit L c ≃o ℕ) ∨
    Nonempty (Orbit L c ≃o ℕᵒᵈ) ∨
    ∃ k : ℕ, 0 < k ∧ Nonempty (Orbit L c ≃o Fin k) := by
  by_cases hmin : ∃ m : Orbit L c, IsMin m <;> by_cases hmax : ∃ M : Orbit L c, IsMax M
  · exact Or.inr (Or.inr (Or.inr (orbit_orderIso_fin_of_isMin_isMax c hmin hmax)))
  · exact Or.inr (Or.inl (orbit_orderIso_nat_of_isMin_not_isMax c hmin hmax))
  · exact Or.inr (Or.inr (Or.inl (orbit_orderIso_natDual_of_not_isMin_isMax c hmin hmax)))
  · exact Or.inl (orbit_orderIso_int_of_not_isMin_not_isMax c hmin hmax)

end OrbitClassLemmas

end OrbitClassification

/-! ### Section 3: Lexicographic Product Structure Theorem and Converse Recovery -/

section LexicographicDecomposition

section LexDecompImplicit

variable {L : Type*} [LinearOrder L] [SuccOrder L] [PredOrder L]

/-- Signed integer iteration `Order.succInt` fixes the orbital quotient class. -/
@[simp, grind =] theorem finiteOrbitMk_succInt [NoMinOrder L] [NoMaxOrder L] (k : ℤ) (x : L) :
    Quotient.mk (finiteOrbitEquiv L) (Order.succInt k x) = Quotient.mk (finiteOrbitEquiv L) x :=
  Quotient.sound ((finiteOrbitEquiv L).symm
    (finiteOrbitEquiv_iff_exists_succPowRel.mpr ⟨k, Order.succPowRel_succInt k x⟩))

/-- Constructive order isomorphism `L ≃o Quotient (finiteOrbitEquiv L) ×ₗ ℤ` induced by an
explicit section `s` of the orbital quotient map on an endless linear successor-predecessor
order. -/
@[expose] noncomputable def discreteNoEndpointsEquivLexWithIntOfSection
    [NoMinOrder L] [NoMaxOrder L]
    (s : Quotient (finiteOrbitEquiv L) → L)
    (hs : ∀ c, Quotient.mk (finiteOrbitEquiv L) (s c) = c) :
    L ≃o (Quotient (finiteOrbitEquiv L) ×ₗ ℤ) := by
  let invF : (Quotient (finiteOrbitEquiv L) ×ₗ ℤ) → L :=
    fun p ↦ Order.succInt (ofLex p).2 (s (ofLex p).1)
  have hstrict : StrictMono invF := by
    intro p₁ p₂ hp
    induction p₁ using Lex.rec with
    | h p₁ =>
      induction p₂ using Lex.rec with
      | h p₂ =>
        rcases p₁ with ⟨c₁, k₁⟩
        rcases p₂ with ⟨c₂, k₂⟩
        change Order.succInt k₁ (s c₁) < Order.succInt k₂ (s c₂)
        rcases Prod.Lex.toLex_lt_toLex.mp hp with hc | ⟨rfl, hk⟩
        · have hmk : Quotient.mk (finiteOrbitEquiv L) (Order.succInt k₁ (s c₁)) <
              Quotient.mk (finiteOrbitEquiv L) (Order.succInt k₂ (s c₂)) := by
            rw [finiteOrbitMk_succInt, finiteOrbitMk_succInt, hs c₁, hs c₂]
            exact hc
          exact (finiteOrbitMk_lt_mk_iff.mp hmk).1
        · exact (Order.succInt_lt_succInt_iff k₁ k₂ (s c₁)).mpr hk
  have hsurj : Function.Surjective invF := by
    intro x
    let c := Quotient.mk (finiteOrbitEquiv L) x
    have hrel : (finiteOrbitEquiv L).r (s c) x := Quotient.exact (hs c)
    obtain ⟨k, hk⟩ := finiteOrbitEquiv_iff_exists_succPowRel.mp hrel
    exact ⟨toLex (c, k), Order.succPowRel_iff_succInt.mp hk⟩
  exact OrderIso.symm
    { toEquiv := Equiv.ofBijective invF ⟨hstrict.injective, hsurj⟩
      map_rel_iff' := hstrict.le_iff_le }

/-- Inverse evaluation of `discreteNoEndpointsEquivLexWithIntOfSection`. -/
@[simp, grind =] theorem discreteNoEndpointsEquivLexWithIntOfSection_symm_apply
    [NoMinOrder L] [NoMaxOrder L]
    (s : Quotient (finiteOrbitEquiv L) → L)
    (hs : ∀ c, Quotient.mk (finiteOrbitEquiv L) (s c) = c)
    (c : Quotient (finiteOrbitEquiv L)) (k : ℤ) :
    (discreteNoEndpointsEquivLexWithIntOfSection s hs).symm (toLex (c, k)) =
      Order.succInt k (s c) :=
  rfl

/-- Forward evaluation of `discreteNoEndpointsEquivLexWithIntOfSection` on `Order.succInt k (s c)`.
-/
@[simp] theorem discreteNoEndpointsEquivLexWithIntOfSection_apply_succInt
    [NoMinOrder L] [NoMaxOrder L]
    (s : Quotient (finiteOrbitEquiv L) → L)
    (hs : ∀ c, Quotient.mk (finiteOrbitEquiv L) (s c) = c)
    (c : Quotient (finiteOrbitEquiv L)) (k : ℤ) :
    discreteNoEndpointsEquivLexWithIntOfSection s hs (Order.succInt k (s c)) =
      toLex (c, k) := by
  apply (discreteNoEndpointsEquivLexWithIntOfSection s hs).symm.injective
  simp

end LexDecompImplicit

/-- Every endless linear successor-predecessor order decomposes lexicographically as the product
of its orbital quotient with `ℤ`. -/
theorem discreteNoEndpoints_equiv_lexWithInt
    (L : Type*) [LinearOrder L] [SuccOrder L] [PredOrder L]
    [NoMinOrder L] [NoMaxOrder L] :
    Nonempty (L ≃o (Quotient (finiteOrbitEquiv L) ×ₗ ℤ)) :=
  ⟨discreteNoEndpointsEquivLexWithIntOfSection Quotient.out Quotient.out_eq⟩

/-- Canonical `SuccOrder` structure on `Q ×ₗ ℤ`, advancing the integer coordinate by `1`. -/
@[expose, instance_reducible] def prodLexIntSuccOrder (Q : Type*) [LinearOrder Q] :
    SuccOrder (Q ×ₗ ℤ) :=
  SuccOrder.ofSuccLeIff
    (fun p ↦ toLex ((ofLex p).1, (ofLex p).2 + 1))
    (fun {a b} ↦ Lex.rec (fun ⟨q₁, k₁⟩ ↦ Lex.rec (fun ⟨q₂, k₂⟩ ↦ by
      change toLex (q₁, k₁ + 1) ≤ toLex (q₂, k₂) ↔ toLex (q₁, k₁) < toLex (q₂, k₂)
      simp only [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex]
      exact ⟨fun h ↦ h.imp id fun ⟨he, _hk⟩ ↦ ⟨he, by omega⟩,
        fun h ↦ h.imp id fun ⟨he, _hk⟩ ↦ ⟨he, by omega⟩⟩) b) a)

/-- Canonical `PredOrder` structure on `Q ×ₗ ℤ`, decrementing the integer coordinate by `1`. -/
@[expose, instance_reducible] def prodLexIntPredOrder (Q : Type*) [LinearOrder Q] :
    PredOrder (Q ×ₗ ℤ) :=
  PredOrder.ofPredLeIff
    (fun p ↦ toLex ((ofLex p).1, (ofLex p).2 - 1))
    (fun {a b} ↦ Lex.rec (fun ⟨q₁, k₁⟩ ↦ Lex.rec (fun ⟨q₂, k₂⟩ ↦ by
      change toLex (q₂, k₂) ≤ toLex (q₁, k₁ - 1) ↔ toLex (q₂, k₂) < toLex (q₁, k₁)
      simp only [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex]
      exact ⟨fun h ↦ h.imp id fun ⟨he, _hk⟩ ↦ ⟨he, by omega⟩,
        fun h ↦ h.imp id fun ⟨he, _hk⟩ ↦ ⟨he, by omega⟩⟩) b) a)

/-- Scoped `SuccOrder` instance on `Q ×ₗ ℤ`. -/
scoped instance instSuccOrderProdLexInt (Q : Type*) [LinearOrder Q] : SuccOrder (Q ×ₗ ℤ) :=
  prodLexIntSuccOrder Q

/-- Scoped `PredOrder` instance on `Q ×ₗ ℤ`. -/
scoped instance instPredOrderProdLexInt (Q : Type*) [LinearOrder Q] : PredOrder (Q ×ₗ ℤ) :=
  prodLexIntPredOrder Q

/-- Explicit formula for `Order.succ` on `Q ×ₗ ℤ`. -/
@[simp, grind =] theorem prodLexInt_succ {Q : Type*} [LinearOrder Q] (q : Q) (k : ℤ) :
    Order.succ (toLex (q, k)) = toLex (q, k + 1) :=
  rfl

/-- Explicit formula for `Order.pred` on `Q ×ₗ ℤ`. -/
@[simp, grind =] theorem prodLexInt_pred {Q : Type*} [LinearOrder Q] (q : Q) (k : ℤ) :
    Order.pred (toLex (q, k)) = toLex (q, k - 1) :=
  rfl

/-- Explicit formula for iterated `Order.succ` on `Q ×ₗ ℤ`. -/
@[simp, grind =] theorem prodLexInt_succ_iterate {Q : Type*} [LinearOrder Q]
    (n : ℕ) (q : Q) (k : ℤ) :
    Order.succ^[n] (toLex (q, k)) = toLex (q, k + (n : ℤ)) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, prodLexInt_succ, ih]
    congr 1
    exact Prod.ext rfl (by omega)

/-- Explicit formula for iterated `Order.pred` on `Q ×ₗ ℤ`. -/
@[simp, grind =] theorem prodLexInt_pred_iterate {Q : Type*} [LinearOrder Q]
    (n : ℕ) (q : Q) (k : ℤ) :
    Order.pred^[n] (toLex (q, k)) = toLex (q, k - (n : ℤ)) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, prodLexInt_pred, ih]
    congr 1
    exact Prod.ext rfl (by omega)

/-- For any linear order `Q`, `Q ×ₗ ℤ` has no minimal or maximal elements. -/
theorem prodLexInt_noEndpoints (Q : Type*) [LinearOrder Q] :
    NoMinOrder (Q ×ₗ ℤ) ∧ NoMaxOrder (Q ×ₗ ℤ) :=
  ⟨inferInstance, inferInstance⟩

/-- In `Q ×ₗ ℤ`, two elements lie in the same finite orbit iff they share the same first
coordinate. -/
@[simp, grind =] theorem finiteOrbitEquiv_prodLexInt_iff {Q : Type*} [LinearOrder Q]
    (q₁ q₂ : Q) (k₁ k₂ : ℤ) :
    (finiteOrbitEquiv (Q ×ₗ ℤ)).r (toLex (q₁, k₁)) (toLex (q₂, k₂)) ↔ q₁ = q₂ := by
  rw [finiteOrbitEquiv_iff_finiteIntervalRel, Order.finiteIntervalRel_univ_prodLex_int_iff]

/-- Converse recovery theorem: for any linear order `Q`, the orbital quotient of `Q ×ₗ ℤ` is
canonically order-isomorphic to `Q`. -/
@[expose] noncomputable def finiteOrbitQuotientProdLexIntOrderIso
    (Q : Type*) [LinearOrder Q] :
    Quotient (finiteOrbitEquiv (Q ×ₗ ℤ)) ≃o Q :=
  (finiteOrbitQuotientOrderIsoDiscreteSkeleton (Q ×ₗ ℤ)).trans
    (Order.discreteSkeletonProdLexInt Q)

/-- Evaluating `finiteOrbitQuotientProdLexIntOrderIso Q` at a pair `(q, k)`. -/
@[simp, grind =] theorem finiteOrbitQuotientProdLexIntOrderIso_apply_mk
    {Q : Type*} [LinearOrder Q] (q : Q) (k : ℤ) :
    finiteOrbitQuotientProdLexIntOrderIso Q
        (Quotient.mk (finiteOrbitEquiv (Q ×ₗ ℤ)) (toLex (q, k))) = q :=
  rfl

/-- Evaluating the inverse of `finiteOrbitQuotientProdLexIntOrderIso Q` at `q`. -/
@[simp, grind =] theorem finiteOrbitQuotientProdLexIntOrderIso_symm_apply
    {Q : Type*} [LinearOrder Q] (q : Q) :
    (finiteOrbitQuotientProdLexIntOrderIso Q).symm q =
      Quotient.mk (finiteOrbitEquiv (Q ×ₗ ℤ)) (toLex (q, (0 : ℤ))) := by
  apply (finiteOrbitQuotientProdLexIntOrderIso Q).injective
  simp

/-- The order topology on `Q ×ₗ ℤ` is discrete. -/
theorem prodLexInt_orderTopology_discrete (Q : Type*) [LinearOrder Q] :
    @OrderTopology (Q ×ₗ ℤ) (Preorder.topology (Q ×ₗ ℤ)) _ ∧
    @DiscreteTopology (Q ×ₗ ℤ) (Preorder.topology (Q ×ₗ ℤ)) := by
  let _ : TopologicalSpace (Q ×ₗ ℤ) := Preorder.topology (Q ×ₗ ℤ)
  have _ : OrderTopology (Q ×ₗ ℤ) := ⟨rfl⟩
  exact ⟨⟨rfl⟩, DiscreteTopology.of_predOrder_succOrder⟩

end LexicographicDecomposition

/-! ### Section 4: Nonstandard Countable Models of Discrete Linear Orders -/

section NonstandardModels

/-- `ℚ ×ₗ ℤ` is countable. -/
theorem ratLexInt_countable : Countable (ℚ ×ₗ ℤ) :=
  Countable.of_equiv (ℚ × ℤ) (ofLex : (ℚ ×ₗ ℤ) ≃ ℚ × ℤ).symm

/-- `ℚ ×ₗ ℤ` is an endless countable discrete linear order with discrete order topology. -/
theorem ratLexInt_discreteEndlessModel :
    Countable (ℚ ×ₗ ℤ) ∧
    NoMinOrder (ℚ ×ₗ ℤ) ∧
    NoMaxOrder (ℚ ×ₗ ℤ) ∧
    @OrderTopology (ℚ ×ₗ ℤ) (Preorder.topology (ℚ ×ₗ ℤ)) _ ∧
    @DiscreteTopology (ℚ ×ₗ ℤ) (Preorder.topology (ℚ ×ₗ ℤ)) :=
  ⟨ratLexInt_countable, inferInstance, inferInstance,
    (prodLexInt_orderTopology_discrete ℚ).1, (prodLexInt_orderTopology_discrete ℚ).2⟩

/-- The orbital quotient of `ℚ ×ₗ ℤ` is canonically order-isomorphic to `ℚ`. -/
@[expose] noncomputable def ratLexIntQuotientOrderIsoRat :
    Quotient (finiteOrbitEquiv (ℚ ×ₗ ℤ)) ≃o ℚ :=
  finiteOrbitQuotientProdLexIntOrderIso ℚ

/-- The orbital quotient of `ℚ ×ₗ ℤ` is densely ordered. -/
theorem ratLexInt_quotient_denselyOrdered :
    DenselyOrdered (Quotient (finiteOrbitEquiv (ℚ ×ₗ ℤ))) := by
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨q, haq, hqb⟩ := exists_between (ratLexIntQuotientOrderIsoRat.lt_iff_lt.mpr hab)
  refine ⟨ratLexIntQuotientOrderIsoRat.symm q, ?_, ?_⟩
  · rw [← ratLexIntQuotientOrderIsoRat.lt_iff_lt, ratLexIntQuotientOrderIsoRat.apply_symm_apply]
    exact haq
  · rw [← ratLexIntQuotientOrderIsoRat.lt_iff_lt, ratLexIntQuotientOrderIsoRat.apply_symm_apply]
    exact hqb

/-- `ℤ` has a single finite orbit. -/
theorem subsingleton_finiteOrbitQuotient_int :
    Subsingleton (Quotient (finiteOrbitEquiv ℤ)) := by
  refine ⟨fun c₁ c₂ ↦ Quotient.inductionOn₂ c₁ c₂ fun a b ↦ Quotient.sound ?_⟩
  refine finiteOrbitEquiv_iff_exists_succ_iterate.mpr ?_
  have hiter : ∀ (n : ℕ) (x : ℤ), Order.succ^[n] x = x + (n : ℤ) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, Order.succ_eq_add_one]
      omega
  rcases le_total a b with hab | hba
  · exact ⟨(b - a).toNat, Or.inl (by rw [hiter]; omega)⟩
  · exact ⟨(a - b).toNat, Or.inr (by rw [hiter]; omega)⟩

/-- `ℚ ×ₗ ℤ` is not order-isomorphic to `ℤ`: it is a genuine nonstandard countable model of the
theory of endless discrete linear orders. -/
theorem isEmpty_ratLexInt_orderIso_int : IsEmpty ((ℚ ×ₗ ℤ) ≃o ℤ) := by
  refine ⟨fun e ↦ ?_⟩
  let eQ : ℚ ≃o Quotient (finiteOrbitEquiv ℤ) :=
    ratLexIntQuotientOrderIsoRat.symm.trans (finiteOrbitQuotientCongr e)
  have h01 : (0 : ℚ) = 1 :=
    eQ.injective (subsingleton_finiteOrbitQuotient_int.elim (eQ 0) (eQ 1))
  exact zero_ne_one h01

/-- `ℕ ⊕ₗ (ℚ ×ₗ ℤ)` is countable. -/
theorem natSumRatLexInt_countable : Countable (ℕ ⊕ₗ (ℚ ×ₗ ℤ)) := by
  have _ : Countable (ℚ ×ₗ ℤ) := ratLexInt_countable
  exact Countable.of_equiv (ℕ ⊕ (ℚ ×ₗ ℤ)) (ofLex : (ℕ ⊕ₗ (ℚ ×ₗ ℤ)) ≃ ℕ ⊕ (ℚ ×ₗ ℤ)).symm

/-- Canonical `OrderBot` structure on `ℕ ⊕ₗ (ℚ ×ₗ ℤ)` with bottom element `toLex (Sum.inl 0)`. -/
@[expose, instance_reducible] def natSumRatLexIntOrderBot : OrderBot (ℕ ⊕ₗ (ℚ ×ₗ ℤ)) where
  bot := toLex (Sum.inl (0 : ℕ))
  bot_le x := by
    rcases x with n | p
    · exact Sum.Lex.inl_le_inl_iff.mpr (Nat.zero_le n)
    · exact Sum.Lex.inl_le_inr 0 p

/-- `ℕ ⊕ₗ (ℚ ×ₗ ℤ)` is a countable discrete linear order with a bottom element, no maximum, and
discrete order topology. -/
theorem natSumRatLexInt_peanoLikeModel :
    Countable (ℕ ⊕ₗ (ℚ ×ₗ ℤ)) ∧
    Nonempty (OrderBot (ℕ ⊕ₗ (ℚ ×ₗ ℤ))) ∧
    NoMaxOrder (ℕ ⊕ₗ (ℚ ×ₗ ℤ)) ∧
    @OrderTopology (ℕ ⊕ₗ (ℚ ×ₗ ℤ)) (Preorder.topology (ℕ ⊕ₗ (ℚ ×ₗ ℤ))) _ ∧
    @DiscreteTopology (ℕ ⊕ₗ (ℚ ×ₗ ℤ)) (Preorder.topology (ℕ ⊕ₗ (ℚ ×ₗ ℤ))) := by
  let _ : TopologicalSpace (ℕ ⊕ₗ (ℚ ×ₗ ℤ)) := Preorder.topology (ℕ ⊕ₗ (ℚ ×ₗ ℤ))
  have _ : OrderTopology (ℕ ⊕ₗ (ℚ ×ₗ ℤ)) := ⟨rfl⟩
  have hnomax : NoMaxOrder (ℕ ⊕ₗ (ℚ ×ₗ ℤ)) :=
    ⟨fun x ↦ by
      rcases x with n | p
      · exact ⟨toLex (Sum.inl (n + 1)), Sum.Lex.inl_lt_inl_iff.mpr (Nat.lt_succ_self n)⟩
      · obtain ⟨p', hp'⟩ := exists_gt p
        exact ⟨toLex (Sum.inr p'), Sum.Lex.inr_lt_inr_iff.mpr hp'⟩⟩
  exact ⟨natSumRatLexInt_countable, ⟨natSumRatLexIntOrderBot⟩, hnomax, ⟨rfl⟩,
    DiscreteTopology.of_predOrder_succOrder⟩

private theorem sumLex_succ_iterate_inl {α β : Type*} [Preorder α] [Preorder β]
    [SuccOrder α] [SuccOrder β] [NoMaxOrder α] (k : ℕ) (a : α) :
    Order.succ^[k] (toLex (Sum.inl a : α ⊕ β)) = toLex (Sum.inl (Order.succ^[k] a)) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Sum.Lex.succ_inl, ih, Function.iterate_succ_apply]

private theorem sumLex_succ_iterate_inr {α β : Type*} [Preorder α] [Preorder β]
    [SuccOrder α] [SuccOrder β] [NoMaxOrder α] (k : ℕ) (b : β) :
    Order.succ^[k] (toLex (Sum.inr b : α ⊕ β)) = toLex (Sum.inr (Order.succ^[k] b)) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Sum.Lex.succ_inr, ih, Function.iterate_succ_apply]

private theorem nat_succ_iterate_eq_add (k a : ℕ) : Order.succ^[k] a = a + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Order.succ_eq_add_one]
    omega

/-- All elements of the initial `ℕ`-summand of `ℕ ⊕ₗ (ℚ ×ₗ ℤ)` lie in a single finite orbit. -/
theorem finiteOrbitEquiv_natSumRatLexInt_inl_inl (m n : ℕ) :
    (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ))).r
      (toLex (Sum.inl m)) (toLex (Sum.inl n)) := by
  refine finiteOrbitEquiv_iff_exists_succ_iterate.mpr ?_
  rcases le_total m n with hmn | hnm
  · refine ⟨n - m, Or.inl ?_⟩
    rw [sumLex_succ_iterate_inl, nat_succ_iterate_eq_add]
    congr 2
    omega
  · refine ⟨m - n, Or.inr ?_⟩
    rw [sumLex_succ_iterate_inl, nat_succ_iterate_eq_add]
    congr 2
    omega

/-- No element of the initial `ℕ`-summand lies in the same finite orbit as any element of
`ℚ ×ₗ ℤ`. -/
theorem not_finiteOrbitEquiv_natSumRatLexInt_inl_inr (n : ℕ) (p : ℚ ×ₗ ℤ) :
    ¬ (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ))).r
      (toLex (Sum.inl n)) (toLex (Sum.inr p)) := by
  rw [finiteOrbitEquiv_iff_exists_succ_iterate]
  rintro ⟨k, hk | hk⟩
  · rw [sumLex_succ_iterate_inl] at hk
    exact Sum.inl_ne_inr (congrArg ofLex hk).symm
  · rw [sumLex_succ_iterate_inr] at hk
    exact Sum.inl_ne_inr (congrArg ofLex hk)

/-- Two elements in the `ℚ ×ₗ ℤ` summand of `ℕ ⊕ₗ (ℚ ×ₗ ℤ)` lie in the same finite orbit iff they
have the same rational index. -/
@[simp, grind =] theorem finiteOrbitEquiv_natSumRatLexInt_inr_inr_iff
    (q₁ q₂ : ℚ) (k₁ k₂ : ℤ) :
    (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ))).r
      (toLex (Sum.inr (toLex (q₁, k₁))))
      (toLex (Sum.inr (toLex (q₂, k₂)))) ↔ q₁ = q₂ := by
  rw [finiteOrbitEquiv_iff_exists_succ_iterate]
  constructor
  · rintro ⟨n, hn | hn⟩
    · rw [sumLex_succ_iterate_inr, prodLexInt_succ_iterate] at hn
      have hp : toLex (q₂, k₂) = toLex (q₁, k₁ + (n : ℤ)) :=
        Sum.inr.inj (congrArg ofLex hn)
      exact (congrArg (fun p ↦ (ofLex p).1) hp).symm
    · rw [sumLex_succ_iterate_inr, prodLexInt_succ_iterate] at hn
      have hp : toLex (q₁, k₁) = toLex (q₂, k₂ + (n : ℤ)) :=
        Sum.inr.inj (congrArg ofLex hn)
      exact congrArg (fun p ↦ (ofLex p).1) hp
  · rintro rfl
    rcases le_total k₁ k₂ with hle | hle
    · refine ⟨(k₂ - k₁).toNat, Or.inl ?_⟩
      rw [sumLex_succ_iterate_inr, prodLexInt_succ_iterate]
      congr 2
      exact congrArg toLex (Prod.ext rfl (by omega))
    · refine ⟨(k₁ - k₂).toNat, Or.inr ?_⟩
      rw [sumLex_succ_iterate_inr, prodLexInt_succ_iterate]
      congr 2
      exact congrArg toLex (Prod.ext rfl (by omega))

/-- The orbital quotient of `ℕ ⊕ₗ (ℚ ×ₗ ℤ)` is canonically order-isomorphic to `WithBot ℚ`: a
bottom point representing the initial `ℕ`-block followed by densely ordered `ℚ`-indexed copies of
`ℤ`. -/
@[expose] noncomputable def natSumRatLexIntQuotientOrderIsoWithBotRat :
    Quotient (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ))) ≃o WithBot ℚ where
  toFun := Quotient.lift
    (fun x ↦ match ofLex x with
      | Sum.inl _ => (⊥ : WithBot ℚ)
      | Sum.inr p => ((ofLex p).1 : WithBot ℚ))
    (fun x y hxy ↦ by
      rcases x with m | p <;> rcases y with n | q
      · rfl
      · exact (not_finiteOrbitEquiv_natSumRatLexInt_inl_inr m q hxy).elim
      · exact (not_finiteOrbitEquiv_natSumRatLexInt_inl_inr n p
          ((finiteOrbitEquiv _).symm hxy)).elim
      · induction p using Lex.rec with
        | h p =>
          induction q using Lex.rec with
          | h q =>
            rcases p with ⟨q₁, k₁⟩
            rcases q with ⟨q₂, k₂⟩
            have hq : q₁ = q₂ :=
              (finiteOrbitEquiv_natSumRatLexInt_inr_inr_iff q₁ q₂ k₁ k₂).mp hxy
            subst hq
            rfl)
  invFun := fun b ↦ match b with
    | ⊥ => Quotient.mk (finiteOrbitEquiv _) (toLex (Sum.inl (0 : ℕ)))
    | (q : ℚ) => Quotient.mk (finiteOrbitEquiv _) (toLex (Sum.inr (toLex (q, (0 : ℤ)))))
  left_inv := fun c ↦ Quotient.inductionOn c fun x ↦ by
    rcases x with n | p
    · exact Quotient.sound (finiteOrbitEquiv_natSumRatLexInt_inl_inl 0 n)
    · induction p using Lex.rec with
      | h p =>
        rcases p with ⟨q, k⟩
        exact Quotient.sound ((finiteOrbitEquiv_natSumRatLexInt_inr_inr_iff q q 0 k).mpr rfl)
  right_inv := fun b ↦ by cases b <;> rfl
  map_rel_iff' := fun {c₁ c₂} ↦ Quotient.inductionOn₂ c₁ c₂ fun x y ↦ by
    rcases x with m | p <;> rcases y with n | q
    · change (⊥ : WithBot ℚ) ≤ ⊥ ↔
        Quotient.mk (finiteOrbitEquiv _) (toLex (Sum.inl m)) ≤
          Quotient.mk (finiteOrbitEquiv _) (toLex (Sum.inl n))
      rw [finiteOrbitMk_le_mk_iff]
      exact iff_of_true bot_le (Or.inr (finiteOrbitEquiv_natSumRatLexInt_inl_inl m n))
    · change (⊥ : WithBot ℚ) ≤ ((ofLex q).1 : WithBot ℚ) ↔
        Quotient.mk (finiteOrbitEquiv _) (toLex (Sum.inl m)) ≤
          Quotient.mk (finiteOrbitEquiv _) (toLex (Sum.inr q))
      rw [finiteOrbitMk_le_mk_iff]
      exact iff_of_true bot_le (Or.inl (Sum.Lex.inl_le_inr m q))
    · change ((ofLex p).1 : WithBot ℚ) ≤ ⊥ ↔
        Quotient.mk (finiteOrbitEquiv _) (toLex (Sum.inr p)) ≤
          Quotient.mk (finiteOrbitEquiv _) (toLex (Sum.inl n))
      rw [finiteOrbitMk_le_mk_iff]
      constructor
      · intro h
        exact (WithBot.not_coe_le_bot _ h).elim
      · rintro (hle | hrel)
        · exact (Sum.Lex.not_inr_le_inl hle).elim
        · exact (not_finiteOrbitEquiv_natSumRatLexInt_inl_inr n p
            ((finiteOrbitEquiv _).symm hrel)).elim
    · induction p using Lex.rec with
      | h p =>
        induction q using Lex.rec with
        | h q =>
          rcases p with ⟨q₁, k₁⟩
          rcases q with ⟨q₂, k₂⟩
          change (q₁ : WithBot ℚ) ≤ (q₂ : WithBot ℚ) ↔
            Quotient.mk (finiteOrbitEquiv _) (toLex (Sum.inr (toLex (q₁, k₁)))) ≤
              Quotient.mk (finiteOrbitEquiv _) (toLex (Sum.inr (toLex (q₂, k₂))))
          rw [WithBot.coe_le_coe, finiteOrbitMk_le_mk_iff,
            finiteOrbitEquiv_natSumRatLexInt_inr_inr_iff, Sum.Lex.inr_le_inr_iff,
            Prod.Lex.toLex_le_toLex]
          constructor
          · intro hle
            rcases hle.eq_or_lt with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl (Or.inl hlt)
          · rintro ((hlt | ⟨rfl, _⟩) | rfl)
            · exact hlt.le
            · exact le_rfl
            · exact le_rfl

/-- The initial orbital class of `ℕ ⊕ₗ (ℚ ×ₗ ℤ)` is order-isomorphic to `ℕ`. -/
theorem natSumRatLexInt_initialOrbit_orderIso_nat :
    Nonempty (Orbit (ℕ ⊕ₗ (ℚ ×ₗ ℤ))
      (Quotient.mk (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ))) (toLex (Sum.inl (0 : ℕ)))) ≃o ℕ) := by
  refine orbit_orderIso_nat_of_isMin_not_isMax _ ?_ ?_
  · refine ⟨⟨toLex (Sum.inl (0 : ℕ)), rfl⟩, fun ⟨x, hx⟩ _ ↦ ?_⟩
    rcases x with n | p
    · exact Sum.Lex.inl_le_inl_iff.mpr (Nat.zero_le n)
    · exact Sum.Lex.inl_le_inr 0 p
  · rintro ⟨⟨x, hx⟩, hmax⟩
    rcases x with n | p
    · have hmem : Quotient.mk (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ))) (toLex (Sum.inl (n + 1))) =
          Quotient.mk (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ))) (toLex (Sum.inl (0 : ℕ))) :=
        Quotient.sound (finiteOrbitEquiv_natSumRatLexInt_inl_inl (n + 1) 0)
      have hlt : (⟨toLex (Sum.inl n), hx⟩ : Orbit _ _) < ⟨toLex (Sum.inl (n + 1)), hmem⟩ :=
        Sum.Lex.inl_lt_inl_iff.mpr (Nat.lt_succ_self n)
      exact hlt.not_ge (hmax hlt.le)
    · exact not_finiteOrbitEquiv_natSumRatLexInt_inl_inr 0 p
        ((finiteOrbitEquiv _).symm (Quotient.exact hx))

/-- Every non-initial orbital class of `ℕ ⊕ₗ (ℚ ×ₗ ℤ)` is order-isomorphic to `ℤ`. -/
theorem natSumRatLexInt_upperOrbit_orderIso_int (q : ℚ) :
    Nonempty (Orbit (ℕ ⊕ₗ (ℚ ×ₗ ℤ))
      (Quotient.mk (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ)))
        (toLex (Sum.inr (toLex (q, (0 : ℤ)))))) ≃o ℤ) := by
  refine orbit_orderIso_int_of_not_isMin_not_isMax _ ?_ ?_
  · rintro ⟨⟨x, hx⟩, hmin⟩
    rcases x with n | p
    · exact not_finiteOrbitEquiv_natSumRatLexInt_inl_inr n (toLex (q, 0)) (Quotient.exact hx)
    · induction p using Lex.rec with
      | h p =>
        rcases p with ⟨q', k⟩
        have hq : q' = q :=
          (finiteOrbitEquiv_natSumRatLexInt_inr_inr_iff q' q k 0).mp (Quotient.exact hx)
        subst hq
        have hmem : Quotient.mk (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ)))
            (toLex (Sum.inr (toLex (q', k - 1)))) =
            Quotient.mk (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ)))
              (toLex (Sum.inr (toLex (q', (0 : ℤ))))) :=
          Quotient.sound ((finiteOrbitEquiv_natSumRatLexInt_inr_inr_iff q' q' (k - 1) 0).mpr rfl)
        have hlt : (⟨toLex (Sum.inr (toLex (q', k - 1))), hmem⟩ : Orbit _ _) <
            ⟨toLex (Sum.inr (toLex (q', k))), hx⟩ :=
          Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by omega⟩))
        exact hlt.not_ge (hmin hlt.le)
  · rintro ⟨⟨x, hx⟩, hmax⟩
    rcases x with n | p
    · exact not_finiteOrbitEquiv_natSumRatLexInt_inl_inr n (toLex (q, 0)) (Quotient.exact hx)
    · induction p using Lex.rec with
      | h p =>
        rcases p with ⟨q', k⟩
        have hq : q' = q :=
          (finiteOrbitEquiv_natSumRatLexInt_inr_inr_iff q' q k 0).mp (Quotient.exact hx)
        subst hq
        have hmem : Quotient.mk (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ)))
            (toLex (Sum.inr (toLex (q', k + 1)))) =
            Quotient.mk (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ)))
              (toLex (Sum.inr (toLex (q', (0 : ℤ))))) :=
          Quotient.sound ((finiteOrbitEquiv_natSumRatLexInt_inr_inr_iff q' q' (k + 1) 0).mpr rfl)
        have hlt : (⟨toLex (Sum.inr (toLex (q', k))), hx⟩ : Orbit _ _) <
            ⟨toLex (Sum.inr (toLex (q', k + 1))), hmem⟩ :=
          Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by omega⟩))
        exact hlt.not_ge (hmax hlt.le)

/-- `ℕ` has a single finite orbit. -/
theorem subsingleton_finiteOrbitQuotient_nat :
    Subsingleton (Quotient (finiteOrbitEquiv ℕ)) := by
  refine ⟨fun c₁ c₂ ↦ Quotient.inductionOn₂ c₁ c₂ fun a b ↦ Quotient.sound ?_⟩
  refine finiteOrbitEquiv_iff_exists_succ_iterate.mpr ?_
  rcases le_total a b with hab | hba
  · exact ⟨b - a, Or.inl (by rw [nat_succ_iterate_eq_add]; omega)⟩
  · exact ⟨a - b, Or.inr (by rw [nat_succ_iterate_eq_add]; omega)⟩

/-- `ℕ ⊕ₗ (ℚ ×ₗ ℤ)` is not order-isomorphic to `ℕ`. -/
theorem isEmpty_natSumRatLexInt_orderIso_nat : IsEmpty ((ℕ ⊕ₗ (ℚ ×ₗ ℤ)) ≃o ℕ) := by
  refine ⟨fun e ↦ ?_⟩
  let eQ : WithBot ℚ ≃o Quotient (finiteOrbitEquiv ℕ) :=
    natSumRatLexIntQuotientOrderIsoWithBotRat.symm.trans (finiteOrbitQuotientCongr e)
  have hbot : (⊥ : WithBot ℚ) = (0 : ℚ) :=
    eQ.injective (subsingleton_finiteOrbitQuotient_nat.elim (eQ ⊥) (eQ (0 : ℚ)))
  exact WithBot.bot_ne_coe hbot

end NonstandardModels

/-! ### Section 5: Orbital Induction, Galois Connection Compatibility, and Witnesses -/

section OrbitInductionAndGalois

section OrbitInduction

variable {L : Type*} [LinearOrder L] [SuccOrder L] [PredOrder L]

omit [PredOrder L] in
private theorem succPowRel_prefix_of_succPowRel_nat {x y : L} {m j : ℕ}
    (hm : Order.SuccPowRel (m : ℤ) x y) (hjm : j ≤ m) :
    Order.SuccPowRel (j : ℤ) x (Order.succ^[j] x) := by
  induction m generalizing y with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjm
    subst hj0
    exact (Order.succPowRel_zero x x).mpr rfl
  | succ m ihm =>
    rcases hjm.eq_or_lt with rfl | hjlt
    · rwa [← eq_succ_iterate_of_succPowRel_nat hm]
    · rw [Order.succPowRel_natCast_succ] at hm
      obtain ⟨z, hxz, _⟩ := hm
      exact ihm hxz (Nat.lt_succ_iff.mp hjlt)

/-- Orbital induction principle: any property holding at `x` and preserved by both `Order.succ`
and `Order.pred` holds at every element of the finite orbit of `x`. -/
theorem finiteOrbit_induction {P : L → Prop} {x y : L}
    (hxy : (finiteOrbitEquiv L).r x y) (hx : P x)
    (hsucc : ∀ a, P a → P (Order.succ a))
    (hpred : ∀ a, P a → P (Order.pred a)) :
    P y := by
  obtain ⟨m, hm⟩ := finiteOrbitEquiv_iff_exists_succPowRel.mp hxy
  rcases le_or_gt 0 m with hnonneg | hneg
  · lift m to ℕ using hnonneg
    rw [eq_succ_iterate_of_succPowRel_nat hm]
    clear hm
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hsucc _ ih
  · have hpos : 0 ≤ -m := by omega
    have hnegm : Order.SuccPowRel (-m) y x := (Order.succPowRel_neg_iff m x y).mpr hm
    lift -m to ℕ using hpos with k hk
    rw [eq_pred_iterate_of_succPowRel_nat hnegm]
    clear hk hnegm hm
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hpred _ ih

omit [PredOrder L] in
/-- Bounded interval induction along `Order.succ` between `x ≤ y` in the same finite orbit. -/
theorem finiteOrbit_le_induction {P : L → Prop} {x y : L}
    (hxy : x ≤ y) (horb : (finiteOrbitEquiv L).r x y)
    (hx : P x) (hstep : ∀ a, x ≤ a → a < y → P a → P (Order.succ a)) :
    P y := by
  obtain ⟨m, hm⟩ := finiteOrbitEquiv_iff_exists_succPowRel.mp horb
  have hm0 : 0 ≤ m := by
    by_contra hneg
    push Not at hneg
    have hlt : y < x :=
      Order.succPowRel_lt_of_pos (by omega) ((Order.succPowRel_neg_iff m x y).mpr hm)
    exact hxy.not_gt hlt
  lift m to ℕ using hm0
  suffices hforall : ∀ k ≤ m, P (Order.succ^[k] x) by
    rw [eq_succ_iterate_of_succPowRel_nat hm]; exact hforall m le_rfl
  intro k hkm
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hprev := ih (Nat.le_of_succ_le hkm)
    have hkrel := succPowRel_prefix_of_succPowRel_nat hm (Nat.le_of_succ_le hkm)
    have hlt : Order.succ^[k] x < y := by
      rw [Order.succPowRel_lt_iff hkrel hm]; exact Int.ofNat_lt.mpr hkm
    exact hstep (Order.succ^[k] x) (le_succ_iterate_self k x) hlt hprev

omit [PredOrder L] in
/-- Bounded interval induction proving `P z` for every `z ∈ Set.Icc x y` whenever `x` and `y` lie
in the same finite orbit. -/
theorem finiteOrbit_Icc_induction {P : L → Prop} {x y z : L}
    (horb : (finiteOrbitEquiv L).r x y) (hz : z ∈ Set.Icc x y)
    (hx : P x) (hstep : ∀ a, x ≤ a → a < y → P a → P (Order.succ a)) :
    P z :=
  finiteOrbit_le_induction hz.1
    ((ordConnected_finiteOrbitClass x).out ((finiteOrbitEquiv L).refl x) horb hz)
    hx (fun a hxa haz ha ↦ hstep a hxa (lt_of_lt_of_le haz hz.2) ha)

end OrbitInduction

/-- `Order.pred` and `Order.succ` form a Galois connection on every linear successor-predecessor
order. -/
theorem gc_pred_succ_linear (L : Type*) [LinearOrder L] [SuccOrder L] [PredOrder L] :
    GaloisConnection (Order.pred : L → L) Order.succ :=
  Order.gc_pred_succ

section GaloisLemmas

variable {L : Type*} [LinearOrder L] [SuccOrder L] [PredOrder L]

/-- Adjunction equivalence `Order.pred x ≤ y ↔ x ≤ Order.succ y`. -/
theorem pred_le_iff_le_succ {x y : L} : Order.pred x ≤ y ↔ x ≤ Order.succ y :=
  Order.gc_pred_succ x y

omit [PredOrder L] in
/-- `Order.succ` preserves binary suprema (`max`). -/
theorem succ_max_eq (a b : L) :
    Order.succ (max a b) = max (Order.succ a) (Order.succ b) :=
  Order.succ_max a b

omit [SuccOrder L] in
/-- `Order.pred` preserves binary infima (`min`). -/
theorem pred_min_eq (a b : L) :
    Order.pred (min a b) = min (Order.pred a) (Order.pred b) :=
  Order.pred_min a b

/-- Away from maximal elements, `Order.pred` is a left inverse to `Order.succ`. -/
theorem pred_succ_eq_of_not_isMax {x : L} (hx : ¬ IsMax x) : Order.pred (Order.succ x) = x :=
  Order.pred_succ_of_not_isMax hx

/-- Away from minimal elements, `Order.succ` is a left inverse to `Order.pred`. -/
theorem succ_pred_eq_of_not_isMin {x : L} (hx : ¬ IsMin x) : Order.succ (Order.pred x) = x :=
  Order.succ_pred_of_not_isMin hx

/-- In a linear successor-predecessor order with no maximal element, `Order.pred (Order.succ x) =
x`. -/
theorem pred_succ_eq [NoMaxOrder L] (x : L) : Order.pred (Order.succ x) = x :=
  Order.pred_succ x

/-- In a linear successor-predecessor order with no minimal element, `Order.succ (Order.pred x) =
x`. -/
theorem succ_pred_eq [NoMinOrder L] (x : L) : Order.succ (Order.pred x) = x :=
  Order.succ_pred x

end GaloisLemmas

/-- Positive witness: `ℤ` consists of a single orbit isomorphic to `ℤ`. -/
private theorem witness_int_singleOrbit :
    Subsingleton (Quotient (finiteOrbitEquiv ℤ)) ∧
    Nonempty (Orbit ℤ (Quotient.mk (finiteOrbitEquiv ℤ) (0 : ℤ)) ≃o ℤ) :=
  ⟨subsingleton_finiteOrbitQuotient_int, orbit_orderIso_int_of_noEndpoints _⟩

/-- Positive and negative witness: `Fin 2 ×ₗ ℤ` has quotient `≃o Fin 2`, and the two basepoints
`toLex (0, 0)` and `toLex (1, 0)` lie in distinct finite orbits. -/
private theorem witness_finTwoLexInt_twoOrbits :
    Nonempty (Quotient (finiteOrbitEquiv (Fin 2 ×ₗ ℤ)) ≃o Fin 2) ∧
    ¬ (finiteOrbitEquiv (Fin 2 ×ₗ ℤ)).r
      (toLex ((0 : Fin 2), (0 : ℤ))) (toLex ((1 : Fin 2), (0 : ℤ))) := by
  refine ⟨⟨finiteOrbitQuotientProdLexIntOrderIso (Fin 2)⟩, ?_⟩
  rw [finiteOrbitEquiv_prodLexInt_iff]
  decide

/-- Positive witness: `ℕ ⊕ₗ (ℚ ×ₗ ℤ)` simultaneously realizes both an `ℕ`-type initial orbit and
`ℤ`-type upper orbits. -/
private theorem witness_natSumRatLexInt_mixedOrbits :
    Nonempty (Orbit (ℕ ⊕ₗ (ℚ ×ₗ ℤ))
      (Quotient.mk (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ))) (toLex (Sum.inl (0 : ℕ)))) ≃o ℕ) ∧
    Nonempty (Orbit (ℕ ⊕ₗ (ℚ ×ₗ ℤ))
      (Quotient.mk (finiteOrbitEquiv (ℕ ⊕ₗ (ℚ ×ₗ ℤ)))
        (toLex (Sum.inr (toLex ((0 : ℚ), (0 : ℤ)))))) ≃o ℤ) :=
  ⟨natSumRatLexInt_initialOrbit_orderIso_nat, natSumRatLexInt_upperOrbit_orderIso_int 0⟩

/-- Positive witness: `ℕᵒᵈ` realizes the `ℕᵒᵈ`-type orbital class. -/
private theorem witness_natDual_orbit :
    Nonempty (Orbit ℕᵒᵈ
      (Quotient.mk (finiteOrbitEquiv ℕᵒᵈ) (OrderDual.toDual (0 : ℕ))) ≃o ℕᵒᵈ) := by
  refine orbit_orderIso_natDual_of_not_isMin_isMax _ ?_ ?_
  · rintro ⟨⟨x, hx⟩, hmin⟩
    let y : ℕᵒᵈ := OrderDual.toDual (OrderDual.ofDual x + 1)
    have hlt : y < x := OrderDual.toDual_lt_toDual.mpr (Nat.lt_succ_self _)
    have hrel : (finiteOrbitEquiv ℕᵒᵈ).r x y :=
      finiteOrbitEquiv_iff_exists_succ_iterate.mpr ⟨1, Or.inr (Nat.pred_succ _).symm⟩
    have hmem : Quotient.mk (finiteOrbitEquiv ℕᵒᵈ) y =
        Quotient.mk (finiteOrbitEquiv ℕᵒᵈ) (OrderDual.toDual (0 : ℕ)) :=
      hx ▸ Quotient.sound ((finiteOrbitEquiv ℕᵒᵈ).symm hrel)
    exact hlt.not_ge (hmin (b := ⟨y, hmem⟩) hlt.le)
  · exact ⟨⟨OrderDual.toDual (0 : ℕ), rfl⟩,
      fun ⟨x, _⟩ _ ↦ OrderDual.toDual_le_toDual.mpr (Nat.zero_le _)⟩

/-- Positive witness: `Fin 3` realizes the finite orbital class of cardinality `3`. -/
private theorem witness_finite_orbit :
    ∃ (α : Type) (_ : LinearOrder α) (_ : SuccOrder α) (_ : PredOrder α)
      (c : Quotient (finiteOrbitEquiv α)),
      Nonempty (Orbit α c ≃o Fin 3) := by
  let _ : SuccOrder (Fin 3) :=
    { succ := fun i ↦ if h : i.1 + 1 < 3 then ⟨i.1 + 1, h⟩ else i
      le_succ := fun ⟨a, ha⟩ ↦ by by_cases h : a + 1 < 3 <;> simp [h, Fin.le_def]
      max_of_succ_le := fun {a} h b _ ↦ by
        rcases a with ⟨a, ha⟩; by_cases ha1 : a + 1 < 3
        · exact False.elim (by simp [ha1, Fin.le_def] at h)
        · change b.1 ≤ a; have _hb := b.isLt; omega
      succ_le_of_lt := fun {a b} hab ↦ by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        have hlt : a < b := hab; have h : a + 1 < 3 := by omega
        simp only [h, ↓reduceDIte]; change a + 1 ≤ b; omega }
  let _ : PredOrder (Fin 3) :=
    { pred := fun i ↦ if _ : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else i
      pred_le := fun ⟨a, ha⟩ ↦ by
        by_cases h : 0 < a <;> [simp only [h, ↓reduceDIte] ; simp [h]]
        change a - 1 ≤ a; omega
      min_of_le_pred := fun {a} h b _ ↦ by
        rcases a with ⟨a, ha⟩; by_cases ha0 : 0 < a
        · simp only [ha0, ↓reduceDIte] at h; have h' : a ≤ a - 1 := h; omega
        · change a ≤ b.1; omega
      le_pred_of_lt := fun {a b} hab ↦ by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        have hlt : a < b := hab; have h : 0 < b := by omega
        simp only [h, ↓reduceDIte]; change a ≤ b - 1; omega }
  refine ⟨Fin 3, inferInstance, inferInstance, inferInstance,
    Quotient.mk (finiteOrbitEquiv (Fin 3)) (0 : Fin 3), ?_⟩
  have h01 : (1 : ℕ) = (Order.succ (0 : Fin 3)).1 := by decide
  have h02 : (2 : ℕ) = (Order.succ^[2] (0 : Fin 3)).1 := by decide
  have hmem : ∀ x : Fin 3, Quotient.mk (finiteOrbitEquiv (Fin 3)) x =
      Quotient.mk (finiteOrbitEquiv (Fin 3)) (0 : Fin 3) := fun x ↦ by
    apply Quotient.sound
    refine finiteOrbitEquiv_iff_exists_succ_iterate.mpr ?_
    rcases x with ⟨k, hk⟩
    match k with
    | 0 => exact ⟨0, Or.inl rfl⟩ | 1 => exact ⟨1, Or.inr (Fin.ext h01)⟩
    | 2 => exact ⟨2, Or.inr (Fin.ext h02)⟩ | _ + 3 => omega
  exact ⟨{ toFun := fun x ↦ x.1, invFun := fun x ↦ ⟨x, hmem x⟩,
           left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }⟩

/-- Negative witness: the inverse identities `Order.pred (Order.succ x) = x` and
`Order.succ (Order.pred x) = x` genuinely require the non-endpoint hypotheses, failing at the
maximum of `ℕᵒᵈ` and the minimum of `ℕ`. -/
private theorem witness_endpoint_inverses_fail :
    Order.pred (Order.succ (OrderDual.toDual (0 : ℕ))) ≠ OrderDual.toDual (0 : ℕ) ∧
    Order.succ (Order.pred (0 : ℕ)) ≠ (0 : ℕ) := by
  constructor <;> decide

end OrbitInductionAndGalois

end PaperLib.Order.CantorSuccMacNeille
